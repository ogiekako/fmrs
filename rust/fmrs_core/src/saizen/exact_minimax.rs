//! Exact minimax shortest-mate (`最善詰`) solver using depth-bounded df-pn with:
//! 1. O(|DAG|) Phase-1 `SimpleDag` proof import & independent certification (`V*(root) <= UB`),
//! 2. Sound 2-sided hand-dominance sharded transposition tables for BOTH proofs (`(att_need, def_cap)`)
//!    and disproofs (`(att_cap, def_need)`), shared across parallel worker threads,
//! 3. Node-budgeted unbounded `NoMate` (`V* = ∞`) probes on OR-node side checks to resolve
//!    escaping-king branches without depth-tag splitting,
//! 4. Parallel sibling-check disproof across `threads` cores with dynamic work-stealing,
//! 5. Sequential `MoveChain` evaluation at AND nodes, GHI-safe OR-ancestor cycle disproofs,
//!    and retrograde PV-spine certification.

use std::sync::{
    atomic::{AtomicBool, AtomicU64, Ordering},
    Arc, RwLock,
};
#[cfg(not(target_arch = "wasm32"))]
use std::sync::{atomic::AtomicUsize, Condvar, Mutex};

use smallvec::SmallVec;

use crate::saizen::{
    backend::PositionBackend,
    solver::SimpleDag,
    time::Instant,
    types::{MKey, Move, MoveChain, MvItem, Turn, DISTANCE, FU, HI, KE},
};

const INF: u32 = 1 << 28;
const MAX_BUCKET_ENTRIES: usize = 32;
const NO_ANC: u16 = u16::MAX;
const UNLIM_LANE: u8 = 31;
const HAND_UNLIMITED: MKey = MKey(0x1F1F_1F1F_1F1F_1F00);
const UNBOUNDED_REM_KEY: u16 = u16::MAX;
const MAX_FINITE_UB: u16 = u16::MAX - 2;
const NUM_SHARDS: usize = 256;

#[inline(always)]
fn mkey_set(m: &mut MKey, ktype: u8, val: u8) {
    let shift = (ktype as u32) * 8;
    m.0 = (m.0 & !(0xFFu64 << shift)) | ((val as u64) << shift);
}

#[inline]
fn can_have_interposition_drops<P: PositionBackend>(pos: &P) -> bool {
    if pos.n_oute() != 1 {
        return false;
    }
    let ou = pos.self_ou();
    let atk = pos.attack_sq();
    if DISTANCE[ou][atk] < 2 {
        return false;
    }
    (pos.board_at(atk) & 7) != KE
}

#[inline]
fn restrict_def_cap_for_absent_drops<P: PositionBackend>(
    pos: &P,
    def_mkey: MKey,
    mut def_cap: MKey,
) -> MKey {
    if can_have_interposition_drops(pos) {
        for k in FU..=HI {
            if def_mkey.get(k) == 0 {
                mkey_set(&mut def_cap, k, 0);
            }
        }
    }
    def_cap
}

#[inline]
fn restrict_att_cap_for_absent_checks<P: PositionBackend>(
    pos: &P,
    att_mkey: MKey,
    mut att_cap: MKey,
) -> MKey {
    for k in FU..=HI {
        if att_mkey.get(k) == 0 && pos.drop_check(k) {
            mkey_set(&mut att_cap, k, 0);
        }
    }
    att_cap
}

#[derive(Copy, Clone, Debug)]
struct ProvenEntry {
    zkey: u64,
    att_need: MKey,
    def_cap: MKey,
    ub: u16,
    best_mv: Move,
}

#[derive(Copy, Clone, Debug)]
struct DisprovenEntry {
    zkey: u64,
    att_cap: MKey,
    def_need: MKey,
    lb: u16,
}

#[derive(Default)]
struct BoundBucket {
    proven: SmallVec<[ProvenEntry; 2]>,
    proven_rr: usize,
    disproven: SmallVec<[DisprovenEntry; 2]>,
    disproven_rr: usize,
}

#[derive(Copy, Clone, Debug)]
enum BoundLookup {
    None,
    Proven(MKey, MKey, u16),
    Disproven(MKey, MKey, u16),
}

struct ExactBoundTable {
    shards: Vec<RwLock<Vec<BoundBucket>>>,
    /// Lock-free presence filter (1 bit per bucket): avoids RwLock acquisition on empty buckets.
    presence: Vec<AtomicU64>,
    local_mask: usize,
    per_shard_shift: u32,
}

impl ExactBoundTable {
    fn new(hash_mb: usize) -> Self {
        let target_bytes = (hash_mb.clamp(8, 1024) * 1024 * 1024) / 4;
        let est_total = (target_bytes / std::mem::size_of::<BoundBucket>()).max(4096);
        let total_buckets = est_total.next_power_of_two().min(1 << 21);
        let per_shard = (total_buckets / NUM_SHARDS).max(16).next_power_of_two();
        let actual_total = per_shard * NUM_SHARDS;
        let mut shards = Vec::with_capacity(NUM_SHARDS);
        for _ in 0..NUM_SHARDS {
            let mut v = Vec::with_capacity(per_shard);
            v.resize_with(per_shard, BoundBucket::default);
            shards.push(RwLock::new(v));
        }
        let n_words = (actual_total + 63) / 64;
        let mut presence = Vec::with_capacity(n_words);
        presence.resize_with(n_words, || AtomicU64::new(0));
        Self {
            shards,
            presence,
            local_mask: per_shard - 1,
            per_shard_shift: per_shard.trailing_zeros(),
        }
    }

    #[inline(always)]
    fn shard_and_idx(&self, zkey: u64) -> (usize, usize) {
        let mixed = zkey ^ (zkey >> 23);
        let shard = ((mixed >> 20) as usize) & (NUM_SHARDS - 1);
        let idx = (mixed as usize) & self.local_mask;
        (shard, idx)
    }

    #[inline(always)]
    fn has_bucket(&self, shard: usize, idx: usize) -> bool {
        let gid = (shard << self.per_shard_shift) | idx;
        let w = self.presence[gid >> 6].load(Ordering::Acquire);
        ((w >> (gid & 63)) & 1) != 0
    }

    #[inline(always)]
    fn mark_bucket(&self, shard: usize, idx: usize) {
        let gid = (shard << self.per_shard_shift) | idx;
        let mask = 1u64 << (gid & 63);
        let slot = &self.presence[gid >> 6];
        if (slot.load(Ordering::Relaxed) & mask) == 0 {
            slot.fetch_or(mask, Ordering::Release);
        }
    }

    #[inline]
    fn lookup_both(
        &self,
        zkey: u64,
        att_mkey: MKey,
        def_mkey: MKey,
        prov_rem: u16,
        disp_rem: u16,
    ) -> BoundLookup {
        let (s, idx) = self.shard_and_idx(zkey);
        if !self.has_bucket(s, idx) {
            return BoundLookup::None;
        }
        let guard = self.shards[s].read().unwrap();
        let b = &guard[idx];
        let mut best_p: Option<(MKey, MKey, u16, Move)> = None;
        for e in &b.proven {
            if e.zkey == zkey
                && e.ub <= prov_rem
                && att_mkey.ge_all(e.att_need)
                && e.def_cap.ge_all(def_mkey)
                && best_p.is_none_or(|(_, _, bub, _)| e.ub < bub)
            {
                best_p = Some((e.att_need, e.def_cap, e.ub, e.best_mv));
            }
        }
        if let Some((an, dc, ub, _)) = best_p {
            return BoundLookup::Proven(an, dc, ub);
        }
        let mut best_d: Option<(MKey, MKey, u16)> = None;
        for e in &b.disproven {
            if e.zkey == zkey
                && e.lb >= disp_rem
                && e.att_cap.ge_all(att_mkey)
                && def_mkey.ge_all(e.def_need)
                && best_d.is_none_or(|(_, _, blb)| e.lb > blb)
            {
                best_d = Some((e.att_cap, e.def_need, e.lb));
            }
        }
        if let Some((ac, dn, lb)) = best_d {
            return BoundLookup::Disproven(ac, dn, lb);
        }
        BoundLookup::None
    }

    #[inline]
    fn lookup_proven(
        &self,
        zkey: u64,
        att_mkey: MKey,
        def_mkey: MKey,
        rem: u16,
    ) -> Option<(MKey, MKey, u16, Move)> {
        let (s, idx) = self.shard_and_idx(zkey);
        if !self.has_bucket(s, idx) {
            return None;
        }
        let guard = self.shards[s].read().unwrap();
        let b = &guard[idx];
        let mut best: Option<(MKey, MKey, u16, Move)> = None;
        for e in &b.proven {
            if e.zkey == zkey
                && e.ub <= rem
                && att_mkey.ge_all(e.att_need)
                && e.def_cap.ge_all(def_mkey)
                && best.is_none_or(|(_, _, bub, _)| e.ub < bub)
            {
                best = Some((e.att_need, e.def_cap, e.ub, e.best_mv));
            }
        }
        best
    }

    #[inline]
    fn lookup_any_proven_ub(&self, zkey: u64, att_mkey: MKey, def_mkey: MKey) -> Option<u16> {
        self.lookup_proven(zkey, att_mkey, def_mkey, MAX_FINITE_UB)
            .map(|(_, _, ub, _)| ub)
    }

    #[inline]
    fn lookup_disproven(
        &self,
        zkey: u64,
        att_mkey: MKey,
        def_mkey: MKey,
        rem: u16,
    ) -> Option<(MKey, MKey, u16)> {
        let (s, idx) = self.shard_and_idx(zkey);
        if !self.has_bucket(s, idx) {
            return None;
        }
        let guard = self.shards[s].read().unwrap();
        let b = &guard[idx];
        let mut best: Option<(MKey, MKey, u16)> = None;
        for e in &b.disproven {
            if e.zkey == zkey
                && e.lb >= rem
                && e.att_cap.ge_all(att_mkey)
                && def_mkey.ge_all(e.def_need)
                && best.is_none_or(|(_, _, blb)| e.lb > blb)
            {
                best = Some((e.att_cap, e.def_need, e.lb));
            }
        }
        best
    }

    fn insert_proven(
        &self,
        zkey: u64,
        att_need: MKey,
        def_cap: MKey,
        ub: u16,
        best_mv: Move,
    ) {
        let ub = ub.min(MAX_FINITE_UB);
        let (s, idx) = self.shard_and_idx(zkey);
        let mut guard = self.shards[s].write().unwrap();
        let b = &mut guard[idx];

        for e in &b.proven {
            if e.zkey == zkey
                && e.ub <= ub
                && att_need.ge_all(e.att_need)
                && e.def_cap.ge_all(def_cap)
            {
                return;
            }
        }

        for e in &mut b.proven {
            if e.zkey == zkey
                && ub <= e.ub
                && e.att_need.ge_all(att_need)
                && def_cap.ge_all(e.def_cap)
            {
                *e = ProvenEntry {
                    zkey,
                    att_need,
                    def_cap,
                    ub,
                    best_mv,
                };
                self.mark_bucket(s, idx);
                return;
            }
        }

        let entry = ProvenEntry {
            zkey,
            att_need,
            def_cap,
            ub,
            best_mv,
        };
        if b.proven.len() < MAX_BUCKET_ENTRIES {
            b.proven.push(entry);
        } else {
            let slot = b.proven_rr % MAX_BUCKET_ENTRIES;
            b.proven_rr = b.proven_rr.wrapping_add(1);
            b.proven[slot] = entry;
        }
        self.mark_bucket(s, idx);
    }

    fn insert_disproven(&self, zkey: u64, att_cap: MKey, def_need: MKey, lb: u16) {
        let (s, idx) = self.shard_and_idx(zkey);
        let mut guard = self.shards[s].write().unwrap();
        let b = &mut guard[idx];

        for e in &b.disproven {
            if e.zkey == zkey
                && e.lb >= lb
                && e.att_cap.ge_all(att_cap)
                && def_need.ge_all(e.def_need)
            {
                return;
            }
        }

        for e in &mut b.disproven {
            if e.zkey == zkey
                && lb >= e.lb
                && att_cap.ge_all(e.att_cap)
                && e.def_need.ge_all(def_need)
            {
                *e = DisprovenEntry {
                    zkey,
                    att_cap,
                    def_need,
                    lb,
                };
                self.mark_bucket(s, idx);
                return;
            }
        }

        let entry = DisprovenEntry {
            zkey,
            att_cap,
            def_need,
            lb,
        };
        if b.disproven.len() < MAX_BUCKET_ENTRIES {
            b.disproven.push(entry);
        } else {
            let slot = b.disproven_rr % MAX_BUCKET_ENTRIES;
            b.disproven_rr = b.disproven_rr.wrapping_add(1);
            b.disproven[slot] = entry;
        }
        self.mark_bucket(s, idx);
    }
}

/// Lock-free XOR-checksummed shared work table for heuristic `(pn, dn)` values.
/// Uses 2-way probing per key and supports cross-depth warm-start fallback.
struct AtomicWorkSlot {
    key_xor: AtomicU64,
    pndn: AtomicU64,
}

impl AtomicWorkSlot {
    fn new() -> Self {
        Self {
            key_xor: AtomicU64::new(0),
            pndn: AtomicU64::new(0),
        }
    }
}

struct SharedWorkTable {
    entries: Vec<AtomicWorkSlot>,
    mask: usize,
}

impl SharedWorkTable {
    fn new_with_bytes(target_bytes: usize) -> Self {
        let est = (target_bytes / std::mem::size_of::<AtomicWorkSlot>()).max(1 << 16);
        let n = est.next_power_of_two().min(1 << 23);
        let mut entries = Vec::with_capacity(n);
        entries.resize_with(n, AtomicWorkSlot::new);
        Self {
            entries,
            mask: n - 1,
        }
    }

    #[inline(always)]
    fn hash_key(zkey: u64, att_mkey: MKey, rem: u16) -> u64 {
        let mut h = zkey ^ att_mkey.0.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        h ^= (rem as u64).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        h ^= h >> 30;
        h = h.wrapping_mul(0xBF58_476D_1CE4_E5B9);
        h ^= h >> 27;
        h = h.wrapping_mul(0x94D0_49BB_1331_11EB);
        let h = h ^ (h >> 31);
        if h == 0 { 1 } else { h }
    }

    #[inline(always)]
    fn lookup_exact(&self, h: u64) -> Option<(u32, u32)> {
        let idx0 = (h as usize) & self.mask;
        for probe in 0..2 {
            let slot = &self.entries[(idx0 + probe) & self.mask];
            let data = slot.pndn.load(Ordering::Relaxed);
            let kx = slot.key_xor.load(Ordering::Relaxed);
            if (kx ^ data) == h && data != 0 {
                let pn = (data >> 32) as u32;
                let dn = data as u32;
                if pn > 0 && dn > 0 && pn < INF && dn < INF {
                    return Some((pn, dn));
                }
            }
        }
        None
    }

    #[inline(always)]
    fn lookup(&self, zkey: u64, att_mkey: MKey, rem: u16) -> Option<(u32, u32)> {
        let h = Self::hash_key(zkey, att_mkey, rem);
        if let Some(v) = self.lookup_exact(h) {
            return Some(v);
        }
        if rem != UNBOUNDED_REM_KEY {
            let h_unb = Self::hash_key(zkey, att_mkey, UNBOUNDED_REM_KEY);
            return self.lookup_exact(h_unb);
        }
        None
    }

    #[inline(always)]
    fn store_exact(&self, h: u64, pn: u32, dn: u32) {
        let data = ((pn as u64) << 32) | (dn as u64);
        let idx0 = (h as usize) & self.mask;
        let s0 = &self.entries[idx0];
        let d0 = s0.pndn.load(Ordering::Relaxed);
        let k0 = s0.key_xor.load(Ordering::Relaxed);
        let target = if d0 == 0 || (k0 ^ d0) == h {
            s0
        } else {
            &self.entries[(idx0 + 1) & self.mask]
        };
        target.pndn.store(data, Ordering::Relaxed);
        target.key_xor.store(h ^ data, Ordering::Relaxed);
    }

    #[inline(always)]
    fn store(&self, zkey: u64, att_mkey: MKey, rem: u16, pn: u32, dn: u32) {
        let pn = pn.clamp(1, INF - 1);
        let dn = dn.clamp(1, INF - 1);
        let h = Self::hash_key(zkey, att_mkey, rem);
        self.store_exact(h, pn, dn);
    }
}

/// Per-root-check local cache for `min_anc == 0` cycle-dependent disproofs.
/// Uses a generation counter for O(1) clearing between checks.
#[derive(Copy, Clone, Default)]
struct CycleDispEntry {
    gen: u32,
    lb: u16,
    zkey: u64,
    att_cap: MKey,
    def_need: MKey,
}

struct LocalCycleTable {
    entries: Vec<CycleDispEntry>,
    mask: usize,
    gen: u32,
}

impl LocalCycleTable {
    fn new(slots: usize) -> Self {
        let n = slots.max(4096).next_power_of_two();
        Self {
            entries: vec![CycleDispEntry::default(); n],
            mask: n - 1,
            gen: 1,
        }
    }

    #[inline]
    fn clear(&mut self) {
        self.gen = self.gen.wrapping_add(1);
        if self.gen == 0 {
            for e in &mut self.entries {
                e.gen = 0;
            }
            self.gen = 1;
        }
    }

    #[inline(always)]
    fn idx(&self, zkey: u64) -> usize {
        ((zkey ^ (zkey >> 23)) as usize) & self.mask
    }

    #[inline]
    fn lookup(
        &self,
        zkey: u64,
        att_mkey: MKey,
        def_mkey: MKey,
        rem: u16,
    ) -> Option<(MKey, MKey, u16)> {
        let base = self.idx(zkey);
        let g = self.gen;
        for probe in 0..4 {
            let e = self.entries[(base + probe) & self.mask];
            if e.gen != g {
                return None;
            }
            if e.zkey == zkey
                && e.lb >= rem
                && e.att_cap.ge_all(att_mkey)
                && def_mkey.ge_all(e.def_need)
            {
                return Some((e.att_cap, e.def_need, e.lb));
            }
        }
        None
    }

    #[inline]
    fn insert(&mut self, zkey: u64, att_cap: MKey, def_need: MKey, lb: u16) {
        let base = self.idx(zkey);
        let g = self.gen;
        for probe in 0..4 {
            let slot = (base + probe) & self.mask;
            let e = &mut self.entries[slot];
            if e.gen != g {
                *e = CycleDispEntry {
                    gen: g,
                    lb,
                    zkey,
                    att_cap,
                    def_need,
                };
                return;
            }
            if e.zkey == zkey
                && e.lb >= lb
                && e.att_cap.ge_all(att_cap)
                && def_need.ge_all(e.def_need)
            {
                return;
            }
            if e.zkey == zkey
                && lb >= e.lb
                && att_cap.ge_all(e.att_cap)
                && e.def_need.ge_all(def_need)
            {
                *e = CycleDispEntry {
                    gen: g,
                    lb,
                    zkey,
                    att_cap,
                    def_need,
                };
                return;
            }
        }
        let slot = (base + ((zkey as usize) & 3)) & self.mask;
        self.entries[slot] = CycleDispEntry {
            gen: g,
            lb,
            zkey,
            att_cap,
            def_need,
        };
    }
}

#[derive(Copy, Clone, Debug)]
enum NodeOutcome {
    Proven {
        att_need: MKey,
        def_cap: MKey,
        ub: u16,
    },
    Disproven {
        att_cap: MKey,
        def_need: MKey,
        lb: u16,
        min_anc: u16,
    },
    Unknown {
        pn: u32,
        dn: u32,
    },
}

#[derive(Clone, Debug)]
pub enum ExactMinimaxOutcome {
    Mate { steps: u16, pv: Vec<Move>, nodes: u64 },
    Suspended { nodes: u64 },
}

#[derive(Copy, Clone)]
struct OrChild {
    mv: Move,
    cap_koma: u8,
    pn: u32,
    dn: u32,
    att_need: MKey,
    def_cap: MKey,
    att_cap: MKey,
    def_need: MKey,
    ub: u16,
    lb: u16,
    min_anc: u16,
}

#[derive(Clone)]
struct AndChainChild {
    moves: MoveChain,
    cursor: usize,
    base_dn0: u32,
    pn: u32,
    dn: u32,
}

struct AndAgg {
    att_need: MKey,
    def_cap: MKey,
    max_ub: u16,
    best_def_mv: Move,
}

#[derive(Copy, Clone)]
struct OrAnc {
    zkey: u64,
    att_mkey: MKey,
}

/// Thread-local search state referencing shared `ExactBoundTable` and `SharedWorkTable`.
struct ExactWorker<'a> {
    bounds: &'a ExactBoundTable,
    work: &'a SharedWorkTable,
    worker_id: usize,
    cycle_disp: LocalCycleTable,
    cycle_disp_active: bool,
    or_stack: Vec<OrAnc>,
    item_pool: Vec<Vec<MvItem>>,
    or_child_pool: Vec<Vec<OrChild>>,
    and_child_pool: Vec<Vec<AndChainChild>>,
    nodes: u64,
    global_nodes: &'a AtomicU64,
    last_reported: u64,
    probe_node_cap: Option<u64>,
    probe_aborted: bool,
    start: Instant,
    time_limit_secs: Option<f64>,
    node_limit: Option<u64>,
    abort_flag: Option<&'a AtomicBool>,
    local_cancel: Option<Arc<AtomicBool>>,
    local_cancel2: Option<Arc<AtomicBool>>,
    progress_cb: Option<&'a (dyn Fn(u64) + Send + Sync)>,
    suspend: bool,
}

impl<'a> ExactWorker<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        bounds: &'a ExactBoundTable,
        work: &'a SharedWorkTable,
        worker_id: usize,
        global_nodes: &'a AtomicU64,
        start: Instant,
        time_limit_secs: Option<f64>,
        node_limit: Option<u64>,
        abort_flag: Option<&'a AtomicBool>,
        progress_cb: Option<&'a (dyn Fn(u64) + Send + Sync)>,
    ) -> Self {
        Self {
            bounds,
            work,
            worker_id,
            cycle_disp: LocalCycleTable::new(1 << 16),
            cycle_disp_active: false,
            or_stack: Vec::with_capacity(2048),
            item_pool: Vec::with_capacity(64),
            or_child_pool: Vec::with_capacity(64),
            and_child_pool: Vec::with_capacity(64),
            nodes: 0,
            global_nodes,
            last_reported: 0,
            probe_node_cap: None,
            probe_aborted: false,
            start,
            time_limit_secs,
            node_limit,
            abort_flag,
            local_cancel: None,
            local_cancel2: None,
            progress_cb,
            suspend: false,
        }
    }

    #[inline]
    fn flush_nodes(&mut self) -> u64 {
        let delta = self.nodes.saturating_sub(self.last_reported);
        self.last_reported = self.nodes;
        if delta > 0 {
            self.global_nodes.fetch_add(delta, Ordering::Relaxed) + delta
        } else {
            self.global_nodes.load(Ordering::Relaxed)
        }
    }

    #[inline(always)]
    fn acquire_items(&mut self) -> Vec<MvItem> {
        let mut v = self.item_pool.pop().unwrap_or_else(|| Vec::with_capacity(48));
        v.clear();
        v
    }

    #[inline(always)]
    fn release_items(&mut self, mut v: Vec<MvItem>) {
        v.clear();
        self.item_pool.push(v);
    }

    #[inline(always)]
    fn acquire_or_children(&mut self) -> Vec<OrChild> {
        let mut v = self.or_child_pool.pop().unwrap_or_else(|| Vec::with_capacity(48));
        v.clear();
        v
    }

    #[inline(always)]
    fn release_or_children(&mut self, mut v: Vec<OrChild>) {
        v.clear();
        self.or_child_pool.push(v);
    }

    #[inline(always)]
    fn acquire_and_children(&mut self) -> Vec<AndChainChild> {
        let mut v = self.and_child_pool.pop().unwrap_or_else(|| Vec::with_capacity(24));
        v.clear();
        v
    }

    #[inline(always)]
    fn release_and_children(&mut self, mut v: Vec<AndChainChild>) {
        v.clear();
        self.and_child_pool.push(v);
    }

    #[inline]
    fn find_or_cycle_ancestor(&self, zkey: u64, att_mkey: MKey) -> Option<u16> {
        for (i, anc) in self.or_stack.iter().enumerate().rev() {
            if anc.zkey == zkey && anc.att_mkey.ge_all(att_mkey) {
                return Some(i as u16);
            }
        }
        None
    }

    #[inline]
    fn should_stop(&self) -> bool {
        self.suspend || self.probe_aborted
    }

    #[inline]
    fn check_limits(&mut self) {
        if self.suspend || self.probe_aborted {
            return;
        }
        if let Some(cap) = self.probe_node_cap {
            if self.nodes >= cap {
                self.probe_aborted = true;
                return;
            }
        }
        if (self.nodes & 0x0FFF) == 0 {
            let total = self.flush_nodes();
            if let Some(lim) = self.node_limit {
                if total >= lim {
                    self.suspend = true;
                    return;
                }
            }
            if let Some(flag) = self.abort_flag {
                if flag.load(Ordering::Relaxed) {
                    self.suspend = true;
                    return;
                }
            }
            if let Some(cancel) = &self.local_cancel {
                if cancel.load(Ordering::Relaxed) {
                    self.probe_aborted = true;
                    return;
                }
            }
            if let Some(cancel2) = &self.local_cancel2 {
                if cancel2.load(Ordering::Relaxed) {
                    self.probe_aborted = true;
                    return;
                }
            }
            if let Some(secs) = self.time_limit_secs {
                if self.start.elapsed().as_secs_f64() >= secs {
                    self.suspend = true;
                    return;
                }
            }
            if let Some(cb) = self.progress_cb {
                cb(total);
            }
        }
    }

    #[inline]
    fn or_proof_bounds(mv: Move, cap_koma: u8, c_att: MKey, c_def: MKey) -> (MKey, MKey) {
        let mut att = c_att;
        if mv.is_drop() {
            let k = mv.hand_ktype();
            let v = (att.get(k) + 1).min(UNLIM_LANE);
            mkey_set(&mut att, k, v);
        } else if cap_koma != 0 {
            let k = cap_koma & 7;
            if k != 0 && att.get(k) > 0 {
                att.dec(k);
            }
        }
        (att, c_def)
    }

    #[inline]
    fn and_proof_def_cap(mv: Move, cap_koma: u8, c_def: MKey) -> MKey {
        let mut req = c_def;
        if mv.is_drop() {
            let k = mv.hand_ktype();
            let v = req.get(k);
            if v < UNLIM_LANE {
                mkey_set(&mut req, k, v + 1);
            }
        } else if cap_koma != 0 {
            let k = cap_koma & 7;
            if k != 0 {
                let v = req.get(k);
                if v < UNLIM_LANE {
                    mkey_set(&mut req, k, v.saturating_sub(1));
                }
            }
        }
        req
    }

    #[inline]
    fn and_disproof_bounds(
        mv: Move,
        cap_koma: u8,
        c_att_cap: MKey,
        c_def_need: MKey,
    ) -> (MKey, MKey) {
        let mut dn = c_def_need;
        if mv.is_drop() {
            let k = mv.hand_ktype();
            let v = (dn.get(k) + 1).min(UNLIM_LANE);
            mkey_set(&mut dn, k, v);
        } else if cap_koma != 0 {
            let k = cap_koma & 7;
            if k != 0 && dn.get(k) > 0 {
                dn.dec(k);
            }
        }
        (c_att_cap, dn)
    }

    #[inline]
    fn or_disproof_att_cap(mv: Move, cap_koma: u8, c_att_cap: MKey) -> MKey {
        let mut req = c_att_cap;
        if mv.is_drop() {
            let k = mv.hand_ktype();
            let v = req.get(k);
            if v < UNLIM_LANE {
                mkey_set(&mut req, k, v + 1);
            }
        } else if cap_koma != 0 {
            let k = cap_koma & 7;
            if k != 0 {
                let v = req.get(k);
                if v < UNLIM_LANE {
                    mkey_set(&mut req, k, v.saturating_sub(1));
                }
            }
        }
        req
    }

    fn one_ply_bounds<P: PositionBackend>(&self, pos: &P, mv: Move, def_mkey: MKey) -> (MKey, MKey) {
        let mut att = MKey::EMPTY;
        if mv.is_drop() {
            let k = mv.hand_ktype();
            mkey_set(&mut att, k, 1);
            if k == KE || DISTANCE[pos.enemy_ou()][mv.dest()] <= 1 {
                return (att, HAND_UNLIMITED);
            }
        }
        let child = pos.move_forward(mv);
        let def_cap = restrict_def_cap_for_absent_drops(&child, def_mkey, HAND_UNLIMITED);
        (att, def_cap)
    }

    /// Complete 1-ply mate check; if no 1-ply mate exists, also computes exact
    /// 2-sided disproof bounds `(att_cap, def_need)` for `lb = 1`.
    fn find_complete_1ply_or_disproof<P: PositionBackend>(
        &mut self,
        pos: &P,
        att_mkey: MKey,
    ) -> Result<Move, (MKey, MKey)> {
        if let Some(m1) = pos.find_1ply_mate_simple() {
            return Ok(m1.mv);
        }
        let mut checks = self.acquire_items();
        pos.generate_check_fast(&mut checks);
        self.nodes += 1;
        let mut evasions = self.acquire_items();
        let mut agg_def_need = MKey::EMPTY;
        for item in &checks {
            let mv = item.head_move();
            let child = pos.move_forward(mv);
            evasions.clear();
            child.generate_evasion_simple_fast(&mut evasions);
            if evasions.is_empty() {
                self.release_items(evasions);
                self.release_items(checks);
                return Ok(mv);
            }
            let has_board = evasions.iter().any(|ev| !ev.head_move().is_drop());
            if !has_board {
                let k = evasions[0].head_move().hand_ktype();
                if agg_def_need.get(k) == 0 {
                    mkey_set(&mut agg_def_need, k, 1);
                }
            }
        }
        self.release_items(evasions);
        self.release_items(checks);
        let att_cap = restrict_att_cap_for_absent_checks(pos, att_mkey, HAND_UNLIMITED);
        Err((att_cap, agg_def_need))
    }

    fn find_complete_1ply_mate<P: PositionBackend>(&mut self, pos: &P) -> Option<Move> {
        let tn = pos.turn();
        let att_mkey = pos.key_state().mkey_for(tn);
        self.find_complete_1ply_or_disproof(pos, att_mkey).ok()
    }

    fn import_dag_or<P: PositionBackend>(
        &mut self,
        pos: &P,
        dag: &SimpleDag,
    ) -> Option<(MKey, MKey, u16)> {
        self.check_limits();
        if self.suspend || self.or_stack.len() >= 2500 {
            return None;
        }
        let tn = pos.turn();
        let ks = pos.key_state();
        let att_mkey = ks.mkey_for(tn);
        let def_mkey = ks.mkey_for(tn.flip());

        if let Some((an, dc, ub, _)) =
            self.bounds
                .lookup_proven(ks.zkey, att_mkey, def_mkey, MAX_FINITE_UB)
        {
            return Some((an, dc, ub));
        }
        if self.find_or_cycle_ancestor(ks.zkey, att_mkey).is_some() {
            return None;
        }
        if let Some(m1) = pos.find_1ply_mate_simple() {
            let (an, dc) = self.one_ply_bounds(pos, m1.mv, def_mkey);
            self.bounds.insert_proven(ks.zkey, an, dc, 1, m1.mv);
            return Some((an, dc, 1));
        }

        let hint_mv = dag.lookup_any_best_mv(ks.zkey, att_mkey)?;
        let mut checks = self.acquire_items();
        pos.generate_check_fast(&mut checks);
        let cap_koma = checks
            .iter()
            .find(|it| it.head_move() == hint_mv)
            .map(|it| it.cap_koma);
        self.release_items(checks);
        let cap_koma = cap_koma?;

        self.or_stack.push(OrAnc {
            zkey: ks.zkey,
            att_mkey,
        });
        let child = pos.move_forward(hint_mv);
        let res = self.import_dag_and(&child, dag);
        self.or_stack.pop();

        let (can, cdc, cub) = res?;
        let (an, dc) = Self::or_proof_bounds(hint_mv, cap_koma, can, cdc);
        let ub = cub.saturating_add(1).min(MAX_FINITE_UB);
        self.bounds.insert_proven(ks.zkey, an, dc, ub, hint_mv);
        Some((an, dc, ub))
    }

    fn import_dag_and<P: PositionBackend>(
        &mut self,
        pos: &P,
        dag: &SimpleDag,
    ) -> Option<(MKey, MKey, u16)> {
        self.check_limits();
        if self.suspend {
            return None;
        }
        let def_tn = pos.turn();
        let att_tn = def_tn.flip();
        let ks = pos.key_state();
        let att_mkey = ks.mkey_for(att_tn);
        let def_mkey = ks.mkey_for(def_tn);

        if let Some((an, dc, ub, _)) =
            self.bounds
                .lookup_proven(ks.zkey, att_mkey, def_mkey, MAX_FINITE_UB)
        {
            return Some((an, dc, ub));
        }

        let mut evasions = self.acquire_items();
        pos.generate_evasion_simple_fast(&mut evasions);
        if evasions.is_empty() {
            self.release_items(evasions);
            let dc = restrict_def_cap_for_absent_drops(pos, def_mkey, HAND_UNLIMITED);
            self.bounds
                .insert_proven(ks.zkey, MKey::EMPTY, dc, 0, Move::default());
            return Some((MKey::EMPTY, dc, 0));
        }

        let mut agg_att_need = MKey::EMPTY;
        let mut agg_def_cap = HAND_UNLIMITED;
        let mut max_ub: u16 = 0;
        let mut best_def_mv = Move::default();

        for item in &evasions {
            for mv in item.all_moves() {
                let cap_koma = if mv.is_drop() {
                    0
                } else {
                    pos.board_at(mv.dest())
                };
                let cks = pos.key_forward(mv);
                let c_att = cks.mkey_for(att_tn);
                let c_def = cks.mkey_for(def_tn);
                let (can, cdc, cub) = if let Some((an, dc, ub, _)) =
                    self.bounds
                        .lookup_proven(cks.zkey, c_att, c_def, MAX_FINITE_UB)
                {
                    (an, dc, ub)
                } else {
                    let child = pos.move_forward(mv);
                    match self.import_dag_or(&child, dag) {
                        Some(v) => v,
                        None => {
                            self.release_items(evasions);
                            return None;
                        }
                    }
                };
                agg_att_need = agg_att_need.max(can);
                agg_def_cap = agg_def_cap.min(Self::and_proof_def_cap(mv, cap_koma, cdc));
                if cub >= max_ub {
                    max_ub = cub;
                    best_def_mv = mv;
                }
            }
        }
        self.release_items(evasions);

        let final_dc = restrict_def_cap_for_absent_drops(pos, def_mkey, agg_def_cap);
        let ub = max_ub.saturating_add(1).min(MAX_FINITE_UB);
        self.bounds
            .insert_proven(ks.zkey, agg_att_need, final_dc, ub, best_def_mv);
        Some((agg_att_need, final_dc, ub))
    }

    fn dfpn_or<P: PositionBackend, const UNBOUNDED: bool>(
        &mut self,
        pos: &P,
        rem: u16,
        th_pn: u32,
        th_dn: u32,
    ) -> NodeOutcome {
        self.check_limits();
        if self.should_stop() {
            return NodeOutcome::Unknown { pn: 1, dn: 1 };
        }
        if !UNBOUNDED {
            debug_assert!(rem % 2 == 1);
        } else if self.or_stack.len() >= 1800 {
            return NodeOutcome::Unknown {
                pn: INF - 1,
                dn: 1,
            };
        }

        let tn = pos.turn();
        let ks = pos.key_state();
        let att_mkey = ks.mkey_for(tn);
        let def_mkey = ks.mkey_for(tn.flip());

        let q_prov_rem = if UNBOUNDED { MAX_FINITE_UB } else { rem };
        let q_disp_rem = if UNBOUNDED { u16::MAX } else { rem };

        match self
            .bounds
            .lookup_both(ks.zkey, att_mkey, def_mkey, q_prov_rem, q_disp_rem)
        {
            BoundLookup::Proven(an, dc, ub) => {
                return NodeOutcome::Proven {
                    att_need: an,
                    def_cap: dc,
                    ub,
                };
            }
            BoundLookup::Disproven(ac, dn, lb) => {
                return NodeOutcome::Disproven {
                    att_cap: ac,
                    def_need: dn,
                    lb,
                    min_anc: NO_ANC,
                };
            }
            BoundLookup::None => {}
        }
        if self.cycle_disp_active {
            if let Some((ac, dn, lb)) =
                self.cycle_disp
                    .lookup(ks.zkey, att_mkey, def_mkey, q_disp_rem)
            {
                return NodeOutcome::Disproven {
                    att_cap: ac,
                    def_need: dn,
                    lb,
                    min_anc: 0,
                };
            }
        }
        if let Some(anc_dep) = self.find_or_cycle_ancestor(ks.zkey, att_mkey) {
            return NodeOutcome::Disproven {
                att_cap: att_mkey,
                def_need: def_mkey,
                lb: u16::MAX,
                min_anc: anc_dep,
            };
        }

        if !UNBOUNDED && rem == 1 {
            match self.find_complete_1ply_or_disproof(pos, att_mkey) {
                Ok(mv) => {
                    let (an, dc) = self.one_ply_bounds(pos, mv, def_mkey);
                    self.bounds.insert_proven(ks.zkey, an, dc, 1, mv);
                    return NodeOutcome::Proven {
                        att_need: an,
                        def_cap: dc,
                        ub: 1,
                    };
                }
                Err((ac, dn)) => {
                    self.bounds.insert_disproven(ks.zkey, ac, dn, 1);
                    return NodeOutcome::Disproven {
                        att_cap: ac,
                        def_need: dn,
                        lb: 1,
                        min_anc: NO_ANC,
                    };
                }
            }
        }

        if let Some(m1) = pos.find_1ply_mate_simple() {
            let (an, dc) = self.one_ply_bounds(pos, m1.mv, def_mkey);
            self.bounds.insert_proven(ks.zkey, an, dc, 1, m1.mv);
            return NodeOutcome::Proven {
                att_need: an,
                def_cap: dc,
                ub: 1,
            };
        }

        let mut raw_items = self.acquire_items();
        pos.generate_check_fast(&mut raw_items);
        self.nodes += 1;

        if raw_items.is_empty() {
            self.release_items(raw_items);
            let ac = restrict_att_cap_for_absent_checks(pos, att_mkey, HAND_UNLIMITED);
            self.bounds
                .insert_disproven(ks.zkey, ac, MKey::EMPTY, u16::MAX);
            return NodeOutcome::Disproven {
                att_cap: ac,
                def_need: MKey::EMPTY,
                lb: u16::MAX,
                min_anc: NO_ANC,
            };
        }

        let my_depth = self.or_stack.len() as u16;
        self.or_stack.push(OrAnc {
            zkey: ks.zkey,
            att_mkey,
        });

        let enemy_ou = pos.enemy_ou();
        let child_rem = if UNBOUNDED { UNBOUNDED_REM_KEY } else { rem - 1 };
        let c_prov_rem = if UNBOUNDED { MAX_FINITE_UB } else { child_rem };
        let c_disp_rem = if UNBOUNDED { u16::MAX } else { child_rem };
        let work_rem = if UNBOUNDED { UNBOUNDED_REM_KEY } else { rem };

        let mut children = self.acquire_or_children();
        let mut min_lb = u16::MAX;
        let mut agg_att_cap = HAND_UNLIMITED;
        let mut agg_def_need = MKey::EMPTY;
        let mut overall_min_anc = NO_ANC;

        for item in &raw_items {
            let mv = item.head_move();
            let cks = pos.key_forward_item(item);
            let c_att = cks.mkey_for(tn);
            let c_def = cks.mkey_for(tn.flip());
            match self
                .bounds
                .lookup_both(cks.zkey, c_att, c_def, c_prov_rem, c_disp_rem)
            {
                BoundLookup::Proven(can, cdc, cub) => {
                    let (an, dc) = Self::or_proof_bounds(mv, item.cap_koma, can, cdc);
                    let ub = cub.saturating_add(1).min(MAX_FINITE_UB);
                    self.or_stack.pop();
                    self.release_or_children(children);
                    self.release_items(raw_items);
                    self.bounds.insert_proven(ks.zkey, an, dc, ub, mv);
                    return NodeOutcome::Proven {
                        att_need: an,
                        def_cap: dc,
                        ub,
                    };
                }
                BoundLookup::Disproven(cac, cdn, clb) => {
                    min_lb = min_lb.min(clb);
                    agg_att_cap =
                        agg_att_cap.min(Self::or_disproof_att_cap(mv, item.cap_koma, cac));
                    agg_def_need = agg_def_need.max(cdn);
                    continue;
                }
                BoundLookup::None => {}
            }
            if self.cycle_disp_active {
                if let Some((cac, cdn, clb)) =
                    self.cycle_disp
                        .lookup(cks.zkey, c_att, c_def, c_disp_rem)
                {
                    min_lb = min_lb.min(clb);
                    overall_min_anc = overall_min_anc.min(0);
                    agg_att_cap =
                        agg_att_cap.min(Self::or_disproof_att_cap(mv, item.cap_koma, cac));
                    agg_def_need = agg_def_need.max(cdn);
                    continue;
                }
            }
            let (pn, dn) = self.work.lookup(cks.zkey, c_att, child_rem).unwrap_or_else(|| {
                let dist = DISTANCE[enemy_ou][mv.dest()].max(1) as u32;
                let pn0 = if dist == 1 {
                    if item.cap_koma != 0 { 1 } else { 2 }
                } else if mv.is_drop() {
                    dist + 3
                } else {
                    dist + 1
                };
                (pn0, 1)
            });
            children.push(OrChild {
                mv,
                cap_koma: item.cap_koma,
                pn,
                dn,
                att_need: MKey::EMPTY,
                def_cap: HAND_UNLIMITED,
                att_cap: HAND_UNLIMITED,
                def_need: MKey::EMPTY,
                ub: 0,
                lb: 0,
                min_anc: NO_ANC,
            });
        }
        self.release_items(raw_items);

        if children.is_empty() {
            self.or_stack.pop();
            self.release_or_children(children);
            let final_ac = restrict_att_cap_for_absent_checks(pos, att_mkey, agg_att_cap);
            let lb = if UNBOUNDED {
                u16::MAX
            } else {
                min_lb.saturating_add(1).max(rem)
            };
            if overall_min_anc >= my_depth {
                self.bounds
                    .insert_disproven(ks.zkey, final_ac, agg_def_need, lb);
                return NodeOutcome::Disproven {
                    att_cap: final_ac,
                    def_need: agg_def_need,
                    lb,
                    min_anc: NO_ANC,
                };
            }
            if self.cycle_disp_active && overall_min_anc == 0 {
                self.cycle_disp
                    .insert(ks.zkey, final_ac, agg_def_need, lb);
            }
            return NodeOutcome::Disproven {
                att_cap: final_ac,
                def_need: agg_def_need,
                lb,
                min_anc: overall_min_anc,
            };
        }

        loop {
            let mut best_idx = 0usize;
            let mut best_pn = INF;
            let mut best_eff_pn = u32::MAX;
            let mut second_pn = INF;
            let mut sum_dn: u32 = 0;
            let wid = self.worker_id;
            let zmix = ks.zkey as usize;

            for (i, c) in children.iter().enumerate() {
                if c.pn == 0 {
                    let (an, dc) =
                        Self::or_proof_bounds(c.mv, c.cap_koma, c.att_need, c.def_cap);
                    let ub = c.ub.saturating_add(1).min(MAX_FINITE_UB);
                    let win_mv = c.mv;
                    self.or_stack.pop();
                    self.release_or_children(children);
                    self.bounds.insert_proven(ks.zkey, an, dc, ub, win_mv);
                    return NodeOutcome::Proven {
                        att_need: an,
                        def_cap: dc,
                        ub,
                    };
                }
                if c.dn == 0 {
                    continue;
                }
                sum_dn = sum_dn.saturating_add(c.dn).min(INF - 1);
                if c.pn < best_pn {
                    second_pn = best_pn;
                    best_pn = c.pn;
                } else if c.pn < second_pn {
                    second_pn = c.pn;
                }
                if c.pn < th_pn {
                    let eff_pn = if wid == 0 {
                        c.pn
                    } else {
                        c.pn.saturating_add(((i.wrapping_add(wid) ^ zmix) & 3) as u32)
                    };
                    if eff_pn < best_eff_pn {
                        best_eff_pn = eff_pn;
                        best_idx = i;
                    }
                }
            }

            if sum_dn == 0 {
                for c in &children {
                    min_lb = min_lb.min(c.lb);
                    overall_min_anc = overall_min_anc.min(c.min_anc);
                    agg_att_cap =
                        agg_att_cap.min(Self::or_disproof_att_cap(c.mv, c.cap_koma, c.att_cap));
                    agg_def_need = agg_def_need.max(c.def_need);
                }
                self.or_stack.pop();
                self.release_or_children(children);
                let final_ac = restrict_att_cap_for_absent_checks(pos, att_mkey, agg_att_cap);
                let lb = if UNBOUNDED {
                    u16::MAX
                } else {
                    min_lb.saturating_add(1).max(rem)
                };
                if overall_min_anc >= my_depth {
                    self.bounds
                        .insert_disproven(ks.zkey, final_ac, agg_def_need, lb);
                    return NodeOutcome::Disproven {
                        att_cap: final_ac,
                        def_need: agg_def_need,
                        lb,
                        min_anc: NO_ANC,
                    };
                }
                if self.cycle_disp_active && overall_min_anc == 0 {
                    self.cycle_disp
                        .insert(ks.zkey, final_ac, agg_def_need, lb);
                }
                return NodeOutcome::Disproven {
                    att_cap: final_ac,
                    def_need: agg_def_need,
                    lb,
                    min_anc: overall_min_anc,
                };
            }

            if best_pn >= th_pn || sum_dn >= th_dn || self.should_stop() {
                if !self.probe_aborted {
                    self.work.store(ks.zkey, att_mkey, work_rem, best_pn, sum_dn);
                }
                self.or_stack.pop();
                self.release_or_children(children);
                return NodeOutcome::Unknown {
                    pn: best_pn,
                    dn: sum_dn,
                };
            }

            let c_pn = children[best_idx].pn;
            let c_dn = children[best_idx].dn;
            let eps = 1 + (second_pn >> 2);
            let child_th_pn = th_pn.min(second_pn.saturating_add(eps).max(c_pn + 1));
            let child_th_dn = th_dn
                .saturating_sub(sum_dn.saturating_sub(c_dn))
                .max(c_dn + 1)
                .min(INF);

            let mv = children[best_idx].mv;
            let cap_koma = children[best_idx].cap_koma;
            let child_pos = pos.move_forward(mv);
            match self.dfpn_and::<P, UNBOUNDED>(&child_pos, child_rem, child_th_pn, child_th_dn) {
                NodeOutcome::Proven {
                    att_need: can,
                    def_cap: cdc,
                    ub: cub,
                } => {
                    let (an, dc) = Self::or_proof_bounds(mv, cap_koma, can, cdc);
                    let ub = cub.saturating_add(1).min(MAX_FINITE_UB);
                    self.or_stack.pop();
                    self.release_or_children(children);
                    self.bounds.insert_proven(ks.zkey, an, dc, ub, mv);
                    return NodeOutcome::Proven {
                        att_need: an,
                        def_cap: dc,
                        ub,
                    };
                }
                NodeOutcome::Disproven {
                    att_cap,
                    def_need,
                    lb,
                    min_anc,
                } => {
                    children[best_idx].pn = INF;
                    children[best_idx].dn = 0;
                    children[best_idx].att_cap = att_cap;
                    children[best_idx].def_need = def_need;
                    children[best_idx].lb = lb;
                    children[best_idx].min_anc = min_anc;
                }
                NodeOutcome::Unknown { pn, dn } => {
                    children[best_idx].pn = pn;
                    children[best_idx].dn = dn;
                }
            }
        }
    }

    #[inline]
    fn sync_and_chain_child<P: PositionBackend, const UNBOUNDED: bool>(
        &self,
        pos: &P,
        att_tn: Turn,
        def_tn: Turn,
        child_rem: u16,
        rem: u16,
        ch: &mut AndChainChild,
        agg: &mut AndAgg,
    ) -> Option<(MKey, MKey, u16, u16)> {
        let c_prov_rem = if UNBOUNDED { MAX_FINITE_UB } else { child_rem };
        let c_disp_rem = if UNBOUNDED { u16::MAX } else { child_rem };

        while ch.cursor < ch.moves.len() {
            let mv = ch.moves[ch.cursor];
            let cap_koma = if mv.is_drop() {
                0
            } else {
                pos.board_at(mv.dest())
            };
            let cks = pos.key_forward(mv);
            let c_att = cks.mkey_for(att_tn);
            let c_def = cks.mkey_for(def_tn);

            match self
                .bounds
                .lookup_both(cks.zkey, c_att, c_def, c_prov_rem, c_disp_rem)
            {
                BoundLookup::Disproven(cac, cdn, clb) => {
                    let (ac, dn) = Self::and_disproof_bounds(mv, cap_koma, cac, cdn);
                    let lb = if UNBOUNDED {
                        u16::MAX
                    } else {
                        clb.saturating_add(1).max(rem)
                    };
                    return Some((ac, dn, lb, NO_ANC));
                }
                BoundLookup::Proven(can, cdc, cub) => {
                    agg.att_need = agg.att_need.max(can);
                    agg.def_cap = agg.def_cap.min(Self::and_proof_def_cap(mv, cap_koma, cdc));
                    if cub >= agg.max_ub {
                        agg.max_ub = cub;
                        agg.best_def_mv = mv;
                    }
                    ch.cursor += 1;
                    continue;
                }
                BoundLookup::None => {}
            }
            if self.cycle_disp_active {
                if let Some((cac, cdn, clb)) =
                    self.cycle_disp
                        .lookup(cks.zkey, c_att, c_def, c_disp_rem)
                {
                    let (ac, dn) = Self::and_disproof_bounds(mv, cap_koma, cac, cdn);
                    let lb = if UNBOUNDED {
                        u16::MAX
                    } else {
                        clb.saturating_add(1).max(rem)
                    };
                    return Some((ac, dn, lb, 0));
                }
            }
            if let Some(anc_dep) = self.find_or_cycle_ancestor(cks.zkey, c_att) {
                let (ac, dn) = Self::and_disproof_bounds(mv, cap_koma, c_att, c_def);
                return Some((ac, dn, u16::MAX, anc_dep));
            }
            let (pn, dn) = self
                .work
                .lookup(cks.zkey, c_att, child_rem)
                .unwrap_or((1, ch.base_dn0));
            ch.pn = pn;
            ch.dn = dn;
            return None;
        }
        ch.pn = 0;
        ch.dn = INF;
        None
    }

    fn dfpn_and<P: PositionBackend, const UNBOUNDED: bool>(
        &mut self,
        pos: &P,
        rem: u16,
        th_pn: u32,
        th_dn: u32,
    ) -> NodeOutcome {
        self.check_limits();
        if self.should_stop() {
            return NodeOutcome::Unknown { pn: 1, dn: 1 };
        }
        if !UNBOUNDED {
            debug_assert!(rem.is_multiple_of(2));
        }

        let def_tn = pos.turn();
        let att_tn = def_tn.flip();
        let ks = pos.key_state();
        let att_mkey = ks.mkey_for(att_tn);
        let def_mkey = ks.mkey_for(def_tn);

        let q_prov_rem = if UNBOUNDED { MAX_FINITE_UB } else { rem };
        let q_disp_rem = if UNBOUNDED { u16::MAX } else { rem };

        match self
            .bounds
            .lookup_both(ks.zkey, att_mkey, def_mkey, q_prov_rem, q_disp_rem)
        {
            BoundLookup::Proven(an, dc, ub) => {
                return NodeOutcome::Proven {
                    att_need: an,
                    def_cap: dc,
                    ub,
                };
            }
            BoundLookup::Disproven(ac, dn, lb) => {
                return NodeOutcome::Disproven {
                    att_cap: ac,
                    def_need: dn,
                    lb,
                    min_anc: NO_ANC,
                };
            }
            BoundLookup::None => {}
        }
        if self.cycle_disp_active {
            if let Some((ac, dn, lb)) =
                self.cycle_disp
                    .lookup(ks.zkey, att_mkey, def_mkey, q_disp_rem)
            {
                return NodeOutcome::Disproven {
                    att_cap: ac,
                    def_need: dn,
                    lb,
                    min_anc: 0,
                };
            }
        }

        let mut raw_items = self.acquire_items();
        pos.generate_evasion_simple_fast(&mut raw_items);
        self.nodes += 1;

        if raw_items.is_empty() {
            self.release_items(raw_items);
            let dc = restrict_def_cap_for_absent_drops(pos, def_mkey, HAND_UNLIMITED);
            self.bounds
                .insert_proven(ks.zkey, MKey::EMPTY, dc, 0, Move::default());
            return NodeOutcome::Proven {
                att_need: MKey::EMPTY,
                def_cap: dc,
                ub: 0,
            };
        }

        if !UNBOUNDED && rem == 0 {
            let has_board = raw_items.iter().any(|it| !it.head_move().is_drop());
            let mut dn = MKey::EMPTY;
            if !has_board {
                let k = raw_items[0].head_move().hand_ktype();
                mkey_set(&mut dn, k, 1);
            }
            self.release_items(raw_items);
            self.bounds
                .insert_disproven(ks.zkey, HAND_UNLIMITED, dn, 0);
            return NodeOutcome::Disproven {
                att_cap: HAND_UNLIMITED,
                def_need: dn,
                lb: 0,
                min_anc: NO_ANC,
            };
        }

        pos.default_score_and_moves(&mut raw_items);

        let child_rem = if UNBOUNDED { UNBOUNDED_REM_KEY } else { rem - 1 };
        let work_rem = if UNBOUNDED { UNBOUNDED_REM_KEY } else { rem };

        let mut children = self.acquire_and_children();
        let mut agg = AndAgg {
            att_need: MKey::EMPTY,
            def_cap: HAND_UNLIMITED,
            max_ub: 0,
            best_def_mv: Move::default(),
        };

        for item in &raw_items {
            let base_dn0 = (item.tdata.dn as u32).max(1);
            let mut ch = AndChainChild {
                moves: item.all_moves(),
                cursor: 0,
                base_dn0,
                pn: 1,
                dn: base_dn0,
            };
            if let Some((ac, dn, lb, min_anc)) = self.sync_and_chain_child::<P, UNBOUNDED>(
                pos,
                att_tn,
                def_tn,
                child_rem,
                rem,
                &mut ch,
                &mut agg,
            ) {
                self.release_and_children(children);
                self.release_items(raw_items);
                if min_anc == NO_ANC {
                    self.bounds.insert_disproven(ks.zkey, ac, dn, lb);
                } else if self.cycle_disp_active && min_anc == 0 {
                    self.cycle_disp.insert(ks.zkey, ac, dn, lb);
                }
                return NodeOutcome::Disproven {
                    att_cap: ac,
                    def_need: dn,
                    lb,
                    min_anc,
                };
            }
            if ch.pn != 0 {
                children.push(ch);
            }
        }
        self.release_items(raw_items);

        if children.is_empty() {
            self.release_and_children(children);
            let final_dc = restrict_def_cap_for_absent_drops(pos, def_mkey, agg.def_cap);
            let ub = agg.max_ub.saturating_add(1).min(MAX_FINITE_UB);
            self.bounds
                .insert_proven(ks.zkey, agg.att_need, final_dc, ub, agg.best_def_mv);
            return NodeOutcome::Proven {
                att_need: agg.att_need,
                def_cap: final_dc,
                ub,
            };
        }

        loop {
            let mut best_idx = 0usize;
            let mut best_dn = INF;
            let mut best_eff_dn = u32::MAX;
            let mut second_dn = INF;
            let mut sum_pn: u32 = 0;
            let wid = self.worker_id;
            let zmix = ks.zkey as usize;

            for (i, c) in children.iter().enumerate() {
                if c.pn == 0 {
                    continue;
                }
                sum_pn = sum_pn.saturating_add(c.pn).min(INF - 1);
                if c.dn < best_dn {
                    second_dn = best_dn;
                    best_dn = c.dn;
                } else if c.dn < second_dn {
                    second_dn = c.dn;
                }
                if c.dn < th_dn {
                    let eff_dn = if wid == 0 {
                        c.dn
                    } else {
                        c.dn.saturating_add(((i.wrapping_add(wid) ^ zmix) & 3) as u32)
                    };
                    if eff_dn < best_eff_dn {
                        best_eff_dn = eff_dn;
                        best_idx = i;
                    }
                }
            }

            if sum_pn == 0 {
                self.release_and_children(children);
                let final_dc = restrict_def_cap_for_absent_drops(pos, def_mkey, agg.def_cap);
                let ub = agg.max_ub.saturating_add(1).min(MAX_FINITE_UB);
                self.bounds
                    .insert_proven(ks.zkey, agg.att_need, final_dc, ub, agg.best_def_mv);
                return NodeOutcome::Proven {
                    att_need: agg.att_need,
                    def_cap: final_dc,
                    ub,
                };
            }

            if sum_pn >= th_pn || best_dn >= th_dn || self.should_stop() {
                if !self.probe_aborted {
                    self.work.store(ks.zkey, att_mkey, work_rem, sum_pn, best_dn);
                }
                self.release_and_children(children);
                return NodeOutcome::Unknown {
                    pn: sum_pn,
                    dn: best_dn,
                };
            }

            let c_pn = children[best_idx].pn;
            let c_dn = children[best_idx].dn;
            let eps = 1 + (second_dn >> 2);
            let child_th_dn = th_dn.min(second_dn.saturating_add(eps).max(c_dn + 1));
            let child_th_pn = th_pn
                .saturating_sub(sum_pn.saturating_sub(c_pn))
                .max(c_pn + 1)
                .min(INF);

            let mv = children[best_idx].moves[children[best_idx].cursor];
            let cap_koma = if mv.is_drop() {
                0
            } else {
                pos.board_at(mv.dest())
            };
            let child_pos = pos.move_forward(mv);
            match self.dfpn_or::<P, UNBOUNDED>(&child_pos, child_rem, child_th_pn, child_th_dn) {
                NodeOutcome::Disproven {
                    att_cap: cac,
                    def_need: cdn,
                    lb: clb,
                    min_anc,
                } => {
                    let (ac, dn) = Self::and_disproof_bounds(mv, cap_koma, cac, cdn);
                    let lb = if UNBOUNDED {
                        u16::MAX
                    } else {
                        clb.saturating_add(1).max(rem)
                    };
                    self.release_and_children(children);
                    if min_anc == NO_ANC {
                        self.bounds.insert_disproven(ks.zkey, ac, dn, lb);
                    } else if self.cycle_disp_active && min_anc == 0 {
                        self.cycle_disp.insert(ks.zkey, ac, dn, lb);
                    }
                    return NodeOutcome::Disproven {
                        att_cap: ac,
                        def_need: dn,
                        lb,
                        min_anc,
                    };
                }
                NodeOutcome::Proven {
                    att_need: can,
                    def_cap: cdc,
                    ub: cub,
                } => {
                    agg.att_need = agg.att_need.max(can);
                    agg.def_cap = agg.def_cap.min(Self::and_proof_def_cap(mv, cap_koma, cdc));
                    if cub >= agg.max_ub {
                        agg.max_ub = cub;
                        agg.best_def_mv = mv;
                    }
                    children[best_idx].cursor += 1;
                    if let Some((ac, dn, lb, min_anc)) = self.sync_and_chain_child::<P, UNBOUNDED>(
                        pos,
                        att_tn,
                        def_tn,
                        child_rem,
                        rem,
                        &mut children[best_idx],
                        &mut agg,
                    ) {
                        self.release_and_children(children);
                        if min_anc == NO_ANC {
                            self.bounds.insert_disproven(ks.zkey, ac, dn, lb);
                        } else if self.cycle_disp_active && min_anc == 0 {
                            self.cycle_disp.insert(ks.zkey, ac, dn, lb);
                        }
                        return NodeOutcome::Disproven {
                            att_cap: ac,
                            def_need: dn,
                            lb,
                            min_anc,
                        };
                    }
                }
                NodeOutcome::Unknown { pn, dn } => {
                    children[best_idx].pn = pn;
                    children[best_idx].dn = dn;
                }
            }
        }
    }

    /// Resolve a single OR-node check `mv` (`child_pos`) against `child_rem`:
    /// tries a fast node-budgeted unbounded `NoMate` probe first, then falls back to exact bounded `dfpn_and`.
    fn resolve_or_check_keep_cycle<P: PositionBackend>(
        &mut self,
        root_zkey: u64,
        root_att: MKey,
        child_pos: &P,
        child_rem: u16,
    ) -> NodeOutcome {
        self.or_stack.clear();
        self.or_stack.push(OrAnc {
            zkey: root_zkey,
            att_mkey: root_att,
        });
        self.cycle_disp_active = true;

        let outcome = if child_rem >= 8 {
            let budget = if child_rem >= 40 {
                65_536
            } else if child_rem >= 18 {
                16_384
            } else {
                4_096
            };
            self.probe_node_cap = Some(self.nodes.saturating_add(budget));
            self.probe_aborted = false;
            let probe = self.dfpn_and::<P, true>(child_pos, UNBOUNDED_REM_KEY, INF, INF);
            self.probe_node_cap = None;
            let was_aborted = self.probe_aborted;
            self.probe_aborted = false;

            if self.suspend {
                NodeOutcome::Unknown { pn: 1, dn: 1 }
            } else {
                match probe {
                    NodeOutcome::Disproven { .. } => probe,
                    NodeOutcome::Proven { ub, .. } if ub <= child_rem => probe,
                    _ if was_aborted
                        && (self
                            .local_cancel
                            .as_ref()
                            .is_some_and(|c| c.load(Ordering::Relaxed))
                            || self
                                .local_cancel2
                                .as_ref()
                                .is_some_and(|c| c.load(Ordering::Relaxed))) =>
                    {
                        NodeOutcome::Unknown { pn: 1, dn: 1 }
                    }
                    _ => self.dfpn_and::<P, false>(child_pos, child_rem, INF, INF),
                }
            }
        } else {
            self.dfpn_and::<P, false>(child_pos, child_rem, INF, INF)
        };

        self.cycle_disp_active = false;
        self.or_stack.clear();
        outcome
    }
}

#[cfg(not(target_arch = "wasm32"))]
struct OrChecksJob<P: PositionBackend> {
    pos: P,
    root_zkey: u64,
    root_att: MKey,
    child_rem: u16,
    todo: Vec<(Move, u8)>,
    next_idx: AtomicUsize,
    item_done: Vec<Arc<AtomicBool>>,
    item_disp: Vec<Mutex<Option<(MKey, MKey, u16)>>>,
    found_short_flag: Arc<AtomicBool>,
    found_short_val: Mutex<Option<(Move, u8, MKey, MKey, u16)>>,
    any_unknown: AtomicBool,
}

#[cfg(not(target_arch = "wasm32"))]
struct AndEvasionsJob<P: PositionBackend> {
    pos: P,
    child_rem: u16,
    todo: Vec<(Move, u8)>,
    next_idx: AtomicUsize,
    item_done: Vec<Arc<AtomicBool>>,
    item_prov: Vec<Mutex<Option<(MKey, MKey, u16)>>>,
    found_disp_flag: Arc<AtomicBool>,
    found_disp_val: Mutex<Option<(Move, u8, MKey, MKey, u16)>>,
    any_unknown: AtomicBool,
}

#[cfg(not(target_arch = "wasm32"))]
enum PoolJob<P: PositionBackend> {
    OrChecks(Arc<OrChecksJob<P>>),
    AndEvasions(Arc<AndEvasionsJob<P>>),
}

#[cfg(not(target_arch = "wasm32"))]
impl<P: PositionBackend> Clone for PoolJob<P> {
    fn clone(&self) -> Self {
        match self {
            Self::OrChecks(a) => Self::OrChecks(Arc::clone(a)),
            Self::AndEvasions(a) => Self::AndEvasions(Arc::clone(a)),
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
struct PoolShared<P: PositionBackend> {
    state: Mutex<PoolState<P>>,
    cv_start: Condvar,
    cv_done: Condvar,
}

#[cfg(not(target_arch = "wasm32"))]
struct PoolState<P: PositionBackend> {
    epoch: u64,
    job: Option<PoolJob<P>>,
    active_helpers: usize,
    shutdown: bool,
}

#[cfg(not(target_arch = "wasm32"))]
struct PersistentPool<P: PositionBackend> {
    shared: Arc<PoolShared<P>>,
    num_helpers: usize,
}

#[cfg(target_arch = "wasm32")]
struct PersistentPool<P: PositionBackend> {
    _marker: std::marker::PhantomData<P>,
}

pub struct ExactMinimaxSolver {
    bounds: ExactBoundTable,
    work: SharedWorkTable,
    #[cfg_attr(target_arch = "wasm32", allow(dead_code))]
    threads: usize,
    global_nodes: AtomicU64,
    base_nodes: u64,
    start: Instant,
    time_limit_secs: Option<f64>,
    node_limit: Option<u64>,
    abort_flag: Option<Arc<AtomicBool>>,
    progress_cb: Option<Arc<dyn Fn(u64) + Send + Sync>>,
    suspend: AtomicBool,
}

impl ExactMinimaxSolver {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        hash_mb: usize,
        threads: usize,
        base_nodes: u64,
        start: Instant,
        time_limit_secs: Option<f64>,
        node_limit: Option<u64>,
        abort_flag: Option<Arc<AtomicBool>>,
        progress_cb: Option<Arc<dyn Fn(u64) + Send + Sync>>,
    ) -> Self {
        let work_bytes = (hash_mb.clamp(8, 1024) * 1024 * 1024) / 4;
        Self {
            bounds: ExactBoundTable::new(hash_mb),
            work: SharedWorkTable::new_with_bytes(work_bytes),
            threads: threads.max(1),
            global_nodes: AtomicU64::new(base_nodes),
            base_nodes,
            start,
            time_limit_secs,
            node_limit,
            abort_flag,
            progress_cb,
            suspend: AtomicBool::new(false),
        }
    }

    fn make_worker<'a>(&'a self, worker_id: usize) -> ExactWorker<'a> {
        ExactWorker::new(
            &self.bounds,
            &self.work,
            worker_id,
            &self.global_nodes,
            self.start,
            self.time_limit_secs,
            self.node_limit,
            self.abort_flag.as_deref(),
            self.progress_cb.as_deref(),
        )
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn run_or_checks_job<P: PositionBackend>(
        &self,
        w: &mut ExactWorker<'_>,
        job: &OrChecksJob<P>,
    ) {
        let len = job.todo.len();
        w.cycle_disp.clear();

        // Phase A: dynamic work-stealing over unclaimed sibling checks.
        loop {
            if job.found_short_flag.load(Ordering::Relaxed) || self.is_suspended() {
                break;
            }
            let idx = job.next_idx.fetch_add(1, Ordering::Relaxed);
            if idx >= len {
                break;
            }
            if job.item_done[idx].load(Ordering::Relaxed) {
                continue;
            }
            self.exec_or_check_item(w, job, idx);
        }

        // Phase B: cooperative help on any remaining unfinished sibling check.
        let mut cursor = w.worker_id % len;
        loop {
            if job.found_short_flag.load(Ordering::Relaxed) || self.is_suspended() {
                break;
            }
            let mut target = None;
            for step in 0..len {
                let idx = (cursor + step) % len;
                if !job.item_done[idx].load(Ordering::Relaxed) {
                    target = Some(idx);
                    cursor = (idx + 1) % len;
                    break;
                }
            }
            let Some(idx) = target else {
                break;
            };
            self.exec_or_check_item(w, job, idx);
        }

        w.local_cancel = None;
        w.local_cancel2 = None;
        w.probe_aborted = false;
        w.flush_nodes();
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn exec_or_check_item<P: PositionBackend>(
        &self,
        w: &mut ExactWorker<'_>,
        job: &OrChecksJob<P>,
        idx: usize,
    ) {
        let (mv, cap_koma) = job.todo[idx];
        let child_pos = job.pos.move_forward(mv);
        w.local_cancel = Some(Arc::clone(&job.found_short_flag));
        w.local_cancel2 = Some(Arc::clone(&job.item_done[idx]));
        w.probe_aborted = false;
        let res = w.resolve_or_check_keep_cycle(
            job.root_zkey,
            job.root_att,
            &child_pos,
            job.child_rem,
        );
        match res {
            NodeOutcome::Proven {
                att_need,
                def_cap,
                ub,
            } => {
                job.found_short_flag.store(true, Ordering::Relaxed);
                job.item_done[idx].store(true, Ordering::Relaxed);
                let mut g = job.found_short_val.lock().unwrap();
                if g.is_none_or(|(_, _, _, _, bub)| ub < bub) {
                    *g = Some((mv, cap_koma, att_need, def_cap, ub));
                }
            }
            NodeOutcome::Disproven {
                att_cap,
                def_need,
                lb,
                ..
            } => {
                let mut g = job.item_disp[idx].lock().unwrap();
                if g.is_none() {
                    *g = Some((att_cap, def_need, lb));
                }
                job.item_done[idx].store(true, Ordering::Relaxed);
            }
            NodeOutcome::Unknown { .. } => {
                if w.suspend {
                    self.suspend.store(true, Ordering::Relaxed);
                    job.any_unknown.store(true, Ordering::Relaxed);
                }
            }
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn run_and_evasions_job<P: PositionBackend>(
        &self,
        w: &mut ExactWorker<'_>,
        job: &AndEvasionsJob<P>,
    ) {
        let len = job.todo.len();

        // Phase A: dynamic work-stealing over unclaimed defender evasions.
        loop {
            if job.found_disp_flag.load(Ordering::Relaxed) || self.is_suspended() {
                break;
            }
            let idx = job.next_idx.fetch_add(1, Ordering::Relaxed);
            if idx >= len {
                break;
            }
            if job.item_done[idx].load(Ordering::Relaxed) {
                continue;
            }
            self.exec_and_evasion_item(w, job, idx);
        }

        // Phase B: cooperative help on any remaining unfinished evasion.
        let mut cursor = w.worker_id % len;
        loop {
            if job.found_disp_flag.load(Ordering::Relaxed) || self.is_suspended() {
                break;
            }
            let mut target = None;
            for step in 0..len {
                let idx = (cursor + step) % len;
                if !job.item_done[idx].load(Ordering::Relaxed) {
                    target = Some(idx);
                    cursor = (idx + 1) % len;
                    break;
                }
            }
            let Some(idx) = target else {
                break;
            };
            self.exec_and_evasion_item(w, job, idx);
        }

        w.local_cancel = None;
        w.local_cancel2 = None;
        w.probe_aborted = false;
        w.flush_nodes();
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn exec_and_evasion_item<P: PositionBackend>(
        &self,
        w: &mut ExactWorker<'_>,
        job: &AndEvasionsJob<P>,
        idx: usize,
    ) {
        let (mv, cap_koma) = job.todo[idx];
        let child_pos = job.pos.move_forward(mv);
        w.or_stack.clear();
        w.local_cancel = Some(Arc::clone(&job.found_disp_flag));
        w.local_cancel2 = Some(Arc::clone(&job.item_done[idx]));
        w.probe_aborted = false;
        let res = w.dfpn_or::<P, false>(&child_pos, job.child_rem, INF, INF);
        w.or_stack.clear();
        match res {
            NodeOutcome::Disproven {
                att_cap,
                def_need,
                lb,
                ..
            } => {
                job.found_disp_flag.store(true, Ordering::Relaxed);
                job.item_done[idx].store(true, Ordering::Relaxed);
                let mut g = job.found_disp_val.lock().unwrap();
                if g.is_none_or(|(_, _, _, _, blb)| lb > blb) {
                    *g = Some((mv, cap_koma, att_cap, def_need, lb));
                }
            }
            NodeOutcome::Proven {
                att_need,
                def_cap,
                ub,
            } => {
                let mut g = job.item_prov[idx].lock().unwrap();
                if g.is_none() {
                    *g = Some((att_need, def_cap, ub));
                }
                job.item_done[idx].store(true, Ordering::Relaxed);
            }
            NodeOutcome::Unknown { .. } => {
                if w.suspend {
                    self.suspend.store(true, Ordering::Relaxed);
                    job.any_unknown.store(true, Ordering::Relaxed);
                }
            }
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    fn dispatch_pool_job<P: PositionBackend>(
        &self,
        pool: &PersistentPool<P>,
        main_w: &mut ExactWorker<'_>,
        job: PoolJob<P>,
    ) {
        {
            let mut st = pool.shared.state.lock().unwrap();
            st.epoch = st.epoch.wrapping_add(1);
            st.job = Some(job.clone());
            st.active_helpers = pool.num_helpers;
            pool.shared.cv_start.notify_all();
        }

        match &job {
            PoolJob::OrChecks(j) => self.run_or_checks_job(main_w, j),
            PoolJob::AndEvasions(j) => self.run_and_evasions_job(main_w, j),
        }

        let mut st = pool.shared.state.lock().unwrap();
        while st.active_helpers > 0 {
            st = pool.shared.cv_done.wait(st).unwrap();
        }
        st.job = None;
    }

    fn total_added_nodes(&self) -> u64 {
        self.global_nodes
            .load(Ordering::Relaxed)
            .saturating_sub(self.base_nodes)
    }

    fn is_suspended(&self) -> bool {
        self.suspend.load(Ordering::Relaxed)
    }

    fn prove_or_within<P: PositionBackend>(
        &self,
        main_w: &mut ExactWorker<'_>,
        pool: Option<&PersistentPool<P>>,
        pos: &P,
        max_ply: u16,
    ) -> Option<Result<u16, u16>> {
        debug_assert!(max_ply % 2 == 1);
        let tn = pos.turn();
        let ks = pos.key_state();
        let att_mkey = ks.mkey_for(tn);
        let def_mkey = ks.mkey_for(tn.flip());

        match self
            .bounds
            .lookup_both(ks.zkey, att_mkey, def_mkey, max_ply, max_ply)
        {
            BoundLookup::Proven(_, _, ub) => return Some(Ok(ub)),
            BoundLookup::Disproven(_, _, lb) => return Some(Err(lb)),
            BoundLookup::None => {}
        }

        // Parallel sibling check disproof + cooperative tail-check help via persistent pool
        #[cfg(not(target_arch = "wasm32"))]
        if let Some(pool) = pool {
            if max_ply >= 9 {
                let mut checks = main_w.acquire_items();
                pos.generate_check_fast(&mut checks);
                main_w.nodes += 1;
                if checks.is_empty() {
                    main_w.release_items(checks);
                    let ac = restrict_att_cap_for_absent_checks(pos, att_mkey, HAND_UNLIMITED);
                    self.bounds
                        .insert_disproven(ks.zkey, ac, MKey::EMPTY, u16::MAX);
                    return Some(Err(u16::MAX));
                }

                let child_rem = max_ply - 1;
                let mut min_lb = u16::MAX;
                let mut agg_att_cap = HAND_UNLIMITED;
                let mut agg_def_need = MKey::EMPTY;
                let mut todo: Vec<(Move, u8)> = Vec::new();

                for item in &checks {
                    let mv = item.head_move();
                    let cks = pos.key_forward_item(item);
                    let c_att = cks.mkey_for(tn);
                    let c_def = cks.mkey_for(tn.flip());
                    match self
                        .bounds
                        .lookup_both(cks.zkey, c_att, c_def, child_rem, child_rem)
                    {
                        BoundLookup::Proven(can, cdc, cub) => {
                            let (an, dc) =
                                ExactWorker::or_proof_bounds(mv, item.cap_koma, can, cdc);
                            let ub = cub.saturating_add(1).min(MAX_FINITE_UB);
                            main_w.release_items(checks);
                            self.bounds.insert_proven(ks.zkey, an, dc, ub, mv);
                            return Some(Ok(ub));
                        }
                        BoundLookup::Disproven(cac, cdn, clb) => {
                            min_lb = min_lb.min(clb);
                            agg_att_cap = agg_att_cap
                                .min(ExactWorker::or_disproof_att_cap(mv, item.cap_koma, cac));
                            agg_def_need = agg_def_need.max(cdn);
                            continue;
                        }
                        BoundLookup::None => {}
                    }
                    todo.push((mv, item.cap_koma));
                }
                main_w.release_items(checks);

                if todo.is_empty() {
                    let final_ac = restrict_att_cap_for_absent_checks(pos, att_mkey, agg_att_cap);
                    let lb = min_lb.saturating_add(1).max(max_ply);
                    self.bounds
                        .insert_disproven(ks.zkey, final_ac, agg_def_need, lb);
                    return Some(Err(lb));
                }

                let n_todo = todo.len();
                let mut item_done = Vec::with_capacity(n_todo);
                let mut item_disp = Vec::with_capacity(n_todo);
                for _ in 0..n_todo {
                    item_done.push(Arc::new(AtomicBool::new(false)));
                    item_disp.push(Mutex::new(None));
                }
                let job = Arc::new(OrChecksJob {
                    pos: pos.clone(),
                    root_zkey: ks.zkey,
                    root_att: att_mkey,
                    child_rem,
                    todo,
                    next_idx: AtomicUsize::new(0),
                    item_done,
                    item_disp,
                    found_short_flag: Arc::new(AtomicBool::new(false)),
                    found_short_val: Mutex::new(None),
                    any_unknown: AtomicBool::new(false),
                });
                self.dispatch_pool_job(pool, main_w, PoolJob::OrChecks(Arc::clone(&job)));

                if let Some((mv, cap_koma, can, cdc, cub)) = *job.found_short_val.lock().unwrap() {
                    let (an, dc) = ExactWorker::or_proof_bounds(mv, cap_koma, can, cdc);
                    let ub = cub.saturating_add(1).min(MAX_FINITE_UB);
                    self.bounds.insert_proven(ks.zkey, an, dc, ub, mv);
                    return Some(Ok(ub));
                }
                if self.is_suspended() || job.any_unknown.load(Ordering::Relaxed) {
                    return None;
                }
                for (i, &(mv, cap_koma)) in job.todo.iter().enumerate() {
                    let Some((cac, cdn, clb)) = *job.item_disp[i].lock().unwrap() else {
                        return None;
                    };
                    min_lb = min_lb.min(clb);
                    agg_att_cap =
                        agg_att_cap.min(ExactWorker::or_disproof_att_cap(mv, cap_koma, cac));
                    agg_def_need = agg_def_need.max(cdn);
                }
                let final_ac = restrict_att_cap_for_absent_checks(pos, att_mkey, agg_att_cap);
                let lb = min_lb.saturating_add(1).max(max_ply);
                self.bounds
                    .insert_disproven(ks.zkey, final_ac, agg_def_need, lb);
                return Some(Err(lb));
            }
        }
        #[cfg(target_arch = "wasm32")]
        let _ = pool;

        // Single-threaded path (with node-budgeted unbounded OR probe for `max_ply >= 9`)
        if max_ply >= 9 {
            let mut checks = main_w.acquire_items();
            pos.generate_check_fast(&mut checks);
            main_w.nodes += 1;
            if checks.is_empty() {
                main_w.release_items(checks);
                let ac = restrict_att_cap_for_absent_checks(pos, att_mkey, HAND_UNLIMITED);
                self.bounds
                    .insert_disproven(ks.zkey, ac, MKey::EMPTY, u16::MAX);
                return Some(Err(u16::MAX));
            }
            let child_rem = max_ply - 1;
            let mut found_short: Option<(Move, u8, MKey, MKey, u16)> = None;
            let mut min_lb = u16::MAX;
            let mut agg_att_cap = HAND_UNLIMITED;
            let mut agg_def_need = MKey::EMPTY;
            let mut all_disproven = true;

            main_w.cycle_disp.clear();
            for item in &checks {
                if main_w.suspend {
                    all_disproven = false;
                    break;
                }
                let mv = item.head_move();
                let cks = pos.key_forward_item(item);
                let c_att = cks.mkey_for(tn);
                let c_def = cks.mkey_for(tn.flip());
                if let Some((can, cdc, cub, _)) =
                    self.bounds
                        .lookup_proven(cks.zkey, c_att, c_def, child_rem)
                {
                    found_short = Some((mv, item.cap_koma, can, cdc, cub));
                    break;
                }
                if let Some((cac, cdn, clb)) =
                    self.bounds
                        .lookup_disproven(cks.zkey, c_att, c_def, child_rem)
                {
                    min_lb = min_lb.min(clb);
                    agg_att_cap =
                        agg_att_cap.min(ExactWorker::or_disproof_att_cap(mv, item.cap_koma, cac));
                    agg_def_need = agg_def_need.max(cdn);
                    continue;
                }
                let child_pos = pos.move_forward(mv);
                match main_w.resolve_or_check_keep_cycle(ks.zkey, att_mkey, &child_pos, child_rem) {
                    NodeOutcome::Proven {
                        att_need: can,
                        def_cap: cdc,
                        ub: cub,
                    } if cub <= child_rem => {
                        found_short = Some((mv, item.cap_koma, can, cdc, cub));
                        break;
                    }
                    NodeOutcome::Disproven {
                        att_cap: cac,
                        def_need: cdn,
                        lb: clb,
                        ..
                    } => {
                        min_lb = min_lb.min(clb);
                        agg_att_cap = agg_att_cap
                            .min(ExactWorker::or_disproof_att_cap(mv, item.cap_koma, cac));
                        agg_def_need = agg_def_need.max(cdn);
                    }
                    _ => {
                        all_disproven = false;
                        break;
                    }
                }
            }
            main_w.release_items(checks);

            if let Some((mv, cap_koma, can, cdc, cub)) = found_short {
                let (an, dc) = ExactWorker::or_proof_bounds(mv, cap_koma, can, cdc);
                let ub = cub.saturating_add(1).min(MAX_FINITE_UB);
                self.bounds.insert_proven(ks.zkey, an, dc, ub, mv);
                return Some(Ok(ub));
            }
            if main_w.suspend {
                self.suspend.store(true, Ordering::Relaxed);
                return None;
            }
            if all_disproven {
                let final_ac = restrict_att_cap_for_absent_checks(pos, att_mkey, agg_att_cap);
                let lb = min_lb.saturating_add(1).max(max_ply);
                self.bounds
                    .insert_disproven(ks.zkey, final_ac, agg_def_need, lb);
                return Some(Err(lb));
            }
        }

        match main_w.dfpn_or::<P, false>(pos, max_ply, INF, INF) {
            NodeOutcome::Proven { ub, .. } => Some(Ok(ub)),
            NodeOutcome::Disproven { lb, .. } => Some(Err(lb)),
            NodeOutcome::Unknown { .. } => {
                if main_w.suspend {
                    self.suspend.store(true, Ordering::Relaxed);
                }
                None
            }
        }
    }

    fn prove_and_within<P: PositionBackend>(
        &self,
        main_w: &mut ExactWorker<'_>,
        pool: Option<&PersistentPool<P>>,
        pos: &P,
        max_ply: u16,
    ) -> Option<Result<u16, u16>> {
        debug_assert!(max_ply.is_multiple_of(2));
        debug_assert!(main_w.or_stack.is_empty());

        let def_tn = pos.turn();
        let att_tn = def_tn.flip();
        let ks = pos.key_state();
        match self.bounds.lookup_both(
            ks.zkey,
            ks.mkey_for(att_tn),
            ks.mkey_for(def_tn),
            max_ply,
            max_ply,
        ) {
            BoundLookup::Proven(_, _, ub) => return Some(Ok(ub)),
            BoundLookup::Disproven(_, _, lb) => return Some(Err(lb)),
            BoundLookup::None => {}
        }

        #[cfg(not(target_arch = "wasm32"))]
        if let Some(pool) = pool {
            if max_ply >= 10 {
                let mut evasions = main_w.acquire_items();
                pos.generate_evasion_simple_fast(&mut evasions);
                main_w.nodes += 1;
                if evasions.is_empty() {
                    main_w.release_items(evasions);
                    let dc = restrict_def_cap_for_absent_drops(
                        pos,
                        ks.mkey_for(def_tn),
                        HAND_UNLIMITED,
                    );
                    self.bounds
                        .insert_proven(ks.zkey, MKey::EMPTY, dc, 0, Move::default());
                    return Some(Ok(0));
                }
                pos.default_score_and_moves(&mut evasions);
                // Sort evasions by smallest base dn first (king escapes / likely disproofs first).
                evasions.sort_unstable_by_key(|it| it.tdata.dn);

                let child_rem = max_ply - 1;
                let mut agg_att_need = MKey::EMPTY;
                let mut agg_def_cap = HAND_UNLIMITED;
                let mut max_ub: u16 = 0;
                let mut best_def_mv = Move::default();
                let mut todo: Vec<(Move, u8)> = Vec::new();

                for item in &evasions {
                    for mv in item.all_moves() {
                        let cap_koma = if mv.is_drop() {
                            0
                        } else {
                            pos.board_at(mv.dest())
                        };
                        let cks = pos.key_forward(mv);
                        let c_att = cks.mkey_for(att_tn);
                        let c_def = cks.mkey_for(def_tn);
                        match self
                            .bounds
                            .lookup_both(cks.zkey, c_att, c_def, child_rem, child_rem)
                        {
                            BoundLookup::Disproven(cac, cdn, clb) => {
                                let (ac, dn) =
                                    ExactWorker::and_disproof_bounds(mv, cap_koma, cac, cdn);
                                let lb = clb.saturating_add(1).max(max_ply);
                                main_w.release_items(evasions);
                                self.bounds.insert_disproven(ks.zkey, ac, dn, lb);
                                return Some(Err(lb));
                            }
                            BoundLookup::Proven(can, cdc, cub) => {
                                agg_att_need = agg_att_need.max(can);
                                agg_def_cap = agg_def_cap
                                    .min(ExactWorker::and_proof_def_cap(mv, cap_koma, cdc));
                                if cub >= max_ub {
                                    max_ub = cub;
                                    best_def_mv = mv;
                                }
                                continue;
                            }
                            BoundLookup::None => {}
                        }
                        todo.push((mv, cap_koma));
                    }
                }
                main_w.release_items(evasions);

                if todo.is_empty() {
                    let final_dc = restrict_def_cap_for_absent_drops(
                        pos,
                        ks.mkey_for(def_tn),
                        agg_def_cap,
                    );
                    let ub = max_ub.saturating_add(1).min(MAX_FINITE_UB);
                    self.bounds
                        .insert_proven(ks.zkey, agg_att_need, final_dc, ub, best_def_mv);
                    return Some(Ok(ub));
                }

                let n_todo = todo.len();
                let mut item_done = Vec::with_capacity(n_todo);
                let mut item_prov = Vec::with_capacity(n_todo);
                for _ in 0..n_todo {
                    item_done.push(Arc::new(AtomicBool::new(false)));
                    item_prov.push(Mutex::new(None));
                }
                let job = Arc::new(AndEvasionsJob {
                    pos: pos.clone(),
                    child_rem,
                    todo,
                    next_idx: AtomicUsize::new(0),
                    item_done,
                    item_prov,
                    found_disp_flag: Arc::new(AtomicBool::new(false)),
                    found_disp_val: Mutex::new(None),
                    any_unknown: AtomicBool::new(false),
                });
                self.dispatch_pool_job(pool, main_w, PoolJob::AndEvasions(Arc::clone(&job)));

                if let Some((mv, cap_koma, cac, cdn, clb)) = *job.found_disp_val.lock().unwrap() {
                    let (ac, dn) = ExactWorker::and_disproof_bounds(mv, cap_koma, cac, cdn);
                    let lb = clb.saturating_add(1).max(max_ply);
                    self.bounds.insert_disproven(ks.zkey, ac, dn, lb);
                    return Some(Err(lb));
                }
                if self.is_suspended() || job.any_unknown.load(Ordering::Relaxed) {
                    return None;
                }
                for (i, &(mv, cap_koma)) in job.todo.iter().enumerate() {
                    let Some((can, cdc, cub)) = *job.item_prov[i].lock().unwrap() else {
                        return None;
                    };
                    agg_att_need = agg_att_need.max(can);
                    agg_def_cap =
                        agg_def_cap.min(ExactWorker::and_proof_def_cap(mv, cap_koma, cdc));
                    if cub >= max_ub {
                        max_ub = cub;
                        best_def_mv = mv;
                    }
                }
                let final_dc =
                    restrict_def_cap_for_absent_drops(pos, ks.mkey_for(def_tn), agg_def_cap);
                let ub = max_ub.saturating_add(1).min(MAX_FINITE_UB);
                self.bounds
                    .insert_proven(ks.zkey, agg_att_need, final_dc, ub, best_def_mv);
                return Some(Ok(ub));
            }
        }
        #[cfg(target_arch = "wasm32")]
        let _ = pool;

        match main_w.dfpn_and::<P, false>(pos, max_ply, INF, INF) {
            NodeOutcome::Proven { ub, .. } => Some(Ok(ub)),
            NodeOutcome::Disproven { lb, .. } => Some(Err(lb)),
            NodeOutcome::Unknown { .. } => {
                if main_w.suspend {
                    self.suspend.store(true, Ordering::Relaxed);
                }
                None
            }
        }
    }

    fn certify_or_node<P: PositionBackend>(
        &self,
        main_w: &mut ExactWorker<'_>,
        pool: Option<&PersistentPool<P>>,
        pos: &P,
        initial_ub: u16,
    ) -> Option<u16> {
        let tn = pos.turn();
        let ks = pos.key_state();
        let att_mkey = ks.mkey_for(tn);
        let def_mkey = ks.mkey_for(tn.flip());

        match main_w.find_complete_1ply_or_disproof(pos, att_mkey) {
            Ok(mv) => {
                let (an, dc) = main_w.one_ply_bounds(pos, mv, def_mkey);
                self.bounds.insert_proven(ks.zkey, an, dc, 1, mv);
                return Some(1);
            }
            Err((ac, dn)) => {
                self.bounds.insert_disproven(ks.zkey, ac, dn, 1);
            }
        }

        let ub = if initial_ub < 3 {
            3
        } else if initial_ub.is_multiple_of(2) {
            initial_ub.saturating_add(1)
        } else {
            initial_ub
        };

        let (mut lo, mut hi) = if ub == 3 {
            let mut cur_lo = 3u16;
            let mut cur_hi = 3u16;
            loop {
                match self.prove_or_within(main_w, pool, pos, cur_hi)? {
                    Ok(actual_ub) => {
                        let h = actual_ub.max(cur_lo);
                        break (cur_lo, if h % 2 == 1 { h } else { h + 1 });
                    }
                    Err(new_lb) => {
                        if new_lb == u16::MAX {
                            return None;
                        }
                        cur_lo = (new_lb.saturating_add(1) | 1).max(cur_hi + 2);
                        cur_hi = cur_lo.saturating_mul(2).saturating_add(1).min(7999);
                        if cur_hi < cur_lo {
                            return None;
                        }
                    }
                }
            }
        } else {
            match self.prove_or_within(main_w, pool, pos, ub - 2)? {
                Ok(actual_ub) => {
                    let h = if actual_ub % 2 == 1 {
                        actual_ub
                    } else {
                        actual_ub.saturating_sub(1)
                    }
                    .max(3);
                    (3u16, h)
                }
                Err(lb) => {
                    if lb == u16::MAX {
                        return None;
                    }
                    let mut cur_lo = (lb.saturating_add(1) | 1).max(ub);
                    let mut cur_hi = cur_lo;
                    loop {
                        match self.prove_or_within(main_w, pool, pos, cur_hi)? {
                            Ok(actual_ub) => {
                                let h = actual_ub.max(cur_lo);
                                break (cur_lo, if h % 2 == 1 { h } else { h + 1 });
                            }
                            Err(new_lb) => {
                                if new_lb == u16::MAX {
                                    return None;
                                }
                                cur_lo = (new_lb.saturating_add(1) | 1).max(cur_hi + 2);
                                cur_hi = cur_lo.saturating_mul(2).saturating_add(1).min(7999);
                                if cur_hi < cur_lo {
                                    return None;
                                }
                            }
                        }
                    }
                }
            }
        };

        while lo < hi {
            let mid_half = (lo + hi) / 2;
            let mid = if mid_half % 2 == 1 {
                mid_half
            } else {
                mid_half - 1
            };
            match self.prove_or_within(main_w, pool, pos, mid)? {
                Ok(actual_ub) => {
                    let h = actual_ub.min(mid);
                    hi = if h % 2 == 1 { h } else { h.saturating_sub(1) }.max(lo);
                }
                Err(lb) => {
                    if lb == u16::MAX {
                        return None;
                    }
                    lo = (lb.saturating_add(1) | 1).max(mid + 2).min(hi);
                }
            }
        }

        Some(hi)
    }

    fn certify_and_node<P: PositionBackend>(
        &self,
        main_w: &mut ExactWorker<'_>,
        pool: Option<&PersistentPool<P>>,
        pos: &P,
        min_even: u16,
    ) -> Option<u16> {
        let base_even = if min_even == 0 {
            2
        } else if min_even % 2 == 1 {
            min_even + 1
        } else {
            min_even
        };

        let mut lo_even = match self.prove_and_within(main_w, pool, pos, base_even - 2)? {
            Ok(actual_ub) => {
                let mut l = 0u16;
                let mut h = if actual_ub.is_multiple_of(2) {
                    actual_ub
                } else {
                    actual_ub + 1
                };
                while l < h {
                    let mid = ((l + h) / 2) & !1;
                    match self.prove_and_within(main_w, pool, pos, mid)? {
                        Ok(u) => {
                            h = if u.is_multiple_of(2) { u } else { u + 1 }.min(mid);
                        }
                        Err(lb) => {
                            if lb == u16::MAX {
                                return None;
                            }
                            l = ((lb.saturating_add(2)) & !1).max(mid + 2).min(h);
                        }
                    }
                }
                return Some(h);
            }
            Err(lb) => {
                if lb == u16::MAX {
                    return None;
                }
                ((lb.saturating_add(2)) & !1).max(base_even)
            }
        };

        let mut hi_even = lo_even;
        loop {
            match self.prove_and_within(main_w, pool, pos, hi_even)? {
                Ok(actual_ub) => {
                    let h = if actual_ub.is_multiple_of(2) {
                        actual_ub
                    } else {
                        actual_ub + 1
                    };
                    hi_even = h.max(lo_even);
                    break;
                }
                Err(lb) => {
                    if lb == u16::MAX {
                        return None;
                    }
                    lo_even = ((lb.saturating_add(2)) & !1).max(hi_even + 2);
                    hi_even = (lo_even.saturating_add(16) & !1).min(7998);
                    if hi_even < lo_even {
                        return None;
                    }
                }
            }
        }

        while lo_even < hi_even {
            let mid = ((lo_even + hi_even) / 2) & !1;
            match self.prove_and_within(main_w, pool, pos, mid)? {
                Ok(u) => {
                    let h = if u.is_multiple_of(2) { u } else { u + 1 };
                    hi_even = h.min(mid).max(lo_even);
                }
                Err(lb) => {
                    if lb == u16::MAX {
                        return None;
                    }
                    lo_even = ((lb.saturating_add(2)) & !1).max(mid + 2).min(hi_even);
                }
            }
        }

        Some(hi_even)
    }

    fn certify_along_pv_spine<P: PositionBackend>(
        &self,
        main_w: &mut ExactWorker<'_>,
        pool: Option<&PersistentPool<P>>,
        root: &P,
        hint_pv: &[Move],
    ) -> Option<u16> {
        if hint_pv.is_empty() || hint_pv.len().is_multiple_of(2) {
            return None;
        }
        let mut spine: Vec<P> = Vec::with_capacity(hint_pv.len() + 1);
        let mut cur = root.clone();
        spine.push(cur.clone());
        for &mv in hint_pv {
            cur = cur.move_forward(mv);
            spine.push(cur.clone());
        }

        let mut term_ev = main_w.acquire_items();
        spine.last()?.generate_evasion_simple_fast(&mut term_ev);
        let is_term_mate = term_ev.is_empty();
        main_w.release_items(term_ev);
        if !is_term_mate {
            return None;
        }

        let att_tn = root.turn();
        let def_tn = att_tn.flip();
        {
            let last = spine.last()?;
            let ks = last.key_state();
            let dc = restrict_def_cap_for_absent_drops(last, ks.mkey_for(def_tn), HAND_UNLIMITED);
            self.bounds
                .insert_proven(ks.zkey, MKey::EMPTY, dc, 0, Move::default());
        }

        let mut next_val: u16 = 0;
        for k in (0..hint_pv.len()).rev() {
            if main_w.suspend || self.is_suspended() {
                return None;
            }
            let pos_k = &spine[k];
            let ks = pos_k.key_state();
            let att_mkey = ks.mkey_for(att_tn);
            let def_mkey = ks.mkey_for(def_tn);

            if k % 2 == 0 {
                let ub_hint = self
                    .bounds
                    .lookup_any_proven_ub(ks.zkey, att_mkey, def_mkey)
                    .map_or(next_val.saturating_add(1), |u| u.min(next_val.saturating_add(1)));
                next_val = self.certify_or_node(main_w, pool, pos_k, ub_hint)?;
            } else {
                next_val = self.certify_and_node(main_w, pool, pos_k, next_val.saturating_add(1))?;
            }
        }

        Some(next_val)
    }

    fn extract_exact_pv<P: PositionBackend>(
        &self,
        main_w: &mut ExactWorker<'_>,
        root: &P,
        opt_ply: u16,
    ) -> Option<Vec<Move>> {
        let mut pv = Vec::with_capacity(opt_ply as usize);
        let mut cur = root.clone();
        let mut rem = opt_ply;
        let att_tn = root.turn();
        let def_tn = att_tn.flip();

        while rem > 0 {
            if main_w.suspend || self.is_suspended() {
                return None;
            }
            if rem % 2 == 1 {
                if rem == 1 {
                    let mv = main_w.find_complete_1ply_mate(&cur)?;
                    pv.push(mv);
                    return Some(pv);
                }
                let ks = cur.key_state();
                let att_mkey = ks.mkey_for(att_tn);
                let def_mkey = ks.mkey_for(def_tn);
                let mut chosen: Option<Move> = None;

                if let Some((_, _, ub, hint_mv)) =
                    self.bounds.lookup_proven(ks.zkey, att_mkey, def_mkey, rem)
                {
                    if ub <= rem && hint_mv != Move::default() {
                        let next = cur.move_forward(hint_mv);
                        let nks = next.key_state();
                        if self
                            .bounds
                            .lookup_proven(
                                nks.zkey,
                                nks.mkey_for(att_tn),
                                nks.mkey_for(def_tn),
                                rem - 1,
                            )
                            .is_some()
                        {
                            chosen = Some(hint_mv);
                        }
                    }
                }

                if chosen.is_none() {
                    let mut checks = main_w.acquire_items();
                    cur.generate_check_fast(&mut checks);
                    for item in &checks {
                        let mv = item.head_move();
                        let cks = cur.key_forward_item(item);
                        if self
                            .bounds
                            .lookup_proven(
                                cks.zkey,
                                cks.mkey_for(att_tn),
                                cks.mkey_for(def_tn),
                                rem - 1,
                            )
                            .is_some()
                        {
                            chosen = Some(mv);
                            break;
                        }
                    }
                    if chosen.is_none() {
                        for item in &checks {
                            let mv = item.head_move();
                            let child = cur.move_forward(mv);
                            match main_w.dfpn_and::<P, false>(&child, rem - 1, INF, INF) {
                                NodeOutcome::Proven { .. } => {
                                    chosen = Some(mv);
                                    break;
                                }
                                NodeOutcome::Disproven { .. } => {}
                                NodeOutcome::Unknown { .. } => {
                                    main_w.release_items(checks);
                                    return None;
                                }
                            }
                        }
                    }
                    main_w.release_items(checks);
                }

                let mv = chosen?;
                pv.push(mv);
                cur = cur.move_forward(mv);
                rem -= 1;
            } else {
                let mut evasions = main_w.acquire_items();
                cur.generate_evasion_simple_fast(&mut evasions);
                let mut chosen: Option<Move> = None;

                if rem == 2 {
                    if let Some(first) = evasions.first() {
                        chosen = Some(first.head_move());
                    }
                } else {
                    let disproof_rem = rem - 3;

                    'outer: for item in &evasions {
                        for mv in item.all_moves() {
                            let cks = cur.key_forward(mv);
                            if self
                                .bounds
                                .lookup_disproven(
                                    cks.zkey,
                                    cks.mkey_for(att_tn),
                                    cks.mkey_for(def_tn),
                                    disproof_rem,
                                )
                                .is_some()
                            {
                                chosen = Some(mv);
                                break 'outer;
                            }
                        }
                    }

                    if chosen.is_none() {
                        'outer2: for item in &evasions {
                            for mv in item.all_moves() {
                                let child = cur.move_forward(mv);
                                match main_w.dfpn_or::<P, false>(&child, disproof_rem, INF, INF) {
                                    NodeOutcome::Disproven { .. } => {
                                        chosen = Some(mv);
                                        break 'outer2;
                                    }
                                    NodeOutcome::Proven { .. } => {}
                                    NodeOutcome::Unknown { .. } => {
                                        main_w.release_items(evasions);
                                        return None;
                                    }
                                }
                            }
                        }
                    }
                }
                main_w.release_items(evasions);

                let mv = chosen?;
                pv.push(mv);
                cur = cur.move_forward(mv);
                rem -= 1;
            }
        }

        Some(pv)
    }

    pub(crate) fn solve_exact_with_dag<P: PositionBackend>(
        &mut self,
        root: &P,
        initial_ub: u16,
        hint_pv: &[Move],
        hint_dag: Option<&SimpleDag>,
    ) -> ExactMinimaxOutcome {
        let mut main_w = self.make_worker(0);

        if let Some(mv) = main_w.find_complete_1ply_mate(root) {
            main_w.flush_nodes();
            return ExactMinimaxOutcome::Mate {
                steps: 1,
                pv: vec![mv],
                nodes: self.total_added_nodes(),
            };
        }

        let mut ub = initial_ub;
        if let Some(dag) = hint_dag {
            if let Some((_, _, dag_ub)) = main_w.import_dag_or(root, dag) {
                ub = ub.min(dag_ub);
            }
            if main_w.suspend || self.is_suspended() {
                main_w.flush_nodes();
                return ExactMinimaxOutcome::Suspended {
                    nodes: self.total_added_nodes(),
                };
            }
        }

        let run_body = |main_w: &mut ExactWorker<'_>, pool: Option<&PersistentPool<P>>| {
            let opt_steps =
                if let Some(s) = self.certify_along_pv_spine(main_w, pool, root, hint_pv) {
                    s
                } else {
                    if main_w.suspend || self.is_suspended() {
                        return None;
                    }
                    self.certify_or_node(main_w, pool, root, ub)?
                };
            let pv = self.extract_exact_pv(main_w, root, opt_steps)?;
            Some((opt_steps, pv))
        };

        #[cfg(not(target_arch = "wasm32"))]
        let solved = if self.threads > 1 {
            let num_helpers = self.threads - 1;
            let shared = Arc::new(PoolShared {
                state: Mutex::new(PoolState {
                    epoch: 0,
                    job: None,
                    active_helpers: 0,
                    shutdown: false,
                }),
                cv_start: Condvar::new(),
                cv_done: Condvar::new(),
            });
            let pool = PersistentPool {
                shared: Arc::clone(&shared),
                num_helpers,
            };
            let stack_sz = if ub >= 128 || hint_pv.len() >= 128 {
                48 * 1024 * 1024
            } else {
                12 * 1024 * 1024
            };
            let this: &ExactMinimaxSolver = self;
            std::thread::scope(|s| {
                for hid in 0..num_helpers {
                    let sh = Arc::clone(&shared);
                    let _ = std::thread::Builder::new()
                        .stack_size(stack_sz)
                        .spawn_scoped(s, move || {
                            let mut w = this.make_worker(hid + 1);
                            let mut last_epoch = 0u64;
                            loop {
                                let job = {
                                    let mut st = sh.state.lock().unwrap();
                                    while st.epoch == last_epoch && !st.shutdown {
                                        st = sh.cv_start.wait(st).unwrap();
                                    }
                                    if st.shutdown {
                                        break;
                                    }
                                    last_epoch = st.epoch;
                                    st.job.clone().unwrap()
                                };
                                match &job {
                                    PoolJob::OrChecks(j) => this.run_or_checks_job(&mut w, j),
                                    PoolJob::AndEvasions(j) => {
                                        this.run_and_evasions_job(&mut w, j)
                                    }
                                }
                                let mut st = sh.state.lock().unwrap();
                                st.active_helpers -= 1;
                                if st.active_helpers == 0 {
                                    sh.cv_done.notify_one();
                                }
                            }
                            w.flush_nodes();
                        });
                }

                let res = run_body(&mut main_w, Some(&pool));

                {
                    let mut st = shared.state.lock().unwrap();
                    st.shutdown = true;
                    shared.cv_start.notify_all();
                }
                res
            })
        } else {
            run_body(&mut main_w, None)
        };

        #[cfg(target_arch = "wasm32")]
        let solved = run_body(&mut main_w, None);

        main_w.flush_nodes();
        match solved {
            Some((opt_steps, pv)) => ExactMinimaxOutcome::Mate {
                steps: opt_steps,
                pv,
                nodes: self.total_added_nodes(),
            },
            None => ExactMinimaxOutcome::Suspended {
                nodes: self.total_added_nodes(),
            },
        }
    }

    pub fn solve_exact<P: PositionBackend>(
        &mut self,
        root: &P,
        initial_ub: u16,
    ) -> ExactMinimaxOutcome {
        self.solve_exact_with_dag(root, initial_ub, &[], None)
    }
}
