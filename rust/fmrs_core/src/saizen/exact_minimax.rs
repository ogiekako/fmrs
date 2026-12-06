//! Exact minimax shortest-mate (`最善詰`) solver using depth-bounded df-pn
//! with sound hand-dominance transposition tables.
//!
//! Rules of 最善詰:
//! - Attacker (Sente) minimizes plies to checkmate; Defender (Gote) maximizes plies (or escapes = ∞).
//! - Both surplus attacker pieces (`駒余り`) and futile interpositions (`無駄合`) are allowed.
//! - Continuous checks are mandatory; pawn-drop mate (`打ち歩詰め`) is illegal;
//!   perpetual check / unescaped cycles are non-mate (`∞`); all off-board pieces are in defender's hand.
//!
//! Under these rules, the exact minimax mate length `V*(B, H)` is strictly monotone
//! non-increasing in attacker hand `H`:
//!   `H1 <= H2  ==>  V*(B, H1) >= V*(B, H2)`
//! (including uchifuzume, because pawn-drop legality depends only on the board `B`, not on hands).
//!
//! Therefore:
//! - A proof `V*(B, H_p) <= ub` is valid for any `(B, H, rem)` with `H >= H_p` and `rem >= ub`.
//! - A disproof `V*(B, H_d) > lb` is valid for any `(B, H, rem)` with `H <= H_d` and `rem <= lb`.

use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc,
};

use crate::saizen::{
    backend::PositionBackend,
    time::Instant,
    types::{MKey, Move, MvItem},
};

const INF: u32 = 1 << 28;
const MAX_BUCKET_ENTRIES: usize = 8;

#[derive(Copy, Clone, Debug)]
struct ProvenEntry {
    zkey: u64,
    mkey: MKey,
    ub: u16,
    best_mv: Move,
}

#[derive(Copy, Clone, Debug)]
struct DisprovenEntry {
    zkey: u64,
    mkey: MKey,
    lb: u16,
}

#[derive(Default)]
struct BoundBucket {
    proven: [Option<ProvenEntry>; MAX_BUCKET_ENTRIES],
    proven_next: usize,
    disproven: [Option<DisprovenEntry>; MAX_BUCKET_ENTRIES],
    disproven_next: usize,
}

/// Persistent exact bound table storing proven upper bounds (`V* <= ub`)
/// and disproven lower bounds (`V* > lb`) with sound hand-dominance lookup.
struct ExactBoundTable {
    buckets: Vec<BoundBucket>,
    mask: usize,
}

impl ExactBoundTable {
    fn new(hash_mb: usize) -> Self {
        // Each bucket is ~280 bytes; allocate ~1/4 of hash_mb (clamped to sane bounds).
        let target_bytes = (hash_mb.clamp(4, 512) * 1024 * 1024) / 4;
        let est_buckets = (target_bytes / std::mem::size_of::<BoundBucket>()).max(1024);
        let n_buckets = est_buckets.next_power_of_two().min(1 << 20);
        let mut buckets = Vec::with_capacity(n_buckets);
        buckets.resize_with(n_buckets, BoundBucket::default);
        Self {
            buckets,
            mask: n_buckets - 1,
        }
    }

    #[inline(always)]
    fn bucket_idx(&self, zkey: u64) -> usize {
        (zkey as usize) & self.mask
    }

    /// Returns `(proof_mkey, ub, best_mv)` if `(zkey, att_mkey)` is proven `V* <= rem`.
    #[inline]
    fn lookup_proven(&self, zkey: u64, att_mkey: MKey, rem: u16) -> Option<(MKey, u16, Move)> {
        let b = &self.buckets[self.bucket_idx(zkey)];
        let mut best: Option<(MKey, u16, Move)> = None;
        for slot in &b.proven {
            let Some(e) = *slot else { continue };
            if e.zkey == zkey
                && e.ub <= rem
                && att_mkey.ge_all(e.mkey)
                && best.is_none_or(|(_, bub, _)| e.ub < bub)
            {
                best = Some((e.mkey, e.ub, e.best_mv));
            }
        }
        best
    }

    /// Returns `lb` if `(zkey, att_mkey)` is disproven `V* > rem` (i.e. `lb >= rem`).
    #[inline]
    fn lookup_disproven(&self, zkey: u64, att_mkey: MKey, rem: u16) -> Option<u16> {
        let b = &self.buckets[self.bucket_idx(zkey)];
        let mut best_lb: Option<u16> = None;
        for slot in &b.disproven {
            let Some(e) = *slot else { continue };
            if e.zkey == zkey
                && e.lb >= rem
                && e.mkey.ge_all(att_mkey)
                && best_lb.is_none_or(|b| e.lb > b)
            {
                best_lb = Some(e.lb);
            }
        }
        best_lb
    }

    fn insert_proven(&mut self, zkey: u64, mkey: MKey, ub: u16, best_mv: Move) {
        let idx = self.bucket_idx(zkey);
        let b = &mut self.buckets[idx];

        // Check if already subsumed by an existing entry (weaker hand & smaller/equal ub)
        for slot in &b.proven {
            if let Some(e) = *slot {
                if e.zkey == zkey && e.ub <= ub && mkey.ge_all(e.mkey) {
                    return;
                }
            }
        }

        // Replace an entry that this new entry strictly dominates, or an empty slot
        let mut empty_idx: Option<usize> = None;
        for (i, slot) in b.proven.iter_mut().enumerate() {
            if let Some(e) = *slot {
                if e.zkey == zkey && ub <= e.ub && e.mkey.ge_all(mkey) {
                    *slot = Some(ProvenEntry {
                        zkey,
                        mkey,
                        ub,
                        best_mv,
                    });
                    return;
                }
            } else if empty_idx.is_none() {
                empty_idx = Some(i);
            }
        }

        let target = empty_idx.unwrap_or_else(|| {
            let i = b.proven_next;
            b.proven_next = (b.proven_next + 1) % MAX_BUCKET_ENTRIES;
            i
        });
        b.proven[target] = Some(ProvenEntry {
            zkey,
            mkey,
            ub,
            best_mv,
        });
    }

    fn insert_disproven(&mut self, zkey: u64, mkey: MKey, lb: u16) {
        let idx = self.bucket_idx(zkey);
        let b = &mut self.buckets[idx];

        // Check if already subsumed by an existing entry (stronger hand & larger/equal lb)
        for slot in &b.disproven {
            if let Some(e) = *slot {
                if e.zkey == zkey && e.lb >= lb && e.mkey.ge_all(mkey) {
                    return;
                }
            }
        }

        let mut empty_idx: Option<usize> = None;
        for (i, slot) in b.disproven.iter_mut().enumerate() {
            if let Some(e) = *slot {
                if e.zkey == zkey && lb >= e.lb && mkey.ge_all(e.mkey) {
                    *slot = Some(DisprovenEntry { zkey, mkey, lb });
                    return;
                }
            } else if empty_idx.is_none() {
                empty_idx = Some(i);
            }
        }

        let target = empty_idx.unwrap_or_else(|| {
            let i = b.disproven_next;
            b.disproven_next = (b.disproven_next + 1) % MAX_BUCKET_ENTRIES;
            i
        });
        b.disproven[target] = Some(DisprovenEntry { zkey, mkey, lb });
    }
}

#[derive(Copy, Clone, Default)]
struct WorkEntry {
    tag: u64,
    pn: u32,
    dn: u32,
}

/// Fixed-size direct-mapped working `(pn, dn)` table keyed by `(zkey, att_mkey, rem_ply)`.
struct WorkTable {
    entries: Vec<WorkEntry>,
    mask: usize,
}

impl WorkTable {
    fn new(hash_mb: usize) -> Self {
        let target_bytes = (hash_mb.clamp(4, 512) * 1024 * 1024) / 8;
        let est = (target_bytes / std::mem::size_of::<WorkEntry>()).max(1 << 14);
        let n = est.next_power_of_two().min(1 << 22);
        Self {
            entries: vec![WorkEntry::default(); n],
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
        h ^ (h >> 31)
    }

    #[inline(always)]
    fn lookup(&self, zkey: u64, att_mkey: MKey, rem: u16) -> (u32, u32) {
        let h = Self::hash_key(zkey, att_mkey, rem);
        let e = self.entries[(h as usize) & self.mask];
        if e.tag == h && e.tag != 0 {
            (e.pn, e.dn)
        } else {
            (1, 1)
        }
    }

    #[inline(always)]
    fn store(&mut self, zkey: u64, att_mkey: MKey, rem: u16, pn: u32, dn: u32) {
        let h = Self::hash_key(zkey, att_mkey, rem);
        let tag = if h == 0 { 1 } else { h };
        self.entries[(h as usize) & self.mask] = WorkEntry { tag, pn, dn };
    }
}

#[derive(Copy, Clone, Debug)]
enum NodeOutcome {
    Proven { ub: u16 },
    Disproven { lb: u16 },
    Unknown { pn: u32, dn: u32 },
}

#[derive(Clone, Debug)]
pub enum ExactMinimaxOutcome {
    Mate { steps: u16, pv: Vec<Move>, nodes: u64 },
    Suspended { nodes: u64 },
}

struct ChildState {
    mv: Move,
    pn: u32,
    dn: u32,
    ub: u16,
    lb: u16,
}

/// Depth-bounded df-pn solver that strictly certifies exact minimax shortest-mate length.
pub struct ExactMinimaxSolver {
    bounds: ExactBoundTable,
    work: WorkTable,
    item_pool: Vec<Vec<MvItem>>,
    nodes: u64,
    base_nodes: u64,
    start: Instant,
    time_limit_secs: Option<f64>,
    node_limit: Option<u64>,
    abort_flag: Option<Arc<AtomicBool>>,
    progress_cb: Option<Arc<dyn Fn(u64) + Send + Sync>>,
    suspend: bool,
}

impl ExactMinimaxSolver {
    pub fn new(
        hash_mb: usize,
        base_nodes: u64,
        start: Instant,
        time_limit_secs: Option<f64>,
        node_limit: Option<u64>,
        abort_flag: Option<Arc<AtomicBool>>,
        progress_cb: Option<Arc<dyn Fn(u64) + Send + Sync>>,
    ) -> Self {
        Self {
            bounds: ExactBoundTable::new(hash_mb),
            work: WorkTable::new(hash_mb),
            item_pool: Vec::new(),
            nodes: 0,
            base_nodes,
            start,
            time_limit_secs,
            node_limit,
            abort_flag,
            progress_cb,
            suspend: false,
        }
    }

    #[inline(always)]
    fn acquire_items(&mut self) -> Vec<MvItem> {
        let mut v = self.item_pool.pop().unwrap_or_default();
        v.clear();
        v
    }

    #[inline(always)]
    fn release_items(&mut self, mut v: Vec<MvItem>) {
        v.clear();
        self.item_pool.push(v);
    }

    #[inline]
    fn check_limits(&mut self) {
        if self.suspend {
            return;
        }
        let total = self.base_nodes + self.nodes;
        if let Some(lim) = self.node_limit {
            if total >= lim {
                self.suspend = true;
                return;
            }
        }
        if (self.nodes & 0x0FFF) == 0 {
            if let Some(ref flag) = self.abort_flag {
                if flag.load(Ordering::Relaxed) {
                    self.suspend = true;
                    return;
                }
            }
            if let Some(secs) = self.time_limit_secs {
                if self.start.elapsed().as_secs_f64() >= secs {
                    self.suspend = true;
                    return;
                }
            }
            if let Some(ref cb) = self.progress_cb {
                cb(total);
            }
        }
    }

    /// Complete 1-ply mate check (fast path + complete fallback over all legal checks).
    fn find_complete_1ply_mate<P: PositionBackend>(&mut self, pos: &P) -> Option<Move> {
        if let Some(m1) = pos.find_1ply_mate_simple() {
            return Some(m1.mv);
        }
        let mut checks = self.acquire_items();
        pos.generate_check_fast(&mut checks);
        self.nodes += 1;
        let mut evasions = self.acquire_items();
        let mut found = None;
        for item in &checks {
            let mv = item.head_move();
            let child = pos.move_forward(mv);
            evasions.clear();
            child.generate_evasion_simple_fast(&mut evasions);
            if evasions.is_empty() {
                found = Some(mv);
                break;
            }
        }
        self.release_items(evasions);
        self.release_items(checks);
        found
    }

    /// Prove or disprove `V*(pos) <= rem` at an OR node (`rem` odd, `>= 1`).
    fn dfpn_or<P: PositionBackend>(
        &mut self,
        pos: &P,
        rem: u16,
        th_pn: u32,
        th_dn: u32,
    ) -> NodeOutcome {
        self.check_limits();
        if self.suspend {
            return NodeOutcome::Unknown { pn: 1, dn: 1 };
        }
        debug_assert!(rem % 2 == 1);

        let tn = pos.turn();
        let ks = pos.key_state();
        let att_mkey = ks.mkey_for(tn);

        if let Some((_, ub, _)) = self.bounds.lookup_proven(ks.zkey, att_mkey, rem) {
            return NodeOutcome::Proven { ub };
        }
        if let Some(lb) = self.bounds.lookup_disproven(ks.zkey, att_mkey, rem) {
            return NodeOutcome::Disproven { lb };
        }

        // Fast 1-ply mate check (always sound; if rem == 1, do complete check).
        if rem == 1 {
            if let Some(mv) = self.find_complete_1ply_mate(pos) {
                self.bounds.insert_proven(ks.zkey, att_mkey, 1, mv);
                return NodeOutcome::Proven { ub: 1 };
            }
            self.bounds.insert_disproven(ks.zkey, att_mkey, 1);
            return NodeOutcome::Disproven { lb: 1 };
        }

        if let Some(m1) = pos.find_1ply_mate_simple() {
            self.bounds.insert_proven(ks.zkey, att_mkey, 1, m1.mv);
            return NodeOutcome::Proven { ub: 1 };
        }

        let mut raw_items = self.acquire_items();
        pos.generate_check_fast(&mut raw_items);
        self.nodes += 1;

        if raw_items.is_empty() {
            self.release_items(raw_items);
            self.bounds.insert_disproven(ks.zkey, att_mkey, u16::MAX);
            return NodeOutcome::Disproven { lb: u16::MAX };
        }

        let child_rem = rem - 1;
        let mut children: Vec<ChildState> = Vec::with_capacity(raw_items.len());
        let mut min_lb = u16::MAX;
        for item in &raw_items {
            let mv = item.head_move();
            let cks = pos.key_forward_item(item);
            let c_att = cks.mkey_for(tn);
            if let Some((_, cub, _)) = self.bounds.lookup_proven(cks.zkey, c_att, child_rem) {
                let ub = cub.saturating_add(1);
                self.release_items(raw_items);
                self.bounds.insert_proven(ks.zkey, att_mkey, ub, mv);
                return NodeOutcome::Proven { ub };
            }
            if let Some(clb) = self.bounds.lookup_disproven(cks.zkey, c_att, child_rem) {
                min_lb = min_lb.min(clb);
                continue;
            }
            let (pn, dn) = self.work.lookup(cks.zkey, c_att, child_rem);
            children.push(ChildState {
                mv,
                pn,
                dn,
                ub: 0,
                lb: 0,
            });
        }
        self.release_items(raw_items);

        if children.is_empty() {
            let lb = min_lb.saturating_add(1).max(rem);
            self.bounds.insert_disproven(ks.zkey, att_mkey, lb);
            return NodeOutcome::Disproven { lb };
        }

        loop {
            let mut best_idx = 0usize;
            let mut best_pn = INF;
            let mut second_pn = INF;
            let mut sum_dn: u32 = 0;

            for (i, c) in children.iter().enumerate() {
                if c.pn == 0 {
                    let ub = c.ub.saturating_add(1);
                    self.bounds.insert_proven(ks.zkey, att_mkey, ub, c.mv);
                    return NodeOutcome::Proven { ub };
                }
                if c.dn == 0 {
                    continue;
                }
                sum_dn = sum_dn.saturating_add(c.dn).min(INF - 1);
                if c.pn < best_pn {
                    second_pn = best_pn;
                    best_pn = c.pn;
                    best_idx = i;
                } else if c.pn < second_pn {
                    second_pn = c.pn;
                }
            }

            if sum_dn == 0 {
                // All children disproven!
                for c in &children {
                    min_lb = min_lb.min(c.lb);
                }
                let lb = min_lb.saturating_add(1).max(rem);
                self.bounds.insert_disproven(ks.zkey, att_mkey, lb);
                return NodeOutcome::Disproven { lb };
            }

            if best_pn >= th_pn || sum_dn >= th_dn || self.suspend {
                self.work.store(ks.zkey, att_mkey, rem, best_pn, sum_dn);
                return NodeOutcome::Unknown {
                    pn: best_pn,
                    dn: sum_dn,
                };
            }

            let c_dn = children[best_idx].dn;
            let child_th_pn = th_pn.min(second_pn.saturating_add(1));
            let child_th_dn = th_dn.saturating_sub(sum_dn.saturating_sub(c_dn)).max(c_dn + 1).min(INF);

            let mv = children[best_idx].mv;
            let child_pos = pos.move_forward(mv);
            match self.dfpn_and(&child_pos, child_rem, child_th_pn, child_th_dn) {
                NodeOutcome::Proven { ub: cub } => {
                    let ub = cub.saturating_add(1);
                    self.bounds.insert_proven(ks.zkey, att_mkey, ub, mv);
                    return NodeOutcome::Proven { ub };
                }
                NodeOutcome::Disproven { lb } => {
                    children[best_idx].pn = INF;
                    children[best_idx].dn = 0;
                    children[best_idx].lb = lb;
                }
                NodeOutcome::Unknown { pn, dn } => {
                    children[best_idx].pn = pn;
                    children[best_idx].dn = dn;
                }
            }
        }
    }

    /// Prove or disprove `V*(pos) <= rem` at an AND node (`rem` even, `>= 0`).
    fn dfpn_and<P: PositionBackend>(
        &mut self,
        pos: &P,
        rem: u16,
        th_pn: u32,
        th_dn: u32,
    ) -> NodeOutcome {
        self.check_limits();
        if self.suspend {
            return NodeOutcome::Unknown { pn: 1, dn: 1 };
        }
        debug_assert!(rem % 2 == 0);

        let att_tn = pos.turn().flip();
        let ks = pos.key_state();
        let att_mkey = ks.mkey_for(att_tn);

        if let Some((_, ub, _)) = self.bounds.lookup_proven(ks.zkey, att_mkey, rem) {
            return NodeOutcome::Proven { ub };
        }
        if let Some(lb) = self.bounds.lookup_disproven(ks.zkey, att_mkey, rem) {
            return NodeOutcome::Disproven { lb };
        }

        let mut raw_items = self.acquire_items();
        pos.generate_evasion_simple_fast(&mut raw_items);
        self.nodes += 1;

        if raw_items.is_empty() {
            self.release_items(raw_items);
            self.bounds
                .insert_proven(ks.zkey, att_mkey, 0, Move::default());
            return NodeOutcome::Proven { ub: 0 };
        }

        if rem == 0 {
            self.release_items(raw_items);
            self.bounds.insert_disproven(ks.zkey, att_mkey, 0);
            return NodeOutcome::Disproven { lb: 0 };
        }

        // Flatten all evasions (including every MoveChain interposition drop!)
        let child_rem = rem - 1;
        let mut children: Vec<ChildState> = Vec::with_capacity(raw_items.len() + 8);
        let mut max_ub: u16 = 0;
        let mut best_def_mv = Move::default();

        for item in &raw_items {
            for mv in item.all_moves() {
                let cks = pos.key_forward(mv);
                let c_att = cks.mkey_for(att_tn);
                if let Some(clb) = self.bounds.lookup_disproven(cks.zkey, c_att, child_rem) {
                    let lb = clb.saturating_add(1).max(rem);
                    self.release_items(raw_items);
                    self.bounds.insert_disproven(ks.zkey, att_mkey, lb);
                    return NodeOutcome::Disproven { lb };
                }
                if let Some((_, cub, _)) = self.bounds.lookup_proven(cks.zkey, c_att, child_rem) {
                    if cub >= max_ub {
                        max_ub = cub;
                        best_def_mv = mv;
                    }
                    continue;
                }
                let (pn, dn) = self.work.lookup(cks.zkey, c_att, child_rem);
                children.push(ChildState {
                    mv,
                    pn,
                    dn,
                    ub: 0,
                    lb: 0,
                });
            }
        }
        self.release_items(raw_items);

        if children.is_empty() {
            let ub = max_ub.saturating_add(1);
            self.bounds.insert_proven(ks.zkey, att_mkey, ub, best_def_mv);
            return NodeOutcome::Proven { ub };
        }

        loop {
            let mut best_idx = 0usize;
            let mut best_dn = INF;
            let mut second_dn = INF;
            let mut sum_pn: u32 = 0;

            for (i, c) in children.iter().enumerate() {
                if c.dn == 0 {
                    let lb = c.lb.saturating_add(1).max(rem);
                    self.bounds.insert_disproven(ks.zkey, att_mkey, lb);
                    return NodeOutcome::Disproven { lb };
                }
                if c.pn == 0 {
                    continue;
                }
                sum_pn = sum_pn.saturating_add(c.pn).min(INF - 1);
                if c.dn < best_dn {
                    second_dn = best_dn;
                    best_dn = c.dn;
                    best_idx = i;
                } else if c.dn < second_dn {
                    second_dn = c.dn;
                }
            }

            if sum_pn == 0 {
                // All remaining children proven!
                for c in &children {
                    if c.ub >= max_ub {
                        max_ub = c.ub;
                        best_def_mv = c.mv;
                    }
                }
                let ub = max_ub.saturating_add(1);
                self.bounds.insert_proven(ks.zkey, att_mkey, ub, best_def_mv);
                return NodeOutcome::Proven { ub };
            }

            if sum_pn >= th_pn || best_dn >= th_dn || self.suspend {
                self.work.store(ks.zkey, att_mkey, rem, sum_pn, best_dn);
                return NodeOutcome::Unknown {
                    pn: sum_pn,
                    dn: best_dn,
                };
            }

            let c_pn = children[best_idx].pn;
            let child_th_dn = th_dn.min(second_dn.saturating_add(1));
            let child_th_pn = th_pn.saturating_sub(sum_pn.saturating_sub(c_pn)).max(c_pn + 1).min(INF);

            let mv = children[best_idx].mv;
            let child_pos = pos.move_forward(mv);
            match self.dfpn_or(&child_pos, child_rem, child_th_pn, child_th_dn) {
                NodeOutcome::Disproven { lb: clb } => {
                    let lb = clb.saturating_add(1).max(rem);
                    self.bounds.insert_disproven(ks.zkey, att_mkey, lb);
                    return NodeOutcome::Disproven { lb };
                }
                NodeOutcome::Proven { ub: cub } => {
                    children[best_idx].pn = 0;
                    children[best_idx].dn = INF;
                    children[best_idx].ub = cub;
                }
                NodeOutcome::Unknown { pn, dn } => {
                    children[best_idx].pn = pn;
                    children[best_idx].dn = dn;
                }
            }
        }
    }

    /// Top-level helper: returns `Some(Ok(actual_ub))` if mate in `<= max_ply`,
    /// `Some(Err(lb))` if no mate in `<= max_ply`, or `None` if suspended.
    fn prove_within<P: PositionBackend>(&mut self, pos: &P, max_ply: u16) -> Option<Result<u16, u16>> {
        debug_assert!(max_ply % 2 == 1);
        match self.dfpn_or(pos, max_ply, INF, INF) {
            NodeOutcome::Proven { ub, .. } => Some(Ok(ub)),
            NodeOutcome::Disproven { lb } => Some(Err(lb)),
            NodeOutcome::Unknown { .. } => None,
        }
    }

    /// Reconstruct an exact minimax optimal PV of length `opt_ply` from `root`,
    /// assuming `V*(root) == opt_ply` has already been certified.
    fn extract_exact_pv<P: PositionBackend>(&mut self, root: &P, opt_ply: u16) -> Option<Vec<Move>> {
        let mut pv = Vec::with_capacity(opt_ply as usize);
        let mut cur = root.clone();
        let mut rem = opt_ply;
        let att_tn = root.turn();

        while rem > 0 {
            if self.suspend {
                return None;
            }
            if rem % 2 == 1 {
                // OR node: pick a check `m` with `V*(m(cur)) <= rem - 1` (necessarily `== rem - 1`).
                if rem == 1 {
                    let mv = self.find_complete_1ply_mate(&cur)?;
                    pv.push(mv);
                    return Some(pv);
                }
                let ks = cur.key_state();
                let att_mkey = ks.mkey_for(att_tn);
                let mut chosen: Option<Move> = None;

                // First check cached best_mv from ExactBoundTable
                if let Some((_, ub, hint_mv)) = self.bounds.lookup_proven(ks.zkey, att_mkey, rem) {
                    if ub <= rem && hint_mv != Move::default() {
                        let next = cur.move_forward(hint_mv);
                        let nks = next.key_state();
                        if self
                            .bounds
                            .lookup_proven(nks.zkey, nks.mkey_for(att_tn), rem - 1)
                            .is_some()
                        {
                            chosen = Some(hint_mv);
                        }
                    }
                }

                if chosen.is_none() {
                    let mut checks = self.acquire_items();
                    cur.generate_check_fast(&mut checks);
                    for item in &checks {
                        let mv = item.head_move();
                        let cks = cur.key_forward_item(item);
                        if self
                            .bounds
                            .lookup_proven(cks.zkey, cks.mkey_for(att_tn), rem - 1)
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
                            match self.dfpn_and(&child, rem - 1, INF, INF) {
                                NodeOutcome::Proven { .. } => {
                                    chosen = Some(mv);
                                    break;
                                }
                                NodeOutcome::Disproven { .. } => {}
                                NodeOutcome::Unknown { .. } => {
                                    self.release_items(checks);
                                    return None;
                                }
                            }
                        }
                    }
                    self.release_items(checks);
                }

                let mv = chosen?;
                pv.push(mv);
                cur = cur.move_forward(mv);
                rem -= 1;
            } else {
                // AND node (`rem >= 2`): pick an evasion `m` with `V*(m(cur)) == rem - 1`.
                let mut evasions = self.acquire_items();
                cur.generate_evasion_simple_fast(&mut evasions);
                let mut chosen: Option<Move> = None;

                if rem == 2 {
                    // Since `V*(cur) == 2`, cur is not 0-ply mate and every legal evasion
                    // leads to a 1-ply mate (`V*(child) == 1 == rem - 1`).
                    if let Some(first) = evasions.first() {
                        chosen = Some(first.head_move());
                    }
                } else {
                    // `rem >= 4`: pick an evasion whose child has `V* > rem - 3`.
                    let disproof_rem = rem - 3;

                    // First check cached disproofs
                    'outer: for item in &evasions {
                        for mv in item.all_moves() {
                            let cks = cur.key_forward(mv);
                            if self
                                .bounds
                                .lookup_disproven(cks.zkey, cks.mkey_for(att_tn), disproof_rem)
                                .is_some()
                            {
                                chosen = Some(mv);
                                break 'outer;
                            }
                        }
                    }

                    // Fallback: prove disproof_rem == false on evasions
                    if chosen.is_none() {
                        'outer2: for item in &evasions {
                            for mv in item.all_moves() {
                                let child = cur.move_forward(mv);
                                match self.dfpn_or(&child, disproof_rem, INF, INF) {
                                    NodeOutcome::Disproven { .. } => {
                                        chosen = Some(mv);
                                        break 'outer2;
                                    }
                                    NodeOutcome::Proven { .. } => {}
                                    NodeOutcome::Unknown { .. } => {
                                        self.release_items(evasions);
                                        return None;
                                    }
                                }
                            }
                        }
                    }
                }
                self.release_items(evasions);

                let mv = chosen?;
                pv.push(mv);
                cur = cur.move_forward(mv);
                rem -= 1;
            }
        }

        Some(pv)
    }

    /// Certify the exact minimax shortest-mate length and optimal PV, given an initial
    /// upper bound hint `initial_ub` (odd, >= 1) from Phase 1.
    pub fn solve_exact<P: PositionBackend>(
        &mut self,
        root: &P,
        initial_ub: u16,
    ) -> ExactMinimaxOutcome {
        // Always check 1-ply mate first.
        if let Some(mv) = self.find_complete_1ply_mate(root) {
            return ExactMinimaxOutcome::Mate {
                steps: 1,
                pv: vec![mv],
                nodes: self.nodes,
            };
        }

        let ub = if initial_ub < 3 {
            3
        } else if initial_ub % 2 == 0 {
            initial_ub.saturating_add(1)
        } else {
            initial_ub
        };

        // Step 1: Test `ub - 2`.
        // In the common case where Phase 1's `ub` is already optimal, this single call
        // disproves `ub - 2` and we only need to confirm `ub` and extract the PV.
        let (mut lo, mut hi) = match self.prove_within(root, ub - 2) {
            None => return ExactMinimaxOutcome::Suspended { nodes: self.nodes },
            Some(Ok(actual_ub)) => {
                // Strictly shorter mate exists! Binary search in `[3, actual_ub]`.
                let h = if actual_ub % 2 == 1 {
                    actual_ub
                } else {
                    actual_ub.saturating_sub(1)
                }
                .max(3);
                (3u16, h)
            }
            Some(Err(lb)) => {
                // No mate in `<= lb` (where `lb >= ub - 2`).
                // Confirm `ub` (or grow exponentially if Phase 1 somehow underestimated).
                let mut cur_lo = (lb.saturating_add(1) | 1).max(ub);
                let mut cur_hi = cur_lo;
                loop {
                    match self.prove_within(root, cur_hi) {
                        None => return ExactMinimaxOutcome::Suspended { nodes: self.nodes },
                        Some(Ok(actual_ub)) => {
                            let h = actual_ub.max(cur_lo);
                            break (cur_lo, if h % 2 == 1 { h } else { h + 1 });
                        }
                        Some(Err(new_lb)) => {
                            cur_lo = (new_lb.saturating_add(1) | 1).max(cur_hi + 2);
                            cur_hi = cur_lo.saturating_mul(2).saturating_add(1).min(1999);
                            if cur_hi < cur_lo {
                                return ExactMinimaxOutcome::Suspended { nodes: self.nodes };
                            }
                        }
                    }
                }
            }
        };

        // Step 2: Binary search on odd plies in `[lo, hi]` until `lo == hi`.
        while lo < hi {
            let mid_half = (lo + hi) / 2;
            let mid = if mid_half % 2 == 1 {
                mid_half
            } else {
                mid_half - 1
            };
            debug_assert!(mid >= lo && mid < hi && mid % 2 == 1);
            match self.prove_within(root, mid) {
                None => return ExactMinimaxOutcome::Suspended { nodes: self.nodes },
                Some(Ok(actual_ub)) => {
                    let h = actual_ub.min(mid);
                    hi = if h % 2 == 1 { h } else { h.saturating_sub(1) }.max(lo);
                }
                Some(Err(lb)) => {
                    lo = (lb.saturating_add(1) | 1).max(mid + 2).min(hi);
                }
            }
        }

        // Step 3: Reconstruct the certified exact minimax optimal PV of length `hi`.
        let Some(pv) = self.extract_exact_pv(root, hi) else {
            return ExactMinimaxOutcome::Suspended { nodes: self.nodes };
        };

        ExactMinimaxOutcome::Mate {
            steps: hi,
            pv,
            nodes: self.nodes,
        }
    }
}
