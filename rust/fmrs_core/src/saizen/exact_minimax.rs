//! Exact minimax shortest-mate (`最善詰`) solver using depth-bounded df-pn with:
//! 1. Sound 2-sided `(att_need, def_cap)` hand-dominance transposition tables,
//! 2. Sequential `MoveChain` evaluation at AND nodes so proving the first interposition drop
//!    populates `(att_need, def_cap)` before sibling drops at the same square areexpanded,
//! 3. GHI-safe OR-ancestor cycle disproofs (`lb = u16::MAX`), and
//! 4. Retrograde PV-spine certification from the checkmate leaf back to the root.

use std::sync::{
    atomic::{AtomicBool, Ordering},
    Arc,
};

use smallvec::SmallVec;

use crate::saizen::{
    backend::PositionBackend,
    time::Instant,
    types::{MKey, Move, MoveChain, MvItem, DISTANCE, FU, HI, KE},
};

const INF: u32 = 1 << 28;
const MAX_BUCKET_ENTRIES: usize = 32;
const NO_ANC: u16 = u16::MAX;
const UNLIM_LANE: u8 = 31;
const DEF_UNLIMITED: MKey = MKey(0x1F1F_1F1F_1F1F_1F00);
const MAX_FINITE_UB: u16 = u16::MAX - 2;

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
    mkey: MKey,
    lb: u16,
}

#[derive(Default)]
struct BoundBucket {
    proven: SmallVec<[ProvenEntry; 2]>,
    proven_rr: usize,
    disproven: SmallVec<[DisprovenEntry; 2]>,
    disproven_rr: usize,
}

struct ExactBoundTable {
    buckets: Vec<BoundBucket>,
    mask: usize,
}

impl ExactBoundTable {
    fn new(hash_mb: usize) -> Self {
        let target_bytes = (hash_mb.clamp(8, 1024) * 1024 * 1024) / 4;
        let est_buckets = (target_bytes / std::mem::size_of::<BoundBucket>()).max(4096);
        let n_buckets = est_buckets.next_power_of_two().min(1 << 21);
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

    #[inline]
    fn lookup_proven(
        &self,
        zkey: u64,
        att_mkey: MKey,
        def_mkey: MKey,
        rem: u16,
    ) -> Option<(MKey, MKey, u16, Move)> {
        let b = &self.buckets[self.bucket_idx(zkey)];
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
    fn lookup_disproven(&self, zkey: u64, att_mkey: MKey, rem: u16) -> Option<u16> {
        let b = &self.buckets[self.bucket_idx(zkey)];
        let mut best_lb: Option<u16> = None;
        for e in &b.disproven {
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

    fn insert_proven(
        &mut self,
        zkey: u64,
        att_need: MKey,
        def_cap: MKey,
        ub: u16,
        best_mv: Move,
    ) {
        let ub = ub.min(MAX_FINITE_UB);
        let idx = self.bucket_idx(zkey);
        let b = &mut self.buckets[idx];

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
    }

    fn insert_disproven(&mut self, zkey: u64, mkey: MKey, lb: u16) {
        let idx = self.bucket_idx(zkey);
        let b = &mut self.buckets[idx];

        for e in &b.disproven {
            if e.zkey == zkey && e.lb >= lb && e.mkey.ge_all(mkey) {
                return;
            }
        }

        for e in &mut b.disproven {
            if e.zkey == zkey && lb >= e.lb && mkey.ge_all(e.mkey) {
                *e = DisprovenEntry { zkey, mkey, lb };
                return;
            }
        }

        let entry = DisprovenEntry { zkey, mkey, lb };
        if b.disproven.len() < MAX_BUCKET_ENTRIES {
            b.disproven.push(entry);
        } else {
            let slot = b.disproven_rr % MAX_BUCKET_ENTRIES;
            b.disproven_rr = b.disproven_rr.wrapping_add(1);
            b.disproven[slot] = entry;
        }
    }
}

#[derive(Copy, Clone, Default)]
struct WorkEntry {
    tag: u64,
    pn: u32,
    dn: u32,
}

struct WorkTable {
    entries: Vec<WorkEntry>,
    mask: usize,
}

impl WorkTable {
    fn new(hash_mb: usize) -> Self {
        let target_bytes = (hash_mb.clamp(8, 1024) * 1024 * 1024) / 8;
        let est = (target_bytes / std::mem::size_of::<WorkEntry>()).max(1 << 15);
        let n = est.next_power_of_two().min(1 << 23);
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
    fn lookup(&self, zkey: u64, att_mkey: MKey, rem: u16) -> Option<(u32, u32)> {
        let h = Self::hash_key(zkey, att_mkey, rem);
        let tag = if h == 0 { 1 } else { h };
        let e = self.entries[(h as usize) & self.mask];
        if e.tag == tag {
            Some((e.pn, e.dn))
        } else {
            None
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
    Proven {
        att_need: MKey,
        def_cap: MKey,
        ub: u16,
    },
    Disproven {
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
    lb: u16,
    min_anc: u16,
}

#[derive(Copy, Clone)]
struct OrAnc {
    zkey: u64,
    att_mkey: MKey,
}

pub struct ExactMinimaxSolver {
    bounds: ExactBoundTable,
    work: WorkTable,
    or_stack: Vec<OrAnc>,
    item_pool: Vec<Vec<MvItem>>,
    or_child_pool: Vec<Vec<OrChild>>,
    and_child_pool: Vec<Vec<AndChainChild>>,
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
            or_stack: Vec::with_capacity(2048),
            item_pool: Vec::with_capacity(64),
            or_child_pool: Vec::with_capacity(64),
            and_child_pool: Vec::with_capacity(64),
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

    #[inline]
    fn or_dominance_bounds(
        mv: Move,
        cap_koma: u8,
        c_att: MKey,
        c_def: MKey,
    ) -> (MKey, MKey) {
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
    fn and_evasion_def_cap(mv: Move, cap_koma: u8, c_def: MKey) -> MKey {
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

    fn one_ply_bounds<P: PositionBackend>(&self, pos: &P, mv: Move, def_mkey: MKey) -> (MKey, MKey) {
        let mut att = MKey::EMPTY;
        if mv.is_drop() {
            let k = mv.hand_ktype();
            mkey_set(&mut att, k, 1);
            if k == KE || DISTANCE[pos.enemy_ou()][mv.dest()] <= 1 {
                return (att, DEF_UNLIMITED);
            }
        }
        let child = pos.move_forward(mv);
        let def_cap = restrict_def_cap_for_absent_drops(&child, def_mkey, DEF_UNLIMITED);
        (att, def_cap)
    }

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
        let def_mkey = ks.mkey_for(tn.flip());

        if let Some((an, dc, ub, _)) = self.bounds.lookup_proven(ks.zkey, att_mkey, def_mkey, rem) {
            return NodeOutcome::Proven {
                att_need: an,
                def_cap: dc,
                ub,
            };
        }
        if let Some(lb) = self.bounds.lookup_disproven(ks.zkey, att_mkey, rem) {
            return NodeOutcome::Disproven {
                lb,
                min_anc: NO_ANC,
            };
        }
        if let Some(anc_dep) = self.find_or_cycle_ancestor(ks.zkey, att_mkey) {
            return NodeOutcome::Disproven {
                lb: u16::MAX,
                min_anc: anc_dep,
            };
        }

        if rem == 1 {
            if let Some(mv) = self.find_complete_1ply_mate(pos) {
                let (an, dc) = self.one_ply_bounds(pos, mv, def_mkey);
                self.bounds.insert_proven(ks.zkey, an, dc, 1, mv);
                return NodeOutcome::Proven {
                    att_need: an,
                    def_cap: dc,
                    ub: 1,
                };
            }
            self.bounds.insert_disproven(ks.zkey, att_mkey, 1);
            return NodeOutcome::Disproven {
                lb: 1,
                min_anc: NO_ANC,
            };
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
            self.bounds.insert_disproven(ks.zkey, att_mkey, u16::MAX);
            return NodeOutcome::Disproven {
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
        let child_rem = rem - 1;
        let mut children = self.acquire_or_children();
        let mut min_lb = u16::MAX;
        let mut overall_min_anc = NO_ANC;

        for item in &raw_items {
            let mv = item.head_move();
            let cks = pos.key_forward_item(item);
            let c_att = cks.mkey_for(tn);
            let c_def = cks.mkey_for(tn.flip());
            if let Some((can, cdc, cub, _)) =
                self.bounds.lookup_proven(cks.zkey, c_att, c_def, child_rem)
            {
                let (an, dc) = Self::or_dominance_bounds(mv, item.cap_koma, can, cdc);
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
            if let Some(clb) = self.bounds.lookup_disproven(cks.zkey, c_att, child_rem) {
                min_lb = min_lb.min(clb);
                continue;
            }
            let (pn, dn) = self.work.lookup(cks.zkey, c_att, child_rem).unwrap_or_else(|| {
                let dist = DISTANCE[enemy_ou][mv.dest()].max(1) as u32;
                let pn0 = if mv.is_drop() && dist > 1 { dist + 1 } else { dist };
                (pn0, 1)
            });
            children.push(OrChild {
                mv,
                cap_koma: item.cap_koma,
                pn,
                dn,
                att_need: MKey::EMPTY,
                def_cap: DEF_UNLIMITED,
                ub: 0,
                lb: 0,
                min_anc: NO_ANC,
            });
        }
        self.release_items(raw_items);

        if children.is_empty() {
            self.or_stack.pop();
            self.release_or_children(children);
            let lb = min_lb.saturating_add(1).max(rem);
            self.bounds.insert_disproven(ks.zkey, att_mkey, lb);
            return NodeOutcome::Disproven {
                lb,
                min_anc: NO_ANC,
            };
        }

        loop {
            let mut best_idx = 0usize;
            let mut best_pn = INF;
            let mut second_pn = INF;
            let mut sum_dn: u32 = 0;
            let mut has_ext_cycle = overall_min_anc < my_depth;

            for (i, c) in children.iter().enumerate() {
                if c.pn == 0 {
                    let (an, dc) =
                        Self::or_dominance_bounds(c.mv, c.cap_koma, c.att_need, c.def_cap);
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
                    if c.min_anc < my_depth {
                        has_ext_cycle = true;
                    }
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
                for c in &children {
                    min_lb = min_lb.min(c.lb);
                    overall_min_anc = overall_min_anc.min(c.min_anc);
                }
                self.or_stack.pop();
                self.release_or_children(children);
                let lb = min_lb.saturating_add(1).max(rem);
                if overall_min_anc >= my_depth {
                    self.bounds.insert_disproven(ks.zkey, att_mkey, lb);
                    return NodeOutcome::Disproven {
                        lb,
                        min_anc: NO_ANC,
                    };
                }
                return NodeOutcome::Disproven {
                    lb,
                    min_anc: overall_min_anc,
                };
            }

            if best_pn >= th_pn || sum_dn >= th_dn || self.suspend {
                if !has_ext_cycle {
                    self.work.store(ks.zkey, att_mkey, rem, best_pn, sum_dn);
                }
                self.or_stack.pop();
                self.release_or_children(children);
                return NodeOutcome::Unknown {
                    pn: best_pn,
                    dn: sum_dn,
                };
            }

            let c_dn = children[best_idx].dn;
            let eps = 1 + (second_pn >> 3);
            let child_th_pn = th_pn.min(second_pn.saturating_add(eps));
            let child_th_dn = th_dn
                .saturating_sub(sum_dn.saturating_sub(c_dn))
                .max(c_dn + 1)
                .min(INF);

            let mv = children[best_idx].mv;
            let cap_koma = children[best_idx].cap_koma;
            let child_pos = pos.move_forward(mv);
            match self.dfpn_and(&child_pos, child_rem, child_th_pn, child_th_dn) {
                NodeOutcome::Proven {
                    att_need: can,
                    def_cap: cdc,
                    ub: cub,
                } => {
                    let (an, dc) = Self::or_dominance_bounds(mv, cap_koma, can, cdc);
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
                NodeOutcome::Disproven { lb, min_anc } => {
                    children[best_idx].pn = INF;
                    children[best_idx].dn = 0;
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

    /// Advance an `AndChainChild` cursor past any moves already `Proven` (or `Disproven` / cycle)
    /// in `self.bounds` / `self.or_stack`, updating `(agg_att_need, agg_def_cap, max_ub, best_def_mv)`.
    /// Returns `Some(Disproven)` if a move in the chain immediately refutes the AND node.
    #[inline]
    fn sync_and_chain_child<P: PositionBackend>(
        &self,
        pos: &P,
        att_tn: crate::saizen::types::Turn,
        def_tn: crate::saizen::types::Turn,
        child_rem: u16,
        rem: u16,
        ch: &mut AndChainChild,
        agg_att_need: &mut MKey,
        agg_def_cap: &mut MKey,
        max_ub: &mut u16,
        best_def_mv: &mut Move,
    ) -> Option<(u16, u16)> {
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

            if let Some(clb) = self.bounds.lookup_disproven(cks.zkey, c_att, child_rem) {
                return Some((clb.saturating_add(1).max(rem), NO_ANC));
            }
            if let Some(anc_dep) = self.find_or_cycle_ancestor(cks.zkey, c_att) {
                return Some((u16::MAX, anc_dep));
            }
            if let Some((can, cdc, cub, _)) =
                self.bounds.lookup_proven(cks.zkey, c_att, c_def, child_rem)
            {
                *agg_att_need = (*agg_att_need).max(can);
                *agg_def_cap = (*agg_def_cap).min(Self::and_evasion_def_cap(mv, cap_koma, cdc));
                if cub >= *max_ub {
                    *max_ub = cub;
                    *best_def_mv = mv;
                }
                ch.cursor += 1;
                continue;
            }
            let (pn, dn) = self.work.lookup(cks.zkey, c_att, child_rem).unwrap_or_else(|| {
                (1, ch.base_dn0)
            });
            ch.pn = pn;
            ch.dn = dn;
            return None;
        }
        ch.pn = 0;
        ch.dn = INF;
        None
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

        let def_tn = pos.turn();
        let att_tn = def_tn.flip();
        let ks = pos.key_state();
        let att_mkey = ks.mkey_for(att_tn);
        let def_mkey = ks.mkey_for(def_tn);

        if let Some((an, dc, ub, _)) = self.bounds.lookup_proven(ks.zkey, att_mkey, def_mkey, rem) {
            return NodeOutcome::Proven {
                att_need: an,
                def_cap: dc,
                ub,
            };
        }
        if let Some(lb) = self.bounds.lookup_disproven(ks.zkey, att_mkey, rem) {
            return NodeOutcome::Disproven {
                lb,
                min_anc: NO_ANC,
            };
        }

        let mut raw_items = self.acquire_items();
        pos.generate_evasion_simple_fast(&mut raw_items);
        self.nodes += 1;

        if raw_items.is_empty() {
            self.release_items(raw_items);
            let dc = restrict_def_cap_for_absent_drops(pos, def_mkey, DEF_UNLIMITED);
            self.bounds
                .insert_proven(ks.zkey, MKey::EMPTY, dc, 0, Move::default());
            return NodeOutcome::Proven {
                att_need: MKey::EMPTY,
                def_cap: dc,
                ub: 0,
            };
        }

        if rem == 0 {
            self.release_items(raw_items);
            self.bounds.insert_disproven(ks.zkey, att_mkey, 0);
            return NodeOutcome::Disproven {
                lb: 0,
                min_anc: NO_ANC,
            };
        }

        pos.default_score_and_moves(&mut raw_items);

        let child_rem = rem - 1;
        let mut children = self.acquire_and_children();
        let mut max_ub: u16 = 0;
        let mut agg_att_need = MKey::EMPTY;
        let mut agg_def_cap = DEF_UNLIMITED;
        let mut best_def_mv = Move::default();

        for item in &raw_items {
            let base_dn0 = (item.tdata.dn as u32).max(1);
            let mut ch = AndChainChild {
                moves: item.all_moves(),
                cursor: 0,
                base_dn0,
                pn: 1,
                dn: base_dn0,
                lb: 0,
                min_anc: NO_ANC,
            };
            if let Some((lb, min_anc)) = self.sync_and_chain_child(
                pos,
                att_tn,
                def_tn,
                child_rem,
                rem,
                &mut ch,
                &mut agg_att_need,
                &mut agg_def_cap,
                &mut max_ub,
                &mut best_def_mv,
            ) {
                self.release_and_children(children);
                self.release_items(raw_items);
                if min_anc == NO_ANC {
                    self.bounds.insert_disproven(ks.zkey, att_mkey, lb);
                }
                return NodeOutcome::Disproven { lb, min_anc };
            }
            if ch.pn != 0 {
                children.push(ch);
            }
        }
        self.release_items(raw_items);

        if children.is_empty() {
            self.release_and_children(children);
            let final_dc = restrict_def_cap_for_absent_drops(pos, def_mkey, agg_def_cap);
            let ub = max_ub.saturating_add(1).min(MAX_FINITE_UB);
            self.bounds
                .insert_proven(ks.zkey, agg_att_need, final_dc, ub, best_def_mv);
            return NodeOutcome::Proven {
                att_need: agg_att_need,
                def_cap: final_dc,
                ub,
            };
        }

        loop {
            let mut best_idx = 0usize;
            let mut best_dn = INF;
            let mut second_dn = INF;
            let mut sum_pn: u32 = 0;

            for (i, c) in children.iter().enumerate() {
                if c.dn == 0 {
                    let lb = c.lb.saturating_add(1).max(rem);
                    let min_anc = c.min_anc;
                    self.release_and_children(children);
                    if min_anc == NO_ANC {
                        self.bounds.insert_disproven(ks.zkey, att_mkey, lb);
                    }
                    return NodeOutcome::Disproven { lb, min_anc };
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
                self.release_and_children(children);
                let final_dc = restrict_def_cap_for_absent_drops(pos, def_mkey, agg_def_cap);
                let ub = max_ub.saturating_add(1).min(MAX_FINITE_UB);
                self.bounds
                    .insert_proven(ks.zkey, agg_att_need, final_dc, ub, best_def_mv);
                return NodeOutcome::Proven {
                    att_need: agg_att_need,
                    def_cap: final_dc,
                    ub,
                };
            }

            if sum_pn >= th_pn || best_dn >= th_dn || self.suspend {
                self.work.store(ks.zkey, att_mkey, rem, sum_pn, best_dn);
                self.release_and_children(children);
                return NodeOutcome::Unknown {
                    pn: sum_pn,
                    dn: best_dn,
                };
            }

            let c_pn = children[best_idx].pn;
            let eps = 1 + (second_dn >> 3);
            let child_th_dn = th_dn.min(second_dn.saturating_add(eps));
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
            match self.dfpn_or(&child_pos, child_rem, child_th_pn, child_th_dn) {
                NodeOutcome::Disproven { lb: clb, min_anc } => {
                    let lb = clb.saturating_add(1).max(rem);
                    self.release_and_children(children);
                    if min_anc == NO_ANC {
                        self.bounds.insert_disproven(ks.zkey, att_mkey, lb);
                    }
                    return NodeOutcome::Disproven { lb, min_anc };
                }
                NodeOutcome::Proven {
                    att_need: can,
                    def_cap: cdc,
                    ub: cub,
                } => {
                    agg_att_need = agg_att_need.max(can);
                    agg_def_cap = agg_def_cap.min(Self::and_evasion_def_cap(mv, cap_koma, cdc));
                    if cub >= max_ub {
                        max_ub = cub;
                        best_def_mv = mv;
                    }
                    children[best_idx].cursor += 1;
                    if let Some((lb, min_anc)) = self.sync_and_chain_child(
                        pos,
                        att_tn,
                        def_tn,
                        child_rem,
                        rem,
                        &mut children[best_idx],
                        &mut agg_att_need,
                        &mut agg_def_cap,
                        &mut max_ub,
                        &mut best_def_mv,
                    ) {
                        self.release_and_children(children);
                        if min_anc == NO_ANC {
                            self.bounds.insert_disproven(ks.zkey, att_mkey, lb);
                        }
                        return NodeOutcome::Disproven { lb, min_anc };
                    }
                }
                NodeOutcome::Unknown { pn, dn } => {
                    children[best_idx].pn = pn;
                    children[best_idx].dn = dn;
                }
            }
        }
    }

    fn prove_or_within<P: PositionBackend>(&mut self, pos: &P, max_ply: u16) -> Option<Result<u16, u16>> {
        debug_assert!(max_ply % 2 == 1);
        debug_assert!(self.or_stack.is_empty());
        match self.dfpn_or(pos, max_ply, INF, INF) {
            NodeOutcome::Proven { ub, .. } => Some(Ok(ub)),
            NodeOutcome::Disproven { lb, .. } => Some(Err(lb)),
            NodeOutcome::Unknown { .. } => None,
        }
    }

    fn prove_and_within<P: PositionBackend>(&mut self, pos: &P, max_ply: u16) -> Option<Result<u16, u16>> {
        debug_assert!(max_ply % 2 == 0);
        debug_assert!(self.or_stack.is_empty());
        match self.dfpn_and(pos, max_ply, INF, INF) {
            NodeOutcome::Proven { ub, .. } => Some(Ok(ub)),
            NodeOutcome::Disproven { lb, .. } => Some(Err(lb)),
            NodeOutcome::Unknown { .. } => None,
        }
    }

    fn certify_or_node<P: PositionBackend>(&mut self, pos: &P, initial_ub: u16) -> Option<u16> {
        let tn = pos.turn();
        let ks = pos.key_state();
        let att_mkey = ks.mkey_for(tn);
        let def_mkey = ks.mkey_for(tn.flip());

        if let Some(mv) = self.find_complete_1ply_mate(pos) {
            let (an, dc) = self.one_ply_bounds(pos, mv, def_mkey);
            self.bounds.insert_proven(ks.zkey, an, dc, 1, mv);
            return Some(1);
        }
        self.bounds.insert_disproven(ks.zkey, att_mkey, 1);

        let ub = if initial_ub < 3 {
            3
        } else if initial_ub % 2 == 0 {
            initial_ub.saturating_add(1)
        } else {
            initial_ub
        };

        let (mut lo, mut hi) = if ub == 3 {
            let mut cur_lo = 3u16;
            let mut cur_hi = 3u16;
            loop {
                match self.prove_or_within(pos, cur_hi)? {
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
            match self.prove_or_within(pos, ub - 2)? {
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
                        match self.prove_or_within(pos, cur_hi)? {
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
            match self.prove_or_within(pos, mid)? {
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

    fn certify_and_node<P: PositionBackend>(&mut self, pos: &P, min_even: u16) -> Option<u16> {
        let base_even = if min_even == 0 {
            2
        } else if min_even % 2 == 1 {
            min_even + 1
        } else {
            min_even
        };

        let mut lo_even = match self.prove_and_within(pos, base_even - 2)? {
            Ok(actual_ub) => {
                let mut l = 0u16;
                let mut h = if actual_ub % 2 == 0 {
                    actual_ub
                } else {
                    actual_ub + 1
                };
                while l < h {
                    let mid = ((l + h) / 2) & !1;
                    match self.prove_and_within(pos, mid)? {
                        Ok(u) => {
                            h = if u % 2 == 0 { u } else { u + 1 }.min(mid);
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
            match self.prove_and_within(pos, hi_even)? {
                Ok(actual_ub) => {
                    let h = if actual_ub % 2 == 0 {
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
            match self.prove_and_within(pos, mid)? {
                Ok(u) => {
                    let h = if u % 2 == 0 { u } else { u + 1 };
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

    fn certify_along_pv_spine<P: PositionBackend>(&mut self, root: &P, hint_pv: &[Move]) -> Option<u16> {
        if hint_pv.is_empty() || hint_pv.len() % 2 == 0 {
            return None;
        }
        let mut spine: Vec<P> = Vec::with_capacity(hint_pv.len() + 1);
        let mut cur = root.clone();
        spine.push(cur.clone());
        for &mv in hint_pv {
            cur = cur.move_forward(mv);
            spine.push(cur.clone());
        }

        let mut term_ev = self.acquire_items();
        spine.last()?.generate_evasion_simple_fast(&mut term_ev);
        let is_term_mate = term_ev.is_empty();
        self.release_items(term_ev);
        if !is_term_mate {
            return None;
        }

        let att_tn = root.turn();
        let def_tn = att_tn.flip();
        {
            let last = spine.last()?;
            let ks = last.key_state();
            let dc = restrict_def_cap_for_absent_drops(last, ks.mkey_for(def_tn), DEF_UNLIMITED);
            self.bounds
                .insert_proven(ks.zkey, MKey::EMPTY, dc, 0, Move::default());
        }

        let mut next_val: u16 = 0;
        for k in (0..hint_pv.len()).rev() {
            if self.suspend {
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
                next_val = self.certify_or_node(pos_k, ub_hint)?;
            } else {
                next_val = self.certify_and_node(pos_k, next_val.saturating_add(1))?;
            }
        }

        Some(next_val)
    }

    fn extract_exact_pv<P: PositionBackend>(&mut self, root: &P, opt_ply: u16) -> Option<Vec<Move>> {
        let mut pv = Vec::with_capacity(opt_ply as usize);
        let mut cur = root.clone();
        let mut rem = opt_ply;
        let att_tn = root.turn();
        let def_tn = att_tn.flip();

        while rem > 0 {
            if self.suspend {
                return None;
            }
            if rem % 2 == 1 {
                if rem == 1 {
                    let mv = self.find_complete_1ply_mate(&cur)?;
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
                    let mut checks = self.acquire_items();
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
                let mut evasions = self.acquire_items();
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
                                .lookup_disproven(cks.zkey, cks.mkey_for(att_tn), disproof_rem)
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

    pub fn solve_exact_with_pv<P: PositionBackend>(
        &mut self,
        root: &P,
        initial_ub: u16,
        hint_pv: &[Move],
    ) -> ExactMinimaxOutcome {
        if let Some(mv) = self.find_complete_1ply_mate(root) {
            return ExactMinimaxOutcome::Mate {
                steps: 1,
                pv: vec![mv],
                nodes: self.nodes,
            };
        }

        let opt_steps = if let Some(s) = self.certify_along_pv_spine(root, hint_pv) {
            s
        } else {
            if self.suspend {
                return ExactMinimaxOutcome::Suspended { nodes: self.nodes };
            }
            let Some(s) = self.certify_or_node(root, initial_ub) else {
                return ExactMinimaxOutcome::Suspended { nodes: self.nodes };
            };
            s
        };

        let Some(pv) = self.extract_exact_pv(root, opt_steps) else {
            return ExactMinimaxOutcome::Suspended { nodes: self.nodes };
        };

        ExactMinimaxOutcome::Mate {
            steps: opt_steps,
            pv,
            nodes: self.nodes,
        }
    }

    pub fn solve_exact<P: PositionBackend>(
        &mut self,
        root: &P,
        initial_ub: u16,
    ) -> ExactMinimaxOutcome {
        self.solve_exact_with_pv(root, initial_ub, &[])
    }
}
