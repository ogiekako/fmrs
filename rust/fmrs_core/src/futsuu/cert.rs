//! Attacker forced-mate strategy (`σ`) & `σ`-longest PV certificate builder for Lean 4 verification
//! (`Fmrs.Proofs.verifySigmaLongestCertB` / `lake exe fmrs --verify-futsuu-cert`).

use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::{Hash, Hasher};

use crate::futsuu::backend::PositionBackend;
use crate::futsuu::fmrs_backend::{move_to_movement, FmrsPos};
use crate::futsuu::solver::Solver;
use crate::futsuu::types::{MKey, Move, SearchConfig, Turn};
use crate::piece::Color;
use crate::position::position::PositionAux;
use crate::position::{Movement, Square};

/// Target witness for a legal White evasion edge from an AND node in a `σ`-longest certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SigmaEdgeTarget {
    /// Exact full-position match to explicit certified OR node `idx`.
    Node(usize),
    /// Two-sided hand-dominance match (`p'.bh >= base.bh && p'.wh <= base.wh` on same board)
    /// to explicit certified OR node `idx`.
    Dom(usize),
    /// Unexpanded OR leaf (`or_height == 1`, board disjoint from all `or_height > 1` explicit nodes)
    /// with immediate 1-ply checkmating move.
    Mate1(Move),
}

/// Explicit OR node in a `σ`-longest certificate (indexed in top-down discovery order from `root = 0`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SigmaOrNode {
    pub parent_idx: usize,
    pub parent_ev: Move,
    pub relax_hands: Option<(MKey, MKey)>,
    pub check_move: Move,
    pub or_height: usize,
    pub edges: Vec<(Move, SigmaEdgeTarget)>,
}

/// Complete `σ`-longest forced-mate strategy certificate paired with a `σ`-longest checkmating PV.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SigmaLongestCert {
    pub nodes: Vec<SigmaOrNode>,
    pub pv: Vec<Move>,
}

impl SigmaLongestCert {
    /// Exact worst-case defender resistance plies under `σ` at `root` (`== self.pv.len()`).
    #[inline]
    pub fn root_height(&self) -> usize {
        self.nodes.first().map_or(0, |n| n.or_height)
    }

    /// Encode `(root, self.pv, self.nodes)` as a single whitespace-delimited line accepted by
    /// `lake exe fmrs --verify-futsuu-cert`.
    pub fn encode_lean_line(&self, root: &FmrsPos) -> String {
        encode_sigma_cert_line_with_pv(root, &self.nodes, &self.pv)
    }
}

#[derive(Clone, Copy, Eq)]
struct BoardKey {
    zkey: u64,
    board: [u8; 81],
    turn: Turn,
}

impl PartialEq for BoardKey {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.zkey == other.zkey && self.turn == other.turn && self.board == other.board
    }
}

impl Hash for BoardKey {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.zkey.hash(state);
        (self.turn as u8).hash(state);
    }
}

#[derive(Clone, Copy, Eq)]
struct FullPosKey {
    bkey: BoardKey,
    sente_hand: MKey,
    gote_hand: MKey,
}

impl FullPosKey {
    #[inline]
    fn of<P: PositionBackend>(pos: &P) -> Self {
        let mut board = [0u8; 81];
        for (sq, slot) in board.iter_mut().enumerate() {
            *slot = pos.board_at(sq);
        }
        Self {
            bkey: BoardKey {
                zkey: pos.zkey(),
                board,
                turn: pos.turn(),
            },
            sente_hand: pos.mkey(Turn::Sente),
            gote_hand: pos.mkey(Turn::Gote),
        }
    }

    /// True iff `self` dominates `base` (`self.board == base.board`, `self.bh >= base.bh`, `base.wh >= self.wh`).
    #[inline]
    fn dominates(&self, base: &Self) -> bool {
        self.bkey == base.bkey
            && self.sente_hand.ge_all(base.sente_hand)
            && base.gote_hand.ge_all(self.gote_hand)
    }
}

impl PartialEq for FullPosKey {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.sente_hand == other.sente_hand
            && self.gote_hand == other.gote_hand
            && self.bkey == other.bkey
    }
}

impl Hash for FullPosKey {
    #[inline]
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.bkey.zkey.hash(state);
        self.sente_hand.0.hash(state);
        self.gote_hand.0.hash(state);
        (self.bkey.turn as u8).hash(state);
    }
}

#[derive(Clone, Copy)]
enum RawEdge {
    Node(FullPosKey),
    Dom {
        base_key: FullPosKey,
        relax_hands: Option<(MKey, MKey)>,
    },
    Mate1 {
        target_key: FullPosKey,
        check_mv: Move,
    },
}

struct RawSolvedOr {
    check_mv: Move,
    or_height: usize,
    edges: Vec<(Move, RawEdge, usize)>,
}

type ExactSigmaMemo = HashMap<FullPosKey, (Move, usize, Option<(Move, FmrsPos)>)>;
type FinalizeOrderItem = (FullPosKey, usize, Move, Option<(MKey, MKey)>);

struct CertBuilder<'a> {
    warm_solver: &'a mut Solver,
    aux_solver: Option<Solver>,
    pv_choice: HashMap<FullPosKey, Move>,
    pv_or_keys: HashSet<FullPosKey>,
    solved_or: HashMap<FullPosKey, RawSolvedOr>,
    solved_by_board: HashMap<BoardKey, Vec<FullPosKey>>,
    gt1_boards: HashSet<BoardKey>,
    visiting: HashSet<FullPosKey>,
    dead_leaves: HashSet<FullPosKey>,
}

impl<'a> CertBuilder<'a> {
    fn new(warm_solver: &'a mut Solver, root: &FmrsPos, pv_hint: &[Move]) -> Self {
        let mut pv_choice = HashMap::with_capacity(pv_hint.len() / 2 + 16);
        let mut pv_or_keys = HashSet::with_capacity(pv_hint.len() / 2 + 16);
        let mut cur = root.clone();
        for (ply, &mv) in pv_hint.iter().enumerate() {
            if ply % 2 == 0 && cur.turn() == Turn::Sente {
                let k = FullPosKey::of(&cur);
                pv_choice.entry(k).or_insert(mv);
                pv_or_keys.insert(k);
            }
            cur = cur.move_forward(mv);
        }
        Self {
            warm_solver,
            aux_solver: None,
            pv_choice,
            pv_or_keys,
            solved_or: HashMap::with_capacity(pv_hint.len() + 64),
            solved_by_board: HashMap::with_capacity(pv_hint.len() + 64),
            gt1_boards: HashSet::with_capacity(pv_hint.len() + 64),
            visiting: HashSet::with_capacity(pv_hint.len() / 2 + 32),
            dead_leaves: HashSet::new(),
        }
    }

    fn ensure_aux_solver(&mut self) -> &mut Solver {
        self.aux_solver.get_or_insert_with(|| {
            Solver::new(SearchConfig {
                hash_mb: 16,
                threads: 1,
                n_make_tree: 0,
                search_level: 0,
                use_ml_ordering: true,
                use_ni_cache: false,
                use_cycle_skip: false,
                ..Default::default()
            })
        })
    }

    /// Find an already-solved explicit OR node `base_key` on `c_key.bkey` dominated by `c_key`
    /// (`c_key ⪰ base_key`), choosing the minimum `or_height`.
    fn find_dominating_solved(&self, c_key: &FullPosKey) -> Option<(FullPosKey, usize)> {
        let list = self.solved_by_board.get(&c_key.bkey)?;
        let mut best: Option<(FullPosKey, usize)> = None;
        for &bk in list {
            if c_key.dominates(&bk) {
                let h = self.solved_or[&bk].or_height;
                if best.is_none_or(|(_, bh)| h < bh) {
                    best = Some((bk, h));
                }
            }
        }
        best
    }

    /// Compute the minimum valid `or_height >= raw_height` for `key` that strictly respects
    /// `domOrderOkB` against all existing nodes on `key.bkey`, or `None` if an existing node
    /// `other ⪰ key` already has `other.or_height >= upper_cap` where `key` must stay below `other`.
    fn adjust_height_for_non_shadowing(&self, key: &FullPosKey, mut h: usize) -> Option<usize> {
        let Some(list) = self.solved_by_board.get(&key.bkey) else {
            return Some(h);
        };
        // 1. For any `other` with `other ⪰ key` (`other != key`), we MUST have `other.or_height < h`!
        for &other in list {
            if other != *key && other.dominates(key) {
                let oh = self.solved_or[&other].or_height;
                if h <= oh {
                    if self.pv_or_keys.contains(key) {
                        // Cannot inflate a `pv_hint` node's height!
                        return None;
                    }
                    h = oh + 2;
                }
            }
        }
        // 2. For any `other` with `key ⪰ other` (`other != key`), we MUST have `h < other.or_height`!
        for &other in list {
            if other != *key && key.dominates(&other) {
                let oh = self.solved_or[&other].or_height;
                if h >= oh {
                    return None;
                }
            }
        }
        Some(h)
    }

    fn record_solved_or(&mut self, key: FullPosKey, info: RawSolvedOr) {
        if info.or_height > 1 {
            self.gt1_boards.insert(key.bkey);
        }
        self.solved_by_board.entry(key.bkey).or_default().push(key);
        self.solved_or.insert(key, info);
    }

    fn try_expand_check_move(
        &mut self,
        pos: &FmrsPos,
        key: FullPosKey,
        check_mv: Move,
        dropped_on: Option<(usize, u8)>,
    ) -> Option<usize> {
        let q = pos.move_forward(check_mv);
        let mut ev_items = Vec::with_capacity(16);
        q.generate_evasion_simple_fast(&mut ev_items);
        if ev_items.is_empty() {
            let adj_h = self.adjust_height_for_non_shadowing(&key, 1)?;
            self.record_solved_or(
                key,
                RawSolvedOr {
                    check_mv,
                    or_height: adj_h,
                    edges: Vec::new(),
                },
            );
            return Some(adj_h);
        }

        // Check whether `check_mv` just recaptured a futile drop `(drop_sq, wk)` whose
        // `wk`-cancelled AND-state `q_hyp` is ALREADY proven (`pn == 0`) in `warm_solver`!
        let recap_wk: Option<u8> = match dropped_on {
            Some((drop_sq, wk))
                if !self.pv_or_keys.contains(&key)
                    && check_mv.is_board_move()
                    && check_mv.dest() == drop_sq =>
            {
                let mut q_bh = q.mkey(Turn::Sente);
                let mut q_wh = q.mkey(Turn::Gote);
                if q_bh.get(wk) > 0 {
                    q_bh.dec(wk);
                    q_wh.inc(wk);
                    let q_hyp = q.with_hands(q_bh, q_wh);
                    let ks_hyp = q_hyp.key_state();
                    let mut probe = crate::futsuu::types::MvItem::empty_root();
                    self.warm_solver
                        .lookup_warm_tbase(&ks_hyp, &mut probe, Turn::Sente);
                    if probe.tdata.pn == 0 && probe.tdata.dn != 0 {
                        Some(wk)
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            _ => None,
        };

        let mut ev_moves = Vec::with_capacity(ev_items.len() + 4);
        for it in &ev_items {
            for mv in it.all_moves() {
                ev_moves.push(mv);
            }
        }

        self.visiting.insert(key);
        let mut edges = Vec::with_capacity(ev_moves.len());
        let mut max_ch = 0usize;
        let mut ok = true;

        for ev_mv in ev_moves {
            let p_child = q.move_forward(ev_mv);
            let c_key = FullPosKey::of(&p_child);
            if self.visiting.contains(&c_key) || self.dead_leaves.contains(&c_key) {
                ok = false;
                break;
            }
            // 1. Exact hit
            if let Some(c_info) = self.solved_or.get(&c_key) {
                let ch = c_info.or_height;
                max_ch = max_ch.max(ch);
                edges.push((ev_mv, RawEdge::Node(c_key), ch));
                continue;
            }
            // 2. Two-sided dominance hit on same board (only for non-main-PV nodes)
            if !self.pv_or_keys.contains(&c_key) {
                if let Some((base_key, bh)) = self.find_dominating_solved(&c_key) {
                    max_ch = max_ch.max(bh);
                    edges.push((
                        ev_mv,
                        RawEdge::Dom {
                            base_key,
                            relax_hands: None,
                        },
                        bh,
                    ));
                    continue;
                }
            }
            // 3. Futile-drop recapture relaxation: strip the just-captured `wk` back to `(bh - wk, wh + wk)`
            //    so all 7 piece-drop variations merge into one shared `(q.bh, q.wh)`-derived node!
            if !self.pv_or_keys.contains(&c_key) {
                if let Some(wk) = recap_wk {
                    let mut bh_hyp = p_child.mkey(Turn::Sente);
                    let mut wh_hyp = p_child.mkey(Turn::Gote);
                    if bh_hyp.get(wk) > 0 {
                        bh_hyp.dec(wk);
                        wh_hyp.inc(wk);
                        let p_hyp = p_child.with_hands(bh_hyp, wh_hyp);
                        let hyp_key = FullPosKey::of(&p_hyp);
                        if !self.visiting.contains(&hyp_key) && !self.dead_leaves.contains(&hyp_key)
                        {
                            if let Some(h_info) = self.solved_or.get(&hyp_key) {
                                let ch = h_info.or_height;
                                max_ch = max_ch.max(ch);
                                edges.push((
                                    ev_mv,
                                    RawEdge::Dom {
                                        base_key: hyp_key,
                                        relax_hands: Some((bh_hyp, wh_hyp)),
                                    },
                                    ch,
                                ));
                                continue;
                            }
                            if let Some((base_key, bh)) = self.find_dominating_solved(&hyp_key) {
                                max_ch = max_ch.max(bh);
                                edges.push((
                                    ev_mv,
                                    RawEdge::Dom {
                                        base_key,
                                        relax_hands: None,
                                    },
                                    bh,
                                ));
                                continue;
                            }
                            if let Some(ch) = self.solve_or_inner(&p_hyp, None) {
                                max_ch = max_ch.max(ch);
                                edges.push((
                                    ev_mv,
                                    RawEdge::Dom {
                                        base_key: hyp_key,
                                        relax_hands: Some((bh_hyp, wh_hyp)),
                                    },
                                    ch,
                                ));
                                continue;
                            }
                        }
                    }
                }
            }
            // 4. Inline 1-ply checkmate leaf `.mate1` (when board is not in `gt1_boards`)
            if !self.pv_or_keys.contains(&c_key) && !self.gt1_boards.contains(&c_key.bkey) {
                if let Some(m1) = p_child.find_1ply_mate_simple() {
                    max_ch = max_ch.max(1);
                    edges.push((
                        ev_mv,
                        RawEdge::Mate1 {
                            target_key: c_key,
                            check_mv: m1.mv,
                        },
                        1,
                    ));
                    continue;
                }
            }
            // 5. Full recursive solve (passing `dropped_on` if `ev_mv` was an interposition drop!)
            let child_drop = if ev_mv.is_drop() {
                Some((ev_mv.dest(), ev_mv.hand_ktype()))
            } else {
                None
            };
            if let Some(ch) = self.solve_or_inner(&p_child, child_drop) {
                max_ch = max_ch.max(ch);
                edges.push((ev_mv, RawEdge::Node(c_key), ch));
            } else {
                ok = false;
                break;
            }
        }
        self.visiting.remove(&key);

        if !ok {
            return None;
        }
        let or_height = self.adjust_height_for_non_shadowing(&key, max_ch + 2)?;
        self.record_solved_or(
            key,
            RawSolvedOr {
                check_mv,
                or_height,
                edges,
            },
        );
        Some(or_height)
    }

    fn solve_or(&mut self, pos: &FmrsPos) -> Option<usize> {
        self.solve_or_inner(pos, None)
    }

    fn solve_or_inner(&mut self, pos: &FmrsPos, dropped_on: Option<(usize, u8)>) -> Option<usize> {
        let key = FullPosKey::of(pos);
        if let Some(info) = self.solved_or.get(&key) {
            return Some(info.or_height);
        }
        if self.visiting.contains(&key) || self.dead_leaves.contains(&key) {
            return None;
        }

        let mut checks = Vec::with_capacity(32);
        pos.generate_check_fast(&mut checks);
        if checks.is_empty() {
            self.dead_leaves.insert(key);
            return None;
        }

        let push_unique = |v: &mut Vec<Move>, mv: Move| {
            if !v.contains(&mv) {
                v.push(mv);
            }
        };

        let mut cands: Vec<Move> = Vec::with_capacity(8);
        if let Some(&hint_mv) = self.pv_choice.get(&key) {
            if checks.iter().any(|it| it.head_move() == hint_mv) {
                push_unique(&mut cands, hint_mv);
            }
        }
        if let Some(m1) = pos.find_1ply_mate_simple() {
            push_unique(&mut cands, m1.mv);
        }

        // If `pos` immediately follows an interposition drop onto `drop_sq`, prioritize recapture
        // checks onto `drop_sq` whose hypothetical `(q.bh, q.wh)` state is proven in `warm_solver`!
        if let Some((drop_sq, wk)) = dropped_on {
            if !self.pv_or_keys.contains(&key) {
                let mut recap_hits: Vec<(u16, Move)> = Vec::new();
                for item in &checks {
                    let hm = item.head_move();
                    if hm.is_board_move() && hm.dest() == drop_sq {
                        let q_real = pos.move_forward(hm);
                        let mut bh_h = q_real.mkey(Turn::Sente);
                        let mut wh_h = q_real.mkey(Turn::Gote);
                        if bh_h.get(wk) > 0 {
                            bh_h.dec(wk);
                            wh_h.inc(wk);
                            let q_hyp = q_real.with_hands(bh_h, wh_h);
                            let mut probe_item = item.clone();
                            let ks_hyp = q_hyp.key_state();
                            self.warm_solver.lookup_warm_tbase(
                                &ks_hyp,
                                &mut probe_item,
                                Turn::Sente,
                            );
                            if probe_item.tdata.pn == 0 && probe_item.tdata.dn != 0 {
                                recap_hits.push((probe_item.tdata.sh, hm));
                            }
                        }
                    }
                }
                recap_hits.sort_unstable_by_key(|&(sh, _)| sh);
                for (_, mv) in recap_hits {
                    push_unique(&mut cands, mv);
                }
            }
        }

        let mut warm_hits: Vec<(bool, bool, u16, Move)> = Vec::new();
        for item in &mut checks {
            let cks = pos.key_forward_item(item);
            self.warm_solver.lookup_warm_tbase(&cks, item, Turn::Sente);
            if item.tdata.pn == 0 && item.tdata.dn != 0 {
                warm_hits.push((item.cu(), !item.pr(), item.tdata.sh, item.head_move()));
            }
        }
        warm_hits.sort_unstable_by_key(|&(cu, not_pr, sh, _)| (cu, not_pr, sh));
        for (_, _, _, mv) in warm_hits {
            push_unique(&mut cands, mv);
        }

        if let Some(aux) = self.aux_solver.as_mut() {
            let mut aux_hits: Vec<(bool, bool, u16, Move)> = Vec::new();
            for item in &mut checks {
                let cks = pos.key_forward_item(item);
                aux.lookup_warm_tbase(&cks, item, Turn::Sente);
                if item.tdata.pn == 0 && item.tdata.dn != 0 {
                    aux_hits.push((item.cu(), !item.pr(), item.tdata.sh, item.head_move()));
                }
            }
            aux_hits.sort_unstable_by_key(|&(cu, not_pr, sh, _)| (cu, not_pr, sh));
            for (_, _, _, mv) in aux_hits {
                push_unique(&mut cands, mv);
            }
        }

        let mut tried: Vec<Move> = Vec::with_capacity(cands.len() + 4);
        for mv in cands {
            tried.push(mv);
            if let Some(h) = self.try_expand_check_move(pos, key, mv, dropped_on) {
                return Some(h);
            }
        }

        let sub_root = pos.clone().with_count(0);
        let verdict = self.ensure_aux_solver().prove_or_fast_warm(&sub_root);
        if verdict != Some(true) {
            if verdict == Some(false) {
                self.dead_leaves.insert(key);
            }
            return None;
        }

        let mut fallback_cands: Vec<Move> = Vec::new();
        if let Some(aux) = self.aux_solver.as_mut() {
            let mut aux_hits: Vec<(u16, Move)> = Vec::new();
            for item in &mut checks {
                let hm = item.head_move();
                if tried.contains(&hm) {
                    continue;
                }
                let cks = sub_root.key_forward_item(item);
                aux.lookup_warm_tbase(&cks, item, Turn::Sente);
                if item.tdata.pn == 0 && item.tdata.dn != 0 {
                    aux_hits.push((item.tdata.sh, hm));
                }
            }
            aux_hits.sort_unstable_by_key(|&(sh, _)| sh);
            for (_, mv) in aux_hits {
                fallback_cands.push(mv);
            }

            // If `sub_root` itself hit `super_tsumi` at the OR level in `aux.tbase` before expanding
            // its child AND-nodes, probe candidate checks directly with escalating node budgets!
            if fallback_cands.is_empty() {
                'budget: for cap in [256u64, 4096, 65_536, 2_000_000] {
                    for item in &mut checks {
                        let hm = item.head_move();
                        if tried.contains(&hm) || item.tdata.dn == 0 {
                            continue;
                        }
                        let q_and = sub_root.move_forward(hm);
                        if aux.prove_and_fast_warm(&q_and, item, cap) {
                            fallback_cands.push(hm);
                            break 'budget;
                        }
                    }
                }
            }
        }

        for mv in fallback_cands {
            if let Some(h) = self.try_expand_check_move(pos, key, mv, dropped_on) {
                return Some(h);
            }
        }
        None
    }

    fn matches_pv_and_longest(&self, root: &FmrsPos, pv: &[Move], root_height: usize) -> bool {
        if pv.len() != root_height || pv.is_empty() || pv.len().is_multiple_of(2) {
            return false;
        }
        let mut cur_key = FullPosKey::of(root);
        let mut i = 0usize;
        while i < pv.len() {
            let Some(info) = self.solved_or.get(&cur_key) else {
                return false;
            };
            if info.check_mv != pv[i] {
                return false;
            }
            if i + 1 == pv.len() {
                return info.edges.is_empty();
            }
            let ev_mv = pv[i + 1];
            let Some(&(_, raw_targ, _)) = info.edges.iter().find(|&&(em, _, _)| em == ev_mv) else {
                return false;
            };
            match raw_targ {
                RawEdge::Node(next_k) => {
                    cur_key = next_k;
                }
                RawEdge::Dom { .. } | RawEdge::Mate1 { .. } => {
                    return false;
                }
            }
            i += 2;
        }
        false
    }

    /// Promote any `.mate1` leaf whose board later entered `gt1_boards` into an explicit
    /// `or_height >= 1` OR node in `solved_or` (respecting `domOrderOkB`!) so `.mate1` targets
    /// remain 100% disjoint from `gt1SortedBoardKeys`!
    fn promote_conflicting_mate1_leaves(&mut self) {
        let keys: Vec<FullPosKey> = self.solved_or.keys().copied().collect();
        for k in keys {
            let parent_h = self.solved_or[&k].or_height;
            let len = self.solved_or[&k].edges.len();
            for ei in 0..len {
                let (ev_mv, raw_targ, _) = self.solved_or[&k].edges[ei];
                if let RawEdge::Mate1 {
                    target_key,
                    check_mv,
                } = raw_targ
                {
                    if self.gt1_boards.contains(&target_key.bkey) {
                        let leaf_h = if let Some(existing) = self.solved_or.get(&target_key) {
                            existing.or_height
                        } else {
                            let h = self
                                .adjust_height_for_non_shadowing(&target_key, 1)
                                .unwrap_or(1);
                            self.record_solved_or(
                                target_key,
                                RawSolvedOr {
                                    check_mv,
                                    or_height: h,
                                    edges: Vec::new(),
                                },
                            );
                            h
                        };
                        // Note: if `leaf_h` had to be bumped above `parent_h - 2`, bump `parent_h`?
                        // Actually `leaf_h` is only bumped if some `other ⪰ target_key` on `bkey` has `oh >= 1`;
                        // check `leaf_h + 2 <= parent_h`:
                        debug_assert!(leaf_h + 2 <= parent_h);
                        self.solved_or.get_mut(&k).unwrap().edges[ei] =
                            (ev_mv, RawEdge::Node(target_key), leaf_h);
                    }
                }
            }
        }
    }

    /// Extract the exact `σ`-longest playout using Branch-and-Bound over the certified upper bounds
    /// in `solved_or`, and materialize every OR state along that longest playout as an explicit
    /// `.node` chain from `root` down to checkmate.
    fn extract_exact_sigma_longest_pv_and_tighten(
        &mut self,
        root: &FmrsPos,
        pv_hint: &[Move],
    ) -> Vec<Move> {
        let mut hint_ev_at: HashMap<FullPosKey, Move> = HashMap::new();
        let mut hcur = root.clone();
        for (ply, &mv) in pv_hint.iter().enumerate() {
            if ply % 2 == 0 && ply + 1 < pv_hint.len() {
                hint_ev_at
                    .entry(FullPosKey::of(&hcur))
                    .or_insert(pv_hint[ply + 1]);
            }
            hcur = hcur.move_forward(mv);
        }

        // Pre-assign stable tie-break ranks `0 .. N` so `pick_induced_sigma_move` matches
        // Lean's `(orHeight, idx)` lexicographic tie-breaking.
        let mut base_rank: HashMap<FullPosKey, usize> =
            HashMap::with_capacity(self.solved_or.len());
        for (rk, &k) in self.solved_or.keys().enumerate() {
            base_rank.insert(k, rk + 1_000_000);
        }

        let mut exact_memo: ExactSigmaMemo = HashMap::with_capacity(pv_hint.len() + 64);
        self.eval_exact_sigma_bnb(root, &hint_ev_at, &base_rank, 0, &mut exact_memo);

        let mut out_pv = Vec::new();
        let mut pv_chain_positions: Vec<(FmrsPos, Move, usize)> = Vec::new();
        let mut cur_pos = root.clone();
        loop {
            let cur_key = FullPosKey::of(&cur_pos);
            let (chk_mv, exact_h, best_ev_opt) = exact_memo[&cur_key].clone();
            pv_chain_positions.push((cur_pos.clone(), chk_mv, exact_h));
            out_pv.push(chk_mv);
            let Some((best_ev, next_pos)) = best_ev_opt else {
                break;
            };
            out_pv.push(best_ev);
            cur_pos = next_pos;
        }

        // Materialize any OR states along `out_pv` that were previously compressed via `.dom` or `.mate1`
        for (p_or, chk_mv, exact_h) in &pv_chain_positions {
            let cur_key = FullPosKey::of(p_or);
            if !self.solved_or.contains_key(&cur_key) {
                let q = p_or.move_forward(*chk_mv);
                let mut ev_items = Vec::new();
                q.generate_evasion_simple_fast(&mut ev_items);
                let mut edges = Vec::new();
                let mut max_ub = 0usize;
                for it in &ev_items {
                    for em in it.all_moves() {
                        let pc = q.move_forward(em);
                        let ck = FullPosKey::of(&pc);
                        if let Some(ci) = self.solved_or.get(&ck) {
                            max_ub = max_ub.max(ci.or_height);
                            edges.push((em, RawEdge::Node(ck), ci.or_height));
                        } else if let Some((bk, bh)) = self.find_dominating_solved(&ck) {
                            max_ub = max_ub.max(bh);
                            edges.push((
                                em,
                                RawEdge::Dom {
                                    base_key: bk,
                                    relax_hands: None,
                                },
                                bh,
                            ));
                        } else if let Some(m1) = pc.find_1ply_mate_simple() {
                            max_ub = max_ub.max(1);
                            edges.push((
                                em,
                                RawEdge::Mate1 {
                                    target_key: ck,
                                    check_mv: m1.mv,
                                },
                                1,
                            ));
                        } else {
                            let ch = self
                                .solve_or_inner(&pc, None)
                                .expect("evasion along winning σ must be solvable");
                            max_ub = max_ub.max(ch);
                            edges.push((em, RawEdge::Node(ck), ch));
                        }
                    }
                }
                let h_decl = if edges.is_empty() {
                    (*exact_h).max(1)
                } else {
                    (*exact_h).max(max_ub + 2)
                };
                self.record_solved_or(
                    cur_key,
                    RawSolvedOr {
                        check_mv: *chk_mv,
                        or_height: h_decl,
                        edges,
                    },
                );
            }
        }

        // Link `RawEdge::Node` along `out_pv` and propagate tight `or_height = out_pv.len() - 2*t`
        // bottom-up along `out_pv` (when all sibling edges at `p_t` have `edge_h <= exact_h - 2`,
        // tightening `edge_h` bottom-up if any sibling `.dom` had a looser upper bound!).
        for t in (0..pv_chain_positions.len()).rev() {
            let (ref p_or, chk_mv, exact_h) = pv_chain_positions[t];
            let pk = FullPosKey::of(p_or);
            if t + 1 < pv_chain_positions.len() {
                let ev = out_pv[2 * t + 1];
                let next_k = FullPosKey::of(&pv_chain_positions[t + 1].0);
                let next_h = self.solved_or[&next_k].or_height;
                if let Some(info) = self.solved_or.get_mut(&pk) {
                    if let Some(edge) = info.edges.iter_mut().find(|e| e.0 == ev) {
                        edge.1 = RawEdge::Node(next_k);
                        edge.2 = next_h;
                    }
                }
            }
            // If any sibling edge at `pk` still has a loose upper bound `> exact_h - 2`, tighten it!
            let want_max_ch = exact_h.saturating_sub(2);
            let q = p_or.move_forward(chk_mv);
            let num_edges = self.solved_or[&pk].edges.len();
            for ei in 0..num_edges {
                let (em, raw_t, cur_ub) = self.solved_or[&pk].edges[ei];
                if cur_ub > want_max_ch {
                    let pc = q.move_forward(em);
                    let true_ch =
                        self.eval_exact_sigma_bnb(&pc, &hint_ev_at, &base_rank, 0, &mut exact_memo);
                    debug_assert!(true_ch <= want_max_ch);
                    // Materialize or tighten `raw_t` so its declared `or_height` is `<= want_max_ch`!
                    let ck = FullPosKey::of(&pc);
                    match raw_t {
                        RawEdge::Node(tk) => {
                            self.tighten_node_height(
                                &pc,
                                tk,
                                true_ch,
                                &hint_ev_at,
                                &base_rank,
                                &mut exact_memo,
                            );
                            let new_h = self.solved_or[&tk].or_height;
                            self.solved_or.get_mut(&pk).unwrap().edges[ei].2 = new_h;
                        }
                        RawEdge::Dom { .. } | RawEdge::Mate1 { .. } => {
                            // Materialize `pc` directly with tight `true_ch`!
                            self.tighten_node_height(
                                &pc,
                                ck,
                                true_ch,
                                &hint_ev_at,
                                &base_rank,
                                &mut exact_memo,
                            );
                            let new_h = self.solved_or[&ck].or_height;
                            self.solved_or.get_mut(&pk).unwrap().edges[ei] =
                                (em, RawEdge::Node(ck), new_h);
                        }
                    }
                }
            }
            if let Some(info) = self.solved_or.get_mut(&pk) {
                info.or_height = exact_h;
            }
        }

        out_pv
    }

    fn tighten_node_height(
        &mut self,
        pos: &FmrsPos,
        key: FullPosKey,
        true_h: usize,
        hint_ev_at: &HashMap<FullPosKey, Move>,
        base_rank: &HashMap<FullPosKey, usize>,
        exact_memo: &mut ExactSigmaMemo,
    ) {
        if !self.solved_or.contains_key(&key) {
            let chk_mv = exact_memo[&key].0;
            let q = pos.move_forward(chk_mv);
            let mut ev_items = Vec::new();
            q.generate_evasion_simple_fast(&mut ev_items);
            let mut edges = Vec::new();
            for it in &ev_items {
                for em in it.all_moves() {
                    let pc = q.move_forward(em);
                    let ck = FullPosKey::of(&pc);
                    if let Some(ci) = self.solved_or.get(&ck) {
                        edges.push((em, RawEdge::Node(ck), ci.or_height));
                    } else if let Some((bk, bh)) = self.find_dominating_solved(&ck) {
                        edges.push((
                            em,
                            RawEdge::Dom {
                                base_key: bk,
                                relax_hands: None,
                            },
                            bh,
                        ));
                    } else if let Some(m1) = pc.find_1ply_mate_simple() {
                        edges.push((
                            em,
                            RawEdge::Mate1 {
                                target_key: ck,
                                check_mv: m1.mv,
                            },
                            1,
                        ));
                    } else {
                        let ch = self.solve_or_inner(&pc, None).unwrap();
                        edges.push((em, RawEdge::Node(ck), ch));
                    }
                }
            }
            self.record_solved_or(
                key,
                RawSolvedOr {
                    check_mv: chk_mv,
                    or_height: true_h,
                    edges,
                },
            );
        }
        if self.solved_or[&key].or_height <= true_h {
            return;
        }
        let chk_mv = self.solved_or[&key].check_mv;
        let want_ch = true_h.saturating_sub(2);
        let q = pos.move_forward(chk_mv);
        let num_edges = self.solved_or[&key].edges.len();
        for ei in 0..num_edges {
            let (em, raw_t, cur_ub) = self.solved_or[&key].edges[ei];
            if cur_ub > want_ch {
                let pc = q.move_forward(em);
                let c_true = self.eval_exact_sigma_bnb(&pc, hint_ev_at, base_rank, 0, exact_memo);
                let ck = FullPosKey::of(&pc);
                match raw_t {
                    RawEdge::Node(tk) => {
                        self.tighten_node_height(
                            &pc, tk, c_true, hint_ev_at, base_rank, exact_memo,
                        );
                        let nh = self.solved_or[&tk].or_height;
                        self.solved_or.get_mut(&key).unwrap().edges[ei].2 = nh;
                    }
                    RawEdge::Dom { .. } | RawEdge::Mate1 { .. } => {
                        self.tighten_node_height(
                            &pc, ck, c_true, hint_ev_at, base_rank, exact_memo,
                        );
                        let nh = self.solved_or[&ck].or_height;
                        self.solved_or.get_mut(&key).unwrap().edges[ei] =
                            (em, RawEdge::Node(ck), nh);
                    }
                }
            }
        }
        if let Some(info) = self.solved_or.get_mut(&key) {
            info.or_height = true_h;
        }
    }

    fn upper_bound_of_pos(&self, pos: &FmrsPos, key: &FullPosKey) -> usize {
        if let Some(info) = self.solved_or.get(key) {
            return info.or_height;
        }
        if let Some((_, bh)) = self.find_dominating_solved(key) {
            return bh;
        }
        let _ = pos;
        1
    }

    fn pick_induced_sigma_move(
        &self,
        pos: &FmrsPos,
        key: &FullPosKey,
        base_rank: &HashMap<FullPosKey, usize>,
    ) -> Move {
        if let Some(list) = self.solved_by_board.get(&key.bkey) {
            let mut best: Option<((usize, usize), Move)> = None;
            for &bk in list {
                if key.dominates(&bk) {
                    let info = &self.solved_or[&bk];
                    let rk = base_rank.get(&bk).copied().unwrap_or(usize::MAX);
                    let score = (info.or_height, rk);
                    if best.is_none_or(|(bs, _)| score < bs) {
                        best = Some((score, info.check_mv));
                    }
                }
            }
            if let Some((_, mv)) = best {
                return mv;
            }
        }
        pos.find_1ply_mate_simple()
            .expect("unrepresented reachable OR state under σ must have 1-ply mate")
            .mv
    }

    /// Branch-and-Bound exact `σ` height evaluator:
    /// whenever `ub_of_pos(child) <= cutoff_ch`, skips evaluating `child` in O(1)!
    fn eval_exact_sigma_bnb(
        &self,
        pos: &FmrsPos,
        hint_ev_at: &HashMap<FullPosKey, Move>,
        base_rank: &HashMap<FullPosKey, usize>,
        cutoff_h: usize,
        memo: &mut ExactSigmaMemo,
    ) -> usize {
        let key = FullPosKey::of(pos);
        if let Some((_, h, _)) = memo.get(&key) {
            return *h;
        }
        let ub_self = self.upper_bound_of_pos(pos, &key);
        if ub_self <= cutoff_h {
            return ub_self;
        }
        let chk_mv = self.pick_induced_sigma_move(pos, &key, base_rank);
        let q = pos.move_forward(chk_mv);
        let mut ev_items = Vec::new();
        q.generate_evasion_simple_fast(&mut ev_items);
        if ev_items.is_empty() {
            memo.insert(key, (chk_mv, 1, None));
            return 1;
        }

        let pref_ev = hint_ev_at.get(&key).copied();
        let mut cands: Vec<(usize, bool, Move, FmrsPos)> = Vec::with_capacity(ev_items.len() + 4);
        for it in &ev_items {
            for ev in it.all_moves() {
                let pc = q.move_forward(ev);
                let ck = FullPosKey::of(&pc);
                let ub_c = self.upper_bound_of_pos(&pc, &ck);
                cands.push((ub_c, Some(ev) == pref_ev, ev, pc));
            }
        }
        // Sort descending by `(is_hint_first_if_close, ub_c)` — specifically descending `(ub_c, is_pref)`
        // so the tightest upper bound / main PV line sets `best_ch` immediately!
        cands.sort_unstable_by_key(|a| std::cmp::Reverse((a.0, a.1)));

        let mut best_ch = cutoff_h.saturating_sub(2);
        let mut best: Option<(usize, Move, FmrsPos)> = None;
        for (ub_c, _, ev, pc) in cands {
            if best.is_some() && ub_c <= best_ch {
                // Sound Branch-and-Bound prune: `exact_h(pc) <= ub_c <= best_ch`!
                break;
            }
            let ch = self.eval_exact_sigma_bnb(&pc, hint_ev_at, base_rank, best_ch, memo);
            if best.as_ref().is_none_or(|b| ch > b.0) {
                best_ch = best_ch.max(ch);
                best = Some((ch, ev, pc));
            }
        }
        let (max_ch, best_ev, best_pc) = best.unwrap();
        let h = max_ch + 2;
        // Only memoize exact result when not cut off below `cutoff_h`!
        if h > cutoff_h {
            memo.insert(key, (chk_mv, h, Some((best_ev, best_pc))));
        }
        h
    }

    fn finalize(
        mut self,
        root: &FmrsPos,
        pv_hint: &[Move],
        root_height: usize,
    ) -> SigmaLongestCert {
        self.promote_conflicting_mate1_leaves();

        let pv = if self.matches_pv_and_longest(root, pv_hint, root_height) {
            pv_hint.to_vec()
        } else {
            let p = self.extract_exact_sigma_longest_pv_and_tighten(root, pv_hint);
            self.promote_conflicting_mate1_leaves();
            p
        };

        let root_key = FullPosKey::of(root);
        let dummy_mv = Move::normal(0, 0);
        let mut idx_map: HashMap<FullPosKey, usize> = HashMap::with_capacity(self.solved_or.len());
        let mut order: Vec<FinalizeOrderItem> = Vec::with_capacity(self.solved_or.len());
        let mut queue: VecDeque<FullPosKey> = VecDeque::new();

        // Seed `pv`'s explicit OR chain `[0, 1, ..., m]` FIRST so `pv` nodes always receive the
        // lowest discovery indices on any shared board!
        idx_map.insert(root_key, 0);
        order.push((root_key, 0, dummy_mv, None));
        queue.push_back(root_key);
        {
            let mut cur_p = root.clone();
            let mut cur_i = 0usize;
            let mut step = 0usize;
            while step + 2 < pv.len() {
                let chk = pv[step];
                let ev = pv[step + 1];
                let next_p = cur_p.move_forward(chk).move_forward(ev);
                let next_k = FullPosKey::of(&next_p);
                if self.solved_or.contains_key(&next_k) && !idx_map.contains_key(&next_k) {
                    let new_idx = order.len();
                    idx_map.insert(next_k, new_idx);
                    order.push((next_k, cur_i, ev, None));
                    queue.push_back(next_k);
                    cur_i = new_idx;
                }
                cur_p = next_p;
                step += 2;
            }
        }

        while let Some(k) = queue.pop_front() {
            let cur_idx = idx_map[&k];
            let info = &self.solved_or[&k];
            for &(ev_mv, raw_targ, _) in &info.edges {
                match raw_targ {
                    RawEdge::Node(t_key) => {
                        if self.solved_or.contains_key(&t_key) && !idx_map.contains_key(&t_key) {
                            let new_idx = order.len();
                            idx_map.insert(t_key, new_idx);
                            order.push((t_key, cur_idx, ev_mv, None));
                            queue.push_back(t_key);
                        }
                    }
                    RawEdge::Dom {
                        base_key,
                        relax_hands: Some(rh),
                    } => {
                        if self.solved_or.contains_key(&base_key)
                            && !idx_map.contains_key(&base_key)
                        {
                            let new_idx = order.len();
                            idx_map.insert(base_key, new_idx);
                            order.push((base_key, cur_idx, ev_mv, Some(rh)));
                            queue.push_back(base_key);
                        }
                    }
                    RawEdge::Dom {
                        base_key,
                        relax_hands: None,
                    } => {
                        if self.solved_or.contains_key(&base_key)
                            && !idx_map.contains_key(&base_key)
                        {
                            let rh = (base_key.sente_hand, base_key.gote_hand);
                            let new_idx = order.len();
                            idx_map.insert(base_key, new_idx);
                            order.push((base_key, cur_idx, ev_mv, Some(rh)));
                            queue.push_back(base_key);
                        }
                    }
                    RawEdge::Mate1 { target_key, .. } => {
                        if self.solved_or.contains_key(&target_key)
                            && !idx_map.contains_key(&target_key)
                        {
                            let new_idx = order.len();
                            idx_map.insert(target_key, new_idx);
                            order.push((target_key, cur_idx, ev_mv, None));
                            queue.push_back(target_key);
                        }
                    }
                }
            }
        }

        let mut nodes = Vec::with_capacity(order.len());
        for (k, parent_idx, parent_ev, relax_hands) in order {
            let info = &self.solved_or[&k];
            let mut edges = Vec::with_capacity(info.edges.len());
            for &(ev_mv, raw_targ, _) in &info.edges {
                let target = match raw_targ {
                    RawEdge::Node(t_key) => SigmaEdgeTarget::Node(idx_map[&t_key]),
                    RawEdge::Dom { base_key, .. } => SigmaEdgeTarget::Dom(idx_map[&base_key]),
                    RawEdge::Mate1 {
                        target_key,
                        check_mv,
                    } => {
                        if let Some(&c_idx) = idx_map.get(&target_key) {
                            SigmaEdgeTarget::Node(c_idx)
                        } else {
                            SigmaEdgeTarget::Mate1(check_mv)
                        }
                    }
                };
                edges.push((ev_mv, target));
            }
            nodes.push(SigmaOrNode {
                parent_idx,
                parent_ev,
                relax_hands,
                check_move: info.check_mv,
                or_height: info.or_height,
                edges,
            });
        }

        SigmaLongestCert { nodes, pv }
    }
}

/// Build a closed, acyclic forced-mate strategy certificate `SigmaLongestCert` (and its exact
/// `σ`-longest checkmating PV) from `root`, guided by a warm `Solver` and `pv_hint`.
pub fn build_sigma_longest_cert(
    solver: &mut Solver,
    root: &FmrsPos,
    pv_hint: &[Move],
) -> Option<SigmaLongestCert> {
    if root.turn() != Turn::Sente {
        return None;
    }
    let mut main_or_positions: Vec<FmrsPos> = Vec::with_capacity(pv_hint.len() / 2 + 1);
    let mut cur = root.clone();
    for (ply, &mv) in pv_hint.iter().enumerate() {
        if ply % 2 == 0 && cur.turn() == Turn::Sente {
            main_or_positions.push(cur.clone());
        }
        cur = cur.move_forward(mv);
    }

    let mut builder = CertBuilder::new(solver, root, pv_hint);
    for or_pos in main_or_positions.iter().rev() {
        let _ = builder.solve_or(or_pos);
    }
    let root_height = builder.solve_or(root)?;
    Some(builder.finalize(root, pv_hint, root_height))
}

#[inline]
fn encode_cell_code(pos: &PositionAux, sq: Square) -> u8 {
    if let Some(stone_bb) = pos.stone() {
        if stone_bb.contains(sq) {
            return 1;
        }
    }
    match pos.get(sq) {
        None => 0,
        Some((Color::BLACK, k)) => 2 + (k as u8),
        Some((Color::WHITE, k)) => 16 + (k as u8),
    }
}

#[inline]
fn format_mkey_csv(mk: MKey) -> String {
    format!(
        "{},{},{},{},{},{},{}",
        mk.fu(),
        mk.ky(),
        mk.ke(),
        mk.gi(),
        mk.ki(),
        mk.ka(),
        mk.hi()
    )
}

#[inline]
fn push_mkey_tokens(toks: &mut Vec<String>, mk: MKey) {
    for c in [
        mk.fu(),
        mk.ky(),
        mk.ke(),
        mk.gi(),
        mk.ki(),
        mk.ka(),
        mk.hi(),
    ] {
        toks.push(c.to_string());
    }
}

#[inline]
fn format_core_movement(m: Movement) -> String {
    if m.is_drop() {
        format!("D:{}:{}", m.drop_pos().index(), m.drop_kind() as usize)
    } else {
        format!(
            "M:{}:{}:{}",
            m.source().index(),
            m.dest().index(),
            if m.promote() { 1 } else { 0 }
        )
    }
}

#[inline]
fn format_move(mv: Move) -> String {
    format_core_movement(move_to_movement(mv))
}

/// Encode `(root, pv, nodes)` in the exact single-line wire format consumed by
/// `lake exe fmrs --verify-futsuu-cert`.
pub fn encode_sigma_cert_line_with_pv(
    root: &FmrsPos,
    nodes: &[SigmaOrNode],
    pv: &[Move],
) -> String {
    let paux = root.pos_aux();
    let mut toks = Vec::with_capacity(110 + pv.len() + nodes.len() * 9);
    for idx in 0..81 {
        let sq = Square::from_index(idx);
        toks.push(encode_cell_code(paux, sq).to_string());
    }
    push_mkey_tokens(&mut toks, root.mkey(Turn::Sente));
    push_mkey_tokens(&mut toks, root.mkey(Turn::Gote));
    toks.push(if root.turn() == Turn::Sente { "0" } else { "1" }.to_string());

    toks.push(format!("PV:{}", pv.len()));
    for &mv in pv {
        toks.push(format_move(mv));
    }

    toks.push(format!("NODES:{}", nodes.len()));
    for (idx, nd) in nodes.iter().enumerate() {
        toks.push(nd.parent_idx.to_string());
        if idx == 0 {
            toks.push("M:0:0:0".to_string());
            toks.push("-".to_string());
        } else {
            toks.push(format_move(nd.parent_ev));
            match nd.relax_hands {
                None => toks.push("-".to_string()),
                Some((bh, wh)) => {
                    toks.push(format!("R:{}:{}", format_mkey_csv(bh), format_mkey_csv(wh)))
                }
            }
        }
        toks.push(format_move(nd.check_move));
        toks.push(nd.or_height.to_string());
        toks.push(nd.edges.len().to_string());
        for &(ev_mv, target) in &nd.edges {
            let ev_s = format_move(ev_mv);
            match target {
                SigmaEdgeTarget::Node(c_idx) => {
                    toks.push(format!("{ev_s}@N:{c_idx}"));
                }
                SigmaEdgeTarget::Dom(c_idx) => {
                    toks.push(format!("{ev_s}@D:{c_idx}"));
                }
                SigmaEdgeTarget::Mate1(m1) => {
                    let cm_s = format_move(m1);
                    toks.push(format!("{ev_s}@C:{cm_s}"));
                }
            }
        }
    }
    toks.join(" ")
}
