//! Proof/disproof piece computation and branchless 64-bit sort keys (ported from shtsume's `nbase.c`).

use std::cmp::{Ordering, Reverse};
use std::collections::{HashMap, HashSet};

use smallvec::SmallVec;

use crate::futsuu::backend::PositionBackend;
use crate::futsuu::futsuu_kernel::{
    ancestor_dominates_cycle, disproof_koma_and_mkey, disproof_koma_or_finalize,
    disproof_koma_or_step, disproof_koma_or_unit, disproof_leaf_kind, proof_koma_and_finalize,
    proof_koma_and_step, proof_koma_leaf, proof_koma_or_mkey,
};
use crate::futsuu::types::{
    koma_to_kind, ktype_to_kind, KeyState, MKey, MKeyCmp, Move, MvItem, TData, Turn, FU, GI, HI,
    INFINATE, KA, KE, KI, KY, PROMOTED,
};
use crate::piece::Kind;

/// Branchless 128-bit sort key for OR nodes (attacker / 詰方), encoding exact `u32` `(pn, dn)`
/// plus all 11 tie-breaking levels of `proof_number_comp` into one register-pair comparison.
#[inline(always)]
pub fn or_sort_key(a: &MvItem) -> u128 {
    let pn = u128::from(a.tdata.pn.min(INFINATE));
    let dn_raw = a.tdata.dn.min(INFINATE);
    // Break `pn` ties among `unknown` moves (`0 < pn < INFINATE`) by descending `dn`
    // so forcing checks (hard for defender to refute) stay ahead of easily refuted siblings.
    let dn = if a.tdata.pn > 0 && a.tdata.pn < INFINATE {
        u128::from(INFINATE - dn_raw)
    } else {
        u128::from(dn_raw)
    };
    let not_imm = u64::from(!(a.tdata.pn == 0 && a.tdata.sh == 0));
    let inc = u64::from(a.inc());
    let sh = u64::from(a.tdata.sh.min(0x7ff));
    let pr = u64::from(a.pr());
    let cu = u64::from(a.cu());
    let nouse2 = u64::from(a.nouse2.min(63));
    let inv_cap = u64::from(31 - (a.cap_koma & 31));
    let amv = a.head_move();
    let is_board = amv.is_board_move();
    let not_board = u64::from(!is_board);
    let not_prom = u64::from(!amv.is_promote());
    let inv_drop = if amv.is_drop() {
        u64::from(7 - (amv.hand_ktype() & 7))
    } else {
        0
    };
    let length = u64::from(a.length.min(7));

    let tie13 = if a.ml_tie != 0 {
        (u64::from(a.ml_tie) << 5) | (inv_cap & 0x1f)
    } else {
        (inv_cap << 8) | (not_board << 7) | (not_prom << 6) | (inv_drop << 3) | length
    };

    let low = (not_imm << 33)
        | (sh << 22)
        | (inc << 21)
        | (pr << 20)
        | (cu << 19)
        | (nouse2 << 13)
        | tie13;
    (pn << 64) | (dn << 36) | u128::from(low)
}

/// Branchless 128-bit sort key for AND nodes (defender / 玉方), encoding exact `u32` `(dn, pn)`
/// plus all tie-breaking levels of `disproof_number_comp`.
#[inline(always)]
pub fn and_sort_key(a: &MvItem) -> u128 {
    let dn = u128::from(a.tdata.dn.min(INFINATE));
    let pn = u128::from(a.tdata.pn.min(INFINATE));
    let inc = u64::from(a.inc());
    let nouse2 = u64::from(a.nouse2.min(63));
    let sh_clamped = a.tdata.sh.min(0x7ff);
    let sh_ord = u64::from(if a.tdata.pn == 0 {
        0x7ff - sh_clamped
    } else {
        sh_clamped
    });
    let amv = a.head_move();
    let is_board = amv.is_board_move();
    let not_board = u64::from(!is_board);
    let inv_cap = u64::from(31 - (a.cap_koma & 31));
    let src_ord = if is_board {
        u64::from(a.src_koma & 31)
    } else {
        0
    };
    let not_prom = u64::from(!amv.is_promote());
    let drop_ord = if amv.is_drop() {
        u64::from(amv.hand_ktype() & 7)
    } else {
        0
    };

    let tie15 = if a.ml_tie != 0 {
        (not_board << 14) | (u64::from(a.ml_tie.min(127)) << 7) | (inv_cap << 2) | not_prom
    } else {
        (not_board << 14) | (inv_cap << 9) | (src_ord << 4) | (not_prom << 3) | drop_ord
    };

    // Note: during df-pn (`bn_search_and`), keeping `inc` ahead of `sh_ord` prevents futile
    // surplus interpositions from inflating `sh`/`inc` during proof-number search; post-search
    // (`make_tree`, `bns_plus`, `extract_pv`) uses `and_sort_key_mt` which strictly puts
    // longest resistance (`max sh`) 1st and avoiding surplus (`!inc`, `min nouse2`) 2nd.
    let low = (inc << 32) | (nouse2 << 26) | (sh_ord << 15) | tie15;
    let is_rep = u128::from(a.is_rep());
    let inv_rep = u128::from(u16::MAX - a.rep_plus1);
    (dn << 80) | (is_rep << 78) | (inv_rep << 60) | (pn << 36) | u128::from(low)
}

/// OR sort key for `make_tree`: widens `sh` to 8191 while keeping `cu` below `sh`
/// and `pr == false` before `pr == true` so `make_tree` expands ties and detects stack cycles.
#[inline(always)]
pub fn or_sort_key_mt(a: &MvItem) -> u128 {
    let pn = u128::from(a.tdata.pn.min(INFINATE));
    let dn_raw = a.tdata.dn.min(INFINATE);
    let dn = if a.tdata.pn > 0 && a.tdata.pn < INFINATE {
        u128::from(INFINATE - dn_raw)
    } else {
        u128::from(dn_raw)
    };
    let not_imm = u64::from(!(a.tdata.pn == 0 && a.tdata.sh == 0));
    let inc = u64::from(a.inc());
    let sh = u64::from(a.tdata.sh.min(0x1fff));
    let pr = u64::from(a.pr());
    let cu = u64::from(a.cu());
    let nouse2 = u64::from(a.nouse2.min(63));
    let inv_cap = u64::from(31 - (a.cap_koma & 31));
    let amv = a.head_move();
    let is_board = amv.is_board_move();
    let not_board = u64::from(!is_board);
    let not_prom = u64::from(!amv.is_promote());
    let inv_drop = if amv.is_drop() {
        u64::from(7 - (amv.hand_ktype() & 7))
    } else {
        0
    };
    let length = u64::from(a.length.min(7));
    let tie13 = if a.ml_tie != 0 {
        (u64::from(a.ml_tie) << 5) | (inv_cap & 0x1f)
    } else {
        (inv_cap << 8) | (not_board << 7) | (not_prom << 6) | (inv_drop << 3) | length
    };
    let low = (not_imm << 35)
        | (sh << 22)
        | (inc << 21)
        | (pr << 20)
        | (cu << 19)
        | (nouse2 << 13)
        | (tie13 & 0x1fff);
    (pn << 68) | (dn << 38) | u128::from(low)
}

/// OR sort key for `extract_pv` (post-`make_tree` PV reconstruction):
/// places `!cu` at the top so `seen_and` cycle hits never eclipse valid proven alternatives,
/// and `!pr` (`pr == true` first) so `extract_pv` follows the `make_tree` proof tree instead of
/// jumping into unmaterialized `NiCache` / `CycleTracker` cards.
#[inline(always)]
pub fn or_sort_key_pv(a: &MvItem) -> u128 {
    let pn = u128::from(a.tdata.pn.min(INFINATE));
    let dn_raw = a.tdata.dn.min(INFINATE);
    let dn = if a.tdata.pn > 0 && a.tdata.pn < INFINATE {
        u128::from(INFINATE - dn_raw)
    } else {
        u128::from(dn_raw)
    };
    let cu = u64::from(a.cu());
    let not_imm = u64::from(!(a.tdata.pn == 0 && a.tdata.sh == 0));
    let not_pr = u64::from(!a.pr());
    let inc = u64::from(a.inc());
    let sh = u64::from(a.tdata.sh.min(0x1fff));
    let nouse2 = u64::from(a.nouse2.min(63));
    let inv_cap = u64::from(31 - (a.cap_koma & 31));
    let amv = a.head_move();
    let is_board = amv.is_board_move();
    let not_board = u64::from(!is_board);
    let not_prom = u64::from(!amv.is_promote());
    let inv_drop = if amv.is_drop() {
        u64::from(7 - (amv.hand_ktype() & 7))
    } else {
        0
    };
    let length = u64::from(a.length.min(7));
    let tie13 = if a.ml_tie != 0 {
        (u64::from(a.ml_tie) << 5) | (inv_cap & 0x1f)
    } else {
        (inv_cap << 8) | (not_board << 7) | (not_prom << 6) | (inv_drop << 3) | length
    };
    let low = (cu << 35)
        | (not_imm << 34)
        | (not_pr << 33)
        | (sh << 20)
        | (inc << 19)
        | (nouse2 << 13)
        | (tie13 & 0x1fff);
    (pn << 68) | (dn << 38) | u128::from(low)
}

/// AND sort key for `make_tree` and `extract_pv`: prioritizes longest resistance (`max sh` up to 8191)
/// first, and avoiding surplus (`!inc`, then fewer `nouse2`) second.
#[inline(always)]
pub fn and_sort_key_mt(a: &MvItem) -> u128 {
    let dn = u128::from(a.tdata.dn.min(INFINATE));
    let pn = u128::from(a.tdata.pn.min(INFINATE));
    let inc = u64::from(a.inc());
    let nouse2 = u64::from(a.nouse2.min(63));
    let sh_clamped = a.tdata.sh.min(0x1fff);
    let sh_ord = u64::from(if a.tdata.pn == 0 {
        0x1fff - sh_clamped
    } else {
        sh_clamped
    });
    let amv = a.head_move();
    let is_board = amv.is_board_move();
    let not_board = u64::from(!is_board);
    let inv_cap = u64::from(31 - (a.cap_koma & 31));
    let src_ord = if is_board {
        u64::from(a.src_koma & 31)
    } else {
        0
    };
    let not_prom = u64::from(!amv.is_promote());
    let drop_ord = if amv.is_drop() {
        u64::from(amv.hand_ktype() & 7)
    } else {
        0
    };
    let tie15 = if a.ml_tie != 0 {
        (not_board << 14) | (u64::from(a.ml_tie.min(127)) << 7) | (inv_cap << 2) | not_prom
    } else {
        (not_board << 14) | (inv_cap << 9) | (src_ord << 4) | (not_prom << 3) | drop_ord
    };
    let low = (sh_ord << 22) | (inc << 21) | (nouse2 << 15) | (tie15 & 0x7fff);
    let is_rep = u128::from(a.is_rep());
    let inv_rep = u128::from(u16::MAX - a.rep_plus1);
    (dn << 84) | (is_rep << 82) | (inv_rep << 66) | (pn << 36) | u128::from(low)
}

#[inline(always)]
fn small_insertion_sort(list: &mut [MvItem]) {
    let len = list.len();
    for i in 1..len {
        let key = list[i].sort_key;
        if key < list[i - 1].sort_key {
            let mut dst = i - 1;
            while dst > 0 && key < list[dst - 1].sort_key {
                dst -= 1;
            }
            unsafe {
                let tmp = std::ptr::read(list.as_ptr().add(i));
                std::ptr::copy(
                    list.as_ptr().add(dst),
                    list.as_mut_ptr().add(dst + 1),
                    i - dst,
                );
                std::ptr::write(list.as_mut_ptr().add(dst), tmp);
            }
        }
    }
}

/// Precompute `sort_key` once per item (`O(N)`) and stably sort OR-node moves by a single `u64`.
#[inline]
pub fn sort_or(list: &mut [MvItem]) {
    let len = list.len();
    if len <= 1 {
        return;
    }
    for item in list.iter_mut() {
        item.sort_key = or_sort_key(item);
    }
    if len == 2 {
        if list[0].sort_key > list[1].sort_key {
            list.swap(0, 1);
        }
    } else if len <= 24 {
        small_insertion_sort(list);
    } else {
        list.sort_by_key(|a| a.sort_key);
    }
}

#[inline(always)]
fn shift_head_to(list: &mut [MvItem], key: u128) {
    let len = list.len();
    if len <= 1 || key <= list[1].sort_key {
        return;
    }
    let mut dst = 1;
    while dst + 1 < len && key > list[dst + 1].sort_key {
        dst += 1;
    }
    // Shift `list[1..=dst]` left by 1 slot in a single `memmove` instead of `dst` 40B swaps.
    unsafe {
        let head = std::ptr::read(list.as_ptr());
        std::ptr::copy(list.as_ptr().add(1), list.as_mut_ptr(), dst);
        std::ptr::write(list.as_mut_ptr().add(dst), head);
    }
}

/// Refresh `list[0].sort_key` and insert `list[0]` into sorted position in `O(N)` `u64` comparisons.
#[inline]
pub fn reorder_first_or(list: &mut [MvItem]) {
    if list.len() <= 1 {
        return;
    }
    let key = or_sort_key(&list[0]);
    list[0].sort_key = key;
    debug_assert!(list[1..].iter().all(|x| x.sort_key == or_sort_key(x)));
    shift_head_to(list, key);
}

/// Precompute `sort_key` once per item (`O(N)`) and stably sort AND-node moves by a single `u64`.
#[inline]
pub fn sort_and(list: &mut [MvItem]) {
    let len = list.len();
    if len <= 1 {
        return;
    }
    for item in list.iter_mut() {
        item.sort_key = and_sort_key(item);
    }
    if len == 2 {
        if list[0].sort_key > list[1].sort_key {
            list.swap(0, 1);
        }
    } else if len <= 24 {
        small_insertion_sort(list);
    } else {
        list.sort_by_key(|a| a.sort_key);
    }
}

/// Refresh `list[0].sort_key` and insert `list[0]` into sorted position in `O(N)` `u64` comparisons.
#[inline]
pub fn reorder_first_and(list: &mut [MvItem]) {
    if list.len() <= 1 {
        return;
    }
    let key = and_sort_key(&list[0]);
    list[0].sort_key = key;
    debug_assert!(list[1..].iter().all(|x| x.sort_key == and_sort_key(x)));
    shift_head_to(list, key);
}

#[inline]
pub fn sort_or_mt(list: &mut [MvItem]) {
    let len = list.len();
    if len <= 1 {
        return;
    }
    for item in list.iter_mut() {
        item.sort_key = or_sort_key_mt(item);
    }
    if len == 2 {
        if list[0].sort_key > list[1].sort_key {
            list.swap(0, 1);
        }
    } else if len <= 24 {
        small_insertion_sort(list);
    } else {
        list.sort_by_key(|a| a.sort_key);
    }
}

#[inline]
pub fn sort_or_pv(list: &mut [MvItem]) {
    let len = list.len();
    if len <= 1 {
        return;
    }
    for item in list.iter_mut() {
        item.sort_key = or_sort_key_pv(item);
    }
    if len == 2 {
        if list[0].sort_key > list[1].sort_key {
            list.swap(0, 1);
        }
    } else if len <= 24 {
        small_insertion_sort(list);
    } else {
        list.sort_by_key(|a| a.sort_key);
    }
}

#[inline]
pub fn reorder_first_or_mt(list: &mut [MvItem]) {
    if list.len() <= 1 {
        return;
    }
    let key = or_sort_key_mt(&list[0]);
    list[0].sort_key = key;
    debug_assert!(list[1..].iter().all(|x| x.sort_key == or_sort_key_mt(x)));
    shift_head_to(list, key);
}

#[inline]
pub fn sort_and_mt(list: &mut [MvItem]) {
    let len = list.len();
    if len <= 1 {
        return;
    }
    for item in list.iter_mut() {
        item.sort_key = and_sort_key_mt(item);
    }
    if len == 2 {
        if list[0].sort_key > list[1].sort_key {
            list.swap(0, 1);
        }
    } else if len <= 24 {
        small_insertion_sort(list);
    } else {
        list.sort_by_key(|a| a.sort_key);
    }
}

#[inline]
pub fn reorder_first_and_mt(list: &mut [MvItem]) {
    if list.len() <= 1 {
        return;
    }
    let key = and_sort_key_mt(&list[0]);
    list[0].sort_key = key;
    debug_assert!(list[1..].iter().all(|x| x.sort_key == and_sort_key_mt(x)));
    shift_head_to(list, key);
}

/// Move ordering comparator for OR nodes (attacker / 詰方), matching `proof_number_comp`.
#[inline(always)]
pub fn proof_number_comp(a: &MvItem, b: &MvItem) -> Ordering {
    or_sort_key(a).cmp(&or_sort_key(b))
}

/// Move ordering comparator for AND nodes (defender / 玉方), matching `disproof_number_comp`.
#[inline(always)]
pub fn disproof_number_comp(a: &MvItem, b: &MvItem) -> Ordering {
    and_sort_key(a).cmp(&and_sort_key(b))
}

/// Proof pieces at a checkmate leaf (AND node with no evasions).
pub fn proof_koma<P: PositionBackend>(pos: &P) -> MKey {
    let atk_kind = koma_to_kind(pos.board_at(pos.attack_sq()));
    let attacker = pos.turn().flip();
    let defender = pos.turn();
    proof_koma_leaf(
        pos.n_oute() == 2,
        atk_kind,
        pos.mkey(attacker),
        pos.mkey(defender),
    )
}

/// Propagate proof pieces upward at an OR node (`proof_koma_or`).
pub fn proof_koma_or<P: PositionBackend>(pos: &P, mvlist: &mut MvItem, best_child: &MvItem) {
    let mut hinc = best_child.hinc();
    mvlist.nouse = best_child.nouse;

    let mv = best_child.head_move();
    let is_drop = mv.is_drop();
    let drop_kind = if is_drop {
        ktype_to_kind(mv.hand_ktype())
    } else {
        Kind::King
    };
    let has_cap = !is_drop && best_child.cap_koma != 0;
    let cap_kind = if has_cap {
        koma_to_kind(best_child.cap_koma)
    } else {
        Kind::King
    };
    if has_cap && best_child.mkey.get(best_child.cap_koma % PROMOTED) == 0 {
        hinc = true;
        mvlist.nouse += 1;
    }
    mvlist.mkey = proof_koma_or_mkey(best_child.mkey, is_drop, drop_kind, has_cap, cap_kind);
    mvlist.set_hinc(hinc);

    let self_mkey = pos.mkey(pos.turn());
    let cmp_res = self_mkey.compare(mvlist.mkey);
    mvlist.set_inc(if cmp_res == MKeyCmp::Equal {
        hinc
    } else {
        true
    });
    mvlist.nouse2 = self_mkey
        .total()
        .saturating_sub(mvlist.mkey.total())
        .saturating_add(mvlist.nouse);
}

/// Propagate proof pieces upward at an AND node (`proof_koma_and`).
pub fn proof_koma_and<P: PositionBackend>(pos: &P, mvlist: &mut MvItem, children: &[MvItem]) {
    debug_assert!(children.iter().all(|c| !c.has_tail()));
    let mut max_mkey = MKey::EMPTY;
    for child in children {
        max_mkey = proof_koma_and_step(max_mkey, child.mkey);
    }

    let self_mkey = pos.mkey(pos.turn());
    let enemy_mkey = pos.mkey(pos.turn().flip());
    let mkey = proof_koma_and_finalize(max_mkey, enemy_mkey, self_mkey);

    mvlist.mkey = mkey;
    let head = &children[0];
    mvlist.nouse = head
        .nouse
        .saturating_add(mkey.total().saturating_sub(head.mkey.total()));
    mvlist.set_hinc(mvlist.nouse != 0);
    mvlist.nouse2 = mvlist
        .nouse
        .saturating_add(enemy_mkey.total().saturating_sub(mkey.total()));
    mvlist.set_inc(mvlist.nouse2 != 0);
}

/// Disproof pieces at an OR node with no legal checks (`disproof_koma`).
pub fn disproof_koma<P: PositionBackend>(pos: &P) -> MKey {
    let self_mkey = pos.mkey(pos.turn());
    let enemy_mkey = pos.mkey(pos.turn().flip());
    let mut mkey = self_mkey;
    for &(kt, kind) in &[
        (HI, Kind::Rook),
        (KA, Kind::Bishop),
        (KI, Kind::Gold),
        (GI, Kind::Silver),
        (KE, Kind::Knight),
        (KY, Kind::Lance),
        (FU, Kind::Pawn),
    ] {
        let dc = self_mkey.kind_count(kind) == 0
            && enemy_mkey.kind_count(kind) != 0
            && pos.drop_check(kt);
        mkey = disproof_leaf_kind(mkey, self_mkey, enemy_mkey, dc, kind);
    }
    mkey
}

#[inline]
fn disproof_koma_unit(child: &MvItem) -> MKey {
    let mv = child.head_move();
    let is_drop = mv.is_drop();
    let drop_kind = if is_drop {
        ktype_to_kind(mv.hand_ktype())
    } else {
        Kind::King
    };
    let has_cap = !is_drop && child.cap_koma != 0;
    let cap_kind = if has_cap {
        koma_to_kind(child.cap_koma)
    } else {
        Kind::King
    };
    disproof_koma_or_unit(child.mkey, is_drop, drop_kind, has_cap, cap_kind)
}

/// Propagate disproof pieces upward at an OR node (`disproof_koma_or`).
pub fn disproof_koma_or<P: PositionBackend>(pos: &P, mvlist: &mut MvItem, children: &[MvItem]) {
    let mut min_mkey = disproof_koma_unit(&children[0]);
    for child in &children[1..] {
        min_mkey = disproof_koma_or_step(min_mkey, disproof_koma_unit(child));
    }
    let self_mkey = pos.mkey(pos.turn());
    let mkey = disproof_koma_or_finalize(min_mkey, self_mkey);
    mvlist.mkey = mkey;
    mvlist.set_inc(self_mkey.compare(mkey) == MKeyCmp::Equal);
}

/// Propagate disproof pieces upward at an AND node (`disproof_koma_and`).
pub fn disproof_koma_and<P: PositionBackend>(pos: &P, mvlist: &mut MvItem, best_child: &MvItem) {
    let mv = best_child.head_move();
    let dmkey = pos.mkey(pos.turn());
    let tmkey = pos.mkey(pos.turn().flip());
    let is_drop = mv.is_drop();
    let drop_kind = if is_drop {
        ktype_to_kind(mv.hand_ktype())
    } else {
        Kind::King
    };
    let has_cap = !is_drop && best_child.cap_koma != 0;
    let cap_kind = if has_cap {
        koma_to_kind(best_child.cap_koma)
    } else {
        Kind::King
    };
    mvlist.mkey = disproof_koma_and_mkey(
        dmkey,
        tmkey,
        best_child.mkey,
        is_drop,
        drop_kind,
        has_cap,
        cap_kind,
    );
    mvlist.set_inc(tmkey.compare(mvlist.mkey) == MKeyCmp::Equal);
}

type ScoredEvasion = (Reverse<u32>, u32, u64, MKey, Move);

struct CoindCheckBranch<P> {
    q: P,
    evasions: SmallVec<[(u64, MKey, Move); 8]>,
}

#[inline]
fn is_covered_by_s(s_by_zkey: &HashMap<u64, SmallVec<[MKey; 4]>>, zkey: u64, mkey: MKey) -> bool {
    s_by_zkey.get(&zkey).is_some_and(|list| {
        list.iter()
            .any(|&anc_m| ancestor_dominates_cycle(anc_m, mkey))
    })
}

#[inline]
fn insert_into_s<P>(
    s_map: &mut HashMap<(u64, MKey), P>,
    s_by_zkey: &mut HashMap<u64, SmallVec<[MKey; 4]>>,
    key: (u64, MKey),
    pos: P,
) {
    if let std::collections::hash_map::Entry::Vacant(e) = s_map.entry(key) {
        e.insert(pos);
        s_by_zkey.entry(key.0).or_default().push(key.1);
    }
}

#[inline]
fn remove_from_s<P>(
    s_map: &mut HashMap<(u64, MKey), P>,
    s_by_zkey: &mut HashMap<u64, SmallVec<[MKey; 4]>>,
    key: (u64, MKey),
) {
    if s_map.remove(&key).is_some() {
        if let Some(list) = s_by_zkey.get_mut(&key.0) {
            list.retain(|m| *m != key.1);
            if list.is_empty() {
                s_by_zkey.remove(&key.0);
            }
        }
    }
}

fn expand_or_state_coind<P, F>(
    p: &P,
    root_tn: Turn,
    lookup_td: &mut F,
    checks_buf: &mut Vec<MvItem>,
    evs_buf: &mut Vec<MvItem>,
) -> Option<Vec<CoindCheckBranch<P>>>
where
    P: PositionBackend,
    F: FnMut(&KeyState, Turn) -> TData,
{
    checks_buf.clear();
    p.generate_check_fast(checks_buf);

    let mut check_moves: SmallVec<[Move; 32]> = SmallVec::new();
    for ch_it in checks_buf.iter() {
        check_moves.extend(ch_it.all_moves());
    }

    let mut branches = Vec::new();
    for ch_mv in check_moves {
        let q_ks = p.key_forward(ch_mv);
        let q_td = lookup_td(&q_ks, root_tn);
        if q_td.pn != 0 && q_td.dn == 0 {
            // Unconditionally refuted in TBase (`ValidDisproofCard`).
            continue;
        }

        let q = p.move_forward(ch_mv);
        evs_buf.clear();
        // Must use `generate_evasion_simple_fast` (no futile-drop pruning) so all legal evasions are available.
        q.generate_evasion_simple_fast(evs_buf);

        let mut scored_evs: SmallVec<[ScoredEvasion; 16]> = SmallVec::new();
        let mut has_any_legal_evasion = false;
        let mut refuted_by_tt = false;

        for ev_it in evs_buf.iter() {
            for ev_mv in ev_it.all_moves() {
                has_any_legal_evasion = true;
                let next_ks = q.key_forward(ev_mv);
                let next_td = lookup_td(&next_ks, root_tn);
                if next_td.pn != 0 && next_td.dn == 0 {
                    refuted_by_tt = true;
                    break;
                }
                if next_td.pn == 0 {
                    // Proven mate in TBase (`ValidProofCard`); cannot be part of a refutation set.
                    continue;
                }
                let next_mkey = next_ks.mkey_for(root_tn);
                scored_evs.push((
                    Reverse(next_td.pn),
                    next_td.dn,
                    next_ks.zkey,
                    next_mkey,
                    ev_mv,
                ));
            }
            if refuted_by_tt {
                break;
            }
        }

        if !has_any_legal_evasion {
            // `ch_mv` is immediate 1-ply checkmate, so `p` cannot be NoMate.
            return None;
        }
        if refuted_by_tt {
            continue;
        }
        if scored_evs.is_empty() {
            // Every legal evasion reaches a proven mate in TBase.
            return None;
        }

        scored_evs.sort_by_key(|&(rpn, dn, _, _, _)| (rpn, dn));
        let evasions = scored_evs
            .into_iter()
            .map(|(_, _, ez, em, mv)| (ez, em, mv))
            .collect();
        branches.push(CoindCheckBranch { q, evasions });
    }

    Some(branches)
}

/// Bounded greatest-fixpoint verifier for coinductive disproof (`NoMate`) under perpetual-check /
/// cycle escapes, directly backed by `Fmrs.Proofs.cycle_closed_disproof_sound`.
///
/// Returns `true` only when it constructs an explicit finite set `S` of reachable OR states
/// containing `root` such that for every `p in S` and every legal check `ch` of `p`, either `ch`
/// is already refuted by a sound `dn == 0` card in `TBase`, or `ch` has a legal evasion reaching
/// a state dominated by `TBase(dn == 0)` or `S`.
pub fn verify_coinductive_nomate<P, F>(root: &P, mut lookup_td: F, max_states: usize) -> bool
where
    P: PositionBackend,
    F: FnMut(&KeyState, Turn) -> TData,
{
    if max_states == 0 {
        return false;
    }
    let root_tn = root.turn();
    let root_ks = root.key_state();
    let root_td = lookup_td(&root_ks, root_tn);
    if root_td.pn == 0 {
        return false;
    }
    if root_td.dn == 0 {
        return true;
    }

    let root_key = (root_ks.zkey, root_ks.mkey_for(root_tn));
    let mut s_map: HashMap<(u64, MKey), P> = HashMap::new();
    let mut s_by_zkey: HashMap<u64, SmallVec<[MKey; 4]>> = HashMap::new();
    let mut failed_or: HashSet<(u64, MKey)> = HashSet::new();
    let mut expanded: HashMap<(u64, MKey), Vec<CoindCheckBranch<P>>> = HashMap::new();
    let mut checks_buf: Vec<MvItem> = Vec::with_capacity(32);
    let mut evs_buf: Vec<MvItem> = Vec::with_capacity(16);

    insert_into_s(&mut s_map, &mut s_by_zkey, root_key, root.clone());

    loop {
        if !s_map.contains_key(&root_key) {
            return false;
        }
        let mut changed = false;
        let keys: Vec<(u64, MKey)> = s_map.keys().copied().collect();

        for k_p in keys {
            if !s_map.contains_key(&k_p) {
                continue;
            }
            if let std::collections::hash_map::Entry::Vacant(exp_entry) = expanded.entry(k_p) {
                let p = &s_map[&k_p];
                match expand_or_state_coind(
                    p,
                    root_tn,
                    &mut lookup_td,
                    &mut checks_buf,
                    &mut evs_buf,
                ) {
                    None => {
                        remove_from_s(&mut s_map, &mut s_by_zkey, k_p);
                        failed_or.insert(k_p);
                        changed = true;
                        continue;
                    }
                    Some(branches) => {
                        exp_entry.insert(branches);
                    }
                }
            }

            let branches = &expanded[&k_p];
            let mut p_failed = false;
            let mut pending_inserts: Vec<((u64, MKey), P)> = Vec::new();

            for br in branches {
                let covered = br.evasions.iter().any(|&(ez, em, _)| {
                    !failed_or.contains(&(ez, em))
                        && (is_covered_by_s(&s_by_zkey, ez, em)
                            || pending_inserts
                                .iter()
                                .any(|&((pz, pm), _)| pz == ez && ancestor_dominates_cycle(pm, em)))
                });
                if covered {
                    continue;
                }
                if let Some(&(ez, em, ev_mv)) = br
                    .evasions
                    .iter()
                    .find(|&&(ez, em, _)| !failed_or.contains(&(ez, em)))
                {
                    if s_map.len() + failed_or.len() + pending_inserts.len() >= max_states {
                        return false;
                    }
                    let p_next = br.q.move_forward(ev_mv);
                    pending_inserts.push(((ez, em), p_next));
                } else {
                    p_failed = true;
                    break;
                }
            }

            if p_failed {
                remove_from_s(&mut s_map, &mut s_by_zkey, k_p);
                failed_or.insert(k_p);
                changed = true;
            } else if !pending_inserts.is_empty() {
                for (k_next, p_next) in pending_inserts {
                    insert_into_s(&mut s_map, &mut s_by_zkey, k_next, p_next);
                }
                changed = true;
            }
        }

        if !changed {
            return s_map.contains_key(&root_key);
        }
    }
}

type PvPosBucketKey = (u64, MKey, MKey, Turn);

#[inline]
fn pv_pos_bucket_key<P: PositionBackend>(pos: &P) -> PvPosBucketKey {
    (
        pos.zkey(),
        pos.mkey(Turn::Sente),
        pos.mkey(Turn::Gote),
        pos.turn(),
    )
}

/// Returns `true` iff the sequence of `pv.len() + 1` visited full positions starting at `root`
/// contains zero identical full positions (`!a.same_full_pos(&b)` for all `0 <= i < j <= pv.len()`).
pub fn pv_has_no_duplicate_positions<P: PositionBackend>(root: &P, pv: &[Move]) -> bool {
    let mut states: Vec<P> = Vec::with_capacity(pv.len() + 1);
    let mut buckets: HashMap<PvPosBucketKey, SmallVec<[usize; 2]>> =
        HashMap::with_capacity(pv.len() + 1);

    let k0 = pv_pos_bucket_key(root);
    states.push(root.clone());
    buckets.entry(k0).or_default().push(0);

    let mut cur = root.clone();
    for &mv in pv {
        cur = cur.move_forward(mv);
        let k = pv_pos_bucket_key(&cur);
        let list = buckets.entry(k).or_default();
        if list.iter().any(|&idx| states[idx].same_full_pos(&cur)) {
            return false;
        }
        let new_idx = states.len();
        states.push(cur.clone());
        list.push(new_idx);
    }
    true
}

/// Deterministically splices out any exact full-position cycles (`s_i == s_j` for `i < j`) along `pv`,
/// returning a loop-free legal trajectory from `root` to the exact same final position.
///
/// Uses `PositionBackend::same_full_pos` (transpiled `futsuu_kernel::same_full_position` on `FmrsPos`),
/// so loop detection and loop-freedom are exact and independent of Zobrist hash collisions.
pub fn splice_pv_duplicate_positions<P: PositionBackend>(root: &P, pv: Vec<Move>) -> Vec<Move> {
    if pv.is_empty() {
        return pv;
    }
    let mut out_moves: Vec<Move> = Vec::with_capacity(pv.len());
    let mut state_stack: Vec<P> = Vec::with_capacity(pv.len() + 1);
    let mut key_stack: Vec<PvPosBucketKey> = Vec::with_capacity(pv.len() + 1);
    let mut buckets: HashMap<PvPosBucketKey, SmallVec<[usize; 2]>> =
        HashMap::with_capacity(pv.len() + 1);

    let k0 = pv_pos_bucket_key(root);
    state_stack.push(root.clone());
    key_stack.push(k0);
    buckets.entry(k0).or_default().push(0);

    let mut cur = root.clone();
    for mv in pv {
        cur = cur.move_forward(mv);
        let k = pv_pos_bucket_key(&cur);
        let matched_idx = buckets.get(&k).and_then(|list| {
            list.iter()
                .copied()
                .find(|&idx| state_stack[idx].same_full_pos(&cur))
        });

        if let Some(prev_idx) = matched_idx {
            while state_stack.len() > prev_idx + 1 {
                let popped_idx = state_stack.len() - 1;
                state_stack.pop();
                let popped_key = key_stack.pop().unwrap();
                if let Some(list) = buckets.get_mut(&popped_key) {
                    list.retain(|i| *i != popped_idx);
                    if list.is_empty() {
                        buckets.remove(&popped_key);
                    }
                }
            }
            out_moves.truncate(prev_idx);
        } else {
            let new_idx = state_stack.len();
            state_stack.push(cur.clone());
            key_stack.push(k);
            buckets.entry(k).or_default().push(new_idx);
            out_moves.push(mv);
        }
    }

    debug_assert!(pv_has_no_duplicate_positions(root, &out_moves));
    out_moves
}

/// Exact bounded minimax (`攻方最短・受方最長`) solver for trailing futile-interposition leaves
/// during PV extraction, quantifying over ALL legal defender evasions (`generate_evasion_simple_fast`)
/// with zero `無駄合` pruning.
pub(crate) fn solve_trailing_futile_or<P: PositionBackend>(
    root: &P,
    seen_or: &HashMap<(u64, MKey), usize>,
    root_tn: Turn,
) -> Option<Vec<Move>> {
    const MAX_PLY: u16 = 19;
    const NODE_BUDGET: u32 = 32_768;

    type MemoKey = (u64, MKey, MKey, Turn);
    struct TrailingSearch<'a> {
        seen_or: &'a HashMap<(u64, MKey), usize>,
        root_tn: Turn,
        def_tn: Turn,
        nodes: u32,
        aborted: bool,
        path: HashSet<(u64, MKey)>,
        /// Exact solved `(height, best_move)` for positions proven within the current budget.
        solved: HashMap<MemoKey, (u16, Move)>,
        /// Largest `rem` at which this position was proven unsolvable within `rem` plies.
        failed_rem: HashMap<MemoKey, u16>,
    }

    impl<'a> TrailingSearch<'a> {
        fn solve_or<P: PositionBackend>(&mut self, pos: &P, rem: u16) -> Option<u16> {
            if self.aborted || rem == 0 {
                return None;
            }
            let or_key = (pos.zkey(), pos.mkey(self.root_tn));
            if self.seen_or.contains_key(&or_key) || self.path.contains(&or_key) {
                return None;
            }
            let mk = (
                pos.zkey(),
                pos.mkey(self.root_tn),
                pos.mkey(self.def_tn),
                pos.turn(),
            );
            if let Some(&(h, _)) = self.solved.get(&mk) {
                return (h <= rem).then_some(h);
            }
            if self.failed_rem.get(&mk).is_some_and(|&fr| fr >= rem) {
                return None;
            }
            self.nodes += 1;
            if self.nodes > NODE_BUDGET {
                self.aborted = true;
                return None;
            }

            if let Some(m1) = pos.find_1ply_mate_simple() {
                self.solved.insert(mk, (1, m1.mv));
                return Some(1);
            }
            if rem <= 1 {
                self.failed_rem.insert(mk, rem);
                return None;
            }

            let mut checks = Vec::with_capacity(32);
            pos.generate_check_fast(&mut checks);
            if checks.is_empty() {
                self.failed_rem.insert(mk, MAX_PLY);
                return None;
            }
            self.path.insert(or_key);
            let mut best: Option<(u16, Move)> = None;
            let mut cur_limit = rem;
            for item in &checks {
                let mv = item.head_move();
                let child = pos.move_forward(mv);
                if let Some(ch) = self.solve_and(&child, cur_limit - 1) {
                    let h = ch + 1;
                    if best.is_none_or(|b| h < b.0) {
                        best = Some((h, mv));
                        if h <= 3 {
                            break;
                        }
                        cur_limit = h - 2;
                    }
                }
                if self.aborted {
                    break;
                }
            }
            self.path.remove(&or_key);

            if let Some((h, mv)) = best {
                if !self.aborted {
                    self.solved.insert(mk, (h, mv));
                }
                Some(h)
            } else {
                if !self.aborted {
                    let prev = self.failed_rem.get(&mk).copied().unwrap_or(0);
                    if rem > prev {
                        self.failed_rem.insert(mk, rem);
                    }
                }
                None
            }
        }

        fn solve_and<P: PositionBackend>(&mut self, pos: &P, rem: u16) -> Option<u16> {
            if self.aborted {
                return None;
            }
            let mk = (
                pos.zkey(),
                pos.mkey(self.root_tn),
                pos.mkey(self.def_tn),
                pos.turn(),
            );
            if let Some(&(h, _)) = self.solved.get(&mk) {
                return (h <= rem).then_some(h);
            }
            if self.failed_rem.get(&mk).is_some_and(|&fr| fr >= rem) {
                return None;
            }
            self.nodes += 1;
            if self.nodes > NODE_BUDGET {
                self.aborted = true;
                return None;
            }

            let mut evs = Vec::with_capacity(16);
            pos.generate_evasion_simple_fast(&mut evs);
            if evs.is_empty() {
                self.solved.insert(mk, (0, Move::default()));
                return Some(0);
            }
            if rem < 2 {
                self.failed_rem.insert(mk, rem);
                return None;
            }

            let mut max_h = 0u16;
            let mut best_ev = Move::default();
            for item in &evs {
                for ev in item.all_moves() {
                    let child = pos.move_forward(ev);
                    let Some(ch) = self.solve_or(&child, rem - 1) else {
                        if !self.aborted {
                            let prev = self.failed_rem.get(&mk).copied().unwrap_or(0);
                            if rem > prev {
                                self.failed_rem.insert(mk, rem);
                            }
                        }
                        return None;
                    };
                    let h = ch + 1;
                    if h > max_h {
                        max_h = h;
                        best_ev = ev;
                    }
                }
            }
            if !self.aborted {
                self.solved.insert(mk, (max_h, best_ev));
            }
            Some(max_h)
        }
    }

    let mut ctx = TrailingSearch {
        seen_or,
        root_tn,
        def_tn: root_tn.flip(),
        nodes: 0,
        aborted: false,
        path: HashSet::new(),
        solved: HashMap::new(),
        failed_rem: HashMap::new(),
    };

    let mut found_h = None;
    for limit in (1..=MAX_PLY).step_by(2) {
        if let Some(h) = ctx.solve_or(root, limit) {
            found_h = Some(h);
            break;
        }
        if ctx.aborted {
            break;
        }
    }
    let target_h = found_h?;

    let mut pv = Vec::with_capacity(target_h as usize);
    let mut cur = root.clone();
    for _ in 0..target_h {
        let mk = (
            cur.zkey(),
            cur.mkey(root_tn),
            cur.mkey(root_tn.flip()),
            cur.turn(),
        );
        let &(_, mv) = ctx.solved.get(&mk)?;
        pv.push(mv);
        cur = cur.move_forward(mv);
    }
    let mut rem_ev = Vec::with_capacity(8);
    cur.generate_evasion_simple_fast(&mut rem_ev);
    if rem_ev.is_empty() && !pv.is_empty() && !pv.len().is_multiple_of(2) {
        Some(pv)
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::futsuu::types::{Move, TData, GOU, INFINATE, SOU};
    use rand::{rngs::StdRng, Rng, SeedableRng};

    fn ref_or_comp(a: &MvItem, b: &MvItem) -> Ordering {
        if a.tdata.pn != b.tdata.pn {
            return a.tdata.pn.cmp(&b.tdata.pn);
        }
        if a.tdata.dn != b.tdata.dn {
            if a.tdata.pn > 0 && a.tdata.pn < INFINATE {
                return b.tdata.dn.cmp(&a.tdata.dn);
            }
            return a.tdata.dn.cmp(&b.tdata.dn);
        }
        let a_imm = a.tdata.pn == 0 && a.tdata.sh == 0;
        let b_imm = b.tdata.pn == 0 && b.tdata.sh == 0;
        if a_imm != b_imm {
            return if a_imm {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        if a.tdata.sh != b.tdata.sh {
            return a.tdata.sh.cmp(&b.tdata.sh);
        }
        if a.inc() != b.inc() {
            return a.inc().cmp(&b.inc());
        }
        if a.pr() != b.pr() {
            return a.pr().cmp(&b.pr());
        }
        if a.cu() != b.cu() {
            return a.cu().cmp(&b.cu());
        }
        if a.nouse2 != b.nouse2 {
            return a.nouse2.cmp(&b.nouse2);
        }
        if a.cap_koma != b.cap_koma {
            return b.cap_koma.cmp(&a.cap_koma);
        }
        let amv = a.head_move();
        let bmv = b.head_move();
        let a_move = amv.is_board_move();
        let b_move = bmv.is_board_move();
        if a_move != b_move {
            return if a_move {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        if amv.is_promote() != bmv.is_promote() {
            return bmv.is_promote().cmp(&amv.is_promote());
        }
        if amv.is_drop() && bmv.is_drop() && amv.hand_ktype() != bmv.hand_ktype() {
            return bmv.hand_ktype().cmp(&amv.hand_ktype());
        }
        a.length.cmp(&b.length)
    }

    fn ref_and_comp(a: &MvItem, b: &MvItem) -> Ordering {
        if a.tdata.dn != b.tdata.dn {
            return a.tdata.dn.cmp(&b.tdata.dn);
        }
        if a.tdata.pn != b.tdata.pn {
            return a.tdata.pn.cmp(&b.tdata.pn);
        }
        if a.inc() != b.inc() {
            return a.inc().cmp(&b.inc());
        }
        if a.nouse2 != b.nouse2 {
            return a.nouse2.cmp(&b.nouse2);
        }
        if a.tdata.pn == 0 && b.tdata.pn == 0 {
            if a.tdata.sh != b.tdata.sh {
                return b.tdata.sh.cmp(&a.tdata.sh);
            }
        } else if a.tdata.sh != b.tdata.sh {
            return a.tdata.sh.cmp(&b.tdata.sh);
        }
        let amv = a.head_move();
        let bmv = b.head_move();
        let a_move = amv.is_board_move();
        let b_move = bmv.is_board_move();
        if a_move != b_move {
            return if a_move {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        if a.cap_koma != b.cap_koma {
            return b.cap_koma.cmp(&a.cap_koma);
        }
        if a_move && b_move {
            if a.src_koma != b.src_koma {
                return a.src_koma.cmp(&b.src_koma);
            }
            let a_ou = a.src_koma == SOU || a.src_koma == GOU;
            let b_ou = b.src_koma == SOU || b.src_koma == GOU;
            if a_ou != b_ou {
                return if a_ou {
                    Ordering::Less
                } else {
                    Ordering::Greater
                };
            }
        }
        if amv.is_promote() != bmv.is_promote() {
            return bmv.is_promote().cmp(&amv.is_promote());
        }
        if amv.is_drop() && bmv.is_drop() {
            return amv.hand_ktype().cmp(&bmv.hand_ktype());
        }
        Ordering::Equal
    }

    fn rand_item(rng: &mut StdRng) -> MvItem {
        let mv = match rng.gen_range(0..3) {
            0 => Move::normal(rng.gen_range(0..81), rng.gen_range(0..81)),
            1 => Move::promote(rng.gen_range(0..81), rng.gen_range(0..81)),
            _ => Move::drop(rng.gen_range(1..=7), rng.gen_range(0..81)),
        };
        let src_koma = if mv.is_board_move() {
            rng.gen_range(1..32)
        } else {
            0
        };
        let cap_koma = if mv.is_board_move() && rng.gen_bool(0.5) {
            rng.gen_range(1..32)
        } else {
            0
        };
        let mut item = MvItem::single_with_hints(mv, src_koma, cap_koma);
        let pns = [0u32, 1, 2, 5, 100, 50_000, INFINATE];
        let shs = [0u16, 1, 2, 30, 545, 2000];
        item.tdata = TData {
            pn: pns[rng.gen_range(0..pns.len())],
            dn: pns[rng.gen_range(0..pns.len())],
            sh: shs[rng.gen_range(0..shs.len())],
        };
        item.set_inc(rng.gen_bool(0.5));
        item.set_pr(rng.gen_bool(0.5));
        item.set_cu(rng.gen_bool(0.5));
        item.nouse2 = rng.gen_range(0..=38);
        item.length = rng.gen_range(0..=7);
        item
    }

    #[test]
    fn test_branchless_sort_keys_match_reference() {
        let mut rng = StdRng::seed_from_u64(42);
        let items: Vec<MvItem> = (0..250).map(|_| rand_item(&mut rng)).collect();
        for a in &items {
            for b in &items {
                assert_eq!(proof_number_comp(a, b), ref_or_comp(a, b));
                assert_eq!(disproof_number_comp(a, b), ref_and_comp(a, b));
            }
        }
    }

    #[test]
    fn test_and_sort_key_mt_longest_first_then_avoid_surplus() {
        let mv = Move::normal(10, 20);
        let mk = |sh: u16, inc: bool, nouse2: u8| {
            let mut it = MvItem::single_with_hints(mv, 1, 0);
            it.tdata = TData {
                pn: 0,
                dn: INFINATE,
                sh,
            };
            it.set_inc(inc);
            it.nouse2 = nouse2;
            it
        };
        // 1st goal: longest resistance (`sh=44`, even with surplus) beats shorter clean (`sh=16`, no surplus).
        let long_redundant = mk(44, true, 5);
        let short_clean = mk(16, false, 0);
        assert!(and_sort_key_mt(&long_redundant) < and_sort_key_mt(&short_clean));

        // 2nd goal: on equal length (`sh=20`), avoiding surplus (`inc=false`) beats surplus (`inc=true`).
        let eq_clean = mk(20, false, 0);
        let eq_red1 = mk(20, true, 1);
        let eq_red3 = mk(20, true, 3);
        assert!(and_sort_key_mt(&eq_clean) < and_sort_key_mt(&eq_red1));
        assert!(and_sort_key_mt(&eq_red1) < and_sort_key_mt(&eq_red3));
    }
}
