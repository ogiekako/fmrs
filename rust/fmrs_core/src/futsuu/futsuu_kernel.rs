//! Pure soundness-critical kernel for ordinary tsume search (`futsuu`).
//!
//! Covers:
//! 1. Full Black check generation dispatcher (`gen_raw_black_checks`), pawn-drop mate
//!    prohibition (`is_pawn_drop_uchifuzume`, `accept_futsuu_check_drop`), checkmate leaf
//!    characterization (`is_checkmate_pos`), and drop-check eligibility (`can_drop_check_kind`).
//! 2. Transposition-table hand dominance (`card_dominates_for_mate`,
//!    `card_dominates_for_nomate`, `eval_card_verdict`) and ancestor cycle dominance
//!    (`ancestor_dominates_cycle`).
//! 3. Proof-hand (`Mate` / `TSUMI`) leaf & upward propagation (`proof_koma_leaf`,
//!    `proof_koma_or_mkey`, `proof_koma_and_step`, `proof_koma_and_finalize`,
//!    `futile_drop_proof_koma`) and 2-sided `NiCache` -> 1-sided `TBase` conversion
//!    (`proof_tbase_mkey_kernel`).
//! 4. Disproof-hand (`NoMate` / `FUDUMI`) leaf & upward propagation (`disproof_koma_leaf_pos`,
//!    `disproof_leaf_kind`, `disproof_koma_or_unit`, `disproof_koma_or_step`,
//!    `disproof_koma_or_finalize`, `disproof_koma_and_mkey`).
//!
//! IMPORTANT: This file is parsed directly by `tests/transpile_black_kernel.rs` to generate
//! `lean/Fmrs/Generated/FutsuuKernel.lean`. Keep functions within the pure kernel subset.
#![allow(
    clippy::too_many_arguments,
    clippy::collapsible_if,
    clippy::collapsible_else_if,
    clippy::needless_bool
)]

use crate::futsuu::types::{MKey, Verdict, INFINATE};
use crate::piece::{Color, Kind};
use crate::position::advance::attack_prevent::{has_evasion, Attacker};
use crate::position::advance::black_kernel::{gen_black_checks, MoveSink};
use crate::position::advance::evasion_kernel::{find_attacker, gen_evasions};
use crate::position::advance::AdvanceResult;
use crate::position::bitboard::{
    bishop_reachable, knight_power, lance_reachable, pawn_power, power, rook_reachable, Square,
};
use crate::position::position::PositionAux;

// ============================================================================
// 1. Move Generation, Drop-Pawn Mate (`打ち歩詰め`), Checkmate & Drop-Check
// ============================================================================

#[inline(always)]
pub fn is_pawn_drop_uchifuzume(pos: &PositionAux, pawn_sq: Square) -> bool {
    let after = pos.after_black_drop_for_white(pawn_sq, Kind::Pawn);
    !has_evasion(&after, Attacker::single(pawn_sq, Kind::Pawn), false)
}

#[inline(always)]
pub fn accept_futsuu_check_drop(pos: &PositionAux, dst: Square, kind: Kind) -> bool {
    if kind == Kind::Pawn {
        !is_pawn_drop_uchifuzume(pos, dst)
    } else {
        true
    }
}

#[inline(always)]
pub fn gen_raw_black_checks<S: MoveSink>(pos: &PositionAux, sink: &mut S) -> AdvanceResult<()> {
    match find_attacker(pos, Color::BLACK, false) {
        Some(att) => {
            gen_evasions(pos, att, true, sink)?;
        }
        None => {
            gen_black_checks(pos, sink)?;
        }
    }
    Ok(())
}

#[inline(always)]
pub fn is_checkmate_pos(white_pos: &PositionAux, att: Attacker) -> bool {
    !has_evasion(white_pos, att, false)
}

#[inline(always)]
pub fn can_drop_check_kind(pos: &PositionAux, kind: Kind) -> bool {
    let ou_sq = pos.white_king_pos();
    let occ = pos.occupied_bb();
    match kind {
        Kind::Pawn => {
            let sqs = pawn_power(Color::WHITE, ou_sq).and_not(occ);
            match sqs.first_sq() {
                None => false,
                Some(sq) => !pos.black_col_has_pawn(sq) && !is_pawn_drop_uchifuzume(pos, sq),
            }
        }
        Kind::Lance => !lance_reachable(occ, Color::WHITE, ou_sq)
            .and_not(occ)
            .is_empty(),
        Kind::Knight => !knight_power(Color::WHITE, ou_sq).and_not(occ).is_empty(),
        Kind::Silver | Kind::Gold => !power(Color::WHITE, ou_sq, kind).and_not(occ).is_empty(),
        Kind::Bishop => !bishop_reachable(occ, ou_sq).and_not(occ).is_empty(),
        Kind::Rook => !rook_reachable(occ, ou_sq).and_not(occ).is_empty(),
        _ => false,
    }
}

// ============================================================================
// 2. Hand Dominance (`TBase` / `SharedTBase`) & Ancestor Cycle Dominance
// ============================================================================

#[inline(always)]
pub fn card_dominates_for_mate(query_mkey: MKey, card_mkey: MKey, card_is_mate: bool) -> bool {
    card_is_mate && query_mkey.ge_all(card_mkey)
}

#[inline(always)]
pub fn card_dominates_for_nomate(query_mkey: MKey, card_mkey: MKey, card_is_nomate: bool) -> bool {
    card_is_nomate && card_mkey.ge_all(query_mkey)
}

#[inline(always)]
pub fn eval_card_verdict(
    query_mkey: MKey,
    card_mkey: MKey,
    card_is_mate: bool,
    card_is_nomate: bool,
) -> Verdict {
    if card_dominates_for_mate(query_mkey, card_mkey, card_is_mate) {
        Verdict::Mate
    } else if card_dominates_for_nomate(query_mkey, card_mkey, card_is_nomate) {
        Verdict::NoMate
    } else {
        Verdict::Unknown
    }
}

#[inline(always)]
pub fn ancestor_dominates_cycle(anc_mkey: MKey, cur_mkey: MKey) -> bool {
    anc_mkey.ge_all(cur_mkey)
}

// ============================================================================
// 3. Proof-Hand (`Mate` / `TSUMI`) Computation & Propagation
// ============================================================================

#[inline(always)]
pub fn proof_leaf_clear_if_def_has(m: MKey, def_mkey: MKey, kind: Kind) -> MKey {
    if def_mkey.kind_count(kind) != 0 {
        m.with_kind_count(kind, 0)
    } else {
        m
    }
}

#[inline(always)]
pub fn proof_koma_leaf(
    is_double_check: bool,
    atk_kind: Kind,
    att_mkey: MKey,
    def_mkey: MKey,
) -> MKey {
    if is_double_check || !atk_kind.is_line_piece() {
        MKey::EMPTY
    } else {
        let m = proof_leaf_clear_if_def_has(att_mkey, def_mkey, Kind::Rook);
        let m = proof_leaf_clear_if_def_has(m, def_mkey, Kind::Bishop);
        let m = proof_leaf_clear_if_def_has(m, def_mkey, Kind::Gold);
        let m = proof_leaf_clear_if_def_has(m, def_mkey, Kind::Silver);
        let m = proof_leaf_clear_if_def_has(m, def_mkey, Kind::Knight);
        let m = proof_leaf_clear_if_def_has(m, def_mkey, Kind::Lance);
        proof_leaf_clear_if_def_has(m, def_mkey, Kind::Pawn)
    }
}

#[inline(always)]
pub fn proof_koma_or_mkey(
    child_mkey: MKey,
    is_drop: bool,
    drop_kind: Kind,
    has_cap: bool,
    cap_kind: Kind,
) -> MKey {
    if is_drop {
        child_mkey.inc_kind(drop_kind)
    } else if has_cap {
        child_mkey.dec_kind(cap_kind.maybe_unpromote())
    } else {
        child_mkey
    }
}

#[inline(always)]
pub fn proof_koma_and_step(acc: MKey, child_mkey: MKey) -> MKey {
    acc.max(child_mkey)
}

#[inline(always)]
pub fn proof_and_clamp_kind(m: MKey, att_mkey: MKey, def_mkey: MKey, kind: Kind) -> MKey {
    if def_mkey.kind_count(kind) == 0 {
        m.with_kind_count(kind, att_mkey.kind_count(kind))
    } else {
        m
    }
}

#[inline(always)]
pub fn proof_koma_and_finalize(max_children_mkey: MKey, att_mkey: MKey, def_mkey: MKey) -> MKey {
    let m = proof_and_clamp_kind(max_children_mkey, att_mkey, def_mkey, Kind::Rook);
    let m = proof_and_clamp_kind(m, att_mkey, def_mkey, Kind::Bishop);
    let m = proof_and_clamp_kind(m, att_mkey, def_mkey, Kind::Gold);
    let m = proof_and_clamp_kind(m, att_mkey, def_mkey, Kind::Silver);
    let m = proof_and_clamp_kind(m, att_mkey, def_mkey, Kind::Knight);
    let m = proof_and_clamp_kind(m, att_mkey, def_mkey, Kind::Lance);
    proof_and_clamp_kind(m, att_mkey, def_mkey, Kind::Pawn)
}

#[inline(always)]
pub fn futile_drop_proof_koma(att_mkey: MKey) -> MKey {
    att_mkey
}

#[inline(always)]
pub fn proof_tbase_mkey_kind(
    out: MKey,
    att_cur: MKey,
    def_cur: MKey,
    def_max: MKey,
    kind: Kind,
) -> MKey {
    let tot = att_cur.kind_count(kind) + def_cur.kind_count(kind);
    let req = tot.saturating_sub(def_max.kind_count(kind));
    let cur = out.kind_count(kind);
    let v = if req > cur { req } else { cur };
    out.with_kind_count(kind, v)
}

#[inline(always)]
pub fn proof_tbase_mkey_kernel(att_min: MKey, def_max: MKey, att_cur: MKey, def_cur: MKey) -> MKey {
    let m = proof_tbase_mkey_kind(att_min, att_cur, def_cur, def_max, Kind::Pawn);
    let m = proof_tbase_mkey_kind(m, att_cur, def_cur, def_max, Kind::Lance);
    let m = proof_tbase_mkey_kind(m, att_cur, def_cur, def_max, Kind::Knight);
    let m = proof_tbase_mkey_kind(m, att_cur, def_cur, def_max, Kind::Silver);
    let m = proof_tbase_mkey_kind(m, att_cur, def_cur, def_max, Kind::Gold);
    let m = proof_tbase_mkey_kind(m, att_cur, def_cur, def_max, Kind::Bishop);
    proof_tbase_mkey_kind(m, att_cur, def_cur, def_max, Kind::Rook)
}

// ============================================================================
// 4. Disproof-Hand (`NoMate` / `FUDUMI`) Computation & Propagation
// ============================================================================

#[inline(always)]
pub fn disproof_leaf_kind(
    m: MKey,
    att_mkey: MKey,
    def_mkey: MKey,
    can_drop_chk: bool,
    kind: Kind,
) -> MKey {
    if att_mkey.kind_count(kind) != 0 || (def_mkey.kind_count(kind) != 0 && !can_drop_chk) {
        m.with_kind_count(kind, att_mkey.kind_count(kind) + def_mkey.kind_count(kind))
    } else {
        m
    }
}

#[inline(always)]
pub fn disproof_leaf_pos_kind(
    pos: &PositionAux,
    m: MKey,
    att_mkey: MKey,
    def_mkey: MKey,
    kind: Kind,
) -> MKey {
    if att_mkey.kind_count(kind) != 0
        || (def_mkey.kind_count(kind) != 0 && !can_drop_check_kind(pos, kind))
    {
        m.with_kind_count(kind, att_mkey.kind_count(kind) + def_mkey.kind_count(kind))
    } else {
        m
    }
}

#[inline(always)]
pub fn disproof_koma_leaf_pos(pos: &PositionAux, att_mkey: MKey, def_mkey: MKey) -> MKey {
    let m = disproof_leaf_pos_kind(pos, att_mkey, att_mkey, def_mkey, Kind::Rook);
    let m = disproof_leaf_pos_kind(pos, m, att_mkey, def_mkey, Kind::Bishop);
    let m = disproof_leaf_pos_kind(pos, m, att_mkey, def_mkey, Kind::Gold);
    let m = disproof_leaf_pos_kind(pos, m, att_mkey, def_mkey, Kind::Silver);
    let m = disproof_leaf_pos_kind(pos, m, att_mkey, def_mkey, Kind::Knight);
    let m = disproof_leaf_pos_kind(pos, m, att_mkey, def_mkey, Kind::Lance);
    disproof_leaf_pos_kind(pos, m, att_mkey, def_mkey, Kind::Pawn)
}

#[inline(always)]
pub fn disproof_koma_or_unit(
    child_mkey: MKey,
    is_drop: bool,
    drop_kind: Kind,
    has_cap: bool,
    cap_kind: Kind,
) -> MKey {
    if is_drop {
        child_mkey.inc_kind(drop_kind)
    } else if has_cap {
        child_mkey.dec_kind(cap_kind.maybe_unpromote())
    } else {
        child_mkey
    }
}

#[inline(always)]
pub fn disproof_koma_or_step(acc: MKey, unit_mkey: MKey) -> MKey {
    acc.min(unit_mkey)
}

#[inline(always)]
pub fn disproof_or_clamp_kind(m: MKey, att_mkey: MKey, kind: Kind) -> MKey {
    if att_mkey.kind_count(kind) == 0 {
        m.with_kind_count(kind, 0)
    } else {
        m
    }
}

#[inline(always)]
pub fn disproof_koma_or_finalize(min_units_mkey: MKey, att_mkey: MKey) -> MKey {
    let m = disproof_or_clamp_kind(min_units_mkey, att_mkey, Kind::Rook);
    let m = disproof_or_clamp_kind(m, att_mkey, Kind::Bishop);
    let m = disproof_or_clamp_kind(m, att_mkey, Kind::Gold);
    let m = disproof_or_clamp_kind(m, att_mkey, Kind::Silver);
    let m = disproof_or_clamp_kind(m, att_mkey, Kind::Knight);
    let m = disproof_or_clamp_kind(m, att_mkey, Kind::Lance);
    disproof_or_clamp_kind(m, att_mkey, Kind::Pawn)
}

#[inline(always)]
pub fn disproof_koma_and_mkey(
    def_mkey: MKey,
    att_mkey: MKey,
    child_mkey: MKey,
    is_drop: bool,
    drop_kind: Kind,
    has_cap: bool,
    cap_kind: Kind,
) -> MKey {
    if is_drop {
        if def_mkey.kind_count(drop_kind) + att_mkey.kind_count(drop_kind)
            == child_mkey.kind_count(drop_kind)
        {
            child_mkey.dec_kind(drop_kind)
        } else {
            child_mkey
        }
    } else if has_cap {
        let base_k = cap_kind.maybe_unpromote();
        if def_mkey.kind_count(base_k) + att_mkey.kind_count(base_k) + 1
            == child_mkey.kind_count(base_k)
        {
            child_mkey.dec_kind(base_k)
        } else {
            child_mkey
        }
    } else {
        child_mkey
    }
}

// ============================================================================
// 5. Exact Full-Position Equality (`same_board_pos`, `same_full_position`)
// ============================================================================

#[inline(always)]
pub fn same_board_pos(a: &PositionAux, b: &PositionAux) -> bool {
    a.occupied_bb() == b.occupied_bb()
        && a.black_bb() == b.black_bb()
        && a.white_bb() == b.white_bb()
        && a.kind_bb(Kind::Pawn) == b.kind_bb(Kind::Pawn)
        && a.kind_bb(Kind::Lance) == b.kind_bb(Kind::Lance)
        && a.kind_bb(Kind::Knight) == b.kind_bb(Kind::Knight)
        && a.kind_bb(Kind::Silver) == b.kind_bb(Kind::Silver)
        && a.kind_bb(Kind::Gold) == b.kind_bb(Kind::Gold)
        && a.kind_bb(Kind::Bishop) == b.kind_bb(Kind::Bishop)
        && a.kind_bb(Kind::Rook) == b.kind_bb(Kind::Rook)
        && a.kind_bb(Kind::King) == b.kind_bb(Kind::King)
        && a.kind_bb(Kind::ProPawn) == b.kind_bb(Kind::ProPawn)
        && a.kind_bb(Kind::ProLance) == b.kind_bb(Kind::ProLance)
        && a.kind_bb(Kind::ProKnight) == b.kind_bb(Kind::ProKnight)
        && a.kind_bb(Kind::ProSilver) == b.kind_bb(Kind::ProSilver)
        && a.kind_bb(Kind::ProBishop) == b.kind_bb(Kind::ProBishop)
        && a.kind_bb(Kind::ProRook) == b.kind_bb(Kind::ProRook)
}

#[inline(always)]
pub fn same_full_position(
    a: &PositionAux,
    a_black: MKey,
    a_white: MKey,
    b: &PositionAux,
    b_black: MKey,
    b_white: MKey,
) -> bool {
    a.turn() == b.turn() && a_black == b_black && a_white == b_white && same_board_pos(a, b)
}

// ============================================================================
// 6. Priority Ordering & Mate-Length Update Predicates (OR/AND Sort Keys & TBase)
// ============================================================================

/// Pack 128-bit OR-node sort key (Phase-1 df-pn): shortest `sh` strictly precedes
/// avoiding surplus (`!inc`) and `nouse2`.
#[inline(always)]
pub fn pack_or_sort_key(
    pn_raw: u32,
    dn_raw: u32,
    sh_raw: u16,
    inc: bool,
    pr: bool,
    cu: bool,
    nouse2_raw: u8,
    tie13: u64,
) -> u128 {
    let pn = u128::from(pn_raw.min(INFINATE));
    let dn_clamped = dn_raw.min(INFINATE);
    let dn = if pn_raw > 0 && pn_raw < INFINATE {
        u128::from(INFINATE - dn_clamped)
    } else {
        u128::from(dn_clamped)
    };
    let not_imm = if pn_raw == 0 && sh_raw == 0 {
        0u64
    } else {
        1u64
    };
    let inc_bit = if inc { 1u64 } else { 0u64 };
    let sh = u64::from(sh_raw.min(0x7ff));
    let pr_bit = if pr { 1u64 } else { 0u64 };
    let cu_bit = if cu { 1u64 } else { 0u64 };
    let nouse2 = u64::from(nouse2_raw.min(63));
    let low = (not_imm << 33)
        | (sh << 22)
        | (inc_bit << 21)
        | (pr_bit << 20)
        | (cu_bit << 19)
        | (nouse2 << 13)
        | (tie13 & 0x1fff);
    (pn << 64) | (dn << 36) | u128::from(low)
}

/// Pack 128-bit OR-node sort key for `make_tree`: widens `sh` to 13 bits (`0..=8191`)
/// with shortest `sh` strictly ahead of avoiding surplus (`!inc`) and `nouse2`.
#[inline(always)]
pub fn pack_or_sort_key_mt(
    pn_raw: u32,
    dn_raw: u32,
    sh_raw: u16,
    inc: bool,
    pr: bool,
    cu: bool,
    nouse2_raw: u8,
    tie13: u64,
) -> u128 {
    let pn = u128::from(pn_raw.min(INFINATE));
    let dn_clamped = dn_raw.min(INFINATE);
    let dn = if pn_raw > 0 && pn_raw < INFINATE {
        u128::from(INFINATE - dn_clamped)
    } else {
        u128::from(dn_clamped)
    };
    let not_imm = if pn_raw == 0 && sh_raw == 0 {
        0u64
    } else {
        1u64
    };
    let inc_bit = if inc { 1u64 } else { 0u64 };
    let sh = u64::from(sh_raw.min(0x1fff));
    let pr_bit = if pr { 1u64 } else { 0u64 };
    let cu_bit = if cu { 1u64 } else { 0u64 };
    let nouse2 = u64::from(nouse2_raw.min(63));
    let low = (not_imm << 35)
        | (sh << 22)
        | (inc_bit << 21)
        | (pr_bit << 20)
        | (cu_bit << 19)
        | (nouse2 << 13)
        | (tie13 & 0x1fff);
    (pn << 68) | (dn << 38) | u128::from(low)
}

/// Pack 128-bit OR-node sort key for `extract_pv`: keeps `!cu`, immediate mate, and `pr`
/// above `sh`, and places shortest `sh` strictly ahead of avoiding surplus (`!inc`) and `nouse2`.
#[inline(always)]
pub fn pack_or_sort_key_pv(
    pn_raw: u32,
    dn_raw: u32,
    sh_raw: u16,
    inc: bool,
    pr: bool,
    cu: bool,
    nouse2_raw: u8,
    tie13: u64,
) -> u128 {
    let pn = u128::from(pn_raw.min(INFINATE));
    let dn_clamped = dn_raw.min(INFINATE);
    let dn = if pn_raw > 0 && pn_raw < INFINATE {
        u128::from(INFINATE - dn_clamped)
    } else {
        u128::from(dn_clamped)
    };
    let cu_bit = if cu { 1u64 } else { 0u64 };
    let not_imm = if pn_raw == 0 && sh_raw == 0 {
        0u64
    } else {
        1u64
    };
    let not_pr = if pr { 0u64 } else { 1u64 };
    let inc_bit = if inc { 1u64 } else { 0u64 };
    let sh = u64::from(sh_raw.min(0x1fff));
    let nouse2 = u64::from(nouse2_raw.min(63));
    let low = (cu_bit << 35)
        | (not_imm << 34)
        | (not_pr << 33)
        | (sh << 20)
        | (inc_bit << 19)
        | (nouse2 << 13)
        | (tie13 & 0x1fff);
    (pn << 68) | (dn << 38) | u128::from(low)
}

/// Pack 128-bit AND-node sort key for post-search (`make_tree`, `bns_plus`, `extract_pv`):
/// for proven children (`pn_raw == 0`), prioritizes 1st = longest resistance (`max sh`),
/// 2nd = avoiding surplus (`!inc`), 3rd = fewer surplus pieces (`min nouse2`).
#[inline(always)]
pub fn pack_and_sort_key_mt(
    dn_raw: u32,
    is_rep: bool,
    rep_plus1: u16,
    pn_raw: u32,
    sh_raw: u16,
    inc: bool,
    nouse2_raw: u8,
    tie15: u64,
) -> u128 {
    let dn = u128::from(dn_raw.min(INFINATE));
    let pn = u128::from(pn_raw.min(INFINATE));
    let inc_bit = if inc { 1u64 } else { 0u64 };
    let nouse2 = u64::from(nouse2_raw.min(63));
    let sh_clamped = sh_raw.min(0x1fff);
    let sh_ord = if pn_raw == 0 {
        u64::from(0x1fff - sh_clamped)
    } else {
        u64::from(sh_clamped)
    };
    let low = (sh_ord << 22) | (inc_bit << 21) | (nouse2 << 15) | (tie15 & 0x7fff);
    let is_rep_bit = if is_rep { 1u128 } else { 0u128 };
    let inv_rep = u128::from(u16::MAX - rep_plus1);
    (dn << 84) | (is_rep_bit << 82) | (inv_rep << 66) | (pn << 36) | u128::from(low)
}

/// Predicate governing whether `tsumi_update` replaces an existing proven card's `sh`/`hinc`:
/// when not forced (`!force_sh || existing_protect`), never worsens `sh` (`new_sh > existing_sh`),
/// always accepts strictly shorter `sh`, and breaks exact `sh` ties by clearing `hinc`.
#[inline(always)]
pub fn tsumi_should_update_sh(
    force_sh: bool,
    existing_protect: bool,
    existing_sh: u16,
    existing_hinc: bool,
    new_sh: u16,
    new_hinc: bool,
) -> bool {
    (force_sh && !existing_protect)
        || existing_sh > new_sh
        || (existing_sh == new_sh && existing_hinc && !new_hinc)
}
