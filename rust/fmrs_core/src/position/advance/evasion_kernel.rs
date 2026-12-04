//! Pure bitboard kernel for check detection (`find_attacker`) and check evasion
//! generation (`gen_evasions`), covering both White evasions and Black counter-check
//! evasions (`should_return_check = true`).
//!
//! IMPORTANT: This file is parsed directly by the AST-to-Lean transpiler test
//! to generate `lean/Fmrs/Generated/EvasionKernel.lean`. Keep functions within
//! the pure kernel subset.
#![allow(
    clippy::too_many_arguments,
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::single_match
)]

use crate::piece::{Color, Kind};
use crate::position::advance::attack_prevent::Attacker;
use crate::position::advance::black_kernel::{compute_pinned_bb, MoveSink};
use crate::position::advance::options::AdvanceResult;
use crate::position::advance::pinned::{bishop_between, rook_between};
use crate::position::bitboard::{
    bishop_power, bishop_reachable, diag_step_power, gold_power, king_power,
    king_then_king_or_night_power, king_zone_bishop_power, king_zone_lance_power,
    king_zone_rook_power, knight_power, lance_power, lance_reachable, ordered_between,
    ortho_step_power, pawn_power, power, reachable_core, reachable_sub, rook_power, rook_reachable,
    silver_power, BitBoard, Square,
};
use crate::position::position::PositionAux;
use crate::position::rule::{is_movable, promotable};

#[inline(always)]
pub fn is_double_check_opt(acc: Option<Attacker>) -> bool {
    match acc {
        Some(a) => a.has_double_check(),
        None => false,
    }
}

#[inline(always)]
pub fn record_attacker(acc: Option<Attacker>, pos: Square, kind: Kind) -> Option<Attacker> {
    match acc {
        None => Some(Attacker::single(pos, kind)),
        Some(first) => {
            if first.has_double_check() {
                Some(first)
            } else {
                Some(first.with_second(pos, kind))
            }
        }
    }
}

#[inline(always)]
pub fn find_attacker(pos: &PositionAux, king_color: Color, early_return: bool) -> Option<Attacker> {
    match pos.king_pos(king_color) {
        None => None,
        Some(king_pos) => {
            let opponent_bb = pos.capturable_by(king_color);
            let king_power_area =
                (king_power(king_pos) | knight_power(king_color, king_pos)) & opponent_bb;
            let acc = king_power_area.fold_squares(None, |acc, sq| {
                if (early_return && acc.is_some()) || is_double_check_opt(acc) {
                    acc
                } else {
                    let kind = pos.must_get_kind(sq);
                    if power(king_color, king_pos, kind).contains(sq) {
                        record_attacker(acc, sq, kind)
                    } else {
                        acc
                    }
                }
            });
            let rem_opp = opponent_bb.and_not(king_power_area);
            if rem_opp.is_empty() || (early_return && acc.is_some()) || is_double_check_opt(acc) {
                acc
            } else {
                let occupied = pos.occupied_bb();
                let lance_cands =
                    pos.kind_bb(Kind::Lance) & rem_opp & lance_power(king_color, king_pos);
                let acc = if !lance_cands.is_empty() {
                    let attacking_lances =
                        lance_reachable(occupied, king_color, king_pos) & lance_cands;
                    attacking_lances
                        .fold_squares(acc, |acc, sq| record_attacker(acc, sq, Kind::Lance))
                } else {
                    acc
                };
                if (early_return && acc.is_some()) || is_double_check_opt(acc) {
                    acc
                } else {
                    let rook_cands = pos.rookish() & rem_opp & rook_power(king_pos);
                    let acc = if !rook_cands.is_empty() {
                        let attacking_rooks = rook_cands & rook_reachable(occupied, king_pos);
                        attacking_rooks.fold_squares(acc, |acc, sq| {
                            if (early_return && acc.is_some()) || is_double_check_opt(acc) {
                                acc
                            } else {
                                record_attacker(acc, sq, pos.must_get_kind(sq))
                            }
                        })
                    } else {
                        acc
                    };
                    if (early_return && acc.is_some()) || is_double_check_opt(acc) {
                        acc
                    } else {
                        let bishop_cands = pos.bishopish() & rem_opp & bishop_power(king_pos);
                        if !bishop_cands.is_empty() {
                            let attacking_bishops =
                                bishop_cands & bishop_reachable(occupied, king_pos);
                            attacking_bishops.fold_squares(acc, |acc, sq| {
                                if (early_return && acc.is_some()) || is_double_check_opt(acc) {
                                    acc
                                } else {
                                    record_attacker(acc, sq, pos.must_get_kind(sq))
                                }
                            })
                        } else {
                            acc
                        }
                    }
                }
            }
        }
    }
}

#[inline(always)]
pub fn is_pin_compatible(king_pos: Square, pinned_bb: BitBoard, src: Square, dst: Square) -> bool {
    if pinned_bb.contains(src) {
        BitBoard::ray_from(king_pos, src).contains(dst)
    } else {
        true
    }
}

#[inline(always)]
pub fn drop_check_mask(pos: &PositionAux, turn: Color, kind: Kind) -> BitBoard {
    let opp = turn.opposite();
    match pos.king_pos(opp) {
        None => BitBoard::EMPTY,
        Some(opp_king) => reachable_sub(pos, opp, opp_king, kind),
    }
}

#[inline(always)]
pub fn does_move_check_opponent(
    pos: &PositionAux,
    turn: Color,
    src: Square,
    final_kind: Kind,
    dst: Square,
) -> bool {
    let opp = turn.opposite();
    match pos.king_pos(opp) {
        None => false,
        Some(opp_king) => {
            let occ_after = pos.occupied_bb().without(src).with(dst);
            let direct = reachable_core(occ_after, opp, opp_king, final_kind).contains(dst);
            if direct {
                true
            } else {
                let turn_other = pos.color_bb(turn).without(src).without(dst);
                !(lance_reachable(occ_after, opp, opp_king) & pos.kind_bb(Kind::Lance) & turn_other)
                    .is_empty()
                    || !(bishop_reachable(occ_after, opp_king) & pos.bishopish() & turn_other)
                        .is_empty()
                    || !(rook_reachable(occ_after, opp_king) & pos.rookish() & turn_other)
                        .is_empty()
            }
        }
    }
}

#[inline(always)]
pub fn emit_unpromotable_move<S: MoveSink>(
    pos: &PositionAux,
    turn: Color,
    src: Square,
    source_kind: Kind,
    dst: Square,
    should_return_check: bool,
    sink: &mut S,
) -> AdvanceResult<()> {
    if !should_return_check || does_move_check_opponent(pos, turn, src, source_kind, dst) {
        sink.emit_move(src, source_kind, dst, false)?;
    }
    Ok(())
}

#[inline(always)]
pub fn emit_move_promotions<S: MoveSink>(
    pos: &PositionAux,
    turn: Color,
    src: Square,
    source_kind: Kind,
    dst: Square,
    should_return_check: bool,
    sink: &mut S,
) -> AdvanceResult<()> {
    match source_kind.promote() {
        Some(promoted_kind) => {
            if promotable(dst, turn) || promotable(src, turn) {
                if !should_return_check
                    || does_move_check_opponent(pos, turn, src, promoted_kind, dst)
                {
                    sink.emit_move(src, source_kind, dst, true)?;
                }
            }
        }
        None => {}
    }
    if is_movable(turn, dst, source_kind) {
        if !should_return_check || does_move_check_opponent(pos, turn, src, source_kind, dst) {
            sink.emit_move(src, source_kind, dst, false)?;
        }
    }
    Ok(())
}

#[inline(always)]
pub fn gen_king_evasions<S: MoveSink>(
    pos: &PositionAux,
    should_return_check: bool,
    sink: &mut S,
) -> AdvanceResult<()> {
    let king_color = pos.turn();
    let king_pos = pos.must_turn_king_pos();
    let attacker_color = king_color.opposite();
    let attacker_color_bb = pos.capturable_by(king_color);

    let king_reachable_init = king_power(king_pos).and_not(pos.color_bb_and_stone(king_color));
    if king_reachable_init.is_empty() {
        return Ok(());
    }

    let non_line_cands = king_then_king_or_night_power(king_color, king_pos) & attacker_color_bb;
    let king_reachable = non_line_cands.fold_squares(king_reachable_init, |kr, attacker_pos| {
        let attacker_kind = pos.must_get_kind(attacker_pos);
        match attacker_kind {
            Kind::Lance | Kind::Bishop | Kind::Rook => kr,
            Kind::ProBishop | Kind::ProRook => kr.and_not(king_power(attacker_pos)),
            _ => kr.and_not(power(attacker_color, attacker_pos, attacker_kind)),
        }
    });
    if king_reachable.is_empty() {
        return Ok(());
    }

    let occ_no_king = pos.occupied_bb().without(king_pos);
    let lances =
        pos.bitboard(attacker_color, Kind::Lance) & king_zone_lance_power(king_color, king_pos);
    let bishopish = pos.bishopish() & attacker_color_bb & king_zone_bishop_power(king_pos);
    let rookish = pos.rookish() & attacker_color_bb & king_zone_rook_power(king_pos);

    let attacked_by_line = lances.fold_squares(BitBoard::EMPTY, |acc, lance_pos| {
        acc | lance_reachable(occ_no_king, attacker_color, lance_pos)
    });
    let attacked_by_line = bishopish.fold_squares(attacked_by_line, |acc, bishop_pos| {
        acc | bishop_reachable(occ_no_king, bishop_pos)
    });
    let attacked_by_line = rookish.fold_squares(attacked_by_line, |acc, rook_pos| {
        acc | rook_reachable(occ_no_king, rook_pos)
    });

    let safe_dests = king_reachable.and_not(attacked_by_line);
    for dest in safe_dests {
        if !should_return_check
            || does_move_check_opponent(pos, king_color, king_pos, Kind::King, dest)
        {
            sink.emit_move(king_pos, Kind::King, dest, false)?;
        }
    }
    Ok(())
}

#[inline(always)]
pub fn gen_interposition_drops<S: MoveSink>(
    pos: &PositionAux,
    turn: Color,
    king_pos: Square,
    att_pos: Square,
    should_return_check: bool,
    sink: &mut S,
) -> AdvanceResult<()> {
    let hand = pos.hand_kinds(turn);
    if !hand.is_empty() {
        let no_pawn_cols = pos.no_pawn_cols_mask(turn);
        for dst in ordered_between(king_pos, att_pos) {
            let allow_pawn = no_pawn_cols.contains(dst);
            for kind in hand {
                if (!(kind == Kind::Pawn) || allow_pawn)
                    && is_movable(turn, dst, kind)
                    && (!should_return_check || drop_check_mask(pos, turn, kind).contains(dst))
                {
                    sink.emit_drop(dst, kind)?;
                }
            }
        }
    }
    Ok(())
}

#[inline(always)]
pub fn gen_move_evasions_to<S: MoveSink>(
    pos: &PositionAux,
    king_pos: Square,
    pinned_bb: BitBoard,
    pawn_bb: BitBoard,
    lance_bb: BitBoard,
    knight_bb: BitBoard,
    silver_bb: BitBoard,
    goldish_bb: BitBoard,
    bishop_bb: BitBoard,
    pro_bishop_bb: BitBoard,
    rook_bb: BitBoard,
    pro_rook_bb: BitBoard,
    dest: Square,
    should_return_check: bool,
    sink: &mut S,
) -> AdvanceResult<()> {
    let turn = pos.turn();
    let opposite = turn.opposite();

    if !pawn_bb.is_empty() {
        let sources = pawn_power(opposite, dest) & pawn_bb;
        for source_pos in sources {
            if is_pin_compatible(king_pos, pinned_bb, source_pos, dest) {
                emit_move_promotions(
                    pos,
                    turn,
                    source_pos,
                    Kind::Pawn,
                    dest,
                    should_return_check,
                    sink,
                )?;
            }
        }
    }
    if !silver_bb.is_empty() {
        let sources = silver_power(opposite, dest) & silver_bb;
        for source_pos in sources {
            if is_pin_compatible(king_pos, pinned_bb, source_pos, dest) {
                emit_move_promotions(
                    pos,
                    turn,
                    source_pos,
                    Kind::Silver,
                    dest,
                    should_return_check,
                    sink,
                )?;
            }
        }
    }
    if !goldish_bb.is_empty() {
        let sources = gold_power(opposite, dest) & goldish_bb;
        for source_pos in sources {
            if is_pin_compatible(king_pos, pinned_bb, source_pos, dest) {
                let source_kind = pos.must_get_kind(source_pos);
                emit_unpromotable_move(
                    pos,
                    turn,
                    source_pos,
                    source_kind,
                    dest,
                    should_return_check,
                    sink,
                )?;
            }
        }
    }
    if !pro_bishop_bb.is_empty() {
        let sources = ortho_step_power(dest) & pro_bishop_bb;
        for source_pos in sources {
            if is_pin_compatible(king_pos, pinned_bb, source_pos, dest) {
                emit_unpromotable_move(
                    pos,
                    turn,
                    source_pos,
                    Kind::ProBishop,
                    dest,
                    should_return_check,
                    sink,
                )?;
            }
        }
    }
    if !pro_rook_bb.is_empty() {
        let sources = diag_step_power(dest) & pro_rook_bb;
        for source_pos in sources {
            if is_pin_compatible(king_pos, pinned_bb, source_pos, dest) {
                emit_unpromotable_move(
                    pos,
                    turn,
                    source_pos,
                    Kind::ProRook,
                    dest,
                    should_return_check,
                    sink,
                )?;
            }
        }
    }

    let occ = pos.occupied_bb();
    if !lance_bb.is_empty() {
        let sources = lance_reachable(occ, opposite, dest) & lance_bb;
        for source_pos in sources {
            if is_pin_compatible(king_pos, pinned_bb, source_pos, dest) {
                emit_move_promotions(
                    pos,
                    turn,
                    source_pos,
                    Kind::Lance,
                    dest,
                    should_return_check,
                    sink,
                )?;
            }
        }
    }
    if !knight_bb.is_empty() {
        let sources = knight_power(opposite, dest) & knight_bb;
        for source_pos in sources {
            if is_pin_compatible(king_pos, pinned_bb, source_pos, dest) {
                emit_move_promotions(
                    pos,
                    turn,
                    source_pos,
                    Kind::Knight,
                    dest,
                    should_return_check,
                    sink,
                )?;
            }
        }
    }
    if !bishop_bb.is_empty() {
        let sources = bishop_reachable(occ, dest) & bishop_bb;
        for source_pos in sources {
            if is_pin_compatible(king_pos, pinned_bb, source_pos, dest) {
                emit_move_promotions(
                    pos,
                    turn,
                    source_pos,
                    Kind::Bishop,
                    dest,
                    should_return_check,
                    sink,
                )?;
            }
        }
    }
    if !pro_bishop_bb.is_empty() {
        let sources = bishop_reachable(occ, dest) & pro_bishop_bb;
        for source_pos in sources {
            if is_pin_compatible(king_pos, pinned_bb, source_pos, dest) {
                emit_unpromotable_move(
                    pos,
                    turn,
                    source_pos,
                    Kind::ProBishop,
                    dest,
                    should_return_check,
                    sink,
                )?;
            }
        }
    }
    if !rook_bb.is_empty() {
        let sources = rook_reachable(occ, dest) & rook_bb;
        for source_pos in sources {
            if is_pin_compatible(king_pos, pinned_bb, source_pos, dest) {
                emit_move_promotions(
                    pos,
                    turn,
                    source_pos,
                    Kind::Rook,
                    dest,
                    should_return_check,
                    sink,
                )?;
            }
        }
    }
    if !pro_rook_bb.is_empty() {
        let sources = rook_reachable(occ, dest) & pro_rook_bb;
        for source_pos in sources {
            if is_pin_compatible(king_pos, pinned_bb, source_pos, dest) {
                emit_unpromotable_move(
                    pos,
                    turn,
                    source_pos,
                    Kind::ProRook,
                    dest,
                    should_return_check,
                    sink,
                )?;
            }
        }
    }

    Ok(())
}

#[inline(always)]
pub fn checker_between(king_pos: Square, att_pos: Square, att_kind: Kind) -> BitBoard {
    match att_kind {
        Kind::Bishop | Kind::ProBishop => bishop_between(king_pos, att_pos),
        _ => rook_between(king_pos, att_pos),
    }
}

#[inline(always)]
pub fn gen_evasions<S: MoveSink>(
    pos: &PositionAux,
    att: Attacker,
    should_return_check: bool,
    sink: &mut S,
) -> AdvanceResult<()> {
    gen_king_evasions(pos, should_return_check, sink)?;
    if !att.has_double_check() {
        let turn = pos.turn();
        let king_pos = pos.must_turn_king_pos();
        let turn_bb = pos.color_bb(turn);
        let non_king_turn = turn_bb.without(king_pos);

        if att.first_kind().is_line_piece() {
            gen_interposition_drops(
                pos,
                turn,
                king_pos,
                att.first_pos(),
                should_return_check,
                sink,
            )?;
            if !non_king_turn.is_empty() {
                let between_bb = checker_between(king_pos, att.first_pos(), att.first_kind());
                let pinned_bb = compute_pinned_bb(pos, turn, turn);
                let promote_layer = pos.kind_bb_promote_layer();
                let pawn_bb = pos.kind_bb(Kind::Pawn) & turn_bb;
                let lance_bb = pos.kind_bb(Kind::Lance) & turn_bb;
                let knight_bb = pos.kind_bb(Kind::Knight) & turn_bb;
                let silver_bb = pos.kind_bb(Kind::Silver) & turn_bb;
                let goldish_bb = pos.goldish() & turn_bb;
                let bishopish_turn = pos.bishopish() & turn_bb;
                let bishop_bb = bishopish_turn.and_not(promote_layer);
                let pro_bishop_bb = bishopish_turn & promote_layer;
                let rookish_turn = pos.rookish() & turn_bb;
                let rook_bb = rookish_turn.and_not(promote_layer);
                let pro_rook_bb = rookish_turn & promote_layer;

                gen_move_evasions_to(
                    pos,
                    king_pos,
                    pinned_bb,
                    pawn_bb,
                    lance_bb,
                    knight_bb,
                    silver_bb,
                    goldish_bb,
                    bishop_bb,
                    pro_bishop_bb,
                    rook_bb,
                    pro_rook_bb,
                    att.first_pos(),
                    should_return_check,
                    sink,
                )?;
                for block_sq in between_bb {
                    gen_move_evasions_to(
                        pos,
                        king_pos,
                        pinned_bb,
                        pawn_bb,
                        lance_bb,
                        knight_bb,
                        silver_bb,
                        goldish_bb,
                        bishop_bb,
                        pro_bishop_bb,
                        rook_bb,
                        pro_rook_bb,
                        block_sq,
                        should_return_check,
                        sink,
                    )?;
                }
            }
        } else if !non_king_turn.is_empty() {
            let pinned_bb = compute_pinned_bb(pos, turn, turn);
            let promote_layer = pos.kind_bb_promote_layer();
            let pawn_bb = pos.kind_bb(Kind::Pawn) & turn_bb;
            let lance_bb = pos.kind_bb(Kind::Lance) & turn_bb;
            let knight_bb = pos.kind_bb(Kind::Knight) & turn_bb;
            let silver_bb = pos.kind_bb(Kind::Silver) & turn_bb;
            let goldish_bb = pos.goldish() & turn_bb;
            let bishopish_turn = pos.bishopish() & turn_bb;
            let bishop_bb = bishopish_turn.and_not(promote_layer);
            let pro_bishop_bb = bishopish_turn & promote_layer;
            let rookish_turn = pos.rookish() & turn_bb;
            let rook_bb = rookish_turn.and_not(promote_layer);
            let pro_rook_bb = rookish_turn & promote_layer;

            gen_move_evasions_to(
                pos,
                king_pos,
                pinned_bb,
                pawn_bb,
                lance_bb,
                knight_bb,
                silver_bb,
                goldish_bb,
                bishop_bb,
                pro_bishop_bb,
                rook_bb,
                pro_rook_bb,
                att.first_pos(),
                should_return_check,
                sink,
            )?;
        }
    }
    Ok(())
}
