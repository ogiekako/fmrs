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
use crate::position::bitboard::{
    bishop_power, bishop_reachable, king_power, king_then_king_or_night_power, knight_power,
    lance_power, lance_reachable, ordered_between, power, reachable_core, reachable_sub,
    rook_power, rook_reachable, BitBoard, Square,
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

#[inline]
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
pub fn is_around_dest_handled_by_leap(
    source: Square,
    dest: Square,
    source_kind: Kind,
    turn: Color,
) -> bool {
    match source_kind {
        Kind::Bishop | Kind::ProBishop => bishop_power(dest).contains(source),
        Kind::Rook | Kind::ProRook => rook_power(dest).contains(source),
        Kind::Lance => lance_power(turn.opposite(), dest).contains(source),
        _ => false,
    }
}

#[inline]
pub fn does_drop_check_opponent(pos: &PositionAux, turn: Color, dst: Square, kind: Kind) -> bool {
    let opp = turn.opposite();
    match pos.king_pos(opp) {
        None => false,
        Some(opp_king) => reachable_sub(pos, opp, opp_king, kind).contains(dst),
    }
}

#[inline]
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

#[inline]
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
    let lances = pos.bitboard(attacker_color, Kind::Lance);
    let bishopish = pos.bishopish() & attacker_color_bb;
    let rookish = pos.rookish() & attacker_color_bb;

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

#[allow(clippy::too_many_arguments)]
#[inline]
pub fn gen_evasions_to<S: MoveSink>(
    pos: &PositionAux,
    king_pos: Square,
    pinned_bb: BitBoard,
    lance_bb: BitBoard,
    knight_bb: BitBoard,
    bishopish_bb: BitBoard,
    rookish_bb: BitBoard,
    dest: Square,
    include_drop: bool,
    should_return_check: bool,
    sink: &mut S,
) -> AdvanceResult<()> {
    let turn = pos.turn();
    let opposite = turn.opposite();

    if include_drop {
        for kind in pos.hand_kinds(turn) {
            if !(kind == Kind::Pawn && pos.col_has_pawn_at(turn, dest)) {
                if is_movable(turn, dest, kind) {
                    if !should_return_check || does_drop_check_opponent(pos, turn, dest, kind) {
                        sink.emit_drop(dest, kind)?;
                    }
                }
            }
        }
    }

    let around_dest = (king_power(dest) & pos.color_bb(turn)).without(king_pos);
    for source_pos in around_dest {
        let source_kind = pos.must_get_kind(source_pos);
        if !is_around_dest_handled_by_leap(source_pos, dest, source_kind, turn) {
            if power(turn, source_pos, source_kind).contains(dest)
                && is_pin_compatible(king_pos, pinned_bb, source_pos, dest)
            {
                emit_move_promotions(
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
    if !bishopish_bb.is_empty() {
        let sources = bishop_reachable(occ, dest) & bishopish_bb;
        for source_pos in sources {
            if is_pin_compatible(king_pos, pinned_bb, source_pos, dest) {
                let source_kind = pos.must_get_kind(source_pos);
                emit_move_promotions(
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
    if !rookish_bb.is_empty() {
        let sources = rook_reachable(occ, dest) & rookish_bb;
        for source_pos in sources {
            if is_pin_compatible(king_pos, pinned_bb, source_pos, dest) {
                let source_kind = pos.must_get_kind(source_pos);
                emit_move_promotions(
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

    Ok(())
}

#[inline]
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
        let pinned_bb = compute_pinned_bb(pos, turn, turn);
        let turn_bb = pos.color_bb(turn);
        let lance_bb = pos.kind_bb(Kind::Lance) & turn_bb;
        let knight_bb = pos.kind_bb(Kind::Knight) & turn_bb;
        let bishopish_bb = pos.bishopish() & turn_bb;
        let rookish_bb = pos.rookish() & turn_bb;

        gen_evasions_to(
            pos,
            king_pos,
            pinned_bb,
            lance_bb,
            knight_bb,
            bishopish_bb,
            rookish_bb,
            att.first_pos(),
            false,
            should_return_check,
            sink,
        )?;

        if att.first_kind().is_line_piece() {
            for block_sq in ordered_between(king_pos, att.first_pos()) {
                gen_evasions_to(
                    pos,
                    king_pos,
                    pinned_bb,
                    lance_bb,
                    knight_bb,
                    bishopish_bb,
                    rookish_bb,
                    block_sq,
                    true,
                    should_return_check,
                    sink,
                )?;
            }
        }
    }
    Ok(())
}
