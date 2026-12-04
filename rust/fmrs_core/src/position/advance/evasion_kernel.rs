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
use crate::position::advance::black_kernel::{compute_pinned_bb, restrict_by_pin, MoveSink};
use crate::position::advance::options::AdvanceResult;
use crate::position::advance::pinned::{bishop_between, rook_between};
use crate::position::bitboard::{
    bishop_power, bishop_reachable, diag_step_power, gold_power, gold_step_bb, king_power,
    king_step_bb, king_then_king_or_night_power, king_zone_bishop_power, king_zone_lance_power,
    king_zone_rook_power, knight_power, knight_step_bb, lance_power, lance_reachable,
    ordered_between, ortho_step_power, pawn_advance_sq, pawn_power, pawn_step_bb, reachable_core,
    reachable_sub, rook_power, rook_reachable, silver_power, silver_step_bb, BitBoard, Square,
};
use crate::position::position::PositionAux;
use crate::position::rule::{
    filter_drop_kinds, is_movable, movable_dest_mask, promotable, promotable_mask,
};

#[inline(always)]
pub fn step_attackers_on(
    pos: &PositionAux,
    king_color: Color,
    king_pos: Square,
    opponent_bb: BitBoard,
) -> BitBoard {
    let pro_layer = pos.kind_bb_promote_layer();
    let step_union = (pawn_power(king_color, king_pos) & pos.kind_bb(Kind::Pawn))
        | (knight_power(king_color, king_pos) & pos.kind_bb(Kind::Knight))
        | (silver_power(king_color, king_pos) & pos.kind_bb(Kind::Silver))
        | (gold_power(king_color, king_pos) & pos.goldish())
        | (king_power(king_pos) & pos.kind_bb(Kind::King))
        | (ortho_step_power(king_pos) & pos.bishopish() & pro_layer)
        | (diag_step_power(king_pos) & pos.rookish() & pro_layer);
    step_union & opponent_bb
}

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
pub fn merge_attackers_bb(
    pos: &PositionAux,
    acc: Option<Attacker>,
    att_bb: BitBoard,
    early_return: bool,
) -> Option<Attacker> {
    if att_bb.is_empty() || (early_return && acc.is_some()) || is_double_check_opt(acc) {
        acc
    } else {
        match att_bb.first_sq() {
            None => acc,
            Some(sq1) => {
                let acc1 = record_attacker(acc, sq1, pos.must_get_kind(sq1));
                if early_return || is_double_check_opt(acc1) {
                    acc1
                } else {
                    match att_bb.without(sq1).first_sq() {
                        None => acc1,
                        Some(sq2) => record_attacker(acc1, sq2, pos.must_get_kind(sq2)),
                    }
                }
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
            if opponent_bb.is_empty() {
                None
            } else {
                let near_opp =
                    (king_power(king_pos) | knight_power(king_color, king_pos)) & opponent_bb;
                let step_att = if !near_opp.is_empty() {
                    step_attackers_on(pos, king_color, king_pos, near_opp)
                } else {
                    BitBoard::EMPTY
                };
                let acc = merge_attackers_bb(pos, None, step_att, early_return);
                if (early_return && acc.is_some()) || is_double_check_opt(acc) {
                    acc
                } else {
                    let occupied = pos.occupied_bb();
                    let ortho_opp = opponent_bb & rook_power(king_pos);
                    let acc = if !ortho_opp.is_empty() {
                        let lance_ray_opp = ortho_opp & lance_power(king_color, king_pos);
                        let acc_l = if !lance_ray_opp.is_empty() {
                            let lance_cands = pos.kind_bb(Kind::Lance) & lance_ray_opp;
                            if !lance_cands.is_empty() {
                                merge_attackers_bb(
                                    pos,
                                    acc,
                                    lance_reachable(occupied, king_color, king_pos) & lance_cands,
                                    early_return,
                                )
                            } else {
                                acc
                            }
                        } else {
                            acc
                        };
                        if (early_return && acc_l.is_some()) || is_double_check_opt(acc_l) {
                            acc_l
                        } else {
                            let rook_cands = pos.rookish() & ortho_opp;
                            if !rook_cands.is_empty() {
                                merge_attackers_bb(
                                    pos,
                                    acc_l,
                                    rook_reachable(occupied, king_pos) & rook_cands,
                                    early_return,
                                )
                            } else {
                                acc_l
                            }
                        }
                    } else {
                        acc
                    };
                    if (early_return && acc.is_some()) || is_double_check_opt(acc) {
                        acc
                    } else {
                        let diag_opp = opponent_bb & bishop_power(king_pos);
                        if !diag_opp.is_empty() {
                            let bishop_cands = pos.bishopish() & diag_opp;
                            if !bishop_cands.is_empty() {
                                merge_attackers_bb(
                                    pos,
                                    acc,
                                    bishop_reachable(occupied, king_pos) & bishop_cands,
                                    early_return,
                                )
                            } else {
                                acc
                            }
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
pub fn emit_unpromotable_dests<S: MoveSink>(
    pos: &PositionAux,
    turn: Color,
    src: Square,
    source_kind: Kind,
    dests: BitBoard,
    should_return_check: bool,
    sink: &mut S,
) -> AdvanceResult<()> {
    if !should_return_check {
        sink.emit_moves_from(src, source_kind, dests, false)?;
    } else {
        for dst in dests {
            if does_move_check_opponent(pos, turn, src, source_kind, dst) {
                sink.emit_move(src, source_kind, dst, false)?;
            }
        }
    }
    Ok(())
}

#[inline(always)]
pub fn emit_promotable_dests<S: MoveSink>(
    pos: &PositionAux,
    turn: Color,
    src: Square,
    source_kind: Kind,
    promoted_kind: Kind,
    dests: BitBoard,
    should_return_check: bool,
    sink: &mut S,
) -> AdvanceResult<()> {
    if dests.is_empty() {
        return Ok(());
    }
    let promo_dests = if promotable(src, turn) {
        dests
    } else {
        dests & promotable_mask(turn)
    };
    let unpromo_dests = dests & movable_dest_mask(turn, source_kind);
    if !should_return_check {
        sink.emit_moves_from(src, source_kind, promo_dests, true)?;
        sink.emit_moves_from(src, source_kind, unpromo_dests, false)?;
    } else {
        for dst in promo_dests {
            if does_move_check_opponent(pos, turn, src, promoted_kind, dst) {
                sink.emit_move(src, source_kind, dst, true)?;
            }
        }
        for dst in unpromo_dests {
            if does_move_check_opponent(pos, turn, src, source_kind, dst) {
                sink.emit_move(src, source_kind, dst, false)?;
            }
        }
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

    let near_att = king_then_king_or_night_power(king_color, king_pos) & attacker_color_bb;
    let king_reachable = if near_att.is_empty() {
        king_reachable_init
    } else {
        let pro_layer = pos.kind_bb_promote_layer();
        let enemy_pawns = pos.kind_bb(Kind::Pawn) & near_att;
        let enemy_knights = pos.kind_bb(Kind::Knight) & near_att;
        let enemy_silvers = pos.kind_bb(Kind::Silver) & near_att;
        let enemy_goldish = pos.goldish() & near_att;
        let enemy_king_steps =
            (pos.kind_bb(Kind::King) | ((pos.bishopish() | pos.rookish()) & pro_layer)) & near_att;

        let step_attacked = pawn_step_bb(attacker_color, enemy_pawns)
            | knight_step_bb(attacker_color, enemy_knights)
            | silver_step_bb(attacker_color, enemy_silvers)
            | gold_step_bb(attacker_color, enemy_goldish)
            | king_step_bb(enemy_king_steps);
        king_reachable_init.and_not(step_attacked)
    };
    if king_reachable.is_empty() {
        return Ok(());
    }

    let occ_no_king = pos.occupied_bb().without(king_pos);
    let lance_zone_att = attacker_color_bb & king_zone_lance_power(king_color, king_pos);
    let lances = if !lance_zone_att.is_empty() {
        pos.kind_bb(Kind::Lance) & lance_zone_att
    } else {
        BitBoard::EMPTY
    };
    let bishop_zone_att = attacker_color_bb & king_zone_bishop_power(king_pos);
    let bishopish = if !bishop_zone_att.is_empty() {
        pos.bishopish() & bishop_zone_att
    } else {
        BitBoard::EMPTY
    };
    let rook_zone_att = attacker_color_bb & king_zone_rook_power(king_pos);
    let rookish = if !rook_zone_att.is_empty() {
        pos.rookish() & rook_zone_att
    } else {
        BitBoard::EMPTY
    };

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
    if !should_return_check {
        sink.emit_moves_from(king_pos, Kind::King, safe_dests, false)?;
    } else {
        for dest in safe_dests {
            if does_move_check_opponent(pos, king_color, king_pos, Kind::King, dest) {
                sink.emit_move(king_pos, Kind::King, dest, false)?;
            }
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
        if !should_return_check {
            for dst in ordered_between(king_pos, att_pos) {
                let allow_pawn = no_pawn_cols.contains(dst);
                sink.emit_drops_at(dst, filter_drop_kinds(hand, turn, dst, allow_pawn))?;
            }
        } else {
            for dst in ordered_between(king_pos, att_pos) {
                let allow_pawn = no_pawn_cols.contains(dst);
                for kind in filter_drop_kinds(hand, turn, dst, allow_pawn) {
                    if drop_check_mask(pos, turn, kind).contains(dst) {
                        sink.emit_drop(dst, kind)?;
                    }
                }
            }
        }
    }
    Ok(())
}

#[inline(always)]
pub fn gen_move_evasions_bulk<S: MoveSink>(
    pos: &PositionAux,
    turn: Color,
    king_pos: Square,
    turn_bb: BitBoard,
    non_king_turn: BitBoard,
    target_mask: BitBoard,
    should_return_check: bool,
    sink: &mut S,
) -> AdvanceResult<()> {
    let opposite = turn.opposite();
    let king_opt = Some(king_pos);
    let pinned_bb = compute_pinned_bb(pos, turn, turn);

    let step1_cands = king_step_bb(target_mask) & non_king_turn;
    if !step1_cands.is_empty() {
        let pawn_zone = pawn_step_bb(opposite, target_mask) & step1_cands;
        if !pawn_zone.is_empty() {
            let pawn_cands = pawn_zone & pos.kind_bb(Kind::Pawn);
            for src in pawn_cands {
                let dst = pawn_advance_sq(turn, src);
                if is_pin_compatible(king_pos, pinned_bb, src, dst) {
                    emit_move_promotions(
                        pos,
                        turn,
                        src,
                        Kind::Pawn,
                        dst,
                        should_return_check,
                        sink,
                    )?;
                }
            }
        }

        let silver_zone = silver_step_bb(opposite, target_mask) & step1_cands;
        if !silver_zone.is_empty() {
            let silver_cands = silver_zone & pos.kind_bb(Kind::Silver);
            for src in silver_cands {
                let dests = restrict_by_pin(
                    king_opt,
                    pinned_bb,
                    src,
                    silver_power(turn, src) & target_mask,
                );
                emit_promotable_dests(
                    pos,
                    turn,
                    src,
                    Kind::Silver,
                    Kind::ProSilver,
                    dests,
                    should_return_check,
                    sink,
                )?;
            }
        }

        let gold_zone = gold_step_bb(opposite, target_mask) & step1_cands;
        if !gold_zone.is_empty() {
            let gold_cands = gold_zone & pos.goldish();
            for src in gold_cands {
                let dests = restrict_by_pin(
                    king_opt,
                    pinned_bb,
                    src,
                    gold_power(turn, src) & target_mask,
                );
                if !dests.is_empty() {
                    let source_kind = pos.must_get_kind(src);
                    emit_unpromotable_dests(
                        pos,
                        turn,
                        src,
                        source_kind,
                        dests,
                        should_return_check,
                        sink,
                    )?;
                }
            }
        }
    }

    let knight_zone = knight_step_bb(opposite, target_mask) & non_king_turn;
    if !knight_zone.is_empty() {
        let knight_cands = knight_zone & pos.kind_bb(Kind::Knight);
        for src in knight_cands {
            let dests = restrict_by_pin(
                king_opt,
                pinned_bb,
                src,
                knight_power(turn, src) & target_mask,
            );
            emit_promotable_dests(
                pos,
                turn,
                src,
                Kind::Knight,
                Kind::ProKnight,
                dests,
                should_return_check,
                sink,
            )?;
        }
    }

    let occ = pos.occupied_bb();
    let lance_turn = pos.kind_bb(Kind::Lance) & non_king_turn;
    if !lance_turn.is_empty() {
        let lance_cands = lance_turn & target_mask.col_mask_bb();
        for src in lance_cands {
            let dests = restrict_by_pin(
                king_opt,
                pinned_bb,
                src,
                lance_reachable(occ, turn, src) & target_mask,
            );
            emit_promotable_dests(
                pos,
                turn,
                src,
                Kind::Lance,
                Kind::ProLance,
                dests,
                should_return_check,
                sink,
            )?;
        }
    }

    let promote_layer = pos.kind_bb_promote_layer();
    let bishopish_turn = pos.bishopish() & turn_bb;
    if !bishopish_turn.is_empty() {
        let bishop_bb = bishopish_turn.and_not(promote_layer);
        let pro_bishop_bb = bishopish_turn & promote_layer;
        for src in bishop_bb {
            let dests = restrict_by_pin(
                king_opt,
                pinned_bb,
                src,
                bishop_reachable(occ, src) & target_mask,
            );
            emit_promotable_dests(
                pos,
                turn,
                src,
                Kind::Bishop,
                Kind::ProBishop,
                dests,
                should_return_check,
                sink,
            )?;
        }
        for src in pro_bishop_bb {
            let dests = restrict_by_pin(
                king_opt,
                pinned_bb,
                src,
                (bishop_reachable(occ, src) | ortho_step_power(src)) & target_mask,
            );
            emit_unpromotable_dests(
                pos,
                turn,
                src,
                Kind::ProBishop,
                dests,
                should_return_check,
                sink,
            )?;
        }
    }

    let rookish_turn = pos.rookish() & turn_bb;
    if !rookish_turn.is_empty() {
        let rook_bb = rookish_turn.and_not(promote_layer);
        let pro_rook_bb = rookish_turn & promote_layer;
        for src in rook_bb {
            let dests = restrict_by_pin(
                king_opt,
                pinned_bb,
                src,
                rook_reachable(occ, src) & target_mask,
            );
            emit_promotable_dests(
                pos,
                turn,
                src,
                Kind::Rook,
                Kind::ProRook,
                dests,
                should_return_check,
                sink,
            )?;
        }
        for src in pro_rook_bb {
            let dests = restrict_by_pin(
                king_opt,
                pinned_bb,
                src,
                (rook_reachable(occ, src) | diag_step_power(src)) & target_mask,
            );
            emit_unpromotable_dests(
                pos,
                turn,
                src,
                Kind::ProRook,
                dests,
                should_return_check,
                sink,
            )?;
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
                let target_mask = checker_between(king_pos, att.first_pos(), att.first_kind())
                    .with(att.first_pos());
                gen_move_evasions_bulk(
                    pos,
                    turn,
                    king_pos,
                    turn_bb,
                    non_king_turn,
                    target_mask,
                    should_return_check,
                    sink,
                )?;
            }
        } else if !non_king_turn.is_empty() {
            let target_mask = BitBoard::EMPTY.with(att.first_pos());
            gen_move_evasions_bulk(
                pos,
                turn,
                king_pos,
                turn_bb,
                non_king_turn,
                target_mask,
                should_return_check,
                sink,
            )?;
        }
    }
    Ok(())
}
