//! Pure bitboard kernel for Black check generation.
//!
//! IMPORTANT: This file is parsed directly by the AST-to-Lean transpiler test
//! to generate `lean/Fmrs/Generated/BlackKernel.lean`. Keep functions within
//! the pure kernel subset (`let` bindings, `if`/`else`, `match`, `for sq in bb`,
//! `fold_squares`, and `MoveSink` emissions).

use crate::piece::{Color, Kind};
use crate::position::advance::options::AdvanceResult;
use crate::position::advance::pinned::{bishop_between, rook_between};
use crate::position::bitboard::{
    bishop_power, bishop_reachable, gold_power, king_power, knight_power, lance_power,
    lance_reachable, lion_king_power, pawn_power, power, reachable, reachable_sub, rook_power,
    rook_reachable, silver_power, BitBoard, Square,
};
use crate::position::position::PositionAux;

pub trait MoveSink {
    fn emit_drop(&mut self, pos: Square, kind: Kind) -> AdvanceResult<()>;
    fn emit_move(
        &mut self,
        source: Square,
        source_kind: Kind,
        dest: Square,
        promote: bool,
    ) -> AdvanceResult<()>;
}

#[inline(always)]
pub fn check_pin_between(
    acc: BitBoard,
    blocker_bb: BitBoard,
    occupied: BitBoard,
    between: BitBoard,
) -> BitBoard {
    let blockers = between & occupied;
    if blockers.count_ones() == 1 {
        let b = blockers.singleton();
        if blocker_bb.contains(b) {
            acc.with(b)
        } else {
            acc
        }
    } else {
        acc
    }
}

#[inline(always)]
pub fn compute_pinned_bb(pos: &PositionAux, king_color: Color, blocker_color: Color) -> BitBoard {
    match pos.king_pos(king_color) {
        None => BitBoard::EMPTY,
        Some(king_pos) => {
            let blocker_bb = pos.color_bb(blocker_color);
            if blocker_bb.is_empty() {
                BitBoard::EMPTY
            } else {
                let attacker_color = king_color.opposite();
                let attacker_bb = pos.color_bb(attacker_color);
                let lance_attackers =
                    pos.bitboard(attacker_color, Kind::Lance) & lance_power(king_color, king_pos);
                let bishop_attackers = pos.bishopish() & attacker_bb & bishop_power(king_pos);
                let rook_attackers = pos.rookish() & attacker_bb & rook_power(king_pos);
                if (lance_attackers | bishop_attackers | rook_attackers).is_empty() {
                    BitBoard::EMPTY
                } else {
                    let occupied = pos.occupied_bb();
                    let acc = lance_attackers.fold_squares(BitBoard::EMPTY, |acc, attacker_pos| {
                        check_pin_between(
                            acc,
                            blocker_bb,
                            occupied,
                            rook_between(king_pos, attacker_pos),
                        )
                    });
                    let acc = bishop_attackers.fold_squares(acc, |acc, attacker_pos| {
                        check_pin_between(
                            acc,
                            blocker_bb,
                            occupied,
                            bishop_between(king_pos, attacker_pos),
                        )
                    });
                    rook_attackers.fold_squares(acc, |acc, attacker_pos| {
                        check_pin_between(
                            acc,
                            blocker_bb,
                            occupied,
                            rook_between(king_pos, attacker_pos),
                        )
                    })
                }
            }
        }
    }
}

#[inline(always)]
pub fn restrict_by_pin(
    black_king_pos: Option<Square>,
    black_pinned_bb: BitBoard,
    src: Square,
    raw_cands: BitBoard,
) -> BitBoard {
    if black_pinned_bb.contains(src) {
        match black_king_pos {
            Some(bk) => raw_cands & BitBoard::ray_from(bk, src),
            None => raw_cands,
        }
    } else {
        raw_cands
    }
}

#[inline]
pub fn is_black_king_attacked_after_move(
    pos: &PositionAux,
    king_src: Square,
    king_dst: Square,
) -> bool {
    let occ_after = pos.occupied_bb().without(king_src).with(king_dst);
    let white_after = pos.white_bb().without(king_dst);
    let step_hit = !(pawn_power(Color::BLACK, king_dst) & pos.kind_bb(Kind::Pawn) & white_after)
        .is_empty()
        || !(knight_power(Color::BLACK, king_dst) & pos.kind_bb(Kind::Knight) & white_after)
            .is_empty()
        || !(silver_power(Color::BLACK, king_dst) & pos.kind_bb(Kind::Silver) & white_after)
            .is_empty()
        || !(gold_power(Color::BLACK, king_dst) & pos.goldish() & white_after).is_empty()
        || king_power(king_dst).contains(pos.white_king_pos())
        || !(king_power(king_dst)
            & (pos.bishopish() | pos.rookish())
            & pos.kind_bb_promote_layer()
            & white_after)
            .is_empty();
    step_hit
        || !(lance_reachable(occ_after, Color::BLACK, king_dst)
            & pos.kind_bb(Kind::Lance)
            & white_after)
            .is_empty()
        || !(bishop_reachable(occ_after, king_dst) & pos.bishopish() & white_after).is_empty()
        || !(rook_reachable(occ_after, king_dst) & pos.rookish() & white_after).is_empty()
}

#[inline(always)]
pub fn gen_drops<S: MoveSink>(pos: &PositionAux, sink: &mut S) -> AdvanceResult<()> {
    let white_king_pos = pos.white_king_pos();
    for kind in pos.black_hand_kinds() {
        if !(kind == Kind::Pawn && pos.black_col_has_pawn(white_king_pos)) {
            let empty_attack_squares =
                reachable_sub(pos, Color::WHITE, white_king_pos, kind).and_not(pos.occupied_bb());
            for dst in empty_attack_squares {
                sink.emit_drop(dst, kind)?;
            }
        }
    }
    Ok(())
}

#[inline(always)]
pub fn gen_non_leap_direct<S: MoveSink>(
    pos: &PositionAux,
    black_king_pos: Option<Square>,
    black_pinned_bb: BitBoard,
    sink: &mut S,
) -> AdvanceResult<()> {
    let white_king_pos = pos.white_king_pos();
    let lion_king_range = lion_king_power(white_king_pos);
    let attacker_cands = pos.pawn_silver_goldish() & lion_king_range & pos.black_bb();
    if attacker_cands.is_empty() {
        return Ok(());
    }

    let king_range = king_power(white_king_pos).and_not(pos.color_bb_and_stone(Color::BLACK));
    let attack_pawn = power(Color::WHITE, white_king_pos, Kind::Pawn);
    let attack_silver = power(Color::WHITE, white_king_pos, Kind::Silver);
    let attack_gold = power(Color::WHITE, white_king_pos, Kind::Gold);

    for attacker_pos in attacker_cands {
        let attacker_source_kind = pos.must_get_kind(attacker_pos);
        let raw_range = power(Color::BLACK, attacker_pos, attacker_source_kind) & king_range;
        let attacker_range =
            restrict_by_pin(black_king_pos, black_pinned_bb, attacker_pos, raw_range);
        if !attacker_range.is_empty() {
            let attack_unp = match attacker_source_kind {
                Kind::Pawn => attack_pawn,
                Kind::Silver => attack_silver,
                _ => attack_gold,
            };
            for dest in attacker_range & attack_unp {
                sink.emit_move(attacker_pos, attacker_source_kind, dest, false)?;
            }

            if attacker_source_kind == Kind::Pawn || attacker_source_kind == Kind::Silver {
                let attack_squares = if BitBoard::BLACK_PROMOTABLE.contains(attacker_pos) {
                    attack_gold
                } else {
                    attack_gold & BitBoard::BLACK_PROMOTABLE
                };
                for dest in attacker_range & attack_squares {
                    sink.emit_move(attacker_pos, attacker_source_kind, dest, true)?;
                }
            }
        }
    }
    Ok(())
}

#[inline(always)]
pub fn gen_lance_or_knight_direct<S: MoveSink>(
    pos: &PositionAux,
    black_king_pos: Option<Square>,
    black_pinned_bb: BitBoard,
    source_kind: Kind,
    attackers: BitBoard,
    promo_gold: BitBoard,
    sink: &mut S,
) -> AdvanceResult<()> {
    if attackers.is_empty() {
        return Ok(());
    }
    let white_king_pos = pos.white_king_pos();
    let no_promotion_dest_cands = reachable(pos, Color::WHITE, white_king_pos, source_kind, true);
    let promo_gold_restricted = promo_gold & BitBoard::BLACK_PROMOTABLE;
    for attacker_pos in attackers {
        let raw_reach = reachable_sub(pos, Color::BLACK, attacker_pos, source_kind);
        let attacker_reachable =
            restrict_by_pin(black_king_pos, black_pinned_bb, attacker_pos, raw_reach);
        for dest in attacker_reachable & no_promotion_dest_cands {
            sink.emit_move(attacker_pos, source_kind, dest, false)?;
        }
        let dest_cands = if BitBoard::BLACK_PROMOTABLE.contains(attacker_pos) {
            promo_gold
        } else {
            promo_gold_restricted
        };
        for dest in attacker_reachable & dest_cands {
            sink.emit_move(attacker_pos, source_kind, dest, true)?;
        }
    }
    Ok(())
}

#[inline(always)]
pub fn gen_leap_direct<S: MoveSink>(
    pos: &PositionAux,
    black_king_pos: Option<Square>,
    black_pinned_bb: BitBoard,
    sink: &mut S,
) -> AdvanceResult<()> {
    let white_king_pos = pos.white_king_pos();

    let lance_bb = pos.bitboard(Color::BLACK, Kind::Lance);
    let knight_bb = pos.bitboard(Color::BLACK, Kind::Knight);
    if !lance_bb.is_empty() || !knight_bb.is_empty() {
        let promo_gold = reachable(pos, Color::WHITE, white_king_pos, Kind::Gold, true);
        gen_lance_or_knight_direct(
            pos,
            black_king_pos,
            black_pinned_bb,
            Kind::Lance,
            lance_bb,
            promo_gold,
            sink,
        )?;
        gen_lance_or_knight_direct(
            pos,
            black_king_pos,
            black_pinned_bb,
            Kind::Knight,
            knight_bb,
            promo_gold,
            sink,
        )?;
    }

    let promote_layer = pos.kind_bb_promote_layer();
    let bishopish_black = pos.bishopish() & pos.black_bb();
    if !bishopish_black.is_empty() {
        let bishop_bb = bishopish_black.and_not(promote_layer);
        let pro_bishop_bb = bishopish_black & promote_layer;
        let occ = pos.occupied_bb();
        let excl = pos.color_bb_and_stone(Color::BLACK);
        let king_reach_bishop = if !bishop_bb.is_empty() {
            bishop_reachable(occ, white_king_pos).and_not(excl)
        } else {
            BitBoard::EMPTY
        };
        let king_reach_pro_bishop = if !bishop_bb.is_empty() {
            king_reach_bishop | king_power(white_king_pos).and_not(excl)
        } else {
            reachable(pos, Color::WHITE, white_king_pos, Kind::ProBishop, true)
        };
        let king_reach_pro_bishop_restricted = king_reach_pro_bishop & BitBoard::BLACK_PROMOTABLE;

        for attacker_pos in bishop_bb {
            let raw_reach = reachable_sub(pos, Color::BLACK, attacker_pos, Kind::Bishop);
            let attacker_reachable =
                restrict_by_pin(black_king_pos, black_pinned_bb, attacker_pos, raw_reach);
            for dest in attacker_reachable & king_reach_bishop {
                sink.emit_move(attacker_pos, Kind::Bishop, dest, false)?;
            }
            let promo_cands = if BitBoard::BLACK_PROMOTABLE.contains(attacker_pos) {
                king_reach_pro_bishop
            } else {
                king_reach_pro_bishop_restricted
            };
            for dest in attacker_reachable & promo_cands {
                sink.emit_move(attacker_pos, Kind::Bishop, dest, true)?;
            }
        }
        for attacker_pos in pro_bishop_bb {
            let raw_reach = reachable_sub(pos, Color::BLACK, attacker_pos, Kind::ProBishop);
            let attacker_reachable =
                restrict_by_pin(black_king_pos, black_pinned_bb, attacker_pos, raw_reach);
            for dest in attacker_reachable & king_reach_pro_bishop {
                sink.emit_move(attacker_pos, Kind::ProBishop, dest, false)?;
            }
        }
    }

    let rookish_black = pos.rookish() & pos.black_bb();
    if !rookish_black.is_empty() {
        let rook_bb = rookish_black.and_not(promote_layer);
        let pro_rook_bb = rookish_black & promote_layer;
        let occ = pos.occupied_bb();
        let excl = pos.color_bb_and_stone(Color::BLACK);
        let king_reach_rook = if !rook_bb.is_empty() {
            rook_reachable(occ, white_king_pos).and_not(excl)
        } else {
            BitBoard::EMPTY
        };
        let king_reach_pro_rook = if !rook_bb.is_empty() {
            king_reach_rook | king_power(white_king_pos).and_not(excl)
        } else {
            reachable(pos, Color::WHITE, white_king_pos, Kind::ProRook, true)
        };
        let king_reach_pro_rook_restricted = king_reach_pro_rook & BitBoard::BLACK_PROMOTABLE;

        for attacker_pos in rook_bb {
            let raw_reach = reachable_sub(pos, Color::BLACK, attacker_pos, Kind::Rook);
            let attacker_reachable =
                restrict_by_pin(black_king_pos, black_pinned_bb, attacker_pos, raw_reach);
            for dest in attacker_reachable & king_reach_rook {
                sink.emit_move(attacker_pos, Kind::Rook, dest, false)?;
            }
            let promo_cands = if BitBoard::BLACK_PROMOTABLE.contains(attacker_pos) {
                king_reach_pro_rook
            } else {
                king_reach_pro_rook_restricted
            };
            for dest in attacker_reachable & promo_cands {
                sink.emit_move(attacker_pos, Kind::Rook, dest, true)?;
            }
        }
        for attacker_pos in pro_rook_bb {
            let raw_reach = reachable_sub(pos, Color::BLACK, attacker_pos, Kind::ProRook);
            let attacker_reachable =
                restrict_by_pin(black_king_pos, black_pinned_bb, attacker_pos, raw_reach);
            for dest in attacker_reachable & king_reach_pro_rook {
                sink.emit_move(attacker_pos, Kind::ProRook, dest, false)?;
            }
        }
    }

    Ok(())
}

#[inline(always)]
pub fn gen_discovered<S: MoveSink>(
    pos: &PositionAux,
    black_king_pos: Option<Square>,
    black_pinned_bb: BitBoard,
    sink: &mut S,
) -> AdvanceResult<()> {
    let blockers_bb = compute_pinned_bb(pos, Color::WHITE, Color::BLACK);
    if blockers_bb.is_empty() {
        return Ok(());
    }
    let white_king_pos = pos.white_king_pos();

    for blocker_pos in blockers_bb {
        let blocker_kind = pos.must_get_kind(blocker_pos);
        let raw_cands = reachable(pos, Color::BLACK, blocker_pos, blocker_kind, false)
            .and_not(BitBoard::ray_from(white_king_pos, blocker_pos));
        let blocker_dest_cands =
            restrict_by_pin(black_king_pos, black_pinned_bb, blocker_pos, raw_cands);

        let direct_unpromoted = reachable_sub(pos, Color::WHITE, white_king_pos, blocker_kind);
        let unpromoted_legal = match blocker_kind {
            Kind::Pawn | Kind::Lance => BitBoard::FULL.and_not(BitBoard::ROW1),
            Kind::Knight => BitBoard::FULL.and_not(BitBoard::ROW1 | BitBoard::ROW2),
            _ => BitBoard::FULL,
        };
        let pure_unpromoted = blocker_dest_cands.and_not(direct_unpromoted) & unpromoted_legal;

        for blocker_dest in pure_unpromoted {
            if !(blocker_kind == Kind::King
                && is_black_king_attacked_after_move(pos, blocker_pos, blocker_dest))
            {
                sink.emit_move(blocker_pos, blocker_kind, blocker_dest, false)?;
            }
        }

        match blocker_kind.promote() {
            Some(promoted_kind) => {
                let direct_promoted =
                    reachable_sub(pos, Color::WHITE, white_king_pos, promoted_kind);
                let promoted_legal = if BitBoard::BLACK_PROMOTABLE.contains(blocker_pos) {
                    BitBoard::FULL
                } else {
                    BitBoard::BLACK_PROMOTABLE
                };
                let pure_promoted = blocker_dest_cands.and_not(direct_promoted) & promoted_legal;
                for blocker_dest in pure_promoted {
                    sink.emit_move(blocker_pos, blocker_kind, blocker_dest, true)?;
                }
            }
            None => {}
        }
    }
    Ok(())
}

#[inline(always)]
pub fn gen_black_checks<S: MoveSink>(pos: &PositionAux, sink: &mut S) -> AdvanceResult<()> {
    gen_drops(pos, sink)?;
    let black_king_pos = pos.black_king_pos();
    let black_pinned_bb = compute_pinned_bb(pos, Color::BLACK, Color::BLACK);
    gen_non_leap_direct(pos, black_king_pos, black_pinned_bb, sink)?;
    gen_leap_direct(pos, black_king_pos, black_pinned_bb, sink)?;
    gen_discovered(pos, black_king_pos, black_pinned_bb, sink)?;
    Ok(())
}
