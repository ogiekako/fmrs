//! Pure bitboard kernel for Black check generation.
//!
//! IMPORTANT: This file is parsed directly by the AST-to-Lean transpiler test
//! to generate `lean/Fmrs/Generated/BlackKernel.lean`. Keep functions within
//! the pure kernel subset (`let` bindings, `if`/`else`, `match`, `for sq in bb`,
//! `fold_squares`, and `MoveSink` emissions).
#![allow(
    clippy::too_many_arguments,
    clippy::collapsible_if,
    clippy::single_match
)]

use crate::piece::{Color, Kind, Kinds};
use crate::position::advance::options::AdvanceResult;
use crate::position::advance::pinned::{bishop_between, rook_between};
use crate::position::bitboard::{
    bishop_power, bishop_reachable, gold_power, king_power, knight_power, lance_power,
    lance_reachable, lion_king_power, pawn_advance_sq, pawn_power, pawn_step_bb,
    pro_bishop_reachable, pro_rook_reachable, reachable_core, reachable_sub, rook_power,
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

    #[inline(always)]
    fn emit_drops(&mut self, dests: BitBoard, kind: Kind) -> AdvanceResult<()> {
        for dst in dests {
            self.emit_drop(dst, kind)?;
        }
        Ok(())
    }

    #[inline(always)]
    fn emit_drops_at(&mut self, pos: Square, kinds: Kinds) -> AdvanceResult<()> {
        for kind in kinds {
            self.emit_drop(pos, kind)?;
        }
        Ok(())
    }

    #[inline(always)]
    fn emit_moves_from(
        &mut self,
        source: Square,
        source_kind: Kind,
        dests: BitBoard,
        promote: bool,
    ) -> AdvanceResult<()> {
        for dst in dests {
            self.emit_move(source, source_kind, dst, promote)?;
        }
        Ok(())
    }
}

#[inline(always)]
pub fn check_pin_between(
    acc: BitBoard,
    blocker_bb: BitBoard,
    occupied: BitBoard,
    between: BitBoard,
) -> BitBoard {
    let blockers = between & occupied;
    if blockers.is_singleton() {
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
                let ortho_att = attacker_bb & rook_power(king_pos);
                let diag_att = attacker_bb & bishop_power(king_pos);
                if (ortho_att | diag_att).is_empty() {
                    BitBoard::EMPTY
                } else {
                    let lance_attackers = if !ortho_att.is_empty() {
                        pos.kind_bb(Kind::Lance) & ortho_att & lance_power(king_color, king_pos)
                    } else {
                        BitBoard::EMPTY
                    };
                    let bishop_attackers = if !diag_att.is_empty() {
                        pos.bishopish() & diag_att
                    } else {
                        BitBoard::EMPTY
                    };
                    let rook_attackers = if !ortho_att.is_empty() {
                        pos.rookish() & ortho_att
                    } else {
                        BitBoard::EMPTY
                    };
                    if (lance_attackers | bishop_attackers | rook_attackers).is_empty() {
                        BitBoard::EMPTY
                    } else {
                        let occupied = pos.occupied_bb();
                        let acc =
                            lance_attackers.fold_squares(BitBoard::EMPTY, |acc, attacker_pos| {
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

#[inline(always)]
pub fn is_pin_allowed_opt(
    black_king_pos: Option<Square>,
    black_pinned_bb: BitBoard,
    src: Square,
    dst: Square,
) -> bool {
    if black_pinned_bb.contains(src) {
        match black_king_pos {
            Some(bk) => BitBoard::ray_from(bk, src).contains(dst),
            None => true,
        }
    } else {
        true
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
pub fn gen_drops_with_masks<S: MoveSink>(
    pos: &PositionAux,
    white_king_pos: Square,
    occ: BitBoard,
    wk_pawn: BitBoard,
    wk_knight: BitBoard,
    wk_silver: BitBoard,
    wk_gold: BitBoard,
    wk_bishop: BitBoard,
    wk_rook: BitBoard,
    sink: &mut S,
) -> AdvanceResult<()> {
    let hand = pos.black_hand_kinds();
    if hand.is_empty() {
        return Ok(());
    }
    for kind in hand {
        if !(kind == Kind::Pawn && pos.black_col_has_pawn(white_king_pos)) {
            let raw_att = match kind {
                Kind::Pawn => wk_pawn,
                Kind::Lance => lance_reachable(occ, Color::WHITE, white_king_pos),
                Kind::Knight => wk_knight,
                Kind::Silver => wk_silver,
                Kind::Gold => wk_gold,
                Kind::Bishop => wk_bishop,
                _ => wk_rook,
            };
            sink.emit_drops(raw_att.and_not(occ), kind)?;
        }
    }
    Ok(())
}

#[inline(always)]
pub fn gen_drops<S: MoveSink>(pos: &PositionAux, sink: &mut S) -> AdvanceResult<()> {
    let white_king_pos = pos.white_king_pos();
    let occ = pos.occupied_bb();
    let wk_bishop = if pos.has_hand(Color::BLACK, Kind::Bishop) {
        bishop_reachable(occ, white_king_pos)
    } else {
        BitBoard::EMPTY
    };
    let wk_rook = if pos.has_hand(Color::BLACK, Kind::Rook) {
        rook_reachable(occ, white_king_pos)
    } else {
        BitBoard::EMPTY
    };
    gen_drops_with_masks(
        pos,
        white_king_pos,
        occ,
        pawn_power(Color::WHITE, white_king_pos),
        knight_power(Color::WHITE, white_king_pos),
        silver_power(Color::WHITE, white_king_pos),
        gold_power(Color::WHITE, white_king_pos),
        wk_bishop,
        wk_rook,
        sink,
    )?;
    Ok(())
}

#[inline(always)]
pub fn gen_non_leap_direct_with_masks<S: MoveSink>(
    pos: &PositionAux,
    white_king_pos: Square,
    black_bb: BitBoard,
    excl: BitBoard,
    wk_pawn: BitBoard,
    wk_silver: BitBoard,
    wk_gold: BitBoard,
    black_king_pos: Option<Square>,
    black_pinned_bb: BitBoard,
    sink: &mut S,
) -> AdvanceResult<()> {
    let lion_king_range = lion_king_power(white_king_pos);
    let psg_cands = pos.pawn_silver_goldish() & lion_king_range & black_bb;
    if psg_cands.is_empty() {
        return Ok(());
    }

    let king_range = king_power(white_king_pos).and_not(excl);
    let wk_gold_promo = wk_gold & BitBoard::BLACK_PROMOTABLE;

    let pawn_bb = pos.kind_bb(Kind::Pawn) & black_bb;
    if !pawn_bb.is_empty() {
        let pawn_targets = (wk_pawn | wk_gold_promo).and_not(excl);
        let pawn_cands = pawn_step_bb(Color::WHITE, pawn_targets) & pawn_bb;
        for attacker_pos in pawn_cands {
            let dest = pawn_advance_sq(Color::BLACK, attacker_pos);
            if is_pin_allowed_opt(black_king_pos, black_pinned_bb, attacker_pos, dest) {
                if wk_pawn.contains(dest) {
                    sink.emit_move(attacker_pos, Kind::Pawn, dest, false)?;
                }
                if (BitBoard::BLACK_PROMOTABLE.contains(attacker_pos)
                    || BitBoard::BLACK_PROMOTABLE.contains(dest))
                    && wk_gold.contains(dest)
                {
                    sink.emit_move(attacker_pos, Kind::Pawn, dest, true)?;
                }
            }
        }
    }

    let silver_cands = pos.kind_bb(Kind::Silver) & lion_king_range & black_bb;
    if !silver_cands.is_empty() {
        for attacker_pos in silver_cands {
            let raw_range = silver_power(Color::BLACK, attacker_pos) & king_range;
            let attacker_range =
                restrict_by_pin(black_king_pos, black_pinned_bb, attacker_pos, raw_range);
            if !attacker_range.is_empty() {
                sink.emit_moves_from(
                    attacker_pos,
                    Kind::Silver,
                    attacker_range & wk_silver,
                    false,
                )?;
                let promo_squares = if BitBoard::BLACK_PROMOTABLE.contains(attacker_pos) {
                    wk_gold
                } else {
                    wk_gold_promo
                };
                sink.emit_moves_from(
                    attacker_pos,
                    Kind::Silver,
                    attacker_range & promo_squares,
                    true,
                )?;
            }
        }
    }

    let goldish_cands = pos.goldish() & lion_king_range & black_bb;
    let target_gold = king_range & wk_gold;
    if !goldish_cands.is_empty() && !target_gold.is_empty() {
        for attacker_pos in goldish_cands {
            let raw_dests = gold_power(Color::BLACK, attacker_pos) & target_gold;
            let dests = restrict_by_pin(black_king_pos, black_pinned_bb, attacker_pos, raw_dests);
            if !dests.is_empty() {
                let kind = pos.must_get_kind(attacker_pos);
                sink.emit_moves_from(attacker_pos, kind, dests, false)?;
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
    gen_non_leap_direct_with_masks(
        pos,
        white_king_pos,
        pos.black_bb(),
        pos.color_bb_and_stone(Color::BLACK),
        pawn_power(Color::WHITE, white_king_pos),
        silver_power(Color::WHITE, white_king_pos),
        gold_power(Color::WHITE, white_king_pos),
        black_king_pos,
        black_pinned_bb,
        sink,
    )?;
    Ok(())
}

#[inline(always)]
pub fn gen_lance_or_knight_direct<S: MoveSink>(
    _pos: &PositionAux,
    black_king_pos: Option<Square>,
    black_pinned_bb: BitBoard,
    occ: BitBoard,
    source_kind: Kind,
    attackers: BitBoard,
    no_promotion_dest_cands: BitBoard,
    promo_gold: BitBoard,
    sink: &mut S,
) -> AdvanceResult<()> {
    if attackers.is_empty() {
        return Ok(());
    }
    let promo_gold_restricted = promo_gold & BitBoard::BLACK_PROMOTABLE;
    for attacker_pos in attackers {
        let raw_reach = if source_kind == Kind::Lance {
            lance_reachable(occ, Color::BLACK, attacker_pos)
        } else {
            knight_power(Color::BLACK, attacker_pos)
        };
        let attacker_reachable =
            restrict_by_pin(black_king_pos, black_pinned_bb, attacker_pos, raw_reach);
        sink.emit_moves_from(
            attacker_pos,
            source_kind,
            attacker_reachable & no_promotion_dest_cands,
            false,
        )?;
        let dest_cands = if BitBoard::BLACK_PROMOTABLE.contains(attacker_pos) {
            promo_gold
        } else {
            promo_gold_restricted
        };
        sink.emit_moves_from(
            attacker_pos,
            source_kind,
            attacker_reachable & dest_cands,
            true,
        )?;
    }
    Ok(())
}

#[inline(always)]
pub fn gen_leap_direct_with_masks<S: MoveSink>(
    pos: &PositionAux,
    white_king_pos: Square,
    occ: BitBoard,
    black_bb: BitBoard,
    excl: BitBoard,
    wk_knight: BitBoard,
    wk_gold: BitBoard,
    wk_king_valid: BitBoard,
    wk_bishop: BitBoard,
    wk_rook: BitBoard,
    bishopish_black: BitBoard,
    rookish_black: BitBoard,
    black_king_pos: Option<Square>,
    black_pinned_bb: BitBoard,
    sink: &mut S,
) -> AdvanceResult<()> {
    let lance_bb = pos.kind_bb(Kind::Lance) & black_bb;
    let knight_bb = pos.kind_bb(Kind::Knight) & black_bb;
    if !lance_bb.is_empty() || !knight_bb.is_empty() {
        let promo_gold = wk_gold.and_not(excl);
        if !lance_bb.is_empty() {
            let lance_dests = lance_reachable(occ, Color::WHITE, white_king_pos).and_not(excl);
            gen_lance_or_knight_direct(
                pos,
                black_king_pos,
                black_pinned_bb,
                occ,
                Kind::Lance,
                lance_bb,
                lance_dests,
                promo_gold,
                sink,
            )?;
        }
        if !knight_bb.is_empty() {
            let knight_dests = wk_knight.and_not(excl);
            gen_lance_or_knight_direct(
                pos,
                black_king_pos,
                black_pinned_bb,
                occ,
                Kind::Knight,
                knight_bb,
                knight_dests,
                promo_gold,
                sink,
            )?;
        }
    }

    let promote_layer = pos.kind_bb_promote_layer();
    if !bishopish_black.is_empty() {
        let bishop_bb = bishopish_black.and_not(promote_layer);
        let pro_bishop_bb = bishopish_black & promote_layer;
        let king_reach_bishop = wk_bishop.and_not(excl);
        let king_reach_pro_bishop = king_reach_bishop | wk_king_valid;
        let king_reach_pro_bishop_restricted = king_reach_pro_bishop & BitBoard::BLACK_PROMOTABLE;

        for attacker_pos in bishop_bb {
            let raw_reach = bishop_reachable(occ, attacker_pos);
            let attacker_reachable =
                restrict_by_pin(black_king_pos, black_pinned_bb, attacker_pos, raw_reach);
            sink.emit_moves_from(
                attacker_pos,
                Kind::Bishop,
                attacker_reachable & king_reach_bishop,
                false,
            )?;
            let promo_cands = if BitBoard::BLACK_PROMOTABLE.contains(attacker_pos) {
                king_reach_pro_bishop
            } else {
                king_reach_pro_bishop_restricted
            };
            sink.emit_moves_from(
                attacker_pos,
                Kind::Bishop,
                attacker_reachable & promo_cands,
                true,
            )?;
        }
        for attacker_pos in pro_bishop_bb {
            let raw_reach = pro_bishop_reachable(occ, attacker_pos);
            let attacker_reachable =
                restrict_by_pin(black_king_pos, black_pinned_bb, attacker_pos, raw_reach);
            sink.emit_moves_from(
                attacker_pos,
                Kind::ProBishop,
                attacker_reachable & king_reach_pro_bishop,
                false,
            )?;
        }
    }

    if !rookish_black.is_empty() {
        let rook_bb = rookish_black.and_not(promote_layer);
        let pro_rook_bb = rookish_black & promote_layer;
        let king_reach_rook = wk_rook.and_not(excl);
        let king_reach_pro_rook = king_reach_rook | wk_king_valid;
        let king_reach_pro_rook_restricted = king_reach_pro_rook & BitBoard::BLACK_PROMOTABLE;

        for attacker_pos in rook_bb {
            let raw_reach = rook_reachable(occ, attacker_pos);
            let attacker_reachable =
                restrict_by_pin(black_king_pos, black_pinned_bb, attacker_pos, raw_reach);
            sink.emit_moves_from(
                attacker_pos,
                Kind::Rook,
                attacker_reachable & king_reach_rook,
                false,
            )?;
            let promo_cands = if BitBoard::BLACK_PROMOTABLE.contains(attacker_pos) {
                king_reach_pro_rook
            } else {
                king_reach_pro_rook_restricted
            };
            sink.emit_moves_from(
                attacker_pos,
                Kind::Rook,
                attacker_reachable & promo_cands,
                true,
            )?;
        }
        for attacker_pos in pro_rook_bb {
            let raw_reach = pro_rook_reachable(occ, attacker_pos);
            let attacker_reachable =
                restrict_by_pin(black_king_pos, black_pinned_bb, attacker_pos, raw_reach);
            sink.emit_moves_from(
                attacker_pos,
                Kind::ProRook,
                attacker_reachable & king_reach_pro_rook,
                false,
            )?;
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
    let occ = pos.occupied_bb();
    let black_bb = pos.black_bb();
    let excl = pos.color_bb_and_stone(Color::BLACK);
    let bishopish_black = pos.bishopish() & black_bb;
    let rookish_black = pos.rookish() & black_bb;
    let wk_bishop = if !bishopish_black.is_empty() {
        bishop_reachable(occ, white_king_pos)
    } else {
        BitBoard::EMPTY
    };
    let wk_rook = if !rookish_black.is_empty() {
        rook_reachable(occ, white_king_pos)
    } else {
        BitBoard::EMPTY
    };
    gen_leap_direct_with_masks(
        pos,
        white_king_pos,
        occ,
        black_bb,
        excl,
        knight_power(Color::WHITE, white_king_pos),
        gold_power(Color::WHITE, white_king_pos),
        king_power(white_king_pos).and_not(excl),
        wk_bishop,
        wk_rook,
        bishopish_black,
        rookish_black,
        black_king_pos,
        black_pinned_bb,
        sink,
    )?;
    Ok(())
}

#[inline(always)]
pub fn wk_direct_reach(
    pos: &PositionAux,
    white_king_pos: Square,
    wk_pawn: BitBoard,
    wk_knight: BitBoard,
    wk_silver: BitBoard,
    wk_gold: BitBoard,
    wk_king: BitBoard,
    wk_bishop: BitBoard,
    wk_rook: BitBoard,
    kind: Kind,
) -> BitBoard {
    match kind {
        Kind::Pawn => wk_pawn,
        Kind::Knight => wk_knight,
        Kind::Silver => wk_silver,
        Kind::King => wk_king,
        Kind::Bishop => wk_bishop,
        Kind::ProBishop => wk_bishop | wk_king,
        Kind::Rook => wk_rook,
        Kind::ProRook => wk_rook | wk_king,
        Kind::Lance => reachable_sub(pos, Color::WHITE, white_king_pos, Kind::Lance),
        _ => wk_gold,
    }
}

#[inline(always)]
pub fn compute_discovered_blockers_with_masks(
    pos: &PositionAux,
    white_king_pos: Square,
    occ: BitBoard,
    black_bb: BitBoard,
    bishopish_black: BitBoard,
    rookish_black: BitBoard,
) -> BitBoard {
    if black_bb.is_empty() {
        BitBoard::EMPTY
    } else {
        let ortho_att = black_bb & rook_power(white_king_pos);
        let diag_att = bishopish_black & bishop_power(white_king_pos);
        if (ortho_att | diag_att).is_empty() {
            BitBoard::EMPTY
        } else {
            let lance_attackers = if !ortho_att.is_empty() {
                pos.kind_bb(Kind::Lance) & ortho_att & lance_power(Color::WHITE, white_king_pos)
            } else {
                BitBoard::EMPTY
            };
            let rook_attackers = rookish_black & ortho_att;
            if (lance_attackers | diag_att | rook_attackers).is_empty() {
                BitBoard::EMPTY
            } else {
                let acc = lance_attackers.fold_squares(BitBoard::EMPTY, |acc, attacker_pos| {
                    check_pin_between(
                        acc,
                        black_bb,
                        occ,
                        rook_between(white_king_pos, attacker_pos),
                    )
                });
                let acc = diag_att.fold_squares(acc, |acc, attacker_pos| {
                    check_pin_between(
                        acc,
                        black_bb,
                        occ,
                        bishop_between(white_king_pos, attacker_pos),
                    )
                });
                rook_attackers.fold_squares(acc, |acc, attacker_pos| {
                    check_pin_between(
                        acc,
                        black_bb,
                        occ,
                        rook_between(white_king_pos, attacker_pos),
                    )
                })
            }
        }
    }
}

#[inline(always)]
pub fn gen_discovered_with_masks<S: MoveSink>(
    pos: &PositionAux,
    white_king_pos: Square,
    occ: BitBoard,
    excl: BitBoard,
    blockers_bb: BitBoard,
    wk_pawn: BitBoard,
    wk_knight: BitBoard,
    wk_silver: BitBoard,
    wk_gold: BitBoard,
    wk_king: BitBoard,
    wk_bishop: BitBoard,
    wk_rook: BitBoard,
    black_king_pos: Option<Square>,
    black_pinned_bb: BitBoard,
    sink: &mut S,
) -> AdvanceResult<()> {
    if blockers_bb.is_empty() {
        return Ok(());
    }

    for blocker_pos in blockers_bb {
        let blocker_kind = pos.must_get_kind(blocker_pos);
        let raw_cands = reachable_core(occ, Color::BLACK, blocker_pos, blocker_kind)
            .and_not(excl)
            .and_not(BitBoard::ray_from(white_king_pos, blocker_pos));
        let blocker_dest_cands =
            restrict_by_pin(black_king_pos, black_pinned_bb, blocker_pos, raw_cands);

        let direct_unpromoted = wk_direct_reach(
            pos,
            white_king_pos,
            wk_pawn,
            wk_knight,
            wk_silver,
            wk_gold,
            wk_king,
            wk_bishop,
            wk_rook,
            blocker_kind,
        );
        let unpromoted_legal = match blocker_kind {
            Kind::Pawn | Kind::Lance => BitBoard::FULL.and_not(BitBoard::ROW1),
            Kind::Knight => BitBoard::FULL.and_not(BitBoard::ROW1 | BitBoard::ROW2),
            _ => BitBoard::FULL,
        };
        let pure_unpromoted = blocker_dest_cands.and_not(direct_unpromoted) & unpromoted_legal;

        if blocker_kind == Kind::King {
            for blocker_dest in pure_unpromoted {
                if !is_black_king_attacked_after_move(pos, blocker_pos, blocker_dest) {
                    sink.emit_move(blocker_pos, blocker_kind, blocker_dest, false)?;
                }
            }
        } else {
            sink.emit_moves_from(blocker_pos, blocker_kind, pure_unpromoted, false)?;
        }

        match blocker_kind.promote() {
            Some(promoted_kind) => {
                let direct_promoted = wk_direct_reach(
                    pos,
                    white_king_pos,
                    wk_pawn,
                    wk_knight,
                    wk_silver,
                    wk_gold,
                    wk_king,
                    wk_bishop,
                    wk_rook,
                    promoted_kind,
                );
                let promoted_legal = if BitBoard::BLACK_PROMOTABLE.contains(blocker_pos) {
                    BitBoard::FULL
                } else {
                    BitBoard::BLACK_PROMOTABLE
                };
                let pure_promoted = blocker_dest_cands.and_not(direct_promoted) & promoted_legal;
                sink.emit_moves_from(blocker_pos, blocker_kind, pure_promoted, true)?;
            }
            None => {}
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
    let occ = pos.occupied_bb();
    let black_bb = pos.black_bb();
    let wk_bishop = if !(pos.bishopish() & black_bb).is_empty() {
        bishop_reachable(occ, white_king_pos)
    } else {
        BitBoard::EMPTY
    };
    let wk_rook = if !(pos.rookish() & black_bb).is_empty() {
        rook_reachable(occ, white_king_pos)
    } else {
        BitBoard::EMPTY
    };
    gen_discovered_with_masks(
        pos,
        white_king_pos,
        occ,
        pos.color_bb_and_stone(Color::BLACK),
        blockers_bb,
        pawn_power(Color::WHITE, white_king_pos),
        knight_power(Color::WHITE, white_king_pos),
        silver_power(Color::WHITE, white_king_pos),
        gold_power(Color::WHITE, white_king_pos),
        king_power(white_king_pos),
        wk_bishop,
        wk_rook,
        black_king_pos,
        black_pinned_bb,
        sink,
    )?;
    Ok(())
}

#[inline(always)]
pub fn gen_black_checks<S: MoveSink>(pos: &PositionAux, sink: &mut S) -> AdvanceResult<()> {
    let white_king_pos = pos.white_king_pos();
    let occ = pos.occupied_bb();
    let black_bb = pos.black_bb();
    let excl = pos.color_bb_and_stone(Color::BLACK);

    let wk_pawn = pawn_power(Color::WHITE, white_king_pos);
    let wk_knight = knight_power(Color::WHITE, white_king_pos);
    let wk_silver = silver_power(Color::WHITE, white_king_pos);
    let wk_gold = gold_power(Color::WHITE, white_king_pos);
    let wk_king = king_power(white_king_pos);
    let wk_king_valid = wk_king.and_not(excl);

    let bishopish_black = pos.bishopish() & black_bb;
    let rookish_black = pos.rookish() & black_bb;
    let wk_bishop = if !bishopish_black.is_empty() || pos.has_hand(Color::BLACK, Kind::Bishop) {
        bishop_reachable(occ, white_king_pos)
    } else {
        BitBoard::EMPTY
    };
    let wk_rook = if !rookish_black.is_empty() || pos.has_hand(Color::BLACK, Kind::Rook) {
        rook_reachable(occ, white_king_pos)
    } else {
        BitBoard::EMPTY
    };

    gen_drops_with_masks(
        pos,
        white_king_pos,
        occ,
        wk_pawn,
        wk_knight,
        wk_silver,
        wk_gold,
        wk_bishop,
        wk_rook,
        sink,
    )?;

    let black_king_pos = pos.black_king_pos();
    let black_pinned_bb = compute_pinned_bb(pos, Color::BLACK, Color::BLACK);

    gen_non_leap_direct_with_masks(
        pos,
        white_king_pos,
        black_bb,
        excl,
        wk_pawn,
        wk_silver,
        wk_gold,
        black_king_pos,
        black_pinned_bb,
        sink,
    )?;

    gen_leap_direct_with_masks(
        pos,
        white_king_pos,
        occ,
        black_bb,
        excl,
        wk_knight,
        wk_gold,
        wk_king_valid,
        wk_bishop,
        wk_rook,
        bishopish_black,
        rookish_black,
        black_king_pos,
        black_pinned_bb,
        sink,
    )?;

    let blockers_bb = compute_discovered_blockers_with_masks(
        pos,
        white_king_pos,
        occ,
        black_bb,
        bishopish_black,
        rookish_black,
    );
    gen_discovered_with_masks(
        pos,
        white_king_pos,
        occ,
        excl,
        blockers_bb,
        wk_pawn,
        wk_knight,
        wk_silver,
        wk_gold,
        wk_king,
        wk_bishop,
        wk_rook,
        black_king_pos,
        black_pinned_bb,
        sink,
    )?;

    Ok(())
}
