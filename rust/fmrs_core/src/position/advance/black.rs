use crate::piece::{Color, Kind};
use crate::position::advance::options::AdvanceResult;
use crate::position::bitboard::kind_bitboard::{capture_hint_code_from_cache, KindCache};
use crate::position::position::PositionAux;
use crate::position::{BitBoard, Movement, Square};

use super::attack_prevent::{attack_preventing_movements, attacker, MAX_EMISSIONS_UPPER_BOUND};
#[cfg(not(debug_assertions))]
use super::attack_prevent::{emit_drops_raw, emit_moves_from_raw};
use super::black_kernel::{gen_black_checks, MoveSink};
#[cfg(debug_assertions)]
use super::common;
use super::AdvanceOptions;

#[inline]
pub(super) fn advance(
    position: &PositionAux,
    options: &AdvanceOptions,
    res: &mut Vec<Movement>,
) -> AdvanceResult<()> {
    debug_assert_eq!(position.turn(), Color::BLACK);

    let attacker_opt = if options.assume_not_in_check {
        None
    } else {
        position
            .black_king_pos()
            .is_some()
            .then(|| attacker(position, Color::BLACK, false))
            .flatten()
    };

    if let Some(att) = attacker_opt {
        attack_preventing_movements::<true>(position, options, Some(att), res)?;
        return Ok(());
    }

    if options.max_allowed_branches.is_none() {
        let len = res.len();
        if res.capacity().wrapping_sub(len) < MAX_EMISSIONS_UPPER_BOUND {
            res.reserve(MAX_EMISSIONS_UPPER_BOUND);
        }
        let base = res.as_mut_ptr();
        let mut sink = UnboundedVecMoveSink {
            #[cfg(debug_assertions)]
            position,
            kind_at: position.kind_at(),
            ptr: unsafe { base.add(len) },
        };
        let r = gen_black_checks(position, &mut sink);
        unsafe {
            let final_len = sink.ptr.offset_from(base) as usize;
            debug_assert!(final_len <= res.capacity());
            res.set_len(final_len);
        }
        r
    } else {
        let mut sink = BoundedVecMoveSink {
            position,
            options,
            result: res,
            num_branches_without_pawn_drop: 0,
        };
        gen_black_checks(position, &mut sink)
    }
}

struct UnboundedVecMoveSink<'a> {
    #[cfg(debug_assertions)]
    position: &'a PositionAux,
    kind_at: &'a KindCache,
    ptr: *mut Movement,
}

impl MoveSink for UnboundedVecMoveSink<'_> {
    #[inline(always)]
    fn emit_drop(&mut self, pos: Square, kind: Kind) -> AdvanceResult<()> {
        let movement = Movement::drop(pos, kind);
        #[cfg(debug_assertions)]
        debug_assert!(
            {
                let mut np = self.position.clone();
                np.do_move(&movement);
                !common::checked(&np, Color::BLACK)
            },
            "Black king checked after drop: {:?}",
            movement
        );
        unsafe {
            *self.ptr = movement;
            self.ptr = self.ptr.add(1);
        }
        Ok(())
    }

    #[inline(always)]
    fn emit_move(
        &mut self,
        source: Square,
        source_kind: Kind,
        dest: Square,
        promote: bool,
    ) -> AdvanceResult<()> {
        let cap_code = capture_hint_code_from_cache(self.kind_at, dest);
        let movement = Movement::move_with_raw_cap(source, source_kind, dest, promote, cap_code);
        #[cfg(debug_assertions)]
        debug_assert!(
            {
                let mut np = self.position.clone();
                np.do_move(&movement);
                !common::checked(&np, Color::BLACK)
            },
            "Black king checked after move: {:?}",
            movement
        );
        unsafe {
            *self.ptr = movement;
            self.ptr = self.ptr.add(1);
        }
        Ok(())
    }

    #[inline(always)]
    fn emit_drops(&mut self, dests: BitBoard, kind: Kind) -> AdvanceResult<()> {
        #[cfg(debug_assertions)]
        for dst in dests {
            self.emit_drop(dst, kind)?;
        }
        #[cfg(not(debug_assertions))]
        unsafe {
            self.ptr = emit_drops_raw(self.ptr, dests, kind);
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
        #[cfg(debug_assertions)]
        for dst in dests {
            self.emit_move(source, source_kind, dst, promote)?;
        }
        #[cfg(not(debug_assertions))]
        unsafe {
            self.ptr =
                emit_moves_from_raw(self.ptr, self.kind_at, source, source_kind, dests, promote);
        }
        Ok(())
    }
}

struct BoundedVecMoveSink<'a> {
    position: &'a PositionAux,
    options: &'a AdvanceOptions,
    result: &'a mut Vec<Movement>,
    num_branches_without_pawn_drop: usize,
}

impl MoveSink for BoundedVecMoveSink<'_> {
    #[inline(always)]
    fn emit_drop(&mut self, pos: Square, kind: Kind) -> AdvanceResult<()> {
        let movement = Movement::drop(pos, kind);
        #[cfg(debug_assertions)]
        debug_assert!(
            {
                let mut np = self.position.clone();
                np.do_move(&movement);
                !common::checked(&np, Color::BLACK)
            },
            "Black king checked after drop: {:?}",
            movement
        );
        if kind != Kind::Pawn {
            self.num_branches_without_pawn_drop += 1;
            self.options
                .check_allowed_branches(self.num_branches_without_pawn_drop)?;
        }
        self.result.push(movement);
        Ok(())
    }

    #[inline(always)]
    fn emit_move(
        &mut self,
        source: Square,
        source_kind: Kind,
        dest: Square,
        promote: bool,
    ) -> AdvanceResult<()> {
        let cap_code = self.position.capture_hint_code(dest);
        let movement = Movement::move_with_raw_cap(source, source_kind, dest, promote, cap_code);
        #[cfg(debug_assertions)]
        debug_assert!(
            {
                let mut np = self.position.clone();
                np.do_move(&movement);
                !common::checked(&np, Color::BLACK)
            },
            "Black king checked after move: {:?}",
            movement
        );
        self.num_branches_without_pawn_drop += 1;
        self.options
            .check_allowed_branches(self.num_branches_without_pawn_drop)?;
        self.result.push(movement);
        Ok(())
    }
}
