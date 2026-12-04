use crate::piece::{Color, Kind};
use crate::position::advance::options::AdvanceResult;
use crate::position::position::PositionAux;
use crate::position::{Movement, Square};

use super::attack_prevent::{attack_preventing_movements, attacker};
use super::black_kernel::{gen_black_checks, MoveSink};
use super::{common, AdvanceOptions};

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
        if res.capacity().saturating_sub(res.len()) < 64 {
            res.reserve(64);
        }
        let mut sink = UnboundedVecMoveSink {
            position,
            result: res,
        };
        gen_black_checks(position, &mut sink)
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
    position: &'a PositionAux,
    result: &'a mut Vec<Movement>,
}

impl MoveSink for UnboundedVecMoveSink<'_> {
    #[inline(always)]
    fn emit_drop(&mut self, pos: Square, kind: Kind) -> AdvanceResult<()> {
        let movement = Movement::Drop(pos, kind);
        debug_assert!(
            {
                let mut np = self.position.clone();
                np.do_move(&movement);
                !common::checked(&np, Color::BLACK)
            },
            "Black king checked after drop: {:?}",
            movement
        );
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
        let capture_kind = self.position.get_kind(dest);
        let movement = Movement::move_with_hint(source, source_kind, dest, promote, capture_kind);
        debug_assert!(
            {
                let mut np = self.position.clone();
                np.do_move(&movement);
                !common::checked(&np, Color::BLACK)
            },
            "Black king checked after move: {:?}",
            movement
        );
        self.result.push(movement);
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
        let movement = Movement::Drop(pos, kind);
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
        let capture_kind = self.position.get_kind(dest);
        let movement = Movement::move_with_hint(source, source_kind, dest, promote, capture_kind);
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
