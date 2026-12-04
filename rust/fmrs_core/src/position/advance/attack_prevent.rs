use crate::{
    piece::{Color, Kind},
    position::{
        advance::{
            black_kernel::MoveSink,
            common,
            evasion_kernel::{find_attacker, gen_evasions},
            options::{AdvanceError, AdvanceResult},
            AdvanceOptions,
        },
        position::PositionAux,
        Movement, Square,
    },
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Attacker {
    pub pos: Square,
    pub kind: Kind,
    pub double_check: Option<(Square, Kind)>,
}

impl Attacker {
    #[inline(always)]
    pub const fn single(pos: Square, kind: Kind) -> Self {
        Self {
            pos,
            kind,
            double_check: None,
        }
    }

    #[inline(always)]
    pub const fn with_second(self, pos2: Square, kind2: Kind) -> Self {
        Self {
            pos: self.pos,
            kind: self.kind,
            double_check: Some((pos2, kind2)),
        }
    }

    #[inline(always)]
    pub const fn first_pos(self) -> Square {
        self.pos
    }

    #[inline(always)]
    pub const fn first_kind(self) -> Kind {
        self.kind
    }

    #[inline(always)]
    pub const fn has_double_check(self) -> bool {
        self.double_check.is_some()
    }
}

#[inline(always)]
pub fn attacker(position: &PositionAux, king_color: Color, early_return: bool) -> Option<Attacker> {
    find_attacker(position, king_color, early_return)
}

pub(super) fn attack_preventing_movements<'a, const SHOULD_RETURN_CHECK: bool>(
    position: &'a PositionAux,
    options: &'a AdvanceOptions,
    attacker_hint: Option<Attacker>,
    result: &'a mut Vec<Movement>,
) -> AdvanceResult</* is legal mate */ bool> {
    let turn = position.turn();
    let att = match attacker_hint {
        Some(a) => a,
        None => find_attacker(position, turn, false).ok_or(AdvanceError::NoAttacker)?,
    };

    if options.max_allowed_branches.is_none() {
        if result.capacity().saturating_sub(result.len()) < 64 {
            result.reserve(64);
        }
        let start_len = result.len();
        let mut sink = UnboundedEvasionMoveSink { position, result };
        gen_evasions(position, att, SHOULD_RETURN_CHECK, &mut sink)?;
        let is_mate = result.len() == start_len;
        Ok(is_mate && !position.pawn_drop())
    } else {
        let mut sink = BoundedEvasionMoveSink {
            position,
            options,
            result,
            is_mate: true,
            num_branches_without_pawn_drop: 0,
        };
        gen_evasions(position, att, SHOULD_RETURN_CHECK, &mut sink)?;
        Ok(sink.is_mate && !position.pawn_drop())
    }
}

struct UnboundedEvasionMoveSink<'a> {
    position: &'a PositionAux,
    result: &'a mut Vec<Movement>,
}

impl MoveSink for UnboundedEvasionMoveSink<'_> {
    #[inline(always)]
    fn emit_drop(&mut self, pos: Square, kind: Kind) -> AdvanceResult<()> {
        let movement = Movement::Drop(pos, kind);
        debug_assert!(
            {
                let mut np = self.position.clone();
                np.do_move(&movement);
                !common::checked(&np, self.position.turn())
            },
            "{:?} king checked after drop: {:?}",
            self.position.turn(),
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
                !common::checked(&np, self.position.turn())
            },
            "{:?} king checked after move: {:?}",
            self.position.turn(),
            movement
        );
        self.result.push(movement);
        Ok(())
    }
}

struct BoundedEvasionMoveSink<'a> {
    position: &'a PositionAux,
    options: &'a AdvanceOptions,
    result: &'a mut Vec<Movement>,
    is_mate: bool,
    num_branches_without_pawn_drop: usize,
}

impl MoveSink for BoundedEvasionMoveSink<'_> {
    #[inline(always)]
    fn emit_drop(&mut self, pos: Square, kind: Kind) -> AdvanceResult<()> {
        let movement = Movement::Drop(pos, kind);
        self.is_mate = false;
        if kind != Kind::Pawn {
            self.num_branches_without_pawn_drop += 1;
            self.options
                .check_allowed_branches(self.num_branches_without_pawn_drop)?;
        }
        debug_assert!(
            {
                let mut np = self.position.clone();
                np.do_move(&movement);
                !common::checked(&np, self.position.turn())
            },
            "{:?} king checked after drop: {:?}",
            self.position.turn(),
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
        self.is_mate = false;
        self.num_branches_without_pawn_drop += 1;
        self.options
            .check_allowed_branches(self.num_branches_without_pawn_drop)?;
        debug_assert!(
            {
                let mut np = self.position.clone();
                np.do_move(&movement);
                !common::checked(&np, self.position.turn())
            },
            "{:?} king checked after move: {:?}",
            self.position.turn(),
            movement
        );
        self.result.push(movement);
        Ok(())
    }
}
