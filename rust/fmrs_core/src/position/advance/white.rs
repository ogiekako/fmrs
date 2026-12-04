use crate::piece::Color;

use crate::position::advance::attack_prevent::{attack_preventing_movements, Attacker};
use crate::position::advance::options::AdvanceResult;
use crate::position::position::PositionAux;
use crate::position::Movement;

use super::AdvanceOptions;

#[inline]
pub(super) fn advance(
    position: &PositionAux,
    options: &AdvanceOptions,
    result: &mut Vec<Movement>,
) -> AdvanceResult</* legal mate */ bool> {
    debug_assert_eq!(position.turn(), Color::WHITE);
    attack_preventing_movements::<false>(position, options, None, result)
}

#[inline]
pub(super) fn advance_with_hint(
    position: &PositionAux,
    options: &AdvanceOptions,
    attacker_hint: Option<Attacker>,
    result: &mut Vec<Movement>,
) -> AdvanceResult</* legal mate */ bool> {
    debug_assert_eq!(position.turn(), Color::WHITE);
    attack_preventing_movements::<false>(position, options, attacker_hint, result)
}
