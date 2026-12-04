pub mod advance;
pub mod bitboard;
mod hands;
mod movement;
pub mod position;
mod position_ext;
mod previous;
mod rule;
pub mod zobrist;

pub use advance::checked;
pub use advance::AdvanceOptions;
pub use bitboard::BitBoard;
pub use bitboard::Square;
pub use hands::Hands;
pub use movement::{Movement, MovementView};
pub use position::Position;
pub use position_ext::PositionExt;
pub use position_ext::UndoMove;
pub use previous::{previous, previous_with_digest};

#[cfg(test)]
mod exhaustive_primitive_tests;
