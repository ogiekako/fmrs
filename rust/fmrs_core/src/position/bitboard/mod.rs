mod bitboard;
pub mod kind_bitboard;
pub mod rule;
mod square;

pub use bitboard::{ordered_between, BitBoard, OrderedSquares};
pub use kind_bitboard::KindBitBoard;
pub use rule::*;
pub use square::Square;

#[macro_use]
pub mod testing;
