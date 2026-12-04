use super::Square;
use crate::piece::{Color, Kind};

include!(concat!(env!("OUT_DIR"), "/zobrist_data.rs"));

#[inline(always)]
pub(crate) fn zobrist(color: Color, pos: Square, kind: Kind) -> u64 {
    unsafe { *M.get_unchecked((pos.index() << 5) | (color.index() << 4) | kind.index()) }
}

#[inline(always)]
pub(crate) fn zobrist_raw(idx: usize) -> u64 {
    unsafe { *M.get_unchecked(idx) }
}

#[inline(always)]
pub(crate) fn zobrist_stone(pos: Square) -> u64 {
    unsafe { *M.get_unchecked((pos.index() << 5) | 15) }
}
