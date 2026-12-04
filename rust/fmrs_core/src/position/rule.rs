use crate::piece::{Color, Kind, Kinds, NUM_KIND};

use super::{BitBoard, Square};

const PROMOTABLE_MASKS: [BitBoard; 2] = [
    BitBoard::from_u128(
        0b000000111000000111000000111000000111000000111000000111000000111000000111000000111,
    ),
    BitBoard::from_u128(
        0b111000000111000000111000000111000000111000000111000000111000000111000000111000000,
    ),
];

static PROMOTABLE_BY_SQ: [[bool; 81]; 2] = {
    let mut res = [[false; 81]; 2];
    let mut sq = 0;
    while sq < 81 {
        let r = sq % 9;
        res[0][sq] = r <= 2;
        res[1][sq] = r >= 6;
        sq += 1;
    }
    res
};

static IS_MOVABLE_BY_SQ: [[[bool; 81]; NUM_KIND]; 2] = {
    let mut res = [[[true; 81]; NUM_KIND]; 2];
    let mut sq = 0;
    while sq < 81 {
        let r = sq % 9;
        if r == 0 {
            res[0][Kind::Pawn.index()][sq] = false;
            res[0][Kind::Lance.index()][sq] = false;
        }
        if r <= 1 {
            res[0][Kind::Knight.index()][sq] = false;
        }
        if r == 8 {
            res[1][Kind::Pawn.index()][sq] = false;
            res[1][Kind::Lance.index()][sq] = false;
        }
        if r >= 7 {
            res[1][Kind::Knight.index()][sq] = false;
        }
        sq += 1;
    }
    res
};

static LEGAL_DROP_KIND_MASK: [[u8; 81]; 2] = {
    let mut res = [[0b0111_1111u8; 81]; 2];
    let mut sq = 0;
    while sq < 81 {
        let r = sq % 9;
        // Black: row 0 forbids Pawn(0), Lance(1), Knight(2); row 1 forbids Knight(2).
        if r == 0 {
            res[0][sq] = 0b0111_1000;
        } else if r == 1 {
            res[0][sq] = 0b0111_1011;
        }
        // White: row 8 forbids Pawn(0), Lance(1), Knight(2); row 7 forbids Knight(2).
        if r == 8 {
            res[1][sq] = 0b0111_1000;
        } else if r == 7 {
            res[1][sq] = 0b0111_1011;
        }
        sq += 1;
    }
    res
};

/// Filters a 7-bit `hand` mask to the subset of hand kinds legally droppable at `dst`
/// in a single branchless mask operation (`allow_pawn` encodes nifu absence on `dst`'s column).
#[inline(always)]
pub fn filter_drop_kinds(hand: Kinds, color: Color, dst: Square, allow_pawn: bool) -> Kinds {
    let row_mask = unsafe {
        *LEGAL_DROP_KIND_MASK
            .get_unchecked(color.index())
            .get_unchecked(dst.index())
    } as usize;
    let nifu_mask = 0b0111_1110usize | (allow_pawn as usize);
    Kinds::new(hand.mask() & row_mask & nifu_mask)
}

#[inline(always)]
pub fn promotable_mask(c: Color) -> BitBoard {
    PROMOTABLE_MASKS[c.index()]
}

#[inline(always)]
pub fn promotable(pos: Square, c: Color) -> bool {
    unsafe {
        *PROMOTABLE_BY_SQ
            .get_unchecked(c.index())
            .get_unchecked(pos.index())
    }
}

#[allow(dead_code)]
pub(super) fn is_legal_move(
    color: Color,
    source: Square,
    dest: Square,
    kind: Kind,
    promote: bool,
) -> bool {
    if promote {
        debug_assert!(kind.promote().is_some());
        return promotable(source, color) || promotable(dest, color);
    }
    is_movable(color, dest, kind)
}

#[inline(always)]
pub fn movable_dest_mask(color: Color, kind: Kind) -> BitBoard {
    const LEGAL_PAWN: [BitBoard; 2] = [
        BitBoard::FULL.and_not(ILLEGAL_PAWN_MASKS[0]),
        BitBoard::FULL.and_not(ILLEGAL_PAWN_MASKS[1]),
    ];
    const LEGAL_KNIGHT: [BitBoard; 2] = [
        BitBoard::FULL.and_not(ILLEGAL_KNIGHT_MASKS[0]),
        BitBoard::FULL.and_not(ILLEGAL_KNIGHT_MASKS[1]),
    ];
    match kind {
        Kind::Pawn | Kind::Lance => LEGAL_PAWN[color.index()],
        Kind::Knight => LEGAL_KNIGHT[color.index()],
        _ => BitBoard::FULL,
    }
}

#[inline(always)]
pub fn is_movable(color: Color, dest: Square, kind: Kind) -> bool {
    unsafe {
        *IS_MOVABLE_BY_SQ
            .get_unchecked(color.index())
            .get_unchecked(kind.index())
            .get_unchecked(dest.index())
    }
}

const ILLEGAL_KNIGHT_MASKS: [BitBoard; 2] = [
    BitBoard::from_u128(
        0b000000011000000011000000011000000011000000011000000011000000011000000011000000011,
    ),
    BitBoard::from_u128(
        0b110000000110000000110000000110000000110000000110000000110000000110000000110000000,
    ),
];

const ILLEGAL_PAWN_MASKS: [BitBoard; 2] = [
    BitBoard::from_u128(
        0b000000001000000001000000001000000001000000001000000001000000001000000001000000001,
    ),
    BitBoard::from_u128(
        0b100000000100000000100000000100000000100000000100000000100000000100000000100000000,
    ),
];

#[allow(dead_code)]
pub fn is_legal_drop(color: Color, pos: Square, kind: Kind, pawn_mask: usize) -> bool {
    if kind == Kind::Pawn && (pawn_mask & 1 << pos.col()) != 0 {
        return false;
    }
    is_movable(color, pos, kind)
}
