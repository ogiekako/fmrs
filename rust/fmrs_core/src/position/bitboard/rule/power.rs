use crate::piece::{Color, Kind, NUM_KIND};

use super::super::{BitBoard, Square};

#[inline(always)]
pub fn power(color: Color, pos: Square, kind: Kind) -> BitBoard {
    const CK: [u8; NUM_KIND * 2] = [
        ColorKind::BlackPawn.index() as u8,
        ColorKind::BlackLance.index() as u8,
        ColorKind::BlackKnight.index() as u8,
        ColorKind::BlackSilver.index() as u8,
        ColorKind::BlackGold.index() as u8,
        ColorKind::Bishop.index() as u8,
        ColorKind::Rook.index() as u8,
        ColorKind::King.index() as u8,
        ColorKind::BlackGold.index() as u8,
        ColorKind::BlackGold.index() as u8,
        ColorKind::BlackGold.index() as u8,
        ColorKind::BlackGold.index() as u8,
        ColorKind::ProBishop.index() as u8,
        ColorKind::ProRook.index() as u8,
        ColorKind::WhitePawn.index() as u8,
        ColorKind::WhiteLance.index() as u8,
        ColorKind::WhiteKnight.index() as u8,
        ColorKind::WhiteSilver.index() as u8,
        ColorKind::WhiteGold.index() as u8,
        ColorKind::Bishop.index() as u8,
        ColorKind::Rook.index() as u8,
        ColorKind::King.index() as u8,
        ColorKind::WhiteGold.index() as u8,
        ColorKind::WhiteGold.index() as u8,
        ColorKind::WhiteGold.index() as u8,
        ColorKind::WhiteGold.index() as u8,
        ColorKind::ProBishop.index() as u8,
        ColorKind::ProRook.index() as u8,
    ];

    unsafe {
        *POWERS
            .get_unchecked(pos.index())
            .get_unchecked(*CK.get_unchecked(kind.index() + color.index() * NUM_KIND) as usize)
    }
}

#[inline(always)]
pub fn pawn_power(color: Color, pos: Square) -> BitBoard {
    const CK: [usize; 2] = [ColorKind::BlackPawn.index(), ColorKind::WhitePawn.index()];
    unsafe {
        *POWERS
            .get_unchecked(pos.index())
            .get_unchecked(CK[color.index()])
    }
}

#[inline(always)]
pub fn knight_power(color: Color, pos: Square) -> BitBoard {
    const CK: [usize; 2] = [
        ColorKind::BlackKnight.index(),
        ColorKind::WhiteKnight.index(),
    ];
    unsafe {
        *POWERS
            .get_unchecked(pos.index())
            .get_unchecked(CK[color.index()])
    }
}

#[inline(always)]
pub fn silver_power(color: Color, pos: Square) -> BitBoard {
    const CK: [usize; 2] = [
        ColorKind::BlackSilver.index(),
        ColorKind::WhiteSilver.index(),
    ];
    unsafe {
        *POWERS
            .get_unchecked(pos.index())
            .get_unchecked(CK[color.index()])
    }
}

#[inline(always)]
pub fn gold_power(color: Color, pos: Square) -> BitBoard {
    const CK: [usize; 2] = [ColorKind::BlackGold.index(), ColorKind::WhiteGold.index()];
    unsafe {
        *POWERS
            .get_unchecked(pos.index())
            .get_unchecked(CK[color.index()])
    }
}

#[inline(always)]
pub fn king_power(pos: Square) -> BitBoard {
    unsafe {
        *POWERS
            .get_unchecked(pos.index())
            .get_unchecked(ColorKind::King.index())
    }
}

#[inline(always)]
pub fn lion_king_power(pos: Square) -> BitBoard {
    unsafe { *LION_KING_POWER.get_unchecked(pos.index()) }
}

#[inline(always)]
pub fn king_then_king_or_night_power(color: Color, pos: Square) -> BitBoard {
    unsafe {
        *KING_THEN_KING_OR_NIGHT_POWER
            .get_unchecked(color.index())
            .get_unchecked(pos.index())
    }
}

#[inline(always)]
pub fn king_zone_lance_power(color: Color, pos: Square) -> BitBoard {
    unsafe {
        *KING_ZONE_LANCE_POWER
            .get_unchecked(color.index())
            .get_unchecked(pos.index())
    }
}

#[inline(always)]
pub fn king_zone_bishop_power(pos: Square) -> BitBoard {
    unsafe { *KING_ZONE_BISHOP_POWER.get_unchecked(pos.index()) }
}

#[inline(always)]
pub fn king_zone_rook_power(pos: Square) -> BitBoard {
    unsafe { *KING_ZONE_ROOK_POWER.get_unchecked(pos.index()) }
}

#[inline(always)]
pub fn ortho_step_power(pos: Square) -> BitBoard {
    unsafe { *ORTHO_STEP_POWER.get_unchecked(pos.index()) }
}

#[inline(always)]
pub fn diag_step_power(pos: Square) -> BitBoard {
    unsafe { *DIAG_STEP_POWER.get_unchecked(pos.index()) }
}

#[inline(always)]
pub fn lance_power(color: Color, pos: Square) -> BitBoard {
    const CK: [usize; 2] = [ColorKind::BlackLance.index(), ColorKind::WhiteLance.index()];
    unsafe {
        *POWERS
            .get_unchecked(pos.index())
            .get_unchecked(CK[color.index()])
    }
}

#[inline(always)]
pub fn bishop_power(pos: Square) -> BitBoard {
    unsafe {
        *POWERS
            .get_unchecked(pos.index())
            .get_unchecked(ColorKind::Bishop.index())
    }
}

#[inline(always)]
pub fn rook_power(pos: Square) -> BitBoard {
    unsafe {
        *POWERS
            .get_unchecked(pos.index())
            .get_unchecked(ColorKind::Rook.index())
    }
}

#[inline(always)]
pub fn pro_bishop_power(pos: Square) -> BitBoard {
    unsafe {
        *POWERS
            .get_unchecked(pos.index())
            .get_unchecked(ColorKind::ProBishop.index())
    }
}

#[inline(always)]
pub fn pro_rook_power(pos: Square) -> BitBoard {
    unsafe {
        *POWERS
            .get_unchecked(pos.index())
            .get_unchecked(ColorKind::ProRook.index())
    }
}

#[inline(always)]
pub fn queen_power(pos: Square) -> BitBoard {
    unsafe { *QUEEN_POWER.get_unchecked(pos.index()) }
}

#[inline(always)]
pub fn king_and_any_power(color: Color, pos: Square) -> BitBoard {
    unsafe {
        *KING_AND_ANY_POWER
            .get_unchecked(color.index())
            .get_unchecked(pos.index())
    }
}

/// Union of `pawn_power(color, s)` over all `s` in `bb` (pure SWAR shift, 0 memory loads).
#[inline(always)]
pub const fn pawn_step_bb(color: Color, bb: BitBoard) -> BitBoard {
    if color.is_black() {
        BitBoard::from_u128((bb.u128() & !BitBoard::ROW1.u128()) >> 1)
    } else {
        BitBoard::from_u128((bb.u128() & !BitBoard::ROW9.u128()) << 1)
    }
}

/// Unique destination square of a pawn of `color` advancing 1 step from `src`
/// (returns `src` if `src` is on the terminal rank where a pawn has no forward square).
#[inline(always)]
pub const fn pawn_advance_sq(color: Color, src: Square) -> Square {
    if color.is_black() {
        if src.row() > 0 {
            Square::from_index(src.index() - 1)
        } else {
            src
        }
    } else if src.row() < 8 {
        Square::from_index(src.index() + 1)
    } else {
        src
    }
}

/// Union of `knight_power(color, s)` over all `s` in `bb` (pure SWAR shifts, 0 memory loads).
#[inline(always)]
pub const fn knight_step_bb(color: Color, bb: BitBoard) -> BitBoard {
    let fwd2 = if color.is_black() {
        (bb.u128() & !(BitBoard::ROW1.u128() | BitBoard::ROW2.u128())) >> 2
    } else {
        (bb.u128() & !(BitBoard::ROW8.u128() | BitBoard::ROW9.u128())) << 2
    };
    BitBoard::from_u128((fwd2 >> 9) | ((fwd2 << 9) & BitBoard::FULL.u128()))
}

/// Union of `ortho_step_power(s)` over all `s` in `bb` (pure SWAR shifts, 0 memory loads).
#[inline(always)]
pub const fn ortho_step_bb(bb: BitBoard) -> BitBoard {
    let u = bb.u128();
    let up = (u & !BitBoard::ROW1.u128()) >> 1;
    let down = (u & !BitBoard::ROW9.u128()) << 1;
    let right = u >> 9;
    let left = (u << 9) & BitBoard::FULL.u128();
    BitBoard::from_u128(up | down | right | left)
}

/// Union of `diag_step_power(s)` over all `s` in `bb` (pure SWAR shifts, 0 memory loads).
#[inline(always)]
pub const fn diag_step_bb(bb: BitBoard) -> BitBoard {
    let u = bb.u128();
    let v = ((u & !BitBoard::ROW1.u128()) >> 1) | ((u & !BitBoard::ROW9.u128()) << 1);
    BitBoard::from_u128((v >> 9) | ((v << 9) & BitBoard::FULL.u128()))
}

/// Union of `silver_power(color, s)` over all `s` in `bb`.
#[inline(always)]
pub const fn silver_step_bb(color: Color, bb: BitBoard) -> BitBoard {
    BitBoard::from_u128(diag_step_bb(bb).u128() | pawn_step_bb(color, bb).u128())
}

/// Union of `gold_power(color, s)` over all `s` in `bb`.
#[inline(always)]
pub const fn gold_step_bb(color: Color, bb: BitBoard) -> BitBoard {
    let fwd = pawn_step_bb(color, bb).u128();
    let fwd_diag = (fwd >> 9) | ((fwd << 9) & BitBoard::FULL.u128());
    BitBoard::from_u128(ortho_step_bb(bb).u128() | fwd_diag)
}

/// Union of `king_power(s)` over all `s` in `bb`.
#[inline(always)]
pub const fn king_step_bb(bb: BitBoard) -> BitBoard {
    let u = bb.u128();
    let ud = ((u & !BitBoard::ROW1.u128()) >> 1) | ((u & !BitBoard::ROW9.u128()) << 1);
    let v = u | ud;
    BitBoard::from_u128(ud | (v >> 9) | ((v << 9) & BitBoard::FULL.u128()))
}

type KindPower = [[BitBoard; 81]; 2];

static LION_KING_POWER: [BitBoard; 81] = {
    let mut res = [BitBoard::EMPTY; 81];
    let mut i = 0;
    while i < 81 {
        let col = (i / 9) as i32;
        let row = (i % 9) as i32;
        let mut dc = -2;
        while dc <= 2 {
            let mut dr = -2;
            while dr <= 2 {
                if dc != 0 || dr != 0 {
                    let c = col + dc;
                    let r = row + dr;
                    if c >= 0 && c < 9 && r >= 0 && r < 9 {
                        res[i].set(Square::new(c as usize, r as usize));
                    }
                }
                dr += 1;
            }
            dc += 1;
        }
        i += 1;
    }
    res
};

static QUEEN_POWER: [BitBoard; 81] = {
    let mut res = [BitBoard::EMPTY; 81];
    let mut i = 0;
    while i < 81 {
        let pos = Square::from_index(i);
        let p = ColorKind::ProBishop.power_naive(pos).u128()
            | ColorKind::ProRook.power_naive(pos).u128();
        res[i] = BitBoard::from_u128(p);
        i += 1;
    }
    res
};

static KING_AND_ANY_POWER: KindPower = {
    let mut res = [[BitBoard::EMPTY; 81]; 2];
    let mut ci = 0;
    while ci < 2 {
        let knight_ck = if ci == 0 {
            ColorKind::BlackKnight
        } else {
            ColorKind::WhiteKnight
        };
        let mut i = 0;
        while i < 81 {
            let pos = Square::from_index(i);
            let kp = ColorKind::King.power_naive(pos).u128();
            let mut p = 0u128;
            let mut s = 0;
            while s < 81 {
                if (kp >> s) & 1 != 0 {
                    let pos2 = Square::from_index(s);
                    p |= knight_ck.power_naive(pos2).u128()
                        | ColorKind::ProBishop.power_naive(pos2).u128()
                        | ColorKind::ProRook.power_naive(pos2).u128();
                }
                s += 1;
            }
            res[ci][i] = BitBoard::from_u128(p);
            i += 1;
        }
        ci += 1;
    }
    res
};

static KING_THEN_KING_OR_NIGHT_POWER: KindPower = {
    let mut res = [[BitBoard::EMPTY; 81]; 2];
    let mut ci = 0;
    while ci < 2 {
        let knight_ck = if ci == 0 {
            ColorKind::BlackKnight
        } else {
            ColorKind::WhiteKnight
        };
        let mut i = 0;
        while i < 81 {
            let pos = Square::from_index(i);
            let kp = ColorKind::King.power_naive(pos).u128();
            let mut p = 0u128;
            let mut s = 0;
            while s < 81 {
                if (kp >> s) & 1 != 0 {
                    let pos2 = Square::from_index(s);
                    p |= ColorKind::King.power_naive(pos2).u128()
                        | knight_ck.power_naive(pos2).u128();
                }
                s += 1;
            }
            res[ci][i] = BitBoard::from_u128(p);
            i += 1;
        }
        ci += 1;
    }
    res
};

static KING_ZONE_LANCE_POWER: KindPower = {
    let mut res = [[BitBoard::EMPTY; 81]; 2];
    let mut ci = 0;
    while ci < 2 {
        let lance_ck = if ci == 0 {
            ColorKind::BlackLance
        } else {
            ColorKind::WhiteLance
        };
        let mut i = 0;
        while i < 81 {
            let pos = Square::from_index(i);
            let kp = ColorKind::King.power_naive(pos).u128();
            let mut p = 0u128;
            let mut s = 0;
            while s < 81 {
                if (kp >> s) & 1 != 0 {
                    let pos2 = Square::from_index(s);
                    p |= lance_ck.power_naive(pos2).u128();
                }
                s += 1;
            }
            res[ci][i] = BitBoard::from_u128(p);
            i += 1;
        }
        ci += 1;
    }
    res
};

static KING_ZONE_BISHOP_POWER: [BitBoard; 81] = {
    let mut res = [BitBoard::EMPTY; 81];
    let mut i = 0;
    while i < 81 {
        let pos = Square::from_index(i);
        let kp = ColorKind::King.power_naive(pos).u128();
        let mut p = 0u128;
        let mut s = 0;
        while s < 81 {
            if (kp >> s) & 1 != 0 {
                let pos2 = Square::from_index(s);
                p |= ColorKind::Bishop.power_naive(pos2).u128();
            }
            s += 1;
        }
        res[i] = BitBoard::from_u128(p);
        i += 1;
    }
    res
};

static KING_ZONE_ROOK_POWER: [BitBoard; 81] = {
    let mut res = [BitBoard::EMPTY; 81];
    let mut i = 0;
    while i < 81 {
        let pos = Square::from_index(i);
        let kp = ColorKind::King.power_naive(pos).u128();
        let mut p = 0u128;
        let mut s = 0;
        while s < 81 {
            if (kp >> s) & 1 != 0 {
                let pos2 = Square::from_index(s);
                p |= ColorKind::Rook.power_naive(pos2).u128();
            }
            s += 1;
        }
        res[i] = BitBoard::from_u128(p);
        i += 1;
    }
    res
};

static ORTHO_STEP_POWER: [BitBoard; 81] = {
    let mut res = [BitBoard::EMPTY; 81];
    let mut i = 0;
    while i < 81 {
        let pos = Square::from_index(i);
        res[i] = ColorKind::King
            .power_naive(pos)
            .and_not(ColorKind::Bishop.power_naive(pos));
        i += 1;
    }
    res
};

static DIAG_STEP_POWER: [BitBoard; 81] = {
    let mut res = [BitBoard::EMPTY; 81];
    let mut i = 0;
    while i < 81 {
        let pos = Square::from_index(i);
        res[i] = ColorKind::King
            .power_naive(pos)
            .and_not(ColorKind::Rook.power_naive(pos));
        i += 1;
    }
    res
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColorKind {
    BlackPawn,
    BlackLance,
    BlackKnight,
    BlackSilver,
    BlackGold,
    WhitePawn,
    WhiteLance,
    WhiteKnight,
    WhiteSilver,
    WhiteGold,
    Bishop,
    Rook,
    King,
    ProBishop,
    ProRook,
    //
    RuLd,
    RdLu,
    RL,
    UD,
}

const COLOR_KIND_NUM: usize = 19;

const COLOR_KINDS: [ColorKind; COLOR_KIND_NUM] = [
    ColorKind::BlackPawn,
    ColorKind::BlackLance,
    ColorKind::BlackKnight,
    ColorKind::BlackSilver,
    ColorKind::BlackGold,
    ColorKind::WhitePawn,
    ColorKind::WhiteLance,
    ColorKind::WhiteKnight,
    ColorKind::WhiteSilver,
    ColorKind::WhiteGold,
    ColorKind::Bishop,
    ColorKind::Rook,
    ColorKind::King,
    ColorKind::ProBishop,
    ColorKind::ProRook,
    //
    ColorKind::RuLd,
    ColorKind::RdLu,
    ColorKind::RL,
    ColorKind::UD,
];

impl ColorKind {
    const fn slides(&self) -> [Option<(i8, i8)>; 4] {
        match self {
            ColorKind::BlackLance => [Some((0, -1)), None, None, None],
            ColorKind::WhiteLance => [Some((0, 1)), None, None, None],
            ColorKind::Bishop | ColorKind::ProBishop => {
                [Some((-1, -1)), Some((-1, 1)), Some((1, -1)), Some((1, 1))]
            }
            ColorKind::Rook | ColorKind::ProRook => {
                [Some((-1, 0)), Some((0, -1)), Some((0, 1)), Some((1, 0))]
            }
            ColorKind::RuLd => [Some((-1, -1)), Some((1, 1)), None, None],
            ColorKind::RdLu => [Some((-1, 1)), Some((1, -1)), None, None],
            ColorKind::RL => [Some((-1, 0)), Some((1, 0)), None, None],
            ColorKind::UD => [Some((0, -1)), Some((0, 1)), None, None],
            _ => [None; 4],
        }
    }
    const fn steps(&self) -> [Option<(i8, i8)>; 8] {
        match self {
            ColorKind::BlackPawn => [Some((0, -1)), None, None, None, None, None, None, None],
            ColorKind::BlackKnight => [
                Some((-1, -2)),
                Some((1, -2)),
                None,
                None,
                None,
                None,
                None,
                None,
            ],
            ColorKind::BlackSilver => [
                Some((-1, -1)),
                Some((-1, 1)),
                Some((0, -1)),
                Some((1, -1)),
                Some((1, 1)),
                None,
                None,
                None,
            ],
            ColorKind::BlackGold => [
                Some((-1, -1)),
                Some((-1, 0)),
                Some((0, -1)),
                Some((0, 1)),
                Some((1, -1)),
                Some((1, 0)),
                None,
                None,
            ],
            ColorKind::WhitePawn => [Some((0, 1)), None, None, None, None, None, None, None],
            ColorKind::WhiteKnight => [
                Some((-1, 2)),
                Some((1, 2)),
                None,
                None,
                None,
                None,
                None,
                None,
            ],
            ColorKind::WhiteSilver => [
                Some((-1, -1)),
                Some((-1, 1)),
                Some((0, 1)),
                Some((1, -1)),
                Some((1, 1)),
                None,
                None,
                None,
            ],
            ColorKind::WhiteGold => [
                Some((-1, 1)),
                Some((-1, 0)),
                Some((0, 1)),
                Some((0, -1)),
                Some((1, 1)),
                Some((1, 0)),
                None,
                None,
            ],
            ColorKind::King => [
                Some((-1, -1)),
                Some((-1, 0)),
                Some((-1, 1)),
                Some((0, -1)),
                Some((0, 1)),
                Some((1, -1)),
                Some((1, 0)),
                Some((1, 1)),
            ],
            ColorKind::ProBishop => [
                Some((-1, 0)),
                Some((0, -1)),
                Some((0, 1)),
                Some((1, 0)),
                None,
                None,
                None,
                None,
            ],
            ColorKind::ProRook => [
                Some((-1, -1)),
                Some((-1, 1)),
                Some((1, -1)),
                Some((1, 1)),
                None,
                None,
                None,
                None,
            ],
            _ => [None; 8],
        }
    }

    const fn power_naive(&self, pos: Square) -> BitBoard {
        let slides = self.slides();
        let steps = self.steps();

        let mut res = BitBoard::EMPTY;

        let mut i = 0;
        while i < 4 {
            let Some((dx, dy)) = slides[i] else { break };

            let (mut x, mut y) = (pos.col() as i8, pos.row() as i8);
            let mut j = 0;
            while j < 8 {
                x += dx;
                y += dy;
                if x < 0 || x >= 9 || y < 0 || y >= 9 {
                    break;
                }
                res.set(Square::new(x as usize, y as usize));
                j += 1;
            }

            i += 1;
        }
        i = 0;
        while i < 8 {
            let Some((dx, dy)) = steps[i] else {
                break;
            };

            let x = pos.col() as i8 + dx;
            let y = pos.row() as i8 + dy;
            if x >= 0 && x < 9 && y >= 0 && y < 9 {
                res.set(Square::new(x as usize, y as usize));
            }

            i += 1;
        }
        res
    }

    const fn index(&self) -> usize {
        *self as usize
    }

    pub const fn power(&self, pos: Square) -> BitBoard {
        POWERS[pos.index()][self.index()]
    }

    pub const fn reachable_naive(&self, occupied: BitBoard, pos: Square) -> BitBoard {
        let slides = self.slides();
        let steps = self.steps();

        let mut res = BitBoard::EMPTY;
        let mut i = 0;
        while i < steps.len() {
            let Some((dx, dy)) = steps[i] else {
                break;
            };
            let (x, y) = (pos.col() as i8 + dx, pos.row() as i8 + dy);
            if x >= 0 && x < 9 && y >= 0 && y < 9 {
                res.set(Square::new(x as usize, y as usize));
            }
            i += 1;
        }
        let mut i = 0;
        while i < slides.len() {
            let Some((dx, dy)) = slides[i] else {
                break;
            };
            let (mut x, mut y) = (pos.col() as i8, pos.row() as i8);
            let mut j = 0;
            while j < 8 {
                x += dx;
                y += dy;
                if x < 0 || x >= 9 || y < 0 || y >= 9 {
                    break;
                }
                let p = Square::new(x as usize, y as usize);
                res.set(p);
                if occupied.contains(p) {
                    break;
                }
                j += 1;
            }
            i += 1;
        }

        res
    }
}

static POWERS: [[BitBoard; COLOR_KIND_NUM]; 81] = construct_powers();

const fn construct_pos_powers(pos: Square) -> [BitBoard; COLOR_KIND_NUM] {
    let mut res = [BitBoard::const_default(); COLOR_KIND_NUM];

    let mut i = 0;
    while i < COLOR_KIND_NUM {
        res[i] = COLOR_KINDS[i].power_naive(pos);
        i += 1;
    }
    res
}

const fn construct_powers() -> [[BitBoard; COLOR_KIND_NUM]; 81] {
    let mut res = [[BitBoard::const_default(); COLOR_KIND_NUM]; 81];

    let mut i = 0;
    while i < 81 {
        let pos = Square::from_index(i);
        res[i] = construct_pos_powers(pos);
        i += 1;
    }
    res
}

#[cfg(test)]
mod tests {
    use crate::{
        bitboard,
        piece::{Color, Kind},
        position::bitboard::Square,
    };

    #[test]
    fn power() {
        assert_eq!(
            bitboard!(
                ".........",
                "......***",
                ".........",
                "......*.*",
                ".........",
                ".........",
                ".........",
                ".........",
                ".........",
            ),
            super::power(Color::BLACK, Square::new(1, 2), Kind::Silver)
        );
        assert_eq!(
            bitboard!(
                ".........",
                "........*",
                ".........",
                ".........",
                ".........",
                ".........",
                ".........",
                ".........",
                ".........",
            ),
            super::power(Color::WHITE, Square::new(0, 0), Kind::Pawn)
        );
        assert_eq!(
            bitboard!(
                ".......*.",
                ".......**",
                ".........",
                ".........",
                ".........",
                ".........",
                ".........",
                ".........",
                ".........",
            ),
            super::power(Color::WHITE, Square::new(0, 0), Kind::ProSilver)
        );
        assert_eq!(
            bitboard!(
                ".........",
                "......***",
                "......*.*",
                "......***",
                ".........",
                ".........",
                ".........",
                ".........",
                ".........",
            ),
            super::power(Color::BLACK, Square::new(1, 2), Kind::King)
        );
        assert_eq!(
            bitboard!(
                ".......*.",
                "......***",
                "*******.*",
                "......***",
                ".......*.",
                ".......*.",
                ".......*.",
                ".......*.",
                ".......*.",
            ),
            super::power(Color::BLACK, Square::new(1, 2), Kind::ProRook)
        );
        assert_eq!(
            bitboard!(
                "********.",
                "........*",
                "........*",
                "........*",
                "........*",
                "........*",
                "........*",
                "........*",
                "........*",
            ),
            super::power(Color::BLACK, Square::new(0, 0), Kind::Rook)
        );
        assert_eq!(
            bitboard!(
                ".........",
                ".........",
                ".........",
                ".......*.",
                ".......*.",
                ".......*.",
                ".......*.",
                ".......*.",
                ".......*.",
            ),
            super::power(Color::WHITE, Square::new(1, 2), Kind::Lance)
        );
        assert_eq!(
            bitboard!(
                "....*....",
                ".....*...",
                "......*.*",
                ".........",
                "......*.*",
                ".....*...",
                "....*....",
                "...*.....",
                "..*......",
            ),
            super::power(Color::WHITE, Square::new(1, 3), Kind::Bishop)
        );
    }
}
