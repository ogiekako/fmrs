use proc_macro2::TokenStream;
use quote::{ToTokens, TokenStreamExt as _};

use crate::direction::Direction;

use super::square::Square;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default, Hash)]
pub struct BitBoard(u128);

impl ToTokens for BitBoard {
    fn to_tokens(&self, w: &mut TokenStream) {
        let x = self.u128();
        w.append_all(quote::quote! {
            BitBoard::from_u128(#x)
        });
    }
}

const fn const_or<const N: usize>(xs: [BitBoard; N]) -> BitBoard {
    let mut res = 0;
    let mut i = 0;
    while i < N {
        res |= xs[i].0;
        i += 1;
    }
    BitBoard::from_u128(res)
}

static BETWEEN_TABLE: [[BitBoard; 81]; 81] = {
    let mut res = [[BitBoard::EMPTY; 81]; 81];

    let mut ip1 = 0;
    while ip1 < 81 {
        ip1 += 1;

        let mut jp1 = 0;
        while jp1 < 81 {
            jp1 += 1;

            let (i, j) = (ip1 - 1, jp1 - 1);

            if i == j {
                continue;
            }

            let a = Square::from_index(i);
            let b = Square::from_index(j);

            let (dx, dy) = (
                b.col() as i32 - a.col() as i32,
                b.row() as i32 - a.row() as i32,
            );
            if dx != 0 && dy != 0 && dx.abs() != dy.abs() {
                continue;
            }
            let dir = (dx.signum(), dy.signum());
            let mut pos = (a.col() as i32, a.row() as i32);
            let to = (b.col() as i32, b.row() as i32);

            loop {
                pos = (pos.0 + dir.0, pos.1 + dir.1);
                if pos.0 == to.0 && pos.1 == to.1 {
                    break;
                }
                res[i][j].set(Square::new(pos.0 as usize, pos.1 as usize));
            }
        }
    }
    res
};

static RAY_FROM_TABLE: [[BitBoard; 81]; 81] = {
    let mut res = [[BitBoard::EMPTY; 81]; 81];
    let mut i = 0;
    while i < 81 {
        let a = Square::from_index(i);
        let mut j = 0;
        while j < 81 {
            if i != j {
                let b = Square::from_index(j);
                let dx = b.col() as i32 - a.col() as i32;
                let dy = b.row() as i32 - a.row() as i32;
                if dx == 0 || dy == 0 || dx.abs() == dy.abs() {
                    let dir = (dx.signum(), dy.signum());
                    let mut pos = (a.col() as i32 + dir.0, a.row() as i32 + dir.1);
                    while pos.0 >= 0 && pos.0 < 9 && pos.1 >= 0 && pos.1 < 9 {
                        res[i][j].set(Square::new(pos.0 as usize, pos.1 as usize));
                        pos = (pos.0 + dir.0, pos.1 + dir.1);
                    }
                }
            }
            j += 1;
        }
        i += 1;
    }
    res
};

/// Squares strictly between `a` and `b` on an orthogonal or diagonal line,
/// ordered closest-to-`a` first. Packed into a single `u64` where byte `k` holds
/// `(sq_k + 1)` (`1..=81`) and `0` terminates the sequence (at most 7 squares).
static ORDERED_BETWEEN_TABLE: [[u64; 81]; 81] = {
    let mut res = [[0u64; 81]; 81];
    let mut a = 0;
    while a < 81 {
        let ac = (a / 9) as i32;
        let ar = (a % 9) as i32;
        let mut b = 0;
        while b < 81 {
            if a != b {
                let bc = (b / 9) as i32;
                let br = (b % 9) as i32;
                let dc = bc - ac;
                let dr = br - ar;
                if dc == 0 || dr == 0 || dc.abs() == dr.abs() {
                    let sc = dc.signum();
                    let sr = dr.signum();
                    let mut c = ac + sc;
                    let mut r = ar + sr;
                    let mut shift = 0u32;
                    let mut packed = 0u64;
                    while c != bc || r != br {
                        let sq_plus_1 = (c * 9 + r + 1) as u64;
                        packed |= sq_plus_1 << shift;
                        shift += 8;
                        c += sc;
                        r += sr;
                    }
                    res[a][b] = packed;
                }
            }
            b += 1;
        }
        a += 1;
    }
    res
};

const SQ_BIT_TABLE: [BitBoard; 81] = {
    let mut res = [BitBoard::EMPTY; 81];
    let mut i = 0;
    while i < 81 {
        res[i] = BitBoard(1u128 << i);
        i += 1;
    }
    res
};

#[derive(Clone, Copy)]
pub struct OrderedSquares(u64);

impl Iterator for OrderedSquares {
    type Item = Square;

    #[inline(always)]
    fn next(&mut self) -> Option<Square> {
        let b = (self.0 & 0xFF) as usize;
        if b == 0 {
            None
        } else {
            self.0 >>= 8;
            Some(Square::from_index(b - 1))
        }
    }
}

#[inline(always)]
pub fn ordered_between(a: Square, b: Square) -> OrderedSquares {
    OrderedSquares(unsafe {
        *ORDERED_BETWEEN_TABLE
            .get_unchecked(a.index())
            .get_unchecked(b.index())
    })
}

impl BitBoard {
    pub const EMPTY: Self = Self(0);
    pub const FULL: Self = Self::from_u128((1 << 81) - 1);

    pub const UPPER: Self = Self::ROW1;
    pub const LOWER: Self = Self::ROW9;

    pub const BLACK_PROMOTABLE: Self = const_or([Self::ROW1, Self::ROW2, Self::ROW3]);
    pub const WHITE_PROMOTABLE: Self = const_or([Self::ROW7, Self::ROW8, Self::ROW9]);

    pub const OUTER: Self = const_or([Self::ROW1, Self::ROW9, Self::COL1, Self::COL9]);
    pub const INNER: Self = Self::FULL.and_not(Self::OUTER);

    pub const ROW1: Self = Self::from_u128(
        1 << 0 | 1 << 9 | 1 << 18 | 1 << 27 | 1 << 36 | 1 << 45 | 1 << 54 | 1 << 63 | 1 << 72,
    );
    pub const ROW2: Self = Self::from_u128(Self::ROW1.0 << 1);
    pub const ROW3: Self = Self::from_u128(Self::ROW2.0 << 1);
    pub const ROW4: Self = Self::from_u128(Self::ROW3.0 << 1);
    pub const ROW5: Self = Self::from_u128(Self::ROW4.0 << 1);
    pub const ROW6: Self = Self::from_u128(Self::ROW5.0 << 1);
    pub const ROW7: Self = Self::from_u128(Self::ROW6.0 << 1);
    pub const ROW8: Self = Self::from_u128(Self::ROW7.0 << 1);
    pub const ROW9: Self = Self::from_u128(Self::ROW8.0 << 1);
    pub const COL1: Self = Self::from_u128(0x1FF);
    pub const COL2: Self = Self::from_u128(0x1FF << 9);
    pub const COL3: Self = Self::from_u128(0x1FF << (9 * 2));
    pub const COL4: Self = Self::from_u128(0x1FF << (9 * 3));
    pub const COL5: Self = Self::from_u128(0x1FF << (9 * 4));
    pub const COL6: Self = Self::from_u128(0x1FF << (9 * 5));
    pub const COL7: Self = Self::from_u128(0x1FF << (9 * 6));
    pub const COL8: Self = Self::from_u128(0x1FF << (9 * 7));
    pub const COL9: Self = Self::from_u128(0x1FF << (9 * 8));

    pub const COLS: [Self; 9] = [
        Self::COL1,
        Self::COL2,
        Self::COL3,
        Self::COL4,
        Self::COL5,
        Self::COL6,
        Self::COL7,
        Self::COL8,
        Self::COL9,
    ];

    #[inline(always)]
    pub const fn col_bb(col: usize) -> Self {
        if col >= 9 {
            unsafe { core::hint::unreachable_unchecked() }
        }
        Self::COLS[col]
    }

    #[inline(always)]
    pub fn between(a: Square, b: Square) -> Self {
        unsafe {
            *BETWEEN_TABLE
                .get_unchecked(a.index())
                .get_unchecked(b.index())
        }
    }

    /// Half-line starting strictly from `origin` and passing through `through`
    /// (includes `through` and all squares beyond it in the same orthogonal/diagonal
    /// direction; empty if `origin == through` or not collinear).
    #[inline(always)]
    pub fn ray_from(origin: Square, through: Square) -> Self {
        unsafe {
            *RAY_FROM_TABLE
                .get_unchecked(origin.index())
                .get_unchecked(through.index())
        }
    }

    #[inline(always)]
    pub const fn sq_bit(pos: Square) -> Self {
        let idx = pos.index();
        if idx >= 81 {
            unsafe { core::hint::unreachable_unchecked() }
        }
        SQ_BIT_TABLE[idx]
    }

    #[inline(always)]
    pub fn fold_squares<B, F: FnMut(B, Square) -> B>(self, mut init: B, mut f: F) -> B {
        for sq in self {
            init = f(init, sq);
        }
        init
    }

    #[inline(always)]
    pub const fn is_empty(&self) -> bool {
        self.0 == 0
    }

    /// True iff exactly one bit is set (`popcnt == 1`), computed without `u128` popcount.
    #[inline(always)]
    pub const fn is_singleton(&self) -> bool {
        self.0 != 0 && (self.0 & self.0.wrapping_sub(1)) == 0
    }

    #[inline(always)]
    pub fn first_sq(mut self) -> Option<Square> {
        self.next()
    }

    #[inline(always)]
    pub const fn set(&mut self, pos: Square) {
        self.0 |= Self::sq_bit(pos).0;
    }
    #[inline(always)]
    pub const fn unset(&mut self, pos: Square) {
        self.0 &= !Self::sq_bit(pos).0;
    }
    /// XOR-toggle multiple bits at once. Caller is responsible for the mask
    /// representing valid moves (e.g. for piece moves, exactly one bit being
    /// set on `self` and one bit being clear).
    #[inline(always)]
    pub(crate) const fn toggle_mask(&mut self, mask: u128) {
        self.0 ^= mask;
    }
    #[inline(always)]
    pub const fn contains(&self, pos: Square) -> bool {
        (self.0 & Self::sq_bit(pos).0) != 0
    }
    #[inline(always)]
    pub const fn and_not(&self, mask: BitBoard) -> BitBoard {
        BitBoard::from_u128(self.0 & !mask.0)
    }

    pub(crate) fn shift(&mut self, dir: Direction) {
        match dir {
            Direction::Up => {
                let mask =
                    0b1000000001000000001000000001000000001000000001000000001000000001000000001u128;

                let upper = self.0 & mask;

                self.0 = (self.0 & !mask) >> 1 | upper << 8;
            }
            Direction::Down => {
                let mask = 0b100000000100000000100000000100000000100000000100000000100000000100000000100000000u128;

                let lower = self.0 & mask;

                self.0 = (self.0 & !mask) << 1 | lower >> 8;
            }
            Direction::Left => {
                let left = self.0 >> 72;
                self.0 = (self.0 << 9 | left) & ((1 << 81) - 1);
            }
            Direction::Right => {
                let right = self.0 & ((1 << 9) - 1);
                self.0 = self.0 >> 9 | right << 72;
            }
        }
    }

    pub(crate) const fn const_default() -> BitBoard {
        BitBoard(0)
    }

    pub fn col_mask(&self) -> usize {
        let mut res = 0;
        for i in 0..9 {
            if !self.col_is_empty(i) {
                res |= 1 << i;
            }
        }
        res
    }

    fn col_is_empty(&self, col: usize) -> bool {
        (self.u128() >> (col * 9)) & 0b111111111 == 0
    }

    #[inline(always)]
    pub fn count_ones(&self) -> u32 {
        self.0.count_ones()
    }

    #[inline(always)]
    pub(crate) const fn col_mask_bb(self) -> BitBoard {
        const EVEN_COLS: u128 = BitBoard::COL1.0
            | BitBoard::COL3.0
            | BitBoard::COL5.0
            | BitBoard::COL7.0
            | BitBoard::COL9.0;
        const ODD_COLS: u128 =
            BitBoard::COL2.0 | BitBoard::COL4.0 | BitBoard::COL6.0 | BitBoard::COL8.0;
        let even_carries = ((self.0 & EVEN_COLS) + EVEN_COLS) & (EVEN_COLS << 9);
        let odd_carries = ((self.0 & ODD_COLS) + ODD_COLS) & (ODD_COLS << 9);
        let even_filled = even_carries - (even_carries >> 9);
        let odd_filled = odd_carries - (odd_carries >> 9);
        BitBoard::from_u128(even_filled | odd_filled)
    }

    pub fn and_not_assign(&mut self, other: BitBoard) {
        self.0 &= !other.0;
    }

    pub fn s99_to_highest(&self) -> BitBoard {
        if self.is_empty() {
            return BitBoard::FULL;
        }
        ((1 << 81) - (1 << self.0.ilog2())).into()
    }

    pub fn s11_to_lowest(&self) -> BitBoard {
        if self.is_empty() {
            return BitBoard::FULL;
        }
        ((2 << self.0.trailing_zeros()) - 1).into()
    }

    pub(crate) fn surrounding(&self, pos: Square) -> u128 {
        debug_assert!(!self.contains(pos));
        let p = 1u128 << pos.index();
        let high = self.0 ^ self.0.wrapping_sub(p);
        let mut lower = self.0 & (p - 1);
        if lower == 0 {
            lower = 1;
        };
        high - (1 << lower.ilog2())
    }

    #[inline(always)]
    pub const fn with(&self, pos: Square) -> BitBoard {
        BitBoard(self.0 | Self::sq_bit(pos).0)
    }

    #[inline(always)]
    pub const fn without(&self, pos: Square) -> BitBoard {
        BitBoard(self.0 & !Self::sq_bit(pos).0)
    }
}

impl From<u128> for BitBoard {
    #[inline(always)]
    fn from(x: u128) -> Self {
        Self(x)
    }
}

impl Iterator for BitBoard {
    type Item = Square;

    #[inline(always)]
    fn next(&mut self) -> Option<Self::Item> {
        let lo = self.0 as u64;
        if lo != 0 {
            let idx = lo.trailing_zeros() as usize;
            let new_lo = lo & (lo - 1);
            let hi = (self.0 >> 64) as u64;
            self.0 = (new_lo as u128) | ((hi as u128) << 64);
            return Some(Square::from_index(idx));
        }
        let hi = (self.0 >> 64) as u64;
        if hi != 0 {
            let idx = 64 + hi.trailing_zeros() as usize;
            let new_hi = hi & (hi - 1);
            self.0 = (new_hi as u128) << 64;
            return Some(Square::from_index(idx));
        }
        None
    }
}

impl std::ops::BitAnd for BitBoard {
    type Output = Self;
    #[inline(always)]
    fn bitand(self, rhs: Self) -> Self {
        Self(self.0 & rhs.0)
    }
}

impl std::ops::BitOr for BitBoard {
    type Output = Self;
    #[inline(always)]
    fn bitor(self, rhs: Self) -> Self {
        Self(self.0 | rhs.0)
    }
}

impl std::ops::BitXor for BitBoard {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        Self(self.0 ^ rhs.0)
    }
}

impl std::ops::BitAndAssign for BitBoard {
    #[inline(always)]
    fn bitand_assign(&mut self, rhs: Self) {
        self.0 &= rhs.0;
    }
}

impl std::ops::BitOrAssign for BitBoard {
    #[inline(always)]
    fn bitor_assign(&mut self, rhs: Self) {
        self.0 |= rhs.0;
    }
}

impl std::fmt::Display for BitBoard {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for row in 0..9 {
            for col in (0..9).rev() {
                write!(
                    f,
                    "{}",
                    if self.contains(Square::new(col, row)) {
                        "*"
                    } else {
                        "."
                    }
                )?
            }
            writeln!(f)?
        }
        Ok(())
    }
}

impl std::fmt::Debug for BitBoard {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "\n{}", self)
    }
}

impl BitBoard {
    #[inline(always)]
    pub const fn u128(&self) -> u128 {
        self.0
    }
    #[inline(always)]
    pub const fn high_low(&self) -> (u64, u64) {
        ((self.0 >> 64) as u64, self.0 as u64)
    }
    #[inline(always)]
    pub fn singleton(&self) -> Square {
        debug_assert!(self.is_singleton());
        let lo = self.0 as u64;
        if lo != 0 {
            Square::from_index(lo.trailing_zeros() as usize)
        } else {
            Square::from_index(64 + ((self.0 >> 64) as u64).trailing_zeros() as usize)
        }
    }
    pub fn subsets(&self) -> impl Iterator<Item = BitBoard> {
        let orig = self.u128();
        let mut x = orig;
        (0..(1u128 << x.count_ones())).map(move |_| {
            x = orig & (x.wrapping_sub(1));
            BitBoard::from_u128(x)
        })
    }
    #[inline(always)]
    pub const fn from_u128(x: u128) -> Self {
        debug_assert!(x < 1 << 81);
        Self(x)
    }
}

#[macro_export]
macro_rules! bitboard {
    ($($x:expr,)*) => {
        {
            let v = vec![$($x),*];
            if v.len() != 9 {
                panic!("Exactly 9 elements should be given.");
            }
            let mut res = $crate::position::BitBoard::default();
            for i in 0..9 {
                if v[i].len() != 9 {
                    panic!("v[{}] = {:?} should contain exactly 9 characters.", i, v[i]);
                }
                for (j, c) in v[i].chars().rev().enumerate() {
                    if c == '*' {
                        res.set($crate::position::Square::new(j, i));
                    }
                }
            }
            res
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        direction::Direction,
        position::bitboard::{bitboard::BitBoard, square::Square},
    };
    use pretty_assertions::assert_eq;

    #[test]
    fn test_bitboard_next() {
        let x = Square::new(1, 2);
        let mut tmpl = BitBoard::default();
        tmpl.set(x);
        let tmpl = tmpl;

        let mut b = tmpl;
        assert_eq!(Some(x), b.next());
        assert_eq!(None, b.next());
    }

    #[test]
    fn test_bitboard_subsets() {
        assert_eq!(
            BitBoard(5 | 1 << 64).subsets().collect::<Vec<BitBoard>>(),
            vec![
                BitBoard(4 | 1 << 64),
                BitBoard(1 | 1 << 64),
                BitBoard(1 << 64),
                BitBoard(5),
                BitBoard(4),
                BitBoard(1),
                BitBoard(0 << 64),
                BitBoard(5 | 1 << 64),
            ]
        );
    }

    #[test]
    fn shift_lr() {
        let mut bb = BitBoard::default();
        bb.set(Square::new(0, 0));
        bb.set(Square::new(7, 0));
        bb.set(Square::new(7, 1));
        bb.set(Square::new(8, 8));

        let orig = bb;

        bb.shift(Direction::Left);
        assert_eq!(
            bb,
            bitboard!(
                "*......*.",
                "*........",
                ".........",
                ".........",
                ".........",
                ".........",
                ".........",
                ".........",
                "........*",
            )
        );

        bb.shift(Direction::Right);
        assert_eq!(bb, orig);

        bb.shift(Direction::Right);

        assert_eq!(
            bb,
            bitboard!(
                "*.*......",
                "..*......",
                ".........",
                ".........",
                ".........",
                ".........",
                ".........",
                ".........",
                ".*.......",
            )
        );
    }

    #[test]
    fn shift_ud() {
        let mut bb = bitboard!(
            "**.*....*",
            ".*......*",
            ".*......*",
            "........*",
            "........*",
            ".........",
            "........*",
            "........*",
            "***.....*",
        );
        let orig = bb;

        bb.shift(Direction::Up);
        assert_eq!(
            bb,
            bitboard!(
                ".*......*",
                ".*......*",
                "........*",
                "........*",
                ".........",
                "........*",
                "........*",
                "***.....*",
                "**.*....*",
            )
        );

        bb.shift(Direction::Down);
        assert_eq!(bb, orig);

        bb.shift(Direction::Down);

        assert_eq!(
            bb,
            bitboard!(
                "***.....*",
                "**.*....*",
                ".*......*",
                ".*......*",
                "........*",
                "........*",
                ".........",
                "........*",
                "........*",
            )
        );
    }
}
