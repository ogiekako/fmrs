use std::hash::Hash;

use crate::{piece::Kind, sfen};

use super::Square;

/// Compact 32-bit packed Shogi movement (`size_of::<Movement>() == 4`).
///
/// Bit layout of `self.0`:
/// - Low 16 bits (`canonical_key`, used directly for `Eq`, `Ord`, and `Hash`, ignoring hints):
///   - Bit 15 (`0x8000`): `0` = `Drop`, `1` = `Move` (so `Drop < Move`).
///   - If `Drop`:
///     - Bits `8..15` (7 bits): `pos.index()` (`0..=80`)
///     - Bits `1..8`  (7 bits): `kind.index()` (`0..=13`)
///     - Bit  `0`: `0`
///   - If `Move`:
///     - Bits `8..15` (7 bits): `source.index()` (`0..=80`)
///     - Bits `1..8`  (7 bits): `dest.index()` (`0..=80`)
///     - Bit  `0`: `promote` (`0` or `1`)
/// - Bits `16..24` (`src_code: u8`, Move only):
///   - `0` = `None`
///   - `1..=14` = `Some(Kind::from_u8_unchecked(src_code - 1))`
/// - Bits `24..32` (`cap_code: u8`, Move only):
///   - `0` = `None` (unknown whether capture)
///   - `1` = `Some(None)` (known quiet move)
///   - `2..=15` = `Some(Some(Kind::from_u8_unchecked(cap_code - 2)))`
#[derive(Clone, Copy)]
#[repr(transparent)]
pub struct Movement(u32);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MovementView {
    Drop(Square, Kind),
    Move {
        source: Square,
        source_kind_hint: Option<Kind>,
        dest: Square,
        promote: bool,
        capture_kind_hint: Option<Option<Kind>>,
    },
}

const IS_MOVE_BIT: u32 = 0x8000;
const QUIET_CAP_BITS: u32 = 1u32 << 24;

impl Movement {
    #[inline(always)]
    pub const fn canonical_key(self) -> u16 {
        self.0 as u16
    }

    #[inline(always)]
    pub const fn raw(self) -> u32 {
        self.0
    }

    #[inline(always)]
    pub const fn drop(pos: Square, kind: Kind) -> Self {
        Self(((pos.index() as u32) << 8) | ((kind.index() as u32) << 1))
    }

    #[allow(non_snake_case)]
    #[inline(always)]
    pub const fn Drop(pos: Square, kind: Kind) -> Self {
        Self::drop(pos, kind)
    }

    #[inline(always)]
    pub const fn move_without_hint(source: Square, dest: Square, promote: bool) -> Self {
        Self(
            IS_MOVE_BIT
                | ((source.index() as u32) << 8)
                | ((dest.index() as u32) << 1)
                | (promote as u32),
        )
    }

    #[inline(always)]
    pub const fn move_quiet(
        source: Square,
        source_kind: Kind,
        dest: Square,
        promote: bool,
    ) -> Self {
        Self(
            QUIET_CAP_BITS
                | (((source_kind as u32) + 1) << 16)
                | IS_MOVE_BIT
                | ((source.index() as u32) << 8)
                | ((dest.index() as u32) << 1)
                | (promote as u32),
        )
    }

    #[inline(always)]
    pub(crate) const fn move_with_raw_cap(
        source: Square,
        source_kind: Kind,
        dest: Square,
        promote: bool,
        cap_code: u8,
    ) -> Self {
        debug_assert!(cap_code >= 1 && cap_code <= 15);
        Self(
            ((cap_code as u32) << 24)
                | (((source_kind as u32) + 1) << 16)
                | IS_MOVE_BIT
                | ((source.index() as u32) << 8)
                | ((dest.index() as u32) << 1)
                | (promote as u32),
        )
    }

    #[inline(always)]
    pub const fn move_with_hint(
        source: Square,
        source_kind_hint: Kind,
        dest: Square,
        promote: bool,
        capture_kind_hint: Option<Kind>,
    ) -> Self {
        let cap_code = match capture_kind_hint {
            None => 1u8,
            Some(k) => (k as u8) + 2,
        };
        Self::move_with_raw_cap(source, source_kind_hint, dest, promote, cap_code)
    }

    #[inline(always)]
    pub const fn move_with_opt_hints(
        source: Square,
        source_kind_hint: Option<Kind>,
        dest: Square,
        promote: bool,
        capture_kind_hint: Option<Option<Kind>>,
    ) -> Self {
        let src_code = match source_kind_hint {
            None => 0u32,
            Some(k) => (k as u32) + 1,
        };
        let cap_code = match capture_kind_hint {
            None => 0u32,
            Some(None) => 1u32,
            Some(Some(k)) => (k as u32) + 2,
        };
        Self(
            (cap_code << 24)
                | (src_code << 16)
                | IS_MOVE_BIT
                | ((source.index() as u32) << 8)
                | ((dest.index() as u32) << 1)
                | (promote as u32),
        )
    }

    #[inline(always)]
    pub const fn is_move(self) -> bool {
        (self.0 & IS_MOVE_BIT) != 0
    }

    #[inline(always)]
    pub const fn is_drop(self) -> bool {
        (self.0 & IS_MOVE_BIT) == 0
    }

    #[inline(always)]
    pub const fn is_pawn_drop(self) -> bool {
        // Drop has IS_MOVE_BIT == 0, and Kind::Pawn == 0 so bits 0..8 and bit 15 are all 0!
        (self.0 & 0x80FF) == 0
    }

    #[inline(always)]
    pub const fn drop_pos(self) -> Square {
        debug_assert!(self.is_drop());
        Square::from_index(((self.0 >> 8) & 0x7F) as usize)
    }

    #[inline(always)]
    pub const fn drop_kind(self) -> Kind {
        debug_assert!(self.is_drop());
        Kind::from_u8_unchecked(((self.0 >> 1) & 0x7F) as u8)
    }

    #[inline(always)]
    pub const fn source(self) -> Square {
        debug_assert!(self.is_move());
        Square::from_index(((self.0 >> 8) & 0x7F) as usize)
    }

    #[inline(always)]
    pub const fn dest(self) -> Square {
        debug_assert!(self.is_move());
        Square::from_index(((self.0 >> 1) & 0x7F) as usize)
    }

    #[inline(always)]
    pub const fn promote(self) -> bool {
        debug_assert!(self.is_move());
        (self.0 & 1) != 0
    }

    #[inline(always)]
    pub const fn source_kind_hint(self) -> Option<Kind> {
        debug_assert!(self.is_move());
        let src_code = ((self.0 >> 16) & 0xFF) as u8;
        if src_code == 0 {
            None
        } else {
            Some(Kind::from_u8_unchecked(src_code - 1))
        }
    }

    #[inline(always)]
    pub const fn capture_kind_hint(self) -> Option<Option<Kind>> {
        debug_assert!(self.is_move());
        let cap_code = (self.0 >> 24) as u8;
        match cap_code {
            0 => None,
            1 => Some(None),
            c => Some(Some(Kind::from_u8_unchecked(c - 2))),
        }
    }

    #[inline(always)]
    pub const fn view(self) -> MovementView {
        if self.is_move() {
            MovementView::Move {
                source: self.source(),
                source_kind_hint: self.source_kind_hint(),
                dest: self.dest(),
                promote: self.promote(),
                capture_kind_hint: self.capture_kind_hint(),
            }
        } else {
            MovementView::Drop(self.drop_pos(), self.drop_kind())
        }
    }

    #[inline]
    pub fn flipped(&self) -> Movement {
        if self.is_move() {
            let sq_bits = ((self.source().flipped().index() as u32) << 8)
                | ((self.dest().flipped().index() as u32) << 1);
            Self((self.0 & !0x7FFE) | sq_bits)
        } else {
            Self::drop(self.drop_pos().flipped(), self.drop_kind())
        }
    }
}

impl Hash for Movement {
    #[inline(always)]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.canonical_key().hash(state);
    }
}

impl PartialEq for Movement {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool {
        self.canonical_key() == other.canonical_key()
    }
}

impl Eq for Movement {}

impl PartialOrd for Movement {
    #[inline(always)]
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Movement {
    #[inline(always)]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.canonical_key().cmp(&other.canonical_key())
    }
}

impl std::fmt::Debug for Movement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{:?}", sfen::encode_move(self))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn movement_size_is_4_bytes() {
        assert_eq!(std::mem::size_of::<Movement>(), 4);
    }

    #[test]
    fn movement_equality_and_ord_ignore_hints() {
        let movement = Movement::move_with_hint(Square::S11, Kind::Pawn, Square::S12, false, None);
        let with_cap = Movement::move_with_hint(
            Square::S11,
            Kind::Rook,
            Square::S12,
            false,
            Some(Kind::Gold),
        );
        let same_without_hint = Movement::move_without_hint(Square::S11, Square::S12, false);
        let different_promote = Movement::move_without_hint(Square::S11, Square::S12, true);
        let drop_mv = Movement::drop(Square::S99, Kind::Rook);

        assert_eq!(movement, same_without_hint);
        assert_eq!(movement, with_cap);
        assert_ne!(movement, different_promote);
        assert!(drop_mv < movement);
        assert!(movement < different_promote);
        assert!(drop_mv.is_drop());
        assert!(!drop_mv.is_pawn_drop());
        assert!(Movement::drop(Square::S55, Kind::Pawn).is_pawn_drop());
        assert!(!movement.is_pawn_drop());
    }
}
