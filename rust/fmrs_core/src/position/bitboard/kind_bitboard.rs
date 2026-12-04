use crate::piece::Kind;

use super::{BitBoard, Square};

#[derive(Clone, Eq, PartialEq, Ord, PartialOrd, Debug, Default)]
pub struct KindBitBoard {
    promote: BitBoard,
    kind0: BitBoard,
    kind1: BitBoard,
    kind2: BitBoard,
}

impl KindBitBoard {
    pub(crate) fn raw_parts(&self) -> (BitBoard, BitBoard, BitBoard, BitBoard) {
        (self.promote, self.kind0, self.kind1, self.kind2)
    }

    pub(crate) fn from_raw_parts(
        promote: BitBoard,
        kind0: BitBoard,
        kind1: BitBoard,
        kind2: BitBoard,
    ) -> Self {
        Self {
            promote,
            kind0,
            kind1,
            kind2,
        }
    }

    /// Direct bit-extraction from the 4 layer bitboards. Used by `must_get`/`get`
    /// on bare `Position`. Hot lookups should go through `PositionAux` which
    /// caches results in `KindCache`.
    #[inline(always)]
    fn read_kind_idx(&self, pos_idx: usize) -> usize {
        let p = ((self.promote.u128() >> pos_idx) & 1) as usize;
        let k0 = ((self.kind0.u128() >> pos_idx) & 1) as usize;
        let k1 = ((self.kind1.u128() >> pos_idx) & 1) as usize;
        let k2 = ((self.kind2.u128() >> pos_idx) & 1) as usize;
        p << 3 | k2 << 2 | k1 << 1 | k0
    }
}

/// Per-square 1-byte kind cache (`81 B`, ~1.3 L1 cache lines).
/// Encoding: `0` = empty, `1..=14` = `(kind as u8) + 1`.
/// Direct byte load/store avoids variable nibble shifts (`%cl`) and read-modify-write masks
/// on `must_get_kind`, `capture_hint_code`, and `do_move`.
pub type KindCache = [u8; 81];

pub const EMPTY_KIND_CACHE: KindCache = [0u8; 81];

#[inline(always)]
pub fn read_kind_idx(cache: &KindCache, pos_idx: usize) -> usize {
    read_kind_raw(cache, pos_idx) as usize
}

#[inline(always)]
pub(crate) fn read_kind_raw(cache: &KindCache, pos_idx: usize) -> u8 {
    unsafe { *cache.get_unchecked(pos_idx) }
}

#[inline(always)]
pub fn write_kind_idx(cache: &mut KindCache, pos_idx: usize, idx: u8) {
    debug_assert!(idx <= 14);
    unsafe {
        *cache.get_unchecked_mut(pos_idx) = idx;
    }
}

#[inline(always)]
pub fn kind_from_cache(cache: &KindCache, pos: Square) -> Option<Kind> {
    let raw = read_kind_raw(cache, pos.index());
    if raw == 0 {
        None
    } else {
        Some(Kind::from_u8_unchecked(raw - 1))
    }
}

#[inline(always)]
pub fn must_kind_from_cache(cache: &KindCache, pos: Square) -> Kind {
    let raw = read_kind_raw(cache, pos.index());
    debug_assert!((1..=14).contains(&raw));
    Kind::from_u8_unchecked(raw - 1)
}

/// Branchless `Movement` capture-hint code directly from `KindCache`:
/// `1` = `Some(None)` (empty destination), `2..=15` = `Some(Some(kind))`.
#[inline(always)]
pub(crate) fn capture_hint_code_from_cache(cache: &KindCache, pos: Square) -> u8 {
    read_kind_raw(cache, pos.index()) + 1
}

#[inline(always)]
pub const fn encode_kind(kind: Kind) -> u8 {
    (kind as u8) + 1
}

/// Incrementally update `cache` to reflect applying `m`. Caller must provide
/// the same cache that was valid for the pre-state. Used to inherit a parent
/// position's cache into a child without rebuilding from scratch.
#[inline(always)]
pub fn apply_movement_to_cache(cache: &mut KindCache, m: &crate::position::Movement) {
    if m.is_move() {
        let source = m.source();
        let dest = m.dest();
        let kind = match m.source_kind_hint() {
            Some(k) => k,
            None => must_kind_from_cache(cache, source),
        };
        write_kind_idx(cache, source.index(), 0);
        let dst_kind = if m.promote() {
            kind.promote().unwrap_or(kind)
        } else {
            kind
        };
        write_kind_idx(cache, dest.index(), encode_kind(dst_kind));
    } else {
        write_kind_idx(cache, m.drop_pos().index(), encode_kind(m.drop_kind()));
    }
}

const RAW_NIBBLE_TO_ENCODED: [u8; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 8, 13, 14];

#[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
#[inline]
fn build_kind_cache_avx2(kind_bb: &KindBitBoard) -> KindCache {
    use core::arch::x86_64::*;
    let p = kind_bb.promote.u128();
    let k0 = kind_bb.kind0.u128();
    let k1 = kind_bb.kind1.u128();
    let k2 = kind_bb.kind2.u128();

    unsafe {
        let shuf32 = _mm256_setr_epi8(
            0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, //
            2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3,
        );
        let bit_mask32 = _mm256_set1_epi64x(0x8040_2010_0804_0201u64 as i64);
        let lut256 = _mm256_setr_epi8(
            0, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 8, 13, 14, //
            0, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 8, 13, 14,
        );
        let b1 = _mm256_set1_epi8(1);
        let b2 = _mm256_set1_epi8(2);
        let b4 = _mm256_set1_epi8(4);
        let b8 = _mm256_set1_epi8(8);

        let expand32 = |bits: u32, plane_bit: __m256i| -> __m256i {
            let v = _mm256_set1_epi32(bits as i32);
            let s = _mm256_shuffle_epi8(v, shuf32);
            let m = _mm256_and_si256(s, bit_mask32);
            let eq = _mm256_cmpeq_epi8(m, bit_mask32);
            _mm256_and_si256(eq, plane_bit)
        };

        let mut cache = EMPTY_KIND_CACHE;
        let ptr = cache.as_mut_ptr();

        // Squares 0..32
        let nib0 = _mm256_or_si256(
            _mm256_or_si256(expand32(k0 as u32, b1), expand32(k1 as u32, b2)),
            _mm256_or_si256(expand32(k2 as u32, b4), expand32(p as u32, b8)),
        );
        let enc0 = _mm256_shuffle_epi8(lut256, nib0);
        _mm256_storeu_si256(ptr as *mut __m256i, enc0);

        // Squares 32..64
        let nib1 = _mm256_or_si256(
            _mm256_or_si256(
                expand32((k0 >> 32) as u32, b1),
                expand32((k1 >> 32) as u32, b2),
            ),
            _mm256_or_si256(
                expand32((k2 >> 32) as u32, b4),
                expand32((p >> 32) as u32, b8),
            ),
        );
        let enc1 = _mm256_shuffle_epi8(lut256, nib1);
        _mm256_storeu_si256(ptr.add(32) as *mut __m256i, enc1);

        // Squares 64..80 (16 squares via __m128i)
        let shuf16 = _mm_setr_epi8(0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1);
        let bit_mask16 = _mm_set1_epi64x(0x8040_2010_0804_0201u64 as i64);
        let lut128 = _mm_setr_epi8(0, 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 8, 13, 14);
        let expand16 = |bits: u32, plane_val: i8| -> __m128i {
            let v = _mm_cvtsi32_si128(bits as i32);
            let s = _mm_shuffle_epi8(v, shuf16);
            let m = _mm_and_si128(s, bit_mask16);
            let eq = _mm_cmpeq_epi8(m, bit_mask16);
            _mm_and_si128(eq, _mm_set1_epi8(plane_val))
        };
        let nib2 = _mm_or_si128(
            _mm_or_si128(
                expand16((k0 >> 64) as u32, 1),
                expand16((k1 >> 64) as u32, 2),
            ),
            _mm_or_si128(
                expand16((k2 >> 64) as u32, 4),
                expand16((p >> 64) as u32, 8),
            ),
        );
        let enc2 = _mm_shuffle_epi8(lut128, nib2);
        _mm_storeu_si128(ptr.add(64) as *mut __m128i, enc2);

        // Square 80
        let nib80 = (((p >> 80) as usize & 1) << 3)
            | (((k2 >> 80) as usize & 1) << 2)
            | (((k1 >> 80) as usize & 1) << 1)
            | ((k0 >> 80) as usize & 1);
        *ptr.add(80) = *RAW_NIBBLE_TO_ENCODED.get_unchecked(nib80);

        cache
    }
}

#[inline]
pub fn build_kind_cache(kind_bb: &KindBitBoard) -> KindCache {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
    {
        build_kind_cache_avx2(kind_bb)
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
    {
        build_kind_cache_scalar(kind_bb)
    }
}

#[allow(dead_code)]
pub(crate) fn build_kind_cache_scalar(kind_bb: &KindBitBoard) -> KindCache {
    let mut cache = EMPTY_KIND_CACHE;
    for pos in kind_bb.occupied() {
        let nib = kind_bb.read_kind_idx(pos.index());
        write_kind_idx(&mut cache, pos.index(), RAW_NIBBLE_TO_ENCODED[nib]);
    }
    cache
}

// promote = 0:
// 1: Pawn
// 2: Lance
// 3: Knight
// 4: Silver
// 5: Gold
// 6: Bishop
// 7: Rook

// promote = 1:
// 1: ProPawn
// 2: ProLance
// 3: ProKnight
// 4: ProSilver
// 5: King
// 6: ProBishop
// 7: ProRook

const KINDS: [Kind; 16] = [
    Kind::King, // dummy
    Kind::Pawn,
    Kind::Lance,
    Kind::Knight,
    Kind::Silver,
    Kind::Gold,
    Kind::Bishop,
    Kind::Rook,
    Kind::King, // dummy
    Kind::ProPawn,
    Kind::ProLance,
    Kind::ProKnight,
    Kind::ProSilver,
    Kind::King,
    Kind::ProBishop,
    Kind::ProRook,
];

#[test]
fn test_kind_bitboard_size() {
    // 4× BitBoard (4×16=64) only — per-square cache lives on PositionAux.
    assert_eq!(64, std::mem::size_of::<KindBitBoard>());
}

impl KindBitBoard {
    #[inline(always)]
    pub fn goldish(&self) -> BitBoard {
        // p a b c
        // (false, 5), (true, 1), (true, 2), (true, 3), (true, 4)
        // p & ~c | (p ^ a) & ~b & c
        self.promote.and_not(self.kind2)
            | (self.promote ^ self.kind0).and_not(self.kind1) & (self.kind2)
    }

    #[inline(always)]
    pub(crate) fn pawn_silver_goldish(&self) -> BitBoard {
        // p a b c
        // (false, 1), (false, 4), (false, 5), (true, 1), (true, 2), (true, 3), (true, 4)
        // ~p & a & ~b & ~c | ~p & ~a & ~b & c | p & ~c | (p & ~a | ~p & a) & ~b & c
        // = ~b & (~p & (a ^ c) | c & (p ^ a)) | p & ~c

        ((self.kind0 ^ self.kind2).and_not(self.promote) | (self.promote ^ self.kind0) & self.kind2)
            .and_not(self.kind1)
            | self.promote.and_not(self.kind2)
    }

    // rook and prorook
    #[inline(always)]
    pub fn rookish(&self) -> BitBoard {
        self.kind0 & self.kind1 & self.kind2
    }

    // bishop and probishop
    #[inline(always)]
    pub fn bishopish(&self) -> BitBoard {
        (self.kind1 & self.kind2).and_not(self.kind0)
    }

    /// Gold | ProLance | ProKnight | ProSilver (all goldish kinds except ProPawn).
    #[inline(always)]
    pub(crate) fn non_propawn_goldish(&self) -> BitBoard {
        (self.promote & self.kind1).and_not(self.kind2)
            | ((self.promote ^ self.kind0) & self.kind2).and_not(self.kind1)
    }

    #[inline(always)]
    pub(crate) fn set_mask_to_propawn(&mut self, mask: BitBoard) {
        self.promote |= mask;
        self.kind0 |= mask;
        self.kind1.and_not_assign(mask);
        self.kind2.and_not_assign(mask);
    }

    #[inline(always)]
    pub(crate) const fn ids(kind: Kind) -> (bool, usize) {
        if kind.index() < 7 {
            return (false, kind.index() + 1);
        }
        (
            true,
            match kind {
                Kind::ProPawn => 1,
                Kind::ProLance => 2,
                Kind::ProKnight => 3,
                Kind::ProSilver => 4,
                Kind::King => 5,
                Kind::ProBishop => 6,
                Kind::ProRook => 7,
                _ => unreachable!(),
            },
        )
    }

    #[inline(always)]
    pub fn bitboard(&self, kind: Kind) -> BitBoard {
        let (promote, i) = Self::ids(kind);

        let b = match i {
            1 => self.kind0.and_not(self.kind1 | self.kind2),
            2 => self.kind1.and_not(self.kind0 | self.kind2),
            3 => (self.kind0 & self.kind1).and_not(self.kind2),
            4 => self.kind2.and_not(self.kind0 | self.kind1),
            5 => (self.kind0 & self.kind2).and_not(self.kind1),
            6 => (self.kind1 & self.kind2).and_not(self.kind0),
            7 => self.kind0 & self.kind1 & self.kind2,
            _ => unreachable!(),
        };
        if promote {
            b & self.promote
        } else {
            b.and_not(self.promote)
        }
    }
    // #[inline(never)]
    #[inline(always)]
    pub fn must_get(&self, pos: Square) -> Kind {
        let i = self.read_kind_idx(pos.index());
        debug_assert_ne!(i, 0);
        KINDS[i]
    }
    // #[inline(never)]
    #[inline(always)]
    pub fn set(&mut self, pos: Square, kind: Kind) {
        let (promote, i) = Self::ids(kind);

        if promote {
            self.promote.set(pos);
        }
        if (i & 1) != 0 {
            self.kind0.set(pos);
        }
        if (i & 2) != 0 {
            self.kind1.set(pos);
        }
        if (i & 4) != 0 {
            self.kind2.set(pos);
        }
    }
    // #[inline(never)]
    #[inline(always)]
    pub fn unset(&mut self, pos: Square, kind: Kind) {
        let (promote, i) = Self::ids(kind);

        if promote {
            self.promote.unset(pos);
        }
        if (i & 1) != 0 {
            self.kind0.unset(pos);
        }
        if (i & 2) != 0 {
            self.kind1.unset(pos);
        }
        if (i & 4) != 0 {
            self.kind2.unset(pos);
        }
    }

    /// Replace `old` kind at `pos` with `new` kind. Optimized to touch only the
    /// layer bitboards whose bit actually flips between the two encodings — for
    /// e.g. ProSilver→ProPawn this is a single bitboard update.
    #[inline(always)]
    pub fn change_kind(&mut self, pos: Square, old: Kind, new: Kind) {
        let (old_p, old_i) = Self::ids(old);
        let (new_p, new_i) = Self::ids(new);
        let i_diff = old_i ^ new_i;
        if (i_diff & 1) != 0 {
            if (new_i & 1) != 0 {
                self.kind0.set(pos);
            } else {
                self.kind0.unset(pos);
            }
        }
        if (i_diff & 2) != 0 {
            if (new_i & 2) != 0 {
                self.kind1.set(pos);
            } else {
                self.kind1.unset(pos);
            }
        }
        if (i_diff & 4) != 0 {
            if (new_i & 4) != 0 {
                self.kind2.set(pos);
            } else {
                self.kind2.unset(pos);
            }
        }
        if old_p != new_p {
            if new_p {
                self.promote.set(pos);
            } else {
                self.promote.unset(pos);
            }
        }
    }

    /// Move a piece from `src` to `dst` without changing kind. Faster than
    /// `unset(src) + set(dst)` because each layer bitboard sees a single XOR
    /// that flips both bits simultaneously, and only one combined zobrist XOR
    /// is needed at the call site.
    #[inline(always)]
    pub fn move_piece(&mut self, src: Square, dst: Square, kind: Kind) {
        let (promote, i) = Self::ids(kind);
        let mask = BitBoard::sq_bit(src).u128() | BitBoard::sq_bit(dst).u128();
        if promote {
            self.promote.toggle_mask(mask);
        }
        if (i & 1) != 0 {
            self.kind0.toggle_mask(mask);
        }
        if (i & 2) != 0 {
            self.kind1.toggle_mask(mask);
        }
        if (i & 4) != 0 {
            self.kind2.toggle_mask(mask);
        }
    }

    pub(crate) fn shift(&mut self, dir: crate::direction::Direction) {
        self.promote.shift(dir);
        self.kind0.shift(dir);
        self.kind1.shift(dir);
        self.kind2.shift(dir);
    }

    // #[inline(never)]
    #[inline(always)]
    pub fn get(&self, pos: Square) -> Option<Kind> {
        let i = self.read_kind_idx(pos.index());
        if i == 0 {
            None
        } else {
            Some(KINDS[i])
        }
    }

    #[inline(always)]
    pub fn occupied(&self) -> BitBoard {
        self.kind0 | self.kind1 | self.kind2
    }

    /// Promote-layer bitboard: set bit for any "promoted" kind (or King).
    /// Useful for splitting `bishopish() / rookish()` into raw vs. promoted
    /// without two separate `bitboard(kind)` lookups.
    #[inline(always)]
    pub fn promote_layer(&self) -> BitBoard {
        self.promote
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        piece::Kind,
        position::{bitboard::KindBitBoard, Square},
    };

    #[test]
    fn get_set() {
        let mut b = KindBitBoard::default();
        let pos = Square::from_index(0);
        assert_eq!(None, b.get(pos));
        b.set(pos, Kind::Pawn);
        assert_eq!(Some(Kind::Pawn), b.get(pos));
        b.unset(pos, Kind::Pawn);
        assert_eq!(None, b.get(pos));
        b.set(pos, Kind::Knight);
        assert_eq!(Some(Kind::Knight), b.get(pos));
    }

    #[test]
    fn test_build_kind_cache_matches_scalar() {
        use rand::{rngs::StdRng, Rng, SeedableRng};
        // Every single square x every single kind
        for sq_idx in 0..81 {
            let sq = Square::from_index(sq_idx);
            for kind in Kind::iter() {
                let mut b = KindBitBoard::default();
                b.set(sq, kind);
                assert_eq!(
                    super::build_kind_cache(&b),
                    super::build_kind_cache_scalar(&b)
                );
            }
        }
        // Random dense boards
        let mut rng = StdRng::seed_from_u64(42);
        for _ in 0..1000 {
            let mut b = KindBitBoard::default();
            for sq_idx in 0..81 {
                if rng.gen_bool(0.5) {
                    let k = Kind::from_index(rng.gen_range(0..14));
                    b.set(Square::from_index(sq_idx), k);
                }
            }
            assert_eq!(
                super::build_kind_cache(&b),
                super::build_kind_cache_scalar(&b)
            );
        }
    }
}
