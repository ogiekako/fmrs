use crate::{
    piece::Color,
    position::bitboard::{king_power, BitBoard, Square},
};

#[derive(Clone, Copy)]
struct LanceMeta {
    shift: u8,
    mask: u8,
    offset: u16,
}

#[derive(Clone, Copy)]
struct RookMeta {
    rank_mask: u64,
    #[cfg(not(all(target_arch = "x86_64", target_feature = "bmi2")))]
    rank_mult: u64,
    col_shift: u8,
}

#[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
#[derive(Clone, Copy)]
struct BishopPextMeta {
    mask64: u64,
    offset: u32,
}

const LANCE_TABLE_LEN: usize = 2 * 9 * 256;

const fn col_inner_shift(col: usize) -> u8 {
    if col < 7 {
        (col * 9 + 1) as u8
    } else {
        (col * 9 + 1 - 64) as u8
    }
}

const fn build_lance_meta_and_table() -> ([[LanceMeta; 81]; 2], [BitBoard; LANCE_TABLE_LEN]) {
    let dummy_meta = LanceMeta {
        shift: 0,
        mask: 0,
        offset: 0,
    };
    let mut meta = [[dummy_meta; 81]; 2];
    let mut table = [BitBoard::EMPTY; LANCE_TABLE_LEN];
    let mut offset = 0usize;

    // Color 0: BLACK (moves toward decreasing row: r = row - 1 ..= 0)
    let mut sq = 0usize;
    while sq < 81 {
        let col = sq / 9;
        let row = sq % 9;
        let base_shift = col_inner_shift(col);
        let (shift, bits) = if row <= 1 {
            (0u8, 0u32)
        } else {
            (base_shift, (row - 1) as u32)
        };
        let count = 1usize << bits;
        let mask = ((1u32 << bits) - 1) as u8;
        meta[0][sq] = LanceMeta {
            shift,
            mask,
            offset: offset as u16,
        };

        let mut occ = 0usize;
        while occ < count {
            let mut bb = 0u128;
            if row > 0 {
                let mut r = row;
                while r > 0 {
                    r -= 1;
                    bb |= 1u128 << (col * 9 + r);
                    if r >= 1 && ((occ >> (r - 1)) & 1) != 0 {
                        break;
                    }
                }
            }
            table[offset + occ] = BitBoard::from_u128(bb);
            occ += 1;
        }
        offset += count;
        sq += 1;
    }

    // Color 1: WHITE (moves toward increasing row: r = row + 1 ..= 8)
    let mut sq = 0usize;
    while sq < 81 {
        let col = sq / 9;
        let row = sq % 9;
        let base_shift = col_inner_shift(col);
        let (shift, bits) = if row >= 7 {
            (0u8, 0u32)
        } else {
            (base_shift + row as u8, (7 - row) as u32)
        };
        let count = 1usize << bits;
        let mask = ((1u32 << bits) - 1) as u8;
        meta[1][sq] = LanceMeta {
            shift,
            mask,
            offset: offset as u16,
        };

        let mut occ = 0usize;
        while occ < count {
            let mut bb = 0u128;
            let mut r = row + 1;
            while r < 9 {
                bb |= 1u128 << (col * 9 + r);
                if r <= 7 {
                    let bit_idx = r - 1 - row;
                    if ((occ >> bit_idx) & 1) != 0 {
                        break;
                    }
                }
                r += 1;
            }
            table[offset + occ] = BitBoard::from_u128(bb);
            occ += 1;
        }
        offset += count;
        sq += 1;
    }

    assert!(offset == LANCE_TABLE_LEN);
    (meta, table)
}

static LANCE_DATA: ([[LanceMeta; 81]; 2], [BitBoard; LANCE_TABLE_LEN]) =
    build_lance_meta_and_table();

const RANK_BASE_MASK: u64 = 0x0040_2010_0804_0201;
const RANK_BASE_MULT: u64 = 0x0202_0202_0202_0200;

const fn build_rook_meta() -> [RookMeta; 81] {
    let mut meta = [RookMeta {
        rank_mask: 0,
        #[cfg(not(all(target_arch = "x86_64", target_feature = "bmi2")))]
        rank_mult: 0,
        col_shift: 0,
    }; 81];
    let mut sq = 0usize;
    while sq < 81 {
        let col = sq / 9;
        let row = sq % 9;
        meta[sq] = RookMeta {
            rank_mask: RANK_BASE_MASK << row,
            #[cfg(not(all(target_arch = "x86_64", target_feature = "bmi2")))]
            rank_mult: RANK_BASE_MULT >> row,
            col_shift: col_inner_shift(col),
        };
        sq += 1;
    }
    meta
}

const fn build_col_reach_table() -> [[BitBoard; 128]; 81] {
    let mut table = [[BitBoard::EMPTY; 128]; 81];
    let mut sq = 0usize;
    while sq < 81 {
        let col = sq / 9;
        let row = sq % 9;
        let mut occ = 0usize;
        while occ < 128 {
            let mut bb = 0u128;
            // Up (decreasing row)
            let mut r = row;
            while r > 0 {
                r -= 1;
                bb |= 1u128 << (col * 9 + r);
                if r >= 1 && ((occ >> (r - 1)) & 1) != 0 {
                    break;
                }
            }
            // Down (increasing row)
            let mut r = row + 1;
            while r < 9 {
                bb |= 1u128 << (col * 9 + r);
                if r <= 7 && ((occ >> (r - 1)) & 1) != 0 {
                    break;
                }
                r += 1;
            }
            table[sq][occ] = BitBoard::from_u128(bb);
            occ += 1;
        }
        sq += 1;
    }
    table
}

const fn build_rank_reach_table() -> [[BitBoard; 128]; 81] {
    let mut table = [[BitBoard::EMPTY; 128]; 81];
    let mut sq = 0usize;
    while sq < 81 {
        let col = sq / 9;
        let row = sq % 9;
        let rank_mask = RANK_BASE_MASK << row;
        let rank_mult = RANK_BASE_MULT >> row;
        let mut sub = 0usize;
        while sub < 128 {
            // On BMI2, `_pext_u64(inner64, rank_mask)` extracts the 7 bits in ascending bit order,
            // which equals `sub` directly! Notice that for `RANK_BASE_MULT >> row`, bit `b` at
            // `9*b + row` maps to `57 + 9*b - 8*b = 57 + b`, so the Kindergarten index ALSO equals
            // `sub` identically!
            let mut inner64 = 0u64;
            let mut b = 0usize;
            while b < 7 {
                if ((sub >> b) & 1) != 0 {
                    inner64 |= 1u64 << (b * 9 + row);
                }
                b += 1;
            }
            let idx = ((inner64 & rank_mask).wrapping_mul(rank_mult) >> 57) as usize;
            assert!(idx == sub);

            let mut bb = 0u128;
            // Right (decreasing col)
            let mut c = col;
            while c > 0 {
                c -= 1;
                bb |= 1u128 << (c * 9 + row);
                if c >= 1 && c <= 7 && ((sub >> (c - 1)) & 1) != 0 {
                    break;
                }
            }
            // Left (increasing col)
            let mut c = col + 1;
            while c < 9 {
                bb |= 1u128 << (c * 9 + row);
                if c >= 1 && c <= 7 && ((sub >> (c - 1)) & 1) != 0 {
                    break;
                }
                c += 1;
            }
            table[sq][sub] = BitBoard::from_u128(bb);
            sub += 1;
        }
        sq += 1;
    }
    table
}

static ROOK_META: [RookMeta; 81] = build_rook_meta();
static COL_REACH_TABLE: [[BitBoard; 128]; 81] = build_col_reach_table();
static RANK_REACH_TABLE: [[BitBoard; 128]; 81] = build_rank_reach_table();

#[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
const fn bishop_inner_mask64(sq: usize) -> u64 {
    let col = (sq / 9) as i32;
    let row = (sq % 9) as i32;
    let dirs: [(i32, i32); 4] = [(-1, -1), (-1, 1), (1, -1), (1, 1)];
    let mut mask = 0u64;
    let mut d = 0usize;
    while d < 4 {
        let (dc, dr) = dirs[d];
        let mut c = col + dc;
        let mut r = row + dr;
        while c >= 1 && c <= 7 && r >= 1 && r <= 7 {
            mask |= 1u64 << (((c - 1) * 9 + r) as u32);
            c += dc;
            r += dr;
        }
        d += 1;
    }
    mask
}

#[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
const fn compute_bishop_pext_len() -> usize {
    let mut total = 0usize;
    let mut sq = 0usize;
    while sq < 81 {
        total += 1usize << bishop_inner_mask64(sq).count_ones();
        sq += 1;
    }
    total
}

#[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
const BISHOP_PEXT_LEN: usize = compute_bishop_pext_len();

#[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
const fn pdep_const(mut idx: usize, mut mask: u64) -> u64 {
    let mut res = 0u64;
    while mask != 0 {
        let lowest = mask & mask.wrapping_neg();
        if (idx & 1) != 0 {
            res |= lowest;
        }
        idx >>= 1;
        mask &= mask - 1;
    }
    res
}

#[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
const fn build_bishop_pext() -> ([BishopPextMeta; 81], [BitBoard; BISHOP_PEXT_LEN]) {
    let mut meta = [BishopPextMeta {
        mask64: 0,
        offset: 0,
    }; 81];
    let mut table = [BitBoard::EMPTY; BISHOP_PEXT_LEN];
    let dirs: [(i32, i32); 4] = [(-1, -1), (-1, 1), (1, -1), (1, 1)];

    let mut offset = 0usize;
    let mut sq = 0usize;
    while sq < 81 {
        let col = (sq / 9) as i32;
        let row = (sq % 9) as i32;
        let mask64 = bishop_inner_mask64(sq);
        let count = 1usize << mask64.count_ones();
        meta[sq] = BishopPextMeta {
            mask64,
            offset: offset as u32,
        };

        let mut idx = 0usize;
        while idx < count {
            let inner64 = pdep_const(idx, mask64);
            let mut bb = 0u128;
            let mut d = 0usize;
            while d < 4 {
                let (dc, dr) = dirs[d];
                let mut c = col + dc;
                let mut r = row + dr;
                while c >= 0 && c < 9 && r >= 0 && r < 9 {
                    bb |= 1u128 << ((c * 9 + r) as u32);
                    if c >= 1 && c <= 7 && r >= 1 && r <= 7 {
                        let bit = ((c - 1) * 9 + r) as u32;
                        if ((inner64 >> bit) & 1) != 0 {
                            break;
                        }
                    }
                    c += dc;
                    r += dr;
                }
                d += 1;
            }
            table[offset + idx] = BitBoard::from_u128(bb);
            idx += 1;
        }
        offset += count;
        sq += 1;
    }
    assert!(offset == BISHOP_PEXT_LEN);
    (meta, table)
}

#[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
static BISHOP_PEXT_DATA: ([BishopPextMeta; 81], [BitBoard; BISHOP_PEXT_LEN]) = build_bishop_pext();

#[inline(always)]
fn col_word(occupied: BitBoard, sq_idx: usize) -> u64 {
    let raw = occupied.u128();
    if sq_idx < 63 {
        raw as u64
    } else {
        (raw >> 64) as u64
    }
}

#[inline(always)]
pub fn fast_lance_reachable(occupied: BitBoard, color: Color, pos: Square) -> BitBoard {
    let sq_idx = pos.index();
    let m = unsafe {
        *LANCE_DATA
            .0
            .get_unchecked(color.index())
            .get_unchecked(sq_idx)
    };
    let word = col_word(occupied, sq_idx);
    let occ_idx = ((word >> m.shift) as usize) & (m.mask as usize);
    unsafe { *LANCE_DATA.1.get_unchecked(m.offset as usize + occ_idx) }
}

#[inline(always)]
pub fn fast_rook_reachable(occupied: BitBoard, pos: Square) -> BitBoard {
    let sq_idx = pos.index();
    let m = unsafe { *ROOK_META.get_unchecked(sq_idx) };
    let raw = occupied.u128();
    let inner64 = (raw >> 9) as u64;
    #[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
    let rank_idx = unsafe { core::arch::x86_64::_pext_u64(inner64, m.rank_mask) } as usize;
    #[cfg(not(all(target_arch = "x86_64", target_feature = "bmi2")))]
    let rank_idx = ((inner64 & m.rank_mask).wrapping_mul(m.rank_mult) >> 57) as usize;
    let word = if sq_idx < 63 {
        raw as u64
    } else {
        (raw >> 64) as u64
    };
    let col_idx = ((word >> m.col_shift) as usize) & 0x7F;
    unsafe {
        let r_bb = *RANK_REACH_TABLE
            .get_unchecked(sq_idx)
            .get_unchecked(rank_idx);
        let c_bb = *COL_REACH_TABLE.get_unchecked(sq_idx).get_unchecked(col_idx);
        r_bb | c_bb
    }
}

#[inline(always)]
pub fn fast_pro_rook_reachable(occupied: BitBoard, pos: Square) -> BitBoard {
    fast_rook_reachable(occupied, pos) | king_power(pos)
}

#[cfg(all(target_arch = "x86_64", target_feature = "bmi2"))]
#[inline(always)]
pub fn fast_bishop_reachable(occupied: BitBoard, pos: Square) -> BitBoard {
    let sq_idx = pos.index();
    let m = unsafe { *BISHOP_PEXT_DATA.0.get_unchecked(sq_idx) };
    let inner64 = (occupied.u128() >> 9) as u64;
    let idx = unsafe { core::arch::x86_64::_pext_u64(inner64, m.mask64) } as usize;
    unsafe { *BISHOP_PEXT_DATA.1.get_unchecked(m.offset as usize + idx) }
}

#[cfg(not(all(target_arch = "x86_64", target_feature = "bmi2")))]
#[inline(always)]
pub fn fast_bishop_reachable(occupied: BitBoard, pos: Square) -> BitBoard {
    super::generated_magics::bishop_reachable(occupied, pos)
}

#[inline(always)]
pub fn fast_pro_bishop_reachable(occupied: BitBoard, pos: Square) -> BitBoard {
    fast_bishop_reachable(occupied, pos) | king_power(pos)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::position::bitboard::{
        bishop_reachable_no_magic, lance_reachable_no_magic, rook_reachable_no_magic,
    };
    use rand::{rngs::StdRng, Rng, SeedableRng};

    #[test]
    fn fast_sliders_match_no_magic() {
        let mut rng = StdRng::seed_from_u64(20261205);
        for sq_idx in 0..81 {
            let pos = Square::from_index(sq_idx);
            for _ in 0..2000 {
                let mut occ = BitBoard::EMPTY;
                let prob = rng.gen_range(1..60);
                for s in Square::iter() {
                    if rng.gen_range(0..100) < prob {
                        occ.set(s);
                    }
                }
                for c in Color::iter() {
                    assert_eq!(
                        fast_lance_reachable(occ, c, pos),
                        lance_reachable_no_magic(occ, c, pos),
                        "lance mismatch at {:?} {:?}",
                        pos,
                        c
                    );
                }
                assert_eq!(
                    fast_rook_reachable(occ, pos),
                    rook_reachable_no_magic(occ, pos),
                    "rook mismatch at {:?}",
                    pos
                );
                assert_eq!(
                    fast_bishop_reachable(occ, pos),
                    bishop_reachable_no_magic(occ, pos),
                    "bishop mismatch at {:?}",
                    pos
                );
            }
        }
    }
}
