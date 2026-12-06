use crate::{
    piece::{Color, Kind, Kinds, KINDS, NUM_HAND_KIND},
    position::{
        advance::pinned,
        bitboard::{
            self, bishop_power, bishop_reachable_no_magic, diag_step_bb, diag_step_power,
            generated_magics, gold_power, gold_step_bb, king_power, king_step_bb,
            king_then_king_or_night_power, king_zone_bishop_power, king_zone_lance_power,
            king_zone_rook_power, knight_power, knight_step_bb, lance_power,
            lance_reachable_no_magic, lion_king_power, ordered_between, ortho_step_bb,
            ortho_step_power, pawn_advance_sq, pawn_power, pawn_step_bb, pro_bishop_power,
            pro_rook_power, reachable_core, rook_power, rook_reachable_no_magic, silver_power,
            silver_step_bb, KindBitBoard,
        },
        rule, BitBoard, Hands, Square,
    },
};

// ---------------------------------------------------------------------------
// Naive Coordinate Oracles (independent of production bit-tricks and tables)
// ---------------------------------------------------------------------------

fn bb_from_coords<I: IntoIterator<Item = (usize, usize)>>(coords: I) -> BitBoard {
    let mut bits = 0u128;
    for (col, row) in coords {
        assert!(col < 9 && row < 9);
        bits |= 1u128 << (col * 9 + row);
    }
    BitBoard::from_u128(bits)
}

fn naive_promotable(sq: Square, color: Color) -> bool {
    if color.is_black() {
        sq.row() <= 2
    } else {
        sq.row() >= 6
    }
}

fn naive_is_movable(color: Color, dest: Square, kind: Kind) -> bool {
    let row = dest.row();
    match (color, kind) {
        (Color::BLACK, Kind::Pawn | Kind::Lance) => row >= 1,
        (Color::BLACK, Kind::Knight) => row >= 2,
        (Color::WHITE, Kind::Pawn | Kind::Lance) => row <= 7,
        (Color::WHITE, Kind::Knight) => row <= 6,
        _ => true,
    }
}

fn naive_is_legal_move(
    color: Color,
    source: Square,
    dest: Square,
    kind: Kind,
    promote: bool,
) -> bool {
    if promote {
        assert!(kind.promote().is_some());
        naive_promotable(source, color) || naive_promotable(dest, color)
    } else {
        naive_is_movable(color, dest, kind)
    }
}

fn naive_is_legal_drop(color: Color, pos: Square, kind: Kind, pawn_mask: usize) -> bool {
    if kind == Kind::Pawn && ((pawn_mask >> pos.col()) & 1) != 0 {
        return false;
    }
    naive_is_movable(color, pos, kind)
}

fn naive_raycast(occupied: BitBoard, sq: Square, dirs: &[(isize, isize)]) -> BitBoard {
    let mut bits = 0u128;
    for &(dc, dr) in dirs {
        let mut c = sq.col() as isize + dc;
        let mut r = sq.row() as isize + dr;
        while (0..9).contains(&c) && (0..9).contains(&r) {
            let cur_idx = c as usize * 9 + r as usize;
            bits |= 1u128 << cur_idx;
            if (occupied.u128() >> cur_idx) & 1 != 0 {
                break;
            }
            c += dc;
            r += dr;
        }
    }
    BitBoard::from_u128(bits)
}

fn naive_steps(sq: Square, steps: &[(isize, isize)]) -> BitBoard {
    let mut bits = 0u128;
    for &(dc, dr) in steps {
        let c = sq.col() as isize + dc;
        let r = sq.row() as isize + dr;
        if (0..9).contains(&c) && (0..9).contains(&r) {
            bits |= 1u128 << (c as usize * 9 + r as usize);
        }
    }
    BitBoard::from_u128(bits)
}

const BISHOP_DIRS: [(isize, isize); 4] = [(-1, -1), (-1, 1), (1, -1), (1, 1)];
const ROOK_DIRS: [(isize, isize); 4] = [(-1, 0), (1, 0), (0, -1), (0, 1)];
const KING_STEPS: [(isize, isize); 8] = [
    (-1, -1),
    (-1, 0),
    (-1, 1),
    (0, -1),
    (0, 1),
    (1, -1),
    (1, 0),
    (1, 1),
];

fn naive_power(color: Color, sq: Square, kind: Kind) -> BitBoard {
    let fwd: isize = if color.is_black() { -1 } else { 1 };
    match kind {
        Kind::Pawn => naive_steps(sq, &[(0, fwd)]),
        Kind::Lance => naive_raycast(BitBoard::EMPTY, sq, &[(0, fwd)]),
        Kind::Knight => naive_steps(sq, &[(-1, 2 * fwd), (1, 2 * fwd)]),
        Kind::Silver => naive_steps(sq, &[(-1, fwd), (0, fwd), (1, fwd), (-1, -fwd), (1, -fwd)]),
        Kind::Gold | Kind::ProPawn | Kind::ProLance | Kind::ProKnight | Kind::ProSilver => {
            naive_steps(
                sq,
                &[(-1, fwd), (0, fwd), (1, fwd), (-1, 0), (1, 0), (0, -fwd)],
            )
        }
        Kind::Bishop => naive_raycast(BitBoard::EMPTY, sq, &BISHOP_DIRS),
        Kind::Rook => naive_raycast(BitBoard::EMPTY, sq, &ROOK_DIRS),
        Kind::King => naive_steps(sq, &KING_STEPS),
        Kind::ProBishop => {
            naive_raycast(BitBoard::EMPTY, sq, &BISHOP_DIRS) | naive_steps(sq, &KING_STEPS)
        }
        Kind::ProRook => {
            naive_raycast(BitBoard::EMPTY, sq, &ROOK_DIRS) | naive_steps(sq, &KING_STEPS)
        }
    }
}

fn naive_lion_king_power(sq: Square) -> BitBoard {
    let mut bits = 0u128;
    for dc in -2isize..=2 {
        for dr in -2isize..=2 {
            if dc.abs().max(dr.abs()) >= 1 {
                let c = sq.col() as isize + dc;
                let r = sq.row() as isize + dr;
                if (0..9).contains(&c) && (0..9).contains(&r) {
                    bits |= 1u128 << (c as usize * 9 + r as usize);
                }
            }
        }
    }
    BitBoard::from_u128(bits)
}

fn naive_between_vec(a: Square, b: Square) -> Vec<Square> {
    let ac = a.col() as isize;
    let ar = a.row() as isize;
    let bc = b.col() as isize;
    let br = b.row() as isize;
    let dc = bc - ac;
    let dr = br - ar;
    if dc == 0 && dr == 0 {
        return Vec::new();
    }
    if dc != 0 && dr != 0 && dc.abs() != dr.abs() {
        return Vec::new();
    }
    let sc = dc.signum();
    let sr = dr.signum();
    let steps = dc.abs().max(dr.abs());
    (1..steps)
        .map(|k| Square::new((ac + k * sc) as usize, (ar + k * sr) as usize))
        .collect()
}

fn naive_inner_ray_mask_and_endpoints(sq: Square, dirs: &[(isize, isize)]) -> (BitBoard, BitBoard) {
    let mut inner = 0u128;
    let mut endpoints = 0u128;
    for &(dc, dr) in dirs {
        let mut c = sq.col() as isize + dc;
        let mut r = sq.row() as isize + dr;
        let mut prev_idx: Option<usize> = None;
        while (0..9).contains(&c) && (0..9).contains(&r) {
            let cur_idx = c as usize * 9 + r as usize;
            if let Some(p) = prev_idx {
                inner |= 1u128 << p;
            }
            prev_idx = Some(cur_idx);
            c += dc;
            r += dr;
        }
        if let Some(last) = prev_idx {
            endpoints |= 1u128 << last;
        }
    }
    (BitBoard::from_u128(inner), BitBoard::from_u128(endpoints))
}

// ---------------------------------------------------------------------------
// 1. Square, BitBoard basic masks, ops, iterator, and rule predicates
// ---------------------------------------------------------------------------

#[test]
fn test_square_bijection_and_coords() {
    let mut seen = [false; 81];
    for col in 0..9 {
        for row in 0..9 {
            let sq = Square::new(col, row);
            let expected_idx = col * 9 + row;
            assert_eq!(sq.index(), expected_idx);
            assert_eq!(sq.col(), col);
            assert_eq!(sq.row(), row);
            assert_eq!(Square::from_index(expected_idx), sq);
            assert_eq!(sq.flipped(), Square::new(8 - col, 8 - row));
            assert_eq!(sq.parity(), (col + row) % 2 == 1);
            assert!(!seen[expected_idx]);
            seen[expected_idx] = true;
        }
    }
    assert!(seen.iter().all(|&v| v));

    for idx in 0..81 {
        let sq = Square::from_index(idx);
        assert_eq!(sq.index(), idx);
        assert_eq!(sq.col(), idx / 9);
        assert_eq!(sq.row(), idx % 9);
        assert_eq!(Square::new(sq.col(), sq.row()), sq);
    }

    let iterated: Vec<Square> = Square::iter().collect();
    assert_eq!(iterated.len(), 81);
    for (idx, sq) in iterated.into_iter().enumerate() {
        assert_eq!(sq, Square::from_index(idx));
    }
}

#[test]
fn test_bitboard_masks_ops_and_iterator() {
    assert_eq!(BitBoard::EMPTY.u128(), 0);
    assert_eq!(BitBoard::FULL.u128(), (1u128 << 81) - 1);
    assert_eq!(BitBoard::EMPTY.count_ones(), 0);
    assert_eq!(BitBoard::FULL.count_ones(), 81);
    assert!(BitBoard::EMPTY.is_empty());
    assert!(!BitBoard::FULL.is_empty());

    let rows = [
        BitBoard::ROW1,
        BitBoard::ROW2,
        BitBoard::ROW3,
        BitBoard::ROW4,
        BitBoard::ROW5,
        BitBoard::ROW6,
        BitBoard::ROW7,
        BitBoard::ROW8,
        BitBoard::ROW9,
    ];
    for (r, &row_bb) in rows.iter().enumerate() {
        let expected = bb_from_coords((0..9).map(|c| (c, r)));
        assert_eq!(row_bb, expected);
    }
    assert_eq!(BitBoard::UPPER, BitBoard::ROW1);
    assert_eq!(BitBoard::LOWER, BitBoard::ROW9);

    let cols = [
        BitBoard::COL1,
        BitBoard::COL2,
        BitBoard::COL3,
        BitBoard::COL4,
        BitBoard::COL5,
        BitBoard::COL6,
        BitBoard::COL7,
        BitBoard::COL8,
        BitBoard::COL9,
    ];
    for (c, &col_bb) in cols.iter().enumerate() {
        let expected = bb_from_coords((0..9).map(|r| (c, r)));
        assert_eq!(col_bb, expected);
    }

    let expected_black_promo = bb_from_coords((0..9).flat_map(|c| (0..=2).map(move |r| (c, r))));
    let expected_white_promo = bb_from_coords((0..9).flat_map(|c| (6..=8).map(move |r| (c, r))));
    assert_eq!(BitBoard::BLACK_PROMOTABLE, expected_black_promo);
    assert_eq!(BitBoard::WHITE_PROMOTABLE, expected_white_promo);

    let expected_outer = bb_from_coords(
        (0..9)
            .flat_map(|c| (0..9).map(move |r| (c, r)))
            .filter(|&(c, r)| c == 0 || c == 8 || r == 0 || r == 8),
    );
    let expected_inner = bb_from_coords(
        (0..9)
            .flat_map(|c| (0..9).map(move |r| (c, r)))
            .filter(|&(c, r)| (1..=7).contains(&c) && (1..=7).contains(&r)),
    );
    assert_eq!(BitBoard::OUTER, expected_outer);
    assert_eq!(BitBoard::INNER, expected_inner);

    // Singletons: set, contains, singleton, count_ones, unset, Iterator
    for idx in 0..81 {
        let sq = Square::from_index(idx);
        let mut bb = BitBoard::EMPTY;
        bb.set(sq);
        assert_eq!(bb.singleton(), sq);
        assert_eq!(bb.count_ones(), 1);
        for other_idx in 0..81 {
            assert_eq!(bb.contains(Square::from_index(other_idx)), other_idx == idx);
        }
        assert_eq!(bb.collect::<Vec<_>>(), vec![sq]);
        bb.unset(sq);
        assert_eq!(bb, BitBoard::EMPTY);
    }

    // All 81 x 81 pairs: set, contains, and_not, count_ones, ascending Iterator
    for a_idx in 0..81 {
        let a = Square::from_index(a_idx);
        let bb_a = BitBoard::EMPTY.with(a);
        for b_idx in 0..81 {
            let b = Square::from_index(b_idx);
            let bb_b = BitBoard::EMPTY.with(b);
            let mut bb = BitBoard::EMPTY;
            bb.set(a);
            bb.set(b);

            let expected_bits = (1u128 << a_idx) | (1u128 << b_idx);
            assert_eq!(bb.u128(), expected_bits);
            assert_eq!(bb.count_ones(), expected_bits.count_ones());

            let expected_vec = if a_idx == b_idx {
                vec![a]
            } else if a_idx < b_idx {
                vec![a, b]
            } else {
                vec![b, a]
            };
            assert_eq!(bb.collect::<Vec<_>>(), expected_vec);

            let after_and_not = bb.and_not(bb_b);
            assert_eq!(
                after_and_not,
                if a_idx == b_idx {
                    BitBoard::EMPTY
                } else {
                    bb_a
                }
            );
            let mut bb_unset = bb;
            bb_unset.unset(b);
            assert_eq!(bb_unset, after_and_not);
        }
    }

    // All 2^16 patterns across 5 overlapping 16-bit windows covering bits 0..81
    for shift in [0usize, 16, 32, 48, 65] {
        for pat in 0u32..(1 << 16) {
            let raw = (pat as u128) << shift;
            let bb = BitBoard::from_u128(raw);
            assert_eq!(bb.count_ones(), pat.count_ones());

            let collected: Vec<Square> = bb.collect();
            assert_eq!(collected.len(), pat.count_ones() as usize);
            let mut prev: Option<usize> = None;
            let mut reconstructed = 0u128;
            for sq in collected {
                let idx = sq.index();
                assert!(bb.contains(sq));
                if let Some(p) = prev {
                    assert!(p < idx, "iterator not strictly ascending");
                }
                prev = Some(idx);
                reconstructed |= 1u128 << idx;
            }
            assert_eq!(reconstructed, raw);
        }
    }

    // BitBoard::FULL iterator
    let full_squares: Vec<Square> = BitBoard::FULL.collect();
    assert_eq!(full_squares, Square::iter().collect::<Vec<_>>());
}

#[test]
fn test_rule_predicates_exhaustive() {
    for color in Color::iter() {
        for sq in Square::iter() {
            assert_eq!(rule::promotable(sq, color), naive_promotable(sq, color));
            for kind in Kind::iter() {
                assert_eq!(
                    rule::is_movable(color, sq, kind),
                    naive_is_movable(color, sq, kind)
                );
            }
        }
    }

    // is_legal_move: all color x source x dest x kind x promote (valid promote combos)
    for color in Color::iter() {
        for source in Square::iter() {
            for dest in Square::iter() {
                for kind in Kind::iter() {
                    assert_eq!(
                        rule::is_legal_move(color, source, dest, kind, false),
                        naive_is_legal_move(color, source, dest, kind, false)
                    );
                    if kind.promote().is_some() {
                        assert_eq!(
                            rule::is_legal_move(color, source, dest, kind, true),
                            naive_is_legal_move(color, source, dest, kind, true)
                        );
                    }
                }
            }
        }
    }

    // is_legal_drop & filter_drop_kinds: all color x pos x kind x 2^9 pawn_mask + all 128 hand masks
    for color in Color::iter() {
        for pos in Square::iter() {
            for hand_bits in 0usize..128 {
                let hand = Kinds::new(hand_bits);
                for allow_pawn in [false, true] {
                    let got: Vec<Kind> =
                        rule::filter_drop_kinds(hand, color, pos, allow_pawn).collect();
                    let want: Vec<Kind> = hand
                        .filter(|&k| {
                            (k != Kind::Pawn || allow_pawn) && naive_is_movable(color, pos, k)
                        })
                        .collect();
                    assert_eq!(got, want);
                }
            }
            for kind in Kind::iter() {
                for pawn_mask in 0..(1usize << 9) {
                    assert_eq!(
                        rule::is_legal_drop(color, pos, kind, pawn_mask),
                        naive_is_legal_drop(color, pos, kind, pawn_mask)
                    );
                }
                assert_eq!(
                    rule::movable_dest_mask(color, kind).contains(pos),
                    naive_is_movable(color, pos, kind)
                );
            }
            assert_eq!(
                rule::promotable_mask(color).contains(pos),
                naive_promotable(pos, color)
            );
        }
    }

    // Exhaustive verification of SWAR `col_mask_bb` over all 2^9 = 512 column combinations
    // across single-row, multi-row, and full-column populations
    for col_bits in 0u16..512 {
        for &col_pattern in &[0b000000001u128, 0b100000000, 0b101010101, 0b111111111] {
            let mut input = 0u128;
            let mut expected = 0u128;
            for col in 0..9 {
                if (col_bits >> col) & 1 != 0 {
                    input |= col_pattern << (col * 9);
                    expected |= 0x1FFu128 << (col * 9);
                }
            }
            assert_eq!(
                BitBoard::from_u128(input).col_mask_bb(),
                BitBoard::from_u128(expected)
            );
        }
    }
}

// ---------------------------------------------------------------------------
// 2. KindBitBoard all 15 states + Hands::kinds all 128 subsets
// ---------------------------------------------------------------------------

fn is_promoted_or_king(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::King
            | Kind::ProPawn
            | Kind::ProLance
            | Kind::ProKnight
            | Kind::ProSilver
            | Kind::ProBishop
            | Kind::ProRook
    )
}

fn is_goldish(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::Gold | Kind::ProPawn | Kind::ProLance | Kind::ProKnight | Kind::ProSilver
    )
}

fn is_pawn_silver_goldish(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::Pawn
            | Kind::Silver
            | Kind::Gold
            | Kind::ProPawn
            | Kind::ProLance
            | Kind::ProKnight
            | Kind::ProSilver
    )
}

fn is_bishopish(kind: Kind) -> bool {
    matches!(kind, Kind::Bishop | Kind::ProBishop)
}

fn is_rookish(kind: Kind) -> bool {
    matches!(kind, Kind::Rook | Kind::ProRook)
}

#[test]
fn test_kind_bitboard_all_15_states_per_square() {
    let states: Vec<Option<Kind>> = std::iter::once(None)
        .chain(Kind::iter().map(Some))
        .collect();
    assert_eq!(states.len(), 15);

    // Every square x every 15 states
    for sq in Square::iter() {
        let sq_bb = BitBoard::EMPTY.with(sq);
        for &state in &states {
            let mut kbb = KindBitBoard::default();
            if let Some(k) = state {
                kbb.set(sq, k);
            }

            assert_eq!(kbb.get(sq), state);
            if let Some(k) = state {
                assert_eq!(kbb.must_get(sq), k);
            }
            for other in Square::iter() {
                if other != sq {
                    assert_eq!(kbb.get(other), None);
                }
            }

            for k2 in Kind::iter() {
                assert_eq!(
                    kbb.bitboard(k2),
                    if state == Some(k2) {
                        sq_bb
                    } else {
                        BitBoard::EMPTY
                    }
                );
            }

            assert_eq!(
                kbb.occupied(),
                if state.is_some() {
                    sq_bb
                } else {
                    BitBoard::EMPTY
                }
            );
            assert_eq!(
                kbb.promote_layer(),
                if state.is_some_and(is_promoted_or_king) {
                    sq_bb
                } else {
                    BitBoard::EMPTY
                }
            );
            assert_eq!(
                kbb.goldish(),
                if state.is_some_and(is_goldish) {
                    sq_bb
                } else {
                    BitBoard::EMPTY
                }
            );
            assert_eq!(
                kbb.pawn_silver_goldish(),
                if state.is_some_and(is_pawn_silver_goldish) {
                    sq_bb
                } else {
                    BitBoard::EMPTY
                }
            );
            assert_eq!(
                kbb.bishopish(),
                if state.is_some_and(is_bishopish) {
                    sq_bb
                } else {
                    BitBoard::EMPTY
                }
            );
            assert_eq!(
                kbb.rookish(),
                if state.is_some_and(is_rookish) {
                    sq_bb
                } else {
                    BitBoard::EMPTY
                }
            );

            if let Some(k) = state {
                let mut cleared = kbb.clone();
                cleared.unset(sq, k);
                assert_eq!(cleared, KindBitBoard::default());
            }
        }
    }

    // Exhaustive 14 x 14 change_kind transitions at low/boundary/high bit indices
    for sq_idx in [0usize, 1, 8, 63, 64, 80] {
        let sq = Square::from_index(sq_idx);
        for old in Kind::iter() {
            for new in Kind::iter() {
                let mut kbb = KindBitBoard::default();
                kbb.set(sq, old);
                kbb.change_kind(sq, old, new);

                let mut expected = KindBitBoard::default();
                expected.set(sq, new);
                assert_eq!(kbb, expected);
            }
        }
    }

    // Simultaneous 15-state population across squares spanning both u64 halves (0..15 and 60..75)
    for base in [0usize, 60] {
        let mut kbb = KindBitBoard::default();
        for (offset, &state) in states.iter().enumerate() {
            if let Some(k) = state {
                kbb.set(Square::from_index(base + offset), k);
            }
        }

        let mut exp_occ = BitBoard::EMPTY;
        let mut exp_promote = BitBoard::EMPTY;
        let mut exp_goldish = BitBoard::EMPTY;
        let mut exp_psg = BitBoard::EMPTY;
        let mut exp_bishopish = BitBoard::EMPTY;
        let mut exp_rookish = BitBoard::EMPTY;

        for (offset, &state) in states.iter().enumerate() {
            let sq = Square::from_index(base + offset);
            assert_eq!(kbb.get(sq), state);
            if let Some(k) = state {
                assert_eq!(kbb.must_get(sq), k);
                exp_occ.set(sq);
                if is_promoted_or_king(k) {
                    exp_promote.set(sq);
                }
                if is_goldish(k) {
                    exp_goldish.set(sq);
                }
                if is_pawn_silver_goldish(k) {
                    exp_psg.set(sq);
                }
                if is_bishopish(k) {
                    exp_bishopish.set(sq);
                }
                if is_rookish(k) {
                    exp_rookish.set(sq);
                }
            }
        }

        assert_eq!(kbb.occupied(), exp_occ);
        assert_eq!(kbb.promote_layer(), exp_promote);
        assert_eq!(kbb.goldish(), exp_goldish);
        assert_eq!(kbb.pawn_silver_goldish(), exp_psg);
        assert_eq!(kbb.bishopish(), exp_bishopish);
        assert_eq!(kbb.rookish(), exp_rookish);

        for k in Kind::iter() {
            let mut exp_k = BitBoard::EMPTY;
            for (offset, &state) in states.iter().enumerate() {
                if state == Some(k) {
                    exp_k.set(Square::from_index(base + offset));
                }
            }
            assert_eq!(kbb.bitboard(k), exp_k);
        }
    }
}

#[test]
fn test_hands_kinds_all_128_patterns() {
    for color in Color::iter() {
        for mask in 0u8..(1u8 << NUM_HAND_KIND) {
            let mut expected = Vec::new();
            let mut h_single = Hands::default();
            let mut h_max_and_opp = Hands::default();

            for (i, &kind) in KINDS[..NUM_HAND_KIND].iter().enumerate() {
                h_max_and_opp.add_n(color.opposite(), kind, kind.max_count() as usize);
                if (mask >> i) & 1 != 0 {
                    expected.push(kind);
                    h_single.add(color, kind);
                    h_max_and_opp.add_n(color, kind, kind.max_count() as usize);
                }
            }

            for hands in [h_single, h_max_and_opp] {
                let got: Vec<Kind> = hands.kinds(color).collect();
                assert_eq!(got, expected);
                for win in got.windows(2) {
                    assert!(win[0].index() < win[1].index());
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 3. power functions exhaustive
// ---------------------------------------------------------------------------

#[test]
fn test_power_functions_exhaustive() {
    for color in Color::iter() {
        for sq in Square::iter() {
            for kind in Kind::iter() {
                assert_eq!(
                    bitboard::power(color, sq, kind),
                    naive_power(color, sq, kind),
                    "power({color:?}, {sq:?}, {kind:?})"
                );
            }

            assert_eq!(
                pawn_power(color, sq),
                naive_power(color, sq, Kind::Pawn),
                "pawn_power({color:?}, {sq:?})"
            );
            assert_eq!(
                knight_power(color, sq),
                naive_power(color, sq, Kind::Knight),
                "knight_power({color:?}, {sq:?})"
            );
            assert_eq!(
                silver_power(color, sq),
                naive_power(color, sq, Kind::Silver),
                "silver_power({color:?}, {sq:?})"
            );
            assert_eq!(
                gold_power(color, sq),
                naive_power(color, sq, Kind::Gold),
                "gold_power({color:?}, {sq:?})"
            );
            assert_eq!(
                lance_power(color, sq),
                naive_power(color, sq, Kind::Lance),
                "lance_power({color:?}, {sq:?})"
            );

            let mut expected_ktkn = BitBoard::EMPTY;
            let mut expected_kzl = BitBoard::EMPTY;
            for step1 in naive_steps(sq, &KING_STEPS) {
                expected_ktkn |= naive_steps(step1, &KING_STEPS);
                expected_ktkn |= naive_power(color, step1, Kind::Knight);
                expected_kzl |= naive_power(color, step1, Kind::Lance);
            }
            assert_eq!(
                king_then_king_or_night_power(color, sq),
                expected_ktkn,
                "king_then_king_or_night_power({color:?}, {sq:?})"
            );
            assert_eq!(
                king_zone_lance_power(color, sq),
                expected_kzl,
                "king_zone_lance_power({color:?}, {sq:?})"
            );
        }
    }

    for sq in Square::iter() {
        assert_eq!(king_power(sq), naive_power(Color::BLACK, sq, Kind::King));
        assert_eq!(
            bishop_power(sq),
            naive_power(Color::BLACK, sq, Kind::Bishop)
        );
        assert_eq!(rook_power(sq), naive_power(Color::BLACK, sq, Kind::Rook));
        assert_eq!(
            pro_bishop_power(sq),
            naive_power(Color::BLACK, sq, Kind::ProBishop)
        );
        assert_eq!(
            pro_rook_power(sq),
            naive_power(Color::BLACK, sq, Kind::ProRook)
        );
        assert_eq!(lion_king_power(sq), naive_lion_king_power(sq));

        let mut expected_kzb = BitBoard::EMPTY;
        let mut expected_kzr = BitBoard::EMPTY;
        for step1 in naive_steps(sq, &KING_STEPS) {
            expected_kzb |= naive_power(Color::BLACK, step1, Kind::Bishop);
            expected_kzr |= naive_power(Color::BLACK, step1, Kind::Rook);
        }
        assert_eq!(king_zone_bishop_power(sq), expected_kzb);
        assert_eq!(king_zone_rook_power(sq), expected_kzr);
        assert_eq!(
            ortho_step_power(sq),
            naive_steps(sq, &[(-1, 0), (0, -1), (0, 1), (1, 0)])
        );
        assert_eq!(
            diag_step_power(sq),
            naive_steps(sq, &[(-1, -1), (-1, 1), (1, -1), (1, 1)])
        );

        let single = BitBoard::EMPTY.with(sq);
        assert!(single.is_singleton());
        assert_eq!(single.first_sq(), Some(sq));
        assert_eq!(ortho_step_bb(single), ortho_step_power(sq));
        assert_eq!(diag_step_bb(single), diag_step_power(sq));
        assert_eq!(king_step_bb(single), king_power(sq));
        for color in Color::iter() {
            assert_eq!(pawn_step_bb(color, single), pawn_power(color, sq));
            assert_eq!(knight_step_bb(color, single), knight_power(color, sq));
            assert_eq!(silver_step_bb(color, single), silver_power(color, sq));
            assert_eq!(gold_step_bb(color, single), gold_power(color, sq));
            let p_pow = pawn_power(color, sq);
            if let Some(expected_dst) = p_pow.first_sq() {
                assert_eq!(pawn_advance_sq(color, sq), expected_dst);
            } else {
                assert_eq!(pawn_advance_sq(color, sq), sq);
            }
        }
    }

    assert!(!BitBoard::EMPTY.is_singleton());
    assert_eq!(BitBoard::EMPTY.first_sq(), None);

    // Exhaustive all-pairs linearity check for bulk SWAR step functions (81 x 81 = 6,561 pairs)
    for a in Square::iter() {
        for b in Square::iter() {
            let pair = BitBoard::EMPTY.with(a).with(b);
            assert_eq!(pair.is_singleton(), a == b);
            assert_eq!(
                pair.first_sq(),
                Some(if a.index() <= b.index() { a } else { b })
            );
            assert_eq!(
                ortho_step_bb(pair),
                ortho_step_power(a) | ortho_step_power(b)
            );
            assert_eq!(diag_step_bb(pair), diag_step_power(a) | diag_step_power(b));
            assert_eq!(king_step_bb(pair), king_power(a) | king_power(b));
            for color in Color::iter() {
                assert_eq!(
                    pawn_step_bb(color, pair),
                    pawn_power(color, a) | pawn_power(color, b)
                );
                assert_eq!(
                    knight_step_bb(color, pair),
                    knight_power(color, a) | knight_power(color, b)
                );
                assert_eq!(
                    silver_step_bb(color, pair),
                    silver_power(color, a) | silver_power(color, b)
                );
                assert_eq!(
                    gold_step_bb(color, pair),
                    gold_power(color, a) | gold_power(color, b)
                );
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 4. between tables exhaustive (81 x 81 = 6,561)
// ---------------------------------------------------------------------------

#[test]
fn test_between_tables_exhaustive() {
    for a in Square::iter() {
        for b in Square::iter() {
            let pts = naive_between_vec(a, b);
            let mut pts_bb = BitBoard::EMPTY;
            for &p in &pts {
                pts_bb.set(p);
            }

            assert_eq!(BitBoard::between(a, b), pts_bb, "between({a:?}, {b:?})");

            let expected_ray = if a != b
                && (a.col() == b.col()
                    || a.row() == b.row()
                    || (a.col() as isize - b.col() as isize).abs()
                        == (a.row() as isize - b.row() as isize).abs())
            {
                let dc = (b.col() as isize - a.col() as isize).signum();
                let dr = (b.row() as isize - a.row() as isize).signum();
                naive_raycast(BitBoard::EMPTY, a, &[(dc, dr)])
            } else {
                BitBoard::EMPTY
            };
            assert_eq!(
                BitBoard::ray_from(a, b),
                expected_ray,
                "ray_from({a:?}, {b:?})"
            );

            let same_ortho = a.col() == b.col() || a.row() == b.row();
            let same_diag = a != b
                && (a.col() as isize - b.col() as isize).abs()
                    == (a.row() as isize - b.row() as isize).abs();

            assert_eq!(
                pinned::rook_between_for_test(a, b),
                if same_ortho { pts_bb } else { BitBoard::EMPTY },
                "rook_between({a:?}, {b:?})"
            );
            assert_eq!(
                pinned::bishop_between_for_test(a, b),
                if same_diag { pts_bb } else { BitBoard::EMPTY },
                "bishop_between({a:?}, {b:?})"
            );

            let iter_pts: Vec<Square> = ordered_between(a, b).collect();
            assert_eq!(iter_pts, pts, "ordered_between({a:?}, {b:?})");
        }
    }
}

// ---------------------------------------------------------------------------
// 5. Magic Bitboard & reachable exhaustive verification
// ---------------------------------------------------------------------------

#[test]
fn test_lance_reachable_exhaustive() {
    for color in Color::iter() {
        let dir = if color.is_black() {
            [(0isize, -1isize)]
        } else {
            [(0isize, 1isize)]
        };
        for sq in Square::iter() {
            let (inner, endpoints) = naive_inner_ray_mask_and_endpoints(sq, &dir);
            let outside_all = BitBoard::FULL.and_not(inner);
            let off_ray = BitBoard::FULL.and_not(inner | endpoints);

            #[cfg(not(feature = "gen-magic"))]
            {
                let (l0_full, l1_full, _, _, _) = generated_magics::magic_masks_for_test(sq);
                let magic_full = if color.is_black() { l0_full } else { l1_full };
                assert_eq!(magic_full.and_not(inner), BitBoard::EMPTY);
            }

            for sub in inner.subsets() {
                let expected = naive_raycast(sub, sq, &dir);
                for occ in [sub, sub | outside_all, sub | endpoints, sub | off_ray] {
                    assert_eq!(
                        generated_magics::lance_reachable(occ, color, sq),
                        expected,
                        "generated lance({color:?}, {sq:?})"
                    );
                    assert_eq!(
                        lance_reachable_no_magic(occ, color, sq),
                        expected,
                        "no_magic lance({color:?}, {sq:?})"
                    );
                    assert_eq!(
                        reachable_core(occ, color, sq, Kind::Lance),
                        expected,
                        "reachable_core lance({color:?}, {sq:?})"
                    );
                }
            }
        }
    }
}

#[test]
fn test_bishop_reachable_exhaustive() {
    for sq in Square::iter() {
        let (inner, endpoints) = naive_inner_ray_mask_and_endpoints(sq, &BISHOP_DIRS);
        let outside_all = BitBoard::FULL.and_not(inner);
        let off_ray = BitBoard::FULL.and_not(inner | endpoints);
        let king_bb = naive_steps(sq, &KING_STEPS);

        #[cfg(not(feature = "gen-magic"))]
        {
            let (_, _, bishop_full, _, magic_king) = generated_magics::magic_masks_for_test(sq);
            assert_eq!(bishop_full.and_not(inner), BitBoard::EMPTY);
            assert_eq!(magic_king, king_bb);
        }

        for sub in inner.subsets() {
            let expected = naive_raycast(sub, sq, &BISHOP_DIRS);
            let expected_pro = expected | king_bb;
            for occ in [sub, sub | outside_all, sub | endpoints, sub | off_ray] {
                assert_eq!(
                    generated_magics::bishop_reachable(occ, sq),
                    expected,
                    "generated bishop({sq:?})"
                );
                assert_eq!(
                    bishop_reachable_no_magic(occ, sq),
                    expected,
                    "no_magic bishop({sq:?})"
                );
                assert_eq!(
                    generated_magics::pro_bishop_reachable(occ, sq),
                    expected_pro,
                    "generated pro_bishop({sq:?})"
                );
                assert_eq!(
                    reachable_core(occ, Color::BLACK, sq, Kind::Bishop),
                    expected
                );
                assert_eq!(
                    reachable_core(occ, Color::BLACK, sq, Kind::ProBishop),
                    expected_pro
                );
            }
        }

        // All 2^|endpoints| endpoint combinations with representative inner subsets
        let alt_even =
            BitBoard::from_u128(inner.u128() & 0x5555_5555_5555_5555_5555_5555_5555_5555u128);
        for ep in endpoints.subsets() {
            for base in [BitBoard::EMPTY, inner, alt_even] {
                let expected = naive_raycast(base, sq, &BISHOP_DIRS);
                let expected_pro = expected | king_bb;
                for occ in [base | ep, base | ep | off_ray] {
                    assert_eq!(generated_magics::bishop_reachable(occ, sq), expected);
                    assert_eq!(bishop_reachable_no_magic(occ, sq), expected);
                    assert_eq!(
                        generated_magics::pro_bishop_reachable(occ, sq),
                        expected_pro
                    );
                    assert_eq!(
                        reachable_core(occ, Color::BLACK, sq, Kind::Bishop),
                        expected
                    );
                    assert_eq!(
                        reachable_core(occ, Color::BLACK, sq, Kind::ProBishop),
                        expected_pro
                    );
                }
            }
        }
    }
}

#[test]
fn test_rook_reachable_exhaustive() {
    for sq in Square::iter() {
        let (inner, endpoints) = naive_inner_ray_mask_and_endpoints(sq, &ROOK_DIRS);
        let outside_all = BitBoard::FULL.and_not(inner);
        let off_ray = BitBoard::FULL.and_not(inner | endpoints);
        let king_bb = naive_steps(sq, &KING_STEPS);

        #[cfg(not(feature = "gen-magic"))]
        {
            let (_, _, _, rook_full, magic_king) = generated_magics::magic_masks_for_test(sq);
            assert_eq!(rook_full.and_not(inner), BitBoard::EMPTY);
            assert_eq!(magic_king, king_bb);
        }

        for sub in inner.subsets() {
            let expected = naive_raycast(sub, sq, &ROOK_DIRS);
            let expected_pro = expected | king_bb;
            for occ in [sub, sub | outside_all, sub | endpoints, sub | off_ray] {
                assert_eq!(
                    generated_magics::rook_reachable(occ, sq),
                    expected,
                    "generated rook({sq:?})"
                );
                assert_eq!(
                    rook_reachable_no_magic(occ, sq),
                    expected,
                    "no_magic rook({sq:?})"
                );
                assert_eq!(
                    generated_magics::pro_rook_reachable(occ, sq),
                    expected_pro,
                    "generated pro_rook({sq:?})"
                );
                assert_eq!(reachable_core(occ, Color::BLACK, sq, Kind::Rook), expected);
                assert_eq!(
                    reachable_core(occ, Color::BLACK, sq, Kind::ProRook),
                    expected_pro
                );
            }
        }

        // All 2^|endpoints| endpoint combinations with representative inner subsets
        let alt_even =
            BitBoard::from_u128(inner.u128() & 0x5555_5555_5555_5555_5555_5555_5555_5555u128);
        for ep in endpoints.subsets() {
            for base in [BitBoard::EMPTY, inner, alt_even] {
                let expected = naive_raycast(base, sq, &ROOK_DIRS);
                let expected_pro = expected | king_bb;
                for occ in [base | ep, base | ep | off_ray] {
                    assert_eq!(generated_magics::rook_reachable(occ, sq), expected);
                    assert_eq!(rook_reachable_no_magic(occ, sq), expected);
                    assert_eq!(generated_magics::pro_rook_reachable(occ, sq), expected_pro);
                    assert_eq!(reachable_core(occ, Color::BLACK, sq, Kind::Rook), expected);
                    assert_eq!(
                        reachable_core(occ, Color::BLACK, sq, Kind::ProRook),
                        expected_pro
                    );
                }
            }
        }
    }
}

#[test]
fn test_mkey_swar_and_futsuu_primitives_exhaustive() {
    use crate::futsuu::types::MKey;
    use crate::position::advance::attack_prevent::{attacker, has_evasion};
    use crate::position::advance::black_kernel::MoveSink;
    use crate::position::advance::evasion_kernel::gen_evasions;
    use crate::position::advance::AdvanceResult;
    use crate::position::position::PositionAux;
    use crate::sfen;
    use rand::{rngs::StdRng, Rng, SeedableRng};

    // 1. Exhaustive single-kind and non-hand-kind MKey operations
    for k in KINDS {
        for v in 0u8..=20 {
            let m = MKey::EMPTY.with_kind_count(k, v);
            for q in KINDS {
                let expected = if k.is_hand_piece() && q == k { v } else { 0 };
                assert_eq!(m.kind_count(q), expected);
            }
            let inc = m.inc_kind(k);
            let dec = m.dec_kind(k);
            if k.is_hand_piece() {
                assert_eq!(inc.kind_count(k), v + 1);
                assert_eq!(dec.kind_count(k), v.saturating_sub(1));
            } else {
                assert_eq!(inc, MKey::EMPTY);
                assert_eq!(dec, MKey::EMPTY);
            }
        }
    }

    // 2. Randomized multi-lane SWAR equivalence (`ge_all`, `max`, `min`, `with_kind_count`, `inc_kind`, `dec_kind`)
    let mut rng = StdRng::seed_from_u64(0x5eed_cafe_1234_5678);
    for _ in 0..5_000 {
        let mut a_arr = [0u8; NUM_HAND_KIND];
        let mut b_arr = [0u8; NUM_HAND_KIND];
        for i in 0..NUM_HAND_KIND {
            a_arr[i] = rng.gen_range(0..=18);
            b_arr[i] = rng.gen_range(0..=18);
        }
        let a = MKey::new(
            a_arr[0], a_arr[1], a_arr[2], a_arr[3], a_arr[4], a_arr[5], a_arr[6],
        );
        let b = MKey::new(
            b_arr[0], b_arr[1], b_arr[2], b_arr[3], b_arr[4], b_arr[5], b_arr[6],
        );
        assert_eq!(a.ge_all(b), (0..NUM_HAND_KIND).all(|i| a_arr[i] >= b_arr[i]));
        assert_eq!(b.ge_all(a), (0..NUM_HAND_KIND).all(|i| b_arr[i] >= a_arr[i]));
        assert_eq!(a.is_empty(), a_arr.iter().all(|&x| x == 0));

        let mx = a.max(b);
        let mn = a.min(b);
        for (i, &k) in KINDS[..NUM_HAND_KIND].iter().enumerate() {
            assert_eq!(a.kind_count(k), a_arr[i]);
            assert_eq!(mx.kind_count(k), a_arr[i].max(b_arr[i]));
            assert_eq!(mn.kind_count(k), a_arr[i].min(b_arr[i]));

            let nv = rng.gen_range(0..=18);
            let upd = a.with_kind_count(k, nv);
            for (j, &qk) in KINDS[..NUM_HAND_KIND].iter().enumerate() {
                assert_eq!(upd.kind_count(qk), if i == j { nv } else { a_arr[j] });
            }
            assert_eq!(a.inc_kind(k).kind_count(k), a_arr[i] + 1);
            assert_eq!(a.dec_kind(k).kind_count(k), a_arr[i].saturating_sub(1));
        }
    }

    // 3. `after_black_drop_for_white` and `has_evasion` parity with `gen_evasions`
    struct CountSink(usize);
    impl MoveSink for CountSink {
        fn emit_drop(&mut self, _: Square, _: Kind) -> AdvanceResult<()> {
            self.0 += 1;
            Ok(())
        }
        fn emit_move(&mut self, _: Square, _: Kind, _: Square, _: bool) -> AdvanceResult<()> {
            self.0 += 1;
            Ok(())
        }
    }

    let sample_sfens = [
        "7gk/7pp/9/8R/9/9/9/9/8K b P 1",
        "8k/9/8G/9/9/9/9/9/8K b P 1",
        "7nk/9/7G1/9/9/9/9/9/8K b P 1",
        "4k4/9/4G4/9/9/9/9/9/4K4 b P 1",
    ];
    for sfen_str in sample_sfens {
        let pos: PositionAux = sfen::decode_position(sfen_str).unwrap();
        for sq in Square::iter() {
            if pos.get(sq).is_some() {
                continue;
            }
            let after = pos.after_black_drop_for_white(sq, Kind::Pawn);
            assert_eq!(after.turn(), Color::WHITE);
            assert_eq!(after.get(sq), Some((Color::BLACK, Kind::Pawn)));
            for other in Square::iter() {
                if other != sq {
                    assert_eq!(after.get(other), pos.get(other));
                }
            }
            if let Some(att) = attacker(&after, Color::WHITE, false) {
                for ret_chk in [false, true] {
                    let mut cnt = CountSink(0);
                    gen_evasions(&after, att, ret_chk, &mut cnt).unwrap();
                    assert_eq!(has_evasion(&after, att, ret_chk), cnt.0 > 0);
                }
            }
        }
    }
}
