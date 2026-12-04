//! End-to-end differential & invariant verification for Black check generation:
//! 1. Verifies Layer 3 `PositionAux` invariants across curated edge cases and
//!    thousands of random single-king, dual-king, and stone-bearing positions.
//! 2. Verifies exact soundness, completeness, hint accuracy, and no-duplicates
//!    of `advance_aux` against an independent brute-force Rust reference oracle.
//! 3. Streams positions into the compiled Lean 4 executable (`lake exe fmrs`)
//!    to cross-check `PositionAux` + `black_kernel.rs` against both
//!    `Fmrs.Spec.allLegalChecks` and `Fmrs.Generated.gen_black_checks`.

use std::collections::HashSet;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use fmrs_core::piece::{Color, Kind, KINDS, NUM_HAND_KIND};
use fmrs_core::position::advance::advance::advance_aux;
use fmrs_core::position::position::PositionAux;
use fmrs_core::position::{checked, AdvanceOptions, BitBoard, Movement, Position, Square};
use fmrs_core::sfen;
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};

fn assert_position_aux_invariants(pos: &PositionAux) {
    let stone_bb = pos.stone().unwrap_or(BitBoard::EMPTY);
    let mut exp_occ = stone_bb;
    let mut exp_black = BitBoard::EMPTY;
    let mut exp_white = BitBoard::EMPTY;

    for sq in Square::iter() {
        let cell = pos.get(sq);
        if stone_bb.contains(sq) {
            assert_eq!(cell, None, "stone square must report None in get()");
            assert_eq!(pos.core().get(sq), None, "stone square must have no piece");
        } else {
            assert_eq!(
                cell,
                pos.core().get(sq),
                "KindCache vs KindBitBoard mismatch at {:?}",
                sq
            );
            if let Some((c, _)) = cell {
                exp_occ.set(sq);
                if c.is_black() {
                    exp_black.set(sq);
                } else {
                    exp_white.set(sq);
                }
            }
        }
    }

    assert_eq!(pos.occupied_bb(), exp_occ);
    assert_eq!(pos.black_bb(), exp_black);
    assert_eq!(pos.white_bb(), exp_white);

    let wk_bb = pos.bitboard(Color::WHITE, Kind::King);
    assert_eq!(wk_bb.count_ones(), 1);
    assert_eq!(pos.white_king_pos(), wk_bb.singleton());
    assert_eq!(pos.king_pos(Color::WHITE), Some(wk_bb.singleton()));

    let bk_bb = pos.bitboard(Color::BLACK, Kind::King);
    assert!(bk_bb.count_ones() <= 1);
    let exp_bk = if bk_bb.is_empty() {
        None
    } else {
        Some(bk_bb.singleton())
    };
    assert_eq!(pos.black_king_pos(), exp_bk);
    assert_eq!(pos.king_pos(Color::BLACK), exp_bk);

    for col in 0..9 {
        let has_pawn =
            (0..9).any(|row| pos.get(Square::new(col, row)) == Some((Color::BLACK, Kind::Pawn)));
        assert_eq!(pos.col_has_pawn(Color::BLACK, col), has_pawn);
    }
}

fn naive_raycast(occupied: BitBoard, sq: Square, dirs: &[(isize, isize)]) -> BitBoard {
    let mut bits = 0u128;
    for &(dc, dr) in dirs {
        let mut c = sq.col() as isize + dc;
        let mut r = sq.row() as isize + dr;
        while (0..9).contains(&c) && (0..9).contains(&r) {
            let idx = c as usize * 9 + r as usize;
            bits |= 1u128 << idx;
            if (occupied.u128() >> idx) & 1 != 0 {
                break;
            }
            c += dc;
            r += dr;
        }
    }
    BitBoard::from_u128(bits)
}

fn naive_attacks(pos: &PositionAux, color: Color, kind: Kind, src: Square) -> BitBoard {
    let fwd: isize = if color.is_black() { -1 } else { 1 };
    let occ = pos.occupied_bb();
    let step = |pairs: &[(isize, isize)]| -> BitBoard {
        let mut b = 0u128;
        for &(dc, dr) in pairs {
            let c = src.col() as isize + dc;
            let r = src.row() as isize + dr;
            if (0..9).contains(&c) && (0..9).contains(&r) {
                b |= 1u128 << (c as usize * 9 + r as usize);
            }
        }
        BitBoard::from_u128(b)
    };
    const KING: [(isize, isize); 8] = [
        (-1, -1),
        (-1, 0),
        (-1, 1),
        (0, -1),
        (0, 1),
        (1, -1),
        (1, 0),
        (1, 1),
    ];
    const BISHOP: [(isize, isize); 4] = [(-1, -1), (-1, 1), (1, -1), (1, 1)];
    const ROOK: [(isize, isize); 4] = [(-1, 0), (1, 0), (0, -1), (0, 1)];
    match kind {
        Kind::Pawn => step(&[(0, fwd)]),
        Kind::Lance => naive_raycast(occ, src, &[(0, fwd)]),
        Kind::Knight => step(&[(-1, 2 * fwd), (1, 2 * fwd)]),
        Kind::Silver => step(&[(-1, -1), (-1, 1), (0, fwd), (1, -1), (1, 1)]),
        Kind::Gold | Kind::ProPawn | Kind::ProLance | Kind::ProKnight | Kind::ProSilver => {
            step(&[(-1, fwd), (-1, 0), (0, fwd), (0, -fwd), (1, fwd), (1, 0)])
        }
        Kind::King => step(&KING),
        Kind::Bishop => naive_raycast(occ, src, &BISHOP),
        Kind::Rook => naive_raycast(occ, src, &ROOK),
        Kind::ProBishop => naive_raycast(occ, src, &BISHOP) | step(&KING),
        Kind::ProRook => naive_raycast(occ, src, &ROOK) | step(&KING),
    }
}

fn is_movable_black_dest(dst: Square, kind: Kind) -> bool {
    match kind {
        Kind::Pawn | Kind::Lance => dst.row() != 0,
        Kind::Knight => dst.row() >= 2,
        _ => true,
    }
}

/// Brute-force reference oracle for Black legal checks (assuming neither king is in check).
fn brute_force_black_checks(pos: &PositionAux) -> Vec<Movement> {
    let mut out = Vec::new();
    let stone_bb = pos.stone().unwrap_or(BitBoard::EMPTY);

    // 1. Drops
    for &kind in &KINDS[..NUM_HAND_KIND] {
        if pos.hands().count(Color::BLACK, kind) == 0 {
            continue;
        }
        for dst in Square::iter() {
            if pos.occupied_bb().contains(dst) {
                continue;
            }
            if !is_movable_black_dest(dst, kind) {
                continue;
            }
            if kind == Kind::Pawn && pos.col_has_pawn(Color::BLACK, dst.col()) {
                continue;
            }
            let mv = Movement::Drop(dst, kind);
            let mut next = pos.clone();
            next.do_move(&mv);
            if checked(&next, Color::WHITE) && !checked(&next, Color::BLACK) {
                out.push(mv);
            }
        }
    }

    // 2. Board moves
    for src in Square::iter() {
        let Some((Color::BLACK, k)) = pos.get(src) else {
            continue;
        };
        let att = naive_attacks(pos, Color::BLACK, k, src);
        for dst in Square::iter() {
            if !att.contains(dst) {
                continue;
            }
            if stone_bb.contains(dst) {
                continue;
            }
            if matches!(pos.get(dst), Some((Color::BLACK, _))) {
                continue;
            }
            for promote in [false, true] {
                if promote {
                    if k.promote().is_none() || (src.row() >= 3 && dst.row() >= 3) {
                        continue;
                    }
                } else if !is_movable_black_dest(dst, k) {
                    continue;
                }
                let mv = Movement::Move {
                    source: src,
                    source_kind_hint: Some(k),
                    dest: dst,
                    promote,
                    capture_kind_hint: Some(pos.get(dst).map(|(_, ck)| ck)),
                };
                let mut next = pos.clone();
                next.do_move(&mv);
                if checked(&next, Color::WHITE) && !checked(&next, Color::BLACK) {
                    out.push(mv);
                }
            }
        }
    }

    out
}

fn verify_hints_and_nodup(pos: &PositionAux, moves: &[Movement]) {
    let mut seen = HashSet::with_capacity(moves.len());
    for mv in moves {
        assert!(
            seen.insert(*mv),
            "Duplicate movement generated: {:?} in position {}",
            mv,
            pos.sfen()
        );
        if let Movement::Move {
            source,
            source_kind_hint,
            dest,
            capture_kind_hint,
            ..
        } = *mv
        {
            let expected_src = pos.get(source).map(|(c, k)| {
                assert_eq!(c, Color::BLACK);
                k
            });
            let expected_cap = pos.get(dest).map(|(c, k)| {
                assert_eq!(c, Color::WHITE);
                k
            });
            assert_eq!(
                source_kind_hint,
                expected_src,
                "Invalid source_kind_hint for {:?} in {}",
                mv,
                pos.sfen()
            );
            assert_eq!(
                capture_kind_hint,
                Some(expected_cap),
                "Invalid capture_kind_hint for {:?} in {}",
                mv,
                pos.sfen()
            );
        }
    }
}

fn generate_test_positions() -> Vec<PositionAux> {
    let mut positions = Vec::new();

    // Curated corner cases: discovered checks, double checks, pins, king discovered checks,
    // promotion zone boundaries, two-pawn rule, stones, single-king & dual-king.
    let curated_sfens = [
        // Bench position (dense pieces + hands)
        "B+l+pn1+pR+p1/+lR7/3+p+p+pB+p1/2+p1+p4/3+p1+p1+p+l/2n1+p2+p1/3+p+p1k1g/7s1/3gs1+p2 b GSNgsnlp 1",
        // Heavy pins on Black king
        "8l/l1SS1PGP1/1PPNP1Pp1/R1g5k/9/2s1gnbsP/3nN4/1lg3l2/K2+B2r2 b 8P2p 1",
        // Multiple discovered checks (lance, bishop, rook)
        "4R4/9/4P4/9/4k1P1R/9/2N1s4/1B7/4L4 b b4g3s3n3l16p 1",
        // Black King itself acts as discovered-check blocker (must filter suicide squares!)
        "4k4/9/9/9/4K3r/9/9/9/4R4 b - 1",
        // Black King discovered check while capturing an enemy attacker
        "4k4/9/9/3g5/4K4/9/9/9/4R4 b - 1",
        // Double check (both direct and discovered simultaneously — must NOT duplicate!)
        "4k4/9/9/4N4/9/9/9/9/4R4 b - 1",
        "4k4/9/4P4/3B5/2B6/9/9/9/4L4 b - 1",
        // Bishop / Rook promote-on-exit & promote-on-entry direct + discovered overlap
        "4k4/9/2P6/9/B8/9/9/9/9 b - 1",
        "k8/9/2B6/9/4R4/9/9/9/8K b - 1",
        // Stones blocking rays, pins, and drop destinations
        "4k4/4O4/4R4/9/9/9/9/9/4K4 b P2rb 1",
        "k1O6/1O7/9/3B5/9/9/9/9/8K b RBGSNLP 1",
        // White king on rank 1 / rank 9 with Pawn/Lance/Knight drops & promotions
        "4k4/9/4P4/9/9/9/9/9/9 b PLNSGBR 1",
        "9/9/9/9/9/9/9/9/4k4 b PLNSGBR 1",
    ];

    for s in curated_sfens {
        let pos = sfen::decode_position(s)
            .unwrap_or_else(|e| panic!("failed to decode curated SFEN `{}`: {}", s, e));
        if !pos.checked_slow(Color::WHITE) && !pos.checked_slow(Color::BLACK) {
            positions.push(pos);
        }
    }

    // Randomized diverse valid Black-to-move positions
    let mut rng = StdRng::seed_from_u64(20261204);
    while positions.len() < 1500 {
        let mut core = Position::default();
        let mut stone = BitBoard::EMPTY;
        let use_stones = rng.gen_bool(0.25);
        if use_stones {
            let n_stones = rng.gen_range(1..=5);
            for _ in 0..n_stones {
                stone.set(Square::from_index(rng.gen_range(0..81)));
            }
        }

        // Place White King
        let wk = loop {
            let sq = Square::from_index(rng.gen_range(0..81));
            if !stone.contains(sq) {
                break sq;
            }
        };
        core.set(wk, Color::WHITE, Kind::King);

        // Optionally place Black King (60% dual-king, 40% single-king)
        if rng.gen_bool(0.6) {
            for _ in 0..20 {
                let bk = Square::from_index(rng.gen_range(0..81));
                if bk != wk && !stone.contains(bk) {
                    core.set(bk, Color::BLACK, Kind::King);
                    break;
                }
            }
        }

        // Place random pieces on board and in Black's hand
        let mut pool = [
            (Kind::Pawn, 18usize),
            (Kind::Lance, 4),
            (Kind::Knight, 4),
            (Kind::Silver, 4),
            (Kind::Gold, 4),
            (Kind::Bishop, 2),
            (Kind::Rook, 2),
        ];
        let target_actions = rng.gen_range(4..=32);
        let mut black_pawn_col = [false; 9];

        for _ in 0..target_actions {
            let idx = rng.gen_range(0..pool.len());
            if pool[idx].1 == 0 {
                continue;
            }
            let base_kind = pool[idx].0;
            let color = if rng.gen_bool(0.6) {
                Color::BLACK
            } else {
                Color::WHITE
            };

            if rng.gen_bool(0.25) {
                core.hands_mut().add(color, base_kind);
                pool[idx].1 -= 1;
                continue;
            }

            let sq = Square::from_index(rng.gen_range(0..81));
            if stone.contains(sq) || core.get(sq).is_some() {
                continue;
            }
            let kind = if base_kind.can_promote() && rng.gen_bool(0.35) {
                base_kind.promote().unwrap()
            } else {
                base_kind
            };
            // Avoid illegal unmovable pieces or double pawns on board
            if color.is_black() {
                if !is_movable_black_dest(sq, kind) {
                    continue;
                }
                if kind == Kind::Pawn && black_pawn_col[sq.col()] {
                    continue;
                }
                if kind == Kind::Pawn {
                    black_pawn_col[sq.col()] = true;
                }
            } else {
                let ok_white = match kind {
                    Kind::Pawn | Kind::Lance => sq.row() != 8,
                    Kind::Knight => sq.row() <= 6,
                    _ => true,
                };
                if !ok_white {
                    continue;
                }
            }
            core.set(sq, color, kind);
            pool[idx].1 -= 1;
        }

        core.set_turn(Color::BLACK);
        let pos = PositionAux::new(core, use_stones.then_some(stone));
        if pos.checked_slow(Color::WHITE) || pos.checked_slow(Color::BLACK) {
            continue;
        }
        positions.push(pos);
    }

    positions
}

#[test]
fn black_advance_matches_brute_force_and_invariants() {
    let positions = generate_test_positions();
    let mut got = Vec::new();

    for pos in &positions {
        assert_position_aux_invariants(pos);

        got.clear();
        advance_aux(pos, &AdvanceOptions::default(), &mut got)
            .unwrap_or_else(|e| panic!("advance_aux failed on {}: {:?}", pos.sfen(), e));

        verify_hints_and_nodup(pos, &got);

        let mut want = brute_force_black_checks(pos);
        let mut got_sorted = got.clone();
        got_sorted.sort();
        want.sort();

        assert_eq!(
            got_sorted,
            want,
            "Mismatch between black::advance and brute-force oracle on SFEN: {}",
            pos.sfen()
        );
    }
}

fn encode_position_for_lean(pos: &PositionAux) -> String {
    let stone = pos.stone().unwrap_or(BitBoard::EMPTY);
    let mut tokens = Vec::with_capacity(88);
    for idx in 0..81 {
        let sq = Square::from_index(idx);
        let code: usize = if stone.contains(sq) {
            1
        } else if let Some((c, k)) = pos.get(sq) {
            if c.is_black() {
                2 + k.index()
            } else {
                16 + k.index()
            }
        } else {
            0
        };
        tokens.push(code.to_string());
    }
    for &k in &KINDS[..NUM_HAND_KIND] {
        let has = usize::from(pos.hands().count(Color::BLACK, k) > 0);
        tokens.push(has.to_string());
    }
    tokens.join(" ")
}

fn format_hinted_movement(pos: &PositionAux, mv: &Movement) -> String {
    match *mv {
        Movement::Drop(sq, kind) => format!("D:{}:{}", sq.index(), kind.index()),
        Movement::Move {
            source,
            source_kind_hint,
            dest,
            promote,
            capture_kind_hint,
        } => {
            let sk = source_kind_hint.unwrap_or_else(|| pos.get(source).unwrap().1);
            let ck = capture_kind_hint.unwrap_or_else(|| pos.get(dest).map(|(_, k)| k));
            let cap_code: i32 = match ck {
                Some(k) => k.index() as i32,
                None => -1,
            };
            format!(
                "M:{}:{}:{}:{}:{}",
                source.index(),
                sk.index(),
                dest.index(),
                usize::from(promote),
                cap_code
            )
        }
    }
}

#[test]
fn black_advance_matches_lean_verified_executable() {
    let repo_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let lean_bin = repo_root.join("lean/.lake/build/bin/fmrs");
    if !lean_bin.exists() {
        // Skip only if Lean binary has not been built in minimal environments;
        // when present, run full batch parity against Lean Spec & Generated kernel.
        eprintln!(
            "Skipping Lean executable parity check because {} does not exist",
            lean_bin.display()
        );
        return;
    }

    let positions = generate_test_positions();
    let mut input_payload = String::new();
    for pos in &positions {
        input_payload.push_str(&encode_position_for_lean(pos));
        input_payload.push('\n');
    }

    let mut child = Command::new(&lean_bin)
        .arg("--batch-verify")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn Lean fmrs binary");

    let mut stdin = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || {
        stdin
            .write_all(input_payload.as_bytes())
            .expect("failed to write positions to Lean stdin");
    });

    let output = child
        .wait_with_output()
        .expect("failed waiting on Lean binary");
    writer.join().expect("Lean stdin writer thread panicked");
    assert!(
        output.status.success(),
        "Lean batch verifier exited with failure: {}",
        String::from_utf8_lossy(&output.stderr)
    );

    let stdout = String::from_utf8(output.stdout).unwrap();
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines.len(),
        positions.len(),
        "Lean output line count mismatch"
    );

    let mut got = Vec::new();
    for (pos, &lean_line) in positions.iter().zip(lines.iter()) {
        got.clear();
        advance_aux(pos, &AdvanceOptions::default(), &mut got).unwrap();
        let rust_tokens: Vec<String> = got.iter().map(|m| format_hinted_movement(pos, m)).collect();
        let lean_tokens: Vec<String> = if lean_line.trim().is_empty() {
            Vec::new()
        } else {
            lean_line.split_whitespace().map(str::to_string).collect()
        };
        // Exact sequence match (not just sorted set!), verifying identical iteration order & hints!
        assert_eq!(
            rust_tokens,
            lean_tokens,
            "Exact sequence/hint mismatch vs Lean Generated.gen_black_checks on SFEN: {}",
            pos.sfen()
        );
    }
}
