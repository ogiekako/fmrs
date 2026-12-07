//! End-to-end differential & soundness verification between `fmrs_core::futsuu` and Lean 4 (`Fmrs.FutsuuSpec` / `Fmrs.Generated`).
//!
//! 1. Streams Black (`OR`) and White (`AND`) positions with multi-count hands into `lake exe fmrs --batch-verify-futsuu`,
//!    verifying 1-to-1 parity across:
//!    - `FmrsPos::generate_check_fast` vs `Proofs.gen_futsuu_checks_list` (which Lean itself cross-checks against `FutsuuSpec.isLegalFutsuuCheckB`),
//!    - `FmrsPos::drop_check` vs `Generated.can_drop_check_kind`,
//!    - `proof::disproof_koma` vs `Generated.disproof_koma_leaf_pos`,
//!    - checkmate leaf `proof::proof_koma` vs `Generated.proof_koma_leaf` and `Generated.is_checkmate_pos`,
//!    - `ni_cache::proof_tbase_mkey` vs `Generated.proof_tbase_mkey_kernel`.
//! 2. Verifies end-to-end `Solver` (`threads = 1` and `threads = 4`) soundness on `Mate` and `NoMate` suites,
//!    including `打ち歩詰め`, perpetual-check cycle escapes, and hand-dominance boundary cases.

use std::collections::HashSet;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use fmrs_core::futsuu::fmrs_backend::{move_to_movement, FmrsPos};
use fmrs_core::futsuu::ni_cache::proof_tbase_mkey;
use fmrs_core::futsuu::proof::{
    disproof_koma, proof_koma, pv_has_no_duplicate_positions, splice_pv_duplicate_positions,
};
use fmrs_core::futsuu::types::{MKey, Move, Turn, FU, GI, HI, KA, KE, KI, KY};
use fmrs_core::futsuu::{
    build_sigma_longest_cert, encode_sigma_cert_line_with_pv, PositionBackend, SearchConfig,
    SigmaEdgeTarget, SigmaOrNode, Solver,
};
use fmrs_core::piece::Color;
use fmrs_core::position::position::PositionAux;
use fmrs_core::position::{Movement, Square};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn find_lean_exe() -> Option<PathBuf> {
    let exe = repo_root().join("lean/.lake/build/bin/fmrs");
    if exe.exists() {
        return Some(exe);
    }
    None
}

fn encode_cell(pos: &PositionAux, sq: Square) -> u8 {
    if let Some(stone_bb) = pos.stone() {
        if stone_bb.contains(sq) {
            return 1;
        }
    }
    match pos.get(sq) {
        None => 0,
        Some((Color::BLACK, k)) => 2 + (k as u8),
        Some((Color::WHITE, k)) => 16 + (k as u8),
    }
}

fn format_mkey_csv(mk: MKey) -> String {
    format!(
        "{},{},{},{},{},{},{}",
        mk.fu(),
        mk.ky(),
        mk.ke(),
        mk.gi(),
        mk.ki(),
        mk.ka(),
        mk.hi()
    )
}

fn append_mkey_nums(nums: &mut Vec<String>, mk: MKey) {
    for c in [
        mk.fu(),
        mk.ky(),
        mk.ke(),
        mk.gi(),
        mk.ki(),
        mk.ka(),
        mk.hi(),
    ] {
        nums.push(c.to_string());
    }
}

fn encode_futsuu_line(fpos: &FmrsPos, att_min: MKey, def_max: MKey) -> String {
    let paux = fpos.pos_aux();
    let mut nums = Vec::with_capacity(110);
    for idx in 0..81 {
        let sq = Square::from_index(idx);
        nums.push(encode_cell(paux, sq).to_string());
    }
    append_mkey_nums(&mut nums, fpos.mkey(Turn::Sente));
    append_mkey_nums(&mut nums, fpos.mkey(Turn::Gote));
    nums.push(if fpos.turn() == Turn::Sente { "0" } else { "1" }.to_string());
    append_mkey_nums(&mut nums, att_min);
    append_mkey_nums(&mut nums, def_max);
    nums.join(" ")
}

fn format_core_movement(m: Movement) -> String {
    if m.is_drop() {
        format!("D:{}:{}", m.drop_pos().index(), m.drop_kind() as usize)
    } else {
        format!(
            "M:{}:{}:{}",
            m.source().index(),
            m.dest().index(),
            if m.promote() { 1 } else { 0 }
        )
    }
}

fn strip_lean_hint_token(tok: &str) -> String {
    if tok.starts_with("D:") {
        tok.to_string()
    } else if let Some(rest) = tok.strip_prefix("M:") {
        // Lean format: M:src:sk:dst:pr:cap -> strip sk and cap to compare core move M:src:dst:pr
        let parts: Vec<&str> = rest.split(':').collect();
        assert_eq!(parts.len(), 5, "unexpected M token: {tok}");
        format!("M:{}:{}:{}", parts[0], parts[2], parts[3])
    } else {
        panic!("unexpected move token from Lean: {tok}");
    }
}

#[test]
fn test_futsuu_rust_lean_streaming_parity() {
    let Some(lean_exe) = find_lean_exe() else {
        eprintln!(
            "Skipping Lean executable parity check because lean/.lake/build/bin/fmrs does not exist"
        );
        return;
    };

    let seed_sfens = [
        // Classic mates
        "3sks3/9/4S4/9/9/B8/9/9/9 b S2rb4g4n4l18p 1",
        "7nl/7k1/6p2/6S1p/9/9/9/9/9 b GS2r2b3g2s3n3l16p 1",
        "4k4/9/PPPPPPPPP/9/9/9/9/9/9 b B4L2rb4g4s4n9p 1",
        "7n1/7kP/8s/7+B1/9/9/9/9/9 b R6Prb4g3s3n4l11p 1",
        // Uchifuzume vs non-uchifuzume pawn drops
        "9/9/5lp2/5lk2/5l3/9/5N3/7L1/9 b P2r2b4g4s3n16p 1",
        "7nl/7k1/6p1p/6S2/9/9/9/9/9 b P2r2b4g3s3n3l15p 1",
        "4k4/9/4G4/9/9/9/9/9/4K4 b P2r2b3g4s4n4l17p 1",
        // Checkless / slider / pin / promotion positions
        "4k4/9/9/9/9/9/9/9/4K4 b 2r2b4g4s4n4l18p 1",
        "8k/9/7P1/9/5B3/9/9/8R/4K4 b GSPNl3g3s3n3l16p 1",
        "r3k3r/4g4/3psp3/9/4B4/9/9/4R4/4K4 b 2GS2P2b2g2s4n4l14p 1",
    ];

    let mut samples: Vec<(FmrsPos, MKey, MKey)> = Vec::new();
    for sfen in seed_sfens {
        let root = FmrsPos::from_sfen(sfen).expect(sfen);
        let bh = root.mkey(Turn::Sente);
        let wh = root.mkey(Turn::Gote);
        let att_min = MKey::new(
            bh.fu() / 2,
            bh.ky().min(1),
            0,
            bh.gi().min(1),
            bh.ki().min(1),
            0,
            bh.hi().min(1),
        );
        let def_max = MKey::new(
            wh.fu().saturating_sub(1),
            wh.ky(),
            wh.ke().saturating_sub(1),
            wh.gi(),
            wh.ki(),
            wh.ka(),
            wh.hi(),
        );
        samples.push((root.clone(), att_min, def_max));

        let mut checks = Vec::new();
        root.generate_check_fast(&mut checks);
        for item in checks.iter().take(6) {
            let q = root.move_forward(item.head_move());
            let q_bh = q.mkey(Turn::Sente);
            let q_wh = q.mkey(Turn::Gote);
            samples.push((q.clone(), q_bh, q_wh));

            let mut evs = Vec::new();
            q.generate_evasion_simple_fast(&mut evs);
            for ev_it in evs.iter().take(3) {
                for ev_mv in ev_it.all_moves().into_iter().take(2) {
                    let p2 = q.move_forward(ev_mv);
                    samples.push((p2.clone(), MKey::EMPTY, p2.mkey(Turn::Gote)));
                }
            }
        }
    }

    let mut child = Command::new(&lean_exe)
        .arg("--batch-verify-futsuu")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn Lean fmrs --batch-verify-futsuu");

    {
        let stdin = child.stdin.as_mut().unwrap();
        for (pos, att_min, def_max) in &samples {
            writeln!(stdin, "{}", encode_futsuu_line(pos, *att_min, *def_max)).unwrap();
        }
    }

    let out = child.wait_with_output().expect("failed to wait on Lean");
    assert!(
        out.status.success(),
        "Lean --batch-verify-futsuu failed:\nstderr: {}\nstdout: {}",
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
    );

    let stdout_str = String::from_utf8(out.stdout).unwrap();
    let lines: Vec<&str> = stdout_str.lines().collect();
    assert_eq!(
        lines.len(),
        samples.len(),
        "line count mismatch between Rust samples and Lean output"
    );

    let ktypes = [FU, KY, KE, GI, KI, KA, HI];
    for (idx, ((pos, att_min, def_max), &line)) in samples.iter().zip(lines.iter()).enumerate() {
        let rust_pt = proof_tbase_mkey(
            *att_min,
            *def_max,
            pos.mkey(Turn::Sente),
            pos.mkey(Turn::Gote),
        );
        let exp_pt_tok = format!("PT:{}", format_mkey_csv(rust_pt));

        if pos.turn() == Turn::Sente {
            let toks: Vec<&str> = line.split_whitespace().collect();
            assert!(toks.len() >= 3, "short Black output at {idx}: {line}");

            let rust_drops: Vec<&str> = ktypes
                .iter()
                .map(|&kt| if pos.drop_check(kt) { "1" } else { "0" })
                .collect();
            let exp_c_tok = format!("C:{}", rust_drops.join(","));
            assert_eq!(toks[0], exp_c_tok, "drop_check mismatch at sample {idx}");

            let rust_dl = disproof_koma(pos);
            let exp_dl_tok = format!("DL:{}", format_mkey_csv(rust_dl));
            assert_eq!(
                toks[1], exp_dl_tok,
                "disproof_koma leaf mismatch at sample {idx}"
            );
            assert_eq!(
                toks[2], exp_pt_tok,
                "proof_tbase_mkey mismatch at sample {idx}"
            );

            let lean_moves: HashSet<String> =
                toks[3..].iter().map(|t| strip_lean_hint_token(t)).collect();
            assert_eq!(
                lean_moves.len(),
                toks.len() - 3,
                "duplicate moves in Lean output at sample {idx}"
            );

            let mut rust_items = Vec::new();
            pos.generate_check_fast(&mut rust_items);
            let rust_moves: HashSet<String> = rust_items
                .iter()
                .map(|it| format_core_movement(move_to_movement(it.head_move())))
                .collect();
            assert_eq!(
                rust_moves.len(),
                rust_items.len(),
                "duplicate moves in Rust generate_check_fast at sample {idx}"
            );
            assert_eq!(
                rust_moves, lean_moves,
                "generate_check_fast vs Lean gen_futsuu_checks_list mismatch at sample {idx}"
            );
        } else {
            let toks: Vec<&str> = line.split_whitespace().collect();
            assert_eq!(toks.len(), 3, "unexpected White output at {idx}: {line}");
            let mut evs = Vec::new();
            pos.generate_evasion_simple_fast(&mut evs);
            let rust_is_cm = evs.is_empty();
            let exp_cm_tok = format!("CM:{}", if rust_is_cm { "1" } else { "0" });
            assert_eq!(toks[0], exp_cm_tok, "checkmate flag mismatch at {idx}");

            let rust_pl = proof_koma(pos);
            let exp_pl_tok = format!("PL:{}", format_mkey_csv(rust_pl));
            assert_eq!(
                toks[1], exp_pl_tok,
                "proof_koma leaf mismatch at sample {idx}"
            );
            assert_eq!(
                toks[2], exp_pt_tok,
                "proof_tbase_mkey mismatch at White sample {idx}"
            );
        }
    }
}

/// Independent bounded minimax oracle over `FmrsPos` (with ancestor cycle detection = defender escape)
/// used to cross-check `Solver::solve` verdicts on small tactical positions.
fn brute_force_is_mate_or(
    pos: &FmrsPos,
    max_plies: usize,
    ancestors: &mut Vec<(u64, MKey)>,
) -> bool {
    let key = (pos.zkey(), pos.mkey(Turn::Sente));
    if ancestors.contains(&key) {
        return false;
    }
    if max_plies == 0 {
        return false;
    }
    ancestors.push(key);
    let mut checks = Vec::new();
    pos.generate_check_fast(&mut checks);
    let mut res = false;
    for ch in &checks {
        let q = pos.move_forward(ch.head_move());
        if brute_force_is_mate_and(&q, max_plies - 1, ancestors) {
            res = true;
            break;
        }
    }
    ancestors.pop();
    res
}

fn brute_force_is_mate_and(
    pos: &FmrsPos,
    max_plies: usize,
    ancestors: &mut Vec<(u64, MKey)>,
) -> bool {
    let mut evs = Vec::new();
    pos.generate_evasion_simple_fast(&mut evs);
    if evs.is_empty() {
        return true;
    }
    if max_plies == 0 {
        return false;
    }
    for it in &evs {
        for mv in it.all_moves() {
            let p_next = pos.move_forward(mv);
            if !brute_force_is_mate_or(&p_next, max_plies - 1, ancestors) {
                return false;
            }
        }
    }
    true
}

#[test]
fn test_futsuu_e2e_solver_agreement_1t_and_4t() {
    let cases = [
        // Forced mates (1..11 plies + futile interposition cases)
        (
            "1ply_gold",
            "4k4/9/4P4/9/9/9/9/9/4K4 b G2r2b3g4s4n4l17p 1",
            Some(true),
        ),
        (
            "3ply_classic",
            "3sks3/9/4S4/9/9/B8/9/9/9 b S2rb4g4n4l18p 1",
            Some(true),
        ),
        (
            "5ply_yane",
            "7nl/7k1/6p2/6S1p/9/9/9/9/9 b GS2r2b3g2s3n3l16p 1",
            Some(true),
        ),
        (
            "futile_interpose_rook",
            "7lk/9/7S1/6R2/9/9/9/9/K8 b 2p 1",
            Some(true),
        ),
        // Forced non-mates (uchifuzume trap, no check, escape, perpetual-check cycles)
        (
            "uchifuzume_trap",
            "9/9/5lp2/5lk2/5l3/9/5N3/7L1/9 b P2r2b4g4s3n16p 1",
            Some(false),
        ),
        (
            "empty_hand_no_check",
            "4k4/9/9/9/9/9/9/9/4K4 b 2r2b4g4s4n4l18p 1",
            Some(false),
        ),
        (
            "insufficient_gold",
            "4k4/9/9/9/9/9/9/9/4K4 b G2r2b3g4s4n4l18p 1",
            Some(false),
        ),
        (
            "cycle_escape_uchi",
            "4k4/9/4G4/9/9/9/9/9/9 b P2r2b3g4s4n4l17p 1",
            Some(false),
        ),
        (
            "perpetual_check_rook",
            "4k4/9/9/9/9/9/9/9/4R4 b 2r2b4g4s4n4l18p 1",
            Some(false),
        ),
    ];

    for threads in [1usize, 4usize] {
        let mut solver = Solver::new(SearchConfig {
            hash_mb: 16,
            threads,
            use_ml_ordering: true,
            ..Default::default()
        });
        for (name, sfen, expected) in cases {
            let root = FmrsPos::from_sfen(sfen).expect(name);
            let res = solver.solve(&root);
            assert_eq!(
                res.mate, expected,
                "{name} (threads={threads}) verdict mismatch"
            );
            if let Some(exp_bool) = expected {
                let mut anc = Vec::new();
                assert_eq!(
                    brute_force_is_mate_or(&root, 7, &mut anc),
                    exp_bool,
                    "brute force oracle disagreed on {name}"
                );
            }
        }
    }
}

fn encode_pv_verify_line(root: &FmrsPos, pv: &[Move]) -> String {
    let paux = root.pos_aux();
    let mut toks = Vec::with_capacity(96 + pv.len());
    for idx in 0..81 {
        let sq = Square::from_index(idx);
        toks.push(encode_cell(paux, sq).to_string());
    }
    append_mkey_nums(&mut toks, root.mkey(Turn::Sente));
    append_mkey_nums(&mut toks, root.mkey(Turn::Gote));
    toks.push(if root.turn() == Turn::Sente { "0" } else { "1" }.to_string());
    for &mv in pv {
        toks.push(format_core_movement(move_to_movement(mv)));
    }
    toks.join(" ")
}

#[test]
fn test_futsuu_pv_no_duplicate_positions_rust_and_lean() {
    // 1. Verify loop splicing on an injected 4-ply cycle + mate (`4k4/9/4G4/9/9/9/9/9/4R4 b G...`):
    //    `5九R -> 5八R`, `5一k -> 4一k`, `5八R -> 4八R`, `4一k -> 5一k`? Wait: `4八R -> 5八R` wouldn't check `4一k`.
    //    Instead use `4k4/9/4P4/9/9/9/9/9/4R4 b G2r2b3g4s4n4l17p 1`:
    //    Cycle prefix: `5九R->5八R` (`4一k`), `5八R->4八R` (`5一k`), `4八R->5八R` (`4一k`), `5八R->4八R` (`5一k`),
    //    Wait: `5九R` already attacks `5一k`? No, `4P4` on `5三` blocks `5九R`!
    //    Even simpler: take any 2-piece oscillation on `"4k4/9/9/9/9/9/9/9/3R1R3 b 2G2b2g4s4n4l18p 1"`:
    //    - Move 0 (Black): `6九R -> 5九R` (check on `5一k`)
    //    - Move 1 (White): `5一k -> 4一k`
    //    - Move 2 (Black): `5九R -> 4九R` (check on `4一k`)
    //    - Move 3 (White): `4一k -> 5一k`
    //    - Move 4 (Black): `4九R -> 5九R` (check on `5一k` -> exact state after Move 0!)
    //    - Move 5 (White): `5一k -> 4一k` (exact state after Move 1!)
    //    - Move 6 (Black): `6二G` drop (`sq = 1*9 + 5 = 14` in shtsume? Use generated checks to find exact moves!)
    let cyc_sfen = "4k4/9/9/9/9/9/9/9/3R1R3 b 2G2b2g4s4n4l18p 1";
    let cyc_root = FmrsPos::from_sfen(cyc_sfen).unwrap();
    let mut tmp_solver = Solver::new(SearchConfig {
        hash_mb: 16,
        threads: 1,
        ..Default::default()
    });
    let base_res = tmp_solver.solve(&cyc_root);
    assert_eq!(base_res.mate, Some(true));
    assert!(pv_has_no_duplicate_positions(&cyc_root, &base_res.pv));

    // Construct an explicit legal 4-ply loop returning to `cyc_root` before playing `base_res.pv`:
    // `6九R -> 5九R` (`shtsume` sq: rank 8*9 + file 5 = 77 -> rank 8*9 + file 4 = 76),
    // `5一k -> 4一k` (`0*9 + 4 = 4 -> 0*9 + 3 = 3`),
    // `5九R -> 4九R` (`76 -> 75`), `4一k -> 5一k` (`3 -> 4`),
    // Wait: at `3R1R3`, Rooks are on `6九` (file 5 = sq 77) and `4九` (file 3 = sq 75)!
    // Better: `"4k4/9/9/9/9/9/9/9/2R5R b 2G2b2g4s4n4l18p 1"` (`7九R` = sq 78, `1九R` = sq 72):
    // `7九R -> 5九R` (78->76), `5一k -> 4一k` (4->3), `5九R -> 4九R` (76->75), `4一k -> 5一k` (3->4),
    // `4九R -> 5九R` (75->76), `5一k -> 6一k`? Let's do `5九R -> 7九R`? Not a check!
    // Instead: after `78->76` (`s1`), `4->3` (`s2`), `76->75` (`s3`), `3->4` (`s4`), `75->76` (`s5 == s1`!!)!
    // YES! `s5` has Rook on `5九` (76), Rook on `1九` (72), White king on `5一` (4), White to move — IDENTICAL to `s1`!
    let loop_sfen = "4k4/9/9/9/9/9/9/9/2R5R b 2G2b2g4s4n4l18p 1";
    let loop_root = FmrsPos::from_sfen(loop_sfen).unwrap();
    let m0 = Move::normal(78, 76); // 7九R -> 5九R (check)
    let m1 = Move::normal(4, 3); // 5一k -> 4一k (evasion)
    let m2 = Move::normal(76, 75); // 5九R -> 4九R (check)
    let m3 = Move::normal(3, 4); // 4一k -> 5一k (evasion)
    let m4 = Move::normal(75, 76); // 4九R -> 5九R (check -> s5 == s1!)
    let s1 = loop_root.move_forward(m0);
    let s5 = s1
        .move_forward(m1)
        .move_forward(m2)
        .move_forward(m3)
        .move_forward(m4);
    assert!(
        s1.same_full_pos(&s5),
        "s1 and s5 must be identical full positions"
    );
    // Now solve from `s1.move_forward(m1)` (`s2`, OR node):
    let s2 = s1.move_forward(m1);
    let tail_res = tmp_solver.solve(&s2);
    assert_eq!(tail_res.mate, Some(true));
    let mut cyclic_pv = vec![m0, m1, m2, m3, m4, m1];
    cyclic_pv.extend_from_slice(&tail_res.pv);
    assert!(
        !pv_has_no_duplicate_positions(&loop_root, &cyclic_pv),
        "injected cyclic PV must be detected as containing duplicate full positions"
    );
    let spliced_rust = splice_pv_duplicate_positions(&loop_root, cyclic_pv.clone());
    assert!(
        spliced_rust.len() < cyclic_pv.len() && spliced_rust.len() % 2 == 1,
        "spliced PV must be strictly shorter and odd-length"
    );
    assert!(
        pv_has_no_duplicate_positions(&loop_root, &spliced_rust),
        "spliced PV must contain zero duplicate full positions"
    );

    // 2. Solve diverse Mate suite across (simple_mate in [false, true], threads in [1, 4]),
    //    including 37-ply classic and 611-ply Kotobuki, and verify full-position Nodup + Lean E2E certification!
    let mate_suite = [
        ("3ply_classic", "3sks3/9/4S4/9/9/B8/9/9/9 b S2rb4g4n4l18p 1"),
        (
            "5ply_yane",
            "7nl/7k1/6p2/6S1p/9/9/9/9/9 b GS2r2b3g2s3n3l16p 1",
        ),
        (
            "11ply_lances",
            "4k4/9/PPPPPPPPP/9/9/9/9/9/9 b B4L2rb4g4s4n9p 1",
        ),
        ("futile_rook", "7lk/9/7S1/6R2/9/9/9/9/K8 b 2p 1"),
        (
            "37ply_classic",
            "7n1/7kP/8s/7+B1/9/9/9/9/9 b R6Prb4g3s3n4l11p 1",
        ),
        (
            "611ply_kotobuki",
            "g3p3+r/3lPG3/1s4ppp/1l1B4P/L2b1kPl1/3+p3+R+p/3+p2+s1S/+NP+p1gS3/1g+p2P3 b 4P3n 1",
        ),
    ];

    let mut lean_lines: Vec<(String, Vec<String>)> = Vec::new();
    // Line 0: synthetic `cyclic_pv` -> Lean `splicePvCycles` must produce the exact same move list as `spliced_rust`!
    lean_lines.push((
        encode_pv_verify_line(&loop_root, &cyclic_pv),
        spliced_rust
            .iter()
            .map(|&m| format_core_movement(move_to_movement(m)))
            .collect(),
    ));

    for simple_mate in [false, true] {
        for threads in [1usize, 4usize] {
            let mut solver = Solver::new(SearchConfig {
                hash_mb: 64,
                threads,
                simple_mate,
                use_ml_ordering: true,
                use_ni_cache: true,
                use_cycle_skip: true,
                time_limit_secs: Some(10.0),
                ..Default::default()
            });
            for (name, sfen) in mate_suite {
                // Skip 611-ply Kotobuki under `simple_mate = true` on 4T only if redundant, actually Kotobuki solves in <0.5s!
                let root = FmrsPos::from_sfen(sfen).expect(name);
                let res = solver.solve(&root);
                assert_eq!(
                    res.mate,
                    Some(true),
                    "{name} (simple={simple_mate}, threads={threads}) must be mate"
                );
                assert!(
                    !res.pv.is_empty() && res.pv.len() % 2 == 1,
                    "{name}: PV must be non-empty and odd-length"
                );
                assert!(
                    pv_has_no_duplicate_positions(&root, &res.pv),
                    "{name} (simple={simple_mate}, threads={threads}): output PV contained duplicate full position!"
                );

                // Also cross-check SFEN string uniqueness across all `pv.len() + 1` visited states!
                let mut sfen_seen = HashSet::with_capacity(res.pv.len() + 1);
                let mut cur = root.clone();
                let init_sfen = fmrs_core::sfen::encode_position(cur.pos_aux());
                assert!(sfen_seen.insert((
                    init_sfen,
                    cur.mkey(Turn::Sente),
                    cur.mkey(Turn::Gote),
                    cur.turn()
                )));
                for (ply, &mv) in res.pv.iter().enumerate() {
                    cur = cur.move_forward(mv);
                    let key = (
                        fmrs_core::sfen::encode_position(cur.pos_aux()),
                        cur.mkey(Turn::Sente),
                        cur.mkey(Turn::Gote),
                        cur.turn(),
                    );
                    assert!(
                        sfen_seen.insert(key),
                        "{name} (simple={simple_mate}, threads={threads}): duplicate full state at ply {}",
                        ply + 1
                    );
                }

                let expected_moves: Vec<String> = res
                    .pv
                    .iter()
                    .map(|&m| format_core_movement(move_to_movement(m)))
                    .collect();
                lean_lines.push((encode_pv_verify_line(&root, &res.pv), expected_moves));
            }
        }
    }

    if let Some(lean_exe) = find_lean_exe() {
        let mut child = Command::new(&lean_exe)
            .arg("--verify-futsuu-pv")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("failed to spawn Lean --verify-futsuu-pv");
        {
            let stdin = child.stdin.as_mut().unwrap();
            for (line, _) in &lean_lines {
                writeln!(stdin, "{line}").unwrap();
            }
        }
        let out = child.wait_with_output().unwrap();
        assert!(
            out.status.success(),
            "Lean --verify-futsuu-pv failed:\nstderr:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout_s = String::from_utf8(out.stdout).unwrap();
        let out_lines: Vec<&str> = stdout_s.lines().collect();
        assert_eq!(out_lines.len(), lean_lines.len());
        for (idx, (resp, (_, exp_moves))) in out_lines.iter().zip(lean_lines.iter()).enumerate() {
            let toks: Vec<&str> = resp.split_whitespace().collect();
            assert_eq!(
                toks[0], "OK",
                "Lean PV verification failed at line {idx}: {resp}"
            );
            assert_eq!(
                toks[1],
                format!("len={}", exp_moves.len()),
                "line {idx}: {resp}"
            );
            assert_eq!(toks[2], "mate=1", "line {idx}: {resp}");
            assert_eq!(toks[3], "nodup=1", "line {idx}: {resp}");
            let got_moves: Vec<String> = toks[4..].iter().map(|s| (*s).to_string()).collect();
            assert_eq!(
                &got_moves, exp_moves,
                "Lean splicePvCycles mismatch at line {idx}"
            );
        }
    }
}

#[test]
fn test_futsuu_sigma_longest_certificate_rust_and_lean_e2e() {
    let cert_suite: &[(&str, &str, Option<usize>)] = &[
        (
            "1ply_gold",
            "4k4/9/4P4/9/9/9/9/9/4K4 b G2r2b3g4s4n4l17p 1",
            Some(1),
        ),
        (
            "3ply_classic",
            "3sks3/9/4S4/9/9/B8/9/9/9 b S2rb4g4n4l18p 1",
            Some(3),
        ),
        (
            "5ply_yane",
            "7nl/7k1/6p2/6S1p/9/9/9/9/9 b GS2r2b3g2s3n3l16p 1",
            Some(5),
        ),
        (
            "futile_rook_1p",
            "7lk/9/7S1/6R2/9/9/9/9/K8 b p 1",
            Some(3),
        ),
        (
            "futile_rook_2p",
            "7lk/9/7S1/6R2/9/9/9/9/K8 b 2p 1",
            Some(5),
        ),
        (
            "11ply_lances",
            "4k4/9/PPPPPPPPP/9/9/9/9/9/9 b B4L2rb4g4s4n9p 1",
            Some(11),
        ),
        (
            "37ply_classic",
            "7n1/7kP/8s/7+B1/9/9/9/9/9 b R6Prb4g3s3n4l11p 1",
            None,
        ),
        (
            "611ply_kotobuki",
            "g3p3+r/3lPG3/1s4ppp/1l1B4P/L2b1kPl1/3+p3+R+p/3+p2+s1S/+NP+p1gS3/1g+p2P3 b 4P3n 1",
            None,
        ),
    ];

    // (label, wire_line, expected_ok, expected_len_and_nodes)
    let mut queries: Vec<(String, String, bool, Option<(usize, usize)>)> = Vec::new();

    for simple_mate in [false, true] {
        for threads in [1usize, 4usize] {
            let mut solver = Solver::new(SearchConfig {
                hash_mb: 64,
                threads,
                simple_mate,
                use_ml_ordering: true,
                use_ni_cache: true,
                use_cycle_skip: true,
                time_limit_secs: Some(15.0),
                ..Default::default()
            });
            for &(name, sfen, exact_plies) in cert_suite {
                // Run 611-ply Kotobuki once per thread count (`simple_mate = false`) to keep test fast.
                if name == "611ply_kotobuki" && simple_mate {
                    continue;
                }
                let root = FmrsPos::from_sfen(sfen).expect(name);
                let res = solver.solve(&root);
                assert_eq!(
                    res.mate,
                    Some(true),
                    "{name} (simple={simple_mate}, threads={threads}) must be mate"
                );
                let cert = build_sigma_longest_cert(&mut solver, &root, &res.pv).unwrap_or_else(
                    || panic!("failed to build sigma-longest cert for {name} (simple={simple_mate}, threads={threads})"),
                );
                assert_eq!(
                    cert.pv.len(),
                    cert.root_height(),
                    "{name}: cert.pv.len() must equal root strategy height"
                );
                assert!(
                    res.pv.len() <= cert.root_height(),
                    "{name}: solver PV ({}) cannot exceed σ-longest height ({}) if following σ",
                    res.pv.len(),
                    cert.root_height()
                );
                if let Some(exp_len) = exact_plies {
                    assert_eq!(
                        res.pv.len(),
                        exp_len,
                        "{name} (simple={simple_mate}, threads={threads}): solver PV length mismatch"
                    );
                    assert_eq!(
                        cert.pv.len(),
                        exp_len,
                        "{name} (simple={simple_mate}, threads={threads}): cert PV length mismatch"
                    );
                }
                if name == "611ply_kotobuki" {
                    assert!(
                        cert.pv.len() >= 611,
                        "Kotobuki σ-longest PV must be >= 611 plies, got {}",
                        cert.pv.len()
                    );
                }
                queries.push((
                    format!("{name}[simple={simple_mate},t={threads}]"),
                    cert.encode_lean_line(&root),
                    true,
                    Some((cert.pv.len(), cert.nodes.len())),
                ));
            }
        }
    }

    // Negative soundness tests on `futile_rook_2p` (`"7lk/9/7S1/6R2/9/9/9/9/K8 b 2p 1"`):
    // Under the unique rook-check strategy `6dR -> 1dR`, White can either:
    // - drop `P*1b` (1-ply recapture checkmate -> 3-ply playout, suboptimal defender resistance), or
    // - drop `P*1c`, `1dRx1c`, `P*1b`, `1cRx1b` (5-ply playout, true σ-longest resistance).
    // Even though `[6dR->1dR, P*1b, 1dRx1b]` is a 100% legal checkmating sequence (ending in 0 evasions),
    // Lean's `--verify-futsuu-cert` MUST reject it both when `or_height = 5` and when `or_height` is
    // falsified to `3` (or inflated to `7`).
    {
        let root = FmrsPos::from_sfen("7lk/9/7S1/6R2/9/9/9/9/K8 b 2p 1").unwrap();
        let mut solver = Solver::new(SearchConfig {
            hash_mb: 16,
            threads: 1,
            ..Default::default()
        });
        let res = solver.solve(&root);
        let cert = build_sigma_longest_cert(&mut solver, &root, &res.pv).unwrap();
        assert_eq!(cert.root_height(), 5);

        // Locate the `Mate1` edge (`P*1b`) on `cert.nodes[0]` and promote it to an explicit `SigmaOrNode`
        // so that the 3-ply playout `[check_0, P*1b, m1]` walks explicit nodes end-to-end.
        let (short_ev, short_m1) = cert.nodes[0]
            .edges
            .iter()
            .find_map(|&(ev, targ)| match targ {
                SigmaEdgeTarget::Mate1(m1) => Some((ev, m1)),
                SigmaEdgeTarget::Node(_) | SigmaEdgeTarget::Dom(_) => None,
            })
            .expect("futile_rook_2p root must have a 1-ply Mate1 evasion (P*1b)");
        let short_pv = vec![cert.nodes[0].check_move, short_ev, short_m1];

        // Verify `short_pv` really is a legal 3-ply checkmating sequence!
        let end_short = root
            .move_forward(short_pv[0])
            .move_forward(short_pv[1])
            .move_forward(short_pv[2]);
        let mut rem_evs = Vec::new();
        end_short.generate_evasion_simple_fast(&mut rem_evs);
        assert!(rem_evs.is_empty(), "short_pv must end in checkmate");

        let mut expanded_nodes = cert.nodes.clone();
        let new_idx = expanded_nodes.len();
        for edge in &mut expanded_nodes[0].edges {
            if edge.0 == short_ev {
                edge.1 = SigmaEdgeTarget::Node(new_idx);
            }
        }
        expanded_nodes.push(SigmaOrNode {
            parent_idx: 0,
            parent_ev: short_ev,
            relax_hands: None,
            check_move: short_m1,
            or_height: 1,
            edges: Vec::new(),
        });

        // First sanity-check: with the true 5-ply `cert.pv`, `expanded_nodes` IS still 100% valid!
        queries.push((
            "futile_rook_2p_expanded_valid".to_string(),
            encode_sigma_cert_line_with_pv(&root, &expanded_nodes, &cert.pv),
            true,
            Some((5, expanded_nodes.len())),
        ));

        // Negative 1: true strategy (`or_height = 5`) + suboptimal-defender 3-ply `short_pv` -> REJECT!
        queries.push((
            "neg_suboptimal_defender_pv_height5".to_string(),
            encode_sigma_cert_line_with_pv(&root, &expanded_nodes, &short_pv),
            false,
            None,
        ));

        // Negative 2: falsified root `or_height = 3` + 3-ply `short_pv` -> REJECT (P*1c child has height 3 > 1)!
        let mut falsified_low = expanded_nodes.clone();
        falsified_low[0].or_height = 3;
        queries.push((
            "neg_falsified_low_height3".to_string(),
            encode_sigma_cert_line_with_pv(&root, &falsified_low, &short_pv),
            false,
            None,
        ));

        // Negative 3: inflated root `or_height = 7` -> REJECT (no child attains height 5)!
        let mut falsified_high = expanded_nodes;
        falsified_high[0].or_height = 7;
        queries.push((
            "neg_inflated_height7".to_string(),
            encode_sigma_cert_line_with_pv(&root, &falsified_high, &cert.pv),
            false,
            None,
        ));
    }

    let Some(lean_exe) = find_lean_exe() else {
        eprintln!(
            "Skipping Lean --verify-futsuu-cert subprocess check because lean/.lake/build/bin/fmrs does not exist"
        );
        return;
    };

    let mut child = Command::new(&lean_exe)
        .arg("--verify-futsuu-cert")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn Lean --verify-futsuu-cert");
    {
        let stdin = child.stdin.as_mut().unwrap();
        for (_, line, _, _) in &queries {
            writeln!(stdin, "{line}").unwrap();
        }
    }
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "Lean --verify-futsuu-cert process crashed:\nstderr:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout_s = String::from_utf8(out.stdout).unwrap();
    let out_lines: Vec<&str> = stdout_s.lines().collect();
    assert_eq!(
        out_lines.len(),
        queries.len(),
        "Lean --verify-futsuu-cert output line count mismatch"
    );

    for (idx, (&resp, (label, _, exp_ok, exp_meta))) in
        out_lines.iter().zip(queries.iter()).enumerate()
    {
        if *exp_ok {
            let (exp_len, exp_nodes) = exp_meta.unwrap();
            assert_eq!(
                resp,
                format!("OK len={exp_len} nodes={exp_nodes}"),
                "Lean rejected valid σ-longest certificate #{idx} ({label}): {resp}"
            );
        } else {
            assert!(
                resp.starts_with("ERR:"),
                "Lean unexpectedly accepted invalid certificate #{idx} ({label}): {resp}"
            );
        }
    }
}
