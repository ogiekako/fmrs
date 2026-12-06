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
use fmrs_core::futsuu::proof::{disproof_koma, proof_koma};
use fmrs_core::futsuu::types::{MKey, Turn, FU, GI, HI, KA, KE, KI, KY};
use fmrs_core::futsuu::{PositionBackend, SearchConfig, Solver};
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
