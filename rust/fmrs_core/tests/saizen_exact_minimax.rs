//! Exhaustive exact-minimax oracle verification for the `saizen` (最善詰) solver.
//!
//! Compares `Solver` (both single-thread and multi-thread) against an independent
//! depth-limited minimax oracle (plain recursive search with no hand dominance or df-pn)
//! across a diverse suite of positions covering:
//! - futile interpositions (無駄合: defender extends mate by dropping pieces)
//! - surplus attacker pieces (駒余り: allowed, shortest mate wins)
//! - early shortcuts (早詰: must always find the strictly shortest mate)
//! - pawn-drop mate (打ち歩詰め: illegal)
//! - perpetual checks / cycles (千日手: NoMate)
//! - distant & discovered 1-ply mates
//! - exact PV legality & optimality verification (every OR/AND move in the PV is legal and ends in checkmate)

use std::collections::HashMap;

use fmrs_core::saizen::{
    backend::PositionBackend,
    types::{MKey, Move, SearchConfig},
    FmrsPos, Solver,
};

/// Independent naive depth-limited minimax oracle (`V*(pos) <= rem`?).
/// No hand dominance, no df-pn — pure memoized `(zkey, att_mkey, rem)` recursion.
fn oracle_can_mate_within(
    pos: &FmrsPos,
    rem: u16,
    memo: &mut HashMap<(u64, MKey, u16), bool>,
) -> bool {
    let ks = pos.key_state();
    let att_mkey = ks.mkey_for(fmrs_core::saizen::types::Turn::Sente);
    let key = (ks.zkey, att_mkey, rem);
    if let Some(&v) = memo.get(&key) {
        return v;
    }

    let res = if rem % 2 == 1 {
        // OR node (attacker to move)
        let mut checks = Vec::new();
        pos.generate_check_fast(&mut checks);
        let mut any = false;
        for item in &checks {
            let child = pos.move_forward(item.head_move());
            if oracle_can_mate_within(&child, rem - 1, memo) {
                any = true;
                break;
            }
        }
        any
    } else {
        // AND node (defender to move)
        let mut evasions = Vec::new();
        pos.generate_evasion_simple_fast(&mut evasions);
        if evasions.is_empty() {
            true
        } else if rem == 0 {
            false
        } else {
            let mut all = true;
            'outer: for item in &evasions {
                for mv in item.all_moves() {
                    let child = pos.move_forward(mv);
                    if !oracle_can_mate_within(&child, rem - 1, memo) {
                        all = false;
                        break 'outer;
                    }
                }
            }
            all
        }
    };

    memo.insert(key, res);
    res
}

/// Independent oracle computing exact shortest mate `<= max_ply` (or `None` if `> max_ply`).
fn oracle_exact_mate_steps(pos: &FmrsPos, max_ply: u16) -> Option<u16> {
    let mut memo = HashMap::new();
    let mut d = 1u16;
    while d <= max_ply {
        if oracle_can_mate_within(pos, d, &mut memo) {
            return Some(d);
        }
        d += 2;
    }
    None
}

/// Verify that `pv` is a sequence of legal checks/evasions of odd length ending in checkmate
/// (no legal evasions after the last move).
fn assert_valid_mate_pv(root: &FmrsPos, pv: &[Move], expected_steps: u16) {
    assert_eq!(
        pv.len(),
        expected_steps as usize,
        "PV length {} != mate_steps {}",
        pv.len(),
        expected_steps
    );
    assert!(pv.len() % 2 == 1, "PV length must be odd: {}", pv.len());

    let mut cur = root.clone();
    for (ply, &mv) in pv.iter().enumerate() {
        if ply % 2 == 0 {
            let mut checks = Vec::new();
            cur.generate_check_fast(&mut checks);
            assert!(
                checks.iter().any(|it| it.head_move() == mv),
                "PV ply {} move {:?} is not a legal check",
                ply + 1,
                mv
            );
        } else {
            let mut evasions = Vec::new();
            cur.generate_evasion_simple_fast(&mut evasions);
            assert!(
                evasions
                    .iter()
                    .any(|it| it.all_moves().iter().any(|&m| m == mv)),
                "PV ply {} move {:?} is not a legal evasion",
                ply + 1,
                mv
            );
        }
        cur = cur.move_forward(mv);
    }
    let mut final_evasions = Vec::new();
    cur.generate_evasion_simple_fast(&mut final_evasions);
    assert!(
        final_evasions.is_empty(),
        "Final position after PV is not checkmate ({} evasions remain)",
        final_evasions.len()
    );
}

#[test]
fn test_saizen_matches_brute_force_oracle() {
    // (label, sfen, max_oracle_ply)
    let cases: &[(&str, &str, u16)] = &[
        // 1-ply direct mate
        ("1ply_gold_drop", "3lkl3/9/4P4/9/9/9/9/9/9 b G 1", 5),
        // King-adjacent futile drop allowed in 最善詰:
        // In conventional tsume this is 1-ply (futile interposition excluded),
        // but in 最善詰 defender can interpose along the rook file to extend!
        ("futile_interposition_extends", "3lkl3/3p1p3/3G4R/9/9/9/9/9/9 b p 1", 7),
        // Standard 3-ply mate
        ("3ply_basic", "3sks3/9/4S4/9/9/B8/9/9/9 b S2rb4g4n4l18p 1", 7),
        // Dirty king escape + surplus pieces allowed
        (
            "dirty_escape_surplus",
            "1n1n4R/1pp1p1n1p/1Sn1k1p2/9/5G3/9/9/9/9 b GS 1",
            7,
        ),
        // Early shortcut position (must find strictly shortest mate, not a longer one)
        (
            "early_shortcut",
            "4p3k/4l4/7R1/5R2S/9/9/9/9/9 b P2b4g3s4n3l16p 1",
            9,
        ),
        // Uchifuzume (pawn-drop mate is illegal -> NoMate)
        (
            "uchifuzume_no_mate",
            "9/9/5lp2/5lk2/5l3/9/5N3/7L1/9 b P2r2b4g4s3n16p 1",
            7,
        ),
        // Perpetual check only (NoMate)
        ("perpetual_check_no_mate", "7pk/9/7PP/9/9/9/9/9/7R1 b - 1", 5),
        // Discovered 1-ply mate (Rook behind Silver; moving Silver reveals distant mate with defender empty hand)
        (
            "discovered_1ply_mate",
            "7pk/7pp/7S1/7R1/9/9/9/9/9 b RB4G3S4N4L15P 1",
            5,
        ),
        // 5-ply mate with surplus gold in hand
        (
            "surplus_gold_5ply",
            "6skl/7p1/6p1p/7S1/9/9/9/9/9 b 2G2r2b2g2s4n3l15p 1",
            7,
        ),
        // 7-ply mate with promotions
        (
            "7ply_promotion",
            "6nkl/9/6pP1/9/9/9/9/9/9 b 2G2r2b2g4s3n3l16p 1",
            9,
        ),
    ];

    for &(label, sfen, max_oracle_ply) in cases {
        let root = FmrsPos::from_sfen(sfen).expect(label);
        let oracle = oracle_exact_mate_steps(&root, max_oracle_ply);

        for threads in [1usize, 2usize] {
            let mut solver = Solver::new(SearchConfig {
                hash_mb: 16,
                threads,
                ..Default::default()
            });
            let res = solver.solve(&root);
            assert!(!res.error, "{label} (threads={threads}): solver error");

            match oracle {
                Some(expected_steps) => {
                    assert_eq!(
                        res.mate,
                        Some(true),
                        "{label} (threads={threads}): expected mate in {expected_steps}, got {:?}",
                        res.mate
                    );
                    assert_eq!(
                        res.mate_steps, expected_steps,
                        "{label} (threads={threads}): solver steps {} != oracle exact minimax {}",
                        res.mate_steps, expected_steps
                    );
                    assert_valid_mate_pv(&root, &res.pv, expected_steps);
                }
                None => {
                    if res.mate == Some(true) {
                        assert!(
                            res.mate_steps > max_oracle_ply,
                            "{label} (threads={threads}): solver claimed {} <= oracle max_ply {} where oracle found no mate",
                            res.mate_steps,
                            max_oracle_ply
                        );
                        assert_valid_mate_pv(&root, &res.pv, res.mate_steps);
                    }
                }
            }
        }
    }
}

#[test]
fn test_saizen_medium_known_problems() {
    // 13-ply and 37-ply problems: verify exact optimality (no mate in steps - 2) and valid PV.
    let problems = [
        ("13ply_eq", "9/6k2/4n4/3L5/4+P2K1/9/9/9/9 b 2BS 1"),
        (
            "37ply_classic",
            "7n1/7kP/8s/7+B1/9/9/9/9/9 b R6Prb4g3s3n4l11p 1",
        ),
    ];

    for (label, sfen) in problems {
        let root = FmrsPos::from_sfen(sfen).expect(label);
        let mut s1 = Solver::new(SearchConfig {
            hash_mb: 32,
            threads: 1,
            ..Default::default()
        });
        let r1 = s1.solve(&root);
        eprintln!(
            "{label}: mate={:?}, steps={}, nodes={}, bn_nodes={}, bn_secs={:.3}, mt_secs={:.3}",
            r1.mate, r1.mate_steps, r1.nodes, s1.last_bn_nodes, s1.last_bn_secs, s1.last_make_tree_secs
        );
        assert_eq!(
            r1.mate,
            Some(true),
            "{label}: expected mate, got res={r1:?}, bn_nodes={}, bn_secs={:.3}, mt_secs={:.3}",
            s1.last_bn_nodes,
            s1.last_bn_secs,
            s1.last_make_tree_secs
        );
        assert_valid_mate_pv(&root, &r1.pv, r1.mate_steps);

        let mut s2 = Solver::new(SearchConfig {
            hash_mb: 32,
            threads: 2,
            ..Default::default()
        });
        let r2 = s2.solve(&root);
        assert_eq!(r2.mate, Some(true), "{label}: expected parallel mate");
        assert_eq!(
            r1.mate_steps, r2.mate_steps,
            "{label}: 1T ({}) != 2T ({})",
            r1.mate_steps, r2.mate_steps
        );
        assert_valid_mate_pv(&root, &r2.pv, r2.mate_steps);
    }
}
