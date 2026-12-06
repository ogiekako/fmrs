//! Fast ordinary-tsume (`fmrs_core::futsuu`) solver integration tests.

use fmrs_core::futsuu::proof::pv_has_no_duplicate_positions;
use fmrs_core::futsuu::{FmrsPos, PositionBackend, SearchConfig, Solver};

fn verify_pv_ends_in_mate(sfen: &str, pv: &[fmrs_core::futsuu::Move]) {
    let root = FmrsPos::from_sfen(sfen).expect("valid sfen");
    assert!(
        pv_has_no_duplicate_positions(&root, pv),
        "PV must not contain duplicate full positions"
    );
    let mut pos = root;
    assert!(!pv.is_empty(), "PV must not be empty");
    assert_eq!(pv.len() % 2, 1, "PV length must be odd");
    for (i, &mv) in pv.iter().enumerate() {
        let mut items = Vec::new();
        if i % 2 == 0 {
            pos.generate_check_fast(&mut items);
            assert!(
                items.iter().any(|it| it.head_move() == mv),
                "ply {i}: attacker move {mv:?} is not a legal check"
            );
        } else {
            pos.generate_evasion_simple_fast(&mut items);
            assert!(
                items.iter().any(|it| it.all_moves().contains(&mv)),
                "ply {i}: defender move {mv:?} is not a legal evasion"
            );
        }
        pos = pos.move_forward(mv);
    }
    let mut term_ev = Vec::new();
    pos.generate_evasion_simple_fast(&mut term_ev);
    assert!(term_ev.is_empty(), "final position must be checkmate");
}

#[test]
fn test_futsuu_mate_and_pv_validity() {
    let cases = [
        (
            "sample_classic_3",
            "3sks3/9/4S4/9/9/B8/9/9/9 b S2rb4g4n4l18p 1",
        ),
        (
            "yane_2_5",
            "7nl/7k1/6p2/6S1p/9/9/9/9/9 b GS2r2b3g2s3n3l16p 1",
        ),
        (
            "lances_11",
            "4k4/9/PPPPPPPPP/9/9/9/9/9/9 b B4L2rb4g4s4n9p 1",
        ),
        (
            "37ply_classic",
            "7n1/7kP/8s/7+B1/9/9/9/9/9 b R6Prb4g3s3n4l11p 1",
        ),
    ];

    for threads in [1usize, 2usize] {
        let mut solver = Solver::new(SearchConfig {
            hash_mb: 32,
            threads,
            use_ml_ordering: true,
            ..Default::default()
        });
        for (name, sfen) in cases {
            let root = FmrsPos::from_sfen(sfen).expect(name);
            let res = solver.solve(&root);
            assert_eq!(
                res.mate,
                Some(true),
                "{name} (threads={threads}) should be mate"
            );
            assert!(res.mate_steps > 0 && res.mate_steps % 2 == 1);
            verify_pv_ends_in_mate(sfen, &res.pv);
        }
    }
}

#[test]
fn test_futsuu_no_mate_cases() {
    let no_mate_cases = [
        // 打ち歩詰め回避（不詰）
        (
            "drop_pawn_mate",
            "9/9/5lp2/5lk2/5l3/9/5N3/7L1/9 b P2r2b4g4s3n16p 1",
        ),
        // 王手なし
        ("no_checks", "4k4/9/9/9/9/9/9/9/9 b 2r2b4g4s4n4l18p 1"),
    ];

    let mut solver = Solver::new(SearchConfig {
        hash_mb: 16,
        threads: 1,
        use_ml_ordering: true,
        ..Default::default()
    });
    for (name, sfen) in no_mate_cases {
        let root = FmrsPos::from_sfen(sfen).expect(name);
        let res = solver.solve(&root);
        assert_eq!(res.mate, Some(false), "{name} should be no-mate");
    }
}
