use std::collections::HashSet;

use fmrs_core::futsuu::{FmrsPos, PositionBackend, SearchConfig, Solver};

fn assert_valid_nodup_checkmate_pv(sfen: &str, pv: &[fmrs_core::futsuu::Move]) {
    assert!(!pv.is_empty(), "PV must not be empty for sfen={sfen}");
    assert_eq!(pv.len() % 2, 1, "checkmating PV must have odd length");

    let mut pos = FmrsPos::from_sfen(sfen).expect("valid SFEN");
    let root_tn = pos.turn();
    let def_tn = root_tn.flip();
    let mut visited = HashSet::new();
    visited.insert((pos.zkey(), pos.mkey(root_tn), pos.mkey(def_tn), pos.turn()));

    let mut dummy_tbase = fmrs_core::futsuu::tbase::TBase::new(1);
    for (ply, &mv) in pv.iter().enumerate() {
        if ply % 2 == 0 {
            let checks = pos.generate_check(&mut dummy_tbase);
            assert!(
                checks.iter().any(|it| it.head_move() == mv),
                "illegal attacker check {} at ply {ply}",
                mv.to_sfen()
            );
        } else {
            let evasions = pos.generate_evasion_simple(&mut dummy_tbase);
            assert!(
                evasions
                    .iter()
                    .flat_map(|it| it.all_moves())
                    .any(|em| em == mv),
                "illegal defender evasion {} at ply {ply}",
                mv.to_sfen()
            );
        }
        pos = pos.move_forward(mv);
        let full_state = (pos.zkey(), pos.mkey(root_tn), pos.mkey(def_tn), pos.turn());
        assert!(
            visited.insert(full_state),
            "duplicate full position encountered in PV after ply {ply}"
        );
    }

    let rem_evasions = pos.generate_evasion_simple(&mut dummy_tbase);
    assert!(
        rem_evasions.is_empty(),
        "terminal position of PV still has {} legal evasion group(s)",
        rem_evasions.len()
    );
}

#[test]
fn trailing_futile_interposition_not_subtracted_from_steps() {
    // 1a=k, 2a=l, 2c=S (guards 1b/2b/3b), 3d=R:
    // - With 1p: 1. 3d1d -> 2. P*1b (or P*1c) -> 3. recapture = 3 plies (0 legal evasions).
    // - With 2p: 1. 3d1d -> 2. P*1c -> 3. 1d1c+ -> 4. P*1b -> 5. 1c1b = 5 plies (0 legal evasions).
    let cases = [
        ("7lk/9/7S1/6R2/9/9/9/9/K8 b p 1", 3u16),
        ("7lk/9/7S1/6R2/9/9/9/9/K8 b 2p 1", 5u16),
    ];
    for (sfen, expected_steps) in cases {
        for threads in [1, 2] {
            let mut solver = Solver::new(SearchConfig {
                hash_mb: 16,
                threads,
                ..Default::default()
            });
            let root = FmrsPos::from_sfen(sfen).unwrap();
            let res = solver.solve(&root);
            assert_eq!(res.mate, Some(true));
            assert_eq!(res.mate_steps as usize, res.pv.len());
            assert_eq!(
                res.mate_steps,
                expected_steps,
                "sfen={sfen} threads={threads} pv={:?}",
                res.pv.iter().map(|m| m.to_sfen()).collect::<Vec<_>>()
            );
            assert_valid_nodup_checkmate_pv(sfen, &res.pv);
        }
    }
}

#[test]
fn meta_shinsekai_endgame_ikkan_ryu_leaf_and_full_steps() {
    // ib063「メタ新世界」(山本昭一, 941手) の終盤局面:
    // - 930手目局面: 残り公称11手＋終端合駒2手＝13手（一間龍チェックメイト葉を含む）
    // - 880手目局面: 残り公称61手以上
    let sfen_930 = "1+RS6/3b2+p1B/N1N1p4/2pL1L1n1/G2p3g1/3SL+p3/k8/N1g2+p3/9 b Srgsl12p 1";
    let sfen_880 = "1g1R5/1S2k1+p1B/N1N1p4/2p2L1n1/1g1p2+pg1/2sSL4/9/N1g2+p3/9 b 2Lrbs12p 1";
    for threads in [1, 4] {
        let mut solver = Solver::new(SearchConfig {
            hash_mb: 64,
            threads,
            ..Default::default()
        });
        let root_930 = FmrsPos::from_sfen(sfen_930).unwrap();
        let res_930 = solver.solve(&root_930);
        assert_eq!(res_930.mate, Some(true));
        assert_eq!(res_930.mate_steps as usize, res_930.pv.len());
        assert_eq!(res_930.mate_steps, 13);
        assert_valid_nodup_checkmate_pv(sfen_930, &res_930.pv);

        let root_880 = FmrsPos::from_sfen(sfen_880).unwrap();
        let res_880 = solver.solve(&root_880);
        assert_eq!(res_880.mate, Some(true));
        assert_eq!(res_880.mate_steps as usize, res_880.pv.len());
        assert!(
            res_880.mate_steps >= 61,
            "expected >= 61 plies, got {}",
            res_880.mate_steps
        );
        assert_valid_nodup_checkmate_pv(sfen_880, &res_880.pv);
    }
}

#[test]
fn defender_prefers_longest_over_avoiding_surplus() {
    // 攻方盤上0枚・持駒角1枚・玉方持駒なしの初手七種移動合局面:
    // 玉方が歩・桂・香を省略すれば駒余りなしの17手早詰があるが、
    // 最長逃れ（1位の目標）を優先すれば七種合すべてが発生して45手詰（駒余りあり）となる。
    let sfen =
        "1p1nps1r1/5+p1b1/1s1l1+p3/2p5l/3p4l/3n3gl/n+p1+ps3n/p+p+pgr+p2p/g+p+p+p+p+pgsk b B 1";
    for threads in [1, 4] {
        let mut solver = Solver::new(SearchConfig {
            hash_mb: 64,
            threads,
            ..Default::default()
        });
        let root = FmrsPos::from_sfen(sfen).unwrap();
        let res = solver.solve(&root);
        assert_eq!(res.mate, Some(true), "threads={threads}");
        assert_eq!(
            res.mate_steps,
            45,
            "threads={threads}: defender must maximize length (45) ahead of avoiding surplus (17), pv={:?}",
            res.pv.iter().map(|m| m.to_sfen()).collect::<Vec<_>>()
        );
        assert_eq!(res.pv.len(), 45);
        assert!(res.redundant, "45-ply optimal line has surplus pieces");
        assert_valid_nodup_checkmate_pv(sfen, &res.pv);
    }
}
