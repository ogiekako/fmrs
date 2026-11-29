use fmrs_core::futsuu::perfection::{
    BoundedDfPn, ConventionalVerifier, PerfectionConfig, PerfectionStatus,
};
use fmrs_core::futsuu::{FmrsPos, PositionBackend, SearchConfig, Solver};

// The rook interposition after B*7h is futile, but the king may escape to 5g.
const KING_ESCAPE: &str = "1+P+P2+p2p/1+P+P1P2+p+r/+P2G2+S2/1N3+P1G1/1p+N+ng1+Pp+l/4k1B+s1/2+P2+lS+PL/+s6P1/1+p2+n+pG+L1 b Br 1";
const SHORTER_ATTACK: &str = "1+P+P2+p2p/1+P+P1P2+p+r/+P2G2+S1+n/1N3+P1G1/1p+N+ng1+Pp+l/4k1B2/2+P2+lS+PL/+s6P1/1+p2+s+pG+L1 b Br 1";
const DEFENDED_DROP: &str = "2s6/n1l6/g+NP6/sSL6/1lRp1+Rpp1/k8/1PBN1gl2/2K6/+pN3+B3 b 2gs12p 1";
const REMOTE_DEFENDED_DROP: &str = "8K/1sl6/g+PS3+p+p+P/1NLg4p/ngRL1R1+p1/k5+P2/1PBN1+Pl1+p/+p1+B2+p+p1+P/1N2+p4 b g2s3p 1";

#[test]
fn futile_block_does_not_hide_a_longer_king_escape() {
    let root = FmrsPos::from_sfen(KING_ESCAPE).unwrap();
    let mut bounded = BoundedDfPn::new();
    let (steps, _) = bounded.prove_tsume_mate_within(&root, 13, None, false, 30_000);
    assert_eq!(steps, Some(11));

    let mut solver = Solver::new(SearchConfig {
        hash_mb: 8,
        use_cycle_skip: false,
        node_limit: Some(30_000),
        ..Default::default()
    });
    let solution = solver.solve(&root);
    assert_eq!(solution.mate, Some(true));
    assert_eq!(solution.mate_steps, 11);
    assert_eq!(solution.pv[1].to_sfen(), "5f5g");

    let mut verifier = ConventionalVerifier::new_strict_formal(PerfectionConfig::default());
    let report = verifier.evaluate(&root);
    assert_eq!(report.status, PerfectionStatus::RedundantHand);
    assert_eq!(report.mate_steps, 11);
}

#[test]
fn restoring_the_king_escape_can_change_the_shortest_attack() {
    let root = FmrsPos::from_sfen(SHORTER_ATTACK).unwrap();
    let mut solver = Solver::new(SearchConfig {
        hash_mb: 8,
        use_cycle_skip: false,
        node_limit: Some(30_000),
        ..Default::default()
    });
    let solution = solver.solve(&root);
    assert_eq!(solution.mate, Some(true));
    assert_eq!(solution.mate_steps, 7);
    assert_eq!(solution.pv[0].to_sfen(), "B*4e");
}

#[test]
fn futile_move_block_does_not_hide_a_defended_drop() {
    let root = FmrsPos::from_sfen(DEFENDED_DROP).unwrap();
    let mut bounded = BoundedDfPn::new();
    let (steps, _) = bounded.prove_tsume_mate_within(&root, 13, None, false, 30_000);
    assert_eq!(steps, Some(7));

    let mut solver = Solver::new(SearchConfig {
        hash_mb: 8,
        use_cycle_skip: false,
        node_limit: Some(30_000),
        ..Default::default()
    });
    let solution = solver.solve(&root);
    assert_eq!(solution.mate, Some(true));
    assert_eq!(solution.mate_steps, 7);
    assert!(solution.pv[1].is_drop());
    assert_eq!(solution.pv[3].to_sfen(), "8e8f");

    let mut verifier = ConventionalVerifier::new_strict_formal(PerfectionConfig::default());
    let report = verifier.evaluate(&root);
    assert_eq!(report.status, PerfectionStatus::RedundantHand);
    assert_eq!(report.mate_steps, 7);
}

#[test]
fn short_proof_is_checked_before_deeper_remote_interpositions() {
    let root = FmrsPos::from_sfen(REMOTE_DEFENDED_DROP).unwrap();
    let mut bounded = BoundedDfPn::new();
    let (steps, _) = bounded.prove_tsume_mate_within(&root, 7, None, false, 16_384);
    assert_eq!(steps, Some(7));

    let mut solver = Solver::new(SearchConfig {
        hash_mb: 8,
        use_cycle_skip: false,
        node_limit: Some(30_000),
        ..Default::default()
    });
    let solution = solver.solve(&root);
    assert_eq!(solution.mate, Some(true));
    assert_eq!(solution.mate_steps, 7);
    assert!(solution.pv[1].is_drop());

    let mut verifier = ConventionalVerifier::new_strict_formal(PerfectionConfig::default());
    assert_eq!(verifier.evaluate(&root).mate_steps, 7);
}
