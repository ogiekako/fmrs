use std::time::Duration;

use criterion::{black_box, criterion_group, criterion_main, Criterion};
use fmrs::solver::{solve, Algorithm};
use fmrs_core::memo::Memo;
use fmrs_core::piece::{Color, Kind};
use fmrs_core::position::advance::advance::advance_aux;
use fmrs_core::position::advance::attack_prevent::attacker;
use fmrs_core::position::advance::pinned::pinned;
use fmrs_core::position::bitboard::reachable;
use fmrs_core::position::position::PositionAux;
use fmrs_core::position::{checked, AdvanceOptions, Position, Square};
use fmrs_core::search::canonicalize::{canonical_digest_for_smoke, canonicalize_attacker_goldish};
use fmrs_core::sfen::decode_position;
use fmrs_core::solve::low_mem_standard::low_mem_standard_solve;
use fmrs_core::solve::one_way::one_way_mate_steps;
use fmrs_core::solve::standard_solve::standard_solve;
use pprof::criterion::{Output, PProfProfiler};
use rand::Rng;
use rand::{rngs::SmallRng, SeedableRng};

fn bench_black_advance(c: &mut Criterion) {
    let mut black_position = decode_position(include_str!("../problems/ofm-139_5.sfen")).unwrap();
    let mut result = vec![];
    let mut memo = Memo::default();
    advance_aux(&mut black_position, &AdvanceOptions::default(), &mut result).unwrap();
    c.bench_function("black_advance", |b| {
        b.iter(|| {
            result.clear();
            memo.clear();
            advance_aux(&mut black_position, &AdvanceOptions::default(), &mut result).unwrap();
            // FIXME
            // assert_eq!(result.len(), 66);
        })
    });
}

fn bench_white_advance(c: &mut Criterion) {
    let mut white_positions = [
        ("B+l+pn1+pR+p1/+lR7/3+p+p+p1+p1/2+p1+p4/3+p1+p1+p+l/2n+B+p2+p1/3+p+p1k1g/7s1/3gs1+p2 w GSNgsnlp 1", 42),
        ("B+l+pn1+pR+p1/+l8/3+p+p+pB+p1/2+p1+p4/3+p1+p1+p+l/2n1+p2+p1/1+R1+p+p1k1g/7s1/3gs1+p2 w GSNgsnlp 1", 49),
        ("B+l+pn1+pR+p1/+lR7/3+p+p+pB+p1/2+p1+p4/3+p1+p1+p+l/2n1+p2+p1/3+p+p1k1g/7s1/3gs1+pN1 w GSgsnlp 1", 9),
    ].map(|x|(decode_position(x.0).unwrap(), x.1));

    let mut result = vec![];

    advance_aux(
        &mut white_positions[0].0,
        &AdvanceOptions::default(),
        &mut result,
    )
    .unwrap();
    c.bench_function("white_advance", |b| {
        b.iter(|| {
            for (white_position, want) in white_positions.iter_mut() {
                result.clear();
                advance_aux(
                    black_box(white_position),
                    &AdvanceOptions::default(),
                    black_box(&mut result),
                )
                .unwrap();
                assert_eq!(result.len(), *want);
            }
        })
    });
}

fn bench_black_pinned(c: &mut Criterion) {
    let mut black_position =
        decode_position("8l/l1SS1PGP1/1PPNP1Pp1/R1g5k/9/2s1gnbsP/3nN4/1lg3l2/K2+B2r2 b 8P2p 1")
            .unwrap();
    let mut result = vec![];
    c.bench_function("black_pinned", |b| {
        b.iter(|| {
            advance_aux(
                black_box(&mut black_position),
                &AdvanceOptions::default(),
                black_box(&mut result),
            )
            .unwrap()
        })
    });
}

fn bench_solve3(c: &mut Criterion) {
    let mut position = decode_position("B+l+pn1+pR+p1/+lR7/3+p+p+pB+p1/2+p1+p4/3+p1+p1+p+l/2n1+p2+p1/3+p+p1k1g/7s1/3gs2+p1 b GSgs2nlp 1").unwrap();
    let mut result = vec![];
    c.bench_function("solve3", |b| {
        b.iter(|| {
            advance_aux(
                black_box(&mut position),
                &AdvanceOptions::default(),
                black_box(&mut result),
            )
            .unwrap()
        })
    });
}

fn bench_oneway(c: &mut Criterion) {
    let mut positions = [
        (decode_position("B+l+pn1+pR+p1/+lR7/3+p+p+pB+p1/2+p1+p4/3+p1+p1+p+l/2n1+p2+p1/3+p+p1k1g/7s1/3gs2+p1 b GSgs2nlp 1").unwrap(), false),
        (decode_position("B+l+pn1+pR+p1/+lR7/3+p+p+p+B+p1/2+p1+p4/3+p1+p1+p+l/2n1+p2+p1/2n+p+p1k1g/7s1/1K1gs2+p1 b GSgsnlp 1").unwrap(), false),
        (decode_position(include_str!("../problems/diamond.sfen")).unwrap(), true),
    ];
    c.bench_function("oneway", |b| {
        b.iter(|| {
            positions.iter_mut().for_each(|(position, is_ok)| {
                assert_eq!(
                    one_way_mate_steps(black_box(position), &mut vec![]).is_ok(),
                    *is_ok
                )
            })
        })
    });
}

fn random_positions(rng: &mut SmallRng, len: usize) -> Vec<Position> {
    random_positions_with_filter(rng, len, |_| true)
}

fn random_positions_with_filter<F: Fn(&mut Position) -> bool>(
    rng: &mut SmallRng,
    len: usize,
    ok: F,
) -> Vec<Position> {
    let mut positions = vec![];
    while positions.len() < len {
        let mut position = Position::default();

        let hand_prob = rng.gen_range(0.0..0.7);
        let mut pieces = [18, 4, 4, 4, 4, 2, 2, 2];
        let mut remaining = 40;
        let mut put_king_color = None;
        while remaining > 0 {
            let i = rng.gen_range(0..pieces.len());
            if pieces[i] == 0 {
                continue;
            }
            let c: Color = rng.gen();
            let k = Kind::from_index(i);

            if rng.gen_bool(hand_prob) && k.is_hand_piece() {
                position.hands_mut().add(c, k);
                pieces[i] -= 1;
                remaining -= 1;
                continue;
            }
            let pos: Square = rng.gen();
            if position.get(pos).is_some() {
                continue;
            }
            if k == Kind::King {
                if put_king_color == Some(c) {
                    continue;
                } else if put_king_color.is_none() {
                    put_king_color = Some(c);
                }
            }

            if rng.gen() && k.can_promote() {
                position.set(pos, c, k.promote().unwrap());
            } else {
                position.set(pos, c, k);
            }
            pieces[i] -= 1;
            remaining -= 1;
        }
        if !ok(&mut position) {
            continue;
        }
        positions.push(position);
    }
    positions
}

fn bench_reachable(c: &mut Criterion) {
    let mut rng = SmallRng::seed_from_u64(20241211182711);
    let positions = random_positions(&mut rng, 300);
    let mut test_cases = vec![];
    for position in positions {
        let (color, pos, kind) = loop {
            let pos: Square = rng.gen();
            if let Some((color, kind)) = position.get(pos) {
                break (color, pos, kind);
            }
        };
        let capture_same_color: bool = rng.gen();
        test_cases.push((
            PositionAux::new(position, None),
            color,
            pos,
            kind,
            capture_same_color,
        ));
    }

    c.bench_function("reachable", |b| {
        b.iter_with_setup(
            || test_cases.clone(),
            |mut test_cases| {
                test_cases.iter_mut().for_each(
                    |(position, color, pos, kind, capture_same_color)| {
                        let bb = reachable(position, *color, *pos, *kind, *capture_same_color);
                        black_box(bb);
                    },
                )
            },
        )
    });
}

fn bench_attacker(c: &mut Criterion) {
    let mut rng = SmallRng::seed_from_u64(202412251401);
    let positions = random_positions_with_filter(&mut rng, 300, |position| {
        let position_aux = PositionAux::new(position.clone(), None);
        position_aux.checked_slow(Color::WHITE)
    });
    let mut test_cases = vec![];
    for position in positions {
        test_cases.push(PositionAux::new(position, None));
    }

    c.bench_function("attacker", |b| {
        b.iter_with_setup(
            || test_cases.clone(),
            |mut test_cases| {
                test_cases.iter_mut().for_each(|position| {
                    attacker(position, Color::WHITE, false);
                    attacker(position, Color::WHITE, true);
                })
            },
        )
    });
}

fn bench_canonicalize(c: &mut Criterion) {
    // 様々な goldish 占有パターンをカバー:
    // - empty: goldish なし (early-exit パス)
    // - all_propawn: 全部 ProPawn (skip 連続)
    // - mixed_few: 3 マス、異種別
    // - mixed_many: 8 マス、異種別 (一番重い)
    // - fallback_lance: 白持駒 Pawn 0 → Lance fallback
    let sfens = [
        "8k/9/9/9/9/9/9/9/B8 b 4r3b4g4s4n4l18p 1",
        "8k/9/9/9/9/9/9/9/+P+P+P6 b 4r4b4g4s4n4l15p 1",
        "8k/9/9/9/9/9/9/9/G+S+N6 b 4r4b3g3s3n4l16p 1",
        "8k/9/9/9/9/9/G+S+N+L+SG3/+N+L+SG5/9 b 4r4b1gs2n2l13p 1",
        "8k/9/9/9/9/9/9/9/G8 b 4r4b3g4s4n4l 1",
    ];
    let positions: Vec<PositionAux> = sfens.iter().map(|s| decode_position(s).unwrap()).collect();
    c.bench_function("canonicalize_attacker_goldish", |b| {
        b.iter_with_setup(
            || positions.clone(),
            |mut ps| {
                for p in ps.iter_mut() {
                    canonicalize_attacker_goldish(black_box(p));
                }
            },
        )
    });

    // 個別ケース測定 (heavy path のみを切り出し)。
    let heavy = decode_position("8k/9/9/9/9/9/G+S+N+L+SG3/+N+L+SG5/9 b 4r4b1gs2n2l13p 1").unwrap();
    c.bench_function("canonicalize_attacker_goldish_heavy", |b| {
        b.iter_with_setup(
            || heavy.clone(),
            |mut p| canonicalize_attacker_goldish(black_box(&mut p)),
        )
    });

    let empty = decode_position("8k/9/9/9/9/9/9/9/B8 b 4r3b4g4s4n4l18p 1").unwrap();
    c.bench_function("canonicalize_attacker_goldish_empty", |b| {
        b.iter_with_setup(
            || empty.clone(),
            |mut p| canonicalize_attacker_goldish(black_box(&mut p)),
        )
    });

    // Mutation-free digest 計算 (memo lookup 時のホットパス)。
    c.bench_function("canonical_digest_for_smoke", |b| {
        b.iter(|| {
            for p in &positions {
                black_box(canonical_digest_for_smoke(black_box(p)));
            }
        })
    });
    c.bench_function("canonical_digest_for_smoke_heavy", |b| {
        b.iter(|| black_box(canonical_digest_for_smoke(black_box(&heavy))))
    });
    c.bench_function("canonical_digest_for_smoke_empty", |b| {
        b.iter(|| black_box(canonical_digest_for_smoke(black_box(&empty))))
    });
}

fn bench_pinned300(c: &mut Criterion) {
    let mut rng = SmallRng::seed_from_u64(202412131444);
    let positions = random_positions(&mut rng, 700);

    let mut test_cases = vec![];
    for position in positions {
        let king_color: Color = rng.gen();

        let mut position_aux = PositionAux::new(position.clone(), None);
        if checked(&mut position_aux, king_color) {
            continue;
        }

        let blocker_color: Color = rng.gen();
        test_cases.push((position_aux, king_color, blocker_color));
        if test_cases.len() >= 300 {
            break;
        }
    }
    assert_eq!(300, test_cases.len());

    c.bench_function("pinned300", |b| {
        b.iter_with_setup(
            || test_cases.clone(),
            |mut test_cases| {
                test_cases
                    .iter_mut()
                    .for_each(|(position, king_color, blocker_color)| {
                        let pinned = pinned(position, *king_color, *blocker_color);
                        black_box(pinned);
                    });
            },
        )
    });
}

fn bench_near_mate(c: &mut Criterion) {
    // Positions 15 moves before mate for 10 problems (≤3000 steps, excluding
    // ofm-139_5.sfen). Generated once via `fmrs solve-bench --n 15 <files...>`
    // and hardcoded here so the benchmark does not re-solve the full problem.
    let sfens: &[(&str, u16)] = &[
        (
            "4l1+P2/3+P1n3/S3p1+L2/1S1G1p2G/3L3kS/1N1p1l1B1/B4N2R/1P1g1K1p1/PNP1P3P b rgs7p 1",
            15,
        ), // diamond (55)
        (
            "ggssn2p1/lgssn3l/2b6/5N3/+R2+l5/8k/6+n2/2g4L1/KBr3PP1 b 2P13p 1",
            15,
        ), // forest-05-13_57
        (
            "s2B5/1L1S5/1PPPPL2R/1+l5N1/P6N1/2k4N1/7N1/1pgg2g2/K5+Br1 b g2sl12p 1",
            15,
        ), // forest-06-10_97
        (
            "9/G2s4G/LLpNGNpPP/4L4/1sN3N2/1g1bpb1ss/1pk3P2/P2PPP3/1PP5K b 2rl5p 1",
            15,
        ), // forest-06-12_361
        (
            "9/6GGr/S1ssggN1b/pL7/4P1P1K/2PP1P3/kPpll1pp+B/+n8/L3+n1+nsr b 2P6p 1",
            15,
        ), // morishige_1461
        (
            "4GS2l/4S1Bp1/3N1N1N1/ssg1gp3/3gl3+R/3+npk2K/PPP5b/3P2l1r/4P4 b L3P7p 1",
            15,
        ), // morishige_1965
        ("9/9/9/9/5S1gN/8N/7G1/6NNk/6G2 b 2r2bg3s4l18p 1", 15), // ogiekako-no-pawn-smoke-43
        (
            "r2GSG3/3S1S3/+BPN1N+LLg1/2pp3ps/K2N5/4P1P2/BgN3p1P/r1l3l2/5k1P1 b P8p 1",
            15,
        ), // shichiro_1001
        (
            "gpn1+P2nl/p2g4+R/1lp1sp1G1/1b1l5/P1gl5/1P1s1N2K/2Pk5/4PPNP+B/3P2s1r b Ps5p 1",
            15,
        ), // wfp-56-12_2571
        (
            "lgn1s2gl/p2+p5/1gp1sp1G1/1s1l5/k1bl4+R/3n1N2K/1P6+B/2P1PPNP1/3P2s1r b P7p 1",
            15,
        ), // wfp-56-12a_2683
    ];
    let positions: Vec<PositionAux> = sfens
        .iter()
        .map(|(s, _)| decode_position(s).unwrap())
        .collect();
    c.bench_function("near_mate", |b| {
        b.iter(|| {
            for (position, &(_, mate_in)) in positions.iter().zip(sfens.iter()) {
                let result = low_mem_standard_solve(black_box(position.clone()), 1, true).unwrap();
                debug_assert_eq!(result.mate_in(), Some(mate_in));
            }
        })
    });
}

fn bench_solve97(c: &mut Criterion) {
    let position = decode_position(include_str!("../problems/forest-06-10_97.sfen")).unwrap();
    let n_samples = 3;
    let mut times = vec![];
    for _ in 0..n_samples {
        let start = std::time::Instant::now();
        let solutions = standard_solve(position.clone(), 1, true)
            .unwrap()
            .solutions();
        debug_assert_eq!(1, solutions.len());
        debug_assert_eq!(97, solutions[0].len());

        times.push(start.elapsed());
    }
    let mut i = 0;
    c.bench_function("bench_solve97", |b| {
        b.iter(|| {
            let start = std::time::Instant::now();
            while start.elapsed() < times[i] / 1_000 {}
            i = (i + 1) % n_samples;
        })
    });
}

fn bench_heavy_problem(
    c: &mut Criterion,
    name: &str,
    sfen: &str,
    steps: usize,
    n_samples: usize,
    algo: Algorithm,
) {
    let position = decode_position(sfen).unwrap();
    let mut times = vec![];
    for _ in 0..n_samples {
        let start = std::time::Instant::now();
        let solutions = solve(position.clone(), 1.into(), algo, None).unwrap();
        assert_eq!(1, solutions.len());
        assert_eq!(steps, solutions[0].len());

        times.push(start.elapsed());
        assert!(times[0] > Duration::from_millis(100));
    }
    let mut i = 0;
    c.bench_function(name, |b| {
        b.iter(|| {
            let start = std::time::Instant::now();
            while start.elapsed() < times[i] / 1_000_000 {}
            i = (i + 1) % n_samples;
        })
    });
}

fn bench_jugemu(c: &mut Criterion) {
    bench_heavy_problem(
        c,
        "bench_jugemu",
        include_str!("../problems/jugemu_gentei_kai_36607.sfen"),
        36607,
        1,
        Algorithm::Standard,
    );
}

fn bench_1461(c: &mut Criterion) {
    bench_heavy_problem(
        c,
        "bench_1461",
        include_str!("../problems/morishige_1461.sfen"),
        1461,
        1,
        Algorithm::Standard,
    );
}

fn bench_1965(c: &mut Criterion) {
    bench_heavy_problem(
        c,
        "bench_1965",
        include_str!("../problems/morishige_1965.sfen"),
        1965,
        2,
        Algorithm::Standard,
    );
}

fn bench_bataco(c: &mut Criterion) {
    bench_heavy_problem(
        c,
        "bench_bataco",
        include_str!("../problems/bataco_4247.sfen"),
        4247,
        1,
        Algorithm::Parallel,
    );
}

fn run_backward_search_bench(args: &[&str]) -> Duration {
    let binary = env!("CARGO_BIN_EXE_fmrs");
    let start = std::time::Instant::now();
    let status = std::process::Command::new(binary)
        .args(args)
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .expect("failed to run fmrs");
    assert!(status.success(), "fmrs exited with {:?}", status.code());
    start.elapsed()
}

fn bench_backward_search(c: &mut Criterion) {
    let tmp_log = std::env::temp_dir().join("bench-backward-seeds.jsonl");
    let _ = std::fs::remove_file(&tmp_log);
    let elapsed = run_backward_search_bench(&[
        "single-king-smoke",
        "ideal-backward",
        "--max-step",
        "21",
        "--parallel",
        "8",
        "--seed-limit",
        "15",
        "--random-seed",
        "42",
        "--no-pawn",
        "--max-promoted-pct",
        "15",
        "--seed-result-log",
        tmp_log.to_str().unwrap(),
    ]);
    let _ = std::fs::remove_file(&tmp_log);

    let mut i = 0;
    let times = [elapsed];
    c.bench_function("bench_backward_search", |b| {
        b.iter(|| {
            let start = std::time::Instant::now();
            while start.elapsed() < times[i] / 1_000_000 {}
            i = (i + 1) % times.len();
        })
    });
}

fn bench_backward_search_seed_sfen(c: &mut Criterion) {
    let elapsed = run_backward_search_bench(&[
        "single-king-smoke",
        "ideal-backward",
        "--max-step",
        "11",
        "--parallel",
        "8",
        "--no-pawn",
        "--max-promoted-pct",
        "34",
        "--max-promoted-pct-after-step",
        "4",
        "--seed-result-log",
        "/dev/null",
        "--seed-sfen",
        "4k4/4+N4/9/9/9/4L4/9/9/9 w 2r2b4g4s3n3l18p 1",
    ]);

    let mut i = 0;
    let times = [elapsed];
    c.bench_function("bench_backward_search_seed_sfen", |b| {
        b.iter(|| {
            let start = std::time::Instant::now();
            while start.elapsed() < times[i] / 1_000_000 {}
            i = (i + 1) % times.len();
        })
    });
}

fn bench_backward_search_seed_sfen_allowed_kinds(c: &mut Criterion) {
    let elapsed = run_backward_search_bench(&[
        "single-king-smoke",
        "ideal-backward",
        "--max-step",
        "19",
        "--parallel",
        "8",
        "--no-pawn",
        "--max-promoted-pct",
        "20",
        "--max-promoted-pct-after-step",
        "5",
        "--seed-result-log",
        "/dev/null",
        "--seed-sfen",
        "4k4/4+N4/9/9/9/4L4/9/9/9 w 2r2b4g4s3n3l18p 1",
        "--allowed-kinds",
        "pawn,lance,knight,silver,gold",
    ]);

    let mut i = 0;
    let times = [elapsed];
    c.bench_function("bench_backward_search_seed_sfen_allowed_kinds", |b| {
        b.iter(|| {
            let start = std::time::Instant::now();
            while start.elapsed() < times[i] / 1_000_000 {}
            i = (i + 1) % times.len();
        })
    });
}

// Same shape as `_allowed_kinds` plus the production-relevant
// `--canonicalize-attacker-goldish --goldish-priority`. This is the only
// backward-search bench that exercises the canonical V path (and thus the
// wave-scoped shared-V cache); the others run the canonicalize-off no-op path.
fn bench_backward_search_seed_sfen_canonicalize(c: &mut Criterion) {
    let elapsed = run_backward_search_bench(&[
        "single-king-smoke",
        "ideal-backward",
        "--max-step",
        "19",
        "--parallel",
        "8",
        "--no-pawn",
        "--max-promoted-pct",
        "20",
        "--max-promoted-pct-after-step",
        "5",
        "--seed-result-log",
        "/dev/null",
        "--seed-sfen",
        "4k4/4+N4/9/9/9/4L4/9/9/9 w 2r2b4g4s3n3l18p 1",
        "--allowed-kinds",
        "pawn,lance,knight,silver,gold",
        "--canonicalize-attacker-goldish",
        "--goldish-priority",
    ]);

    let mut i = 0;
    let times = [elapsed];
    c.bench_function("bench_backward_search_seed_sfen_canonicalize", |b| {
        b.iter(|| {
            let start = std::time::Instant::now();
            while start.elapsed() < times[i] / 1_000_000 {}
            i = (i + 1) % times.len();
        })
    });
}

fn sanitize_criterion_cache() {
    let dir = std::path::Path::new("target/criterion");
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let base = entry.path().join("base");
        if base.is_dir() && !base.join("sample.json").is_file() {
            let _ = std::fs::remove_dir_all(&base);
        }
    }
}

fn bench_regular() {
    sanitize_criterion_cache();
    if std::env::var("FMRS_ONLY_EXTRA_BENCH").is_ok() {
        return;
    }
    benches();
}

criterion_group!(
    name = benches;
    // To generate profiling data, run `cargo bench <target> -- --profile-time 5`.
    // https://bheisler.github.io/criterion.rs/book/user_guide/profiling.html#implementing-in-process-profiling-hooks
    // And it generates target/criterion/<target>/profile/profile.pb.
    config = Criterion::default().noise_threshold(0.06).with_profiler(PProfProfiler::new(100_000, Output::Protobuf)).measurement_time(Duration::from_secs(2)).warm_up_time(Duration::from_secs(1));
    targets = bench_black_advance, bench_white_advance, bench_black_pinned, bench_solve3, bench_oneway, bench_reachable, bench_pinned300, bench_solve97, bench_attacker, bench_canonicalize, bench_near_mate,
);

fn bench_extra() {
    if std::env::var("FMRS_ENABLE_EXTRA_BENCH").is_err() {
        return;
    }
    bench_extra_inner();
}

criterion_group!(
    name = bench_extra_inner;
    config = Criterion::default().measurement_time(Duration::from_secs(1)).warm_up_time(Duration::from_millis(500)).nresamples(10).sample_size(10);
    targets = bench_jugemu, bench_1965, bench_1461, bench_backward_search,
);

fn bench_heavy() {
    if std::env::var("FMRS_ENABLE_HEAVY_BENCH").is_err() {
        return;
    }
    bench_heavy_inner();
}

criterion_group!(
    name = bench_heavy_inner;
    config = Criterion::default().measurement_time(Duration::from_secs(1)).warm_up_time(Duration::from_millis(500)).nresamples(10).sample_size(10);
    targets = bench_bataco, bench_backward_search_seed_sfen, bench_backward_search_seed_sfen_allowed_kinds, bench_backward_search_seed_sfen_canonicalize,
);

criterion_main!(bench_regular, bench_extra, bench_heavy);
