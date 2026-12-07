//! Benchmark CLI for the fast ordinary-tsume (普通詰, 1-solution) solver (`fmrs_core::futsuu`).

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

use fmrs_core::futsuu::{FmrsPos, PositionBackend, SearchConfig, Solver};

struct Problem {
    name: &'static str,
    sfen: &'static str,
}

const PROBLEMS: &[Problem] = &[
    Problem {
        name: "sample_classic_3",
        sfen: "3sks3/9/4S4/9/9/B8/9/9/9 b S2rb4g4n4l18p 1",
    },
    Problem {
        name: "yane_2_5",
        sfen: "7nl/7k1/6p2/6S1p/9/9/9/9/9 b GS2r2b3g2s3n3l16p 1",
    },
    Problem {
        name: "lances_11",
        sfen: "4k4/9/PPPPPPPPP/9/9/9/9/9/9 b B4L2rb4g4s4n9p 1",
    },
    Problem {
        name: "13ply_eq",
        sfen: "9/6k2/4n4/3L5/4+P2K1/9/9/9/9 b 2BS 1",
    },
    Problem {
        name: "37ply_classic",
        sfen: "7n1/7kP/8s/7+B1/9/9/9/9/9 b R6Prb4g3s3n4l11p 1",
    },
];

fn main() {
    let mut hash_mb = 256usize;
    let mut threads = 1usize;
    let mut timeout_secs = 30.0f64;
    let mut custom_sfen: Option<String> = None;
    let mut use_cycle_skip: Option<bool> = None;
    let mut use_1ply_mate: Option<bool> = None;
    let mut simple_mate: Option<bool> = None;
    let mut show_stats = false;
    let mut show_progress = false;
    let mut show_pv = false;
    let mut trace_plies = 0usize;

    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--hash-mb" => {
                i += 1;
                hash_mb = args[i].parse().expect("invalid --hash-mb");
            }
            "--threads" => {
                i += 1;
                threads = args[i].parse().expect("invalid --threads");
            }
            "--timeout" => {
                i += 1;
                timeout_secs = args[i].parse().expect("invalid --timeout");
            }
            "--sfen" => {
                i += 1;
                custom_sfen = Some(args[i].clone());
            }
            "--cycle-skip" => {
                use_cycle_skip = Some(true);
            }
            "--no-cycle-skip" => {
                use_cycle_skip = Some(false);
            }
            "--1ply" => {
                use_1ply_mate = Some(true);
            }
            "--no-1ply" => {
                use_1ply_mate = Some(false);
            }
            "--simple" => {
                simple_mate = Some(true);
            }
            "--stats" => {
                show_stats = true;
            }
            "--progress" => {
                show_progress = true;
            }
            "--pv" => {
                show_pv = true;
            }
            "--trace" => {
                i += 1;
                trace_plies = args[i].parse().expect("invalid --trace");
            }
            other => panic!("unknown arg: {other}"),
        }
        i += 1;
    }

    let mut cfg = SearchConfig {
        hash_mb,
        threads,
        time_limit_secs: Some(timeout_secs),
        use_ml_ordering: true,
        ..Default::default()
    };
    if let Some(cs) = use_cycle_skip {
        cfg.use_cycle_skip = cs;
    }
    if let Some(m1) = use_1ply_mate {
        cfg.use_1ply_mate = m1;
    }
    if let Some(sm) = simple_mate {
        cfg.simple_mate = sm;
    }
    let mut solver = Solver::new(cfg);
    if show_progress {
        let t0 = std::time::Instant::now();
        let last_ms = std::sync::atomic::AtomicU64::new(0);
        solver.set_progress_callback(Some(std::sync::Arc::new(move |nodes| {
            let ms = t0.elapsed().as_millis() as u64;
            let prev = last_ms.load(std::sync::atomic::Ordering::Relaxed);
            if ms >= prev + 5000
                && last_ms
                    .compare_exchange(
                        prev,
                        ms,
                        std::sync::atomic::Ordering::Relaxed,
                        std::sync::atomic::Ordering::Relaxed,
                    )
                    .is_ok()
            {
                let secs = (ms as f64) / 1000.0;
                let mnps = (nodes as f64) / secs / 1e6;
                eprintln!(
                    "progress: elapsed={:.1}s nodes={} nps={:.1}M",
                    secs, nodes, mnps
                );
            }
        })));
    }

    if let Some(sfen) = custom_sfen {
        let root = FmrsPos::from_sfen(&sfen).expect("invalid sfen");
        let res = solver.solve(&root);
        if show_stats {
            eprintln!(
                "stats: gc_num={} gc_max={} root_pn={} cycle={:?}",
                res.gc_num,
                res.gc_max_level,
                res.root_pn,
                solver.cycle_stats()
            );
        }
        if trace_plies > 0 {
            for line in solver.dump_pv_evasions(&root, &res.pv, trace_plies) {
                eprintln!("{}", line);
            }
        }
        if show_pv {
            let pv_str: Vec<String> = res.pv.iter().map(|m| m.to_sfen()).collect();
            eprintln!("redundant={} pv: {}", res.redundant, pv_str.join(" "));
        }
        println!(
            "custom               mate={:<11} steps={:<4} pv_len={:<4} nodes={:<10} bn_nodes={:<10} bn_secs={:.3}s mt_secs={:.3}s total={:.3}s",
            format!("{:?}", res.mate),
            res.mate_steps,
            res.pv.len(),
            res.nodes,
            solver.last_bn_nodes,
            solver.last_bn_secs,
            solver.last_make_tree_secs,
            res.elapsed_secs
        );
        return;
    }

    for p in PROBLEMS {
        let root = FmrsPos::from_sfen(p.sfen).expect(p.name);
        let res = solver.solve(&root);
        if trace_plies > 0 {
            for line in solver.dump_pv_evasions(&root, &res.pv, trace_plies) {
                eprintln!("{}", line);
            }
        }
        if show_pv {
            let pv_str: Vec<String> = res.pv.iter().map(|m| m.to_sfen()).collect();
            eprintln!("redundant={} pv: {}", res.redundant, pv_str.join(" "));
        }
        println!(
            "{:<20} mate={:<11} steps={:<4} nodes={:<10} time={:.3}s",
            p.name,
            format!("{:?}", res.mate),
            res.mate_steps,
            res.nodes,
            res.elapsed_secs
        );
    }
}
