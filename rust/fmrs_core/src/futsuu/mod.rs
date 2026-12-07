//! 高速な普通詰将棋（1解探索）ソルバエンジン (`fmrs_core::futsuu`)。
//!
//! 余詰・早詰・非限定の検証は行わず、高速な df-pn 探索（`solver` / `parallel`）によって
//! 詰み手順を 1 つ可能な限り高速に提示することに特化している。
//!
//! Core df-pn implementation derived from `shtsume` (Copyright (c) 2022-2025 棋人(Hkijin), MIT License).
//! See `src/futsuu/LICENSE` for the full license text.

pub mod backend;
pub mod cert;
pub mod cycle_skip;
pub mod default_weights;
pub mod fmrs_backend;
pub mod futsuu_kernel;
pub mod ml;
pub mod ni_cache;
pub mod parallel;
pub mod proof;
pub mod shared_tbase;
pub mod solver;
pub mod tbase;
pub mod time;
pub mod types;

pub use backend::{HsOracle, PositionBackend};
pub use cert::{
    build_sigma_longest_cert, encode_sigma_cert_line_with_pv, SigmaEdgeTarget, SigmaLongestCert,
    SigmaOrNode,
};
pub use fmrs_backend::{move_to_movement, pv_to_movements, FmrsPos};
pub use solver::{DefaultHeuristic, SearchHeuristic, Solver};
pub use types::{Move, SearchConfig, SearchResult};
