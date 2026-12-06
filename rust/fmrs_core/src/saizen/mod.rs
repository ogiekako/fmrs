//! 最善詰 (Exact Minimax Shortest-Mate) solver engine.
//!
//! Uses a two-phase architecture:
//! 1. Fast df-pn (`solver` / `parallel`) to decide Mate vs NoMate and obtain an initial upper bound.
//! 2. Exact depth-bounded df-pn (`exact_minimax`) with sound hand-dominance tables to strictly
//!    certify the exact minimax optimal move count (`攻方最短・受方最長`, allowing `駒余り` and `無駄合`).
//!
//! Core df-pn implementation derived from `shtsume` (Copyright (c) 2022-2025 棋人(Hkijin), MIT License).
//! See `src/saizen/LICENSE` for the full license text.

pub mod backend;
pub mod cycle_skip;
pub mod default_weights;
pub mod exact_minimax;
pub mod fmrs_backend;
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
pub use exact_minimax::{ExactMinimaxOutcome, ExactMinimaxSolver};
pub use fmrs_backend::{move_to_movement, pv_to_movements, FmrsPos};
pub use solver::{DefaultHeuristic, SearchHeuristic, Solver};
pub use types::{Move, SearchConfig, SearchResult};
