use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Mutex;

use anyhow::bail;
use rayon::prelude::*;

use crate::memo::DashMemo;
use crate::nohash::NoHashSet64;
use crate::position::advance::advance::advance_aux;
use crate::position::position::PositionAux;
use crate::position::{BitBoard, Movement, Position, PositionExt as _};

use super::low_mem_standard::{black_options, black_safe_after_white_move};
use super::reconstruct::Reconstructor;
use super::SolverStatus;

pub struct ParallelSolver {
    initial_position_digests: NoHashSet64,
    solutions_upto: usize,
    step: u16,
    positions: Vec<Position>,
    mate_positions: Mutex<Vec<PositionAux>>,
    has_mate: AtomicBool,
    memo_white_turn: DashMemo,
    stone: Option<BitBoard>,
}

impl ParallelSolver {
    pub fn new(position: PositionAux, solutions_upto: usize) -> Self {
        let mut memo = DashMemo::default();
        memo.insert(position.digest(), 0);
        let mut memo_next = DashMemo::default();

        let mate_positions: Mutex<Vec<PositionAux>> = Mutex::new(vec![]);
        let has_mate = AtomicBool::new(false);

        let stone = position.stone();
        let mut positions: Vec<Position> = vec![position.core().clone()];

        let mut step = 0;

        if position.turn().is_black() {
            next_positions(
                &mate_positions,
                &has_mate,
                &memo_next,
                &mut positions,
                step,
                &stone,
            );
            std::mem::swap(&mut memo, &mut memo_next);
            step += 1;
        }

        Self {
            initial_position_digests: std::iter::once(position.digest()).collect(),
            solutions_upto,
            step,
            positions,
            mate_positions,
            has_mate,
            memo_white_turn: memo,
            stone,
        }
    }

    /// 複数の根から同時に探索する (LowMemStandardSolver::with_multiple の並列版)。
    /// 全根が同一手番・同一 stone であること。
    pub fn with_multiple(
        positions: Vec<PositionAux>,
        solutions_upto: usize,
    ) -> anyhow::Result<Self> {
        if positions.is_empty() {
            bail!("No initial positions");
        }
        if positions.iter().any(|p| p.is_illegal_initial_position()) {
            bail!("Illegal initial position");
        }

        let turns = positions.iter().map(|p| p.turn()).collect::<HashSet<_>>();
        if turns.len() > 1 {
            bail!("Multiple turns");
        }
        let turn = turns.iter().next().copied().unwrap();

        let stones = positions.iter().map(|p| p.stone()).collect::<HashSet<_>>();
        if stones.len() > 1 {
            bail!("Multiple stone formations");
        }
        let stone = stones.iter().next().and_then(|s| *s);

        let initial_position_digests: NoHashSet64 = positions.iter().map(|p| p.digest()).collect();

        let mut memo = DashMemo::default();
        for digest in initial_position_digests.iter() {
            memo.insert(*digest, 0);
        }

        let mate_positions: Mutex<Vec<PositionAux>> = Mutex::new(vec![]);
        let has_mate = AtomicBool::new(false);
        let mut positions: Vec<Position> = positions.iter().map(|p| p.core().clone()).collect();
        let mut step = 0;

        if turn.is_black() {
            let memo_next = DashMemo::default();
            next_positions(
                &mate_positions,
                &has_mate,
                &memo_next,
                &mut positions,
                step,
                &stone,
            );
            memo = memo_next;
            step += 1;
        }

        Ok(Self {
            initial_position_digests,
            solutions_upto,
            step,
            positions,
            mate_positions,
            has_mate,
            memo_white_turn: memo,
            stone,
        })
    }

    pub fn cached_positions(&self) -> usize {
        self.memo_white_turn.len()
    }

    pub fn advance(&mut self) -> anyhow::Result<SolverStatus> {
        if self.positions.is_empty() {
            return Ok(SolverStatus::NoSolution);
        }

        next_next_positions(
            &self.mate_positions,
            &self.has_mate,
            &self.memo_white_turn,
            &mut self.positions,
            self.step,
            &self.stone,
        );

        if self.has_mate.load(Ordering::Acquire) {
            let mate_positions = std::mem::take(&mut self.mate_positions)
                .into_inner()
                .unwrap();
            let memo_white_turn = std::mem::take(&mut self.memo_white_turn);

            let reconstructor = Reconstructor::new_par(
                std::mem::take(&mut self.initial_position_digests),
                mate_positions,
                memo_white_turn,
                self.solutions_upto,
            );
            return Ok(SolverStatus::Mate(reconstructor));
        }
        self.step += 2;
        Ok(SolverStatus::Intermediate(self.step as u32))
    }
}

fn next_positions(
    mate_positions: &Mutex<Vec<PositionAux>>,
    has_mate: &AtomicBool,
    memo_next: &DashMemo,
    positions: &mut Vec<Position>,
    step: u16,
    stone: &Option<BitBoard>,
) {
    let next_step = step + 1;
    let batches: Vec<Vec<Position>> = positions
        .par_chunks(32)
        .map(|chunk| {
            let mut movements = Vec::with_capacity(256);
            let mut out = Vec::new();
            for core in chunk {
                let position = PositionAux::new(core.clone(), *stone);
                movements.clear();
                let is_mate = advance_aux(&position, &Default::default(), &mut movements).unwrap();
                if is_mate {
                    mate_positions.lock().unwrap().push(position.clone());
                    has_mate.store(true, Ordering::Release);
                }
                let blk_ctx = position.black_digest_ctx();
                for m in movements.iter() {
                    let digest = blk_ctx.moved_digest(&position, m);
                    if !memo_next.par_contains_or_insert(digest, next_step) {
                        let mut next_core = core.clone();
                        next_core.do_move(m);
                        out.push(next_core);
                    }
                }
            }
            out
        })
        .collect();

    let total: usize = batches.iter().map(Vec::len).sum();
    positions.clear();
    positions.reserve(total);
    for mut b in batches {
        positions.append(&mut b);
    }
}

fn next_next_positions(
    mate_positions: &Mutex<Vec<PositionAux>>,
    has_mate: &AtomicBool,
    memo_white_turn: &DashMemo,
    positions: &mut Vec<Position>,
    step: u16,
    stone: &Option<BitBoard>,
) {
    const PREFETCH_DIST: usize = 8;
    let next_step = step + 2;

    let batches: Vec<Vec<Position>> = positions
        .par_chunks(16)
        .map(|chunk| {
            let mut white_moves: Vec<Movement> = Vec::with_capacity(256);
            let mut black_moves: Vec<Movement> = Vec::with_capacity(256);
            let mut out = Vec::new();

            for core in chunk {
                let mut outer = PositionAux::new(core.clone(), *stone);
                white_moves.clear();
                let is_mate = advance_aux(&outer, &Default::default(), &mut white_moves).unwrap();

                if is_mate {
                    mate_positions.lock().unwrap().push(outer.clone());
                    has_mate.store(true, Ordering::Release);
                } else if has_mate.load(Ordering::Relaxed) {
                    continue;
                }

                let black_king_pos = outer.black_king_pos();
                for wm in white_moves.iter() {
                    let black_safe = black_king_pos
                        .map(|bk| black_safe_after_white_move(bk, wm))
                        .unwrap_or(true);
                    let undo = outer.do_move_fast(wm);

                    black_moves.clear();
                    advance_aux(&outer, &black_options(black_safe), &mut black_moves).unwrap();

                    let blk_ctx = outer.black_digest_ctx();
                    let moves = black_moves.as_slice();
                    let n = moves.len();
                    if n >= PREFETCH_DIST * 2 {
                        let mut ring = [0u64; PREFETCH_DIST];
                        for i in 0..PREFETCH_DIST {
                            let d = blk_ctx.moved_digest(&outer, unsafe { moves.get_unchecked(i) });
                            memo_white_turn.prefetch(d);
                            ring[i] = d;
                        }
                        for i in 0..(n - PREFETCH_DIST) {
                            let next_d = blk_ctx.moved_digest(&outer, unsafe {
                                moves.get_unchecked(i + PREFETCH_DIST)
                            });
                            memo_white_turn.prefetch(next_d);
                            let slot = i & (PREFETCH_DIST - 1);
                            let cur_d = ring[slot];
                            ring[slot] = next_d;
                            if !memo_white_turn.par_contains_or_insert(cur_d, next_step) {
                                let mut next_core = outer.core().clone();
                                next_core.do_move(unsafe { moves.get_unchecked(i) });
                                out.push(next_core);
                            }
                        }
                        for i in (n - PREFETCH_DIST)..n {
                            let cur_d = ring[i & (PREFETCH_DIST - 1)];
                            if !memo_white_turn.par_contains_or_insert(cur_d, next_step) {
                                let mut next_core = outer.core().clone();
                                next_core.do_move(unsafe { moves.get_unchecked(i) });
                                out.push(next_core);
                            }
                        }
                    } else {
                        for m in moves {
                            let digest = blk_ctx.moved_digest(&outer, m);
                            if !memo_white_turn.par_contains_or_insert(digest, next_step) {
                                let mut next_core = outer.core().clone();
                                next_core.do_move(m);
                                out.push(next_core);
                            }
                        }
                    }

                    outer.undo_move_fast(undo);
                }
            }
            out
        })
        .collect();

    let total: usize = batches.iter().map(Vec::len).sum();
    positions.clear();
    positions.reserve(total);
    for mut b in batches {
        positions.append(&mut b);
    }
}
