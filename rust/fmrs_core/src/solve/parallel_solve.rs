use std::collections::HashSet;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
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

        // 次ステップの想定増分を見込んで単一フラット表へ事前拡張・統合する。
        let est_add = self.positions.len().saturating_mul(8);
        self.memo_white_turn.ensure_capacity(est_add);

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

fn flush_par_pending(
    chunk: &[Position],
    pending: &mut Vec<(u64, u32, Movement, Movement)>,
    memo_white_turn: &DashMemo,
    next_step: u16,
    out: &mut Vec<Position>,
) {
    const PREFETCH_DIST: usize = 16;
    let total = pending.len();
    if total == 0 {
        return;
    }
    let pre = total.min(PREFETCH_DIST);
    for i in 0..pre {
        memo_white_turn.prefetch(unsafe { pending.get_unchecked(i).0 });
    }
    let mut kept = 0usize;
    for i in 0..total {
        if i + PREFETCH_DIST < total {
            memo_white_turn.prefetch(unsafe { pending.get_unchecked(i + PREFETCH_DIST).0 });
        }
        let entry = unsafe { *pending.get_unchecked(i) };
        if !memo_white_turn.par_contains_or_insert(entry.0, next_step) {
            unsafe { *pending.get_unchecked_mut(kept) = entry };
            kept += 1;
        }
    }

    let mut idx = 0usize;
    while idx < kept {
        let (_, pos_idx, wm, _) = unsafe { *pending.get_unchecked(idx) };
        let mut mid = unsafe { chunk.get_unchecked(pos_idx as usize) }.clone();
        mid.do_move(&wm);
        while idx < kept {
            let (_, cur_pos, cur_wm, bm) = unsafe { *pending.get_unchecked(idx) };
            if cur_pos != pos_idx || cur_wm != wm {
                break;
            }
            let mut next_core = mid.clone();
            next_core.do_move(&bm);
            out.push(next_core);
            idx += 1;
        }
    }
    pending.clear();
}

#[allow(clippy::too_many_arguments)]
fn process_slice(
    slice: &[Position],
    mate_positions: &Mutex<Vec<PositionAux>>,
    has_mate: &AtomicBool,
    memo_white_turn: &DashMemo,
    next_step: u16,
    stone: Option<BitBoard>,
    white_moves: &mut Vec<Movement>,
    black_moves: &mut Vec<Movement>,
    pending: &mut Vec<(u64, u32, Movement, Movement)>,
    out: &mut Vec<Position>,
) {
    pending.clear();
    for (pos_idx, core) in slice.iter().enumerate() {
        let mut outer = PositionAux::new(core.clone(), stone);
        white_moves.clear();
        let is_mate = advance_aux(&outer, &Default::default(), white_moves).unwrap();

        if is_mate {
            mate_positions.lock().unwrap().push(outer.clone());
            has_mate.store(true, Ordering::Release);
        } else if has_mate.load(Ordering::Relaxed) {
            continue;
        }

        let black_king_pos = outer.black_king_pos();
        let pos_idx_u32 = pos_idx as u32;
        for &wm in white_moves.iter() {
            let black_safe = black_king_pos
                .map(|bk| black_safe_after_white_move(bk, &wm))
                .unwrap_or(true);
            let undo = outer.do_move_fast(&wm);

            black_moves.clear();
            advance_aux(&outer, &black_options(black_safe), black_moves).unwrap();

            let blk_ctx = outer.black_digest_ctx();
            for &bm in black_moves.iter() {
                let d = blk_ctx.moved_digest(&outer, &bm);
                pending.push((d, pos_idx_u32, wm, bm));
            }
            outer.undo_move_fast(undo);
        }

        if pending.len() >= 256 {
            flush_par_pending(slice, pending, memo_white_turn, next_step, out);
        }
    }
    flush_par_pending(slice, pending, memo_white_turn, next_step, out);
}

fn next_next_positions(
    mate_positions: &Mutex<Vec<PositionAux>>,
    has_mate: &AtomicBool,
    memo_white_turn: &DashMemo,
    positions: &mut Vec<Position>,
    step: u16,
    stone: &Option<BitBoard>,
) {
    let next_step = step + 2;
    let stone = *stone;
    let total_in = positions.len();

    if total_in < 256 {
        let mut white_moves = Vec::with_capacity(256);
        let mut black_moves = Vec::with_capacity(256);
        let mut pending = Vec::with_capacity(512);
        let mut out = Vec::new();
        process_slice(
            positions,
            mate_positions,
            has_mate,
            memo_white_turn,
            next_step,
            stone,
            &mut white_moves,
            &mut black_moves,
            &mut pending,
            &mut out,
        );
        *positions = out;
        return;
    }

    let n_threads = rayon::current_num_threads().max(1);
    let chunk_size = (total_in / (n_threads * 8)).clamp(32, 256);
    let active_workers = total_in.div_ceil(chunk_size).min(n_threads);
    let cursor = AtomicUsize::new(0);
    let slice_ref: &[Position] = positions.as_slice();

    let mut per_worker: Vec<Vec<Position>> = (0..active_workers).map(|_| Vec::new()).collect();
    rayon::scope(|s| {
        for out_slot in per_worker.iter_mut() {
            let cursor_ref = &cursor;
            s.spawn(move |_| {
                let mut white_moves = Vec::with_capacity(256);
                let mut black_moves = Vec::with_capacity(256);
                let mut pending = Vec::with_capacity(512);
                loop {
                    let start = cursor_ref.fetch_add(chunk_size, Ordering::Relaxed);
                    if start >= total_in {
                        break;
                    }
                    let end = (start + chunk_size).min(total_in);
                    process_slice(
                        &slice_ref[start..end],
                        mate_positions,
                        has_mate,
                        memo_white_turn,
                        next_step,
                        stone,
                        &mut white_moves,
                        &mut black_moves,
                        &mut pending,
                        out_slot,
                    );
                }
            });
        }
    });

    let total_out: usize = per_worker.iter().map(Vec::len).sum();
    positions.clear();
    positions.reserve(total_out);
    for mut b in per_worker {
        positions.append(&mut b);
    }
}
