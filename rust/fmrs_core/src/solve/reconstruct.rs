use std::collections::VecDeque;
use std::rc::Rc;

use crate::memo::{DashMemo, Memo, MemoTrait};
use crate::nohash::{NoHashMap64, NoHashSet64};

use crate::piece::Color;
use crate::position::position::PositionAux;
use crate::position::{previous, previous_with_digest, Movement};

use super::Solution;

enum MemoStore {
    Stub,
    Seq(Memo),
    Par(Box<DashMemo>),
    Dyn(Box<dyn MemoTrait>),
}

impl MemoStore {
    #[inline(always)]
    fn get(&self, digest: &u64) -> Option<u16> {
        match self {
            Self::Stub => unimplemented!(),
            Self::Seq(m) => m.get(digest),
            Self::Par(m) => m.get(digest),
            Self::Dyn(m) => m.get(digest),
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::Stub => unimplemented!(),
            Self::Seq(m) => m.len(),
            Self::Par(m) => m.len(),
            Self::Dyn(m) => m.len(),
        }
    }
}

pub struct Reconstructor {
    initial_position_digests: NoHashSet64,
    mates: Vec<PositionAux>,
    memo_white_turn: MemoStore,
    solutions_upto: usize,
}

impl PartialEq for Reconstructor {
    fn eq(&self, other: &Self) -> bool {
        self.initial_position_digests == other.initial_position_digests
            && self.mates.len() == other.mates.len()
            && self
                .mates
                .iter()
                .zip(other.mates.iter())
                .all(|(a, b)| a.digest() == b.digest())
            && self.solutions_upto == other.solutions_upto
    }
}

impl Eq for Reconstructor {}

impl Reconstructor {
    pub fn no_solution() -> Self {
        Self {
            initial_position_digests: Default::default(),
            mates: vec![],
            memo_white_turn: MemoStore::Stub,
            solutions_upto: 0,
        }
    }

    pub fn new(
        initial_position_digests: NoHashSet64,
        mates: Vec<PositionAux>,
        memo_white_turn: Box<dyn MemoTrait>,
        solutions_upto: usize,
    ) -> Self {
        Self {
            initial_position_digests,
            mates,
            memo_white_turn: MemoStore::Dyn(memo_white_turn),
            solutions_upto,
        }
    }

    pub(crate) fn new_seq(
        initial_position_digests: NoHashSet64,
        mates: Vec<PositionAux>,
        memo_white_turn: Memo,
        solutions_upto: usize,
    ) -> Self {
        Self {
            initial_position_digests,
            mates,
            memo_white_turn: MemoStore::Seq(memo_white_turn),
            solutions_upto,
        }
    }

    pub(crate) fn new_par(
        initial_position_digests: NoHashSet64,
        mates: Vec<PositionAux>,
        memo_white_turn: DashMemo,
        solutions_upto: usize,
    ) -> Self {
        Self {
            initial_position_digests,
            mates,
            memo_white_turn: MemoStore::Par(Box::new(memo_white_turn)),
            solutions_upto,
        }
    }

    pub fn mates(&self) -> &[PositionAux] {
        &self.mates
    }

    pub fn mate_in(&self) -> Option<u16> {
        self.mates
            .first()
            .map(|m| self.memo_white_turn.get(&m.digest()).unwrap())
    }

    pub fn cached_positions(&self) -> usize {
        self.memo_white_turn.len()
    }

    pub fn solutions(&self) -> Vec<Solution> {
        if self.solutions_upto == 0 {
            return vec![];
        }
        let mut res = vec![];

        for mate in self.mates.iter() {
            if res.len() >= self.solutions_upto {
                break;
            }
            let mate_in = self.memo_white_turn.get(&mate.digest()).unwrap();
            let ctx = Context::new(
                &self.initial_position_digests,
                &self.memo_white_turn,
                mate_in,
                self.solutions_upto - res.len(),
            );
            res.extend(ctx.reconstruct_bfs(mate));
        }
        res
    }

    pub fn is_empty(&self) -> bool {
        self.mates.is_empty()
    }
}

#[derive(Debug)]
enum MovementList {
    Nil,
    Cons {
        cur: Movement,
        cdr: Rc<MovementList>,
    },
}

impl MovementList {
    fn nil() -> Rc<Self> {
        Self::Nil.into()
    }
    fn cons(cur: Movement, cdr: Rc<Self>) -> Rc<Self> {
        Self::Cons { cur, cdr }.into()
    }
    fn vec(mut self: &Rc<Self>) -> Vec<Movement> {
        let mut res = vec![];
        loop {
            match self.as_ref() {
                Self::Nil => return res,
                Self::Cons { cur, cdr } => {
                    res.push(*cur);
                    self = cdr;
                }
            }
        }
    }

    fn is_nil(&self) -> bool {
        matches!(self, Self::Nil)
    }
}

impl Drop for MovementList {
    fn drop(&mut self) {
        loop {
            let MovementList::Cons { cdr, .. } = self else {
                return;
            };
            if cdr.is_nil() {
                return;
            }
            let cdr = std::mem::replace(cdr, MovementList::Nil.into());
            let Ok(cdr) = Rc::try_unwrap(cdr) else { return };
            *self = cdr;
        }
    }
}

struct Context<'a> {
    initial_position_digests: &'a NoHashSet64,
    memo_white_turn: &'a MemoStore,
    mate_in: u16,
    solutions_upto: usize,
}

impl<'a> Context<'a> {
    fn new(
        initial_position_digests: &'a NoHashSet64,
        memo_white_turn: &'a MemoStore,
        mate_in: u16,
        solutions_upto: usize,
    ) -> Self {
        Self {
            initial_position_digests,
            memo_white_turn,
            mate_in,
            solutions_upto,
        }
    }

    fn reconstruct_bfs(&self, mate_position: &PositionAux) -> Vec<Solution> {
        let mut position_visit_count = NoHashMap64::default();
        let mut queue: VecDeque<(PositionAux, u16, Rc<MovementList>)> = VecDeque::new();
        queue.push_back((mate_position.clone(), self.mate_in, MovementList::nil()));
        let mut res = vec![];

        let mut black_unmoves = vec![];
        let mut white_unmoves = vec![];
        while let Some((mut white_position, step, following_movements)) = queue.pop_front() {
            debug_assert_eq!(white_position.turn(), Color::WHITE);

            if res.len() >= self.solutions_upto {
                break;
            }
            if step == 0 {
                if self
                    .initial_position_digests
                    .contains(&white_position.digest())
                {
                    res.push(following_movements.vec());
                }
                continue;
            }
            {
                let digest = white_position.digest();
                let visit_count = position_visit_count.entry(digest).or_insert(0);
                if *visit_count >= self.solutions_upto as u64 {
                    continue;
                }
                *visit_count += 1;
            }

            black_unmoves.clear();
            previous(&mut white_position, step < self.mate_in, &mut black_unmoves);

            for black_unmove in black_unmoves.iter() {
                if res.len() >= self.solutions_upto {
                    break;
                }
                let mut black_position = white_position.clone();
                let black_move = black_position.undo_move(black_unmove);

                if black_position.checked_slow(Color::WHITE) {
                    continue;
                }

                if step == 1 {
                    if self
                        .initial_position_digests
                        .contains(&black_position.digest())
                    {
                        let following_movements =
                            MovementList::cons(black_move, following_movements.clone());
                        res.push(following_movements.vec());
                    }
                    continue;
                }

                white_unmoves.clear();
                let target_step = step - 2;
                match self.memo_white_turn {
                    MemoStore::Seq(memo) => {
                        previous_with_digest(&mut black_position, true, |white_unmove, digest| {
                            if memo.get(&digest) == Some(target_step) {
                                white_unmoves.push(white_unmove);
                            }
                        });
                    }
                    MemoStore::Par(memo) => {
                        previous_with_digest(&mut black_position, true, |white_unmove, digest| {
                            if memo.get(&digest) == Some(target_step) {
                                white_unmoves.push(white_unmove);
                            }
                        });
                    }
                    memo => {
                        previous_with_digest(&mut black_position, true, |white_unmove, digest| {
                            if memo.get(&digest) == Some(target_step) {
                                white_unmoves.push(white_unmove);
                            }
                        });
                    }
                }

                if !white_unmoves.is_empty() {
                    let following_after_black =
                        MovementList::cons(black_move, following_movements.clone());
                    for white_unmove in white_unmoves.iter() {
                        let mut prev_white_position = black_position.clone();
                        let white_move = prev_white_position.undo_move(white_unmove);
                        queue.push_back((
                            prev_white_position,
                            target_step,
                            MovementList::cons(white_move, following_after_black.clone()),
                        ));
                    }
                }
            }
        }
        res
    }
}
