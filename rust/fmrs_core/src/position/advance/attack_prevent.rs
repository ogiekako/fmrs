use crate::{
    piece::{Color, Kind, Kinds},
    position::{
        advance::{
            black_kernel::MoveSink,
            evasion_kernel::{find_attacker, gen_evasions},
            options::{AdvanceError, AdvanceResult},
            AdvanceOptions,
        },
        bitboard::kind_bitboard::{capture_hint_code_from_cache, KindCache},
        position::PositionAux,
        BitBoard, Movement, Square,
    },
};

#[cfg(not(debug_assertions))]
use crate::position::bitboard::kind_bitboard::read_kind_raw;

#[cfg(debug_assertions)]
use crate::position::advance::common;

/// Strict upper bound on the number of moves emitted by a single `gen_black_checks`
/// or `gen_evasions` call on any 9x9 `PositionAux` state.
pub(super) const MAX_EMISSIONS_UPPER_BOUND: usize = 2048;

/// Precomputed `(kind << 1)` sequences for all 128 7-bit `Kinds` hand masks (`1 KB`).
#[cfg(not(debug_assertions))]
static DROP_KIND_SEQ: [[u8; 8]; 128] = {
    let mut table = [[0u8; 8]; 128];
    let mut m = 0usize;
    while m < 128 {
        let mut cur = m;
        let mut out_idx = 0usize;
        while cur != 0 {
            let k = cur.trailing_zeros() as u8;
            table[m][out_idx] = k << 1;
            out_idx += 1;
            cur &= cur - 1;
        }
        m += 1;
    }
    table
};

#[cfg(not(debug_assertions))]
#[inline(always)]
pub(super) unsafe fn emit_drops_at_raw(
    ptr: *mut Movement,
    pos: Square,
    kinds: Kinds,
) -> *mut Movement {
    let m = kinds.mask() & 0x7F;
    let seq = *DROP_KIND_SEQ.get_unchecked(m);
    let dst_bits = (pos.index() as u32) << 8;
    let out: [u32; 8] = [
        dst_bits | (seq[0] as u32),
        dst_bits | (seq[1] as u32),
        dst_bits | (seq[2] as u32),
        dst_bits | (seq[3] as u32),
        dst_bits | (seq[4] as u32),
        dst_bits | (seq[5] as u32),
        dst_bits | (seq[6] as u32),
        dst_bits | (seq[7] as u32),
    ];
    (ptr as *mut [u32; 8]).write_unaligned(out);
    ptr.add(m.count_ones() as usize)
}

#[cfg(not(debug_assertions))]
#[inline(always)]
pub(super) unsafe fn emit_drops_raw(
    mut ptr: *mut Movement,
    dests: BitBoard,
    kind: Kind,
) -> *mut Movement {
    let (mut hi, mut lo) = dests.high_low();
    let kind_bits = (kind.index() as u32) << 1;
    while lo != 0 {
        let idx = lo.trailing_zeros();
        lo &= lo - 1;
        *(ptr as *mut u32) = (idx << 8) | kind_bits;
        ptr = ptr.add(1);
    }
    while hi != 0 {
        let idx = 64 + hi.trailing_zeros();
        hi &= hi - 1;
        *(ptr as *mut u32) = (idx << 8) | kind_bits;
        ptr = ptr.add(1);
    }
    ptr
}

#[cfg(not(debug_assertions))]
#[inline(always)]
pub(super) unsafe fn emit_moves_from_raw(
    mut ptr: *mut Movement,
    kind_at: &KindCache,
    source: Square,
    source_kind: Kind,
    dests: BitBoard,
    promote: bool,
) -> *mut Movement {
    let (mut hi, mut lo) = dests.high_low();
    let base_bits = (((source_kind as u32) + 1) << 16)
        | 0x8000u32
        | ((source.index() as u32) << 8)
        | (promote as u32);
    while lo != 0 {
        let idx = lo.trailing_zeros() as usize;
        lo &= lo - 1;
        let cap_bits = ((read_kind_raw(kind_at, idx) as u32) + 1) << 24;
        *(ptr as *mut u32) = cap_bits | base_bits | ((idx as u32) << 1);
        ptr = ptr.add(1);
    }
    while hi != 0 {
        let idx = 64 + hi.trailing_zeros() as usize;
        hi &= hi - 1;
        let cap_bits = ((read_kind_raw(kind_at, idx) as u32) + 1) << 24;
        *(ptr as *mut u32) = cap_bits | base_bits | ((idx as u32) << 1);
        ptr = ptr.add(1);
    }
    ptr
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Attacker {
    pub pos: Square,
    pub kind: Kind,
    pub double_check: Option<(Square, Kind)>,
}

impl Attacker {
    #[inline(always)]
    pub const fn single(pos: Square, kind: Kind) -> Self {
        Self {
            pos,
            kind,
            double_check: None,
        }
    }

    #[inline(always)]
    pub const fn with_second(self, pos2: Square, kind2: Kind) -> Self {
        Self {
            pos: self.pos,
            kind: self.kind,
            double_check: Some((pos2, kind2)),
        }
    }

    #[inline(always)]
    pub const fn first_pos(self) -> Square {
        self.pos
    }

    #[inline(always)]
    pub const fn first_kind(self) -> Kind {
        self.kind
    }

    #[inline(always)]
    pub const fn has_double_check(self) -> bool {
        self.double_check.is_some()
    }
}

#[inline(always)]
pub fn attacker(position: &PositionAux, king_color: Color, early_return: bool) -> Option<Attacker> {
    find_attacker(position, king_color, early_return)
}

#[inline]
pub(super) fn attack_preventing_movements<'a, const SHOULD_RETURN_CHECK: bool>(
    position: &'a PositionAux,
    options: &'a AdvanceOptions,
    attacker_hint: Option<Attacker>,
    result: &'a mut Vec<Movement>,
) -> AdvanceResult</* is legal mate */ bool> {
    let turn = position.turn();
    let att = match attacker_hint {
        Some(a) => a,
        None => find_attacker(position, turn, false).ok_or(AdvanceError::NoAttacker)?,
    };

    if options.max_allowed_branches.is_none() {
        let start_len = result.len();
        if result.capacity().wrapping_sub(start_len) < MAX_EMISSIONS_UPPER_BOUND {
            result.reserve(MAX_EMISSIONS_UPPER_BOUND);
        }
        let base = result.as_mut_ptr();
        let start_ptr = unsafe { base.add(start_len) };
        let mut sink = UnboundedEvasionMoveSink {
            #[cfg(debug_assertions)]
            position,
            kind_at: position.kind_at(),
            ptr: start_ptr,
        };
        let r = gen_evasions(position, att, SHOULD_RETURN_CHECK, &mut sink);
        let is_mate = sink.ptr == start_ptr;
        unsafe {
            let final_len = sink.ptr.offset_from(base) as usize;
            debug_assert!(final_len <= result.capacity());
            result.set_len(final_len);
        }
        r?;
        Ok(is_mate && !position.pawn_drop())
    } else {
        let mut sink = BoundedEvasionMoveSink {
            position,
            options,
            result,
            is_mate: true,
            num_branches_without_pawn_drop: 0,
        };
        gen_evasions(position, att, SHOULD_RETURN_CHECK, &mut sink)?;
        Ok(sink.is_mate && !position.pawn_drop())
    }
}

struct UnboundedEvasionMoveSink<'a> {
    #[cfg(debug_assertions)]
    position: &'a PositionAux,
    kind_at: &'a KindCache,
    ptr: *mut Movement,
}

impl MoveSink for UnboundedEvasionMoveSink<'_> {
    #[inline(always)]
    fn emit_drop(&mut self, pos: Square, kind: Kind) -> AdvanceResult<()> {
        let movement = Movement::drop(pos, kind);
        #[cfg(debug_assertions)]
        debug_assert!(
            {
                let mut np = self.position.clone();
                np.do_move(&movement);
                !common::checked(&np, self.position.turn())
            },
            "{:?} king checked after drop: {:?}",
            self.position.turn(),
            movement
        );
        unsafe {
            *self.ptr = movement;
            self.ptr = self.ptr.add(1);
        }
        Ok(())
    }

    #[inline(always)]
    fn emit_move(
        &mut self,
        source: Square,
        source_kind: Kind,
        dest: Square,
        promote: bool,
    ) -> AdvanceResult<()> {
        let cap_code = capture_hint_code_from_cache(self.kind_at, dest);
        let movement = Movement::move_with_raw_cap(source, source_kind, dest, promote, cap_code);
        #[cfg(debug_assertions)]
        debug_assert!(
            {
                let mut np = self.position.clone();
                np.do_move(&movement);
                !common::checked(&np, self.position.turn())
            },
            "{:?} king checked after move: {:?}",
            self.position.turn(),
            movement
        );
        unsafe {
            *self.ptr = movement;
            self.ptr = self.ptr.add(1);
        }
        Ok(())
    }

    #[inline(always)]
    fn emit_drops_at(&mut self, pos: Square, kinds: Kinds) -> AdvanceResult<()> {
        #[cfg(debug_assertions)]
        for kind in kinds {
            self.emit_drop(pos, kind)?;
        }
        #[cfg(not(debug_assertions))]
        unsafe {
            self.ptr = emit_drops_at_raw(self.ptr, pos, kinds);
        }
        Ok(())
    }

    #[inline(always)]
    fn emit_moves_from(
        &mut self,
        source: Square,
        source_kind: Kind,
        dests: BitBoard,
        promote: bool,
    ) -> AdvanceResult<()> {
        #[cfg(debug_assertions)]
        for dst in dests {
            self.emit_move(source, source_kind, dst, promote)?;
        }
        #[cfg(not(debug_assertions))]
        unsafe {
            self.ptr =
                emit_moves_from_raw(self.ptr, self.kind_at, source, source_kind, dests, promote);
        }
        Ok(())
    }
}

struct BoundedEvasionMoveSink<'a> {
    position: &'a PositionAux,
    options: &'a AdvanceOptions,
    result: &'a mut Vec<Movement>,
    is_mate: bool,
    num_branches_without_pawn_drop: usize,
}

impl MoveSink for BoundedEvasionMoveSink<'_> {
    #[inline(always)]
    fn emit_drop(&mut self, pos: Square, kind: Kind) -> AdvanceResult<()> {
        let movement = Movement::drop(pos, kind);
        self.is_mate = false;
        if kind != Kind::Pawn {
            self.num_branches_without_pawn_drop += 1;
            self.options
                .check_allowed_branches(self.num_branches_without_pawn_drop)?;
        }
        #[cfg(debug_assertions)]
        debug_assert!(
            {
                let mut np = self.position.clone();
                np.do_move(&movement);
                !common::checked(&np, self.position.turn())
            },
            "{:?} king checked after drop: {:?}",
            self.position.turn(),
            movement
        );
        self.result.push(movement);
        Ok(())
    }

    #[inline(always)]
    fn emit_move(
        &mut self,
        source: Square,
        source_kind: Kind,
        dest: Square,
        promote: bool,
    ) -> AdvanceResult<()> {
        let cap_code = self.position.capture_hint_code(dest);
        let movement = Movement::move_with_raw_cap(source, source_kind, dest, promote, cap_code);
        self.is_mate = false;
        self.num_branches_without_pawn_drop += 1;
        self.options
            .check_allowed_branches(self.num_branches_without_pawn_drop)?;
        #[cfg(debug_assertions)]
        debug_assert!(
            {
                let mut np = self.position.clone();
                np.do_move(&movement);
                !common::checked(&np, self.position.turn())
            },
            "{:?} king checked after move: {:?}",
            self.position.turn(),
            movement
        );
        self.result.push(movement);
        Ok(())
    }
}

/// Zero-allocation check returning `true` iff `gen_evasions(pos, att, should_return_check)`
/// emits at least one legal evasion move.
#[inline(always)]
pub fn has_evasion(pos: &PositionAux, att: Attacker, should_return_check: bool) -> bool {
    struct AnyEvasionSink;
    impl MoveSink for AnyEvasionSink {
        #[inline(always)]
        fn emit_drop(&mut self, _: Square, _: Kind) -> AdvanceResult<()> {
            Err(AdvanceError::TooManyBranches)
        }
        #[inline(always)]
        fn emit_move(&mut self, _: Square, _: Kind, _: Square, _: bool) -> AdvanceResult<()> {
            Err(AdvanceError::TooManyBranches)
        }
    }
    gen_evasions(pos, att, should_return_check, &mut AnyEvasionSink).is_err()
}
