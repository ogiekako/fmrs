use anyhow::bail;

use crate::direction::Direction;
use crate::piece::*;

#[derive(Clone, PartialEq, Eq, Ord, PartialOrd, Default)]
pub struct Position {
    black_bb: BitBoard,     // 16 bytes
    kind_bb: KindBitBoard,  // 64 bytes (no per-square cache; lives on PositionAux)
    hands: Hands,           // 8 bytes
    pub(super) digest: u64, // 8 bytes
}

use crate::position::rule::is_movable;
use crate::position::zobrist::zobrist_stone;
use crate::sfen;
use std::fmt;
use std::fmt::Debug;

impl fmt::Debug for Position {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", PositionAux::new(self.clone(), None).sfen_url())
    }
}

use super::advance::attack_prevent::attacker;
use super::bitboard::kind_bitboard::{
    apply_movement_to_cache, build_kind_cache, capture_hint_code_from_cache, encode_kind,
    kind_from_cache, must_kind_from_cache, read_kind_raw, write_kind_idx, KindCache,
    EMPTY_KIND_CACHE,
};
use super::bitboard::reachable_sub;
use super::bitboard::BitBoard;
use super::bitboard::KindBitBoard;
use super::hands::{Hands, PAWN_DROP_FLAG, TURN_FLAG};
use super::zobrist::zobrist;
use super::Movement;
use super::PositionExt as _;
use super::Square;
use super::UndoMove;

impl Position {
    #[inline(always)]
    pub fn turn(&self) -> Color {
        self.hands.turn()
    }
    pub fn set_turn(&mut self, c: Color) {
        self.hands.set_turn(c);
    }
    /// Flip the turn bit; cheaper than `set_turn(c.opposite())` when toggling.
    #[inline(always)]
    pub fn toggle_turn(&mut self) {
        self.hands.toggle_turn();
    }
    #[inline(always)]
    pub fn hands(&self) -> Hands {
        self.hands
    }
    pub fn hands_mut(&mut self) -> &mut Hands {
        &mut self.hands
    }
    #[inline(always)]
    pub fn pawn_drop(&self) -> bool {
        self.hands.pawn_drop()
    }
    pub fn set_pawn_drop(&mut self, x: bool) {
        self.hands.set_pawn_drop(x)
    }

    #[inline(always)]
    pub fn black(&self) -> BitBoard {
        self.black_bb
    }

    /// Returns a bitboard of pieces of the specified color and kind.
    #[inline(always)]
    pub fn bitboard(&self, color: Color, kind: Kind) -> BitBoard {
        if color.is_black() {
            self.kind_bb.bitboard(kind) & self.black_bb
        } else {
            self.kind_bb.bitboard(kind).and_not(self.black_bb)
        }
    }
    #[inline(always)]
    pub fn kind_bb(&self) -> &KindBitBoard {
        &self.kind_bb
    }
    #[inline(always)]
    pub fn get(&self, pos: Square) -> Option<(Color, Kind)> {
        let kind = self.kind_bb.get(pos)?;
        Some(if self.black().contains(pos) {
            (Color::BLACK, kind)
        } else {
            (Color::WHITE, kind)
        })
    }
    #[inline(always)]
    pub fn set(&mut self, pos: Square, c: Color, k: Kind) {
        debug_assert_eq!(self.get(pos), None);

        if c.is_black() {
            self.black_bb.set(pos);
        }
        self.kind_bb.set(pos, k);

        // c, k は引数で既知なので、`hash_at` 経由 (kind_bb.must_get
        // + black_bb.contains の二重 lookup) ではなく zobrist 直呼び。
        self.digest ^= zobrist(c, pos, k);
    }
    #[inline(always)]
    pub fn unset(&mut self, pos: Square, c: Color, k: Kind) {
        debug_assert_eq!(self.get(pos), Some((c, k)));

        self.digest ^= zobrist(c, pos, k);

        if c.is_black() {
            self.black_bb.unset(pos);
        }
        self.kind_bb.unset(pos, k);
    }

    /// Same as `unset(pos, c, old)` followed by `set(pos, c, new)` but skips the
    /// black_bb cancel-pair (color unchanged) and merges the digest XOR into one.
    /// Caller must ensure `old != Kind::King` and `new != Kind::King`.
    #[inline(always)]
    pub fn change_kind(&mut self, pos: Square, c: Color, old: Kind, new: Kind) {
        debug_assert_eq!(self.get(pos), Some((c, old)));
        debug_assert_ne!(old, Kind::King);
        debug_assert_ne!(new, Kind::King);
        self.digest ^= zobrist(c, pos, old) ^ zobrist(c, pos, new);
        self.kind_bb.change_kind(pos, old, new);
    }

    /// Move a piece (same color, same kind) from `src` to `dst`. Equivalent to
    /// `unset(src, c, k); set(dst, c, k)` but uses XOR-toggle on layer bitboards
    /// (one op per layer instead of two) and merges the two digest XORs.
    #[inline(always)]
    pub fn move_piece(&mut self, src: Square, dst: Square, c: Color, k: Kind) {
        debug_assert_eq!(self.get(src), Some((c, k)));
        debug_assert_eq!(self.get(dst), None);
        if c.is_black() {
            let mask = BitBoard::sq_bit(src).u128() | BitBoard::sq_bit(dst).u128();
            self.black_bb.toggle_mask(mask);
        }
        self.kind_bb.move_piece(src, dst, k);
        self.digest ^= zobrist(c, src, k) ^ zobrist(c, dst, k);
    }

    pub fn shift(&mut self, dir: Direction) {
        self.black_bb.shift(dir);
        self.kind_bb.shift(dir);
        self.digest = 0;
        for pos in self.kind_bb.occupied() {
            self.digest ^= self.hash_at(pos);
        }
    }

    pub(super) fn hash_at(&self, pos: Square) -> u64 {
        let color = if self.black_bb.contains(pos) {
            Color::BLACK
        } else {
            Color::WHITE
        };
        let kind = self.kind_bb.must_get(pos);
        zobrist(color, pos, kind)
    }

    // #[inline(never)]
    pub fn digest(&self) -> u64 {
        // Fold the two color words of the hands into the 64-bit digest.
        self.digest ^ self.hands.fold()
    }

    /// Serialize to 96 bytes (little-endian): black_bb, promote, kind0..2, hands.x.
    /// `digest` is derived on deserialization.
    pub fn to_bytes(&self) -> [u8; 96] {
        let mut buf = [0u8; 96];
        buf[0..16].copy_from_slice(&self.black_bb.u128().to_le_bytes());
        let (promote, kind0, kind1, kind2) = self.kind_bb.raw_parts();
        buf[16..32].copy_from_slice(&promote.u128().to_le_bytes());
        buf[32..48].copy_from_slice(&kind0.u128().to_le_bytes());
        buf[48..64].copy_from_slice(&kind1.u128().to_le_bytes());
        buf[64..80].copy_from_slice(&kind2.u128().to_le_bytes());
        buf[80..88].copy_from_slice(&self.hands.h[0].to_le_bytes());
        buf[88..96].copy_from_slice(&self.hands.h[1].to_le_bytes());
        buf
    }

    /// Deserialize from 96 bytes produced by `to_bytes`. Recomputes `digest`;
    /// no allocation.
    pub fn from_bytes(bytes: &[u8; 96]) -> Self {
        let black_bb = BitBoard::from_u128(u128::from_le_bytes(bytes[0..16].try_into().unwrap()));
        let promote = BitBoard::from_u128(u128::from_le_bytes(bytes[16..32].try_into().unwrap()));
        let kind0 = BitBoard::from_u128(u128::from_le_bytes(bytes[32..48].try_into().unwrap()));
        let kind1 = BitBoard::from_u128(u128::from_le_bytes(bytes[48..64].try_into().unwrap()));
        let kind2 = BitBoard::from_u128(u128::from_le_bytes(bytes[64..80].try_into().unwrap()));
        let hands_black = u64::from_le_bytes(bytes[80..88].try_into().unwrap());
        let hands_white = u64::from_le_bytes(bytes[88..96].try_into().unwrap());
        let kind_bb = KindBitBoard::from_raw_parts(promote, kind0, kind1, kind2);
        let mut result = Self {
            black_bb,
            kind_bb,
            hands: Hands {
                h: [hands_black, hands_white],
            },
            digest: 0,
        };
        for pos in result.kind_bb.occupied() {
            result.digest ^= result.hash_at(pos);
        }
        result
    }

    pub fn sfen(&self) -> String {
        PositionAux::new(self.clone(), None).sfen()
    }

    pub fn try_set(&mut self, pos: Square, color: Color, kind: Kind) -> anyhow::Result<()> {
        self.check_can_set(pos, color, kind)?;
        self.set(pos, color, kind);
        Ok(())
    }

    pub fn check_can_set(&self, pos: Square, color: Color, kind: Kind) -> anyhow::Result<()> {
        if self.get(pos).is_some() {
            bail!("already occupied");
        }
        if self.used_kind_count(kind) >= kind.max_count() {
            bail!("too many pieces");
        }
        if kind == Kind::Pawn && self.col_has_pawn(color, pos.col()) {
            bail!("double pawns");
        }
        if !is_movable(color, pos, kind) {
            bail!("unmovable");
        }
        Ok(())
    }

    fn used_kind_count(&self, kind: Kind) -> u32 {
        let kind = kind.maybe_unpromote();
        let mut res = Color::iter()
            .map(|c| self.hands().count(c, kind))
            .sum::<usize>() as u32;
        res += self.kind_bb().bitboard(kind).count_ones();
        if let Some(kind) = kind.promote() {
            res += self.kind_bb().bitboard(kind).count_ones();
        }
        res
    }

    #[inline(always)]
    fn col_has_pawn(&self, color: Color, col: usize) -> bool {
        !(self.bitboard(color, Kind::Pawn) & BitBoard::col_bb(col)).is_empty()
    }
}

#[derive(Clone)]
pub struct PositionAux {
    core: Position,
    occupied: BitBoard,
    white_bb: BitBoard,
    stone: BitBoard,
    stone_digest: u64,
    white_king_pos: Option<Square>,
    black_king_pos: Option<Option<Square>>,
    has_stone_flag: bool,
    /// Per-square 4-bit kind cache. Lives here (not on `Position`) so stored
    /// `Position` instances stay slim. Built lazily in `PositionAux::new`,
    /// maintained incrementally on `set`/`unset`/`change_kind`/`move_piece`.
    kind_at: KindCache,
}

impl Default for PositionAux {
    fn default() -> Self {
        Self {
            core: Position::default(),
            occupied: BitBoard::default(),
            white_bb: BitBoard::default(),
            stone: BitBoard::EMPTY,
            stone_digest: 0,
            white_king_pos: None,
            black_king_pos: None,
            has_stone_flag: false,
            kind_at: EMPTY_KIND_CACHE,
        }
    }
}

impl PartialEq for PositionAux {
    fn eq(&self, other: &Self) -> bool {
        self.core == other.core && self.stone() == other.stone()
    }
}

impl Eq for PositionAux {}

impl Debug for PositionAux {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.clone().sfen_url())
    }
}

impl PositionAux {
    pub fn new(core: Position, stone: Option<BitBoard>) -> Self {
        let kind_at = build_kind_cache(core.kind_bb());
        Self::from_parts(core, kind_at, stone)
    }

    /// Build a `PositionAux` from a pre-computed kind cache. Skips the
    /// O(occupied) cache rebuild in `new` — caller is responsible for keeping
    /// `kind_at` in sync with `core.kind_bb()`. Used by low-memory solvers that
    /// maintain the cache alongside `Position` to avoid per-conversion rebuilds.
    pub fn from_parts(core: Position, kind_at: KindCache, stone: Option<BitBoard>) -> Self {
        let occupied = core.kind_bb().occupied();
        let white_bb = occupied.and_not(core.black());
        let king_bb = core.kind_bb().bitboard(Kind::King);
        let white_king_pos = (king_bb & white_bb).next();
        let black_king_pos = Some((king_bb & core.black()).next());
        let mut res = Self {
            core,
            white_bb,
            occupied,
            stone: BitBoard::EMPTY,
            stone_digest: 0,
            white_king_pos,
            black_king_pos,
            has_stone_flag: false,
            kind_at,
        };
        if let Some(stone) = stone {
            res.set_stone(stone);
        }
        res
    }

    /// Read-only access to the per-square kind cache. Callers maintaining
    /// `(Position, KindCache)` storage use this to snapshot the cache for
    /// inheritance into descendants.
    #[inline(always)]
    pub fn kind_at(&self) -> &KindCache {
        &self.kind_at
    }

    #[inline]
    pub fn moved_digest(&self, movement: &Movement) -> u64 {
        self.core.moved_digest(movement) ^ self.stone_digest
    }

    #[inline(always)]
    pub fn kind_bb(&self, kind: Kind) -> BitBoard {
        self.core.kind_bb().bitboard(kind)
    }

    #[inline(always)]
    pub fn bitboard(&self, color: Color, kind: Kind) -> BitBoard {
        self.kind_bb(kind) & self.color_bb(color)
    }

    #[inline(always)]
    pub fn occupied_bb(&self) -> BitBoard {
        self.occupied
    }

    #[inline(always)]
    pub(crate) fn capturable_by(&self, color: Color) -> BitBoard {
        if color.is_black() {
            self.white_bb()
        } else {
            self.core.black()
        }
    }

    /// Returns `color's pieces ∪ stones`. `occupied` already carries stone bits
    /// (see set_stone), so this can be expressed as `occupied & ~other_color`,
    /// a single bitboard op — replaces the previous "color_bb (| stone if Some)"
    /// pattern that required reading the `stone` field on every call.
    #[inline(always)]
    pub(crate) fn color_bb_and_stone(&self, color: Color) -> BitBoard {
        let other_color_bb = if color.is_black() {
            self.white_bb()
        } else {
            self.core.black()
        };
        self.occupied.and_not(other_color_bb)
    }

    #[inline(always)]
    pub fn black_bb(&self) -> BitBoard {
        self.core.black()
    }

    #[inline(always)]
    pub fn white_bb(&self) -> BitBoard {
        self.white_bb
    }

    #[inline(always)]
    pub fn color_bb(&self, color: Color) -> BitBoard {
        if color.is_black() {
            self.core.black()
        } else {
            self.white_bb()
        }
    }

    #[inline(always)]
    pub fn hands(&self) -> Hands {
        self.core.hands()
    }

    #[inline(always)]
    pub(crate) fn must_get_kind(&self, pos: Square) -> Kind {
        must_kind_from_cache(&self.kind_at, pos)
    }

    #[inline(always)]
    pub(crate) fn get_kind(&self, dest: Square) -> Option<Kind> {
        kind_from_cache(&self.kind_at, dest)
    }

    #[inline(always)]
    pub(crate) fn capture_hint_code(&self, dest: Square) -> u8 {
        capture_hint_code_from_cache(&self.kind_at, dest)
    }

    #[inline(always)]
    pub fn get(&self, pos: Square) -> Option<(Color, Kind)> {
        if self.has_stone(pos) {
            return None;
        }
        if !self.occupied_bb().contains(pos) {
            return None;
        }
        Some((
            Color::from_is_black(self.black_bb().contains(pos)),
            self.must_get_kind(pos),
        ))
    }

    #[inline(always)]
    pub fn turn(&self) -> Color {
        self.core.turn()
    }

    #[inline(always)]
    pub(crate) fn goldish(&self) -> BitBoard {
        self.core.kind_bb().goldish()
    }

    #[inline(always)]
    pub(crate) fn black_non_propawn_goldish(&self) -> BitBoard {
        self.core.kind_bb.non_propawn_goldish() & self.core.black()
    }

    #[inline(always)]
    pub(crate) fn set_black_mask_to_propawn(&mut self, mask: BitBoard, board_diff: u64) {
        self.core.kind_bb.set_mask_to_propawn(mask);
        self.core.digest ^= board_diff;
    }

    #[inline(always)]
    pub(crate) fn kind_at_mut(&mut self) -> &mut KindCache {
        &mut self.kind_at
    }

    #[inline(always)]
    pub(crate) fn black_hand_kinds(&self) -> crate::piece::Kinds {
        self.hands().kinds(Color::BLACK)
    }

    #[inline(always)]
    pub(crate) fn black_col_has_pawn(&self, sq: Square) -> bool {
        self.col_has_pawn(Color::BLACK, sq.col())
    }

    #[inline(always)]
    pub(crate) fn hand_kinds(&self, c: Color) -> crate::piece::Kinds {
        self.hands().kinds(c)
    }

    #[inline(always)]
    pub(crate) fn has_hand(&self, c: Color, k: Kind) -> bool {
        self.hands().has(c, k)
    }

    #[inline(always)]
    pub(crate) fn no_pawn_cols_mask(&self, c: Color) -> BitBoard {
        BitBoard::FULL.and_not(self.bitboard(c, Kind::Pawn).col_mask_bb())
    }

    #[inline(always)]
    pub(crate) fn pawn_silver_goldish(&self) -> BitBoard {
        self.core.kind_bb().pawn_silver_goldish()
    }

    #[inline(always)]
    pub(crate) fn bishopish(&self) -> BitBoard {
        self.core.kind_bb.bishopish()
    }

    #[inline(always)]
    pub(crate) fn rookish(&self) -> BitBoard {
        self.core.kind_bb.rookish()
    }

    #[inline(always)]
    pub(crate) fn kind_bitboard(&self) -> &KindBitBoard {
        &self.core.kind_bb
    }

    /// Promote-layer bitboard accessor; splits `bishopish() & black_bb` into
    /// raw and promoted variants without two `bitboard(BLACK, kind)` lookups.
    #[inline(always)]
    pub(crate) fn kind_bb_promote_layer(&self) -> BitBoard {
        self.core.kind_bb.promote_layer()
    }

    #[inline(always)]
    pub fn pawn_drop(&self) -> bool {
        self.core.pawn_drop()
    }

    pub fn checked_slow(&self, king_color: Color) -> bool {
        attacker(self, king_color, true).is_some()
    }

    #[inline(always)]
    pub fn white_king_pos(&self) -> Square {
        self.white_king_pos
            .unwrap_or_else(|| (self.kind_bb(Kind::King) & self.white_bb()).singleton())
    }

    #[inline(always)]
    pub fn black_king_pos(&self) -> Option<Square> {
        self.black_king_pos
            .unwrap_or_else(|| (self.kind_bb(Kind::King) & self.black_bb()).next())
    }

    #[inline]
    pub fn do_move(&mut self, movement: &Movement) {
        let turn = self.turn();

        if movement.is_move() {
            let source = movement.source();
            let dest = movement.dest();
            let source_kind = movement
                .source_kind_hint()
                .unwrap_or_else(|| self.must_get_kind(source));
            let capture_kind = movement
                .capture_kind_hint()
                .unwrap_or_else(|| self.get_kind(dest));
            if let Some(capture_kind) = capture_kind {
                self.unset(dest, turn.opposite(), capture_kind);
                self.hands_mut().add(turn, capture_kind.maybe_unpromote());
            }
            if movement.promote() {
                let dest_kind = source_kind.promote().unwrap();
                self.unset(source, turn, source_kind);
                self.set(dest, turn, dest_kind);
            } else {
                // Common path (~70% of moves): no promotion, no kind change.
                // `move_piece` fuses unset(src) + set(dst) into a single
                // XOR-toggle on each layer bitboard.
                self.move_piece(source, dest, turn, source_kind);
            }

            self.core.set_pawn_drop(false);
            self.core.toggle_turn();
        } else {
            let pos = movement.drop_pos();
            let kind = movement.drop_kind();
            self.set(pos, turn, kind);
            self.hands_mut().remove(turn, kind);

            self.core.set_pawn_drop(kind == Kind::Pawn);
            self.core.toggle_turn();
        }
    }

    #[inline]
    pub(crate) fn do_move_fast(&mut self, movement: &Movement) -> FastUndo {
        let prev_turn = self.turn();
        let prev_hands = self.core.hands;
        let prev_digest = self.core.digest;
        let prev_white_king = self.white_king_pos;
        let prev_black_king = self.black_king_pos;

        if movement.is_move() {
            let source = movement.source();
            let dest = movement.dest();
            let src_encoded = read_kind_raw(&self.kind_at, source.index());
            let dst_encoded = read_kind_raw(&self.kind_at, dest.index());
            debug_assert!((1..=14).contains(&src_encoded));
            let source_kind = Kind::from_u8_unchecked(src_encoded - 1);
            if dst_encoded != 0 {
                let capture_kind = Kind::from_u8_unchecked(dst_encoded - 1);
                self.unset(dest, prev_turn.opposite(), capture_kind);
                self.hands_mut()
                    .add(prev_turn, capture_kind.maybe_unpromote());
            }
            if movement.promote() {
                let dest_kind = source_kind.promote().unwrap();
                self.unset(source, prev_turn, source_kind);
                self.set(dest, prev_turn, dest_kind);
            } else {
                self.move_piece(source, dest, prev_turn, source_kind);
            }
            self.core.set_pawn_drop(false);
            self.core.toggle_turn();
            FastUndo {
                movement: *movement,
                prev_turn,
                src_encoded,
                dst_encoded,
                prev_white_king,
                prev_black_king,
                prev_hands,
                prev_digest,
            }
        } else {
            let pos = movement.drop_pos();
            let kind = movement.drop_kind();
            self.set(pos, prev_turn, kind);
            self.hands_mut().remove(prev_turn, kind);
            self.core.set_pawn_drop(kind == Kind::Pawn);
            self.core.toggle_turn();
            FastUndo {
                movement: *movement,
                prev_turn,
                src_encoded: 0,
                dst_encoded: 0,
                prev_white_king,
                prev_black_king,
                prev_hands,
                prev_digest,
            }
        }
    }

    #[inline]
    pub(crate) fn undo_move_fast(&mut self, u: FastUndo) {
        self.core.hands = u.prev_hands;
        self.core.digest = u.prev_digest;
        self.white_king_pos = u.prev_white_king;
        self.black_king_pos = u.prev_black_king;

        if u.src_encoded == 0 {
            let pos = u.movement.drop_pos();
            let kind = u.movement.drop_kind();
            self.occupied.unset(pos);
            if u.prev_turn.is_white() {
                self.white_bb.unset(pos);
            } else {
                self.core.black_bb.unset(pos);
            }
            self.core.kind_bb.unset(pos, kind);
            write_kind_idx(&mut self.kind_at, pos.index(), 0);
        } else {
            let src = u.movement.source();
            let dst = u.movement.dest();
            let src_kind = Kind::from_u8_unchecked(u.src_encoded - 1);
            write_kind_idx(&mut self.kind_at, src.index(), u.src_encoded);
            write_kind_idx(&mut self.kind_at, dst.index(), u.dst_encoded);

            if !u.movement.promote() && u.dst_encoded == 0 {
                let mask = BitBoard::sq_bit(src).u128() | BitBoard::sq_bit(dst).u128();
                self.occupied.toggle_mask(mask);
                if u.prev_turn.is_white() {
                    self.white_bb.toggle_mask(mask);
                } else {
                    self.core.black_bb.toggle_mask(mask);
                }
                self.core.kind_bb.move_piece(dst, src, src_kind);
            } else {
                let dst_after_kind = if u.movement.promote() {
                    src_kind.promote().unwrap()
                } else {
                    src_kind
                };
                if u.prev_turn.is_white() {
                    self.white_bb.unset(dst);
                } else {
                    self.core.black_bb.unset(dst);
                }
                self.core.kind_bb.unset(dst, dst_after_kind);

                self.occupied.set(src);
                if u.prev_turn.is_white() {
                    self.white_bb.set(src);
                } else {
                    self.core.black_bb.set(src);
                }
                self.core.kind_bb.set(src, src_kind);

                if u.dst_encoded != 0 {
                    let cap_kind = Kind::from_u8_unchecked(u.dst_encoded - 1);
                    if u.prev_turn.is_white() {
                        self.core.black_bb.set(dst);
                    } else {
                        self.white_bb.set(dst);
                    }
                    self.core.kind_bb.set(dst, cap_kind);
                } else {
                    self.occupied.unset(dst);
                }
            }
        }
    }

    #[inline(always)]
    pub(crate) fn black_digest_ctx(&self) -> BlackDigestCtx {
        debug_assert_eq!(self.turn(), Color::BLACK);
        let h = self.hands();
        let h0_move_base = (h.h[0] & !PAWN_DROP_FLAG) | TURN_FLAG;
        let const_xor =
            h.h[1].wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ self.core.digest ^ self.stone_digest;
        BlackDigestCtx {
            h0_move_base,
            const_xor,
            no_cap_base: h0_move_base ^ const_xor,
        }
    }

    pub fn digest(&self) -> u64 {
        self.core.digest() ^ self.stone_digest
    }

    /// Zobrist digest of the board (and optional stones), excluding hands and
    /// the side to move.  This is useful for detecting mechanisms that merely
    /// revisit the same board while transferring indistinguishable hand
    /// pieces.
    pub fn board_digest(&self) -> u64 {
        self.core.digest ^ self.stone_digest
    }

    #[inline(always)]
    pub fn unset(&mut self, pos: Square, color: Color, kind: Kind) {
        self.occupied.unset(pos);
        if color.is_white() {
            self.white_bb.unset(pos);
        }

        if kind == Kind::King {
            if color.is_black() {
                self.black_king_pos = None;
            } else {
                self.white_king_pos = None;
            }
        }

        self.core.unset(pos, color, kind);
        write_kind_idx(&mut self.kind_at, pos.index(), 0);
    }

    #[inline(always)]
    pub fn set(&mut self, pos: Square, color: Color, kind: Kind) {
        debug_assert!(!self.has_stone(pos));
        self.occupied.set(pos);
        if color.is_white() {
            self.white_bb.set(pos);
        }

        if kind == Kind::King {
            if color.is_black() {
                self.black_king_pos = Some(Some(pos));
            } else {
                self.white_king_pos = Some(pos);
            }
        }

        self.core.set(pos, color, kind);
        write_kind_idx(&mut self.kind_at, pos.index(), encode_kind(kind));
    }

    /// Replace the kind at `pos` (same color, neither old nor new is King).
    /// Skips occupied / white_bb / King tracking mutations that would cancel.
    #[inline(always)]
    pub fn change_kind(&mut self, pos: Square, color: Color, old: Kind, new: Kind) {
        debug_assert_ne!(old, Kind::King);
        debug_assert_ne!(new, Kind::King);
        self.core.change_kind(pos, color, old, new);
        write_kind_idx(&mut self.kind_at, pos.index(), encode_kind(new));
    }

    /// Move a piece from `src` to `dst` (same color, same kind). Faster than
    /// `unset(src) + set(dst)` due to XOR-toggle on bitboards (one op per
    /// layer/color bitboard instead of two) and a single combined digest XOR.
    #[inline(always)]
    pub fn move_piece(&mut self, src: Square, dst: Square, color: Color, kind: Kind) {
        debug_assert!(!self.has_stone(dst));
        let mask = BitBoard::sq_bit(src).u128() | BitBoard::sq_bit(dst).u128();
        self.occupied.toggle_mask(mask);
        if color.is_white() {
            self.white_bb.toggle_mask(mask);
        }
        if kind == Kind::King {
            if color.is_black() {
                self.black_king_pos = Some(Some(dst));
            } else {
                self.white_king_pos = Some(dst);
            }
        }
        self.core.move_piece(src, dst, color, kind);
        let encoded = encode_kind(kind);
        write_kind_idx(&mut self.kind_at, src.index(), 0);
        write_kind_idx(&mut self.kind_at, dst.index(), encoded);
    }

    pub fn hands_mut(&mut self) -> &mut Hands {
        self.core.hands_mut()
    }

    pub fn set_turn(&mut self, color: Color) {
        self.core.set_turn(color);
    }

    pub fn shift(&mut self, dir: Direction) {
        if self.has_stone_flag {
            self.stone.shift(dir)
        }
        self.occupied.shift(dir);
        self.white_bb.shift(dir);
        if let Some(pos) = self.white_king_pos.as_mut() {
            pos.shift(dir)
        }
        self.black_king_pos
            .as_mut()
            .map(|pos| pos.as_mut().map(|pos| pos.shift(dir)));

        self.core.shift(dir);
        // Per-square cache cannot be shifted directly; rebuild from bitboards.
        self.kind_at = build_kind_cache(self.core.kind_bb());
    }

    #[inline(always)]
    pub fn must_king_pos(&self, king_color: Color) -> Square {
        if king_color.is_black() {
            self.black_king_pos().unwrap()
        } else {
            self.white_king_pos()
        }
    }

    #[inline(always)]
    pub(crate) fn must_turn_king_pos(&self) -> Square {
        if self.turn().is_black() {
            self.black_king_pos().unwrap()
        } else {
            self.white_king_pos()
        }
    }

    pub fn white_king_attack_squares(&self, kind: Kind) -> BitBoard {
        let white_king_pos = self.white_king_pos();
        reachable_sub(self, Color::WHITE, white_king_pos, kind)
    }

    pub fn core(&self) -> &Position {
        &self.core
    }

    pub fn from_sfen(s: &str) -> anyhow::Result<Self> {
        sfen::decode_position(s)
    }

    pub fn sfen(&self) -> String {
        sfen::encode_position(self)
    }

    pub fn sfen_url(&self) -> String {
        sfen::sfen_to_image_url(&self.sfen())
    }

    pub fn set_pawn_drop(&mut self, pawn_drop: bool) {
        self.core.set_pawn_drop(pawn_drop);
    }

    #[inline(always)]
    pub fn stone(&self) -> Option<BitBoard> {
        self.has_stone_flag.then_some(self.stone)
    }

    /// Serialize to 113 bytes: `core.to_bytes()` (96) + stone_flag (1) + stone u128 LE (16).
    /// stone_flag=0 → no stone; stone_flag=1 → stone present in the following 16 bytes.
    pub fn to_bytes(&self) -> [u8; 113] {
        let mut buf = [0u8; 113];
        buf[0..96].copy_from_slice(&self.core.to_bytes());
        if let Some(s) = self.stone() {
            buf[96] = 1;
            buf[97..113].copy_from_slice(&s.u128().to_le_bytes());
        }
        buf
    }

    /// Deserialize from 113 bytes produced by `to_bytes`.
    pub fn from_bytes(bytes: &[u8; 113]) -> Self {
        let core = Position::from_bytes(bytes[0..96].try_into().unwrap());
        let stone = if bytes[96] == 0 {
            None
        } else {
            Some(BitBoard::from_u128(u128::from_le_bytes(
                bytes[97..113].try_into().unwrap(),
            )))
        };
        Self::new(core, stone)
    }

    #[inline(always)]
    fn has_stone(&self, pos: Square) -> bool {
        self.has_stone_flag && self.stone.contains(pos)
    }

    /// Return a cloned `PositionAux` with `sq` set to `(Color::BLACK, kind)` and
    /// `turn` set to `Color::WHITE`, leaving hand masks unchanged.
    #[inline]
    pub fn after_black_drop_for_white(&self, sq: Square, kind: Kind) -> Self {
        let mut child = self.clone();
        if child.has_stone(sq) {
            child.stone.unset(sq);
            child.occupied.unset(sq);
            child.has_stone_flag = !child.stone.is_empty();
            child.stone_digest ^= zobrist_stone(sq);
        } else if let Some((old_c, old_k)) = child.get(sq) {
            child.unset(sq, old_c, old_k);
        }
        child.set(sq, Color::BLACK, kind);
        child.set_turn(Color::WHITE);
        child
    }

    pub fn undo_move(&mut self, token: &super::UndoMove) -> Movement {
        use super::UndoMove::*;
        let prev_turn = self.turn().opposite();
        match *token {
            UnDrop(pos, pawn_drop) => {
                let k = self.must_get_kind(pos);
                self.unset(pos, prev_turn, k);
                self.hands_mut().add(prev_turn, k.maybe_unpromote());
                self.core.set_pawn_drop(pawn_drop);
                self.core.set_turn(prev_turn);
                Movement::drop(pos, k.maybe_unpromote())
            }
            UnMove {
                source: from,
                dest: to,
                promote,
                capture,
                pawn_drop,
            } => {
                let k = self.must_get_kind(to);
                let prev_k = if promote { k.unpromote().unwrap() } else { k };
                if !promote && capture.is_none() {
                    self.move_piece(to, from, prev_turn, k);
                } else {
                    self.unset(to, prev_turn, k);
                    self.set(from, prev_turn, prev_k);
                    if let Some(captured_k) = capture {
                        self.set(to, prev_turn.opposite(), captured_k);
                        self.hands_mut()
                            .remove(prev_turn, captured_k.maybe_unpromote());
                    }
                }
                self.core.set_pawn_drop(pawn_drop);
                self.core.set_turn(prev_turn);
                Movement::move_with_hint(from, prev_k, to, promote, capture)
            }
        }
    }

    #[inline]
    pub(crate) fn undo_move_with_redo(&mut self, token: &super::UndoMove) -> FastRedo {
        let prev_hands = self.core.hands;
        let prev_digest = self.core.digest;
        let prev_white_king = self.white_king_pos;
        let prev_black_king = self.black_king_pos;
        let fwd_move = self.undo_move(token);
        FastRedo {
            fwd_move,
            prev_hands,
            prev_digest,
            prev_white_king,
            prev_black_king,
        }
    }

    #[inline]
    pub(crate) fn redo_move_fast(&mut self, r: FastRedo) {
        let mover = self.turn();
        if r.fwd_move.is_drop() {
            let pos = r.fwd_move.drop_pos();
            let k = r.fwd_move.drop_kind();
            self.occupied.set(pos);
            if mover.is_white() {
                self.white_bb.set(pos);
            } else {
                self.core.black_bb.set(pos);
            }
            self.core.kind_bb.set(pos, k);
            write_kind_idx(&mut self.kind_at, pos.index(), encode_kind(k));
        } else {
            let src = r.fwd_move.source();
            let dst = r.fwd_move.dest();
            let src_k = r.fwd_move.source_kind_hint().unwrap();
            let cap_k = r.fwd_move.capture_kind_hint().unwrap();
            if !r.fwd_move.promote() && cap_k.is_none() {
                let mask = BitBoard::sq_bit(src).u128() | BitBoard::sq_bit(dst).u128();
                self.occupied.toggle_mask(mask);
                if mover.is_white() {
                    self.white_bb.toggle_mask(mask);
                } else {
                    self.core.black_bb.toggle_mask(mask);
                }
                self.core.kind_bb.move_piece(src, dst, src_k);
                write_kind_idx(&mut self.kind_at, src.index(), 0);
                write_kind_idx(&mut self.kind_at, dst.index(), encode_kind(src_k));
            } else {
                if let Some(ck) = cap_k {
                    if mover.is_white() {
                        self.core.black_bb.unset(dst);
                    } else {
                        self.white_bb.unset(dst);
                    }
                    self.core.kind_bb.unset(dst, ck);
                } else {
                    self.occupied.set(dst);
                }
                self.occupied.unset(src);
                if mover.is_white() {
                    self.white_bb.unset(src);
                    self.white_bb.set(dst);
                } else {
                    self.core.black_bb.unset(src);
                    self.core.black_bb.set(dst);
                }
                let dst_k = if r.fwd_move.promote() {
                    src_k.promote().unwrap()
                } else {
                    src_k
                };
                self.core.kind_bb.unset(src, src_k);
                self.core.kind_bb.set(dst, dst_k);
                write_kind_idx(&mut self.kind_at, src.index(), 0);
                write_kind_idx(&mut self.kind_at, dst.index(), encode_kind(dst_k));
            }
        }
        self.core.hands = r.prev_hands;
        self.core.digest = r.prev_digest;
        self.white_king_pos = r.prev_white_king;
        self.black_king_pos = r.prev_black_king;
    }

    pub fn col_has_pawn(&self, color: Color, col: usize) -> bool {
        self.core.col_has_pawn(color, col)
    }

    pub fn flipped(&self) -> Self {
        let mut core = Position::default();
        let mut stone = BitBoard::default();
        for pos in Square::iter() {
            if let Some((color, kind)) = self.get(pos) {
                core.set(pos.flipped(), color.opposite(), kind);
            }
            if self.stone().is_some_and(|stone| stone.contains(pos)) {
                stone.set(pos.flipped());
            }
        }
        core.set_turn(self.turn().opposite());
        for k in KINDS[0..NUM_HAND_KIND].iter().copied() {
            core.hands_mut()
                .add_n(Color::WHITE, k, self.hands().count(Color::BLACK, k));
            core.hands_mut()
                .add_n(Color::BLACK, k, self.hands().count(Color::WHITE, k));
        }

        Self::new(core, stone.into())
    }

    pub fn set_stone(&mut self, stone: BitBoard) {
        assert!(!self.has_stone_flag);
        self.has_stone_flag = true;
        self.stone = stone;
        self.occupied |= stone;

        for pos in stone {
            self.stone_digest ^= zobrist_stone(pos);
        }
    }

    pub fn try_set(&mut self, pos: Square, color: Color, kind: Kind) -> anyhow::Result<()> {
        self.core.try_set(pos, color, kind)
    }

    pub fn can_set(&self, pos: Square, color: Color, kind: Kind) -> anyhow::Result<()> {
        self.core.check_can_set(pos, color, kind)
    }

    pub fn settable_bb(&self, color: Color, kind: Kind) -> BitBoard {
        if self.core.used_kind_count(kind) >= kind.max_count() {
            return BitBoard::EMPTY;
        }

        let occupied = self.occupied_bb();
        let unmovable = kind.unmovable_bb(color);
        if kind == Kind::Pawn {
            let pawn_mask = self.bitboard(color, Kind::Pawn).col_mask_bb();
            return BitBoard::FULL.and_not(occupied | unmovable | pawn_mask);
        }
        BitBoard::FULL.and_not(occupied | unmovable)
    }

    pub fn undo_digest(&self, token: &UndoMove) -> u64 {
        self.core.undo_digest(token) ^ self.stone_digest
    }

    pub fn is_illegal_initial_position(&self) -> bool {
        for c in Color::iter() {
            let pawns = self.bitboard(c, Kind::Pawn).u128();
            for i in 0..9 {
                if (pawns >> (i * 9) & 0x1FF).count_ones() > 1 {
                    return true;
                }
            }
            for k in [Kind::Pawn, Kind::Lance, Kind::Knight] {
                if !(k.unmovable_bb(c) & self.bitboard(c, k)).is_empty() {
                    return true;
                }
            }
        }
        false
    }

    #[inline(always)]
    pub fn king_pos(&self, king_color: Color) -> Option<Square> {
        if king_color.is_black() {
            self.black_king_pos()
        } else {
            self.white_king_pos().into()
        }
    }

    // TODO: remember attackers
}

#[derive(Clone, Copy)]
pub(crate) struct FastUndo {
    movement: Movement,
    prev_turn: Color,
    src_encoded: u8,
    dst_encoded: u8,
    prev_white_king: Option<Square>,
    prev_black_king: Option<Option<Square>>,
    prev_hands: Hands,
    prev_digest: u64,
}

#[derive(Clone, Copy)]
pub(crate) struct FastRedo {
    fwd_move: Movement,
    prev_hands: Hands,
    prev_digest: u64,
    prev_white_king: Option<Square>,
    prev_black_king: Option<Option<Square>>,
}

#[derive(Clone, Copy)]
pub(crate) struct BlackDigestCtx {
    h0_move_base: u64,
    const_xor: u64,
    no_cap_base: u64,
}

impl BlackDigestCtx {
    #[inline(always)]
    pub(crate) fn moved_digest(&self, pos: &PositionAux, m: &Movement) -> u64 {
        let res = if m.is_drop() {
            let sq = m.drop_pos();
            let k = m.drop_kind();
            let pawn_flag = if k == Kind::Pawn { PAWN_DROP_FLAG } else { 0 };
            let h0 = (self.h0_move_base - Hands::bit_of(k)) | pawn_flag;
            h0 ^ self.const_xor ^ zobrist(Color::BLACK, sq, k)
        } else {
            let src = m.source();
            let dst = m.dest();
            let kind = match m.source_kind_hint() {
                Some(k) => k,
                None => pos.must_get_kind(src),
            };
            let dst_kind = if m.promote() {
                kind.promote().unwrap_or(kind)
            } else {
                kind
            };
            let z_move = zobrist(Color::BLACK, src, kind) ^ zobrist(Color::BLACK, dst, dst_kind);
            let cap = match m.capture_kind_hint() {
                Some(c) => c,
                None => pos.get_kind(dst),
            };
            match cap {
                None => self.no_cap_base ^ z_move,
                Some(c) => {
                    let h0 = self.h0_move_base + Hands::bit_of(c.maybe_unpromote());
                    h0 ^ self.const_xor ^ z_move ^ zobrist(Color::WHITE, dst, c)
                }
            }
        };
        debug_assert_eq!(res, pos.moved_digest(m));
        res
    }
}

/// Frontier-storage form of a position carrying `Position`, `KindCache`, and cached
/// king squares in the existing struct padding (`208 B` total, zero extra bytes over
/// `(Position, KindCache)`). Loading back into `PositionAux` skips both
/// `build_kind_cache` and `bitboard(Kind::King)` bit scans.
#[derive(Clone)]
pub struct CachedPosition {
    core: Position,
    kind_at: KindCache,
    white_king_pos: Option<Square>,
    black_king_pos: Option<Option<Square>>,
}

impl CachedPosition {
    #[inline(always)]
    pub fn from_aux(aux: &PositionAux) -> Self {
        Self {
            core: aux.core.clone(),
            kind_at: aux.kind_at,
            white_king_pos: aux.white_king_pos,
            black_king_pos: aux.black_king_pos,
        }
    }

    pub fn from_position(core: Position) -> Self {
        let kind_at = build_kind_cache(core.kind_bb());
        let occupied = core.kind_bb().occupied();
        let white_bb = occupied.and_not(core.black());
        let king_bb = core.kind_bb().bitboard(Kind::King);
        Self {
            white_king_pos: (king_bb & white_bb).next(),
            black_king_pos: Some((king_bb & core.black()).next()),
            core,
            kind_at,
        }
    }

    #[inline(always)]
    pub fn to_aux(&self, stone: Option<BitBoard>) -> PositionAux {
        let occupied = self.core.kind_bb().occupied();
        let white_bb = occupied.and_not(self.core.black());
        let white_king_pos = self
            .white_king_pos
            .or_else(|| (self.core.kind_bb().bitboard(Kind::King) & white_bb).next());
        let black_king_pos = self.black_king_pos.or_else(|| {
            Some((self.core.kind_bb().bitboard(Kind::King) & self.core.black()).next())
        });
        let mut res = PositionAux {
            core: self.core.clone(),
            occupied,
            white_bb,
            stone: BitBoard::EMPTY,
            stone_digest: 0,
            white_king_pos,
            black_king_pos,
            has_stone_flag: false,
            kind_at: self.kind_at,
        };
        if let Some(s) = stone {
            res.set_stone(s);
        }
        res
    }

    #[inline(always)]
    pub fn core(&self) -> &Position {
        &self.core
    }

    #[inline]
    pub fn apply_movement(&mut self, m: &Movement) {
        let turn = self.core.turn();
        if m.is_move() {
            let src = m.source();
            let dst = m.dest();
            if read_kind_raw(&self.kind_at, src.index()) == encode_kind(Kind::King) {
                if turn.is_black() {
                    self.black_king_pos = Some(Some(dst));
                } else {
                    self.white_king_pos = Some(dst);
                }
            }
            if read_kind_raw(&self.kind_at, dst.index()) == encode_kind(Kind::King) {
                if turn.is_black() {
                    self.white_king_pos = None;
                } else {
                    self.black_king_pos = Some(None);
                }
            }
        }
        apply_movement_to_cache(&mut self.kind_at, m);
        self.core.do_move(m);
    }

    #[inline]
    pub fn after_movement(&self, m: &Movement) -> Self {
        let mut next = self.clone();
        next.apply_movement(m);
        next
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        direction::Direction,
        position::{position::PositionAux, BitBoard, Square},
    };

    use super::{Color, Kind, Position};

    #[test]
    fn test_shift() {
        let mut position = Position::default();
        position.set(Square::new(0, 0), Color::BLACK, Kind::Pawn);
        position.shift(Direction::Down);

        assert_eq!(position.digest(), {
            let mut position = Position::default();
            position.set(Square::new(0, 1), Color::BLACK, Kind::Pawn);
            position.digest()
        });
    }

    #[test]
    fn digest_no_collision() {
        for (pos1, pos2) in [
            (
                "9/9/5B3/4kb3/9/5+R3/9/9/2+R6 b 4g4s4n4l18p",
                "9/9/5B3/4kb3/9/5+R3/2R6/9/9 b 4g4s4n4l18p",
            ),
            (
                "9/9/5B3/4kb3/2R6/5+R3/9/9/9 b 4g4s4n4l18p",
                "9/9/5B3/4kb3/9/5+R3/2R6/9/9 b 4g4s4n4l18p",
            ),
        ] {
            let mut pos1 = PositionAux::from_sfen(pos1).unwrap();
            let mut pos2 = PositionAux::from_sfen(pos2).unwrap();

            for pawn_drop1 in [true, false] {
                for pawn_drop2 in [true, false] {
                    pos1.set_pawn_drop(pawn_drop1);
                    pos2.set_pawn_drop(pawn_drop2);

                    assert_ne!(pos1, pos2);
                    assert_ne!(pos1.digest(), pos2.digest(), "{:?} {:?}", pos1, pos2);

                    pretty_assertions::assert_eq!(
                        PositionAux::from_sfen(&pos1.sfen()).unwrap(),
                        pos1
                    );
                    pretty_assertions::assert_eq!(
                        PositionAux::from_sfen(&pos2.sfen()).unwrap(),
                        pos2
                    );
                }
            }
        }
    }

    #[test]
    fn position_size() {
        // 16 (black_bb) + 64 (kind_bb) + 16 (hands) + 8 (digest) = 104, padded to
        // 112 by the 16-byte alignment that the u128 `hands` field imposes.
        assert_eq!(std::mem::size_of::<Position>(), 112);
    }

    #[test]
    fn test_stone() {
        use crate::position::Position;

        let mut stone = BitBoard::default();
        stone.set(Square::new(0, 0));
        let position = PositionAux::new(Position::default(), stone.into());

        assert_eq!(position.sfen(), "8O/9/9/9/9/9/9/9/9 b - 1");
    }
}
