-- AUTO-GENERATED FROM `rust/fmrs_core/src/position/advance/black_kernel.rs`.
-- DO NOT EDIT MANUALLY. Regenerate via:
--   UPDATE_LEAN_KERNEL=1 cargo test -p fmrs_core --test transpile_black_kernel

import Fmrs.Primitives

namespace Fmrs.Generated

def check_pin_between (acc : BitBoard) (blocker_bb : BitBoard) (occupied : BitBoard) (between : BitBoard) : BitBoard :=
  let blockers := (between &&& occupied)
  if ((blockers).countOnes == 1) then
    let b := (blockers).singleton
    if (blocker_bb).contains (b) then
      (acc).withSq (b)
    else
      acc
  else
    acc

def compute_pinned_bb (pos : PositionAux) (king_color : Color) (blocker_color : Color) : BitBoard :=
  match (pos).king_pos (king_color) with
    | none =>
      BitBoard.EMPTY
    | some king_pos =>
      let attacker_color := (king_color).opposite
      let attacker_bb := (pos).color_bb (attacker_color)
      let occupied := (pos).occupied_bb
      let blocker_bb := (pos).color_bb (blocker_color)
      let lance_attackers := ((pos).bitboard (attacker_color) (Kind.lance) &&& lance_power (king_color) (king_pos))
      let acc := (lance_attackers).foldSquares (BitBoard.EMPTY) (fun acc attacker_pos => 
        check_pin_between (acc) (blocker_bb) (occupied) (rook_between (king_pos) (attacker_pos)))
      let bishop_attackers := (((pos).bishopish &&& attacker_bb) &&& bishop_power (king_pos))
      let acc := (bishop_attackers).foldSquares (acc) (fun acc attacker_pos => 
        check_pin_between (acc) (blocker_bb) (occupied) (bishop_between (king_pos) (attacker_pos)))
      let rook_attackers := (((pos).rookish &&& attacker_bb) &&& rook_power (king_pos))
      (rook_attackers).foldSquares (acc) (fun acc attacker_pos => 
        check_pin_between (acc) (blocker_bb) (occupied) (rook_between (king_pos) (attacker_pos)))

def restrict_by_pin (black_king_pos : Option Square) (black_pinned_bb : BitBoard) (src : Square) (raw_cands : BitBoard) : BitBoard :=
  if (black_pinned_bb).contains (src) then
    match black_king_pos with
      | some bk =>
        (raw_cands &&& BitBoard.rayFrom (bk) (src))
      | none =>
        raw_cands
  else
    raw_cands

def is_black_king_attacked_after_move (pos : PositionAux) (king_src : Square) (king_dst : Square) : Bool :=
  let occ_after := (((pos).occupied_bb).without (king_src)).withSq (king_dst)
  let white_after := ((pos).white_bb).without (king_dst)
  let step_hit := ((((((!(((((pawn_power (Color.black) (king_dst) &&& (pos).kind_bb (Kind.pawn)) &&& white_after))).isEmpty)) || (!(((((knight_power (Color.black) (king_dst) &&& (pos).kind_bb (Kind.knight)) &&& white_after))).isEmpty))) || (!(((((silver_power (Color.black) (king_dst) &&& (pos).kind_bb (Kind.silver)) &&& white_after))).isEmpty))) || (!(((((gold_power (Color.black) (king_dst) &&& (pos).goldish) &&& white_after))).isEmpty))) || (king_power (king_dst)).contains ((pos).white_king_pos)) || (!((((((king_power (king_dst) &&& (((pos).bishopish ||| (pos).rookish))) &&& (pos).kind_bb_promote_layer) &&& white_after))).isEmpty)))
  (((step_hit || (!(((((lance_reachable (occ_after) (Color.black) (king_dst) &&& (pos).kind_bb (Kind.lance)) &&& white_after))).isEmpty))) || (!(((((bishop_reachable (occ_after) (king_dst) &&& (pos).bishopish) &&& white_after))).isEmpty))) || (!(((((rook_reachable (occ_after) (king_dst) &&& (pos).rookish) &&& white_after))).isEmpty)))

def gen_drops (pos : PositionAux) : List HintedMovement :=
  let white_king_pos := (pos).white_king_pos
  (IntoList.toIterList ((pos).black_hand_kinds)).flatMap (fun kind =>
    if (!((((kind == Kind.pawn) && (pos).black_col_has_pawn (white_king_pos))))) then
      let empty_attack_squares := (reachable_sub (pos) (Color.white) (white_king_pos) (kind)).andNot ((pos).occupied_bb)
      (IntoList.toIterList (empty_attack_squares)).flatMap (fun dst =>
        emit_drop pos (dst) (kind))
    else
      [])

def gen_non_leap_direct (pos : PositionAux) (black_king_pos : Option Square) (black_pinned_bb : BitBoard) : List HintedMovement :=
  let white_king_pos := (pos).white_king_pos
  let lion_king_range := lion_king_power (white_king_pos)
  let attacker_cands := (((pos).pawn_silver_goldish &&& lion_king_range) &&& (pos).black_bb)
  if (attacker_cands).isEmpty then
    []
  else
    let king_range := (king_power (white_king_pos)).andNot ((pos).color_bb_and_stone (Color.black))
    let attack_pawn := power (Color.white) (white_king_pos) (Kind.pawn)
    let attack_silver := power (Color.white) (white_king_pos) (Kind.silver)
    let attack_gold := power (Color.white) (white_king_pos) (Kind.gold)
    (IntoList.toIterList (attacker_cands)).flatMap (fun attacker_pos =>
      let attacker_source_kind := (pos).must_get_kind (attacker_pos)
      let raw_range := (power (Color.black) (attacker_pos) (attacker_source_kind) &&& king_range)
      let attacker_range := restrict_by_pin (black_king_pos) (black_pinned_bb) (attacker_pos) (raw_range)
      if (!((attacker_range).isEmpty)) then
        let attack_unp := match attacker_source_kind with
          | Kind.pawn =>
            attack_pawn
          | Kind.silver =>
            attack_silver
          | _ =>
            attack_gold
        (
        (IntoList.toIterList ((attacker_range &&& attack_unp))).flatMap (fun dest =>
          emit_move pos (attacker_pos) (attacker_source_kind) (dest) (false))
        ) ++
(
        if ((attacker_source_kind == Kind.pawn) || (attacker_source_kind == Kind.silver)) then
          let attack_squares := if (BitBoard.BLACK_PROMOTABLE).contains (attacker_pos) then
            attack_gold
          else
            (attack_gold &&& BitBoard.BLACK_PROMOTABLE)
          (IntoList.toIterList ((attacker_range &&& attack_squares))).flatMap (fun dest =>
            emit_move pos (attacker_pos) (attacker_source_kind) (dest) (true))
        else
          []
        )
      else
        [])

def gen_lance_or_knight_direct (pos : PositionAux) (black_king_pos : Option Square) (black_pinned_bb : BitBoard) (source_kind : Kind) (attackers : BitBoard) (promo_gold : BitBoard) : List HintedMovement :=
  if (attackers).isEmpty then
    []
  else
    let white_king_pos := (pos).white_king_pos
    let no_promotion_dest_cands := reachable (pos) (Color.white) (white_king_pos) (source_kind) (true)
    let promo_gold_restricted := (promo_gold &&& BitBoard.BLACK_PROMOTABLE)
    (IntoList.toIterList (attackers)).flatMap (fun attacker_pos =>
      let raw_reach := reachable_sub (pos) (Color.black) (attacker_pos) (source_kind)
      let attacker_reachable := restrict_by_pin (black_king_pos) (black_pinned_bb) (attacker_pos) (raw_reach)
      (
      (IntoList.toIterList ((attacker_reachable &&& no_promotion_dest_cands))).flatMap (fun dest =>
        emit_move pos (attacker_pos) (source_kind) (dest) (false))
      ) ++
(
      let dest_cands := if (BitBoard.BLACK_PROMOTABLE).contains (attacker_pos) then
        promo_gold
      else
        promo_gold_restricted
      (IntoList.toIterList ((attacker_reachable &&& dest_cands))).flatMap (fun dest =>
        emit_move pos (attacker_pos) (source_kind) (dest) (true))
      ))

def gen_leap_direct (pos : PositionAux) (black_king_pos : Option Square) (black_pinned_bb : BitBoard) : List HintedMovement :=
  let white_king_pos := (pos).white_king_pos
  let lance_bb := (pos).bitboard (Color.black) (Kind.lance)
  let knight_bb := (pos).bitboard (Color.black) (Kind.knight)
  (
  if ((!((lance_bb).isEmpty)) || (!((knight_bb).isEmpty))) then
    let promo_gold := reachable (pos) (Color.white) (white_king_pos) (Kind.gold) (true)
    (
    gen_lance_or_knight_direct (pos) (black_king_pos) (black_pinned_bb) (Kind.lance) (lance_bb) (promo_gold)
    ) ++
(
    gen_lance_or_knight_direct (pos) (black_king_pos) (black_pinned_bb) (Kind.knight) (knight_bb) (promo_gold)
    )
  else
    []
  ) ++
(
  let promote_layer := (pos).kind_bb_promote_layer
  let bishopish_black := ((pos).bishopish &&& (pos).black_bb)
  (
  if (!((bishopish_black).isEmpty)) then
    let bishop_bb := (bishopish_black).andNot (promote_layer)
    let pro_bishop_bb := (bishopish_black &&& promote_layer)
    let occ := (pos).occupied_bb
    let excl := (pos).color_bb_and_stone (Color.black)
    let king_reach_bishop := if (!((bishop_bb).isEmpty)) then
      (bishop_reachable (occ) (white_king_pos)).andNot (excl)
    else
      BitBoard.EMPTY
    let king_reach_pro_bishop := if (!((bishop_bb).isEmpty)) then
      (king_reach_bishop ||| (king_power (white_king_pos)).andNot (excl))
    else
      reachable (pos) (Color.white) (white_king_pos) (Kind.proBishop) (true)
    let king_reach_pro_bishop_restricted := (king_reach_pro_bishop &&& BitBoard.BLACK_PROMOTABLE)
    (
    (IntoList.toIterList (bishop_bb)).flatMap (fun attacker_pos =>
      let raw_reach := reachable_sub (pos) (Color.black) (attacker_pos) (Kind.bishop)
      let attacker_reachable := restrict_by_pin (black_king_pos) (black_pinned_bb) (attacker_pos) (raw_reach)
      (
      (IntoList.toIterList ((attacker_reachable &&& king_reach_bishop))).flatMap (fun dest =>
        emit_move pos (attacker_pos) (Kind.bishop) (dest) (false))
      ) ++
(
      let promo_cands := if (BitBoard.BLACK_PROMOTABLE).contains (attacker_pos) then
        king_reach_pro_bishop
      else
        king_reach_pro_bishop_restricted
      (IntoList.toIterList ((attacker_reachable &&& promo_cands))).flatMap (fun dest =>
        emit_move pos (attacker_pos) (Kind.bishop) (dest) (true))
      ))
    ) ++
(
    (IntoList.toIterList (pro_bishop_bb)).flatMap (fun attacker_pos =>
      let raw_reach := reachable_sub (pos) (Color.black) (attacker_pos) (Kind.proBishop)
      let attacker_reachable := restrict_by_pin (black_king_pos) (black_pinned_bb) (attacker_pos) (raw_reach)
      (IntoList.toIterList ((attacker_reachable &&& king_reach_pro_bishop))).flatMap (fun dest =>
        emit_move pos (attacker_pos) (Kind.proBishop) (dest) (false)))
    )
  else
    []
  ) ++
(
  let rookish_black := ((pos).rookish &&& (pos).black_bb)
  if (!((rookish_black).isEmpty)) then
    let rook_bb := (rookish_black).andNot (promote_layer)
    let pro_rook_bb := (rookish_black &&& promote_layer)
    let occ := (pos).occupied_bb
    let excl := (pos).color_bb_and_stone (Color.black)
    let king_reach_rook := if (!((rook_bb).isEmpty)) then
      (rook_reachable (occ) (white_king_pos)).andNot (excl)
    else
      BitBoard.EMPTY
    let king_reach_pro_rook := if (!((rook_bb).isEmpty)) then
      (king_reach_rook ||| (king_power (white_king_pos)).andNot (excl))
    else
      reachable (pos) (Color.white) (white_king_pos) (Kind.proRook) (true)
    let king_reach_pro_rook_restricted := (king_reach_pro_rook &&& BitBoard.BLACK_PROMOTABLE)
    (
    (IntoList.toIterList (rook_bb)).flatMap (fun attacker_pos =>
      let raw_reach := reachable_sub (pos) (Color.black) (attacker_pos) (Kind.rook)
      let attacker_reachable := restrict_by_pin (black_king_pos) (black_pinned_bb) (attacker_pos) (raw_reach)
      (
      (IntoList.toIterList ((attacker_reachable &&& king_reach_rook))).flatMap (fun dest =>
        emit_move pos (attacker_pos) (Kind.rook) (dest) (false))
      ) ++
(
      let promo_cands := if (BitBoard.BLACK_PROMOTABLE).contains (attacker_pos) then
        king_reach_pro_rook
      else
        king_reach_pro_rook_restricted
      (IntoList.toIterList ((attacker_reachable &&& promo_cands))).flatMap (fun dest =>
        emit_move pos (attacker_pos) (Kind.rook) (dest) (true))
      ))
    ) ++
(
    (IntoList.toIterList (pro_rook_bb)).flatMap (fun attacker_pos =>
      let raw_reach := reachable_sub (pos) (Color.black) (attacker_pos) (Kind.proRook)
      let attacker_reachable := restrict_by_pin (black_king_pos) (black_pinned_bb) (attacker_pos) (raw_reach)
      (IntoList.toIterList ((attacker_reachable &&& king_reach_pro_rook))).flatMap (fun dest =>
        emit_move pos (attacker_pos) (Kind.proRook) (dest) (false)))
    )
  else
    []
  )
  )

def gen_discovered (pos : PositionAux) (black_king_pos : Option Square) (black_pinned_bb : BitBoard) : List HintedMovement :=
  let white_king_pos := (pos).white_king_pos
  let black_bb := (pos).black_bb
  let line_attackers_on_lines := (((((((pos).bishopish &&& bishop_power (white_king_pos))) ||| (((pos).rookish &&& rook_power (white_king_pos)))) ||| (((pos).bitboard (Color.black) (Kind.lance) &&& lance_power (Color.white) (white_king_pos))))) &&& black_bb)
  if (line_attackers_on_lines).isEmpty then
    []
  else
    let blockers_bb := compute_pinned_bb (pos) (Color.white) (Color.black)
    if (blockers_bb).isEmpty then
      []
    else
      (IntoList.toIterList (blockers_bb)).flatMap (fun blocker_pos =>
        let blocker_kind := (pos).must_get_kind (blocker_pos)
        let raw_cands := (reachable (pos) (Color.black) (blocker_pos) (blocker_kind) (false)).andNot (BitBoard.rayFrom (white_king_pos) (blocker_pos))
        let blocker_dest_cands := restrict_by_pin (black_king_pos) (black_pinned_bb) (blocker_pos) (raw_cands)
        let direct_unpromoted := reachable_sub (pos) (Color.white) (white_king_pos) (blocker_kind)
        let unpromoted_legal := match blocker_kind with
          | Kind.pawn | Kind.lance =>
            (BitBoard.FULL).andNot (BitBoard.ROW1)
          | Kind.knight =>
            (BitBoard.FULL).andNot ((BitBoard.ROW1 ||| BitBoard.ROW2))
          | _ =>
            BitBoard.FULL
        let pure_unpromoted := ((blocker_dest_cands).andNot (direct_unpromoted) &&& unpromoted_legal)
        (
        (IntoList.toIterList (pure_unpromoted)).flatMap (fun blocker_dest =>
          if (!((((blocker_kind == Kind.king) && is_black_king_attacked_after_move (pos) (blocker_pos) (blocker_dest))))) then
            emit_move pos (blocker_pos) (blocker_kind) (blocker_dest) (false)
          else
            [])
        ) ++
(
        match (blocker_kind).promote with
          | some promoted_kind =>
            let direct_promoted := reachable_sub (pos) (Color.white) (white_king_pos) (promoted_kind)
            let promoted_legal := if (BitBoard.BLACK_PROMOTABLE).contains (blocker_pos) then
              BitBoard.FULL
            else
              BitBoard.BLACK_PROMOTABLE
            let pure_promoted := ((blocker_dest_cands).andNot (direct_promoted) &&& promoted_legal)
            (IntoList.toIterList (pure_promoted)).flatMap (fun blocker_dest =>
              emit_move pos (blocker_pos) (blocker_kind) (blocker_dest) (true))
          | none =>
            []
        ))

def gen_black_checks (pos : PositionAux) : List HintedMovement :=
  (
  gen_drops (pos)
  ) ++
(
  let black_king_pos := (pos).black_king_pos
  let black_pinned_bb := compute_pinned_bb (pos) (Color.black) (Color.black)
  (
  gen_non_leap_direct (pos) (black_king_pos) (black_pinned_bb)
  ) ++
(
  (
  gen_leap_direct (pos) (black_king_pos) (black_pinned_bb)
  ) ++
(
  gen_discovered (pos) (black_king_pos) (black_pinned_bb)
  )
  )
  )

end Fmrs.Generated
