-- AUTO-GENERATED FROM `rust/fmrs_core/src/position/advance/evasion_kernel.rs`.
-- DO NOT EDIT MANUALLY. Regenerate via:
--   UPDATE_LEAN_KERNEL=1 cargo test -p fmrs_core --test transpile_black_kernel

import Fmrs.Primitives
import Fmrs.Generated.BlackKernel

namespace Fmrs.Generated

def is_double_check_opt (acc : Option Attacker) : Bool :=
  match acc with
    | some a =>
      (a).has_double_check
    | none =>
      false

def record_attacker (acc : Option Attacker) (pos : Square) (kind : Kind) : Option Attacker :=
  match acc with
    | none =>
      some (Attacker.single (pos) (kind))
    | some first =>
      if (first).has_double_check then
        some (first)
      else
        some ((first).with_second (pos) (kind))

def find_attacker (pos : PositionAux) (king_color : Color) (early_return : Bool) : Option Attacker :=
  match (pos).king_pos (king_color) with
    | none =>
      none
    | some king_pos =>
      let opponent_bb := (pos).capturable_by (king_color)
      let king_power_area := (((king_power (king_pos) ||| knight_power (king_color) (king_pos))) &&& opponent_bb)
      let acc := (king_power_area).foldSquares (none) (fun acc sq => 
        if (((early_return && (acc).isSome)) || is_double_check_opt (acc)) then
          acc
        else
          let kind := (pos).must_get_kind (sq)
          if (power (king_color) (king_pos) (kind)).contains (sq) then
            record_attacker (acc) (sq) (kind)
          else
            acc)
      let rem_opp := (opponent_bb).andNot (king_power_area)
      if (((rem_opp).isEmpty || ((early_return && (acc).isSome))) || is_double_check_opt (acc)) then
        acc
      else
        let occupied := (pos).occupied_bb
        let lance_cands := (((pos).kind_bb (Kind.lance) &&& rem_opp) &&& lance_power (king_color) (king_pos))
        let acc := if (!((lance_cands).isEmpty)) then
          let attacking_lances := (lance_reachable (occupied) (king_color) (king_pos) &&& lance_cands)
          (attacking_lances).foldSquares (acc) (fun acc sq => record_attacker (acc) (sq) (Kind.lance))
        else
          acc
        if (((early_return && (acc).isSome)) || is_double_check_opt (acc)) then
          acc
        else
          let rook_cands := (((pos).rookish &&& rem_opp) &&& rook_power (king_pos))
          let acc := if (!((rook_cands).isEmpty)) then
            let attacking_rooks := (rook_cands &&& rook_reachable (occupied) (king_pos))
            (attacking_rooks).foldSquares (acc) (fun acc sq => 
              if (((early_return && (acc).isSome)) || is_double_check_opt (acc)) then
                acc
              else
                record_attacker (acc) (sq) ((pos).must_get_kind (sq)))
          else
            acc
          if (((early_return && (acc).isSome)) || is_double_check_opt (acc)) then
            acc
          else
            let bishop_cands := (((pos).bishopish &&& rem_opp) &&& bishop_power (king_pos))
            if (!((bishop_cands).isEmpty)) then
              let attacking_bishops := (bishop_cands &&& bishop_reachable (occupied) (king_pos))
              (attacking_bishops).foldSquares (acc) (fun acc sq => 
                if (((early_return && (acc).isSome)) || is_double_check_opt (acc)) then
                  acc
                else
                  record_attacker (acc) (sq) ((pos).must_get_kind (sq)))
            else
              acc

def is_pin_compatible (king_pos : Square) (pinned_bb : BitBoard) (src : Square) (dst : Square) : Bool :=
  if (pinned_bb).contains (src) then
    (BitBoard.rayFrom (king_pos) (src)).contains (dst)
  else
    true

def drop_check_mask (pos : PositionAux) (turn : Color) (kind : Kind) : BitBoard :=
  let opp := (turn).opposite
  match (pos).king_pos (opp) with
    | none =>
      BitBoard.EMPTY
    | some opp_king =>
      reachable_sub (pos) (opp) (opp_king) (kind)

def does_move_check_opponent (pos : PositionAux) (turn : Color) (src : Square) (final_kind : Kind) (dst : Square) : Bool :=
  let opp := (turn).opposite
  match (pos).king_pos (opp) with
    | none =>
      false
    | some opp_king =>
      let occ_after := (((pos).occupied_bb).without (src)).withSq (dst)
      let direct := (reachable_core (occ_after) (opp) (opp_king) (final_kind)).contains (dst)
      if direct then
        true
      else
        let turn_other := (((pos).color_bb (turn)).without (src)).without (dst)
        (((!(((((lance_reachable (occ_after) (opp) (opp_king) &&& (pos).kind_bb (Kind.lance)) &&& turn_other))).isEmpty)) || (!(((((bishop_reachable (occ_after) (opp_king) &&& (pos).bishopish) &&& turn_other))).isEmpty))) || (!(((((rook_reachable (occ_after) (opp_king) &&& (pos).rookish) &&& turn_other))).isEmpty)))

def emit_unpromotable_move (pos : PositionAux) (turn : Color) (src : Square) (source_kind : Kind) (dst : Square) (should_return_check : Bool) : List HintedMovement :=
  if ((!(should_return_check)) || does_move_check_opponent (pos) (turn) (src) (source_kind) (dst)) then
    emit_move pos (src) (source_kind) (dst) (false)
  else
    []

def emit_move_promotions (pos : PositionAux) (turn : Color) (src : Square) (source_kind : Kind) (dst : Square) (should_return_check : Bool) : List HintedMovement :=
  (
  match (source_kind).promote with
    | some promoted_kind =>
      if (promotable (dst) (turn) || promotable (src) (turn)) then
        if ((!(should_return_check)) || does_move_check_opponent (pos) (turn) (src) (promoted_kind) (dst)) then
          emit_move pos (src) (source_kind) (dst) (true)
        else
          []
      else
        []
    | none =>
      []
  ) ++
(
  if is_movable (turn) (dst) (source_kind) then
    if ((!(should_return_check)) || does_move_check_opponent (pos) (turn) (src) (source_kind) (dst)) then
      emit_move pos (src) (source_kind) (dst) (false)
    else
      []
  else
    []
  )

def gen_king_evasions (pos : PositionAux) (should_return_check : Bool) : List HintedMovement :=
  let king_color := (pos).turn
  let king_pos := (pos).must_turn_king_pos
  let attacker_color := (king_color).opposite
  let attacker_color_bb := (pos).capturable_by (king_color)
  let king_reachable_init := (king_power (king_pos)).andNot ((pos).color_bb_and_stone (king_color))
  if (king_reachable_init).isEmpty then
    []
  else
    let non_line_cands := (king_then_king_or_night_power (king_color) (king_pos) &&& attacker_color_bb)
    let king_reachable := (non_line_cands).foldSquares (king_reachable_init) (fun kr attacker_pos => 
      let attacker_kind := (pos).must_get_kind (attacker_pos)
      match attacker_kind with
        | Kind.lance | Kind.bishop | Kind.rook =>
          kr
        | Kind.proBishop | Kind.proRook =>
          (kr).andNot (king_power (attacker_pos))
        | _ =>
          (kr).andNot (power (attacker_color) (attacker_pos) (attacker_kind)))
    if (king_reachable).isEmpty then
      []
    else
      let occ_no_king := ((pos).occupied_bb).without (king_pos)
      let lances := ((pos).bitboard (attacker_color) (Kind.lance) &&& king_zone_lance_power (king_color) (king_pos))
      let bishopish := (((pos).bishopish &&& attacker_color_bb) &&& king_zone_bishop_power (king_pos))
      let rookish := (((pos).rookish &&& attacker_color_bb) &&& king_zone_rook_power (king_pos))
      let attacked_by_line := (lances).foldSquares (BitBoard.EMPTY) (fun acc lance_pos => 
        (acc ||| lance_reachable (occ_no_king) (attacker_color) (lance_pos)))
      let attacked_by_line := (bishopish).foldSquares (attacked_by_line) (fun acc bishop_pos => 
        (acc ||| bishop_reachable (occ_no_king) (bishop_pos)))
      let attacked_by_line := (rookish).foldSquares (attacked_by_line) (fun acc rook_pos => 
        (acc ||| rook_reachable (occ_no_king) (rook_pos)))
      let safe_dests := (king_reachable).andNot (attacked_by_line)
      (IntoList.toIterList (safe_dests)).flatMap (fun dest =>
        if ((!(should_return_check)) || does_move_check_opponent (pos) (king_color) (king_pos) (Kind.king) (dest)) then
          emit_move pos (king_pos) (Kind.king) (dest) (false)
        else
          [])

def gen_interposition_drops (pos : PositionAux) (turn : Color) (king_pos : Square) (att_pos : Square) (should_return_check : Bool) : List HintedMovement :=
  let hand := (pos).hand_kinds (turn)
  if (!((hand).isEmpty)) then
    let no_pawn_cols := (pos).no_pawn_cols_mask (turn)
    (IntoList.toIterList (ordered_between (king_pos) (att_pos))).flatMap (fun dst =>
      let allow_pawn := (no_pawn_cols).contains (dst)
      (IntoList.toIterList (hand)).flatMap (fun kind =>
        if (((((!(((kind == Kind.pawn)))) || allow_pawn)) && is_movable (turn) (dst) (kind)) && (((!(should_return_check)) || (drop_check_mask (pos) (turn) (kind)).contains (dst)))) then
          emit_drop pos (dst) (kind)
        else
          []))
  else
    []

def gen_move_evasions_to (pos : PositionAux) (king_pos : Square) (pinned_bb : BitBoard) (pawn_bb : BitBoard) (lance_bb : BitBoard) (knight_bb : BitBoard) (silver_bb : BitBoard) (goldish_bb : BitBoard) (bishop_bb : BitBoard) (pro_bishop_bb : BitBoard) (rook_bb : BitBoard) (pro_rook_bb : BitBoard) (dest : Square) (should_return_check : Bool) : List HintedMovement :=
  let turn := (pos).turn
  let opposite := (turn).opposite
  (
  if (!((pawn_bb).isEmpty)) then
    let sources := (pawn_power (opposite) (dest) &&& pawn_bb)
    (IntoList.toIterList (sources)).flatMap (fun source_pos =>
      if is_pin_compatible (king_pos) (pinned_bb) (source_pos) (dest) then
        emit_move_promotions (pos) (turn) (source_pos) (Kind.pawn) (dest) (should_return_check)
      else
        [])
  else
    []
  ) ++
(
  (
  if (!((silver_bb).isEmpty)) then
    let sources := (silver_power (opposite) (dest) &&& silver_bb)
    (IntoList.toIterList (sources)).flatMap (fun source_pos =>
      if is_pin_compatible (king_pos) (pinned_bb) (source_pos) (dest) then
        emit_move_promotions (pos) (turn) (source_pos) (Kind.silver) (dest) (should_return_check)
      else
        [])
  else
    []
  ) ++
(
  (
  if (!((goldish_bb).isEmpty)) then
    let sources := (gold_power (opposite) (dest) &&& goldish_bb)
    (IntoList.toIterList (sources)).flatMap (fun source_pos =>
      if is_pin_compatible (king_pos) (pinned_bb) (source_pos) (dest) then
        let source_kind := (pos).must_get_kind (source_pos)
        emit_unpromotable_move (pos) (turn) (source_pos) (source_kind) (dest) (should_return_check)
      else
        [])
  else
    []
  ) ++
(
  (
  if (!((pro_bishop_bb).isEmpty)) then
    let sources := (ortho_step_power (dest) &&& pro_bishop_bb)
    (IntoList.toIterList (sources)).flatMap (fun source_pos =>
      if is_pin_compatible (king_pos) (pinned_bb) (source_pos) (dest) then
        emit_unpromotable_move (pos) (turn) (source_pos) (Kind.proBishop) (dest) (should_return_check)
      else
        [])
  else
    []
  ) ++
(
  (
  if (!((pro_rook_bb).isEmpty)) then
    let sources := (diag_step_power (dest) &&& pro_rook_bb)
    (IntoList.toIterList (sources)).flatMap (fun source_pos =>
      if is_pin_compatible (king_pos) (pinned_bb) (source_pos) (dest) then
        emit_unpromotable_move (pos) (turn) (source_pos) (Kind.proRook) (dest) (should_return_check)
      else
        [])
  else
    []
  ) ++
(
  let occ := (pos).occupied_bb
  (
  if (!((lance_bb).isEmpty)) then
    let sources := (lance_reachable (occ) (opposite) (dest) &&& lance_bb)
    (IntoList.toIterList (sources)).flatMap (fun source_pos =>
      if is_pin_compatible (king_pos) (pinned_bb) (source_pos) (dest) then
        emit_move_promotions (pos) (turn) (source_pos) (Kind.lance) (dest) (should_return_check)
      else
        [])
  else
    []
  ) ++
(
  (
  if (!((knight_bb).isEmpty)) then
    let sources := (knight_power (opposite) (dest) &&& knight_bb)
    (IntoList.toIterList (sources)).flatMap (fun source_pos =>
      if is_pin_compatible (king_pos) (pinned_bb) (source_pos) (dest) then
        emit_move_promotions (pos) (turn) (source_pos) (Kind.knight) (dest) (should_return_check)
      else
        [])
  else
    []
  ) ++
(
  (
  if (!((bishop_bb).isEmpty)) then
    let sources := (bishop_reachable (occ) (dest) &&& bishop_bb)
    (IntoList.toIterList (sources)).flatMap (fun source_pos =>
      if is_pin_compatible (king_pos) (pinned_bb) (source_pos) (dest) then
        emit_move_promotions (pos) (turn) (source_pos) (Kind.bishop) (dest) (should_return_check)
      else
        [])
  else
    []
  ) ++
(
  (
  if (!((pro_bishop_bb).isEmpty)) then
    let sources := (bishop_reachable (occ) (dest) &&& pro_bishop_bb)
    (IntoList.toIterList (sources)).flatMap (fun source_pos =>
      if is_pin_compatible (king_pos) (pinned_bb) (source_pos) (dest) then
        emit_unpromotable_move (pos) (turn) (source_pos) (Kind.proBishop) (dest) (should_return_check)
      else
        [])
  else
    []
  ) ++
(
  (
  if (!((rook_bb).isEmpty)) then
    let sources := (rook_reachable (occ) (dest) &&& rook_bb)
    (IntoList.toIterList (sources)).flatMap (fun source_pos =>
      if is_pin_compatible (king_pos) (pinned_bb) (source_pos) (dest) then
        emit_move_promotions (pos) (turn) (source_pos) (Kind.rook) (dest) (should_return_check)
      else
        [])
  else
    []
  ) ++
(
  if (!((pro_rook_bb).isEmpty)) then
    let sources := (rook_reachable (occ) (dest) &&& pro_rook_bb)
    (IntoList.toIterList (sources)).flatMap (fun source_pos =>
      if is_pin_compatible (king_pos) (pinned_bb) (source_pos) (dest) then
        emit_unpromotable_move (pos) (turn) (source_pos) (Kind.proRook) (dest) (should_return_check)
      else
        [])
  else
    []
  )
  )
  )
  )
  )
  )
  )
  )
  )
  )

def checker_between (king_pos : Square) (att_pos : Square) (att_kind : Kind) : BitBoard :=
  match att_kind with
    | Kind.bishop | Kind.proBishop =>
      bishop_between (king_pos) (att_pos)
    | _ =>
      rook_between (king_pos) (att_pos)

def gen_evasions (pos : PositionAux) (att : Attacker) (should_return_check : Bool) : List HintedMovement :=
  (
  gen_king_evasions (pos) (should_return_check)
  ) ++
(
  if (!((att).has_double_check)) then
    let turn := (pos).turn
    let king_pos := (pos).must_turn_king_pos
    let turn_bb := (pos).color_bb (turn)
    let non_king_turn := (turn_bb).without (king_pos)
    if ((att).first_kind).isLinePiece then
      (
      gen_interposition_drops (pos) (turn) (king_pos) ((att).first_pos) (should_return_check)
      ) ++
(
      if (!((non_king_turn).isEmpty)) then
        let between_bb := checker_between (king_pos) ((att).first_pos) ((att).first_kind)
        let pinned_bb := compute_pinned_bb (pos) (turn) (turn)
        let promote_layer := (pos).kind_bb_promote_layer
        let pawn_bb := ((pos).kind_bb (Kind.pawn) &&& turn_bb)
        let lance_bb := ((pos).kind_bb (Kind.lance) &&& turn_bb)
        let knight_bb := ((pos).kind_bb (Kind.knight) &&& turn_bb)
        let silver_bb := ((pos).kind_bb (Kind.silver) &&& turn_bb)
        let goldish_bb := ((pos).goldish &&& turn_bb)
        let bishopish_turn := ((pos).bishopish &&& turn_bb)
        let bishop_bb := (bishopish_turn).andNot (promote_layer)
        let pro_bishop_bb := (bishopish_turn &&& promote_layer)
        let rookish_turn := ((pos).rookish &&& turn_bb)
        let rook_bb := (rookish_turn).andNot (promote_layer)
        let pro_rook_bb := (rookish_turn &&& promote_layer)
        (
        gen_move_evasions_to (pos) (king_pos) (pinned_bb) (pawn_bb) (lance_bb) (knight_bb) (silver_bb) (goldish_bb) (bishop_bb) (pro_bishop_bb) (rook_bb) (pro_rook_bb) ((att).first_pos) (should_return_check)
        ) ++
(
        (IntoList.toIterList (between_bb)).flatMap (fun block_sq =>
          gen_move_evasions_to (pos) (king_pos) (pinned_bb) (pawn_bb) (lance_bb) (knight_bb) (silver_bb) (goldish_bb) (bishop_bb) (pro_bishop_bb) (rook_bb) (pro_rook_bb) (block_sq) (should_return_check))
        )
      else
        []
      )
    else
      if (!((non_king_turn).isEmpty)) then
        let pinned_bb := compute_pinned_bb (pos) (turn) (turn)
        let promote_layer := (pos).kind_bb_promote_layer
        let pawn_bb := ((pos).kind_bb (Kind.pawn) &&& turn_bb)
        let lance_bb := ((pos).kind_bb (Kind.lance) &&& turn_bb)
        let knight_bb := ((pos).kind_bb (Kind.knight) &&& turn_bb)
        let silver_bb := ((pos).kind_bb (Kind.silver) &&& turn_bb)
        let goldish_bb := ((pos).goldish &&& turn_bb)
        let bishopish_turn := ((pos).bishopish &&& turn_bb)
        let bishop_bb := (bishopish_turn).andNot (promote_layer)
        let pro_bishop_bb := (bishopish_turn &&& promote_layer)
        let rookish_turn := ((pos).rookish &&& turn_bb)
        let rook_bb := (rookish_turn).andNot (promote_layer)
        let pro_rook_bb := (rookish_turn &&& promote_layer)
        gen_move_evasions_to (pos) (king_pos) (pinned_bb) (pawn_bb) (lance_bb) (knight_bb) (silver_bb) (goldish_bb) (bishop_bb) (pro_bishop_bb) (rook_bb) (pro_rook_bb) ((att).first_pos) (should_return_check)
      else
        []
  else
    []
  )

end Fmrs.Generated
