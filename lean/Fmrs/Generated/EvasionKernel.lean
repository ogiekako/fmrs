-- AUTO-GENERATED FROM `rust/fmrs_core/src/position/advance/evasion_kernel.rs`.
-- DO NOT EDIT MANUALLY. Regenerate via:
--   UPDATE_LEAN_KERNEL=1 cargo test -p fmrs_core --test transpile_black_kernel

import Fmrs.Primitives
import Fmrs.Generated.BlackKernel

namespace Fmrs.Generated

def step_attackers_on (pos : PositionAux) (king_color : Color) (king_pos : Square) (opponent_bb : BitBoard) : BitBoard :=
  let pro_layer := (pos).kind_bb_promote_layer
  let step_union := ((((((((pawn_power (king_color) (king_pos) &&& (pos).kind_bb (Kind.pawn))) ||| ((knight_power (king_color) (king_pos) &&& (pos).kind_bb (Kind.knight)))) ||| ((silver_power (king_color) (king_pos) &&& (pos).kind_bb (Kind.silver)))) ||| ((gold_power (king_color) (king_pos) &&& (pos).goldish))) ||| ((king_power (king_pos) &&& (pos).kind_bb (Kind.king)))) ||| (((ortho_step_power (king_pos) &&& (pos).bishopish) &&& pro_layer))) ||| (((diag_step_power (king_pos) &&& (pos).rookish) &&& pro_layer)))
  (step_union &&& opponent_bb)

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

def merge_attackers_bb (pos : PositionAux) (acc : Option Attacker) (att_bb : BitBoard) (early_return : Bool) : Option Attacker :=
  if (((att_bb).isEmpty || ((early_return && (acc).isSome))) || is_double_check_opt (acc)) then
    acc
  else
    match (att_bb).firstSq with
      | none =>
        acc
      | some sq1 =>
        let acc1 := record_attacker (acc) (sq1) ((pos).must_get_kind (sq1))
        if (early_return || is_double_check_opt (acc1)) then
          acc1
        else
          match ((att_bb).without (sq1)).firstSq with
            | none =>
              acc1
            | some sq2 =>
              record_attacker (acc1) (sq2) ((pos).must_get_kind (sq2))

def find_attacker (pos : PositionAux) (king_color : Color) (early_return : Bool) : Option Attacker :=
  match (pos).king_pos (king_color) with
    | none =>
      none
    | some king_pos =>
      let opponent_bb := (pos).capturable_by (king_color)
      if (opponent_bb).isEmpty then
        none
      else
        let near_opp := (((king_power (king_pos) ||| knight_power (king_color) (king_pos))) &&& opponent_bb)
        let step_att := if (!((near_opp).isEmpty)) then
          step_attackers_on (pos) (king_color) (king_pos) (near_opp)
        else
          BitBoard.EMPTY
        let acc := merge_attackers_bb (pos) (none) (step_att) (early_return)
        if (((early_return && (acc).isSome)) || is_double_check_opt (acc)) then
          acc
        else
          let occupied := (pos).occupied_bb
          let ortho_opp := (opponent_bb &&& rook_power (king_pos))
          let acc := if (!((ortho_opp).isEmpty)) then
            let lance_ray_opp := (ortho_opp &&& lance_power (king_color) (king_pos))
            let acc_l := if (!((lance_ray_opp).isEmpty)) then
              let lance_cands := ((pos).kind_bb (Kind.lance) &&& lance_ray_opp)
              if (!((lance_cands).isEmpty)) then
                merge_attackers_bb (pos) (acc) ((lance_reachable (occupied) (king_color) (king_pos) &&& lance_cands)) (early_return)
              else
                acc
            else
              acc
            if (((early_return && (acc_l).isSome)) || is_double_check_opt (acc_l)) then
              acc_l
            else
              let rook_cands := ((pos).rookish &&& ortho_opp)
              if (!((rook_cands).isEmpty)) then
                merge_attackers_bb (pos) (acc_l) ((rook_reachable (occupied) (king_pos) &&& rook_cands)) (early_return)
              else
                acc_l
          else
            acc
          if (((early_return && (acc).isSome)) || is_double_check_opt (acc)) then
            acc
          else
            let diag_opp := (opponent_bb &&& bishop_power (king_pos))
            if (!((diag_opp).isEmpty)) then
              let bishop_cands := ((pos).bishopish &&& diag_opp)
              if (!((bishop_cands).isEmpty)) then
                merge_attackers_bb (pos) (acc) ((bishop_reachable (occupied) (king_pos) &&& bishop_cands)) (early_return)
              else
                acc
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

def emit_unpromotable_dests (pos : PositionAux) (turn : Color) (src : Square) (source_kind : Kind) (dests : BitBoard) (should_return_check : Bool) : List HintedMovement :=
  if (!(should_return_check)) then
    emit_moves_from pos (src) (source_kind) (dests) (false)
  else
    (IntoList.toIterList (dests)).flatMap (fun dst =>
      if does_move_check_opponent (pos) (turn) (src) (source_kind) (dst) then
        emit_move pos (src) (source_kind) (dst) (false)
      else
        [])

def emit_promotable_dests (pos : PositionAux) (turn : Color) (src : Square) (source_kind : Kind) (promoted_kind : Kind) (dests : BitBoard) (should_return_check : Bool) : List HintedMovement :=
  if (dests).isEmpty then
    []
  else
    let promo_dests := if promotable (src) (turn) then
      dests
    else
      (dests &&& promotable_mask (turn))
    let unpromo_dests := (dests &&& movable_dest_mask (turn) (source_kind))
    if (!(should_return_check)) then
      (
      emit_moves_from pos (src) (source_kind) (promo_dests) (true)
      ) ++
(
      emit_moves_from pos (src) (source_kind) (unpromo_dests) (false)
      )
    else
      (
      (IntoList.toIterList (promo_dests)).flatMap (fun dst =>
        if does_move_check_opponent (pos) (turn) (src) (promoted_kind) (dst) then
          emit_move pos (src) (source_kind) (dst) (true)
        else
          [])
      ) ++
(
      (IntoList.toIterList (unpromo_dests)).flatMap (fun dst =>
        if does_move_check_opponent (pos) (turn) (src) (source_kind) (dst) then
          emit_move pos (src) (source_kind) (dst) (false)
        else
          [])
      )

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
    let near_att := (king_then_king_or_night_power (king_color) (king_pos) &&& attacker_color_bb)
    let king_reachable := if (near_att).isEmpty then
      king_reachable_init
    else
      let pro_layer := (pos).kind_bb_promote_layer
      let enemy_pawns := ((pos).kind_bb (Kind.pawn) &&& near_att)
      let enemy_knights := ((pos).kind_bb (Kind.knight) &&& near_att)
      let enemy_silvers := ((pos).kind_bb (Kind.silver) &&& near_att)
      let enemy_goldish := ((pos).goldish &&& near_att)
      let enemy_king_steps := ((((pos).kind_bb (Kind.king) ||| (((((pos).bishopish ||| (pos).rookish)) &&& pro_layer)))) &&& near_att)
      let step_attacked := ((((pawn_step_bb (attacker_color) (enemy_pawns) ||| knight_step_bb (attacker_color) (enemy_knights)) ||| silver_step_bb (attacker_color) (enemy_silvers)) ||| gold_step_bb (attacker_color) (enemy_goldish)) ||| king_step_bb (enemy_king_steps))
      (king_reachable_init).andNot (step_attacked)
    if (king_reachable).isEmpty then
      []
    else
      let occ_no_king := ((pos).occupied_bb).without (king_pos)
      let lance_zone_att := (attacker_color_bb &&& king_zone_lance_power (king_color) (king_pos))
      let lances := if (!((lance_zone_att).isEmpty)) then
        ((pos).kind_bb (Kind.lance) &&& lance_zone_att)
      else
        BitBoard.EMPTY
      let bishop_zone_att := (attacker_color_bb &&& king_zone_bishop_power (king_pos))
      let bishopish := if (!((bishop_zone_att).isEmpty)) then
        ((pos).bishopish &&& bishop_zone_att)
      else
        BitBoard.EMPTY
      let rook_zone_att := (attacker_color_bb &&& king_zone_rook_power (king_pos))
      let rookish := if (!((rook_zone_att).isEmpty)) then
        ((pos).rookish &&& rook_zone_att)
      else
        BitBoard.EMPTY
      let attacked_by_line := (lances).foldSquares (BitBoard.EMPTY) (fun acc lance_pos => 
        (acc ||| lance_reachable (occ_no_king) (attacker_color) (lance_pos)))
      let attacked_by_line := (bishopish).foldSquares (attacked_by_line) (fun acc bishop_pos => 
        (acc ||| bishop_reachable (occ_no_king) (bishop_pos)))
      let attacked_by_line := (rookish).foldSquares (attacked_by_line) (fun acc rook_pos => 
        (acc ||| rook_reachable (occ_no_king) (rook_pos)))
      let safe_dests := (king_reachable).andNot (attacked_by_line)
      if (!(should_return_check)) then
        emit_moves_from pos (king_pos) (Kind.king) (safe_dests) (false)
      else
        (IntoList.toIterList (safe_dests)).flatMap (fun dest =>
          if does_move_check_opponent (pos) (king_color) (king_pos) (Kind.king) (dest) then
            emit_move pos (king_pos) (Kind.king) (dest) (false)
          else
            [])

def gen_interposition_drops (pos : PositionAux) (turn : Color) (king_pos : Square) (att_pos : Square) (should_return_check : Bool) : List HintedMovement :=
  let hand := (pos).hand_kinds (turn)
  if (!((hand).isEmpty)) then
    let no_pawn_cols := (pos).no_pawn_cols_mask (turn)
    if (!(should_return_check)) then
      (IntoList.toIterList (ordered_between (king_pos) (att_pos))).flatMap (fun dst =>
        let allow_pawn := (no_pawn_cols).contains (dst)
        emit_drops_at pos (dst) (filter_drop_kinds (hand) (turn) (dst) (allow_pawn)))
    else
      (IntoList.toIterList (ordered_between (king_pos) (att_pos))).flatMap (fun dst =>
        let allow_pawn := (no_pawn_cols).contains (dst)
        (IntoList.toIterList (filter_drop_kinds (hand) (turn) (dst) (allow_pawn))).flatMap (fun kind =>
          if (drop_check_mask (pos) (turn) (kind)).contains (dst) then
            emit_drop pos (dst) (kind)
          else
            []))
  else
    []

def gen_move_evasions_bulk (pos : PositionAux) (turn : Color) (king_pos : Square) (turn_bb : BitBoard) (non_king_turn : BitBoard) (target_mask : BitBoard) (should_return_check : Bool) : List HintedMovement :=
  let opposite := (turn).opposite
  let king_opt := some (king_pos)
  let pinned_bb := compute_pinned_bb (pos) (turn) (turn)
  let step1_cands := (king_step_bb (target_mask) &&& non_king_turn)
  (
  if (!((step1_cands).isEmpty)) then
    let pawn_zone := (pawn_step_bb (opposite) (target_mask) &&& step1_cands)
    (
    if (!((pawn_zone).isEmpty)) then
      let pawn_cands := (pawn_zone &&& (pos).kind_bb (Kind.pawn))
      (IntoList.toIterList (pawn_cands)).flatMap (fun src =>
        let dst := pawn_advance_sq (turn) (src)
        if is_pin_compatible (king_pos) (pinned_bb) (src) (dst) then
          emit_move_promotions (pos) (turn) (src) (Kind.pawn) (dst) (should_return_check)
        else
          [])
    else
      []
    ) ++
(
    let silver_zone := (silver_step_bb (opposite) (target_mask) &&& step1_cands)
    (
    if (!((silver_zone).isEmpty)) then
      let silver_cands := (silver_zone &&& (pos).kind_bb (Kind.silver))
      (IntoList.toIterList (silver_cands)).flatMap (fun src =>
        let dests := restrict_by_pin (king_opt) (pinned_bb) (src) ((silver_power (turn) (src) &&& target_mask))
        emit_promotable_dests (pos) (turn) (src) (Kind.silver) (Kind.proSilver) (dests) (should_return_check))
    else
      []
    ) ++
(
    let gold_zone := (gold_step_bb (opposite) (target_mask) &&& step1_cands)
    if (!((gold_zone).isEmpty)) then
      let gold_cands := (gold_zone &&& (pos).goldish)
      (IntoList.toIterList (gold_cands)).flatMap (fun src =>
        let dests := restrict_by_pin (king_opt) (pinned_bb) (src) ((gold_power (turn) (src) &&& target_mask))
        if (!((dests).isEmpty)) then
          let source_kind := (pos).must_get_kind (src)
          emit_unpromotable_dests (pos) (turn) (src) (source_kind) (dests) (should_return_check)
        else
          [])
    else
      []
    )
    )
  else
    []
  ) ++
(
  let knight_zone := (knight_step_bb (opposite) (target_mask) &&& non_king_turn)
  (
  if (!((knight_zone).isEmpty)) then
    let knight_cands := (knight_zone &&& (pos).kind_bb (Kind.knight))
    (IntoList.toIterList (knight_cands)).flatMap (fun src =>
      let dests := restrict_by_pin (king_opt) (pinned_bb) (src) ((knight_power (turn) (src) &&& target_mask))
      emit_promotable_dests (pos) (turn) (src) (Kind.knight) (Kind.proKnight) (dests) (should_return_check))
  else
    []
  ) ++
(
  let occ := (pos).occupied_bb
  let lance_turn := ((pos).kind_bb (Kind.lance) &&& non_king_turn)
  (
  if (!((lance_turn).isEmpty)) then
    let lance_cands := (lance_turn &&& (target_mask).colMaskBb)
    (IntoList.toIterList (lance_cands)).flatMap (fun src =>
      let dests := restrict_by_pin (king_opt) (pinned_bb) (src) ((lance_reachable (occ) (turn) (src) &&& target_mask))
      emit_promotable_dests (pos) (turn) (src) (Kind.lance) (Kind.proLance) (dests) (should_return_check))
  else
    []
  ) ++
(
  let promote_layer := (pos).kind_bb_promote_layer
  let bishopish_turn := ((pos).bishopish &&& turn_bb)
  (
  if (!((bishopish_turn).isEmpty)) then
    let bishop_bb := (bishopish_turn).andNot (promote_layer)
    let pro_bishop_bb := (bishopish_turn &&& promote_layer)
    (
    (IntoList.toIterList (bishop_bb)).flatMap (fun src =>
      let dests := restrict_by_pin (king_opt) (pinned_bb) (src) ((bishop_reachable (occ) (src) &&& target_mask))
      emit_promotable_dests (pos) (turn) (src) (Kind.bishop) (Kind.proBishop) (dests) (should_return_check))
    ) ++
(
    (IntoList.toIterList (pro_bishop_bb)).flatMap (fun src =>
      let dests := restrict_by_pin (king_opt) (pinned_bb) (src) ((((bishop_reachable (occ) (src) ||| ortho_step_power (src))) &&& target_mask))
      emit_unpromotable_dests (pos) (turn) (src) (Kind.proBishop) (dests) (should_return_check))
    )
  else
    []
  ) ++
(
  let rookish_turn := ((pos).rookish &&& turn_bb)
  if (!((rookish_turn).isEmpty)) then
    let rook_bb := (rookish_turn).andNot (promote_layer)
    let pro_rook_bb := (rookish_turn &&& promote_layer)
    (
    (IntoList.toIterList (rook_bb)).flatMap (fun src =>
      let dests := restrict_by_pin (king_opt) (pinned_bb) (src) ((rook_reachable (occ) (src) &&& target_mask))
      emit_promotable_dests (pos) (turn) (src) (Kind.rook) (Kind.proRook) (dests) (should_return_check))
    ) ++
(
    (IntoList.toIterList (pro_rook_bb)).flatMap (fun src =>
      let dests := restrict_by_pin (king_opt) (pinned_bb) (src) ((((rook_reachable (occ) (src) ||| diag_step_power (src))) &&& target_mask))
      emit_unpromotable_dests (pos) (turn) (src) (Kind.proRook) (dests) (should_return_check))
    )
  else
    []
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
        let target_mask := (checker_between (king_pos) ((att).first_pos) ((att).first_kind)).withSq ((att).first_pos)
        gen_move_evasions_bulk (pos) (turn) (king_pos) (turn_bb) (non_king_turn) (target_mask) (should_return_check)
      else
        []
      )
    else
      if (!((non_king_turn).isEmpty)) then
        let target_mask := (BitBoard.EMPTY).withSq ((att).first_pos)
        gen_move_evasions_bulk (pos) (turn) (king_pos) (turn_bb) (non_king_turn) (target_mask) (should_return_check)
      else
        []
  else
    []
  )

end Fmrs.Generated
