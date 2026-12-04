-- AUTO-GENERATED FROM `rust/fmrs_core/src/position/advance/black_kernel.rs`.
-- DO NOT EDIT MANUALLY. Regenerate via:
--   UPDATE_LEAN_KERNEL=1 cargo test -p fmrs_core --test transpile_black_kernel

import Fmrs.Primitives

namespace Fmrs.Generated

def check_pin_between (acc : BitBoard) (blocker_bb : BitBoard) (occupied : BitBoard) (between : BitBoard) : BitBoard :=
  let blockers := (between &&& occupied)
  if (blockers).isSingleton then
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
      let blocker_bb := (pos).color_bb (blocker_color)
      if (blocker_bb).isEmpty then
        BitBoard.EMPTY
      else
        let attacker_color := (king_color).opposite
        let attacker_bb := (pos).color_bb (attacker_color)
        let ortho_att := (attacker_bb &&& rook_power (king_pos))
        let diag_att := (attacker_bb &&& bishop_power (king_pos))
        if (((ortho_att ||| diag_att))).isEmpty then
          BitBoard.EMPTY
        else
          let lance_attackers := if (!((ortho_att).isEmpty)) then
            (((pos).kind_bb (Kind.lance) &&& ortho_att) &&& lance_power (king_color) (king_pos))
          else
            BitBoard.EMPTY
          let bishop_attackers := if (!((diag_att).isEmpty)) then
            ((pos).bishopish &&& diag_att)
          else
            BitBoard.EMPTY
          let rook_attackers := if (!((ortho_att).isEmpty)) then
            ((pos).rookish &&& ortho_att)
          else
            BitBoard.EMPTY
          if ((((lance_attackers ||| bishop_attackers) ||| rook_attackers))).isEmpty then
            BitBoard.EMPTY
          else
            let occupied := (pos).occupied_bb
            let acc := (lance_attackers).foldSquares (BitBoard.EMPTY) (fun acc attacker_pos => 
              check_pin_between (acc) (blocker_bb) (occupied) (rook_between (king_pos) (attacker_pos)))
            let acc := (bishop_attackers).foldSquares (acc) (fun acc attacker_pos => 
              check_pin_between (acc) (blocker_bb) (occupied) (bishop_between (king_pos) (attacker_pos)))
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

def is_pin_allowed_opt (black_king_pos : Option Square) (black_pinned_bb : BitBoard) (src : Square) (dst : Square) : Bool :=
  if (black_pinned_bb).contains (src) then
    match black_king_pos with
      | some bk =>
        (BitBoard.rayFrom (bk) (src)).contains (dst)
      | none =>
        true
  else
    true

def is_black_king_attacked_after_move (pos : PositionAux) (king_src : Square) (king_dst : Square) : Bool :=
  let occ_after := (((pos).occupied_bb).without (king_src)).withSq (king_dst)
  let white_after := ((pos).white_bb).without (king_dst)
  let step_hit := ((((((!(((((pawn_power (Color.black) (king_dst) &&& (pos).kind_bb (Kind.pawn)) &&& white_after))).isEmpty)) || (!(((((knight_power (Color.black) (king_dst) &&& (pos).kind_bb (Kind.knight)) &&& white_after))).isEmpty))) || (!(((((silver_power (Color.black) (king_dst) &&& (pos).kind_bb (Kind.silver)) &&& white_after))).isEmpty))) || (!(((((gold_power (Color.black) (king_dst) &&& (pos).goldish) &&& white_after))).isEmpty))) || (king_power (king_dst)).contains ((pos).white_king_pos)) || (!((((((king_power (king_dst) &&& (((pos).bishopish ||| (pos).rookish))) &&& (pos).kind_bb_promote_layer) &&& white_after))).isEmpty)))
  (((step_hit || (!(((((lance_reachable (occ_after) (Color.black) (king_dst) &&& (pos).kind_bb (Kind.lance)) &&& white_after))).isEmpty))) || (!(((((bishop_reachable (occ_after) (king_dst) &&& (pos).bishopish) &&& white_after))).isEmpty))) || (!(((((rook_reachable (occ_after) (king_dst) &&& (pos).rookish) &&& white_after))).isEmpty)))

def gen_drops_with_masks (pos : PositionAux) (white_king_pos : Square) (occ : BitBoard) (wk_pawn : BitBoard) (wk_knight : BitBoard) (wk_silver : BitBoard) (wk_gold : BitBoard) (wk_bishop : BitBoard) (wk_rook : BitBoard) : List HintedMovement :=
  let hand := (pos).black_hand_kinds
  if (hand).isEmpty then
    []
  else
    (IntoList.toIterList (hand)).flatMap (fun kind =>
      if (!((((kind == Kind.pawn) && (pos).black_col_has_pawn (white_king_pos))))) then
        let raw_att := match kind with
          | Kind.pawn =>
            wk_pawn
          | Kind.lance =>
            lance_reachable (occ) (Color.white) (white_king_pos)
          | Kind.knight =>
            wk_knight
          | Kind.silver =>
            wk_silver
          | Kind.gold =>
            wk_gold
          | Kind.bishop =>
            wk_bishop
          | _ =>
            wk_rook
        emit_drops pos ((raw_att).andNot (occ)) (kind)
      else
        [])

def gen_drops (pos : PositionAux) : List HintedMovement :=
  let white_king_pos := (pos).white_king_pos
  let occ := (pos).occupied_bb
  let wk_bishop := if (pos).has_hand (Color.black) (Kind.bishop) then
    bishop_reachable (occ) (white_king_pos)
  else
    BitBoard.EMPTY
  let wk_rook := if (pos).has_hand (Color.black) (Kind.rook) then
    rook_reachable (occ) (white_king_pos)
  else
    BitBoard.EMPTY
  gen_drops_with_masks (pos) (white_king_pos) (occ) (pawn_power (Color.white) (white_king_pos)) (knight_power (Color.white) (white_king_pos)) (silver_power (Color.white) (white_king_pos)) (gold_power (Color.white) (white_king_pos)) (wk_bishop) (wk_rook)

def gen_non_leap_direct_with_masks (pos : PositionAux) (white_king_pos : Square) (black_bb : BitBoard) (excl : BitBoard) (wk_pawn : BitBoard) (wk_silver : BitBoard) (wk_gold : BitBoard) (black_king_pos : Option Square) (black_pinned_bb : BitBoard) : List HintedMovement :=
  let lion_king_range := lion_king_power (white_king_pos)
  let psg_cands := (((pos).pawn_silver_goldish &&& lion_king_range) &&& black_bb)
  if (psg_cands).isEmpty then
    []
  else
    let king_range := (king_power (white_king_pos)).andNot (excl)
    let wk_gold_promo := (wk_gold &&& BitBoard.BLACK_PROMOTABLE)
    let pawn_bb := ((pos).kind_bb (Kind.pawn) &&& black_bb)
    (
    if (!((pawn_bb).isEmpty)) then
      let pawn_targets := (((wk_pawn ||| wk_gold_promo))).andNot (excl)
      let pawn_cands := (pawn_step_bb (Color.white) (pawn_targets) &&& pawn_bb)
      (IntoList.toIterList (pawn_cands)).flatMap (fun attacker_pos =>
        let dest := pawn_advance_sq (Color.black) (attacker_pos)
        if is_pin_allowed_opt (black_king_pos) (black_pinned_bb) (attacker_pos) (dest) then
          (
          if (wk_pawn).contains (dest) then
            emit_move pos (attacker_pos) (Kind.pawn) (dest) (false)
          else
            []
          ) ++
(
          if ((((BitBoard.BLACK_PROMOTABLE).contains (attacker_pos) || (BitBoard.BLACK_PROMOTABLE).contains (dest))) && (wk_gold).contains (dest)) then
            emit_move pos (attacker_pos) (Kind.pawn) (dest) (true)
          else
            []
          )
        else
          [])
    else
      []
    ) ++
(
    let silver_cands := (((pos).kind_bb (Kind.silver) &&& lion_king_range) &&& black_bb)
    (
    if (!((silver_cands).isEmpty)) then
      (IntoList.toIterList (silver_cands)).flatMap (fun attacker_pos =>
        let raw_range := (silver_power (Color.black) (attacker_pos) &&& king_range)
        let attacker_range := restrict_by_pin (black_king_pos) (black_pinned_bb) (attacker_pos) (raw_range)
        if (!((attacker_range).isEmpty)) then
          (
          emit_moves_from pos (attacker_pos) (Kind.silver) ((attacker_range &&& wk_silver)) (false)
          ) ++
(
          let promo_squares := if (BitBoard.BLACK_PROMOTABLE).contains (attacker_pos) then
            wk_gold
          else
            wk_gold_promo
          emit_moves_from pos (attacker_pos) (Kind.silver) ((attacker_range &&& promo_squares)) (true)
          )
        else
          [])
    else
      []
    ) ++
(
    let goldish_cands := (((pos).goldish &&& lion_king_range) &&& black_bb)
    let target_gold := (king_range &&& wk_gold)
    if ((!((goldish_cands).isEmpty)) && (!((target_gold).isEmpty))) then
      (IntoList.toIterList (goldish_cands)).flatMap (fun attacker_pos =>
        let raw_dests := (gold_power (Color.black) (attacker_pos) &&& target_gold)
        let dests := restrict_by_pin (black_king_pos) (black_pinned_bb) (attacker_pos) (raw_dests)
        if (!((dests).isEmpty)) then
          let kind := (pos).must_get_kind (attacker_pos)
          emit_moves_from pos (attacker_pos) (kind) (dests) (false)
        else
          [])
    else
      []
    )
    )

def gen_non_leap_direct (pos : PositionAux) (black_king_pos : Option Square) (black_pinned_bb : BitBoard) : List HintedMovement :=
  let white_king_pos := (pos).white_king_pos
  gen_non_leap_direct_with_masks (pos) (white_king_pos) ((pos).black_bb) ((pos).color_bb_and_stone (Color.black)) (pawn_power (Color.white) (white_king_pos)) (silver_power (Color.white) (white_king_pos)) (gold_power (Color.white) (white_king_pos)) (black_king_pos) (black_pinned_bb)

def gen_lance_or_knight_direct (_pos : PositionAux) (black_king_pos : Option Square) (black_pinned_bb : BitBoard) (occ : BitBoard) (source_kind : Kind) (attackers : BitBoard) (no_promotion_dest_cands : BitBoard) (promo_gold : BitBoard) : List HintedMovement :=
  if (attackers).isEmpty then
    []
  else
    let promo_gold_restricted := (promo_gold &&& BitBoard.BLACK_PROMOTABLE)
    (IntoList.toIterList (attackers)).flatMap (fun attacker_pos =>
      let raw_reach := if (source_kind == Kind.lance) then
        lance_reachable (occ) (Color.black) (attacker_pos)
      else
        knight_power (Color.black) (attacker_pos)
      let attacker_reachable := restrict_by_pin (black_king_pos) (black_pinned_bb) (attacker_pos) (raw_reach)
      (
      emit_moves_from _pos (attacker_pos) (source_kind) ((attacker_reachable &&& no_promotion_dest_cands)) (false)
      ) ++
(
      let dest_cands := if (BitBoard.BLACK_PROMOTABLE).contains (attacker_pos) then
        promo_gold
      else
        promo_gold_restricted
      emit_moves_from _pos (attacker_pos) (source_kind) ((attacker_reachable &&& dest_cands)) (true)
      ))

def gen_leap_direct_with_masks (pos : PositionAux) (white_king_pos : Square) (occ : BitBoard) (black_bb : BitBoard) (excl : BitBoard) (wk_knight : BitBoard) (wk_gold : BitBoard) (wk_king_valid : BitBoard) (wk_bishop : BitBoard) (wk_rook : BitBoard) (bishopish_black : BitBoard) (rookish_black : BitBoard) (black_king_pos : Option Square) (black_pinned_bb : BitBoard) : List HintedMovement :=
  let lance_bb := ((pos).kind_bb (Kind.lance) &&& black_bb)
  let knight_bb := ((pos).kind_bb (Kind.knight) &&& black_bb)
  (
  if ((!((lance_bb).isEmpty)) || (!((knight_bb).isEmpty))) then
    let promo_gold := (wk_gold).andNot (excl)
    (
    if (!((lance_bb).isEmpty)) then
      let lance_dests := (lance_reachable (occ) (Color.white) (white_king_pos)).andNot (excl)
      gen_lance_or_knight_direct (pos) (black_king_pos) (black_pinned_bb) (occ) (Kind.lance) (lance_bb) (lance_dests) (promo_gold)
    else
      []
    ) ++
(
    if (!((knight_bb).isEmpty)) then
      let knight_dests := (wk_knight).andNot (excl)
      gen_lance_or_knight_direct (pos) (black_king_pos) (black_pinned_bb) (occ) (Kind.knight) (knight_bb) (knight_dests) (promo_gold)
    else
      []
    )
  else
    []
  ) ++
(
  let promote_layer := (pos).kind_bb_promote_layer
  (
  if (!((bishopish_black).isEmpty)) then
    let bishop_bb := (bishopish_black).andNot (promote_layer)
    let pro_bishop_bb := (bishopish_black &&& promote_layer)
    let king_reach_bishop := (wk_bishop).andNot (excl)
    let king_reach_pro_bishop := (king_reach_bishop ||| wk_king_valid)
    let king_reach_pro_bishop_restricted := (king_reach_pro_bishop &&& BitBoard.BLACK_PROMOTABLE)
    (
    (IntoList.toIterList (bishop_bb)).flatMap (fun attacker_pos =>
      let raw_reach := bishop_reachable (occ) (attacker_pos)
      let attacker_reachable := restrict_by_pin (black_king_pos) (black_pinned_bb) (attacker_pos) (raw_reach)
      (
      emit_moves_from pos (attacker_pos) (Kind.bishop) ((attacker_reachable &&& king_reach_bishop)) (false)
      ) ++
(
      let promo_cands := if (BitBoard.BLACK_PROMOTABLE).contains (attacker_pos) then
        king_reach_pro_bishop
      else
        king_reach_pro_bishop_restricted
      emit_moves_from pos (attacker_pos) (Kind.bishop) ((attacker_reachable &&& promo_cands)) (true)
      ))
    ) ++
(
    (IntoList.toIterList (pro_bishop_bb)).flatMap (fun attacker_pos =>
      let raw_reach := pro_bishop_reachable (occ) (attacker_pos)
      let attacker_reachable := restrict_by_pin (black_king_pos) (black_pinned_bb) (attacker_pos) (raw_reach)
      emit_moves_from pos (attacker_pos) (Kind.proBishop) ((attacker_reachable &&& king_reach_pro_bishop)) (false))
    )
  else
    []
  ) ++
(
  if (!((rookish_black).isEmpty)) then
    let rook_bb := (rookish_black).andNot (promote_layer)
    let pro_rook_bb := (rookish_black &&& promote_layer)
    let king_reach_rook := (wk_rook).andNot (excl)
    let king_reach_pro_rook := (king_reach_rook ||| wk_king_valid)
    let king_reach_pro_rook_restricted := (king_reach_pro_rook &&& BitBoard.BLACK_PROMOTABLE)
    (
    (IntoList.toIterList (rook_bb)).flatMap (fun attacker_pos =>
      let raw_reach := rook_reachable (occ) (attacker_pos)
      let attacker_reachable := restrict_by_pin (black_king_pos) (black_pinned_bb) (attacker_pos) (raw_reach)
      (
      emit_moves_from pos (attacker_pos) (Kind.rook) ((attacker_reachable &&& king_reach_rook)) (false)
      ) ++
(
      let promo_cands := if (BitBoard.BLACK_PROMOTABLE).contains (attacker_pos) then
        king_reach_pro_rook
      else
        king_reach_pro_rook_restricted
      emit_moves_from pos (attacker_pos) (Kind.rook) ((attacker_reachable &&& promo_cands)) (true)
      ))
    ) ++
(
    (IntoList.toIterList (pro_rook_bb)).flatMap (fun attacker_pos =>
      let raw_reach := pro_rook_reachable (occ) (attacker_pos)
      let attacker_reachable := restrict_by_pin (black_king_pos) (black_pinned_bb) (attacker_pos) (raw_reach)
      emit_moves_from pos (attacker_pos) (Kind.proRook) ((attacker_reachable &&& king_reach_pro_rook)) (false))
    )
  else
    []
  )
  )

def gen_leap_direct (pos : PositionAux) (black_king_pos : Option Square) (black_pinned_bb : BitBoard) : List HintedMovement :=
  let white_king_pos := (pos).white_king_pos
  let occ := (pos).occupied_bb
  let black_bb := (pos).black_bb
  let excl := (pos).color_bb_and_stone (Color.black)
  let bishopish_black := ((pos).bishopish &&& black_bb)
  let rookish_black := ((pos).rookish &&& black_bb)
  let wk_bishop := if (!((bishopish_black).isEmpty)) then
    bishop_reachable (occ) (white_king_pos)
  else
    BitBoard.EMPTY
  let wk_rook := if (!((rookish_black).isEmpty)) then
    rook_reachable (occ) (white_king_pos)
  else
    BitBoard.EMPTY
  gen_leap_direct_with_masks (pos) (white_king_pos) (occ) (black_bb) (excl) (knight_power (Color.white) (white_king_pos)) (gold_power (Color.white) (white_king_pos)) ((king_power (white_king_pos)).andNot (excl)) (wk_bishop) (wk_rook) (bishopish_black) (rookish_black) (black_king_pos) (black_pinned_bb)

def wk_direct_reach (pos : PositionAux) (white_king_pos : Square) (wk_pawn : BitBoard) (wk_knight : BitBoard) (wk_silver : BitBoard) (wk_gold : BitBoard) (wk_king : BitBoard) (wk_bishop : BitBoard) (wk_rook : BitBoard) (kind : Kind) : BitBoard :=
  match kind with
    | Kind.pawn =>
      wk_pawn
    | Kind.knight =>
      wk_knight
    | Kind.silver =>
      wk_silver
    | Kind.king =>
      wk_king
    | Kind.bishop =>
      wk_bishop
    | Kind.proBishop =>
      (wk_bishop ||| wk_king)
    | Kind.rook =>
      wk_rook
    | Kind.proRook =>
      (wk_rook ||| wk_king)
    | Kind.lance =>
      reachable_sub (pos) (Color.white) (white_king_pos) (Kind.lance)
    | _ =>
      wk_gold

def compute_discovered_blockers_with_masks (pos : PositionAux) (white_king_pos : Square) (occ : BitBoard) (black_bb : BitBoard) (bishopish_black : BitBoard) (rookish_black : BitBoard) : BitBoard :=
  if (black_bb).isEmpty then
    BitBoard.EMPTY
  else
    let ortho_att := (black_bb &&& rook_power (white_king_pos))
    let diag_att := (bishopish_black &&& bishop_power (white_king_pos))
    if (((ortho_att ||| diag_att))).isEmpty then
      BitBoard.EMPTY
    else
      let lance_attackers := if (!((ortho_att).isEmpty)) then
        (((pos).kind_bb (Kind.lance) &&& ortho_att) &&& lance_power (Color.white) (white_king_pos))
      else
        BitBoard.EMPTY
      let rook_attackers := (rookish_black &&& ortho_att)
      if ((((lance_attackers ||| diag_att) ||| rook_attackers))).isEmpty then
        BitBoard.EMPTY
      else
        let acc := (lance_attackers).foldSquares (BitBoard.EMPTY) (fun acc attacker_pos => 
          check_pin_between (acc) (black_bb) (occ) (rook_between (white_king_pos) (attacker_pos)))
        let acc := (diag_att).foldSquares (acc) (fun acc attacker_pos => 
          check_pin_between (acc) (black_bb) (occ) (bishop_between (white_king_pos) (attacker_pos)))
        (rook_attackers).foldSquares (acc) (fun acc attacker_pos => 
          check_pin_between (acc) (black_bb) (occ) (rook_between (white_king_pos) (attacker_pos)))

def gen_discovered_with_masks (pos : PositionAux) (white_king_pos : Square) (occ : BitBoard) (excl : BitBoard) (blockers_bb : BitBoard) (wk_pawn : BitBoard) (wk_knight : BitBoard) (wk_silver : BitBoard) (wk_gold : BitBoard) (wk_king : BitBoard) (wk_bishop : BitBoard) (wk_rook : BitBoard) (black_king_pos : Option Square) (black_pinned_bb : BitBoard) : List HintedMovement :=
  if (blockers_bb).isEmpty then
    []
  else
    (IntoList.toIterList (blockers_bb)).flatMap (fun blocker_pos =>
      let blocker_kind := (pos).must_get_kind (blocker_pos)
      let raw_cands := ((reachable_core (occ) (Color.black) (blocker_pos) (blocker_kind)).andNot (excl)).andNot (BitBoard.rayFrom (white_king_pos) (blocker_pos))
      let blocker_dest_cands := restrict_by_pin (black_king_pos) (black_pinned_bb) (blocker_pos) (raw_cands)
      let direct_unpromoted := wk_direct_reach (pos) (white_king_pos) (wk_pawn) (wk_knight) (wk_silver) (wk_gold) (wk_king) (wk_bishop) (wk_rook) (blocker_kind)
      let unpromoted_legal := match blocker_kind with
        | Kind.pawn | Kind.lance =>
          (BitBoard.FULL).andNot (BitBoard.ROW1)
        | Kind.knight =>
          (BitBoard.FULL).andNot ((BitBoard.ROW1 ||| BitBoard.ROW2))
        | _ =>
          BitBoard.FULL
      let pure_unpromoted := ((blocker_dest_cands).andNot (direct_unpromoted) &&& unpromoted_legal)
      (
      if (blocker_kind == Kind.king) then
        (IntoList.toIterList (pure_unpromoted)).flatMap (fun blocker_dest =>
          if (!(is_black_king_attacked_after_move (pos) (blocker_pos) (blocker_dest))) then
            emit_move pos (blocker_pos) (blocker_kind) (blocker_dest) (false)
          else
            [])
      else
        emit_moves_from pos (blocker_pos) (blocker_kind) (pure_unpromoted) (false)
      ) ++
(
      match (blocker_kind).promote with
        | some promoted_kind =>
          let direct_promoted := wk_direct_reach (pos) (white_king_pos) (wk_pawn) (wk_knight) (wk_silver) (wk_gold) (wk_king) (wk_bishop) (wk_rook) (promoted_kind)
          let promoted_legal := if (BitBoard.BLACK_PROMOTABLE).contains (blocker_pos) then
            BitBoard.FULL
          else
            BitBoard.BLACK_PROMOTABLE
          let pure_promoted := ((blocker_dest_cands).andNot (direct_promoted) &&& promoted_legal)
          emit_moves_from pos (blocker_pos) (blocker_kind) (pure_promoted) (true)
        | none =>
          []
      ))

def gen_discovered (pos : PositionAux) (black_king_pos : Option Square) (black_pinned_bb : BitBoard) : List HintedMovement :=
  let blockers_bb := compute_pinned_bb (pos) (Color.white) (Color.black)
  if (blockers_bb).isEmpty then
    []
  else
    let white_king_pos := (pos).white_king_pos
    let occ := (pos).occupied_bb
    let black_bb := (pos).black_bb
    let wk_bishop := if (!(((((pos).bishopish &&& black_bb))).isEmpty)) then
      bishop_reachable (occ) (white_king_pos)
    else
      BitBoard.EMPTY
    let wk_rook := if (!(((((pos).rookish &&& black_bb))).isEmpty)) then
      rook_reachable (occ) (white_king_pos)
    else
      BitBoard.EMPTY
    gen_discovered_with_masks (pos) (white_king_pos) (occ) ((pos).color_bb_and_stone (Color.black)) (blockers_bb) (pawn_power (Color.white) (white_king_pos)) (knight_power (Color.white) (white_king_pos)) (silver_power (Color.white) (white_king_pos)) (gold_power (Color.white) (white_king_pos)) (king_power (white_king_pos)) (wk_bishop) (wk_rook) (black_king_pos) (black_pinned_bb)

def gen_black_checks (pos : PositionAux) : List HintedMovement :=
  let white_king_pos := (pos).white_king_pos
  let occ := (pos).occupied_bb
  let black_bb := (pos).black_bb
  let excl := (pos).color_bb_and_stone (Color.black)
  let wk_pawn := pawn_power (Color.white) (white_king_pos)
  let wk_knight := knight_power (Color.white) (white_king_pos)
  let wk_silver := silver_power (Color.white) (white_king_pos)
  let wk_gold := gold_power (Color.white) (white_king_pos)
  let wk_king := king_power (white_king_pos)
  let wk_king_valid := (wk_king).andNot (excl)
  let bishopish_black := ((pos).bishopish &&& black_bb)
  let rookish_black := ((pos).rookish &&& black_bb)
  let wk_bishop := if ((!((bishopish_black).isEmpty)) || (pos).has_hand (Color.black) (Kind.bishop)) then
    bishop_reachable (occ) (white_king_pos)
  else
    BitBoard.EMPTY
  let wk_rook := if ((!((rookish_black).isEmpty)) || (pos).has_hand (Color.black) (Kind.rook)) then
    rook_reachable (occ) (white_king_pos)
  else
    BitBoard.EMPTY
  (
  gen_drops_with_masks (pos) (white_king_pos) (occ) (wk_pawn) (wk_knight) (wk_silver) (wk_gold) (wk_bishop) (wk_rook)
  ) ++
(
  let black_king_pos := (pos).black_king_pos
  let black_pinned_bb := compute_pinned_bb (pos) (Color.black) (Color.black)
  (
  gen_non_leap_direct_with_masks (pos) (white_king_pos) (black_bb) (excl) (wk_pawn) (wk_silver) (wk_gold) (black_king_pos) (black_pinned_bb)
  ) ++
(
  (
  gen_leap_direct_with_masks (pos) (white_king_pos) (occ) (black_bb) (excl) (wk_knight) (wk_gold) (wk_king_valid) (wk_bishop) (wk_rook) (bishopish_black) (rookish_black) (black_king_pos) (black_pinned_bb)
  ) ++
(
  let blockers_bb := compute_discovered_blockers_with_masks (pos) (white_king_pos) (occ) (black_bb) (bishopish_black) (rookish_black)
  gen_discovered_with_masks (pos) (white_king_pos) (occ) (excl) (blockers_bb) (wk_pawn) (wk_knight) (wk_silver) (wk_gold) (wk_king) (wk_bishop) (wk_rook) (black_king_pos) (black_pinned_bb)
  )
  )
  )

end Fmrs.Generated
