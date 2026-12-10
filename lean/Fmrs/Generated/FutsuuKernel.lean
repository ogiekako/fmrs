-- AUTO-GENERATED FROM `rust/fmrs_core/src/futsuu/futsuu_kernel.rs`.
-- DO NOT EDIT MANUALLY. Regenerate via:
--   UPDATE_LEAN_KERNEL=1 cargo test -p fmrs_core --test transpile_black_kernel

import Fmrs.Primitives
import Fmrs.Generated.BlackKernel
import Fmrs.Generated.EvasionKernel
import Fmrs.FutsuuPrimitives

namespace Fmrs.Generated

def is_pawn_drop_uchifuzume (pos : PositionAux) (pawn_sq : Square) : Bool :=
  let after := (pos).after_black_drop_for_white (pawn_sq) (Kind.pawn)
  (!(has_evasion (after) (Attacker.single (pawn_sq) (Kind.pawn)) (false)))

def accept_futsuu_check_drop (pos : PositionAux) (dst : Square) (kind : Kind) : Bool :=
  if (kind == Kind.pawn) then
    (!(is_pawn_drop_uchifuzume (pos) (dst)))
  else
    true

def gen_raw_black_checks (pos : PositionAux) : List HintedMovement :=
  match find_attacker (pos) (Color.black) (false) with
    | some att =>
      gen_evasions (pos) (att) (true)
    | none =>
      gen_black_checks (pos)

def is_checkmate_pos (white_pos : PositionAux) (att : Attacker) : Bool :=
  (!(has_evasion (white_pos) (att) (false)))

def can_drop_check_kind (pos : PositionAux) (kind : Kind) : Bool :=
  let ou_sq := (pos).white_king_pos
  let occ := (pos).occupied_bb
  match kind with
    | Kind.pawn =>
      let sqs := (pawn_power (Color.white) (ou_sq)).andNot (occ)
      match (sqs).firstSq with
        | none =>
          false
        | some sq =>
          ((!((pos).black_col_has_pawn (sq))) && (!(is_pawn_drop_uchifuzume (pos) (sq))))
    | Kind.lance =>
      (!(((lance_reachable (occ) (Color.white) (ou_sq)).andNot (occ)).isEmpty))
    | Kind.knight =>
      (!(((knight_power (Color.white) (ou_sq)).andNot (occ)).isEmpty))
    | Kind.silver | Kind.gold =>
      (!(((power (Color.white) (ou_sq) (kind)).andNot (occ)).isEmpty))
    | Kind.bishop =>
      (!(((bishop_reachable (occ) (ou_sq)).andNot (occ)).isEmpty))
    | Kind.rook =>
      (!(((rook_reachable (occ) (ou_sq)).andNot (occ)).isEmpty))
    | _ =>
      false

def card_dominates_for_mate (query_mkey : MKey) (card_mkey : MKey) (card_is_mate : Bool) : Bool :=
  (card_is_mate && (query_mkey).geAll (card_mkey))

def card_dominates_for_nomate (query_mkey : MKey) (card_mkey : MKey) (card_is_nomate : Bool) : Bool :=
  (card_is_nomate && (card_mkey).geAll (query_mkey))

def eval_card_verdict (query_mkey : MKey) (card_mkey : MKey) (card_is_mate : Bool) (card_is_nomate : Bool) : Verdict :=
  if card_dominates_for_mate (query_mkey) (card_mkey) (card_is_mate) then
    Verdict.mate
  else
    if card_dominates_for_nomate (query_mkey) (card_mkey) (card_is_nomate) then
      Verdict.noMate
    else
      Verdict.unknown

def ancestor_dominates_cycle (anc_mkey : MKey) (cur_mkey : MKey) : Bool :=
  (anc_mkey).geAll (cur_mkey)

def proof_leaf_clear_if_def_has (m : MKey) (def_mkey : MKey) (kind : Kind) : MKey :=
  if ((def_mkey).kindCount (kind) != 0) then
    (m).withKindCount (kind) (0)
  else
    m

def proof_koma_leaf (is_double_check : Bool) (atk_kind : Kind) (att_mkey : MKey) (def_mkey : MKey) : MKey :=
  if (is_double_check || (!((atk_kind).isLinePiece))) then
    MKey.EMPTY
  else
    let m := proof_leaf_clear_if_def_has (att_mkey) (def_mkey) (Kind.rook)
    let m := proof_leaf_clear_if_def_has (m) (def_mkey) (Kind.bishop)
    let m := proof_leaf_clear_if_def_has (m) (def_mkey) (Kind.gold)
    let m := proof_leaf_clear_if_def_has (m) (def_mkey) (Kind.silver)
    let m := proof_leaf_clear_if_def_has (m) (def_mkey) (Kind.knight)
    let m := proof_leaf_clear_if_def_has (m) (def_mkey) (Kind.lance)
    proof_leaf_clear_if_def_has (m) (def_mkey) (Kind.pawn)

def proof_koma_or_mkey (child_mkey : MKey) (is_drop : Bool) (drop_kind : Kind) (has_cap : Bool) (cap_kind : Kind) : MKey :=
  if is_drop then
    (child_mkey).incKind (drop_kind)
  else
    if has_cap then
      (child_mkey).decKind ((cap_kind).maybe_unpromote)
    else
      child_mkey

def proof_koma_and_step (acc : MKey) (child_mkey : MKey) : MKey :=
  (acc).max (child_mkey)

def proof_and_clamp_kind (m : MKey) (att_mkey : MKey) (def_mkey : MKey) (kind : Kind) : MKey :=
  if ((def_mkey).kindCount (kind) == 0) then
    (m).withKindCount (kind) ((att_mkey).kindCount (kind))
  else
    m

def proof_koma_and_finalize (max_children_mkey : MKey) (att_mkey : MKey) (def_mkey : MKey) : MKey :=
  let m := proof_and_clamp_kind (max_children_mkey) (att_mkey) (def_mkey) (Kind.rook)
  let m := proof_and_clamp_kind (m) (att_mkey) (def_mkey) (Kind.bishop)
  let m := proof_and_clamp_kind (m) (att_mkey) (def_mkey) (Kind.gold)
  let m := proof_and_clamp_kind (m) (att_mkey) (def_mkey) (Kind.silver)
  let m := proof_and_clamp_kind (m) (att_mkey) (def_mkey) (Kind.knight)
  let m := proof_and_clamp_kind (m) (att_mkey) (def_mkey) (Kind.lance)
  proof_and_clamp_kind (m) (att_mkey) (def_mkey) (Kind.pawn)

def futile_drop_proof_koma (att_mkey : MKey) : MKey :=
  att_mkey

def proof_tbase_mkey_kind (out : MKey) (att_cur : MKey) (def_cur : MKey) (def_max : MKey) (kind : Kind) : MKey :=
  let tot := ((att_cur).kindCount (kind) + (def_cur).kindCount (kind))
  let req := ((tot) - ((def_max).kindCount (kind)))
  let cur := (out).kindCount (kind)
  let v := if (decide (req > cur)) then
    req
  else
    cur
  (out).withKindCount (kind) (v)

def proof_tbase_mkey_kernel (att_min : MKey) (def_max : MKey) (att_cur : MKey) (def_cur : MKey) : MKey :=
  let m := proof_tbase_mkey_kind (att_min) (att_cur) (def_cur) (def_max) (Kind.pawn)
  let m := proof_tbase_mkey_kind (m) (att_cur) (def_cur) (def_max) (Kind.lance)
  let m := proof_tbase_mkey_kind (m) (att_cur) (def_cur) (def_max) (Kind.knight)
  let m := proof_tbase_mkey_kind (m) (att_cur) (def_cur) (def_max) (Kind.silver)
  let m := proof_tbase_mkey_kind (m) (att_cur) (def_cur) (def_max) (Kind.gold)
  let m := proof_tbase_mkey_kind (m) (att_cur) (def_cur) (def_max) (Kind.bishop)
  proof_tbase_mkey_kind (m) (att_cur) (def_cur) (def_max) (Kind.rook)

def disproof_leaf_kind (m : MKey) (att_mkey : MKey) (def_mkey : MKey) (can_drop_chk : Bool) (kind : Kind) : MKey :=
  if (((att_mkey).kindCount (kind) != 0) || ((((def_mkey).kindCount (kind) != 0) && (!(can_drop_chk))))) then
    (m).withKindCount (kind) (((att_mkey).kindCount (kind) + (def_mkey).kindCount (kind)))
  else
    m

def disproof_leaf_pos_kind (pos : PositionAux) (m : MKey) (att_mkey : MKey) (def_mkey : MKey) (kind : Kind) : MKey :=
  if (((att_mkey).kindCount (kind) != 0) || ((((def_mkey).kindCount (kind) != 0) && (!(can_drop_check_kind (pos) (kind)))))) then
    (m).withKindCount (kind) (((att_mkey).kindCount (kind) + (def_mkey).kindCount (kind)))
  else
    m

def disproof_koma_leaf_pos (pos : PositionAux) (att_mkey : MKey) (def_mkey : MKey) : MKey :=
  let m := disproof_leaf_pos_kind (pos) (att_mkey) (att_mkey) (def_mkey) (Kind.rook)
  let m := disproof_leaf_pos_kind (pos) (m) (att_mkey) (def_mkey) (Kind.bishop)
  let m := disproof_leaf_pos_kind (pos) (m) (att_mkey) (def_mkey) (Kind.gold)
  let m := disproof_leaf_pos_kind (pos) (m) (att_mkey) (def_mkey) (Kind.silver)
  let m := disproof_leaf_pos_kind (pos) (m) (att_mkey) (def_mkey) (Kind.knight)
  let m := disproof_leaf_pos_kind (pos) (m) (att_mkey) (def_mkey) (Kind.lance)
  disproof_leaf_pos_kind (pos) (m) (att_mkey) (def_mkey) (Kind.pawn)

def disproof_koma_or_unit (child_mkey : MKey) (is_drop : Bool) (drop_kind : Kind) (has_cap : Bool) (cap_kind : Kind) : MKey :=
  if is_drop then
    (child_mkey).incKind (drop_kind)
  else
    if has_cap then
      (child_mkey).decKind ((cap_kind).maybe_unpromote)
    else
      child_mkey

def disproof_koma_or_step (acc : MKey) (unit_mkey : MKey) : MKey :=
  (acc).min (unit_mkey)

def disproof_or_clamp_kind (m : MKey) (att_mkey : MKey) (kind : Kind) : MKey :=
  if ((att_mkey).kindCount (kind) == 0) then
    (m).withKindCount (kind) (0)
  else
    m

def disproof_koma_or_finalize (min_units_mkey : MKey) (att_mkey : MKey) : MKey :=
  let m := disproof_or_clamp_kind (min_units_mkey) (att_mkey) (Kind.rook)
  let m := disproof_or_clamp_kind (m) (att_mkey) (Kind.bishop)
  let m := disproof_or_clamp_kind (m) (att_mkey) (Kind.gold)
  let m := disproof_or_clamp_kind (m) (att_mkey) (Kind.silver)
  let m := disproof_or_clamp_kind (m) (att_mkey) (Kind.knight)
  let m := disproof_or_clamp_kind (m) (att_mkey) (Kind.lance)
  disproof_or_clamp_kind (m) (att_mkey) (Kind.pawn)

def disproof_koma_and_mkey (def_mkey : MKey) (att_mkey : MKey) (child_mkey : MKey) (is_drop : Bool) (drop_kind : Kind) (has_cap : Bool) (cap_kind : Kind) : MKey :=
  if is_drop then
    if (((def_mkey).kindCount (drop_kind) + (att_mkey).kindCount (drop_kind)) == (child_mkey).kindCount (drop_kind)) then
      (child_mkey).decKind (drop_kind)
    else
      child_mkey
  else
    if has_cap then
      let base_k := (cap_kind).maybe_unpromote
      if ((((def_mkey).kindCount (base_k) + (att_mkey).kindCount (base_k)) + 1) == (child_mkey).kindCount (base_k)) then
        (child_mkey).decKind (base_k)
      else
        child_mkey
    else
      child_mkey

def same_board_pos (a : PositionAux) (b : PositionAux) : Bool :=
  ((((((((((((((((((a).occupied_bb == (b).occupied_bb) && ((a).black_bb == (b).black_bb)) && ((a).white_bb == (b).white_bb)) && ((a).kind_bb (Kind.pawn) == (b).kind_bb (Kind.pawn))) && ((a).kind_bb (Kind.lance) == (b).kind_bb (Kind.lance))) && ((a).kind_bb (Kind.knight) == (b).kind_bb (Kind.knight))) && ((a).kind_bb (Kind.silver) == (b).kind_bb (Kind.silver))) && ((a).kind_bb (Kind.gold) == (b).kind_bb (Kind.gold))) && ((a).kind_bb (Kind.bishop) == (b).kind_bb (Kind.bishop))) && ((a).kind_bb (Kind.rook) == (b).kind_bb (Kind.rook))) && ((a).kind_bb (Kind.king) == (b).kind_bb (Kind.king))) && ((a).kind_bb (Kind.proPawn) == (b).kind_bb (Kind.proPawn))) && ((a).kind_bb (Kind.proLance) == (b).kind_bb (Kind.proLance))) && ((a).kind_bb (Kind.proKnight) == (b).kind_bb (Kind.proKnight))) && ((a).kind_bb (Kind.proSilver) == (b).kind_bb (Kind.proSilver))) && ((a).kind_bb (Kind.proBishop) == (b).kind_bb (Kind.proBishop))) && ((a).kind_bb (Kind.proRook) == (b).kind_bb (Kind.proRook)))

def same_full_position (a : PositionAux) (a_black : MKey) (a_white : MKey) (b : PositionAux) (b_black : MKey) (b_white : MKey) : Bool :=
  (((((a).turn == (b).turn) && (a_black == b_black)) && (a_white == b_white)) && same_board_pos (a) (b))

def pack_or_sort_key (pn_raw : Nat) (dn_raw : Nat) (sh_raw : Nat) (inc : Bool) (pr : Bool) (cu : Bool) (nouse2_raw : Nat) (tie13 : Nat) : Nat :=
  let pn := u128_from ((pn_raw).min (INFINATE))
  let dn_clamped := (dn_raw).min (INFINATE)
  let dn := if ((decide (pn_raw > 0)) && (decide (pn_raw < INFINATE))) then
    u128_from ((INFINATE - dn_clamped))
  else
    u128_from (dn_clamped)
  let not_imm := if ((pn_raw == 0) && (sh_raw == 0)) then
    0
  else
    1
  let inc_bit := if inc then
    1
  else
    0
  let sh := u64_from ((sh_raw).min (2047))
  let pr_bit := if pr then
    1
  else
    0
  let cu_bit := if cu then
    1
  else
    0
  let nouse2 := u64_from ((nouse2_raw).min (63))
  let low := ((((((((not_imm <<< 33)) ||| ((sh <<< 22))) ||| ((inc_bit <<< 21))) ||| ((pr_bit <<< 20))) ||| ((cu_bit <<< 19))) ||| ((nouse2 <<< 13))) ||| ((tie13 &&& 8191)))
  ((((pn <<< 64)) ||| ((dn <<< 36))) ||| u128_from (low))

def pack_or_sort_key_mt (pn_raw : Nat) (dn_raw : Nat) (sh_raw : Nat) (inc : Bool) (pr : Bool) (cu : Bool) (nouse2_raw : Nat) (tie13 : Nat) : Nat :=
  let pn := u128_from ((pn_raw).min (INFINATE))
  let dn_clamped := (dn_raw).min (INFINATE)
  let dn := if ((decide (pn_raw > 0)) && (decide (pn_raw < INFINATE))) then
    u128_from ((INFINATE - dn_clamped))
  else
    u128_from (dn_clamped)
  let not_imm := if ((pn_raw == 0) && (sh_raw == 0)) then
    0
  else
    1
  let inc_bit := if inc then
    1
  else
    0
  let sh := u64_from ((sh_raw).min (8191))
  let pr_bit := if pr then
    1
  else
    0
  let cu_bit := if cu then
    1
  else
    0
  let nouse2 := u64_from ((nouse2_raw).min (63))
  let low := ((((((((not_imm <<< 35)) ||| ((sh <<< 22))) ||| ((inc_bit <<< 21))) ||| ((pr_bit <<< 20))) ||| ((cu_bit <<< 19))) ||| ((nouse2 <<< 13))) ||| ((tie13 &&& 8191)))
  ((((pn <<< 68)) ||| ((dn <<< 38))) ||| u128_from (low))

def pack_or_sort_key_pv (pn_raw : Nat) (dn_raw : Nat) (sh_raw : Nat) (inc : Bool) (pr : Bool) (cu : Bool) (nouse2_raw : Nat) (tie13 : Nat) : Nat :=
  let pn := u128_from ((pn_raw).min (INFINATE))
  let dn_clamped := (dn_raw).min (INFINATE)
  let dn := if ((decide (pn_raw > 0)) && (decide (pn_raw < INFINATE))) then
    u128_from ((INFINATE - dn_clamped))
  else
    u128_from (dn_clamped)
  let cu_bit := if cu then
    1
  else
    0
  let not_imm := if ((pn_raw == 0) && (sh_raw == 0)) then
    0
  else
    1
  let not_pr := if pr then
    0
  else
    1
  let inc_bit := if inc then
    1
  else
    0
  let sh := u64_from ((sh_raw).min (8191))
  let nouse2 := u64_from ((nouse2_raw).min (63))
  let low := ((((((((cu_bit <<< 35)) ||| ((not_imm <<< 34))) ||| ((not_pr <<< 33))) ||| ((sh <<< 20))) ||| ((inc_bit <<< 19))) ||| ((nouse2 <<< 13))) ||| ((tie13 &&& 8191)))
  ((((pn <<< 68)) ||| ((dn <<< 38))) ||| u128_from (low))

def pack_and_sort_key_mt (dn_raw : Nat) (is_rep : Bool) (rep_plus1 : Nat) (pn_raw : Nat) (sh_raw : Nat) (inc : Bool) (nouse2_raw : Nat) (tie15 : Nat) : Nat :=
  let dn := u128_from ((dn_raw).min (INFINATE))
  let pn := u128_from ((pn_raw).min (INFINATE))
  let inc_bit := if inc then
    1
  else
    0
  let nouse2 := u64_from ((nouse2_raw).min (63))
  let sh_clamped := (sh_raw).min (8191)
  let sh_ord := if (pn_raw == 0) then
    u64_from ((8191 - sh_clamped))
  else
    u64_from (sh_clamped)
  let low := (((((sh_ord <<< 22)) ||| ((inc_bit <<< 21))) ||| ((nouse2 <<< 15))) ||| ((tie15 &&& 32767)))
  let is_rep_bit := if is_rep then
    1
  else
    0
  let inv_rep := u128_from ((65535 - rep_plus1))
  ((((((dn <<< 84)) ||| ((is_rep_bit <<< 82))) ||| ((inv_rep <<< 66))) ||| ((pn <<< 36))) ||| u128_from (low))

def tsumi_should_update_sh (force_sh : Bool) (existing_protect : Bool) (existing_sh : Nat) (existing_hinc : Bool) (new_sh : Nat) (new_hinc : Bool) : Bool :=
  ((((force_sh && (!(existing_protect)))) || (decide (existing_sh > new_sh))) || ((((existing_sh == new_sh) && existing_hinc) && (!(new_hinc)))))

end Fmrs.Generated
