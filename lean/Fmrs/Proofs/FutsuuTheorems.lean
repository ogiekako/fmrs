import Fmrs.Proofs.FutsuuLemmas

namespace Fmrs.Proofs

open Fmrs.FutsuuSpec

/-!
# Main Soundness & End-to-End Correctness Theorems for `futsuu` (`FutsuuTheorems.lean`)

Proves with zero `sorry` and zero custom axioms:
1. Closed-form characterizations of all `Generated` `MKey` kernel functions.
2. Dominance & cycle-bound soundness (`card_dominates_for_mate_sound`,
   `card_dominates_for_nomate_sound`, `eval_card_verdict_sound`,
   `ancestor_dominates_cycle_sound`).
3. Proof-hand (`Mate` / `TSUMI`) leaf, OR, AND, futile-interposition (`無駄合`), and
   2-sided `NiCache` -> 1-sided `TBase` soundness (`proof_koma_leaf_sound`,
   `proof_koma_or_sound`, `proof_koma_and_sound`, `futile_drop_square_recapture_mate`,
   `futile_drop_and_card_sound`, `proof_tbase_mkey_sound`).
4. Disproof-hand (`NoMate` / `FUDUMI`) leaf, OR, AND, and coinductive cycle-closure
   soundness (`disproof_koma_leaf_sound`, `disproof_koma_or_sound`,
   `disproof_koma_and_sound`, `cycle_closed_disproof_sound`).
5. Master End-to-End Solver State-Machine Soundness (`futsuu_solver_e2e_sound`):
   any sequence of sequential or interleaved parallel solver steps (including `TBase` /
   `SharedTBase` GC, dominance reuse, `NiCache`, futile-drop pruning, and cycle-closed
   disproofs) preserves `TableSound`, guaranteeing:
   - `Verdict.mate` on `root` → `FutsuuSpec.IsMateOr root`
   - `Verdict.noMate` on `root` → `¬ FutsuuSpec.IsMateOr root`
-/

-- ============================================================================
-- 1. Closed-Form `kindCount` Characterizations of `Generated` Kernels
-- ============================================================================

private theorem kindCount_incKind_eq (m : MKey) (hk k : Kind) :
    (m.incKind hk).kindCount k =
      if k = hk ∧ hk.isHandKind then m.kindCount hk + 1 else m.kindCount k := by
  rw [MKey.kindCount_incKind]
  by_cases h : k = hk <;> simp [h]

private theorem kindCount_decKind_eq (m : MKey) (hk k : Kind) :
    (m.decKind hk).kindCount k =
      if k = hk ∧ hk.isHandKind then m.kindCount hk - 1 else m.kindCount k := by
  rw [MKey.kindCount_decKind]
  by_cases h : k = hk <;> simp [h]

private theorem kindCount_proof_leaf_clear (res defM : MKey) (hk k : Kind) :
    (Generated.proof_leaf_clear_if_def_has res defM hk).kindCount k =
      if (k == hk) && hk.isHandKind && (defM.kindCount hk != 0) then 0
      else res.kindCount k := by
  unfold Generated.proof_leaf_clear_if_def_has
  cases hc : (defM.kindCount hk != 0) with
  | false => simp
  | true =>
      simp only [↓reduceIte, MKey.kindCount_withKindCount]
      cases k <;> cases hk <;> simp [Kind.isHandKind]

theorem kindCount_proof_koma_leaf (dc : Bool) (ak : Kind) (att defM : MKey) (k : Kind) :
    (Generated.proof_koma_leaf dc ak att defM).kindCount k =
      if dc || !ak.isLinePiece then 0
      else if defM.kindCount k != 0 then 0
      else att.kindCount k := by
  unfold Generated.proof_koma_leaf
  cases dc <;> cases ak.isLinePiece
  · simp only [Bool.false_or, Bool.not_false, ↓reduceIte, MKey.kindCount_empty]
  · simp only [Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      kindCount_proof_leaf_clear]
    cases k <;> simp [Kind.isHandKind, MKey.kindCount]
  · simp only [Bool.true_or, ↓reduceIte, MKey.kindCount_empty]
  · simp only [Bool.true_or, ↓reduceIte, MKey.kindCount_empty]

private theorem kindCount_proof_and_clamp (res att defM : MKey) (hk k : Kind) :
    (Generated.proof_and_clamp_kind res att defM hk).kindCount k =
      if (k == hk) && hk.isHandKind && (defM.kindCount hk == 0) then att.kindCount hk
      else res.kindCount k := by
  unfold Generated.proof_and_clamp_kind
  cases hc : (defM.kindCount hk == 0) with
  | false => simp
  | true =>
      simp only [↓reduceIte, MKey.kindCount_withKindCount]
      cases k <;> cases hk <;> simp [Kind.isHandKind]

theorem kindCount_proof_koma_and_finalize (mx att defM : MKey) (k : Kind) :
    (Generated.proof_koma_and_finalize mx att defM).kindCount k =
      if k.isHandKind && (defM.kindCount k == 0) then att.kindCount k
      else mx.kindCount k := by
  unfold Generated.proof_koma_and_finalize
  simp only [kindCount_proof_and_clamp]
  cases k <;> simp [Kind.isHandKind]

private theorem kindCount_proof_tbase_kind (out attCur defCur defMax : MKey) (hk k : Kind) :
    (Generated.proof_tbase_mkey_kind out attCur defCur defMax hk).kindCount k =
      if (k == hk) && hk.isHandKind then
        if ((attCur.kindCount hk + defCur.kindCount hk) - defMax.kindCount hk) > out.kindCount hk then
          (attCur.kindCount hk + defCur.kindCount hk) - defMax.kindCount hk
        else
          out.kindCount hk
      else
        out.kindCount k := by
  unfold Generated.proof_tbase_mkey_kind
  dsimp only
  rw [MKey.kindCount_withKindCount]
  cases k <;> cases hk <;> simp [Kind.isHandKind]

theorem kindCount_proof_tbase_mkey_kernel (attMin defMax attCur defCur : MKey) (k : Kind) :
    (Generated.proof_tbase_mkey_kernel attMin defMax attCur defCur).kindCount k =
      if k.isHandKind then
        if ((attCur.kindCount k + defCur.kindCount k) - defMax.kindCount k) > attMin.kindCount k then
          (attCur.kindCount k + defCur.kindCount k) - defMax.kindCount k
        else
          attMin.kindCount k
      else 0 := by
  unfold Generated.proof_tbase_mkey_kernel
  simp only [kindCount_proof_tbase_kind]
  cases k <;> simp [Kind.isHandKind, MKey.kindCount]

private theorem kindCount_disproof_leaf_kind (pos : PositionAux) (res att defM : MKey) (hk k : Kind) :
    (Generated.disproof_leaf_pos_kind pos res att defM hk).kindCount k =
      if (k == hk) && hk.isHandKind then
        if (att.kindCount hk != 0) || ((defM.kindCount hk != 0) && !Generated.can_drop_check_kind pos hk) then
          att.kindCount hk + defM.kindCount hk
        else
          res.kindCount hk
      else
        res.kindCount k := by
  unfold Generated.disproof_leaf_pos_kind
  cases hc : ((att.kindCount hk != 0) || ((defM.kindCount hk != 0) && !Generated.can_drop_check_kind pos hk)) with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases k <;> cases hk <;> simp [Kind.isHandKind]
  | true =>
      simp only [↓reduceIte, MKey.kindCount_withKindCount]
      cases k <;> cases hk <;> simp [Kind.isHandKind]

theorem kindCount_disproof_koma_leaf_pos (pos : PositionAux) (att defM : MKey) (k : Kind) :
    (Generated.disproof_koma_leaf_pos pos att defM).kindCount k =
      if k.isHandKind then
        if (att.kindCount k != 0) || ((defM.kindCount k != 0) && !Generated.can_drop_check_kind pos k) then
          att.kindCount k + defM.kindCount k
        else
          att.kindCount k
      else 0 := by
  unfold Generated.disproof_koma_leaf_pos
  simp only [kindCount_disproof_leaf_kind]
  cases k <;> simp [Kind.isHandKind, MKey.kindCount]

private theorem kindCount_disproof_or_clamp (res att : MKey) (hk k : Kind) :
    (Generated.disproof_or_clamp_kind res att hk).kindCount k =
      if (k == hk) && hk.isHandKind && (att.kindCount hk == 0) then 0
      else res.kindCount k := by
  unfold Generated.disproof_or_clamp_kind
  cases hc : (att.kindCount hk == 0) with
  | false => simp
  | true =>
      simp only [↓reduceIte, MKey.kindCount_withKindCount]
      cases k <;> cases hk <;> simp [Kind.isHandKind]

theorem kindCount_disproof_koma_or_finalize (mn att : MKey) (k : Kind) :
    (Generated.disproof_koma_or_finalize mn att).kindCount k =
      if att.kindCount k == 0 then 0 else mn.kindCount k := by
  unfold Generated.disproof_koma_or_finalize
  simp only [kindCount_disproof_or_clamp]
  cases k <;> simp [Kind.isHandKind, MKey.kindCount]

-- ============================================================================
-- 2. Turn-Indexed Validity, Mate Predicates & Card Invariants
-- ============================================================================

def ValidPosForTurn (x : FutsuuPos) : Prop :=
  if x.turn.isBlack then ValidFutsuuBlackPos x else ValidFutsuuWhitePos x

def IsMateForTurn (x : FutsuuPos) : Prop :=
  if x.turn.isBlack then IsMateOr x else IsMateAnd x

/-- Semantic soundness invariant of a 1-sided `TBase` proof (`TSUMI`, `pn == 0`) card. -/
def ValidProofCard (root : FutsuuPos) (board : Square → Cell) (turn : Color) (pmk : MKey) : Prop :=
  ∀ x : FutsuuPos,
    x.board = board →
    x.turn = turn →
    SameTotalPieces root x →
    ValidPosForTurn x →
    x.blackHand.geAll pmk = true →
    IsMateForTurn x

/-- Semantic soundness invariant of a 2-sided `NiCache` proof entry `(attMin, defMax)`. -/
def ValidNiProof (root : FutsuuPos) (board : Square → Cell) (turn : Color)
    (attMin defMax : MKey) : Prop :=
  ∀ x : FutsuuPos,
    x.board = board →
    x.turn = turn →
    SameTotalPieces root x →
    ValidPosForTurn x →
    x.blackHand.geAll attMin = true →
    defMax.geAll x.whiteHand = true →
    IsMateForTurn x

/-- Semantic soundness invariant of a 1-sided `TBase` disproof (`FUDUMI`, `dn == 0`) card. -/
def ValidDisproofCard (root : FutsuuPos) (board : Square → Cell) (turn : Color) (dmk : MKey) : Prop :=
  ∀ x : FutsuuPos,
    x.board = board →
    x.turn = turn →
    SameTotalPieces root x →
    ValidPosForTurn x →
    dmk.geAll x.blackHand = true →
    ¬ IsMateForTurn x

/-- Exact two-sided sandwich bound satisfied by every disproof `MKey` computed at `p`. -/
def DisproofSandwich (p : FutsuuPos) (dmk : MKey) : Prop :=
  dmk.geAll p.blackHand = true ∧
  ∀ k : Kind, dmk.kindCount k ≤ p.blackHand.kindCount k + p.whiteHand.kindCount k

theorem geAll_refl (m : MKey) : m.geAll m = true := by
  rw [MKey.geAll_eq_true_iff]; intro _; omega

theorem geAll_trans {a b c : MKey} (h1 : a.geAll b = true) (h2 : b.geAll c = true) :
    a.geAll c = true := by
  rw [MKey.geAll_eq_true_iff] at *
  intro k; have := h1 k; have := h2 k; omega

/-- One-sided dominance corollary of `mate_two_sided_monotone` + `sameBoard_hand_sum_eq`:
    under `SameTotalPieces`, `x'.blackHand ≥ x.blackHand` on the same `(board, turn)` implies
    `x'.whiteHand ≤ x.whiteHand` and therefore `IsMateForTurn x → IsMateForTurn x'`. -/
theorem mate_one_sided_monotone_of_sameTotal {x x' : FutsuuPos}
    (hTot : SameTotalPieces x x')
    (hBoard : x'.board = x.board)
    (hTurn : x'.turn = x.turn)
    (hValid : ValidPosForTurn x)
    (hBh : x'.blackHand.geAll x.blackHand = true)
    (hMate : IsMateForTurn x) :
    IsMateForTurn x' := by
  have hWh : x.whiteHand.geAll x'.whiteHand = true := by
    rw [MKey.geAll_eq_true_iff]
    intro k
    have hSum := sameBoard_hand_sum_eq hBoard.symm hTot k
    have hGe := (MKey.geAll_eq_true_iff _ _).mp hBh k
    omega
  unfold ValidPosForTurn IsMateForTurn at *
  rw [hTurn]
  cases hc : x.turn.isBlack
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hValid hMate ⊢
    exact mate_two_sided_monotone.2 x hMate x' hValid hBoard hTurn hBh hWh
  · simp only [hc, ↓reduceIte] at hValid hMate ⊢
    exact mate_two_sided_monotone.1 x hMate x' hValid hBoard hTurn hBh hWh

-- ============================================================================
-- 3. Dominance & Ancestor Cycle Soundness Theorems
-- ============================================================================

theorem card_dominates_for_mate_sound {root x : FutsuuPos} {cardMkey : MKey} {isMate : Bool}
    (hCard : isMate = true → ValidProofCard root x.board x.turn cardMkey)
    (hTot : SameTotalPieces root x)
    (hValid : ValidPosForTurn x)
    (hDom : Generated.card_dominates_for_mate x.blackHand cardMkey isMate = true) :
    IsMateForTurn x := by
  unfold Generated.card_dominates_for_mate at hDom
  rw [Bool.and_eq_true] at hDom
  exact hCard hDom.1 x rfl rfl hTot hValid hDom.2

theorem card_dominates_for_nomate_sound {root x : FutsuuPos} {cardMkey : MKey} {isNoMate : Bool}
    (hCard : isNoMate = true → ValidDisproofCard root x.board x.turn cardMkey)
    (hTot : SameTotalPieces root x)
    (hValid : ValidPosForTurn x)
    (hDom : Generated.card_dominates_for_nomate x.blackHand cardMkey isNoMate = true) :
    ¬ IsMateForTurn x := by
  unfold Generated.card_dominates_for_nomate at hDom
  rw [Bool.and_eq_true] at hDom
  exact hCard hDom.1 x rfl rfl hTot hValid hDom.2

theorem eval_card_verdict_sound {root x : FutsuuPos} {cardMkey : MKey} {isMate isNoMate : Bool}
    (hMateCard : isMate = true → ValidProofCard root x.board x.turn cardMkey)
    (hNoMateCard : isNoMate = true → ValidDisproofCard root x.board x.turn cardMkey)
    (hTot : SameTotalPieces root x)
    (hValid : ValidPosForTurn x) :
    (Generated.eval_card_verdict x.blackHand cardMkey isMate isNoMate = .mate → IsMateForTurn x) ∧
    (Generated.eval_card_verdict x.blackHand cardMkey isMate isNoMate = .noMate → ¬ IsMateForTurn x) := by
  unfold Generated.eval_card_verdict
  constructor
  · intro hV
    cases hd1 : Generated.card_dominates_for_mate x.blackHand cardMkey isMate
    · rw [hd1] at hV
      cases hd2 : Generated.card_dominates_for_nomate x.blackHand cardMkey isNoMate <;>
        simp [hd2] at hV
    · exact card_dominates_for_mate_sound hMateCard hTot hValid hd1
  · intro hV
    cases hd1 : Generated.card_dominates_for_mate x.blackHand cardMkey isMate
    · rw [hd1] at hV
      cases hd2 : Generated.card_dominates_for_nomate x.blackHand cardMkey isNoMate
      · simp [hd2] at hV
      · exact card_dominates_for_nomate_sound hNoMateCard hTot hValid hd2
    · simp [hd1] at hV

/-- **Ancestor Cycle Dominance Soundness (`ancestor_dominates_cycle_sound`)**:
    If `anc` on the active search path has the same `(board, turn)` as `cur`, `SameTotalPieces anc cur`,
    and `Generated.ancestor_dominates_cycle anc.blackHand cur.blackHand = true`, then `¬ IsMateForTurn anc`
    implies `¬ IsMateForTurn cur` (justifying superior/exact repetition cutoffs). -/
theorem ancestor_dominates_cycle_sound {anc cur : FutsuuPos}
    (hTot : SameTotalPieces cur anc)
    (hBoard : anc.board = cur.board)
    (hTurn : anc.turn = cur.turn)
    (hValidCur : ValidPosForTurn cur)
    (hDom : Generated.ancestor_dominates_cycle anc.blackHand cur.blackHand = true) :
    ¬ IsMateForTurn anc → ¬ IsMateForTurn cur := by
  intro hNotAnc hMateCur
  exact hNotAnc (mate_one_sided_monotone_of_sameTotal hTot hBoard hTurn hValidCur hDom hMateCur)

-- ============================================================================
-- 4. Proof-Hand (`Mate` / `TSUMI`) Soundness Theorems
-- ============================================================================

/-- **Leaf Checkmate Proof-Hand Soundness (`proof_koma_leaf_sound`)**. -/
theorem proof_koma_leaf_sound {root q : FutsuuPos} {att : Attacker}
    (hTot : SameTotalPieces root q)
    (hValid : ValidFutsuuWhitePos q)
    (hAtt : ValidAttacker q.board .white q.toPosAux.must_turn_king_pos att)
    (hMateLeaf : Generated.is_checkmate_pos q.toPosAux att = true) :
    let pmk := Generated.proof_koma_leaf att.has_double_check att.kind q.blackHand q.whiteHand
    q.blackHand.geAll pmk = true ∧ ValidProofCard root q.board .white pmk := by
  intro pmk
  have hNoEv := (is_checkmate_pos_iff q hValid att hAtt).mp hMateLeaf
  have hVE := validFutsuuWhitePos_toValidEvasionPos hValid
  refine ⟨?_, ?_⟩
  · rw [MKey.geAll_eq_true_iff]
    intro k
    dsimp only [pmk]
    rw [kindCount_proof_koma_leaf]
    split <;> try omega
    split <;> omega
  · intro q' hB hT hTot' hVQ' hGe
    unfold IsMateForTurn
    rw [hT]; dsimp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte]
    unfold ValidPosForTurn at hVQ'
    rw [hT] at hVQ'; dsimp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hVQ'
    have hSameQQ' : SameTotalPieces q q' := sameTotalPieces_trans (sameTotalPieces_symm hTot) hTot'
    refine IsMateAnd.step (fun m p' hEv' => False.elim ?_)
    have hLeg' : IsLegalFutsuuEvasion q' m :=
      (applyWhiteFutsuuEvasion_isSome_iff q' m).mp (by simp [hEv'])
    unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB at hLeg'
    rw [Bool.and_eq_true] at hLeg'
    rcases hLeg' with ⟨_, hSpec'⟩
    cases m with
    | move s d pr =>
        have hSpecQ : Spec.isLegalEvasionB q.toSpecPos false (.move s d pr) = true := by
          rw [isLegalEvasionB_move_congr (p1 := q.toSpecPos) (p2 := q'.toSpecPos)
              (by simp [hB]) (by simp [hValid.turnIsWhite, hT])]
          exact hSpec'
        have hLegQ : IsLegalFutsuuEvasion q (.move s d pr) := by
          unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB
          simp [hValid.turnIsWhite, hSpecQ]
        have hSomeQ := (applyWhiteFutsuuEvasion_isSome_iff q _).mpr hLegQ
        cases hAppQ : applyWhiteFutsuuEvasion q (.move s d pr) with
        | none => rw [hAppQ] at hSomeQ; contradiction
        | some p0 => exact hNoEv _ p0 hAppQ
    | drop d dk =>
        have hVE' := validFutsuuWhitePos_toValidEvasionPos hVQ'
        have ⟨_, hUniqM1, _⟩ := must_turn_king_pos_spec (pos := q.toPosAux) hVE
        have ⟨hAtM2, _, _⟩ := must_turn_king_pos_spec (pos := q'.toPosAux) hVE'
        have hMustEq : q'.toPosAux.must_turn_king_pos = q.toPosAux.must_turn_king_pos := by
          apply (hUniqM1 q'.toPosAux.must_turn_king_pos).mp
          dsimp only [FutsuuPos.toPosAux, PositionAux.spec, PositionAux.turn, FutsuuPos.toSpecPos] at hAtM2 ⊢
          rw [← hB, hValid.turnIsWhite, ← hT]
          exact hAtM2
        have hAttQ' : ValidAttacker q'.toPosAux.spec.board q'.toPosAux.turn
            q'.toPosAux.must_turn_king_pos att := by
          rw [hMustEq]
          change ValidAttacker q'.board q'.turn q.toPosAux.must_turn_king_pos att
          rw [hB, hT]
          exact hAtt
        rcases (drop_isLegalEvasion_iff (pos := q'.toPosAux) hVE' hAttQ' false d dk).mp hSpec' with
          ⟨hNoDc, hLine, _, hHandK, hHasH', _⟩
        unfold Spec.hasHand at hHasH'
        simp only [FutsuuPos.toPosAux, PositionAux.turn, FutsuuPos.toSpecPos, hT,
          Color.isBlack, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hHasH'
        have hCntQ' : q'.whiteHand.kindCount dk > 0 := hHasH'
        by_cases hDef0 : q.whiteHand.kindCount dk = 0
        · have hPmkEq : pmk.kindCount dk = q.blackHand.kindCount dk := by
            dsimp only [pmk]
            rw [kindCount_proof_koma_leaf]
            simp [hNoDc, hLine, hDef0]
          have hGeDk := (MKey.geAll_eq_true_iff _ _).mp hGe dk
          have hSum := sameBoard_hand_sum_eq hB.symm hSameQQ' dk
          omega
        · have hSpecQ : Spec.isLegalEvasionB q.toSpecPos false (.drop d dk) = true := by
            rw [isLegalEvasionB_drop_congr_white (p1 := q.toSpecPos) (p2 := q'.toSpecPos)
                (by simp [hB]) hValid.turnIsWhite hT false d dk
                (by dsimp [FutsuuPos.toSpecPos]; simp; omega)]
            exact hSpec'
          have hLegQ : IsLegalFutsuuEvasion q (.drop d dk) := by
            unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB
            simp [hValid.turnIsWhite, hSpecQ]
          have hSomeQ := (applyWhiteFutsuuEvasion_isSome_iff q _).mpr hLegQ
          cases hAppQ : applyWhiteFutsuuEvasion q (.drop d dk) with
          | none => rw [hAppQ] at hSomeQ; contradiction
          | some p0 => exact hNoEv _ p0 hAppQ

/-- Descriptor tying kernel `(is_drop, drop_kind, has_cap, cap_kind)` arguments to `m` on `board`. -/
def MoveMatchesHints (board : Square → Cell) (opp : Color) (m : Movement)
    (isDrop : Bool) (dropKind : Kind) (hasCap : Bool) (capKind : Kind) : Prop :=
  match m with
  | .drop _ dk => isDrop = true ∧ dropKind = dk ∧ hasCap = false
  | .move _ dst _ =>
      isDrop = false ∧
      match board dst with
      | .piece c ck => c = opp ∧ hasCap = true ∧ capKind = ck
      | _ => hasCap = false

/-- **OR-Node Proof-Hand Propagation Soundness (`proof_koma_or_sound`)**. -/
theorem proof_koma_or_sound {root p q : FutsuuPos} {m : Movement}
    {childMkey : MKey} {isDrop : Bool} {dropKind : Kind} {hasCap : Bool} {capKind : Kind}
    (_hTot : SameTotalPieces root p)
    (hValid : ValidFutsuuBlackPos p)
    (hStep : applyBlackFutsuuCheck p m = some q)
    (hHints : MoveMatchesHints p.board .white m isDrop dropKind hasCap capKind)
    (hChildLe : q.blackHand.geAll childMkey = true)
    (hChildCard : ValidProofCard root q.board .white childMkey) :
    let orMkey := Generated.proof_koma_or_mkey childMkey isDrop dropKind hasCap capKind
    p.blackHand.geAll orMkey = true ∧ ValidProofCard root p.board .black orMkey := by
  intro orMkey
  obtain ⟨hVQ, hTotPQ⟩ := applyBlackFutsuuCheck_preserve hValid hStep
  have hLegP : IsLegalFutsuuCheck p m :=
    (applyBlackFutsuuCheck_isSome_iff p m).mp (by simp [hStep])
  unfold IsLegalFutsuuCheck isLegalFutsuuCheckB at hLegP
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLegP
  rcases hLegP with ⟨⟨hTurnB, hSpecP⟩, hNoUchiP⟩
  unfold applyBlackFutsuuCheck at hStep
  have hLegPB : isLegalFutsuuCheckB p m = true := by
    unfold isLegalFutsuuCheckB; simp [hTurnB, hSpecP, hNoUchiP]
  rw [hLegPB] at hStep; simp only [↓reduceIte] at hStep
  cases hAppP : Spec.applyBlackMove p.toSpecPos m with
  | none => rw [hAppP] at hStep; contradiction
  | some board' =>
      rw [hAppP] at hStep; simp only [Option.some.injEq] at hStep
      have hChildLeAll := (MKey.geAll_eq_true_iff _ _).mp hChildLe
      refine ⟨?_, ?_⟩
      · rw [MKey.geAll_eq_true_iff]
        intro k
        dsimp only [orMkey]
        unfold Generated.proof_koma_or_mkey
        cases m with
        | drop dst dk =>
            rcases hHints with ⟨hIsD, hDropK, _⟩
            subst isDrop; subst dropKind
            simp only [↓reduceIte, kindCount_incKind_eq]
            unfold Spec.applyBlackMove at hAppP
            dsimp only [FutsuuPos.toSpecPos] at hAppP
            cases hk1 : dk.isHandKind with
            | false => simp [hk1] at hAppP
            | true =>
                cases hk2 : decide (p.blackHand.kindCount dk > 0) with
                | false => simp [hk1, hk2] at hAppP
                | true =>
                    have hCnt : p.blackHand.kindCount dk > 0 := of_decide_eq_true hk2
                    have hqBh := hChildLeAll k
                    have hqBhDk := hChildLeAll dk
                    rw [← hStep] at hqBh hqBhDk
                    simp only [updateHandsOnMove, Color.isBlack, ↓reduceIte, kindCount_decKind_eq] at hqBh hqBhDk
                    by_cases hkeq : k = dk
                    · subst hkeq; simp only [hk1, and_self, ↓reduceIte] at hqBh ⊢; omega
                    · simp only [hkeq, false_and, ↓reduceIte] at hqBh ⊢; exact hqBh
        | move src dst pr =>
            unfold MoveMatchesHints at hHints
            rcases hHints with ⟨hIsD, hCapSpec⟩
            subst isDrop
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hqBh := hChildLeAll k
            rw [← hStep] at hqBh
            simp only [updateHandsOnMove, Color.isBlack, ↓reduceIte] at hqBh
            cases hCell : p.board dst with
            | empty | stone =>
                rw [hCell] at hCapSpec hqBh
                simp [hCapSpec]
                exact hqBh
            | piece cd ck =>
                rw [hCell] at hCapSpec hqBh
                rcases hCapSpec with ⟨hCd, hHasC, hCapK⟩
                subst cd; subst hasCap; subst capKind
                simp only [↓reduceIte, kindCount_decKind_eq] at hqBh ⊢
                rw [kindCount_incKind_eq] at hqBh
                by_cases hkeq : k = ck.maybe_unpromote
                · subst hkeq
                  cases hb : ck.maybe_unpromote.isHandKind <;>
                    simp only [hb, Bool.false_eq_true, and_self, and_false, ↓reduceIte] at hqBh ⊢ <;>
                    omega
                · simp only [hkeq, false_and, ↓reduceIte] at hqBh ⊢
                  exact hqBh
      · intro p' hB hT hTot' hVP' hGe
        unfold IsMateForTurn
        rw [hT]; dsimp only [Color.isBlack, ↓reduceIte]
        unfold ValidPosForTurn at hVP'
        rw [hT] at hVP'; dsimp only [Color.isBlack, ↓reduceIte] at hVP'
        have hGeAll := (MKey.geAll_eq_true_iff _ _).mp hGe
        have hAppEq : Spec.applyBlackMove p'.toSpecPos m = some board' := by
          cases m with
          | move s d pr =>
              unfold Spec.applyBlackMove at hAppP ⊢
              simpa [hB] using hAppP
          | drop d dk =>
              rcases hHints with ⟨hIsD, hDropK, _⟩
              subst isDrop; subst dropKind
              unfold Spec.applyBlackMove at hAppP ⊢
              dsimp only at hAppP ⊢
              cases hk1 : dk.isHandKind with
              | false => simp [hk1] at hAppP
              | true =>
                  cases hk2 : p.toSpecPos.blackHand dk with
                  | false => simp [hk1, hk2] at hAppP
                  | true =>
                      have hGeDk := hGeAll dk
                      dsimp only [orMkey, Generated.proof_koma_or_mkey] at hGeDk
                      simp only [↓reduceIte, kindCount_incKind_eq, hk1, and_self] at hGeDk
                      have hHk2' : p'.toSpecPos.blackHand dk = true := by
                        dsimp only [FutsuuPos.toSpecPos]
                        exact decide_eq_true (by omega)
                      have hBSpec : p'.toSpecPos.board = p.toSpecPos.board := hB
                      rw [hk1, hk2] at hAppP
                      rw [hHk2', hBSpec]
                      exact hAppP
        have hSpecP' : Spec.isLegalCheckB p'.toSpecPos m = true := by
          unfold Spec.isLegalCheckB at hSpecP ⊢
          rwa [hAppEq, ← hAppP]
        have hNoUchiP' : isUchifuzumeB p' m = false := by
          cases m with
          | move _ _ _ => rfl
          | drop d dk =>
              cases dk with
              | pawn =>
                  obtain ⟨hEmp, hWC, hBS⟩ := pawn_drop_legal_unpack hSpecP
                  obtain ⟨_, hEqU⟩ := uchifuzume_kernel_eq_and_board_only hValid hB.symm hEmp hWC hBS
                  rwa [← hEqU]
              | _ => rfl
        have hLegP' : isLegalFutsuuCheckB p' m = true := by
          unfold isLegalFutsuuCheckB
          simp [hT, hSpecP', hNoUchiP']
        let q' : FutsuuPos := {
          board := board'
          blackHand := (updateHandsOnMove .black p'.blackHand p'.whiteHand p'.board m).1
          whiteHand := (updateHandsOnMove .black p'.blackHand p'.whiteHand p'.board m).2
          turn := .white
        }
        have hStep' : applyBlackFutsuuCheck p' m = some q' := by
          unfold applyBlackFutsuuCheck
          simp [hLegP', hAppEq, q']
        obtain ⟨hVQ', hTotP'Q'⟩ := applyBlackFutsuuCheck_preserve hVP' hStep'
        have hQ'Ge : q'.blackHand.geAll childMkey = true := by
          rw [MKey.geAll_eq_true_iff]
          intro k
          have hGeK := hGeAll k
          dsimp only [q', orMkey, Generated.proof_koma_or_mkey] at hGeK ⊢
          cases m with
          | drop d dk =>
              rcases hHints with ⟨hIsD, hDropK, _⟩
              subst isDrop; subst dropKind
              have hk1 : dk.isHandKind = true := by
                unfold Spec.applyBlackMove at hAppP
                dsimp only at hAppP
                cases h : dk.isHandKind with
                | false => simp [h] at hAppP
                | true => rfl
              simp only [↓reduceIte, kindCount_incKind_eq] at hGeK
              simp only [updateHandsOnMove, Color.isBlack, ↓reduceIte, kindCount_decKind_eq]
              by_cases hkeq : k = dk
              · subst hkeq; simp only [hk1, and_self, ↓reduceIte] at hGeK ⊢; omega
              · simp only [hkeq, false_and, ↓reduceIte] at hGeK ⊢; exact hGeK
          | move s d pr =>
              unfold MoveMatchesHints at hHints
              rcases hHints with ⟨hIsD, hCapSpec⟩
              subst isDrop
              simp only [Bool.false_eq_true, ↓reduceIte] at hGeK
              simp only [updateHandsOnMove, Color.isBlack, ↓reduceIte]
              rw [hB]
              cases hCell : p.board d with
              | empty | stone =>
                  rw [hCell] at hCapSpec
                  simp [hCapSpec] at hGeK
                  exact hGeK
              | piece cd ck =>
                  rw [hCell] at hCapSpec
                  rcases hCapSpec with ⟨hCd, hHasC, hCapK⟩
                  subst cd; subst hasCap; subst capKind
                  simp only [↓reduceIte, kindCount_decKind_eq] at hGeK
                  rw [kindCount_incKind_eq]
                  rcases unpack_applyTurnMove_move p.toSpecPos s d pr board'
                    (by rw [applyTurnMove_black_eq_applyBlackMove p.toSpecPos hValid.turnIsBlack]; exact hAppP) with
                    ⟨sk, fk, hSrc, _, hAtt, _, _⟩
                  dsimp only [FutsuuPos.toSpecPos] at hSrc hAtt
                  rw [hValid.turnIsBlack] at hSrc hAtt
                  rcases hValid.whiteKingExists with ⟨wk, hwkAt, hwkUniq⟩
                  have hckNeKing : ck ≠ .king := by
                    intro rfl
                    have hEqWk : d = wk := hwkUniq d hCell
                    subst hEqWk
                    have hInChk : Spec.isKingAttacked p.board .white = true := by
                      unfold Spec.isKingAttacked
                      rw [List.any_eq_true]
                      refine ⟨d, Square.mem_allSquares d, ?_⟩
                      rw [Bool.and_eq_true, beq_iff_eq]
                      refine ⟨hwkAt, ?_⟩
                      unfold Spec.isSquareAttackedBy
                      rw [List.any_eq_true]
                      exact ⟨s, Square.mem_allSquares s, by simp [hSrc, Color.opposite, hAtt]⟩
                    rw [hValid.whiteNotInCheck] at hInChk; contradiction
                  have hBaseHand := Kind.maybe_unpromote_isHandKind ck hckNeKing
                  by_cases hkeq : k = ck.maybe_unpromote
                  · subst hkeq; simp only [hBaseHand, and_self, ↓reduceIte] at hGeK ⊢; omega
                  · simp only [hkeq, false_and, ↓reduceIte] at hGeK ⊢; exact hGeK
        have hMateQ' : IsMateForTurn q' :=
          hChildCard q' (by rw [← hStep]) rfl (sameTotalPieces_trans hTot' hTotP'Q')
            (by unfold ValidPosForTurn; simp [q', Color.isBlack, hVQ']) hQ'Ge
        unfold IsMateForTurn at hMateQ'
        simp only [q', Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hMateQ'
        exact IsMateOr.step m q' hStep' hMateQ'

/-- **AND-Node Proof-Hand Propagation Soundness (`proof_koma_and_sound`)**. -/
theorem proof_koma_and_sound {root q : FutsuuPos} {maxCmk : MKey}
    (hTot : SameTotalPieces root q)
    (hValid : ValidFutsuuWhitePos q)
    (hMaxLe : q.blackHand.geAll maxCmk = true)
    (hAllEv : ∀ m p_m, applyWhiteFutsuuEvasion q m = some p_m →
      ∃ cmk, maxCmk.geAll cmk = true ∧ ValidProofCard root p_m.board .black cmk) :
    let andMkey := Generated.proof_koma_and_finalize maxCmk q.blackHand q.whiteHand
    q.blackHand.geAll andMkey = true ∧ ValidProofCard root q.board .white andMkey := by
  intro andMkey
  have hMaxLeAll := (MKey.geAll_eq_true_iff _ _).mp hMaxLe
  have hAndGeMax : andMkey.geAll maxCmk = true := by
    rw [MKey.geAll_eq_true_iff]
    intro k
    dsimp only [andMkey]
    rw [kindCount_proof_koma_and_finalize]
    have := hMaxLeAll k
    split <;> omega
  refine ⟨?_, ?_⟩
  · rw [MKey.geAll_eq_true_iff]
    intro k
    dsimp only [andMkey]
    rw [kindCount_proof_koma_and_finalize]
    have := hMaxLeAll k
    split <;> omega
  · intro q' hB hT hTot' hVQ' hGe
    unfold IsMateForTurn
    rw [hT]; dsimp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte]
    unfold ValidPosForTurn at hVQ'
    rw [hT] at hVQ'; dsimp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hVQ'
    have hSameQQ' : SameTotalPieces q q' := sameTotalPieces_trans (sameTotalPieces_symm hTot) hTot'
    refine IsMateAnd.step (fun m p'_m hEv' => ?_)
    -- Every legal evasion `m` in `q'` is also a legal evasion in `q`!
    have hLegQ' : IsLegalFutsuuEvasion q' m :=
      (applyWhiteFutsuuEvasion_isSome_iff q' m).mp (by simp [hEv'])
    unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB at hLegQ'
    rw [Bool.and_eq_true] at hLegQ'
    rcases hLegQ' with ⟨_, hSpecQ'⟩
    have hAppEq : Spec.applyTurnMove q.toSpecPos m = Spec.applyTurnMove q'.toSpecPos m := by
      cases m with
      | move s d pr =>
          unfold Spec.applyTurnMove; simp [hB, hValid.turnIsWhite, hT]
      | drop d dk =>
          unfold Spec.isLegalEvasionB at hSpecQ'
          unfold Spec.applyTurnMove at hSpecQ' ⊢
          dsimp only at hSpecQ' ⊢
          simp only [FutsuuPos.toSpecPos_turn, hT, hValid.turnIsWhite] at hSpecQ' ⊢
          cases hk1 : dk.isHandKind with
          | false => simp [hk1] at hSpecQ'
          | true =>
              cases hk2 : Spec.hasHand q'.toSpecPos .white dk with
              | false => simp [hk1, hk2] at hSpecQ'
              | true =>
                  have hCnt' : q'.whiteHand.kindCount dk > 0 := by
                    unfold Spec.hasHand at hk2
                    dsimp only [Color.isBlack, FutsuuPos.toSpecPos] at hk2
                    simp only [Bool.false_eq_true, ↓reduceIte] at hk2
                    exact of_decide_eq_true hk2
                  have hCntQ : q.whiteHand.kindCount dk > 0 := by
                    by_cases hq0 : q.whiteHand.kindCount dk = 0
                    · exfalso
                      have hGeDk := (MKey.geAll_eq_true_iff _ _).mp hGe dk
                      dsimp only [andMkey] at hGeDk
                      rw [kindCount_proof_koma_and_finalize] at hGeDk
                      simp only [hk1, hq0, beq_self_eq_true, Bool.and_self, ↓reduceIte] at hGeDk
                      have hSum := sameBoard_hand_sum_eq hB.symm hSameQQ' dk
                      omega
                    · omega
                  have hHk2Q : Spec.hasHand q.toSpecPos .white dk = true := by
                    unfold Spec.hasHand
                    dsimp only [Color.isBlack, FutsuuPos.toSpecPos]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact decide_eq_true hCntQ
                  have hBSpec : q.toSpecPos.board = q'.toSpecPos.board := hB.symm
                  rw [hHk2Q, hBSpec]
    have hSpecQ : Spec.isLegalEvasionB q.toSpecPos false m = true := by
      unfold Spec.isLegalEvasionB at hSpecQ' ⊢
      rw [FutsuuPos.toSpecPos_turn, hT] at hSpecQ'
      rw [hAppEq, FutsuuPos.toSpecPos_turn, hValid.turnIsWhite]
      exact hSpecQ'
    have hLegQB : isLegalFutsuuEvasionB q m = true := by
      unfold isLegalFutsuuEvasionB; simp [hValid.turnIsWhite, hSpecQ]
    have hLegQ'B : isLegalFutsuuEvasionB q' m = true := by
      unfold isLegalFutsuuEvasionB; simp [hT, hSpecQ']
    have hEvOrig := hEv'
    unfold applyWhiteFutsuuEvasion at hEv'
    simp only [hLegQ'B, ↓reduceIte] at hEv'
    cases hAppQ' : Spec.applyTurnMove q'.toSpecPos m with
    | none => rw [hAppQ'] at hEv'; contradiction
    | some board' =>
        rw [hAppQ'] at hEv'; simp only [Option.some.injEq] at hEv'
        let p_m : FutsuuPos := {
          board := board'
          blackHand := (updateHandsOnMove .white q.blackHand q.whiteHand q.board m).1
          whiteHand := (updateHandsOnMove .white q.blackHand q.whiteHand q.board m).2
          turn := .black
        }
        have hEv : applyWhiteFutsuuEvasion q m = some p_m := by
          unfold applyWhiteFutsuuEvasion
          simp [hLegQB, hAppEq, hAppQ', p_m]
        rcases hAllEv m p_m hEv with ⟨cmk, hMaxGeCmk, hCardCmk⟩
        obtain ⟨hVP'_m, hTotQ'P'⟩ := applyWhiteFutsuuEvasion_preserve hVQ' hEvOrig
        have hP'BhEq : p'_m.blackHand = q'.blackHand := by
          rw [← hEv']
          simp only [updateHandsOnMove, Color.isBlack, Bool.false_eq_true, ↓reduceIte]
          cases m with
          | drop _ _ => rfl
          | move s d pr => dsimp only; cases q'.board d <;> rfl
        have hP'GeCmk : p'_m.blackHand.geAll cmk = true := by
          rw [hP'BhEq]
          exact geAll_trans hGe (geAll_trans hAndGeMax hMaxGeCmk)
        have hP'Turn : p'_m.turn = .black := by rw [← hEv']
        have hMateP' : IsMateForTurn p'_m :=
          hCardCmk p'_m (by rw [← hEv']) hP'Turn (sameTotalPieces_trans hTot' hTotQ'P')
            (by unfold ValidPosForTurn; simp [hP'Turn, Color.isBlack, hVP'_m]) hP'GeCmk
        unfold IsMateForTurn at hMateP'
        simpa [hP'Turn, Color.isBlack] using hMateP'

-- ============================================================================
-- 5. Futile Interposition (`無駄合`) Pruning & `NiCache` Conversion Soundness
-- ============================================================================

/-- Formal witness that empty interposition square `d` at AND-node `q` is futile (`is_futile_drop_square`):
    Black possesses a non-king board recapture `Movement.move src d promote` onto `d` whose hypothetical
    unchanged-hand post-board state `r_hyp` is already `IsMateAnd r_hyp`. -/
def FutileDropSquareWitness (q : FutsuuPos) (d : Square) : Prop :=
  q.board d = .empty ∧
  ∃ (src : Square) (sk fk : Kind) (promote : Bool),
    q.board src = .piece .black sk ∧
    sk ≠ .king ∧
    Spec.attacks q.board .black sk src d = true ∧
    ((promote = false ∧ fk = sk ∧ Spec.isBlackMovableDest d sk = true) ∨
      (promote = true ∧ sk.promote = some fk ∧
        (Spec.isBlackPromotableSq src = true ∨ Spec.isBlackPromotableSq d = true))) ∧
    Spec.isKingAttacked (moveTurnBoard q.board .black src d fk) .white = true ∧
    Spec.isKingAttacked (moveTurnBoard q.board .black src d fk) .black = false ∧
    IsMateAnd { board := moveTurnBoard q.board .black src d fk
                blackHand := q.blackHand
                whiteHand := q.whiteHand
                turn := .white }

/-- **Futile Interposition Recapture Theorem (`futile_drop_square_recapture_mate`)**:
    Whenever `FutileDropSquareWitness q d` holds, EVERY legal White drop `Movement.drop d wk`
    at `d` (`applyWhiteFutsuuEvasion q (.drop d wk) = some p_drop`) is refuted (`IsMateOr p_drop`)
    because capturing the dropped piece gives Black `+1` in hand and White `-1` in hand on the
    exact same post-capture board `moveTurnBoard q.board .black src d fk`! -/
theorem futile_drop_square_recapture_mate {q p_drop : FutsuuPos} {d : Square} {wk : Kind}
    (hValid : ValidFutsuuWhitePos q)
    (hWit : FutileDropSquareWitness q d)
    (hDropEv : applyWhiteFutsuuEvasion q (.drop d wk) = some p_drop) :
    IsMateOr p_drop := by
  rcases hWit with ⟨hEmptyD, src, sk, fk, promote, hSrcPiece, hSkNeKing, hAttacksD,
    hPromoLegal, hChecksWhite, hSafeBlack, hHypMate⟩
  unfold applyWhiteFutsuuEvasion at hDropEv
  cases hLegEv : isLegalFutsuuEvasionB q (.drop d wk) with
  | false => rw [hLegEv] at hDropEv; simp at hDropEv
  | true =>
      simp only [hLegEv, ↓reduceIte] at hDropEv
      unfold isLegalFutsuuEvasionB Spec.isLegalEvasionB Spec.applyTurnMove Spec.hasHand at hLegEv
      dsimp only [FutsuuPos.toSpecPos] at hLegEv
      rw [hValid.turnIsWhite] at hLegEv
      simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hLegEv
      have hHandWk : wk.isHandKind = true := by
        cases hk : wk.isHandKind with
        | false => simp [hk] at hLegEv
        | true => rfl
      cases hAppDrop : Spec.applyTurnMove q.toSpecPos (.drop d wk) with
      | none =>
          unfold Spec.applyTurnMove Spec.hasHand at hAppDrop
          dsimp only [FutsuuPos.toSpecPos] at hAppDrop
          rw [hValid.turnIsWhite] at hAppDrop
          simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hAppDrop
          rw [hAppDrop] at hLegEv; simp at hLegEv
      | some boardDrop =>
          rw [hAppDrop] at hDropEv
          simp only [Option.some.injEq] at hDropEv
          have hBoardDropEq : boardDrop = (fun s => if s == d then .piece .white wk else q.board s) := by
            unfold Spec.applyTurnMove Spec.hasHand at hAppDrop
            dsimp only [FutsuuPos.toSpecPos] at hAppDrop
            rw [hValid.turnIsWhite] at hAppDrop
            simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hAppDrop
            by_cases c1 : !wk.isHandKind || !decide (q.whiteHand.kindCount wk > 0)
            · simp [c1] at hAppDrop
            · simp only [c1, Bool.false_eq_true, ↓reduceIte, hEmptyD, bne_self_eq_false] at hAppDrop
              by_cases c2 : !Spec.isMovableDest .white d wk
              · simp [c2] at hAppDrop
              · simp only [c2, Bool.false_eq_true, ↓reduceIte] at hAppDrop
                by_cases c3 : (wk == .pawn) && Spec.colHasPawn q.board .white d.col
                · simp [c3] at hAppDrop
                · simp only [c3, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAppDrop
                  exact hAppDrop.symm
          have hSrcNeD : src ≠ d := by
            intro heq; rw [heq, hEmptyD] at hSrcPiece; cases hSrcPiece
          have hAttDrop : Spec.attacks boardDrop .black sk src d = true := by
            have hAttOrig := hAttacksD
            rw [attacks_eq_power_and_clear, Bool.and_eq_true, List.all_eq_true] at hAttOrig ⊢
            refine ⟨hAttOrig.1, ?_⟩
            intro m hm
            cases hbm : betweenPred src d m
            · simp
            · simp only [Bool.not_true, Bool.false_or]
              have hmNeD : m ≠ d := (ne_endpoints_of_betweenPred hbm).2
              rw [hBoardDropEq]
              simp only [beq_false_of_ne hmNeD, Bool.false_eq_true, ↓reduceIte]
              have horig := hAttOrig.2 m hm
              simpa [hbm] using horig
          have hMoveBoardEq :
              moveTurnBoard boardDrop .black src d fk =
                moveTurnBoard q.board .black src d fk := by
            funext s
            unfold moveTurnBoard
            rw [hBoardDropEq]
            by_cases hd : s == d
            · simp [hd]
            · simp [hd]
          have hAppRecap : Spec.applyBlackMove p_drop.toSpecPos (.move src d promote) =
              some (moveTurnBoard q.board .black src d fk) := by
            rw [← hDropEv]
            unfold Spec.applyBlackMove
            dsimp only [FutsuuPos.toSpecPos]
            have hSrcOnDrop : boardDrop src = .piece .black sk := by
              rw [hBoardDropEq]; simp [beq_false_of_ne hSrcNeD, hSrcPiece]
            have hDstOnDrop : boardDrop d = .piece .white wk := by
              rw [hBoardDropEq]; simp
            rw [hSrcOnDrop, hDstOnDrop]
            dsimp only
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAttDrop]
            rcases hPromoLegal with ⟨hPrF, hFkEq, hMov⟩ | ⟨hPrT, hPrSome, hZone⟩
            · rw [hPrF]
              subst fk
              simp only [Bool.false_eq_true, ↓reduceIte, hMov, Bool.not_true, Option.some.injEq]
              exact hMoveBoardEq
            · rw [hPrT, hPrSome]
              have hZB : (Spec.isBlackPromotableSq src || Spec.isBlackPromotableSq d) = true := by
                rcases hZone with hz1 | hz2
                · simp [hz1]
                · simp [hz2]
              simp only [↓reduceIte, hZB, Option.some.injEq]
              exact hMoveBoardEq
          have hLegRecap : isLegalFutsuuCheckB p_drop (.move src d promote) = true := by
            unfold isLegalFutsuuCheckB Spec.isLegalCheckB isUchifuzumeB
            rw [hAppRecap, ← hDropEv]
            simp [hChecksWhite, hSafeBlack]
          let r_real : FutsuuPos := {
            board := moveTurnBoard q.board .black src d fk
            blackHand := (updateHandsOnMove .black p_drop.blackHand p_drop.whiteHand p_drop.board
                            (.move src d promote)).1
            whiteHand := (updateHandsOnMove .black p_drop.blackHand p_drop.whiteHand p_drop.board
                            (.move src d promote)).2
            turn := .white
          }
          have hStepRecap : applyBlackFutsuuCheck p_drop (.move src d promote) = some r_real := by
            unfold applyBlackFutsuuCheck
            simp [hLegRecap, hAppRecap, r_real]
          let r_hyp : FutsuuPos := {
            board := moveTurnBoard q.board .black src d fk
            blackHand := q.blackHand
            whiteHand := q.whiteHand
            turn := .white
          }
          have hfkNeKing : fk ≠ .king := by
            rcases hPromoLegal with ⟨_, hfk, _⟩ | ⟨_, hpr, _⟩
            · rw [hfk]; exact hSkNeKing
            · cases sk <;> simp [Kind.promote] at hpr <;> subst hpr <;> decide
          have hVRHyp : ValidFutsuuWhitePos r_hyp := by
            rcases hValid.whiteKingExists with ⟨wksq, hwksqAt, hwksqUniq⟩
            have hWksqNeD : wksq ≠ d := by intro heq; rw [heq, hEmptyD] at hwksqAt; cases hwksqAt
            have hWksqNeSrc : wksq ≠ src := by intro heq; rw [heq, hSrcPiece] at hwksqAt; cases hwksqAt
            refine {
              turnIsWhite := rfl
              whiteKingExists := ⟨wksq, by
                dsimp only [r_hyp]; unfold moveTurnBoard
                simp [beq_false_of_ne hWksqNeD, beq_false_of_ne hWksqNeSrc, hwksqAt],
                fun sq hsq => by
                  dsimp only [r_hyp] at hsq; unfold moveTurnBoard at hsq
                  by_cases hd : sq == d
                  · simp [hd] at hsq
                  · by_cases hs : sq == src
                    · simp [hd, hs] at hsq
                    · simp only [hd, hs, Bool.false_eq_true, ↓reduceIte] at hsq
                      exact hwksqUniq sq hsq⟩
              blackKingUnique := fun s1 s2 h1 h2 => by
                dsimp only [r_hyp] at h1 h2; unfold moveTurnBoard at h1 h2
                by_cases hd1 : s1 == d
                · simp [hd1, hfkNeKing] at h1
                · by_cases hs1 : s1 == src
                  · simp [hd1, hs1] at h1
                  · by_cases hd2 : s2 == d
                    · simp [hd2, hfkNeKing] at h2
                    · by_cases hs2 : s2 == src
                      · simp [hd2, hs2] at h2
                      · simp only [hd1, hs1, hd2, hs2, Bool.false_eq_true, ↓reduceIte] at h1 h2
                        exact hValid.blackKingUnique s1 s2 h1 h2
              whiteInCheck := hChecksWhite
              blackNotInCheck := hSafeBlack
            }
          have hBhGe : r_real.blackHand.geAll r_hyp.blackHand = true := by
            rw [MKey.geAll_eq_true_iff]
            intro k
            dsimp only [r_real, r_hyp]
            rw [← hDropEv]
            simp only [updateHandsOnMove, Color.isBlack, Bool.false_eq_true, ↓reduceIte]
            rw [hBoardDropEq]; simp only [beq_self_eq_true, ↓reduceIte]
            rw [Kind.maybe_unpromote_of_isHandKind hHandWk, kindCount_incKind_eq]
            by_cases hkeq : k = wk
            · subst hkeq; split <;> omega
            · simp [hkeq]
          have hWhGe : r_hyp.whiteHand.geAll r_real.whiteHand = true := by
            rw [MKey.geAll_eq_true_iff]
            intro k
            dsimp only [r_real, r_hyp]
            rw [← hDropEv]
            simp only [updateHandsOnMove, Color.isBlack, Bool.false_eq_true, ↓reduceIte]
            rw [hBoardDropEq]; simp only [beq_self_eq_true, ↓reduceIte]
            rw [kindCount_decKind_eq]
            by_cases hkeq : k = wk
            · subst hkeq; split <;> omega
            · simp [hkeq]
          have hMateReal : IsMateAnd r_real :=
            mate_two_sided_monotone.2 r_hyp hHypMate r_real hVRHyp rfl rfl hBhGe hWhGe
          exact IsMateOr.step _ r_real hStepRecap hMateReal

/-- **Futile-Drop AND-Node Card Soundness (`futile_drop_and_card_sound`)**:
    When every legal evasion of `q` is either directly refuted (`IsMateOr`) or is a drop onto a
    square `d` with `FutileDropSquareWitness q d`, `pmk := Generated.futile_drop_proof_koma q.blackHand`
    satisfies `q.blackHand.geAll pmk = true` AND `ValidProofCard root q.board .white pmk`. -/
theorem futile_drop_and_card_sound {root q : FutsuuPos}
    (hTot : SameTotalPieces root q)
    (hValid : ValidFutsuuWhitePos q)
    (hCovered : ∀ m p', applyWhiteFutsuuEvasion q m = some p' →
      IsMateOr p' ∨ ∃ d wk, m = .drop d wk ∧ FutileDropSquareWitness q d) :
    let pmk := Generated.futile_drop_proof_koma q.blackHand
    q.blackHand.geAll pmk = true ∧ ValidProofCard root q.board .white pmk := by
  intro pmk
  have hMateQ : IsMateAnd q := by
    refine IsMateAnd.step (fun m p' hEv => ?_)
    rcases hCovered m p' hEv with hM | ⟨d, wk, rfl, hWit⟩
    · exact hM
    · exact futile_drop_square_recapture_mate hValid hWit hEv
  refine ⟨geAll_refl q.blackHand, ?_⟩
  intro q' hB hT hTot' _ hGe
  have hSameQQ' : SameTotalPieces q q' := sameTotalPieces_trans (sameTotalPieces_symm hTot) hTot'
  have hMForQ : IsMateForTurn q := by
    unfold IsMateForTurn; simp [hValid.turnIsWhite, Color.isBlack, hMateQ]
  have hVQ : ValidPosForTurn q := by
    unfold ValidPosForTurn; simp [hValid.turnIsWhite, Color.isBlack, hValid]
  exact mate_one_sided_monotone_of_sameTotal hSameQQ' hB (hT.trans hValid.turnIsWhite.symm)
    hVQ hGe hMForQ

/-- **`NiCache` 2-Sided to 1-Sided `TBase` Conversion Soundness (`proof_tbase_mkey_sound`)**. -/
theorem proof_tbase_mkey_sound {root pos : FutsuuPos} {attMin defMax : MKey}
    (hTot : SameTotalPieces root pos)
    (hNi : ValidNiProof root pos.board pos.turn attMin defMax)
    (hAttHit : pos.blackHand.geAll attMin = true)
    (hDefHit : defMax.geAll pos.whiteHand = true) :
    let tbMkey := Generated.proof_tbase_mkey_kernel attMin defMax pos.blackHand pos.whiteHand
    pos.blackHand.geAll tbMkey = true ∧ ValidProofCard root pos.board pos.turn tbMkey := by
  intro tbMkey
  have hAttAll := (MKey.geAll_eq_true_iff _ _).mp hAttHit
  have hDefAll := (MKey.geAll_eq_true_iff _ _).mp hDefHit
  refine ⟨?_, ?_⟩
  · rw [MKey.geAll_eq_true_iff]
    intro k
    dsimp only [tbMkey]
    rw [kindCount_proof_tbase_mkey_kernel]
    cases hk : k.isHandKind
    · simp
    · simp only [↓reduceIte]
      have := hAttAll k; have := hDefAll k
      split <;> omega
  · intro x hB hT hTotX hVX hGe
    have hGeAll := (MKey.geAll_eq_true_iff _ _).mp hGe
    have hSamePosX : SameTotalPieces pos x := sameTotalPieces_trans (sameTotalPieces_symm hTot) hTotX
    refine hNi x hB hT hTotX hVX ?_ ?_
    · rw [MKey.geAll_eq_true_iff]
      intro k
      cases hk : k.isHandKind
      · simp [MKey.kindCount_non_hand hk]
      · have h1 := hGeAll k
        dsimp only [tbMkey] at h1
        rw [kindCount_proof_tbase_mkey_kernel] at h1
        simp only [hk, ↓reduceIte] at h1
        split at h1 <;> omega
    · rw [MKey.geAll_eq_true_iff]
      intro k
      cases hk : k.isHandKind
      · simp [MKey.kindCount_non_hand hk]
      · have h1 := hGeAll k
        dsimp only [tbMkey] at h1
        rw [kindCount_proof_tbase_mkey_kernel] at h1
        simp only [hk, ↓reduceIte] at h1
        have hSum := sameBoard_hand_sum_eq hB.symm hSamePosX k
        split at h1 <;> omega

-- ============================================================================
-- 6. Disproof-Hand (`NoMate` / `FUDUMI`) & Coinductive Cycle Soundness
-- ============================================================================

/-- **Checkless OR-Leaf Disproof Soundness (`disproof_koma_leaf_sound`)**. -/
theorem disproof_koma_leaf_sound {root p : FutsuuPos}
    (_hTot : SameTotalPieces root p)
    (hValid : ValidFutsuuBlackPos p)
    (hNoChecks : ∀ m q, applyBlackFutsuuCheck p m ≠ some q) :
    let dmk := Generated.disproof_koma_leaf_pos p.toPosAux p.blackHand p.whiteHand
    DisproofSandwich p dmk ∧ ValidDisproofCard root p.board .black dmk := by
  intro dmk
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [MKey.geAll_eq_true_iff]
    intro k
    dsimp only [dmk]
    rw [kindCount_disproof_koma_leaf_pos]
    cases hk : k.isHandKind
    · simp [MKey.kindCount_non_hand hk]
    · simp only [↓reduceIte]
      split <;> omega
  · intro k
    dsimp only [dmk]
    rw [kindCount_disproof_koma_leaf_pos]
    cases hk : k.isHandKind
    · simp [MKey.kindCount_non_hand hk]
    · simp only [↓reduceIte]
      split <;> omega
  · intro p' hB hT _ _ hLe hMate
    unfold IsMateForTurn at hMate
    rw [hT] at hMate; dsimp only [Color.isBlack, ↓reduceIte] at hMate
    rcases (isMateOr_iff p').mp hMate with ⟨m, q', hStep', _⟩
    have hLeg' : IsLegalFutsuuCheck p' m :=
      (applyBlackFutsuuCheck_isSome_iff p' m).mp (by simp [hStep'])
    -- Show `m` would also be a legal futsuu check in `p`!
    cases m with
    | move s d pr =>
        unfold IsLegalFutsuuCheck isLegalFutsuuCheckB isUchifuzumeB at hLeg'
        simp only [Bool.and_eq_true, Bool.not_false, Bool.and_true] at hLeg'
        have hSpecP : Spec.isLegalCheckB p.toSpecPos (.move s d pr) = true := by
          rw [isLegalCheckB_move_congr (p1 := p.toSpecPos) (p2 := p'.toSpecPos) (by simp [hB])]
          exact hLeg'.2
        have hLegP : IsLegalFutsuuCheck p (.move s d pr) := by
          unfold IsLegalFutsuuCheck isLegalFutsuuCheckB isUchifuzumeB
          simp [hValid.turnIsBlack, hSpecP]
        have hSome := (applyBlackFutsuuCheck_isSome_iff p _).mpr hLegP
        cases hApp : applyBlackFutsuuCheck p (.move s d pr) with
        | none => rw [hApp] at hSome; contradiction
        | some q => exact hNoChecks _ q hApp
    | drop d dk =>
        have hCanDrop : Generated.can_drop_check_kind p.toPosAux dk = true :=
          can_drop_check_kind_complete hValid hB.symm hLeg'
        unfold IsLegalFutsuuCheck isLegalFutsuuCheckB at hLeg'
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLeg'
        rcases hLeg' with ⟨⟨_, hSpecP'⟩, hNoUchi'⟩
        have hHandDk : dk.isHandKind = true ∧ p'.blackHand.kindCount dk > 0 := by
          unfold Spec.isLegalCheckB Spec.applyBlackMove at hSpecP'
          dsimp only [FutsuuPos.toSpecPos] at hSpecP'
          cases hk1 : dk.isHandKind with
          | false => simp [hk1] at hSpecP'
          | true =>
              cases hk2 : decide (p'.blackHand.kindCount dk > 0) with
              | false => simp [hk1, hk2] at hSpecP'
              | true => exact ⟨rfl, of_decide_eq_true hk2⟩
        -- Since `can_drop_check_kind p.toPosAux dk = true` and `dmk.kindCount dk ≥ p'.blackHand.kindCount dk > 0`,
        -- we cannot have `p.blackHand.kindCount dk = 0`!
        have hpCnt : p.blackHand.kindCount dk > 0 := by
          by_cases hp0 : p.blackHand.kindCount dk = 0
          · exfalso
            have hLeDk := (MKey.geAll_eq_true_iff _ _).mp hLe dk
            dsimp only [dmk] at hLeDk
            rw [kindCount_disproof_koma_leaf_pos] at hLeDk
            simp only [hHandDk.1, ↓reduceIte, hp0, bne_self_eq_false, hCanDrop, Bool.not_true,
              Bool.and_false, Bool.or_self, Bool.false_eq_true] at hLeDk
            omega
          · omega
        have hSpecP : Spec.isLegalCheckB p.toSpecPos (.drop d dk) = true := by
          rw [isLegalCheckB_drop_congr (p1 := p.toSpecPos) (p2 := p'.toSpecPos) (by simp [hB]) d dk
              (by dsimp [FutsuuPos.toSpecPos]; simp [hpCnt, hHandDk.2])]
          exact hSpecP'
        have hNoUchiP : isUchifuzumeB p (.drop d dk) = false := by
          cases dk with
          | pawn =>
              obtain ⟨hEmp, hWC, hBS⟩ := pawn_drop_legal_unpack hSpecP
              obtain ⟨_, hEqU⟩ := uchifuzume_kernel_eq_and_board_only hValid hB.symm hEmp hWC hBS
              rwa [hEqU]
          | _ => rfl
        have hLegP : IsLegalFutsuuCheck p (.drop d dk) := by
          unfold IsLegalFutsuuCheck isLegalFutsuuCheckB
          simp [hValid.turnIsBlack, hSpecP, hNoUchiP]
        have hSome := (applyBlackFutsuuCheck_isSome_iff p _).mpr hLegP
        cases hApp : applyBlackFutsuuCheck p (.drop d dk) with
        | none => rw [hApp] at hSome; contradiction
        | some q => exact hNoChecks _ q hApp

/-- **OR-Node Disproof-Hand Propagation Soundness (`disproof_koma_or_sound`)**. -/
theorem disproof_koma_or_sound {root p : FutsuuPos} {minUnits : MKey}
    (_hTot : SameTotalPieces root p)
    (hValid : ValidFutsuuBlackPos p)
    (hMinSandwich : DisproofSandwich p minUnits)
    (hAllChk : ∀ m q_m, applyBlackFutsuuCheck p m = some q_m →
      ∃ cmk isDrop dropKind hasCap capKind,
        MoveMatchesHints p.board .white m isDrop dropKind hasCap capKind ∧
        DisproofSandwich q_m cmk ∧
        ValidDisproofCard root q_m.board .white cmk ∧
        (Generated.disproof_koma_or_unit cmk isDrop dropKind hasCap capKind).geAll minUnits = true) :
    let orDmk := Generated.disproof_koma_or_finalize minUnits p.blackHand
    DisproofSandwich p orDmk ∧ ValidDisproofCard root p.board .black orDmk := by
  intro orDmk
  have hMinGe := (MKey.geAll_eq_true_iff _ _).mp hMinSandwich.1
  have hMinUb := hMinSandwich.2
  have hMinGeOr : minUnits.geAll orDmk = true := by
    rw [MKey.geAll_eq_true_iff]
    intro k
    dsimp only [orDmk]; rw [kindCount_disproof_koma_or_finalize]
    split <;> omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [MKey.geAll_eq_true_iff]
    intro k
    dsimp only [orDmk]; rw [kindCount_disproof_koma_or_finalize]
    have := hMinGe k
    split
    · next h0 => rw [eq_of_beq h0]; omega
    · exact this
  · intro k
    dsimp only [orDmk]; rw [kindCount_disproof_koma_or_finalize]
    have := hMinUb k
    split <;> omega
  · intro p' hB hT hTot' hVP' hLe hMate'
    unfold IsMateForTurn at hMate'
    rw [hT] at hMate'; dsimp only [Color.isBlack, ↓reduceIte] at hMate'
    unfold ValidPosForTurn at hVP'
    rw [hT] at hVP'; dsimp only [Color.isBlack, ↓reduceIte] at hVP'
    rcases (isMateOr_iff p').mp hMate' with ⟨m, q', hStep', hMateQ'⟩
    have hLeg' : IsLegalFutsuuCheck p' m :=
      (applyBlackFutsuuCheck_isSome_iff p' m).mp (by simp [hStep'])
    unfold IsLegalFutsuuCheck isLegalFutsuuCheckB at hLeg'
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLeg'
    rcases hLeg' with ⟨⟨_, hSpec'⟩, hNoUchi'⟩
    -- Show `m` is also a legal futsuu check in `p`!
    have hAppEq : Spec.applyBlackMove p.toSpecPos m = Spec.applyBlackMove p'.toSpecPos m := by
      cases m with
      | move s d pr => unfold Spec.applyBlackMove; simp [hB]
      | drop d dk =>
          unfold Spec.isLegalCheckB at hSpec'
          unfold Spec.applyBlackMove at hSpec' ⊢
          dsimp only at hSpec' ⊢
          cases hk1 : dk.isHandKind with
          | false => simp [hk1] at hSpec'
          | true =>
              cases hk2 : p'.toSpecPos.blackHand dk with
              | false => simp [hk1, hk2] at hSpec'
              | true =>
                  have hCntP' : p'.blackHand.kindCount dk > 0 := by
                    dsimp only [FutsuuPos.toSpecPos] at hk2
                    exact of_decide_eq_true hk2
                  have hpCnt : p.blackHand.kindCount dk > 0 := by
                    by_cases hp0 : p.blackHand.kindCount dk = 0
                    · exfalso
                      have hLeDk := (MKey.geAll_eq_true_iff _ _).mp hLe dk
                      dsimp only [orDmk] at hLeDk
                      rw [kindCount_disproof_koma_or_finalize] at hLeDk
                      simp [hp0] at hLeDk
                      omega
                    · omega
                  have hHk2P : p.toSpecPos.blackHand dk = true := by
                    dsimp only [FutsuuPos.toSpecPos]
                    exact decide_eq_true hpCnt
                  have hBSpec : p.toSpecPos.board = p'.toSpecPos.board := hB.symm
                  rw [hHk2P, hBSpec]
    have hSpecP : Spec.isLegalCheckB p.toSpecPos m = true := by
      unfold Spec.isLegalCheckB at hSpec' ⊢; rwa [hAppEq]
    have hNoUchiP : isUchifuzumeB p m = false := by
      cases m with
      | move _ _ _ => rfl
      | drop d dk =>
          cases dk with
          | pawn =>
              obtain ⟨hEmp, hWC, hBS⟩ := pawn_drop_legal_unpack hSpecP
              obtain ⟨_, hEqU⟩ := uchifuzume_kernel_eq_and_board_only hValid hB.symm hEmp hWC hBS
              rwa [hEqU]
          | _ => rfl
    have hLegPB : isLegalFutsuuCheckB p m = true := by
      unfold isLegalFutsuuCheckB; simp [hValid.turnIsBlack, hSpecP, hNoUchiP]
    have hLegP'B : isLegalFutsuuCheckB p' m = true := by
      unfold isLegalFutsuuCheckB; simp [hT, hSpec', hNoUchi']
    have hStepOrig := hStep'
    unfold applyBlackFutsuuCheck at hStep'
    simp only [hLegP'B, ↓reduceIte] at hStep'
    cases hAppP' : Spec.applyBlackMove p'.toSpecPos m with
    | none => rw [hAppP'] at hStep'; contradiction
    | some board' =>
        rw [hAppP'] at hStep'; simp only [Option.some.injEq] at hStep'
        let q_m : FutsuuPos := {
          board := board'
          blackHand := (updateHandsOnMove .black p.blackHand p.whiteHand p.board m).1
          whiteHand := (updateHandsOnMove .black p.blackHand p.whiteHand p.board m).2
          turn := .white
        }
        have hStepP : applyBlackFutsuuCheck p m = some q_m := by
          unfold applyBlackFutsuuCheck; simp [hLegPB, hAppEq, hAppP', q_m]
        rcases hAllChk m q_m hStepP with
          ⟨cmk, isDrop, dropKind, hasCap, capKind, hHints, hSandC, hCardC, hUnitGeMin⟩
        obtain ⟨hVQ', hTotP'Q'⟩ := applyBlackFutsuuCheck_preserve hVP' hStepOrig
        have hP'LeUnit : (Generated.disproof_koma_or_unit cmk isDrop dropKind hasCap capKind).geAll
            p'.blackHand = true :=
          geAll_trans hUnitGeMin (geAll_trans hMinGeOr hLe)
        have hCmkGeQ' : cmk.geAll q'.blackHand = true := by
          rw [MKey.geAll_eq_true_iff]
          intro k
          have hUK := (MKey.geAll_eq_true_iff _ _).mp hP'LeUnit k
          have hCGeQm := (MKey.geAll_eq_true_iff _ _).mp hSandC.1 k
          unfold Generated.disproof_koma_or_unit at hUK
          rw [← hStep']
          cases m with
          | drop d dk =>
              rcases hHints with ⟨hIsD, hDropK, _⟩
              subst isDrop; subst dropKind
              simp only [↓reduceIte, kindCount_incKind_eq] at hUK
              simp only [updateHandsOnMove, Color.isBlack, ↓reduceIte, kindCount_decKind_eq]
              by_cases hkeq : k = dk
              · subst hkeq; split at hUK <;> split <;> omega
              · simp only [hkeq, false_and, ↓reduceIte] at hUK ⊢; exact hUK
          | move s d pr =>
              unfold MoveMatchesHints at hHints
              rcases hHints with ⟨hIsD, hCapSpec⟩
              subst isDrop
              simp only [Bool.false_eq_true, ↓reduceIte] at hUK
              simp only [updateHandsOnMove, Color.isBlack, ↓reduceIte]
              rw [hB]
              cases hCell : p.board d with
              | empty | stone =>
                  rw [hCell] at hCapSpec
                  simp [hCapSpec] at hUK
                  exact hUK
              | piece cd ck =>
                  rw [hCell] at hCapSpec
                  rcases hCapSpec with ⟨hCd, hHasC, hCapK⟩
                  subst cd; subst hasCap; subst capKind
                  simp only [↓reduceIte, kindCount_decKind_eq] at hUK
                  dsimp only [q_m] at hCGeQm
                  simp only [updateHandsOnMove, Color.isBlack, ↓reduceIte, hCell, kindCount_incKind_eq] at hCGeQm
                  rw [kindCount_incKind_eq]
                  by_cases hkeq : k = ck.maybe_unpromote
                  · subst hkeq
                    cases hb : ck.maybe_unpromote.isHandKind <;>
                      simp only [hb, Bool.false_eq_true, and_self, and_false, ↓reduceIte] at hUK hCGeQm ⊢ <;>
                      omega
                  · simp only [hkeq, false_and, ↓reduceIte] at hUK ⊢
                    exact hUK
        have hQ'Turn : q'.turn = .white := by rw [← hStep']
        have hNotMateQ' := hCardC q' (by rw [← hStep']) hQ'Turn
          (sameTotalPieces_trans hTot' hTotP'Q')
          (by unfold ValidPosForTurn; simp [hQ'Turn, Color.isBlack, hVQ']) hCmkGeQ'
        unfold IsMateForTurn at hNotMateQ'
        simp only [hQ'Turn, Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hNotMateQ'
        exact hNotMateQ' hMateQ'

/-- **AND-Node Disproof-Hand Propagation Soundness (`disproof_koma_and_sound`)**. -/
theorem disproof_koma_and_sound {root q p_0 : FutsuuPos} {m : Movement}
    {cmk : MKey} {isDrop : Bool} {dropKind : Kind} {hasCap : Bool} {capKind : Kind}
    (hTot : SameTotalPieces root q)
    (hValid : ValidFutsuuWhitePos q)
    (hStep : applyWhiteFutsuuEvasion q m = some p_0)
    (hHints : MoveMatchesHints q.board .black m isDrop dropKind hasCap capKind)
    (hSandC : DisproofSandwich p_0 cmk)
    (hCardC : ValidDisproofCard root p_0.board .black cmk) :
    let andDmk := Generated.disproof_koma_and_mkey q.whiteHand q.blackHand cmk isDrop dropKind hasCap capKind
    DisproofSandwich q andDmk ∧ ValidDisproofCard root q.board .white andDmk := by
  intro andDmk
  have hLegQ : IsLegalFutsuuEvasion q m :=
    (applyWhiteFutsuuEvasion_isSome_iff q m).mp (by simp [hStep])
  unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB at hLegQ
  rw [Bool.and_eq_true] at hLegQ
  rcases hLegQ with ⟨_, hSpecQ⟩
  unfold applyWhiteFutsuuEvasion at hStep
  have hLegQB : isLegalFutsuuEvasionB q m = true := by
    unfold isLegalFutsuuEvasionB; simp [hValid.turnIsWhite, hSpecQ]
  rw [hLegQB] at hStep; simp only [↓reduceIte] at hStep
  cases hAppQ : Spec.applyTurnMove q.toSpecPos m with
  | none => rw [hAppQ] at hStep; contradiction
  | some board' =>
      rw [hAppQ] at hStep; simp only [Option.some.injEq] at hStep
      have hCGeP0 := (MKey.geAll_eq_true_iff _ _).mp hSandC.1
      have hCUbP0 := hSandC.2
      have hCGeAnd : cmk.geAll andDmk = true := by
        rw [MKey.geAll_eq_true_iff]
        intro k
        dsimp only [andDmk]; unfold Generated.disproof_koma_and_mkey
        cases isDrop
        · cases hasCap
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split
            · rw [kindCount_decKind_eq]
              by_cases hkeq : k = capKind.maybe_unpromote
              · subst hkeq; split <;> omega
              · simp [hkeq]
            · omega
        · simp only [↓reduceIte]
          split
          · rw [kindCount_decKind_eq]
            by_cases hkeq : k = dropKind
            · subst hkeq; split <;> omega
            · simp [hkeq]
          · omega
      have hP0BhEq : p_0.blackHand = q.blackHand := by
        rw [← hStep]
        simp only [updateHandsOnMove, Color.isBlack, Bool.false_eq_true, ↓reduceIte]
        cases m with
        | drop _ _ => rfl
        | move s d pr => dsimp only; cases q.board d <;> rfl
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [MKey.geAll_eq_true_iff]
        intro k
        have hCK := hCGeP0 k; rw [hP0BhEq] at hCK
        have hCUbK := hCUbP0 k; rw [hP0BhEq] at hCUbK
        dsimp only [andDmk]; unfold Generated.disproof_koma_and_mkey
        cases m with
        | drop d dk =>
            rcases hHints with ⟨hIsD, hDropK, _⟩
            subst isDrop; subst dropKind
            have hWhPos : q.whiteHand.kindCount dk > 0 := by
              unfold Spec.applyTurnMove Spec.hasHand at hAppQ
              dsimp only [FutsuuPos.toSpecPos] at hAppQ
              rw [hValid.turnIsWhite] at hAppQ
              simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hAppQ
              cases hk1 : dk.isHandKind with
              | false => simp [hk1] at hAppQ
              | true =>
                  cases hk2 : decide (q.whiteHand.kindCount dk > 0) with
                  | false => simp [hk1, hk2] at hAppQ
                  | true => exact of_decide_eq_true hk2
            simp only [↓reduceIte]
            cases hEqSum : (q.whiteHand.kindCount dk + q.blackHand.kindCount dk == cmk.kindCount dk) with
            | true =>
                simp only [↓reduceIte, kindCount_decKind_eq]
                have hEqN := eq_of_beq hEqSum
                by_cases hkeq : k = dk
                · subst hkeq; split <;> omega
                · simp [hkeq, hCK]
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact hCK
        | move s d pr =>
            unfold MoveMatchesHints at hHints
            rcases hHints with ⟨hIsD, hCapSpec⟩
            subst isDrop
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hCell : q.board d with
            | empty | stone =>
                rw [hCell] at hCapSpec; simp [hCapSpec]; exact hCK
            | piece cd ck =>
                rw [hCell] at hCapSpec
                rcases hCapSpec with ⟨hCd, hHasC, hCapK⟩
                subst cd; subst hasCap; subst capKind
                simp only [↓reduceIte]
                cases hEqSum : (q.whiteHand.kindCount ck.maybe_unpromote +
                    q.blackHand.kindCount ck.maybe_unpromote + 1 ==
                    cmk.kindCount ck.maybe_unpromote) with
                | true =>
                    simp only [↓reduceIte, kindCount_decKind_eq]
                    have hEqN := eq_of_beq hEqSum
                    by_cases hkeq : k = ck.maybe_unpromote
                    · subst hkeq; split <;> omega
                    · simp [hkeq, hCK]
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact hCK
      · intro k
        have hCUbK := hCUbP0 k; rw [hP0BhEq] at hCUbK
        dsimp only [andDmk]; unfold Generated.disproof_koma_and_mkey
        cases m with
        | drop d dk =>
            rcases hHints with ⟨hIsD, hDropK, _⟩
            subst isDrop; subst dropKind
            simp only [↓reduceIte]
            rw [← hStep] at hCUbK
            simp only [updateHandsOnMove, Color.isBlack, Bool.false_eq_true, ↓reduceIte, kindCount_decKind_eq] at hCUbK
            have hHandDk : dk.isHandKind = true := by
              unfold Spec.applyTurnMove at hAppQ
              dsimp only [FutsuuPos.toSpecPos] at hAppQ
              cases hk1 : dk.isHandKind with
              | false => simp [hk1] at hAppQ
              | true => rfl
            cases hEqSum : (q.whiteHand.kindCount dk + q.blackHand.kindCount dk == cmk.kindCount dk) with
            | true =>
                simp only [↓reduceIte, kindCount_decKind_eq]
                by_cases hkeq : k = dk
                · subst hkeq
                  simp only [hHandDk, and_self, ↓reduceIte] at hCUbK ⊢
                  omega
                · simp only [hkeq, false_and, ↓reduceIte] at hCUbK ⊢
                  exact hCUbK
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                by_cases hkeq : k = dk
                · subst hkeq
                  simp only [hHandDk, and_self, ↓reduceIte] at hCUbK
                  omega
                · simp only [hkeq, false_and, ↓reduceIte] at hCUbK
                  exact hCUbK
        | move s d pr =>
            unfold MoveMatchesHints at hHints
            rcases hHints with ⟨hIsD, hCapSpec⟩
            subst isDrop
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← hStep] at hCUbK
            simp only [updateHandsOnMove, Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hCUbK
            cases hCell : q.board d with
            | empty | stone =>
                rw [hCell] at hCapSpec hCUbK
                simp [hCapSpec]; exact hCUbK
            | piece cd ck =>
                rw [hCell] at hCapSpec hCUbK
                rcases hCapSpec with ⟨hCd, hHasC, hCapK⟩
                subst cd; subst hasCap; subst capKind
                simp only [↓reduceIte]
                rw [kindCount_incKind_eq] at hCUbK
                cases hEqSum : (q.whiteHand.kindCount ck.maybe_unpromote +
                    q.blackHand.kindCount ck.maybe_unpromote + 1 ==
                    cmk.kindCount ck.maybe_unpromote) with
                | true =>
                    simp only [↓reduceIte, kindCount_decKind_eq]
                    have hEqN := eq_of_beq hEqSum
                    by_cases hkEq : k = ck.maybe_unpromote
                    · subst hkEq
                      have hckNeKing : ck ≠ .king := by
                        rcases unpack_applyTurnMove_move q.toSpecPos s d pr board' hAppQ with
                          ⟨sk, _, hSrc, _, hAtt, _, _⟩
                        have hVE := validFutsuuWhitePos_toValidEvasionPos hValid
                        intro rfl
                        have hPre := no_pre_attack_opp_king (pos := ⟨q.toSpecPos⟩) hVE
                          (by dsimp only [PositionAux.spec, PositionAux.turn, FutsuuPos.toSpecPos]; rw [hValid.turnIsWhite]; exact hCell)
                          hSrc
                        dsimp only [PositionAux.spec, PositionAux.turn, FutsuuPos.toSpecPos] at hPre
                        dsimp only [FutsuuPos.toSpecPos] at hAtt
                        rw [hPre] at hAtt; contradiction
                      have hBaseH := Kind.maybe_unpromote_isHandKind ck hckNeKing
                      simp only [hBaseH, and_self, ↓reduceIte]
                      omega
                    · simp only [hkEq, false_and, ↓reduceIte] at hCUbK ⊢
                      exact hCUbK
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    by_cases hkEq : k = ck.maybe_unpromote
                    · subst hkEq
                      split at hCUbK
                      · have hNeN : q.whiteHand.kindCount ck.maybe_unpromote +
                            q.blackHand.kindCount ck.maybe_unpromote + 1 ≠
                            cmk.kindCount ck.maybe_unpromote := ne_of_beq_false hEqSum
                        omega
                      · exact hCUbK
                    · simp only [hkEq, false_and, ↓reduceIte] at hCUbK
                      exact hCUbK
      · intro q' hB hT hTot' hVQ' hLe hMate'
        unfold IsMateForTurn at hMate'
        rw [hT] at hMate'; dsimp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hMate'
        unfold ValidPosForTurn at hVQ'
        rw [hT] at hVQ'; dsimp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hVQ'
        have hSameQQ' : SameTotalPieces q q' := sameTotalPieces_trans (sameTotalPieces_symm hTot) hTot'
        have hAppEq' : Spec.applyTurnMove q'.toSpecPos m = some board' := by
          cases m with
          | move s d pr =>
              unfold Spec.applyTurnMove at hAppQ ⊢
              simpa [hB, hT, hValid.turnIsWhite] using hAppQ
          | drop d dk =>
              rcases hHints with ⟨hIsD, hDropK, _⟩
              subst isDrop; subst dropKind
              unfold Spec.applyTurnMove at hAppQ ⊢
              dsimp only at hAppQ ⊢
              simp only [FutsuuPos.toSpecPos_turn, hValid.turnIsWhite, hT] at hAppQ ⊢
              cases hk1 : dk.isHandKind with
              | false => simp [hk1] at hAppQ
              | true =>
                  cases hk2 : Spec.hasHand q.toSpecPos .white dk with
                  | false => simp [hk1, hk2] at hAppQ
                  | true =>
                      have hCntQ : q.whiteHand.kindCount dk > 0 := by
                        unfold Spec.hasHand at hk2
                        dsimp only [Color.isBlack, FutsuuPos.toSpecPos] at hk2
                        simp only [Bool.false_eq_true, ↓reduceIte] at hk2
                        exact of_decide_eq_true hk2
                      have hCUbDk := hCUbP0 dk
                      rw [hP0BhEq, ← hStep] at hCUbDk
                      simp only [updateHandsOnMove, Color.isBlack, Bool.false_eq_true, ↓reduceIte,
                        kindCount_decKind_eq, hk1, and_self] at hCUbDk
                      have hQ'LeCmk := (MKey.geAll_eq_true_iff _ _).mp (geAll_trans hCGeAnd hLe) dk
                      have hSum := sameBoard_hand_sum_eq hB.symm hSameQQ' dk
                      have hCntQ' : q'.whiteHand.kindCount dk > 0 := by omega
                      have hHk2Q' : Spec.hasHand q'.toSpecPos .white dk = true := by
                        unfold Spec.hasHand
                        dsimp only [Color.isBlack, FutsuuPos.toSpecPos]
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        exact decide_eq_true hCntQ'
                      have hBSpec : q'.toSpecPos.board = q.toSpecPos.board := hB
                      rw [hk1, hk2] at hAppQ
                      rw [hHk2Q', hBSpec]
                      exact hAppQ
        have hSpecQ' : Spec.isLegalEvasionB q'.toSpecPos false m = true := by
          unfold Spec.isLegalEvasionB at hSpecQ ⊢
          rwa [hAppEq', ← hAppQ, FutsuuPos.toSpecPos_turn, hT, ← hValid.turnIsWhite]
        have hLegQ'B : isLegalFutsuuEvasionB q' m = true := by
          unfold isLegalFutsuuEvasionB; simp [hT, hSpecQ']
        let p'_0 : FutsuuPos := {
          board := board'
          blackHand := (updateHandsOnMove .white q'.blackHand q'.whiteHand q'.board m).1
          whiteHand := (updateHandsOnMove .white q'.blackHand q'.whiteHand q'.board m).2
          turn := .black
        }
        have hStep' : applyWhiteFutsuuEvasion q' m = some p'_0 := by
          unfold applyWhiteFutsuuEvasion; simp [hLegQ'B, hAppEq', p'_0]
        obtain ⟨hVP'0, hTotQ'P'0⟩ := applyWhiteFutsuuEvasion_preserve hVQ' hStep'
        have hP'0BhEq : p'_0.blackHand = q'.blackHand := by
          dsimp only [p'_0]
          simp only [updateHandsOnMove, Color.isBlack, Bool.false_eq_true, ↓reduceIte]
          cases m with
          | drop _ _ => rfl
          | move s d pr => dsimp only; cases q'.board d <;> rfl
        have hCmkGeP'0 : cmk.geAll p'_0.blackHand = true := by
          rw [hP'0BhEq]; exact geAll_trans hCGeAnd hLe
        have hMateP'0 : IsMateOr p'_0 := (isMateAnd_iff q').mp hMate' m p'_0 hStep'
        have hNotMateP'0 := hCardC p'_0 (by rw [← hStep]) rfl
          (sameTotalPieces_trans hTot' hTotQ'P'0)
          (by unfold ValidPosForTurn; simp [p'_0, Color.isBlack, hVP'0]) hCmkGeP'0
        unfold IsMateForTurn at hNotMateP'0
        simp only [p'_0, Color.isBlack, ↓reduceIte] at hNotMateP'0
        exact hNotMateP'0 hMateP'0

/-- **Coinductive Cycle-Closed Disproof Soundness (`cycle_closed_disproof_sound`)**:
    Any family of OR/AND disproof cards `(DisproofOr, DisproofAnd)` closed under refutation
    (allowing dominance `dmk.geAll x.blackHand` and arbitrary perpetual-check cycles) satisfies
    `ValidDisproofCard` for every card in the family! -/
theorem cycle_closed_disproof_sound (root : FutsuuPos)
    (DisproofOr DisproofAnd : (Square → Cell) → MKey → Prop)
    (hClosedOr : ∀ p dmk,
      DisproofOr p.board dmk →
      p.turn = .black →
      SameTotalPieces root p →
      ValidFutsuuBlackPos p →
      dmk.geAll p.blackHand = true →
      ∀ m q, applyBlackFutsuuCheck p m = some q →
        (¬ IsMateAnd q) ∨ ∃ cdmk, DisproofAnd q.board cdmk ∧ cdmk.geAll q.blackHand = true)
    (hClosedAnd : ∀ q dmk,
      DisproofAnd q.board dmk →
      q.turn = .white →
      SameTotalPieces root q →
      ValidFutsuuWhitePos q →
      dmk.geAll q.blackHand = true →
      ∃ m p', applyWhiteFutsuuEvasion q m = some p' ∧
        ((¬ IsMateOr p') ∨ ∃ cdmk, DisproofOr p'.board cdmk ∧ cdmk.geAll p'.blackHand = true)) :
    (∀ board dmk, DisproofOr board dmk → ValidDisproofCard root board .black dmk) ∧
    (∀ board dmk, DisproofAnd board dmk → ValidDisproofCard root board .white dmk) := by
  let BadOr : FutsuuPos → Prop := fun p =>
    (¬ IsMateOr p) ∨
    (p.turn = .black ∧ SameTotalPieces root p ∧ ValidFutsuuBlackPos p ∧
      ∃ dmk, DisproofOr p.board dmk ∧ dmk.geAll p.blackHand = true)
  let BadAnd : FutsuuPos → Prop := fun q =>
    (¬ IsMateAnd q) ∨
    (q.turn = .white ∧ SameTotalPieces root q ∧ ValidFutsuuWhitePos q ∧
      ∃ dmk, DisproofAnd q.board dmk ∧ dmk.geAll q.blackHand = true)
  have ⟨hNoOr, hNoAnd⟩ := coinductive_nomate_principle BadOr BadAnd
    (fun p hBp m q hChk => by
      rcases hBp with hNotM | ⟨hTB, hTotP, hVP, dmk, hDo, hGe⟩
      · left
        intro hMq
        exact hNotM (IsMateOr.step m q hChk hMq)
      · obtain ⟨hVQ, hTotPQ⟩ := applyBlackFutsuuCheck_preserve hVP hChk
        rcases hClosedOr p dmk hDo hTB hTotP hVP hGe m q hChk with hNotMq | ⟨cdmk, hDa, hGeC⟩
        · exact Or.inl hNotMq
        · exact Or.inr ⟨hVQ.turnIsWhite, sameTotalPieces_trans hTotP hTotPQ, hVQ, cdmk, hDa, hGeC⟩)
    (fun q hBq => by
      rcases hBq with hNotM | ⟨hTW, hTotQ, hVQ, dmk, hDa, hGe⟩
      · apply Classical.byContradiction
        intro hNoEx
        apply hNotM
        refine IsMateAnd.step (fun m p' hEv => ?_)
        apply Classical.byContradiction
        intro hNotMp'
        exact hNoEx ⟨m, p', hEv, Or.inl hNotMp'⟩
      · rcases hClosedAnd q dmk hDa hTW hTotQ hVQ hGe with ⟨m, p', hEv, hRes⟩
        obtain ⟨hVP', hTotQP'⟩ := applyWhiteFutsuuEvasion_preserve hVQ hEv
        refine ⟨m, p', hEv, ?_⟩
        rcases hRes with hNotMp' | ⟨cdmk, hDo, hGeC⟩
        · exact Or.inl hNotMp'
        · exact Or.inr ⟨hVP'.turnIsBlack, sameTotalPieces_trans hTotQ hTotQP', hVP', cdmk, hDo, hGeC⟩)
  refine ⟨?_, ?_⟩
  · intro board dmk hDo x hB hT hTotX hVX hGe hMx
    unfold ValidPosForTurn at hVX
    unfold IsMateForTurn at hMx
    rw [hT] at hVX hMx; simp only [Color.isBlack, ↓reduceIte] at hVX hMx
    exact hNoOr x hMx (Or.inr ⟨hT, hTotX, hVX, dmk, hB ▸ hDo, hGe⟩)
  · intro board dmk hDa x hB hT hTotX hVX hGe hMx
    unfold ValidPosForTurn at hVX
    unfold IsMateForTurn at hMx
    rw [hT] at hVX hMx; simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hVX hMx
    exact hNoAnd x hMx (Or.inr ⟨hT, hTotX, hVX, dmk, hB ▸ hDa, hGe⟩)

-- ============================================================================
-- 7. Master End-to-End Solver State-Machine Soundness (`futsuu_solver_e2e_sound`)
-- ============================================================================

/-- Stored card in `TBase` / `SharedTBase` (modeling both exact and dominance entries,
    plus an optional concrete witness position `srcPos` when `isNoMate = true` to track
    the `DisproofSandwich` invariant across upward `disproof_koma_*` steps). -/
structure TBaseCard where
  zkey : UInt64
  board : Square → Cell
  turn : Color
  mkey : MKey
  isMate : Bool
  isNoMate : Bool
  sandwichPos : Option FutsuuPos := none

/-- Stored 2-sided proof footprint in `NiCache` / `SharedNiCache`. -/
structure NiCacheCard where
  board : Square → Cell
  turn : Color
  attMin : MKey
  defMax : MKey

/-- Global concurrent/sequential solver memory state (`TBase`/`SharedTBase` + `NiCache`). -/
structure SolverState where
  cards : List TBaseCard := []
  niCards : List NiCacheCard := []

/-- Board-Identity Contract for Zobrist hashing (`board_digest() [^ TURN_ZOBRIST]`):
    two positions sharing a `zkey` have identical `(board, turn)`. -/
def ZobristSound (zfn : (Square → Cell) → Color → UInt64) : Prop :=
  ∀ b1 t1 b2 t2, zfn b1 t1 = zfn b2 t2 → b1 = b2 ∧ t1 = t2

/-- Global soundness invariant of `SolverState` wrt `root` and `zfn`. -/
structure TableSound (root : FutsuuPos) (zfn : (Square → Cell) → Color → UInt64)
    (st : SolverState) : Prop where
  cardsSound : ∀ c ∈ st.cards,
    c.zkey = zfn c.board c.turn ∧
    ¬(c.isMate = true ∧ c.isNoMate = true) ∧
    (c.isMate = true → ValidProofCard root c.board c.turn c.mkey) ∧
    (c.isNoMate = true → ValidDisproofCard root c.board c.turn c.mkey) ∧
    (∀ sp, c.sandwichPos = some sp →
      sp.board = c.board ∧ sp.turn = c.turn ∧ DisproofSandwich sp c.mkey)
  niSound : ∀ nc ∈ st.niCards,
    ValidNiProof root nc.board nc.turn nc.attMin nc.defMax

/-- Single transition of the `futsuu` solver engine (covering single-threaded `Solver`,
    multi-threaded `ParallelEngine` worker interleavings, `TBase` / `SharedTBase` GC,
    `NiCache` lookups, futile-interposition pruning, and cycle-closed disproofs). -/
inductive SolverStep (root : FutsuuPos) (zfn : (Square → Cell) → Color → UInt64) :
    SolverState → SolverState → Prop where
  /-- Garbage collection (`gc`) or card eviction drops any subset of `TBase`/`NiCache` entries. -/
  | gc (st st' : SolverState) :
      (∀ c ∈ st'.cards, c ∈ st.cards) →
      (∀ nc ∈ st'.niCards, nc ∈ st.niCards) →
      SolverStep root zfn st st'
  /-- Insert an undecided (`fumei`, `pn > 0 ∧ dn > 0`) heuristic card. -/
  | insertUnknown (st : SolverState) (board : Square → Cell) (turn : Color) (mk : MKey) :
      SolverStep root zfn st
        { st with cards := ⟨zfn board turn, board, turn, mk, false, false, none⟩ :: st.cards }
  /-- Checkmate leaf (`bn_search_and`: `is_checkmate_pos = true`) inserts `proof_koma_leaf`. -/
  | mateLeaf (st : SolverState) (q : FutsuuPos) (att : Attacker) :
      SameTotalPieces root q →
      ValidFutsuuWhitePos q →
      ValidAttacker q.board .white q.toPosAux.must_turn_king_pos att →
      Generated.is_checkmate_pos q.toPosAux att = true →
      SolverStep root zfn st
        { st with cards :=
            ⟨zfn q.board .white, q.board, .white,
             Generated.proof_koma_leaf att.has_double_check att.kind q.blackHand q.whiteHand,
             true, false, none⟩ :: st.cards }
  /-- OR-node mate propagation (`proof_koma_or_mkey`) from a proven child card in `st`! -/
  | mateOr (st : SolverState) (p q : FutsuuPos) (m : Movement) (childCard : TBaseCard)
      (isDrop : Bool) (dropKind : Kind) (hasCap : Bool) (capKind : Kind) :
      SameTotalPieces root p →
      ValidFutsuuBlackPos p →
      applyBlackFutsuuCheck p m = some q →
      MoveMatchesHints p.board .white m isDrop dropKind hasCap capKind →
      childCard ∈ st.cards →
      childCard.zkey = zfn q.board .white →
      Generated.card_dominates_for_mate q.blackHand childCard.mkey childCard.isMate = true →
      SolverStep root zfn st
        { st with cards :=
            ⟨zfn p.board .black, p.board, .black,
             Generated.proof_koma_or_mkey childCard.mkey isDrop dropKind hasCap capKind,
             true, false, none⟩ :: st.cards }
  /-- AND-node mate propagation (`proof_koma_and_finalize`) when all legal evasions hit `Mate` cards! -/
  | mateAnd (st : SolverState) (q : FutsuuPos) (maxCmk : MKey) :
      SameTotalPieces root q →
      ValidFutsuuWhitePos q →
      q.blackHand.geAll maxCmk = true →
      (∀ m p_m, applyWhiteFutsuuEvasion q m = some p_m →
        ∃ cc ∈ st.cards,
          cc.zkey = zfn p_m.board .black ∧
          cc.isMate = true ∧
          maxCmk.geAll cc.mkey = true) →
      SolverStep root zfn st
        { st with cards :=
            ⟨zfn q.board .white, q.board, .white,
             Generated.proof_koma_and_finalize maxCmk q.blackHand q.whiteHand,
             true, false, none⟩ :: st.cards }
  /-- AND-node mate with futile-interposition (`無駄合`) pruning (`futile_drop_proof_koma`). -/
  | mateAndFutileDrop (st : SolverState) (q : FutsuuPos) :
      SameTotalPieces root q →
      ValidFutsuuWhitePos q →
      (∀ m p', applyWhiteFutsuuEvasion q m = some p' →
        (∃ cc ∈ st.cards, cc.zkey = zfn p'.board .black ∧
          Generated.card_dominates_for_mate p'.blackHand cc.mkey cc.isMate = true) ∨
        (∃ d wk, m = .drop d wk ∧ FutileDropSquareWitness q d)) →
      SolverStep root zfn st
        { st with cards :=
            ⟨zfn q.board .white, q.board, .white,
             Generated.futile_drop_proof_koma q.blackHand,
             true, false, none⟩ :: st.cards }
  /-- Record a verified 2-sided `(attMin, defMax)` proof footprint into `NiCache`. -/
  | niInsert (st : SolverState) (board : Square → Cell) (turn : Color) (attMin defMax : MKey) :
      ValidNiProof root board turn attMin defMax →
      SolverStep root zfn st
        { st with niCards := ⟨board, turn, attMin, defMax⟩ :: st.niCards }
  /-- Materialize a 1-sided `TBase` `TSUMI` card from a `NiCache` hit via `proof_tbase_mkey_kernel`. -/
  | niLookupPromote (st : SolverState) (pos : FutsuuPos) (nc : NiCacheCard) :
      SameTotalPieces root pos →
      nc ∈ st.niCards →
      nc.board = pos.board →
      nc.turn = pos.turn →
      pos.blackHand.geAll nc.attMin = true →
      nc.defMax.geAll pos.whiteHand = true →
      SolverStep root zfn st
        { st with cards :=
            ⟨zfn pos.board pos.turn, pos.board, pos.turn,
             Generated.proof_tbase_mkey_kernel nc.attMin nc.defMax pos.blackHand pos.whiteHand,
             true, false, none⟩ :: st.cards }
  /-- Checkless OR-leaf disproof (`disproof_koma_leaf_pos`). -/
  | noMateLeaf (st : SolverState) (p : FutsuuPos) :
      SameTotalPieces root p →
      ValidFutsuuBlackPos p →
      (∀ m q, applyBlackFutsuuCheck p m ≠ some q) →
      SolverStep root zfn st
        { st with cards :=
            ⟨zfn p.board .black, p.board, .black,
             Generated.disproof_koma_leaf_pos p.toPosAux p.blackHand p.whiteHand,
             false, true, some p⟩ :: st.cards }
  /-- OR-node disproof propagation (`disproof_koma_or_finalize`). -/
  | noMateOr (st : SolverState) (p : FutsuuPos) (minUnits : MKey) :
      SameTotalPieces root p →
      ValidFutsuuBlackPos p →
      DisproofSandwich p minUnits →
      (∀ m q_m, applyBlackFutsuuCheck p m = some q_m →
        ∃ cc ∈ st.cards, ∃ isDrop dropKind hasCap capKind,
          cc.zkey = zfn q_m.board .white ∧
          cc.isNoMate = true ∧
          cc.sandwichPos = some q_m ∧
          MoveMatchesHints p.board .white m isDrop dropKind hasCap capKind ∧
          (Generated.disproof_koma_or_unit cc.mkey isDrop dropKind hasCap capKind).geAll minUnits = true) →
      SolverStep root zfn st
        { st with cards :=
            ⟨zfn p.board .black, p.board, .black,
             Generated.disproof_koma_or_finalize minUnits p.blackHand,
             false, true, some p⟩ :: st.cards }
  /-- AND-node disproof propagation (`disproof_koma_and_mkey`). -/
  | noMateAnd (st : SolverState) (q p_0 : FutsuuPos) (m : Movement) (cc : TBaseCard)
      (isDrop : Bool) (dropKind : Kind) (hasCap : Bool) (capKind : Kind) :
      SameTotalPieces root q →
      ValidFutsuuWhitePos q →
      applyWhiteFutsuuEvasion q m = some p_0 →
      MoveMatchesHints q.board .black m isDrop dropKind hasCap capKind →
      cc ∈ st.cards →
      cc.zkey = zfn p_0.board .black →
      cc.isNoMate = true →
      cc.sandwichPos = some p_0 →
      SolverStep root zfn st
        { st with cards :=
            ⟨zfn q.board .white, q.board, .white,
             Generated.disproof_koma_and_mkey q.whiteHand q.blackHand cc.mkey isDrop dropKind hasCap capKind,
             false, true, some q⟩ :: st.cards }
  /-- Coinductive cycle-closed disproof batch (perpetual check / repetition refutation). -/
  | noMateCycleClosure (st : SolverState) (newCards : List TBaseCard)
      (DisproofOr DisproofAnd : (Square → Cell) → MKey → Prop) :
      (∀ p dmk, DisproofOr p.board dmk → p.turn = .black → SameTotalPieces root p →
        ValidFutsuuBlackPos p → dmk.geAll p.blackHand = true →
        ∀ m q, applyBlackFutsuuCheck p m = some q →
          (¬ IsMateAnd q) ∨ ∃ cdmk, DisproofAnd q.board cdmk ∧ cdmk.geAll q.blackHand = true) →
      (∀ q dmk, DisproofAnd q.board dmk → q.turn = .white → SameTotalPieces root q →
        ValidFutsuuWhitePos q → dmk.geAll q.blackHand = true →
        ∃ m p', applyWhiteFutsuuEvasion q m = some p' ∧
          ((¬ IsMateOr p') ∨ ∃ cdmk, DisproofOr p'.board cdmk ∧ cdmk.geAll p'.blackHand = true)) →
      (∀ c ∈ newCards,
        c.zkey = zfn c.board c.turn ∧ c.isMate = false ∧ c.isNoMate = true ∧ c.sandwichPos = none ∧
        (if c.turn.isBlack then DisproofOr c.board c.mkey else DisproofAnd c.board c.mkey)) →
      SolverStep root zfn st { st with cards := newCards ++ st.cards }

/-- Reflexive-transitive execution trace starting from `st0`. -/
inductive SolverTrace (root : FutsuuPos) (zfn : (Square → Cell) → Color → UInt64) :
    SolverState → SolverState → Prop where
  | refl (st : SolverState) : SolverTrace root zfn st st
  | step {st1 st2 st3 : SolverState} :
      SolverTrace root zfn st1 st2 →
      SolverStep root zfn st2 st3 →
      SolverTrace root zfn st1 st3

theorem solverStep_preserves_tableSound {root : FutsuuPos}
    {zfn : (Square → Cell) → Color → UInt64}
    (hZob : ZobristSound zfn)
    {st st' : SolverState}
    (hSound : TableSound root zfn st)
    (hStep : SolverStep root zfn st st') :
    TableSound root zfn st' := by
  cases hStep with
  | gc _ hSubC hSubN =>
      exact ⟨fun c hc => hSound.cardsSound c (hSubC c hc),
             fun nc hnc => hSound.niSound nc (hSubN nc hnc)⟩
  | insertUnknown board turn mk =>
      refine ⟨?_, hSound.niSound⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hOld
      · simp
      · exact hSound.cardsSound c hOld
  | mateLeaf q att hTot hVQ hAtt hLeaf =>
      refine ⟨?_, hSound.niSound⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hOld
      · obtain ⟨_, hValidCard⟩ := proof_koma_leaf_sound hTot hVQ hAtt hLeaf
        exact ⟨rfl, by simp, fun _ => hValidCard, (fun h => by cases h), (fun _ h => by cases h)⟩
      · exact hSound.cardsSound c hOld
  | mateOr p q m cc isDrop dropKind hasCap capKind hTot hVP hChk hHints hCcMem hZEq hDom =>
      refine ⟨?_, hSound.niSound⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hOld
      · obtain ⟨hCcZ, _, hCcMate, _, _⟩ := hSound.cardsSound cc hCcMem
        obtain ⟨hB_cc, hT_cc⟩ := hZob cc.board cc.turn q.board .white (hCcZ.symm.trans hZEq)
        unfold Generated.card_dominates_for_mate at hDom
        rw [Bool.and_eq_true] at hDom
        have hCardQ : ValidProofCard root q.board .white cc.mkey := by
          rw [← hB_cc, ← hT_cc]; exact hCcMate hDom.1
        obtain ⟨_, hOrValid⟩ := proof_koma_or_sound hTot hVP hChk hHints hDom.2 hCardQ
        exact ⟨rfl, by simp, fun _ => hOrValid, (fun h => by cases h), (fun _ h => by cases h)⟩
      · exact hSound.cardsSound c hOld
  | mateAnd q maxCmk hTot hVQ hMaxLe hAllEv =>
      refine ⟨?_, hSound.niSound⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hOld
      · have hAllCards : ∀ m p_m, applyWhiteFutsuuEvasion q m = some p_m →
            ∃ cmk, maxCmk.geAll cmk = true ∧ ValidProofCard root p_m.board .black cmk := by
          intro m p_m hEv
          rcases hAllEv m p_m hEv with ⟨cc, hMem, hZEq, hIsM, hMaxGe⟩
          obtain ⟨hCcZ, _, hCcMate, _, _⟩ := hSound.cardsSound cc hMem
          obtain ⟨hB_cc, hT_cc⟩ := hZob cc.board cc.turn p_m.board .black (hCcZ.symm.trans hZEq)
          exact ⟨cc.mkey, hMaxGe, hB_cc ▸ hT_cc ▸ hCcMate hIsM⟩
        obtain ⟨_, hAndValid⟩ := proof_koma_and_sound hTot hVQ hMaxLe hAllCards
        exact ⟨rfl, by simp, fun _ => hAndValid, (fun h => by cases h), (fun _ h => by cases h)⟩
      · exact hSound.cardsSound c hOld
  | mateAndFutileDrop q hTot hVQ hCov =>
      refine ⟨?_, hSound.niSound⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hOld
      · have hCov' : ∀ m p', applyWhiteFutsuuEvasion q m = some p' →
            IsMateOr p' ∨ ∃ d wk, m = .drop d wk ∧ FutileDropSquareWitness q d := by
          intro m p' hEv
          rcases hCov m p' hEv with ⟨cc, hMem, hZEq, hDom⟩ | hFut
          · left
            obtain ⟨hVP', hTotQP'⟩ := applyWhiteFutsuuEvasion_preserve hVQ hEv
            obtain ⟨hCcZ, _, hCcMate, _, _⟩ := hSound.cardsSound cc hMem
            obtain ⟨hB_cc, hT_cc⟩ := hZob cc.board cc.turn p'.board .black (hCcZ.symm.trans hZEq)
            have hCardP' : cc.isMate = true → ValidProofCard root p'.board p'.turn cc.mkey := by
              intro hM
              rw [hVP'.turnIsBlack, ← hB_cc, ← hT_cc]
              exact hCcMate hM
            have hMFor := card_dominates_for_mate_sound hCardP'
              (sameTotalPieces_trans hTot hTotQP')
              (by unfold ValidPosForTurn; simp [hVP'.turnIsBlack, Color.isBlack, hVP']) hDom
            unfold IsMateForTurn at hMFor
            simpa [hVP'.turnIsBlack, Color.isBlack] using hMFor
          · exact Or.inr hFut
        obtain ⟨_, hFutCard⟩ := futile_drop_and_card_sound hTot hVQ hCov'
        exact ⟨rfl, by simp, fun _ => hFutCard, (fun h => by cases h), (fun _ h => by cases h)⟩
      · exact hSound.cardsSound c hOld
  | niInsert board turn attMin defMax hNiV =>
      refine ⟨hSound.cardsSound, ?_⟩
      intro nc hnc
      rcases List.mem_cons.mp hnc with rfl | hOld
      · exact hNiV
      · exact hSound.niSound nc hOld
  | niLookupPromote pos nc hTot hNcMem hB hT hAttH hDefH =>
      refine ⟨?_, hSound.niSound⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hOld
      · have hNiV : ValidNiProof root pos.board pos.turn nc.attMin nc.defMax := by
          rw [← hB, ← hT]; exact hSound.niSound nc hNcMem
        obtain ⟨_, hTbCard⟩ := proof_tbase_mkey_sound hTot hNiV hAttH hDefH
        exact ⟨rfl, by simp, fun _ => hTbCard, (fun h => by cases h), (fun _ h => by cases h)⟩
      · exact hSound.cardsSound c hOld
  | noMateLeaf p hTot hVP hNoChk =>
      refine ⟨?_, hSound.niSound⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hOld
      · obtain ⟨hSand, hNoCard⟩ := disproof_koma_leaf_sound hTot hVP hNoChk
        refine ⟨rfl, by simp, (fun h => by cases h), fun _ => hNoCard, ?_⟩
        intro sp hsp; cases hsp
        exact ⟨rfl, hVP.turnIsBlack, hSand⟩
      · exact hSound.cardsSound c hOld
  | noMateOr p minUnits hTot hVP hSandMin hAllChk =>
      refine ⟨?_, hSound.niSound⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hOld
      · have hAll' : ∀ m q_m, applyBlackFutsuuCheck p m = some q_m →
            ∃ cmk isDrop dropKind hasCap capKind,
              MoveMatchesHints p.board .white m isDrop dropKind hasCap capKind ∧
              DisproofSandwich q_m cmk ∧
              ValidDisproofCard root q_m.board .white cmk ∧
              (Generated.disproof_koma_or_unit cmk isDrop dropKind hasCap capKind).geAll minUnits = true := by
          intro m q_m hChk
          rcases hAllChk m q_m hChk with
            ⟨cc, hMem, isDrop, dropKind, hasCap, capKind, hZEq, hIsNM, hSp, hHints, hUGe⟩
          obtain ⟨hCcZ, _, _, hCcNM, hCcSand⟩ := hSound.cardsSound cc hMem
          obtain ⟨hB_cc, hT_cc⟩ := hZob cc.board cc.turn q_m.board .white (hCcZ.symm.trans hZEq)
          obtain ⟨_, _, hSandQm⟩ := hCcSand q_m hSp
          exact ⟨cc.mkey, isDrop, dropKind, hasCap, capKind, hHints, hSandQm,
            hB_cc ▸ hT_cc ▸ hCcNM hIsNM, hUGe⟩
        obtain ⟨hSandOr, hCardOr⟩ := disproof_koma_or_sound hTot hVP hSandMin hAll'
        refine ⟨rfl, by simp, (fun h => by cases h), fun _ => hCardOr, ?_⟩
        intro sp hsp; cases hsp
        exact ⟨rfl, hVP.turnIsBlack, hSandOr⟩
      · exact hSound.cardsSound c hOld
  | noMateAnd q p_0 m cc isDrop dropKind hasCap capKind hTot hVQ hEv hHints hMem hZEq hIsNM hSp =>
      refine ⟨?_, hSound.niSound⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hOld
      · obtain ⟨hCcZ, _, _, hCcNM, hCcSand⟩ := hSound.cardsSound cc hMem
        obtain ⟨hB_cc, hT_cc⟩ := hZob cc.board cc.turn p_0.board .black (hCcZ.symm.trans hZEq)
        obtain ⟨_, _, hSandP0⟩ := hCcSand p_0 hSp
        obtain ⟨hSandAnd, hCardAnd⟩ := disproof_koma_and_sound hTot hVQ hEv hHints hSandP0
          (hB_cc ▸ hT_cc ▸ hCcNM hIsNM)
        refine ⟨rfl, by simp, (fun h => by cases h), fun _ => hCardAnd, ?_⟩
        intro sp hsp; cases hsp
        exact ⟨rfl, hVQ.turnIsWhite, hSandAnd⟩
      · exact hSound.cardsSound c hOld
  | noMateCycleClosure newCards DisproofOr DisproofAnd hClOr hClAnd hNew =>
      obtain ⟨hValidOr, hValidAnd⟩ := cycle_closed_disproof_sound root DisproofOr DisproofAnd hClOr hClAnd
      refine ⟨?_, hSound.niSound⟩
      intro c hc
      rw [List.mem_append] at hc
      rcases hc with hInNew | hOld
      · obtain ⟨hZ, hM, hNM, hSp, hDis⟩ := hNew c hInNew
        refine ⟨hZ, by simp [hM], (fun h => by rw [hM] at h; cases h), ?_,
                (fun sp h => by rw [hSp] at h; cases h)⟩
        intro _
        cases htc : c.turn
        · simp only [htc, Color.isBlack, ↓reduceIte] at hDis
          exact hValidOr c.board c.mkey hDis
        · simp only [htc, Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hDis
          exact hValidAnd c.board c.mkey hDis
      · exact hSound.cardsSound c hOld

theorem solverTrace_preserves_tableSound {root : FutsuuPos}
    {zfn : (Square → Cell) → Color → UInt64}
    (hZob : ZobristSound zfn)
    {st0 st : SolverState}
    (hInit : TableSound root zfn st0)
    (hTrace : SolverTrace root zfn st0 st) :
    TableSound root zfn st := by
  induction hTrace with
  | refl => exact hInit
  | step _ hS ih => exact solverStep_preserves_tableSound hZob ih hS

/-- **Master End-to-End Ordinary-Tsume Solver Soundness Theorem (`futsuu_solver_e2e_sound`)**:
    Starting from an empty table (`SolverState := {}`), after ANY valid sequence of sequential or
    concurrent `SolverStep`s (including `TBase`/`SharedTBase` dominance, GC, `NiCache`,
    futile-interposition pruning, and cycle-closed disproofs), querying any card matching `root`'s
    Zobrist key via `Generated.eval_card_verdict` is 100% sound in BOTH directions:
    - `Verdict.mate` → `FutsuuSpec.IsMateOr root`
    - `Verdict.noMate` → `¬ FutsuuSpec.IsMateOr root` -/
theorem futsuu_solver_e2e_sound
    (root : FutsuuPos)
    (hValidRoot : ValidFutsuuBlackPos root)
    (zfn : (Square → Cell) → Color → UInt64)
    (hZob : ZobristSound zfn)
    (st : SolverState)
    (hTrace : SolverTrace root zfn {} st)
    (c : TBaseCard)
    (hMem : c ∈ st.cards)
    (hZMatch : c.zkey = zfn root.board .black) :
    (Generated.eval_card_verdict root.blackHand c.mkey c.isMate c.isNoMate = .mate →
      IsMateOr root) ∧
    (Generated.eval_card_verdict root.blackHand c.mkey c.isMate c.isNoMate = .noMate →
      ¬ IsMateOr root) := by
  have hEmptySound : TableSound root zfn {} :=
    ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  have hSound := solverTrace_preserves_tableSound hZob hEmptySound hTrace
  obtain ⟨hCZ, _, hCMate, hCNoMate, _⟩ := hSound.cardsSound c hMem
  obtain ⟨hBEq, hTEq⟩ := hZob c.board c.turn root.board .black (hCZ.symm.trans hZMatch)
  have hMateCard : c.isMate = true → ValidProofCard root root.board root.turn c.mkey := by
    intro hm; rw [hValidRoot.turnIsBlack, ← hBEq, ← hTEq]; exact hCMate hm
  have hNoMateCard : c.isNoMate = true → ValidDisproofCard root root.board root.turn c.mkey := by
    intro hnm; rw [hValidRoot.turnIsBlack, ← hBEq, ← hTEq]; exact hCNoMate hnm
  have hVP : ValidPosForTurn root := by
    unfold ValidPosForTurn; simp [hValidRoot.turnIsBlack, Color.isBlack, hValidRoot]
  obtain ⟨h1, h2⟩ := eval_card_verdict_sound hMateCard hNoMateCard (sameTotalPieces_refl root) hVP
  unfold IsMateForTurn at h1 h2
  simp only [hValidRoot.turnIsBlack, Color.isBlack, ↓reduceIte] at h1 h2
  exact ⟨h1, h2⟩

-- ============================================================================
-- 8. Output PV Legality, Loop Splicing & No-Duplicate-Full-Position Soundness
-- ============================================================================

/-- Computable list membership check using the transpiled Rust kernel `Generated.same_full_position`. -/
def kernelPosInList (p : FutsuuPos) : List FutsuuPos → Bool
  | [] => false
  | q :: qs =>
      Generated.same_full_position p.toPosAux p.blackHand p.whiteHand
        q.toPosAux q.blackHand q.whiteHand || kernelPosInList p qs

/-- Computable `Nodup` check over full `FutsuuPos` states using `Generated.same_full_position`. -/
def kernelStatesNoDup : List FutsuuPos → Bool
  | [] => true
  | p :: ps => !kernelPosInList p ps && kernelStatesNoDup ps

theorem kernelPosInList_iff_mem (p : FutsuuPos) (l : List FutsuuPos) :
    kernelPosInList p l = true ↔ p ∈ l := by
  induction l with
  | nil => simp [kernelPosInList]
  | cons q qs ih =>
      simp only [kernelPosInList, Bool.or_eq_true, same_full_position_iff_eq, ih, List.mem_cons]

theorem kernelPosInList_eq_false_iff_not_mem (p : FutsuuPos) (l : List FutsuuPos) :
    kernelPosInList p l = false ↔ p ∉ l := by
  cases h : kernelPosInList p l
  · simp only [true_iff]
    intro hm
    have ht := (kernelPosInList_iff_mem p l).mpr hm
    rw [h] at ht
    contradiction
  · simp only [Bool.true_eq_false, false_iff, Classical.not_not]
    exact (kernelPosInList_iff_mem p l).mp h

/-- `kernelStatesNoDup` (evaluated solely via transpiled `Generated.same_full_position`)
    returns `true` iff `states` has `List.Nodup` over full `FutsuuPos` `(board, blackHand, whiteHand, turn)`. -/
theorem kernelStatesNoDup_iff_nodup (states : List FutsuuPos) :
    kernelStatesNoDup states = true ↔ states.Nodup := by
  induction states with
  | nil => simp [kernelStatesNoDup]
  | cons p ps ih =>
      simp only [kernelStatesNoDup, Bool.and_eq_true, Bool.not_eq_true',
        kernelPosInList_eq_false_iff_not_mem, ih, List.nodup_cons]

private theorem getLast?_cons_of_ne_nil {α : Type} (x : α) {xs : List α} (h : xs ≠ []) :
    (x :: xs).getLast? = xs.getLast? := by
  cases xs with
  | nil => contradiction
  | cons _ _ => rfl

private theorem getLast?_append_singleton {α : Type} (xs : List α) (y : α) :
    (xs ++ [y]).getLast? = some y := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      have hne : tl ++ [y] ≠ [] := by simp
      rw [List.cons_append, getLast?_cons_of_ne_nil x hne, ih]

private theorem nodup_append_singleton {α : Type} {xs : List α} {y : α}
    (hNodup : xs.Nodup) (hNotMem : y ∉ xs) :
    (xs ++ [y]).Nodup := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
      rcases List.nodup_cons.mp hNodup with ⟨hxTl, hNodupTl⟩
      have hyNeX' : x ≠ y := fun hEq => hNotMem (by simp [hEq])
      have hyNotTl : y ∉ tl := fun hm => hNotMem (List.mem_cons_of_mem x hm)
      rw [List.cons_append, List.nodup_cons]
      refine ⟨?_, ih hNodupTl hyNotTl⟩
      intro hm
      rcases List.mem_append.mp hm with hInTl | hInY
      · exact hxTl hInTl
      · simp only [List.mem_singleton] at hInY
        exact hyNeX' hInY

theorem applyFutsuuStep_turn_opposite {cur nxt : FutsuuPos} {m : Movement}
    (hStep : applyFutsuuStep cur m = some nxt) :
    nxt.turn = cur.turn.opposite := by
  unfold applyFutsuuStep at hStep
  cases hTurn : cur.turn with
  | black =>
      rw [hTurn] at hStep
      simp only [Color.isBlack, ↓reduceIte] at hStep
      unfold applyBlackFutsuuCheck at hStep
      cases hLeg : isLegalFutsuuCheckB cur m with
      | false => rw [hLeg] at hStep; simp at hStep
      | true =>
          rw [hLeg] at hStep
          simp only [↓reduceIte] at hStep
          cases hApp : Spec.applyBlackMove cur.toSpecPos m with
          | none => rw [hApp] at hStep; simp at hStep
          | some b' =>
              rw [hApp] at hStep
              simp only [Option.some.injEq] at hStep
              rw [← hStep]; rfl
  | white =>
      rw [hTurn] at hStep
      simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hStep
      unfold applyWhiteFutsuuEvasion at hStep
      cases hLeg : isLegalFutsuuEvasionB cur m with
      | false => rw [hLeg] at hStep; simp at hStep
      | true =>
          rw [hLeg] at hStep
          simp only [↓reduceIte] at hStep
          cases hApp : Spec.applyTurnMove cur.toSpecPos m with
          | none => rw [hApp] at hStep; simp at hStep
          | some b' =>
              rw [hApp] at hStep
              simp only [Option.some.injEq] at hStep
              rw [← hStep]; rfl

theorem applyFutsuuStep_preserve {root cur nxt : FutsuuPos} {m : Movement}
    (hValid : ValidPosForTurn cur)
    (hTot : SameTotalPieces root cur)
    (hStep : applyFutsuuStep cur m = some nxt) :
    ValidPosForTurn nxt ∧ SameTotalPieces root nxt := by
  unfold applyFutsuuStep at hStep
  unfold ValidPosForTurn at hValid ⊢
  cases hTurn : cur.turn with
  | black =>
      rw [hTurn] at hValid hStep
      simp only [Color.isBlack, ↓reduceIte] at hValid hStep
      obtain ⟨hVNxt, hTotStep⟩ := applyBlackFutsuuCheck_preserve hValid hStep
      rw [hVNxt.turnIsWhite]
      simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hVNxt, sameTotalPieces_trans hTot hTotStep⟩
  | white =>
      rw [hTurn] at hValid hStep
      simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hValid hStep
      obtain ⟨hVNxt, hTotStep⟩ := applyWhiteFutsuuEvasion_preserve hValid hStep
      rw [hVNxt.turnIsBlack]
      simp only [Color.isBlack, ↓reduceIte]
      exact ⟨hVNxt, sameTotalPieces_trans hTot hTotStep⟩

theorem pvStatesFrom_head_and_length {cur : FutsuuPos} {pv : List Movement} {states : List FutsuuPos}
    (hPv : pvStatesFrom cur pv = some states) :
    states ≠ [] ∧ states.head? = some cur ∧ states.length = pv.length + 1 := by
  induction pv generalizing cur states with
  | nil =>
      simp only [pvStatesFrom, Option.some.injEq] at hPv
      subst hPv
      simp
  | cons m rest ih =>
      simp only [pvStatesFrom] at hPv
      cases hStep : applyFutsuuStep cur m with
      | none => rw [hStep] at hPv; simp at hPv
      | some nxt =>
          rw [hStep] at hPv
          dsimp only at hPv
          cases hRest : pvStatesFrom nxt rest with
          | none => rw [hRest] at hPv; simp at hPv
          | some tail =>
              rw [hRest] at hPv
              simp only [Option.some.injEq] at hPv
              subst hPv
              obtain ⟨_, _, hLen⟩ := ih hRest
              refine ⟨by simp, rfl, ?_⟩
              simp [hLen]

theorem pvStatesFrom_preserve {root cur : FutsuuPos} {pv : List Movement} {states : List FutsuuPos}
    (hValid : ValidPosForTurn cur)
    (hTot : SameTotalPieces root cur)
    (hPv : pvStatesFrom cur pv = some states) :
    ∀ s ∈ states, ValidPosForTurn s ∧ SameTotalPieces root s := by
  induction pv generalizing cur states with
  | nil =>
      simp only [pvStatesFrom, Option.some.injEq] at hPv
      subst hPv
      intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      exact ⟨hValid, hTot⟩
  | cons m rest ih =>
      simp only [pvStatesFrom] at hPv
      cases hStep : applyFutsuuStep cur m with
      | none => rw [hStep] at hPv; simp at hPv
      | some nxt =>
          rw [hStep] at hPv
          dsimp only at hPv
          cases hRest : pvStatesFrom nxt rest with
          | none => rw [hRest] at hPv; simp at hPv
          | some tail =>
              rw [hRest] at hPv
              simp only [Option.some.injEq] at hPv
              subst hPv
              obtain ⟨hVNxt, hTotNxt⟩ := applyFutsuuStep_preserve hValid hTot hStep
              intro s hs
              rcases List.mem_cons.mp hs with rfl | hTail
              · exact ⟨hValid, hTot⟩
              · exact ih hVNxt hTotNxt hRest s hTail

theorem pvStatesFrom_append_step {cur lastPos nxt : FutsuuPos}
    {pv : List Movement} {states : List FutsuuPos} {m : Movement}
    (hPv : pvStatesFrom cur pv = some states)
    (hLast : states.getLast? = some lastPos)
    (hStep : applyFutsuuStep lastPos m = some nxt) :
    pvStatesFrom cur (pv ++ [m]) = some (states ++ [nxt]) := by
  induction pv generalizing cur states with
  | nil =>
      simp only [pvStatesFrom, Option.some.injEq] at hPv
      subst hPv
      simp only [List.getLast?_singleton, Option.some.injEq] at hLast
      subst hLast
      simp [pvStatesFrom, hStep]
  | cons m0 rest ih =>
      simp only [pvStatesFrom] at hPv
      cases hS0 : applyFutsuuStep cur m0 with
      | none => rw [hS0] at hPv; simp at hPv
      | some mid =>
          rw [hS0] at hPv
          dsimp only at hPv
          cases hRest : pvStatesFrom mid rest with
          | none => rw [hRest] at hPv; simp at hPv
          | some tail =>
              rw [hRest] at hPv
              simp only [Option.some.injEq] at hPv
              subst hPv
              obtain ⟨hTailNe, _, _⟩ := pvStatesFrom_head_and_length hRest
              rw [getLast?_cons_of_ne_nil cur hTailNe] at hLast
              have hRec := ih hRest hLast
              simp [List.cons_append, pvStatesFrom, hS0, hRec]

theorem pvStatesFrom_last_turn {cur lastPos : FutsuuPos}
    {pv : List Movement} {states : List FutsuuPos}
    (hPv : pvStatesFrom cur pv = some states)
    (hLast : states.getLast? = some lastPos) :
    lastPos.turn = (if pv.length % 2 == 0 then cur.turn else cur.turn.opposite) := by
  induction pv generalizing cur states with
  | nil =>
      simp only [pvStatesFrom, Option.some.injEq] at hPv
      subst hPv
      simp only [List.getLast?_singleton, Option.some.injEq] at hLast
      subst hLast
      simp
  | cons m rest ih =>
      simp only [pvStatesFrom] at hPv
      cases hStep : applyFutsuuStep cur m with
      | none => rw [hStep] at hPv; simp at hPv
      | some nxt =>
          rw [hStep] at hPv
          dsimp only at hPv
          cases hRest : pvStatesFrom nxt rest with
          | none => rw [hRest] at hPv; simp at hPv
          | some tail =>
              rw [hRest] at hPv
              simp only [Option.some.injEq] at hPv
              subst hPv
              obtain ⟨hTailNe, _, _⟩ := pvStatesFrom_head_and_length hRest
              rw [getLast?_cons_of_ne_nil cur hTailNe] at hLast
              have hTurnNxt := applyFutsuuStep_turn_opposite hStep
              have hRec := ih hRest hLast
              rw [hTurnNxt] at hRec
              simp only [List.length_cons]
              by_cases hEven : rest.length % 2 = 0
              · have hOdd : (rest.length + 1) % 2 ≠ 0 := by omega
                simp [hEven, hOdd, hRec]
              · have hNextEven : (rest.length + 1) % 2 = 0 := by omega
                have hNeB : (rest.length % 2 == 0) = false := beq_false_of_ne hEven
                rw [hNeB] at hRec
                simp [hNextEven, hRec]

theorem isValidCheckmatingPv_odd_length {root : FutsuuPos} {pv : List Movement} {states : List FutsuuPos}
    (hValidPv : IsValidCheckmatingPv root pv states) :
    pv.length % 2 = 1 := by
  rcases hValidPv with ⟨hRootTurn, hPv, lastPos, hLast, hLastTurn, _⟩
  have hT := pvStatesFrom_last_turn hPv hLast
  rw [hRootTurn, hLastTurn] at hT
  by_cases hEven : pv.length % 2 = 0
  · simp [hEven] at hT
  · omega

/-- **Zobrist + `blackHand` Key Uniqueness Implies Full-Position `Nodup`**:
    Along any legal trajectory `pvStatesFrom root pv = some states` from `ValidFutsuuBlackPos root`,
    because `SameTotalPieces root s` holds for all `s ∈ states`, `(zkey, blackHand)` alone uniquely
    determines the entire `FutsuuPos` `(board, blackHand, whiteHand, turn)`! -/
theorem pv_pos_eq_of_zkey_blackHand_eq
    {root s1 s2 : FutsuuPos}
    {pv : List Movement} {states : List FutsuuPos}
    (hValidRoot : ValidFutsuuBlackPos root)
    (zfn : (Square → Cell) → Color → UInt64)
    (hZob : ZobristSound zfn)
    (hPv : pvStatesFrom root pv = some states)
    (hMem1 : s1 ∈ states) (hMem2 : s2 ∈ states)
    (hZ : zfn s1.board s1.turn = zfn s2.board s2.turn)
    (hBh : s1.blackHand = s2.blackHand) :
    s1 = s2 := by
  have hVP0 : ValidPosForTurn root := by
    unfold ValidPosForTurn; simp [hValidRoot.turnIsBlack, Color.isBlack, hValidRoot]
  have hAll := pvStatesFrom_preserve hVP0 (sameTotalPieces_refl root) hPv
  have hTot1 := (hAll s1 hMem1).2
  have hTot2 := (hAll s2 hMem2).2
  obtain ⟨hBoard, hTurn⟩ := hZob s1.board s1.turn s2.board s2.turn hZ
  exact futsuuPos_eq_of_board_blackHand_turn_eq
    (sameTotalPieces_trans (sameTotalPieces_symm hTot1) hTot2) hBoard hBh hTurn

/-- Direct corollary matching `extract_pv` / `extract_pv_simple`'s separate `seen` (OR) and
    `seen_and` (AND) key sets: if OR states have pairwise distinct `(zfn s.board .black, s.blackHand)`
    and AND states have pairwise distinct `(zfn s.board .white, s.blackHand)`, then the full trajectory
    `states` satisfies `states.Nodup` over complete `FutsuuPos` `(board, blackHand, whiteHand, turn)`. -/
theorem pv_or_and_keys_distinct_implies_nodup
    (zfn : (Square → Cell) → Color → UInt64)
    (states : List FutsuuPos)
    (hOrNodup :
      ((states.filter (fun s => s.turn.isBlack)).map (fun s => (zfn s.board .black, s.blackHand))).Nodup)
    (hAndNodup :
      ((states.filter (fun s => !s.turn.isBlack)).map (fun s => (zfn s.board .white, s.blackHand))).Nodup) :
    states.Nodup := by
  induction states with
  | nil => simp
  | cons x xs ih =>
      cases hx : x.turn with
      | black =>
          simp only [List.filter_cons, hx, Color.isBlack, ↓reduceIte,
            Bool.not_true, Bool.false_eq_true, List.map_cons, List.nodup_cons] at hOrNodup hAndNodup
          rw [List.nodup_cons]
          refine ⟨?_, ih hOrNodup.2 hAndNodup⟩
          intro hxMem
          have hxFilt : x ∈ xs.filter (fun s => s.turn.isBlack) :=
            List.mem_filter.mpr ⟨hxMem, by simp [hx, Color.isBlack]⟩
          exact hOrNodup.1 (by simpa [hx, Color.isBlack] using List.mem_map_of_mem (f := fun s => (zfn s.board .black, s.blackHand)) hxFilt)
      | white =>
          simp only [List.filter_cons, hx, Color.isBlack, Bool.false_eq_true, ↓reduceIte,
            Bool.not_false, List.map_cons, List.nodup_cons] at hOrNodup hAndNodup
          rw [List.nodup_cons]
          refine ⟨?_, ih hOrNodup hAndNodup.2⟩
          intro hxMem
          have hxFilt : x ∈ xs.filter (fun s => !s.turn.isBlack) :=
            List.mem_filter.mpr ⟨hxMem, by simp [hx, Color.isBlack]⟩
          exact hAndNodup.1 (by simpa [hx, Color.isBlack] using List.mem_map_of_mem (f := fun s => (zfn s.board .white, s.blackHand)) hxFilt)

-- ============================================================================
-- Deterministic Loop-Splicing Canonicalizer (`splicePvCycles`) & Zobrist-Free `Nodup`
-- ============================================================================

/-- Scan `(accMoves, accStates)` from the start: if some state `s` in `accStates` equals `nxt`
    (tested via transpiled `Generated.same_full_position`), return the prefix `(pm, ps)` ending at `s`. -/
def findSamePosPrefix : List Movement → List FutsuuPos → FutsuuPos → Option (List Movement × List FutsuuPos)
  | _, [], _ => none
  | mvs, s :: ss, nxt =>
      if Generated.same_full_position s.toPosAux s.blackHand s.whiteHand
           nxt.toPosAux nxt.blackHand nxt.whiteHand then
        some ([], [s])
      else
        match mvs with
        | [] => none
        | m :: ms =>
            match findSamePosPrefix ms ss nxt with
            | none => none
            | some (pm, ps) => some (m :: pm, s :: ps)

private theorem findSamePosPrefix_none {accMoves : List Movement} {accStates : List FutsuuPos} {nxt : FutsuuPos}
    (hLen : accStates.length = accMoves.length + 1)
    (hNone : findSamePosPrefix accMoves accStates nxt = none) :
    nxt ∉ accStates := by
  induction accMoves generalizing accStates with
  | nil =>
      cases accStates with
      | nil => simp at hLen
      | cons s ss =>
          cases ss with
          | cons _ _ => simp at hLen
          | nil =>
              simp only [findSamePosPrefix] at hNone
              cases hEqB : Generated.same_full_position s.toPosAux s.blackHand s.whiteHand
                  nxt.toPosAux nxt.blackHand nxt.whiteHand with
              | true => rw [hEqB] at hNone; simp at hNone
              | false =>
                  intro hMem
                  simp only [List.mem_singleton] at hMem
                  subst hMem
                  have ht := (same_full_position_iff_eq nxt nxt).mpr rfl
                  rw [ht] at hEqB
                  contradiction
  | cons m ms ih =>
      cases accStates with
      | nil => simp at hLen
      | cons s ss =>
          simp only [List.length_cons] at hLen
          have hLenSs : ss.length = ms.length + 1 := by omega
          simp only [findSamePosPrefix] at hNone
          cases hEqB : Generated.same_full_position s.toPosAux s.blackHand s.whiteHand
              nxt.toPosAux nxt.blackHand nxt.whiteHand with
          | true => rw [hEqB] at hNone; simp at hNone
          | false =>
              rw [hEqB] at hNone
              simp only [Bool.false_eq_true, ↓reduceIte] at hNone
              cases hSub : findSamePosPrefix ms ss nxt with
              | some _ => rw [hSub] at hNone; simp at hNone
              | none =>
                  have hNotSs := ih hLenSs hSub
                  intro hMem
                  rcases List.mem_cons.mp hMem with rfl | hInSs
                  · have ht := (same_full_position_iff_eq nxt nxt).mpr rfl
                    rw [ht] at hEqB
                    contradiction
                  · exact hNotSs hInSs

private theorem findSamePosPrefix_some
    {startPos nxt : FutsuuPos} {accMoves pm : List Movement} {accStates ps : List FutsuuPos}
    (hPv : pvStatesFrom startPos accMoves = some accStates)
    (hNodup : accStates.Nodup)
    (hSome : findSamePosPrefix accMoves accStates nxt = some (pm, ps)) :
    pvStatesFrom startPos pm = some ps ∧
    ps.getLast? = some nxt ∧
    ps.Nodup ∧
    (∀ x ∈ ps, x ∈ accStates) ∧
    pm.length ≤ accMoves.length := by
  induction accMoves generalizing startPos accStates pm ps with
  | nil =>
      simp only [pvStatesFrom, Option.some.injEq] at hPv
      subst hPv
      simp only [findSamePosPrefix] at hSome
      cases hEqB : Generated.same_full_position startPos.toPosAux startPos.blackHand startPos.whiteHand
          nxt.toPosAux nxt.blackHand nxt.whiteHand with
      | false => rw [hEqB] at hSome; simp at hSome
      | true =>
          rw [hEqB] at hSome
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hSome
          rcases hSome with ⟨rfl, rfl⟩
          have hEq := (same_full_position_iff_eq startPos nxt).mp hEqB
          subst hEq
          exact ⟨rfl, rfl, hNodup, fun _ hx => hx, Nat.le_refl 0⟩
  | cons m ms ih =>
      simp only [pvStatesFrom] at hPv
      cases hStep : applyFutsuuStep startPos m with
      | none => rw [hStep] at hPv; simp at hPv
      | some mid =>
          rw [hStep] at hPv
          dsimp only at hPv
          cases hRest : pvStatesFrom mid ms with
          | none => rw [hRest] at hPv; simp at hPv
          | some ss =>
              rw [hRest] at hPv
              simp only [Option.some.injEq] at hPv
              subst hPv
              rcases List.nodup_cons.mp hNodup with ⟨hNotInSs, hNodupSs⟩
              simp only [findSamePosPrefix] at hSome
              cases hEqB : Generated.same_full_position startPos.toPosAux startPos.blackHand startPos.whiteHand
                  nxt.toPosAux nxt.blackHand nxt.whiteHand with
              | true =>
                  rw [hEqB] at hSome
                  simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hSome
                  rcases hSome with ⟨rfl, rfl⟩
                  have hEq := (same_full_position_iff_eq startPos nxt).mp hEqB
                  subst hEq
                  refine ⟨rfl, rfl, by simp, ?_, by simp⟩
                  intro x hx
                  simp only [List.mem_singleton] at hx
                  subst hx
                  exact List.mem_cons_self
              | false =>
                  rw [hEqB] at hSome
                  simp only [Bool.false_eq_true, ↓reduceIte] at hSome
                  cases hSub : findSamePosPrefix ms ss nxt with
                  | none => rw [hSub] at hSome; simp at hSome
                  | some pair =>
                      rw [hSub] at hSome
                      rcases pair with ⟨pm', ps'⟩
                      simp only [Option.some.injEq, Prod.mk.injEq] at hSome
                      rcases hSome with ⟨rfl, rfl⟩
                      obtain ⟨hPv', hLast', hNodup', hSub', hLen'⟩ := ih hRest hNodupSs hSub
                      have hPsNe : ps' ≠ [] := by
                        intro hNil; rw [hNil] at hLast'; simp at hLast'
                      refine ⟨?_, ?_, ?_, ?_, ?_⟩
                      · simp [pvStatesFrom, hStep, hPv']
                      · rw [getLast?_cons_of_ne_nil startPos hPsNe]; exact hLast'
                      · rw [List.nodup_cons]
                        exact ⟨fun hm => hNotInSs (hSub' startPos hm), hNodup'⟩
                      · intro x hx
                        rcases List.mem_cons.mp hx with rfl | hInPs'
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem startPos (hSub' x hInPs')
                      · simp only [List.length_cons]; omega

/-- Walk remaining moves `remMoves` from `cur`, splicing out any repeated full `FutsuuPos`. -/
def splicePvWalk (accMoves : List Movement) (accStates : List FutsuuPos) (cur : FutsuuPos) :
    List Movement → Option (List Movement × List FutsuuPos × FutsuuPos)
  | [] => some (accMoves, accStates, cur)
  | m :: rest =>
      match applyFutsuuStep cur m with
      | none => none
      | some nxt =>
          match findSamePosPrefix accMoves accStates nxt with
          | some (pm, ps) => splicePvWalk pm ps nxt rest
          | none => splicePvWalk (accMoves ++ [m]) (accStates ++ [nxt]) nxt rest

/-- Exact mirror of Rust's `splice_pv_duplicate_positions`:
    splices out every duplicate full position along `pv` using `Generated.same_full_position`. -/
def splicePvCycles (root : FutsuuPos) (pv : List Movement) : List Movement :=
  match splicePvWalk [] [root] root pv with
  | some (outMoves, _, _) => outMoves
  | none => pv

private theorem splicePvWalk_sound
    {root cur finalPos : FutsuuPos}
    {accMoves remMoves : List Movement}
    {accStates remStates : List FutsuuPos}
    (hAccPv : pvStatesFrom root accMoves = some accStates)
    (hAccLast : accStates.getLast? = some cur)
    (hAccNodup : accStates.Nodup)
    (hRemPv : pvStatesFrom cur remMoves = some remStates)
    (hRemLast : remStates.getLast? = some finalPos) :
    ∃ outMoves outStates,
      splicePvWalk accMoves accStates cur remMoves = some (outMoves, outStates, finalPos) ∧
      pvStatesFrom root outMoves = some outStates ∧
      outStates.getLast? = some finalPos ∧
      outStates.Nodup ∧
      outMoves.length ≤ accMoves.length + remMoves.length := by
  induction remMoves generalizing accMoves accStates cur remStates with
  | nil =>
      simp only [pvStatesFrom, Option.some.injEq] at hRemPv
      subst hRemPv
      simp only [List.getLast?_singleton, Option.some.injEq] at hRemLast
      subst hRemLast
      refine ⟨accMoves, accStates, rfl, hAccPv, hAccLast, hAccNodup, by omega⟩
  | cons m rest ih =>
      simp only [pvStatesFrom] at hRemPv
      cases hStep : applyFutsuuStep cur m with
      | none => rw [hStep] at hRemPv; simp at hRemPv
      | some nxt =>
          rw [hStep] at hRemPv
          dsimp only at hRemPv
          cases hRest : pvStatesFrom nxt rest with
          | none => rw [hRest] at hRemPv; simp at hRemPv
          | some restStates =>
              rw [hRest] at hRemPv
              simp only [Option.some.injEq] at hRemPv
              subst hRemPv
              obtain ⟨hRestNe, _, _⟩ := pvStatesFrom_head_and_length hRest
              rw [getLast?_cons_of_ne_nil cur hRestNe] at hRemLast
              simp only [splicePvWalk, hStep]
              cases hFind : findSamePosPrefix accMoves accStates nxt with
              | some pair =>
                  rcases pair with ⟨pm, ps⟩
                  obtain ⟨hPmPv, hPsLast, hPsNodup, _, hPmLen⟩ :=
                    findSamePosPrefix_some hAccPv hAccNodup hFind
                  obtain ⟨outMoves, outStates, hWalk, hOutPv, hOutLast, hOutNodup, hOutLen⟩ :=
                    ih hPmPv hPsLast hPsNodup hRest hRemLast
                  refine ⟨outMoves, outStates, hWalk, hOutPv, hOutLast, hOutNodup, ?_⟩
                  simp only [List.length_cons]
                  omega
              | none =>
                  obtain ⟨_, _, hAccLen⟩ := pvStatesFrom_head_and_length hAccPv
                  have hNotMem := findSamePosPrefix_none hAccLen hFind
                  have hAppPv := pvStatesFrom_append_step hAccPv hAccLast hStep
                  have hAppLast := getLast?_append_singleton accStates nxt
                  have hAppNodup := nodup_append_singleton hAccNodup hNotMem
                  obtain ⟨outMoves, outStates, hWalk, hOutPv, hOutLast, hOutNodup, hOutLen⟩ :=
                    ih hAppPv hAppLast hAppNodup hRest hRemLast
                  refine ⟨outMoves, outStates, hWalk, hOutPv, hOutLast, hOutNodup, ?_⟩
                  simp only [List.length_append, List.length_cons, List.length_nil] at hOutLen ⊢
                  omega

/-- **Loop-Splicing Canonicalizer Soundness & Full-Position `Nodup` (`splicePvCycles_sound_and_nodup`)**:
    For any valid checkmating PV `pv` from `root`, `splicePvCycles root pv` (mirroring Rust's
    `splice_pv_duplicate_positions` via transpiled `Generated.same_full_position`) produces an
    odd-length valid checkmating PV whose full visited position sequence `states'` satisfies
    `states'.Nodup` (contains **zero identical full positions** `(board, blackHand, whiteHand, turn)`),
    with no reliance on Zobrist hash collision freedom! -/
theorem splicePvCycles_sound_and_nodup
    {root : FutsuuPos} {pv : List Movement} {states : List FutsuuPos}
    (hValidPv : IsValidCheckmatingPv root pv states) :
    ∃ states',
      IsValidCheckmatingPv root (splicePvCycles root pv) states' ∧
      states'.Nodup ∧
      kernelStatesNoDup states' = true ∧
      (splicePvCycles root pv).length ≤ pv.length ∧
      (splicePvCycles root pv).length % 2 = 1 := by
  rcases hValidPv with ⟨hRootTurn, hPv, lastPos, hLast, hLastTurn, hCheckmate⟩
  obtain ⟨outMoves, outStates, hWalk, hOutPv, hOutLast, hOutNodup, hOutLen⟩ :=
    splicePvWalk_sound (accMoves := []) (accStates := [root]) (cur := root)
      rfl rfl (by simp) hPv hLast
  have hSpliceEq : splicePvCycles root pv = outMoves := by
    unfold splicePvCycles
    rw [hWalk]
  rw [hSpliceEq]
  have hOutValid : IsValidCheckmatingPv root outMoves outStates :=
    ⟨hRootTurn, hOutPv, lastPos, hOutLast, hLastTurn, hCheckmate⟩
  refine ⟨outStates, hOutValid, hOutNodup, (kernelStatesNoDup_iff_nodup outStates).mpr hOutNodup,
    by simpa using hOutLen, isValidCheckmatingPv_odd_length hOutValid⟩

/-- **Combined E2E Solver & Duplicate-Free Output PV Soundness (`futsuu_e2e_mate_and_pv_nodup`)**:
    When `futsuu` proves `Mate` at `root` via `TBase` and extracts a checkmating PV `pv`,
    1. `IsMateOr root` holds (there exists a complete forced-checkmate strategy against all evasions), AND
    2. the canonicalized output procedure `pv' := splicePvCycles root pv` is a legal odd-length
       checkmating sequence whose full visited state sequence `states'` (`length = pv'.length + 1`)
       contains **no duplicate full positions** (`states'.Nodup`). -/
theorem futsuu_e2e_mate_and_pv_nodup
    (root : FutsuuPos)
    (hValidRoot : ValidFutsuuBlackPos root)
    (zfn : (Square → Cell) → Color → UInt64)
    (hZob : ZobristSound zfn)
    (st : SolverState)
    (hTrace : SolverTrace root zfn {} st)
    (c : TBaseCard)
    (hMem : c ∈ st.cards)
    (hZMatch : c.zkey = zfn root.board .black)
    (hVerdict : Generated.eval_card_verdict root.blackHand c.mkey c.isMate c.isNoMate = .mate)
    {pv : List Movement} {states : List FutsuuPos}
    (hValidPv : IsValidCheckmatingPv root pv states) :
    IsMateOr root ∧
    ∃ states',
      IsValidCheckmatingPv root (splicePvCycles root pv) states' ∧
      states'.Nodup ∧
      kernelStatesNoDup states' = true ∧
      (splicePvCycles root pv).length % 2 = 1 := by
  have hMate := (futsuu_solver_e2e_sound root hValidRoot zfn hZob st hTrace c hMem hZMatch).1 hVerdict
  obtain ⟨states', hVPv', hNodup', hKNoDup', _, hOdd'⟩ := splicePvCycles_sound_and_nodup hValidPv
  exact ⟨hMate, states', hVPv', hNodup', hKNoDup', hOdd'⟩

-- ============================================================================
-- 8. Axiom Verification Guards (`[propext, Classical.choice, Quot.sound]` only)
-- ============================================================================

/-- info: 'Fmrs.Proofs.gen_futsuu_checks_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gen_futsuu_checks_correct

/-- info: 'Fmrs.Proofs.uchifuzume_kernel_eq_and_board_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms uchifuzume_kernel_eq_and_board_only

/-- info: 'Fmrs.Proofs.proof_koma_leaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proof_koma_leaf_sound

/-- info: 'Fmrs.Proofs.proof_koma_or_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proof_koma_or_sound

/-- info: 'Fmrs.Proofs.proof_koma_and_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proof_koma_and_sound

/-- info: 'Fmrs.Proofs.futile_drop_and_card_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms futile_drop_and_card_sound

/-- info: 'Fmrs.Proofs.proof_tbase_mkey_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proof_tbase_mkey_sound

/-- info: 'Fmrs.Proofs.disproof_koma_leaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disproof_koma_leaf_sound

/-- info: 'Fmrs.Proofs.disproof_koma_or_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disproof_koma_or_sound

/-- info: 'Fmrs.Proofs.disproof_koma_and_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms disproof_koma_and_sound

/-- info: 'Fmrs.Proofs.futsuu_solver_e2e_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms futsuu_solver_e2e_sound

/-- info: 'Fmrs.Proofs.same_full_position_iff_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms same_full_position_iff_eq

/-- info: 'Fmrs.Proofs.kernelStatesNoDup_iff_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kernelStatesNoDup_iff_nodup

/-- info: 'Fmrs.Proofs.pv_pos_eq_of_zkey_blackHand_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pv_pos_eq_of_zkey_blackHand_eq

/-- info: 'Fmrs.Proofs.splicePvCycles_sound_and_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms splicePvCycles_sound_and_nodup

/-- info: 'Fmrs.Proofs.futsuu_e2e_mate_and_pv_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms futsuu_e2e_mate_and_pv_nodup

end Fmrs.Proofs
