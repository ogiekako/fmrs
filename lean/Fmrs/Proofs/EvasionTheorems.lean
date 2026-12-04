import Fmrs.Proofs.Theorems
import Fmrs.Proofs.EvasionBoardLemmas
import Fmrs.Proofs.EvasionPhases

namespace Fmrs.Proofs

/-!
# Main Correctness Theorems for Check Detection & Evasion Generation (`EvasionTheorems.lean`)

Establishes for `Fmrs.Generated` (`evasion_kernel.rs`):
1. **Check Detection (`find_attacker`)**:
   - `find_attacker_isSome_eq` / `find_attacker_none_iff`: exact equivalence with `Spec.isKingAttacked`.
   - `find_attacker_valid` / `find_attacker_exists_of_validEvasionPos`: exact single/double-check `ValidAttacker` invariant.
2. **Check Evasion & Counter-Check Evasion (`gen_evasions`)**:
   - `gen_evasions_sound`: every emitted move has valid hints (`Spec.ValidTurnHints`) and is a legal evasion (`Spec.IsLegalEvasion`).
   - `gen_evasions_complete`: every legal evasion in `Spec.IsLegalEvasion` is emitted.
   - `gen_evasions_nodup` & `gen_evasions_hinted_nodup`: no duplicate moves are emitted (`List.Nodup`).
   - `gen_evasions_nil_iff_no_legal_evasion`: empty output iff mate (no legal evasions exist).
3. **Full `black::advance` Unification (`black_advance_full`)**:
   - Combines `find_attacker`, `gen_evasions` (`shouldReturnCheck = true`), and `gen_black_checks` to prove soundness, completeness, and `Nodup` across all Black-to-move positions regardless of whether Black's king is initially in check.
-/

-- ============================================================================
-- 1. `find_attacker` Existence Corollary on `ValidEvasionPos`
-- ============================================================================

theorem find_attacker_exists_of_validEvasionPos {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec) :
    ∃ att,
      Generated.find_attacker pos pos.turn false = some att ∧
      ValidAttacker pos.spec.board pos.turn pos.must_turn_king_pos att := by
  have ⟨_, hTkUniqIff, hTkKp⟩ := must_turn_king_pos_spec hValid
  have hUniq : ∀ s1 s2,
      pos.spec.board s1 = .piece pos.turn .king →
      pos.spec.board s2 = .piece pos.turn .king → s1 = s2 := by
    intro s1 s2 h1 h2
    exact ((hTkUniqIff s1).mp h1).trans ((hTkUniqIff s2).mp h2).symm
  have hSome : (Generated.find_attacker pos pos.turn false).isSome = true := by
    rw [find_attacker_isSome_eq pos pos.turn false hUniq]
    exact hValid.turnInCheck
  cases hFind : Generated.find_attacker pos pos.turn false with
  | none => rw [hFind] at hSome; contradiction
  | some att =>
      exact ⟨att, rfl, find_attacker_valid pos pos.turn pos.must_turn_king_pos att hTkKp hFind⟩

-- ============================================================================
-- 2. Master Membership Equivalence for `Generated.gen_evasions`
-- ============================================================================

@[simp] private theorem att_first_pos_eq (att : Attacker) : att.first_pos = att.pos := rfl
@[simp] private theorem att_first_kind_eq (att : Attacker) : att.first_kind = att.kind := rfl

/-- **Main Theorem 1 (Evasion Soundness & Hint Validity)**:
    For any well-formed position in check (`Spec.ValidEvasionPos`) and valid `Attacker`
    descriptor (`ValidAttacker`), every hinted move emitted by `Generated.gen_evasions`
    has accurate kind/capture hints and satisfies `Spec.IsLegalEvasion`. -/
theorem gen_evasions_sound (pos : PositionAux)
    (hValid : Spec.ValidEvasionPos pos.spec)
    (att : Attacker)
    (hAtt : ValidAttacker pos.spec.board pos.turn pos.must_turn_king_pos att)
    (shouldReturnCheck : Bool) :
    ∀ hm ∈ Generated.gen_evasions pos att shouldReturnCheck,
      Spec.ValidTurnHints pos.spec hm ∧
      Spec.IsLegalEvasion pos.spec shouldReturnCheck hm.core := by
  have ⟨htkAt, _, _⟩ := must_turn_king_pos_spec hValid
  let turn := pos.turn
  let king_pos := pos.must_turn_king_pos
  let non_king_turn := (pos.color_bb turn).without king_pos
  let between_bb := Generated.checker_between king_pos att.pos att.kind
  intro hm hMem
  unfold Generated.gen_evasions at hMem
  dsimp only [toIterList_bitboard, att_first_pos_eq, att_first_kind_eq] at hMem
  change hm ∈ Generated.gen_king_evasions pos shouldReturnCheck ++
    (if !att.has_double_check then
      if att.kind.isLinePiece then
        Generated.gen_interposition_drops pos turn king_pos att.pos shouldReturnCheck ++
          (if !non_king_turn.isEmpty then
            callGenMoveEvasionsTo pos att.pos shouldReturnCheck ++
              between_bb.toList.flatMap (fun bsq => callGenMoveEvasionsTo pos bsq shouldReturnCheck)
          else [])
      else
        if !non_king_turn.isEmpty then
          callGenMoveEvasionsTo pos att.pos shouldReturnCheck
        else []
    else []) at hMem
  rw [List.mem_append] at hMem
  rcases hMem with hKing | hNonKing
  · -- Phase 1: King evasions
    rcases (mem_gen_king_evasions_iff hValid shouldReturnCheck hm).mp hKing with
      ⟨dst, rfl, hNotBS, hKingPow, hSafe, hRet⟩
    refine ⟨⟨htkAt, rfl⟩, ?_⟩
    exact (king_move_isLegalEvasion_iff hValid shouldReturnCheck dst false).mpr
      ⟨rfl, hNotBS, hKingPow, hSafe, hRet⟩
  · -- Phase 2: Non-king drops, captures, and interpositions (only when `!att.has_double_check`)
    cases hdc : att.has_double_check
    · simp only [hdc, Bool.not_false, ↓reduceIte] at hNonKing
      cases hLine : att.kind.isLinePiece
      · -- Non-line attacker: capture at `att.pos` only
        simp only [hLine, Bool.false_eq_true, ↓reduceIte] at hNonKing
        split at hNonKing <;> try (simp at hNonKing; done)
        rcases (mem_gen_move_evasions_to_iff pos att.pos shouldReturnCheck hm).mp hNonKing with
          ⟨src, k, pr, fk, rfl, hSrc, hkNeKing, hMove, hPin, hProm, hRet⟩
        have hNeTk : src ≠ king_pos := by
          intro heq; rw [heq, htkAt] at hSrc; cases hSrc; exact hkNeKing rfl
        refine ⟨⟨hSrc, rfl⟩, ?_⟩
        exact (non_king_move_isLegalEvasion_iff hValid hAtt shouldReturnCheck hNeTk att.pos pr).mpr
          ⟨hdc, Or.inl rfl, k, fk, hSrc, hkNeKing, hMove, hPin, hProm, hRet⟩
      · -- Line attacker: interposition drops ++ non-king moves to `att.pos` and `between_bb`
        simp only [hLine, ↓reduceIte, List.mem_append] at hNonKing
        have hBetEq : ∀ sq, between_bb.contains sq = betweenPred king_pos att.pos sq :=
          contains_checker_between_eq_betweenPred hAtt.firstAttacks hLine
        rcases hNonKing with hDrop | hMoves
        · rcases (mem_gen_interposition_drops_iff pos turn king_pos att.pos shouldReturnCheck hm).mp hDrop with
            ⟨dst, kind, rfl, hInBet, hHandK, hHasH, hNoNifu, hMov, hRet⟩
          refine ⟨trivial, ?_⟩
          exact (drop_isLegalEvasion_iff hValid hAtt shouldReturnCheck dst kind).mpr
            ⟨hdc, hLine, hInBet, hHandK, hHasH, hNoNifu, hMov, hRet⟩
        · split at hMoves <;> try (simp at hMoves; done)
          rw [List.mem_append] at hMoves
          rcases hMoves with hCap | hBlk
          · rcases (mem_gen_move_evasions_to_iff pos att.pos shouldReturnCheck hm).mp hCap with
              ⟨src, k, pr, fk, rfl, hSrc, hkNeKing, hMove, hPin, hProm, hRet⟩
            have hNeTk : src ≠ king_pos := by
              intro heq; rw [heq, htkAt] at hSrc; cases hSrc; exact hkNeKing rfl
            refine ⟨⟨hSrc, rfl⟩, ?_⟩
            exact (non_king_move_isLegalEvasion_iff hValid hAtt shouldReturnCheck hNeTk att.pos pr).mpr
              ⟨hdc, Or.inl rfl, k, fk, hSrc, hkNeKing, hMove, hPin, hProm, hRet⟩
          · rw [List.mem_flatMap] at hBlk
            rcases hBlk with ⟨bsq, hMemBet, hTo⟩
            have hBet : betweenPred king_pos att.pos bsq = true := by
              rw [← hBetEq bsq]
              exact (BitBoard.mem_toList between_bb bsq).mp hMemBet
            rcases (mem_gen_move_evasions_to_iff pos bsq shouldReturnCheck hm).mp hTo with
              ⟨src, k, pr, fk, rfl, hSrc, hkNeKing, hMove, hPin, hProm, hRet⟩
            have hNeTk : src ≠ king_pos := by
              intro heq; rw [heq, htkAt] at hSrc; cases hSrc; exact hkNeKing rfl
            refine ⟨⟨hSrc, rfl⟩, ?_⟩
            exact (non_king_move_isLegalEvasion_iff hValid hAtt shouldReturnCheck hNeTk bsq pr).mpr
              ⟨hdc, Or.inr ⟨hLine, hBet⟩, k, fk, hSrc, hkNeKing, hMove, hPin, hProm, hRet⟩
    · simp [hdc] at hNonKing

/-- **Main Theorem 2 (Evasion Completeness)**:
    Every `m : Movement` satisfying `Spec.IsLegalEvasion` is emitted by `Generated.gen_evasions`. -/
theorem gen_evasions_complete (pos : PositionAux)
    (hValid : Spec.ValidEvasionPos pos.spec)
    (att : Attacker)
    (hAtt : ValidAttacker pos.spec.board pos.turn pos.must_turn_king_pos att)
    (shouldReturnCheck : Bool) :
    ∀ m : Movement,
      Spec.IsLegalEvasion pos.spec shouldReturnCheck m →
        m ∈ (Generated.gen_evasions pos att shouldReturnCheck).map HintedMovement.core := by
  let turn := pos.turn
  let king_pos := pos.must_turn_king_pos
  let non_king_turn := (pos.color_bb turn).without king_pos
  let between_bb := Generated.checker_between king_pos att.pos att.kind
  intro m hLeg
  cases m with
  | drop dst kind =>
      rcases (drop_isLegalEvasion_iff hValid hAtt shouldReturnCheck dst kind).mp hLeg with
        ⟨hdc, hLine, hBet, hHandK, hHasH, hNoNifu, hMov, hRet⟩
      rw [List.mem_map]
      refine ⟨.drop dst kind, ?_, rfl⟩
      unfold Generated.gen_evasions
      dsimp only [toIterList_bitboard, att_first_pos_eq, att_first_kind_eq]
      rw [List.mem_append]
      right
      simp only [hdc, Bool.not_false, ↓reduceIte, hLine, List.mem_append]
      left
      exact (mem_gen_interposition_drops_iff pos turn king_pos att.pos shouldReturnCheck _).mpr
        ⟨dst, kind, rfl, hBet, hHandK, hHasH, hNoNifu, hMov, hRet⟩
  | move src dst promote =>
      by_cases hIsTk : src = king_pos
      · -- King evasion
        subst hIsTk
        rcases (king_move_isLegalEvasion_iff hValid shouldReturnCheck dst promote).mp hLeg with
          ⟨rfl, hNotBS, hKingPow, hSafe, hRet⟩
        rw [List.mem_map]
        refine ⟨.move pos.must_turn_king_pos .king dst false (pos.get_kind dst), ?_, rfl⟩
        unfold Generated.gen_evasions
        rw [List.mem_append]
        left
        exact (mem_gen_king_evasions_iff hValid shouldReturnCheck _).mpr
          ⟨dst, rfl, hNotBS, hKingPow, hSafe, hRet⟩
      · -- Non-king evasion
        rcases (non_king_move_isLegalEvasion_iff hValid hAtt shouldReturnCheck hIsTk dst promote).mp hLeg with
          ⟨hdc, hInt, k, fk, hSrc, hkNeKing, hMove, hPin, hProm, hRet⟩
        have hNKT : (!non_king_turn.isEmpty) = true :=
          non_king_turn_not_isEmpty_of_piece hValid hSrc hkNeKing
        have hInMoveTo : HintedMovement.move src k dst promote (pos.get_kind dst) ∈
            callGenMoveEvasionsTo pos dst shouldReturnCheck :=
          (mem_gen_move_evasions_to_iff pos dst shouldReturnCheck _).mpr
            ⟨src, k, promote, fk, rfl, hSrc, hkNeKing, hMove, hPin, hProm, hRet⟩
        rw [List.mem_map]
        refine ⟨.move src k dst promote (pos.get_kind dst), ?_, rfl⟩
        unfold Generated.gen_evasions
        dsimp only [toIterList_bitboard, att_first_pos_eq, att_first_kind_eq]
        change _ ∈ Generated.gen_king_evasions pos shouldReturnCheck ++
          (if !att.has_double_check then
            if att.kind.isLinePiece then
              Generated.gen_interposition_drops pos turn king_pos att.pos shouldReturnCheck ++
                (if !non_king_turn.isEmpty then
                  callGenMoveEvasionsTo pos att.pos shouldReturnCheck ++
                    between_bb.toList.flatMap (fun bsq => callGenMoveEvasionsTo pos bsq shouldReturnCheck)
                else [])
            else
              if !non_king_turn.isEmpty then
                callGenMoveEvasionsTo pos att.pos shouldReturnCheck
              else []
          else [])
        rw [List.mem_append]
        right
        simp only [hdc, Bool.not_false, ↓reduceIte]
        rcases hInt with rfl | ⟨hLine, hBet⟩
        · cases hLine : att.kind.isLinePiece
          · simp [hNKT, hInMoveTo]
          · simp only [↓reduceIte, List.mem_append, hNKT]
            exact Or.inr (Or.inl hInMoveTo)
        · have hInBet : dst ∈ between_bb.toList := by
            rw [BitBoard.mem_toList,
                contains_checker_between_eq_betweenPred hAtt.firstAttacks hLine dst]
            exact hBet
          simp only [hLine, ↓reduceIte, List.mem_append, hNKT, List.mem_flatMap]
          exact Or.inr (Or.inr ⟨dst, hInBet, hInMoveTo⟩)

/-- **Main Theorem 3 (Evasion No-Duplicates on `Movement`)**:
    `Generated.gen_evasions` never emits two moves with the same `Movement` identity. -/
theorem gen_evasions_nodup (pos : PositionAux)
    (hValid : Spec.ValidEvasionPos pos.spec)
    (att : Attacker) (shouldReturnCheck : Bool) :
    ((Generated.gen_evasions pos att shouldReturnCheck).map HintedMovement.core).Nodup :=
  nodup_gen_evasions_core hValid att shouldReturnCheck

/-- Corollary: the hinted list returned by `Generated.gen_evasions` itself has no duplicates. -/
theorem gen_evasions_hinted_nodup (pos : PositionAux)
    (hValid : Spec.ValidEvasionPos pos.spec)
    (att : Attacker) (shouldReturnCheck : Bool) :
    (Generated.gen_evasions pos att shouldReturnCheck).Nodup :=
  nodup_of_nodup_map HintedMovement.core (gen_evasions_nodup pos hValid att shouldReturnCheck)

/-- **Checkmate Characterization Corollary**:
    `Generated.gen_evasions` returns `[]` iff no legal evasion exists in `Spec.IsLegalEvasion`. -/
theorem gen_evasions_nil_iff_no_legal_evasion (pos : PositionAux)
    (hValid : Spec.ValidEvasionPos pos.spec)
    (att : Attacker)
    (hAtt : ValidAttacker pos.spec.board pos.turn pos.must_turn_king_pos att)
    (shouldReturnCheck : Bool) :
    Generated.gen_evasions pos att shouldReturnCheck = [] ↔
      ∀ m, ¬ Spec.IsLegalEvasion pos.spec shouldReturnCheck m := by
  constructor
  · intro hNil m hLeg
    have hMem := gen_evasions_complete pos hValid att hAtt shouldReturnCheck m hLeg
    rw [hNil] at hMem
    simp at hMem
  · intro hNo
    cases hList : Generated.gen_evasions pos att shouldReturnCheck with
    | nil => rfl
    | cons hm rest =>
        exfalso
        have hSound := gen_evasions_sound pos hValid att hAtt shouldReturnCheck hm (by rw [hList]; simp)
        exact hNo hm.core hSound.2

-- ============================================================================
-- 3. Unification of `black::advance` (Normal Check Gen + Counter-Check Evasion)
-- ============================================================================

theorem applyTurnMove_black_eq_applyBlackMove (p : Spec.SpecPos)
    (hTurn : p.turn = .black) (m : Movement) :
    Spec.applyTurnMove p m = Spec.applyBlackMove p m := by
  unfold Spec.applyTurnMove Spec.applyBlackMove
  rw [hTurn]
  cases m with
  | drop dst k => rfl
  | move src dst promote =>
      dsimp only [Color.opposite]
      cases hc : p.board src with
      | empty => rfl
      | stone => rfl
      | piece c k =>
          cases c with
          | white => rfl
          | black =>
              cases hd : p.board dst with
              | empty => rfl
              | stone => rfl
              | piece cd kd => cases cd <;> rfl

/-- When `p.turn = .black`, counter-check evasion (`shouldReturnCheck = true`) is identical
    to `Spec.IsLegalCheck`. -/
theorem isLegalEvasion_black_true_iff_isLegalCheck (p : Spec.SpecPos)
    (hTurn : p.turn = .black) (m : Movement) :
    Spec.IsLegalEvasion p true m ↔ Spec.IsLegalCheck p m := by
  unfold Spec.IsLegalEvasion Spec.isLegalEvasionB Spec.IsLegalCheck Spec.isLegalCheckB
  rw [applyTurnMove_black_eq_applyBlackMove p hTurn m, hTurn]
  dsimp only [Color.opposite]
  cases Spec.applyBlackMove p m with
  | none => rfl
  | some board' =>
      simp [Bool.and_comm]

/-- Well-formedness preconditions on ANY Black-to-move position entering `black::advance`
    (whether Black's own king is currently in check or not). -/
structure ValidAnyBlackPos (p : Spec.SpecPos) : Prop where
  turnIsBlack : p.turn = .black
  whiteKingExists : ∃ wk, p.board wk = .piece .white .king ∧
    ∀ sq, p.board sq = .piece .white .king → sq = wk
  blackKingUnique : ∀ sq1 sq2,
    p.board sq1 = .piece .black .king → p.board sq2 = .piece .black .king → sq1 = sq2
  handValid : ∀ c k, Spec.hasHand p c k = true → k.isHandKind = true
  whiteNotInCheck : Spec.isKingAttacked p.board .white = false

/-- Pure model of the full `black::advance` dispatcher in `black.rs`
    (`if let Some(att) = attacker(pos, BLACK, false) { gen_evasions(pos, att, true) } else { gen_black_checks(pos) }`). -/
def black_advance_full (pos : PositionAux) : List HintedMovement :=
  match Generated.find_attacker pos .black false with
  | some att => Generated.gen_evasions pos att true
  | none => Generated.gen_black_checks pos

private theorem validEvasionPos_of_black_in_check {pos : PositionAux}
    (hAny : ValidAnyBlackPos pos.spec)
    (hInCheck : Spec.isKingAttacked pos.spec.board .black = true) :
    Spec.ValidEvasionPos pos.spec := by
  have hBkEx : ∃ bk, pos.spec.board bk = .piece .black .king ∧
      ∀ sq, pos.spec.board sq = .piece .black .king → sq = bk := by
    have hInCheck' := hInCheck
    unfold Spec.isKingAttacked at hInCheck'
    rw [List.any_eq_true] at hInCheck'
    rcases hInCheck' with ⟨bk, _, hbkConj⟩
    rw [Bool.and_eq_true, beq_iff_eq] at hbkConj
    exact ⟨bk, hbkConj.1, fun sq hsq => hAny.blackKingUnique sq bk hsq hbkConj.1⟩
  refine {
    turnKingExists := by rw [hAny.turnIsBlack]; exact hBkEx
    oppKingUnique := by
      rw [hAny.turnIsBlack]; dsimp only [Color.opposite]
      rcases hAny.whiteKingExists with ⟨wk, _, hUniq⟩
      intro s1 s2 h1 h2
      exact (hUniq s1 h1).trans (hUniq s2 h2).symm
    handValid := hAny.handValid
    turnInCheck := by rw [hAny.turnIsBlack]; exact hInCheck
    oppNotInCheck := by rw [hAny.turnIsBlack]; exact hAny.whiteNotInCheck
  }

private theorem validBlackPos_of_black_not_in_check {pos : PositionAux}
    (hAny : ValidAnyBlackPos pos.spec)
    (hNotInCheck : Spec.isKingAttacked pos.spec.board .black = false) :
    Spec.ValidBlackPos pos.spec := {
  whiteKingExists := hAny.whiteKingExists
  blackKingUnique := hAny.blackKingUnique
  handValid := fun k hk => hAny.handValid .black k hk
  whiteNotInCheck := hAny.whiteNotInCheck
  blackNotInCheck := hNotInCheck
}

/-- **Unified Full `black::advance` Theorem**:
    Across both normal positions (`find_attacker = none` → `gen_black_checks`) and
    counter-check positions (`find_attacker = some att` → `gen_evasions pos att true`),
    `black_advance_full` is sound (with valid hints), complete, and duplicate-free
    with respect to `Spec.IsLegalCheck`. -/
theorem black_advance_full_correct (pos : PositionAux) (hAny : ValidAnyBlackPos pos.spec) :
    (∀ hm ∈ black_advance_full pos,
      Spec.ValidHints pos.spec hm ∧ Spec.IsLegalCheck pos.spec hm.core) ∧
    (∀ m : Movement,
      Spec.IsLegalCheck pos.spec m → m ∈ (black_advance_full pos).map HintedMovement.core) ∧
    ((black_advance_full pos).map HintedMovement.core).Nodup := by
  unfold black_advance_full
  cases hFind : Generated.find_attacker pos .black false with
  | none =>
      have hNotInCheck := (find_attacker_none_iff pos .black false hAny.blackKingUnique).mp hFind
      have hVB := validBlackPos_of_black_not_in_check hAny hNotInCheck
      exact ⟨gen_black_checks_sound pos hVB,
             gen_black_checks_complete pos hVB,
             gen_black_checks_nodup pos hVB⟩
  | some att =>
      have hSome : (Generated.find_attacker pos .black false).isSome = true := by simp [hFind]
      rw [find_attacker_isSome_eq pos .black false hAny.blackKingUnique] at hSome
      have hVE := validEvasionPos_of_black_in_check hAny hSome
      have ⟨_, _, hTkKp⟩ := must_turn_king_pos_spec hVE
      have hTurnEq : pos.turn = .black := hAny.turnIsBlack
      have hFindTurn : Generated.find_attacker pos pos.turn false = some att := by
        rwa [hTurnEq]
      have hAtt := find_attacker_valid pos pos.turn pos.must_turn_king_pos att hTkKp hFindTurn
      refine ⟨?_, ?_, gen_evasions_nodup pos hVE att true⟩
      · intro hm hMem
        have ⟨hVH, hLegE⟩ := gen_evasions_sound pos hVE att hAtt true hm hMem
        have hHints : Spec.ValidHints pos.spec hm := by
          cases hm with
          | drop _ _ => trivial
          | move src sk dst pr ck =>
              unfold Spec.ValidTurnHints at hVH
              rw [hAny.turnIsBlack] at hVH
              exact hVH
        exact ⟨hHints, (isLegalEvasion_black_true_iff_isLegalCheck pos.spec hAny.turnIsBlack hm.core).mp hLegE⟩
      · intro m hLegC
        have hLegE := (isLegalEvasion_black_true_iff_isLegalCheck pos.spec hAny.turnIsBlack m).mpr hLegC
        exact gen_evasions_complete pos hVE att hAtt true m hLegE

-- ============================================================================
-- 4. Axiom Verification Guards (`[propext, Classical.choice, Quot.sound]` only)
-- ============================================================================

/-- info: 'Fmrs.Proofs.find_attacker_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms find_attacker_none_iff

/-- info: 'Fmrs.Proofs.find_attacker_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms find_attacker_valid

/-- info: 'Fmrs.Proofs.gen_evasions_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gen_evasions_sound

/-- info: 'Fmrs.Proofs.gen_evasions_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gen_evasions_complete

/-- info: 'Fmrs.Proofs.gen_evasions_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gen_evasions_nodup

/-- info: 'Fmrs.Proofs.gen_evasions_hinted_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gen_evasions_hinted_nodup

/-- info: 'Fmrs.Proofs.gen_evasions_nil_iff_no_legal_evasion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gen_evasions_nil_iff_no_legal_evasion

/-- info: 'Fmrs.Proofs.black_advance_full_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms black_advance_full_correct

end Fmrs.Proofs
