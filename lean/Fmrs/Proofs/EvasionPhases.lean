import Fmrs.Proofs.EvasionDefs

namespace Fmrs.Proofs

/-!
# Check Evasion Phase Characterization & No-Duplicates (`EvasionPhases.lean`)

Proves exact membership (`↔`) and `Nodup` (on `Movement` cores) for:
1. `ordered_between`, `king_then_king_or_night_power`, `king_zone_{lance,bishop,rook}_power`,
   and `Generated.checker_between`
2. `Generated.gen_king_evasions`
3. `Generated.gen_interposition_drops`
4. `Generated.gen_move_evasions_to`
5. `Generated.gen_evasions`
-/

-- ============================================================================
-- 1. Geometric & Zone Power Helpers (`king_zone_*_power`, `checker_between`)
-- ============================================================================

theorem mem_ordered_between_iff (a b sq : Square) :
    sq ∈ ordered_between a b ↔ betweenPred a b sq = true := by
  unfold ordered_between betweenPred
  dsimp only
  split
  · simp
  · split
    · simp
    · simp only [List.mem_filterMap, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨m, hm, hOpt⟩
        split at hOpt
        · next hklt =>
          rw [sqAtInt_eq_some_iff] at hOpt
          exact ⟨m, hm, ⟨hklt, hOpt.1.symm⟩, hOpt.2.symm⟩
        · contradiction
      · rintro ⟨m, hm, ⟨hklt, hqc⟩, hqr⟩
        refine ⟨m, hm, ?_⟩
        simp only [hklt, ↓reduceIte, sqAtInt_eq_some_iff]
        exact ⟨hqc.symm, hqr.symm⟩

private theorem nodup_filterMap {α β : Type} {l : List α} {f : α → Option β}
    (hl : l.Nodup)
    (hInj : ∀ x ∈ l, ∀ y ∈ l, ∀ z, f x = some z → f y = some z → x = y) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
      rw [List.nodup_cons] at hl
      rcases hl with ⟨hhdNotMem, htlNodup⟩
      have ihTl := ih htlNodup (fun x hx y hy z h1 h2 =>
        hInj x (by simp [hx]) y (by simp [hy]) z h1 h2)
      simp only [List.filterMap_cons]
      cases hhd : f hd with
      | none => exact ihTl
      | some z =>
          rw [List.nodup_cons, List.mem_filterMap]
          refine ⟨?_, ihTl⟩
          rintro ⟨y, hy, hyz⟩
          have heq := hInj hd (by simp) y (by simp [hy]) z hhd hyz
          subst heq
          exact hhdNotMem hy

theorem nodup_ordered_between (a b : Square) :
    (ordered_between a b).Nodup := by
  unfold ordered_between
  dsimp only
  split
  · simp
  · next hab =>
    split
    · simp
    · apply nodup_filterMap List.nodup_range
      intro m1 _ m2 _ sq h1 h2
      split at h1 <;> try contradiction
      split at h2 <;> try contradiction
      rw [sqAtInt_eq_some_iff] at h1 h2
      have hne : a ≠ b := fun heq => hab (beq_iff_eq.mpr heq)
      have hnot0 : ¬(b.colInt - a.colInt = 0 ∧ b.rowInt - a.rowInt = 0) := by
        intro ⟨hc0, hr0⟩
        exact hne (eq_of_colInt_rowInt_eq (by omega) (by omega))
      let sc : Int := if b.colInt - a.colInt > 0 then 1 else if b.colInt - a.colInt < 0 then -1 else 0
      let sr : Int := if b.rowInt - a.rowInt > 0 then 1 else if b.rowInt - a.rowInt < 0 then -1 else 0
      change a.colInt + ↑(m1 + 1) * sc = sq.colInt ∧ a.rowInt + ↑(m1 + 1) * sr = sq.rowInt at h1
      change a.colInt + ↑(m2 + 1) * sc = sq.colInt ∧ a.rowInt + ↑(m2 + 1) * sr = sq.rowInt at h2
      have hsc3 : sc = -1 ∨ sc = 0 ∨ sc = 1 := by
        dsimp only [sc]; split
        · decide
        · split <;> decide
      have hsr3 : sr = -1 ∨ sr = 0 ∨ sr = 1 := by
        dsimp only [sr]; split
        · decide
        · split <;> decide
      have hnz : ¬(sc = 0 ∧ sr = 0) := by
        rintro ⟨hc0, hr0⟩
        apply hnot0
        constructor
        · dsimp only [sc] at hc0
          split at hc0
          · contradiction
          · split at hc0 <;> omega
        · dsimp only [sr] at hr0
          split at hr0
          · contradiction
          · split at hr0 <;> omega
      rcases hsc3 with hsc | hsc | hsc <;> rcases hsr3 with hsr | hsr | hsr <;>
        rw [hsc, hsr] at h1 h2 hnz <;> omega

private theorem contains_king_then_king_or_night_power (c : Color) (tk a : Square) :
    (king_then_king_or_night_power c tk).contains a =
      (king_power tk).toList.any (fun dst =>
        (king_power dst).contains a || (knight_power c dst).contains a) := by
  unfold king_then_king_or_night_power
  rw [foldSquares_or_contains _ _ _ (fun s1 x => (king_power s1).contains x || (knight_power c s1).contains x)]
  · simp
  · intro acc s1 x
    simp [Bool.or_assoc]

theorem mem_king_then_king_or_night_of_king_power (c : Color) {tk dst a : Square}
    (hDst : (king_power tk).contains dst = true)
    (hAtt : (king_power dst).contains a = true) :
    (king_then_king_or_night_power c tk).contains a = true := by
  rw [contains_king_then_king_or_night_power, List.any_eq_true]
  exact ⟨dst, (BitBoard.mem_toList _ dst).mpr hDst, by simp [hAtt]⟩

theorem mem_king_then_king_or_night_of_knight_power (c : Color) {tk dst a : Square}
    (hDst : (king_power tk).contains dst = true)
    (hAtt : (knight_power c dst).contains a = true) :
    (king_then_king_or_night_power c tk).contains a = true := by
  rw [contains_king_then_king_or_night_power, List.any_eq_true]
  exact ⟨dst, (BitBoard.mem_toList _ dst).mpr hDst, by simp [hAtt]⟩

private theorem contains_king_zone_lance_power (c : Color) (tk a : Square) :
    (king_zone_lance_power c tk).contains a =
      (king_power tk).toList.any (fun dst => (lance_power c dst).contains a) := by
  unfold king_zone_lance_power
  rw [foldSquares_or_contains _ _ _ (fun s1 x => (lance_power c s1).contains x)]
  · simp
  · intro acc s1 x; simp

private theorem contains_king_zone_bishop_power (tk a : Square) :
    (king_zone_bishop_power tk).contains a =
      (king_power tk).toList.any (fun dst => (bishop_power dst).contains a) := by
  unfold king_zone_bishop_power
  rw [foldSquares_or_contains _ _ _ (fun s1 x => (bishop_power s1).contains x)]
  · simp
  · intro acc s1 x; simp

private theorem contains_king_zone_rook_power (tk a : Square) :
    (king_zone_rook_power tk).contains a =
      (king_power tk).toList.any (fun dst => (rook_power dst).contains a) := by
  unfold king_zone_rook_power
  rw [foldSquares_or_contains _ _ _ (fun s1 x => (rook_power s1).contains x)]
  · simp
  · intro acc s1 x; simp

private theorem mem_king_zone_lance_power (c : Color) {tk dst a : Square}
    (hDst : (king_power tk).contains dst = true)
    (hPow : (lance_power c dst).contains a = true) :
    (king_zone_lance_power c tk).contains a = true := by
  rw [contains_king_zone_lance_power, List.any_eq_true]
  exact ⟨dst, (BitBoard.mem_toList _ dst).mpr hDst, hPow⟩

private theorem mem_king_zone_bishop_power {tk dst a : Square}
    (hDst : (king_power tk).contains dst = true)
    (hPow : (bishop_power dst).contains a = true) :
    (king_zone_bishop_power tk).contains a = true := by
  rw [contains_king_zone_bishop_power, List.any_eq_true]
  exact ⟨dst, (BitBoard.mem_toList _ dst).mpr hDst, hPow⟩

private theorem mem_king_zone_rook_power {tk dst a : Square}
    (hDst : (king_power tk).contains dst = true)
    (hPow : (rook_power dst).contains a = true) :
    (king_zone_rook_power tk).contains a = true := by
  rw [contains_king_zone_rook_power, List.any_eq_true]
  exact ⟨dst, (BitBoard.mem_toList _ dst).mpr hDst, hPow⟩

private theorem king_power_no_between {a b sq : Square}
    (hk : (king_power a).contains b = true) :
    betweenPred a b sq = false := by
  unfold king_power power at hk
  rw [BitBoard.contains_buildFromPred] at hk
  unfold Spec.attacks at hk
  have hSlideK : Spec.slideDirs .black .king = [] := rfl
  simp only [hSlideK, List.any_nil, Bool.or_false] at hk
  exact stepDirs_no_between .black .king a b sq hk

theorem checker_between_imp_betweenPred (king_pos att_pos : Square) (att_kind : Kind) (sq : Square)
    (h : (Generated.checker_between king_pos att_pos att_kind).contains sq = true) :
    betweenPred king_pos att_pos sq = true := by
  unfold Generated.checker_between at h
  cases att_kind <;>
    simp only [bishop_between, rook_between, BitBoard.contains_buildFromPred,
      Bool.and_eq_true] at h <;>
    exact h.2

theorem contains_checker_between_eq_betweenPred {board : Square → Cell} {turn : Color}
    {king_pos att_pos : Square} {att_kind : Kind}
    (hAtt : Spec.attacks board turn.opposite att_kind att_pos king_pos = true)
    (hLine : att_kind.isLinePiece = true) (sq : Square) :
    (Generated.checker_between king_pos att_pos att_kind).contains sq =
      betweenPred king_pos att_pos sq := by
  have hRev : Spec.attacks board turn att_kind king_pos att_pos = true := by
    rwa [attacks_opposite_symm, Color.opposite_opposite] at hAtt
  unfold Generated.checker_between
  cases att_kind <;> simp [Kind.isLinePiece] at hLine
  case lance =>
    rw [attacks_eq_power_and_clear, Bool.and_eq_true] at hRev
    exact lance_power_rook_between hRev.1 sq
  case bishop =>
    rw [bishop_attacks_color_indep board turn, attacks_eq_power_and_clear, Bool.and_eq_true] at hRev
    exact bishop_power_bishop_between hRev.1 sq
  case proBishop =>
    cases hk : (king_power king_pos).contains att_pos
    · rw [proBishop_attacks_eq, hk, Bool.or_false,
          bishop_attacks_color_indep board turn, attacks_eq_power_and_clear, Bool.and_eq_true] at hRev
      exact bishop_power_bishop_between hRev.1 sq
    · have hnb := king_power_no_between (sq := sq) hk
      unfold bishop_between
      rw [BitBoard.contains_buildFromPred, hnb, Bool.and_false]
  case rook =>
    rw [rook_attacks_color_indep board turn, attacks_eq_power_and_clear, Bool.and_eq_true] at hRev
    exact rook_power_rook_between hRev.1 sq
  case proRook =>
    cases hk : (king_power king_pos).contains att_pos
    · rw [proRook_attacks_eq, hk, Bool.or_false,
          rook_attacks_color_indep board turn, attacks_eq_power_and_clear, Bool.and_eq_true] at hRev
      exact rook_power_rook_between hRev.1 sq
    · have hnb := king_power_no_between (sq := sq) hk
      unfold rook_between
      rw [BitBoard.contains_buildFromPred, hnb, Bool.and_false]

-- ============================================================================
-- 2. `gen_king_evasions` Membership & `Nodup`
-- ============================================================================

private theorem foldSquares_and_contains (cands init : BitBoard)
    (step : BitBoard → Square → BitBoard)
    (P : Square → Square → Bool)
    (hStep : ∀ acc a b, (step acc a).contains b = (acc.contains b && P a b)) (b : Square) :
    (cands.foldSquares init step).contains b =
      (init.contains b && cands.toList.all (fun a => P a b)) := by
  unfold BitBoard.foldSquares
  induction cands.toList generalizing init with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.all_cons]
      rw [ih, hStep, Bool.and_assoc]

private def nonLineSafeFrom (pos : PositionAux) (attacker_color : Color) (a dst : Square) : Bool :=
  let ak := pos.must_get_kind a
  match ak with
  | .lance | .bishop | .rook => true
  | .proBishop | .proRook => !(king_power a).contains dst
  | _ => !(power attacker_color a ak).contains dst

private theorem psg_power_sub_king_power (c : Color) (k : Kind)
    (hk : PositionAux.isPawnSilverGoldishKind k = true)
    (a b : Square) (hPow : (power c a k).contains b = true) :
    (king_power a).contains b = true := by
  rw [king_power_contains_iff]
  have hSlideEmpty : Spec.slideDirs c k = [] := by
    cases k <;> simp [PositionAux.isPawnSilverGoldishKind, Spec.slideDirs] at hk ⊢
  unfold power at hPow
  rw [BitBoard.contains_buildFromPred] at hPow
  unfold Spec.attacks at hPow
  simp only [hSlideEmpty, List.any_nil, Bool.or_false, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hPow
  rcases hPow with ⟨d, hd, hc, hr⟩
  have hb : ¬(d.1 = 0 ∧ d.2 = 0) ∧ d.1.natAbs ≤ 1 ∧ d.2.natAbs ≤ 1 := by
    cases c <;> cases k <;>
      simp [PositionAux.isPawnSilverGoldishKind, Spec.stepDirs, Color.isBlack] at hk hd <;>
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [← hc, ← hr] at hb
  refine ⟨?_, hb.2.1, hb.2.2⟩
  intro hab; subst hab; simp at hb

private theorem king_power_color_indep (c : Color) (a b : Square) :
    (power c a .king).contains b = (king_power a).contains b := by
  unfold king_power power
  simp only [BitBoard.contains_buildFromPred, Spec.attacks, Spec.stepDirs, Spec.slideDirs]

private theorem nonLineSafeFrom_self (pos : PositionAux) (c : Color) (sq : Square) :
    nonLineSafeFrom pos c sq sq = true := by
  unfold nonLineSafeFrom
  dsimp only
  cases pos.must_get_kind sq <;>
    simp [king_power, power_irreflexive]

private theorem color_ne_opposite (c : Color) : c ≠ c.opposite := by
  cases c <;> decide

theorem mem_gen_king_evasions_iff {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    (shouldReturnCheck : Bool) (hm : HintedMovement) :
    hm ∈ Generated.gen_king_evasions pos shouldReturnCheck ↔
      ∃ dst,
        hm = .move pos.must_turn_king_pos .king dst false (pos.get_kind dst) ∧
        (!(pos.color_bb_and_stone pos.turn).contains dst) = true ∧
        (king_power pos.must_turn_king_pos).contains dst = true ∧
        Spec.isKingAttacked
          (moveTurnBoard pos.spec.board pos.turn pos.must_turn_king_pos dst .king) pos.turn = false ∧
        ((!shouldReturnCheck) ||
          Generated.does_move_check_opponent pos pos.turn pos.must_turn_king_pos .king dst) = true := by
  have ⟨htkAt, htkUniq, _⟩ := must_turn_king_pos_spec hValid
  let turn := pos.turn
  let tk := pos.must_turn_king_pos
  let opp := turn.opposite
  let opp_bb := pos.capturable_by turn
  let kr_init := (king_power tk).andNot (pos.color_bb_and_stone turn)
  let non_line_cands := king_then_king_or_night_power turn tk &&& opp_bb
  let stepNL : BitBoard → Square → BitBoard := fun kr attacker_pos =>
    let attacker_kind := pos.must_get_kind attacker_pos
    match attacker_kind with
    | .lance | .bishop | .rook => kr
    | .proBishop | .proRook => kr.andNot (king_power attacker_pos)
    | _ => kr.andNot (power opp attacker_pos attacker_kind)
  let kr_after := non_line_cands.foldSquares kr_init stepNL
  let occ_no_king := pos.occupied_bb.without tk
  let lances := pos.bitboard opp .lance &&& king_zone_lance_power turn tk
  let bishopish := (pos.bishopish &&& opp_bb) &&& king_zone_bishop_power tk
  let rookish := (pos.rookish &&& opp_bb) &&& king_zone_rook_power tk
  let att_line1 := lances.foldSquares BitBoard.EMPTY (fun acc a => acc ||| lance_reachable occ_no_king opp a)
  let att_line2 := bishopish.foldSquares att_line1 (fun acc a => acc ||| bishop_reachable occ_no_king a)
  let att_line := rookish.foldSquares att_line2 (fun acc a => acc ||| rook_reachable occ_no_king a)
  let safe_dests := kr_after.andNot att_line
  have hStepNL : ∀ acc a b, (stepNL acc a).contains b = (acc.contains b && nonLineSafeFrom pos opp a b) := by
    intro acc a b
    dsimp only [stepNL, nonLineSafeFrom]
    cases pos.must_get_kind a <;> simp
  have hKrAfterContains : ∀ dst, kr_after.contains dst =
      (kr_init.contains dst && non_line_cands.toList.all (fun a => nonLineSafeFrom pos opp a dst)) :=
    foldSquares_and_contains non_line_cands kr_init stepNL (nonLineSafeFrom pos opp) hStepNL
  have hAttLineContains : ∀ dst, att_line.contains dst =
      ((lances.toList.any (fun a => (lance_reachable occ_no_king opp a).contains dst) ||
        bishopish.toList.any (fun a => (bishop_reachable occ_no_king a).contains dst)) ||
       rookish.toList.any (fun a => (rook_reachable occ_no_king a).contains dst)) := by
    intro dst
    dsimp only [att_line, att_line2, att_line1]
    rw [foldSquares_or_contains rookish _ _ (fun a b => (rook_reachable occ_no_king a).contains b)
          (fun acc a b => BitBoard.contains_or acc _ b),
        foldSquares_or_contains bishopish _ _ (fun a b => (bishop_reachable occ_no_king a).contains b)
          (fun acc a b => BitBoard.contains_or acc _ b),
        foldSquares_or_contains lances _ _ (fun a b => (lance_reachable occ_no_king opp a).contains b)
          (fun acc a b => BitBoard.contains_or acc _ b)]
    simp
  -- Step 1: Collapse early-exit `isEmpty` branches in `gen_king_evasions`
  have hRaw : hm ∈ Generated.gen_king_evasions pos shouldReturnCheck ↔
      ∃ dst,
        safe_dests.contains dst = true ∧
        ((!shouldReturnCheck) || Generated.does_move_check_opponent pos turn tk .king dst) = true ∧
        hm = .move tk .king dst false (pos.get_kind dst) := by
    unfold Generated.gen_king_evasions emit_move
    dsimp only [toIterList_bitboard]
    change hm ∈ (if kr_init.isEmpty then []
      else if kr_after.isEmpty then []
      else safe_dests.toList.flatMap (fun dest =>
        if (!shouldReturnCheck) || Generated.does_move_check_opponent pos turn tk .king dest then
          [.move tk .king dest false (pos.get_kind dest)]
        else [])) ↔ _
    cases hE1 : kr_init.isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hE2 : kr_after.isEmpty
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList]
        constructor
        · rintro ⟨dst, hSafe, hIf⟩
          split at hIf
          · next hChk =>
            simp only [List.mem_singleton] at hIf
            exact ⟨dst, hSafe, hChk, hIf⟩
          · simp at hIf
        · rintro ⟨dst, hSafe, hChk, rfl⟩
          exact ⟨dst, hSafe, by simp [hChk]⟩
      · simp only [↓reduceIte, List.not_mem_nil, false_iff]
        rintro ⟨dst, hSafe, _, _⟩
        have hKr := (Bool.and_eq_true _ _).mp ((BitBoard.contains_andNot _ _ dst).symm.trans hSafe) |>.1
        rw [(BitBoard.isEmpty_eq_true_iff _).mp hE2 dst] at hKr
        contradiction
    · simp only [↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨dst, hSafe, _, _⟩
      have hKr := (Bool.and_eq_true _ _).mp ((BitBoard.contains_andNot _ _ dst).symm.trans hSafe) |>.1
      rw [hKrAfterContains dst] at hKr
      have hInit := (Bool.and_eq_true _ _).mp hKr |>.1
      rw [(BitBoard.isEmpty_eq_true_iff _).mp hE1 dst] at hInit
      contradiction
  rw [hRaw]
  -- Step 2: Core king-safety equivalence for any candidate `dst ∈ king_power tk`
  have hSafetyEq : ∀ dst,
      (king_power tk).contains dst = true →
      (!(pos.color_bb_and_stone turn).contains dst) = true →
      (non_line_cands.toList.all (fun a => nonLineSafeFrom pos opp a dst) && !att_line.contains dst) =
        !Spec.isKingAttacked (moveTurnBoard pos.spec.board turn tk dst .king) turn := by
    intro dst hKingPow hDstOk
    let _ := hDstOk
    let board' := moveTurnBoard pos.spec.board turn tk dst .king
    have hBoard'King : ∀ ksq, board' ksq = .piece turn .king ↔ ksq = dst := by
      intro ksq
      unfold board' moveTurnBoard
      by_cases hd : ksq == dst
      · simp [eq_of_beq hd]
      · have hneD : ksq ≠ dst := fun heq => hd (beq_iff_eq.mpr heq)
        by_cases hs : ksq == tk
        · simp [hd, hs, hneD]
        · simp only [hd, hs, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro hk
            exfalso
            exact hs (beq_iff_eq.mpr ((htkUniq ksq).mp hk))
          · intro heq
            exact absurd heq hneD
    have hKingAttEq : Spec.isKingAttacked board' turn = Spec.isSquareAttackedBy board' opp dst := by
      unfold Spec.isKingAttacked
      apply Bool.eq_iff_iff.mpr
      rw [List.any_eq_true]
      constructor
      · rintro ⟨ksq, _, hksq⟩
        rw [Bool.and_eq_true, beq_iff_eq] at hksq
        rw [← (hBoard'King ksq).mp hksq.1]
        exact hksq.2
      · intro hSqAtt
        refine ⟨dst, Square.mem_allSquares dst, ?_⟩
        rw [Bool.and_eq_true, beq_iff_eq]
        exact ⟨(hBoard'King dst).mpr rfl, hSqAtt⟩
    have hOppOnBoard' : ∀ a ak, board' a = .piece opp ak ↔ (a ≠ dst ∧ pos.spec.board a = .piece opp ak) := by
      intro a ak
      unfold board' moveTurnBoard
      by_cases hd : a == dst
      · have ha : a = dst := eq_of_beq hd
        subst ha
        simp only [beq_self_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
        intro hEq
        injection hEq with hCol _
        exact color_ne_opposite turn hCol
      · have had : a ≠ dst := fun heq => hd (beq_iff_eq.mpr heq)
        by_cases hs : a == tk
        · have ha : a = tk := eq_of_beq hs
          subst ha
          simp only [hd, Bool.false_eq_true, ↓reduceIte, hs, reduceCtorEq, false_iff, not_and]
          intro _ hEq
          rw [htkAt] at hEq
          injection hEq with hCol _
          exact color_ne_opposite turn hCol
        · simp [hd, hs, had]
    have hOccEmpty : ∀ m, m ≠ dst → (occBoard occ_no_king m == .empty) = (board' m == .empty) := by
      intro m hmd
      unfold occBoard occ_no_king board' moveTurnBoard
      have hdF : (m == dst) = false := beq_false_of_ne hmd
      by_cases hs : m == tk
      · simp [hdF, hs]
      · simp only [BitBoard.contains_without, contains_occupied_bb, hs, Bool.not_false,
          Bool.and_true, hdF, Bool.false_eq_true, ↓reduceIte]
        cases pos.spec.board m <;> rfl
    have hAttOccEq : ∀ c k a, Spec.attacks (occBoard occ_no_king) c k a dst = Spec.attacks board' c k a dst := by
      intro c k a
      rw [attacks_eq_power_and_clear, attacks_eq_power_and_clear]
      congr 1
      apply List.all_congr rfl
      intro m
      cases hbm : betweenPred a dst m
      · rfl
      · simp only [Bool.not_true, Bool.false_or]
        exact hOccEmpty m (ne_endpoints_of_betweenPred hbm).2
    rw [hKingAttEq]
    suffices hUnsafe :
        (!(non_line_cands.toList.all (fun a => nonLineSafeFrom pos opp a dst) && !att_line.contains dst)) =
          Spec.isSquareAttackedBy board' opp dst by
      have := congrArg Bool.not hUnsafe
      simpa using this
    rw [Bool.not_and, Bool.not_not, hAttLineContains dst]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true]
    constructor
    · -- Unsafe in kernel → enemy attacks `dst` on `board'`
      rintro (hNL | ((hLan | hBish) | hRook))
      · have hEx : ∃ a ∈ non_line_cands.toList, nonLineSafeFrom pos opp a dst = false := by
          cases hall : non_line_cands.toList.all (fun a => nonLineSafeFrom pos opp a dst)
          · rw [List.all_eq_false] at hall
            rcases hall with ⟨a, ha, hnf⟩
            exact ⟨a, ha, Bool.eq_false_iff.mpr hnf⟩
          · rw [hall] at hNL; contradiction
        rcases hEx with ⟨a, haIn, hSafeF⟩
        rw [BitBoard.mem_toList, BitBoard.contains_and, Bool.and_eq_true] at haIn
        have hOppA : (pos.color_bb opp).contains a = true :=
          (contains_capturable_by pos turn a).symm.trans haIn.2
        rcases (contains_color_bb_iff_piece pos opp a).mp hOppA with ⟨ak, hCellA⟩
        have haNeDst : a ≠ dst := by
          intro heq; subst heq
          rw [nonLineSafeFrom_self] at hSafeF
          contradiction
        have hMustA : pos.must_get_kind a = ak := by simp [PositionAux.must_get_kind, hCellA, Cell.kind?]
        have hBoard'A : board' a = .piece opp ak := (hOppOnBoard' a ak).mpr ⟨haNeDst, hCellA⟩
        unfold Spec.isSquareAttackedBy
        rw [List.any_eq_true]
        refine ⟨a, Square.mem_allSquares a, ?_⟩
        rw [hBoard'A]
        simp only [beq_self_eq_true, Bool.true_and]
        unfold nonLineSafeFrom at hSafeF
        rw [hMustA] at hSafeF
        dsimp only at hSafeF
        cases ak with
        | lance | bishop | rook => contradiction
        | proBishop =>
            simp only [Bool.not_eq_false'] at hSafeF
            rw [proBishop_attacks_eq, hSafeF, Bool.or_true]
        | proRook =>
            simp only [Bool.not_eq_false'] at hSafeF
            rw [proRook_attacks_eq, hSafeF, Bool.or_true]
        | pawn | knight | silver | gold | king | proPawn | proLance | proKnight | proSilver =>
            simp only [Bool.not_eq_false'] at hSafeF
            rwa [attacks_non_line_eq_power board' opp _ rfl]
      · -- Lance attacker
        rw [List.any_eq_true] at hLan
        rcases hLan with ⟨a, haIn, hReach⟩
        dsimp only [lances] at haIn
        rw [BitBoard.mem_toList, BitBoard.contains_and, Bool.and_eq_true,
            contains_bitboard, beq_iff_eq] at haIn
        unfold lance_reachable at hReach
        rw [BitBoard.contains_buildFromPred] at hReach
        have haNeDst : a ≠ dst := by
          intro heq; subst heq; rw [attacks_irreflexive] at hReach; contradiction
        rw [hAttOccEq] at hReach
        unfold Spec.isSquareAttackedBy
        rw [List.any_eq_true]
        refine ⟨a, Square.mem_allSquares a, ?_⟩
        rw [(hOppOnBoard' a .lance).mpr ⟨haNeDst, haIn.1⟩]
        simp [hReach]
      · -- Bishop / ProBishop attacker
        rw [List.any_eq_true] at hBish
        rcases hBish with ⟨a, haIn, hReach⟩
        dsimp only [bishopish] at haIn
        rw [BitBoard.mem_toList, BitBoard.contains_and, BitBoard.contains_and,
            Bool.and_eq_true, Bool.and_eq_true] at haIn
        rcases haIn with ⟨⟨hBi, hCap⟩, _⟩
        dsimp only [opp_bb] at hCap
        rw [contains_capturable_by] at hCap
        rcases (contains_color_bb_iff_piece pos opp a).mp hCap with ⟨ak, hCellA⟩
        simp only [PositionAux.bishopish, BitBoard.contains_buildFromPred, hCellA, Cell.kind?] at hBi
        unfold bishop_reachable at hReach
        rw [BitBoard.contains_buildFromPred] at hReach
        have haNeDst : a ≠ dst := by
          intro heq; subst heq; rw [attacks_irreflexive] at hReach; contradiction
        rw [hAttOccEq, ← bishop_attacks_color_indep board' opp] at hReach
        unfold Spec.isSquareAttackedBy
        rw [List.any_eq_true]
        refine ⟨a, Square.mem_allSquares a, ?_⟩
        rw [(hOppOnBoard' a ak).mpr ⟨haNeDst, hCellA⟩]
        simp only [beq_self_eq_true, Bool.true_and]
        cases ak <;> simp [PositionAux.isBishopishKind] at hBi
        case bishop => exact hReach
        case proBishop => rw [proBishop_attacks_eq, hReach, Bool.true_or]
      · -- Rook / ProRook attacker
        rw [List.any_eq_true] at hRook
        rcases hRook with ⟨a, haIn, hReach⟩
        dsimp only [rookish] at haIn
        rw [BitBoard.mem_toList, BitBoard.contains_and, BitBoard.contains_and,
            Bool.and_eq_true, Bool.and_eq_true] at haIn
        rcases haIn with ⟨⟨hRi, hCap⟩, _⟩
        dsimp only [opp_bb] at hCap
        rw [contains_capturable_by] at hCap
        rcases (contains_color_bb_iff_piece pos opp a).mp hCap with ⟨ak, hCellA⟩
        simp only [PositionAux.rookish, BitBoard.contains_buildFromPred, hCellA, Cell.kind?] at hRi
        unfold rook_reachable at hReach
        rw [BitBoard.contains_buildFromPred] at hReach
        have haNeDst : a ≠ dst := by
          intro heq; subst heq; rw [attacks_irreflexive] at hReach; contradiction
        rw [hAttOccEq, ← rook_attacks_color_indep board' opp] at hReach
        unfold Spec.isSquareAttackedBy
        rw [List.any_eq_true]
        refine ⟨a, Square.mem_allSquares a, ?_⟩
        rw [(hOppOnBoard' a ak).mpr ⟨haNeDst, hCellA⟩]
        simp only [beq_self_eq_true, Bool.true_and]
        cases ak <;> simp [PositionAux.isRookishKind] at hRi
        case rook => exact hReach
        case proRook => rw [proRook_attacks_eq, hReach, Bool.true_or]
    · -- Enemy attacks `dst` on `board'` → unsafe in kernel
      intro hSqAtt
      unfold Spec.isSquareAttackedBy at hSqAtt
      rw [List.any_eq_true] at hSqAtt
      rcases hSqAtt with ⟨a, _, haAtt⟩
      cases hba : board' a with
      | empty => simp [hba] at haAtt
      | stone => simp [hba] at haAtt
      | piece ca ak =>
          rw [hba] at haAtt
          rw [Bool.and_eq_true, beq_iff_eq] at haAtt
          rcases haAtt with ⟨hcaEq, hAtt⟩
          subst ca
          have ⟨_, hCellA⟩ := (hOppOnBoard' a ak).mp hba
          have hCapA : opp_bb.contains a = true := by
            dsimp only [opp_bb]
            rw [contains_capturable_by]
            exact (contains_color_bb_iff_piece pos opp a).mpr ⟨ak, hCellA⟩
          have hMustA : pos.must_get_kind a = ak := by simp [PositionAux.must_get_kind, hCellA, Cell.kind?]
          have mkNL : (king_then_king_or_night_power turn tk).contains a = true →
              nonLineSafeFrom pos opp a dst = false →
              (!non_line_cands.toList.all (fun x => nonLineSafeFrom pos opp x dst)) = true := by
            intro hKT hSF
            have haIn : a ∈ non_line_cands.toList := by
              rw [BitBoard.mem_toList, BitBoard.contains_and, Bool.and_eq_true]
              exact ⟨hKT, hCapA⟩
            rw [Bool.not_eq_true']
            apply Bool.eq_false_iff.mpr
            intro hall
            rw [List.all_eq_true] at hall
            have ht := hall a haIn
            rw [hSF] at ht
            contradiction
          have hBishZone : Spec.attacks board' opp .bishop a dst = true →
              (king_zone_bishop_power tk).contains a = true := by
            intro hBS
            have hRev : Spec.attacks board' .black .bishop dst a = true := by
              rw [← bishop_attacks_color_indep board' opp.opposite, ← attacks_opposite_symm]
              exact hBS
            rw [attacks_eq_power_and_clear, Bool.and_eq_true] at hRev
            exact mem_king_zone_bishop_power hKingPow hRev.1
          have hRookZone : Spec.attacks board' opp .rook a dst = true →
              (king_zone_rook_power tk).contains a = true := by
            intro hRS
            have hRev : Spec.attacks board' .black .rook dst a = true := by
              rw [← rook_attacks_color_indep board' opp.opposite, ← attacks_opposite_symm]
              exact hRS
            rw [attacks_eq_power_and_clear, Bool.and_eq_true] at hRev
            exact mem_king_zone_rook_power hKingPow hRev.1
          cases ak with
          | lance =>
              right; left; left
              have hLP : (lance_power turn dst).contains a = true := by
                have hRev : Spec.attacks board' turn .lance dst a = true := by
                  have hs := attacks_opposite_symm board' opp .lance a dst
                  dsimp only [opp] at hs
                  rw [Color.opposite_opposite] at hs
                  rwa [← hs]
                rw [attacks_eq_power_and_clear, Bool.and_eq_true] at hRev
                exact hRev.1
              rw [List.any_eq_true]
              refine ⟨a, ?_, ?_⟩
              · dsimp only [lances]
                rw [BitBoard.mem_toList, BitBoard.contains_and, Bool.and_eq_true,
                    contains_bitboard, beq_iff_eq]
                exact ⟨hCellA, mem_king_zone_lance_power turn hKingPow hLP⟩
              · unfold lance_reachable
                rw [BitBoard.contains_buildFromPred, hAttOccEq]
                exact hAtt
          | bishop =>
              right; left; right
              rw [List.any_eq_true]
              refine ⟨a, ?_, ?_⟩
              · dsimp only [bishopish]
                rw [BitBoard.mem_toList, BitBoard.contains_and, BitBoard.contains_and,
                    Bool.and_eq_true, Bool.and_eq_true]
                exact ⟨⟨by simp [PositionAux.bishopish, hCellA, Cell.kind?, PositionAux.isBishopishKind], hCapA⟩,
                       hBishZone hAtt⟩
              · unfold bishop_reachable
                rw [BitBoard.contains_buildFromPred, hAttOccEq, ← bishop_attacks_color_indep board' opp]
                exact hAtt
          | rook =>
              right; right
              rw [List.any_eq_true]
              refine ⟨a, ?_, ?_⟩
              · dsimp only [rookish]
                rw [BitBoard.mem_toList, BitBoard.contains_and, BitBoard.contains_and,
                    Bool.and_eq_true, Bool.and_eq_true]
                exact ⟨⟨by simp [PositionAux.rookish, hCellA, Cell.kind?, PositionAux.isRookishKind], hCapA⟩,
                       hRookZone hAtt⟩
              · unfold rook_reachable
                rw [BitBoard.contains_buildFromPred, hAttOccEq, ← rook_attacks_color_indep board' opp]
                exact hAtt
          | proBishop =>
              rw [proBishop_attacks_eq, Bool.or_eq_true] at hAtt
              rcases hAtt with hBishSlide | hKingStep
              · right; left; right
                rw [List.any_eq_true]
                refine ⟨a, ?_, ?_⟩
                · dsimp only [bishopish]
                  rw [BitBoard.mem_toList, BitBoard.contains_and, BitBoard.contains_and,
                      Bool.and_eq_true, Bool.and_eq_true]
                  exact ⟨⟨by simp [PositionAux.bishopish, hCellA, Cell.kind?, PositionAux.isBishopishKind], hCapA⟩,
                         hBishZone hBishSlide⟩
                · unfold bishop_reachable
                  rw [BitBoard.contains_buildFromPred, hAttOccEq, ← bishop_attacks_color_indep board' opp]
                  exact hBishSlide
              · left
                have hDstA : (king_power dst).contains a = true := by rwa [king_power_symm]
                exact mkNL (mem_king_then_king_or_night_of_king_power turn hKingPow hDstA)
                  (by unfold nonLineSafeFrom; rw [hMustA]; simp [hKingStep])
          | proRook =>
              rw [proRook_attacks_eq, Bool.or_eq_true] at hAtt
              rcases hAtt with hRookSlide | hKingStep
              · right; right
                rw [List.any_eq_true]
                refine ⟨a, ?_, ?_⟩
                · dsimp only [rookish]
                  rw [BitBoard.mem_toList, BitBoard.contains_and, BitBoard.contains_and,
                      Bool.and_eq_true, Bool.and_eq_true]
                  exact ⟨⟨by simp [PositionAux.rookish, hCellA, Cell.kind?, PositionAux.isRookishKind], hCapA⟩,
                         hRookZone hRookSlide⟩
                · unfold rook_reachable
                  rw [BitBoard.contains_buildFromPred, hAttOccEq, ← rook_attacks_color_indep board' opp]
                  exact hRookSlide
              · left
                have hDstA : (king_power dst).contains a = true := by rwa [king_power_symm]
                exact mkNL (mem_king_then_king_or_night_of_king_power turn hKingPow hDstA)
                  (by unfold nonLineSafeFrom; rw [hMustA]; simp [hKingStep])
          | knight =>
              left
              rw [attacks_non_line_eq_power board' opp .knight rfl] at hAtt
              have hKnSymm : (knight_power turn dst).contains a = true := by
                unfold knight_power
                have hs := power_opposite_symm opp .knight a dst
                dsimp only [opp] at hs
                rw [Color.opposite_opposite] at hs
                rwa [← hs]
              exact mkNL (mem_king_then_king_or_night_of_knight_power turn hKingPow hKnSymm)
                (by unfold nonLineSafeFrom; rw [hMustA]; simp [hAtt])
          | king =>
              left
              rw [attacks_non_line_eq_power board' opp .king rfl] at hAtt
              have hKingADst : (king_power a).contains dst = true := by
                rwa [← king_power_color_indep opp]
              have hDstA : (king_power dst).contains a = true := by rwa [king_power_symm]
              exact mkNL (mem_king_then_king_or_night_of_king_power turn hKingPow hDstA)
                (by unfold nonLineSafeFrom; rw [hMustA]; simp [hAtt])
          | pawn | silver | gold | proPawn | proLance | proKnight | proSilver =>
              left
              rw [attacks_non_line_eq_power board' opp _ rfl] at hAtt
              have hKingADst := psg_power_sub_king_power opp _ rfl a dst hAtt
              have hDstA : (king_power dst).contains a = true := by rwa [king_power_symm]
              exact mkNL (mem_king_then_king_or_night_of_king_power turn hKingPow hDstA)
                (by unfold nonLineSafeFrom; rw [hMustA]; simp [hAtt])
  -- Step 3: Put everything together
  constructor
  · rintro ⟨dst, hSafe, hChk, rfl⟩
    dsimp only [safe_dests] at hSafe
    rw [BitBoard.contains_andNot, hKrAfterContains dst, BitBoard.contains_andNot,
        Bool.and_assoc, Bool.and_assoc] at hSafe
    simp only [Bool.and_eq_true] at hSafe
    rcases hSafe with ⟨hKingPow, hDstOk, hNL, hNoLine⟩
    have hSafeB := hSafetyEq dst hKingPow hDstOk
    rw [hNL, hNoLine, Bool.true_and, Bool.eq_iff_iff] at hSafeB
    have hNotAtt : Spec.isKingAttacked (moveTurnBoard pos.spec.board turn tk dst .king) turn = false := by
      cases hc : Spec.isKingAttacked (moveTurnBoard pos.spec.board turn tk dst .king) turn
      · rfl
      · exfalso; rw [hc] at hSafeB; simp at hSafeB
    exact ⟨dst, rfl, hDstOk, hKingPow, hNotAtt, hChk⟩
  · rintro ⟨dst, rfl, hDstOk, hKingPow, hNotAtt, hChk⟩
    refine ⟨dst, ?_, hChk, rfl⟩
    dsimp only [safe_dests]
    rw [BitBoard.contains_andNot, hKrAfterContains dst, BitBoard.contains_andNot,
        Bool.and_assoc, Bool.and_assoc, hSafetyEq dst hKingPow hDstOk]
    change ((king_power tk).contains dst &&
      ((!(pos.color_bb_and_stone turn).contains dst) &&
       !Spec.isKingAttacked (moveTurnBoard pos.spec.board turn tk dst .king) turn)) = true
    rw [hKingPow, hDstOk, hNotAtt]
    rfl

theorem nodup_gen_king_evasions_core (pos : PositionAux) (shouldReturnCheck : Bool) :
    ((Generated.gen_king_evasions pos shouldReturnCheck).map HintedMovement.core).Nodup := by
  unfold Generated.gen_king_evasions emit_move
  dsimp only [toIterList_bitboard]
  split
  · simp
  · split
    · simp
    · rw [List.map_flatMap]
      apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
      · intro dst _
        split <;> simp [HintedMovement.core]
      · intro d1 _ d2 _ hne z hz1 hz2
        split at hz1 <;> try (simp at hz1; done)
        split at hz2 <;> try (simp at hz2; done)
        simp [HintedMovement.core] at hz1 hz2
        subst hz1; cases hz2; exact hne rfl

-- ============================================================================
-- 3. `gen_interposition_drops` Membership & `Nodup`
-- ============================================================================

theorem mem_gen_interposition_drops_iff (pos : PositionAux) (turn : Color)
    (king_pos att_pos : Square) (shouldReturnCheck : Bool) (hm : HintedMovement) :
    hm ∈ Generated.gen_interposition_drops pos turn king_pos att_pos shouldReturnCheck ↔
      ∃ dst kind,
        hm = .drop dst kind ∧
        betweenPred king_pos att_pos dst = true ∧
        kind.isHandKind = true ∧
        Spec.hasHand pos.spec turn kind = true ∧
        ¬(kind = .pawn ∧ Spec.colHasPawn pos.spec.board turn dst.col = true) ∧
        Spec.isMovableDest turn dst kind = true ∧
        ((!shouldReturnCheck) || (Generated.drop_check_mask pos turn kind).contains dst) = true := by
  unfold Generated.gen_interposition_drops emit_drop is_movable
  dsimp only [toIterList_list]
  cases hEmp : (pos.hand_kinds turn).isEmpty
  · simp only [Bool.not_false, ↓reduceIte, List.mem_flatMap]
    constructor
    · rintro ⟨dst, hMemOrd, kind, hMemHand, hIf⟩
      have hBet := (mem_ordered_between_iff king_pos att_pos dst).mp hMemOrd
      simp only [PositionAux.hand_kinds, List.mem_filter, Kind.mem_handKinds_iff] at hMemHand
      split at hIf <;> try (simp at hIf; done)
      next hCond =>
      simp only [List.mem_singleton] at hIf
      simp only [Bool.and_eq_true] at hCond
      rcases hCond with ⟨⟨hPawnOk, hMov⟩, hRet⟩
      have hNoNifu : ¬(kind = .pawn ∧ Spec.colHasPawn pos.spec.board turn dst.col = true) := by
        rintro ⟨rfl, hCol⟩
        simp [PositionAux.no_pawn_cols_mask, hCol] at hPawnOk
      exact ⟨dst, kind, hIf, hBet, hMemHand.1, hMemHand.2, hNoNifu, hMov, hRet⟩
    · rintro ⟨dst, kind, rfl, hBet, hHK, hHH, hNoNifu, hMov, hRet⟩
      refine ⟨dst, (mem_ordered_between_iff king_pos att_pos dst).mpr hBet, kind, ?_, ?_⟩
      · simp [PositionAux.hand_kinds, Kind.mem_handKinds_iff, hHK, hHH]
      · have hPawnOk : ((!(kind == .pawn)) || (pos.no_pawn_cols_mask turn).contains dst) = true := by
          by_cases hkp : kind == .pawn
          · have hkEq : kind = .pawn := eq_of_beq hkp
            subst hkEq
            cases hCol : Spec.colHasPawn pos.spec.board turn dst.col
            · simp [PositionAux.no_pawn_cols_mask, hCol]
            · exfalso; exact hNoNifu ⟨rfl, hCol⟩
          · simp [hkp]
        have hCond : ((((!(kind == .pawn)) || (pos.no_pawn_cols_mask turn).contains dst) &&
            Spec.isMovableDest turn dst kind) &&
            ((!shouldReturnCheck) || (Generated.drop_check_mask pos turn kind).contains dst)) = true := by
          simp [hPawnOk, hMov, hRet]
        simp [hCond]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨_, kind, _, _, hHK, hHH, _⟩
    have hMem : kind ∈ pos.hand_kinds turn := by
      simp [PositionAux.hand_kinds, Kind.mem_handKinds_iff, hHK, hHH]
    cases hList : pos.hand_kinds turn with
    | nil => rw [hList] at hMem; contradiction
    | cons _ _ => rw [hList] at hEmp; contradiction

theorem nodup_gen_interposition_drops_core (pos : PositionAux) (turn : Color)
    (king_pos att_pos : Square) (shouldReturnCheck : Bool) :
    ((Generated.gen_interposition_drops pos turn king_pos att_pos shouldReturnCheck).map
      HintedMovement.core).Nodup := by
  unfold Generated.gen_interposition_drops emit_drop
  dsimp only [toIterList_list]
  split
  · rw [List.map_flatMap]
    apply nodup_flatMap_disjoint (nodup_ordered_between king_pos att_pos)
    · intro dst _
      rw [List.map_flatMap]
      apply nodup_flatMap_disjoint (List.Pairwise.filter _ Kind.nodup_handKinds)
      · intro kind _
        split <;> simp [HintedMovement.core]
      · intro k1 _ k2 _ hkne z hz1 hz2
        split at hz1 <;> try (simp at hz1; done)
        split at hz2 <;> try (simp at hz2; done)
        simp [HintedMovement.core] at hz1 hz2
        subst hz1; cases hz2; exact hkne rfl
    · intro d1 _ d2 _ hdne z hz1 hz2
      rw [List.map_flatMap, List.mem_flatMap] at hz1 hz2
      rcases hz1 with ⟨k1, _, hz1⟩
      rcases hz2 with ⟨k2, _, hz2⟩
      split at hz1 <;> try (simp at hz1; done)
      split at hz2 <;> try (simp at hz2; done)
      simp [HintedMovement.core] at hz1 hz2
      subst hz1; cases hz2; exact hdne rfl
  · simp

private theorem core_of_mem_gen_interposition_drops {pos : PositionAux} {turn : Color}
    {king_pos att_pos : Square} {shouldReturnCheck : Bool} {z : Movement}
    (hz : z ∈ (Generated.gen_interposition_drops pos turn king_pos att_pos shouldReturnCheck).map
      HintedMovement.core) :
    ∃ dst kind, z = .drop dst kind ∧ betweenPred king_pos att_pos dst = true := by
  rw [List.mem_map] at hz
  rcases hz with ⟨hm, hMem, rfl⟩
  rcases (mem_gen_interposition_drops_iff pos turn king_pos att_pos shouldReturnCheck hm).mp hMem with
    ⟨dst, kind, rfl, hBet, _⟩
  exact ⟨dst, kind, rfl, hBet⟩

-- ============================================================================
-- 4. `gen_move_evasions_to` Membership & `Nodup`
-- ============================================================================

/-- Exact call wrapper matching the arguments passed to `Generated.gen_move_evasions_to`
    inside `Generated.gen_evasions`. -/
def callGenMoveEvasionsTo (pos : PositionAux) (dest : Square) (shouldReturnCheck : Bool) :
    List HintedMovement :=
  let turn := pos.turn
  let king_pos := pos.must_turn_king_pos
  let turn_bb := pos.color_bb turn
  let pinned_bb := Generated.compute_pinned_bb pos turn turn
  let promote_layer := pos.kind_bb_promote_layer
  let pawn_bb := pos.kind_bb .pawn &&& turn_bb
  let lance_bb := pos.kind_bb .lance &&& turn_bb
  let knight_bb := pos.kind_bb .knight &&& turn_bb
  let silver_bb := pos.kind_bb .silver &&& turn_bb
  let goldish_bb := pos.goldish &&& turn_bb
  let bishopish_turn := pos.bishopish &&& turn_bb
  let bishop_bb := bishopish_turn.andNot promote_layer
  let pro_bishop_bb := bishopish_turn &&& promote_layer
  let rookish_turn := pos.rookish &&& turn_bb
  let rook_bb := rookish_turn.andNot promote_layer
  let pro_rook_bb := rookish_turn &&& promote_layer
  Generated.gen_move_evasions_to pos king_pos pinned_bb pawn_bb lance_bb knight_bb
    silver_bb goldish_bb bishop_bb pro_bishop_bb rook_bb pro_rook_bb dest shouldReturnCheck

private theorem mem_emit_move_promotions_iff (pos : PositionAux) (turn : Color)
    (src : Square) (k : Kind) (dst : Square) (shouldReturnCheck : Bool) (hm : HintedMovement) :
    hm ∈ Generated.emit_move_promotions pos turn src k dst shouldReturnCheck ↔
      ∃ promote fk,
        hm = .move src k dst promote (pos.get_kind dst) ∧
        ((promote = false ∧ fk = k ∧ Spec.isMovableDest turn dst k = true) ∨
         (promote = true ∧ k.promote = some fk ∧
          (Spec.isPromotableSq turn src = true ∨ Spec.isPromotableSq turn dst = true))) ∧
        ((!shouldReturnCheck) || Generated.does_move_check_opponent pos turn src fk dst) = true := by
  unfold Generated.emit_move_promotions emit_move promotable is_movable
  rw [List.mem_append]
  constructor
  · rintro (hProm | hUnp)
    · cases hpk : k.promote with
      | none => rw [hpk] at hProm; simp at hProm
      | some pk =>
          rw [hpk] at hProm
          dsimp only at hProm
          split at hProm <;> try (simp at hProm; done)
          next hZone =>
          split at hProm <;> try (simp at hProm; done)
          next hChk =>
          simp only [List.mem_singleton] at hProm
          rw [Bool.or_eq_true] at hZone
          exact ⟨true, pk, hProm, Or.inr ⟨rfl, rfl, hZone.symm⟩, hChk⟩
    · split at hUnp <;> try (simp at hUnp; done)
      next hMov =>
      split at hUnp <;> try (simp at hUnp; done)
      next hChk =>
      simp only [List.mem_singleton] at hUnp
      exact ⟨false, k, hUnp, Or.inl ⟨rfl, rfl, hMov⟩, hChk⟩
  · rintro ⟨promote, fk, rfl, (⟨rfl, rfl, hMov⟩ | ⟨rfl, hpk, hZone⟩), hChk⟩
    · right
      simp [hMov, hChk]
    · left
      rw [hpk]
      have hZoneB : (Spec.isPromotableSq turn dst || Spec.isPromotableSq turn src) = true :=
        Bool.or_eq_true _ _ |>.mpr hZone.symm
      simp [hZoneB, hChk]

private theorem emit_unpromotable_eq_emit_move_promotions
    (pos : PositionAux) (turn : Color) (src : Square) (k : Kind) (dst : Square)
    (shouldReturnCheck : Bool)
    (hNoProm : k.promote = none)
    (hMov : Spec.isMovableDest turn dst k = true) :
    Generated.emit_unpromotable_move pos turn src k dst shouldReturnCheck =
      Generated.emit_move_promotions pos turn src k dst shouldReturnCheck := by
  unfold Generated.emit_unpromotable_move Generated.emit_move_promotions is_movable
  simp [hNoProm, hMov]

private theorem nodup_emit_move_promotions_core (pos : PositionAux) (turn : Color)
    (src : Square) (k : Kind) (dst : Square) (shouldReturnCheck : Bool) :
    ((Generated.emit_move_promotions pos turn src k dst shouldReturnCheck).map
      HintedMovement.core).Nodup := by
  unfold Generated.emit_move_promotions emit_move
  rw [List.map_append]
  apply nodup_append_disjoint
  · cases k.promote with
    | none => simp
    | some pk =>
        dsimp only
        split
        · split <;> simp [HintedMovement.core]
        · simp
  · split
    · split <;> simp [HintedMovement.core]
    · simp
  · intro z hz1 hz2
    have h1 : z = .move src dst true := by
      cases hp : k.promote with
      | none => rw [hp] at hz1; simp at hz1
      | some pk =>
          rw [hp] at hz1; dsimp only at hz1
          split at hz1 <;> try (simp at hz1; done)
          split at hz1 <;> simp [HintedMovement.core] at hz1
          exact hz1
    have h2 : z = .move src dst false := by
      split at hz2 <;> try (simp at hz2; done)
      split at hz2 <;> simp [HintedMovement.core] at hz2
      exact hz2
    rw [h1] at h2
    cases h2

private theorem nodup_emit_unpromotable_move_core (pos : PositionAux) (turn : Color)
    (src : Square) (k : Kind) (dst : Square) (shouldReturnCheck : Bool) :
    ((Generated.emit_unpromotable_move pos turn src k dst shouldReturnCheck).map
      HintedMovement.core).Nodup := by
  unfold Generated.emit_unpromotable_move emit_move
  split <;> simp [HintedMovement.core]

private theorem core_of_mem_emit_move_promotions {pos : PositionAux} {turn : Color}
    {src : Square} {k : Kind} {dst : Square} {shouldReturnCheck : Bool} {z : Movement}
    (hz : z ∈ (Generated.emit_move_promotions pos turn src k dst shouldReturnCheck).map
      HintedMovement.core) :
    ∃ p, z = .move src dst p := by
  rw [List.mem_map] at hz
  rcases hz with ⟨hm, hMem, rfl⟩
  rcases (mem_emit_move_promotions_iff pos turn src k dst shouldReturnCheck hm).mp hMem with
    ⟨p, _, rfl, _, _⟩
  exact ⟨p, rfl⟩

private theorem core_of_mem_emit_unpromotable_move {pos : PositionAux} {turn : Color}
    {src : Square} {k : Kind} {dst : Square} {shouldReturnCheck : Bool} {z : Movement}
    (hz : z ∈ (Generated.emit_unpromotable_move pos turn src k dst shouldReturnCheck).map
      HintedMovement.core) :
    z = .move src dst false := by
  unfold Generated.emit_unpromotable_move emit_move at hz
  split at hz <;> simp [HintedMovement.core] at hz
  exact hz

-- Color-generic split bitboard characterizations for `bishop`, `proBishop`, `rook`, `proRook`, `goldish`
private theorem contains_turn_kind_bb (pos : PositionAux) (c : Color) (k : Kind) (sq : Square) :
    (pos.kind_bb k &&& pos.color_bb c).contains sq = true ↔
      pos.spec.board sq = .piece c k := by
  change (pos.bitboard c k).contains sq = true ↔ _
  rw [contains_bitboard, beq_iff_eq]

private theorem contains_turn_bishop_bb (pos : PositionAux) (c : Color) (sq : Square) :
    (((pos.bishopish &&& pos.color_bb c).andNot pos.kind_bb_promote_layer)).contains sq = true ↔
      pos.spec.board sq = .piece c .bishop := by
  suffices (((pos.bishopish &&& pos.color_bb c).andNot pos.kind_bb_promote_layer)).contains sq =
      (pos.spec.board sq == .piece c .bishop) by rw [this, beq_iff_eq]
  simp only [BitBoard.contains_andNot, BitBoard.contains_and, PositionAux.bishopish,
    PositionAux.kind_bb_promote_layer, BitBoard.contains_buildFromPred, contains_color_bb]
  cases h : pos.spec.board sq with
  | empty => cases c <;> rfl
  | stone => cases c <;> rfl
  | piece c' k => cases c <;> cases c' <;> cases k <;> rfl

private theorem contains_turn_pro_bishop_bb (pos : PositionAux) (c : Color) (sq : Square) :
    (((pos.bishopish &&& pos.color_bb c) &&& pos.kind_bb_promote_layer)).contains sq = true ↔
      pos.spec.board sq = .piece c .proBishop := by
  suffices (((pos.bishopish &&& pos.color_bb c) &&& pos.kind_bb_promote_layer)).contains sq =
      (pos.spec.board sq == .piece c .proBishop) by rw [this, beq_iff_eq]
  simp only [BitBoard.contains_and, PositionAux.bishopish,
    PositionAux.kind_bb_promote_layer, BitBoard.contains_buildFromPred, contains_color_bb]
  cases h : pos.spec.board sq with
  | empty => cases c <;> rfl
  | stone => cases c <;> rfl
  | piece c' k => cases c <;> cases c' <;> cases k <;> rfl

private theorem contains_turn_rook_bb (pos : PositionAux) (c : Color) (sq : Square) :
    (((pos.rookish &&& pos.color_bb c).andNot pos.kind_bb_promote_layer)).contains sq = true ↔
      pos.spec.board sq = .piece c .rook := by
  suffices (((pos.rookish &&& pos.color_bb c).andNot pos.kind_bb_promote_layer)).contains sq =
      (pos.spec.board sq == .piece c .rook) by rw [this, beq_iff_eq]
  simp only [BitBoard.contains_andNot, BitBoard.contains_and, PositionAux.rookish,
    PositionAux.kind_bb_promote_layer, BitBoard.contains_buildFromPred, contains_color_bb]
  cases h : pos.spec.board sq with
  | empty => cases c <;> rfl
  | stone => cases c <;> rfl
  | piece c' k => cases c <;> cases c' <;> cases k <;> rfl

private theorem contains_turn_pro_rook_bb (pos : PositionAux) (c : Color) (sq : Square) :
    (((pos.rookish &&& pos.color_bb c) &&& pos.kind_bb_promote_layer)).contains sq = true ↔
      pos.spec.board sq = .piece c .proRook := by
  suffices (((pos.rookish &&& pos.color_bb c) &&& pos.kind_bb_promote_layer)).contains sq =
      (pos.spec.board sq == .piece c .proRook) by rw [this, beq_iff_eq]
  simp only [BitBoard.contains_and, PositionAux.rookish,
    PositionAux.kind_bb_promote_layer, BitBoard.contains_buildFromPred, contains_color_bb]
  cases h : pos.spec.board sq with
  | empty => cases c <;> rfl
  | stone => cases c <;> rfl
  | piece c' k => cases c <;> cases c' <;> cases k <;> rfl

private theorem contains_turn_goldish_bb (pos : PositionAux) (c : Color) (sq : Square) :
    (pos.goldish &&& pos.color_bb c).contains sq = true ↔
      ∃ k, pos.spec.board sq = .piece c k ∧ PositionAux.isGoldishKind k = true := by
  rw [BitBoard.contains_and, Bool.and_eq_true]
  constructor
  · rintro ⟨hG, hCol⟩
    rcases (contains_color_bb_iff_piece pos c sq).mp hCol with ⟨k, hCell⟩
    simp only [PositionAux.goldish, BitBoard.contains_buildFromPred, hCell, Cell.kind?] at hG
    exact ⟨k, hCell, hG⟩
  · rintro ⟨k, hCell, hk⟩
    exact ⟨by simp [PositionAux.goldish, hCell, Cell.kind?, hk],
           (contains_color_bb_iff_piece pos c sq).mpr ⟨k, hCell⟩⟩

private theorem goldish_unpromotable_props {k : Kind}
    (hk : PositionAux.isGoldishKind k = true) (c : Color) (dst : Square) :
    k.promote = none ∧ Spec.isMovableDest c dst k = true ∧ k ≠ .king := by
  cases k <;> simp [PositionAux.isGoldishKind] at hk <;>
    cases c <;> simp [Kind.promote, Spec.isMovableDest, Spec.isBlackMovableDest, Color.isBlack]

-- Single-block membership combinators for the 11 blocks of `gen_move_evasions_to`
private theorem mem_single_prom_block (pos : PositionAux) (king_pos : Square)
    (pinned_bb atk_bb kind_bb : BitBoard) (k : Kind) (dest : Square)
    (shouldReturnCheck : Bool) (hm : HintedMovement)
    (hKindBB : ∀ src, kind_bb.contains src = true ↔ pos.spec.board src = .piece pos.turn k) :
    hm ∈ (if !kind_bb.isEmpty then
        (IntoList.toIterList (atk_bb &&& kind_bb)).flatMap (fun src =>
          if Generated.is_pin_compatible king_pos pinned_bb src dest then
            Generated.emit_move_promotions pos pos.turn src k dest shouldReturnCheck
          else [])
      else []) ↔
      ∃ src, pos.spec.board src = .piece pos.turn k ∧
        atk_bb.contains src = true ∧
        Generated.is_pin_compatible king_pos pinned_bb src dest = true ∧
        hm ∈ Generated.emit_move_promotions pos pos.turn src k dest shouldReturnCheck := by
  dsimp only [toIterList_bitboard]
  cases hEmp : kind_bb.isEmpty
  · simp only [Bool.not_false, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList,
      BitBoard.contains_and, Bool.and_eq_true, hKindBB]
    constructor
    · rintro ⟨src, ⟨hAtk, hCell⟩, hIn⟩
      split at hIn <;> try (simp at hIn; done)
      next hPin => exact ⟨src, hCell, hAtk, hPin, hIn⟩
    · rintro ⟨src, hCell, hAtk, hPin, hEm⟩
      exact ⟨src, ⟨hAtk, hCell⟩, by simp only [hPin, ↓reduceIte]; exact hEm⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨src, hCell, _⟩
    have hIn := (hKindBB src).mpr hCell
    rw [(BitBoard.isEmpty_eq_true_iff _).mp hEmp src] at hIn
    contradiction

private theorem mem_single_unprom_block (pos : PositionAux) (king_pos : Square)
    (pinned_bb atk_bb kind_bb : BitBoard) (k : Kind) (dest : Square)
    (shouldReturnCheck : Bool) (hm : HintedMovement)
    (hNoProm : k.promote = none)
    (hMov : Spec.isMovableDest pos.turn dest k = true)
    (hKindBB : ∀ src, kind_bb.contains src = true ↔ pos.spec.board src = .piece pos.turn k) :
    hm ∈ (if !kind_bb.isEmpty then
        (IntoList.toIterList (atk_bb &&& kind_bb)).flatMap (fun src =>
          if Generated.is_pin_compatible king_pos pinned_bb src dest then
            Generated.emit_unpromotable_move pos pos.turn src k dest shouldReturnCheck
          else [])
      else []) ↔
      ∃ src, pos.spec.board src = .piece pos.turn k ∧
        atk_bb.contains src = true ∧
        Generated.is_pin_compatible king_pos pinned_bb src dest = true ∧
        hm ∈ Generated.emit_move_promotions pos pos.turn src k dest shouldReturnCheck := by
  dsimp only [toIterList_bitboard]
  cases hEmp : kind_bb.isEmpty
  · simp only [Bool.not_false, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList,
      BitBoard.contains_and, Bool.and_eq_true, hKindBB]
    constructor
    · rintro ⟨src, ⟨hAtk, hCell⟩, hIn⟩
      split at hIn <;> try (simp at hIn; done)
      next hPin =>
      rw [emit_unpromotable_eq_emit_move_promotions pos pos.turn src k dest shouldReturnCheck hNoProm hMov] at hIn
      exact ⟨src, hCell, hAtk, hPin, hIn⟩
    · rintro ⟨src, hCell, hAtk, hPin, hEm⟩
      refine ⟨src, ⟨hAtk, hCell⟩, ?_⟩
      simp only [hPin, ↓reduceIte]
      rwa [emit_unpromotable_eq_emit_move_promotions pos pos.turn src k dest shouldReturnCheck hNoProm hMov]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨src, hCell, _⟩
    have hIn := (hKindBB src).mpr hCell
    rw [(BitBoard.isEmpty_eq_true_iff _).mp hEmp src] at hIn
    contradiction

private theorem mem_goldish_block (pos : PositionAux) (king_pos : Square)
    (pinned_bb atk_bb goldish_bb : BitBoard) (dest : Square)
    (shouldReturnCheck : Bool) (hm : HintedMovement)
    (hGoldBB : ∀ src, goldish_bb.contains src = true ↔
      ∃ k, pos.spec.board src = .piece pos.turn k ∧ PositionAux.isGoldishKind k = true) :
    hm ∈ (if !goldish_bb.isEmpty then
        (IntoList.toIterList (atk_bb &&& goldish_bb)).flatMap (fun src =>
          if Generated.is_pin_compatible king_pos pinned_bb src dest then
            let sk := pos.must_get_kind src
            Generated.emit_unpromotable_move pos pos.turn src sk dest shouldReturnCheck
          else [])
      else []) ↔
      ∃ src k, pos.spec.board src = .piece pos.turn k ∧
        PositionAux.isGoldishKind k = true ∧
        atk_bb.contains src = true ∧
        Generated.is_pin_compatible king_pos pinned_bb src dest = true ∧
        hm ∈ Generated.emit_move_promotions pos pos.turn src k dest shouldReturnCheck := by
  dsimp only [toIterList_bitboard]
  cases hEmp : goldish_bb.isEmpty
  · simp only [Bool.not_false, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList,
      BitBoard.contains_and, Bool.and_eq_true, hGoldBB]
    constructor
    · rintro ⟨src, ⟨hAtk, k, hCell, hkG⟩, hIn⟩
      split at hIn <;> try (simp at hIn; done)
      next hPin =>
      have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
      rw [hMust] at hIn
      have ⟨hNP, hMv, _⟩ := goldish_unpromotable_props hkG pos.turn dest
      rw [emit_unpromotable_eq_emit_move_promotions pos pos.turn src k dest shouldReturnCheck hNP hMv] at hIn
      exact ⟨src, k, hCell, hkG, hAtk, hPin, hIn⟩
    · rintro ⟨src, k, hCell, hkG, hAtk, hPin, hEm⟩
      have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
      have ⟨hNP, hMv, _⟩ := goldish_unpromotable_props hkG pos.turn dest
      refine ⟨src, ⟨hAtk, k, hCell, hkG⟩, ?_⟩
      simp only [hPin, ↓reduceIte, hMust]
      rwa [emit_unpromotable_eq_emit_move_promotions pos pos.turn src k dest shouldReturnCheck hNP hMv]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨src, k, hCell, hkG, _⟩
    have hIn := (hGoldBB src).mpr ⟨k, hCell, hkG⟩
    rw [(BitBoard.isEmpty_eq_true_iff _).mp hEmp src] at hIn
    contradiction

-- Source attack equivalences for `gen_move_evasions_to`
private theorem ortho_or_bishop_iff_proBishop (board : Square → Cell) (turn : Color) (src dest : Square) :
    ((ortho_step_power dest).contains src = true ∨ Spec.attacks board turn .bishop src dest = true) ↔
      Spec.attacks board turn .proBishop src dest = true := by
  have hBishPowSymm : (power turn src .bishop).contains dest = (bishop_power dest).contains src := by
    rw [power_opposite_symm]
    unfold bishop_power power
    simp only [BitBoard.contains_buildFromPred, bishop_attacks_color_indep]
  unfold ortho_step_power
  rw [BitBoard.contains_andNot, Bool.and_eq_true, Bool.not_eq_true', proBishop_attacks_eq, Bool.or_eq_true]
  constructor
  · rintro (⟨hKP, _⟩ | hBS)
    · exact Or.inr ((king_power_symm src dest).trans hKP)
    · exact Or.inl hBS
  · intro hOr
    cases hb : Spec.attacks board turn .bishop src dest
    · rw [hb] at hOr
      rcases hOr with hF | hKPSrc
      · cases hF
      · left
        have hKP : (king_power dest).contains src = true := (king_power_symm dest src).trans hKPSrc
        have hClear : Square.allSquares.all (fun m => !betweenPred src dest m || (board m == .empty)) = true := by
          rw [List.all_eq_true]; intro m _; rw [king_power_no_between hKPSrc]; rfl
        rw [attacks_eq_power_and_clear, hClear, Bool.and_true, hBishPowSymm] at hb
        exact ⟨hKP, hb⟩
    · exact Or.inr rfl

private theorem diag_or_rook_iff_proRook (board : Square → Cell) (turn : Color) (src dest : Square) :
    ((diag_step_power dest).contains src = true ∨ Spec.attacks board turn .rook src dest = true) ↔
      Spec.attacks board turn .proRook src dest = true := by
  have hRookPowSymm : (power turn src .rook).contains dest = (rook_power dest).contains src := by
    rw [power_opposite_symm]
    unfold rook_power power
    simp only [BitBoard.contains_buildFromPred, rook_attacks_color_indep]
  unfold diag_step_power
  rw [BitBoard.contains_andNot, Bool.and_eq_true, Bool.not_eq_true', proRook_attacks_eq, Bool.or_eq_true]
  constructor
  · rintro (⟨hKP, _⟩ | hRS)
    · exact Or.inr ((king_power_symm src dest).trans hKP)
    · exact Or.inl hRS
  · intro hOr
    cases hr : Spec.attacks board turn .rook src dest
    · rw [hr] at hOr
      rcases hOr with hF | hKPSrc
      · cases hF
      · left
        have hKP : (king_power dest).contains src = true := (king_power_symm dest src).trans hKPSrc
        have hClear : Square.allSquares.all (fun m => !betweenPred src dest m || (board m == .empty)) = true := by
          rw [List.all_eq_true]; intro m _; rw [king_power_no_between hKPSrc]; rfl
        rw [attacks_eq_power_and_clear, hClear, Bool.and_true, hRookPowSymm] at hr
        exact ⟨hKP, hr⟩
    · exact Or.inr rfl

theorem mem_gen_move_evasions_to_iff (pos : PositionAux)
    (dest : Square) (shouldReturnCheck : Bool) (hm : HintedMovement) :
    hm ∈ callGenMoveEvasionsTo pos dest shouldReturnCheck ↔
      ∃ src k promote fk,
        hm = .move src k dest promote (pos.get_kind dest) ∧
        pos.spec.board src = .piece pos.turn k ∧
        k ≠ .king ∧
        Spec.attacks pos.spec.board pos.turn k src dest = true ∧
        Generated.is_pin_compatible pos.must_turn_king_pos
          (Generated.compute_pinned_bb pos pos.turn pos.turn) src dest = true ∧
        ((promote = false ∧ fk = k ∧ Spec.isMovableDest pos.turn dest k = true) ∨
         (promote = true ∧ k.promote = some fk ∧
          (Spec.isPromotableSq pos.turn src = true ∨ Spec.isPromotableSq pos.turn dest = true))) ∧
        ((!shouldReturnCheck) || Generated.does_move_check_opponent pos pos.turn src fk dest) = true := by
  let turn := pos.turn
  let kp := pos.must_turn_king_pos
  let pbb := Generated.compute_pinned_bb pos turn turn
  have hPBMov : Spec.isMovableDest turn dest .proBishop = true := by
    cases turn <;> simp [Spec.isMovableDest, Spec.isBlackMovableDest, Color.isBlack]
  have hPRMov : Spec.isMovableDest turn dest .proRook = true := by
    cases turn <;> simp [Spec.isMovableDest, Spec.isBlackMovableDest, Color.isBlack]
  have hPawnAtk : ∀ src, (pawn_power turn.opposite dest).contains src =
      Spec.attacks pos.spec.board turn .pawn src dest := by
    intro src
    unfold pawn_power
    rw [← power_opposite_symm turn .pawn src dest, ← attacks_non_line_eq_power pos.spec.board turn .pawn rfl]
  have hSilverAtk : ∀ src, (silver_power turn.opposite dest).contains src =
      Spec.attacks pos.spec.board turn .silver src dest := by
    intro src
    unfold silver_power
    rw [← power_opposite_symm turn .silver src dest, ← attacks_non_line_eq_power pos.spec.board turn .silver rfl]
  have hGoldAtk : ∀ src k, PositionAux.isGoldishKind k = true →
      (gold_power turn.opposite dest).contains src =
        Spec.attacks pos.spec.board turn k src dest := by
    intro src k hkG
    unfold gold_power
    rw [← power_opposite_symm turn .gold src dest,
        ← goldish_power_eq_gold turn k hkG src,
        goldish_attacks_eq_gold pos.spec.board turn k hkG src dest,
        attacks_non_line_eq_power pos.spec.board turn .gold rfl,
        goldish_power_eq_gold turn k hkG src]
  have hLanceAtk : ∀ src, (lance_reachable pos.occupied_bb turn.opposite dest).contains src =
      Spec.attacks pos.spec.board turn .lance src dest := by
    intro src
    unfold lance_reachable
    rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
        ← attacks_opposite_symm pos.spec.board turn .lance src dest]
  have hKnightAtk : ∀ src, (knight_power turn.opposite dest).contains src =
      Spec.attacks pos.spec.board turn .knight src dest := by
    intro src
    unfold knight_power
    rw [← power_opposite_symm turn .knight src dest, ← attacks_non_line_eq_power pos.spec.board turn .knight rfl]
  have hBishAtk : ∀ src, (bishop_reachable pos.occupied_bb dest).contains src =
      Spec.attacks pos.spec.board turn .bishop src dest := by
    intro src
    unfold bishop_reachable
    rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
        ← bishop_attacks_color_indep pos.spec.board turn.opposite,
        ← attacks_opposite_symm pos.spec.board turn .bishop src dest]
  have hRookAtk : ∀ src, (rook_reachable pos.occupied_bb dest).contains src =
      Spec.attacks pos.spec.board turn .rook src dest := by
    intro src
    unfold rook_reachable
    rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
        ← rook_attacks_color_indep pos.spec.board turn.opposite,
        ← attacks_opposite_symm pos.spec.board turn .rook src dest]
  unfold callGenMoveEvasionsTo Generated.gen_move_evasions_to
  dsimp only
  simp only [List.mem_append]
  rw [mem_single_prom_block pos kp pbb (pawn_power turn.opposite dest) _ .pawn dest shouldReturnCheck hm (contains_turn_kind_bb pos turn .pawn),
      mem_single_prom_block pos kp pbb (silver_power turn.opposite dest) _ .silver dest shouldReturnCheck hm (contains_turn_kind_bb pos turn .silver),
      mem_goldish_block pos kp pbb (gold_power turn.opposite dest) _ dest shouldReturnCheck hm (contains_turn_goldish_bb pos turn),
      mem_single_unprom_block pos kp pbb (ortho_step_power dest) _ .proBishop dest shouldReturnCheck hm rfl hPBMov (contains_turn_pro_bishop_bb pos turn),
      mem_single_unprom_block pos kp pbb (diag_step_power dest) _ .proRook dest shouldReturnCheck hm rfl hPRMov (contains_turn_pro_rook_bb pos turn),
      mem_single_prom_block pos kp pbb (lance_reachable pos.occupied_bb turn.opposite dest) _ .lance dest shouldReturnCheck hm (contains_turn_kind_bb pos turn .lance),
      mem_single_prom_block pos kp pbb (knight_power turn.opposite dest) _ .knight dest shouldReturnCheck hm (contains_turn_kind_bb pos turn .knight),
      mem_single_prom_block pos kp pbb (bishop_reachable pos.occupied_bb dest) _ .bishop dest shouldReturnCheck hm (contains_turn_bishop_bb pos turn),
      mem_single_unprom_block pos kp pbb (bishop_reachable pos.occupied_bb dest) _ .proBishop dest shouldReturnCheck hm rfl hPBMov (contains_turn_pro_bishop_bb pos turn),
      mem_single_prom_block pos kp pbb (rook_reachable pos.occupied_bb dest) _ .rook dest shouldReturnCheck hm (contains_turn_rook_bb pos turn),
      mem_single_unprom_block pos kp pbb (rook_reachable pos.occupied_bb dest) _ .proRook dest shouldReturnCheck hm rfl hPRMov (contains_turn_pro_rook_bb pos turn)]
  suffices hMid :
      ((∃ src, pos.spec.board src = .piece turn .pawn ∧ (pawn_power turn.opposite dest).contains src = true ∧
          Generated.is_pin_compatible kp pbb src dest = true ∧ hm ∈ Generated.emit_move_promotions pos turn src .pawn dest shouldReturnCheck) ∨
       (∃ src, pos.spec.board src = .piece turn .silver ∧ (silver_power turn.opposite dest).contains src = true ∧
          Generated.is_pin_compatible kp pbb src dest = true ∧ hm ∈ Generated.emit_move_promotions pos turn src .silver dest shouldReturnCheck) ∨
       (∃ src k, pos.spec.board src = .piece turn k ∧ PositionAux.isGoldishKind k = true ∧
          (gold_power turn.opposite dest).contains src = true ∧
          Generated.is_pin_compatible kp pbb src dest = true ∧ hm ∈ Generated.emit_move_promotions pos turn src k dest shouldReturnCheck) ∨
       (∃ src, pos.spec.board src = .piece turn .proBishop ∧ (ortho_step_power dest).contains src = true ∧
          Generated.is_pin_compatible kp pbb src dest = true ∧ hm ∈ Generated.emit_move_promotions pos turn src .proBishop dest shouldReturnCheck) ∨
       (∃ src, pos.spec.board src = .piece turn .proRook ∧ (diag_step_power dest).contains src = true ∧
          Generated.is_pin_compatible kp pbb src dest = true ∧ hm ∈ Generated.emit_move_promotions pos turn src .proRook dest shouldReturnCheck) ∨
       (∃ src, pos.spec.board src = .piece turn .lance ∧ (lance_reachable pos.occupied_bb turn.opposite dest).contains src = true ∧
          Generated.is_pin_compatible kp pbb src dest = true ∧ hm ∈ Generated.emit_move_promotions pos turn src .lance dest shouldReturnCheck) ∨
       (∃ src, pos.spec.board src = .piece turn .knight ∧ (knight_power turn.opposite dest).contains src = true ∧
          Generated.is_pin_compatible kp pbb src dest = true ∧ hm ∈ Generated.emit_move_promotions pos turn src .knight dest shouldReturnCheck) ∨
       (∃ src, pos.spec.board src = .piece turn .bishop ∧ (bishop_reachable pos.occupied_bb dest).contains src = true ∧
          Generated.is_pin_compatible kp pbb src dest = true ∧ hm ∈ Generated.emit_move_promotions pos turn src .bishop dest shouldReturnCheck) ∨
       (∃ src, pos.spec.board src = .piece turn .proBishop ∧ (bishop_reachable pos.occupied_bb dest).contains src = true ∧
          Generated.is_pin_compatible kp pbb src dest = true ∧ hm ∈ Generated.emit_move_promotions pos turn src .proBishop dest shouldReturnCheck) ∨
       (∃ src, pos.spec.board src = .piece turn .rook ∧ (rook_reachable pos.occupied_bb dest).contains src = true ∧
          Generated.is_pin_compatible kp pbb src dest = true ∧ hm ∈ Generated.emit_move_promotions pos turn src .rook dest shouldReturnCheck) ∨
       (∃ src, pos.spec.board src = .piece turn .proRook ∧ (rook_reachable pos.occupied_bb dest).contains src = true ∧
          Generated.is_pin_compatible kp pbb src dest = true ∧ hm ∈ Generated.emit_move_promotions pos turn src .proRook dest shouldReturnCheck)) ↔
      (∃ src k, pos.spec.board src = .piece turn k ∧ k ≠ .king ∧
        Spec.attacks pos.spec.board turn k src dest = true ∧
        Generated.is_pin_compatible kp pbb src dest = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src k dest shouldReturnCheck) by
    rw [hMid]
    constructor
    · rintro ⟨src, k, hCell, hkNe, hAtt, hPin, hEm⟩
      rcases (mem_emit_move_promotions_iff pos turn src k dest shouldReturnCheck hm).mp hEm with
        ⟨promote, fk, rfl, hProm, hChk⟩
      exact ⟨src, k, promote, fk, rfl, hCell, hkNe, hAtt, hPin, hProm, hChk⟩
    · rintro ⟨src, k, promote, fk, rfl, hCell, hkNe, hAtt, hPin, hProm, hChk⟩
      exact ⟨src, k, hCell, hkNe, hAtt, hPin,
        (mem_emit_move_promotions_iff pos turn src k dest shouldReturnCheck _).mpr ⟨promote, fk, rfl, hProm, hChk⟩⟩
  constructor
  · rintro (⟨s, hc, ha, hp, he⟩ | ⟨s, hc, ha, hp, he⟩ | ⟨s, k, hc, hkG, ha, hp, he⟩ |
            ⟨s, hc, ha, hp, he⟩ | ⟨s, hc, ha, hp, he⟩ | ⟨s, hc, ha, hp, he⟩ |
            ⟨s, hc, ha, hp, he⟩ | ⟨s, hc, ha, hp, he⟩ | ⟨s, hc, ha, hp, he⟩ |
            ⟨s, hc, ha, hp, he⟩ | ⟨s, hc, ha, hp, he⟩)
    · exact ⟨s, .pawn, hc, by decide, (hPawnAtk s).symm.trans ha, hp, he⟩
    · exact ⟨s, .silver, hc, by decide, (hSilverAtk s).symm.trans ha, hp, he⟩
    · exact ⟨s, k, hc, (goldish_unpromotable_props hkG turn dest).2.2, (hGoldAtk s k hkG).symm.trans ha, hp, he⟩
    · exact ⟨s, .proBishop, hc, by decide, (ortho_or_bishop_iff_proBishop _ _ s dest).mp (Or.inl ha), hp, he⟩
    · exact ⟨s, .proRook, hc, by decide, (diag_or_rook_iff_proRook _ _ s dest).mp (Or.inl ha), hp, he⟩
    · exact ⟨s, .lance, hc, by decide, (hLanceAtk s).symm.trans ha, hp, he⟩
    · exact ⟨s, .knight, hc, by decide, (hKnightAtk s).symm.trans ha, hp, he⟩
    · exact ⟨s, .bishop, hc, by decide, (hBishAtk s).symm.trans ha, hp, he⟩
    · exact ⟨s, .proBishop, hc, by decide, (ortho_or_bishop_iff_proBishop _ _ s dest).mp (Or.inr ((hBishAtk s).symm.trans ha)), hp, he⟩
    · exact ⟨s, .rook, hc, by decide, (hRookAtk s).symm.trans ha, hp, he⟩
    · exact ⟨s, .proRook, hc, by decide, (diag_or_rook_iff_proRook _ _ s dest).mp (Or.inr ((hRookAtk s).symm.trans ha)), hp, he⟩
  · rintro ⟨s, k, hc, hkNe, hAtt, hp, he⟩
    cases k with
    | king => exact absurd rfl hkNe
    | pawn => exact Or.inl ⟨s, hc, (hPawnAtk s).trans hAtt, hp, he⟩
    | silver => exact Or.inr (Or.inl ⟨s, hc, (hSilverAtk s).trans hAtt, hp, he⟩)
    | gold | proPawn | proLance | proKnight | proSilver =>
        exact Or.inr (Or.inr (Or.inl ⟨s, _, hc, rfl, (hGoldAtk s _ rfl).trans hAtt, hp, he⟩))
    | lance =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hc, (hLanceAtk s).trans hAtt, hp, he⟩)))))
    | knight =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hc, (hKnightAtk s).trans hAtt, hp, he⟩))))))
    | bishop =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hc, (hBishAtk s).trans hAtt, hp, he⟩)))))))
    | proBishop =>
        rcases (ortho_or_bishop_iff_proBishop _ _ s dest).mpr hAtt with hOrtho | hSlide
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hc, hOrtho, hp, he⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hc, (hBishAtk s).trans hSlide, hp, he⟩))))))))
    | rook =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hc, (hRookAtk s).trans hAtt, hp, he⟩)))))))))
    | proRook =>
        rcases (diag_or_rook_iff_proRook _ _ s dest).mpr hAtt with hDiag | hSlide
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, hc, hDiag, hp, he⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s, hc, (hRookAtk s).trans hSlide, hp, he⟩)))))))))

-- Tag-based linear-time `Nodup` across the 11 disjoint blocks of `gen_move_evasions_to`
private def srcBlockTag (pos : PositionAux) (dest src : Square) : Option Nat :=
  match pos.spec.board src with
  | .piece c k =>
      if c == pos.turn then
        match k with
        | .pawn => some 0
        | .silver => some 1
        | .gold | .proPawn | .proLance | .proKnight | .proSilver => some 2
        | .proBishop => if (bishop_power dest).contains src then some 8 else some 3
        | .proRook => if (rook_power dest).contains src then some 10 else some 4
        | .lance => some 5
        | .knight => some 6
        | .bishop => some 7
        | .rook => some 9
        | .king => none
      else none
  | _ => none

private def moveBlockTag (pos : PositionAux) (dest : Square) : Movement → Option Nat
  | .move src _ _ => srcBlockTag pos dest src
  | .drop _ _ => none

private theorem nodup_tag_last {α : Type} (tagFn : α → Option Nat)
    {i : Nat} {l : List α}
    (hl : l.Nodup) (hTagL : ∀ z ∈ l, tagFn z = some i) :
    l.Nodup ∧ ∀ z ∈ l, ∃ j, i ≤ j ∧ tagFn z = some j :=
  ⟨hl, fun z hz => ⟨i, Nat.le_refl i, hTagL z hz⟩⟩

private theorem nodup_tag_chain {α : Type} (tagFn : α → Option Nat)
    {i : Nat} {l rest : List α}
    (hl : l.Nodup)
    (hTagL : ∀ z ∈ l, tagFn z = some i)
    (hRest : rest.Nodup ∧ ∀ z ∈ rest, ∃ j, i + 1 ≤ j ∧ tagFn z = some j) :
    (l ++ rest).Nodup ∧ ∀ z ∈ l ++ rest, ∃ j, i ≤ j ∧ tagFn z = some j := by
  refine ⟨nodup_append_disjoint hl hRest.1 ?_, ?_⟩
  · intro z hzl hzr
    rcases hRest.2 z hzr with ⟨j, hij, hzj⟩
    rw [hTagL z hzl] at hzj
    cases hzj
    omega
  · intro z hz
    rw [List.mem_append] at hz
    rcases hz with hzl | hzr
    · exact ⟨i, Nat.le_refl i, hTagL z hzl⟩
    · rcases hRest.2 z hzr with ⟨j, hij, hzj⟩
      exact ⟨j, by omega, hzj⟩

private theorem nodup_tagged_prom_block (pos : PositionAux) (king_pos : Square)
    (pinned_bb atk_bb kind_bb : BitBoard) (k : Kind) (dest : Square)
    (shouldReturnCheck : Bool) (tag : Nat)
    (hKindBB : ∀ src, kind_bb.contains src = true → pos.spec.board src = .piece pos.turn k)
    (hTag : ∀ src, pos.spec.board src = .piece pos.turn k →
      atk_bb.contains src = true → srcBlockTag pos dest src = some tag) :
    let blk := (if !kind_bb.isEmpty then
      (IntoList.toIterList (atk_bb &&& kind_bb)).flatMap (fun src =>
        if Generated.is_pin_compatible king_pos pinned_bb src dest then
          Generated.emit_move_promotions pos pos.turn src k dest shouldReturnCheck
        else [])
    else []).map HintedMovement.core
    blk.Nodup ∧ (∀ z ∈ blk, moveBlockTag pos dest z = some tag) := by
  dsimp only [toIterList_bitboard]
  constructor
  · split
    · rw [List.map_flatMap]
      apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
      · intro s _
        split
        · exact nodup_emit_move_promotions_core pos pos.turn s k dest shouldReturnCheck
        · simp
      · intro s1 _ s2 _ hsne z hz1 hz2
        split at hz1 <;> try (simp at hz1; done)
        split at hz2 <;> try (simp at hz2; done)
        rcases core_of_mem_emit_move_promotions hz1 with ⟨p1, rfl⟩
        rcases core_of_mem_emit_move_promotions hz2 with ⟨p2, heq⟩
        cases heq; exact hsne rfl
    · simp
  · intro z hz
    split at hz <;> try (simp at hz; done)
    simp only [List.mem_map, List.mem_flatMap, BitBoard.mem_toList,
      BitBoard.contains_and, Bool.and_eq_true] at hz
    rcases hz with ⟨hm, ⟨src, ⟨hAtk, hKind⟩, hIn⟩, rfl⟩
    split at hIn <;> try (simp at hIn; done)
    rcases core_of_mem_emit_move_promotions (List.mem_map_of_mem (f := HintedMovement.core) hIn) with ⟨p, hCore⟩
    rw [hCore]
    exact hTag src (hKindBB src hKind) hAtk

private theorem nodup_tagged_unprom_block (pos : PositionAux) (king_pos : Square)
    (pinned_bb atk_bb kind_bb : BitBoard) (k : Kind) (dest : Square)
    (shouldReturnCheck : Bool) (tag : Nat)
    (hKindBB : ∀ src, kind_bb.contains src = true → pos.spec.board src = .piece pos.turn k)
    (hTag : ∀ src, pos.spec.board src = .piece pos.turn k →
      atk_bb.contains src = true → srcBlockTag pos dest src = some tag) :
    let blk := (if !kind_bb.isEmpty then
      (IntoList.toIterList (atk_bb &&& kind_bb)).flatMap (fun src =>
        if Generated.is_pin_compatible king_pos pinned_bb src dest then
          Generated.emit_unpromotable_move pos pos.turn src k dest shouldReturnCheck
        else [])
    else []).map HintedMovement.core
    blk.Nodup ∧ (∀ z ∈ blk, moveBlockTag pos dest z = some tag) := by
  dsimp only [toIterList_bitboard]
  constructor
  · split
    · rw [List.map_flatMap]
      apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
      · intro s _
        split
        · exact nodup_emit_unpromotable_move_core pos pos.turn s k dest shouldReturnCheck
        · simp
      · intro s1 _ s2 _ hsne z hz1 hz2
        split at hz1 <;> try (simp at hz1; done)
        split at hz2 <;> try (simp at hz2; done)
        have h1 := core_of_mem_emit_unpromotable_move hz1
        have h2 := core_of_mem_emit_unpromotable_move hz2
        rw [h1] at h2; cases h2; exact hsne rfl
    · simp
  · intro z hz
    split at hz <;> try (simp at hz; done)
    simp only [List.mem_map, List.mem_flatMap, BitBoard.mem_toList,
      BitBoard.contains_and, Bool.and_eq_true] at hz
    rcases hz with ⟨hm, ⟨src, ⟨hAtk, hKind⟩, hIn⟩, rfl⟩
    split at hIn <;> try (simp at hIn; done)
    have hCore := core_of_mem_emit_unpromotable_move (List.mem_map_of_mem (f := HintedMovement.core) hIn)
    rw [hCore]
    exact hTag src (hKindBB src hKind) hAtk

private theorem nodup_tagged_goldish_block (pos : PositionAux) (king_pos : Square)
    (pinned_bb atk_bb goldish_bb : BitBoard) (dest : Square)
    (shouldReturnCheck : Bool)
    (hGoldBB : ∀ src, goldish_bb.contains src = true →
      ∃ k, pos.spec.board src = .piece pos.turn k ∧ PositionAux.isGoldishKind k = true) :
    let blk := (if !goldish_bb.isEmpty then
      (IntoList.toIterList (atk_bb &&& goldish_bb)).flatMap (fun src =>
        if Generated.is_pin_compatible king_pos pinned_bb src dest then
          let sk := pos.must_get_kind src
          Generated.emit_unpromotable_move pos pos.turn src sk dest shouldReturnCheck
        else [])
    else []).map HintedMovement.core
    blk.Nodup ∧ (∀ z ∈ blk, moveBlockTag pos dest z = some 2) := by
  dsimp only [toIterList_bitboard]
  constructor
  · split
    · rw [List.map_flatMap]
      apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
      · intro s _
        split
        · exact nodup_emit_unpromotable_move_core pos pos.turn s (pos.must_get_kind s) dest shouldReturnCheck
        · simp
      · intro s1 _ s2 _ hsne z hz1 hz2
        split at hz1 <;> try (simp at hz1; done)
        split at hz2 <;> try (simp at hz2; done)
        have h1 := core_of_mem_emit_unpromotable_move hz1
        have h2 := core_of_mem_emit_unpromotable_move hz2
        rw [h1] at h2; cases h2; exact hsne rfl
    · simp
  · intro z hz
    split at hz <;> try (simp at hz; done)
    simp only [List.mem_map, List.mem_flatMap, BitBoard.mem_toList,
      BitBoard.contains_and, Bool.and_eq_true] at hz
    rcases hz with ⟨hm, ⟨src, ⟨_, hGold⟩, hIn⟩, rfl⟩
    split at hIn <;> try (simp at hIn; done)
    have hCore := core_of_mem_emit_unpromotable_move (List.mem_map_of_mem (f := HintedMovement.core) hIn)
    rw [hCore]
    rcases hGoldBB src hGold with ⟨k, hCell, hkG⟩
    dsimp only [moveBlockTag, srcBlockTag]
    rw [hCell]
    cases k <;> simp [PositionAux.isGoldishKind] at hkG ⊢

theorem nodup_gen_move_evasions_to_core (pos : PositionAux)
    (dest : Square) (shouldReturnCheck : Bool) :
    ((callGenMoveEvasionsTo pos dest shouldReturnCheck).map HintedMovement.core).Nodup := by
  let turn := pos.turn
  let kp := pos.must_turn_king_pos
  let pbb := Generated.compute_pinned_bb pos turn turn
  unfold callGenMoveEvasionsTo Generated.gen_move_evasions_to
  dsimp only
  simp only [List.map_append]
  have b0 := nodup_tagged_prom_block pos kp pbb (pawn_power turn.opposite dest)
    (pos.kind_bb .pawn &&& pos.color_bb turn) .pawn dest shouldReturnCheck 0
    (fun s h => (contains_turn_kind_bb pos turn .pawn s).mp h)
    (fun s hc _ => by simp [srcBlockTag, hc])
  have b1 := nodup_tagged_prom_block pos kp pbb (silver_power turn.opposite dest)
    (pos.kind_bb .silver &&& pos.color_bb turn) .silver dest shouldReturnCheck 1
    (fun s h => (contains_turn_kind_bb pos turn .silver s).mp h)
    (fun s hc _ => by simp [srcBlockTag, hc])
  have b2 := nodup_tagged_goldish_block pos kp pbb (gold_power turn.opposite dest)
    (pos.goldish &&& pos.color_bb turn) dest shouldReturnCheck
    (fun s h => (contains_turn_goldish_bb pos turn s).mp h)
  have b3 := nodup_tagged_unprom_block pos kp pbb (ortho_step_power dest)
    ((pos.bishopish &&& pos.color_bb turn) &&& pos.kind_bb_promote_layer)
    .proBishop dest shouldReturnCheck 3
    (fun s h => (contains_turn_pro_bishop_bb pos turn s).mp h)
    (fun s hc ha => by
      unfold ortho_step_power at ha
      rw [BitBoard.contains_andNot, Bool.and_eq_true, Bool.not_eq_true'] at ha
      simp [srcBlockTag, hc, ha.2])
  have b4 := nodup_tagged_unprom_block pos kp pbb (diag_step_power dest)
    ((pos.rookish &&& pos.color_bb turn) &&& pos.kind_bb_promote_layer)
    .proRook dest shouldReturnCheck 4
    (fun s h => (contains_turn_pro_rook_bb pos turn s).mp h)
    (fun s hc ha => by
      unfold diag_step_power at ha
      rw [BitBoard.contains_andNot, Bool.and_eq_true, Bool.not_eq_true'] at ha
      simp [srcBlockTag, hc, ha.2])
  have b5 := nodup_tagged_prom_block pos kp pbb (lance_reachable pos.occupied_bb turn.opposite dest)
    (pos.kind_bb .lance &&& pos.color_bb turn) .lance dest shouldReturnCheck 5
    (fun s h => (contains_turn_kind_bb pos turn .lance s).mp h)
    (fun s hc _ => by simp [srcBlockTag, hc])
  have b6 := nodup_tagged_prom_block pos kp pbb (knight_power turn.opposite dest)
    (pos.kind_bb .knight &&& pos.color_bb turn) .knight dest shouldReturnCheck 6
    (fun s h => (contains_turn_kind_bb pos turn .knight s).mp h)
    (fun s hc _ => by simp [srcBlockTag, hc])
  have b7 := nodup_tagged_prom_block pos kp pbb (bishop_reachable pos.occupied_bb dest)
    ((pos.bishopish &&& pos.color_bb turn).andNot pos.kind_bb_promote_layer)
    .bishop dest shouldReturnCheck 7
    (fun s h => (contains_turn_bishop_bb pos turn s).mp h)
    (fun s hc _ => by simp [srcBlockTag, hc])
  have b8 := nodup_tagged_unprom_block pos kp pbb (bishop_reachable pos.occupied_bb dest)
    ((pos.bishopish &&& pos.color_bb turn) &&& pos.kind_bb_promote_layer)
    .proBishop dest shouldReturnCheck 8
    (fun s h => (contains_turn_pro_bishop_bb pos turn s).mp h)
    (fun s hc ha => by
      unfold bishop_reachable at ha
      rw [BitBoard.contains_buildFromPred, attacks_eq_power_and_clear, Bool.and_eq_true] at ha
      have hBP : (bishop_power dest).contains s = true := ha.1
      simp [srcBlockTag, hc, hBP])
  have b9 := nodup_tagged_prom_block pos kp pbb (rook_reachable pos.occupied_bb dest)
    ((pos.rookish &&& pos.color_bb turn).andNot pos.kind_bb_promote_layer)
    .rook dest shouldReturnCheck 9
    (fun s h => (contains_turn_rook_bb pos turn s).mp h)
    (fun s hc _ => by simp [srcBlockTag, hc])
  have b10 := nodup_tagged_unprom_block pos kp pbb (rook_reachable pos.occupied_bb dest)
    ((pos.rookish &&& pos.color_bb turn) &&& pos.kind_bb_promote_layer)
    .proRook dest shouldReturnCheck 10
    (fun s h => (contains_turn_pro_rook_bb pos turn s).mp h)
    (fun s hc ha => by
      unfold rook_reachable at ha
      rw [BitBoard.contains_buildFromPred, attacks_eq_power_and_clear, Bool.and_eq_true] at ha
      have hRP : (rook_power dest).contains s = true := ha.1
      simp [srcBlockTag, hc, hRP])
  let tagFn := moveBlockTag pos dest
  exact (nodup_tag_chain tagFn b0.1 b0.2
    (nodup_tag_chain tagFn b1.1 b1.2
    (nodup_tag_chain tagFn b2.1 b2.2
    (nodup_tag_chain tagFn b3.1 b3.2
    (nodup_tag_chain tagFn b4.1 b4.2
    (nodup_tag_chain tagFn b5.1 b5.2
    (nodup_tag_chain tagFn b6.1 b6.2
    (nodup_tag_chain tagFn b7.1 b7.2
    (nodup_tag_chain tagFn b8.1 b8.2
    (nodup_tag_chain tagFn b9.1 b9.2
    (nodup_tag_last tagFn b10.1 b10.2))))))))))).1

-- ============================================================================
-- 5. `non_king_turn` & `gen_evasions` Top-Level `Nodup`
-- ============================================================================

theorem non_king_turn_not_isEmpty_of_piece {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    {src : Square} {k : Kind}
    (hSrc : pos.spec.board src = .piece pos.turn k)
    (hkNeKing : k ≠ .king) :
    (!((pos.color_bb pos.turn).without pos.must_turn_king_pos).isEmpty) = true := by
  have ⟨htkAt, _, _⟩ := must_turn_king_pos_spec hValid
  have hNeTk : src ≠ pos.must_turn_king_pos := by
    intro heq; rw [heq, htkAt] at hSrc; cases hSrc; exact hkNeKing rfl
  have hIn : ((pos.color_bb pos.turn).without pos.must_turn_king_pos).contains src = true := by
    rw [BitBoard.contains_without, Bool.and_eq_true]
    exact ⟨(contains_color_bb_iff_piece pos pos.turn src).mpr ⟨k, hSrc⟩,
           by simp [beq_false_of_ne hNeTk]⟩
  cases hEmp : ((pos.color_bb pos.turn).without pos.must_turn_king_pos).isEmpty
  · rfl
  · rw [(BitBoard.isEmpty_eq_true_iff _).mp hEmp src] at hIn
    contradiction

private theorem core_of_mem_gen_move_evasions_to {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    {dest : Square} {shouldReturnCheck : Bool} {z : Movement}
    (hz : z ∈ (callGenMoveEvasionsTo pos dest shouldReturnCheck).map HintedMovement.core) :
    ∃ src p, z = .move src dest p ∧ src ≠ pos.must_turn_king_pos := by
  have ⟨htkAt, _, _⟩ := must_turn_king_pos_spec hValid
  rw [List.mem_map] at hz
  rcases hz with ⟨hm, hMem, rfl⟩
  rcases (mem_gen_move_evasions_to_iff pos dest shouldReturnCheck hm).mp hMem with
    ⟨src, k, promote, _, rfl, hCell, hkNeKing, _⟩
  refine ⟨src, promote, rfl, ?_⟩
  intro heq
  rw [heq, htkAt] at hCell
  cases hCell
  exact hkNeKing rfl

private theorem core_of_mem_gen_king_evasions {pos : PositionAux}
    {shouldReturnCheck : Bool} {z : Movement}
    (hz : z ∈ (Generated.gen_king_evasions pos shouldReturnCheck).map HintedMovement.core) :
    ∃ dst, z = .move pos.must_turn_king_pos dst false := by
  unfold Generated.gen_king_evasions emit_move at hz
  dsimp only [toIterList_bitboard] at hz
  split at hz
  · simp at hz
  · split at hz
    · simp at hz
    · simp only [List.mem_map, List.mem_flatMap] at hz
      rcases hz with ⟨hm, ⟨dst, _, hIn⟩, rfl⟩
      split at hIn <;> simp at hIn
      subst hIn
      exact ⟨dst, rfl⟩

theorem nodup_gen_evasions_core {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    (att : Attacker) (shouldReturnCheck : Bool) :
    ((Generated.gen_evasions pos att shouldReturnCheck).map HintedMovement.core).Nodup := by
  let turn := pos.turn
  let king_pos := pos.must_turn_king_pos
  let non_king_turn := (pos.color_bb turn).without king_pos
  let between_bb := Generated.checker_between king_pos att.first_pos att.first_kind
  have hLineMovesNodup :
      (((callGenMoveEvasionsTo pos att.first_pos shouldReturnCheck) ++
        (between_bb.toList.flatMap (fun bsq => callGenMoveEvasionsTo pos bsq shouldReturnCheck))).map
          HintedMovement.core).Nodup := by
    rw [List.map_append]
    apply nodup_append_disjoint (nodup_gen_move_evasions_to_core pos att.first_pos shouldReturnCheck)
    · rw [List.map_flatMap]
      apply nodup_flatMap_disjoint (BitBoard.nodup_toList between_bb)
      · intro bsq _
        exact nodup_gen_move_evasions_to_core pos bsq shouldReturnCheck
      · intro b1 _ b2 _ hbne z hz1 hz2
        rcases core_of_mem_gen_move_evasions_to hValid hz1 with ⟨_, _, rfl, _⟩
        rcases core_of_mem_gen_move_evasions_to hValid hz2 with ⟨_, _, heq, _⟩
        cases heq; exact hbne rfl
    · intro z hzCap hzBlk
      rw [List.map_flatMap, List.mem_flatMap] at hzBlk
      rcases hzBlk with ⟨bsq, hMemBet, hzBsq⟩
      have hBet := checker_between_imp_betweenPred king_pos att.first_pos att.first_kind bsq
        ((BitBoard.mem_toList between_bb bsq).mp hMemBet)
      have hBsqNeAtt : bsq ≠ att.first_pos := (ne_endpoints_of_betweenPred hBet).2
      rcases core_of_mem_gen_move_evasions_to hValid hzCap with ⟨_, _, rfl, _⟩
      rcases core_of_mem_gen_move_evasions_to hValid hzBsq with ⟨_, _, heq, _⟩
      cases heq; exact hBsqNeAtt rfl
  unfold Generated.gen_evasions
  dsimp only [toIterList_bitboard]
  change (((Generated.gen_king_evasions pos shouldReturnCheck) ++
    (if !att.has_double_check then
      if att.first_kind.isLinePiece then
        Generated.gen_interposition_drops pos turn king_pos att.first_pos shouldReturnCheck ++
          (if !non_king_turn.isEmpty then
            callGenMoveEvasionsTo pos att.first_pos shouldReturnCheck ++
              between_bb.toList.flatMap (fun bsq => callGenMoveEvasionsTo pos bsq shouldReturnCheck)
          else [])
      else
        if !non_king_turn.isEmpty then
          callGenMoveEvasionsTo pos att.first_pos shouldReturnCheck
        else []
    else [])).map HintedMovement.core).Nodup
  rw [List.map_append]
  apply nodup_append_disjoint (nodup_gen_king_evasions_core pos shouldReturnCheck)
  · split
    · split
      · rw [List.map_append]
        apply nodup_append_disjoint
          (nodup_gen_interposition_drops_core pos turn king_pos att.first_pos shouldReturnCheck)
        · split
          · exact hLineMovesNodup
          · simp
        · intro z hzDrop hzMoves
          rcases core_of_mem_gen_interposition_drops hzDrop with ⟨_, _, rfl, _⟩
          split at hzMoves <;> try (simp at hzMoves; done)
          rw [List.map_append, List.mem_append] at hzMoves
          rcases hzMoves with hzCap | hzBlk
          · rcases core_of_mem_gen_move_evasions_to hValid hzCap with ⟨_, _, heq, _⟩; cases heq
          · rw [List.map_flatMap, List.mem_flatMap] at hzBlk
            rcases hzBlk with ⟨_, _, hzBsq⟩
            rcases core_of_mem_gen_move_evasions_to hValid hzBsq with ⟨_, _, heq, _⟩; cases heq
      · split
        · exact nodup_gen_move_evasions_to_core pos att.first_pos shouldReturnCheck
        · simp
    · simp
  · intro z hzKing hzNonKing
    rcases core_of_mem_gen_king_evasions hzKing with ⟨dst, rfl⟩
    split at hzNonKing <;> try (simp at hzNonKing; done)
    split at hzNonKing
    · rw [List.map_append, List.mem_append] at hzNonKing
      rcases hzNonKing with hzDrop | hzMoves
      · rcases core_of_mem_gen_interposition_drops hzDrop with ⟨_, _, heq, _⟩; cases heq
      · split at hzMoves <;> try (simp at hzMoves; done)
        rw [List.map_append, List.mem_append] at hzMoves
        rcases hzMoves with hzCap | hzBlk
        · rcases core_of_mem_gen_move_evasions_to hValid hzCap with ⟨_, _, heq, hne⟩
          cases heq; exact hne rfl
        · rw [List.map_flatMap, List.mem_flatMap] at hzBlk
          rcases hzBlk with ⟨_, _, hzBsq⟩
          rcases core_of_mem_gen_move_evasions_to hValid hzBsq with ⟨_, _, heq, hne⟩
          cases heq; exact hne rfl
    · split at hzNonKing <;> try (simp at hzNonKing; done)
      rcases core_of_mem_gen_move_evasions_to hValid hzNonKing with ⟨_, _, heq, hne⟩
      cases heq; exact hne rfl

end Fmrs.Proofs
