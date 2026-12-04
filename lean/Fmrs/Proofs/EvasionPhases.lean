import Fmrs.Proofs.EvasionDefs

namespace Fmrs.Proofs

/-!
# Check Evasion Phase Characterization & No-Duplicates (`EvasionPhases.lean`)

Proves exact membership (`↔`) and `Nodup` (on `Movement` cores) for:
1. `ordered_between` and `king_then_king_or_night_power`
2. `Generated.gen_king_evasions`
3. `Generated.gen_evasions_to`
4. `Generated.gen_evasions`
-/

-- ============================================================================
-- 1. `ordered_between` & `king_then_king_or_night_power` Lemmas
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
  let lances := pos.bitboard opp .lance
  let bishopish := pos.bishopish &&& opp_bb
  let rookish := pos.rookish &&& opp_bb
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
    have hTkNeDst : tk ≠ dst := by
      intro heq; subst heq
      unfold king_power at hKingPow
      rw [power_irreflexive] at hKingPow
      contradiction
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
    -- Equivalence via negated forms (unsafe in kernel ↔ `isSquareAttackedBy board' opp dst = true`)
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
        rw [BitBoard.mem_toList, contains_bitboard, beq_iff_eq] at haIn
        unfold lance_reachable at hReach
        rw [BitBoard.contains_buildFromPred] at hReach
        have haNeDst : a ≠ dst := by
          intro heq; subst heq; rw [attacks_irreflexive] at hReach; contradiction
        rw [hAttOccEq] at hReach
        unfold Spec.isSquareAttackedBy
        rw [List.any_eq_true]
        refine ⟨a, Square.mem_allSquares a, ?_⟩
        rw [(hOppOnBoard' a .lance).mpr ⟨haNeDst, haIn⟩]
        simp [hReach]
      · -- Bishop / ProBishop attacker
        rw [List.any_eq_true] at hBish
        rcases hBish with ⟨a, haIn, hReach⟩
        rw [BitBoard.mem_toList, BitBoard.contains_and, Bool.and_eq_true] at haIn
        rcases haIn with ⟨hBi, hCap⟩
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
        rw [BitBoard.mem_toList, BitBoard.contains_and, Bool.and_eq_true] at haIn
        rcases haIn with ⟨hRi, hCap⟩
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
          cases ak with
          | lance =>
              right; left; left
              rw [List.any_eq_true]
              refine ⟨a, ?_, ?_⟩
              · rw [BitBoard.mem_toList, contains_bitboard, beq_iff_eq]; exact hCellA
              · unfold lance_reachable
                rw [BitBoard.contains_buildFromPred, hAttOccEq]
                exact hAtt
          | bishop =>
              right; left; right
              rw [List.any_eq_true]
              refine ⟨a, ?_, ?_⟩
              · rw [BitBoard.mem_toList, BitBoard.contains_and, Bool.and_eq_true]
                exact ⟨by simp [PositionAux.bishopish, hCellA, Cell.kind?, PositionAux.isBishopishKind], hCapA⟩
              · unfold bishop_reachable
                rw [BitBoard.contains_buildFromPred, hAttOccEq, ← bishop_attacks_color_indep board' opp]
                exact hAtt
          | rook =>
              right; right
              rw [List.any_eq_true]
              refine ⟨a, ?_, ?_⟩
              · rw [BitBoard.mem_toList, BitBoard.contains_and, Bool.and_eq_true]
                exact ⟨by simp [PositionAux.rookish, hCellA, Cell.kind?, PositionAux.isRookishKind], hCapA⟩
              · unfold rook_reachable
                rw [BitBoard.contains_buildFromPred, hAttOccEq, ← rook_attacks_color_indep board' opp]
                exact hAtt
          | proBishop =>
              rw [proBishop_attacks_eq, Bool.or_eq_true] at hAtt
              rcases hAtt with hBishSlide | hKingStep
              · right; left; right
                rw [List.any_eq_true]
                refine ⟨a, ?_, ?_⟩
                · rw [BitBoard.mem_toList, BitBoard.contains_and, Bool.and_eq_true]
                  exact ⟨by simp [PositionAux.bishopish, hCellA, Cell.kind?, PositionAux.isBishopishKind], hCapA⟩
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
                · rw [BitBoard.mem_toList, BitBoard.contains_and, Bool.and_eq_true]
                  exact ⟨by simp [PositionAux.rookish, hCellA, Cell.kind?, PositionAux.isRookishKind], hCapA⟩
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
-- 3. `gen_evasions_to` Membership & `Nodup`
-- ============================================================================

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

/-- Exact 5-way disjoint partition of non-king `turn` piece attacks into `(around, lance, knight, bishopish, rookish)`. -/
private theorem evasion_source_partition (board : Square → Cell) (turn : Color)
    (src dest : Square) (k : Kind) (hkNeKing : k ≠ .king) :
    let cAround := (king_power dest).contains src = true ∧
      (!Generated.is_around_dest_handled_by_leap src dest k turn) = true ∧
      (power turn src k).contains dest = true
    let cLance := k = .lance ∧ Spec.attacks board turn .lance src dest = true
    let cKnight := k = .knight ∧ Spec.attacks board turn .knight src dest = true
    let cBish := (k = .bishop ∨ k = .proBishop) ∧ Spec.attacks board turn .bishop src dest = true
    let cRook := (k = .rook ∨ k = .proRook) ∧ Spec.attacks board turn .rook src dest = true
    ((cAround ∨ cLance ∨ cKnight ∨ cBish ∨ cRook) ↔ Spec.attacks board turn k src dest = true) ∧
    ¬(cAround ∧ cLance) ∧ ¬(cAround ∧ cKnight) ∧ ¬(cAround ∧ cBish) ∧ ¬(cAround ∧ cRook) ∧
    ¬(cLance ∧ cKnight) ∧ ¬(cLance ∧ cBish) ∧ ¬(cLance ∧ cRook) ∧
    ¬(cKnight ∧ cBish) ∧ ¬(cKnight ∧ cRook) ∧ ¬(cBish ∧ cRook) := by
  dsimp only
  -- Helper: when `(king_power dest).contains src = true`, `betweenPred src dest m = false`
  have hKingClear : (king_power dest).contains src = true →
      ∀ m, betweenPred src dest m = false := by
    intro hKP m
    rw [king_power_symm] at hKP
    unfold king_power power at hKP
    rw [BitBoard.contains_buildFromPred] at hKP
    unfold Spec.attacks at hKP
    have hSlideK : Spec.slideDirs .black .king = [] := rfl
    simp only [hSlideK, List.any_nil, Bool.or_false] at hKP
    exact stepDirs_no_between .black .king src dest m hKP
  have hLK : ¬((k = .lance ∧ Spec.attacks board turn .lance src dest = true) ∧
      (k = .knight ∧ Spec.attacks board turn .knight src dest = true)) := by
    rintro ⟨⟨rfl, _⟩, ⟨h, _⟩⟩; cases h
  have hLB : ¬((k = .lance ∧ Spec.attacks board turn .lance src dest = true) ∧
      ((k = .bishop ∨ k = .proBishop) ∧ Spec.attacks board turn .bishop src dest = true)) := by
    rintro ⟨⟨rfl, _⟩, ⟨h | h, _⟩⟩ <;> cases h
  have hLR : ¬((k = .lance ∧ Spec.attacks board turn .lance src dest = true) ∧
      ((k = .rook ∨ k = .proRook) ∧ Spec.attacks board turn .rook src dest = true)) := by
    rintro ⟨⟨rfl, _⟩, ⟨h | h, _⟩⟩ <;> cases h
  have hKnB : ¬((k = .knight ∧ Spec.attacks board turn .knight src dest = true) ∧
      ((k = .bishop ∨ k = .proBishop) ∧ Spec.attacks board turn .bishop src dest = true)) := by
    rintro ⟨⟨rfl, _⟩, ⟨h | h, _⟩⟩ <;> cases h
  have hKnR : ¬((k = .knight ∧ Spec.attacks board turn .knight src dest = true) ∧
      ((k = .rook ∨ k = .proRook) ∧ Spec.attacks board turn .rook src dest = true)) := by
    rintro ⟨⟨rfl, _⟩, ⟨h | h, _⟩⟩ <;> cases h
  have hBR : ¬(((k = .bishop ∨ k = .proBishop) ∧ Spec.attacks board turn .bishop src dest = true) ∧
      ((k = .rook ∨ k = .proRook) ∧ Spec.attacks board turn .rook src dest = true)) := by
    rintro ⟨⟨rfl | rfl, _⟩, ⟨h | h, _⟩⟩ <;> cases h
  cases k with
  | king => exact absurd rfl hkNeKing
  | lance =>
      have hAroundF : ¬((king_power dest).contains src = true ∧
          (!Generated.is_around_dest_handled_by_leap src dest .lance turn) = true ∧
          (power turn src .lance).contains dest = true) := by
        rintro ⟨_, hNotLeap, hPow⟩
        unfold Generated.is_around_dest_handled_by_leap lance_power at hNotLeap
        rw [← power_opposite_symm turn .lance src dest, hPow] at hNotLeap
        contradiction
      refine ⟨?_, ?_, ?_, ?_, ?_, hLK, hLB, hLR, hKnB, hKnR, hBR⟩
      · constructor
        · rintro (hA | ⟨_, hL⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact absurd hA hAroundF
          · exact hL
          · cases h
          · rcases h with h | h <;> cases h
          · rcases h with h | h <;> cases h
        · intro hAtt
          exact Or.inr (Or.inl ⟨rfl, hAtt⟩)
      · rintro ⟨hA, _⟩; exact hAroundF hA
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨_, h | h, _⟩ <;> cases h
      · rintro ⟨_, h | h, _⟩ <;> cases h
  | knight =>
      have hAroundF : ¬((king_power dest).contains src = true ∧
          (!Generated.is_around_dest_handled_by_leap src dest .knight turn) = true ∧
          (power turn src .knight).contains dest = true) := by
        rintro ⟨hKP, _, hPow⟩
        rw [king_power_contains_iff] at hKP
        unfold power at hPow
        rw [BitBoard.contains_buildFromPred] at hPow
        unfold Spec.attacks at hPow
        have hDr : (dest.rowInt - src.rowInt).natAbs = 2 := by
          cases turn <;>
            simp [Spec.stepDirs, Spec.slideDirs, Color.isBlack, Bool.and_eq_true, beq_iff_eq] at hPow <;>
            rcases hPow with ⟨_, hr⟩ | ⟨_, hr⟩ <;> omega
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, hLK, hLB, hLR, hKnB, hKnR, hBR⟩
      · constructor
        · rintro (hA | ⟨h, _⟩ | ⟨_, hKn⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · exact absurd hA hAroundF
          · cases h
          · exact hKn
          · rcases h with h | h <;> cases h
          · rcases h with h | h <;> cases h
        · intro hAtt
          exact Or.inr (Or.inr (Or.inl ⟨rfl, hAtt⟩))
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨hA, _⟩; exact hAroundF hA
      · rintro ⟨_, h | h, _⟩ <;> cases h
      · rintro ⟨_, h | h, _⟩ <;> cases h
  | bishop =>
      have hPowEq : (power turn src .bishop).contains dest = (bishop_power dest).contains src := by
        rw [power_opposite_symm]
        unfold bishop_power power
        simp only [BitBoard.contains_buildFromPred, bishop_attacks_color_indep]
      have hAroundF : ¬((king_power dest).contains src = true ∧
          (!Generated.is_around_dest_handled_by_leap src dest .bishop turn) = true ∧
          (power turn src .bishop).contains dest = true) := by
        rintro ⟨_, hNotLeap, hPow⟩
        unfold Generated.is_around_dest_handled_by_leap at hNotLeap
        rw [hPowEq] at hPow
        rw [hPow] at hNotLeap
        contradiction
      refine ⟨?_, ?_, ?_, ?_, ?_, hLK, hLB, hLR, hKnB, hKnR, hBR⟩
      · constructor
        · rintro (hA | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hB⟩ | ⟨h, _⟩)
          · exact absurd hA hAroundF
          · cases h
          · cases h
          · exact hB
          · rcases h with h | h <;> cases h
        · intro hAtt
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, hAtt⟩)))
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨hA, _⟩; exact hAroundF hA
      · rintro ⟨_, h | h, _⟩ <;> cases h
  | proBishop =>
      have hBishPowSymm : (power turn src .bishop).contains dest = (bishop_power dest).contains src := by
        rw [power_opposite_symm]
        unfold bishop_power power
        simp only [BitBoard.contains_buildFromPred, bishop_attacks_color_indep]
      have hAroundIff : ((king_power dest).contains src = true ∧
          (!Generated.is_around_dest_handled_by_leap src dest .proBishop turn) = true ∧
          (power turn src .proBishop).contains dest = true) ↔
          ((king_power src).contains dest = true ∧ Spec.attacks board turn .bishop src dest = false) := by
        unfold Generated.is_around_dest_handled_by_leap
        constructor
        · rintro ⟨hKP, hNotBP, _⟩
          have hKPSrc : (king_power src).contains dest = true := (king_power_symm src dest).trans hKP
          have hBPF : (bishop_power dest).contains src = false := (Bool.not_eq_true' _).mp hNotBP
          refine ⟨hKPSrc, ?_⟩
          rw [attacks_eq_power_and_clear, hBishPowSymm, hBPF, Bool.false_and]
        · rintro ⟨hKPSrc, hBishF⟩
          have hKP : (king_power dest).contains src = true := (king_power_symm dest src).trans hKPSrc
          have hClearAll : Square.allSquares.all (fun m => !betweenPred src dest m || (board m == .empty)) = true := by
            rw [List.all_eq_true]; intro m _; rw [hKingClear hKP m]; rfl
          rw [attacks_eq_power_and_clear, hClearAll, Bool.and_true, hBishPowSymm] at hBishF
          have hPowPB : (power turn src .proBishop).contains dest = true := by
            unfold power
            rw [BitBoard.contains_buildFromPred, proBishop_attacks_eq, hKPSrc, Bool.or_true]
          exact ⟨hKP, (Bool.not_eq_true' _).mpr hBishF, hPowPB⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, hLK, hLB, hLR, hKnB, hKnR, hBR⟩
      · rw [hAroundIff, proBishop_attacks_eq, Bool.or_eq_true]
        constructor
        · rintro (⟨hKP, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hB⟩ | ⟨h, _⟩)
          · exact Or.inr hKP
          · cases h
          · cases h
          · exact Or.inl hB
          · rcases h with h | h <;> cases h
        · intro hOr
          cases hb : Spec.attacks board turn .bishop src dest
          · rw [hb] at hOr
            rcases hOr with hF | hKP
            · cases hF
            · exact Or.inl ⟨hKP, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, rfl⟩)))
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨hA, _, hB⟩
        have ⟨_, hBF⟩ := hAroundIff.mp hA
        rw [hBF] at hB; contradiction
      · rintro ⟨_, h | h, _⟩ <;> cases h
  | rook =>
      have hPowEq : (power turn src .rook).contains dest = (rook_power dest).contains src := by
        rw [power_opposite_symm]
        unfold rook_power power
        simp only [BitBoard.contains_buildFromPred, rook_attacks_color_indep]
      have hAroundF : ¬((king_power dest).contains src = true ∧
          (!Generated.is_around_dest_handled_by_leap src dest .rook turn) = true ∧
          (power turn src .rook).contains dest = true) := by
        rintro ⟨_, hNotLeap, hPow⟩
        unfold Generated.is_around_dest_handled_by_leap at hNotLeap
        rw [hPowEq] at hPow
        rw [hPow] at hNotLeap
        contradiction
      refine ⟨?_, ?_, ?_, ?_, ?_, hLK, hLB, hLR, hKnB, hKnR, hBR⟩
      · constructor
        · rintro (hA | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hR⟩)
          · exact absurd hA hAroundF
          · cases h
          · cases h
          · rcases h with h | h <;> cases h
          · exact hR
        · intro hAtt
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hAtt⟩)))
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨_, h | h, _⟩ <;> cases h
      · rintro ⟨hA, _⟩; exact hAroundF hA
  | proRook =>
      have hRookPowSymm : (power turn src .rook).contains dest = (rook_power dest).contains src := by
        rw [power_opposite_symm]
        unfold rook_power power
        simp only [BitBoard.contains_buildFromPred, rook_attacks_color_indep]
      have hAroundIff : ((king_power dest).contains src = true ∧
          (!Generated.is_around_dest_handled_by_leap src dest .proRook turn) = true ∧
          (power turn src .proRook).contains dest = true) ↔
          ((king_power src).contains dest = true ∧ Spec.attacks board turn .rook src dest = false) := by
        unfold Generated.is_around_dest_handled_by_leap
        constructor
        · rintro ⟨hKP, hNotRP, _⟩
          have hKPSrc : (king_power src).contains dest = true := (king_power_symm src dest).trans hKP
          have hRPF : (rook_power dest).contains src = false := (Bool.not_eq_true' _).mp hNotRP
          refine ⟨hKPSrc, ?_⟩
          rw [attacks_eq_power_and_clear, hRookPowSymm, hRPF, Bool.false_and]
        · rintro ⟨hKPSrc, hRookF⟩
          have hKP : (king_power dest).contains src = true := (king_power_symm dest src).trans hKPSrc
          have hClearAll : Square.allSquares.all (fun m => !betweenPred src dest m || (board m == .empty)) = true := by
            rw [List.all_eq_true]; intro m _; rw [hKingClear hKP m]; rfl
          rw [attacks_eq_power_and_clear, hClearAll, Bool.and_true, hRookPowSymm] at hRookF
          have hPowPR : (power turn src .proRook).contains dest = true := by
            unfold power
            rw [BitBoard.contains_buildFromPred, proRook_attacks_eq, hKPSrc, Bool.or_true]
          exact ⟨hKP, (Bool.not_eq_true' _).mpr hRookF, hPowPR⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, hLK, hLB, hLR, hKnB, hKnR, hBR⟩
      · rw [hAroundIff, proRook_attacks_eq, Bool.or_eq_true]
        constructor
        · rintro (⟨hKP, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hR⟩)
          · exact Or.inr hKP
          · cases h
          · cases h
          · rcases h with h | h <;> cases h
          · exact Or.inl hR
        · intro hOr
          cases hr : Spec.attacks board turn .rook src dest
          · rw [hr] at hOr
            rcases hOr with hF | hKP
            · cases hF
            · exact Or.inl ⟨hKP, rfl⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)))
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨_, h | h, _⟩ <;> cases h
      · rintro ⟨hA, _, hR⟩
        have ⟨_, hRF⟩ := hAroundIff.mp hA
        rw [hRF] at hR; contradiction
  | pawn | silver | gold | proPawn | proLance | proKnight | proSilver =>
      refine ⟨?_, ?_, ?_, ?_, ?_, hLK, hLB, hLR, hKnB, hKnR, hBR⟩
      · unfold Generated.is_around_dest_handled_by_leap
        constructor
        · rintro (⟨_, _, hPow⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
          · rwa [attacks_non_line_eq_power board turn _ rfl]
          · cases h
          · cases h
          · rcases h with h | h <;> cases h
          · rcases h with h | h <;> cases h
        · intro hAtt
          rw [attacks_non_line_eq_power board turn _ rfl] at hAtt
          have hKPSrc := psg_power_sub_king_power turn _ rfl src dest hAtt
          exact Or.inl ⟨(king_power_symm dest src).trans hKPSrc, rfl, hAtt⟩
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨_, h, _⟩; cases h
      · rintro ⟨_, h | h, _⟩ <;> cases h
      · rintro ⟨_, h | h, _⟩ <;> cases h

theorem mem_gen_evasions_to_iff {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    (dest : Square) (includeDrop shouldReturnCheck : Bool) (hm : HintedMovement) :
    let king_pos := pos.must_turn_king_pos
    let pinned_bb := Generated.compute_pinned_bb pos pos.turn pos.turn
    let turn_bb := pos.color_bb pos.turn
    let lance_bb := pos.kind_bb .lance &&& turn_bb
    let knight_bb := pos.kind_bb .knight &&& turn_bb
    let bishopish_bb := pos.bishopish &&& turn_bb
    let rookish_bb := pos.rookish &&& turn_bb
    hm ∈ Generated.gen_evasions_to pos king_pos pinned_bb lance_bb knight_bb
           bishopish_bb rookish_bb dest includeDrop shouldReturnCheck ↔
      ((includeDrop = true ∧
        ∃ kind,
          hm = .drop dest kind ∧
          kind.isHandKind = true ∧
          Spec.hasHand pos.spec pos.turn kind = true ∧
          ¬(kind = .pawn ∧ Spec.colHasPawn pos.spec.board pos.turn dest.col = true) ∧
          Spec.isMovableDest pos.turn dest kind = true ∧
          ((!shouldReturnCheck) || Generated.does_drop_check_opponent pos pos.turn dest kind) = true) ∨
       (∃ src k promote fk,
          hm = .move src k dest promote (pos.get_kind dest) ∧
          pos.spec.board src = .piece pos.turn k ∧
          k ≠ .king ∧
          Spec.attacks pos.spec.board pos.turn k src dest = true ∧
          Generated.is_pin_compatible king_pos pinned_bb src dest = true ∧
          ((promote = false ∧ fk = k ∧ Spec.isMovableDest pos.turn dest k = true) ∨
           (promote = true ∧ k.promote = some fk ∧
            (Spec.isPromotableSq pos.turn src = true ∨ Spec.isPromotableSq pos.turn dest = true))) ∧
          ((!shouldReturnCheck) || Generated.does_move_check_opponent pos pos.turn src fk dest) = true)) := by
  intro king_pos pinned_bb turn_bb lance_bb knight_bb bishopish_bb rookish_bb
  have ⟨htkAt, htkUniq, _⟩ := must_turn_king_pos_spec hValid
  let turn := pos.turn
  unfold Generated.gen_evasions_to
  dsimp only [toIterList_list, toIterList_bitboard]
  simp only [List.mem_append]
  -- 1. Drop list characterization
  have hDrop : (hm ∈ if includeDrop then
      (pos.hand_kinds turn).flatMap (fun kind =>
        if !((kind == .pawn) && pos.col_has_pawn_at turn dest) then
          if is_movable turn dest kind then
            if (!shouldReturnCheck) || Generated.does_drop_check_opponent pos turn dest kind then
              emit_drop pos dest kind
            else []
          else []
        else [])
    else []) ↔
      (includeDrop = true ∧
       ∃ kind,
         hm = .drop dest kind ∧
         kind.isHandKind = true ∧
         Spec.hasHand pos.spec turn kind = true ∧
         ¬(kind = .pawn ∧ Spec.colHasPawn pos.spec.board turn dest.col = true) ∧
         Spec.isMovableDest turn dest kind = true ∧
         ((!shouldReturnCheck) || Generated.does_drop_check_opponent pos turn dest kind) = true) := by
    cases includeDrop
    · simp
    · simp only [↓reduceIte, true_and, PositionAux.hand_kinds, PositionAux.col_has_pawn_at,
        is_movable, emit_drop, List.mem_flatMap, List.mem_filter, Kind.mem_handKinds_iff]
      constructor
      · rintro ⟨kind, ⟨hHK, hHH⟩, hIf1⟩
        by_cases hNoNifu : (!((kind == .pawn) && Spec.colHasPawn pos.spec.board turn dest.col)) = true
        · simp only [hNoNifu, ↓reduceIte] at hIf1
          by_cases hMov : Spec.isMovableDest turn dest kind = true
          · simp only [hMov, ↓reduceIte] at hIf1
            by_cases hChk : ((!shouldReturnCheck) || Generated.does_drop_check_opponent pos turn dest kind) = true
            · simp only [hChk, ↓reduceIte, List.mem_singleton] at hIf1
              refine ⟨kind, hIf1, hHK, hHH, ?_, hMov, hChk⟩
              rintro ⟨rfl, hColP⟩
              simp [hColP] at hNoNifu
            · simp [hChk] at hIf1
          · simp [hMov] at hIf1
        · simp [hNoNifu] at hIf1
      · rintro ⟨kind, rfl, hHK, hHH, hNoNifu, hMov, hChk⟩
        refine ⟨kind, ⟨hHK, hHH⟩, ?_⟩
        have hNifuB : (!((kind == .pawn) && Spec.colHasPawn pos.spec.board turn dest.col)) = true := by
          cases hk : (kind == .pawn)
          · simp
          · have hkeq : kind = .pawn := eq_of_beq hk
            subst hkeq
            cases hcp : Spec.colHasPawn pos.spec.board turn dest.col
            · rfl
            · exfalso; exact hNoNifu ⟨rfl, hcp⟩
        simp [hNifuB, hMov, hChk]
  -- 2. Sub-phase characterizations for each of the 5 board-move lists
  have hAround : (hm ∈ (((king_power dest &&& pos.color_bb turn).without king_pos).toList).flatMap (fun src =>
      let sk := pos.must_get_kind src
      if !Generated.is_around_dest_handled_by_leap src dest sk turn then
        if (power turn src sk).contains dest && Generated.is_pin_compatible king_pos pinned_bb src dest then
          Generated.emit_move_promotions pos turn src sk dest shouldReturnCheck
        else []
      else [])) ↔
      ∃ src k, pos.spec.board src = .piece turn k ∧ k ≠ .king ∧
        ((king_power dest).contains src = true ∧
         (!Generated.is_around_dest_handled_by_leap src dest k turn) = true ∧
         (power turn src k).contains dest = true) ∧
        Generated.is_pin_compatible king_pos pinned_bb src dest = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src k dest shouldReturnCheck := by
    simp only [List.mem_flatMap, BitBoard.mem_toList, BitBoard.contains_without,
      BitBoard.contains_and, Bool.and_eq_true]
    constructor
    · rintro ⟨src, ⟨⟨hKP, hCol⟩, hNeKp⟩, hIn⟩
      rcases (contains_color_bb_iff_piece pos turn src).mp hCol with ⟨k, hCell⟩
      have hkNeKing : k ≠ .king := by
        intro rfl
        have heq : src = king_pos := (htkUniq src).mp hCell
        subst heq; simp [king_pos] at hNeKp
      have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
      rw [hMust] at hIn
      split at hIn <;> try (simp at hIn; done)
      next hNotLeap =>
      split at hIn <;> try (simp at hIn; done)
      next hPowPin =>
      exact ⟨src, k, hCell, hkNeKing, ⟨hKP, hNotLeap, hPowPin.1⟩, hPowPin.2, hIn⟩
    · rintro ⟨src, k, hCell, hkNeKing, ⟨hKP, hNotLeap, hPow⟩, hPin, hEm⟩
      have hCol : (pos.color_bb turn).contains src = true :=
        (contains_color_bb_iff_piece pos turn src).mpr ⟨k, hCell⟩
      have hNeKp : (!(src == king_pos)) = true := by
        rw [Bool.not_eq_true']
        apply beq_false_of_ne
        intro heq; rw [heq, htkAt] at hCell; cases hCell; exact hkNeKing rfl
      have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
      refine ⟨src, ⟨⟨hKP, hCol⟩, hNeKp⟩, ?_⟩
      rw [hMust]
      simp [hNotLeap, hPow, hPin, hEm]
  have hLance : (hm ∈ if !lance_bb.isEmpty then
      ((lance_reachable pos.occupied_bb turn.opposite dest &&& lance_bb).toList).flatMap (fun src =>
        if Generated.is_pin_compatible king_pos pinned_bb src dest then
          Generated.emit_move_promotions pos turn src .lance dest shouldReturnCheck
        else [])
    else []) ↔
      ∃ src k, pos.spec.board src = .piece turn k ∧ k ≠ .king ∧
        (k = .lance ∧ Spec.attacks pos.spec.board turn .lance src dest = true) ∧
        Generated.is_pin_compatible king_pos pinned_bb src dest = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src k dest shouldReturnCheck := by
    have hSrcLance : ∀ src, (lance_reachable pos.occupied_bb turn.opposite dest &&& lance_bb).contains src = true ↔
        pos.spec.board src = .piece turn .lance ∧ Spec.attacks pos.spec.board turn .lance src dest = true := by
      intro src
      dsimp only [lance_bb, turn_bb]
      rw [BitBoard.contains_and, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true]
      unfold lance_reachable
      rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
          ← attacks_opposite_symm pos.spec.board turn .lance src dest]
      constructor
      · rintro ⟨hAtt, hKind, hCol⟩
        rcases (contains_color_bb_iff_piece pos turn src).mp hCol with ⟨k, hCell⟩
        rw [contains_kind_bb, hCell, Cell.kind?, beq_iff_eq, Option.some.injEq] at hKind
        subst hKind
        exact ⟨hCell, hAtt⟩
      · rintro ⟨hCell, hAtt⟩
        exact ⟨hAtt, by simp [hCell, Cell.kind?],
          (contains_color_bb_iff_piece pos turn src).mpr ⟨.lance, hCell⟩⟩
    cases hEmp : lance_bb.isEmpty
    · simp only [Bool.not_false, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList, hSrcLance]
      constructor
      · rintro ⟨src, ⟨hCell, hAtt⟩, hIn⟩
        split at hIn <;> try (simp at hIn; done)
        next hPin =>
        exact ⟨src, .lance, hCell, by decide, ⟨rfl, hAtt⟩, hPin, hIn⟩
      · rintro ⟨src, _, hCell, _, ⟨rfl, hAtt⟩, hPin, hEm⟩
        exact ⟨src, ⟨hCell, hAtt⟩, by simp [hPin, hEm]⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨src, _, hCell, _, ⟨rfl, _⟩, _, _⟩
      have hIn : lance_bb.contains src = true := by
        dsimp only [lance_bb, turn_bb]
        rw [BitBoard.contains_and, Bool.and_eq_true]
        exact ⟨by simp [hCell, Cell.kind?], (contains_color_bb_iff_piece pos turn src).mpr ⟨.lance, hCell⟩⟩
      rw [(BitBoard.isEmpty_eq_true_iff _).mp hEmp src] at hIn
      contradiction
  have hKnight : (hm ∈ if !knight_bb.isEmpty then
      ((knight_power turn.opposite dest &&& knight_bb).toList).flatMap (fun src =>
        if Generated.is_pin_compatible king_pos pinned_bb src dest then
          Generated.emit_move_promotions pos turn src .knight dest shouldReturnCheck
        else [])
    else []) ↔
      ∃ src k, pos.spec.board src = .piece turn k ∧ k ≠ .king ∧
        (k = .knight ∧ Spec.attacks pos.spec.board turn .knight src dest = true) ∧
        Generated.is_pin_compatible king_pos pinned_bb src dest = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src k dest shouldReturnCheck := by
    have hSrcKnight : ∀ src, (knight_power turn.opposite dest &&& knight_bb).contains src = true ↔
        pos.spec.board src = .piece turn .knight ∧ Spec.attacks pos.spec.board turn .knight src dest = true := by
      intro src
      dsimp only [knight_bb, turn_bb]
      rw [BitBoard.contains_and, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true]
      unfold knight_power
      rw [← power_opposite_symm turn .knight src dest, ← attacks_non_line_eq_power pos.spec.board turn .knight rfl]
      constructor
      · rintro ⟨hAtt, hKind, hCol⟩
        rcases (contains_color_bb_iff_piece pos turn src).mp hCol with ⟨k, hCell⟩
        rw [contains_kind_bb, hCell, Cell.kind?, beq_iff_eq, Option.some.injEq] at hKind
        subst hKind
        exact ⟨hCell, hAtt⟩
      · rintro ⟨hCell, hAtt⟩
        exact ⟨hAtt, by simp [hCell, Cell.kind?],
          (contains_color_bb_iff_piece pos turn src).mpr ⟨.knight, hCell⟩⟩
    cases hEmp : knight_bb.isEmpty
    · simp only [Bool.not_false, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList, hSrcKnight]
      constructor
      · rintro ⟨src, ⟨hCell, hAtt⟩, hIn⟩
        split at hIn <;> try (simp at hIn; done)
        next hPin =>
        exact ⟨src, .knight, hCell, by decide, ⟨rfl, hAtt⟩, hPin, hIn⟩
      · rintro ⟨src, _, hCell, _, ⟨rfl, hAtt⟩, hPin, hEm⟩
        exact ⟨src, ⟨hCell, hAtt⟩, by simp [hPin, hEm]⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨src, _, hCell, _, ⟨rfl, _⟩, _, _⟩
      have hIn : knight_bb.contains src = true := by
        dsimp only [knight_bb, turn_bb]
        rw [BitBoard.contains_and, Bool.and_eq_true]
        exact ⟨by simp [hCell, Cell.kind?], (contains_color_bb_iff_piece pos turn src).mpr ⟨.knight, hCell⟩⟩
      rw [(BitBoard.isEmpty_eq_true_iff _).mp hEmp src] at hIn
      contradiction
  have hBish : (hm ∈ if !bishopish_bb.isEmpty then
      ((bishop_reachable pos.occupied_bb dest &&& bishopish_bb).toList).flatMap (fun src =>
        if Generated.is_pin_compatible king_pos pinned_bb src dest then
          let sk := pos.must_get_kind src
          Generated.emit_move_promotions pos turn src sk dest shouldReturnCheck
        else [])
    else []) ↔
      ∃ src k, pos.spec.board src = .piece turn k ∧ k ≠ .king ∧
        ((k = .bishop ∨ k = .proBishop) ∧ Spec.attacks pos.spec.board turn .bishop src dest = true) ∧
        Generated.is_pin_compatible king_pos pinned_bb src dest = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src k dest shouldReturnCheck := by
    have hSrcBish : ∀ src, (bishop_reachable pos.occupied_bb dest &&& bishopish_bb).contains src = true ↔
        ∃ k, pos.spec.board src = .piece turn k ∧ (k = .bishop ∨ k = .proBishop) ∧
          Spec.attacks pos.spec.board turn .bishop src dest = true := by
      intro src
      dsimp only [bishopish_bb, turn_bb]
      rw [BitBoard.contains_and, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true]
      unfold bishop_reachable
      rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
          ← bishop_attacks_color_indep pos.spec.board turn.opposite,
          ← attacks_opposite_symm pos.spec.board turn .bishop src dest]
      constructor
      · rintro ⟨hAtt, hBi, hCol⟩
        rcases (contains_color_bb_iff_piece pos turn src).mp hCol with ⟨k, hCell⟩
        simp only [PositionAux.bishopish, BitBoard.contains_buildFromPred, hCell, Cell.kind?] at hBi
        have hk : k = .bishop ∨ k = .proBishop := by
          cases k <;> simp [PositionAux.isBishopishKind] at hBi ⊢
        exact ⟨k, hCell, hk, hAtt⟩
      · rintro ⟨k, hCell, rfl | rfl, hAtt⟩
        · exact ⟨hAtt, by simp [PositionAux.bishopish, hCell, Cell.kind?, PositionAux.isBishopishKind],
            (contains_color_bb_iff_piece pos turn src).mpr ⟨.bishop, hCell⟩⟩
        · exact ⟨hAtt, by simp [PositionAux.bishopish, hCell, Cell.kind?, PositionAux.isBishopishKind],
            (contains_color_bb_iff_piece pos turn src).mpr ⟨.proBishop, hCell⟩⟩
    cases hEmp : bishopish_bb.isEmpty
    · simp only [Bool.not_false, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList, hSrcBish]
      constructor
      · rintro ⟨src, ⟨k, hCell, hk, hAtt⟩, hIn⟩
        split at hIn <;> try (simp at hIn; done)
        next hPin =>
        have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
        rw [hMust] at hIn
        have hkNeKing : k ≠ .king := by rcases hk with rfl | rfl <;> decide
        exact ⟨src, k, hCell, hkNeKing, ⟨hk, hAtt⟩, hPin, hIn⟩
      · rintro ⟨src, k, hCell, _, ⟨hk, hAtt⟩, hPin, hEm⟩
        have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
        exact ⟨src, ⟨k, hCell, hk, hAtt⟩, by simp [hPin, hMust, hEm]⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨src, k, hCell, _, ⟨rfl | rfl, _⟩, _, _⟩
      · have hIn : bishopish_bb.contains src = true := by
          dsimp only [bishopish_bb, turn_bb]
          rw [BitBoard.contains_and, Bool.and_eq_true]
          exact ⟨by simp [PositionAux.bishopish, hCell, Cell.kind?, PositionAux.isBishopishKind],
            (contains_color_bb_iff_piece pos turn src).mpr ⟨.bishop, hCell⟩⟩
        rw [(BitBoard.isEmpty_eq_true_iff _).mp hEmp src] at hIn; contradiction
      · have hIn : bishopish_bb.contains src = true := by
          dsimp only [bishopish_bb, turn_bb]
          rw [BitBoard.contains_and, Bool.and_eq_true]
          exact ⟨by simp [PositionAux.bishopish, hCell, Cell.kind?, PositionAux.isBishopishKind],
            (contains_color_bb_iff_piece pos turn src).mpr ⟨.proBishop, hCell⟩⟩
        rw [(BitBoard.isEmpty_eq_true_iff _).mp hEmp src] at hIn; contradiction
  have hRook : (hm ∈ if !rookish_bb.isEmpty then
      ((rook_reachable pos.occupied_bb dest &&& rookish_bb).toList).flatMap (fun src =>
        if Generated.is_pin_compatible king_pos pinned_bb src dest then
          let sk := pos.must_get_kind src
          Generated.emit_move_promotions pos turn src sk dest shouldReturnCheck
        else [])
    else []) ↔
      ∃ src k, pos.spec.board src = .piece turn k ∧ k ≠ .king ∧
        ((k = .rook ∨ k = .proRook) ∧ Spec.attacks pos.spec.board turn .rook src dest = true) ∧
        Generated.is_pin_compatible king_pos pinned_bb src dest = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src k dest shouldReturnCheck := by
    have hSrcRook : ∀ src, (rook_reachable pos.occupied_bb dest &&& rookish_bb).contains src = true ↔
        ∃ k, pos.spec.board src = .piece turn k ∧ (k = .rook ∨ k = .proRook) ∧
          Spec.attacks pos.spec.board turn .rook src dest = true := by
      intro src
      dsimp only [rookish_bb, turn_bb]
      rw [BitBoard.contains_and, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true]
      unfold rook_reachable
      rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
          ← rook_attacks_color_indep pos.spec.board turn.opposite,
          ← attacks_opposite_symm pos.spec.board turn .rook src dest]
      constructor
      · rintro ⟨hAtt, hRi, hCol⟩
        rcases (contains_color_bb_iff_piece pos turn src).mp hCol with ⟨k, hCell⟩
        simp only [PositionAux.rookish, BitBoard.contains_buildFromPred, hCell, Cell.kind?] at hRi
        have hk : k = .rook ∨ k = .proRook := by
          cases k <;> simp [PositionAux.isRookishKind] at hRi ⊢
        exact ⟨k, hCell, hk, hAtt⟩
      · rintro ⟨k, hCell, rfl | rfl, hAtt⟩
        · exact ⟨hAtt, by simp [PositionAux.rookish, hCell, Cell.kind?, PositionAux.isRookishKind],
            (contains_color_bb_iff_piece pos turn src).mpr ⟨.rook, hCell⟩⟩
        · exact ⟨hAtt, by simp [PositionAux.rookish, hCell, Cell.kind?, PositionAux.isRookishKind],
            (contains_color_bb_iff_piece pos turn src).mpr ⟨.proRook, hCell⟩⟩
    cases hEmp : rookish_bb.isEmpty
    · simp only [Bool.not_false, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList, hSrcRook]
      constructor
      · rintro ⟨src, ⟨k, hCell, hk, hAtt⟩, hIn⟩
        split at hIn <;> try (simp at hIn; done)
        next hPin =>
        have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
        rw [hMust] at hIn
        have hkNeKing : k ≠ .king := by rcases hk with rfl | rfl <;> decide
        exact ⟨src, k, hCell, hkNeKing, ⟨hk, hAtt⟩, hPin, hIn⟩
      · rintro ⟨src, k, hCell, _, ⟨hk, hAtt⟩, hPin, hEm⟩
        have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
        exact ⟨src, ⟨k, hCell, hk, hAtt⟩, by simp [hPin, hMust, hEm]⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨src, k, hCell, _, ⟨rfl | rfl, _⟩, _, _⟩
      · have hIn : rookish_bb.contains src = true := by
          dsimp only [rookish_bb, turn_bb]
          rw [BitBoard.contains_and, Bool.and_eq_true]
          exact ⟨by simp [PositionAux.rookish, hCell, Cell.kind?, PositionAux.isRookishKind],
            (contains_color_bb_iff_piece pos turn src).mpr ⟨.rook, hCell⟩⟩
        rw [(BitBoard.isEmpty_eq_true_iff _).mp hEmp src] at hIn; contradiction
      · have hIn : rookish_bb.contains src = true := by
          dsimp only [rookish_bb, turn_bb]
          rw [BitBoard.contains_and, Bool.and_eq_true]
          exact ⟨by simp [PositionAux.rookish, hCell, Cell.kind?, PositionAux.isRookishKind],
            (contains_color_bb_iff_piece pos turn src).mpr ⟨.proRook, hCell⟩⟩
        rw [(BitBoard.isEmpty_eq_true_iff _).mp hEmp src] at hIn; contradiction
  rw [hDrop, hAround, hLance, hKnight, hBish, hRook]
  apply or_congr_right
  constructor
  · intro hAny
    have hUnion : ∃ src k, pos.spec.board src = .piece turn k ∧ k ≠ .king ∧
        Spec.attacks pos.spec.board turn k src dest = true ∧
        Generated.is_pin_compatible king_pos pinned_bb src dest = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src k dest shouldReturnCheck := by
      rcases hAny with ⟨src, k, hCell, hkNe, hC, hPin, hEm⟩ |
                       ⟨src, k, hCell, hkNe, hC, hPin, hEm⟩ |
                       ⟨src, k, hCell, hkNe, hC, hPin, hEm⟩ |
                       ⟨src, k, hCell, hkNe, hC, hPin, hEm⟩ |
                       ⟨src, k, hCell, hkNe, hC, hPin, hEm⟩
      · exact ⟨src, k, hCell, hkNe, (evasion_source_partition pos.spec.board turn src dest k hkNe).1.mp (Or.inl hC), hPin, hEm⟩
      · exact ⟨src, k, hCell, hkNe, (evasion_source_partition pos.spec.board turn src dest k hkNe).1.mp (Or.inr (Or.inl hC)), hPin, hEm⟩
      · exact ⟨src, k, hCell, hkNe, (evasion_source_partition pos.spec.board turn src dest k hkNe).1.mp (Or.inr (Or.inr (Or.inl hC))), hPin, hEm⟩
      · exact ⟨src, k, hCell, hkNe, (evasion_source_partition pos.spec.board turn src dest k hkNe).1.mp (Or.inr (Or.inr (Or.inr (Or.inl hC)))), hPin, hEm⟩
      · exact ⟨src, k, hCell, hkNe, (evasion_source_partition pos.spec.board turn src dest k hkNe).1.mp (Or.inr (Or.inr (Or.inr (Or.inr hC)))), hPin, hEm⟩
    rcases hUnion with ⟨src, k, hCell, hkNe, hAtt, hPin, hEm⟩
    rcases (mem_emit_move_promotions_iff pos turn src k dest shouldReturnCheck hm).mp hEm with
      ⟨promote, fk, rfl, hPromOrUnp, hChk⟩
    exact ⟨src, k, promote, fk, rfl, hCell, hkNe, hAtt, hPin, hPromOrUnp, hChk⟩
  · rintro ⟨src, k, promote, fk, rfl, hCell, hkNe, hAtt, hPin, hPromOrUnp, hChk⟩
    have hEm : HintedMovement.move src k dest promote (pos.get_kind dest) ∈
        Generated.emit_move_promotions pos turn src k dest shouldReturnCheck :=
      (mem_emit_move_promotions_iff pos turn src k dest shouldReturnCheck _).mpr
        ⟨promote, fk, rfl, hPromOrUnp, hChk⟩
    rcases (evasion_source_partition pos.spec.board turn src dest k hkNe).1.mpr hAtt with
      hC | hC | hC | hC | hC
    · exact Or.inl ⟨src, k, hCell, hkNe, hC, hPin, hEm⟩
    · exact Or.inr (Or.inl ⟨src, k, hCell, hkNe, hC, hPin, hEm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨src, k, hCell, hkNe, hC, hPin, hEm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨src, k, hCell, hkNe, hC, hPin, hEm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨src, k, hCell, hkNe, hC, hPin, hEm⟩)))

theorem nodup_gen_evasions_to_core {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    (dest : Square) (includeDrop shouldReturnCheck : Bool) :
    let king_pos := pos.must_turn_king_pos
    let pinned_bb := Generated.compute_pinned_bb pos pos.turn pos.turn
    let turn_bb := pos.color_bb pos.turn
    let lance_bb := pos.kind_bb .lance &&& turn_bb
    let knight_bb := pos.kind_bb .knight &&& turn_bb
    let bishopish_bb := pos.bishopish &&& turn_bb
    let rookish_bb := pos.rookish &&& turn_bb
    ((Generated.gen_evasions_to pos king_pos pinned_bb lance_bb knight_bb
        bishopish_bb rookish_bb dest includeDrop shouldReturnCheck).map HintedMovement.core).Nodup := by
  intro king_pos pinned_bb turn_bb lance_bb knight_bb bishopish_bb rookish_bb
  have ⟨_, htkUniq, _⟩ := must_turn_king_pos_spec hValid
  let turn := pos.turn
  unfold Generated.gen_evasions_to
  dsimp only [toIterList_list, toIterList_bitboard]
  simp only [List.map_append]
  -- Helper for flatMap of `emit_move_promotions` over a `BitBoard.toList`
  have nodupSrcPhase : ∀ (bb : BitBoard) (f : Square → List HintedMovement),
      (∀ s, (f s = [] ∨ ∃ k, f s = Generated.emit_move_promotions pos turn s k dest shouldReturnCheck)) →
      ((bb.toList.flatMap f).map HintedMovement.core).Nodup := by
    intro bb f hf
    rw [List.map_flatMap]
    apply nodup_flatMap_disjoint (BitBoard.nodup_toList bb)
    · intro s _
      rcases hf s with hNil | ⟨k, hEq⟩
      · simp [hNil]
      · rw [hEq]; exact nodup_emit_move_promotions_core pos turn s k dest shouldReturnCheck
    · intro s1 _ s2 _ hsne z hz1 hz2
      rcases hf s1 with h1 | ⟨k1, h1⟩
      · simp [h1] at hz1
      · rcases hf s2 with h2 | ⟨k2, h2⟩
        · simp [h2] at hz2
        · rw [h1] at hz1; rw [h2] at hz2
          rcases core_of_mem_emit_move_promotions hz1 with ⟨p1, rfl⟩
          rcases core_of_mem_emit_move_promotions hz2 with ⟨p2, heq⟩
          cases heq; exact hsne rfl
  -- Extract source conditions for each of the 5 board-move phases
  let cAround := fun (src : Square) (k : Kind) =>
    (king_power dest).contains src = true ∧
    (!Generated.is_around_dest_handled_by_leap src dest k turn) = true ∧
    (power turn src k).contains dest = true
  let cLance := fun (src : Square) (k : Kind) =>
    k = .lance ∧ Spec.attacks pos.spec.board turn .lance src dest = true
  let cKnight := fun (src : Square) (k : Kind) =>
    k = .knight ∧ Spec.attacks pos.spec.board turn .knight src dest = true
  let cBish := fun (src : Square) (k : Kind) =>
    (k = .bishop ∨ k = .proBishop) ∧ Spec.attacks pos.spec.board turn .bishop src dest = true
  let cRook := fun (src : Square) (k : Kind) =>
    (k = .rook ∨ k = .proRook) ∧ Spec.attacks pos.spec.board turn .rook src dest = true
  have memAround : ∀ z, z ∈ ((((king_power dest &&& pos.color_bb turn).without king_pos).toList).flatMap (fun src =>
      let sk := pos.must_get_kind src
      if !Generated.is_around_dest_handled_by_leap src dest sk turn then
        if (power turn src sk).contains dest && Generated.is_pin_compatible king_pos pinned_bb src dest then
          Generated.emit_move_promotions pos turn src sk dest shouldReturnCheck
        else []
      else [])).map HintedMovement.core →
      ∃ src k p, z = .move src dest p ∧ pos.spec.board src = .piece turn k ∧ k ≠ .king ∧ cAround src k := by
    intro z hz
    simp only [List.mem_map, List.mem_flatMap] at hz
    rcases hz with ⟨hm, ⟨src, hSrcIn, hIn⟩, rfl⟩
    rw [BitBoard.mem_toList, BitBoard.contains_without, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true] at hSrcIn
    rcases hSrcIn with ⟨⟨hKP, hCol⟩, hNeKp⟩
    rcases (contains_color_bb_iff_piece pos turn src).mp hCol with ⟨k, hCell⟩
    have hkNe : k ≠ .king := by
      intro rfl; have heq := (htkUniq src).mp hCell; subst heq; simp [king_pos] at hNeKp
    have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
    rw [hMust] at hIn
    split at hIn <;> try (simp at hIn; done)
    next hNotLeap =>
    split at hIn <;> try (simp at hIn; done)
    next hPowPin =>
    rw [Bool.and_eq_true] at hPowPin
    rcases core_of_mem_emit_move_promotions (List.mem_map_of_mem (f := HintedMovement.core) hIn) with ⟨p, hCore⟩
    exact ⟨src, k, p, hCore, hCell, hkNe, hKP, hNotLeap, hPowPin.1⟩
  have memLance : ∀ z, z ∈ (if !lance_bb.isEmpty then
      ((lance_reachable pos.occupied_bb turn.opposite dest &&& lance_bb).toList).flatMap (fun src =>
        if Generated.is_pin_compatible king_pos pinned_bb src dest then
          Generated.emit_move_promotions pos turn src .lance dest shouldReturnCheck
        else [])
    else []).map HintedMovement.core →
      ∃ src k p, z = .move src dest p ∧ pos.spec.board src = .piece turn k ∧ k ≠ .king ∧ cLance src k := by
    intro z hz
    split at hz <;> try (simp at hz; done)
    simp only [List.mem_map, List.mem_flatMap] at hz
    rcases hz with ⟨hm, ⟨src, hSrcIn, hIn⟩, rfl⟩
    dsimp only [lance_bb, turn_bb] at hSrcIn
    rw [BitBoard.mem_toList, BitBoard.contains_and, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true] at hSrcIn
    rcases hSrcIn with ⟨hReach, hKind, hCol⟩
    rcases (contains_color_bb_iff_piece pos turn src).mp hCol with ⟨k, hCell⟩
    rw [contains_kind_bb, hCell, Cell.kind?, beq_iff_eq, Option.some.injEq] at hKind
    subst hKind
    unfold lance_reachable at hReach
    rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
        ← attacks_opposite_symm pos.spec.board turn .lance src dest] at hReach
    split at hIn <;> try (simp at hIn; done)
    rcases core_of_mem_emit_move_promotions (List.mem_map_of_mem (f := HintedMovement.core) hIn) with ⟨p, hCore⟩
    exact ⟨src, .lance, p, hCore, hCell, by decide, rfl, hReach⟩
  have memKnight : ∀ z, z ∈ (if !knight_bb.isEmpty then
      ((knight_power turn.opposite dest &&& knight_bb).toList).flatMap (fun src =>
        if Generated.is_pin_compatible king_pos pinned_bb src dest then
          Generated.emit_move_promotions pos turn src .knight dest shouldReturnCheck
        else [])
    else []).map HintedMovement.core →
      ∃ src k p, z = .move src dest p ∧ pos.spec.board src = .piece turn k ∧ k ≠ .king ∧ cKnight src k := by
    intro z hz
    split at hz <;> try (simp at hz; done)
    simp only [List.mem_map, List.mem_flatMap] at hz
    rcases hz with ⟨hm, ⟨src, hSrcIn, hIn⟩, rfl⟩
    dsimp only [knight_bb, turn_bb] at hSrcIn
    rw [BitBoard.mem_toList, BitBoard.contains_and, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true] at hSrcIn
    rcases hSrcIn with ⟨hPow, hKind, hCol⟩
    rcases (contains_color_bb_iff_piece pos turn src).mp hCol with ⟨k, hCell⟩
    rw [contains_kind_bb, hCell, Cell.kind?, beq_iff_eq, Option.some.injEq] at hKind
    subst hKind
    unfold knight_power at hPow
    rw [← power_opposite_symm turn .knight src dest,
        ← attacks_non_line_eq_power pos.spec.board turn .knight rfl] at hPow
    split at hIn <;> try (simp at hIn; done)
    rcases core_of_mem_emit_move_promotions (List.mem_map_of_mem (f := HintedMovement.core) hIn) with ⟨p, hCore⟩
    exact ⟨src, .knight, p, hCore, hCell, by decide, rfl, hPow⟩
  have memBish : ∀ z, z ∈ (if !bishopish_bb.isEmpty then
      ((bishop_reachable pos.occupied_bb dest &&& bishopish_bb).toList).flatMap (fun src =>
        if Generated.is_pin_compatible king_pos pinned_bb src dest then
          let sk := pos.must_get_kind src
          Generated.emit_move_promotions pos turn src sk dest shouldReturnCheck
        else [])
    else []).map HintedMovement.core →
      ∃ src k p, z = .move src dest p ∧ pos.spec.board src = .piece turn k ∧ k ≠ .king ∧ cBish src k := by
    intro z hz
    split at hz <;> try (simp at hz; done)
    simp only [List.mem_map, List.mem_flatMap] at hz
    rcases hz with ⟨hm, ⟨src, hSrcIn, hIn⟩, rfl⟩
    dsimp only [bishopish_bb, turn_bb] at hSrcIn
    rw [BitBoard.mem_toList, BitBoard.contains_and, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true] at hSrcIn
    rcases hSrcIn with ⟨hReach, hBi, hCol⟩
    rcases (contains_color_bb_iff_piece pos turn src).mp hCol with ⟨k, hCell⟩
    simp only [PositionAux.bishopish, BitBoard.contains_buildFromPred, hCell, Cell.kind?] at hBi
    have hk : k = .bishop ∨ k = .proBishop := by cases k <;> simp [PositionAux.isBishopishKind] at hBi ⊢
    have hkNe : k ≠ .king := by rcases hk with rfl | rfl <;> decide
    unfold bishop_reachable at hReach
    rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
        ← bishop_attacks_color_indep pos.spec.board turn.opposite,
        ← attacks_opposite_symm pos.spec.board turn .bishop src dest] at hReach
    split at hIn <;> try (simp at hIn; done)
    rcases core_of_mem_emit_move_promotions (List.mem_map_of_mem (f := HintedMovement.core) hIn) with ⟨p, hCore⟩
    exact ⟨src, k, p, hCore, hCell, hkNe, hk, hReach⟩
  have memRook : ∀ z, z ∈ (if !rookish_bb.isEmpty then
      ((rook_reachable pos.occupied_bb dest &&& rookish_bb).toList).flatMap (fun src =>
        if Generated.is_pin_compatible king_pos pinned_bb src dest then
          let sk := pos.must_get_kind src
          Generated.emit_move_promotions pos turn src sk dest shouldReturnCheck
        else [])
    else []).map HintedMovement.core →
      ∃ src k p, z = .move src dest p ∧ pos.spec.board src = .piece turn k ∧ k ≠ .king ∧ cRook src k := by
    intro z hz
    split at hz <;> try (simp at hz; done)
    simp only [List.mem_map, List.mem_flatMap] at hz
    rcases hz with ⟨hm, ⟨src, hSrcIn, hIn⟩, rfl⟩
    dsimp only [rookish_bb, turn_bb] at hSrcIn
    rw [BitBoard.mem_toList, BitBoard.contains_and, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true] at hSrcIn
    rcases hSrcIn with ⟨hReach, hRi, hCol⟩
    rcases (contains_color_bb_iff_piece pos turn src).mp hCol with ⟨k, hCell⟩
    simp only [PositionAux.rookish, BitBoard.contains_buildFromPred, hCell, Cell.kind?] at hRi
    have hk : k = .rook ∨ k = .proRook := by cases k <;> simp [PositionAux.isRookishKind] at hRi ⊢
    have hkNe : k ≠ .king := by rcases hk with rfl | rfl <;> decide
    unfold rook_reachable at hReach
    rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
        ← rook_attacks_color_indep pos.spec.board turn.opposite,
        ← attacks_opposite_symm pos.spec.board turn .rook src dest] at hReach
    split at hIn <;> try (simp at hIn; done)
    rcases core_of_mem_emit_move_promotions (List.mem_map_of_mem (f := HintedMovement.core) hIn) with ⟨p, hCore⟩
    exact ⟨src, k, p, hCore, hCell, hkNe, hk, hReach⟩
  -- Assemble `Nodup` across `drop ++ (around ++ (lance ++ (knight ++ (bish ++ rook))))`
  apply nodup_append_disjoint
  · -- Drop phase Nodup
    cases includeDrop
    · simp
    · simp only [↓reduceIte, PositionAux.hand_kinds, emit_drop, List.map_flatMap]
      apply nodup_flatMap_disjoint (List.Pairwise.filter _ Kind.nodup_handKinds)
      · intro kind _
        split
        · split
          · split <;> simp [HintedMovement.core]
          · simp
        · simp
      · intro k1 _ k2 _ hkne z hz1 hz2
        split at hz1 <;> try (simp at hz1; done)
        split at hz1 <;> try (simp at hz1; done)
        split at hz1 <;> try (simp at hz1; done)
        split at hz2 <;> try (simp at hz2; done)
        split at hz2 <;> try (simp at hz2; done)
        split at hz2 <;> try (simp at hz2; done)
        simp [HintedMovement.core] at hz1 hz2
        subst hz1; cases hz2; exact hkne rfl
  · -- Board phases Nodup: around ++ (lance ++ (knight ++ (bish ++ rook)))
    apply nodup_append_disjoint
    · apply nodupSrcPhase
      intro s
      split
      · split
        · right; exact ⟨pos.must_get_kind s, rfl⟩
        · left; rfl
      · left; rfl
    · apply nodup_append_disjoint
      · split
        · apply nodupSrcPhase; intro s; split
          · right; exact ⟨.lance, rfl⟩
          · left; rfl
        · simp
      · apply nodup_append_disjoint
        · split
          · apply nodupSrcPhase; intro s; split
            · right; exact ⟨.knight, rfl⟩
            · left; rfl
          · simp
        · apply nodup_append_disjoint
          · split
            · apply nodupSrcPhase; intro s; split
              · right; exact ⟨pos.must_get_kind s, rfl⟩
              · left; rfl
            · simp
          · split
            · apply nodupSrcPhase; intro s; split
              · right; exact ⟨pos.must_get_kind s, rfl⟩
              · left; rfl
            · simp
          · -- Bish vs Rook
            intro z hzB hzR
            rcases memBish z hzB with ⟨s1, k1, p1, rfl, hc1, hne1, hCB⟩
            rcases memRook _ hzR with ⟨s2, k2, p2, heq, hc2, _, hCR⟩
            cases heq
            have hkEq : k1 = k2 := by rw [hc1] at hc2; cases hc2; rfl
            subst hkEq
            exact (evasion_source_partition pos.spec.board turn s1 dest k1 hne1).2.2.2.2.2.2.2.2.2.2 ⟨hCB, hCR⟩
        · -- Knight vs (Bish ++ Rook)
          intro z hzKn hzBR
          rcases memKnight z hzKn with ⟨s1, k1, p1, rfl, hc1, hne1, hCKn⟩
          rw [List.mem_append] at hzBR
          rcases hzBR with hzB | hzR
          · rcases memBish _ hzB with ⟨s2, k2, p2, heq, hc2, _, hCB⟩
            cases heq; have hkEq : k1 = k2 := by rw [hc1] at hc2; cases hc2; rfl
            subst hkEq
            exact (evasion_source_partition pos.spec.board turn s1 dest k1 hne1).2.2.2.2.2.2.2.2.1 ⟨hCKn, hCB⟩
          · rcases memRook _ hzR with ⟨s2, k2, p2, heq, hc2, _, hCR⟩
            cases heq; have hkEq : k1 = k2 := by rw [hc1] at hc2; cases hc2; rfl
            subst hkEq
            exact (evasion_source_partition pos.spec.board turn s1 dest k1 hne1).2.2.2.2.2.2.2.2.2.1 ⟨hCKn, hCR⟩
      · -- Lance vs (Knight ++ (Bish ++ Rook))
        intro z hzL hzRest
        rcases memLance z hzL with ⟨s1, k1, p1, rfl, hc1, hne1, hCL⟩
        simp only [List.mem_append] at hzRest
        rcases hzRest with hzKn | hzB | hzR
        · rcases memKnight _ hzKn with ⟨s2, k2, p2, heq, hc2, _, hCKn⟩
          cases heq; have hkEq : k1 = k2 := by rw [hc1] at hc2; cases hc2; rfl
          subst hkEq
          exact (evasion_source_partition pos.spec.board turn s1 dest k1 hne1).2.2.2.2.2.1 ⟨hCL, hCKn⟩
        · rcases memBish _ hzB with ⟨s2, k2, p2, heq, hc2, _, hCB⟩
          cases heq; have hkEq : k1 = k2 := by rw [hc1] at hc2; cases hc2; rfl
          subst hkEq
          exact (evasion_source_partition pos.spec.board turn s1 dest k1 hne1).2.2.2.2.2.2.1 ⟨hCL, hCB⟩
        · rcases memRook _ hzR with ⟨s2, k2, p2, heq, hc2, _, hCR⟩
          cases heq; have hkEq : k1 = k2 := by rw [hc1] at hc2; cases hc2; rfl
          subst hkEq
          exact (evasion_source_partition pos.spec.board turn s1 dest k1 hne1).2.2.2.2.2.2.2.1 ⟨hCL, hCR⟩
    · -- Around vs (Lance ++ (Knight ++ (Bish ++ Rook)))
      intro z hzA hzRest
      rcases memAround z hzA with ⟨s1, k1, p1, rfl, hc1, hne1, hCA⟩
      simp only [List.mem_append] at hzRest
      rcases hzRest with hzL | hzKn | hzB | hzR
      · rcases memLance _ hzL with ⟨s2, k2, p2, heq, hc2, _, hCL⟩
        cases heq; have hkEq : k1 = k2 := by rw [hc1] at hc2; cases hc2; rfl
        subst hkEq
        exact (evasion_source_partition pos.spec.board turn s1 dest k1 hne1).2.1 ⟨hCA, hCL⟩
      · rcases memKnight _ hzKn with ⟨s2, k2, p2, heq, hc2, _, hCKn⟩
        cases heq; have hkEq : k1 = k2 := by rw [hc1] at hc2; cases hc2; rfl
        subst hkEq
        exact (evasion_source_partition pos.spec.board turn s1 dest k1 hne1).2.2.1 ⟨hCA, hCKn⟩
      · rcases memBish _ hzB with ⟨s2, k2, p2, heq, hc2, _, hCB⟩
        cases heq; have hkEq : k1 = k2 := by rw [hc1] at hc2; cases hc2; rfl
        subst hkEq
        exact (evasion_source_partition pos.spec.board turn s1 dest k1 hne1).2.2.2.1 ⟨hCA, hCB⟩
      · rcases memRook _ hzR with ⟨s2, k2, p2, heq, hc2, _, hCR⟩
        cases heq; have hkEq : k1 = k2 := by rw [hc1] at hc2; cases hc2; rfl
        subst hkEq
        exact (evasion_source_partition pos.spec.board turn s1 dest k1 hne1).2.2.2.2.1 ⟨hCA, hCR⟩
  · -- Drop vs Board phases
    intro z hzDrop hzBoard
    have hIsDrop : ∃ kind, z = .drop dest kind := by
      cases includeDrop
      · simp at hzDrop
      · simp only [↓reduceIte, List.mem_map, List.mem_flatMap, emit_drop] at hzDrop
        rcases hzDrop with ⟨hm, ⟨kind, _, hIn⟩, rfl⟩
        split at hIn <;> try (simp at hIn; done)
        split at hIn <;> try (simp at hIn; done)
        split at hIn <;> try (simp at hIn; done)
        simp at hIn; subst hIn; exact ⟨kind, rfl⟩
    rcases hIsDrop with ⟨kind, rfl⟩
    simp only [List.mem_append] at hzBoard
    rcases hzBoard with hzA | hzL | hzKn | hzB | hzR
    · rcases memAround _ hzA with ⟨_, _, _, heq, _⟩; cases heq
    · rcases memLance _ hzL with ⟨_, _, _, heq, _⟩; cases heq
    · rcases memKnight _ hzKn with ⟨_, _, _, heq, _⟩; cases heq
    · rcases memBish _ hzB with ⟨_, _, _, heq, _⟩; cases heq
    · rcases memRook _ hzR with ⟨_, _, _, heq, _⟩; cases heq

-- ============================================================================
-- 4. `gen_evasions` Top-Level `Nodup`
-- ============================================================================

private theorem core_of_mem_gen_evasions_to {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    {dest : Square} {includeDrop shouldReturnCheck : Bool} {z : Movement}
    (hz : z ∈ (Generated.gen_evasions_to pos pos.must_turn_king_pos
        (Generated.compute_pinned_bb pos pos.turn pos.turn)
        (pos.kind_bb .lance &&& pos.color_bb pos.turn)
        (pos.kind_bb .knight &&& pos.color_bb pos.turn)
        (pos.bishopish &&& pos.color_bb pos.turn)
        (pos.rookish &&& pos.color_bb pos.turn)
        dest includeDrop shouldReturnCheck).map HintedMovement.core) :
    (∃ kind, z = .drop dest kind) ∨
    (∃ src p, z = .move src dest p ∧ src ≠ pos.must_turn_king_pos) := by
  have ⟨htkAt, _, _⟩ := must_turn_king_pos_spec hValid
  rw [List.mem_map] at hz
  rcases hz with ⟨hm, hMem, rfl⟩
  rcases (mem_gen_evasions_to_iff hValid dest includeDrop shouldReturnCheck hm).mp hMem with
    ⟨_, kind, rfl, _⟩ | ⟨src, k, promote, _, rfl, hCell, hkNeKing, _⟩
  · exact Or.inl ⟨kind, rfl⟩
  · refine Or.inr ⟨src, promote, rfl, ?_⟩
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
  unfold Generated.gen_evasions
  dsimp only [toIterList_list]
  rw [List.map_append]
  apply nodup_append_disjoint (nodup_gen_king_evasions_core pos shouldReturnCheck)
  · split
    · rw [List.map_append]
      apply nodup_append_disjoint
        (nodup_gen_evasions_to_core hValid att.first_pos false shouldReturnCheck)
      · split
        · rw [List.map_flatMap]
          apply nodup_flatMap_disjoint (nodup_ordered_between pos.must_turn_king_pos att.first_pos)
          · intro bsq _
            exact nodup_gen_evasions_to_core hValid bsq true shouldReturnCheck
          · intro b1 _ b2 _ hbne z hz1 hz2
            rcases core_of_mem_gen_evasions_to hValid hz1 with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩
            · rcases core_of_mem_gen_evasions_to hValid hz2 with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ <;>
                (cases heq; try exact hbne rfl)
            · rcases core_of_mem_gen_evasions_to hValid hz2 with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ <;>
                (cases heq; try exact hbne rfl)
        · simp
      · intro z hzCap hzBlk
        split at hzBlk <;> try (simp at hzBlk; done)
        rw [List.map_flatMap, List.mem_flatMap] at hzBlk
        rcases hzBlk with ⟨bsq, hMemBet, hzBsq⟩
        have hBet := (mem_ordered_between_iff pos.must_turn_king_pos att.first_pos bsq).mp hMemBet
        have hBsqNeAtt : bsq ≠ att.first_pos := (ne_endpoints_of_betweenPred hBet).2
        rcases core_of_mem_gen_evasions_to hValid hzCap with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩
        · rcases core_of_mem_gen_evasions_to hValid hzBsq with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ <;>
            (cases heq; try exact hBsqNeAtt rfl)
        · rcases core_of_mem_gen_evasions_to hValid hzBsq with ⟨_, heq⟩ | ⟨_, _, heq, _⟩ <;>
            (cases heq; try exact hBsqNeAtt rfl)
    · simp
  · intro z hzKing hzNonKing
    rcases core_of_mem_gen_king_evasions hzKing with ⟨dst, rfl⟩
    split at hzNonKing <;> try (simp at hzNonKing; done)
    rw [List.map_append, List.mem_append] at hzNonKing
    rcases hzNonKing with hzCap | hzBlk
    · rcases core_of_mem_gen_evasions_to hValid hzCap with ⟨_, heq⟩ | ⟨_, _, heq, hne⟩
      · cases heq
      · cases heq; exact hne rfl
    · split at hzBlk <;> try (simp at hzBlk; done)
      rw [List.map_flatMap, List.mem_flatMap] at hzBlk
      rcases hzBlk with ⟨bsq, _, hzBsq⟩
      rcases core_of_mem_gen_evasions_to hValid hzBsq with ⟨_, heq⟩ | ⟨_, _, heq, hne⟩
      · cases heq
      · cases heq; exact hne rfl

end Fmrs.Proofs
