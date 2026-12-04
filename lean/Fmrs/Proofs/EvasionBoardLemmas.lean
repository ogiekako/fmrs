import Fmrs.Proofs.EvasionDefs

namespace Fmrs.Proofs

/-!
# Attacker Search, Check-Return Queries, and Check Evasion Characterization (`EvasionBoardLemmas.lean`)

Proves exact correspondence between `Generated.find_attacker`, `Generated.does_drop_check_opponent`,
`Generated.does_move_check_opponent`, ray-intercept disjointness, and `Spec.IsLegalEvasion`.
-/

-- ============================================================================
-- 0. Foundational Color, Kind, and Reachable Helpers
-- ============================================================================

private theorem color_ne_opposite (c : Color) : c ≠ c.opposite := by
  cases c <;> decide

private theorem king_power_eq_power (c : Color) (sq : Square) :
    power c sq .king = king_power sq := by
  ext dst
  unfold king_power power
  simp only [BitBoard.contains_buildFromPred]
  cases c <;> rfl

private theorem promote_ne_king {k fk : Kind} (h : k.promote = some fk) : fk ≠ .king := by
  cases k <;> simp [Kind.promote] at h <;> subst h <;> decide

private theorem double_check_eq_none_of_has_double_check_false {a : Attacker}
    (h : a.has_double_check = false) : a.double_check = none := by
  unfold Attacker.has_double_check at h
  cases hd : a.double_check with
  | none => rfl
  | some _ => rw [hd] at h; contradiction

theorem contains_reachable_core (occ : BitBoard) (c : Color) (sq : Square)
    (k : Kind) (dst : Square) :
    (reachable_core occ c sq k).contains dst = Spec.attacks (occBoard occ) c k sq dst := by
  unfold reachable_core
  cases k with
  | lance =>
      unfold lance_reachable
      rw [BitBoard.contains_buildFromPred]
  | bishop =>
      unfold bishop_reachable
      rw [BitBoard.contains_buildFromPred]
      exact (bishop_attacks_color_indep (occBoard occ) c sq dst).symm
  | rook =>
      unfold rook_reachable
      rw [BitBoard.contains_buildFromPred]
      exact (rook_attacks_color_indep (occBoard occ) c sq dst).symm
  | proBishop =>
      unfold pro_bishop_reachable
      rw [BitBoard.contains_buildFromPred]
      cases c <;> rfl
  | proRook =>
      unfold pro_rook_reachable
      rw [BitBoard.contains_buildFromPred]
      cases c <;> rfl
  | pawn | knight | silver | gold | king | proPawn | proLance | proKnight | proSilver =>
      exact (attacks_non_line_eq_power (occBoard occ) c _ rfl sq dst).symm

private theorem step_only_in_king_or_knight_power (c : Color) (k : Kind) (kingSq sq : Square)
    (hNonLine : k.isLinePiece = false)
    (hPow : (power c kingSq k).contains sq = true) :
    ((king_power kingSq ||| knight_power c kingSq)).contains sq = true := by
  have hSlide : Spec.slideDirs c k = [] := by
    cases k <;> simp [Kind.isLinePiece, Spec.slideDirs] at hNonLine ⊢
  rw [BitBoard.contains_or, Bool.or_eq_true]
  cases k with
  | knight =>
      right
      exact hPow
  | king =>
      left
      rwa [← king_power_eq_power c kingSq]
  | lance | bishop | rook | proBishop | proRook =>
      simp [Kind.isLinePiece] at hNonLine
  | pawn | silver | gold | proPawn | proLance | proKnight | proSilver =>
      left
      rw [king_power_contains_iff]
      unfold power at hPow
      rw [BitBoard.contains_buildFromPred] at hPow
      unfold Spec.attacks at hPow
      simp only [hSlide, List.any_nil, Bool.or_false, List.any_eq_true, Bool.and_eq_true,
        beq_iff_eq] at hPow
      rcases hPow with ⟨d, hd, hc, hr⟩
      have hb : ¬(d.1 = 0 ∧ d.2 = 0) ∧ d.1.natAbs ≤ 1 ∧ d.2.natAbs ≤ 1 := by
        cases c <;> simp [Spec.stepDirs, Color.isBlack] at hd <;>
          (try rcases hd with rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
      rw [← hc, ← hr] at hb
      refine ⟨?_, hb.2.1, hb.2.2⟩
      intro heq; subst heq; simp at hb

private theorem king_or_knight_power_no_between (c : Color) (kingSq sq mid : Square)
    (h : ((king_power kingSq ||| knight_power c kingSq)).contains sq = true) :
    betweenPred kingSq sq mid = false := by
  rw [BitBoard.contains_or, Bool.or_eq_true] at h
  rcases h with hk | hn
  · unfold king_power power at hk
    rw [BitBoard.contains_buildFromPred] at hk
    unfold Spec.attacks at hk
    have hSlide : Spec.slideDirs .black .king = [] := rfl
    simp only [hSlide, List.any_nil, Bool.or_false] at hk
    exact stepDirs_no_between .black .king kingSq sq mid hk
  · unfold knight_power power at hn
    rw [BitBoard.contains_buildFromPred] at hn
    unfold Spec.attacks at hn
    have hSlide : Spec.slideDirs c .knight = [] := rfl
    simp only [hSlide, List.any_nil, Bool.or_false] at hn
    exact stepDirs_no_between c .knight kingSq sq mid hn

private theorem attacks_eq_power_of_king_or_knight_area (board : Square → Cell)
    (kingColor : Color) (k : Kind) (kingSq sq : Square)
    (hArea : ((king_power kingSq ||| knight_power kingColor kingSq)).contains sq = true) :
    Spec.attacks board kingColor.opposite k sq kingSq =
      (power kingColor kingSq k).contains sq := by
  rw [attacks_opposite_symm, Color.opposite_opposite, attacks_eq_power_and_clear]
  have hClear : Square.allSquares.all
      (fun m => !betweenPred kingSq sq m || (board m == .empty)) = true := by
    rw [List.all_eq_true]
    intro m _
    rw [king_or_knight_power_no_between kingColor kingSq sq m hArea]
    rfl
  rw [hClear, Bool.and_true]

-- ============================================================================
-- 1. `find_attacker` Characterization
-- ============================================================================

private theorem record_attacker_isSome (acc : Option Attacker) (sq : Square) (k : Kind) :
    (Generated.record_attacker acc sq k).isSome = true := by
  unfold Generated.record_attacker
  cases acc with
  | none => rfl
  | some _ => dsimp only; split <;> rfl

private theorem is_double_check_opt_imp_isSome {acc : Option Attacker}
    (h : Generated.is_double_check_opt acc = true) : acc.isSome = true := by
  cases acc with
  | none => simp [Generated.is_double_check_opt] at h
  | some _ => rfl

private theorem foldl_isSome_or (l : List Square) (init : Option Attacker)
    (step : Option Attacker → Square → Option Attacker) (P : Square → Bool)
    (hMono : ∀ acc sq, acc.isSome = true → (step acc sq).isSome = true)
    (hNone : ∀ sq ∈ l, (step none sq).isSome = P sq) :
    (l.foldl step init).isSome = (init.isSome || l.any P) := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.any_cons]
      have hhd : (step none hd).isSome = P hd := hNone hd List.mem_cons_self
      have htl : ∀ sq ∈ tl, (step none sq).isSome = P sq :=
        fun sq h => hNone sq (List.mem_cons_of_mem hd h)
      cases init with
      | some a =>
          have hs : (step (some a) hd).isSome = true := hMono (some a) hd rfl
          rw [ih (step (some a) hd) htl, hs]
          simp
      | none =>
          rw [ih (step none hd) htl, hhd]
          simp

private theorem foldSquares_isSome_or (bb : BitBoard) (init : Option Attacker)
    (step : Option Attacker → Square → Option Attacker) (P : Square → Bool)
    (hMono : ∀ acc sq, acc.isSome = true → (step acc sq).isSome = true)
    (hNone : ∀ sq, bb.contains sq = true → (step none sq).isSome = P sq) :
    (bb.foldSquares init step).isSome = (init.isSome || bb.toList.any P) := by
  unfold BitBoard.foldSquares
  exact foldl_isSome_or bb.toList init step P hMono
    (fun sq hm => hNone sq ((BitBoard.mem_toList bb sq).mp hm))

private def isEnemyAttackerB (board : Square → Cell) (kingColor : Color) (kingSq sq : Square) : Bool :=
  match board sq with
  | .piece c k => (c == kingColor.opposite) && Spec.attacks board c k sq kingSq
  | _ => false

private theorem isSquareAttackedBy_eq_any_enemy (board : Square → Cell) (kingColor : Color) (kingSq : Square) :
    Spec.isSquareAttackedBy board kingColor.opposite kingSq =
      Square.allSquares.any (isEnemyAttackerB board kingColor kingSq) := rfl

private def faKingPowerArea (pos : PositionAux) (kingColor : Color) (kingSq : Square) : BitBoard :=
  (king_power kingSq ||| knight_power kingColor kingSq) &&& pos.capturable_by kingColor

private def faRemOpp (pos : PositionAux) (kingColor : Color) (kingSq : Square) : BitBoard :=
  (pos.capturable_by kingColor).andNot (faKingPowerArea pos kingColor kingSq)

private def faLanceCands (pos : PositionAux) (kingColor : Color) (kingSq : Square) : BitBoard :=
  (pos.kind_bb .lance &&& faRemOpp pos kingColor kingSq) &&& lance_power kingColor kingSq

private def faAttackingLances (pos : PositionAux) (kingColor : Color) (kingSq : Square) : BitBoard :=
  lance_reachable pos.occupied_bb kingColor kingSq &&& faLanceCands pos kingColor kingSq

private def faRookCands (pos : PositionAux) (kingColor : Color) (kingSq : Square) : BitBoard :=
  (pos.rookish &&& faRemOpp pos kingColor kingSq) &&& rook_power kingSq

private def faAttackingRooks (pos : PositionAux) (kingColor : Color) (kingSq : Square) : BitBoard :=
  faRookCands pos kingColor kingSq &&& rook_reachable pos.occupied_bb kingSq

private def faBishopCands (pos : PositionAux) (kingColor : Color) (kingSq : Square) : BitBoard :=
  (pos.bishopish &&& faRemOpp pos kingColor kingSq) &&& bishop_power kingSq

private def faAttackingBishops (pos : PositionAux) (kingColor : Color) (kingSq : Square) : BitBoard :=
  faBishopCands pos kingColor kingSq &&& bishop_reachable pos.occupied_bb kingSq

private theorem enemy_attacker_iff_phases (pos : PositionAux) (kingColor : Color) (kingSq sq : Square) :
    isEnemyAttackerB pos.spec.board kingColor kingSq sq = true ↔
      (((faKingPowerArea pos kingColor kingSq).contains sq = true ∧
          (power kingColor kingSq (pos.must_get_kind sq)).contains sq = true) ∨
       (faAttackingLances pos kingColor kingSq).contains sq = true ∨
       (faAttackingRooks pos kingColor kingSq).contains sq = true ∨
       (faAttackingBishops pos kingColor kingSq).contains sq = true) := by
  have hOppIff : ∀ s, (pos.capturable_by kingColor).contains s = true ↔
      ∃ k, pos.spec.board s = .piece kingColor.opposite k := by
    intro s
    rw [contains_capturable_by, contains_color_bb_iff_piece]
  constructor
  · intro hAtt
    unfold isEnemyAttackerB at hAtt
    cases hCell : pos.spec.board sq with
    | empty => simp [hCell] at hAtt
    | stone => simp [hCell] at hAtt
    | piece c k =>
        rw [hCell] at hAtt
        simp only [Bool.and_eq_true, beq_iff_eq] at hAtt
        rcases hAtt with ⟨rfl, hAttSq⟩
        have hOppSq : (pos.capturable_by kingColor).contains sq = true := (hOppIff sq).mpr ⟨k, hCell⟩
        have hMustK : pos.must_get_kind sq = k := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
        by_cases hArea : ((king_power kingSq ||| knight_power kingColor kingSq)).contains sq = true
        · left
          have hInKpa : (faKingPowerArea pos kingColor kingSq).contains sq = true := by
            unfold faKingPowerArea
            rw [BitBoard.contains_and, Bool.and_eq_true]
            exact ⟨hArea, hOppSq⟩
          rw [hMustK, ← attacks_eq_power_of_king_or_knight_area pos.spec.board kingColor k kingSq sq hArea]
          exact ⟨hInKpa, hAttSq⟩
        · right
          have hAreaF : ((king_power kingSq ||| knight_power kingColor kingSq)).contains sq = false :=
            Bool.eq_false_iff.mpr hArea
          have hNotKingPow : (king_power kingSq).contains sq = false := by
            cases hk : (king_power kingSq).contains sq
            · rfl
            · rw [BitBoard.contains_or, hk, Bool.true_or] at hAreaF; contradiction
          have hRemSq : (faRemOpp pos kingColor kingSq).contains sq = true := by
            unfold faRemOpp faKingPowerArea
            simp [hOppSq, hAreaF]
          have hRevAtt : Spec.attacks pos.spec.board kingColor k kingSq sq = true := by
            rwa [attacks_opposite_symm, Color.opposite_opposite] at hAttSq
          have hPowSq : (power kingColor kingSq k).contains sq = true := by
            rw [attacks_eq_power_and_clear, Bool.and_eq_true] at hRevAtt
            exact hRevAtt.1
          by_cases hLine : k.isLinePiece = true
          · cases k with
            | lance =>
                left
                have hLR : (lance_reachable pos.occupied_bb kingColor kingSq).contains sq = true := by
                  unfold lance_reachable
                  rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)]
                  exact hRevAtt
                unfold faAttackingLances faLanceCands
                simp [hLR, hCell, Cell.kind?, hRemSq, lance_power, hPowSq]
            | rook =>
                right; left
                have hRR : (rook_reachable pos.occupied_bb kingSq).contains sq = true := by
                  unfold rook_reachable
                  rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)]
                  rwa [← rook_attacks_color_indep pos.spec.board kingColor]
                have hRP : (rook_power kingSq).contains sq = true := by
                  unfold rook_power power
                  unfold power at hPowSq
                  rw [BitBoard.contains_buildFromPred] at hPowSq ⊢
                  rwa [← rook_attacks_color_indep _ kingColor]
                unfold faAttackingRooks faRookCands
                simp [PositionAux.rookish, hCell, Cell.kind?, PositionAux.isRookishKind, hRemSq, hRP, hRR]
            | proRook =>
                right; left
                rw [proRook_attacks_eq, hNotKingPow, Bool.or_false] at hRevAtt
                have hRR : (rook_reachable pos.occupied_bb kingSq).contains sq = true := by
                  unfold rook_reachable
                  rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)]
                  rwa [← rook_attacks_color_indep pos.spec.board kingColor]
                have hRP : (rook_power kingSq).contains sq = true := by
                  have hRevCopy := hRevAtt
                  rw [attacks_eq_power_and_clear, Bool.and_eq_true] at hRevCopy
                  unfold rook_power power
                  unfold power at hRevCopy
                  rw [BitBoard.contains_buildFromPred] at hRevCopy ⊢
                  exact hRevCopy.1
                unfold faAttackingRooks faRookCands
                simp [PositionAux.rookish, hCell, Cell.kind?, PositionAux.isRookishKind, hRemSq, hRP, hRR]
            | bishop =>
                right; right
                have hBR : (bishop_reachable pos.occupied_bb kingSq).contains sq = true := by
                  unfold bishop_reachable
                  rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)]
                  rwa [← bishop_attacks_color_indep pos.spec.board kingColor]
                have hBP : (bishop_power kingSq).contains sq = true := by
                  unfold bishop_power power
                  unfold power at hPowSq
                  rw [BitBoard.contains_buildFromPred] at hPowSq ⊢
                  rwa [← bishop_attacks_color_indep _ kingColor]
                unfold faAttackingBishops faBishopCands
                simp [PositionAux.bishopish, hCell, Cell.kind?, PositionAux.isBishopishKind, hRemSq, hBP, hBR]
            | proBishop =>
                right; right
                rw [proBishop_attacks_eq, hNotKingPow, Bool.or_false] at hRevAtt
                have hBR : (bishop_reachable pos.occupied_bb kingSq).contains sq = true := by
                  unfold bishop_reachable
                  rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)]
                  rwa [← bishop_attacks_color_indep pos.spec.board kingColor]
                have hBP : (bishop_power kingSq).contains sq = true := by
                  have hRevCopy := hRevAtt
                  rw [attacks_eq_power_and_clear, Bool.and_eq_true] at hRevCopy
                  unfold bishop_power power
                  unfold power at hRevCopy
                  rw [BitBoard.contains_buildFromPred] at hRevCopy ⊢
                  exact hRevCopy.1
                unfold faAttackingBishops faBishopCands
                simp [PositionAux.bishopish, hCell, Cell.kind?, PositionAux.isBishopishKind, hRemSq, hBP, hBR]
            | _ => simp [Kind.isLinePiece] at hLine
          · exfalso
            have hNonLine : k.isLinePiece = false := Bool.eq_false_iff.mpr hLine
            have hInArea := step_only_in_king_or_knight_power kingColor k kingSq sq hNonLine hPowSq
            exact hArea hInArea
  · rintro (⟨hInKpa, hPow⟩ | hLan | hRook | hBish)
    · unfold faKingPowerArea at hInKpa
      rw [BitBoard.contains_and, Bool.and_eq_true] at hInKpa
      rcases (hOppIff sq).mp hInKpa.2 with ⟨k, hCell⟩
      have hMustK : pos.must_get_kind sq = k := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
      rw [hMustK] at hPow
      unfold isEnemyAttackerB
      rw [hCell]
      simp only [beq_self_eq_true, Bool.true_and]
      rwa [attacks_eq_power_of_king_or_knight_area pos.spec.board kingColor k kingSq sq hInKpa.1]
    · unfold faAttackingLances faLanceCands faRemOpp at hLan
      simp only [BitBoard.contains_and, BitBoard.contains_andNot, Bool.and_eq_true,
        contains_kind_bb, beq_iff_eq] at hLan
      rcases hLan with ⟨hLR, ⟨⟨hKind, hOppSq, _⟩, _⟩⟩
      rcases (hOppIff sq).mp hOppSq with ⟨k, hCell⟩
      rw [hCell] at hKind
      simp only [Cell.kind?, Option.some.injEq] at hKind
      subst hKind
      unfold lance_reachable at hLR
      rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)] at hLR
      unfold isEnemyAttackerB
      rw [hCell]
      simp only [beq_self_eq_true, Bool.true_and]
      rwa [attacks_opposite_symm, Color.opposite_opposite]
    · unfold faAttackingRooks faRookCands faRemOpp at hRook
      simp only [BitBoard.contains_and, BitBoard.contains_andNot, Bool.and_eq_true,
        PositionAux.rookish, BitBoard.contains_buildFromPred] at hRook
      rcases hRook with ⟨⟨⟨hRk, hOppSq, _⟩, _⟩, hRR⟩
      rcases (hOppIff sq).mp hOppSq with ⟨k, hCell⟩
      unfold rook_reachable at hRR
      rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)] at hRR
      unfold isEnemyAttackerB
      rw [hCell]
      simp only [beq_self_eq_true, Bool.true_and]
      rw [attacks_opposite_symm, Color.opposite_opposite]
      rw [hCell] at hRk
      have hkCases : k = .rook ∨ k = .proRook := by
        cases k <;> simp [Cell.kind?, PositionAux.isRookishKind] at hRk ⊢
      rcases hkCases with rfl | rfl
      · rwa [rook_attacks_color_indep]
      · rw [proRook_attacks_eq, rook_attacks_color_indep, hRR, Bool.true_or]
    · unfold faAttackingBishops faBishopCands faRemOpp at hBish
      simp only [BitBoard.contains_and, BitBoard.contains_andNot, Bool.and_eq_true,
        PositionAux.bishopish, BitBoard.contains_buildFromPred] at hBish
      rcases hBish with ⟨⟨⟨hBi, hOppSq, _⟩, _⟩, hBR⟩
      rcases (hOppIff sq).mp hOppSq with ⟨k, hCell⟩
      unfold bishop_reachable at hBR
      rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)] at hBR
      unfold isEnemyAttackerB
      rw [hCell]
      simp only [beq_self_eq_true, Bool.true_and]
      rw [attacks_opposite_symm, Color.opposite_opposite]
      rw [hCell] at hBi
      have hkCases : k = .bishop ∨ k = .proBishop := by
        cases k <;> simp [Cell.kind?, PositionAux.isBishopishKind] at hBi ⊢
      rcases hkCases with rfl | rfl
      · rwa [bishop_attacks_color_indep]
      · rw [proBishop_attacks_eq, bishop_attacks_color_indep, hBR, Bool.true_or]

theorem find_attacker_isSome_eq (pos : PositionAux) (kingColor : Color) (earlyReturn : Bool)
    (hKingUniq : ∀ sq1 sq2,
      pos.spec.board sq1 = .piece kingColor .king →
      pos.spec.board sq2 = .piece kingColor .king → sq1 = sq2) :
    (Generated.find_attacker pos kingColor earlyReturn).isSome =
      Spec.isKingAttacked pos.spec.board kingColor := by
  cases hKp : pos.king_pos kingColor with
  | none =>
      unfold Generated.find_attacker
      rw [hKp]
      have hNoKing := (king_pos_none_iff_of_unique hKingUniq).mp hKp
      simp only [Option.isSome_none]
      symm
      apply Bool.eq_false_iff.mpr
      intro hAtt
      unfold Spec.isKingAttacked at hAtt
      rw [List.any_eq_true] at hAtt
      rcases hAtt with ⟨ksq, _, hksq⟩
      rw [Bool.and_eq_true, beq_iff_eq] at hksq
      exact hNoKing ksq hksq.1
  | some kingSq =>
      have hKingAt : pos.spec.board kingSq = .piece kingColor .king :=
        (king_pos_some_iff_of_unique hKingUniq kingSq).mp hKp
      have hKingIff : Spec.isKingAttacked pos.spec.board kingColor =
          Spec.isSquareAttackedBy pos.spec.board kingColor.opposite kingSq := by
        apply Bool.eq_iff_iff.mpr
        unfold Spec.isKingAttacked
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨ksq, _, hAt, hSqAtt⟩
          rw [hKingUniq ksq kingSq hAt hKingAt] at hSqAtt
          exact hSqAtt
        · intro hSqAtt
          exact ⟨kingSq, Square.mem_allSquares kingSq, hKingAt, hSqAtt⟩
      rw [hKingIff, isSquareAttackedBy_eq_any_enemy]
      let stepA : Option Attacker → Square → Option Attacker := fun acc sq =>
        if (earlyReturn && acc.isSome) || Generated.is_double_check_opt acc then acc
        else
          let kind := pos.must_get_kind sq
          if (power kingColor kingSq kind).contains sq then
            Generated.record_attacker acc sq kind
          else acc
      let acc1 := (faKingPowerArea pos kingColor kingSq).foldSquares none stepA
      have hAcc1Some : acc1.isSome =
          (faKingPowerArea pos kingColor kingSq).toList.any
            (fun sq => (power kingColor kingSq (pos.must_get_kind sq)).contains sq) := by
        exact foldSquares_isSome_or (faKingPowerArea pos kingColor kingSq) none stepA
          (fun sq => (power kingColor kingSq (pos.must_get_kind sq)).contains sq)
          (by intro acc sq hs
              dsimp only [stepA]
              split
              · exact hs
              · split
                · exact record_attacker_isSome acc sq _
                · exact hs)
          (by intro sq _
              dsimp only [stepA]
              simp only [Option.isSome_none, Bool.and_false, Generated.is_double_check_opt,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte]
              split
              · next hp => rw [record_attacker_isSome]; exact hp.symm
              · next hp => exact (Bool.eq_false_iff.mpr hp).symm)
      have hGuardSome : ∀ o : Option Attacker,
          ((earlyReturn && o.isSome) || Generated.is_double_check_opt o) = true → o.isSome = true := by
        intro o hg
        rw [Bool.or_eq_true] at hg
        rcases hg with h1 | h2
        · rw [Bool.and_eq_true] at h1; exact h1.2
        · exact is_double_check_opt_imp_isSome h2
      have hPhaseFold : ∀ (cands att_bb : BitBoard) (init : Option Attacker)
          (step : Option Attacker → Square → Option Attacker),
          (∀ sq, att_bb.contains sq = true → cands.contains sq = true) →
          (∀ acc sq, acc.isSome = true → (step acc sq).isSome = true) →
          (∀ sq, att_bb.contains sq = true → (step none sq).isSome = true) →
          (if !cands.isEmpty then att_bb.foldSquares init step else init).isSome =
            (init.isSome || att_bb.toList.any (fun _ => true)) := by
        intro cands att_bb init step hSub hMono hNone
        by_cases hc : cands.isEmpty = true
        · have hAttNil : att_bb.toList = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro sq hmem
            have hInC := hSub sq ((BitBoard.mem_toList att_bb sq).mp hmem)
            rw [(BitBoard.isEmpty_eq_true_iff cands).mp hc sq] at hInC
            contradiction
          simp [hc, hAttNil]
        · have hcF : cands.isEmpty = false := Bool.eq_false_iff.mpr hc
          simp only [hcF, Bool.not_false, ↓reduceIte]
          exact foldSquares_isSome_or att_bb init step (fun _ => true) hMono hNone
      have hFullSome :
          (Generated.find_attacker pos kingColor earlyReturn).isSome =
            (acc1.isSome ||
             (faAttackingLances pos kingColor kingSq).toList.any (fun _ => true) ||
             (faAttackingRooks pos kingColor kingSq).toList.any (fun _ => true) ||
             (faAttackingBishops pos kingColor kingSq).toList.any (fun _ => true)) := by
        unfold Generated.find_attacker
        rw [hKp]
        dsimp only
        change (if ((faRemOpp pos kingColor kingSq).isEmpty || (earlyReturn && acc1.isSome)) ||
            Generated.is_double_check_opt acc1 then acc1 else _).isSome = _
        by_cases hg1 : (((faRemOpp pos kingColor kingSq).isEmpty || (earlyReturn && acc1.isSome)) ||
            Generated.is_double_check_opt acc1) = true
        · simp only [hg1, ↓reduceIte]
          rw [Bool.or_eq_true, Bool.or_eq_true] at hg1
          rcases hg1 with (hRemE | hEr) | hDc
          · have hLanNil : (faAttackingLances pos kingColor kingSq).toList = [] := by
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro sq hm
              have hc := (BitBoard.mem_toList _ sq).mp hm
              unfold faAttackingLances faLanceCands at hc
              simp only [BitBoard.contains_and, Bool.and_eq_true] at hc
              have hr := (BitBoard.isEmpty_eq_true_iff _).mp hRemE sq
              rw [hr] at hc; exact Bool.noConfusion hc.2.1.2
            have hRookNil : (faAttackingRooks pos kingColor kingSq).toList = [] := by
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro sq hm
              have hc := (BitBoard.mem_toList _ sq).mp hm
              unfold faAttackingRooks faRookCands at hc
              simp only [BitBoard.contains_and, Bool.and_eq_true] at hc
              have hr := (BitBoard.isEmpty_eq_true_iff _).mp hRemE sq
              rw [hr] at hc; exact Bool.noConfusion hc.1.1.2
            have hBishNil : (faAttackingBishops pos kingColor kingSq).toList = [] := by
              apply List.eq_nil_iff_forall_not_mem.mpr
              intro sq hm
              have hc := (BitBoard.mem_toList _ sq).mp hm
              unfold faAttackingBishops faBishopCands at hc
              simp only [BitBoard.contains_and, Bool.and_eq_true] at hc
              have hr := (BitBoard.isEmpty_eq_true_iff _).mp hRemE sq
              rw [hr] at hc; exact Bool.noConfusion hc.1.1.2
            simp [hLanNil, hRookNil, hBishNil]
          · rw [Bool.and_eq_true] at hEr
            simp [hEr.2]
          · simp [is_double_check_opt_imp_isSome hDc]
        · have hg1F : (((faRemOpp pos kingColor kingSq).isEmpty || (earlyReturn && acc1.isSome)) ||
              Generated.is_double_check_opt acc1) = false := Bool.eq_false_iff.mpr hg1
          simp only [hg1F, Bool.false_eq_true, ↓reduceIte]
          let acc2 := if !(faLanceCands pos kingColor kingSq).isEmpty then
            (faAttackingLances pos kingColor kingSq).foldSquares acc1
              (fun acc sq => Generated.record_attacker acc sq .lance)
          else acc1
          have hAcc2 : acc2.isSome =
              (acc1.isSome || (faAttackingLances pos kingColor kingSq).toList.any (fun _ => true)) :=
            hPhaseFold (faLanceCands pos kingColor kingSq) (faAttackingLances pos kingColor kingSq) acc1
              (fun acc sq => Generated.record_attacker acc sq .lance)
              (fun sq h => by unfold faAttackingLances at h; rw [BitBoard.contains_and, Bool.and_eq_true] at h; exact h.2)
              (fun acc sq _ => record_attacker_isSome acc sq .lance)
              (fun sq _ => record_attacker_isSome none sq .lance)
          change (if (earlyReturn && acc2.isSome) || Generated.is_double_check_opt acc2 then acc2 else _).isSome = _
          by_cases hg2 : ((earlyReturn && acc2.isSome) || Generated.is_double_check_opt acc2) = true
          · simp only [hg2, ↓reduceIte]
            have hs2 := hGuardSome acc2 hg2
            rw [hs2]
            rw [hAcc2] at hs2
            simp [hs2]
          · have hg2F : ((earlyReturn && acc2.isSome) || Generated.is_double_check_opt acc2) = false :=
              Bool.eq_false_iff.mpr hg2
            simp only [hg2F, Bool.false_eq_true, ↓reduceIte]
            let stepR : Option Attacker → Square → Option Attacker := fun acc sq =>
              if (earlyReturn && acc.isSome) || Generated.is_double_check_opt acc then acc
              else Generated.record_attacker acc sq (pos.must_get_kind sq)
            let acc3 := if !(faRookCands pos kingColor kingSq).isEmpty then
              (faAttackingRooks pos kingColor kingSq).foldSquares acc2 stepR
            else acc2
            have hAcc3 : acc3.isSome =
                (acc2.isSome || (faAttackingRooks pos kingColor kingSq).toList.any (fun _ => true)) :=
              hPhaseFold (faRookCands pos kingColor kingSq) (faAttackingRooks pos kingColor kingSq) acc2 stepR
                (fun sq h => by unfold faAttackingRooks at h; rw [BitBoard.contains_and, Bool.and_eq_true] at h; exact h.1)
                (fun acc sq hs => by dsimp only [stepR]; split; exact hs; exact record_attacker_isSome acc sq _)
                (fun sq _ => by dsimp only [stepR]; simp [Generated.is_double_check_opt, record_attacker_isSome])
            change (if (earlyReturn && acc3.isSome) || Generated.is_double_check_opt acc3 then acc3 else _).isSome = _
            by_cases hg3 : ((earlyReturn && acc3.isSome) || Generated.is_double_check_opt acc3) = true
            · simp only [hg3, ↓reduceIte]
              have hs3 := hGuardSome acc3 hg3
              rw [hs3]
              rw [hAcc3, hAcc2] at hs3
              simp [hs3]
            · have hg3F : ((earlyReturn && acc3.isSome) || Generated.is_double_check_opt acc3) = false :=
                Bool.eq_false_iff.mpr hg3
              simp only [hg3F, Bool.false_eq_true, ↓reduceIte]
              have hAcc4 := hPhaseFold (faBishopCands pos kingColor kingSq)
                (faAttackingBishops pos kingColor kingSq) acc3 stepR
                (fun sq h => by unfold faAttackingBishops at h; rw [BitBoard.contains_and, Bool.and_eq_true] at h; exact h.1)
                (fun acc sq hs => by dsimp only [stepR]; split; exact hs; exact record_attacker_isSome acc sq _)
                (fun sq _ => by dsimp only [stepR]; simp [Generated.is_double_check_opt, record_attacker_isSome])
              change (if !(faBishopCands pos kingColor kingSq).isEmpty then
                (faAttackingBishops pos kingColor kingSq).foldSquares acc3 stepR else acc3).isSome = _
              rw [hAcc4, hAcc3, hAcc2]
      rw [hFullSome, hAcc1Some]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, List.any_eq_true, BitBoard.mem_toList, and_true]
      constructor
      · intro hDisj
        rcases hDisj with ((⟨sq, h1, h2⟩ | ⟨sq, hL⟩) | ⟨sq, hR⟩) | ⟨sq, hB⟩
        · exact ⟨sq, Square.mem_allSquares sq,
            (enemy_attacker_iff_phases pos kingColor kingSq sq).mpr (Or.inl ⟨h1, h2⟩)⟩
        · exact ⟨sq, Square.mem_allSquares sq,
            (enemy_attacker_iff_phases pos kingColor kingSq sq).mpr (Or.inr (Or.inl hL))⟩
        · exact ⟨sq, Square.mem_allSquares sq,
            (enemy_attacker_iff_phases pos kingColor kingSq sq).mpr (Or.inr (Or.inr (Or.inl hR)))⟩
        · exact ⟨sq, Square.mem_allSquares sq,
            (enemy_attacker_iff_phases pos kingColor kingSq sq).mpr (Or.inr (Or.inr (Or.inr hB)))⟩
      · rintro ⟨sq, _, hEn⟩
        rcases (enemy_attacker_iff_phases pos kingColor kingSq sq).mp hEn with
          ⟨h1, h2⟩ | hL | hR | hB
        · left; left; left; exact ⟨sq, h1, h2⟩
        · left; left; right; exact ⟨sq, hL⟩
        · left; right; exact ⟨sq, hR⟩
        · right; exact ⟨sq, hB⟩

theorem find_attacker_none_iff (pos : PositionAux) (kingColor : Color) (earlyReturn : Bool)
    (hKingUniq : ∀ sq1 sq2,
      pos.spec.board sq1 = .piece kingColor .king →
      pos.spec.board sq2 = .piece kingColor .king → sq1 = sq2) :
    Generated.find_attacker pos kingColor earlyReturn = none ↔
      Spec.isKingAttacked pos.spec.board kingColor = false := by
  rw [← find_attacker_isSome_eq pos kingColor earlyReturn hKingUniq]
  cases Generated.find_attacker pos kingColor earlyReturn <;> simp

-- Invariant for `find_attacker_valid` (`earlyReturn = false`)
private def FindAccInv (board : Square → Cell) (kingColor : Color) (kingSq : Square)
    (S : Square → Prop) (acc : Option Attacker) : Prop :=
  match acc with
  | none =>
      ∀ sq, S sq → isEnemyAttackerB board kingColor kingSq sq = false
  | some att =>
      S att.pos ∧
      board att.pos = .piece kingColor.opposite att.kind ∧
      Spec.attacks board kingColor.opposite att.kind att.pos kingSq = true ∧
      match att.double_check with
      | none =>
          ∀ sq, S sq → isEnemyAttackerB board kingColor kingSq sq = true → sq = att.pos
      | some (pos2, kind2) =>
          pos2 ≠ att.pos ∧
          board pos2 = .piece kingColor.opposite kind2 ∧
          Spec.attacks board kingColor.opposite kind2 pos2 kingSq = true

private theorem findAccInv_to_valid {board : Square → Cell} {kingColor : Color} {kingSq : Square}
    {att : Attacker}
    (hInv : FindAccInv board kingColor kingSq (fun _ => True) (some att)) :
    ValidAttacker board kingColor kingSq att := by
  rcases hInv with ⟨_, hFirstP, hFirstA, hSecond⟩
  refine ⟨hFirstP, hFirstA, ?_⟩
  cases hdc : att.double_check with
  | none =>
      rw [hdc] at hSecond
      intro sq k hPiece hAtt
      apply hSecond sq trivial
      unfold isEnemyAttackerB
      rw [hPiece]
      simp [hAtt]
  | some pk =>
      rcases pk with ⟨pos2, kind2⟩
      rw [hdc] at hSecond
      exact hSecond

private theorem findAccInv_of_double_check {board : Square → Cell} {kingColor : Color} {kingSq : Square}
    {S S' : Square → Prop} {acc : Option Attacker}
    (hInv : FindAccInv board kingColor kingSq S acc)
    (hSub : ∀ sq, S sq → S' sq)
    (hDc : Generated.is_double_check_opt acc = true) :
    FindAccInv board kingColor kingSq S' acc := by
  cases acc with
  | none => simp [Generated.is_double_check_opt] at hDc
  | some att =>
      unfold Generated.is_double_check_opt Attacker.has_double_check at hDc
      rcases hInv with ⟨hInS, hFirstP, hFirstA, hSecond⟩
      refine ⟨hSub att.pos hInS, hFirstP, hFirstA, ?_⟩
      cases hdc : att.double_check with
      | none => simp [hdc] at hDc
      | some pk =>
          rcases pk with ⟨pos2, kind2⟩
          rw [hdc] at hSecond
          exact hSecond

private theorem findAccInv_extend_no_att {board : Square → Cell} {kingColor : Color} {kingSq : Square}
    {S T : Square → Prop} {acc : Option Attacker}
    (hInv : FindAccInv board kingColor kingSq S acc)
    (hNoAtt : ∀ sq, T sq → isEnemyAttackerB board kingColor kingSq sq = false) :
    FindAccInv board kingColor kingSq (fun sq => S sq ∨ T sq) acc := by
  cases acc with
  | none =>
      intro sq hST
      rcases hST with hS | hT
      · exact hInv sq hS
      · exact hNoAtt sq hT
  | some att =>
      rcases hInv with ⟨hInS, hFirstP, hFirstA, hSecond⟩
      refine ⟨Or.inl hInS, hFirstP, hFirstA, ?_⟩
      cases hdc : att.double_check with
      | none =>
          rw [hdc] at hSecond
          intro sq hST hEn
          rcases hST with hS | hT
          · exact hSecond sq hS hEn
          · rw [hNoAtt sq hT] at hEn; contradiction
      | some pk =>
          rcases pk with ⟨pos2, kind2⟩
          rw [hdc] at hSecond
          exact hSecond

private theorem findAccInv_step_att {board : Square → Cell} {kingColor : Color} {kingSq sq : Square}
    {k : Kind} {S : Square → Prop} {acc : Option Attacker}
    (hInv : FindAccInv board kingColor kingSq S acc)
    (hNotS : ¬ S sq)
    (hPiece : board sq = .piece kingColor.opposite k)
    (hAtt : Spec.attacks board kingColor.opposite k sq kingSq = true) :
    FindAccInv board kingColor kingSq (fun x => S x ∨ x = sq) (Generated.record_attacker acc sq k) := by
  unfold Generated.record_attacker
  cases acc with
  | none =>
      dsimp only [FindAccInv, Attacker.single]
      refine ⟨Or.inr rfl, hPiece, hAtt, ?_⟩
      intro x hx hEn
      rcases hx with hSx | rfl
      · rw [hInv x hSx] at hEn; contradiction
      · rfl
  | some first =>
      rcases hInv with ⟨hFirstIn, hFirstP, hFirstA, hSecond⟩
      dsimp only
      cases hdc : first.has_double_check
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [FindAccInv, Attacker.with_second]
        refine ⟨Or.inl hFirstIn, hFirstP, hFirstA, ?_, hPiece, hAtt⟩
        intro heq
        subst heq
        exact hNotS hFirstIn
      · simp only [↓reduceIte]
        have hdcOpt : Generated.is_double_check_opt (some first) = true := hdc
        exact findAccInv_of_double_check ⟨hFirstIn, hFirstP, hFirstA, hSecond⟩
          (fun _ hx => Or.inl hx) hdcOpt

private theorem record_attacker_if_double_eq (acc : Option Attacker) (sq : Square) (k : Kind) :
    (if (false && acc.isSome) || Generated.is_double_check_opt acc then acc
     else Generated.record_attacker acc sq k) =
      Generated.record_attacker acc sq k := by
  cases acc with
  | none => rfl
  | some first =>
      unfold Generated.is_double_check_opt Generated.record_attacker
      dsimp only [Bool.false_and, Bool.false_or]
      by_cases h : first.has_double_check = true <;> simp [h]

private theorem findAccInv_foldl_list {board : Square → Cell} {kingColor : Color} {kingSq : Square}
    (kindFn : Square → Kind) (P : Square → Bool)
    (l : List Square) (hNd : l.Nodup)
    (S : Square → Prop) (hDisj : ∀ x ∈ l, ¬ S x)
    (hSound : ∀ x ∈ l, P x = true →
      board x = .piece kingColor.opposite (kindFn x) ∧
      Spec.attacks board kingColor.opposite (kindFn x) x kingSq = true)
    (hComp : ∀ x ∈ l, P x = false → isEnemyAttackerB board kingColor kingSq x = false)
    (init : Option Attacker) (hInit : FindAccInv board kingColor kingSq S init) :
    FindAccInv board kingColor kingSq (fun x => S x ∨ x ∈ l)
      (l.foldl (fun acc sq => if P sq then Generated.record_attacker acc sq (kindFn sq) else acc) init) := by
  induction l generalizing S init with
  | nil =>
      simp only [List.not_mem_nil, or_false, List.foldl_nil]
      exact hInit
  | cons hd tl ih =>
      rw [List.nodup_cons] at hNd
      rcases hNd with ⟨hdNotTl, hTlNd⟩
      simp only [List.foldl_cons]
      have hdNotS : ¬ S hd := hDisj hd List.mem_cons_self
      let stepInit := if P hd then Generated.record_attacker init hd (kindFn hd) else init
      have hStep : FindAccInv board kingColor kingSq (fun x => S x ∨ x = hd) stepInit := by
        dsimp only [stepInit]
        cases hp : P hd
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hNo := hComp hd List.mem_cons_self hp
          exact findAccInv_extend_no_att hInit (T := fun x => x = hd) (by rintro x rfl; exact hNo)
        · simp only [↓reduceIte]
          have ⟨hP, hA⟩ := hSound hd List.mem_cons_self hp
          exact findAccInv_step_att hInit hdNotS hP hA
      have hDisj' : ∀ x ∈ tl, ¬ (S x ∨ x = hd) := by
        intro x hx hOr
        rcases hOr with hSx | rfl
        · exact hDisj x (List.mem_cons_of_mem hd hx) hSx
        · exact hdNotTl hx
      have hRes := ih hTlNd (fun x => S x ∨ x = hd) hDisj'
        (fun x hx => hSound x (List.mem_cons_of_mem hd hx))
        (fun x hx => hComp x (List.mem_cons_of_mem hd hx))
        stepInit hStep
      have hPredEq : (fun x => (S x ∨ x = hd) ∨ x ∈ tl) = (fun x => S x ∨ x ∈ hd :: tl) := by
        funext x
        simp [or_assoc]
      rwa [hPredEq] at hRes

theorem find_attacker_valid (pos : PositionAux) (kingColor : Color) (kingSq : Square) (att : Attacker)
    (hKingPos : pos.king_pos kingColor = some kingSq)
    (hFind : Generated.find_attacker pos kingColor false = some att) :
    ValidAttacker pos.spec.board kingColor kingSq att := by
  unfold Generated.find_attacker at hFind
  rw [hKingPos] at hFind
  dsimp only at hFind
  let stepA : Option Attacker → Square → Option Attacker := fun acc sq =>
    if (false && acc.isSome) || Generated.is_double_check_opt acc then acc
    else
      let kind := pos.must_get_kind sq
      if (power kingColor kingSq kind).contains sq then
        Generated.record_attacker acc sq kind
      else acc
  have hStepAEq : stepA = (fun acc sq =>
      if (power kingColor kingSq (pos.must_get_kind sq)).contains sq then
        Generated.record_attacker acc sq (pos.must_get_kind sq)
      else acc) := by
    funext acc sq
    dsimp only [stepA]
    cases hp : (power kingColor kingSq (pos.must_get_kind sq)).contains sq
    · simp only [Bool.false_eq_true, ↓reduceIte, ite_self]
    · simp only [↓reduceIte]
      exact record_attacker_if_double_eq acc sq (pos.must_get_kind sq)
  let acc1 := (faKingPowerArea pos kingColor kingSq).foldSquares none stepA
  let CatA : Square → Prop := fun x => (faKingPowerArea pos kingColor kingSq).contains x = true
  have hInv1 : FindAccInv pos.spec.board kingColor kingSq CatA acc1 := by
    have hInit0 : FindAccInv pos.spec.board kingColor kingSq (fun _ => False) none :=
      fun _ hf => False.elim hf
    have hf := findAccInv_foldl_list (board := pos.spec.board) (kingColor := kingColor) (kingSq := kingSq)
      (fun sq => pos.must_get_kind sq)
      (fun sq => (power kingColor kingSq (pos.must_get_kind sq)).contains sq)
      (faKingPowerArea pos kingColor kingSq).toList
      (BitBoard.nodup_toList (faKingPowerArea pos kingColor kingSq))
      (fun _ => False) (fun _ _ hf => hf)
      (by intro x hx hp
          have hInKpa := (BitBoard.mem_toList _ x).mp hx
          have hEn := (enemy_attacker_iff_phases pos kingColor kingSq x).mpr (Or.inl ⟨hInKpa, hp⟩)
          unfold isEnemyAttackerB at hEn
          cases hc : pos.spec.board x with
          | empty => simp [hc] at hEn
          | stone => simp [hc] at hEn
          | piece c k =>
              rw [hc] at hEn
              simp only [Bool.and_eq_true, beq_iff_eq] at hEn
              rcases hEn with ⟨rfl, hAtt⟩
              have hmk : pos.must_get_kind x = k := by simp [PositionAux.must_get_kind, hc, Cell.kind?]
              rw [hmk]
              exact ⟨rfl, hAtt⟩)
      (by intro x hx hp
          have hInKpa := (BitBoard.mem_toList _ x).mp hx
          cases hEn : isEnemyAttackerB pos.spec.board kingColor kingSq x
          · rfl
          · exfalso
            rcases (enemy_attacker_iff_phases pos kingColor kingSq x).mp hEn with
              ⟨_, hp'⟩ | hL | hR | hB
            · rw [hp] at hp'; contradiction
            · unfold faAttackingLances faLanceCands faRemOpp at hL
              simp [hInKpa] at hL
            · unfold faAttackingRooks faRookCands faRemOpp at hR
              simp [hInKpa] at hR
            · unfold faAttackingBishops faBishopCands faRemOpp at hB
              simp [hInKpa] at hB)
      none hInit0
    have hPredEq : (fun x => False ∨ x ∈ (faKingPowerArea pos kingColor kingSq).toList) = CatA := by
      funext x; simp [CatA, BitBoard.mem_toList]
    rw [hPredEq] at hf
    unfold acc1 BitBoard.foldSquares
    rwa [hStepAEq]
  let CatL : Square → Prop :=
    fun x => (faRemOpp pos kingColor kingSq).contains x = true ∧ (pos.kind_bb .lance).contains x = true
  let CatR : Square → Prop :=
    fun x => (faRemOpp pos kingColor kingSq).contains x = true ∧ pos.rookish.contains x = true
  let CatB : Square → Prop :=
    fun x => (faRemOpp pos kingColor kingSq).contains x = true ∧ pos.bishopish.contains x = true
  have hAllCovered : ∀ o : Option Attacker,
      FindAccInv pos.spec.board kingColor kingSq (fun x => ((CatA x ∨ CatL x) ∨ CatR x) ∨ CatB x) o →
      FindAccInv pos.spec.board kingColor kingSq (fun _ => True) o := by
    intro o hInv4
    have hExt := findAccInv_extend_no_att hInv4
      (T := fun x => ¬(((CatA x ∨ CatL x) ∨ CatR x) ∨ CatB x))
      (by intro x hNotAll
          cases hEn : isEnemyAttackerB pos.spec.board kingColor kingSq x
          · rfl
          · exfalso
            apply hNotAll
            rcases (enemy_attacker_iff_phases pos kingColor kingSq x).mp hEn with
              ⟨h1, _⟩ | hL | hR | hB
            · left; left; left; exact h1
            · left; left; right
              unfold faAttackingLances faLanceCands at hL
              simp only [BitBoard.contains_and, Bool.and_eq_true] at hL
              exact ⟨hL.2.1.2, hL.2.1.1⟩
            · left; right
              unfold faAttackingRooks faRookCands at hR
              simp only [BitBoard.contains_and, Bool.and_eq_true] at hR
              exact ⟨hR.1.1.2, hR.1.1.1⟩
            · right
              unfold faAttackingBishops faBishopCands at hB
              simp only [BitBoard.contains_and, Bool.and_eq_true] at hB
              exact ⟨hB.1.1.2, hB.1.1.1⟩)
    have hTrue : (fun x => (((CatA x ∨ CatL x) ∨ CatR x) ∨ CatB x) ∨
        ¬(((CatA x ∨ CatL x) ∨ CatR x) ∨ CatB x)) = (fun _ => True) := by
      funext x; exact propext ⟨fun _ => trivial, fun _ => Classical.em _⟩
    rwa [hTrue] at hExt
  have hSubPhase : ∀ (S : Square → Prop) (Cat : Square → Prop) (cands att_bb : BitBoard)
      (kindFn : Square → Kind) (init : Option Attacker),
      FindAccInv pos.spec.board kingColor kingSq S init →
      (∀ x, att_bb.contains x = true → Cat x) →
      (∀ x, Cat x → ¬ S x) →
      (∀ x, Cat x → isEnemyAttackerB pos.spec.board kingColor kingSq x = true →
        cands.contains x = true ∧ att_bb.contains x = true) →
      (∀ x, att_bb.contains x = true →
        pos.spec.board x = .piece kingColor.opposite (kindFn x) ∧
        Spec.attacks pos.spec.board kingColor.opposite (kindFn x) x kingSq = true) →
      FindAccInv pos.spec.board kingColor kingSq (fun x => S x ∨ Cat x)
        (if !cands.isEmpty then
           att_bb.foldSquares init (fun acc sq => Generated.record_attacker acc sq (kindFn sq))
         else init) := by
    intro S Cat cands att_bb kindFn init hInitS hAttCat hDisjSC hCatEn hAttSound
    by_cases hc : cands.isEmpty = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply findAccInv_extend_no_att hInitS
      intro x hCx
      cases hEn : isEnemyAttackerB pos.spec.board kingColor kingSq x
      · rfl
      · exfalso
        have ⟨hInC, _⟩ := hCatEn x hCx hEn
        rw [(BitBoard.isEmpty_eq_true_iff cands).mp hc x] at hInC
        contradiction
    · have hcF : cands.isEmpty = false := Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.not_false, ↓reduceIte]
      have hf := findAccInv_foldl_list (board := pos.spec.board) (kingColor := kingColor) (kingSq := kingSq)
        kindFn (fun _ => true) att_bb.toList (BitBoard.nodup_toList att_bb) S
        (fun x hx => hDisjSC x (hAttCat x ((BitBoard.mem_toList att_bb x).mp hx)))
        (fun x hx _ => hAttSound x ((BitBoard.mem_toList att_bb x).mp hx))
        (fun _ _ htf => Bool.noConfusion htf)
        init hInitS
      have hExt := findAccInv_extend_no_att hf
        (T := fun x => Cat x ∧ x ∉ att_bb.toList)
        (by intro x ⟨hCx, hNotMem⟩
            cases hEn : isEnemyAttackerB pos.spec.board kingColor kingSq x
            · rfl
            · exfalso
              have ⟨_, hInA⟩ := hCatEn x hCx hEn
              exact hNotMem ((BitBoard.mem_toList att_bb x).mpr hInA))
      have hPredEq : (fun x => (S x ∨ x ∈ att_bb.toList) ∨ (Cat x ∧ x ∉ att_bb.toList)) =
          (fun x => S x ∨ Cat x) := by
        funext x
        apply propext
        constructor
        · rintro ((hSx | hMem) | ⟨hCx, _⟩)
          · exact Or.inl hSx
          · exact Or.inr (hAttCat x ((BitBoard.mem_toList att_bb x).mp hMem))
          · exact Or.inr hCx
        · rintro (hSx | hCx)
          · exact Or.inl (Or.inl hSx)
          · by_cases hm : x ∈ att_bb.toList
            · exact Or.inl (Or.inr hm)
            · exact Or.inr ⟨hCx, hm⟩
      rw [hPredEq] at hExt
      simpa [BitBoard.foldSquares] using hExt
  change (if ((faRemOpp pos kingColor kingSq).isEmpty || (false && acc1.isSome)) ||
      Generated.is_double_check_opt acc1 then acc1 else _) = some att at hFind
  by_cases hg1 : (((faRemOpp pos kingColor kingSq).isEmpty || (false && acc1.isSome)) ||
      Generated.is_double_check_opt acc1) = true
  · simp only [hg1, ↓reduceIte] at hFind
    rw [Bool.or_eq_true, Bool.or_eq_true] at hg1
    rcases hg1 with (hRemE | hFalse) | hDc1
    · have hNoRem : ∀ x, ((CatL x ∨ CatR x) ∨ CatB x) →
          isEnemyAttackerB pos.spec.board kingColor kingSq x = false := by
        intro x hLRB
        have hInRem : (faRemOpp pos kingColor kingSq).contains x = true := by
          rcases hLRB with (hL | hR) | hB
          · exact hL.1
          · exact hR.1
          · exact hB.1
        rw [(BitBoard.isEmpty_eq_true_iff _).mp hRemE x] at hInRem
        contradiction
      have hInv4 : FindAccInv pos.spec.board kingColor kingSq
          (fun x => ((CatA x ∨ CatL x) ∨ CatR x) ∨ CatB x) acc1 := by
        have hE := findAccInv_extend_no_att hInv1 hNoRem
        have hEq : (fun x => CatA x ∨ ((CatL x ∨ CatR x) ∨ CatB x)) =
            (fun x => ((CatA x ∨ CatL x) ∨ CatR x) ∨ CatB x) := by
          funext x; simp [or_assoc]
        rwa [hEq] at hE
      have hFull := hAllCovered acc1 hInv4
      rw [hFind] at hFull
      exact findAccInv_to_valid hFull
    · simp at hFalse
    · have hFull := findAccInv_of_double_check hInv1 (fun _ _ => trivial) hDc1
      rw [hFind] at hFull
      exact findAccInv_to_valid hFull
  · have hg1F : (((faRemOpp pos kingColor kingSq).isEmpty || (false && acc1.isSome)) ||
        Generated.is_double_check_opt acc1) = false := Bool.eq_false_iff.mpr hg1
    simp only [hg1F, Bool.false_eq_true, ↓reduceIte] at hFind
    -- Phase 2: Lance
    let acc2 := if !(faLanceCands pos kingColor kingSq).isEmpty then
      (faAttackingLances pos kingColor kingSq).foldSquares acc1
        (fun acc sq => Generated.record_attacker acc sq .lance)
    else acc1
    have hInv2 : FindAccInv pos.spec.board kingColor kingSq (fun x => CatA x ∨ CatL x) acc2 := by
      exact hSubPhase CatA CatL (faLanceCands pos kingColor kingSq)
        (faAttackingLances pos kingColor kingSq) (fun _ => .lance) acc1 hInv1
        (fun x hx => by
          unfold faAttackingLances faLanceCands at hx
          simp only [BitBoard.contains_and, Bool.and_eq_true] at hx
          exact ⟨hx.2.1.2, hx.2.1.1⟩)
        (fun x hx hAx => by
          have hr := hx.1
          unfold faRemOpp at hr
          have hAx' : (faKingPowerArea pos kingColor kingSq).contains x = true := hAx
          simp [hAx'] at hr)
        (fun x ⟨hRemX, hKindX⟩ hEn => by
          rcases (enemy_attacker_iff_phases pos kingColor kingSq x).mp hEn with
            ⟨hKpa, _⟩ | hL | hR | hB
          · unfold faRemOpp at hRemX; simp [hKpa] at hRemX
          · refine ⟨?_, hL⟩
            unfold faAttackingLances at hL
            rw [BitBoard.contains_and, Bool.and_eq_true] at hL; exact hL.2
          · unfold faAttackingRooks faRookCands at hR
            simp only [BitBoard.contains_and, Bool.and_eq_true, PositionAux.rookish,
              BitBoard.contains_buildFromPred] at hR
            rw [contains_kind_bb, beq_iff_eq] at hKindX
            rw [hKindX] at hR; simp [PositionAux.isRookishKind] at hR
          · unfold faAttackingBishops faBishopCands at hB
            simp only [BitBoard.contains_and, Bool.and_eq_true, PositionAux.bishopish,
              BitBoard.contains_buildFromPred] at hB
            rw [contains_kind_bb, beq_iff_eq] at hKindX
            rw [hKindX] at hB; simp [PositionAux.isBishopishKind] at hB)
        (fun x hx => by
          have hEn := (enemy_attacker_iff_phases pos kingColor kingSq x).mpr (Or.inr (Or.inl hx))
          unfold faAttackingLances faLanceCands at hx
          simp only [BitBoard.contains_and, Bool.and_eq_true, contains_kind_bb, beq_iff_eq] at hx
          unfold isEnemyAttackerB at hEn
          cases hc : pos.spec.board x with
          | empty => simp [hc] at hEn
          | stone => simp [hc] at hEn
          | piece c k =>
              rw [hc] at hEn hx
              simp only [Bool.and_eq_true, beq_iff_eq, Cell.kind?, Option.some.injEq] at hEn hx
              rcases hEn with ⟨rfl, hAtt⟩
              rcases hx with ⟨_, ⟨⟨rfl, _⟩, _⟩⟩
              exact ⟨rfl, hAtt⟩)
    change (if (false && acc2.isSome) || Generated.is_double_check_opt acc2 then acc2 else _) = some att at hFind
    by_cases hg2 : ((false && acc2.isSome) || Generated.is_double_check_opt acc2) = true
    · simp only [hg2, ↓reduceIte] at hFind
      simp only [Bool.false_and, Bool.false_or] at hg2
      have hFull := findAccInv_of_double_check hInv2 (fun _ _ => trivial) hg2
      rw [hFind] at hFull
      exact findAccInv_to_valid hFull
    · have hg2F : ((false && acc2.isSome) || Generated.is_double_check_opt acc2) = false :=
        Bool.eq_false_iff.mpr hg2
      simp only [hg2F, Bool.false_eq_true, ↓reduceIte] at hFind
      -- Phase 3: Rookish
      let stepMust : Option Attacker → Square → Option Attacker := fun acc sq =>
        if (false && acc.isSome) || Generated.is_double_check_opt acc then acc
        else Generated.record_attacker acc sq (pos.must_get_kind sq)
      have hStepMustEq : stepMust = (fun acc sq => Generated.record_attacker acc sq (pos.must_get_kind sq)) := by
        funext acc sq; exact record_attacker_if_double_eq acc sq (pos.must_get_kind sq)
      let acc3 := if !(faRookCands pos kingColor kingSq).isEmpty then
        (faAttackingRooks pos kingColor kingSq).foldSquares acc2 stepMust
      else acc2
      have hInv3 : FindAccInv pos.spec.board kingColor kingSq (fun x => (CatA x ∨ CatL x) ∨ CatR x) acc3 := by
        have h3 := hSubPhase (fun x => CatA x ∨ CatL x) CatR
          (faRookCands pos kingColor kingSq) (faAttackingRooks pos kingColor kingSq)
          (fun sq => pos.must_get_kind sq) acc2 hInv2
          (fun x hx => by
            unfold faAttackingRooks faRookCands at hx
            simp only [BitBoard.contains_and, Bool.and_eq_true] at hx
            exact ⟨hx.1.1.2, hx.1.1.1⟩)
          (fun x ⟨hRemX, hRkX⟩ hAL => by
            rcases hAL with hAx | ⟨_, hLanX⟩
            · unfold faRemOpp at hRemX
              have hAx' : (faKingPowerArea pos kingColor kingSq).contains x = true := hAx
              simp [hAx'] at hRemX
            · rw [contains_kind_bb, beq_iff_eq] at hLanX
              simp [PositionAux.rookish, hLanX, PositionAux.isRookishKind] at hRkX)
          (fun x ⟨hRemX, hRkX⟩ hEn => by
            rcases (enemy_attacker_iff_phases pos kingColor kingSq x).mp hEn with
              ⟨hKpa, _⟩ | hL | hR | hB
            · unfold faRemOpp at hRemX; simp [hKpa] at hRemX
            · unfold faAttackingLances faLanceCands at hL
              simp only [BitBoard.contains_and, Bool.and_eq_true, contains_kind_bb, beq_iff_eq] at hL
              simp [PositionAux.rookish, hL.2.1.1, PositionAux.isRookishKind] at hRkX
            · refine ⟨?_, hR⟩
              unfold faAttackingRooks at hR
              rw [BitBoard.contains_and, Bool.and_eq_true] at hR; exact hR.1
            · unfold faAttackingBishops faBishopCands at hB
              simp only [BitBoard.contains_and, Bool.and_eq_true, PositionAux.bishopish,
                BitBoard.contains_buildFromPred] at hB
              simp only [PositionAux.rookish, BitBoard.contains_buildFromPred] at hRkX
              cases hk : (pos.spec.board x).kind? with
              | none => simp [hk] at hRkX
              | some k =>
                  rw [hk] at hRkX hB
                  cases k <;> simp [PositionAux.isRookishKind, PositionAux.isBishopishKind] at hRkX hB)
          (fun x hx => by
            have hEn := (enemy_attacker_iff_phases pos kingColor kingSq x).mpr (Or.inr (Or.inr (Or.inl hx)))
            unfold isEnemyAttackerB at hEn
            cases hc : pos.spec.board x with
            | empty => simp [hc] at hEn
            | stone => simp [hc] at hEn
            | piece c k =>
                rw [hc] at hEn
                simp only [Bool.and_eq_true, beq_iff_eq] at hEn
                rcases hEn with ⟨rfl, hAtt⟩
                have hmk : pos.must_get_kind x = k := by simp [PositionAux.must_get_kind, hc, Cell.kind?]
                rw [hmk]
                exact ⟨rfl, hAtt⟩)
        dsimp only [acc3]
        rwa [hStepMustEq]
      change (if (false && acc3.isSome) || Generated.is_double_check_opt acc3 then acc3 else _) = some att at hFind
      by_cases hg3 : ((false && acc3.isSome) || Generated.is_double_check_opt acc3) = true
      · simp only [hg3, ↓reduceIte] at hFind
        simp only [Bool.false_and, Bool.false_or] at hg3
        have hFull := findAccInv_of_double_check hInv3 (fun _ _ => trivial) hg3
        rw [hFind] at hFull
        exact findAccInv_to_valid hFull
      · have hg3F : ((false && acc3.isSome) || Generated.is_double_check_opt acc3) = false :=
          Bool.eq_false_iff.mpr hg3
        simp only [hg3F, Bool.false_eq_true, ↓reduceIte] at hFind
        -- Phase 4: Bishopish
        let acc4 := if !(faBishopCands pos kingColor kingSq).isEmpty then
          (faAttackingBishops pos kingColor kingSq).foldSquares acc3 stepMust
        else acc3
        have hInv4 : FindAccInv pos.spec.board kingColor kingSq
            (fun x => ((CatA x ∨ CatL x) ∨ CatR x) ∨ CatB x) acc4 := by
          have h4 := hSubPhase (fun x => (CatA x ∨ CatL x) ∨ CatR x) CatB
            (faBishopCands pos kingColor kingSq) (faAttackingBishops pos kingColor kingSq)
            (fun sq => pos.must_get_kind sq) acc3 hInv3
            (fun x hx => by
              unfold faAttackingBishops faBishopCands at hx
              simp only [BitBoard.contains_and, Bool.and_eq_true] at hx
              exact ⟨hx.1.1.2, hx.1.1.1⟩)
            (fun x ⟨hRemX, hBiX⟩ hALR => by
              rcases hALR with (hAx | ⟨_, hLanX⟩) | ⟨_, hRkX⟩
              · unfold faRemOpp at hRemX
                have hAx' : (faKingPowerArea pos kingColor kingSq).contains x = true := hAx
                simp [hAx'] at hRemX
              · rw [contains_kind_bb, beq_iff_eq] at hLanX
                simp [PositionAux.bishopish, hLanX, PositionAux.isBishopishKind] at hBiX
              · simp only [PositionAux.bishopish, PositionAux.rookish, BitBoard.contains_buildFromPred] at hBiX hRkX
                cases hk : (pos.spec.board x).kind? with
                | none => simp [hk] at hBiX
                | some k =>
                    rw [hk] at hBiX hRkX
                    cases k <;> simp [PositionAux.isBishopishKind, PositionAux.isRookishKind] at hBiX hRkX)
            (fun x ⟨hRemX, hBiX⟩ hEn => by
              rcases (enemy_attacker_iff_phases pos kingColor kingSq x).mp hEn with
                ⟨hKpa, _⟩ | hL | hR | hB
              · unfold faRemOpp at hRemX; simp [hKpa] at hRemX
              · unfold faAttackingLances faLanceCands at hL
                simp only [BitBoard.contains_and, Bool.and_eq_true, contains_kind_bb, beq_iff_eq] at hL
                simp [PositionAux.bishopish, hL.2.1.1, PositionAux.isBishopishKind] at hBiX
              · unfold faAttackingRooks faRookCands at hR
                simp only [BitBoard.contains_and, Bool.and_eq_true, PositionAux.rookish,
                  BitBoard.contains_buildFromPred] at hR
                simp only [PositionAux.bishopish, BitBoard.contains_buildFromPred] at hBiX
                cases hk : (pos.spec.board x).kind? with
                | none => simp [hk] at hBiX
                | some k =>
                    rw [hk] at hBiX hR
                    cases k <;> simp [PositionAux.isBishopishKind, PositionAux.isRookishKind] at hBiX hR
              · refine ⟨?_, hB⟩
                unfold faAttackingBishops at hB
                rw [BitBoard.contains_and, Bool.and_eq_true] at hB; exact hB.1)
            (fun x hx => by
              have hEn := (enemy_attacker_iff_phases pos kingColor kingSq x).mpr (Or.inr (Or.inr (Or.inr hx)))
              unfold isEnemyAttackerB at hEn
              cases hc : pos.spec.board x with
              | empty => simp [hc] at hEn
              | stone => simp [hc] at hEn
              | piece c k =>
                  rw [hc] at hEn
                  simp only [Bool.and_eq_true, beq_iff_eq] at hEn
                  rcases hEn with ⟨rfl, hAtt⟩
                  have hmk : pos.must_get_kind x = k := by simp [PositionAux.must_get_kind, hc, Cell.kind?]
                  rw [hmk]
                  exact ⟨rfl, hAtt⟩)
          dsimp only [acc4]
          rwa [hStepMustEq]
        change acc4 = some att at hFind
        have hFull := hAllCovered acc4 hInv4
        rw [hFind] at hFull
        exact findAccInv_to_valid hFull

-- ============================================================================
-- 2. Check-Return Helpers (`does_drop_check_opponent` & `does_move_check_opponent`)
-- ============================================================================

theorem does_drop_check_opponent_eq {pos : PositionAux} (hValid : Spec.ValidEvasionPos pos.spec)
    (dst : Square) (kind : Kind) (hEmpty : pos.spec.board dst = .empty) :
    (Generated.drop_check_mask pos pos.turn kind).contains dst =
      Spec.isKingAttacked (fun sq => if sq == dst then .piece pos.turn kind else pos.spec.board sq)
        pos.turn.opposite := by
  let board' : Square → Cell := fun sq => if sq == dst then .piece pos.turn kind else pos.spec.board sq
  unfold Generated.drop_check_mask
  dsimp only
  cases hKp : pos.king_pos pos.turn.opposite with
  | none =>
      simp only [BitBoard.contains_empty]
      have hNoOk := (king_pos_none_iff_of_unique hValid.oppKingUnique).mp hKp
      symm
      apply Bool.eq_false_iff.mpr
      intro hCheck
      unfold Spec.isKingAttacked at hCheck
      rw [List.any_eq_true] at hCheck
      rcases hCheck with ⟨ksq, _, hksq⟩
      rw [Bool.and_eq_true, beq_iff_eq] at hksq
      by_cases hd : ksq == dst
      · simp only [hd, ↓reduceIte, Cell.piece.injEq] at hksq
        exact color_ne_opposite pos.turn hksq.1.1
      · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hksq
        exact hNoOk ksq hksq.1
  | some ok =>
      dsimp only
      rw [contains_reachable_sub]
      have hOkAt : pos.spec.board ok = .piece pos.turn.opposite .king :=
        (king_pos_some_iff_of_unique hValid.oppKingUnique ok).mp hKp
      have hOkNeDst : ok ≠ dst := by
        intro heq; rw [heq, hEmpty] at hOkAt; cases hOkAt
      have hMono : ∀ m, (board' m == .empty) = true → (pos.spec.board m == .empty) = true := by
        intro m hm
        dsimp only [board'] at hm
        by_cases hmd : m == dst
        · simp [hmd] at hm
        · simpa [hmd] using hm
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hRev
        unfold Spec.isKingAttacked
        rw [List.any_eq_true]
        refine ⟨ok, Square.mem_allSquares ok, ?_⟩
        rw [Bool.and_eq_true, beq_iff_eq]
        refine ⟨by simp [hOkNeDst, hOkAt], ?_⟩
        unfold Spec.isSquareAttackedBy
        rw [List.any_eq_true]
        refine ⟨dst, Square.mem_allSquares dst, ?_⟩
        simp only [beq_self_eq_true, ↓reduceIte, Color.opposite_opposite, Bool.true_and]
        rw [attacks_opposite_symm pos.spec.board pos.turn.opposite kind ok dst,
            Color.opposite_opposite] at hRev
        rw [attacks_eq_power_and_clear] at hRev ⊢
        simp only [Bool.and_eq_true, List.all_eq_true] at hRev ⊢
        refine ⟨hRev.1, ?_⟩
        intro m hm
        cases hbm : betweenPred dst ok m
        · simp
        · simp only [Bool.not_true, Bool.false_or]
          have hmOrig := hRev.2 m hm
          rw [hbm, Bool.not_true, Bool.false_or] at hmOrig
          have hmNeDst : m ≠ dst := (ne_endpoints_of_betweenPred hbm).1
          simp [hmNeDst, beq_iff_eq.mp hmOrig]
      · intro hCheck
        unfold Spec.isKingAttacked at hCheck
        rw [List.any_eq_true] at hCheck
        rcases hCheck with ⟨ksq, _, hksq⟩
        rw [Bool.and_eq_true, beq_iff_eq] at hksq
        rcases hksq with ⟨hksqCell, hSqAtt⟩
        have hksqNeDst : ksq ≠ dst := by
          intro heq; subst ksq
          simp only [beq_self_eq_true, ↓reduceIte, Cell.piece.injEq] at hksqCell
          exact color_ne_opposite pos.turn hksqCell.1
        have hksqOrig : pos.spec.board ksq = .piece pos.turn.opposite .king := by
          simpa [hksqNeDst] using hksqCell
        have hksqEq : ksq = ok := hValid.oppKingUnique ksq ok hksqOrig hOkAt
        subst ksq
        unfold Spec.isSquareAttackedBy at hSqAtt
        rw [List.any_eq_true] at hSqAtt
        rcases hSqAtt with ⟨a, _, haAtt⟩
        by_cases haDst : a = dst
        · subst a
          simp only [beq_self_eq_true, ↓reduceIte, Color.opposite_opposite, Bool.true_and] at haAtt
          have hPre := attacks_mono_empty hMono haAtt
          rwa [attacks_opposite_symm, Color.opposite_opposite]
        · have haOrig : (if a == dst then Cell.piece pos.turn kind else pos.spec.board a) =
              pos.spec.board a := by simp [haDst]
          dsimp only at haAtt
          rw [haOrig] at haAtt
          cases hCellA : pos.spec.board a with
          | empty => simp [hCellA] at haAtt
          | stone => simp [hCellA] at haAtt
          | piece ca ka =>
              rw [hCellA] at haAtt
              dsimp only at haAtt
              rw [Bool.and_eq_true] at haAtt
              rcases haAtt with ⟨hca, hRay⟩
              rw [Color.opposite_opposite, beq_iff_eq] at hca
              subst ca
              have hPre := attacks_mono_empty hMono hRay
              rw [no_pre_attack_opp_king hValid hOkAt hCellA] at hPre
              contradiction

theorem does_move_check_opponent_eq {pos : PositionAux} (hValid : Spec.ValidEvasionPos pos.spec)
    {src dst : Square} {k fk : Kind}
    (hSrc : pos.spec.board src = .piece pos.turn k)
    (hMove : Spec.attacks pos.spec.board pos.turn k src dst = true) :
    Generated.does_move_check_opponent pos pos.turn src fk dst =
      Spec.isKingAttacked (moveTurnBoard pos.spec.board pos.turn src dst fk) pos.turn.opposite := by
  let board' := moveTurnBoard pos.spec.board pos.turn src dst fk
  have hSrcNeDst : src ≠ dst := by
    intro heq; subst src; rw [attacks_irreflexive] at hMove; contradiction
  unfold Generated.does_move_check_opponent
  dsimp only
  cases hKp : pos.king_pos pos.turn.opposite with
  | none =>
      dsimp only
      have hNoOk := (king_pos_none_iff_of_unique hValid.oppKingUnique).mp hKp
      symm
      apply Bool.eq_false_iff.mpr
      intro hCheck
      unfold Spec.isKingAttacked at hCheck
      rw [List.any_eq_true] at hCheck
      rcases hCheck with ⟨ksq, _, hksq⟩
      rw [Bool.and_eq_true, beq_iff_eq] at hksq
      unfold moveTurnBoard at hksq
      by_cases hd : ksq == dst
      · simp only [hd, ↓reduceIte, Cell.piece.injEq] at hksq
        exact color_ne_opposite pos.turn hksq.1.1
      · by_cases hs : ksq == src
        · simp [hd, hs] at hksq
        · simp only [hd, hs, Bool.false_eq_true, ↓reduceIte] at hksq
          exact hNoOk ksq hksq.1
  | some ok =>
      have hOkAt : pos.spec.board ok = .piece pos.turn.opposite .king :=
        (king_pos_some_iff_of_unique hValid.oppKingUnique ok).mp hKp
      have hPreNoSrc := no_pre_attack_opp_king hValid hOkAt hSrc
      have hDstNeOk : dst ≠ ok := by
        intro heq; rw [heq] at hMove; rw [hPreNoSrc] at hMove; contradiction
      have hSrcNeOk : src ≠ ok := by
        intro heq; rw [heq, hOkAt] at hSrc
        exact color_ne_opposite pos.turn (Cell.piece.inj hSrc).1.symm
      have hBoard'Ok : ∀ ksq, board' ksq = .piece pos.turn.opposite .king ↔ ksq = ok := by
        intro ksq
        dsimp only [board']
        unfold moveTurnBoard
        constructor
        · intro hk
          by_cases hd : ksq == dst
          · simp only [hd, ↓reduceIte, Cell.piece.injEq] at hk
            exact False.elim (color_ne_opposite pos.turn hk.1)
          · by_cases hs : ksq == src
            · simp [hd, hs] at hk
            · simp only [hd, hs, Bool.false_eq_true, ↓reduceIte] at hk
              exact hValid.oppKingUnique ksq ok hk hOkAt
        · rintro rfl
          simp [Ne.symm hDstNeOk, Ne.symm hSrcNeOk, hOkAt]
      let occ_after := (pos.occupied_bb.without src).withSq dst
      let turn_other := ((pos.color_bb pos.turn).without src).without dst
      have hOccEq : ∀ m, (occBoard occ_after m == .empty) = (board' m == .empty) := by
        intro m
        dsimp only [occ_after, board']
        unfold occBoard moveTurnBoard
        by_cases hd : m == dst
        · simp only [BitBoard.contains_withSq, hd, Bool.or_true, ↓reduceIte]; rfl
        · by_cases hs : m == src
          · simp only [BitBoard.contains_withSq, BitBoard.contains_without, hd, hs, Bool.or_false,
              Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          · simp only [BitBoard.contains_withSq, BitBoard.contains_without, contains_occupied_bb,
              hd, hs, Bool.or_false, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
            cases pos.spec.board m <;> rfl
      have hDirectEq : (reachable_core occ_after pos.turn.opposite ok fk).contains dst =
          Spec.attacks board' pos.turn fk dst ok := by
        rw [contains_reachable_core, attacks_congr hOccEq,
            attacks_opposite_symm board' pos.turn.opposite fk ok dst, Color.opposite_opposite]
      have hTurnOtherPiece : ∀ a ak, a ≠ dst →
          (board' a = .piece pos.turn ak ↔
            (turn_other.contains a = true ∧ pos.spec.board a = .piece pos.turn ak)) := by
        intro a ak had
        dsimp only [board', turn_other]
        unfold moveTurnBoard
        constructor
        · intro hba
          simp only [beq_false_of_ne had, Bool.false_eq_true, ↓reduceIte] at hba
          by_cases has : a == src
          · simp [has] at hba
          · simp only [has, Bool.false_eq_true, ↓reduceIte] at hba
            refine ⟨?_, hba⟩
            rw [BitBoard.contains_without, BitBoard.contains_without]
            simp only [beq_false_of_ne had, has, Bool.not_false, Bool.and_true]
            exact (contains_color_bb_iff_piece pos pos.turn a).mpr ⟨ak, hba⟩
        · rintro ⟨hto, hpa⟩
          simp only [BitBoard.contains_without, Bool.and_eq_true, Bool.not_eq_true'] at hto
          simp [beq_false_of_ne had, hto.1.2, hpa]
      have hIfOr : ∀ b c : Bool, (if b then true else c) = (b || c) := by
        intro b c; cases b <;> rfl
      dsimp only
      rw [hIfOr]
      change ((reachable_core occ_after pos.turn.opposite ok fk).contains dst ||
        ((!(((lance_reachable occ_after pos.turn.opposite ok &&& pos.kind_bb .lance) &&& turn_other).isEmpty) ||
          !(((bishop_reachable occ_after ok &&& pos.bishopish) &&& turn_other).isEmpty)) ||
         !(((rook_reachable occ_after ok &&& pos.rookish) &&& turn_other).isEmpty))) =
        Spec.isKingAttacked board' pos.turn.opposite
      rw [hDirectEq]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff,
        BitBoard.contains_and, Bool.and_eq_true]
      constructor
      · intro hHit
        unfold Spec.isKingAttacked
        rw [List.any_eq_true]
        refine ⟨ok, Square.mem_allSquares ok, ?_⟩
        rw [Bool.and_eq_true, beq_iff_eq]
        refine ⟨(hBoard'Ok ok).mpr rfl, ?_⟩
        unfold Spec.isSquareAttackedBy
        rw [List.any_eq_true]
        rcases hHit with hDir | ((⟨a, ⟨hl, hk⟩, hto⟩ | ⟨a, ⟨hb, hbi⟩, hto⟩) | ⟨a, ⟨hr, hri⟩, hto⟩)
        · refine ⟨dst, Square.mem_allSquares dst, ?_⟩
          have hDstAfter : board' dst = .piece pos.turn fk := by
            dsimp only [board']; unfold moveTurnBoard; simp
          rw [hDstAfter]
          simp only [Color.opposite_opposite, beq_self_eq_true, Bool.true_and]
          exact hDir
        · have had : a ≠ dst := by
            intro heq; subst a; dsimp only [turn_other] at hto; simp at hto
          have hColA : (pos.color_bb pos.turn).contains a = true := by
            dsimp only [turn_other] at hto
            simp only [BitBoard.contains_without, Bool.and_eq_true] at hto; exact hto.1.1
          rcases (contains_color_bb_iff_piece pos pos.turn a).mp hColA with ⟨ak, hpa⟩
          rw [contains_kind_bb, beq_iff_eq, hpa] at hk
          simp only [Cell.kind?, Option.some.injEq] at hk
          subst hk
          unfold lance_reachable at hl
          rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq,
              attacks_opposite_symm board' pos.turn.opposite .lance ok a, Color.opposite_opposite] at hl
          refine ⟨a, Square.mem_allSquares a, ?_⟩
          rw [(hTurnOtherPiece a .lance had).mpr ⟨hto, hpa⟩]
          simp only [Color.opposite_opposite, beq_self_eq_true, Bool.true_and]
          exact hl
        · have had : a ≠ dst := by
            intro heq; subst a; dsimp only [turn_other] at hto; simp at hto
          have hColA : (pos.color_bb pos.turn).contains a = true := by
            dsimp only [turn_other] at hto
            simp only [BitBoard.contains_without, Bool.and_eq_true] at hto; exact hto.1.1
          rcases (contains_color_bb_iff_piece pos pos.turn a).mp hColA with ⟨ak, hpa⟩
          simp only [PositionAux.bishopish, BitBoard.contains_buildFromPred, hpa, Cell.kind?] at hbi
          unfold bishop_reachable at hb
          rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq] at hb
          refine ⟨a, Square.mem_allSquares a, ?_⟩
          rw [(hTurnOtherPiece a ak had).mpr ⟨hto, hpa⟩]
          simp only [Color.opposite_opposite, beq_self_eq_true, Bool.true_and]
          rw [attacks_opposite_symm board' pos.turn ak a ok]
          have hkCases : ak = .bishop ∨ ak = .proBishop := by
            cases ak <;> simp [PositionAux.isBishopishKind] at hbi ⊢
          rcases hkCases with rfl | rfl
          · rwa [bishop_attacks_color_indep]
          · rw [proBishop_attacks_eq, bishop_attacks_color_indep, hb, Bool.true_or]
        · have had : a ≠ dst := by
            intro heq; subst a; dsimp only [turn_other] at hto; simp at hto
          have hColA : (pos.color_bb pos.turn).contains a = true := by
            dsimp only [turn_other] at hto
            simp only [BitBoard.contains_without, Bool.and_eq_true] at hto; exact hto.1.1
          rcases (contains_color_bb_iff_piece pos pos.turn a).mp hColA with ⟨ak, hpa⟩
          simp only [PositionAux.rookish, BitBoard.contains_buildFromPred, hpa, Cell.kind?] at hri
          unfold rook_reachable at hr
          rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq] at hr
          refine ⟨a, Square.mem_allSquares a, ?_⟩
          rw [(hTurnOtherPiece a ak had).mpr ⟨hto, hpa⟩]
          simp only [Color.opposite_opposite, beq_self_eq_true, Bool.true_and]
          rw [attacks_opposite_symm board' pos.turn ak a ok]
          have hkCases : ak = .rook ∨ ak = .proRook := by
            cases ak <;> simp [PositionAux.isRookishKind] at hri ⊢
          rcases hkCases with rfl | rfl
          · rwa [rook_attacks_color_indep]
          · rw [proRook_attacks_eq, rook_attacks_color_indep, hr, Bool.true_or]
      · intro hCheck
        unfold Spec.isKingAttacked at hCheck
        rw [List.any_eq_true] at hCheck
        rcases hCheck with ⟨ksq, _, hksq⟩
        rw [Bool.and_eq_true, beq_iff_eq] at hksq
        have hksqEq : ksq = ok := (hBoard'Ok ksq).mp hksq.1
        subst ksq
        have hSqAtt := hksq.2
        unfold Spec.isSquareAttackedBy at hSqAtt
        rw [List.any_eq_true] at hSqAtt
        rcases hSqAtt with ⟨a, _, haAtt⟩
        by_cases haDst : a = dst
        · subst a
          left
          have hDstAfter : board' dst = .piece pos.turn fk := by
            dsimp only [board']; unfold moveTurnBoard; simp
          rw [hDstAfter] at haAtt
          simpa [Color.opposite_opposite] using haAtt
        · right
          cases hba : board' a with
          | empty => simp [hba] at haAtt
          | stone => simp [hba] at haAtt
          | piece ca ak =>
              rw [hba] at haAtt
              simp only [Color.opposite_opposite, Bool.and_eq_true, beq_iff_eq] at haAtt
              rcases haAtt with ⟨rfl, hAttAfter⟩
              have ⟨hto, hpa⟩ := (hTurnOtherPiece a ak haDst).mp hba
              have hNoPre := no_pre_attack_opp_king hValid hOkAt hpa
              have hNoPreRev : Spec.attacks pos.spec.board pos.turn.opposite ak ok a = false := by
                rwa [attacks_opposite_symm, Color.opposite_opposite]
              have hAttRev : Spec.attacks board' pos.turn.opposite ak ok a = true := by
                rwa [attacks_opposite_symm] at hAttAfter
              by_cases hLine : ak.isLinePiece = true
              · cases ak with
                | lance =>
                    left; left
                    have hl : (lance_reachable occ_after pos.turn.opposite ok).contains a = true := by
                      unfold lance_reachable
                      rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq]
                      exact hAttRev
                    exact ⟨a, ⟨hl, by simp [hpa, Cell.kind?]⟩, hto⟩
                | bishop =>
                    left; right
                    have hb : (bishop_reachable occ_after ok).contains a = true := by
                      unfold bishop_reachable
                      rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq]
                      rwa [← bishop_attacks_color_indep board' pos.turn.opposite]
                    exact ⟨a, ⟨hb, by simp [PositionAux.bishopish, hpa, Cell.kind?, PositionAux.isBishopishKind]⟩, hto⟩
                | proBishop =>
                    left; right
                    have hNotKp : (king_power ok).contains a = false := by
                      rw [proBishop_attacks_eq] at hNoPreRev
                      cases hk : (king_power ok).contains a
                      · rfl
                      · simp [hk] at hNoPreRev
                    rw [proBishop_attacks_eq, hNotKp, Bool.or_false] at hAttRev
                    have hb : (bishop_reachable occ_after ok).contains a = true := by
                      unfold bishop_reachable
                      rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq]
                      rwa [← bishop_attacks_color_indep board' pos.turn.opposite]
                    exact ⟨a, ⟨hb, by simp [PositionAux.bishopish, hpa, Cell.kind?, PositionAux.isBishopishKind]⟩, hto⟩
                | rook =>
                    right
                    have hr : (rook_reachable occ_after ok).contains a = true := by
                      unfold rook_reachable
                      rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq]
                      rwa [← rook_attacks_color_indep board' pos.turn.opposite]
                    exact ⟨a, ⟨hr, by simp [PositionAux.rookish, hpa, Cell.kind?, PositionAux.isRookishKind]⟩, hto⟩
                | proRook =>
                    right
                    have hNotKp : (king_power ok).contains a = false := by
                      rw [proRook_attacks_eq] at hNoPreRev
                      cases hk : (king_power ok).contains a
                      · rfl
                      · simp [hk] at hNoPreRev
                    rw [proRook_attacks_eq, hNotKp, Bool.or_false] at hAttRev
                    have hr : (rook_reachable occ_after ok).contains a = true := by
                      unfold rook_reachable
                      rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq]
                      rwa [← rook_attacks_color_indep board' pos.turn.opposite]
                    exact ⟨a, ⟨hr, by simp [PositionAux.rookish, hpa, Cell.kind?, PositionAux.isRookishKind]⟩, hto⟩
                | _ => simp [Kind.isLinePiece] at hLine
              · exfalso
                have hNonLine : ak.isLinePiece = false := Bool.eq_false_iff.mpr hLine
                rw [attacks_non_line_eq_power _ pos.turn ak hNonLine] at hAttAfter
                rw [attacks_non_line_eq_power _ pos.turn ak hNonLine] at hNoPre
                rw [hNoPre] at hAttAfter
                contradiction

-- ============================================================================
-- 3. Ray Disjointness & Exact Characterization of `Spec.IsLegalEvasion`
-- ============================================================================

private theorem attacks_clear_between {board : Square → Cell} {c : Color} {k : Kind}
    {src dst m : Square} (hAtt : Spec.attacks board c k src dst = true)
    (hBet : betweenPred dst src m = true) :
    board m = .empty := by
  rw [attacks_eq_power_and_clear, Bool.and_eq_true, List.all_eq_true] at hAtt
  have hm := hAtt.2 m (Square.mem_allSquares m)
  rw [betweenPred_symm, hBet] at hm
  simpa using hm

theorem distinct_attackers_disjoint_intercept {board : Square → Cell}
    {tk a1 a2 dst : Square} {opp : Color} {k1 k2 : Kind}
    (hne : a1 ≠ a2)
    (hOcc1 : (board a1 == .empty) = false)
    (hOcc2 : (board a2 == .empty) = false)
    (hAtt1 : Spec.attacks board opp k1 a1 tk = true)
    (hAtt2 : Spec.attacks board opp k2 a2 tk = true) :
    ¬((dst = a1 ∨ betweenPred tk a1 dst = true) ∧
      (dst = a2 ∨ betweenPred tk a2 dst = true)) := by
  rintro ⟨h1, h2⟩
  have hNotBet12 : betweenPred tk a1 a2 = false := by
    cases hb : betweenPred tk a1 a2
    · rfl
    · exfalso
      have he := attacks_clear_between hAtt1 hb
      simp [he] at hOcc2
  have hNotBet21 : betweenPred tk a2 a1 = false := by
    cases hb : betweenPred tk a2 a1
    · rfl
    · exfalso
      have he := attacks_clear_between hAtt2 hb
      simp [he] at hOcc1
  rcases h1 with rfl | hBet1
  · rcases h2 with rfl | hBet2
    · exact hne rfl
    · rw [hNotBet21] at hBet2; contradiction
  · rcases h2 with rfl | hBet2
    · rw [hNotBet12] at hBet1; contradiction
    · have htkNeA1 : tk ≠ a1 := fun h => by subst h; simp [betweenPred] at hBet1
      have htkNeA2 : tk ≠ a2 := fun h => by subst h; simp [betweenPred] at hBet2
      have hAl1 : a1.colInt - tk.colInt = 0 ∨ a1.rowInt - tk.rowInt = 0 ∨
                  (a1.colInt - tk.colInt).natAbs = (a1.rowInt - tk.rowInt).natAbs := by
        unfold betweenPred at hBet1
        simp only [beq_false_of_ne htkNeA1, Bool.false_eq_true, ↓reduceIte] at hBet1
        cases hL : (a1.colInt - tk.colInt == 0 || a1.rowInt - tk.rowInt == 0 ||
            (a1.colInt - tk.colInt).natAbs == (a1.rowInt - tk.rowInt).natAbs)
        · simp [hL] at hBet1
        · simp only [Bool.or_eq_true, beq_iff_eq] at hL; omega
      have hAl2 : a2.colInt - tk.colInt = 0 ∨ a2.rowInt - tk.rowInt = 0 ∨
                  (a2.colInt - tk.colInt).natAbs = (a2.rowInt - tk.rowInt).natAbs := by
        unfold betweenPred at hBet2
        simp only [beq_false_of_ne htkNeA2, Bool.false_eq_true, ↓reduceIte] at hBet2
        cases hL : (a2.colInt - tk.colInt == 0 || a2.rowInt - tk.rowInt == 0 ||
            (a2.colInt - tk.colInt).natAbs == (a2.rowInt - tk.rowInt).natAbs)
        · simp [hL] at hBet2
        · simp only [Bool.or_eq_true, beq_iff_eq] at hL; omega
      rcases aligned_unit_step htkNeA1 hAl1 with ⟨sc1, sr1, d1, hUnit1, hd1, hCol1, hRow1⟩
      rcases aligned_unit_step htkNeA2 hAl2 with ⟨sc2, sr2, d2, hUnit2, hd2, hCol2, hRow2⟩
      have hRayEq : BitBoard.rayFrom tk a1 = BitBoard.rayFrom tk a2 :=
        (rayFrom_eq_of_betweenPred hBet1).1.symm.trans (rayFrom_eq_of_betweenPred hBet2).1
      have ha2InRay2 : (BitBoard.rayFrom tk a2).contains a2 = true :=
        (rayFrom_contains_iff_step tk a2 a2 sc2 sr2 d2 hUnit2 hd2 hCol2 hRow2).mpr
          ⟨d2, hd2, by omega, by omega⟩
      rw [← hRayEq] at ha2InRay2
      rw [rayFrom_contains_iff_step tk a1 a2 sc1 sr1 d1 hUnit1 hd1 hCol1 hRow1] at ha2InRay2
      rcases ha2InRay2 with ⟨k2, hk2, ha2c, ha2r⟩
      by_cases hlt : k2 < d1
      · have hb12 : betweenPred tk a1 a2 = true :=
          (betweenPred_eq_true_iff_step tk a1 a2 sc1 sr1 d1 hUnit1 hd1 hCol1 hRow1).mpr
            ⟨k2, hk2, hlt, ha2c, ha2r⟩
        rw [hNotBet12] at hb12; contradiction
      · by_cases heq : k2 = d1
        · subst heq
          exact hne (eq_of_colInt_rowInt_eq (by omega) (by omega))
        · have hgt : d1 < k2 := by omega
          have hb21 : betweenPred tk a2 a1 = true :=
            (betweenPred_eq_true_iff_step tk a2 a1 sc1 sr1 k2 hUnit1 hk2
              (by omega) (by omega)).mpr
              ⟨d1, hd1, hgt, by omega, by omega⟩
          rw [hNotBet21] at hb21; contradiction

private theorem linePiece_of_attacks_and_between {board : Square → Cell}
    {kingColor : Color} {k : Kind} {tk attSq dst : Square}
    (hAtt : Spec.attacks board kingColor.opposite k attSq tk = true)
    (hBet : betweenPred tk attSq dst = true) :
    k.isLinePiece = true := by
  rw [attacks_opposite_symm, Color.opposite_opposite, attacks_eq_power_and_clear,
      Bool.and_eq_true] at hAtt
  exact (line_piece_power_of_between kingColor k tk attSq dst hAtt.1 hBet).1

private theorem isLegalEvasion_iff_exists_board (p : Spec.SpecPos)
    (shouldReturnCheck : Bool) (m : Movement) :
    Spec.IsLegalEvasion p shouldReturnCheck m ↔
      ∃ board',
        Spec.applyTurnMove p m = some board' ∧
        Spec.isKingAttacked board' p.turn = false ∧
        ((!shouldReturnCheck) || Spec.isKingAttacked board' p.turn.opposite) = true := by
  unfold Spec.IsLegalEvasion Spec.isLegalEvasionB
  cases h : Spec.applyTurnMove p m with
  | none => simp
  | some b =>
      simp only [Option.some.injEq, exists_eq_left', Bool.and_eq_true, Bool.not_eq_true']

private theorem applyTurnMove_drop_eq_some_iff (p : Spec.SpecPos) (dst : Square) (k : Kind)
    (board' : Square → Cell) :
    Spec.applyTurnMove p (.drop dst k) = some board' ↔
      (k.isHandKind = true ∧
       Spec.hasHand p p.turn k = true ∧
       p.board dst = .empty ∧
       Spec.isMovableDest p.turn dst k = true ∧
       ¬(k = .pawn ∧ Spec.colHasPawn p.board p.turn dst.col = true) ∧
       board' = (fun sq => if sq == dst then .piece p.turn k else p.board sq)) := by
  unfold Spec.applyTurnMove
  dsimp only
  constructor
  · intro h
    cases hk : k.isHandKind
    · rw [hk] at h; simp at h
    · cases hh : Spec.hasHand p p.turn k
      · rw [hk, hh] at h; simp at h
      · by_cases he : p.board dst = .empty
        · cases hm : Spec.isMovableDest p.turn dst k
          · rw [hk, hh, he, hm] at h; simp at h
          · by_cases hn : (k == .pawn && Spec.colHasPawn p.board p.turn dst.col) = true
            · rw [hk, hh, he, hm, hn] at h; simp at h
            · have hnF : (k == .pawn && Spec.colHasPawn p.board p.turn dst.col) = false :=
                Bool.eq_false_iff.mpr hn
              rw [hk, hh, he, hm, hnF] at h
              simp only [Bool.not_true, Bool.or_self, bne_self_eq_false, Bool.false_eq_true,
                ↓reduceIte, Option.some.injEq] at h
              refine ⟨rfl, rfl, he, rfl, ?_, h.symm⟩
              rintro ⟨rfl, hc⟩
              simp [hc] at hnF
        · have hne : (p.board dst != .empty) = true := bne_iff_ne.mpr he
          rw [hk, hh, hne] at h; simp at h
  · rintro ⟨hk, hh, he, hm, hnotNifu, rfl⟩
    have hnF : (k == .pawn && Spec.colHasPawn p.board p.turn dst.col) = false := by
      apply Bool.eq_false_iff.mpr
      intro hn
      rw [Bool.and_eq_true, beq_iff_eq] at hn
      exact hnotNifu hn
    rw [hk, hh, he, hm, hnF]
    simp

private theorem applyTurnMove_move_eq_some_iff (p : Spec.SpecPos) (src dst : Square)
    (promote : Bool) (board' : Square → Cell) :
    Spec.applyTurnMove p (.move src dst promote) = some board' ↔
      ∃ k fk,
        p.board src = .piece p.turn k ∧
        (match p.board dst with
         | .empty => true
         | .piece cd _ => cd == p.turn.opposite
         | .stone => false) = true ∧
        Spec.attacks p.board p.turn k src dst = true ∧
        ((promote = false ∧ fk = k ∧ Spec.isMovableDest p.turn dst k = true) ∨
         (promote = true ∧ k.promote = some fk ∧
          (Spec.isPromotableSq p.turn src = true ∨ Spec.isPromotableSq p.turn dst = true))) ∧
        board' = moveTurnBoard p.board p.turn src dst fk := by
  unfold Spec.applyTurnMove
  dsimp only
  have hRest : ∀ k,
      (if !Spec.attacks p.board p.turn k src dst then none
       else if promote then
         match k.promote with
         | some pk =>
             if Spec.isPromotableSq p.turn src || Spec.isPromotableSq p.turn dst then
               some (fun sq => if sq == dst then .piece p.turn pk else if sq == src then .empty else p.board sq)
             else none
         | none => none
       else if !Spec.isMovableDest p.turn dst k then none
       else some (fun sq => if sq == dst then .piece p.turn k else if sq == src then .empty else p.board sq)) = some board' ↔
      ∃ fk,
        Spec.attacks p.board p.turn k src dst = true ∧
        ((promote = false ∧ fk = k ∧ Spec.isMovableDest p.turn dst k = true) ∨
         (promote = true ∧ k.promote = some fk ∧
          (Spec.isPromotableSq p.turn src = true ∨ Spec.isPromotableSq p.turn dst = true))) ∧
        board' = moveTurnBoard p.board p.turn src dst fk := by
    intro k
    constructor
    · intro h
      cases hAtt : Spec.attacks p.board p.turn k src dst
      · rw [hAtt] at h; simp at h
      · rw [hAtt] at h
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases promote
        · cases hMov : Spec.isMovableDest p.turn dst k
          · rw [hMov] at h; simp at h
          · rw [hMov] at h
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            exact ⟨k, rfl, Or.inl ⟨rfl, rfl, rfl⟩, h.symm⟩
        · simp only [↓reduceIte] at h
          cases hProm : k.promote with
          | none => rw [hProm] at h; contradiction
          | some fk =>
              rw [hProm] at h
              cases hZone : (Spec.isPromotableSq p.turn src || Spec.isPromotableSq p.turn dst)
              · rw [hZone] at h; simp at h
              · rw [hZone] at h
                simp only [↓reduceIte, Option.some.injEq] at h
                rw [Bool.or_eq_true] at hZone
                exact ⟨fk, rfl, Or.inr ⟨rfl, rfl, hZone⟩, h.symm⟩
    · rintro ⟨fk, hAtt, hPromCases, rfl⟩
      rw [hAtt]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases hPromCases with ⟨rfl, rfl, hMov⟩ | ⟨rfl, hProm, hZone⟩
      · rw [hMov]; rfl
      · have hZoneB : (Spec.isPromotableSq p.turn src || Spec.isPromotableSq p.turn dst) = true := by
          rw [Bool.or_eq_true]; exact hZone
        rw [hProm, hZoneB]; rfl
  constructor
  · intro h
    cases hSrc : p.board src with
    | empty => rw [hSrc] at h; contradiction
    | stone => rw [hSrc] at h; contradiction
    | piece cs k =>
        rw [hSrc] at h
        dsimp only at h
        by_cases hcs : cs = p.turn
        · subst hcs
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
          cases hd : p.board dst with
          | empty =>
              rw [hd] at h
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              rcases (hRest k).mp h with ⟨fk, hAtt, hPromCases, hb⟩
              exact ⟨k, fk, rfl, rfl, hAtt, hPromCases, hb⟩
          | stone =>
              rw [hd] at h; simp at h
          | piece cd kd =>
              simp only [hd] at h ⊢
              cases hcd : (cd == p.turn.opposite)
              · simp [hcd] at h
              · simp only [hcd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                rcases (hRest k).mp h with ⟨fk, hAtt, hPromCases, hb⟩
                exact ⟨k, fk, rfl, rfl, hAtt, hPromCases, hb⟩
        · have hbne : (cs != p.turn) = true := bne_iff_ne.mpr hcs
          simp [hbne] at h
  · rintro ⟨k, fk, hSrc, hDstOk, hAtt, hPromCases, hb⟩
    rw [hSrc]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases hd : p.board dst with
    | empty =>
        exact (hRest k).mpr ⟨fk, hAtt, hPromCases, hb⟩
    | stone =>
        rw [hd] at hDstOk; contradiction
    | piece cd kd =>
        rw [hd] at hDstOk
        dsimp only at hDstOk
        simp only [hDstOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact (hRest k).mpr ⟨fk, hAtt, hPromCases, hb⟩

theorem drop_isLegalEvasion_iff {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    {att : Attacker}
    (hAtt : ValidAttacker pos.spec.board pos.turn pos.must_turn_king_pos att)
    (shouldReturnCheck : Bool) (dst : Square) (kind : Kind) :
    Spec.IsLegalEvasion pos.spec shouldReturnCheck (.drop dst kind) ↔
      (att.has_double_check = false ∧
       att.kind.isLinePiece = true ∧
       betweenPred pos.must_turn_king_pos att.pos dst = true ∧
       kind.isHandKind = true ∧
       Spec.hasHand pos.spec pos.turn kind = true ∧
       ¬(kind = .pawn ∧ Spec.colHasPawn pos.spec.board pos.turn dst.col = true) ∧
       Spec.isMovableDest pos.turn dst kind = true ∧
       ((!shouldReturnCheck) || (Generated.drop_check_mask pos pos.turn kind).contains dst) = true) := by
  have ⟨hTkAt, hTkUniq, _⟩ := must_turn_king_pos_spec hValid
  let boardDrop : Square → Cell := fun sq => if sq == dst then .piece pos.turn kind else pos.spec.board sq
  have hDropKingSafeIff : pos.spec.board dst = .empty → kind.isHandKind = true →
      (Spec.isKingAttacked boardDrop pos.turn = false ↔
        (att.has_double_check = false ∧
         att.kind.isLinePiece = true ∧
         betweenPred pos.must_turn_king_pos att.pos dst = true)) := by
    intro hEmpty hkHand
    have hkNeKing : kind ≠ .king := by
      intro hk; subst hk; simp [Kind.isHandKind] at hkHand
    have hTkNeDst : pos.must_turn_king_pos ≠ dst := by
      intro heq; rw [heq, hEmpty] at hTkAt; cases hTkAt
    have hBoard'Tk : ∀ ksq, boardDrop ksq = .piece pos.turn .king ↔ ksq = pos.must_turn_king_pos := by
      intro ksq
      dsimp only [boardDrop]
      constructor
      · intro hk
        by_cases hd : ksq == dst
        · simp only [hd, ↓reduceIte, Cell.piece.injEq] at hk
          exact False.elim (hkNeKing hk.2)
        · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hk
          exact (hTkUniq ksq).mp hk
      · rintro rfl
        simp [hTkNeDst, hTkAt]
    have hEnemyAfterClean : ∀ a ka,
        Spec.attacks boardDrop pos.turn.opposite ka a pos.must_turn_king_pos =
          (Spec.attacks pos.spec.board pos.turn.opposite ka a pos.must_turn_king_pos &&
            !betweenPred pos.must_turn_king_pos a dst) := by
      intro a ka
      rw [attacks_eq_power_and_clear, attacks_eq_power_and_clear]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      constructor
      · rintro ⟨hPow, hAll⟩
        refine ⟨⟨hPow, ?_⟩, ?_⟩
        · intro m hm
          rcases hAll m hm with hnb | hem
          · left; exact hnb
          · right
            dsimp only [boardDrop] at hem
            by_cases hmd : m == dst
            · simp [hmd] at hem
            · simpa [hmd] using hem
        · cases hbd : betweenPred pos.must_turn_king_pos a dst
          · rfl
          · exfalso
            rcases hAll dst (Square.mem_allSquares dst) with hnb | hem
            · rw [betweenPred_symm, hbd] at hnb; contradiction
            · dsimp only [boardDrop] at hem; simp at hem
      · rintro ⟨⟨hPow, hAll⟩, hNotBet⟩
        refine ⟨hPow, ?_⟩
        intro m hm
        cases hbm : betweenPred a pos.must_turn_king_pos m
        · left; rfl
        · right
          have hmNeDst : m ≠ dst := by
            intro heq; subst m
            rw [betweenPred_symm, hNotBet] at hbm; contradiction
          rcases hAll m hm with hnb | hem
          · rw [hbm] at hnb; contradiction
          · dsimp only [boardDrop]; simp [hmNeDst, hem]
    constructor
    · intro hSafe
      have hMustBlock : ∀ a ka, pos.spec.board a = .piece pos.turn.opposite ka →
          Spec.attacks pos.spec.board pos.turn.opposite ka a pos.must_turn_king_pos = true →
          betweenPred pos.must_turn_king_pos a dst = true := by
        intro a ka hpa hAttA
        cases hbd : betweenPred pos.must_turn_king_pos a dst
        · exfalso
          have haNeDst : a ≠ dst := by
            intro heq; rw [heq, hEmpty] at hpa; cases hpa
          have hCheck : Spec.isKingAttacked boardDrop pos.turn = true := by
            unfold Spec.isKingAttacked
            rw [List.any_eq_true]
            refine ⟨pos.must_turn_king_pos, Square.mem_allSquares _, ?_⟩
            rw [Bool.and_eq_true, beq_iff_eq]
            refine ⟨(hBoard'Tk _).mpr rfl, ?_⟩
            unfold Spec.isSquareAttackedBy
            rw [List.any_eq_true]
            refine ⟨a, Square.mem_allSquares a, ?_⟩
            have haAfter : boardDrop a = .piece pos.turn.opposite ka := by
              dsimp only [boardDrop]; simp [haNeDst, hpa]
            rw [haAfter]
            simp only [beq_self_eq_true, Bool.true_and]
            rw [hEnemyAfterClean, hAttA, hbd]
            rfl
          rw [hSafe] at hCheck; contradiction
        · rfl
      have hBet1 : betweenPred pos.must_turn_king_pos att.pos dst = true :=
        hMustBlock att.pos att.kind hAtt.firstPiece hAtt.firstAttacks
      have hLine1 : att.kind.isLinePiece = true :=
        linePiece_of_attacks_and_between hAtt.firstAttacks hBet1
      have hNoDc : att.has_double_check = false := by
        unfold Attacker.has_double_check
        cases hdc : att.double_check with
        | none => rfl
        | some pk =>
            exfalso
            rcases pk with ⟨pos2, kind2⟩
            have hSec := hAtt.secondSpec
            rw [hdc] at hSec
            rcases hSec with ⟨hne2, hPiece2, hAtt2⟩
            have hBet2 : betweenPred pos.must_turn_king_pos pos2 dst = true :=
              hMustBlock pos2 kind2 hPiece2 hAtt2
            exact distinct_attackers_disjoint_intercept hne2.symm
              (by simp [hAtt.firstPiece]) (by simp [hPiece2])
              hAtt.firstAttacks hAtt2
              ⟨Or.inr hBet1, Or.inr hBet2⟩
      exact ⟨hNoDc, hLine1, hBet1⟩
    · rintro ⟨hNoDc, _, hBet1⟩
      have hdcNone := double_check_eq_none_of_has_double_check_false hNoDc
      have hUniqAtt := hAtt.secondSpec
      rw [hdcNone] at hUniqAtt
      cases hCheck : Spec.isKingAttacked boardDrop pos.turn
      · rfl
      · exfalso
        unfold Spec.isKingAttacked at hCheck
        rw [List.any_eq_true] at hCheck
        rcases hCheck with ⟨ksq, _, hksq⟩
        rw [Bool.and_eq_true, beq_iff_eq] at hksq
        have hksqEq : ksq = pos.must_turn_king_pos := (hBoard'Tk ksq).mp hksq.1
        subst ksq
        have hSqAtt := hksq.2
        unfold Spec.isSquareAttackedBy at hSqAtt
        rw [List.any_eq_true] at hSqAtt
        rcases hSqAtt with ⟨a, _, haAtt⟩
        have haNeDst : a ≠ dst := by
          intro heq; subst a
          dsimp only [boardDrop] at haAtt
          simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at haAtt
          exact color_ne_opposite pos.turn haAtt.1
        have haOrig : boardDrop a = pos.spec.board a := by
          dsimp only [boardDrop]; simp [haNeDst]
        rw [haOrig] at haAtt
        cases hpa : pos.spec.board a with
        | empty => simp [hpa] at haAtt
        | stone => simp [hpa] at haAtt
        | piece ca ka =>
            rw [hpa] at haAtt
            simp only [Bool.and_eq_true, beq_iff_eq] at haAtt
            rcases haAtt with ⟨rfl, hRayAfter⟩
            rw [hEnemyAfterClean, Bool.and_eq_true, Bool.not_eq_true'] at hRayAfter
            have haEq : a = att.pos := hUniqAtt a ka hpa hRayAfter.1
            subst a
            rw [hBet1] at hRayAfter
            exact Bool.noConfusion hRayAfter.2
  rw [isLegalEvasion_iff_exists_board]
  constructor
  · rintro ⟨b', hApp, hSafe, hRet⟩
    rcases (applyTurnMove_drop_eq_some_iff pos.spec dst kind b').mp hApp with
      ⟨hkHand, hHas, hEmpty, hMov, hNotNifu, rfl⟩
    have ⟨hNoDc, hLine, hBet⟩ := (hDropKingSafeIff hEmpty hkHand).mp hSafe
    have hRetEq := does_drop_check_opponent_eq hValid dst kind hEmpty
    dsimp only [PositionAux.turn] at hRetEq ⊢
    rw [← hRetEq] at hRet
    exact ⟨hNoDc, hLine, hBet, hkHand, hHas, hNotNifu, hMov, hRet⟩
  · rintro ⟨hNoDc, hLine, hBet, hkHand, hHas, hNotNifu, hMov, hRet⟩
    have hEmpty : pos.spec.board dst = .empty := attacks_clear_between hAtt.firstAttacks hBet
    have hSafe := (hDropKingSafeIff hEmpty hkHand).mpr ⟨hNoDc, hLine, hBet⟩
    refine ⟨boardDrop, ?_, hSafe, ?_⟩
    · exact (applyTurnMove_drop_eq_some_iff pos.spec dst kind boardDrop).mpr
        ⟨hkHand, hHas, hEmpty, hMov, hNotNifu, rfl⟩
    · have hRetEq := does_drop_check_opponent_eq hValid dst kind hEmpty
      dsimp only [boardDrop, PositionAux.turn] at hRetEq hRet ⊢
      rwa [← hRetEq]

theorem king_move_isLegalEvasion_iff {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    (shouldReturnCheck : Bool) (dst : Square) (promote : Bool) :
    Spec.IsLegalEvasion pos.spec shouldReturnCheck (.move pos.must_turn_king_pos dst promote) ↔
      (promote = false ∧
       (!(pos.color_bb_and_stone pos.turn).contains dst) = true ∧
       (king_power pos.must_turn_king_pos).contains dst = true ∧
       Spec.isKingAttacked
         (moveTurnBoard pos.spec.board pos.turn pos.must_turn_king_pos dst .king) pos.turn = false ∧
       ((!shouldReturnCheck) ||
         Generated.does_move_check_opponent pos pos.turn pos.must_turn_king_pos .king dst) = true) := by
  have ⟨hTkAt, _, _⟩ := must_turn_king_pos_spec hValid
  have hDstOkEq : (match pos.spec.board dst with
      | .empty => true
      | .piece cd _ => cd == pos.spec.turn.opposite
      | .stone => false) = (!(pos.color_bb_and_stone pos.turn).contains dst) :=
    (not_contains_color_bb_and_stone pos pos.turn dst).symm
  have hAttKingEq : Spec.attacks pos.spec.board pos.spec.turn .king pos.must_turn_king_pos dst =
      (king_power pos.must_turn_king_pos).contains dst := by
    rw [attacks_non_line_eq_power _ _ .king rfl, king_power_eq_power]
  have hKingMov : Spec.isMovableDest pos.spec.turn dst .king = true := by
    cases pos.spec.turn <;> simp [Spec.isMovableDest, Spec.isBlackMovableDest]
  rw [isLegalEvasion_iff_exists_board]
  constructor
  · rintro ⟨b', hApp, hSafe, hRet⟩
    rcases (applyTurnMove_move_eq_some_iff pos.spec pos.must_turn_king_pos dst promote b').mp hApp with
      ⟨k, fk, hSrc, hDstOk, hAtt, hPromCases, rfl⟩
    have hkEq : k = .king := by
      have hTkAt' : pos.spec.board pos.must_turn_king_pos = .piece pos.spec.turn .king := hTkAt
      rw [hTkAt'] at hSrc
      exact (Cell.piece.inj hSrc).2.symm
    subst hkEq
    rcases hPromCases with ⟨rfl, rfl, _⟩ | ⟨_, hProm, _⟩
    · rw [hDstOkEq] at hDstOk
      have hKp : (king_power pos.must_turn_king_pos).contains dst = true := by
        rwa [← hAttKingEq]
      have hRetEq := does_move_check_opponent_eq (fk := .king) hValid hTkAt hAtt
      dsimp only [PositionAux.turn] at hRetEq hSafe ⊢
      rw [← hRetEq] at hRet
      exact ⟨rfl, hDstOk, hKp, hSafe, hRet⟩
    · simp [Kind.promote] at hProm
  · rintro ⟨rfl, hDstOk, hKp, hSafe, hRet⟩
    have hAtt : Spec.attacks pos.spec.board pos.spec.turn .king pos.must_turn_king_pos dst = true := by
      rwa [hAttKingEq]
    refine ⟨moveTurnBoard pos.spec.board pos.spec.turn pos.must_turn_king_pos dst .king, ?_, hSafe, ?_⟩
    · refine (applyTurnMove_move_eq_some_iff pos.spec pos.must_turn_king_pos dst false _).mpr
        ⟨.king, .king, hTkAt, ?_, hAtt, Or.inl ⟨rfl, rfl, hKingMov⟩, rfl⟩
      rwa [hDstOkEq]
    · have hRetEq := does_move_check_opponent_eq (fk := .king) hValid hTkAt hAtt
      dsimp only [PositionAux.turn] at hRetEq hRet ⊢
      rwa [← hRetEq]

private theorem non_king_move_evasion_safe_iff {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    {att : Attacker}
    (hAtt : ValidAttacker pos.spec.board pos.turn pos.must_turn_king_pos att)
    {src dst : Square} {k fk : Kind}
    (hSrc : pos.spec.board src = .piece pos.turn k)
    (hkNeKing : k ≠ .king)
    (hfkNeKing : fk ≠ .king)
    (hDstOk : (!(pos.color_bb_and_stone pos.turn).contains dst) = true)
    (hMove : Spec.attacks pos.spec.board pos.turn k src dst = true) :
    Spec.isKingAttacked (moveTurnBoard pos.spec.board pos.turn src dst fk) pos.turn = false ↔
      (att.has_double_check = false ∧
       (dst = att.pos ∨
        (att.kind.isLinePiece = true ∧ betweenPred pos.must_turn_king_pos att.pos dst = true)) ∧
       Generated.is_pin_compatible pos.must_turn_king_pos
         (Generated.compute_pinned_bb pos pos.turn pos.turn) src dst = true) := by
  let board' := moveTurnBoard pos.spec.board pos.turn src dst fk
  let pbb := Generated.compute_pinned_bb pos pos.turn pos.turn
  have ⟨hTkAt, hTkUniq, hTkKp⟩ := must_turn_king_pos_spec hValid
  have hSrcNeDst : src ≠ dst := by
    intro heq; subst src; rw [attacks_irreflexive] at hMove; contradiction
  have hTkNeSrc : pos.must_turn_king_pos ≠ src := by
    intro heq; rw [heq, hSrc] at hTkAt; exact hkNeKing (Cell.piece.inj hTkAt).2
  have hTkNeDst : pos.must_turn_king_pos ≠ dst := by
    intro heq; rw [← heq, not_contains_color_bb_and_stone, hTkAt, beq_iff_eq] at hDstOk
    exact color_ne_opposite pos.turn hDstOk
  have hBoard'Tk : ∀ ksq, board' ksq = .piece pos.turn .king ↔ ksq = pos.must_turn_king_pos := by
    intro ksq
    dsimp only [board']
    unfold moveTurnBoard
    constructor
    · intro hk
      by_cases hd : ksq == dst
      · simp [hd, hfkNeKing] at hk
      · by_cases hs : ksq == src
        · simp [hd, hs] at hk
        · simp only [hd, hs, Bool.false_eq_true, ↓reduceIte] at hk
          exact (hTkUniq ksq).mp hk
    · rintro rfl
      simp [hTkNeDst, hTkNeSrc, hTkAt]
  constructor
  · intro hSafe
    have hMustIntercept : ∀ a ka, pos.spec.board a = .piece pos.turn.opposite ka →
        Spec.attacks pos.spec.board pos.turn.opposite ka a pos.must_turn_king_pos = true →
        (dst = a ∨ betweenPred pos.must_turn_king_pos a dst = true) := by
      intro a ka hpa hAttA
      by_cases had : dst = a
      · exact Or.inl had
      · right
        cases hbd : betweenPred pos.must_turn_king_pos a dst
        · exfalso
          have haNeSrc : a ≠ src := by
            intro heq; rw [heq, hSrc] at hpa
            exact color_ne_opposite pos.turn (Cell.piece.inj hpa).1
          have hCheck : Spec.isKingAttacked board' pos.turn = true := by
            unfold Spec.isKingAttacked
            rw [List.any_eq_true]
            refine ⟨pos.must_turn_king_pos, Square.mem_allSquares _, ?_⟩
            rw [Bool.and_eq_true, beq_iff_eq]
            refine ⟨(hBoard'Tk _).mpr rfl, ?_⟩
            unfold Spec.isSquareAttackedBy
            rw [List.any_eq_true]
            refine ⟨a, Square.mem_allSquares a, ?_⟩
            have haAfter : board' a = .piece pos.turn.opposite ka := by
              dsimp only [board']; unfold moveTurnBoard
              simp [Ne.symm had, haNeSrc, hpa]
            rw [haAfter]
            simp only [beq_self_eq_true, Bool.true_and]
            rw [attacks_eq_power_and_clear, Bool.and_eq_true, List.all_eq_true] at hAttA ⊢
            refine ⟨hAttA.1, ?_⟩
            intro m hm
            cases hbm : betweenPred a pos.must_turn_king_pos m
            · rfl
            · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
              have hmOrig := hAttA.2 m hm
              rw [hbm] at hmOrig
              simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hmOrig
              have hmNeDst : m ≠ dst := by
                intro heq; subst m; rw [betweenPred_symm, hbd] at hbm; contradiction
              have hmNeSrc : m ≠ src := by
                intro heq; rw [heq, hSrc] at hmOrig; cases hmOrig
              dsimp only [board']; unfold moveTurnBoard
              simp [hmNeDst, hmNeSrc, hmOrig]
          rw [hSafe] at hCheck; contradiction
        · rfl
    have hInt1 := hMustIntercept att.pos att.kind hAtt.firstPiece hAtt.firstAttacks
    have hInt1Full : dst = att.pos ∨
        (att.kind.isLinePiece = true ∧ betweenPred pos.must_turn_king_pos att.pos dst = true) := by
      rcases hInt1 with rfl | hBet1
      · exact Or.inl rfl
      · exact Or.inr ⟨linePiece_of_attacks_and_between hAtt.firstAttacks hBet1, hBet1⟩
    have hNoDc : att.has_double_check = false := by
      unfold Attacker.has_double_check
      cases hdc : att.double_check with
      | none => rfl
      | some pk =>
          exfalso
          rcases pk with ⟨pos2, kind2⟩
          have hSec := hAtt.secondSpec
          rw [hdc] at hSec
          rcases hSec with ⟨hne2, hPiece2, hAtt2⟩
          have hInt2 := hMustIntercept pos2 kind2 hPiece2 hAtt2
          exact distinct_attackers_disjoint_intercept hne2.symm
            (by simp [hAtt.firstPiece]) (by simp [hPiece2])
            hAtt.firstAttacks hAtt2
            ⟨hInt1, hInt2⟩
    have hPinOk : Generated.is_pin_compatible pos.must_turn_king_pos pbb src dst = true := by
      unfold Generated.is_pin_compatible
      cases hPinned : pbb.contains src
      · rfl
      · simp only [↓reduceIte]
        cases hRay : (BitBoard.rayFrom pos.must_turn_king_pos src).contains dst
        · exfalso
          rcases (contains_compute_pinned_bb_iff pos pos.turn pos.turn src).mp hPinned with
            ⟨tk', hkp', _, pSq, pKind, hPsqCell, hPowP, hBetSrc, hUniq⟩
          have htkEq : tk' = pos.must_turn_king_pos := Option.some.inj (hkp'.symm.trans hTkKp)
          subst tk'
          have hPsqOcc : (pos.spec.board pSq == .empty) = false := by simp [hPsqCell]
          have hNotAttOrBet : ¬(dst = pSq ∨ betweenPred pos.must_turn_king_pos pSq dst = true) := by
            intro hOr
            have hIn := (rayFrom_iff_att_or_between_of_attacks hBetSrc hPsqOcc hMove).mpr hOr
            rw [hRay] at hIn; contradiction
          have hDstNePsq : dst ≠ pSq := fun h => hNotAttOrBet (Or.inl h)
          have hNotBetDst : betweenPred pos.must_turn_king_pos pSq dst = false := by
            cases hb : betweenPred pos.must_turn_king_pos pSq dst
            · rfl
            · exfalso; exact hNotAttOrBet (Or.inr hb)
          have hPsqNeSrc : pSq ≠ src := by
            intro heq; rw [heq, hSrc] at hPsqCell
            exact color_ne_opposite pos.turn (Cell.piece.inj hPsqCell).1
          have hCheck : Spec.isKingAttacked board' pos.turn = true := by
            unfold Spec.isKingAttacked
            rw [List.any_eq_true]
            refine ⟨pos.must_turn_king_pos, Square.mem_allSquares _, ?_⟩
            rw [Bool.and_eq_true, beq_iff_eq]
            refine ⟨(hBoard'Tk _).mpr rfl, ?_⟩
            unfold Spec.isSquareAttackedBy
            rw [List.any_eq_true]
            refine ⟨pSq, Square.mem_allSquares pSq, ?_⟩
            have hPsqAfter : board' pSq = .piece pos.turn.opposite pKind := by
              dsimp only [board']; unfold moveTurnBoard
              simp [Ne.symm hDstNePsq, hPsqNeSrc, hPsqCell]
            rw [hPsqAfter]
            simp only [beq_self_eq_true, Bool.true_and]
            rw [attacks_eq_power_and_clear, Bool.and_eq_true, List.all_eq_true]
            have hPowOpp : (power pos.turn.opposite pSq pKind).contains pos.must_turn_king_pos = true := by
              rwa [← power_opposite_symm pos.turn pKind pos.must_turn_king_pos pSq]
            refine ⟨hPowOpp, ?_⟩
            intro m _
            rw [betweenPred_symm]
            cases hbm : betweenPred pos.must_turn_king_pos pSq m
            · simp
            · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
              have hmNeDst : m ≠ dst := by
                intro heq; subst m; rw [hNotBetDst] at hbm; contradiction
              dsimp only [board']; unfold moveTurnBoard
              simp only [beq_false_of_ne hmNeDst, Bool.false_eq_true, ↓reduceIte]
              by_cases hms : m == src
              · simp [hms]
              · simp only [hms, Bool.false_eq_true, ↓reduceIte]
                cases hcm : pos.spec.board m with
                | empty => rfl
                | stone =>
                    exfalso
                    exact hms (beq_iff_eq.mpr (hUniq m hbm (by simp [hcm, Cell.isOccupied])))
                | piece _ _ =>
                    exfalso
                    exact hms (beq_iff_eq.mpr (hUniq m hbm (by simp [hcm, Cell.isOccupied])))
          rw [hSafe] at hCheck; contradiction
        · rfl
    exact ⟨hNoDc, hInt1Full, hPinOk⟩
  · rintro ⟨hNoDc, hInt1, hPinOk⟩
    have hdcNone := double_check_eq_none_of_has_double_check_false hNoDc
    have hUniqAtt := hAtt.secondSpec
    rw [hdcNone] at hUniqAtt
    cases hCheck : Spec.isKingAttacked board' pos.turn
    · rfl
    · exfalso
      unfold Spec.isKingAttacked at hCheck
      rw [List.any_eq_true] at hCheck
      rcases hCheck with ⟨ksq, _, hksq⟩
      rw [Bool.and_eq_true, beq_iff_eq] at hksq
      have hksqEq : ksq = pos.must_turn_king_pos := (hBoard'Tk ksq).mp hksq.1
      subst ksq
      have hSqAtt := hksq.2
      unfold Spec.isSquareAttackedBy at hSqAtt
      rw [List.any_eq_true] at hSqAtt
      rcases hSqAtt with ⟨a, _, haAtt⟩
      have haNeDst : a ≠ dst := by
        intro heq; subst a
        dsimp only [board'] at haAtt; unfold moveTurnBoard at haAtt
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at haAtt
        exact color_ne_opposite pos.turn haAtt.1
      have haNeSrc : a ≠ src := by
        intro heq; subst a
        dsimp only [board'] at haAtt; unfold moveTurnBoard at haAtt
        simp [hSrcNeDst] at haAtt
      have haOrig : board' a = pos.spec.board a := by
        dsimp only [board']; unfold moveTurnBoard
        simp [haNeDst, haNeSrc]
      rw [haOrig] at haAtt
      cases hCellA : pos.spec.board a with
      | empty => simp [hCellA] at haAtt
      | stone => simp [hCellA] at haAtt
      | piece ca ka =>
          rw [hCellA] at haAtt
          simp only [Bool.and_eq_true, beq_iff_eq] at haAtt
          rcases haAtt with ⟨rfl, hRayAfter⟩
          by_cases hPreAtt : Spec.attacks pos.spec.board pos.turn.opposite ka a pos.must_turn_king_pos = true
          · have haEq : a = att.pos := hUniqAtt a ka hCellA hPreAtt
            subst a
            rcases hInt1 with hEqDst | ⟨_, hBet1⟩
            · exact haNeDst hEqDst.symm
            · have hDstEmpty := attacks_clear_between hRayAfter hBet1
              dsimp only [board'] at hDstEmpty; unfold moveTurnBoard at hDstEmpty
              simp at hDstEmpty
          · have hPreFalse : Spec.attacks pos.spec.board pos.turn.opposite ka a pos.must_turn_king_pos = false :=
              Bool.eq_false_iff.mpr hPreAtt
            rw [attacks_eq_power_and_clear, Bool.and_eq_true, List.all_eq_true] at hRayAfter
            rcases hRayAfter with ⟨hPowOpp, hClearAfter⟩
            have hPowTurn : (power pos.turn pos.must_turn_king_pos ka).contains a = true := by
              rwa [power_opposite_symm pos.turn ka pos.must_turn_king_pos a]
            have hExistsBlocked :
                ∃ m0, betweenPred pos.must_turn_king_pos a m0 = true ∧ (pos.spec.board m0).isOccupied = true := by
              apply Classical.byContradiction
              intro hNone
              have hClearBefore :
                  Spec.attacks pos.spec.board pos.turn.opposite ka a pos.must_turn_king_pos = true := by
                rw [attacks_eq_power_and_clear, Bool.and_eq_true, List.all_eq_true]
                refine ⟨hPowOpp, ?_⟩
                intro m _
                rw [betweenPred_symm]
                cases hbm : betweenPred pos.must_turn_king_pos a m
                · simp
                · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
                  cases hcm : pos.spec.board m with
                  | empty => rfl
                  | stone => exfalso; exact hNone ⟨m, hbm, by simp [hcm, Cell.isOccupied]⟩
                  | piece _ _ => exfalso; exact hNone ⟨m, hbm, by simp [hcm, Cell.isOccupied]⟩
              rw [hPreFalse] at hClearBefore; contradiction
            rcases hExistsBlocked with ⟨m0, hBetM0, hOccM0⟩
            have hEveryOccIsSrc :
                ∀ m, betweenPred pos.must_turn_king_pos a m = true →
                  (pos.spec.board m).isOccupied = true → m = src := by
              intro m hbm hoccm
              have hca := hClearAfter m (Square.mem_allSquares m)
              rw [betweenPred_symm, hbm] at hca
              simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hca
              dsimp only [board'] at hca; unfold moveTurnBoard at hca
              by_cases hmd : m == dst
              · simp [hmd] at hca
              · by_cases hms : m == src
                · exact eq_of_beq hms
                · simp only [hmd, hms, Bool.false_eq_true, ↓reduceIte] at hca
                  rw [hca] at hoccm; contradiction
            have hm0Eq : m0 = src := hEveryOccIsSrc m0 hBetM0 hOccM0
            subst m0
            have hSrcPinned : pbb.contains src = true := by
              dsimp only [pbb]
              rw [contains_compute_pinned_bb_iff]
              refine ⟨pos.must_turn_king_pos, hTkKp, ?_, a, ka, hCellA, hPowTurn, hBetM0, hEveryOccIsSrc⟩
              exact (contains_color_bb_iff_piece pos pos.turn src).mpr ⟨k, hSrc⟩
            have hNotBetDst : betweenPred pos.must_turn_king_pos a dst = false := by
              cases hbd : betweenPred pos.must_turn_king_pos a dst
              · rfl
              · exfalso
                have hca := hClearAfter dst (Square.mem_allSquares dst)
                rw [betweenPred_symm, hbd] at hca
                simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hca
                dsimp only [board'] at hca; unfold moveTurnBoard at hca
                simp at hca
            have hAOcc : (pos.spec.board a == .empty) = false := by simp [hCellA]
            have hDstNotInRay : (BitBoard.rayFrom pos.must_turn_king_pos src).contains dst = false := by
              cases hr : (BitBoard.rayFrom pos.must_turn_king_pos src).contains dst
              · rfl
              · exfalso
                rcases (rayFrom_iff_att_or_between_of_attacks hBetM0 hAOcc hMove).mp hr with hEqDst | hbd
                · exact haNeDst hEqDst.symm
                · rw [hNotBetDst] at hbd; contradiction
            unfold Generated.is_pin_compatible at hPinOk
            dsimp only [pbb] at hSrcPinned
            rw [hSrcPinned] at hPinOk
            simp [hDstNotInRay] at hPinOk

theorem non_king_move_isLegalEvasion_iff {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    {att : Attacker}
    (hAtt : ValidAttacker pos.spec.board pos.turn pos.must_turn_king_pos att)
    (shouldReturnCheck : Bool) {src : Square}
    (hNeKing : src ≠ pos.must_turn_king_pos) (dst : Square) (promote : Bool) :
    Spec.IsLegalEvasion pos.spec shouldReturnCheck (.move src dst promote) ↔
      (att.has_double_check = false ∧
       (dst = att.pos ∨
        (att.kind.isLinePiece = true ∧ betweenPred pos.must_turn_king_pos att.pos dst = true)) ∧
       ∃ k fk,
         pos.spec.board src = .piece pos.turn k ∧
         k ≠ .king ∧
         Spec.attacks pos.spec.board pos.turn k src dst = true ∧
         Generated.is_pin_compatible pos.must_turn_king_pos
           (Generated.compute_pinned_bb pos pos.turn pos.turn) src dst = true ∧
         ((promote = false ∧ fk = k ∧ Spec.isMovableDest pos.turn dst k = true) ∨
          (promote = true ∧ k.promote = some fk ∧
           (Spec.isPromotableSq pos.turn src = true ∨ Spec.isPromotableSq pos.turn dst = true))) ∧
         ((!shouldReturnCheck) || Generated.does_move_check_opponent pos pos.turn src fk dst) = true) := by
  have ⟨_, hTkUniq, _⟩ := must_turn_king_pos_spec hValid
  have hDstOkEq : ∀ d, (match pos.spec.board d with
      | .empty => true
      | .piece cd _ => cd == pos.spec.turn.opposite
      | .stone => false) = (!(pos.color_bb_and_stone pos.turn).contains d) :=
    fun d => (not_contains_color_bb_and_stone pos pos.turn d).symm
  rw [isLegalEvasion_iff_exists_board]
  constructor
  · rintro ⟨b', hApp, hSafe, hRet⟩
    rcases (applyTurnMove_move_eq_some_iff pos.spec src dst promote b').mp hApp with
      ⟨k, fk, hSrc, hDstOk, hAttMove, hPromCases, rfl⟩
    have hSrc' : pos.spec.board src = .piece pos.turn k := hSrc
    have hkNeKing : k ≠ .king := by
      intro hk; subst hk
      exact hNeKing ((hTkUniq src).mp hSrc')
    have hfkNeKing : fk ≠ .king := by
      rcases hPromCases with ⟨_, rfl, _⟩ | ⟨_, hProm, _⟩
      · exact hkNeKing
      · exact promote_ne_king hProm
    rw [hDstOkEq dst] at hDstOk
    have ⟨hNoDc, hInt, hPin⟩ :=
      (non_king_move_evasion_safe_iff hValid hAtt hSrc' hkNeKing hfkNeKing hDstOk hAttMove).mp hSafe
    have hRetEq := does_move_check_opponent_eq (fk := fk) hValid hSrc' hAttMove
    dsimp only [PositionAux.turn] at hRetEq ⊢
    rw [← hRetEq] at hRet
    exact ⟨hNoDc, hInt, k, fk, hSrc, hkNeKing, hAttMove, hPin, hPromCases, hRet⟩
  · rintro ⟨hNoDc, hInt, k, fk, hSrc, hkNeKing, hMove, hPin, hPromCases, hRet⟩
    have hDstOkMatch : (match pos.spec.board dst with
        | .empty => true
        | .piece cd _ => cd == pos.spec.turn.opposite
        | .stone => false) = true := by
      rcases hInt with hEqDst | ⟨_, hBet⟩
      · rw [hEqDst, hAtt.firstPiece]
        dsimp only [PositionAux.turn]
        exact beq_self_eq_true _
      · rw [attacks_clear_between hAtt.firstAttacks hBet]
    have hDstOk : (!(pos.color_bb_and_stone pos.turn).contains dst) = true := by
      rwa [← hDstOkEq dst]
    have hfkNeKing : fk ≠ .king := by
      rcases hPromCases with ⟨_, rfl, _⟩ | ⟨_, hProm, _⟩
      · exact hkNeKing
      · exact promote_ne_king hProm
    have hSafe :=
      (non_king_move_evasion_safe_iff hValid hAtt hSrc hkNeKing hfkNeKing hDstOk hMove).mpr
        ⟨hNoDc, hInt, hPin⟩
    refine ⟨moveTurnBoard pos.spec.board pos.spec.turn src dst fk, ?_, hSafe, ?_⟩
    · exact (applyTurnMove_move_eq_some_iff pos.spec src dst promote _).mpr
        ⟨k, fk, hSrc, hDstOkMatch, hMove, hPromCases, rfl⟩
    · have hRetEq := does_move_check_opponent_eq (fk := fk) hValid hSrc hMove
      dsimp only [PositionAux.turn] at hRetEq hRet ⊢
      rwa [← hRetEq]

end Fmrs.Proofs
