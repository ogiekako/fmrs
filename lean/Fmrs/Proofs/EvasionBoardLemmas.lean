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

private theorem record_attacker_some_double (first : Attacker) (sq : Square) (k : Kind) :
    Generated.is_double_check_opt (Generated.record_attacker (some first) sq k) = true := by
  unfold Generated.record_attacker Generated.is_double_check_opt
  dsimp only
  cases hdc : first.has_double_check
  · simp [Attacker.with_second, Attacker.has_double_check]
  · simp [hdc]

private theorem merge_attackers_bb_empty (pos : PositionAux) (acc : Option Attacker)
    (att_bb : BitBoard) (earlyReturn : Bool) (hEmp : att_bb.isEmpty = true) :
    Generated.merge_attackers_bb pos acc att_bb earlyReturn = acc := by
  unfold Generated.merge_attackers_bb
  simp [hEmp]

private theorem merge_attackers_bb_isSome (pos : PositionAux) (acc : Option Attacker)
    (att_bb : BitBoard) (earlyReturn : Bool) :
    (Generated.merge_attackers_bb pos acc att_bb earlyReturn).isSome =
      (acc.isSome || !att_bb.isEmpty) := by
  unfold Generated.merge_attackers_bb
  by_cases hEmp : att_bb.isEmpty = true
  · simp [hEmp]
  · have hEmpF : att_bb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    simp only [hEmpF, Bool.false_or, Bool.not_false, Bool.or_true]
    split
    · next hCond =>
      rw [Bool.or_eq_true] at hCond
      rcases hCond with hEr | hDc
      · rw [Bool.and_eq_true] at hEr; exact hEr.2
      · exact is_double_check_opt_imp_isSome hDc
    · cases hF1 : att_bb.firstSq with
      | none =>
          exfalso
          rcases (BitBoard.isEmpty_eq_false_iff att_bb).mp hEmpF with ⟨sq, hsq⟩
          rw [(BitBoard.firstSq_eq_none_iff att_bb).mp hF1 sq] at hsq
          contradiction
      | some sq1 =>
          dsimp only
          split
          · exact record_attacker_isSome acc sq1 _
          · cases (att_bb.without sq1).firstSq with
            | none => exact record_attacker_isSome acc sq1 _
            | some sq2 => exact record_attacker_isSome _ sq2 _

private theorem find_attacker_collapse_eq (pos : PositionAux) (kingColor : Color)
    (kingSq : Square) (earlyReturn : Bool)
    (hKp : pos.king_pos kingColor = some kingSq) :
    let opponent_bb := pos.capturable_by kingColor
    let near_opp := (king_power kingSq ||| knight_power kingColor kingSq) &&& opponent_bb
    let att1 := Generated.step_attackers_on pos kingColor kingSq near_opp
    let occupied := pos.occupied_bb
    let ortho_opp := opponent_bb &&& rook_power kingSq
    let lance_ray_opp := ortho_opp &&& lance_power kingColor kingSq
    let lance_cands := pos.kind_bb .lance &&& lance_ray_opp
    let att2 := lance_reachable occupied kingColor kingSq &&& lance_cands
    let rook_cands := pos.rookish &&& ortho_opp
    let att3 := rook_reachable occupied kingSq &&& rook_cands
    let diag_opp := opponent_bb &&& bishop_power kingSq
    let bishop_cands := pos.bishopish &&& diag_opp
    let att4 := bishop_reachable occupied kingSq &&& bishop_cands
    let g := fun (o : Option Attacker) => (earlyReturn && o.isSome) || Generated.is_double_check_opt o
    let acc1 := Generated.merge_attackers_bb pos none att1 earlyReturn
    let acc2 := if g acc1 then acc1 else Generated.merge_attackers_bb pos acc1 att2 earlyReturn
    let acc3 := if g acc2 then acc2 else Generated.merge_attackers_bb pos acc2 att3 earlyReturn
    let acc4 := if g acc3 then acc3 else Generated.merge_attackers_bb pos acc3 att4 earlyReturn
    Generated.find_attacker pos kingColor earlyReturn = acc4 := by
  intro opponent_bb near_opp att1 occupied ortho_opp lance_ray_opp lance_cands att2 rook_cands att3 diag_opp bishop_cands att4 g acc1 acc2 acc3 acc4
  have hSubEmpty : ∀ {sub sup : BitBoard},
      (∀ s, sub.contains s = true → sup.contains s = true) →
      sup.isEmpty = true → sub.isEmpty = true := by
    intro sub sup hSub hSup
    rw [BitBoard.isEmpty_eq_true_iff] at hSup ⊢
    intro s
    cases hc : sub.contains s
    · rfl
    · have hs := hSub s hc
      rw [hSup s] at hs
      contradiction
  have hGateMerge : ∀ (sup sub : BitBoard) (init : Option Attacker),
      (∀ s, sub.contains s = true → sup.contains s = true) →
      (if !sup.isEmpty then Generated.merge_attackers_bb pos init sub earlyReturn else init) =
        Generated.merge_attackers_bb pos init sub earlyReturn := by
    intro sup sub init hSub
    by_cases hs : sup.isEmpty = true
    · simp [hs, merge_attackers_bb_empty pos init sub earlyReturn (hSubEmpty hSub hs)]
    · have hsF : sup.isEmpty = false := Bool.eq_false_iff.mpr hs
      simp [hsF]
  unfold Generated.find_attacker
  rw [hKp]
  dsimp only
  have hStepIf : (if !near_opp.isEmpty then att1 else BitBoard.EMPTY) = att1 := by
    by_cases hn : near_opp.isEmpty = true
    · have ha1 : att1.isEmpty = true := hSubEmpty
        (fun s hs => by unfold att1 Generated.step_attackers_on at hs; rw [BitBoard.contains_and, Bool.and_eq_true] at hs; exact hs.2) hn
      simp only [hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      ext s; simp [(BitBoard.isEmpty_eq_true_iff att1).mp ha1 s]
    · have hnF : near_opp.isEmpty = false := Bool.eq_false_iff.mpr hn
      simp [hnF]
  by_cases hOppEmp : opponent_bb.isEmpty = true
  · have hNearEmp : near_opp.isEmpty = true :=
      hSubEmpty (fun s hs => by simp [near_opp] at hs; exact hs.2) hOppEmp
    have ha1Emp : att1.isEmpty = true :=
      hSubEmpty (fun s hs => by unfold att1 Generated.step_attackers_on at hs; simp at hs; exact hs.2) hNearEmp
    have ha2Emp : att2.isEmpty = true :=
      hSubEmpty (fun s hs => by simp [att2, lance_cands, lance_ray_opp, ortho_opp] at hs; exact hs.2.2.1.1) hOppEmp
    have ha3Emp : att3.isEmpty = true :=
      hSubEmpty (fun s hs => by simp [att3, rook_cands, ortho_opp] at hs; exact hs.2.2.1) hOppEmp
    have ha4Emp : att4.isEmpty = true :=
      hSubEmpty (fun s hs => by simp [att4, bishop_cands, diag_opp] at hs; exact hs.2.2.1) hOppEmp
    have hAcc1None : acc1 = none := merge_attackers_bb_empty pos none att1 earlyReturn ha1Emp
    have hgNone : g none = false := by simp [g, Generated.is_double_check_opt]
    have hAcc2None : acc2 = none := by
      dsimp only [acc2]; rw [hAcc1None, hgNone]; exact merge_attackers_bb_empty pos none att2 earlyReturn ha2Emp
    have hAcc3None : acc3 = none := by
      dsimp only [acc3]; rw [hAcc2None, hgNone]; exact merge_attackers_bb_empty pos none att3 earlyReturn ha3Emp
    have hAcc4None : acc4 = none := by
      dsimp only [acc4]; rw [hAcc3None, hgNone]; exact merge_attackers_bb_empty pos none att4 earlyReturn ha4Emp
    dsimp only [opponent_bb] at hOppEmp
    simp [hOppEmp, hAcc4None]
  · have hOppEmpF : opponent_bb.isEmpty = false := Bool.eq_false_iff.mpr hOppEmp
    simp only [opponent_bb] at hOppEmpF
    rw [hOppEmpF]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (let step_att := if !near_opp.isEmpty then att1 else BitBoard.EMPTY
      let acc := Generated.merge_attackers_bb pos none step_att earlyReturn
      if g acc then acc
      else
        let acc := if !ortho_opp.isEmpty then
          let acc_l := if !lance_ray_opp.isEmpty then
            if !lance_cands.isEmpty then
              Generated.merge_attackers_bb pos acc att2 earlyReturn
            else acc
          else acc
          if g acc_l then acc_l
          else if !rook_cands.isEmpty then
            Generated.merge_attackers_bb pos acc_l att3 earlyReturn
          else acc_l
        else acc
        if g acc then acc
        else if !diag_opp.isEmpty then
          if !bishop_cands.isEmpty then
            Generated.merge_attackers_bb pos acc att4 earlyReturn
          else acc
        else acc) = acc4
    rw [hStepIf]
    change (if g acc1 then acc1 else _) = acc4
    by_cases hg1 : g acc1 = true
    · have hAcc2 : acc2 = acc1 := by dsimp only [acc2]; simp [hg1]
      have hAcc3 : acc3 = acc1 := by dsimp only [acc3]; rw [hAcc2]; simp [hg1]
      have hAcc4 : acc4 = acc1 := by dsimp only [acc4]; rw [hAcc3]; simp [hg1]
      simp [hg1, hAcc4]
    · have hg1F : g acc1 = false := Bool.eq_false_iff.mpr hg1
      simp only [hg1F, Bool.false_eq_true, ↓reduceIte]
      have hLanceCollapse :
          (if !lance_ray_opp.isEmpty then
            if !lance_cands.isEmpty then
              Generated.merge_attackers_bb pos acc1 att2 earlyReturn
            else acc1
           else acc1) = acc2 := by
        rw [hGateMerge lance_cands att2 acc1 (fun s hs => by simp [att2] at hs; exact hs.2),
            hGateMerge lance_ray_opp att2 acc1 (fun s hs => by simp [att2, lance_cands] at hs; exact hs.2.2)]
        dsimp only [acc2]; simp [hg1F]
      rw [hLanceCollapse]
      have hRookCollapse :
          (if !rook_cands.isEmpty then Generated.merge_attackers_bb pos acc2 att3 earlyReturn else acc2) =
            Generated.merge_attackers_bb pos acc2 att3 earlyReturn :=
        hGateMerge rook_cands att3 acc2 (fun s hs => by simp [att3] at hs; exact hs.2)
      rw [hRookCollapse]
      have hOrthoCollapse :
          (if !ortho_opp.isEmpty then acc3 else acc1) = acc3 := by
        by_cases ho : ortho_opp.isEmpty = true
        · have ha2 : att2.isEmpty = true :=
            hSubEmpty (fun s hs => by simp [att2, lance_cands, lance_ray_opp] at hs; exact hs.2.2.1) ho
          have ha3 : att3.isEmpty = true :=
            hSubEmpty (fun s hs => by simp [att3, rook_cands] at hs; exact hs.2.2) ho
          have hAcc2Eq : acc2 = acc1 := by
            dsimp only [acc2]; simp [hg1F, merge_attackers_bb_empty pos acc1 att2 earlyReturn ha2]
          have hAcc3Eq : acc3 = acc1 := by
            dsimp only [acc3]; rw [hAcc2Eq]; simp [hg1F, merge_attackers_bb_empty pos acc1 att3 earlyReturn ha3]
          simp [ho, hAcc3Eq]
        · have hoF : ortho_opp.isEmpty = false := Bool.eq_false_iff.mpr ho
          simp [hoF]
      change (if g (if !ortho_opp.isEmpty then acc3 else acc1) then _ else _) = acc4
      rw [hOrthoCollapse]
      by_cases hg3 : g acc3 = true
      · have hAcc4 : acc4 = acc3 := by dsimp only [acc4]; simp [hg3]
        simp [hg3, hAcc4]
      · have hg3F : g acc3 = false := Bool.eq_false_iff.mpr hg3
        simp only [hg3F, Bool.false_eq_true, ↓reduceIte]
        rw [hGateMerge bishop_cands att4 acc3 (fun s hs => by simp [att4] at hs; exact hs.2),
            hGateMerge diag_opp att4 acc3 (fun s hs => by simp [att4, bishop_cands] at hs; exact hs.2.2)]
        dsimp only [acc4]; simp [hg3F]

private def isEnemyAttackerB (board : Square → Cell) (kingColor : Color) (kingSq sq : Square) : Bool :=
  match board sq with
  | .piece c k => (c == kingColor.opposite) && Spec.attacks board c k sq kingSq
  | _ => false

private theorem isSquareAttackedBy_eq_any_enemy (board : Square → Cell) (kingColor : Color) (kingSq : Square) :
    Spec.isSquareAttackedBy board kingColor.opposite kingSq =
      Square.allSquares.any (isEnemyAttackerB board kingColor kingSq) := rfl

private def faStepAtt (pos : PositionAux) (kingColor : Color) (kingSq : Square) : BitBoard :=
  Generated.step_attackers_on pos kingColor kingSq
    ((king_power kingSq ||| knight_power kingColor kingSq) &&& pos.capturable_by kingColor)

private def faLanceAtt (pos : PositionAux) (kingColor : Color) (kingSq : Square) : BitBoard :=
  lance_reachable pos.occupied_bb kingColor kingSq &&&
    (pos.kind_bb .lance &&& ((pos.capturable_by kingColor &&& rook_power kingSq) &&& lance_power kingColor kingSq))

private def faRookAtt (pos : PositionAux) (kingColor : Color) (kingSq : Square) : BitBoard :=
  rook_reachable pos.occupied_bb kingSq &&&
    (pos.rookish &&& (pos.capturable_by kingColor &&& rook_power kingSq))

private def faBishopAtt (pos : PositionAux) (kingColor : Color) (kingSq : Square) : BitBoard :=
  bishop_reachable pos.occupied_bb kingSq &&&
    (pos.bishopish &&& (pos.capturable_by kingColor &&& bishop_power kingSq))

private theorem contains_faStepAtt_iff (pos : PositionAux) (kingColor : Color) (kingSq sq : Square) :
    (faStepAtt pos kingColor kingSq).contains sq = true ↔
      ∃ k, pos.spec.board sq = .piece kingColor.opposite k ∧
        ((k.isLinePiece = false ∧ (power kingColor kingSq k).contains sq = true) ∨
         (k = .proBishop ∧ (ortho_step_power kingSq).contains sq = true) ∨
         (k = .proRook ∧ (diag_step_power kingSq).contains sq = true)) := by
  have hOppIff : (pos.capturable_by kingColor).contains sq = true ↔
      ∃ k, pos.spec.board sq = .piece kingColor.opposite k := by
    rw [contains_capturable_by, contains_color_bb_iff_piece]
  unfold faStepAtt Generated.step_attackers_on
  simp only [BitBoard.contains_and, BitBoard.contains_or, Bool.and_eq_true, Bool.or_eq_true]
  constructor
  · rintro ⟨hUnion, hArea, hOpp⟩
    rcases hOppIff.mp hOpp with ⟨k, hCell⟩
    refine ⟨k, hCell, ?_⟩
    have hKindAt : ∀ k0, (pos.kind_bb k0).contains sq = true → k = k0 := by
      intro k0 hk0
      rw [contains_kind_bb, hCell, Cell.kind?, beq_iff_eq, Option.some.injEq] at hk0
      exact hk0
    rcases hUnion with (((((hP | hN) | hS) | hG) | hK) | hPB) | hPR
    · have hk := hKindAt .pawn hP.2; subst hk; exact Or.inl ⟨rfl, hP.1⟩
    · have hk := hKindAt .knight hN.2; subst hk; exact Or.inl ⟨rfl, hN.1⟩
    · have hk := hKindAt .silver hS.2; subst hk; exact Or.inl ⟨rfl, hS.1⟩
    · have hkG : PositionAux.isGoldishKind k = true := by
        simpa [PositionAux.goldish, hCell, Cell.kind?] using hG.2
      have hnl : k.isLinePiece = false := by
        cases k <;> simp [PositionAux.isGoldishKind, Kind.isLinePiece] at hkG ⊢
      have hPowEq : (power kingColor kingSq k).contains sq = true := by
        rw [goldish_power_eq_gold kingColor k hkG]; exact hG.1
      exact Or.inl ⟨hnl, hPowEq⟩
    · have hk := hKindAt .king hK.2; subst hk
      exact Or.inl ⟨rfl, by rw [king_power_eq_power kingColor kingSq]; exact hK.1⟩
    · have hkPB : k = .proBishop := by
        have h1 := hPB.1.2; have h2 := hPB.2
        simp only [PositionAux.bishopish, PositionAux.kind_bb_promote_layer,
          BitBoard.contains_buildFromPred, hCell, Cell.kind?] at h1 h2
        cases k <;> simp [PositionAux.isBishopishKind, PositionAux.isPromotedOrKingKind] at h1 h2 ⊢
      exact Or.inr (Or.inl ⟨hkPB, hPB.1.1⟩)
    · have hkPR : k = .proRook := by
        have h1 := hPR.1.2; have h2 := hPR.2
        simp only [PositionAux.rookish, PositionAux.kind_bb_promote_layer,
          BitBoard.contains_buildFromPred, hCell, Cell.kind?] at h1 h2
        cases k <;> simp [PositionAux.isRookishKind, PositionAux.isPromotedOrKingKind] at h1 h2 ⊢
      exact Or.inr (Or.inr ⟨hkPR, hPR.1.1⟩)
  · rintro ⟨k, hCell, hKindSpec⟩
    have hOpp : (pos.capturable_by kingColor).contains sq = true := hOppIff.mpr ⟨k, hCell⟩
    rcases hKindSpec with ⟨hnl, hPow⟩ | ⟨rfl, hOrtho⟩ | ⟨rfl, hDiag⟩
    · have hArea := step_only_in_king_or_knight_power kingColor k kingSq sq hnl hPow
      rw [BitBoard.contains_or, Bool.or_eq_true] at hArea
      refine ⟨?_, hArea, hOpp⟩
      cases k <;> simp [Kind.isLinePiece] at hnl
      case pawn =>
        left; left; left; left; left; left
        exact ⟨hPow, by simp [PositionAux.kind_bb, hCell, Cell.kind?]⟩
      case knight =>
        left; left; left; left; left; right
        exact ⟨hPow, by simp [PositionAux.kind_bb, hCell, Cell.kind?]⟩
      case silver =>
        left; left; left; left; right
        exact ⟨hPow, by simp [PositionAux.kind_bb, hCell, Cell.kind?]⟩
      case king =>
        left; left; right
        rw [king_power_eq_power kingColor kingSq] at hPow
        exact ⟨hPow, by simp [PositionAux.kind_bb, hCell, Cell.kind?]⟩
      all_goals (
        left; left; left; right
        rw [goldish_power_eq_gold kingColor _ rfl] at hPow
        exact ⟨hPow, by simp [PositionAux.goldish, hCell, Cell.kind?, PositionAux.isGoldishKind]⟩)
    · have hKP : (king_power kingSq).contains sq = true := by
        unfold ortho_step_power at hOrtho; rw [BitBoard.contains_andNot, Bool.and_eq_true] at hOrtho; exact hOrtho.1
      refine ⟨Or.inl (Or.inr ⟨⟨hOrtho, ?_⟩, ?_⟩), Or.inl hKP, hOpp⟩
      · simp [PositionAux.bishopish, hCell, Cell.kind?, PositionAux.isBishopishKind]
      · simp [PositionAux.kind_bb_promote_layer, hCell, Cell.kind?, PositionAux.isPromotedOrKingKind]
    · have hKP : (king_power kingSq).contains sq = true := by
        unfold diag_step_power at hDiag; rw [BitBoard.contains_andNot, Bool.and_eq_true] at hDiag; exact hDiag.1
      refine ⟨Or.inr ⟨⟨hDiag, ?_⟩, ?_⟩, Or.inl hKP, hOpp⟩
      · simp [PositionAux.rookish, hCell, Cell.kind?, PositionAux.isRookishKind]
      · simp [PositionAux.kind_bb_promote_layer, hCell, Cell.kind?, PositionAux.isPromotedOrKingKind]

private theorem enemy_attacker_iff_new_phases (pos : PositionAux) (kingColor : Color) (kingSq sq : Square) :
    isEnemyAttackerB pos.spec.board kingColor kingSq sq = true ↔
      ((faStepAtt pos kingColor kingSq).contains sq = true ∨
       (faLanceAtt pos kingColor kingSq).contains sq = true ∨
       (faRookAtt pos kingColor kingSq).contains sq = true ∨
       (faBishopAtt pos kingColor kingSq).contains sq = true) := by
  have hOppIff : (pos.capturable_by kingColor).contains sq = true ↔
      ∃ k, pos.spec.board sq = .piece kingColor.opposite k := by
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
        have hOppSq : (pos.capturable_by kingColor).contains sq = true := hOppIff.mpr ⟨k, hCell⟩
        have hRevAtt : Spec.attacks pos.spec.board kingColor k kingSq sq = true := by
          rwa [attacks_opposite_symm, Color.opposite_opposite] at hAttSq
        by_cases hnl : k.isLinePiece = false
        · left
          rw [attacks_non_line_eq_power _ kingColor k hnl] at hRevAtt
          exact (contains_faStepAtt_iff pos kingColor kingSq sq).mpr ⟨k, hCell, Or.inl ⟨hnl, hRevAtt⟩⟩
        · cases k <;> simp [Kind.isLinePiece] at hnl
          case lance =>
            right; left
            have hLR : (lance_reachable pos.occupied_bb kingColor kingSq).contains sq = true := by
              unfold lance_reachable
              rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)]
              exact hRevAtt
            have hLP : (lance_power kingColor kingSq).contains sq = true := by
              rw [attacks_eq_power_and_clear, Bool.and_eq_true] at hRevAtt; exact hRevAtt.1
            have hRP : (rook_power kingSq).contains sq = true := by
              unfold lance_power power at hLP
              unfold rook_power power
              rw [BitBoard.contains_buildFromPred] at hLP ⊢
              unfold Spec.attacks at hLP ⊢
              simp only [Spec.stepDirs, List.any_nil, Bool.false_or, List.any_eq_true] at hLP ⊢
              rcases hLP with ⟨d, hd, m, hm, hRest⟩
              refine ⟨d, ?_, m, hm, hRest⟩
              cases kingColor <;> simp [Spec.slideDirs, Color.isBlack] at hd ⊢ <;> subst hd <;> simp
            unfold faLanceAtt
            simp [hLR, PositionAux.kind_bb, hCell, Cell.kind?, hOppSq, hRP, hLP]
          case rook =>
            right; right; left
            have hRR : (rook_reachable pos.occupied_bb kingSq).contains sq = true := by
              unfold rook_reachable
              rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)]
              rwa [← rook_attacks_color_indep pos.spec.board kingColor]
            have hRP : (rook_power kingSq).contains sq = true := by
              rw [rook_attacks_color_indep pos.spec.board kingColor, attacks_eq_power_and_clear, Bool.and_eq_true] at hRevAtt
              exact hRevAtt.1
            unfold faRookAtt
            simp [hRR, PositionAux.rookish, hCell, Cell.kind?, PositionAux.isRookishKind, hOppSq, hRP]
          case proRook =>
            by_cases hRP : (rook_power kingSq).contains sq = true
            · right; right; left
              have hRR : (rook_reachable pos.occupied_bb kingSq).contains sq = true := by
                rw [proRook_attacks_eq, Bool.or_eq_true] at hRevAtt
                rcases hRevAtt with hSlide | hKP
                · unfold rook_reachable
                  rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)]
                  rwa [← rook_attacks_color_indep pos.spec.board kingColor]
                · unfold rook_reachable
                  rw [BitBoard.contains_buildFromPred, attacks_eq_power_and_clear, Bool.and_eq_true]
                  refine ⟨hRP, ?_⟩
                  rw [List.all_eq_true]
                  intro m _
                  have hnb : betweenPred kingSq sq m = false := by
                    unfold king_power power at hKP
                    rw [BitBoard.contains_buildFromPred] at hKP
                    unfold Spec.attacks at hKP
                    simp only [Spec.slideDirs, List.any_nil, Bool.or_false] at hKP
                    exact stepDirs_no_between .black .king kingSq sq m hKP
                  simp [hnb]
              unfold faRookAtt
              simp [hRR, PositionAux.rookish, hCell, Cell.kind?, PositionAux.isRookishKind, hOppSq, hRP]
            · left
              have hRPF : (rook_power kingSq).contains sq = false := Bool.eq_false_iff.mpr hRP
              rw [proRook_attacks_eq, Bool.or_eq_true] at hRevAtt
              rcases hRevAtt with hSlide | hKP
              · exfalso
                rw [rook_attacks_color_indep pos.spec.board kingColor, attacks_eq_power_and_clear, Bool.and_eq_true] at hSlide
                exact hRP hSlide.1
              · exact (contains_faStepAtt_iff pos kingColor kingSq sq).mpr
                  ⟨.proRook, hCell, Or.inr (Or.inr ⟨rfl, by simp [diag_step_power, hKP, hRPF]⟩)⟩
          case bishop =>
            right; right; right
            have hBR : (bishop_reachable pos.occupied_bb kingSq).contains sq = true := by
              unfold bishop_reachable
              rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)]
              rwa [← bishop_attacks_color_indep pos.spec.board kingColor]
            have hBP : (bishop_power kingSq).contains sq = true := by
              rw [bishop_attacks_color_indep pos.spec.board kingColor, attacks_eq_power_and_clear, Bool.and_eq_true] at hRevAtt
              exact hRevAtt.1
            unfold faBishopAtt
            simp [hBR, PositionAux.bishopish, hCell, Cell.kind?, PositionAux.isBishopishKind, hOppSq, hBP]
          case proBishop =>
            by_cases hBP : (bishop_power kingSq).contains sq = true
            · right; right; right
              have hBR : (bishop_reachable pos.occupied_bb kingSq).contains sq = true := by
                rw [proBishop_attacks_eq, Bool.or_eq_true] at hRevAtt
                rcases hRevAtt with hSlide | hKP
                · unfold bishop_reachable
                  rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)]
                  rwa [← bishop_attacks_color_indep pos.spec.board kingColor]
                · unfold bishop_reachable
                  rw [BitBoard.contains_buildFromPred, attacks_eq_power_and_clear, Bool.and_eq_true]
                  refine ⟨hBP, ?_⟩
                  rw [List.all_eq_true]
                  intro m _
                  have hnb : betweenPred kingSq sq m = false := by
                    unfold king_power power at hKP
                    rw [BitBoard.contains_buildFromPred] at hKP
                    unfold Spec.attacks at hKP
                    simp only [Spec.slideDirs, List.any_nil, Bool.or_false] at hKP
                    exact stepDirs_no_between .black .king kingSq sq m hKP
                  simp [hnb]
              unfold faBishopAtt
              simp [hBR, PositionAux.bishopish, hCell, Cell.kind?, PositionAux.isBishopishKind, hOppSq, hBP]
            · left
              have hBPF : (bishop_power kingSq).contains sq = false := Bool.eq_false_iff.mpr hBP
              rw [proBishop_attacks_eq, Bool.or_eq_true] at hRevAtt
              rcases hRevAtt with hSlide | hKP
              · exfalso
                rw [bishop_attacks_color_indep pos.spec.board kingColor, attacks_eq_power_and_clear, Bool.and_eq_true] at hSlide
                exact hBP hSlide.1
              · exact (contains_faStepAtt_iff pos kingColor kingSq sq).mpr
                  ⟨.proBishop, hCell, Or.inr (Or.inl ⟨rfl, by simp [ortho_step_power, hKP, hBPF]⟩)⟩
  · rintro (hStep | hLan | hRook | hBish)
    · rcases (contains_faStepAtt_iff pos kingColor kingSq sq).mp hStep with
        ⟨k, hCell, ⟨hnl, hPow⟩ | ⟨rfl, hOrtho⟩ | ⟨rfl, hDiag⟩⟩
      · unfold isEnemyAttackerB
        rw [hCell]
        simp only [beq_self_eq_true, Bool.true_and]
        rw [attacks_opposite_symm, Color.opposite_opposite, attacks_non_line_eq_power _ kingColor k hnl]
        exact hPow
      · unfold ortho_step_power at hOrtho
        rw [BitBoard.contains_andNot, Bool.and_eq_true] at hOrtho
        unfold isEnemyAttackerB
        rw [hCell]
        simp only [beq_self_eq_true, Bool.true_and]
        rw [attacks_opposite_symm, Color.opposite_opposite, proBishop_attacks_eq, hOrtho.1, Bool.or_true]
      · unfold diag_step_power at hDiag
        rw [BitBoard.contains_andNot, Bool.and_eq_true] at hDiag
        unfold isEnemyAttackerB
        rw [hCell]
        simp only [beq_self_eq_true, Bool.true_and]
        rw [attacks_opposite_symm, Color.opposite_opposite, proRook_attacks_eq, hDiag.1, Bool.or_true]
    · unfold faLanceAtt at hLan
      simp only [BitBoard.contains_and, Bool.and_eq_true, contains_kind_bb, beq_iff_eq] at hLan
      rcases hLan with ⟨hLR, hKind, ⟨hOppSq, _⟩, _⟩
      rcases hOppIff.mp hOppSq with ⟨k, hCell⟩
      rw [hCell, Cell.kind?, Option.some.injEq] at hKind
      subst hKind
      unfold lance_reachable at hLR
      rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)] at hLR
      unfold isEnemyAttackerB
      rw [hCell]
      simp only [beq_self_eq_true, Bool.true_and]
      rwa [attacks_opposite_symm, Color.opposite_opposite]
    · unfold faRookAtt at hRook
      simp only [BitBoard.contains_and, Bool.and_eq_true, PositionAux.rookish,
        BitBoard.contains_buildFromPred] at hRook
      rcases hRook with ⟨hRR, hRk, hOppSq, _⟩
      rcases hOppIff.mp hOppSq with ⟨k, hCell⟩
      unfold rook_reachable at hRR
      rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)] at hRR
      unfold isEnemyAttackerB
      rw [hCell]
      simp only [beq_self_eq_true, Bool.true_and]
      rw [attacks_opposite_symm, Color.opposite_opposite]
      rw [hCell] at hRk
      cases k <;> simp [Cell.kind?, PositionAux.isRookishKind] at hRk
      case rook => rwa [rook_attacks_color_indep]
      case proRook => rw [proRook_attacks_eq, rook_attacks_color_indep, hRR, Bool.true_or]
    · unfold faBishopAtt at hBish
      simp only [BitBoard.contains_and, Bool.and_eq_true, PositionAux.bishopish,
        BitBoard.contains_buildFromPred] at hBish
      rcases hBish with ⟨hBR, hBi, hOppSq, _⟩
      rcases hOppIff.mp hOppSq with ⟨k, hCell⟩
      unfold bishop_reachable at hBR
      rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)] at hBR
      unfold isEnemyAttackerB
      rw [hCell]
      simp only [beq_self_eq_true, Bool.true_and]
      rw [attacks_opposite_symm, Color.opposite_opposite]
      rw [hCell] at hBi
      cases k <;> simp [Cell.kind?, PositionAux.isBishopishKind] at hBi
      case bishop => rwa [bishop_attacks_color_indep]
      case proBishop => rw [proBishop_attacks_eq, bishop_attacks_color_indep, hBR, Bool.true_or]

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
      rw [hKingIff, isSquareAttackedBy_eq_any_enemy,
          find_attacker_collapse_eq pos kingColor kingSq earlyReturn hKp]
      dsimp only
      let g := fun (o : Option Attacker) => (earlyReturn && o.isSome) || Generated.is_double_check_opt o
      have hGuardSome : ∀ o, g o = true → o.isSome = true := by
        intro o hg
        dsimp only [g] at hg
        rw [Bool.or_eq_true] at hg
        rcases hg with h1 | h2
        · rw [Bool.and_eq_true] at h1; exact h1.2
        · exact is_double_check_opt_imp_isSome h2
      have hIfMergeSome : ∀ (o : Option Attacker) (bb : BitBoard),
          (if g o then o else Generated.merge_attackers_bb pos o bb earlyReturn).isSome =
            (o.isSome || !bb.isEmpty) := by
        intro o bb
        by_cases hgo : g o = true
        · simp [hgo, hGuardSome o hgo]
        · have hgoF : g o = false := Bool.eq_false_iff.mpr hgo
          simp [hgoF, merge_attackers_bb_isSome]
      let acc1 := Generated.merge_attackers_bb pos none (faStepAtt pos kingColor kingSq) earlyReturn
      let acc2 := if g acc1 then acc1 else Generated.merge_attackers_bb pos acc1 (faLanceAtt pos kingColor kingSq) earlyReturn
      let acc3 := if g acc2 then acc2 else Generated.merge_attackers_bb pos acc2 (faRookAtt pos kingColor kingSq) earlyReturn
      change (if g acc3 then acc3 else Generated.merge_attackers_bb pos acc3 (faBishopAtt pos kingColor kingSq) earlyReturn).isSome = _
      rw [hIfMergeSome]
      dsimp only [acc3, acc2, acc1]
      rw [hIfMergeSome, hIfMergeSome, merge_attackers_bb_isSome]
      simp only [Option.isSome_none, Bool.false_or]
      change (((!(faStepAtt pos kingColor kingSq).isEmpty || !(faLanceAtt pos kingColor kingSq).isEmpty) ||
               !(faRookAtt pos kingColor kingSq).isEmpty) || !(faBishopAtt pos kingColor kingSq).isEmpty) = _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff, List.any_eq_true]
      constructor
      · rintro (((⟨sq, h1⟩ | ⟨sq, h2⟩) | ⟨sq, h3⟩) | ⟨sq, h4⟩)
        · exact ⟨sq, Square.mem_allSquares sq, (enemy_attacker_iff_new_phases pos kingColor kingSq sq).mpr (Or.inl h1)⟩
        · exact ⟨sq, Square.mem_allSquares sq, (enemy_attacker_iff_new_phases pos kingColor kingSq sq).mpr (Or.inr (Or.inl h2))⟩
        · exact ⟨sq, Square.mem_allSquares sq, (enemy_attacker_iff_new_phases pos kingColor kingSq sq).mpr (Or.inr (Or.inr (Or.inl h3)))⟩
        · exact ⟨sq, Square.mem_allSquares sq, (enemy_attacker_iff_new_phases pos kingColor kingSq sq).mpr (Or.inr (Or.inr (Or.inr h4)))⟩
      · rintro ⟨sq, _, hEn⟩
        rcases (enemy_attacker_iff_new_phases pos kingColor kingSq sq).mp hEn with h1 | h2 | h3 | h4
        · left; left; left; exact ⟨sq, h1⟩
        · left; left; right; exact ⟨sq, h2⟩
        · left; right; exact ⟨sq, h3⟩
        · right; exact ⟨sq, h4⟩

theorem find_attacker_none_iff (pos : PositionAux) (kingColor : Color) (earlyReturn : Bool)
    (hKingUniq : ∀ sq1 sq2,
      pos.spec.board sq1 = .piece kingColor .king →
      pos.spec.board sq2 = .piece kingColor .king → sq1 = sq2) :
    Generated.find_attacker pos kingColor earlyReturn = none ↔
      Spec.isKingAttacked pos.spec.board kingColor = false := by
  rw [← find_attacker_isSome_eq pos kingColor earlyReturn hKingUniq]
  cases Generated.find_attacker pos kingColor earlyReturn <;> simp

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

private theorem findAccInv_merge_attackers_bb {pos : PositionAux} {kingColor : Color} {kingSq : Square}
    {S : Square → Prop} (att_bb : BitBoard) {acc : Option Attacker}
    (hInv : FindAccInv pos.spec.board kingColor kingSq S acc)
    (hDisj : ∀ x, att_bb.contains x = true → ¬ S x)
    (hSound : ∀ x, att_bb.contains x = true →
      pos.spec.board x = .piece kingColor.opposite (pos.must_get_kind x) ∧
      Spec.attacks pos.spec.board kingColor.opposite (pos.must_get_kind x) x kingSq = true) :
    FindAccInv pos.spec.board kingColor kingSq (fun x => S x ∨ att_bb.contains x = true)
      (if (false && acc.isSome) || Generated.is_double_check_opt acc then acc
       else Generated.merge_attackers_bb pos acc att_bb false) := by
  simp only [Bool.false_and, Bool.false_or]
  by_cases hDc : Generated.is_double_check_opt acc = true
  · simp only [hDc, ↓reduceIte]
    exact findAccInv_of_double_check hInv (fun _ hx => Or.inl hx) hDc
  · have hDcF : Generated.is_double_check_opt acc = false := Bool.eq_false_iff.mpr hDc
    simp only [hDcF, Bool.false_eq_true, ↓reduceIte]
    unfold Generated.merge_attackers_bb
    simp only [Bool.false_and, Bool.or_false, hDcF, Bool.false_or]
    by_cases hEmp : att_bb.isEmpty = true
    · simp only [hEmp, ↓reduceIte]
      apply findAccInv_extend_no_att hInv
      intro sq hIn
      rw [(BitBoard.isEmpty_eq_true_iff att_bb).mp hEmp sq] at hIn
      contradiction
    · have hEmpF : att_bb.isEmpty = false := Bool.eq_false_iff.mpr hEmp
      simp only [hEmpF, Bool.false_eq_true, ↓reduceIte]
      cases hF1 : att_bb.firstSq with
      | none =>
          exfalso
          rcases (BitBoard.isEmpty_eq_false_iff att_bb).mp hEmpF with ⟨sq, hsq⟩
          rw [(BitBoard.firstSq_eq_none_iff att_bb).mp hF1 sq] at hsq
          contradiction
      | some sq1 =>
          dsimp only
          have hSq1In : att_bb.contains sq1 = true := BitBoard.firstSq_some_contains hF1
          have ⟨hP1, hA1⟩ := hSound sq1 hSq1In
          let acc1 := Generated.record_attacker acc sq1 (pos.must_get_kind sq1)
          have hInv1 : FindAccInv pos.spec.board kingColor kingSq (fun x => S x ∨ x = sq1) acc1 :=
            findAccInv_step_att hInv (hDisj sq1 hSq1In) hP1 hA1
          change FindAccInv _ _ _ _ (if Generated.is_double_check_opt acc1 then acc1 else _)
          by_cases hDc1 : Generated.is_double_check_opt acc1 = true
          · simp only [hDc1, ↓reduceIte]
            exact findAccInv_of_double_check hInv1
              (fun x hx => by rcases hx with hs | rfl; exact Or.inl hs; exact Or.inr hSq1In) hDc1
          · have hDc1F : Generated.is_double_check_opt acc1 = false := Bool.eq_false_iff.mpr hDc1
            simp only [hDc1F, Bool.false_eq_true, ↓reduceIte]
            cases hF2 : (att_bb.without sq1).firstSq with
            | none =>
                have hRestFalse : ∀ x, (att_bb.without sq1).contains x = false :=
                  (BitBoard.firstSq_eq_none_iff _).mp hF2
                have hPredEq : (fun x => S x ∨ x = sq1) = (fun x => S x ∨ att_bb.contains x = true) := by
                  funext x
                  apply propext
                  constructor
                  · rintro (hs | rfl)
                    · exact Or.inl hs
                    · exact Or.inr hSq1In
                  · rintro (hs | hIn)
                    · exact Or.inl hs
                    · by_cases hx : x = sq1
                      · exact Or.inr hx
                      · exfalso
                        have hw : (att_bb.without sq1).contains x = true := by
                          rw [BitBoard.contains_without, Bool.and_eq_true]
                          exact ⟨hIn, by simp [beq_false_of_ne hx]⟩
                        rw [hRestFalse x] at hw; contradiction
                rwa [← hPredEq]
            | some sq2 =>
                dsimp only
                have hSq2W : (att_bb.without sq1).contains sq2 = true :=
                  BitBoard.firstSq_some_contains hF2
                rw [BitBoard.contains_without, Bool.and_eq_true] at hSq2W
                have hSq2In : att_bb.contains sq2 = true := hSq2W.1
                have hSq2Ne1 : sq2 ≠ sq1 := fun heq => by subst heq; simp at hSq2W
                have ⟨hP2, hA2⟩ := hSound sq2 hSq2In
                have hInv2 : FindAccInv pos.spec.board kingColor kingSq
                    (fun x => (S x ∨ x = sq1) ∨ x = sq2)
                    (Generated.record_attacker acc1 sq2 (pos.must_get_kind sq2)) :=
                  findAccInv_step_att hInv1
                    (fun hOr => by rcases hOr with hs | heq; exact hDisj sq2 hSq2In hs; exact hSq2Ne1 heq)
                    hP2 hA2
                have hAcc1Some : acc1.isSome = true := record_attacker_isSome acc sq1 _
                have hDc2 : Generated.is_double_check_opt
                    (Generated.record_attacker acc1 sq2 (pos.must_get_kind sq2)) = true := by
                  cases ha1 : acc1 with
                  | none => rw [ha1] at hAcc1Some; contradiction
                  | some first => exact record_attacker_some_double first sq2 _
                exact findAccInv_of_double_check hInv2
                  (fun x hx => by
                    rcases hx with (hs | rfl) | rfl
                    · exact Or.inl hs
                    · exact Or.inr hSq1In
                    · exact Or.inr hSq2In) hDc2

theorem find_attacker_valid (pos : PositionAux) (kingColor : Color) (kingSq : Square) (att : Attacker)
    (hKingPos : pos.king_pos kingColor = some kingSq)
    (hFind : Generated.find_attacker pos kingColor false = some att) :
    ValidAttacker pos.spec.board kingColor kingSq att := by
  rw [find_attacker_collapse_eq pos kingColor kingSq false hKingPos] at hFind
  dsimp only at hFind
  let att1 := faStepAtt pos kingColor kingSq
  let att2 := faLanceAtt pos kingColor kingSq
  let att3 := faRookAtt pos kingColor kingSq
  let att4 := faBishopAtt pos kingColor kingSq
  have hSoundOf : ∀ {bb : BitBoard},
      (∀ x, bb.contains x = true → isEnemyAttackerB pos.spec.board kingColor kingSq x = true) →
      ∀ x, bb.contains x = true →
        pos.spec.board x = .piece kingColor.opposite (pos.must_get_kind x) ∧
        Spec.attacks pos.spec.board kingColor.opposite (pos.must_get_kind x) x kingSq = true := by
    intro bb hSub x hx
    have hEn := hSub x hx
    unfold isEnemyAttackerB at hEn
    cases hc : pos.spec.board x with
    | empty => simp [hc] at hEn
    | stone => simp [hc] at hEn
    | piece c k =>
        rw [hc] at hEn
        simp only [Bool.and_eq_true, beq_iff_eq] at hEn
        rcases hEn with ⟨rfl, hAtt⟩
        have hmk : pos.must_get_kind x = k := by simp [PositionAux.must_get_kind, hc, Cell.kind?]
        rw [hmk]; exact ⟨rfl, hAtt⟩
  have hInit0 : FindAccInv pos.spec.board kingColor kingSq (fun _ => False) none :=
    fun _ hf => False.elim hf
  have hInv1 := findAccInv_merge_attackers_bb att1 hInit0 (fun _ _ hf => hf)
    (hSoundOf (fun x hx => (enemy_attacker_iff_new_phases pos kingColor kingSq x).mpr (Or.inl hx)))
  simp only [Option.isSome_none, Bool.and_false, Generated.is_double_check_opt, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte] at hInv1
  let acc1 := Generated.merge_attackers_bb pos none att1 false
  have hDisj2 : ∀ x, att2.contains x = true → ¬(False ∨ att1.contains x = true) := by
    rintro x hx2 (hf | hx1)
    · exact hf
    · rcases (contains_faStepAtt_iff pos kingColor kingSq x).mp hx1 with
        ⟨k, hCell, ⟨hnl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;>
      (unfold att2 faLanceAtt at hx2
       simp only [BitBoard.contains_and, Bool.and_eq_true, contains_kind_bb, beq_iff_eq] at hx2
       have hk := hx2.2.1
       rw [hCell, Cell.kind?, Option.some.injEq] at hk)
      · subst hk; simp [Kind.isLinePiece] at hnl
      · cases hk
      · cases hk
  have hInv2 := findAccInv_merge_attackers_bb att2 hInv1 hDisj2
    (hSoundOf (fun x hx => (enemy_attacker_iff_new_phases pos kingColor kingSq x).mpr (Or.inr (Or.inl hx))))
  let g := fun (o : Option Attacker) => (false && o.isSome) || Generated.is_double_check_opt o
  let acc2 := if g acc1 then acc1 else Generated.merge_attackers_bb pos acc1 att2 false
  have hDisj3 : ∀ x, att3.contains x = true → ¬((False ∨ att1.contains x = true) ∨ att2.contains x = true) := by
    rintro x hx3 ((hf | hx1) | hx2)
    · exact hf
    · unfold att3 faRookAtt at hx3
      simp only [BitBoard.contains_and, Bool.and_eq_true, PositionAux.rookish,
        BitBoard.contains_buildFromPred] at hx3
      rcases (contains_faStepAtt_iff pos kingColor kingSq x).mp hx1 with
        ⟨k, hCell, ⟨hnl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, hDiag⟩⟩
      · rw [hCell] at hx3
        cases k <;> simp [Cell.kind?, PositionAux.isRookishKind, Kind.isLinePiece] at hx3 hnl
      · rw [hCell] at hx3; simp [Cell.kind?, PositionAux.isRookishKind] at hx3
      · unfold diag_step_power at hDiag
        rw [BitBoard.contains_andNot, Bool.and_eq_true, hx3.2.2.2] at hDiag
        simp at hDiag
    · unfold att3 faRookAtt at hx3
      unfold att2 faLanceAtt at hx2
      simp only [BitBoard.contains_and, Bool.and_eq_true, contains_kind_bb, beq_iff_eq,
        PositionAux.rookish, BitBoard.contains_buildFromPred] at hx2 hx3
      rw [hx2.2.1] at hx3; simp [PositionAux.isRookishKind] at hx3
  have hInv3 := findAccInv_merge_attackers_bb att3 hInv2 hDisj3
    (hSoundOf (fun x hx => (enemy_attacker_iff_new_phases pos kingColor kingSq x).mpr (Or.inr (Or.inr (Or.inl hx)))))
  let acc3 := if g acc2 then acc2 else Generated.merge_attackers_bb pos acc2 att3 false
  have hDisj4 : ∀ x, att4.contains x = true →
      ¬(((False ∨ att1.contains x = true) ∨ att2.contains x = true) ∨ att3.contains x = true) := by
    rintro x hx4 (((hf | hx1) | hx2) | hx3)
    · exact hf
    · unfold att4 faBishopAtt at hx4
      simp only [BitBoard.contains_and, Bool.and_eq_true, PositionAux.bishopish,
        BitBoard.contains_buildFromPred] at hx4
      rcases (contains_faStepAtt_iff pos kingColor kingSq x).mp hx1 with
        ⟨k, hCell, ⟨hnl, _⟩ | ⟨rfl, hOrtho⟩ | ⟨rfl, _⟩⟩
      · rw [hCell] at hx4
        cases k <;> simp [Cell.kind?, PositionAux.isBishopishKind, Kind.isLinePiece] at hx4 hnl
      · unfold ortho_step_power at hOrtho
        rw [BitBoard.contains_andNot, Bool.and_eq_true, hx4.2.2.2] at hOrtho
        simp at hOrtho
      · rw [hCell] at hx4; simp [Cell.kind?, PositionAux.isBishopishKind] at hx4
    · unfold att4 faBishopAtt at hx4
      unfold att2 faLanceAtt at hx2
      simp only [BitBoard.contains_and, Bool.and_eq_true, contains_kind_bb, beq_iff_eq,
        PositionAux.bishopish, BitBoard.contains_buildFromPred] at hx2 hx4
      rw [hx2.2.1] at hx4; simp [PositionAux.isBishopishKind] at hx4
    · unfold att4 faBishopAtt at hx4
      unfold att3 faRookAtt at hx3
      simp only [BitBoard.contains_and, Bool.and_eq_true, PositionAux.bishopish,
        PositionAux.rookish, BitBoard.contains_buildFromPred] at hx3 hx4
      cases hk : (pos.spec.board x).kind? with
      | none => simp [hk] at hx3
      | some k =>
          rw [hk] at hx3 hx4
          cases k <;> simp [PositionAux.isRookishKind, PositionAux.isBishopishKind] at hx3 hx4
  have hInv4 := findAccInv_merge_attackers_bb att4 hInv3 hDisj4
    (hSoundOf (fun x hx => (enemy_attacker_iff_new_phases pos kingColor kingSq x).mpr (Or.inr (Or.inr (Or.inr hx)))))
  let acc4 := if g acc3 then acc3 else Generated.merge_attackers_bb pos acc3 att4 false
  change acc4 = some att at hFind
  change FindAccInv _ _ _ _ acc4 at hInv4
  rw [hFind] at hInv4
  have hExt := findAccInv_extend_no_att hInv4
    (T := fun x => ¬((((False ∨ att1.contains x = true) ∨ att2.contains x = true) ∨ att3.contains x = true) ∨ att4.contains x = true))
    (fun x hNot => by
      cases hEn : isEnemyAttackerB pos.spec.board kingColor kingSq x
      · rfl
      · exfalso
        apply hNot
        rcases (enemy_attacker_iff_new_phases pos kingColor kingSq x).mp hEn with h1 | h2 | h3 | h4
        · left; left; left; right; exact h1
        · left; left; right; exact h2
        · left; right; exact h3
        · right; exact h4)
  have hTrue : (fun x =>
      ((((False ∨ att1.contains x = true) ∨ att2.contains x = true) ∨ att3.contains x = true) ∨ att4.contains x = true) ∨
      ¬((((False ∨ att1.contains x = true) ∨ att2.contains x = true) ∨ att3.contains x = true) ∨ att4.contains x = true)) =
      (fun _ => True) := by
    funext x; exact propext ⟨fun _ => trivial, fun _ => Classical.em _⟩
  rw [hTrue] at hExt
  exact findAccInv_to_valid hExt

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
