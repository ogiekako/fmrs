import Fmrs.Proofs.EvasionDefs

namespace Fmrs.Proofs

/-!
# Check Evasion Phase Characterization & No-Duplicates (`EvasionPhases.lean`)

Proves exact membership (`↔`) and `Nodup` (on `Movement` cores) for:
1. `ordered_between`, `king_then_king_or_night_power`, `king_zone_{lance,bishop,rook}_power`,
   and `Generated.checker_between`
2. `Generated.gen_king_evasions`
3. `Generated.gen_interposition_drops`
4. `Generated.gen_move_evasions_bulk`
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

private theorem not_contains_step_attacked_eq (pos : PositionAux) (dst : Square) :
    let turn := pos.turn
    let tk := pos.must_turn_king_pos
    let opp := turn.opposite
    let near_att := king_then_king_or_night_power turn tk &&& pos.capturable_by turn
    let pro_layer := pos.kind_bb_promote_layer
    let step_attacked :=
      (((pawn_step_bb opp (pos.kind_bb .pawn &&& near_att) |||
         knight_step_bb opp (pos.kind_bb .knight &&& near_att)) |||
        silver_step_bb opp (pos.kind_bb .silver &&& near_att)) |||
       gold_step_bb opp (pos.goldish &&& near_att)) |||
      king_step_bb ((pos.kind_bb .king ||| ((pos.bishopish ||| pos.rookish) &&& pro_layer)) &&& near_att)
    (!step_attacked.contains dst) = near_att.toList.all (fun a => nonLineSafeFrom pos opp a dst) := by
  intro turn tk opp near_att pro_layer step_attacked
  have hNearPiece : ∀ a, near_att.contains a = true → ∃ ak, pos.spec.board a = .piece opp ak := by
    intro a ha
    dsimp only [near_att] at ha
    rw [BitBoard.contains_and, Bool.and_eq_true, contains_capturable_by] at ha
    exact (contains_color_bb_iff_piece pos opp a).mp ha.2
  suffices hEq : step_attacked.contains dst =
      near_att.toList.any (fun a => !nonLineSafeFrom pos opp a dst) by
    rw [hEq]
    induction near_att.toList with
    | nil => rfl
    | cons x xs ih => simp [ih]
  dsimp only [step_attacked]
  simp only [BitBoard.contains_or, contains_pawn_step_bb, contains_knight_step_bb,
    contains_silver_step_bb, contains_gold_step_bb, contains_king_step_bb]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, List.any_eq_true, BitBoard.mem_toList, BitBoard.contains_and,
    BitBoard.contains_or, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ((((⟨a, ⟨hk, hna⟩, hp⟩ | ⟨a, ⟨hk, hna⟩, hp⟩) | ⟨a, ⟨hk, hna⟩, hp⟩) | ⟨a, ⟨hg, hna⟩, hp⟩) | ⟨a, ⟨hks, hna⟩, hp⟩)
    · rcases hNearPiece a hna with ⟨ak, hCell⟩
      rw [contains_kind_bb, hCell, Cell.kind?, beq_iff_eq, Option.some.injEq] at hk; subst hk
      exact ⟨a, hna, by unfold nonLineSafeFrom; simp [PositionAux.must_get_kind, hCell, Cell.kind?, pawn_power] at hp ⊢; exact hp⟩
    · rcases hNearPiece a hna with ⟨ak, hCell⟩
      rw [contains_kind_bb, hCell, Cell.kind?, beq_iff_eq, Option.some.injEq] at hk; subst hk
      exact ⟨a, hna, by unfold nonLineSafeFrom; simp [PositionAux.must_get_kind, hCell, Cell.kind?, knight_power] at hp ⊢; exact hp⟩
    · rcases hNearPiece a hna with ⟨ak, hCell⟩
      rw [contains_kind_bb, hCell, Cell.kind?, beq_iff_eq, Option.some.injEq] at hk; subst hk
      exact ⟨a, hna, by unfold nonLineSafeFrom; simp [PositionAux.must_get_kind, hCell, Cell.kind?, silver_power] at hp ⊢; exact hp⟩
    · rcases hNearPiece a hna with ⟨ak, hCell⟩
      have hkG : PositionAux.isGoldishKind ak = true := by simpa [PositionAux.goldish, hCell, Cell.kind?] using hg
      have hMust : pos.must_get_kind a = ak := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
      refine ⟨a, hna, ?_⟩
      unfold nonLineSafeFrom; rw [hMust]
      cases ak <;> simp [PositionAux.isGoldishKind] at hkG <;>
        (dsimp only; rw [goldish_power_eq_gold opp _ rfl]; simpa [gold_power] using hp)
    · rcases hNearPiece a hna with ⟨ak, hCell⟩
      have hMust : pos.must_get_kind a = ak := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
      refine ⟨a, hna, ?_⟩
      unfold nonLineSafeFrom; rw [hMust]
      rcases hks with hk | ⟨hbr, hpr⟩
      · rw [contains_kind_bb, hCell, Cell.kind?, beq_iff_eq, Option.some.injEq] at hk; subst hk
        dsimp only; rw [king_power_color_indep opp]; simp [hp]
      · dsimp only [pro_layer] at hpr
        simp only [PositionAux.bishopish, PositionAux.rookish, PositionAux.kind_bb_promote_layer,
          BitBoard.contains_buildFromPred, hCell, Cell.kind?] at hbr hpr
        cases ak <;> simp [PositionAux.isBishopishKind, PositionAux.isRookishKind,
          PositionAux.isPromotedOrKingKind] at hbr hpr <;> simp [hp]
  · rintro ⟨a, hna, hUnsafe⟩
    rcases hNearPiece a hna with ⟨ak, hCell⟩
    have hMust : pos.must_get_kind a = ak := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
    unfold nonLineSafeFrom at hUnsafe
    rw [hMust] at hUnsafe
    cases ak with
    | lance | bishop | rook => simp at hUnsafe
    | pawn =>
        simp only [Bool.not_eq_false'] at hUnsafe
        left; left; left; left
        exact ⟨a, ⟨by simp [PositionAux.kind_bb, hCell, Cell.kind?], hna⟩, hUnsafe⟩
    | knight =>
        simp only [Bool.not_eq_false'] at hUnsafe
        left; left; left; right
        exact ⟨a, ⟨by simp [PositionAux.kind_bb, hCell, Cell.kind?], hna⟩, hUnsafe⟩
    | silver =>
        simp only [Bool.not_eq_false'] at hUnsafe
        left; left; right
        exact ⟨a, ⟨by simp [PositionAux.kind_bb, hCell, Cell.kind?], hna⟩, hUnsafe⟩
    | king =>
        simp only [Bool.not_eq_false', king_power_color_indep] at hUnsafe
        right
        exact ⟨a, ⟨Or.inl (by simp [PositionAux.kind_bb, hCell, Cell.kind?]), hna⟩, hUnsafe⟩
    | proBishop =>
        simp only [Bool.not_eq_false'] at hUnsafe
        right
        refine ⟨a, ⟨Or.inr ⟨Or.inl ?_, ?_⟩, hna⟩, hUnsafe⟩
        · simp [PositionAux.bishopish, hCell, Cell.kind?, PositionAux.isBishopishKind]
        · simp [pro_layer, PositionAux.kind_bb_promote_layer, hCell, Cell.kind?, PositionAux.isPromotedOrKingKind]
    | proRook =>
        simp only [Bool.not_eq_false'] at hUnsafe
        right
        refine ⟨a, ⟨Or.inr ⟨Or.inr ?_, ?_⟩, hna⟩, hUnsafe⟩
        · simp [PositionAux.rookish, hCell, Cell.kind?, PositionAux.isRookishKind]
        · simp [pro_layer, PositionAux.kind_bb_promote_layer, hCell, Cell.kind?, PositionAux.isPromotedOrKingKind]
    | gold | proPawn | proLance | proKnight | proSilver =>
        simp only [Bool.not_eq_false'] at hUnsafe
        rw [goldish_power_eq_gold opp _ rfl] at hUnsafe
        left; right
        exact ⟨a, ⟨by simp [PositionAux.goldish, hCell, Cell.kind?, PositionAux.isGoldishKind], hna⟩, hUnsafe⟩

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
  let pro_layer := pos.kind_bb_promote_layer
  let step_attacked :=
    (((pawn_step_bb opp (pos.kind_bb .pawn &&& non_line_cands) |||
       knight_step_bb opp (pos.kind_bb .knight &&& non_line_cands)) |||
      silver_step_bb opp (pos.kind_bb .silver &&& non_line_cands)) |||
     gold_step_bb opp (pos.goldish &&& non_line_cands)) |||
    king_step_bb ((pos.kind_bb .king ||| ((pos.bishopish ||| pos.rookish) &&& pro_layer)) &&& non_line_cands)
  let kr_after := if non_line_cands.isEmpty then kr_init else kr_init.andNot step_attacked
  let occ_no_king := pos.occupied_bb.without tk
  let lances := pos.bitboard opp .lance &&& king_zone_lance_power turn tk
  let bishopish := (pos.bishopish &&& opp_bb) &&& king_zone_bishop_power tk
  let rookish := (pos.rookish &&& opp_bb) &&& king_zone_rook_power tk
  let att_line1 := lances.foldSquares BitBoard.EMPTY (fun acc a => acc ||| lance_reachable occ_no_king opp a)
  let att_line2 := bishopish.foldSquares att_line1 (fun acc a => acc ||| bishop_reachable occ_no_king a)
  let att_line := rookish.foldSquares att_line2 (fun acc a => acc ||| rook_reachable occ_no_king a)
  let safe_dests := kr_after.andNot att_line
  have hKrAfterContains : ∀ dst, kr_after.contains dst =
      (kr_init.contains dst && non_line_cands.toList.all (fun a => nonLineSafeFrom pos opp a dst)) := by
    intro dst
    dsimp only [kr_after]
    by_cases hn : non_line_cands.isEmpty = true
    · have hNil : non_line_cands.toList = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        have hc := (BitBoard.mem_toList _ a).mp ha
        rw [(BitBoard.isEmpty_eq_true_iff _).mp hn a] at hc
        contradiction
      simp [hn, hNil]
    · have hnF : non_line_cands.isEmpty = false := Bool.eq_false_iff.mpr hn
      simp only [hnF, Bool.false_eq_true, ↓reduceIte, BitBoard.contains_andNot]
      congr 1
      exact not_contains_step_attacked_eq pos dst
  have hLancesEq : (if !(opp_bb &&& king_zone_lance_power turn tk).isEmpty then
      pos.kind_bb .lance &&& (opp_bb &&& king_zone_lance_power turn tk) else BitBoard.EMPTY) = lances := by
    rw [BitBoard.if_not_isEmpty_and]
    ext a
    dsimp only [lances, opp_bb, opp, turn]
    simp [PositionAux.bitboard, Bool.and_assoc]
  have hBishopishEq : (if !(opp_bb &&& king_zone_bishop_power tk).isEmpty then
      pos.bishopish &&& (opp_bb &&& king_zone_bishop_power tk) else BitBoard.EMPTY) = bishopish := by
    rw [BitBoard.if_not_isEmpty_and]
    ext a; simp [bishopish, Bool.and_assoc]
  have hRookishEq : (if !(opp_bb &&& king_zone_rook_power tk).isEmpty then
      pos.rookish &&& (opp_bb &&& king_zone_rook_power tk) else BitBoard.EMPTY) = rookish := by
    rw [BitBoard.if_not_isEmpty_and]
    ext a; simp [rookish, Bool.and_assoc]
  have hEmitKingEq : ∀ (bb : BitBoard),
      (if !shouldReturnCheck then emit_moves_from pos tk .king bb false
       else bb.toList.flatMap (fun dest =>
         if Generated.does_move_check_opponent pos turn tk .king dest then
           emit_move pos tk .king dest false
         else [])) =
      bb.toList.flatMap (fun dest =>
        if (!shouldReturnCheck) || Generated.does_move_check_opponent pos turn tk .king dest then
          [.move tk .king dest false (pos.get_kind dest)]
        else []) := by
    intro bb
    cases shouldReturnCheck <;> simp [emit_moves_from, emit_move]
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
  have hRaw : hm ∈ Generated.gen_king_evasions pos shouldReturnCheck ↔
      ∃ dst,
        safe_dests.contains dst = true ∧
        ((!shouldReturnCheck) || Generated.does_move_check_opponent pos turn tk .king dst) = true ∧
        hm = .move tk .king dst false (pos.get_kind dst) := by
    unfold Generated.gen_king_evasions
    dsimp only [toIterList_bitboard]
    change hm ∈ (if kr_init.isEmpty then []
      else if kr_after.isEmpty then []
      else
        let l_bb := if !(opp_bb &&& king_zone_lance_power turn tk).isEmpty then
          pos.kind_bb .lance &&& (opp_bb &&& king_zone_lance_power turn tk) else BitBoard.EMPTY
        let b_bb := if !(opp_bb &&& king_zone_bishop_power tk).isEmpty then
          pos.bishopish &&& (opp_bb &&& king_zone_bishop_power tk) else BitBoard.EMPTY
        let r_bb := if !(opp_bb &&& king_zone_rook_power tk).isEmpty then
          pos.rookish &&& (opp_bb &&& king_zone_rook_power tk) else BitBoard.EMPTY
        let al1 := l_bb.foldSquares BitBoard.EMPTY (fun acc a => acc ||| lance_reachable occ_no_king opp a)
        let al2 := b_bb.foldSquares al1 (fun acc a => acc ||| bishop_reachable occ_no_king a)
        let al3 := r_bb.foldSquares al2 (fun acc a => acc ||| rook_reachable occ_no_king a)
        if !shouldReturnCheck then emit_moves_from pos tk .king (kr_after.andNot al3) false
        else (kr_after.andNot al3).toList.flatMap (fun dest =>
          if Generated.does_move_check_opponent pos turn tk .king dest then
            emit_move pos tk .king dest false
          else [])) ↔ _
    dsimp only
    rw [hLancesEq, hBishopishEq, hRookishEq, hEmitKingEq]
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
    · rintro (hNL | ((hLan | hBish) | hRook))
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
      · rw [List.any_eq_true] at hLan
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
      · rw [List.any_eq_true] at hBish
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
      · rw [List.any_eq_true] at hRook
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
    · intro hSqAtt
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

private theorem gen_king_evasions_shape (pos : PositionAux) (shouldReturnCheck : Bool) :
    ∃ safe_dests : BitBoard,
      Generated.gen_king_evasions pos shouldReturnCheck =
        if !shouldReturnCheck then
          emit_moves_from pos pos.must_turn_king_pos .king safe_dests false
        else
          safe_dests.toList.flatMap (fun dest =>
            if Generated.does_move_check_opponent pos pos.turn pos.must_turn_king_pos .king dest then
              emit_move pos pos.must_turn_king_pos .king dest false
            else []) := by
  have hEmptyList : BitBoard.EMPTY.toList = [] := by decide
  unfold Generated.gen_king_evasions
  dsimp only [toIterList_bitboard]
  by_cases h1 : ((king_power pos.must_turn_king_pos).andNot (pos.color_bb_and_stone pos.turn)).isEmpty = true
  · refine ⟨BitBoard.EMPTY, ?_⟩
    rw [h1]; simp only [↓reduceIte]
    cases shouldReturnCheck <;> simp [emit_moves_from, hEmptyList]
  · have h1F := Bool.eq_false_iff.mpr h1
    rw [h1F]; simp only [Bool.false_eq_true, ↓reduceIte]
    let kr := if (king_then_king_or_night_power pos.turn pos.must_turn_king_pos &&& pos.capturable_by pos.turn).isEmpty then
        (king_power pos.must_turn_king_pos).andNot (pos.color_bb_and_stone pos.turn)
      else
        ((king_power pos.must_turn_king_pos).andNot (pos.color_bb_and_stone pos.turn)).andNot
          ((((pawn_step_bb pos.turn.opposite (pos.kind_bb .pawn &&& (king_then_king_or_night_power pos.turn pos.must_turn_king_pos &&& pos.capturable_by pos.turn)) |||
              knight_step_bb pos.turn.opposite (pos.kind_bb .knight &&& (king_then_king_or_night_power pos.turn pos.must_turn_king_pos &&& pos.capturable_by pos.turn))) |||
             silver_step_bb pos.turn.opposite (pos.kind_bb .silver &&& (king_then_king_or_night_power pos.turn pos.must_turn_king_pos &&& pos.capturable_by pos.turn))) |||
            gold_step_bb pos.turn.opposite (pos.goldish &&& (king_then_king_or_night_power pos.turn pos.must_turn_king_pos &&& pos.capturable_by pos.turn))) |||
           king_step_bb ((pos.kind_bb .king ||| ((pos.bishopish ||| pos.rookish) &&& pos.kind_bb_promote_layer)) &&&
             (king_then_king_or_night_power pos.turn pos.must_turn_king_pos &&& pos.capturable_by pos.turn)))
    by_cases h2 : kr.isEmpty = true
    · refine ⟨BitBoard.EMPTY, ?_⟩
      dsimp only [kr] at h2
      rw [h2]; simp only [↓reduceIte]
      cases shouldReturnCheck <;> simp [emit_moves_from, hEmptyList]
    · have h2F := Bool.eq_false_iff.mpr h2
      dsimp only [kr] at h2F
      rw [h2F]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩

theorem nodup_gen_king_evasions_core (pos : PositionAux) (shouldReturnCheck : Bool) :
    ((Generated.gen_king_evasions pos shouldReturnCheck).map HintedMovement.core).Nodup := by
  rcases gen_king_evasions_shape pos shouldReturnCheck with ⟨safe_dests, hEq⟩
  rw [hEq]
  unfold emit_moves_from emit_move
  split
  · rw [List.map_flatMap]
    apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
    · intro dst _; simp [HintedMovement.core]
    · intro d1 _ d2 _ hne z hz1 hz2
      simp [HintedMovement.core] at hz1 hz2
      subst hz1; cases hz2; exact hne rfl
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

private theorem flatMap_filter_if_eq {α β : Type} (xs : List α) (p q : α → Bool) (f : α → List β) :
    (xs.filter p).flatMap (fun x => if q x then f x else []) =
      xs.flatMap (fun x => if p x && q x then f x else []) := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
      cases hp : p a <;> cases hq : q a <;> simp [List.filter, hp, hq, ih]

private theorem gen_interposition_drops_legacy_eq (pos : PositionAux) (turn : Color)
    (king_pos att_pos : Square) (shouldReturnCheck : Bool) :
    Generated.gen_interposition_drops pos turn king_pos att_pos shouldReturnCheck =
      let hand := pos.hand_kinds turn
      if !hand.isEmpty then
        let no_pawn_cols := pos.no_pawn_cols_mask turn
        (ordered_between king_pos att_pos).flatMap (fun dst =>
          hand.flatMap (fun kind =>
            if ((!(kind == .pawn) || no_pawn_cols.contains dst) && is_movable turn dst kind) &&
               ((!shouldReturnCheck) || (Generated.drop_check_mask pos turn kind).contains dst) then
              emit_drop pos dst kind
            else []))
      else [] := by
  unfold Generated.gen_interposition_drops emit_drops_at filter_drop_kinds
  dsimp only [toIterList_list]
  split
  · cases shouldReturnCheck with
    | false =>
        simp only [Bool.not_false, ↓reduceIte, Bool.true_or, Bool.and_true]
        apply list_flatMap_congr
        intro dst _
        have h := flatMap_filter_if_eq (pos.hand_kinds turn)
          (fun k => (!(k == .pawn) || (pos.no_pawn_cols_mask turn).contains dst) && is_movable turn dst k)
          (fun _ => true)
          (fun kind => emit_drop pos dst kind)
        simpa using h
    | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        apply list_flatMap_congr
        intro dst _
        exact flatMap_filter_if_eq (pos.hand_kinds turn)
          (fun k => (!(k == .pawn) || (pos.no_pawn_cols_mask turn).contains dst) && is_movable turn dst k)
          (fun kind => (Generated.drop_check_mask pos turn kind).contains dst)
          (fun kind => emit_drop pos dst kind)
  · rfl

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
  rw [gen_interposition_drops_legacy_eq]
  unfold emit_drop is_movable
  dsimp only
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
  rw [gen_interposition_drops_legacy_eq]
  unfold emit_drop
  dsimp only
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
-- 4. `gen_move_evasions_bulk` Membership & `Nodup`
-- ============================================================================

/-- Exact call wrapper matching the arguments passed to `Generated.gen_move_evasions_bulk`
    inside `Generated.gen_evasions`. -/
def callGenMoveEvasionsBulk (pos : PositionAux) (target_mask : BitBoard) (shouldReturnCheck : Bool) :
    List HintedMovement :=
  let turn := pos.turn
  let king_pos := pos.must_turn_king_pos
  let turn_bb := pos.color_bb turn
  let non_king_turn := turn_bb.without king_pos
  Generated.gen_move_evasions_bulk pos turn king_pos turn_bb non_king_turn target_mask shouldReturnCheck

private theorem restrict_by_pin_some_contains (king_pos : Square) (pinned_bb : BitBoard)
    (src : Square) (raw : BitBoard) (dst : Square) :
    (Generated.restrict_by_pin (some king_pos) pinned_bb src raw).contains dst =
      (raw.contains dst && Generated.is_pin_compatible king_pos pinned_bb src dst) := by
  unfold Generated.restrict_by_pin Generated.is_pin_compatible
  by_cases hp : pinned_bb.contains src <;> simp [hp]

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

private theorem mem_emit_unpromotable_dests_iff (pos : PositionAux) (turn : Color)
    (src : Square) (k : Kind) (dests : BitBoard) (shouldReturnCheck : Bool)
    (hNoProm : k.promote = none)
    (hMov : ∀ dst, Spec.isMovableDest turn dst k = true) (hm : HintedMovement) :
    hm ∈ Generated.emit_unpromotable_dests pos turn src k dests shouldReturnCheck ↔
      ∃ dst, dests.contains dst = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src k dst shouldReturnCheck := by
  unfold Generated.emit_unpromotable_dests emit_moves_from emit_move
  dsimp only [toIterList_bitboard]
  cases shouldReturnCheck with
  | false =>
      simp only [Bool.not_false, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList, List.mem_singleton]
      constructor
      · rintro ⟨dst, hIn, rfl⟩
        refine ⟨dst, hIn, ?_⟩
        rw [mem_emit_move_promotions_iff]
        exact ⟨false, k, rfl, Or.inl ⟨rfl, rfl, hMov dst⟩, rfl⟩
      · rintro ⟨dst, hIn, hEm⟩
        rcases (mem_emit_move_promotions_iff pos turn src k dst false hm).mp hEm with
          ⟨pr, fk, rfl, ⟨rfl, rfl, _⟩ | ⟨_, hpr, _⟩, _⟩
        · exact ⟨dst, hIn, rfl⟩
        · rw [hNoProm] at hpr; contradiction
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList]
      constructor
      · rintro ⟨dst, hIn, hIf⟩
        split at hIf <;> try (simp at hIf; done)
        next hChk =>
        simp only [List.mem_singleton] at hIf
        refine ⟨dst, hIn, ?_⟩
        rw [mem_emit_move_promotions_iff]
        exact ⟨false, k, hIf, Or.inl ⟨rfl, rfl, hMov dst⟩, by simp [hChk]⟩
      · rintro ⟨dst, hIn, hEm⟩
        rcases (mem_emit_move_promotions_iff pos turn src k dst true hm).mp hEm with
          ⟨pr, fk, rfl, ⟨rfl, rfl, _⟩ | ⟨_, hpr, _⟩, hChk⟩
        · simp only [Bool.not_true, Bool.false_or] at hChk
          exact ⟨dst, hIn, by simp [hChk]⟩
        · rw [hNoProm] at hpr; contradiction

private theorem mem_emit_promotable_dests_iff (pos : PositionAux) (turn : Color)
    (src : Square) (k pk : Kind) (dests : BitBoard) (shouldReturnCheck : Bool)
    (hProm : k.promote = some pk) (hm : HintedMovement) :
    hm ∈ Generated.emit_promotable_dests pos turn src k pk dests shouldReturnCheck ↔
      ∃ dst, dests.contains dst = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src k dst shouldReturnCheck := by
  unfold Generated.emit_promotable_dests emit_moves_from emit_move promotable
  dsimp only [toIterList_bitboard]
  by_cases hEmp : dests.isEmpty = true
  · simp only [hEmp, ↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨dst, hIn, _⟩
    rw [(BitBoard.isEmpty_eq_true_iff dests).mp hEmp dst] at hIn
    contradiction
  · have hEmpF : dests.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    simp only [hEmpF, Bool.false_eq_true, ↓reduceIte]
    have hPromoContains : ∀ dst,
        (if Spec.isPromotableSq turn src then dests else dests &&& promotable_mask turn).contains dst =
          (dests.contains dst && (Spec.isPromotableSq turn src || Spec.isPromotableSq turn dst)) := by
      intro dst
      cases hs : Spec.isPromotableSq turn src <;> simp
    cases shouldReturnCheck with
    | false =>
        simp only [Bool.not_false, ↓reduceIte, List.mem_append, List.mem_flatMap,
          BitBoard.mem_toList, List.mem_singleton]
        constructor
        · rintro (⟨dst, hP, rfl⟩ | ⟨dst, hU, rfl⟩)
          · rw [hPromoContains, Bool.and_eq_true, Bool.or_eq_true] at hP
            refine ⟨dst, hP.1, ?_⟩
            rw [mem_emit_move_promotions_iff]
            exact ⟨true, pk, rfl, Or.inr ⟨rfl, hProm, hP.2⟩, rfl⟩
          · rw [BitBoard.contains_and, contains_movable_dest_mask, Bool.and_eq_true] at hU
            refine ⟨dst, hU.1, ?_⟩
            rw [mem_emit_move_promotions_iff]
            exact ⟨false, k, rfl, Or.inl ⟨rfl, rfl, hU.2⟩, rfl⟩
        · rintro ⟨dst, hIn, hEm⟩
          rcases (mem_emit_move_promotions_iff pos turn src k dst false hm).mp hEm with
            ⟨pr, fk, rfl, ⟨rfl, rfl, hMov⟩ | ⟨rfl, hpr, hZone⟩, _⟩
          · right
            refine ⟨dst, ?_, rfl⟩
            rw [BitBoard.contains_and, contains_movable_dest_mask, Bool.and_eq_true]
            exact ⟨hIn, hMov⟩
          · left
            refine ⟨dst, ?_, rfl⟩
            rw [hPromoContains, Bool.and_eq_true, Bool.or_eq_true]
            exact ⟨hIn, hZone⟩
    | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append,
          List.mem_flatMap, BitBoard.mem_toList]
        constructor
        · rintro (⟨dst, hP, hIf⟩ | ⟨dst, hU, hIf⟩)
          · split at hIf <;> try (simp at hIf; done)
            next hChk =>
            simp only [List.mem_singleton] at hIf
            rw [hPromoContains, Bool.and_eq_true, Bool.or_eq_true] at hP
            refine ⟨dst, hP.1, ?_⟩
            rw [mem_emit_move_promotions_iff]
            exact ⟨true, pk, hIf, Or.inr ⟨rfl, hProm, hP.2⟩, by simp [hChk]⟩
          · split at hIf <;> try (simp at hIf; done)
            next hChk =>
            simp only [List.mem_singleton] at hIf
            rw [BitBoard.contains_and, contains_movable_dest_mask, Bool.and_eq_true] at hU
            refine ⟨dst, hU.1, ?_⟩
            rw [mem_emit_move_promotions_iff]
            exact ⟨false, k, hIf, Or.inl ⟨rfl, rfl, hU.2⟩, by simp [hChk]⟩
        · rintro ⟨dst, hIn, hEm⟩
          rcases (mem_emit_move_promotions_iff pos turn src k dst true hm).mp hEm with
            ⟨pr, fk, rfl, ⟨rfl, rfl, hMov⟩ | ⟨rfl, hpr, hZone⟩, hChk⟩
          · simp only [Bool.not_true, Bool.false_or] at hChk
            right
            refine ⟨dst, ?_, by simp [hChk]⟩
            rw [BitBoard.contains_and, contains_movable_dest_mask, Bool.and_eq_true]
            exact ⟨hIn, hMov⟩
          · rw [hProm] at hpr; cases hpr
            simp only [Bool.not_true, Bool.false_or] at hChk
            left
            refine ⟨dst, ?_, by simp [hChk]⟩
            rw [hPromoContains, Bool.and_eq_true, Bool.or_eq_true]
            exact ⟨hIn, hZone⟩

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

private theorem nodup_emit_unpromotable_dests_core (pos : PositionAux) (turn : Color)
    (src : Square) (k : Kind) (dests : BitBoard) (shouldReturnCheck : Bool) :
    ((Generated.emit_unpromotable_dests pos turn src k dests shouldReturnCheck).map
      HintedMovement.core).Nodup := by
  unfold Generated.emit_unpromotable_dests emit_moves_from emit_move
  dsimp only [toIterList_bitboard]
  split
  · rw [List.map_flatMap]
    apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
    · intro d _; simp [HintedMovement.core]
    · intro d1 _ d2 _ hne z hz1 hz2
      simp [HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
  · rw [List.map_flatMap]
    apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
    · intro d _; split <;> simp [HintedMovement.core]
    · intro d1 _ d2 _ hne z hz1 hz2
      split at hz1 <;> try (simp at hz1; done)
      split at hz2 <;> try (simp at hz2; done)
      simp [HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl

private theorem nodup_emit_promotable_dests_core (pos : PositionAux) (turn : Color)
    (src : Square) (k pk : Kind) (dests : BitBoard) (shouldReturnCheck : Bool) :
    ((Generated.emit_promotable_dests pos turn src k pk dests shouldReturnCheck).map
      HintedMovement.core).Nodup := by
  unfold Generated.emit_promotable_dests emit_moves_from emit_move
  dsimp only [toIterList_bitboard]
  split
  · simp
  · split
    · rw [List.map_append]
      apply nodup_append_disjoint
      · rw [List.map_flatMap]
        apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
        · intro d _; simp [HintedMovement.core]
        · intro d1 _ d2 _ hne z hz1 hz2
          simp [HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
      · rw [List.map_flatMap]
        apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
        · intro d _; simp [HintedMovement.core]
        · intro d1 _ d2 _ hne z hz1 hz2
          simp [HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
      · intro z hz1 hz2
        rw [List.map_flatMap] at hz1 hz2
        simp [HintedMovement.core] at hz1 hz2
        rcases hz1 with ⟨d1, _, h1⟩; rcases hz2 with ⟨d2, _, h2⟩
        rw [h1] at h2; cases h2
    · rw [List.map_append]
      apply nodup_append_disjoint
      · rw [List.map_flatMap]
        apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
        · intro d _; split <;> simp [HintedMovement.core]
        · intro d1 _ d2 _ hne z hz1 hz2
          split at hz1 <;> try (simp at hz1; done)
          split at hz2 <;> try (simp at hz2; done)
          simp [HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
      · rw [List.map_flatMap]
        apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
        · intro d _; split <;> simp [HintedMovement.core]
        · intro d1 _ d2 _ hne z hz1 hz2
          split at hz1 <;> try (simp at hz1; done)
          split at hz2 <;> try (simp at hz2; done)
          simp [HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
      · intro z hz1 hz2
        rw [List.map_flatMap, List.mem_flatMap] at hz1 hz2
        rcases hz1 with ⟨d1, _, hz1⟩; rcases hz2 with ⟨d2, _, hz2⟩
        split at hz1 <;> try (simp at hz1; done)
        split at hz2 <;> try (simp at hz2; done)
        simp [HintedMovement.core] at hz1 hz2
        rw [hz1] at hz2; cases hz2

private theorem core_of_mem_emit_move_promotions {pos : PositionAux} {turn : Color}
    {src : Square} {k : Kind} {dst : Square} {shouldReturnCheck : Bool} {z : Movement}
    (hz : z ∈ (Generated.emit_move_promotions pos turn src k dst shouldReturnCheck).map
      HintedMovement.core) :
    ∃ d p, z = .move src d p := by
  rw [List.mem_map] at hz
  rcases hz with ⟨hm, hMem, rfl⟩
  rcases (mem_emit_move_promotions_iff pos turn src k dst shouldReturnCheck hm).mp hMem with
    ⟨p, _, rfl, _, _⟩
  exact ⟨dst, p, rfl⟩

private theorem core_of_mem_emit_unpromotable_dests {pos : PositionAux} {turn : Color}
    {src : Square} {k : Kind} {dests : BitBoard} {shouldReturnCheck : Bool} {z : Movement}
    (hz : z ∈ (Generated.emit_unpromotable_dests pos turn src k dests shouldReturnCheck).map
      HintedMovement.core) :
    ∃ d p, z = .move src d p := by
  unfold Generated.emit_unpromotable_dests emit_moves_from emit_move at hz
  dsimp only [toIterList_bitboard] at hz
  split at hz
  · rw [List.map_flatMap, List.mem_flatMap] at hz
    rcases hz with ⟨d, _, h⟩; simp [HintedMovement.core] at h; exact ⟨d, false, h⟩
  · rw [List.map_flatMap, List.mem_flatMap] at hz
    rcases hz with ⟨d, _, h⟩; split at h <;> simp [HintedMovement.core] at h; exact ⟨d, false, h⟩

private theorem core_of_mem_emit_promotable_dests {pos : PositionAux} {turn : Color}
    {src : Square} {k pk : Kind} {dests : BitBoard} {shouldReturnCheck : Bool} {z : Movement}
    (hz : z ∈ (Generated.emit_promotable_dests pos turn src k pk dests shouldReturnCheck).map
      HintedMovement.core) :
    ∃ d p, z = .move src d p := by
  unfold Generated.emit_promotable_dests emit_moves_from emit_move at hz
  dsimp only [toIterList_bitboard] at hz
  split at hz <;> try (simp at hz; done)
  split at hz
  · rw [List.map_append, List.mem_append, List.map_flatMap, List.map_flatMap,
        List.mem_flatMap, List.mem_flatMap] at hz
    rcases hz with ⟨d, _, h⟩ | ⟨d, _, h⟩ <;> (simp [HintedMovement.core] at h; exact ⟨d, _, h⟩)
  · rw [List.map_append, List.mem_append, List.map_flatMap, List.map_flatMap,
        List.mem_flatMap, List.mem_flatMap] at hz
    rcases hz with ⟨d, _, h⟩ | ⟨d, _, h⟩ <;>
      (split at h <;> simp [HintedMovement.core] at h; exact ⟨d, _, h⟩)

-- Color-generic split bitboard characterizations
private theorem contains_non_king_turn_kind_bb {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec) {k : Kind} (hkNe : k ≠ .king) (sq : Square) :
    (((pos.color_bb pos.turn).without pos.must_turn_king_pos) &&& pos.kind_bb k).contains sq = true ↔
      pos.spec.board sq = .piece pos.turn k := by
  have ⟨htkAt, _, _⟩ := must_turn_king_pos_spec hValid
  rw [BitBoard.contains_and, BitBoard.contains_without, Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hCol, _⟩, hKind⟩
    rcases (contains_color_bb_iff_piece pos pos.turn sq).mp hCol with ⟨k', hCell⟩
    rw [contains_kind_bb, hCell, Cell.kind?, beq_iff_eq, Option.some.injEq] at hKind
    subst hKind; exact hCell
  · intro hCell
    have hNe : sq ≠ pos.must_turn_king_pos := by
      intro heq; rw [heq, htkAt] at hCell; cases hCell; exact hkNe rfl
    exact ⟨⟨(contains_color_bb_iff_piece pos pos.turn sq).mpr ⟨k, hCell⟩,
            by simp [beq_false_of_ne hNe]⟩,
           by simp [PositionAux.kind_bb, hCell, Cell.kind?]⟩

private theorem contains_non_king_turn_goldish {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec) (sq : Square) :
    (((pos.color_bb pos.turn).without pos.must_turn_king_pos) &&& pos.goldish).contains sq = true ↔
      ∃ k, pos.spec.board sq = .piece pos.turn k ∧ PositionAux.isGoldishKind k = true := by
  have ⟨htkAt, _, _⟩ := must_turn_king_pos_spec hValid
  rw [BitBoard.contains_and, BitBoard.contains_without, Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hCol, _⟩, hG⟩
    rcases (contains_color_bb_iff_piece pos pos.turn sq).mp hCol with ⟨k, hCell⟩
    simp only [PositionAux.goldish, BitBoard.contains_buildFromPred, hCell, Cell.kind?] at hG
    exact ⟨k, hCell, hG⟩
  · rintro ⟨k, hCell, hkG⟩
    have hNe : sq ≠ pos.must_turn_king_pos := by
      intro heq; rw [heq, htkAt] at hCell; cases hCell; simp [PositionAux.isGoldishKind] at hkG
    exact ⟨⟨(contains_color_bb_iff_piece pos pos.turn sq).mpr ⟨k, hCell⟩,
            by simp [beq_false_of_ne hNe]⟩,
           by simp [PositionAux.goldish, hCell, Cell.kind?, hkG]⟩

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

private theorem goldish_unpromotable_props {k : Kind}
    (hk : PositionAux.isGoldishKind k = true) (c : Color) (dst : Square) :
    k.promote = none ∧ Spec.isMovableDest c dst k = true ∧ k ≠ .king := by
  cases k <;> simp [PositionAux.isGoldishKind] at hk <;>
    cases c <;> simp [Kind.promote, Spec.isMovableDest, Spec.isBlackMovableDest, Color.isBlack]

private theorem lance_reachable_same_col (occ : BitBoard) (c : Color) (src dst : Square)
    (h : (lance_reachable occ c src).contains dst = true) :
    dst.col = src.col := by
  unfold lance_reachable at h
  rw [BitBoard.contains_buildFromPred, attacks_eq_power_and_clear, Bool.and_eq_true] at h
  have hp := h.1
  unfold power at hp
  rw [BitBoard.contains_buildFromPred] at hp
  unfold Spec.attacks at hp
  simp only [Spec.stepDirs, List.any_nil, Bool.false_or, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨d, hd, _, _, ⟨hc, _⟩, _⟩
  have hd1 : d.1 = 0 := by
    cases c <;> simp [Spec.slideDirs, Color.isBlack] at hd <;> subst hd <;> rfl
  rw [hd1, Int.mul_zero] at hc
  unfold Square.colInt at hc
  ext
  simp [Square.col]
  omega

private theorem bishop_or_ortho_src_eq_proBishop (pos : PositionAux) (turn : Color) (src dst : Square) :
    ((bishop_reachable pos.occupied_bb src ||| ortho_step_power src)).contains dst =
      Spec.attacks pos.spec.board turn .proBishop src dst := by
  rw [BitBoard.contains_or]
  unfold bishop_reachable ortho_step_power
  rw [BitBoard.contains_buildFromPred, BitBoard.contains_andNot,
      attacks_congr (occBoard_empty_eq pos), ← bishop_attacks_color_indep pos.spec.board turn,
      proBishop_attacks_eq]
  cases hb : Spec.attacks pos.spec.board turn .bishop src dst
  · simp only [Bool.false_or]
    cases hk : (king_power src).contains dst
    · simp
    · simp only [Bool.true_and]
      have hClear : Square.allSquares.all (fun m => !betweenPred src dst m || (pos.spec.board m == .empty)) = true := by
        rw [List.all_eq_true]; intro m _; rw [king_power_no_between hk]; rfl
      rw [bishop_attacks_color_indep pos.spec.board turn, attacks_eq_power_and_clear, hClear, Bool.and_true] at hb
      change (!((bishop_power src).contains dst)) = true
      unfold bishop_power
      rw [hb]
      rfl
  · simp

private theorem rook_or_diag_src_eq_proRook (pos : PositionAux) (turn : Color) (src dst : Square) :
    ((rook_reachable pos.occupied_bb src ||| diag_step_power src)).contains dst =
      Spec.attacks pos.spec.board turn .proRook src dst := by
  rw [BitBoard.contains_or]
  unfold rook_reachable diag_step_power
  rw [BitBoard.contains_buildFromPred, BitBoard.contains_andNot,
      attacks_congr (occBoard_empty_eq pos), ← rook_attacks_color_indep pos.spec.board turn,
      proRook_attacks_eq]
  cases hr : Spec.attacks pos.spec.board turn .rook src dst
  · simp only [Bool.false_or]
    cases hk : (king_power src).contains dst
    · simp
    · simp only [Bool.true_and]
      have hClear : Square.allSquares.all (fun m => !betweenPred src dst m || (pos.spec.board m == .empty)) = true := by
        rw [List.all_eq_true]; intro m _; rw [king_power_no_between hk]; rfl
      rw [rook_attacks_color_indep pos.spec.board turn, attacks_eq_power_and_clear, hClear, Bool.and_true] at hr
      change (!((rook_power src).contains dst)) = true
      unfold rook_power
      rw [hr]
      rfl
  · simp

theorem mem_gen_move_evasions_bulk_iff (pos : PositionAux)
    (hValid : Spec.ValidEvasionPos pos.spec)
    (target_mask : BitBoard) (shouldReturnCheck : Bool) (hm : HintedMovement) :
    hm ∈ callGenMoveEvasionsBulk pos target_mask shouldReturnCheck ↔
      ∃ src k dst promote fk,
        hm = .move src k dst promote (pos.get_kind dst) ∧
        target_mask.contains dst = true ∧
        pos.spec.board src = .piece pos.turn k ∧
        k ≠ .king ∧
        Spec.attacks pos.spec.board pos.turn k src dst = true ∧
        Generated.is_pin_compatible pos.must_turn_king_pos
          (Generated.compute_pinned_bb pos pos.turn pos.turn) src dst = true ∧
        ((promote = false ∧ fk = k ∧ Spec.isMovableDest pos.turn dst k = true) ∨
         (promote = true ∧ k.promote = some fk ∧
          (Spec.isPromotableSq pos.turn src = true ∨ Spec.isPromotableSq pos.turn dst = true))) ∧
        ((!shouldReturnCheck) || Generated.does_move_check_opponent pos pos.turn src fk dst) = true := by
  let turn := pos.turn
  let kp := pos.must_turn_king_pos
  let turn_bb := pos.color_bb turn
  let non_king_turn := turn_bb.without kp
  let pbb := Generated.compute_pinned_bb pos turn turn
  let occ := pos.occupied_bb
  let step1_cands := king_step_bb target_mask &&& non_king_turn
  have hPBMov : ∀ dst, Spec.isMovableDest turn dst .proBishop = true := by
    intro dst; cases turn <;> simp [Spec.isMovableDest, Spec.isBlackMovableDest, Color.isBlack]
  have hPRMov : ∀ dst, Spec.isMovableDest turn dst .proRook = true := by
    intro dst; cases turn <;> simp [Spec.isMovableDest, Spec.isBlackMovableDest, Color.isBlack]
  have hStep1OfPSG : ∀ {src dst : Square} {k : Kind},
      pos.spec.board src = .piece turn k →
      PositionAux.isPawnSilverGoldishKind k = true →
      target_mask.contains dst = true →
      (power turn src k).contains dst = true →
      step1_cands.contains src = true := by
    intro src dst k hCell hkPSG hTarg hPow
    have hkNe : k ≠ .king := by intro rfl; simp [PositionAux.isPawnSilverGoldishKind] at hkPSG
    have hNKT : non_king_turn.contains src = true := by
      have h := (contains_non_king_turn_kind_bb hValid hkNe src).mpr hCell
      rw [BitBoard.contains_and, Bool.and_eq_true] at h
      exact h.1
    have hKPSrc : (king_power src).contains dst = true := psg_power_sub_king_power turn k hkPSG src dst hPow
    have hKPDst : (king_power dst).contains src = true := (king_power_symm dst src).trans hKPSrc
    have hKS : (king_step_bb target_mask).contains src = true := by
      rw [contains_king_step_bb, List.any_eq_true]
      exact ⟨dst, (BitBoard.mem_toList _ dst).mpr hTarg, hKPDst⟩
    dsimp only [step1_cands]
    rw [BitBoard.contains_and, Bool.and_eq_true]
    exact ⟨hKS, hNKT⟩
  -- Helper for `if !gate.isEmpty then cands.toList.flatMap f else []` when `cands ⊆ gate`
  have hGateFlatMap : ∀ (gate cands : BitBoard) (f : Square → List HintedMovement),
      (∀ s, cands.contains s = true → gate.contains s = true) →
      ((hm ∈ if !gate.isEmpty then (IntoList.toIterList cands).flatMap f else []) ↔
        ∃ s, cands.contains s = true ∧ hm ∈ f s) := by
    intro gate cands f hSub
    dsimp only [toIterList_bitboard]
    by_cases hg : !gate.isEmpty
    · simp [hg, List.mem_flatMap, BitBoard.mem_toList]
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨s, hs, _⟩
      have hgT : gate.isEmpty = true := by cases he : gate.isEmpty <;> simp_all
      have hInG := hSub s hs
      rw [(BitBoard.isEmpty_eq_true_iff gate).mp hgT s] at hInG
      contradiction
  -- Characterize Step-1 section (Pawn ++ Silver ++ Goldish)
  have hStep1Sec : (hm ∈ if !step1_cands.isEmpty then
      (let pawn_zone := pawn_step_bb turn.opposite target_mask &&& step1_cands
       if !pawn_zone.isEmpty then
         (IntoList.toIterList (pawn_zone &&& pos.kind_bb .pawn)).flatMap (fun src =>
           let dst := pawn_advance_sq turn src
           if Generated.is_pin_compatible kp pbb src dst then
             Generated.emit_move_promotions pos turn src .pawn dst shouldReturnCheck
           else [])
       else []) ++
      ((let silver_zone := silver_step_bb turn.opposite target_mask &&& step1_cands
        if !silver_zone.isEmpty then
          (IntoList.toIterList (silver_zone &&& pos.kind_bb .silver)).flatMap (fun src =>
            let dests := Generated.restrict_by_pin (some kp) pbb src (silver_power turn src &&& target_mask)
            Generated.emit_promotable_dests pos turn src .silver .proSilver dests shouldReturnCheck)
        else []) ++
       (let gold_zone := gold_step_bb turn.opposite target_mask &&& step1_cands
        if !gold_zone.isEmpty then
          (IntoList.toIterList (gold_zone &&& pos.goldish)).flatMap (fun src =>
            let dests := Generated.restrict_by_pin (some kp) pbb src (gold_power turn src &&& target_mask)
            if !dests.isEmpty then
              Generated.emit_unpromotable_dests pos turn src (pos.must_get_kind src) dests shouldReturnCheck
            else [])
        else []))
    else []) ↔
      ∃ src k dst,
        PositionAux.isPawnSilverGoldishKind k = true ∧
        target_mask.contains dst = true ∧
        pos.spec.board src = .piece turn k ∧
        Spec.attacks pos.spec.board turn k src dst = true ∧
        Generated.is_pin_compatible kp pbb src dst = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src k dst shouldReturnCheck := by
    by_cases hs1 : !step1_cands.isEmpty
    · simp only [hs1, ↓reduceIte, List.mem_append]
      rw [hGateFlatMap _ _ _ (fun s hs => by rw [BitBoard.contains_and, Bool.and_eq_true] at hs; exact hs.1),
          hGateFlatMap _ _ _ (fun s hs => by rw [BitBoard.contains_and, Bool.and_eq_true] at hs; exact hs.1),
          hGateFlatMap _ _ _ (fun s hs => by rw [BitBoard.contains_and, Bool.and_eq_true] at hs; exact hs.1)]
      constructor
      · rintro (⟨src, hC, hIn⟩ | ⟨src, hC, hIn⟩ | ⟨src, hC, hIn⟩)
        · -- Pawn
          have hBoard : pos.spec.board src = .piece turn .pawn := by
            apply (contains_non_king_turn_kind_bb hValid (by decide) src).mp
            simp only [step1_cands, BitBoard.contains_and, Bool.and_eq_true] at hC ⊢
            exact ⟨hC.1.2.2, hC.2⟩
          have hPZ : (pawn_step_bb turn.opposite target_mask).contains src = true := by
            simp only [BitBoard.contains_and, Bool.and_eq_true] at hC; exact hC.1.1
          rcases (pawn_step_bb_iff_pawn_advance turn target_mask src).mp hPZ with ⟨dst, hTarg, hPow, hAdv⟩
          rw [hAdv] at hIn
          split at hIn <;> try (simp at hIn; done)
          next hPin =>
          have hAtt : Spec.attacks pos.spec.board turn .pawn src dst = true := by
            rw [attacks_non_line_eq_power _ turn .pawn rfl]; exact hPow
          exact ⟨src, .pawn, dst, rfl, hTarg, hBoard, hAtt, hPin, hIn⟩
        · -- Silver
          have hBoard : pos.spec.board src = .piece turn .silver := by
            apply (contains_non_king_turn_kind_bb hValid (by decide) src).mp
            simp only [step1_cands, BitBoard.contains_and, Bool.and_eq_true] at hC ⊢
            exact ⟨hC.1.2.2, hC.2⟩
          rcases (mem_emit_promotable_dests_iff pos turn src .silver .proSilver _ shouldReturnCheck rfl hm).mp hIn with
            ⟨dst, hDests, hEm⟩
          rw [restrict_by_pin_some_contains, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true] at hDests
          have hAtt : Spec.attacks pos.spec.board turn .silver src dst = true := by
            rw [attacks_non_line_eq_power _ turn .silver rfl]; exact hDests.1.1
          exact ⟨src, .silver, dst, rfl, hDests.1.2, hBoard, hAtt, hDests.2, hEm⟩
        · -- Goldish
          have hGoldSrc : ∃ k, pos.spec.board src = .piece turn k ∧ PositionAux.isGoldishKind k = true := by
            apply (contains_non_king_turn_goldish hValid src).mp
            simp only [step1_cands, BitBoard.contains_and, Bool.and_eq_true] at hC ⊢
            exact ⟨hC.1.2.2, hC.2⟩
          rcases hGoldSrc with ⟨k, hBoard, hkG⟩
          split at hIn <;> try (simp at hIn; done)
          have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hBoard, Cell.kind?]
          rw [hMust] at hIn
          have ⟨hNP, _, _⟩ := goldish_unpromotable_props hkG turn kp
          have hMovAll : ∀ d, Spec.isMovableDest turn d k = true :=
            fun d => (goldish_unpromotable_props hkG turn d).2.1
          rcases (mem_emit_unpromotable_dests_iff pos turn src k _ shouldReturnCheck hNP hMovAll hm).mp hIn with
            ⟨dst, hDests, hEm⟩
          rw [restrict_by_pin_some_contains, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true] at hDests
          have hAtt : Spec.attacks pos.spec.board turn k src dst = true := by
            rw [goldish_attacks_eq_gold _ turn k hkG, attacks_non_line_eq_power _ turn .gold rfl]
            exact hDests.1.1
          have hkPSG : PositionAux.isPawnSilverGoldishKind k = true := by
            cases k <;> simp [PositionAux.isGoldishKind, PositionAux.isPawnSilverGoldishKind] at hkG ⊢
          exact ⟨src, k, dst, hkPSG, hDests.1.2, hBoard, hAtt, hDests.2, hEm⟩
      · rintro ⟨src, k, dst, hkPSG, hTarg, hBoard, hAtt, hPin, hEm⟩
        have hnl : k.isLinePiece = false := by
          cases k <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.isLinePiece] at hkPSG ⊢
        have hPow : (power turn src k).contains dst = true := by
          rwa [← attacks_non_line_eq_power _ turn k hnl]
        have hS1 : step1_cands.contains src = true := hStep1OfPSG hBoard hkPSG hTarg hPow
        have hkSplit : k = .pawn ∨ k = .silver ∨ PositionAux.isGoldishKind k = true := by
          cases k <;> simp [PositionAux.isPawnSilverGoldishKind, PositionAux.isGoldishKind] at hkPSG ⊢
        rcases hkSplit with rfl | rfl | hkG
        · left
          have hAdv := ((pawn_advance_sq_spec turn src dst).mp hPow).2
          have hPZ : (pawn_step_bb turn.opposite target_mask).contains src = true :=
            (pawn_step_bb_iff_pawn_advance turn target_mask src).mpr ⟨dst, hTarg, hPow, hAdv⟩
          refine ⟨src, ?_, ?_⟩
          · simp [hPZ, hS1, PositionAux.kind_bb, hBoard, Cell.kind?]
          · simp [hAdv, hPin, hEm]
        · right; left
          have hSZ : (silver_step_bb turn.opposite target_mask).contains src = true := by
            rw [contains_silver_step_bb, List.any_eq_true]
            refine ⟨dst, (BitBoard.mem_toList _ dst).mpr hTarg, ?_⟩
            unfold silver_power; rwa [← power_opposite_symm turn .silver src dst]
          refine ⟨src, ?_, ?_⟩
          · simp [hSZ, hS1, PositionAux.kind_bb, hBoard, Cell.kind?]
          · rw [mem_emit_promotable_dests_iff _ _ _ _ _ _ _ rfl]
            refine ⟨dst, ?_, hEm⟩
            rw [restrict_by_pin_some_contains, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true]
            exact ⟨⟨hPow, hTarg⟩, hPin⟩
        · right; right
          have hPowG : (gold_power turn src).contains dst = true := by
            unfold gold_power; rwa [← goldish_power_eq_gold turn k hkG]
          have hGZ : (gold_step_bb turn.opposite target_mask).contains src = true := by
            rw [contains_gold_step_bb, List.any_eq_true]
            refine ⟨dst, (BitBoard.mem_toList _ dst).mpr hTarg, ?_⟩
            unfold gold_power at hPowG ⊢; rwa [← power_opposite_symm turn .gold src dst]
          refine ⟨src, ?_, ?_⟩
          · simp [hGZ, hS1, PositionAux.goldish, hBoard, Cell.kind?, hkG]
          · let dests := Generated.restrict_by_pin (some kp) pbb src (gold_power turn src &&& target_mask)
            have hInD : dests.contains dst = true := by
              dsimp only [dests]
              rw [restrict_by_pin_some_contains, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true]
              exact ⟨⟨hPowG, hTarg⟩, hPin⟩
            have hdNE : (!dests.isEmpty) = true := by
              rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]; exact ⟨dst, hInD⟩
            have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hBoard, Cell.kind?]
            dsimp only [dests] at hdNE
            simp only [hdNE, ↓reduceIte, hMust]
            have ⟨hNP, _, _⟩ := goldish_unpromotable_props hkG turn kp
            rw [mem_emit_unpromotable_dests_iff _ _ _ _ _ _ hNP (fun d => (goldish_unpromotable_props hkG turn d).2.1)]
            exact ⟨dst, hInD, hEm⟩
    · simp only [hs1, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨src, k, dst, hkPSG, hTarg, hBoard, hAtt, _, _⟩
      have hnl : k.isLinePiece = false := by
        cases k <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.isLinePiece] at hkPSG ⊢
      have hPow : (power turn src k).contains dst = true := by
        rwa [← attacks_non_line_eq_power _ turn k hnl]
      have hS1 := hStep1OfPSG hBoard hkPSG hTarg hPow
      have hE : step1_cands.isEmpty = true := by cases he : step1_cands.isEmpty <;> simp_all
      rw [(BitBoard.isEmpty_eq_true_iff _).mp hE src] at hS1; contradiction
  -- Knight section
  have hKnightSec : (hm ∈ (let knight_zone := knight_step_bb turn.opposite target_mask &&& non_king_turn
      if !knight_zone.isEmpty then
        (IntoList.toIterList (knight_zone &&& pos.kind_bb .knight)).flatMap (fun src =>
          let dests := Generated.restrict_by_pin (some kp) pbb src (knight_power turn src &&& target_mask)
          Generated.emit_promotable_dests pos turn src .knight .proKnight dests shouldReturnCheck)
      else [])) ↔
      ∃ src dst,
        target_mask.contains dst = true ∧
        pos.spec.board src = .piece turn .knight ∧
        Spec.attacks pos.spec.board turn .knight src dst = true ∧
        Generated.is_pin_compatible kp pbb src dst = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src .knight dst shouldReturnCheck := by
    rw [hGateFlatMap _ _ _ (fun s hs => by rw [BitBoard.contains_and, Bool.and_eq_true] at hs; exact hs.1)]
    constructor
    · rintro ⟨src, hC, hIn⟩
      have hBoard : pos.spec.board src = .piece turn .knight := by
        apply (contains_non_king_turn_kind_bb hValid (by decide) src).mp
        simp only [BitBoard.contains_and, Bool.and_eq_true] at hC ⊢
        exact ⟨hC.1.2, hC.2⟩
      rcases (mem_emit_promotable_dests_iff pos turn src .knight .proKnight _ shouldReturnCheck rfl hm).mp hIn with
        ⟨dst, hDests, hEm⟩
      rw [restrict_by_pin_some_contains, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true] at hDests
      have hAtt : Spec.attacks pos.spec.board turn .knight src dst = true := by
        rw [attacks_non_line_eq_power _ turn .knight rfl]; exact hDests.1.1
      exact ⟨src, dst, hDests.1.2, hBoard, hAtt, hDests.2, hEm⟩
    · rintro ⟨src, dst, hTarg, hBoard, hAtt, hPin, hEm⟩
      have hPow : (knight_power turn src).contains dst = true := by
        unfold knight_power; rwa [← attacks_non_line_eq_power _ turn .knight rfl]
      have hKZ : (knight_step_bb turn.opposite target_mask).contains src = true := by
        rw [contains_knight_step_bb, List.any_eq_true]
        refine ⟨dst, (BitBoard.mem_toList _ dst).mpr hTarg, ?_⟩
        unfold knight_power at hPow ⊢; rwa [← power_opposite_symm turn .knight src dst]
      have hNK : (non_king_turn &&& pos.kind_bb .knight).contains src = true :=
        (contains_non_king_turn_kind_bb hValid (by decide) src).mpr hBoard
      rw [BitBoard.contains_and, Bool.and_eq_true] at hNK
      refine ⟨src, by simp [hKZ, hNK.1, hNK.2], ?_⟩
      rw [mem_emit_promotable_dests_iff _ _ _ _ _ _ _ rfl]
      refine ⟨dst, ?_, hEm⟩
      rw [restrict_by_pin_some_contains, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hPow, hTarg⟩, hPin⟩
  -- Lance section
  have hLanceSec : (hm ∈ (let lance_turn := pos.kind_bb .lance &&& non_king_turn
      if !lance_turn.isEmpty then
        (IntoList.toIterList (lance_turn &&& target_mask.colMaskBb)).flatMap (fun src =>
          let dests := Generated.restrict_by_pin (some kp) pbb src (lance_reachable occ turn src &&& target_mask)
          Generated.emit_promotable_dests pos turn src .lance .proLance dests shouldReturnCheck)
      else [])) ↔
      ∃ src dst,
        target_mask.contains dst = true ∧
        pos.spec.board src = .piece turn .lance ∧
        Spec.attacks pos.spec.board turn .lance src dst = true ∧
        Generated.is_pin_compatible kp pbb src dst = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src .lance dst shouldReturnCheck := by
    rw [hGateFlatMap _ _ _ (fun s hs => by rw [BitBoard.contains_and, Bool.and_eq_true] at hs; exact hs.1)]
    constructor
    · rintro ⟨src, hC, hIn⟩
      have hBoard : pos.spec.board src = .piece turn .lance := by
        apply (contains_non_king_turn_kind_bb hValid (by decide) src).mp
        simp only [BitBoard.contains_and, Bool.and_eq_true] at hC ⊢
        exact ⟨hC.1.2, hC.1.1⟩
      rcases (mem_emit_promotable_dests_iff pos turn src .lance .proLance _ shouldReturnCheck rfl hm).mp hIn with
        ⟨dst, hDests, hEm⟩
      rw [restrict_by_pin_some_contains, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true] at hDests
      have hAtt : Spec.attacks pos.spec.board turn .lance src dst = true := by
        have hLR := hDests.1.1
        unfold lance_reachable at hLR
        rwa [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)] at hLR
      exact ⟨src, dst, hDests.1.2, hBoard, hAtt, hDests.2, hEm⟩
    · rintro ⟨src, dst, hTarg, hBoard, hAtt, hPin, hEm⟩
      have hLR : (lance_reachable occ turn src).contains dst = true := by
        unfold lance_reachable
        rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)]
        exact hAtt
      have hColEq := lance_reachable_same_col occ turn src dst hLR
      have hColMask : target_mask.colMaskBb.contains src = true := by
        rw [contains_colMaskBb, List.any_eq_true]
        exact ⟨dst, (BitBoard.mem_toList _ dst).mpr hTarg, beq_iff_eq.mpr hColEq⟩
      have hNK : (non_king_turn &&& pos.kind_bb .lance).contains src = true :=
        (contains_non_king_turn_kind_bb hValid (by decide) src).mpr hBoard
      rw [BitBoard.contains_and, Bool.and_eq_true] at hNK
      refine ⟨src, by simp [hNK.2, hNK.1, hColMask], ?_⟩
      rw [mem_emit_promotable_dests_iff _ _ _ _ _ _ _ rfl]
      refine ⟨dst, ?_, hEm⟩
      rw [restrict_by_pin_some_contains, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hLR, hTarg⟩, hPin⟩
  -- Bishopish section
  have hBishopSec : (hm ∈ (let promote_layer := pos.kind_bb_promote_layer
      let bishopish_turn := pos.bishopish &&& turn_bb
      if !bishopish_turn.isEmpty then
        let bishop_bb := bishopish_turn.andNot promote_layer
        let pro_bishop_bb := bishopish_turn &&& promote_layer
        (IntoList.toIterList bishop_bb).flatMap (fun src =>
          let dests := Generated.restrict_by_pin (some kp) pbb src (bishop_reachable occ src &&& target_mask)
          Generated.emit_promotable_dests pos turn src .bishop .proBishop dests shouldReturnCheck) ++
        (IntoList.toIterList pro_bishop_bb).flatMap (fun src =>
          let dests := Generated.restrict_by_pin (some kp) pbb src ((bishop_reachable occ src ||| ortho_step_power src) &&& target_mask)
          Generated.emit_unpromotable_dests pos turn src .proBishop dests shouldReturnCheck)
      else [])) ↔
      ∃ src k dst,
        (k = .bishop ∨ k = .proBishop) ∧
        target_mask.contains dst = true ∧
        pos.spec.board src = .piece turn k ∧
        Spec.attacks pos.spec.board turn k src dst = true ∧
        Generated.is_pin_compatible kp pbb src dst = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src k dst shouldReturnCheck := by
    dsimp only [toIterList_bitboard]
    let bishopish_turn := pos.bishopish &&& turn_bb
    by_cases hBT : !bishopish_turn.isEmpty
    · simp only [bishopish_turn, hBT, ↓reduceIte, List.mem_append, List.mem_flatMap, BitBoard.mem_toList]
      constructor
      · rintro (⟨src, hB, hIn⟩ | ⟨src, hPB, hIn⟩)
        · have hBoard := (contains_turn_bishop_bb pos turn src).mp hB
          rcases (mem_emit_promotable_dests_iff pos turn src .bishop .proBishop _ shouldReturnCheck rfl hm).mp hIn with
            ⟨dst, hDests, hEm⟩
          rw [restrict_by_pin_some_contains, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true] at hDests
          have hAtt : Spec.attacks pos.spec.board turn .bishop src dst = true := by
            have hBR := hDests.1.1
            unfold bishop_reachable at hBR
            rwa [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
                 ← bishop_attacks_color_indep pos.spec.board turn] at hBR
          exact ⟨src, .bishop, dst, Or.inl rfl, hDests.1.2, hBoard, hAtt, hDests.2, hEm⟩
        · have hBoard := (contains_turn_pro_bishop_bb pos turn src).mp hPB
          rcases (mem_emit_unpromotable_dests_iff pos turn src .proBishop _ shouldReturnCheck rfl hPBMov hm).mp hIn with
            ⟨dst, hDests, hEm⟩
          rw [restrict_by_pin_some_contains, BitBoard.contains_and, bishop_or_ortho_src_eq_proBishop,
              Bool.and_eq_true, Bool.and_eq_true] at hDests
          exact ⟨src, .proBishop, dst, Or.inr rfl, hDests.1.2, hBoard, hDests.1.1, hDests.2, hEm⟩
      · rintro ⟨src, k, dst, rfl | rfl, hTarg, hBoard, hAtt, hPin, hEm⟩
        · left
          refine ⟨src, (contains_turn_bishop_bb pos turn src).mpr hBoard, ?_⟩
          rw [mem_emit_promotable_dests_iff _ _ _ _ _ _ _ rfl]
          refine ⟨dst, ?_, hEm⟩
          rw [restrict_by_pin_some_contains, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨?_, hTarg⟩, hPin⟩
          unfold bishop_reachable
          rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
              ← bishop_attacks_color_indep pos.spec.board turn]
          exact hAtt
        · right
          refine ⟨src, (contains_turn_pro_bishop_bb pos turn src).mpr hBoard, ?_⟩
          rw [mem_emit_unpromotable_dests_iff _ _ _ _ _ _ rfl hPBMov]
          refine ⟨dst, ?_, hEm⟩
          rw [restrict_by_pin_some_contains, BitBoard.contains_and, bishop_or_ortho_src_eq_proBishop,
              Bool.and_eq_true, Bool.and_eq_true]
          exact ⟨⟨hAtt, hTarg⟩, hPin⟩
    · simp only [bishopish_turn, hBT, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨src, k, _, rfl | rfl, _, hBoard, _, _, _⟩ <;>
      · have hE : bishopish_turn.isEmpty = true := by cases he : bishopish_turn.isEmpty <;> simp_all
        have hIn : bishopish_turn.contains src = true := by
          rw [BitBoard.contains_and, Bool.and_eq_true]
          exact ⟨by simp [PositionAux.bishopish, hBoard, Cell.kind?, PositionAux.isBishopishKind],
                 (contains_color_bb_iff_piece pos turn src).mpr ⟨_, hBoard⟩⟩
        rw [(BitBoard.isEmpty_eq_true_iff _).mp hE src] at hIn; contradiction
  -- Rookish section
  have hRookSec : (hm ∈ (let promote_layer := pos.kind_bb_promote_layer
      let rookish_turn := pos.rookish &&& turn_bb
      if !rookish_turn.isEmpty then
        let rook_bb := rookish_turn.andNot promote_layer
        let pro_rook_bb := rookish_turn &&& promote_layer
        (IntoList.toIterList rook_bb).flatMap (fun src =>
          let dests := Generated.restrict_by_pin (some kp) pbb src (rook_reachable occ src &&& target_mask)
          Generated.emit_promotable_dests pos turn src .rook .proRook dests shouldReturnCheck) ++
        (IntoList.toIterList pro_rook_bb).flatMap (fun src =>
          let dests := Generated.restrict_by_pin (some kp) pbb src ((rook_reachable occ src ||| diag_step_power src) &&& target_mask)
          Generated.emit_unpromotable_dests pos turn src .proRook dests shouldReturnCheck)
      else [])) ↔
      ∃ src k dst,
        (k = .rook ∨ k = .proRook) ∧
        target_mask.contains dst = true ∧
        pos.spec.board src = .piece turn k ∧
        Spec.attacks pos.spec.board turn k src dst = true ∧
        Generated.is_pin_compatible kp pbb src dst = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src k dst shouldReturnCheck := by
    dsimp only [toIterList_bitboard]
    let rookish_turn := pos.rookish &&& turn_bb
    by_cases hRT : !rookish_turn.isEmpty
    · simp only [rookish_turn, hRT, ↓reduceIte, List.mem_append, List.mem_flatMap, BitBoard.mem_toList]
      constructor
      · rintro (⟨src, hR, hIn⟩ | ⟨src, hPR, hIn⟩)
        · have hBoard := (contains_turn_rook_bb pos turn src).mp hR
          rcases (mem_emit_promotable_dests_iff pos turn src .rook .proRook _ shouldReturnCheck rfl hm).mp hIn with
            ⟨dst, hDests, hEm⟩
          rw [restrict_by_pin_some_contains, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true] at hDests
          have hAtt : Spec.attacks pos.spec.board turn .rook src dst = true := by
            have hRR := hDests.1.1
            unfold rook_reachable at hRR
            rwa [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
                 ← rook_attacks_color_indep pos.spec.board turn] at hRR
          exact ⟨src, .rook, dst, Or.inl rfl, hDests.1.2, hBoard, hAtt, hDests.2, hEm⟩
        · have hBoard := (contains_turn_pro_rook_bb pos turn src).mp hPR
          rcases (mem_emit_unpromotable_dests_iff pos turn src .proRook _ shouldReturnCheck rfl hPRMov hm).mp hIn with
            ⟨dst, hDests, hEm⟩
          rw [restrict_by_pin_some_contains, BitBoard.contains_and, rook_or_diag_src_eq_proRook,
              Bool.and_eq_true, Bool.and_eq_true] at hDests
          exact ⟨src, .proRook, dst, Or.inr rfl, hDests.1.2, hBoard, hDests.1.1, hDests.2, hEm⟩
      · rintro ⟨src, k, dst, rfl | rfl, hTarg, hBoard, hAtt, hPin, hEm⟩
        · left
          refine ⟨src, (contains_turn_rook_bb pos turn src).mpr hBoard, ?_⟩
          rw [mem_emit_promotable_dests_iff _ _ _ _ _ _ _ rfl]
          refine ⟨dst, ?_, hEm⟩
          rw [restrict_by_pin_some_contains, BitBoard.contains_and, Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨?_, hTarg⟩, hPin⟩
          unfold rook_reachable
          rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
              ← rook_attacks_color_indep pos.spec.board turn]
          exact hAtt
        · right
          refine ⟨src, (contains_turn_pro_rook_bb pos turn src).mpr hBoard, ?_⟩
          rw [mem_emit_unpromotable_dests_iff _ _ _ _ _ _ rfl hPRMov]
          refine ⟨dst, ?_, hEm⟩
          rw [restrict_by_pin_some_contains, BitBoard.contains_and, rook_or_diag_src_eq_proRook,
              Bool.and_eq_true, Bool.and_eq_true]
          exact ⟨⟨hAtt, hTarg⟩, hPin⟩
    · simp only [rookish_turn, hRT, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨src, k, _, rfl | rfl, _, hBoard, _, _, _⟩ <;>
      · have hE : rookish_turn.isEmpty = true := by cases he : rookish_turn.isEmpty <;> simp_all
        have hIn : rookish_turn.contains src = true := by
          rw [BitBoard.contains_and, Bool.and_eq_true]
          exact ⟨by simp [PositionAux.rookish, hBoard, Cell.kind?, PositionAux.isRookishKind],
                 (contains_color_bb_iff_piece pos turn src).mpr ⟨_, hBoard⟩⟩
        rw [(BitBoard.isEmpty_eq_true_iff _).mp hE src] at hIn; contradiction
  unfold callGenMoveEvasionsBulk Generated.gen_move_evasions_bulk
  dsimp only
  simp only [List.mem_append]
  dsimp only at hStep1Sec hKnightSec hLanceSec hBishopSec hRookSec
  rw [hStep1Sec, hKnightSec, hLanceSec, hBishopSec, hRookSec]
  suffices hMid :
      ((∃ src k dst, PositionAux.isPawnSilverGoldishKind k = true ∧ target_mask.contains dst = true ∧
          pos.spec.board src = .piece turn k ∧ Spec.attacks pos.spec.board turn k src dst = true ∧
          Generated.is_pin_compatible kp pbb src dst = true ∧ hm ∈ Generated.emit_move_promotions pos turn src k dst shouldReturnCheck) ∨
       (∃ src dst, target_mask.contains dst = true ∧ pos.spec.board src = .piece turn .knight ∧
          Spec.attacks pos.spec.board turn .knight src dst = true ∧
          Generated.is_pin_compatible kp pbb src dst = true ∧ hm ∈ Generated.emit_move_promotions pos turn src .knight dst shouldReturnCheck) ∨
       (∃ src dst, target_mask.contains dst = true ∧ pos.spec.board src = .piece turn .lance ∧
          Spec.attacks pos.spec.board turn .lance src dst = true ∧
          Generated.is_pin_compatible kp pbb src dst = true ∧ hm ∈ Generated.emit_move_promotions pos turn src .lance dst shouldReturnCheck) ∨
       (∃ src k dst, (k = .bishop ∨ k = .proBishop) ∧ target_mask.contains dst = true ∧
          pos.spec.board src = .piece turn k ∧ Spec.attacks pos.spec.board turn k src dst = true ∧
          Generated.is_pin_compatible kp pbb src dst = true ∧ hm ∈ Generated.emit_move_promotions pos turn src k dst shouldReturnCheck) ∨
       (∃ src k dst, (k = .rook ∨ k = .proRook) ∧ target_mask.contains dst = true ∧
          pos.spec.board src = .piece turn k ∧ Spec.attacks pos.spec.board turn k src dst = true ∧
          Generated.is_pin_compatible kp pbb src dst = true ∧ hm ∈ Generated.emit_move_promotions pos turn src k dst shouldReturnCheck)) ↔
      (∃ src k dst, target_mask.contains dst = true ∧ pos.spec.board src = .piece turn k ∧ k ≠ .king ∧
        Spec.attacks pos.spec.board turn k src dst = true ∧
        Generated.is_pin_compatible kp pbb src dst = true ∧
        hm ∈ Generated.emit_move_promotions pos turn src k dst shouldReturnCheck) by
    rw [hMid]
    constructor
    · rintro ⟨src, k, dst, hTarg, hBoard, hkNe, hAtt, hPin, hEm⟩
      rcases (mem_emit_move_promotions_iff pos turn src k dst shouldReturnCheck hm).mp hEm with
        ⟨promote, fk, rfl, hProm, hChk⟩
      exact ⟨src, k, dst, promote, fk, rfl, hTarg, hBoard, hkNe, hAtt, hPin, hProm, hChk⟩
    · rintro ⟨src, k, dst, promote, fk, rfl, hTarg, hBoard, hkNe, hAtt, hPin, hProm, hChk⟩
      exact ⟨src, k, dst, hTarg, hBoard, hkNe, hAtt, hPin,
        (mem_emit_move_promotions_iff pos turn src k dst shouldReturnCheck _).mpr ⟨promote, fk, rfl, hProm, hChk⟩⟩
  constructor
  · rintro (⟨s, k, d, hPSG, hT, hB, hA, hP, hE⟩ |
            ⟨s, d, hT, hB, hA, hP, hE⟩ |
            ⟨s, d, hT, hB, hA, hP, hE⟩ |
            ⟨s, k, d, hBP, hT, hB, hA, hP, hE⟩ |
            ⟨s, k, d, hRP, hT, hB, hA, hP, hE⟩)
    · refine ⟨s, k, d, hT, hB, ?_, hA, hP, hE⟩
      intro rfl; simp [PositionAux.isPawnSilverGoldishKind] at hPSG
    · exact ⟨s, .knight, d, hT, hB, by decide, hA, hP, hE⟩
    · exact ⟨s, .lance, d, hT, hB, by decide, hA, hP, hE⟩
    · refine ⟨s, k, d, hT, hB, ?_, hA, hP, hE⟩; rcases hBP with rfl | rfl <;> decide
    · refine ⟨s, k, d, hT, hB, ?_, hA, hP, hE⟩; rcases hRP with rfl | rfl <;> decide
  · rintro ⟨s, k, d, hT, hB, hkNe, hA, hP, hE⟩
    cases k with
    | king => exact absurd rfl hkNe
    | pawn | silver | gold | proPawn | proLance | proKnight | proSilver =>
        exact Or.inl ⟨s, _, d, rfl, hT, hB, hA, hP, hE⟩
    | knight =>
        exact Or.inr (Or.inl ⟨s, d, hT, hB, hA, hP, hE⟩)
    | lance =>
        exact Or.inr (Or.inr (Or.inl ⟨s, d, hT, hB, hA, hP, hE⟩))
    | bishop =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, .bishop, d, Or.inl rfl, hT, hB, hA, hP, hE⟩)))
    | proBishop =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s, .proBishop, d, Or.inr rfl, hT, hB, hA, hP, hE⟩)))
    | rook =>
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s, .rook, d, Or.inl rfl, hT, hB, hA, hP, hE⟩)))
    | proRook =>
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨s, .proRook, d, Or.inr rfl, hT, hB, hA, hP, hE⟩)))

-- Tag-based linear-time `Nodup` across the 9 piece-kind blocks of `gen_move_evasions_bulk`
private def bulkSrcTag (pos : PositionAux) (src : Square) : Option Nat :=
  match pos.spec.board src with
  | .piece c k =>
      if c == pos.turn then
        match k with
        | .pawn => some 0
        | .silver => some 1
        | .gold | .proPawn | .proLance | .proKnight | .proSilver => some 2
        | .knight => some 3
        | .lance => some 4
        | .bishop => some 5
        | .proBishop => some 6
        | .rook => some 7
        | .proRook => some 8
        | .king => none
      else none
  | _ => none

private def bulkMoveTag (pos : PositionAux) : Movement → Option Nat
  | .move src _ _ => bulkSrcTag pos src
  | .drop _ _ => none

private def CoreTaggedRange (pos : PositionAux) (lo hi : Nat) (l : List HintedMovement) : Prop :=
  (l.map HintedMovement.core).Nodup ∧
  ∀ z ∈ l.map HintedMovement.core, ∃ j, lo ≤ j ∧ j ≤ hi ∧ bulkMoveTag pos z = some j

private theorem coreTaggedRange_if {pos : PositionAux} {lo hi : Nat} {cond : Bool}
    {l : List HintedMovement} (h : CoreTaggedRange pos lo hi l) :
    CoreTaggedRange pos lo hi (if cond then l else []) := by
  cases cond
  · exact ⟨by simp, by intro z hz; simp at hz⟩
  · simpa using h

private theorem coreTaggedRange_append {pos : PositionAux} {lo1 hi1 lo2 hi2 : Nat}
    {l1 l2 : List HintedMovement} (hLt : lo1 ≤ hi1 ∧ hi1 < lo2 ∧ lo2 ≤ hi2)
    (h1 : CoreTaggedRange pos lo1 hi1 l1)
    (h2 : CoreTaggedRange pos lo2 hi2 l2) :
    CoreTaggedRange pos lo1 hi2 (l1 ++ l2) := by
  unfold CoreTaggedRange at h1 h2 ⊢
  rw [List.map_append]
  refine ⟨nodup_append_disjoint h1.1 h2.1 ?_, ?_⟩
  · intro z hz1 hz2
    rcases h1.2 z hz1 with ⟨j1, _, hj1Hi, htz1⟩
    rcases h2.2 z hz2 with ⟨j2, hj2Lo, _, htz2⟩
    rw [htz1] at htz2
    cases htz2
    omega
  · intro z hz
    rw [List.mem_append] at hz
    rcases hz with hz1 | hz2
    · rcases h1.2 z hz1 with ⟨j, hlo, hhi, htz⟩
      exact ⟨j, hlo, by omega, htz⟩
    · rcases h2.2 z hz2 with ⟨j, hlo, hhi, htz⟩
      exact ⟨j, by omega, hhi, htz⟩

private theorem nodup_bulk_cands_loop (pos : PositionAux) (cands : BitBoard)
    (body : Square → List HintedMovement) (tag : Nat)
    (hBodyNd : ∀ s, ((body s).map HintedMovement.core).Nodup)
    (hBodySrc : ∀ s z, z ∈ (body s).map HintedMovement.core → ∃ d p, z = .move s d p)
    (hTag : ∀ s, cands.contains s = true → bulkSrcTag pos s = some tag) :
    CoreTaggedRange pos tag tag ((IntoList.toIterList cands).flatMap body) := by
  unfold CoreTaggedRange
  dsimp only [toIterList_bitboard]
  constructor
  · rw [List.map_flatMap]
    apply nodup_flatMap_disjoint (BitBoard.nodup_toList cands)
    · intro s _; exact hBodyNd s
    · intro s1 _ s2 _ hsne z hz1 hz2
      rcases hBodySrc s1 z hz1 with ⟨_, _, rfl⟩
      rcases hBodySrc s2 _ hz2 with ⟨_, _, heq⟩
      cases heq; exact hsne rfl
  · intro z hz
    rw [List.map_flatMap, List.mem_flatMap] at hz
    rcases hz with ⟨s, hs, hzs⟩
    rcases hBodySrc s z hzs with ⟨d, p, rfl⟩
    exact ⟨tag, Nat.le_refl tag, Nat.le_refl tag, hTag s ((BitBoard.mem_toList cands s).mp hs)⟩

theorem nodup_gen_move_evasions_bulk_core {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    (target_mask : BitBoard) (shouldReturnCheck : Bool) :
    ((callGenMoveEvasionsBulk pos target_mask shouldReturnCheck).map HintedMovement.core).Nodup := by
  let turn := pos.turn
  let kp := pos.must_turn_king_pos
  let turn_bb := pos.color_bb turn
  let non_king_turn := turn_bb.without kp
  let pbb := Generated.compute_pinned_bb pos turn turn
  let occ := pos.occupied_bb
  let step1_cands := king_step_bb target_mask &&& non_king_turn
  -- Step 1 blocks (tags 0, 1, 2)
  have b0 := coreTaggedRange_if (cond := !(pawn_step_bb turn.opposite target_mask &&& step1_cands).isEmpty) <|
    nodup_bulk_cands_loop pos ((pawn_step_bb turn.opposite target_mask &&& step1_cands) &&& pos.kind_bb .pawn)
      (fun src =>
        let dst := pawn_advance_sq turn src
        if Generated.is_pin_compatible kp pbb src dst then
          Generated.emit_move_promotions pos turn src .pawn dst shouldReturnCheck
        else []) 0
      (fun s => by dsimp; split; exact nodup_emit_move_promotions_core pos turn s .pawn _ shouldReturnCheck; simp)
      (fun s z hz => by
        change z ∈ (if Generated.is_pin_compatible kp pbb s (pawn_advance_sq turn s) then
            Generated.emit_move_promotions pos turn s .pawn (pawn_advance_sq turn s) shouldReturnCheck
          else []).map HintedMovement.core at hz
        split at hz <;> try (simp at hz; done)
        exact core_of_mem_emit_move_promotions hz)
      (fun s hs => by
        have hb : pos.spec.board s = .piece pos.turn .pawn := by
          apply (contains_non_king_turn_kind_bb hValid (by decide) s).mp
          simp only [step1_cands, non_king_turn, turn_bb, turn, kp, BitBoard.contains_and, Bool.and_eq_true] at hs ⊢
          exact ⟨hs.1.2.2, hs.2⟩
        simp [bulkSrcTag, hb])
  have b1 := coreTaggedRange_if (cond := !(silver_step_bb turn.opposite target_mask &&& step1_cands).isEmpty) <|
    nodup_bulk_cands_loop pos ((silver_step_bb turn.opposite target_mask &&& step1_cands) &&& pos.kind_bb .silver)
      (fun src =>
        let dests := Generated.restrict_by_pin (some kp) pbb src (silver_power turn src &&& target_mask)
        Generated.emit_promotable_dests pos turn src .silver .proSilver dests shouldReturnCheck) 1
      (fun s => nodup_emit_promotable_dests_core pos turn s .silver .proSilver _ shouldReturnCheck)
      (fun s z hz => core_of_mem_emit_promotable_dests hz)
      (fun s hs => by
        have hb : pos.spec.board s = .piece pos.turn .silver := by
          apply (contains_non_king_turn_kind_bb hValid (by decide) s).mp
          simp only [step1_cands, non_king_turn, turn_bb, turn, kp, BitBoard.contains_and, Bool.and_eq_true] at hs ⊢
          exact ⟨hs.1.2.2, hs.2⟩
        simp [bulkSrcTag, hb])
  have b2 := coreTaggedRange_if (cond := !(gold_step_bb turn.opposite target_mask &&& step1_cands).isEmpty) <|
    nodup_bulk_cands_loop pos ((gold_step_bb turn.opposite target_mask &&& step1_cands) &&& pos.goldish)
      (fun src =>
        let dests := Generated.restrict_by_pin (some kp) pbb src (gold_power turn src &&& target_mask)
        if !dests.isEmpty then
          Generated.emit_unpromotable_dests pos turn src (pos.must_get_kind src) dests shouldReturnCheck
        else []) 2
      (fun s => by dsimp; split; exact nodup_emit_unpromotable_dests_core pos turn s _ _ shouldReturnCheck; simp)
      (fun s z hz => by
        let dests := Generated.restrict_by_pin (some kp) pbb s (gold_power turn s &&& target_mask)
        change z ∈ (if !dests.isEmpty then
            Generated.emit_unpromotable_dests pos turn s (pos.must_get_kind s) dests shouldReturnCheck
          else []).map HintedMovement.core at hz
        split at hz <;> try (simp at hz; done)
        exact core_of_mem_emit_unpromotable_dests hz)
      (fun s hs => by
        have hg : ∃ k, pos.spec.board s = .piece pos.turn k ∧ PositionAux.isGoldishKind k = true := by
          apply (contains_non_king_turn_goldish hValid s).mp
          simp only [step1_cands, non_king_turn, turn_bb, turn, kp, BitBoard.contains_and, Bool.and_eq_true] at hs ⊢
          exact ⟨hs.1.2.2, hs.2⟩
        rcases hg with ⟨k, hb, hkG⟩
        cases k <;> simp [PositionAux.isGoldishKind] at hkG <;> simp [bulkSrcTag, hb])
  -- Knight (tag 3)
  have b3 := coreTaggedRange_if (cond := !(knight_step_bb turn.opposite target_mask &&& non_king_turn).isEmpty) <|
    nodup_bulk_cands_loop pos ((knight_step_bb turn.opposite target_mask &&& non_king_turn) &&& pos.kind_bb .knight)
      (fun src =>
        let dests := Generated.restrict_by_pin (some kp) pbb src (knight_power turn src &&& target_mask)
        Generated.emit_promotable_dests pos turn src .knight .proKnight dests shouldReturnCheck) 3
      (fun s => nodup_emit_promotable_dests_core pos turn s .knight .proKnight _ shouldReturnCheck)
      (fun s z hz => core_of_mem_emit_promotable_dests hz)
      (fun s hs => by
        have hb : pos.spec.board s = .piece pos.turn .knight := by
          apply (contains_non_king_turn_kind_bb hValid (by decide) s).mp
          simp only [non_king_turn, turn_bb, turn, kp, BitBoard.contains_and, Bool.and_eq_true] at hs ⊢
          exact ⟨hs.1.2, hs.2⟩
        simp [bulkSrcTag, hb])
  -- Lance (tag 4)
  have b4 := coreTaggedRange_if (cond := !(pos.kind_bb .lance &&& non_king_turn).isEmpty) <|
    nodup_bulk_cands_loop pos ((pos.kind_bb .lance &&& non_king_turn) &&& target_mask.colMaskBb)
      (fun src =>
        let dests := Generated.restrict_by_pin (some kp) pbb src (lance_reachable occ turn src &&& target_mask)
        Generated.emit_promotable_dests pos turn src .lance .proLance dests shouldReturnCheck) 4
      (fun s => nodup_emit_promotable_dests_core pos turn s .lance .proLance _ shouldReturnCheck)
      (fun s z hz => core_of_mem_emit_promotable_dests hz)
      (fun s hs => by
        have hb : pos.spec.board s = .piece pos.turn .lance := by
          apply (contains_non_king_turn_kind_bb hValid (by decide) s).mp
          simp only [non_king_turn, turn_bb, turn, kp, BitBoard.contains_and, Bool.and_eq_true] at hs ⊢
          exact ⟨hs.1.2, hs.1.1⟩
        simp [bulkSrcTag, hb])
  -- Bishop & ProBishop (tags 5, 6)
  have b5 := nodup_bulk_cands_loop pos ((pos.bishopish &&& turn_bb).andNot pos.kind_bb_promote_layer)
    (fun src =>
      let dests := Generated.restrict_by_pin (some kp) pbb src (bishop_reachable occ src &&& target_mask)
      Generated.emit_promotable_dests pos turn src .bishop .proBishop dests shouldReturnCheck) 5
    (fun s => nodup_emit_promotable_dests_core pos turn s .bishop .proBishop _ shouldReturnCheck)
    (fun s z hz => core_of_mem_emit_promotable_dests hz)
    (fun s hs => by
      have hb := (contains_turn_bishop_bb pos pos.turn s).mp hs
      simp [bulkSrcTag, hb])
  have b6 := nodup_bulk_cands_loop pos ((pos.bishopish &&& turn_bb) &&& pos.kind_bb_promote_layer)
    (fun src =>
      let dests := Generated.restrict_by_pin (some kp) pbb src ((bishop_reachable occ src ||| ortho_step_power src) &&& target_mask)
      Generated.emit_unpromotable_dests pos turn src .proBishop dests shouldReturnCheck) 6
    (fun s => nodup_emit_unpromotable_dests_core pos turn s .proBishop _ shouldReturnCheck)
    (fun s z hz => core_of_mem_emit_unpromotable_dests hz)
    (fun s hs => by
      have hb := (contains_turn_pro_bishop_bb pos pos.turn s).mp hs
      simp [bulkSrcTag, hb])
  -- Rook & ProRook (tags 7, 8)
  have b7 := nodup_bulk_cands_loop pos ((pos.rookish &&& turn_bb).andNot pos.kind_bb_promote_layer)
    (fun src =>
      let dests := Generated.restrict_by_pin (some kp) pbb src (rook_reachable occ src &&& target_mask)
      Generated.emit_promotable_dests pos turn src .rook .proRook dests shouldReturnCheck) 7
    (fun s => nodup_emit_promotable_dests_core pos turn s .rook .proRook _ shouldReturnCheck)
    (fun s z hz => core_of_mem_emit_promotable_dests hz)
    (fun s hs => by
      have hb := (contains_turn_rook_bb pos pos.turn s).mp hs
      simp [bulkSrcTag, hb])
  have b8 := nodup_bulk_cands_loop pos ((pos.rookish &&& turn_bb) &&& pos.kind_bb_promote_layer)
    (fun src =>
      let dests := Generated.restrict_by_pin (some kp) pbb src ((rook_reachable occ src ||| diag_step_power src) &&& target_mask)
      Generated.emit_unpromotable_dests pos turn src .proRook dests shouldReturnCheck) 8
    (fun s => nodup_emit_unpromotable_dests_core pos turn s .proRook _ shouldReturnCheck)
    (fun s z hz => core_of_mem_emit_unpromotable_dests hz)
    (fun s hs => by
      have hb := (contains_turn_pro_rook_bb pos pos.turn s).mp hs
      simp [bulkSrcTag, hb])
  have c012 := coreTaggedRange_if (cond := !step1_cands.isEmpty)
    (coreTaggedRange_append (by decide) b0 (coreTaggedRange_append (by decide) b1 b2))
  have c56 := coreTaggedRange_if (cond := !(pos.bishopish &&& turn_bb).isEmpty)
    (coreTaggedRange_append (by decide) b5 b6)
  have c78 := coreTaggedRange_if (cond := !(pos.rookish &&& turn_bb).isEmpty)
    (coreTaggedRange_append (by decide) b7 b8)
  exact (coreTaggedRange_append (by decide) c012
    (coreTaggedRange_append (by decide) b3
      (coreTaggedRange_append (by decide) b4
        (coreTaggedRange_append (by decide) c56 c78)))).1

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

private theorem core_of_mem_gen_move_evasions_bulk {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    {target_mask : BitBoard} {shouldReturnCheck : Bool} {z : Movement}
    (hz : z ∈ (callGenMoveEvasionsBulk pos target_mask shouldReturnCheck).map HintedMovement.core) :
    ∃ src dst p, z = .move src dst p ∧ src ≠ pos.must_turn_king_pos := by
  have ⟨htkAt, _, _⟩ := must_turn_king_pos_spec hValid
  rw [List.mem_map] at hz
  rcases hz with ⟨hm, hMem, rfl⟩
  rcases (mem_gen_move_evasions_bulk_iff pos hValid target_mask shouldReturnCheck hm).mp hMem with
    ⟨src, k, dst, promote, _, rfl, _, hCell, hkNeKing, _⟩
  refine ⟨src, dst, promote, rfl, ?_⟩
  intro heq
  rw [heq, htkAt] at hCell
  cases hCell
  exact hkNeKing rfl

private theorem core_of_mem_gen_king_evasions {pos : PositionAux}
    {shouldReturnCheck : Bool} {z : Movement}
    (hz : z ∈ (Generated.gen_king_evasions pos shouldReturnCheck).map HintedMovement.core) :
    ∃ dst, z = .move pos.must_turn_king_pos dst false := by
  rcases gen_king_evasions_shape pos shouldReturnCheck with ⟨safe_dests, hEq⟩
  rw [hEq] at hz
  unfold emit_moves_from emit_move at hz
  split at hz
  · rw [List.map_flatMap, List.mem_flatMap] at hz
    rcases hz with ⟨dst, _, hIn⟩
    simp [HintedMovement.core] at hIn; exact ⟨dst, hIn⟩
  · rw [List.map_flatMap, List.mem_flatMap] at hz
    rcases hz with ⟨dst, _, hIn⟩
    split at hIn <;> simp [HintedMovement.core] at hIn
    exact ⟨dst, hIn⟩

theorem nodup_gen_evasions_core {pos : PositionAux}
    (hValid : Spec.ValidEvasionPos pos.spec)
    (att : Attacker) (shouldReturnCheck : Bool) :
    ((Generated.gen_evasions pos att shouldReturnCheck).map HintedMovement.core).Nodup := by
  let turn := pos.turn
  let king_pos := pos.must_turn_king_pos
  let non_king_turn := (pos.color_bb turn).without king_pos
  unfold Generated.gen_evasions
  dsimp only
  change (((Generated.gen_king_evasions pos shouldReturnCheck) ++
    (if !att.has_double_check then
      if att.first_kind.isLinePiece then
        Generated.gen_interposition_drops pos turn king_pos att.first_pos shouldReturnCheck ++
          (if !non_king_turn.isEmpty then
            callGenMoveEvasionsBulk pos
              ((Generated.checker_between king_pos att.first_pos att.first_kind).withSq att.first_pos)
              shouldReturnCheck
          else [])
      else
        if !non_king_turn.isEmpty then
          callGenMoveEvasionsBulk pos (BitBoard.EMPTY.withSq att.first_pos) shouldReturnCheck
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
          · exact nodup_gen_move_evasions_bulk_core hValid _ shouldReturnCheck
          · simp
        · intro z hzDrop hzMoves
          rcases core_of_mem_gen_interposition_drops hzDrop with ⟨_, _, rfl, _⟩
          split at hzMoves <;> try (simp at hzMoves; done)
          rcases core_of_mem_gen_move_evasions_bulk hValid hzMoves with ⟨_, _, _, heq, _⟩
          cases heq
      · split
        · exact nodup_gen_move_evasions_bulk_core hValid _ shouldReturnCheck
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
        rcases core_of_mem_gen_move_evasions_bulk hValid hzMoves with ⟨_, _, _, heq, hne⟩
        cases heq; exact hne rfl
    · split at hzNonKing <;> try (simp at hzNonKing; done)
      rcases core_of_mem_gen_move_evasions_bulk hValid hzNonKing with ⟨_, _, _, heq, hne⟩
      cases heq; exact hne rfl

end Fmrs.Proofs
