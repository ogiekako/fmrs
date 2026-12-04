import Fmrs.Primitives

namespace Fmrs.Proofs

/-!
# Geometric & Piece Attack Lemmas (`Geometry.lean`)

Universal characterization of `Spec.attacks` via `power` and `betweenPred`,
symmetry between Black and White attacks, dead-square safety of reverse checks,
collinearity/ray lemmas for pin & discovered-check reasoning, line-piece `between`
correspondence, and direct-check invariance across moves.
-/

private theorem nat_max_eq_ite (x y : Nat) : Nat.max x y = if x ≤ y then y else x := rfl

@[simp] theorem colInt_bounds (sq : Square) : 0 ≤ sq.colInt ∧ sq.colInt < 9 := by
  unfold Square.colInt
  omega

@[simp] theorem rowInt_bounds (sq : Square) : 0 ≤ sq.rowInt ∧ sq.rowInt < 9 := by
  unfold Square.rowInt
  omega

@[simp] theorem colInt_mkColRow (c r : Fin 9) : (Square.mkColRow c r).colInt = c.val := by
  unfold Square.colInt Square.mkColRow
  dsimp only
  omega

@[simp] theorem rowInt_mkColRow (c r : Fin 9) : (Square.mkColRow c r).rowInt = r.val := by
  unfold Square.rowInt Square.mkColRow
  dsimp only
  omega

theorem eq_of_colInt_rowInt_eq {a b : Square}
    (hc : a.colInt = b.colInt) (hr : a.rowInt = b.rowInt) : a = b := by
  unfold Square.colInt at hc
  unfold Square.rowInt at hr
  apply Fin.eq_of_val_eq
  omega

theorem col_eq_of_colInt_eq {a b : Square} (hc : a.colInt = b.colInt) : a.col = b.col := by
  unfold Square.colInt at hc
  unfold Square.col
  apply Fin.eq_of_val_eq
  dsimp only
  omega

theorem row_eq_of_rowInt_eq {a b : Square} (hr : a.rowInt = b.rowInt) : a.row = b.row := by
  unfold Square.rowInt at hr
  unfold Square.row
  apply Fin.eq_of_val_eq
  dsimp only
  omega

theorem sqAtInt_eq_some_iff (c r : Int) (sq : Square) :
    Spec.sqAtInt? c r = some sq ↔ c = sq.colInt ∧ r = sq.rowInt := by
  unfold Spec.sqAtInt?
  split
  · next hc =>
    split
    · next hr =>
      rw [Option.some.injEq]
      constructor
      · intro h
        subst h
        simp only [colInt_mkColRow, rowInt_mkColRow]
        omega
      · rintro ⟨h1, h2⟩
        unfold Square.colInt at h1
        unfold Square.rowInt at h2
        unfold Square.mkColRow
        apply Fin.eq_of_val_eq
        dsimp only
        omega
    · next hr =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, rfl⟩
      exact hr (rowInt_bounds sq)
  · next hc =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨rfl, _⟩
    exact hc (colInt_bounds sq)

theorem sqAtInt_of_bounds {c r : Int}
    (hc0 : 0 ≤ c) (hc9 : c < 9) (hr0 : 0 ≤ r) (hr9 : r < 9) :
    ∃ sq : Square, Spec.sqAtInt? c r = some sq ∧ sq.colInt = c ∧ sq.rowInt = r := by
  let sq : Square := Square.mkColRow ⟨c.toNat, by omega⟩ ⟨r.toNat, by omega⟩
  have hc : sq.colInt = c := by simp [sq]; omega
  have hr : sq.rowInt = r := by simp [sq]; omega
  exact ⟨sq, (sqAtInt_eq_some_iff c r sq).mpr ⟨hc.symm, hr.symm⟩, hc, hr⟩

/-- `clearRayAux` is equivalent to `board mid = .empty` for every `1 ≤ k < dist`. -/
theorem clearRayAux_eq_true_iff (board : Square → Cell) (sc sr dc dr : Int) (dist : Nat)
    (hdc : dc = -1 ∨ dc = 0 ∨ dc = 1)
    (hdr : dr = -1 ∨ dr = 0 ∨ dr = 1)
    (hStart : 0 ≤ sc ∧ sc < 9 ∧ 0 ≤ sr ∧ sr < 9)
    (hEnd : 0 ≤ sc + (dist : Int) * dc ∧ sc + (dist : Int) * dc < 9 ∧
            0 ≤ sr + (dist : Int) * dr ∧ sr + (dist : Int) * dr < 9) :
    Spec.clearRayAux board sc sr dc dr dist = true ↔
      ∀ k : Nat, 1 ≤ k → k < dist →
        ∃ mid : Square,
          mid.colInt = sc + (k : Int) * dc ∧
          mid.rowInt = sr + (k : Int) * dr ∧
          board mid = .empty := by
  induction dist with
  | zero =>
      simp [Spec.clearRayAux]
  | succ n ih =>
      cases n with
      | zero =>
          simp only [Spec.clearRayAux, true_iff]
          intro k hk1 hk2
          omega
      | succ m =>
          have hMidBounds :
              0 ≤ sc + ((m + 1 : Nat) : Int) * dc ∧ sc + ((m + 1 : Nat) : Int) * dc < 9 ∧
              0 ≤ sr + ((m + 1 : Nat) : Int) * dr ∧ sr + ((m + 1 : Nat) : Int) * dr < 9 := by
            rcases hdc with rfl | rfl | rfl <;> rcases hdr with rfl | rfl | rfl <;> omega
          rcases hMidBounds with ⟨hmc0, hmc9, hmr0, hmr9⟩
          rcases sqAtInt_of_bounds hmc0 hmc9 hmr0 hmr9 with ⟨midSq, hSqAt, hMidCol, hMidRow⟩
          simp only [Spec.clearRayAux, hSqAt, Bool.and_eq_true, beq_iff_eq]
          rw [ih ⟨hmc0, hmc9, hmr0, hmr9⟩]
          constructor
          · rintro ⟨hempty, hrest⟩ k hk1 hklt
            by_cases hk : k = m + 1
            · subst hk
              exact ⟨midSq, hMidCol, hMidRow, hempty⟩
            · exact hrest k hk1 (by omega)
          · intro hall
            refine ⟨?_, ?_⟩
            · rcases hall (m + 1) (by omega) (by omega) with ⟨mid', hc', hr', he'⟩
              have heq : mid' = midSq :=
                eq_of_colInt_rowInt_eq (hc'.trans hMidCol.symm) (hr'.trans hMidRow.symm)
              rwa [← heq]
            · intro k hk1 hklt
              exact hall k hk1 (by omega)

/-- Characterization of `betweenPred a b sq = true` along a unit step `(sc, sr)`. -/
theorem betweenPred_eq_true_iff_step (a b sq : Square) (sc sr : Int) (dist : Nat)
    (hUnit : (sc = -1 ∨ sc = 0 ∨ sc = 1) ∧ (sr = -1 ∨ sr = 0 ∨ sr = 1) ∧ ¬(sc = 0 ∧ sr = 0))
    (hDist : 1 ≤ dist)
    (hCol : b.colInt - a.colInt = (dist : Int) * sc)
    (hRow : b.rowInt - a.rowInt = (dist : Int) * sr) :
    betweenPred a b sq = true ↔
      ∃ k : Nat, 1 ≤ k ∧ k < dist ∧
        sq.colInt = a.colInt + (k : Int) * sc ∧
        sq.rowInt = a.rowInt + (k : Int) * sr := by
  unfold betweenPred
  have hne : (a == b) = false := by
    apply beq_false_of_ne
    intro hab
    subst hab
    rcases hUnit with ⟨hsc, hsr, hnz⟩
    rcases hsc with rfl | rfl | rfl <;> rcases hsr with rfl | rfl | rfl <;> omega
  have hLine : ((b.colInt - a.colInt == 0 || b.rowInt - a.rowInt == 0 ||
      (b.colInt - a.colInt).natAbs == (b.rowInt - a.rowInt).natAbs)) = true := by
    rcases hUnit with ⟨hsc, hsr, _⟩
    rcases hsc with rfl | rfl | rfl <;> rcases hsr with rfl | rfl | rfl <;>
      simp_all
  have hsc_eq : (if b.colInt - a.colInt > 0 then (1 : Int) else if b.colInt - a.colInt < 0 then -1 else 0) = sc := by
    rcases hUnit with ⟨hsc, _, _⟩
    rcases hsc with rfl | rfl | rfl <;> omega
  have hsr_eq : (if b.rowInt - a.rowInt > 0 then (1 : Int) else if b.rowInt - a.rowInt < 0 then -1 else 0) = sr := by
    rcases hUnit with ⟨_, hsr, _⟩
    rcases hsr with rfl | rfl | rfl <;> omega
  have hsteps_eq : Nat.max (b.colInt - a.colInt).natAbs (b.rowInt - a.rowInt).natAbs = dist := by
    rw [nat_max_eq_ite]
    split
    · rcases hUnit with ⟨hsc, hsr, _⟩
      rcases hsc with rfl | rfl | rfl <;> rcases hsr with rfl | rfl | rfl <;> omega
    · rcases hUnit with ⟨hsc, hsr, _⟩
      rcases hsc with rfl | rfl | rfl <;> rcases hsr with rfl | rfl | rfl <;> omega
  have hdist_le : dist ≤ 8 := by
    have := colInt_bounds a; have := colInt_bounds b
    have := rowInt_bounds a; have := rowInt_bounds b
    rcases hUnit with ⟨hsc, hsr, _⟩
    rcases hsc with rfl | rfl | rfl <;> rcases hsr with rfl | rfl | rfl <;> omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hLine, Bool.not_true, hsc_eq, hsr_eq, hsteps_eq,
    List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨m, _, ⟨hklt, hqc⟩, hqr⟩
    exact ⟨m + 1, by omega, hklt, hqc, hqr⟩
  · rintro ⟨k, hk1, hklt, hqc, hqr⟩
    have hk_eq : k - 1 + 1 = k := by omega
    refine ⟨k - 1, by omega, ⟨?_, ?_⟩, ?_⟩
    · omega
    · rw [hk_eq]; exact hqc
    · rw [hk_eq]; exact hqr

private theorem stepDirs_small (c : Color) (k : Kind) (d : Int × Int) (hd : d ∈ Spec.stepDirs c k) :
    (d.1.natAbs ≤ 1 ∧ d.2.natAbs ≤ 1) ∨ (d.1.natAbs = 1 ∧ d.2.natAbs = 2) := by
  cases c <;> cases k <;> simp [Spec.stepDirs, Color.isBlack] at hd <;>
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem stepDirs_no_between (c : Color) (k : Kind) (src dst mid : Square)
    (hStep : (Spec.stepDirs c k).any
      (fun d => dst.colInt - src.colInt == d.1 && dst.rowInt - src.rowInt == d.2) = true) :
    betweenPred src dst mid = false := by
  have hSmall :
      (dst.colInt - src.colInt).natAbs ≤ 1 ∧ (dst.rowInt - src.rowInt).natAbs ≤ 1 ∨
      (dst.colInt - src.colInt).natAbs = 1 ∧ (dst.rowInt - src.rowInt).natAbs = 2 := by
    rw [List.any_eq_true] at hStep
    rcases hStep with ⟨d, hd, heq⟩
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at heq
    rw [heq.1, heq.2]
    exact stepDirs_small c k d hd
  unfold betweenPred
  by_cases hab : src == dst
  · simp [hab]
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    cases hL : (dst.colInt - src.colInt == 0 || dst.rowInt - src.rowInt == 0 ||
        (dst.colInt - src.colInt).natAbs == (dst.rowInt - src.rowInt).natAbs)
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases hSmall with ⟨hc1, hr1⟩ | ⟨hc1, hr2⟩
      · have hmax : Nat.max (dst.colInt - src.colInt).natAbs (dst.rowInt - src.rowInt).natAbs ≤ 1 := by
          rw [nat_max_eq_ite]; split <;> omega
        apply Bool.eq_false_iff.mpr
        intro hany
        rw [List.any_eq_true] at hany
        rcases hany with ⟨m, _, hm⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
        omega
      · exfalso
        simp only [Bool.or_eq_true, beq_iff_eq] at hL
        omega

theorem slideDirs_unit (c : Color) (k : Kind) (d : Int × Int) (hd : d ∈ Spec.slideDirs c k) :
    (d.1 = -1 ∨ d.1 = 0 ∨ d.1 = 1) ∧ (d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1) ∧ ¬(d.1 = 0 ∧ d.2 = 0) := by
  cases c <;> cases k <;> simp [Spec.slideDirs, Color.isBlack] at hd <;>
    rcases hd with rfl | rfl | rfl | rfl <;> decide

/-- Universal Characterization of `Spec.attacks`:
    Piece `(c, k)` at `src` attacks `dst` on `board` iff `dst ∈ power c src k` and
    every square strictly between `src` and `dst` is `.empty`. -/
theorem attacks_eq_power_and_clear (board : Square → Cell) (c : Color) (k : Kind) (src dst : Square) :
    Spec.attacks board c k src dst =
      ((power c src k).contains dst &&
        Square.allSquares.all (fun m => !betweenPred src dst m || (board m == .empty))) := by
  unfold power
  rw [BitBoard.contains_buildFromPred]
  by_cases hStep : (Spec.stepDirs c k).any
      (fun d => dst.colInt - src.colInt == d.1 && dst.rowInt - src.rowInt == d.2) = true
  · have hAllClear : Square.allSquares.all (fun m => !betweenPred src dst m || (board m == .empty)) = true := by
      rw [List.all_eq_true]
      intro m _
      rw [stepDirs_no_between c k src dst m hStep]
      rfl
    unfold Spec.attacks
    simp [hStep, hAllClear]
  · have hStepF : (Spec.stepDirs c k).any
        (fun d => dst.colInt - src.colInt == d.1 && dst.rowInt - src.rowInt == d.2) = false :=
      Bool.eq_false_iff.mpr hStep
    unfold Spec.attacks
    simp only [hStepF, Bool.false_or]
    have hStart : 0 ≤ src.colInt ∧ src.colInt < 9 ∧ 0 ≤ src.rowInt ∧ src.rowInt < 9 :=
      ⟨(colInt_bounds src).1, (colInt_bounds src).2, (rowInt_bounds src).1, (rowInt_bounds src).2⟩
    have hDstB : 0 ≤ dst.colInt ∧ dst.colInt < 9 ∧ 0 ≤ dst.rowInt ∧ dst.rowInt < 9 :=
      ⟨(colInt_bounds dst).1, (colInt_bounds dst).2, (rowInt_bounds dst).1, (rowInt_bounds dst).2⟩
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.any_eq_true, List.mem_range, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
    constructor
    · rintro ⟨⟨d1, d2⟩, hd, m, hm8, ⟨hdc, hdr⟩, hclear⟩
      have hUnit := slideDirs_unit c k (d1, d2) hd
      dsimp only at hUnit hdc hdr hclear
      have hEnd : 0 ≤ src.colInt + ↑(m + 1) * d1 ∧ src.colInt + ↑(m + 1) * d1 < 9 ∧
                  0 ≤ src.rowInt + ↑(m + 1) * d2 ∧ src.rowInt + ↑(m + 1) * d2 < 9 := by omega
      have hClearEmpty : Spec.clearRayAux (fun _ => Cell.empty) src.colInt src.rowInt d1 d2 (m + 1) = true := by
        rw [clearRayAux_eq_true_iff _ _ _ _ _ _ hUnit.1 hUnit.2.1 hStart hEnd]
        intro idx hk1 hklt
        have hb : 0 ≤ src.colInt + (idx : Int) * d1 ∧ src.colInt + (idx : Int) * d1 < 9 ∧
                  0 ≤ src.rowInt + (idx : Int) * d2 ∧ src.rowInt + (idx : Int) * d2 < 9 := by
          rcases hUnit with ⟨h1, h2, _⟩
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> omega
        rcases sqAtInt_of_bounds hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 with ⟨sqI, _, hcI, hrI⟩
        exact ⟨sqI, hcI, hrI, rfl⟩
      refine ⟨⟨(d1, d2), hd, m, hm8, ⟨hdc, hdr⟩, hClearEmpty⟩, ?_⟩
      intro mid _
      cases hbet : betweenPred src dst mid
      · left; rfl
      · right
        rw [betweenPred_eq_true_iff_step src dst mid d1 d2 (m + 1) hUnit (by omega) hdc hdr] at hbet
        rcases hbet with ⟨idx, hk1, hklt, hmc, hmr⟩
        have hcr := (clearRayAux_eq_true_iff board src.colInt src.rowInt d1 d2 (m + 1) hUnit.1 hUnit.2.1 hStart hEnd).mp hclear idx hk1 hklt
        rcases hcr with ⟨mid', hc', hr', he'⟩
        have heq : mid = mid' := eq_of_colInt_rowInt_eq (hmc.trans hc'.symm) (hmr.trans hr'.symm)
        rwa [heq]
    · rintro ⟨⟨⟨d1, d2⟩, hd, m, hm8, ⟨hdc, hdr⟩, _⟩, hall⟩
      have hUnit := slideDirs_unit c k (d1, d2) hd
      dsimp only at hUnit hdc hdr
      have hEnd : 0 ≤ src.colInt + ↑(m + 1) * d1 ∧ src.colInt + ↑(m + 1) * d1 < 9 ∧
                  0 ≤ src.rowInt + ↑(m + 1) * d2 ∧ src.rowInt + ↑(m + 1) * d2 < 9 := by omega
      refine ⟨(d1, d2), hd, m, hm8, ⟨hdc, hdr⟩, ?_⟩
      dsimp only
      rw [clearRayAux_eq_true_iff board src.colInt src.rowInt d1 d2 (m + 1) hUnit.1 hUnit.2.1 hStart hEnd]
      intro idx hk1 hklt
      have hb : 0 ≤ src.colInt + (idx : Int) * d1 ∧ src.colInt + (idx : Int) * d1 < 9 ∧
                0 ≤ src.rowInt + (idx : Int) * d2 ∧ src.rowInt + (idx : Int) * d2 < 9 := by
        rcases hUnit with ⟨h1, h2, _⟩
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> omega
      rcases sqAtInt_of_bounds hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 with ⟨midSq, _, hmc, hmr⟩
      have hbet : betweenPred src dst midSq = true :=
        (betweenPred_eq_true_iff_step src dst midSq d1 d2 (m + 1) hUnit (by omega) hdc hdr).mpr
          ⟨idx, hk1, hklt, hmc, hmr⟩
      rcases hall midSq (Square.mem_allSquares midSq) with hbf | hempty
      · rw [hbet] at hbf; contradiction
      · exact ⟨midSq, hmc, hmr, hempty⟩

theorem attacks_irreflexive (board : Square → Cell) (c : Color) (k : Kind) (sq : Square) :
    Spec.attacks board c k sq sq = false := by
  unfold Spec.attacks
  dsimp only
  simp only [Int.sub_self]
  have hStep : (Spec.stepDirs c k).any (fun d => (0 : Int) == d.1 && (0 : Int) == d.2) = false := by
    cases c <;> cases k <;> decide
  have hSlide : (Spec.slideDirs c k).any (fun d =>
      (List.range 8).any (fun m =>
        (0 : Int) == ↑(m + 1) * d.1 && (0 : Int) == ↑(m + 1) * d.2 &&
          Spec.clearRayAux board sq.colInt sq.rowInt d.1 d.2 (m + 1))) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨⟨d1, d2⟩, hd, hm⟩
    rw [List.any_eq_true] at hm
    rcases hm with ⟨m, _, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hUnit := slideDirs_unit c k (d1, d2) hd
    dsimp only at hUnit
    rcases hUnit with ⟨h1, h2, _⟩
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> omega
  rw [hStep, hSlide]
  rfl

theorem power_irreflexive (c : Color) (k : Kind) (sq : Square) :
    (power c sq k).contains sq = false := by
  unfold power
  rw [BitBoard.contains_buildFromPred]
  exact attacks_irreflexive _ c k sq

/-- Non-line pieces ignore board occupancy in `Spec.attacks`. -/
theorem attacks_non_line_eq_power (board : Square → Cell) (c : Color) (k : Kind)
    (hNonLine : k.isLinePiece = false) (src dst : Square) :
    Spec.attacks board c k src dst = (power c src k).contains dst := by
  have hSlideEmpty : Spec.slideDirs c k = [] := by
    cases k <;> simp [Kind.isLinePiece, Spec.slideDirs] at hNonLine ⊢
  unfold power
  rw [BitBoard.contains_buildFromPred]
  unfold Spec.attacks
  simp [hSlideEmpty]

/-- Line Decomposition for `betweenPred`: any aligned pair `a ≠ b` has a unique unit step `(sc, sr)`. -/
theorem aligned_unit_step {a b : Square} (hne : a ≠ b)
    (hAligned : b.colInt - a.colInt = 0 ∨ b.rowInt - a.rowInt = 0 ∨
                (b.colInt - a.colInt).natAbs = (b.rowInt - a.rowInt).natAbs) :
    ∃ (sc sr : Int) (dist : Nat),
      ((sc = -1 ∨ sc = 0 ∨ sc = 1) ∧ (sr = -1 ∨ sr = 0 ∨ sr = 1) ∧ ¬(sc = 0 ∧ sr = 0)) ∧
      1 ≤ dist ∧
      b.colInt - a.colInt = (dist : Int) * sc ∧
      b.rowInt - a.rowInt = (dist : Int) * sr := by
  have hnot0 : ¬(b.colInt - a.colInt = 0 ∧ b.rowInt - a.rowInt = 0) := by
    intro ⟨hc0, hr0⟩
    exact hne (eq_of_colInt_rowInt_eq (by omega) (by omega))
  refine ⟨if b.colInt - a.colInt > 0 then 1 else if b.colInt - a.colInt < 0 then -1 else 0,
          if b.rowInt - a.rowInt > 0 then 1 else if b.rowInt - a.rowInt < 0 then -1 else 0,
          Nat.max (b.colInt - a.colInt).natAbs (b.rowInt - a.rowInt).natAbs,
          ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · split
      · decide
      · split <;> decide
    · split
      · decide
      · split <;> decide
    · intro ⟨h1, h2⟩
      apply hnot0
      constructor
      · split at h1
        · contradiction
        · split at h1 <;> omega
      · split at h2
        · contradiction
        · split at h2 <;> omega
  · rw [nat_max_eq_ite]; split <;> omega
  · rw [nat_max_eq_ite]
    split <;> (split <;> (try split) <;> (rcases hAligned with h1 | h2 | h3 <;> omega))
  · rw [nat_max_eq_ite]
    split <;> (split <;> (try split) <;> (rcases hAligned with h1 | h2 | h3 <;> omega))

theorem ne_endpoints_of_betweenPred {a b m : Square} (h : betweenPred a b m = true) :
    m ≠ a ∧ m ≠ b := by
  have hab : a ≠ b := by
    intro heq; subst heq; simp [betweenPred] at h
  have hAl : b.colInt - a.colInt = 0 ∨ b.rowInt - a.rowInt = 0 ∨
             (b.colInt - a.colInt).natAbs = (b.rowInt - a.rowInt).natAbs := by
    unfold betweenPred at h
    have hbe : (a == b) = false := beq_false_of_ne hab
    simp only [hbe, Bool.false_eq_true, ↓reduceIte] at h
    cases hL : (b.colInt - a.colInt == 0 || b.rowInt - a.rowInt == 0 ||
        (b.colInt - a.colInt).natAbs == (b.rowInt - a.rowInt).natAbs)
    · simp [hL] at h
    · simp only [Bool.or_eq_true, beq_iff_eq] at hL; omega
  rcases aligned_unit_step hab hAl with ⟨sc, sr, dist, hUnit, hDist, hCol, hRow⟩
  rw [betweenPred_eq_true_iff_step a b m sc sr dist hUnit hDist hCol hRow] at h
  rcases h with ⟨km, hkm1, hkmlt, hmc, hmr⟩
  rcases hUnit with ⟨hsc, hsr, hnz⟩
  constructor
  · intro hma
    subst hma
    rcases hsc with rfl | rfl | rfl <;> rcases hsr with rfl | rfl | rfl <;> omega
  · intro hmb
    subst hmb
    rcases hsc with rfl | rfl | rfl <;> rcases hsr with rfl | rfl | rfl <;> omega

theorem betweenPred_symm (a b m : Square) :
    betweenPred a b m = betweenPred b a m := by
  by_cases hab : a = b
  · subst hab; simp [betweenPred]
  · have hbe1 : (a == b) = false := beq_false_of_ne hab
    have hbe2 : (b == a) = false := beq_false_of_ne (Ne.symm hab)
    by_cases hAl : b.colInt - a.colInt = 0 ∨ b.rowInt - a.rowInt = 0 ∨
                   (b.colInt - a.colInt).natAbs = (b.rowInt - a.rowInt).natAbs
    · rcases aligned_unit_step hab hAl with ⟨sc, sr, dist, hUnit, hDist, hCol, hRow⟩
      have hUnitNeg : (-sc = -1 ∨ -sc = 0 ∨ -sc = 1) ∧ (-sr = -1 ∨ -sr = 0 ∨ -sr = 1) ∧ ¬(-sc = 0 ∧ -sr = 0) := by
        rcases hUnit with ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩ <;> omega
      have hColNeg : a.colInt - b.colInt = (dist : Int) * (-sc) := by
        rcases hUnit.1 with rfl | rfl | rfl <;> omega
      have hRowNeg : a.rowInt - b.rowInt = (dist : Int) * (-sr) := by
        rcases hUnit.2.1 with rfl | rfl | rfl <;> omega
      apply Bool.eq_iff_iff.mpr
      rw [betweenPred_eq_true_iff_step a b m sc sr dist hUnit hDist hCol hRow,
          betweenPred_eq_true_iff_step b a m (-sc) (-sr) dist hUnitNeg hDist hColNeg hRowNeg]
      constructor
      · rintro ⟨k, hk1, hklt, hmc, hmr⟩
        refine ⟨dist - k, by omega, by omega, ?_, ?_⟩
        · have : ((dist - k : Nat) : Int) = (dist : Int) - (k : Int) := by omega
          rw [this]
          rcases hUnit.1 with rfl | rfl | rfl <;> omega
        · have : ((dist - k : Nat) : Int) = (dist : Int) - (k : Int) := by omega
          rw [this]
          rcases hUnit.2.1 with rfl | rfl | rfl <;> omega
      · rintro ⟨k, hk1, hklt, hmc, hmr⟩
        refine ⟨dist - k, by omega, by omega, ?_, ?_⟩
        · have : ((dist - k : Nat) : Int) = (dist : Int) - (k : Int) := by omega
          rw [this]
          rcases hUnit.1 with rfl | rfl | rfl <;> omega
        · have : ((dist - k : Nat) : Int) = (dist : Int) - (k : Int) := by omega
          rw [this]
          rcases hUnit.2.1 with rfl | rfl | rfl <;> omega
    · unfold betweenPred
      cases hF1 : (b.colInt - a.colInt == 0 || b.rowInt - a.rowInt == 0 ||
          (b.colInt - a.colInt).natAbs == (b.rowInt - a.rowInt).natAbs)
      · cases hF2 : (a.colInt - b.colInt == 0 || a.rowInt - b.rowInt == 0 ||
            (a.colInt - b.colInt).natAbs == (a.rowInt - b.rowInt).natAbs)
        · simp only [hbe1, hbe2, hF1, hF2, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        · exfalso; simp only [Bool.or_eq_true, beq_iff_eq] at hF2; omega
      · exfalso; simp only [Bool.or_eq_true, beq_iff_eq] at hF1; omega

private theorem mem_stepDirs_neg (c : Color) (k : Kind) (d : Int × Int)
    (hd : d ∈ Spec.stepDirs c k) :
    (-d.1, -d.2) ∈ Spec.stepDirs c.opposite k := by
  cases c <;> cases k <;> simp [Spec.stepDirs, Color.isBlack] at hd <;>
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem stepDirs_neg_symm (c : Color) (k : Kind) (dc dr : Int) :
    ((Spec.stepDirs c k).any (fun d => dc == d.1 && dr == d.2)) =
    ((Spec.stepDirs c.opposite k).any (fun d => (-dc) == d.1 && (-dr) == d.2)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨a, b, hm, ha, hb⟩
    exact ⟨-a, -b, mem_stepDirs_neg c k (a, b) hm, by omega, by omega⟩
  · rintro ⟨a, b, hm, ha, hb⟩
    have hm' := mem_stepDirs_neg c.opposite k (a, b) hm
    simp only [Color.opposite_opposite] at hm'
    exact ⟨-a, -b, hm', by omega, by omega⟩

private theorem mem_slideDirs_neg (c : Color) (k : Kind) (d : Int × Int)
    (hd : d ∈ Spec.slideDirs c k) :
    (-d.1, -d.2) ∈ Spec.slideDirs c.opposite k := by
  cases c <;> cases k <;> simp [Spec.slideDirs, Color.isBlack] at hd <;>
    rcases hd with rfl | rfl | rfl | rfl <;> decide

theorem slideDirs_neg_symm (c : Color) (k : Kind) (d : Int × Int) :
    (d ∈ Spec.slideDirs c k) ↔ ((-d.1, -d.2) ∈ Spec.slideDirs c.opposite k) := by
  rcases d with ⟨dc, dr⟩
  constructor
  · exact mem_slideDirs_neg c k (dc, dr)
  · intro h
    have h' := mem_slideDirs_neg c.opposite k (-dc, -dr) h
    simpa using h'

theorem slide_in_power {c : Color} {k : Kind} {a b : Square} {d : Int × Int} {dist : Nat}
    (hd : d ∈ Spec.slideDirs c k)
    (hDist : 1 ≤ dist)
    (hCol : b.colInt - a.colInt = (dist : Int) * d.1)
    (hRow : b.rowInt - a.rowInt = (dist : Int) * d.2) :
    (power c a k).contains b = true := by
  rcases d with ⟨d1, d2⟩
  have hUnit := slideDirs_unit c k (d1, d2) hd
  dsimp only at hUnit hCol hRow
  have haC := colInt_bounds a; have hbC := colInt_bounds b
  have haR := rowInt_bounds a; have hbR := rowInt_bounds b
  have hdist8 : dist ≤ 8 := by
    rcases hUnit with ⟨h1, h2, _⟩
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> omega
  have hStart : 0 ≤ a.colInt ∧ a.colInt < 9 ∧ 0 ≤ a.rowInt ∧ a.rowInt < 9 :=
    ⟨haC.1, haC.2, haR.1, haR.2⟩
  have hEnd : 0 ≤ a.colInt + (dist : Int) * d1 ∧ a.colInt + (dist : Int) * d1 < 9 ∧
              0 ≤ a.rowInt + (dist : Int) * d2 ∧ a.rowInt + (dist : Int) * d2 < 9 := by omega
  have hClear : Spec.clearRayAux (fun _ => Cell.empty) a.colInt a.rowInt d1 d2 dist = true := by
    rw [clearRayAux_eq_true_iff _ _ _ _ _ _ hUnit.1 hUnit.2.1 hStart hEnd]
    intro idx hk1 hklt
    have hb : 0 ≤ a.colInt + (idx : Int) * d1 ∧ a.colInt + (idx : Int) * d1 < 9 ∧
              0 ≤ a.rowInt + (idx : Int) * d2 ∧ a.rowInt + (idx : Int) * d2 < 9 := by
      rcases hUnit with ⟨h1, h2, _⟩
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> omega
    rcases sqAtInt_of_bounds hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 with ⟨midSq, _, hmc, hmr⟩
    exact ⟨midSq, hmc, hmr, rfl⟩
  unfold power
  rw [BitBoard.contains_buildFromPred]
  unfold Spec.attacks
  simp only [Bool.or_eq_true]
  right
  rw [List.any_eq_true]
  refine ⟨(d1, d2), hd, ?_⟩
  rw [List.any_eq_true]
  have hk_eq : dist - 1 + 1 = dist := by omega
  refine ⟨dist - 1, List.mem_range.mpr (by omega), ?_⟩
  simp only [hk_eq, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨hCol, hRow⟩, hClear⟩

theorem power_of_no_step_iff {c : Color} {k : Kind} (hNoStep : Spec.stepDirs c k = []) (a b : Square) :
    (power c a k).contains b = true ↔
      ∃ d ∈ Spec.slideDirs c k, ∃ dist : Nat, 1 ≤ dist ∧
        b.colInt - a.colInt = (dist : Int) * d.1 ∧
        b.rowInt - a.rowInt = (dist : Int) * d.2 := by
  constructor
  · intro hPow
    unfold power at hPow
    rw [BitBoard.contains_buildFromPred] at hPow
    unfold Spec.attacks at hPow
    simp only [hNoStep, List.any_nil, Bool.false_or, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, beq_iff_eq] at hPow
    rcases hPow with ⟨d, hd, m, _, ⟨hdc, hdr⟩, _⟩
    exact ⟨d, hd, m + 1, by omega, hdc, hdr⟩
  · rintro ⟨d, hd, dist, hDist, hCol, hRow⟩
    exact slide_in_power hd hDist hCol hRow

theorem power_opposite_symm (c : Color) (k : Kind) (src dst : Square) :
    (power c src k).contains dst = (power c.opposite dst k).contains src := by
  unfold power
  rw [BitBoard.contains_buildFromPred, BitBoard.contains_buildFromPred]
  unfold Spec.attacks
  dsimp only
  have hStep := stepDirs_neg_symm c k (dst.colInt - src.colInt) (dst.rowInt - src.rowInt)
  have hSubC : -(dst.colInt - src.colInt) = src.colInt - dst.colInt := by omega
  have hSubR : -(dst.rowInt - src.rowInt) = src.rowInt - dst.rowInt := by omega
  rw [hSubC, hSubR] at hStep
  rw [hStep]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  have hClear : ∀ (sq : Square) (d1 d2 : Int) (m : Nat),
      (d1 = -1 ∨ d1 = 0 ∨ d1 = 1) → (d2 = -1 ∨ d2 = 0 ∨ d2 = 1) →
      0 ≤ sq.colInt + ↑(m + 1) * d1 → sq.colInt + ↑(m + 1) * d1 < 9 →
      0 ≤ sq.rowInt + ↑(m + 1) * d2 → sq.rowInt + ↑(m + 1) * d2 < 9 →
      Spec.clearRayAux (fun _ => Cell.empty) sq.colInt sq.rowInt d1 d2 (m + 1) = true := by
    intro sq d1 d2 m hd1 hd2 hc0 hc9 hr0 hr9
    have hStart : 0 ≤ sq.colInt ∧ sq.colInt < 9 ∧ 0 ≤ sq.rowInt ∧ sq.rowInt < 9 :=
      ⟨(colInt_bounds sq).1, (colInt_bounds sq).2, (rowInt_bounds sq).1, (rowInt_bounds sq).2⟩
    rw [clearRayAux_eq_true_iff _ _ _ _ _ _ hd1 hd2 hStart ⟨hc0, hc9, hr0, hr9⟩]
    intro idx hk1 hklt
    have hb : 0 ≤ sq.colInt + (idx : Int) * d1 ∧ sq.colInt + (idx : Int) * d1 < 9 ∧
              0 ≤ sq.rowInt + (idx : Int) * d2 ∧ sq.rowInt + (idx : Int) * d2 < 9 := by
      rcases hd1 with rfl | rfl | rfl <;> rcases hd2 with rfl | rfl | rfl <;> omega
    rcases sqAtInt_of_bounds hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 with ⟨midSq, _, hmc, hmr⟩
    exact ⟨midSq, hmc, hmr, rfl⟩
  constructor
  · rintro ⟨⟨d1, d2⟩, hd, m, hm8, ⟨hdc, hdr⟩, _⟩
    dsimp only at hdc hdr
    have hOrigUnit := slideDirs_unit c k (d1, d2) hd
    dsimp only at hOrigUnit
    have hd' : (-d1, -d2) ∈ Spec.slideDirs c.opposite k := (slideDirs_neg_symm c k (d1, d2)).mp hd
    have hUnit := slideDirs_unit c.opposite k (-d1, -d2) hd'
    dsimp only at hUnit
    have hdc' : src.colInt - dst.colInt = ↑(m + 1) * (-d1) := by
      rcases hOrigUnit.1 with rfl | rfl | rfl <;> omega
    have hdr' : src.rowInt - dst.rowInt = ↑(m + 1) * (-d2) := by
      rcases hOrigUnit.2.1 with rfl | rfl | rfl <;> omega
    have hbC := colInt_bounds src; have hbR := rowInt_bounds src
    refine ⟨(-d1, -d2), hd', m, hm8, ⟨hdc', hdr'⟩,
      hClear dst (-d1) (-d2) m hUnit.1 hUnit.2.1 (by omega) (by omega) (by omega) (by omega)⟩
  · rintro ⟨⟨d1, d2⟩, hd, m, hm8, ⟨hdc, hdr⟩, _⟩
    dsimp only at hdc hdr
    have hOrigUnit := slideDirs_unit c.opposite k (d1, d2) hd
    dsimp only at hOrigUnit
    have hd_orig : (-d1, -d2) ∈ Spec.slideDirs c k := by
      have := (slideDirs_neg_symm c.opposite k (d1, d2)).mp hd
      simpa using this
    have hUnit := slideDirs_unit c k (-d1, -d2) hd_orig
    dsimp only at hUnit
    have hdc' : dst.colInt - src.colInt = ↑(m + 1) * (-d1) := by
      rcases hOrigUnit.1 with rfl | rfl | rfl <;> omega
    have hdr' : dst.rowInt - src.rowInt = ↑(m + 1) * (-d2) := by
      rcases hOrigUnit.2.1 with rfl | rfl | rfl <;> omega
    have hbC := colInt_bounds dst; have hbR := rowInt_bounds dst
    refine ⟨(-d1, -d2), hd_orig, m, hm8, ⟨hdc', hdr'⟩,
      hClear src (-d1) (-d2) m hUnit.1 hUnit.2.1 (by omega) (by omega) (by omega) (by omega)⟩

/-- Attack Symmetry: Piece `(c, k)` at `src` attacks `dst` iff `(c.opposite, k)` at `dst` attacks `src`. -/
theorem attacks_opposite_symm (board : Square → Cell) (c : Color) (k : Kind) (src dst : Square) :
    Spec.attacks board c k src dst = Spec.attacks board c.opposite k dst src := by
  rw [attacks_eq_power_and_clear, attacks_eq_power_and_clear, power_opposite_symm]
  congr 1
  apply List.all_congr rfl
  intro m
  rw [betweenPred_symm]

/-- Dead-square safety: any square reachable by a White reverse check is a legal non-dead square for Black. -/
theorem reverse_attack_is_movable (board : Square → Cell) (k : Kind) (wk dst : Square)
    (hAtt : Spec.attacks board .white k wk dst = true) :
    Spec.isBlackMovableDest dst k = true := by
  rw [attacks_eq_power_and_clear] at hAtt
  rw [Bool.and_eq_true] at hAtt
  have hPow := hAtt.1
  have hwk := wk.isLt
  have hdst := dst.isLt
  unfold power at hPow
  rw [BitBoard.contains_buildFromPred] at hPow
  unfold Spec.attacks at hPow
  cases k with
  | pawn =>
      simp only [Spec.stepDirs, Spec.slideDirs, Color.isBlack, Bool.false_eq_true, ↓reduceIte,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hPow
      unfold Spec.isBlackMovableDest Square.row
      unfold Square.rowInt at hPow
      simp only [bne_iff_ne, ne_eq]
      omega
  | lance =>
      simp only [Spec.stepDirs, Spec.slideDirs, Color.isBlack, Bool.false_eq_true, ↓reduceIte,
        List.any_nil, Bool.false_or, List.any_cons, Bool.or_false, List.any_eq_true,
        List.mem_range, Bool.and_eq_true, beq_iff_eq] at hPow
      rcases hPow with ⟨m, _, ⟨_, hdr⟩, _⟩
      unfold Spec.isBlackMovableDest Square.row
      unfold Square.rowInt at hdr
      simp only [bne_iff_ne, ne_eq]
      omega
  | knight =>
      simp only [Spec.stepDirs, Spec.slideDirs, Color.isBlack, Bool.false_eq_true, ↓reduceIte,
        List.any_nil, Bool.or_false, List.any_cons, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq] at hPow
      unfold Spec.isBlackMovableDest Square.row
      unfold Square.rowInt at hPow
      simp only [ge_iff_le, decide_eq_true_eq]
      rcases hPow with ⟨_, hdr⟩ | ⟨_, hdr⟩ <;> omega
  | _ => rfl

/-- White pawn attack always stays on the same column as the White king. -/
theorem white_pawn_power_same_col (wk dst : Square)
    (h : (power .white wk .pawn).contains dst = true) :
    dst.col = wk.col := by
  unfold power at h
  rw [BitBoard.contains_buildFromPred] at h
  simp only [Spec.attacks, Spec.stepDirs, Spec.slideDirs, Color.isBlack, Bool.false_eq_true,
    ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq] at h
  exact col_eq_of_colInt_eq (by omega)

/-- Goldish promoted forms share the exact same `power` and `Spec.attacks` as `Gold`. -/
theorem goldish_attacks_eq_gold (board : Square → Cell) (c : Color) (k : Kind)
    (hk : PositionAux.isGoldishKind k = true) (src dst : Square) :
    Spec.attacks board c k src dst = Spec.attacks board c .gold src dst := by
  cases k <;> simp [PositionAux.isGoldishKind] at hk <;> rfl

theorem goldish_power_eq_gold (c : Color) (k : Kind)
    (hk : PositionAux.isGoldishKind k = true) (sq : Square) :
    power c sq k = power c sq .gold := by
  ext dst
  unfold power
  simp only [BitBoard.contains_buildFromPred]
  exact goldish_attacks_eq_gold _ c k hk sq dst

/-- `ProBishop` attacks equal `Bishop` attacks union `King` power. -/
theorem proBishop_attacks_eq (board : Square → Cell) (c : Color) (src dst : Square) :
    Spec.attacks board c .proBishop src dst =
      (Spec.attacks board c .bishop src dst || (king_power src).contains dst) := by
  unfold king_power power
  rw [BitBoard.contains_buildFromPred]
  unfold Spec.attacks
  have hStepB : Spec.stepDirs c .bishop = [] := rfl
  have hSlideK : Spec.slideDirs .black .king = [] := rfl
  have hStepPB : Spec.stepDirs c .proBishop = Spec.stepDirs .black .king := rfl
  have hSlidePB : Spec.slideDirs c .proBishop = Spec.slideDirs c .bishop := rfl
  simp [hStepB, hSlideK, hStepPB, hSlidePB, Bool.or_comm]

/-- `ProRook` attacks equal `Rook` attacks union `King` power. -/
theorem proRook_attacks_eq (board : Square → Cell) (c : Color) (src dst : Square) :
    Spec.attacks board c .proRook src dst =
      (Spec.attacks board c .rook src dst || (king_power src).contains dst) := by
  unfold king_power power
  rw [BitBoard.contains_buildFromPred]
  unfold Spec.attacks
  have hStepR : Spec.stepDirs c .rook = [] := rfl
  have hSlideK : Spec.slideDirs .black .king = [] := rfl
  have hStepPR : Spec.stepDirs c .proRook = Spec.stepDirs .black .king := rfl
  have hSlidePR : Spec.slideDirs c .proRook = Spec.slideDirs c .rook := rfl
  simp [hStepR, hSlideK, hStepPR, hSlidePR, Bool.or_comm]

theorem bishop_attacks_color_indep (board : Square → Cell) (c : Color) (src dst : Square) :
    Spec.attacks board c .bishop src dst = Spec.attacks board .black .bishop src dst := by
  rfl

theorem rook_attacks_color_indep (board : Square → Cell) (c : Color) (src dst : Square) :
    Spec.attacks board c .rook src dst = Spec.attacks board .black .rook src dst := by
  rfl

theorem king_power_symm (a b : Square) :
    (king_power a).contains b = (king_power b).contains a := by
  unfold king_power
  rw [power_opposite_symm]
  rfl

private theorem king_step_bounds (d : Int × Int) (hd : d ∈ Spec.stepDirs .black .king) :
    ¬(d.1 = 0 ∧ d.2 = 0) ∧ d.1.natAbs ≤ 1 ∧ d.2.natAbs ≤ 1 := by
  simp [Spec.stepDirs] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem pawnSilverGoldish_step_bounds (c : Color) (k : Kind)
    (hk : PositionAux.isPawnSilverGoldishKind k = true)
    (d : Int × Int) (hd : d ∈ Spec.stepDirs c k) :
    ¬(d.1 = 0 ∧ d.2 = 0) ∧ d.1.natAbs ≤ 1 ∧ d.2.natAbs ≤ 1 := by
  cases c <;> cases k <;> simp [PositionAux.isPawnSilverGoldishKind, Spec.stepDirs, Color.isBlack] at hk hd <;>
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem king_power_contains_iff (a b : Square) :
    (king_power a).contains b = true ↔
      a ≠ b ∧ (b.colInt - a.colInt).natAbs ≤ 1 ∧ (b.rowInt - a.rowInt).natAbs ≤ 1 := by
  unfold king_power power
  rw [BitBoard.contains_buildFromPred]
  unfold Spec.attacks
  have hSlide : Spec.slideDirs .black .king = [] := rfl
  simp only [hSlide, List.any_nil, Bool.or_false, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨d, hd, hc, hr⟩
    have hb := king_step_bounds d hd
    rw [← hc, ← hr] at hb
    refine ⟨?_, hb.2.1, hb.2.2⟩
    intro hab; subst hab; simp at hb
  · rintro ⟨hne, hc, hr⟩
    have hnot0 : ¬(b.colInt - a.colInt = 0 ∧ b.rowInt - a.rowInt = 0) := by
      intro ⟨hc0, hr0⟩
      exact hne (eq_of_colInt_rowInt_eq (by omega) (by omega))
    have hc3 : b.colInt - a.colInt = -1 ∨ b.colInt - a.colInt = 0 ∨ b.colInt - a.colInt = 1 := by omega
    have hr3 : b.rowInt - a.rowInt = -1 ∨ b.rowInt - a.rowInt = 0 ∨ b.rowInt - a.rowInt = 1 := by omega
    refine ⟨(b.colInt - a.colInt, b.rowInt - a.rowInt), ?_, rfl, rfl⟩
    simp only [Spec.stepDirs, List.mem_cons, List.not_mem_nil, or_false]
    rcases hc3 with h1 | h1 | h1 <;> rcases hr3 with h2 | h2 | h2 <;> simp_all

/-- Any non-leap piece attacking `wk` from `dst` must sit inside `king_power wk`. -/
theorem non_leap_dest_in_king_power (wk dst : Square) (k : Kind)
    (hk : PositionAux.isPawnSilverGoldishKind k = true)
    (hAtt : (power .white wk k).contains dst = true) :
    (king_power wk).contains dst = true := by
  rw [king_power_contains_iff]
  have hNonLine : k.isLinePiece = false := by
    cases k <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.isLinePiece] at hk ⊢
  have hSlideEmpty : Spec.slideDirs .white k = [] := by
    cases k <;> simp [Kind.isLinePiece, Spec.slideDirs] at hNonLine ⊢
  unfold power at hAtt
  rw [BitBoard.contains_buildFromPred] at hAtt
  unfold Spec.attacks at hAtt
  simp only [hSlideEmpty, List.any_nil, Bool.or_false, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hAtt
  rcases hAtt with ⟨d, hd, hc, hr⟩
  have hb := pawnSilverGoldish_step_bounds .white k hk d hd
  rw [← hc, ← hr] at hb
  refine ⟨?_, hb.2.1, hb.2.2⟩
  intro heq; subst heq; simp at hb

/-- Any non-leap piece at `src ≠ wk` stepping into `dst ∈ king_power wk` sits inside `lion_king_power wk`. -/
theorem non_leap_src_in_lion_king_power (wk src dst : Square) (k : Kind)
    (hk : PositionAux.isPawnSilverGoldishKind k = true)
    (hne : src ≠ wk)
    (hMove : (power .black src k).contains dst = true)
    (hKing : (king_power wk).contains dst = true) :
    (lion_king_power wk).contains src = true := by
  unfold lion_king_power
  rw [BitBoard.contains_buildFromPred]
  rw [king_power_contains_iff] at hKing
  have hNonLine : k.isLinePiece = false := by
    cases k <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.isLinePiece] at hk ⊢
  have hSlideEmpty : Spec.slideDirs .black k = [] := by
    cases k <;> simp [Kind.isLinePiece, Spec.slideDirs] at hNonLine ⊢
  unfold power at hMove
  rw [BitBoard.contains_buildFromPred] at hMove
  unfold Spec.attacks at hMove
  simp only [hSlideEmpty, List.any_nil, Bool.or_false, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hMove
  rcases hMove with ⟨d, hd, hc, hr⟩
  have hb := pawnSilverGoldish_step_bounds .black k hk d hd
  rw [← hc, ← hr] at hb
  have hnz : ¬(src.colInt - wk.colInt = 0 ∧ src.rowInt - wk.rowInt = 0) := by
    intro ⟨hc0, hr0⟩
    exact hne (eq_of_colInt_rowInt_eq (by omega) (by omega))
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rcases hKing with ⟨_, hkc, hkr⟩
  rw [nat_max_eq_ite]
  split <;> omega

/-- Coordinate characterization of `BitBoard.rayFrom`. -/
theorem rayFrom_contains_iff_step (a b sq : Square) (sc sr : Int) (dist : Nat)
    (hUnit : (sc = -1 ∨ sc = 0 ∨ sc = 1) ∧ (sr = -1 ∨ sr = 0 ∨ sr = 1) ∧ ¬(sc = 0 ∧ sr = 0))
    (hDist : 1 ≤ dist)
    (hCol : b.colInt - a.colInt = (dist : Int) * sc)
    (hRow : b.rowInt - a.rowInt = (dist : Int) * sr) :
    (BitBoard.rayFrom a b).contains sq = true ↔
      ∃ k : Nat, 1 ≤ k ∧
        sq.colInt = a.colInt + (k : Int) * sc ∧
        sq.rowInt = a.rowInt + (k : Int) * sr := by
  unfold BitBoard.rayFrom
  rw [BitBoard.contains_buildFromPred]
  have hne : (a == b) = false := by
    apply beq_false_of_ne
    intro hab; subst hab
    rcases hUnit with ⟨h1, h2, _⟩
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> omega
  have hLine : ((b.colInt - a.colInt == 0 || b.rowInt - a.rowInt == 0 ||
      (b.colInt - a.colInt).natAbs == (b.rowInt - a.rowInt).natAbs)) = true := by
    rcases hUnit with ⟨h1, h2, _⟩
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> simp_all
  have hsc_eq : (if b.colInt - a.colInt > 0 then (1 : Int) else if b.colInt - a.colInt < 0 then -1 else 0) = sc := by
    rcases hUnit.1 with rfl | rfl | rfl <;> omega
  have hsr_eq : (if b.rowInt - a.rowInt > 0 then (1 : Int) else if b.rowInt - a.rowInt < 0 then -1 else 0) = sr := by
    rcases hUnit.2.1 with rfl | rfl | rfl <;> omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hLine, Bool.not_true, hsc_eq, hsr_eq,
    List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨m, _, hqc, hqr⟩
    exact ⟨m + 1, by omega, hqc, hqr⟩
  · rintro ⟨k, hk1, hqc, hqr⟩
    have hk8 : k ≤ 8 := by
      have := colInt_bounds a; have := colInt_bounds sq
      have := rowInt_bounds a; have := rowInt_bounds sq
      rcases hUnit with ⟨h1, h2, _⟩
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> omega
    have hk_eq : k - 1 + 1 = k := by omega
    refine ⟨k - 1, by omega, ?_, ?_⟩
    · rw [hk_eq]; exact hqc
    · rw [hk_eq]; exact hqr

/-- If `m` is strictly between `a` and `b`, then `b` lies on `rayFrom a m` and `rayFrom a m = rayFrom a b`. -/
theorem rayFrom_eq_of_betweenPred {a b m : Square} (hbet : betweenPred a b m = true) :
    BitBoard.rayFrom a m = BitBoard.rayFrom a b ∧ (BitBoard.rayFrom a b).contains m = true := by
  have hab : a ≠ b := by
    intro h; subst h; simp [betweenPred] at hbet
  have hAl : b.colInt - a.colInt = 0 ∨ b.rowInt - a.rowInt = 0 ∨
             (b.colInt - a.colInt).natAbs = (b.rowInt - a.rowInt).natAbs := by
    unfold betweenPred at hbet
    have hbe : (a == b) = false := beq_false_of_ne hab
    simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hbet
    cases hL : (b.colInt - a.colInt == 0 || b.rowInt - a.rowInt == 0 ||
        (b.colInt - a.colInt).natAbs == (b.rowInt - a.rowInt).natAbs)
    · simp [hL] at hbet
    · simp only [Bool.or_eq_true, beq_iff_eq] at hL; omega
  rcases aligned_unit_step hab hAl with ⟨sc, sr, dist, hUnit, hDist, hCol, hRow⟩
  rw [betweenPred_eq_true_iff_step a b m sc sr dist hUnit hDist hCol hRow] at hbet
  rcases hbet with ⟨km, hkm1, _, hmc, hmr⟩
  have hColM : m.colInt - a.colInt = (km : Int) * sc := by omega
  have hRowM : m.rowInt - a.rowInt = (km : Int) * sr := by omega
  constructor
  · ext sq
    apply Bool.eq_iff_iff.mpr
    rw [rayFrom_contains_iff_step a m sq sc sr km hUnit hkm1 hColM hRowM,
        rayFrom_contains_iff_step a b sq sc sr dist hUnit hDist hCol hRow]
  · exact (rayFrom_contains_iff_step a b m sc sr dist hUnit hDist hCol hRow).mpr ⟨km, hkm1, hmc, hmr⟩

/-- Non-collinearity Lemma: If `dst` is NOT on `rayFrom wk b`, then `b` cannot lie strictly between `wk` and `dst`. -/
theorem betweenPred_false_of_not_in_rayFrom {wk b dst : Square}
    (hNotRay : (BitBoard.rayFrom wk b).contains dst = false) :
    betweenPred wk dst b = false := by
  cases hbet : betweenPred wk dst b
  · rfl
  · exfalso
    have ⟨hEq, _⟩ := rayFrom_eq_of_betweenPred hbet
    have hne : wk ≠ dst := by intro h; subst h; simp [betweenPred] at hbet
    have hAl : dst.colInt - wk.colInt = 0 ∨ dst.rowInt - wk.rowInt = 0 ∨
               (dst.colInt - wk.colInt).natAbs = (dst.rowInt - wk.rowInt).natAbs := by
      unfold betweenPred at hbet
      have hbe : (wk == dst) = false := beq_false_of_ne hne
      simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hbet
      cases hL : (dst.colInt - wk.colInt == 0 || dst.rowInt - wk.rowInt == 0 ||
          (dst.colInt - wk.colInt).natAbs == (dst.rowInt - wk.rowInt).natAbs)
      · simp [hL] at hbet
      · simp only [Bool.or_eq_true, beq_iff_eq] at hL; omega
    rcases aligned_unit_step hne hAl with ⟨sc, sr, dist, hUnit, hDist, hCol, hRow⟩
    have hDstIn : (BitBoard.rayFrom wk dst).contains dst = true :=
      (rayFrom_contains_iff_step wk dst dst sc sr dist hUnit hDist hCol hRow).mpr
        ⟨dist, hDist, by omega, by omega⟩
    rw [← hEq, hNotRay] at hDstIn
    contradiction

/-- Pin-Ray Equivalence Lemma:
    Suppose `b` is strictly between `king` and `att`, and `board att ≠ .empty`.
    For any piece `(c, k)` at `b` attacking `dst` on `board`,
    `dst ∈ rayFrom king b` iff `dst = att ∨ betweenPred king att dst = true`. -/
theorem rayFrom_iff_att_or_between_of_attacks {board : Square → Cell}
    {king b att dst : Square} {c : Color} {k : Kind}
    (hbet : betweenPred king att b = true)
    (hAttOcc : (board att == .empty) = false)
    (hMove : Spec.attacks board c k b dst = true) :
    (BitBoard.rayFrom king b).contains dst = true ↔
      (dst = att ∨ betweenPred king att dst = true) := by
  have hka : king ≠ att := by intro h; subst h; simp [betweenPred] at hbet
  have hAl : att.colInt - king.colInt = 0 ∨ att.rowInt - king.rowInt = 0 ∨
             (att.colInt - king.colInt).natAbs = (att.rowInt - king.rowInt).natAbs := by
    unfold betweenPred at hbet
    have hbe : (king == att) = false := beq_false_of_ne hka
    simp only [hbe, Bool.false_eq_true, ↓reduceIte] at hbet
    cases hL : (att.colInt - king.colInt == 0 || att.rowInt - king.rowInt == 0 ||
        (att.colInt - king.colInt).natAbs == (att.rowInt - king.rowInt).natAbs)
    · simp [hL] at hbet
    · simp only [Bool.or_eq_true, beq_iff_eq] at hL; omega
  rcases aligned_unit_step hka hAl with ⟨sc, sr, ka, hUnit, hka1, hColA, hRowA⟩
  have ⟨hRayEq, _⟩ := rayFrom_eq_of_betweenPred hbet
  rw [hRayEq]
  rw [betweenPred_eq_true_iff_step king att b sc sr ka hUnit hka1 hColA hRowA] at hbet
  rcases hbet with ⟨kb, _, hkblt, hbc, hbr⟩
  constructor
  · intro hInRay
    rw [rayFrom_contains_iff_step king att dst sc sr ka hUnit hka1 hColA hRowA] at hInRay
    rcases hInRay with ⟨kd, hkd1, hdc, hdr⟩
    by_cases hlt : kd < ka
    · right
      exact (betweenPred_eq_true_iff_step king att dst sc sr ka hUnit hka1 hColA hRowA).mpr
        ⟨kd, hkd1, hlt, hdc, hdr⟩
    · by_cases heq : kd = ka
      · left
        subst heq
        exact eq_of_colInt_rowInt_eq (by omega) (by omega)
      · exfalso
        have hgt : ka < kd := by omega
        have hbd_dist : 1 ≤ kd - kb := by omega
        have hColBD : dst.colInt - b.colInt = ((kd - kb : Nat) : Int) * sc := by
          have : ((kd - kb : Nat) : Int) = (kd : Int) - (kb : Int) := by omega
          rw [this]
          rcases hUnit.1 with rfl | rfl | rfl <;> omega
        have hRowBD : dst.rowInt - b.rowInt = ((kd - kb : Nat) : Int) * sr := by
          have : ((kd - kb : Nat) : Int) = (kd : Int) - (kb : Int) := by omega
          rw [this]
          rcases hUnit.2.1 with rfl | rfl | rfl <;> omega
        have hAttBetween : betweenPred b dst att = true :=
          (betweenPred_eq_true_iff_step b dst att sc sr (kd - kb) hUnit hbd_dist hColBD hRowBD).mpr
            ⟨ka - kb, by omega, by omega,
              by have : ((ka - kb : Nat) : Int) = (ka : Int) - (kb : Int) := by omega
                 rw [this]; rcases hUnit.1 with rfl | rfl | rfl <;> omega,
              by have : ((ka - kb : Nat) : Int) = (ka : Int) - (kb : Int) := by omega
                 rw [this]; rcases hUnit.2.1 with rfl | rfl | rfl <;> omega⟩
        rw [attacks_eq_power_and_clear, Bool.and_eq_true, List.all_eq_true] at hMove
        have hClearAtt := hMove.2 att (Square.mem_allSquares att)
        rw [hAttBetween] at hClearAtt
        simp [hAttOcc] at hClearAtt
  · rintro (hEq | hBetDst)
    · subst hEq
      exact (rayFrom_contains_iff_step king dst dst sc sr ka hUnit hka1 hColA hRowA).mpr
        ⟨ka, hka1, by omega, by omega⟩
    · exact (rayFrom_eq_of_betweenPred hBetDst).2

/-!
## Line Pieces and `rook_between` / `bishop_between`
-/

theorem lance_power_rook_between {c : Color} {a b : Square}
    (h : (lance_power c a).contains b = true) :
    ∀ m, (rook_between a b).contains m = betweenPred a b m := by
  intro m
  unfold lance_power at h
  rw [power_of_no_step_iff rfl] at h
  rcases h with ⟨d, hd, dist, _, hCol, _⟩
  cases c <;> simp [Spec.slideDirs, Color.isBlack] at hd <;> subst hd
  all_goals
    have hColEq : a.col = b.col := col_eq_of_colInt_eq (by omega)
    unfold rook_between
    rw [BitBoard.contains_buildFromPred]
    simp [hColEq]

theorem rook_power_rook_between {a b : Square}
    (h : (rook_power a).contains b = true) :
    ∀ m, (rook_between a b).contains m = betweenPred a b m := by
  intro m
  unfold rook_power at h
  rw [power_of_no_step_iff rfl] at h
  rcases h with ⟨d, hd, dist, _, hCol, hRow⟩
  simp only [Spec.slideDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  have hOrth : (a.col == b.col || a.row == b.row) = true := by
    rcases hd with rfl | rfl | rfl | rfl
    · simp [row_eq_of_rowInt_eq (a := a) (b := b) (by omega)]
    · simp [col_eq_of_colInt_eq (a := a) (b := b) (by omega)]
    · simp [col_eq_of_colInt_eq (a := a) (b := b) (by omega)]
    · simp [row_eq_of_rowInt_eq (a := a) (b := b) (by omega)]
  unfold rook_between
  rw [BitBoard.contains_buildFromPred, hOrth, Bool.true_and]

theorem bishop_power_bishop_between {a b : Square}
    (h : (bishop_power a).contains b = true) :
    ∀ m, (bishop_between a b).contains m = betweenPred a b m := by
  intro m
  unfold bishop_power at h
  rw [power_of_no_step_iff rfl] at h
  rcases h with ⟨d, hd, dist, hDist, hCol, hRow⟩
  simp only [Spec.slideDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  have hab : a ≠ b ∧ (b.colInt - a.colInt).natAbs = (b.rowInt - a.rowInt).natAbs := by
    rcases hd with rfl | rfl | rfl | rfl <;>
      refine ⟨fun heq => by subst heq; omega, by omega⟩
  unfold bishop_between
  rw [BitBoard.contains_buildFromPred]
  have hne : (a != b) = true := bne_iff_ne.mpr hab.1
  have hdiag : ((b.colInt - a.colInt).natAbs == (b.rowInt - a.rowInt).natAbs) = true :=
    beq_iff_eq.mpr hab.2
  simp [hne, hdiag]

private theorem not_king_power_of_betweenPred {a b m : Square}
    (hBet : betweenPred a b m = true) :
    (king_power a).contains b = false := by
  cases hk : (king_power a).contains b
  · rfl
  · exfalso
    unfold king_power power at hk
    rw [BitBoard.contains_buildFromPred] at hk
    unfold Spec.attacks at hk
    have hSlideK : Spec.slideDirs .black .king = [] := rfl
    simp only [hSlideK, List.any_nil, Bool.or_false] at hk
    have hf := stepDirs_no_between .black .king a b m hk
    rw [hBet] at hf
    contradiction

theorem line_piece_power_of_between (c : Color) (k : Kind) (kingSq attSq b : Square)
    (hPow : (power c kingSq k).contains attSq = true)
    (hBet : betweenPred kingSq attSq b = true) :
    k.isLinePiece = true ∧
      ((k = .lance ∧ (lance_power c kingSq).contains attSq = true) ∨
       (PositionAux.isBishopishKind k = true ∧ (bishop_power kingSq).contains attSq = true) ∨
       (PositionAux.isRookishKind k = true ∧ (rook_power kingSq).contains attSq = true)) := by
  by_cases hLine : k.isLinePiece = true
  · refine ⟨hLine, ?_⟩
    cases k <;> simp [Kind.isLinePiece] at hLine
    case lance =>
      exact Or.inl ⟨rfl, hPow⟩
    case bishop =>
      right; left
      refine ⟨rfl, ?_⟩
      unfold bishop_power
      unfold power at hPow ⊢
      rw [BitBoard.contains_buildFromPred] at hPow ⊢
      rwa [bishop_attacks_color_indep _ c] at hPow
    case proBishop =>
      right; left
      refine ⟨rfl, ?_⟩
      unfold power at hPow
      rw [BitBoard.contains_buildFromPred, proBishop_attacks_eq, bishop_attacks_color_indep _ c,
          not_king_power_of_betweenPred hBet, Bool.or_false] at hPow
      unfold bishop_power power
      rwa [BitBoard.contains_buildFromPred]
    case rook =>
      right; right
      refine ⟨rfl, ?_⟩
      unfold rook_power
      unfold power at hPow ⊢
      rw [BitBoard.contains_buildFromPred] at hPow ⊢
      rwa [rook_attacks_color_indep _ c] at hPow
    case proRook =>
      right; right
      refine ⟨rfl, ?_⟩
      unfold power at hPow
      rw [BitBoard.contains_buildFromPred, proRook_attacks_eq, rook_attacks_color_indep _ c,
          not_king_power_of_betweenPred hBet, Bool.or_false] at hPow
      unfold rook_power power
      rwa [BitBoard.contains_buildFromPred]
  · exfalso
    have hLineF : k.isLinePiece = false := Bool.eq_false_iff.mpr hLine
    have hSlideEmpty : Spec.slideDirs c k = [] := by
      cases k <;> simp [Kind.isLinePiece, Spec.slideDirs] at hLineF ⊢
    unfold power at hPow
    rw [BitBoard.contains_buildFromPred] at hPow
    unfold Spec.attacks at hPow
    simp only [hSlideEmpty, List.any_nil, Bool.or_false] at hPow
    have hf := stepDirs_no_between c k kingSq attSq b hPow
    rw [hBet] at hf
    contradiction

/-!
## Direct Check Invariance Across Piece Moves
-/

private theorem promote_preserves_line_family {k fk : Kind}
    (hKind : fk = k ∨ k.promote = some fk) :
    (fk = .lance → k = .lance) ∧
    (PositionAux.isBishopishKind fk = true → PositionAux.isBishopishKind k = true) ∧
    (PositionAux.isRookishKind fk = true → PositionAux.isRookishKind k = true) := by
  cases k <;> cases fk <;>
    simp [Kind.promote, PositionAux.isBishopishKind, PositionAux.isRookishKind] at hKind ⊢

/-- If Black's piece `k` at `src` did not already check `wk` on `board`, moving `(src → dst)` with
    optional promotion `fk` cannot create a backward sliding check from `dst` through `src` to `wk`. -/
theorem no_backward_slide_check_through_src
    {board board' : Square → Cell} {src dst wk : Square} {k fk : Kind}
    (hNoPreCheck : Spec.attacks board .black k src wk = false)
    (hMove : Spec.attacks board .black k src dst = true)
    (hKind : fk = k ∨ k.promote = some fk)
    (hFrame : ∀ m, m ≠ src → m ≠ dst → (board' m == .empty) = (board m == .empty))
    (hBet : betweenPred dst wk src = true) :
    Spec.attacks board' .black fk dst wk = false := by
  rw [attacks_eq_power_and_clear]
  cases hPow : (power .black dst fk).contains wk
  · rfl
  · simp only [Bool.true_and]
    have ⟨_, hFam⟩ := line_piece_power_of_between .black fk dst wk src hPow hBet
    have ⟨hLan, hBish, hRook⟩ := promote_preserves_line_family hKind
    have hSlideRay :
        ∃ d ∈ Spec.slideDirs .black k, ∃ dist : Nat, 1 ≤ dist ∧
          wk.colInt - dst.colInt = (dist : Int) * d.1 ∧
          wk.rowInt - dst.rowInt = (dist : Int) * d.2 := by
      rcases hFam with ⟨rfl, hLPow⟩ | ⟨hBP, hBPow⟩ | ⟨hRP, hRPow⟩
      · exfalso
        have hkL : k = .lance := hLan rfl
        subst hkL
        unfold lance_power at hLPow
        rw [power_of_no_step_iff rfl] at hLPow
        rcases hLPow with ⟨d, hd, dist, hDist, hCol, hRow⟩
        simp only [Spec.slideDirs, Color.isBlack, ↓reduceIte, List.mem_singleton] at hd
        subst hd
        have hUnitL : ((0 : Int) = -1 ∨ (0 : Int) = 0 ∨ (0 : Int) = 1) ∧
                      ((-1 : Int) = -1 ∨ (-1 : Int) = 0 ∨ (-1 : Int) = 1) ∧
                      ¬((0 : Int) = 0 ∧ (-1 : Int) = 0) := by decide
        rw [betweenPred_eq_true_iff_step dst wk src 0 (-1) dist hUnitL hDist hCol hRow] at hBet
        rcases hBet with ⟨ks, hks1, _, _, hsr⟩
        rw [attacks_eq_power_and_clear, Bool.and_eq_true] at hMove
        have hMovePow := (power_of_no_step_iff rfl src dst).mp hMove.1
        rcases hMovePow with ⟨d2, hd2, dist2, hDist2, _, hRow2⟩
        simp only [Spec.slideDirs, Color.isBlack, ↓reduceIte, List.mem_singleton] at hd2
        subst hd2
        dsimp only at hRow2
        omega
      · have hkB : PositionAux.isBishopishKind k = true := hBish hBP
        unfold bishop_power at hBPow
        rw [power_of_no_step_iff rfl] at hBPow
        rcases hBPow with ⟨d, hd, dist, hDist, hCol, hRow⟩
        have hdK : d ∈ Spec.slideDirs .black k := by
          cases k <;> simp [PositionAux.isBishopishKind, Spec.slideDirs] at hkB hd ⊢ <;> exact hd
        exact ⟨d, hdK, dist, hDist, hCol, hRow⟩
      · have hkR : PositionAux.isRookishKind k = true := hRook hRP
        unfold rook_power at hRPow
        rw [power_of_no_step_iff rfl] at hRPow
        rcases hRPow with ⟨d, hd, dist, hDist, hCol, hRow⟩
        have hdK : d ∈ Spec.slideDirs .black k := by
          cases k <;> simp [PositionAux.isRookishKind, Spec.slideDirs] at hkR hd ⊢ <;> exact hd
        exact ⟨d, hdK, dist, hDist, hCol, hRow⟩
    rcases hSlideRay with ⟨⟨d1, d2⟩, hdK, dist, hDist, hCol, hRow⟩
    have hUnit := slideDirs_unit .black k (d1, d2) hdK
    dsimp only at hUnit hCol hRow
    rw [betweenPred_eq_true_iff_step dst wk src d1 d2 dist hUnit hDist hCol hRow] at hBet
    rcases hBet with ⟨ks, hks1, hkslt, hsc, hsr⟩
    have hSubDist : 1 ≤ dist - ks := by omega
    have hColSW : wk.colInt - src.colInt = ((dist - ks : Nat) : Int) * d1 := by
      have : ((dist - ks : Nat) : Int) = (dist : Int) - (ks : Int) := by omega
      rw [this]; rcases hUnit.1 with rfl | rfl | rfl <;> omega
    have hRowSW : wk.rowInt - src.rowInt = ((dist - ks : Nat) : Int) * d2 := by
      have : ((dist - ks : Nat) : Int) = (dist : Int) - (ks : Int) := by omega
      rw [this]; rcases hUnit.2.1 with rfl | rfl | rfl <;> omega
    have hPowSW : (power .black src k).contains wk = true :=
      slide_in_power hdK hSubDist hColSW hRowSW
    rw [attacks_eq_power_and_clear, hPowSW, Bool.true_and] at hNoPreCheck
    apply Bool.eq_false_iff.mpr
    intro hAll'
    rw [List.all_eq_true] at hAll'
    have hNotAll : ¬(Square.allSquares.all (fun m => !betweenPred src wk m || (board m == .empty)) = true) := by
      rw [hNoPreCheck]; decide
    apply hNotAll
    rw [List.all_eq_true]
    intro m _
    cases hBetSW : betweenPred src wk m
    · simp
    · simp only [Bool.not_true, Bool.false_or]
      have hBetSW' := hBetSW
      rw [betweenPred_eq_true_iff_step src wk m d1 d2 (dist - ks) hUnit hSubDist hColSW hRowSW] at hBetSW'
      rcases hBetSW' with ⟨km, hkm1, hkmlt, hmc, hmr⟩
      have hBetDW : betweenPred dst wk m = true :=
        (betweenPred_eq_true_iff_step dst wk m d1 d2 dist hUnit hDist hCol hRow).mpr
          ⟨ks + km, by omega, by omega,
            by have : ((ks + km : Nat) : Int) = (ks : Int) + (km : Int) := by omega
               rw [this]; rcases hUnit.1 with rfl | rfl | rfl <;> omega,
            by have : ((ks + km : Nat) : Int) = (ks : Int) + (km : Int) := by omega
               rw [this]; rcases hUnit.2.1 with rfl | rfl | rfl <;> omega⟩
      have hm_ne_src : m ≠ src := (ne_endpoints_of_betweenPred hBetSW).1
      have hm_ne_dst : m ≠ dst := (ne_endpoints_of_betweenPred hBetDW).1
      have hOnPrime := hAll' m (Square.mem_allSquares m)
      rw [hBetDW, Bool.not_true, Bool.false_or, hFrame m hm_ne_src hm_ne_dst] at hOnPrime
      exact hOnPrime

/-- Direct-check invariance across a Black move `(src → dst)` with optional promotion `(k → fk)`:
    Assuming Black's piece at `src` was not already checking `wk`, the post-move direct attack
    `Spec.attacks board' .black fk dst wk` coincides with the pre-move reverse check query
    `Spec.attacks board .white fk wk dst`. -/
theorem direct_check_unchanged_after_move
    {board board' : Square → Cell} {src dst wk : Square} {k fk : Kind}
    (hNoPreCheck : Spec.attacks board .black k src wk = false)
    (hMove : Spec.attacks board .black k src dst = true)
    (hKind : fk = k ∨ k.promote = some fk)
    (hSrcEmpty : board' src = .empty)
    (hFrame : ∀ m, m ≠ src → m ≠ dst → (board' m == .empty) = (board m == .empty)) :
    Spec.attacks board' .black fk dst wk = Spec.attacks board .white fk wk dst := by
  let _ := hSrcEmpty
  have hSymm := attacks_opposite_symm board .white fk wk dst
  dsimp only [Color.opposite] at hSymm
  rw [hSymm]
  cases hBetSrc : betweenPred dst wk src
  · rw [attacks_eq_power_and_clear, attacks_eq_power_and_clear]
    congr 1
    apply List.all_congr rfl
    intro m
    cases hBetM : betweenPred dst wk m
    · rfl
    · simp only [Bool.not_true, Bool.false_or]
      have hm_ne_src : m ≠ src := by
        intro heq; subst heq; rw [hBetSrc] at hBetM; contradiction
      have hm_ne_dst : m ≠ dst := (ne_endpoints_of_betweenPred hBetM).1
      exact hFrame m hm_ne_src hm_ne_dst
  · have h1 := no_backward_slide_check_through_src hNoPreCheck hMove hKind hFrame hBetSrc
    have h2 := no_backward_slide_check_through_src hNoPreCheck hMove hKind (fun _ _ _ => rfl) hBetSrc
    rw [h1, h2]

end Fmrs.Proofs
