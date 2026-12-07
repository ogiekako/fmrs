import Fmrs.FutsuuSpec
import Fmrs.Proofs.FutsuuLemmas
import Fmrs.Proofs.FutsuuTheorems

namespace Fmrs.Proofs

open Fmrs.FutsuuSpec

/-!
# Attacker Strategy (`σ`) & `σ`-Longest PV Certificate Checker (`FutsuuCert.lean`)

Proves with zero `sorry`s, zero custom axioms, and zero `無駄合` concept:
1. Game-theoretic properties of `StrategyForcesOr`, `StrategyForcesAnd`, `IsSigmaPlayout`,
   and `IsSigmaLongestPv`:
   - `strategyForces_implies_isMate`: any winning attacker strategy `σ` proves `IsMateOr` / `IsMateAnd`.
   - `strategyForces_height_unique`: worst-case defender resistance height under `σ` is unique.
   - `strategyForces_playout_le`: every legal defender playout against `σ` has length `≤ H`.
   - `sigmaPlayout_validPv_and_nodup`: every legal playout against a winning strategy `σ`
     is a cycle-free (`states.Nodup`) checkmating trajectory (`IsValidCheckmatingPv`).
2. Executable Boolean `σ`-longest certificate checker `verifySigmaLongestCertB` supporting:
   - `.node idx`: exact full-position DAG edges (exact height witness),
   - `.dom idx`: two-sided hand-dominance DAG edges (`p'.bh ≥ base.bh ∧ p'.wh ≤ base.wh`,
     collapsing exponential futile-drop hand variations in `O(1)` without omitting any legal evasion),
   - `.mate1 mv`: inline 1-ply checkmate leaf compression,
   - relaxed-hand template nodes (`relaxHands`), verified in `O(N log N + E log N)` time.
3. Unconditional soundness theorem `verifySigmaLongestCertB_sound`:
   `verifySigmaLongestCertB root cert pv = true` implies:
   - `ValidFutsuuBlackPos root`
   - `IsMateOr root`
   - `IsSigmaLongestPv root pv`
   - `∃ states, IsValidCheckmatingPv root pv states ∧ states.Nodup ∧ pv.length % 2 = 1`
-/

-- ============================================================================
-- 1. Foundational Theorems on `StrategyForcesOr` & `IsSigmaPlayout`
-- ============================================================================

/-- Any winning strategy `σ` witnesses forced checkmate (`IsMateOr` / `IsMateAnd`). -/
theorem strategyForces_implies_isMate (σ : AttackerStrategy) :
    (∀ (h : Nat) (p : FutsuuPos), StrategyForcesOr σ p h → IsMateOr p) ∧
    (∀ (h : Nat) (q : FutsuuPos), StrategyForcesAnd σ q h → IsMateAnd q) := by
  have main : ∀ (h : Nat),
      (∀ p, StrategyForcesOr σ p h → IsMateOr p) ∧
      (∀ q, StrategyForcesAnd σ q h → IsMateAnd q) := by
    intro h
    induction h using Nat.strongRecOn with
    | ind h ih =>
        refine ⟨?_, ?_⟩
        · intro p hOr
          cases hOr with
          | @step _ q m hq _ _ hChk hAnd =>
              exact IsMateOr.step m q hChk ((ih hq (by omega)).2 q hAnd)
        · intro q hAnd
          cases hAnd with
          | checkmate _ hNoEv =>
              exact IsMateAnd.step (fun m p' hEv => False.elim (hNoEv m p' hEv))
          | @evade _ hmax _ _ _ hAll _ _ =>
              refine IsMateAnd.step (fun m p' hEv => ?_)
              cases hAll m p' hEv with
              | @mk _ h' _ hLe hOr' =>
                  exact (ih h' (by omega)).1 p' hOr'
  exact ⟨fun h p hp => (main h).1 p hp, fun h q hq => (main h).2 q hq⟩

/-- Strategy worst-case height `h` is uniquely determined by `(σ, pos)`. -/
theorem strategyForces_height_unique (σ : AttackerStrategy) :
    (∀ (h1 : Nat) (p : FutsuuPos), StrategyForcesOr σ p h1 →
      ∀ (h2 : Nat), StrategyForcesOr σ p h2 → h1 = h2) ∧
    (∀ (h1 : Nat) (q : FutsuuPos), StrategyForcesAnd σ q h1 →
      ∀ (h2 : Nat), StrategyForcesAnd σ q h2 → h1 = h2) := by
  have main : ∀ (h1 : Nat),
      (∀ p, StrategyForcesOr σ p h1 → ∀ h2, StrategyForcesOr σ p h2 → h1 = h2) ∧
      (∀ q, StrategyForcesAnd σ q h1 → ∀ h2, StrategyForcesAnd σ q h2 → h1 = h2) := by
    intro h1
    induction h1 using Nat.strongRecOn with
    | ind h1 ih =>
        refine ⟨?_, ?_⟩
        · intro p hOr1 h2 hOr2
          cases hOr1 with
          | @step _ q1 m1 hq1 _ hSig1 hChk1 hAnd1 =>
              cases hOr2 with
              | @step _ q2 m2 hq2 _ hSig2 hChk2 hAnd2 =>
                  rw [hSig1] at hSig2
                  injection hSig2 with hmEq
                  subst hmEq
                  rw [hChk1] at hChk2
                  injection hChk2 with hqEq
                  subst hqEq
                  have hEq := (ih hq1 (by omega)).2 q1 hAnd1 hq2 hAnd2
                  omega
        · intro q hAnd1 h2 hAnd2
          cases hAnd1 with
          | checkmate _ hNoEv1 =>
              cases hAnd2 with
              | checkmate _ _ => rfl
              | evade m2 p2 _ _ hEv2 _ =>
                  exact False.elim (hNoEv1 m2 p2 hEv2)
          | @evade _ hmax1 m1 p1 _ hAll1 hEv1 hOr1 =>
              cases hAnd2 with
              | checkmate _ hNoEv2 =>
                  exact False.elim (hNoEv2 m1 p1 hEv1)
              | @evade _ hmax2 m2 p2 _ hAll2 hEv2 hOr2 =>
                  cases hAll2 m1 p1 hEv1 with
                  | @mk _ h1' _ hLe2 hOr1' =>
                      have heq1 := (ih hmax1 (by omega)).1 p1 hOr1 h1' hOr1'
                      cases hAll1 m2 p2 hEv2 with
                      | @mk _ h2' _ hLe1 hOr2' =>
                          have heq2 := (ih h2' (by omega)).1 p2 hOr2' hmax2 hOr2
                          omega
  exact ⟨fun h1 p hp => (main h1).1 p hp, fun h1 q hq => (main h1).2 q hq⟩

/-- Every legal defender playout against `σ` has length at most the strategy height `h`. -/
theorem strategyForces_playout_le (σ : AttackerStrategy) :
    (∀ (h : Nat) (p : FutsuuPos), StrategyForcesOr σ p h →
      ∀ (pv : List Movement), IsSigmaPlayout σ p pv → pv.length ≤ h) ∧
    (∀ (h : Nat) (q : FutsuuPos), StrategyForcesAnd σ q h →
      ∀ (pv : List Movement), IsSigmaPlayout σ q pv → pv.length ≤ h) := by
  have main : ∀ (h : Nat),
      (∀ p, StrategyForcesOr σ p h → ∀ pv, IsSigmaPlayout σ p pv → pv.length ≤ h) ∧
      (∀ q, StrategyForcesAnd σ q h → ∀ pv, IsSigmaPlayout σ q pv → pv.length ≤ h) := by
    intro h
    induction h using Nat.strongRecOn with
    | ind h ih =>
        refine ⟨?_, ?_⟩
        · intro p hOr pv hPlay
          cases hOr with
          | @step _ q m hq hTurnB hSig hChk hAnd =>
              cases hPlay with
              | checkmate hTurnW _ => rw [hTurnB] at hTurnW; cases hTurnW
              | andStep hTurnW _ _ => rw [hTurnB] at hTurnW; cases hTurnW
              | orStep _ hSig' hChk' hRest =>
                  rw [hSig] at hSig'
                  injection hSig' with hmEq
                  subst hmEq
                  rw [hChk] at hChk'
                  injection hChk' with hqEq
                  subst hqEq
                  have hSub := (ih hq (by omega)).2 q hAnd _ hRest
                  simp only [List.length_cons]
                  omega
        · intro q hAnd pv hPlay
          cases hAnd with
          | checkmate hTurnW hNoEv =>
              cases hPlay with
              | checkmate _ _ => simp
              | orStep hTurnB _ _ _ => rw [hTurnW] at hTurnB; cases hTurnB
              | andStep _ hEv _ => exact False.elim (hNoEv _ _ hEv)
          | @evade _ hmax _ _ hTurnW hAll _ _ =>
              cases hPlay with
              | checkmate _ _ => simp
              | orStep hTurnB _ _ _ => rw [hTurnW] at hTurnB; cases hTurnB
              | andStep _ hEv hRest =>
                  cases hAll _ _ hEv with
                  | @mk _ h' _ hLe hOr' =>
                      have hSub := (ih h' (by omega)).1 _ hOr' _ hRest
                      simp only [List.length_cons]
                      omega
  exact ⟨fun h p hp => (main h).1 p hp, fun h q hq => (main h).2 q hq⟩

private def HasStrategyHeight (σ : AttackerStrategy) (s : FutsuuPos) (h : Nat) : Prop :=
  if s.turn.isBlack then StrategyForcesOr σ s h else StrategyForcesAnd σ s h

private theorem hasStrategyHeight_unique {σ : AttackerStrategy} {s : FutsuuPos} {h1 h2 : Nat}
    (hS1 : HasStrategyHeight σ s h1) (hS2 : HasStrategyHeight σ s h2) : h1 = h2 := by
  unfold HasStrategyHeight at hS1 hS2
  cases ht : s.turn <;> simp only [ht, Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hS1 hS2
  · exact (strategyForces_height_unique σ).1 h1 s hS1 h2 hS2
  · exact (strategyForces_height_unique σ).2 h1 s hS1 h2 hS2

private theorem sigmaPlayout_trajectory {σ : AttackerStrategy} {cur : FutsuuPos} {pv : List Movement}
    (hPlay : IsSigmaPlayout σ cur pv) :
    ∀ (h : Nat), HasStrategyHeight σ cur h →
      ∃ states,
        pvStatesFrom cur pv = some states ∧
        (∀ s ∈ states, ∃ hs, hs ≤ h ∧ HasStrategyHeight σ s hs) ∧
        states.Nodup ∧
        ∃ lastPos, states.getLast? = some lastPos ∧
          lastPos.turn = .white ∧
          (∀ m p', applyWhiteFutsuuEvasion lastPos m ≠ some p') := by
  induction hPlay with
  | @checkmate q hTurnW hNoEv =>
      intro h hSH
      refine ⟨[q], rfl, ?_, by simp, q, rfl, hTurnW, hNoEv⟩
      intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      exact ⟨h, Nat.le_refl h, hSH⟩
  | @orStep p q m rest hTurnB hSig hChk _ ih =>
      intro h hSH
      have hOr : StrategyForcesOr σ p h := by
        unfold HasStrategyHeight at hSH
        simpa [hTurnB, Color.isBlack] using hSH
      cases hOr with
      | @step _ q0 m0 hq _ hSig0 hChk0 hAnd0 =>
          rw [hSig] at hSig0
          injection hSig0 with hmEq
          subst hmEq
          rw [hChk] at hChk0
          injection hChk0 with hqEq
          subst hqEq
          have hStep : applyFutsuuStep p m = some q := by
            unfold applyFutsuuStep
            simp [hTurnB, Color.isBlack, hChk]
          have hTurnQ : q.turn = .white := by
            have ht := applyFutsuuStep_turn_opposite hStep
            simpa [hTurnB, Color.opposite] using ht
          have hSHQ : HasStrategyHeight σ q hq := by
            unfold HasStrategyHeight
            simp [hTurnQ, Color.isBlack, hAnd0]
          obtain ⟨tail, hPvTail, hBoundTail, hNodupTail, lastPos, hLastTail, hLastW, hLastCm⟩ :=
            ih hq hSHQ
          have hNotInTail : p ∉ tail := by
            intro hMem
            rcases hBoundTail p hMem with ⟨hs, hLe, hSHP⟩
            have hEq := hasStrategyHeight_unique hSH hSHP
            omega
          refine ⟨p :: tail, ?_, ?_, List.nodup_cons.mpr ⟨hNotInTail, hNodupTail⟩,
            lastPos, ?_, hLastW, hLastCm⟩
          · simp [pvStatesFrom, hStep, hPvTail]
          · intro s hs
            rcases List.mem_cons.mp hs with rfl | hInTail
            · exact ⟨hq + 1, Nat.le_refl _, hSH⟩
            · rcases hBoundTail s hInTail with ⟨hs', hLe', hSHS⟩
              exact ⟨hs', by omega, hSHS⟩
          · have hTailNe : tail ≠ [] := (pvStatesFrom_head_and_length hPvTail).1
            cases tail with
            | nil => contradiction
            | cons _ _ => exact hLastTail
  | @andStep q p' m rest hTurnW hEv _ ih =>
      intro h hSH
      have hAnd : StrategyForcesAnd σ q h := by
        unfold HasStrategyHeight at hSH
        simpa [hTurnW, Color.isBlack] using hSH
      cases hAnd with
      | checkmate _ hNoEv => exact False.elim (hNoEv m p' hEv)
      | @evade _ hmax _ _ _ hAll _ _ =>
          cases hAll m p' hEv with
          | @mk _ h' _ hLe hOr' =>
              have hStep : applyFutsuuStep q m = some p' := by
                unfold applyFutsuuStep
                simp [hTurnW, Color.isBlack, hEv]
              have hTurnP' : p'.turn = .black := by
                have ht := applyFutsuuStep_turn_opposite hStep
                simpa [hTurnW, Color.opposite] using ht
              have hSHP' : HasStrategyHeight σ p' h' := by
                unfold HasStrategyHeight
                simp [hTurnP', Color.isBlack, hOr']
              obtain ⟨tail, hPvTail, hBoundTail, hNodupTail, lastPos, hLastTail, hLastW, hLastCm⟩ :=
                ih h' hSHP'
              have hNotInTail : q ∉ tail := by
                intro hMem
                rcases hBoundTail q hMem with ⟨hs, hLeS, hSHQ⟩
                have hEq := hasStrategyHeight_unique hSH hSHQ
                omega
              refine ⟨q :: tail, ?_, ?_, List.nodup_cons.mpr ⟨hNotInTail, hNodupTail⟩,
                lastPos, ?_, hLastW, hLastCm⟩
              · simp [pvStatesFrom, hStep, hPvTail]
              · intro s hs
                rcases List.mem_cons.mp hs with rfl | hInTail
                · exact ⟨hmax + 1, Nat.le_refl _, hSH⟩
                · rcases hBoundTail s hInTail with ⟨hs', hLe', hSHS⟩
                  exact ⟨hs', by omega, hSHS⟩
              · have hTailNe : tail ≠ [] := (pvStatesFrom_head_and_length hPvTail).1
                cases tail with
                | nil => contradiction
                | cons _ _ => exact hLastTail

theorem sigmaPlayout_validPv_and_nodup {σ : AttackerStrategy} {root : FutsuuPos}
    {H : Nat} {pv : List Movement}
    (hOr : StrategyForcesOr σ root H)
    (hPlay : IsSigmaPlayout σ root pv) :
    ∃ states,
      IsValidCheckmatingPv root pv states ∧
      states.Nodup ∧
      pv.length % 2 = 1 := by
  have hTurnB : root.turn = .black := by
    cases hOr with | step ht _ _ _ => exact ht
  have hSH : HasStrategyHeight σ root H := by
    unfold HasStrategyHeight
    simp [hTurnB, Color.isBlack, hOr]
  obtain ⟨states, hPv, _, hNodup, lastPos, hLast, hLastW, hLastCm⟩ :=
    sigmaPlayout_trajectory hPlay H hSH
  have hValidPv : IsValidCheckmatingPv root pv states :=
    ⟨hTurnB, hPv, lastPos, hLast, hLastW, hLastCm⟩
  exact ⟨states, hValidPv, hNodup, isValidCheckmatingPv_odd_length hValidPv⟩

-- ============================================================================
-- 2. Two-Sided Hand Dominance (`dominatesPosB`) & Step Simulation Lemmas
-- ============================================================================

/-- `p` dominates `base` (`p ⪰ base`): identical turn and 81-square board, with
    `p.blackHand ≥ base.blackHand` and `p.whiteHand ≤ base.whiteHand`. -/
def dominatesPosB (p base : FutsuuPos) : Bool :=
  (p.turn == base.turn) &&
  Generated.same_board_pos p.toPosAux base.toPosAux &&
  p.blackHand.geAll base.blackHand &&
  base.whiteHand.geAll p.whiteHand

theorem dominatesPosB_unpack {p base : FutsuuPos} (h : dominatesPosB p base = true) :
    p.turn = base.turn ∧
    p.board = base.board ∧
    p.blackHand.geAll base.blackHand = true ∧
    base.whiteHand.geAll p.whiteHand = true := by
  unfold dominatesPosB at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hT, hB⟩, hBh⟩, hWh⟩
  exact ⟨eq_of_beq hT, (same_board_pos_iff_board_eq p base).mp hB, hBh, hWh⟩

theorem dominatesPosB_mk {p base : FutsuuPos}
    (hT : p.turn = base.turn)
    (hB : p.board = base.board)
    (hBh : p.blackHand.geAll base.blackHand = true)
    (hWh : base.whiteHand.geAll p.whiteHand = true) :
    dominatesPosB p base = true := by
  unfold dominatesPosB
  have hBB := (same_board_pos_iff_board_eq p base).mpr hB
  simp [hT, hBB, hBh, hWh]

theorem dominatesPosB_refl (p : FutsuuPos) : dominatesPosB p p = true := by
  apply dominatesPosB_mk rfl rfl
  · rw [MKey.geAll_eq_true_iff]; intro _; exact Nat.le_refl _
  · rw [MKey.geAll_eq_true_iff]; intro _; exact Nat.le_refl _

theorem dominatesPosB_trans {a b c : FutsuuPos}
    (hab : dominatesPosB a b = true) (hbc : dominatesPosB b c = true) :
    dominatesPosB a c = true := by
  obtain ⟨hT1, hB1, hBh1, hWh1⟩ := dominatesPosB_unpack hab
  obtain ⟨hT2, hB2, hBh2, hWh2⟩ := dominatesPosB_unpack hbc
  have hBh1A := (MKey.geAll_eq_true_iff _ _).mp hBh1
  have hBh2A := (MKey.geAll_eq_true_iff _ _).mp hBh2
  have hWh1A := (MKey.geAll_eq_true_iff _ _).mp hWh1
  have hWh2A := (MKey.geAll_eq_true_iff _ _).mp hWh2
  apply dominatesPosB_mk (hT1.trans hT2) (hB1.trans hB2)
  · rw [MKey.geAll_eq_true_iff]; intro k; have := hBh1A k; have := hBh2A k; omega
  · rw [MKey.geAll_eq_true_iff]; intro k; have := hWh1A k; have := hWh2A k; omega

theorem dominatesPosB_antisymm {a b : FutsuuPos}
    (hab : dominatesPosB a b = true) (hba : dominatesPosB b a = true) :
    a = b := by
  obtain ⟨hT1, hB1, hBh1, hWh1⟩ := dominatesPosB_unpack hab
  obtain ⟨_, _, hBh2, hWh2⟩ := dominatesPosB_unpack hba
  have hBh1A := (MKey.geAll_eq_true_iff _ _).mp hBh1
  have hBh2A := (MKey.geAll_eq_true_iff _ _).mp hBh2
  have hWh1A := (MKey.geAll_eq_true_iff _ _).mp hWh1
  have hWh2A := (MKey.geAll_eq_true_iff _ _).mp hWh2
  have hBhEq : a.blackHand = b.blackHand := by
    ext k; have := hBh1A k; have := hBh2A k; omega
  have hWhEq : a.whiteHand = b.whiteHand := by
    ext k; have := hWh1A k; have := hWh2A k; omega
  cases a; cases b
  dsimp only at hT1 hB1 hBhEq hWhEq
  subst hT1; subst hB1; subst hBhEq; subst hWhEq
  rfl

private theorem updateHandsOnMove_dom (mover : Color)
    (bhBase bhReal whBase whReal : MKey) (b : Square → Cell) (m : Movement)
    (hBh : bhReal.geAll bhBase = true) (hWh : whBase.geAll whReal = true) :
    (updateHandsOnMove mover bhReal whReal b m).1.geAll
      (updateHandsOnMove mover bhBase whBase b m).1 = true ∧
    (updateHandsOnMove mover bhBase whBase b m).2.geAll
      (updateHandsOnMove mover bhReal whReal b m).2 = true := by
  have hBhAll := (MKey.geAll_eq_true_iff bhReal bhBase).mp hBh
  have hWhAll := (MKey.geAll_eq_true_iff whBase whReal).mp hWh
  rw [MKey.geAll_eq_true_iff, MKey.geAll_eq_true_iff]
  unfold updateHandsOnMove
  cases mover <;> cases m with
  | drop d dk =>
      simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun k => ?_, fun k => ?_⟩
      all_goals
        try rw [MKey.kindCount_decKind, MKey.kindCount_decKind]
        have := hBhAll k; have := hBhAll dk; have := hWhAll k; have := hWhAll dk
        first | omega | (split <;> omega)
  | move s d pr =>
      dsimp only
      cases b d with
      | empty => exact ⟨hBhAll, hWhAll⟩
      | stone => exact ⟨hBhAll, hWhAll⟩
      | piece _ ck =>
          simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun k => ?_, fun k => ?_⟩
          all_goals
            try rw [MKey.kindCount_incKind, MKey.kindCount_incKind]
            have := hBhAll k; have := hBhAll ck.maybe_unpromote
            have := hWhAll k; have := hWhAll ck.maybe_unpromote
            first | omega | (split <;> omega)

/-- Any legal Black check on `pBase` remains legal on `pReal ⪰ pBase` and preserves `⪰`. -/
theorem applyBlackFutsuuCheck_dom {pReal pBase qBase : FutsuuPos} {m : Movement}
    (hVPBase : ValidFutsuuBlackPos pBase)
    (hDom : dominatesPosB pReal pBase = true)
    (hChk : applyBlackFutsuuCheck pBase m = some qBase) :
    ∃ qReal,
      applyBlackFutsuuCheck pReal m = some qReal ∧
      dominatesPosB qReal qBase = true := by
  obtain ⟨hT, hB, hBh, hWh⟩ := dominatesPosB_unpack hDom
  have hBhAll := (MKey.geAll_eq_true_iff _ _).mp hBh
  have hLegBase : IsLegalFutsuuCheck pBase m :=
    (applyBlackFutsuuCheck_isSome_iff pBase m).mp (by simp [hChk])
  unfold IsLegalFutsuuCheck isLegalFutsuuCheckB at hLegBase
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLegBase
  rcases hLegBase with ⟨⟨hTurnB, hSpecBase⟩, hNoUchiBase⟩
  have hAppEq : Spec.applyBlackMove pReal.toSpecPos m = Spec.applyBlackMove pBase.toSpecPos m := by
    cases m with
    | move s d pr =>
        unfold Spec.applyBlackMove; simp [hB]
    | drop d dk =>
        unfold Spec.isLegalCheckB at hSpecBase
        unfold Spec.applyBlackMove at hSpecBase ⊢
        dsimp only at hSpecBase ⊢
        cases hk1 : dk.isHandKind with
        | false => simp [hk1] at hSpecBase
        | true =>
            cases hk2 : pBase.toSpecPos.blackHand dk with
            | false => simp [hk1, hk2] at hSpecBase
            | true =>
                have hCnt : pBase.blackHand.kindCount dk > 0 := by
                  dsimp only [FutsuuPos.toSpecPos] at hk2
                  exact of_decide_eq_true hk2
                have hHk2' : pReal.toSpecPos.blackHand dk = true := by
                  dsimp only [FutsuuPos.toSpecPos]
                  exact decide_eq_true (by have := hBhAll dk; omega)
                have hBSpec : pReal.toSpecPos.board = pBase.toSpecPos.board := hB
                rw [hHk2', hBSpec]
  have hSpecReal : Spec.isLegalCheckB pReal.toSpecPos m = true := by
    unfold Spec.isLegalCheckB at hSpecBase ⊢
    rwa [hAppEq]
  have hNoUchiReal : isUchifuzumeB pReal m = false := by
    cases m with
    | move _ _ _ => rfl
    | drop d dk =>
        cases dk with
        | pawn =>
            obtain ⟨hEmp, hWC, hBS⟩ := pawn_drop_legal_unpack hSpecBase
            obtain ⟨_, hEqU⟩ := uchifuzume_kernel_eq_and_board_only hVPBase hB.symm hEmp hWC hBS
            rw [← hEqU]; exact hNoUchiBase
        | _ => rfl
  have hLegRealB : isLegalFutsuuCheckB pReal m = true := by
    unfold isLegalFutsuuCheckB
    rw [hT, hTurnB, hSpecReal, hNoUchiReal]; rfl
  have hLegBaseB : isLegalFutsuuCheckB pBase m = true := by
    unfold isLegalFutsuuCheckB; simp [hTurnB, hSpecBase, hNoUchiBase]
  unfold applyBlackFutsuuCheck at hChk
  simp only [hLegBaseB, ↓reduceIte] at hChk
  cases hAppBase : Spec.applyBlackMove pBase.toSpecPos m with
  | none => rw [hAppBase] at hChk; contradiction
  | some board' =>
      rw [hAppBase] at hChk
      simp only [Option.some.injEq] at hChk
      let qReal : FutsuuPos := {
        board := board'
        blackHand := (updateHandsOnMove .black pReal.blackHand pReal.whiteHand pBase.board m).1
        whiteHand := (updateHandsOnMove .black pReal.blackHand pReal.whiteHand pBase.board m).2
        turn := .white
      }
      have hChkReal : applyBlackFutsuuCheck pReal m = some qReal := by
        unfold applyBlackFutsuuCheck
        simp [hLegRealB, hAppEq, hAppBase, hB, qReal]
      obtain ⟨hBhNext, hWhNext⟩ :=
        updateHandsOnMove_dom .black pBase.blackHand pReal.blackHand pBase.whiteHand pReal.whiteHand
          pBase.board m hBh hWh
      refine ⟨qReal, hChkReal, dominatesPosB_mk ?_ ?_ ?_ ?_⟩
      · rw [← hChk]
      · rw [← hChk]
      · rw [← hChk]; exact hBhNext
      · rw [← hChk]; exact hWhNext

/-- Any legal White evasion on `qReal` (where `qReal ⪰ qBase`) is ALSO legal on `qBase` and preserves `⪰`. -/
theorem applyWhiteFutsuuEvasion_dom {qReal qBase pReal' : FutsuuPos} {m : Movement}
    (hVQBase : ValidFutsuuWhitePos qBase)
    (hDom : dominatesPosB qReal qBase = true)
    (hEvReal : applyWhiteFutsuuEvasion qReal m = some pReal') :
    ∃ pBase',
      applyWhiteFutsuuEvasion qBase m = some pBase' ∧
      dominatesPosB pReal' pBase' = true := by
  obtain ⟨hT, hB, hBh, hWh⟩ := dominatesPosB_unpack hDom
  have hWhAll := (MKey.geAll_eq_true_iff _ _).mp hWh
  have hLegReal : IsLegalFutsuuEvasion qReal m :=
    (applyWhiteFutsuuEvasion_isSome_iff qReal m).mp (by simp [hEvReal])
  unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB at hLegReal
  rw [Bool.and_eq_true] at hLegReal
  rcases hLegReal with ⟨_, hSpecReal⟩
  have hAppEq : Spec.applyTurnMove qBase.toSpecPos m = Spec.applyTurnMove qReal.toSpecPos m := by
    cases m with
    | move s d pr =>
        unfold Spec.applyTurnMove; simp [hB, hT]
    | drop d dk =>
        unfold Spec.isLegalEvasionB at hSpecReal
        unfold Spec.applyTurnMove Spec.hasHand at hSpecReal ⊢
        dsimp only [FutsuuPos.toSpecPos] at hSpecReal ⊢
        rw [hT, hVQBase.turnIsWhite] at hSpecReal ⊢
        simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hSpecReal ⊢
        cases hk1 : dk.isHandKind with
        | false => simp [hk1] at hSpecReal
        | true =>
            cases hk2 : decide (qReal.whiteHand.kindCount dk > 0) with
            | false => simp [hk1, hk2] at hSpecReal
            | true =>
                have hCntReal : qReal.whiteHand.kindCount dk > 0 := of_decide_eq_true hk2
                have hCntBase : qBase.whiteHand.kindCount dk > 0 := by have := hWhAll dk; omega
                simp [hCntBase, hB]
  have hSpecBase : Spec.isLegalEvasionB qBase.toSpecPos false m = true := by
    unfold Spec.isLegalEvasionB at hSpecReal ⊢
    rw [FutsuuPos.toSpecPos_turn, hT, hVQBase.turnIsWhite] at hSpecReal
    rw [hAppEq, FutsuuPos.toSpecPos_turn, hVQBase.turnIsWhite]
    exact hSpecReal
  have hLegBaseB : isLegalFutsuuEvasionB qBase m = true := by
    unfold isLegalFutsuuEvasionB; simp [hVQBase.turnIsWhite, hSpecBase]
  have hLegRealB : isLegalFutsuuEvasionB qReal m = true := by
    unfold isLegalFutsuuEvasionB; simp [hT, hVQBase.turnIsWhite, hSpecReal]
  unfold applyWhiteFutsuuEvasion at hEvReal
  simp only [hLegRealB, ↓reduceIte] at hEvReal
  cases hAppReal : Spec.applyTurnMove qReal.toSpecPos m with
  | none => rw [hAppReal] at hEvReal; contradiction
  | some board' =>
      rw [hAppReal] at hEvReal
      simp only [Option.some.injEq] at hEvReal
      let pBase' : FutsuuPos := {
        board := board'
        blackHand := (updateHandsOnMove .white qBase.blackHand qBase.whiteHand qBase.board m).1
        whiteHand := (updateHandsOnMove .white qBase.blackHand qBase.whiteHand qBase.board m).2
        turn := .black
      }
      have hEvBase : applyWhiteFutsuuEvasion qBase m = some pBase' := by
        unfold applyWhiteFutsuuEvasion
        simp [hLegBaseB, hAppEq, hAppReal, pBase']
      obtain ⟨hBhNext, hWhNext⟩ :=
        updateHandsOnMove_dom .white qBase.blackHand qReal.blackHand qBase.whiteHand qReal.whiteHand
          qBase.board m hBh hWh
      refine ⟨pBase', hEvBase, dominatesPosB_mk ?_ ?_ ?_ ?_⟩
      · rw [← hEvReal]
      · rw [← hEvReal]
      · rw [← hEvReal]; simp only [hB]; exact hBhNext
      · rw [← hEvReal]; simp only [hB]; exact hWhNext

-- ============================================================================
-- 3. Decidable Root Well-Formedness & `O(1)` Board Reification
-- ============================================================================

def isValidFutsuuBlackPosB (p : FutsuuPos) : Bool :=
  (p.turn == .black) &&
  !(Spec.isKingAttacked p.board .white) &&
  (match Square.allSquares.filter (fun sq => p.board sq == .piece .white .king) with
   | [wk] =>
       (p.board wk == .piece .white .king) &&
       Square.allSquares.all (fun sq => !(p.board sq == .piece .white .king) || (sq == wk))
   | _ => false) &&
  (match Square.allSquares.filter (fun sq => p.board sq == .piece .black .king) with
   | [] =>
       Square.allSquares.all (fun sq => !(p.board sq == .piece .black .king))
   | [bk] =>
       Square.allSquares.all (fun sq => !(p.board sq == .piece .black .king) || (sq == bk))
   | _ => false)

theorem isValidFutsuuBlackPosB_sound {p : FutsuuPos}
    (hOk : isValidFutsuuBlackPosB p = true) : ValidFutsuuBlackPos p := by
  unfold isValidFutsuuBlackPosB at hOk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hOk
  rcases hOk with ⟨⟨⟨hTurnB, hWNotChk⟩, hWkOk⟩, hBkOk⟩
  have hWkEx : ∃ wk, p.board wk = .piece .white .king ∧
      ∀ sq, p.board sq = .piece .white .king → sq = wk := by
    split at hWkOk
    · next wk _ =>
        simp only [Bool.and_eq_true, List.all_eq_true] at hWkOk
        refine ⟨wk, eq_of_beq hWkOk.1, fun sq hsq => ?_⟩
        have hall := hWkOk.2 sq (Square.mem_allSquares sq)
        have hBeq : (p.board sq == .piece .white .king) = true := beq_iff_eq.mpr hsq
        simpa [hBeq] using hall
    · contradiction
  have hBkUniq : ∀ sq1 sq2,
      p.board sq1 = .piece .black .king → p.board sq2 = .piece .black .king → sq1 = sq2 := by
    split at hBkOk
    · simp only [List.all_eq_true] at hBkOk
      intro sq1 _ h1 _
      have hall := hBkOk sq1 (Square.mem_allSquares sq1)
      have hBeq : (p.board sq1 == .piece .black .king) = true := beq_iff_eq.mpr h1
      simp [hBeq] at hall
    · next bk _ =>
        simp only [List.all_eq_true] at hBkOk
        intro sq1 sq2 h1 h2
        have hall1 := hBkOk sq1 (Square.mem_allSquares sq1)
        have hall2 := hBkOk sq2 (Square.mem_allSquares sq2)
        have hb1 : (p.board sq1 == .piece .black .king) = true := beq_iff_eq.mpr h1
        have hb2 : (p.board sq2 == .piece .black .king) = true := beq_iff_eq.mpr h2
        have he1 : sq1 = bk := by simpa [hb1] using hall1
        have he2 : sq2 = bk := by simpa [hb2] using hall2
        exact he1.trans he2.symm
    · contradiction
  exact {
    turnIsBlack := eq_of_beq hTurnB
    whiteKingExists := hWkEx
    blackKingUnique := hBkUniq
    whiteNotInCheck := hWNotChk
  }

def boardOfArray (arr : Array Cell) : Square → Cell :=
  fun sq => arr.getD sq.val .empty

theorem boardOfArray_ofFn (b : Square → Cell) :
    boardOfArray (Array.ofFn b) = b := by
  funext sq
  simp [boardOfArray, Array.getD, sq.isLt]

def reifyPos (p : FutsuuPos) : FutsuuPos :=
  let arr : Array Cell := Array.ofFn p.board
  { p with board := boardOfArray arr }

@[simp] theorem reifyPos_eq (p : FutsuuPos) : reifyPos p = p := by
  cases p
  simp [reifyPos, boardOfArray_ofFn]

/-- Fast `O(1)` bitboard-backed `打ち歩詰め` test avoiding `Spec.allCandidateMovements` (13,689-move scan). -/
def fastIsUchifuzumeB (p : FutsuuPos) (m : Movement) : Bool :=
  match m with
  | .drop dst .pawn => Generated.is_pawn_drop_uchifuzume p.toPosAux dst
  | _ => false

def fastIsLegalFutsuuCheckB (p : FutsuuPos) (m : Movement) : Bool :=
  (p.turn == .black) && Spec.isLegalCheckB p.toSpecPos m && !fastIsUchifuzumeB p m

def fastApplyBlackCheck (p : FutsuuPos) (m : Movement) : Option FutsuuPos :=
  if fastIsLegalFutsuuCheckB p m then
    match Spec.applyBlackMove p.toSpecPos m with
    | none => none
    | some board' =>
        let (bh', wh') := updateHandsOnMove .black p.blackHand p.whiteHand p.board m
        some { board := board', blackHand := bh', whiteHand := wh', turn := .white }
  else none

theorem fastIsLegalFutsuuCheckB_eq {p : FutsuuPos} (hVP : ValidFutsuuBlackPos p) (m : Movement) :
    fastIsLegalFutsuuCheckB p m = isLegalFutsuuCheckB p m := by
  unfold fastIsLegalFutsuuCheckB isLegalFutsuuCheckB
  cases hT : (p.turn == .black) <;> simp
  cases hSpec : Spec.isLegalCheckB p.toSpecPos m <;> simp
  cases m with
  | move _ _ _ => rfl
  | drop dst dk =>
      cases dk with
      | pawn =>
          obtain ⟨hEmp, hWC, hBS⟩ := pawn_drop_legal_unpack hSpec
          obtain ⟨hEq, _⟩ := uchifuzume_kernel_eq_and_board_only hVP rfl hEmp hWC hBS
          simp [fastIsUchifuzumeB, hEq]
      | _ => rfl

theorem fastApplyBlackCheck_eq {p : FutsuuPos} (hVP : ValidFutsuuBlackPos p) (m : Movement) :
    fastApplyBlackCheck p m = applyBlackFutsuuCheck p m := by
  unfold fastApplyBlackCheck applyBlackFutsuuCheck
  rw [fastIsLegalFutsuuCheckB_eq hVP m]
  cases isLegalFutsuuCheckB p m <;> simp
  cases Spec.applyBlackMove p.toSpecPos m <;> simp

-- ============================================================================
-- 4. `O(N log N)` Board-Key Tables for Non-Shadowing & `.mate1` Board Disjointness
-- ============================================================================

private def encodeCellCode (c : Cell) : Nat :=
  match c with
  | .empty => 0
  | .stone => 1
  | .piece .black k => 2 + k.toIdx
  | .piece .white k => 16 + k.toIdx

private def packChunk12 (b : Square → Cell) (base : Nat) : Nat :=
  (List.range 12).foldl (fun acc off =>
    let idx := base + off
    let code := if h : idx < 81 then encodeCellCode (b ⟨idx, h⟩) else 0
    acc * 32 + code) 0

/-- Pack an 81-square `board` into 7 unboxed `< 2^60` `Nat` words. -/
def boardExactKey (b : Square → Cell) : List Nat :=
  [ packChunk12 b 0
  , packChunk12 b 12
  , packChunk12 b 24
  , packChunk12 b 36
  , packChunk12 b 48
  , packChunk12 b 60
  , packChunk12 b 72
  ]

def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a == b then lexLt as bs else decide (a < b)

def lexLe (xs ys : List Nat) : Bool :=
  (xs == ys) || lexLt xs ys

theorem lexLt_irrefl (xs : List Nat) : lexLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [lexLt, ih]

theorem lexLt_trans {xs ys zs : List Nat}
    (h1 : lexLt xs ys = true) (h2 : lexLt ys zs = true) :
    lexLt xs zs = true := by
  induction xs generalizing ys zs with
  | nil =>
      cases ys with
      | nil => simp [lexLt] at h1
      | cons _ _ =>
          cases zs with
          | nil => simp [lexLt] at h2
          | cons _ _ => rfl
  | cons a as ih =>
      cases ys with
      | nil => simp [lexLt] at h1
      | cons b bs =>
          cases zs with
          | nil => simp [lexLt] at h2
          | cons c cs =>
              simp only [lexLt] at h1 h2 ⊢
              by_cases hab : a == b
              · simp only [hab, ↓reduceIte] at h1
                have habEq : a = b := eq_of_beq hab
                subst habEq
                by_cases hac : a == c
                · simp only [hac, ↓reduceIte] at h2 ⊢
                  exact ih h1 h2
                · simp only [hac, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                  exact h2
              · simp only [hab, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1
                by_cases hbc : b == c
                · have hbcEq : b = c := eq_of_beq hbc
                  subst hbcEq
                  simp [hab, h1]
                · simp only [hbc, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
                  have hacNe : (a == c) = false := beq_false_of_ne (by omega)
                  simp [hacNe, show a < c by omega]

theorem ne_of_lexLt {xs ys : List Nat} (h : lexLt xs ys = true) : xs ≠ ys := by
  intro hEq; subst hEq; rw [lexLt_irrefl] at h; contradiction

theorem lexLe_trans {xs ys zs : List Nat}
    (h1 : lexLe xs ys = true) (h2 : lexLe ys zs = true) :
    lexLe xs zs = true := by
  unfold lexLe at h1 h2 ⊢
  simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2 ⊢
  rcases h1 with rfl | hLt1
  · exact h2
  · rcases h2 with rfl | hLt2
    · exact Or.inr hLt1
    · exact Or.inr (lexLt_trans hLt1 hLt2)

theorem lexLe_antisymm {xs ys : List Nat}
    (h1 : lexLe xs ys = true) (h2 : lexLe ys xs = true) :
    xs = ys := by
  unfold lexLe at h1 h2
  simp only [Bool.or_eq_true, beq_iff_eq] at h1 h2
  rcases h1 with rfl | hLt1
  · rfl
  · rcases h2 with hEq | hLt2
    · exact hEq.symm
    · exact False.elim (ne_of_lexLt (lexLt_trans hLt1 hLt2) rfl)

def isChainLexLt : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => lexLt x y && isChainLexLt (y :: rest)

def isChainLexLe : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => lexLe x y && isChainLexLe (y :: rest)

theorem isChainLexLt_getElem {ks : List (List Nat)} (hChain : isChainLexLt ks = true) :
    ∀ {u v : Nat} (hu : u < ks.length) (hv : v < ks.length),
      u < v → lexLt (ks[u]'hu) (ks[v]'hv) = true := by
  induction ks with
  | nil => intro u v hu; simp at hu
  | cons x tl ih =>
      cases tl with
      | nil =>
          intro u v hu hv huv
          simp only [List.length_singleton] at hu hv; omega
      | cons y rest =>
          simp only [isChainLexLt, Bool.and_eq_true] at hChain
          rcases hChain with ⟨hxy, hRest⟩
          intro u v hu hv huv
          cases u with
          | zero =>
              cases v with
              | zero => omega
              | succ v' =>
                  cases v' with
                  | zero => exact hxy
                  | succ v'' =>
                      have hv' : v'' + 1 < (y :: rest).length := by
                        simp only [List.length_cons] at hv ⊢; omega
                      have h0 : 0 < (y :: rest).length := by simp
                      exact lexLt_trans hxy (ih hRest h0 hv' (by omega))
          | succ u' =>
              cases v with
              | zero => omega
              | succ v' =>
                  have hu' : u' < (y :: rest).length := by
                    simp only [List.length_cons] at hu ⊢; omega
                  have hv' : v' < (y :: rest).length := by
                    simp only [List.length_cons] at hv ⊢; omega
                  exact ih hRest hu' hv' (by omega)

theorem isChainLexLt_array_getElem {arr : Array (List Nat)}
    (hChain : isChainLexLt arr.toList = true)
    {u v : Nat} (hu : u < arr.size) (hv : v < arr.size) (huv : u < v) :
    lexLt (arr[u]'hu) (arr[v]'hv) = true :=
  isChainLexLt_getElem hChain (by simpa using hu) (by simpa using hv) huv

theorem isChainLexLe_getElem {ks : List (List Nat)} (hChain : isChainLexLe ks = true) :
    ∀ {u v : Nat} (hu : u < ks.length) (hv : v < ks.length),
      u ≤ v → lexLe (ks[u]'hu) (ks[v]'hv) = true := by
  induction ks with
  | nil => intro u v hu; simp at hu
  | cons x tl ih =>
      intro u v hu hv huv
      by_cases hEq : u = v
      · subst hEq; unfold lexLe; simp
      · cases tl with
        | nil => simp only [List.length_singleton] at hu hv; omega
        | cons y rest =>
            simp only [isChainLexLe, Bool.and_eq_true] at hChain
            rcases hChain with ⟨hxy, hRest⟩
            cases u with
            | zero =>
                cases v with
                | zero => omega
                | succ v' =>
                    have hv' : v' < (y :: rest).length := by
                      simp only [List.length_cons] at hv ⊢; omega
                    have h0 : 0 < (y :: rest).length := by simp
                    exact lexLe_trans hxy (ih hRest h0 hv' (by omega))
            | succ u' =>
                cases v with
                | zero => omega
                | succ v' =>
                    have hu' : u' < (y :: rest).length := by
                      simp only [List.length_cons] at hu ⊢; omega
                    have hv' : v' < (y :: rest).length := by
                      simp only [List.length_cons] at hv ⊢; omega
                    exact ih hRest hu' hv' (by omega)

theorem isChainLexLe_array_getElem {arr : Array (List Nat)}
    (hChain : isChainLexLe arr.toList = true)
    {u v : Nat} (hu : u < arr.size) (hv : v < arr.size) (huv : u ≤ v) :
    lexLe (arr[u]'hu) (arr[v]'hv) = true :=
  isChainLexLe_getElem hChain (by simpa using hu) (by simpa using hv) huv

private def findInsertIdxLoop (arr : Array (List Nat)) (key : List Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if lo >= hi then lo
      else
        let mid := lo + (hi - lo) / 2
        match arr[mid]? with
        | some mk =>
            if lexLt mk key then
              findInsertIdxLoop arr key fuel (mid + 1) hi
            else
              findInsertIdxLoop arr key fuel lo mid
        | none => lo

private def findInsertIdx (arr : Array (List Nat)) (key : List Nat) : Nat :=
  findInsertIdxLoop arr key (arr.size + 1) 0 arr.size

def notInSortedKeysB (sortedKeys : Array (List Nat)) (key : List Nat) : Bool :=
  let ins := findInsertIdx sortedKeys key
  decide (ins ≤ sortedKeys.size) &&
  (if h1 : 0 < ins ∧ ins - 1 < sortedKeys.size then
    lexLt (sortedKeys[ins - 1]'h1.2) key
   else true) &&
  (if h2 : ins < sortedKeys.size then
    lexLt key (sortedKeys[ins]'h2)
   else true)

theorem notInSortedKeysB_sound {sortedKeys : Array (List Nat)} {key : List Nat}
    (hChain : isChainLexLt sortedKeys.toList = true)
    (hNotIn : notInSortedKeysB sortedKeys key = true) :
    ∀ (u : Nat) (hu : u < sortedKeys.size), sortedKeys[u]'hu ≠ key := by
  unfold notInSortedKeysB at hNotIn
  dsimp only at hNotIn
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hNotIn
  rcases hNotIn with ⟨⟨hInsLe, hLeft⟩, hRight⟩
  let ins := findInsertIdx sortedKeys key
  change ins ≤ sortedKeys.size at hInsLe
  intro u hu
  by_cases hLt : u < ins
  · have hCond1 : 0 < ins ∧ ins - 1 < sortedKeys.size := ⟨by omega, by omega⟩
    split at hLeft
    · by_cases hEqPred : u = ins - 1
      · subst hEqPred
        exact ne_of_lexLt hLeft
      · next h1 =>
          have hSub := isChainLexLt_array_getElem hChain hu h1.2 (by omega)
          exact ne_of_lexLt (lexLt_trans hSub hLeft)
    · next h1 => exact False.elim (h1 hCond1)
  · have hCond2 : ins < sortedKeys.size := by omega
    split at hRight
    · by_cases hEqIns : u = ins
      · subst hEqIns
        exact (ne_of_lexLt hRight).symm
      · next h2 =>
          have hSub := isChainLexLt_array_getElem hChain h2 hu (by omega)
          exact (ne_of_lexLt (lexLt_trans hRight hSub)).symm
    · next h2 => exact False.elim (h2 hCond2)

/-- Verified `O(log N)` membership check in `sortedKeys`. -/
def inSortedKeysB (sortedKeys : Array (List Nat)) (key : List Nat) : Bool :=
  let ins := findInsertIdx sortedKeys key
  if h : ins < sortedKeys.size then
    sortedKeys[ins]'h == key
  else false

theorem inSortedKeysB_sound {sortedKeys : Array (List Nat)} {key : List Nat}
    (hIn : inSortedKeysB sortedKeys key = true) :
    ∃ (u : Nat) (hu : u < sortedKeys.size), sortedKeys[u]'hu = key := by
  unfold inSortedKeysB at hIn
  dsimp only at hIn
  split at hIn
  · next h => exact ⟨_, h, eq_of_beq hIn⟩
  · contradiction

-- ============================================================================
-- 5. Certificate Format, Dominance Non-Shadowing & Executable Verifier
-- ============================================================================

inductive CertEdgeTarget where
  | node (idx : Nat)
  | dom (idx : Nat)
  | mate1 (checkMv : Movement)
  deriving DecidableEq, Repr

structure CertOrSpec where
  parentIdx : Nat
  parentEv : Movement
  relaxHands : Option (MKey × MKey) := none
  checkMove : Movement
  orHeight : Nat
  edges : List (Movement × CertEdgeTarget)
  deriving Repr

abbrev SigmaLongestCert := List CertOrSpec

structure BuiltOrNode where
  pos : FutsuuPos
  checkMove : Movement
  orHeight : Nat
  edges : List (Movement × CertEdgeTarget)

def buildCertNodesLoop (acc : Array BuiltOrNode) : List CertOrSpec → Option (Array BuiltOrNode)
  | [] => some acc
  | spec :: rest =>
      if hPar : spec.parentIdx < acc.size then
        let par := acc[spec.parentIdx]'hPar
        match fastApplyBlackCheck par.pos par.checkMove with
        | none => none
        | some qPar =>
            match applyWhiteFutsuuEvasion qPar spec.parentEv with
            | none => none
            | some pChild =>
                match spec.relaxHands with
                | none =>
                    let nd : BuiltOrNode := {
                      pos := reifyPos pChild
                      checkMove := spec.checkMove
                      orHeight := spec.orHeight
                      edges := spec.edges
                    }
                    buildCertNodesLoop (acc.push nd) rest
                | some (bhBase, whBase) =>
                    if pChild.blackHand.geAll bhBase && whBase.geAll pChild.whiteHand then
                      let relaxedPos : FutsuuPos := {
                        board := pChild.board
                        blackHand := bhBase
                        whiteHand := whBase
                        turn := .black
                      }
                      let nd : BuiltOrNode := {
                        pos := reifyPos relaxedPos
                        checkMove := spec.checkMove
                        orHeight := spec.orHeight
                        edges := spec.edges
                      }
                      buildCertNodesLoop (acc.push nd) rest
                    else none
      else none

def buildCertNodes (root : FutsuuPos) : SigmaLongestCert → Option (Array BuiltOrNode)
  | [] => none
  | rootSpec :: rest =>
      if rootSpec.relaxHands.isNone then
        let nd0 : BuiltOrNode := {
          pos := reifyPos root
          checkMove := rootSpec.checkMove
          orHeight := rootSpec.orHeight
          edges := rootSpec.edges
        }
        buildCertNodesLoop #[nd0] rest
      else none

private theorem validFutsuuBlackPos_of_same_board_black {p : FutsuuPos}
    (hV : ValidFutsuuBlackPos p) (bh wh : MKey) :
    ValidFutsuuBlackPos { board := p.board, blackHand := bh, whiteHand := wh, turn := .black } := {
  turnIsBlack := rfl
  whiteKingExists := hV.whiteKingExists
  blackKingUnique := hV.blackKingUnique
  whiteNotInCheck := hV.whiteNotInCheck
}

private theorem buildCertNodesLoop_valid {root : FutsuuPos} {acc out : Array BuiltOrNode}
    {specs : List CertOrSpec}
    (hNonEmpty : 0 < acc.size)
    (hRoot0 : (acc[0]'hNonEmpty).pos = root)
    (hValidAcc : ∀ (i : Nat) (hi : i < acc.size), ValidFutsuuBlackPos (acc[i]'hi).pos)
    (hLoop : buildCertNodesLoop acc specs = some out) :
    ∃ (hOutNe : 0 < out.size),
      (out[0]'hOutNe).pos = root ∧
      ∀ (i : Nat) (hi : i < out.size), ValidFutsuuBlackPos (out[i]'hi).pos := by
  induction specs generalizing acc with
  | nil =>
      simp only [buildCertNodesLoop, Option.some.injEq] at hLoop
      subst hLoop
      exact ⟨hNonEmpty, hRoot0, hValidAcc⟩
  | cons spec rest ih =>
      simp only [buildCertNodesLoop] at hLoop
      by_cases hPar : spec.parentIdx < acc.size
      · simp only [hPar, ↓reduceDIte] at hLoop
        have hVPar := hValidAcc spec.parentIdx hPar
        rw [fastApplyBlackCheck_eq hVPar] at hLoop
        cases hChk : applyBlackFutsuuCheck (acc[spec.parentIdx]'hPar).pos
            (acc[spec.parentIdx]'hPar).checkMove with
        | none => rw [hChk] at hLoop; simp at hLoop
        | some qPar =>
            rw [hChk] at hLoop
            dsimp only at hLoop
            cases hEv : applyWhiteFutsuuEvasion qPar spec.parentEv with
            | none => rw [hEv] at hLoop; simp at hLoop
            | some pChild =>
                rw [hEv] at hLoop
                dsimp only at hLoop
                have hVQ := (applyBlackFutsuuCheck_preserve hVPar hChk).1
                have hVChild := (applyWhiteFutsuuEvasion_preserve hVQ hEv).1
                cases hRel : spec.relaxHands with
                | none =>
                    rw [hRel] at hLoop
                    dsimp only at hLoop
                    let nd : BuiltOrNode := {
                      pos := reifyPos pChild
                      checkMove := spec.checkMove
                      orHeight := spec.orHeight
                      edges := spec.edges
                    }
                    have hPushNe : 0 < (acc.push nd).size := by simp
                    have hPush0 : ((acc.push nd)[0]'hPushNe).pos = root := by
                      rw [Array.getElem_push_lt hNonEmpty]; exact hRoot0
                    have hPushValid : ∀ (i : Nat) (hi : i < (acc.push nd).size),
                        ValidFutsuuBlackPos ((acc.push nd)[i]'hi).pos := by
                      intro i hi
                      rw [Array.size_push] at hi
                      by_cases hiLt : i < acc.size
                      · rw [Array.getElem_push_lt hiLt]; exact hValidAcc i hiLt
                      · have hiEq : i = acc.size := by omega
                        subst hiEq; rw [Array.getElem_push_eq]; simpa [nd] using hVChild
                    exact ih hPushNe hPush0 hPushValid hLoop
                | some pair =>
                    rw [hRel] at hLoop
                    rcases pair with ⟨bhBase, whBase⟩
                    dsimp only at hLoop
                    cases hGeOk : (pChild.blackHand.geAll bhBase && whBase.geAll pChild.whiteHand) with
                    | false => rw [hGeOk] at hLoop; simp at hLoop
                    | true =>
                        rw [hGeOk] at hLoop
                        simp only [↓reduceIte] at hLoop
                        let relaxedPos : FutsuuPos := {
                          board := pChild.board
                          blackHand := bhBase
                          whiteHand := whBase
                          turn := .black
                        }
                        let nd : BuiltOrNode := {
                          pos := reifyPos relaxedPos
                          checkMove := spec.checkMove
                          orHeight := spec.orHeight
                          edges := spec.edges
                        }
                        have hVRel : ValidFutsuuBlackPos relaxedPos :=
                          validFutsuuBlackPos_of_same_board_black hVChild bhBase whBase
                        have hPushNe : 0 < (acc.push nd).size := by simp
                        have hPush0 : ((acc.push nd)[0]'hPushNe).pos = root := by
                          rw [Array.getElem_push_lt hNonEmpty]; exact hRoot0
                        have hPushValid : ∀ (i : Nat) (hi : i < (acc.push nd).size),
                            ValidFutsuuBlackPos ((acc.push nd)[i]'hi).pos := by
                          intro i hi
                          rw [Array.size_push] at hi
                          by_cases hiLt : i < acc.size
                          · rw [Array.getElem_push_lt hiLt]; exact hValidAcc i hiLt
                          · have hiEq : i = acc.size := by omega
                            subst hiEq; rw [Array.getElem_push_eq]; simpa [nd] using hVRel
                        exact ih hPushNe hPush0 hPushValid hLoop
      · simp [hPar] at hLoop

private theorem buildCertNodes_valid {root : FutsuuPos} {cert : SigmaLongestCert}
    {out : Array BuiltOrNode}
    (hValidRoot : ValidFutsuuBlackPos root)
    (hBuild : buildCertNodes root cert = some out) :
    ∃ (hOutNe : 0 < out.size),
      (out[0]'hOutNe).pos = root ∧
      ∀ (i : Nat) (hi : i < out.size), ValidFutsuuBlackPos (out[i]'hi).pos := by
  cases cert with
  | nil => simp [buildCertNodes] at hBuild
  | cons rootSpec rest =>
      simp only [buildCertNodes] at hBuild
      cases hNone : rootSpec.relaxHands.isNone with
      | false => rw [hNone] at hBuild; simp at hBuild
      | true =>
          rw [hNone] at hBuild
          simp only [↓reduceIte] at hBuild
          apply buildCertNodesLoop_valid (by simp) (by simp) _ hBuild
          intro i hi
          simp only [Array.size_singleton] at hi
          have hi0 : i = 0 := by omega
          subst hi0
          simpa using hValidRoot

/-- Check that `nd_i` is not shadowed by `nd_j`: if `dominatesPosB nd_i.pos nd_j.pos`,
    then `(nd_i.orHeight, i) ≤ (nd_j.orHeight, j)`. -/
def domOrderOkB (builtNodes : Array BuiltOrNode) (i j : Nat) : Bool :=
  if hi : i < builtNodes.size then
    if hj : j < builtNodes.size then
      let ni := builtNodes[i]'hi
      let nj := builtNodes[j]'hj
      if dominatesPosB ni.pos nj.pos then
        decide (ni.orHeight < nj.orHeight ∨ (ni.orHeight = nj.orHeight ∧ i ≤ j))
      else true
    else false
  else false

/-- Scan forward from `v` through all indices in `sortedBoardKeys` whose board key equals `baseKey`,
    verifying bidirectional `domOrderOkB` between `perm[u]` and `perm[v]`. -/
def checkSameBoardRunRight
    (builtNodes : Array BuiltOrNode)
    (sortedBoardKeys : Array (List Nat))
    (perm : Array Nat)
    (baseKey : List Nat)
    (i : Nat) (v : Nat) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => v >= sortedBoardKeys.size ||
      (match sortedBoardKeys[v]? with | some kv => kv != baseKey | none => true)
  | fuel' + 1 =>
      if hv : v < sortedBoardKeys.size then
        if (sortedBoardKeys[v]'hv) == baseKey then
          match perm[v]? with
          | some j =>
              domOrderOkB builtNodes i j &&
              domOrderOkB builtNodes j i &&
              checkSameBoardRunRight builtNodes sortedBoardKeys perm baseKey i (v + 1) fuel'
          | none => false
        else true
      else true

private theorem checkSameBoardRunRight_sound
    {builtNodes : Array BuiltOrNode}
    {sortedBoardKeys : Array (List Nat)}
    {perm : Array Nat}
    {baseKey : List Nat}
    {i start fuel : Nat}
    (hChain : isChainLexLe sortedBoardKeys.toList = true)
    (hStartGe : ∀ (hs : start < sortedBoardKeys.size), lexLe baseKey (sortedBoardKeys[start]'hs) = true)
    (hOk : checkSameBoardRunRight builtNodes sortedBoardKeys perm baseKey i start fuel = true) :
    ∀ (w : Nat) (hw : w < sortedBoardKeys.size),
      start ≤ w →
      sortedBoardKeys[w]'hw = baseKey →
      ∃ j, perm[w]? = some j ∧
        domOrderOkB builtNodes i j = true ∧
        domOrderOkB builtNodes j i = true := by
  induction fuel generalizing start with
  | zero =>
      unfold checkSameBoardRunRight at hOk
      intro w hw hSw hEqW
      have hStartLt : start < sortedBoardKeys.size := by omega
      have hStartLeW := isChainLexLe_array_getElem hChain hStartLt hw hSw
      rw [hEqW] at hStartLeW
      have hStartEq : sortedBoardKeys[start]'hStartLt = baseKey :=
        lexLe_antisymm hStartLeW (hStartGe hStartLt)
      have hNotGe : ¬(start ≥ sortedBoardKeys.size) := by omega
      have hGet : sortedBoardKeys[start]? = some baseKey := by
        rw [Array.getElem?_eq_getElem hStartLt, hStartEq]
      simp [hNotGe, hGet] at hOk
  | succ fuel' ih =>
      unfold checkSameBoardRunRight at hOk
      intro w hw hSw hEqW
      have hStartLt : start < sortedBoardKeys.size := by omega
      simp only [hStartLt, ↓reduceDIte] at hOk
      have hStartLeW := isChainLexLe_array_getElem hChain hStartLt hw hSw
      rw [hEqW] at hStartLeW
      have hStartEq : sortedBoardKeys[start]'hStartLt = baseKey :=
        lexLe_antisymm hStartLeW (hStartGe hStartLt)
      have hBeq : ((sortedBoardKeys[start]'hStartLt) == baseKey) = true := beq_iff_eq.mpr hStartEq
      simp only [hBeq, ↓reduceIte] at hOk
      cases hPs : perm[start]? with
      | none => rw [hPs] at hOk; simp at hOk
      | some j =>
          rw [hPs] at hOk
          simp only [Bool.and_eq_true] at hOk
          rcases hOk with ⟨⟨hIJ, hJI⟩, hRest⟩
          by_cases hEqStart : w = start
          · subst hEqStart
            exact ⟨j, hPs, hIJ, hJI⟩
          · apply ih _ hRest w hw (by omega) hEqW
            intro hs1
            have hStepLe := isChainLexLe_array_getElem hChain hStartLt hs1 (by omega)
            rw [hStartEq] at hStepLe
            exact hStepLe

/-- Build `(sortedBoardKeys, bPerm, bInvPerm, gt1SortedBoardKeys)` in `O(N log N)`. -/
def buildBoardTables (builtNodes : Array BuiltOrNode) (bKeys : Array (List Nat)) :
    Array (List Nat) × Array Nat × Array Nat × Array (List Nat) :=
  let n := builtNodes.size
  let bPerm := (Array.range n).qsort (fun i j => lexLt (bKeys.getD i []) (bKeys.getD j []))
  let sortedBoardKeys := bPerm.map (fun i => bKeys.getD i [])
  let bInvPerm := (List.range bPerm.size).foldl (fun acc u =>
    match bPerm[u]? with
    | some idx => acc.setIfInBounds idx u
    | none => acc) (Array.replicate n 0)
  -- Collect deduplicated strictly-sorted board keys among nodes with `orHeight > 1`
  let gt1SortedBoardKeys := (List.range bPerm.size).foldl (fun (acc : Array (List Nat)) u =>
    match bPerm[u]?, sortedBoardKeys[u]? with
    | some idx, some bk =>
        match builtNodes[idx]? with
        | some nd =>
            if nd.orHeight > 1 then
              match acc.back? with
              | some prev => if prev == bk then acc else acc.push bk
              | none => acc.push bk
            else acc
        | none => acc
    | _, _ => acc) #[]
  (sortedBoardKeys, bPerm, bInvPerm, gt1SortedBoardKeys)

/-- Verify `O(N)` non-shadowing across all same-board groups and `O(N log N)` `gt1SortedBoardKeys` coverage. -/
def verifyBoardTablesB
    (builtNodes : Array BuiltOrNode)
    (bKeys sortedBoardKeys : Array (List Nat))
    (bPerm bInvPerm : Array Nat)
    (gt1SortedBoardKeys : Array (List Nat)) : Bool :=
  (bKeys.size == builtNodes.size) &&
  (sortedBoardKeys.size == bKeys.size) &&
  (bPerm.size == bKeys.size) &&
  (bInvPerm.size == bKeys.size) &&
  isChainLexLe sortedBoardKeys.toList &&
  isChainLexLt gt1SortedBoardKeys.toList &&
  (List.range bKeys.size).all (fun i =>
    match bInvPerm[i]? with
    | some u =>
        if hu : u < sortedBoardKeys.size then
          match bPerm[u]?, bKeys[i]? with
          | some p_u, some k_i =>
              (p_u == i) &&
              (sortedBoardKeys[u]'hu == k_i) &&
              (if hi : i < builtNodes.size then
                ((builtNodes[i]'hi).orHeight ≤ 1) || inSortedKeysB gt1SortedBoardKeys k_i
               else false)
          | _, _ => false
        else false
    | none => false) &&
  (List.range sortedBoardKeys.size).all (fun u =>
    if hu : u < sortedBoardKeys.size then
      match bPerm[u]? with
      | some i =>
          checkSameBoardRunRight builtNodes sortedBoardKeys bPerm
            (sortedBoardKeys[u]'hu) i u (sortedBoardKeys.size - u)
      | none => false
    else false)

private theorem verifyBoardTablesB_sound
    {builtNodes : Array BuiltOrNode}
    {bKeys sortedBoardKeys : Array (List Nat)}
    {bPerm bInvPerm : Array Nat}
    {gt1SortedBoardKeys : Array (List Nat)}
    (hBKeysDef : bKeys = builtNodes.map (fun nd => boardExactKey nd.pos.board))
    (hOk : verifyBoardTablesB builtNodes bKeys sortedBoardKeys bPerm bInvPerm gt1SortedBoardKeys = true) :
    isChainLexLt gt1SortedBoardKeys.toList = true ∧
    (∀ (i : Nat) (hi : i < builtNodes.size),
      1 < (builtNodes[i]'hi).orHeight →
      ∃ (u : Nat) (hu : u < gt1SortedBoardKeys.size),
        gt1SortedBoardKeys[u]'hu = boardExactKey (builtNodes[i]'hi).pos.board) ∧
    (∀ (i j : Nat) (hi : i < builtNodes.size) (hj : j < builtNodes.size),
      dominatesPosB (builtNodes[i]'hi).pos (builtNodes[j]'hj).pos = true →
      (builtNodes[i]'hi).orHeight < (builtNodes[j]'hj).orHeight ∨
      ((builtNodes[i]'hi).orHeight = (builtNodes[j]'hj).orHeight ∧ i ≤ j)) := by
  unfold verifyBoardTablesB at hOk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hChainLe⟩, hChainGt1⟩, hMapAll⟩, hRunsAll⟩
  have hMap : ∀ (i : Nat) (hi : i < builtNodes.size),
      ∃ (u : Nat) (hu : u < sortedBoardKeys.size),
        bPerm[u]? = some i ∧
        sortedBoardKeys[u]'hu = boardExactKey (builtNodes[i]'hi).pos.board ∧
        ((builtNodes[i]'hi).orHeight ≤ 1 ∨
          inSortedKeysB gt1SortedBoardKeys (boardExactKey (builtNodes[i]'hi).pos.board) = true) := by
    intro i hi
    have hiBK : i < bKeys.size := by rw [hBKeysDef, Array.size_map]; exact hi
    have hKiVal : bKeys[i]'hiBK = boardExactKey (builtNodes[i]'hi).pos.board := by
      subst hBKeysDef; simp [Array.getElem_map]
    have hRow := hMapAll i hiBK
    cases hInv : bInvPerm[i]? with
    | none => rw [hInv] at hRow; simp at hRow
    | some u =>
        rw [hInv] at hRow
        dsimp only at hRow
        by_cases hu : u < sortedBoardKeys.size
        · simp only [hu, ↓reduceDIte] at hRow
          cases hPu : bPerm[u]? with
          | none => rw [hPu] at hRow; simp at hRow
          | some p_u =>
              rw [hPu] at hRow
              have hKiOpt : bKeys[i]? = some (bKeys[i]'hiBK) := Array.getElem?_eq_getElem hiBK
              rw [hKiOpt] at hRow
              dsimp only at hRow
              simp only [hi, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hRow
              rcases hRow with ⟨⟨hPuEq, hSkEq⟩, hGt1Cov⟩
              rw [← hKiVal]
              exact ⟨u, hu, hPu.trans (congrArg some (eq_of_beq hPuEq)), eq_of_beq hSkEq, hGt1Cov⟩
        · simp [hu] at hRow
  refine ⟨hChainGt1, ?_, ?_⟩
  · intro i hi hGt1
    obtain ⟨_, _, _, _, hCov⟩ := hMap i hi
    rcases hCov with hLe1 | hInB
    · omega
    · exact inSortedKeysB_sound hInB
  · intro i j hi hj hDomIJ
    have hBoardEq : (builtNodes[i]'hi).pos.board = (builtNodes[j]'hj).pos.board :=
      (dominatesPosB_unpack hDomIJ).2.1
    obtain ⟨u, hu, hPu, hSu, _⟩ := hMap i hi
    obtain ⟨v, hv, hPv, hSv, _⟩ := hMap j hj
    have hSkEq : sortedBoardKeys[u]'hu = sortedBoardKeys[v]'hv := by
      rw [hSu, hSv, hBoardEq]
    have hDomPair : domOrderOkB builtNodes i j = true := by
      by_cases huv : u ≤ v
      · have hRunU := hRunsAll u hu
        simp only [hu, ↓reduceDIte, hPu] at hRunU
        obtain ⟨j', hPv', hIJ, _⟩ := checkSameBoardRunRight_sound hChainLe
          (fun _ => by unfold lexLe; simp) hRunU v hv huv hSkEq.symm
        rw [hPv] at hPv'
        injection hPv' with hjj
        subst hjj
        exact hIJ
      · have hvu : v ≤ u := by omega
        have hRunV := hRunsAll v hv
        simp only [hv, ↓reduceDIte, hPv] at hRunV
        obtain ⟨i', hPu', _, hIJ⟩ := checkSameBoardRunRight_sound hChainLe
          (fun _ => by unfold lexLe; simp) hRunV u hu hvu hSkEq
        rw [hPu] at hPu'
        injection hPu' with hii
        subst hii
        exact hIJ
    unfold domOrderOkB at hDomPair
    simp only [hi, hj, ↓reduceDIte, hDomIJ, ↓reduceIte, decide_eq_true_eq] at hDomPair
    exact hDomPair

/-- Check a single evasion edge, returning `some (childOrHeight, isExact)` iff valid. -/
def checkSingleEvasionEdge
    (builtNodes : Array BuiltOrNode)
    (gt1SortedBoardKeys : Array (List Nat))
    (q : FutsuuPos)
    (edges : List (Movement × CertEdgeTarget))
    (hmax : Nat)
    (ev : Movement) : Option (Nat × Bool) :=
  match applyWhiteFutsuuEvasion q ev with
  | none => none
  | some rawP' =>
      let p' := reifyPos rawP'
      match edges.find? (fun e => e.1 == ev) with
      | none => none
      | some (_, .node idx) =>
          if hIdx : idx < builtNodes.size then
            let child := builtNodes[idx]'hIdx
            if Generated.same_full_position child.pos.toPosAux child.pos.blackHand child.pos.whiteHand
                 p'.toPosAux p'.blackHand p'.whiteHand &&
               decide (child.orHeight ≤ hmax) then
              some (child.orHeight, true)
            else none
          else none
      | some (_, .dom idx) =>
          if hIdx : idx < builtNodes.size then
            let child := builtNodes[idx]'hIdx
            if dominatesPosB p' child.pos && decide (child.orHeight ≤ hmax) then
              some (child.orHeight, false)
            else none
          else none
      | some (_, .mate1 m1) =>
          if notInSortedKeysB gt1SortedBoardKeys (boardExactKey p'.board) && decide (1 ≤ hmax) then
            match fastApplyBlackCheck p' m1 with
            | none => none
            | some rawQ1 =>
                let q1 := reifyPos rawQ1
                match Generated.find_attacker q1.toPosAux .white false with
                | none => none
                | some att1 =>
                    if Generated.is_checkmate_pos q1.toPosAux att1 then
                      some (1, true)
                    else none
          else none

/-- Require every legal evasion in `evs` to succeed with `ch ≤ hmax`.
    (Exactness of `root`'s height `pv.length` follows automatically from combining this upper bound
    `H_real ≤ pv.length` with `IsSigmaPlayout σ root pv` → `pv.length ≤ H_real`!) -/
def checkAllEvasionsList
    (builtNodes : Array BuiltOrNode)
    (gt1SortedBoardKeys : Array (List Nat))
    (q : FutsuuPos)
    (edges : List (Movement × CertEdgeTarget))
    (hmax : Nat) : List Movement → Bool
  | [] => true
  | ev :: rest =>
      match checkSingleEvasionEdge builtNodes gt1SortedBoardKeys q edges hmax ev with
      | none => false
      | some _ =>
          checkAllEvasionsList builtNodes gt1SortedBoardKeys q edges hmax rest

def checkOrNodeB
    (builtNodes : Array BuiltOrNode)
    (gt1SortedBoardKeys : Array (List Nat))
    (nd : BuiltOrNode) : Bool :=
  match fastApplyBlackCheck nd.pos nd.checkMove with
  | none => false
  | some rawQ =>
      let q := reifyPos rawQ
      match Generated.find_attacker q.toPosAux .white false with
      | none => false
      | some att =>
          let evs := (Generated.gen_evasions q.toPosAux att false).map HintedMovement.core
          match evs with
          | [] => decide (1 ≤ nd.orHeight)
          | _ :: _ =>
              decide (2 ≤ nd.orHeight) &&
              checkAllEvasionsList builtNodes gt1SortedBoardKeys q nd.edges (nd.orHeight - 2) evs

def verifyPvOnCertB (builtNodes : Array BuiltOrNode) (curIdx : Nat) : List Movement → Bool
  | [] => false
  | [m] =>
      if hIdx : curIdx < builtNodes.size then
        let nd := builtNodes[curIdx]'hIdx
        (m == nd.checkMove) &&
        match fastApplyBlackCheck nd.pos m with
        | none => false
        | some rawQ =>
            let q := reifyPos rawQ
            match Generated.find_attacker q.toPosAux .white false with
            | none => false
            | some att => Generated.is_checkmate_pos q.toPosAux att
      else false
  | mChk :: mEv :: rest =>
      if hIdx : curIdx < builtNodes.size then
        let nd := builtNodes[curIdx]'hIdx
        (mChk == nd.checkMove) &&
        match nd.edges.find? (fun e => e.1 == mEv) with
        | some (_, .node nextIdx) =>
            if hNext : nextIdx < builtNodes.size then
              match fastApplyBlackCheck nd.pos mChk with
              | none => false
              | some rawQ =>
                  let q := reifyPos rawQ
                  match applyWhiteFutsuuEvasion q mEv with
                  | none => false
                  | some pNext =>
                      let child := builtNodes[nextIdx]'hNext
                      Generated.same_full_position child.pos.toPosAux child.pos.blackHand child.pos.whiteHand
                        pNext.toPosAux pNext.blackHand pNext.whiteHand &&
                      verifyPvOnCertB builtNodes nextIdx rest
            else false
        | _ => false
      else false

def verifySigmaLongestCertB
    (root : FutsuuPos) (cert : SigmaLongestCert) (pv : List Movement) : Bool :=
  isValidFutsuuBlackPosB root &&
  match buildCertNodes root cert with
  | none => false
  | some builtNodes =>
      if hNe : 0 < builtNodes.size then
        let bKeys := builtNodes.map (fun nd => boardExactKey nd.pos.board)
        let (sortedBoardKeys, bPerm, bInvPerm, gt1SortedBoardKeys) := buildBoardTables builtNodes bKeys
        verifyBoardTablesB builtNodes bKeys sortedBoardKeys bPerm bInvPerm gt1SortedBoardKeys &&
        ((builtNodes[0]'hNe).orHeight == pv.length) &&
        (List.range builtNodes.size).all (fun i =>
          if hi : i < builtNodes.size then
            checkOrNodeB builtNodes gt1SortedBoardKeys (builtNodes[i]'hi)
          else false) &&
        verifyPvOnCertB builtNodes 0 pv
      else false

-- ============================================================================
-- 6. Dominance-Minimizing Induced Strategy `σ` & Complete Soundness Proof
-- ============================================================================

/-- Among all `j < n` (`j < builtNodes.size`) with `dominatesPosB p (builtNodes[j]).pos = true`,
    find the index `j` minimizing `(builtNodes[j].orHeight, j)` lexicographically. -/
def findBestDomUpTo (builtNodes : Array BuiltOrNode) (p : FutsuuPos) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
      let prev := findBestDomUpTo builtNodes p n
      if hn : n < builtNodes.size then
        let nd := builtNodes[n]'hn
        if dominatesPosB p nd.pos then
          match prev with
          | none => some n
          | some b =>
              if hb : b < builtNodes.size then
                if nd.orHeight < (builtNodes[b]'hb).orHeight then some n else some b
              else some n
        else prev
      else prev

def findBestDomNodeIdx (builtNodes : Array BuiltOrNode) (p : FutsuuPos) : Option Nat :=
  findBestDomUpTo builtNodes p builtNodes.size

def inducedStrategy (builtNodes : Array BuiltOrNode) : AttackerStrategy :=
  fun p =>
    match findBestDomNodeIdx builtNodes p with
    | some idx =>
        if hIdx : idx < builtNodes.size then
          some (builtNodes[idx]'hIdx).checkMove
        else none
    | none =>
        Spec.allCandidateMovements.find? (fun m1 =>
          match applyBlackFutsuuCheck p m1 with
          | some q1 => isCheckmateWhitePosB q1
          | none => false)

private theorem findBestDomUpTo_spec
    (builtNodes : Array BuiltOrNode) (p : FutsuuPos) (n : Nat) :
    match findBestDomUpTo builtNodes p n with
    | none =>
        ∀ (j : Nat), j < n → ∀ (hj : j < builtNodes.size),
          dominatesPosB p (builtNodes[j]'hj).pos = false
    | some r =>
        r < n ∧
        ∃ (hr : r < builtNodes.size),
          dominatesPosB p (builtNodes[r]'hr).pos = true ∧
          ∀ (j : Nat), j < n → ∀ (hj : j < builtNodes.size),
            dominatesPosB p (builtNodes[j]'hj).pos = true →
            (builtNodes[r]'hr).orHeight < (builtNodes[j]'hj).orHeight ∨
            ((builtNodes[r]'hr).orHeight = (builtNodes[j]'hj).orHeight ∧ r ≤ j) := by
  induction n with
  | zero =>
      simp only [findBestDomUpTo]
      intro j hjLt; omega
  | succ n ih =>
      simp only [findBestDomUpTo]
      by_cases hn : n < builtNodes.size
      · simp only [hn, ↓reduceDIte]
        cases hDomN : dominatesPosB p (builtNodes[n]'hn).pos with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hPrev : findBestDomUpTo builtNodes p n with
            | none =>
                rw [hPrev] at ih
                intro j hjLt hj
                by_cases hjn : j = n
                · subst hjn; exact hDomN
                · exact ih j (by omega) hj
            | some r =>
                rw [hPrev] at ih
                obtain ⟨hrLtN, hr, hDomR, hMinR⟩ := ih
                refine ⟨by omega, hr, hDomR, ?_⟩
                intro j hjLt hj hDomJ
                by_cases hjn : j = n
                · subst hjn; rw [hDomN] at hDomJ; contradiction
                · exact hMinR j (by omega) hj hDomJ
        | true =>
            simp only [↓reduceIte]
            cases hPrev : findBestDomUpTo builtNodes p n with
            | none =>
                rw [hPrev] at ih
                refine ⟨by omega, hn, hDomN, ?_⟩
                intro j hjLt hj hDomJ
                by_cases hjn : j = n
                · subst hjn; exact Or.inr ⟨rfl, Nat.le_refl j⟩
                · have hFalse := ih j (by omega) hj
                  rw [hFalse] at hDomJ; contradiction
            | some b =>
                rw [hPrev] at ih
                obtain ⟨hbLtN, hb, hDomB, hMinB⟩ := ih
                simp only [hb, ↓reduceDIte]
                by_cases hLt : (builtNodes[n]'hn).orHeight < (builtNodes[b]'hb).orHeight
                · simp only [hLt, ↓reduceIte]
                  refine ⟨by omega, hn, hDomN, ?_⟩
                  intro j hjLt hj hDomJ
                  by_cases hjn : j = n
                  · subst hjn; exact Or.inr ⟨rfl, Nat.le_refl j⟩
                  · have hBLeJ := hMinB j (by omega) hj hDomJ
                    rcases hBLeJ with hBLtJ | ⟨hBEqJ, _⟩
                    · exact Or.inl (by omega)
                    · exact Or.inl (by omega)
                · simp only [hLt, ↓reduceIte]
                  refine ⟨by omega, hb, hDomB, ?_⟩
                  intro j hjLt hj hDomJ
                  by_cases hjn : j = n
                  · subst hjn
                    by_cases hEqH : (builtNodes[b]'hb).orHeight = (builtNodes[j]'hj).orHeight
                    · exact Or.inr ⟨hEqH, by omega⟩
                    · exact Or.inl (by omega)
                  · exact hMinB j (by omega) hj hDomJ
      · simp only [hn, ↓reduceDIte]
        cases hPrev : findBestDomUpTo builtNodes p n with
        | none =>
            rw [hPrev] at ih
            intro j hjLt hj
            by_cases hjn : j = n
            · subst hjn; exact False.elim (hn hj)
            · exact ih j (by omega) hj
        | some r =>
            rw [hPrev] at ih
            obtain ⟨hrLtN, hr, hDomR, hMinR⟩ := ih
            refine ⟨by omega, hr, hDomR, ?_⟩
            intro j hjLt hj hDomJ
            by_cases hjn : j = n
            · subst hjn; exact False.elim (hn hj)
            · exact hMinR j (by omega) hj hDomJ

private theorem inducedStrategy_at_node
    {builtNodes : Array BuiltOrNode}
    (hNonShadow : ∀ (i j : Nat) (hi : i < builtNodes.size) (hj : j < builtNodes.size),
      dominatesPosB (builtNodes[i]'hi).pos (builtNodes[j]'hj).pos = true →
      (builtNodes[i]'hi).orHeight < (builtNodes[j]'hj).orHeight ∨
      ((builtNodes[i]'hi).orHeight = (builtNodes[j]'hj).orHeight ∧ i ≤ j))
    (i : Nat) (hi : i < builtNodes.size) :
    inducedStrategy builtNodes (builtNodes[i]'hi).pos = some (builtNodes[i]'hi).checkMove := by
  unfold inducedStrategy findBestDomNodeIdx
  have hSpec := findBestDomUpTo_spec builtNodes (builtNodes[i]'hi).pos builtNodes.size
  have hSelfDom : dominatesPosB (builtNodes[i]'hi).pos (builtNodes[i]'hi).pos = true :=
    dominatesPosB_refl _
  cases hBest : findBestDomUpTo builtNodes (builtNodes[i]'hi).pos builtNodes.size with
  | none =>
      rw [hBest] at hSpec
      have hFalse := hSpec i hi hi
      rw [hSelfDom] at hFalse; contradiction
  | some r =>
      rw [hBest] at hSpec
      obtain ⟨_, hr, hDomIR, hMinR⟩ := hSpec
      have h1 := hMinR i hi hi hSelfDom
      have h2 := hNonShadow i r hi hr hDomIR
      have hriEq : r = i := by
        rcases h1 with hLt1 | ⟨hEq1, hLe1⟩ <;> rcases h2 with hLt2 | ⟨hEq2, hLe2⟩ <;> omega
      subst hriEq
      simp [hi]

private theorem isCheckmateWhitePosB_iff_no_evasion (q : FutsuuPos) :
    isCheckmateWhitePosB q = true ↔
      (q.turn = .white ∧ ∀ m p', applyWhiteFutsuuEvasion q m ≠ some p') := by
  unfold isCheckmateWhitePosB Spec.allLegalEvasions
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, List.filter_eq_nil_iff, Bool.not_eq_true]
  constructor
  · rintro ⟨hTurnW, hNoCand⟩
    refine ⟨hTurnW, fun m p' hEv => ?_⟩
    have hIsSome : (applyWhiteFutsuuEvasion q m).isSome = true := by simp [hEv]
    have hLegF := (applyWhiteFutsuuEvasion_isSome_iff q m).mp hIsSome
    unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB at hLegF
    rw [Bool.and_eq_true] at hLegF
    have hSpecLeg : Spec.isLegalEvasionB q.toSpecPos false m = true := hLegF.2
    have hInCand : m ∈ Spec.allCandidateMovements := by
      unfold Spec.allCandidateMovements
      rw [List.mem_append]
      cases m with
      | move s d pr =>
          right
          rw [List.mem_flatMap]
          refine ⟨s, Square.mem_allSquares s, ?_⟩
          rw [List.mem_flatMap]
          refine ⟨d, Square.mem_allSquares d, ?_⟩
          cases pr <;> simp
      | drop d dk =>
          left
          unfold Spec.isLegalEvasionB Spec.applyTurnMove at hSpecLeg
          cases hk : dk.isHandKind with
          | false => simp [hk] at hSpecLeg
          | true =>
              rw [List.mem_flatMap]
              refine ⟨dk, (Kind.mem_handKinds_iff dk).mpr hk, ?_⟩
              rw [List.mem_map]
              exact ⟨d, Square.mem_allSquares d, rfl⟩
    have hFalse := hNoCand m hInCand
    rw [hSpecLeg] at hFalse
    contradiction
  · rintro ⟨hTurnW, hNoEv⟩
    refine ⟨hTurnW, fun m _ => ?_⟩
    cases hLeg : Spec.isLegalEvasionB q.toSpecPos false m with
    | false => rfl
    | true =>
        exfalso
        have hLegF : IsLegalFutsuuEvasion q m := by
          unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB
          simp [hTurnW, hLeg]
        have hIsSome := (applyWhiteFutsuuEvasion_isSome_iff q m).mpr hLegF
        cases hApp : applyWhiteFutsuuEvasion q m with
        | none => rw [hApp] at hIsSome; contradiction
        | some p' => exact hNoEv m p' hApp

private theorem inducedStrategy_mate1_fallback {builtNodes : Array BuiltOrNode}
    {pReal q1 : FutsuuPos} {m1 : Movement}
    (hVPReal : ValidFutsuuBlackPos pReal)
    (hNoDom : findBestDomNodeIdx builtNodes pReal = none)
    (hChk1 : applyBlackFutsuuCheck pReal m1 = some q1)
    (hNoEv1 : ∀ m p'', applyWhiteFutsuuEvasion q1 m ≠ some p'') :
    StrategyForcesOr (inducedStrategy builtNodes) pReal 1 := by
  have hVQ1 : ValidFutsuuWhitePos q1 := (applyBlackFutsuuCheck_preserve hVPReal hChk1).1
  have hCmB1 : isCheckmateWhitePosB q1 = true :=
    (isCheckmateWhitePosB_iff_no_evasion q1).mpr ⟨hVQ1.turnIsWhite, hNoEv1⟩
  have hLegF1 : IsLegalFutsuuCheck pReal m1 :=
    (applyBlackFutsuuCheck_isSome_iff pReal m1).mp (by simp [hChk1])
  have hSpecChk1 : Spec.IsLegalCheck pReal.toSpecPos m1 := by
    unfold IsLegalFutsuuCheck isLegalFutsuuCheckB at hLegF1
    simp only [Bool.and_eq_true] at hLegF1
    exact hLegF1.1.2
  have hInCand : m1 ∈ Spec.allCandidateMovements :=
    Spec.mem_allCandidateMovements_of_isLegalCheck hSpecChk1
  let matePred : Movement → Bool := fun m =>
    match applyBlackFutsuuCheck pReal m with
    | some q => isCheckmateWhitePosB q
    | none => false
  have hMatePredM1 : matePred m1 = true := by dsimp only [matePred]; rw [hChk1]; exact hCmB1
  have hFindMateNe : Spec.allCandidateMovements.find? matePred ≠ none := by
    intro hNone
    have hFalse := (List.find?_eq_none.mp hNone) m1 hInCand
    rw [hMatePredM1] at hFalse; contradiction
  cases hFindMate : Spec.allCandidateMovements.find? matePred with
  | none => exact False.elim (hFindMateNe hFindMate)
  | some mStar =>
      have hSig : inducedStrategy builtNodes pReal = some mStar := by
        unfold inducedStrategy
        rw [hNoDom]
        exact hFindMate
      have hPredStar : matePred mStar = true := List.find?_some hFindMate
      dsimp only [matePred] at hPredStar
      cases hChkStar : applyBlackFutsuuCheck pReal mStar with
      | none => rw [hChkStar] at hPredStar; contradiction
      | some qStar =>
          rw [hChkStar] at hPredStar
          obtain ⟨hQStarW, hQStarNoEv⟩ := (isCheckmateWhitePosB_iff_no_evasion qStar).mp hPredStar
          exact StrategyForcesOr.step hVPReal.turnIsBlack hSig hChkStar
            (StrategyForcesAnd.checkmate hQStarW hQStarNoEv)

private theorem checkAllEvasionsList_sound
    {builtNodes : Array BuiltOrNode}
    {gt1SortedBoardKeys : Array (List Nat)}
    {q : FutsuuPos}
    {edges : List (Movement × CertEdgeTarget)}
    {hmax : Nat}
    {evs : List Movement}
    (hOk : checkAllEvasionsList builtNodes gt1SortedBoardKeys q edges hmax evs = true) :
    ∀ ev ∈ evs, ∃ ch isEx,
      checkSingleEvasionEdge builtNodes gt1SortedBoardKeys q edges hmax ev = some (ch, isEx) := by
  induction evs with
  | nil =>
      exact fun _ h => False.elim (List.not_mem_nil h)
  | cons ev rest ih =>
      simp only [checkAllEvasionsList] at hOk
      cases hEdge : checkSingleEvasionEdge builtNodes gt1SortedBoardKeys q edges hmax ev with
      | none => rw [hEdge] at hOk; contradiction
      | some pair =>
          rw [hEdge] at hOk
          rcases pair with ⟨ch, isEx⟩
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hInRest
          · exact ⟨ch, isEx, hEdge⟩
          · exact ih hOk m hInRest

/-- Given a non-empty list of evasions `evs` where every `ev ∈ evs` transitions to some `(p', h')`
    with `h' ≤ ub` and `StrategyForcesOr σ p' h'`, extract the evasion attaining the maximum height
    `hMax ≤ ub` across `evs`. -/
private theorem exists_max_evasion_height
    {σ : AttackerStrategy} {q : FutsuuPos} {ub : Nat} :
    ∀ {evs : List Movement},
      evs ≠ [] →
      (∀ ev ∈ evs, ∃ p' h',
        applyWhiteFutsuuEvasion q ev = some p' ∧ h' ≤ ub ∧ StrategyForcesOr σ p' h') →
      ∃ evMax ∈ evs, ∃ pMax hMax,
        applyWhiteFutsuuEvasion q evMax = some pMax ∧
        hMax ≤ ub ∧
        StrategyForcesOr σ pMax hMax ∧
        (∀ ev ∈ evs, ∀ p', applyWhiteFutsuuEvasion q ev = some p' → StrategyForcesOrLe σ p' hMax)
  | [], hNe, _ => False.elim (hNe rfl)
  | [ev0], _, hAll => by
      obtain ⟨p0, h0, hEv0, hLe0, hOr0⟩ := hAll ev0 List.mem_cons_self
      refine ⟨ev0, List.mem_cons_self, p0, h0, hEv0, hLe0, hOr0, ?_⟩
      intro ev hMem p' hEv
      simp only [List.mem_singleton] at hMem
      subst hMem
      rw [hEv0] at hEv
      injection hEv with hpEq
      subst hpEq
      exact StrategyForcesOrLe.mk (Nat.le_refl h0) hOr0
  | ev0 :: ev1 :: rest, _, hAll => by
      have hRestAll : ∀ ev ∈ ev1 :: rest, ∃ p' h',
          applyWhiteFutsuuEvasion q ev = some p' ∧ h' ≤ ub ∧ StrategyForcesOr σ p' h' :=
        fun ev hm => hAll ev (List.mem_cons_of_mem ev0 hm)
      obtain ⟨evR, hMemR, pR, hR, hEvR, hLeR, hOrR, hDomR⟩ :=
        exists_max_evasion_height (by simp) hRestAll
      obtain ⟨p0, h0, hEv0, hLe0, hOr0⟩ := hAll ev0 List.mem_cons_self
      by_cases hCmp : h0 ≤ hR
      · refine ⟨evR, List.mem_cons_of_mem ev0 hMemR, pR, hR, hEvR, hLeR, hOrR, ?_⟩
        intro ev hMem p' hEv
        rcases List.mem_cons.mp hMem with rfl | hInTl
        · rw [hEv0] at hEv; injection hEv with hpEq; subst hpEq
          exact StrategyForcesOrLe.mk hCmp hOr0
        · exact hDomR ev hInTl p' hEv
      · refine ⟨ev0, List.mem_cons_self, p0, h0, hEv0, hLe0, hOr0, ?_⟩
        intro ev hMem p' hEv
        rcases List.mem_cons.mp hMem with rfl | hInTl
        · rw [hEv0] at hEv; injection hEv with hpEq; subst hpEq
          exact StrategyForcesOrLe.mk (Nat.le_refl h0) hOr0
        · cases hDomR ev hInTl p' hEv with
          | @mk _ h' _ hLe' hOr' =>
              exact StrategyForcesOrLe.mk (by omega) hOr'

private theorem checkOrNodeB_height_pos
    {builtNodes : Array BuiltOrNode}
    {gt1SortedBoardKeys : Array (List Nat)}
    {nd : BuiltOrNode}
    (hOk : checkOrNodeB builtNodes gt1SortedBoardKeys nd = true) :
    1 ≤ nd.orHeight := by
  unfold checkOrNodeB at hOk
  cases hChk : fastApplyBlackCheck nd.pos nd.checkMove with
  | none => rw [hChk] at hOk; simp at hOk
  | some rawQ =>
      rw [hChk] at hOk; dsimp only at hOk
      cases hAtt : Generated.find_attacker (reifyPos rawQ).toPosAux .white false with
      | none => rw [hAtt] at hOk; simp at hOk
      | some att =>
          rw [hAtt] at hOk; dsimp only at hOk
          split at hOk
          · exact of_decide_eq_true hOk
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
            have := hOk.1; omega

/-- Helper unpacking a verified edge `(q, ev)` for any `pReal ⪰ pBase'`:
    yields `StrategyForcesOrLe σ pReal ch` with `ch ≤ hmax`. -/
private theorem edge_dom_sound
    {builtNodes : Array BuiltOrNode}
    {gt1SortedBoardKeys : Array (List Nat)}
    {q : FutsuuPos}
    {edges : List (Movement × CertEdgeTarget)}
    {hmax ch : Nat}
    {isExact : Bool}
    {ev : Movement}
    (hChainGt1 : isChainLexLt gt1SortedBoardKeys.toList = true)
    (hGt1Cov : ∀ (i : Nat) (hi : i < builtNodes.size),
      1 < (builtNodes[i]'hi).orHeight →
      ∃ (u : Nat) (hu : u < gt1SortedBoardKeys.size),
        gt1SortedBoardKeys[u]'hu = boardExactKey (builtNodes[i]'hi).pos.board)
    (hVQ : ValidFutsuuWhitePos q)
    (hDomIH : ∀ (idx : Nat) (hIdx : idx < builtNodes.size) (pReal : FutsuuPos),
      (builtNodes[idx]'hIdx).orHeight ≤ hmax →
      ValidFutsuuBlackPos pReal →
      dominatesPosB pReal (builtNodes[idx]'hIdx).pos = true →
      StrategyForcesOrLe (inducedStrategy builtNodes) pReal (builtNodes[idx]'hIdx).orHeight)
    (hEdge : checkSingleEvasionEdge builtNodes gt1SortedBoardKeys q edges hmax ev = some (ch, isExact)) :
    ∃ pBase',
      applyWhiteFutsuuEvasion q ev = some pBase' ∧
      ch ≤ hmax ∧
      (∀ (pReal : FutsuuPos), ValidFutsuuBlackPos pReal →
        dominatesPosB pReal pBase' = true →
        StrategyForcesOrLe (inducedStrategy builtNodes) pReal ch) := by
  unfold checkSingleEvasionEdge at hEdge
  cases hEv : applyWhiteFutsuuEvasion q ev with
  | none => rw [hEv] at hEdge; simp at hEdge
  | some rawP' =>
      rw [hEv] at hEdge
      dsimp only at hEdge
      simp only [reifyPos_eq] at hEdge
      have hVP' : ValidFutsuuBlackPos rawP' := (applyWhiteFutsuuEvasion_preserve hVQ hEv).1
      cases hFind : edges.find? (fun e => e.1 == ev) with
      | none => rw [hFind] at hEdge; simp at hEdge
      | some pair =>
          rw [hFind] at hEdge
          rcases pair with ⟨_, target⟩
          cases target with
          | node idx =>
              dsimp only at hEdge
              by_cases hIdx : idx < builtNodes.size
              · simp only [hIdx, ↓reduceDIte] at hEdge
                cases hCond :
                    (Generated.same_full_position (builtNodes[idx]'hIdx).pos.toPosAux
                      (builtNodes[idx]'hIdx).pos.blackHand (builtNodes[idx]'hIdx).pos.whiteHand
                      rawP'.toPosAux rawP'.blackHand rawP'.whiteHand &&
                     decide ((builtNodes[idx]'hIdx).orHeight ≤ hmax)) with
                | false => rw [hCond] at hEdge; simp at hEdge
                | true =>
                    rw [hCond] at hEdge
                    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEdge
                    rcases hEdge with ⟨hChEq, hExEq⟩
                    subst hChEq; subst hExEq
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                    have hPosEq : (builtNodes[idx]'hIdx).pos = rawP' :=
                      (same_full_position_iff_eq _ _).mp hCond.1
                    refine ⟨rawP', rfl, hCond.2, ?_⟩
                    intro pReal hVPReal hDomReal
                    rw [← hPosEq] at hDomReal
                    exact hDomIH idx hIdx pReal hCond.2 hVPReal hDomReal
              · simp [hIdx] at hEdge
          | dom idx =>
              dsimp only at hEdge
              by_cases hIdx : idx < builtNodes.size
              · simp only [hIdx, ↓reduceDIte] at hEdge
                cases hCond :
                    (dominatesPosB rawP' (builtNodes[idx]'hIdx).pos &&
                     decide ((builtNodes[idx]'hIdx).orHeight ≤ hmax)) with
                | false => rw [hCond] at hEdge; simp at hEdge
                | true =>
                    rw [hCond] at hEdge
                    simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEdge
                    rcases hEdge with ⟨hChEq, hExEq⟩
                    subst hChEq; subst hExEq
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                    refine ⟨rawP', rfl, hCond.2, ?_⟩
                    intro pReal hVPReal hDomReal
                    exact hDomIH idx hIdx pReal hCond.2 hVPReal (dominatesPosB_trans hDomReal hCond.1)
              · simp [hIdx] at hEdge
          | mate1 m1 =>
              dsimp only at hEdge
              cases hCond :
                  (notInSortedKeysB gt1SortedBoardKeys (boardExactKey rawP'.board) &&
                   decide (1 ≤ hmax)) with
              | false => rw [hCond] at hEdge; simp at hEdge
              | true =>
                  rw [hCond] at hEdge
                  simp only [↓reduceIte] at hEdge
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                  rw [fastApplyBlackCheck_eq hVP'] at hEdge
                  cases hChk1 : applyBlackFutsuuCheck rawP' m1 with
                  | none => rw [hChk1] at hEdge; simp at hEdge
                  | some q1 =>
                      rw [hChk1] at hEdge
                      dsimp only at hEdge
                      have hVQ1 : ValidFutsuuWhitePos q1 :=
                        (applyBlackFutsuuCheck_preserve hVP' hChk1).1
                      have hVE1 := validFutsuuWhitePos_toValidEvasionPos hVQ1
                      cases hAtt1 : Generated.find_attacker q1.toPosAux .white false with
                      | none => rw [hAtt1] at hEdge; simp at hEdge
                      | some att1 =>
                          rw [hAtt1] at hEdge
                          dsimp only at hEdge
                          cases hCm1 : Generated.is_checkmate_pos q1.toPosAux att1 with
                          | false => rw [hCm1] at hEdge; simp at hEdge
                          | true =>
                              rw [hCm1] at hEdge
                              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hEdge
                              rcases hEdge with ⟨hChEq, hExEq⟩
                              subst hChEq; subst hExEq
                              have ⟨_, _, hTkKp1⟩ := must_turn_king_pos_spec (pos := q1.toPosAux) hVE1
                              have hTurnAux1 : q1.toPosAux.turn = .white := by
                                dsimp [FutsuuPos.toPosAux, PositionAux.turn]; exact hVQ1.turnIsWhite
                              rw [hTurnAux1] at hTkKp1
                              have hValAtt1 := find_attacker_valid q1.toPosAux .white
                                q1.toPosAux.must_turn_king_pos att1 hTkKp1 hAtt1
                              have hNoEv1 := (is_checkmate_pos_iff q1 hVQ1 att1 hValAtt1).mp hCm1
                              have hNotInGt1 := notInSortedKeysB_sound hChainGt1 hCond.1
                              refine ⟨rawP', rfl, hCond.2, ?_⟩
                              intro pReal hVPReal hDomReal
                              have hBoardReal : pReal.board = rawP'.board :=
                                (dominatesPosB_unpack hDomReal).2.1
                              have hSpecFind := findBestDomUpTo_spec builtNodes pReal builtNodes.size
                              cases hBest : findBestDomNodeIdx builtNodes pReal with
                              | none =>
                                  obtain ⟨q1Real, hChk1Real, hDomQ1⟩ :=
                                    applyBlackFutsuuCheck_dom hVP' hDomReal hChk1
                                  have hNoEv1Real : ∀ m p'', applyWhiteFutsuuEvasion q1Real m ≠ some p'' := by
                                    intro m p'' hEvReal
                                    obtain ⟨pBase'', hEvBase, _⟩ :=
                                      applyWhiteFutsuuEvasion_dom hVQ1 hDomQ1 hEvReal
                                    exact hNoEv1 m pBase'' hEvBase
                                  exact StrategyForcesOrLe.mk (Nat.le_refl 1)
                                    (inducedStrategy_mate1_fallback hVPReal hBest hChk1Real hNoEv1Real)
                              | some r =>
                                  unfold findBestDomNodeIdx at hBest
                                  rw [hBest] at hSpecFind
                                  obtain ⟨_, hr, hDomR, _⟩ := hSpecFind
                                  have hBoardR : (builtNodes[r]'hr).pos.board = rawP'.board :=
                                    ((dominatesPosB_unpack hDomR).2.1).symm.trans hBoardReal
                                  have hrLe1 : (builtNodes[r]'hr).orHeight ≤ 1 := by
                                    by_cases hGt1 : 1 < (builtNodes[r]'hr).orHeight
                                    · obtain ⟨u, hu, hEqKey⟩ := hGt1Cov r hr hGt1
                                      rw [hBoardR] at hEqKey
                                      exact False.elim (hNotInGt1 u hu hEqKey)
                                    · omega
                                  have hOrLe1 := hDomIH r hr pReal (by omega) hVPReal hDomR
                                  cases hOrLe1 with
                                  | @mk _ h' _ hLeR hOr' =>
                                      exact StrategyForcesOrLe.mk (by omega) hOr'

/-- Unified Master Upper-Bound Theorem by Strong Induction on `H : Nat`:
    For every certified node `nd_i` and every `pReal ⪰ nd_i.pos`,
    `StrategyForcesOrLe σ pReal nd_i.orHeight` holds! -/
private theorem all_nodes_strategyForcesOrLe
    {builtNodes : Array BuiltOrNode}
    {gt1SortedBoardKeys : Array (List Nat)}
    (hChainGt1 : isChainLexLt gt1SortedBoardKeys.toList = true)
    (hGt1Cov : ∀ (i : Nat) (hi : i < builtNodes.size),
      1 < (builtNodes[i]'hi).orHeight →
      ∃ (u : Nat) (hu : u < gt1SortedBoardKeys.size),
        gt1SortedBoardKeys[u]'hu = boardExactKey (builtNodes[i]'hi).pos.board)
    (_hNonShadow : ∀ (i j : Nat) (hi : i < builtNodes.size) (hj : j < builtNodes.size),
      dominatesPosB (builtNodes[i]'hi).pos (builtNodes[j]'hj).pos = true →
      (builtNodes[i]'hi).orHeight < (builtNodes[j]'hj).orHeight ∨
      ((builtNodes[i]'hi).orHeight = (builtNodes[j]'hj).orHeight ∧ i ≤ j))
    (hValidNodes : ∀ (i : Nat) (hi : i < builtNodes.size),
      ValidFutsuuBlackPos (builtNodes[i]'hi).pos)
    (hCheckAll : ∀ (i : Nat) (hi : i < builtNodes.size),
      checkOrNodeB builtNodes gt1SortedBoardKeys (builtNodes[i]'hi) = true) :
    ∀ (i : Nat) (hi : i < builtNodes.size) (pReal : FutsuuPos),
      ValidFutsuuBlackPos pReal →
      dominatesPosB pReal (builtNodes[i]'hi).pos = true →
      StrategyForcesOrLe (inducedStrategy builtNodes) pReal (builtNodes[i]'hi).orHeight := by
  let σ := inducedStrategy builtNodes
  have byHeight : ∀ (h : Nat) (i : Nat) (hi : i < builtNodes.size) (pReal : FutsuuPos),
      (builtNodes[i]'hi).orHeight = h →
      ValidFutsuuBlackPos pReal →
      dominatesPosB pReal (builtNodes[i]'hi).pos = true →
      StrategyForcesOrLe σ pReal h := by
    intro h
    induction h using Nat.strongRecOn with
    | ind h ih =>
        intro i hi pReal hEqH hVPReal hDomI
        have hSpecFind := findBestDomUpTo_spec builtNodes pReal builtNodes.size
        cases hBest : findBestDomNodeIdx builtNodes pReal with
        | none =>
            unfold findBestDomNodeIdx at hBest
            rw [hBest] at hSpecFind
            have hFalse := hSpecFind i hi hi
            rw [hDomI] at hFalse; contradiction
        | some r =>
            have hSigReal : σ pReal = some (builtNodes[r]'(by
                unfold findBestDomNodeIdx at hBest
                rw [hBest] at hSpecFind
                exact hSpecFind.2.1)).checkMove := by
              dsimp only [σ]; unfold inducedStrategy
              rw [hBest]
              unfold findBestDomNodeIdx at hBest
              rw [hBest] at hSpecFind
              simp [hSpecFind.2.1]
            unfold findBestDomNodeIdx at hBest
            rw [hBest] at hSpecFind
            obtain ⟨_, hr, hDomR, hMinR⟩ := hSpecFind
            let ndR := builtNodes[r]'hr
            have hRLtEqI := hMinR i hi hi hDomI
            have hRHeightLeH : ndR.orHeight ≤ h := by
              dsimp only [ndR]
              rcases hRLtEqI with hLt | ⟨hEq, _⟩ <;> omega
            have hRPos : 1 ≤ ndR.orHeight := checkOrNodeB_height_pos (hCheckAll r hr)
            have hVPR : ValidFutsuuBlackPos ndR.pos := hValidNodes r hr
            have hNodeROk : checkOrNodeB builtNodes gt1SortedBoardKeys ndR = true := hCheckAll r hr
            unfold checkOrNodeB at hNodeROk
            rw [fastApplyBlackCheck_eq hVPR] at hNodeROk
            cases hChkR : applyBlackFutsuuCheck ndR.pos ndR.checkMove with
            | none => rw [hChkR] at hNodeROk; simp at hNodeROk
            | some qR =>
                rw [hChkR] at hNodeROk
                dsimp only at hNodeROk
                simp only [reifyPos_eq] at hNodeROk
                have hVQR : ValidFutsuuWhitePos qR := (applyBlackFutsuuCheck_preserve hVPR hChkR).1
                have hVER := validFutsuuWhitePos_toValidEvasionPos hVQR
                obtain ⟨qReal, hChkReal, hDomQ⟩ := applyBlackFutsuuCheck_dom hVPR hDomR hChkR
                have hVQReal : ValidFutsuuWhitePos qReal :=
                  (applyBlackFutsuuCheck_preserve hVPReal hChkReal).1
                have hVEReal := validFutsuuWhitePos_toValidEvasionPos hVQReal
                obtain ⟨attReal, _, hValAttReal⟩ :=
                  find_attacker_exists_of_validEvasionPos (pos := qReal.toPosAux) hVEReal
                let evsReal := (Generated.gen_evasions qReal.toPosAux attReal false).map HintedMovement.core
                have hEvsRealComp : ∀ m p'', applyWhiteFutsuuEvasion qReal m = some p'' → m ∈ evsReal := by
                  intro m p'' hEv
                  have hIsSome : (applyWhiteFutsuuEvasion qReal m).isSome = true := by simp [hEv]
                  have hLegF := (applyWhiteFutsuuEvasion_isSome_iff qReal m).mp hIsSome
                  unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB at hLegF
                  rw [Bool.and_eq_true] at hLegF
                  exact gen_evasions_complete qReal.toPosAux hVEReal attReal hValAttReal false m hLegF.2
                have hEvsRealSound : ∀ m ∈ evsReal, ∃ p'', applyWhiteFutsuuEvasion qReal m = some p'' := by
                  intro m hm
                  rw [List.mem_map] at hm
                  rcases hm with ⟨hmHint, hmIn, rfl⟩
                  have hSpecLegB : Spec.isLegalEvasionB qReal.toSpecPos false hmHint.core = true :=
                    (gen_evasions_sound qReal.toPosAux hVEReal attReal hValAttReal false hmHint hmIn).2
                  have hLegF : IsLegalFutsuuEvasion qReal hmHint.core := by
                    unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB
                    simp [hVQReal.turnIsWhite, hSpecLegB]
                  have hIsSome := (applyWhiteFutsuuEvasion_isSome_iff qReal hmHint.core).mpr hLegF
                  cases hApp : applyWhiteFutsuuEvasion qReal hmHint.core with
                  | none => rw [hApp] at hIsSome; contradiction
                  | some p'' => exact ⟨p'', rfl⟩
                cases hEvsR_real : evsReal with
                | nil =>
                    have hNoEvReal : ∀ m p'', applyWhiteFutsuuEvasion qReal m ≠ some p'' := by
                      intro m p'' hEv
                      have hm := hEvsRealComp m p'' hEv
                      rw [hEvsR_real] at hm; cases hm
                    have hOr1 : StrategyForcesOr σ pReal 1 :=
                      StrategyForcesOr.step hVPReal.turnIsBlack hSigReal hChkReal
                        (StrategyForcesAnd.checkmate hVQReal.turnIsWhite hNoEvReal)
                    exact StrategyForcesOrLe.mk (by omega) hOr1
                | cons evR0 evRRest =>
                    obtain ⟨pReal0, hEvReal0⟩ := hEvsRealSound evR0 (by rw [hEvsR_real]; exact List.mem_cons_self)
                    obtain ⟨pBase0, hEvBase0, _⟩ := applyWhiteFutsuuEvasion_dom hVQR hDomQ hEvReal0
                    cases hAttR : Generated.find_attacker qR.toPosAux .white false with
                    | none => rw [hAttR] at hNodeROk; simp at hNodeROk
                    | some attR =>
                        rw [hAttR] at hNodeROk
                        dsimp only at hNodeROk
                        have ⟨_, _, hTkKpR⟩ := must_turn_king_pos_spec (pos := qR.toPosAux) hVER
                        have hTurnAuxR : qR.toPosAux.turn = .white := by
                          dsimp [FutsuuPos.toPosAux, PositionAux.turn]; exact hVQR.turnIsWhite
                        rw [hTurnAuxR] at hTkKpR
                        have hValAttR : ValidAttacker qR.toPosAux.spec.board qR.toPosAux.turn
                            qR.toPosAux.must_turn_king_pos attR := by
                          rw [hTurnAuxR]
                          exact find_attacker_valid qR.toPosAux .white qR.toPosAux.must_turn_king_pos attR hTkKpR hAttR
                        let evsBase := (Generated.gen_evasions qR.toPosAux attR false).map HintedMovement.core
                        change (match evsBase with
                          | [] => decide (1 ≤ ndR.orHeight)
                          | _ :: _ =>
                              decide (2 ≤ ndR.orHeight) &&
                              checkAllEvasionsList builtNodes gt1SortedBoardKeys qR ndR.edges (ndR.orHeight - 2) evsBase) = true
                          at hNodeROk
                        have hEvsBaseComp : ∀ m p'', applyWhiteFutsuuEvasion qR m = some p'' → m ∈ evsBase := by
                          intro m p'' hEv
                          have hIsSome : (applyWhiteFutsuuEvasion qR m).isSome = true := by simp [hEv]
                          have hLegF := (applyWhiteFutsuuEvasion_isSome_iff qR m).mp hIsSome
                          unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB at hLegF
                          rw [Bool.and_eq_true] at hLegF
                          exact gen_evasions_complete qR.toPosAux hVER attR hValAttR false m hLegF.2
                        cases hEvsB : evsBase with
                        | nil =>
                            have hMem0 := hEvsBaseComp evR0 pBase0 hEvBase0
                            rw [hEvsB] at hMem0; cases hMem0
                        | cons b0 bRest =>
                            rw [hEvsB] at hNodeROk
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hNodeROk
                            rcases hNodeROk with ⟨hRGe2, hAllROk⟩
                            let hmaxR := ndR.orHeight - 2
                            have hDomChildIH : ∀ (idx : Nat) (hIdx : idx < builtNodes.size) (pSub : FutsuuPos),
                                (builtNodes[idx]'hIdx).orHeight ≤ hmaxR →
                                ValidFutsuuBlackPos pSub →
                                dominatesPosB pSub (builtNodes[idx]'hIdx).pos = true →
                                StrategyForcesOrLe σ pSub (builtNodes[idx]'hIdx).orHeight := by
                              intro idx hIdx pSub hLeMax hVPSub hDomSub
                              exact ih (builtNodes[idx]'hIdx).orHeight (by dsimp [hmaxR] at hLeMax; omega)
                                idx hIdx pSub rfl hVPSub hDomSub
                            have hEachBase := checkAllEvasionsList_sound hAllROk
                            have hAllRealEvs : ∀ ev ∈ (evR0 :: evRRest),
                                ∃ p'' h'',
                                  applyWhiteFutsuuEvasion qReal ev = some p'' ∧
                                  h'' ≤ hmaxR ∧
                                  StrategyForcesOr σ p'' h'' := by
                              intro ev hMemReal
                              obtain ⟨pReal', hEvReal'⟩ := hEvsRealSound ev (by rwa [hEvsR_real])
                              have hVPReal' : ValidFutsuuBlackPos pReal' :=
                                (applyWhiteFutsuuEvasion_preserve hVQReal hEvReal').1
                              obtain ⟨pBase', hEvBase', hDomChild⟩ :=
                                applyWhiteFutsuuEvasion_dom hVQR hDomQ hEvReal'
                              have hMemBase : ev ∈ b0 :: bRest := by
                                rw [← hEvsB]; exact hEvsBaseComp ev pBase' hEvBase'
                              obtain ⟨ch, isEx, hEdgeB⟩ := hEachBase ev hMemBase
                              obtain ⟨pBase1, hEvBase1, hChLe, hDomFn⟩ :=
                                edge_dom_sound hChainGt1 hGt1Cov hVQR hDomChildIH hEdgeB
                              rw [hEvBase'] at hEvBase1
                              injection hEvBase1 with hpEq
                              subst hpEq
                              cases hDomFn pReal' hVPReal' hDomChild with
                              | @mk _ h'' _ hLeCh hOr'' =>
                                  exact ⟨pReal', h'', hEvReal', by omega, hOr''⟩
                            obtain ⟨evMax, _, pMax, hMax, hEvMax, hMaxLe, hOrMax, hAllLeMax⟩ :=
                              exists_max_evasion_height (by simp) hAllRealEvs
                            have hOrPReal : StrategyForcesOr σ pReal ((hMax + 1) + 1) :=
                              StrategyForcesOr.step hVPReal.turnIsBlack hSigReal hChkReal
                                (StrategyForcesAnd.evade evMax pMax hVQReal.turnIsWhite
                                  (fun m p'' hEvM =>
                                    hAllLeMax m (by rw [← hEvsR_real]; exact hEvsRealComp m p'' hEvM) p'' hEvM)
                                  hEvMax hOrMax)
                            exact StrategyForcesOrLe.mk (by dsimp [hmaxR] at hMaxLe; omega) hOrPReal
  intro i hi pReal hVPReal hDom
  exact byHeight (builtNodes[i]'hi).orHeight i hi pReal rfl hVPReal hDom

private theorem verifyPvOnCertB_sound
    {builtNodes : Array BuiltOrNode}
    (hNonShadow : ∀ (i j : Nat) (hi : i < builtNodes.size) (hj : j < builtNodes.size),
      dominatesPosB (builtNodes[i]'hi).pos (builtNodes[j]'hj).pos = true →
      (builtNodes[i]'hi).orHeight < (builtNodes[j]'hj).orHeight ∨
      ((builtNodes[i]'hi).orHeight = (builtNodes[j]'hj).orHeight ∧ i ≤ j))
    (hValidNodes : ∀ (i : Nat) (hi : i < builtNodes.size),
      ValidFutsuuBlackPos (builtNodes[i]'hi).pos) :
    ∀ (pv : List Movement) (curIdx : Nat) (hIdx : curIdx < builtNodes.size),
      verifyPvOnCertB builtNodes curIdx pv = true →
      IsSigmaPlayout (inducedStrategy builtNodes) (builtNodes[curIdx]'hIdx).pos pv
  | [], _, _, hOk => by simp [verifyPvOnCertB] at hOk
  | [m], curIdx, hIdx, hOk => by
      simp only [verifyPvOnCertB, hIdx, ↓reduceDIte, Bool.and_eq_true] at hOk
      rcases hOk with ⟨hmEqB, hCmOk⟩
      let nd := builtNodes[curIdx]'hIdx
      have hmEq : m = nd.checkMove := eq_of_beq hmEqB
      have hVP : ValidFutsuuBlackPos nd.pos := hValidNodes curIdx hIdx
      have hSig : inducedStrategy builtNodes nd.pos = some m := by
        rw [hmEq]; exact inducedStrategy_at_node hNonShadow curIdx hIdx
      rw [fastApplyBlackCheck_eq hVP] at hCmOk
      cases hChk : applyBlackFutsuuCheck nd.pos m with
      | none => rw [hChk] at hCmOk; simp at hCmOk
      | some q =>
          rw [hChk] at hCmOk
          dsimp only at hCmOk
          simp only [reifyPos_eq] at hCmOk
          have hVQ : ValidFutsuuWhitePos q := (applyBlackFutsuuCheck_preserve hVP hChk).1
          have hVE := validFutsuuWhitePos_toValidEvasionPos hVQ
          cases hAtt : Generated.find_attacker q.toPosAux .white false with
          | none => rw [hAtt] at hCmOk; simp at hCmOk
          | some att =>
              rw [hAtt] at hCmOk
              dsimp only at hCmOk
              have ⟨_, _, hTkKp⟩ := must_turn_king_pos_spec (pos := q.toPosAux) hVE
              have hTurnAux : q.toPosAux.turn = .white := by
                dsimp [FutsuuPos.toPosAux, PositionAux.turn]; exact hVQ.turnIsWhite
              rw [hTurnAux] at hTkKp
              have hValAtt := find_attacker_valid q.toPosAux .white
                q.toPosAux.must_turn_king_pos att hTkKp hAtt
              have hNoEv := (is_checkmate_pos_iff q hVQ att hValAtt).mp hCmOk
              exact IsSigmaPlayout.orStep hVP.turnIsBlack hSig hChk
                (IsSigmaPlayout.checkmate hVQ.turnIsWhite hNoEv)
  | mChk :: mEv :: rest, curIdx, hIdx, hOk => by
      simp only [verifyPvOnCertB, hIdx, ↓reduceDIte, Bool.and_eq_true] at hOk
      rcases hOk with ⟨hmEqB, hStepOk⟩
      let nd := builtNodes[curIdx]'hIdx
      have hmEq : mChk = nd.checkMove := eq_of_beq hmEqB
      have hVP : ValidFutsuuBlackPos nd.pos := hValidNodes curIdx hIdx
      have hSig : inducedStrategy builtNodes nd.pos = some mChk := by
        rw [hmEq]; exact inducedStrategy_at_node hNonShadow curIdx hIdx
      cases hFind : nd.edges.find? (fun e => e.1 == mEv) with
      | none => rw [hFind] at hStepOk; simp at hStepOk
      | some pair =>
          rw [hFind] at hStepOk
          rcases pair with ⟨_, target⟩
          cases target with
          | dom _ => simp at hStepOk
          | mate1 _ => simp at hStepOk
          | node nextIdx =>
              dsimp only at hStepOk
              by_cases hNext : nextIdx < builtNodes.size
              · simp only [hNext, ↓reduceDIte] at hStepOk
                rw [fastApplyBlackCheck_eq hVP] at hStepOk
                cases hChk : applyBlackFutsuuCheck nd.pos mChk with
                | none => rw [hChk] at hStepOk; simp at hStepOk
                | some q =>
                    rw [hChk] at hStepOk
                    dsimp only at hStepOk
                    simp only [reifyPos_eq] at hStepOk
                    have hVQ : ValidFutsuuWhitePos q := (applyBlackFutsuuCheck_preserve hVP hChk).1
                    cases hEv : applyWhiteFutsuuEvasion q mEv with
                    | none => rw [hEv] at hStepOk; simp at hStepOk
                    | some pNext =>
                        rw [hEv] at hStepOk
                        dsimp only at hStepOk
                        rw [Bool.and_eq_true] at hStepOk
                        rcases hStepOk with ⟨hSamePos, hRestOk⟩
                        have hPosEq : (builtNodes[nextIdx]'hNext).pos = pNext :=
                          (same_full_position_iff_eq _ _).mp hSamePos
                        have hSub := verifyPvOnCertB_sound hNonShadow hValidNodes rest nextIdx hNext hRestOk
                        rw [hPosEq] at hSub
                        exact IsSigmaPlayout.orStep hVP.turnIsBlack hSig hChk
                          (IsSigmaPlayout.andStep hVQ.turnIsWhite hEv hSub)
              · simp [hNext] at hStepOk

/-- **Main Unconditional Soundness Theorem for `verifySigmaLongestCertB`**:
    Whenever `verifySigmaLongestCertB root cert pv = true`, with zero external preconditions:
    1. `ValidFutsuuBlackPos root` holds,
    2. `IsMateOr root` holds (complete forced checkmate against ALL legal evasions, zero `無駄合`),
    3. `IsSigmaLongestPv root pv` holds (`pv` is a valid playout of a complete forced-checkmate
       strategy `σ`, and `pv.length` achieves the maximum length among ALL defender playouts against `σ`),
    4. `pv` is an odd-length duplicate-free valid checkmating trajectory
       (`∃ states, IsValidCheckmatingPv root pv states ∧ states.Nodup ∧ pv.length % 2 = 1`). -/
theorem verifySigmaLongestCertB_sound
    (root : FutsuuPos) (cert : SigmaLongestCert) (pv : List Movement)
    (hOk : verifySigmaLongestCertB root cert pv = true) :
    ValidFutsuuBlackPos root ∧
    IsMateOr root ∧
    IsSigmaLongestPv root pv ∧
    ∃ states,
      IsValidCheckmatingPv root pv states ∧
      states.Nodup ∧
      pv.length % 2 = 1 := by
  unfold verifySigmaLongestCertB at hOk
  rw [Bool.and_eq_true] at hOk
  rcases hOk with ⟨hValidRootB, hBody⟩
  have hValidRoot : ValidFutsuuBlackPos root := isValidFutsuuBlackPosB_sound hValidRootB
  cases hBuild : buildCertNodes root cert with
  | none => rw [hBuild] at hBody; simp at hBody
  | some builtNodes =>
      rw [hBuild] at hBody
      dsimp only at hBody
      by_cases hNe : 0 < builtNodes.size
      · simp only [hNe, ↓reduceDIte] at hBody
        let bKeys := builtNodes.map (fun nd => boardExactKey nd.pos.board)
        let tbl := buildBoardTables builtNodes bKeys
        let sortedBoardKeys := tbl.1
        let bPerm := tbl.2.1
        let bInvPerm := tbl.2.2.1
        let gt1SortedBoardKeys := tbl.2.2.2
        change (verifyBoardTablesB builtNodes bKeys sortedBoardKeys bPerm bInvPerm gt1SortedBoardKeys &&
          ((builtNodes[0]'hNe).orHeight == pv.length) &&
          (List.range builtNodes.size).all (fun i =>
            if hi : i < builtNodes.size then
              checkOrNodeB builtNodes gt1SortedBoardKeys (builtNodes[i]'hi)
            else false) &&
          verifyPvOnCertB builtNodes 0 pv) = true at hBody
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hBody
        rcases hBody with ⟨⟨⟨hTableOk, hHeightEqB⟩, hNodesAll⟩, hPvOk⟩
        obtain ⟨_, hRoot0, hValidNodes⟩ := buildCertNodes_valid hValidRoot hBuild
        obtain ⟨hChainGt1, hGt1Cov, hNonShadow⟩ := verifyBoardTablesB_sound rfl hTableOk
        have hCheckAll : ∀ (i : Nat) (hi : i < builtNodes.size),
            checkOrNodeB builtNodes gt1SortedBoardKeys (builtNodes[i]'hi) = true := by
          intro i hi
          have hRow := hNodesAll i hi
          simpa [hi] using hRow
        have hForcesLeAll := all_nodes_strategyForcesOrLe
          hChainGt1 hGt1Cov hNonShadow hValidNodes hCheckAll
        let σ := inducedStrategy builtNodes
        have hPlay0 : IsSigmaPlayout σ (builtNodes[0]'hNe).pos pv :=
          verifyPvOnCertB_sound hNonShadow hValidNodes pv 0 hNe hPvOk
        rw [hRoot0] at hPlay0
        have hForcesLe0 : StrategyForcesOrLe σ root pv.length := by
          have h0 := hForcesLeAll 0 hNe root hValidRoot (by rw [hRoot0]; exact dominatesPosB_refl root)
          have hHeightEq : (builtNodes[0]'hNe).orHeight = pv.length := eq_of_beq hHeightEqB
          rwa [hHeightEq] at h0
        cases hForcesLe0 with
        | @mk _ H_real _ hLePv hForcesReal =>
            have hGePv : pv.length ≤ H_real :=
              (strategyForces_playout_le σ).1 H_real root hForcesReal pv hPlay0
            have hHEq : H_real = pv.length := by omega
            subst hHEq
            have hMateRoot : IsMateOr root :=
              (strategyForces_implies_isMate σ).1 pv.length root hForcesReal
            have hLongest : IsSigmaLongestPv root pv :=
              ⟨σ, pv.length, hForcesReal, hPlay0,
                fun pv' hPlay' => (strategyForces_playout_le σ).1 pv.length root hForcesReal pv' hPlay'⟩
            obtain ⟨states, hValidPv, hNodup, hOdd⟩ := sigmaPlayout_validPv_and_nodup hForcesReal hPlay0
            exact ⟨hValidRoot, hMateRoot, hLongest, states, hValidPv, hNodup, hOdd⟩
      · simp [hNe] at hBody

-- ============================================================================
-- 7. Axiom Verification Guard
-- ============================================================================

/-- info: 'Fmrs.Proofs.verifySigmaLongestCertB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verifySigmaLongestCertB_sound

end Fmrs.Proofs
