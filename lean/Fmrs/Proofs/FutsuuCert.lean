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
2. Executable Boolean `σ`-longest certificate checker `verifySigmaLongestCertB` with
   `O(N log N + E log N)` verification complexity (inline 1-ply checkmate leaf compression `.mate1`
   + verified sorted exact-key index table).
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

/-- Turn-dispatched strategy height predicate. -/
private def HasStrategyHeight (σ : AttackerStrategy) (s : FutsuuPos) (h : Nat) : Prop :=
  if s.turn.isBlack then StrategyForcesOr σ s h else StrategyForcesAnd σ s h

private theorem hasStrategyHeight_unique {σ : AttackerStrategy} {s : FutsuuPos} {h1 h2 : Nat}
    (hS1 : HasStrategyHeight σ s h1) (hS2 : HasStrategyHeight σ s h2) : h1 = h2 := by
  unfold HasStrategyHeight at hS1 hS2
  cases ht : s.turn <;> simp only [ht, Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hS1 hS2
  · exact (strategyForces_height_unique σ).1 h1 s hS1 h2 hS2
  · exact (strategyForces_height_unique σ).2 h1 s hS1 h2 hS2

/-- General trajectory lemma: every `IsSigmaPlayout` starting from a state with `HasStrategyHeight σ cur h`
    produces a duplicate-free (`states.Nodup`) legal state list ending in checkmate, with strictly
    decreasing heights at every ply. -/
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
          have hTailNe : tail ≠ [] := (pvStatesFrom_head_and_length hPvTail).1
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
          · cases tail with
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
              have hTailNe : tail ≠ [] := (pvStatesFrom_head_and_length hPvTail).1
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
              · cases tail with
                | nil => contradiction
                | cons _ _ => exact hLastTail

/-- Every legal playout `pv` under a winning attacker strategy `σ` from OR-node `root` is
    automatically an odd-length duplicate-free valid checkmating PV! -/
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
-- 2. Decidable Root Well-Formedness & `O(1)` Board Reification
-- ============================================================================

/-- Decidable Boolean check for `ValidFutsuuBlackPos p` (executed once at `root`). -/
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

/-- Flatten a board closure `Square → Cell` into an `O(1)` 81-element array lookup
    so deep DAG paths never accumulate closure depth. -/
def reifyBoard (b : Square → Cell) : Square → Cell :=
  let arr : Array Cell := Array.ofFn b
  fun sq => arr[sq]'(by simp [arr])

theorem reifyBoard_eq (b : Square → Cell) : reifyBoard b = b := by
  funext sq
  simp [reifyBoard]

def reifyPos (p : FutsuuPos) : FutsuuPos :=
  { p with board := reifyBoard p.board }

@[simp] theorem reifyPos_eq (p : FutsuuPos) : reifyPos p = p := by
  cases p
  simp [reifyPos, reifyBoard_eq]

-- ============================================================================
-- 3. `O(N log N)` Sorted Exact-Key Table & `O(log N)` Distinctness / Non-Membership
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

private def packMKey (mk : MKey) : Nat :=
  ((((((mk.pawn * 32 + mk.lance) * 32 + mk.knight) * 32 + mk.silver) * 32 +
    mk.gold) * 32 + mk.bishop) * 32 + mk.rook)

/-- Pack a complete `FutsuuPos` `(board, blackHand, whiteHand, turn)` into 9 unboxed `< 2^60` `Nat` words. -/
def posExactKey (p : FutsuuPos) : List Nat :=
  [ packChunk12 p.board 0
  , packChunk12 p.board 12
  , packChunk12 p.board 24
  , packChunk12 p.board 36
  , packChunk12 p.board 48
  , packChunk12 p.board 60
  , packChunk12 p.board 72
  , packMKey p.blackHand
  , packMKey p.whiteHand * 2 + (if p.turn.isBlack then 0 else 1)
  ]

/-- Strict lexicographic `<` on `List Nat`. -/
def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a == b then lexLt as bs else decide (a < b)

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
  intro hEq
  subst hEq
  rw [lexLt_irrefl] at h
  contradiction

/-- Adjacent strict `lexLt` check on a list of keys (`O(N)`). -/
def isChainLexLt : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => lexLt x y && isChainLexLt (y :: rest)

theorem isChainLexLt_getElem {ks : List (List Nat)} (hChain : isChainLexLt ks = true) :
    ∀ {u v : Nat} (hu : u < ks.length) (hv : v < ks.length),
      u < v → lexLt (ks[u]'hu) (ks[v]'hv) = true := by
  induction ks with
  | nil => intro u v hu; simp at hu
  | cons x tl ih =>
      cases tl with
      | nil =>
          intro u v hu hv huv
          simp only [List.length_singleton] at hu hv
          omega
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
                      have hSub := ih hRest h0 hv' (by omega)
                      exact lexLt_trans hxy hSub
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
    lexLt (arr[u]'hu) (arr[v]'hv) = true := by
  exact isChainLexLt_getElem hChain (by simpa using hu) (by simpa using hv) huv

/-- Untrusted `O(log N)` binary search finding the first index `ins ≤ arr.size` with `¬(arr[ins] < key)`. -/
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

/-- Verified `O(log N)` non-membership check: uses `findInsertIdx` as an untrusted witness `ins`
    and verifies the `≤ 2` boundary `lexLt` inequalities in `O(1)`. -/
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

/-- Verified `O(N)` check that `(sortedKeys, perm, invPerm)` is a strictly sorted permutation of `keys`. -/
def verifySortedIndexTableB
    (keys sortedKeys : Array (List Nat)) (perm invPerm : Array Nat) : Bool :=
  (sortedKeys.size == keys.size) &&
  (perm.size == keys.size) &&
  (invPerm.size == keys.size) &&
  isChainLexLt sortedKeys.toList &&
  (List.range keys.size).all (fun i =>
    match invPerm[i]? with
    | some u =>
        if hu : u < sortedKeys.size then
          match perm[u]?, keys[i]? with
          | some p_u, some k_i => (p_u == i) && (sortedKeys[u]'hu == k_i)
          | _, _ => false
        else false
    | none => false)

/-- Untrusted `O(N log N)` builder for `(sortedKeys, perm, invPerm)` from `keys`. -/
def buildSortedIndexTable (keys : Array (List Nat)) :
    Array (List Nat) × Array Nat × Array Nat :=
  let n := keys.size
  let perm := (Array.range n).qsort (fun i j => lexLt (keys.getD i []) (keys.getD j []))
  let sortedKeys := perm.map (fun i => keys.getD i [])
  let invPerm := (List.range perm.size).foldl (fun acc u =>
    match perm[u]? with
    | some idx => acc.setIfInBounds idx u
    | none => acc) (Array.replicate n 0)
  (sortedKeys, perm, invPerm)

theorem verifySortedIndexTableB_sound
    {keys sortedKeys : Array (List Nat)} {perm invPerm : Array Nat}
    (hOk : verifySortedIndexTableB keys sortedKeys perm invPerm = true) :
    isChainLexLt sortedKeys.toList = true ∧
    (∀ (i : Nat) (hi : i < keys.size),
      ∃ (u : Nat) (hu : u < sortedKeys.size),
        perm[u]? = some i ∧ sortedKeys[u]'hu = keys[i]'hi) ∧
    (∀ (i j : Nat) (hi : i < keys.size) (hj : j < keys.size),
      i ≠ j → keys[i]'hi ≠ keys[j]'hj) := by
  unfold verifySortedIndexTableB at hOk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hOk
  rcases hOk with ⟨⟨⟨⟨_, _⟩, _⟩, hChain⟩, hAll⟩
  have hMap : ∀ (i : Nat) (hi : i < keys.size),
      ∃ (u : Nat) (hu : u < sortedKeys.size),
        perm[u]? = some i ∧ sortedKeys[u]'hu = keys[i]'hi := by
    intro i hi
    have hRow := hAll i hi
    cases hInv : invPerm[i]? with
    | none => rw [hInv] at hRow; simp at hRow
    | some u =>
        rw [hInv] at hRow
        dsimp only at hRow
        by_cases hu : u < sortedKeys.size
        · simp only [hu, ↓reduceDIte] at hRow
          cases hPu : perm[u]? with
          | none => rw [hPu] at hRow; simp at hRow
          | some p_u =>
              rw [hPu] at hRow
              have hKi : keys[i]? = some (keys[i]'hi) := Array.getElem?_eq_getElem hi
              rw [hKi] at hRow
              dsimp only at hRow
              rw [Bool.and_eq_true] at hRow
              exact ⟨u, hu, hPu.trans (congrArg some (eq_of_beq hRow.1)), eq_of_beq hRow.2⟩
        · simp [hu] at hRow
  refine ⟨hChain, hMap, ?_⟩
  intro i j hi hj hNe
  obtain ⟨u, hu, hPu, hSu⟩ := hMap i hi
  obtain ⟨v, hv, hPv, hSv⟩ := hMap j hj
  have huvNe : u ≠ v := by
    intro hEq
    subst hEq
    rw [hPu] at hPv
    injection hPv with hij
    exact hNe hij
  rw [← hSu, ← hSv]
  by_cases huvLt : u < v
  · exact ne_of_lexLt (isChainLexLt_array_getElem hChain hu hv huvLt)
  · exact (ne_of_lexLt (isChainLexLt_array_getElem hChain hv hu (by omega))).symm

-- ============================================================================
-- 4. Certificate Format & Executable `σ`-Longest Certificate Verifier
-- ============================================================================

/-- Target witness for a legal White evasion edge from AND node `q_i`:
    - `node idx`: reaches explicit certified OR node `idx` (`idx < nodes.size`)
    - `mate1 checkMv`: reaches an unexpanded OR leaf `p'` (distinct from all explicit OR nodes)
      where `checkMv` delivers immediate checkmate in 1 ply (`orHeight = 1`). -/
inductive CertEdgeTarget where
  | node (idx : Nat)
  | mate1 (checkMv : Movement)
  deriving DecidableEq, Repr

/-- Explicit OR node specification in a `σ`-longest certificate.
    - Index `0` corresponds to `root` (`parentIdx`, `parentEv` ignored).
    - Index `i > 0` constructs `pos[i]` from `pos[parentIdx]` (`parentIdx < i`) by applying
      `checkMove[parentIdx]` followed by `parentEv`. -/
structure CertOrSpec where
  parentIdx : Nat
  parentEv : Movement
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

/-- Construct explicit `BuiltOrNode` array in one forward pass from `root`. -/
def buildCertNodesLoop (acc : Array BuiltOrNode) : List CertOrSpec → Option (Array BuiltOrNode)
  | [] => some acc
  | spec :: rest =>
      if hPar : spec.parentIdx < acc.size then
        let par := acc[spec.parentIdx]'hPar
        match applyBlackFutsuuCheck par.pos par.checkMove with
        | none => none
        | some qPar =>
            match applyWhiteFutsuuEvasion qPar spec.parentEv with
            | none => none
            | some pChild =>
                let nd : BuiltOrNode := {
                  pos := reifyPos pChild
                  checkMove := spec.checkMove
                  orHeight := spec.orHeight
                  edges := spec.edges
                }
                buildCertNodesLoop (acc.push nd) rest
      else none

def buildCertNodes (root : FutsuuPos) : SigmaLongestCert → Option (Array BuiltOrNode)
  | [] => none
  | rootSpec :: rest =>
      let nd0 : BuiltOrNode := {
        pos := reifyPos root
        checkMove := rootSpec.checkMove
        orHeight := rootSpec.orHeight
        edges := rootSpec.edges
      }
      buildCertNodesLoop #[nd0] rest

private theorem buildCertNodesLoop_valid {acc out : Array BuiltOrNode} {specs : List CertOrSpec}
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
                have hVPar := hValidAcc spec.parentIdx hPar
                have hVQ := (applyBlackFutsuuCheck_preserve hVPar hChk).1
                have hVChild := (applyWhiteFutsuuEvasion_preserve hVQ hEv).1
                let nd : BuiltOrNode := {
                  pos := reifyPos pChild
                  checkMove := spec.checkMove
                  orHeight := spec.orHeight
                  edges := spec.edges
                }
                have hPushNe : 0 < (acc.push nd).size := by simp
                have hPush0 : ((acc.push nd)[0]'hPushNe).pos = root := by
                  rw [Array.getElem_push_lt hNonEmpty]
                  exact hRoot0
                have hPushValid : ∀ (i : Nat) (hi : i < (acc.push nd).size),
                    ValidFutsuuBlackPos ((acc.push nd)[i]'hi).pos := by
                  intro i hi
                  rw [Array.size_push] at hi
                  by_cases hiLt : i < acc.size
                  · rw [Array.getElem_push_lt hiLt]
                    exact hValidAcc i hiLt
                  · have hiEq : i = acc.size := by omega
                    subst hiEq
                    rw [Array.getElem_push_eq]
                    simpa [nd] using hVChild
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
      apply buildCertNodesLoop_valid (by simp) (by simp) _ hBuild
      intro i hi
      simp only [Array.size_singleton] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using hValidRoot

/-- Verify a single evasion edge `ev` of AND-node `q`, returning `some childOrHeight` iff valid. -/
def checkSingleEvasionEdge
    (builtNodes : Array BuiltOrNode)
    (sortedKeys : Array (List Nat))
    (q : FutsuuPos)
    (edges : List (Movement × CertEdgeTarget))
    (hmax : Nat)
    (ev : Movement) : Option Nat :=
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
              some child.orHeight
            else none
          else none
      | some (_, .mate1 m1) =>
          if notInSortedKeysB sortedKeys (posExactKey p') && decide (1 ≤ hmax) then
            match applyBlackFutsuuCheck p' m1 with
            | none => none
            | some q1 =>
                match Generated.find_attacker q1.toPosAux .white false with
                | none => none
                | some att1 =>
                    if Generated.is_checkmate_pos q1.toPosAux att1 then
                      some 1
                    else none
          else none

/-- Check every legal evasion in `evs`, verifying all succeed with `≤ hmax` and at least one equals `hmax`. -/
def checkAllEvasionsList
    (builtNodes : Array BuiltOrNode)
    (sortedKeys : Array (List Nat))
    (q : FutsuuPos)
    (edges : List (Movement × CertEdgeTarget))
    (hmax : Nat) : List Movement → Bool → Bool
  | [], hitMax => hitMax
  | ev :: rest, hitMax =>
      match checkSingleEvasionEdge builtNodes sortedKeys q edges hmax ev with
      | none => false
      | some ch => checkAllEvasionsList builtNodes sortedKeys q edges hmax rest (hitMax || (ch == hmax))

/-- Verify local strategy height & universal evasion closure at explicit OR-node `nd`. -/
def checkOrNodeB
    (builtNodes : Array BuiltOrNode)
    (sortedKeys : Array (List Nat))
    (nd : BuiltOrNode) : Bool :=
  match applyBlackFutsuuCheck nd.pos nd.checkMove with
  | none => false
  | some rawQ =>
      let q := reifyPos rawQ
      match Generated.find_attacker q.toPosAux .white false with
      | none => false
      | some att =>
          let evs := (Generated.gen_evasions q.toPosAux att false).map HintedMovement.core
          match evs with
          | [] => nd.orHeight == 1
          | _ :: _ =>
              decide (2 ≤ nd.orHeight) &&
              checkAllEvasionsList builtNodes sortedKeys q nd.edges (nd.orHeight - 2) evs false

/-- Walk `pv` along `builtNodes` starting from `curIdx`, verifying every OR move equals `nd.checkMove`
    and every AND move is a legal evasion transitioning to the next explicit `BuiltOrNode`, ending
    in immediate checkmate. -/
def verifyPvOnCertB (builtNodes : Array BuiltOrNode) (curIdx : Nat) : List Movement → Bool
  | [] => false
  | [m] =>
      if hIdx : curIdx < builtNodes.size then
        let nd := builtNodes[curIdx]'hIdx
        (m == nd.checkMove) &&
        match applyBlackFutsuuCheck nd.pos m with
        | none => false
        | some q =>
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
              match applyBlackFutsuuCheck nd.pos mChk with
              | none => false
              | some q =>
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

/-- Full executable `σ`-longest certificate verifier (`Bool`). -/
def verifySigmaLongestCertB
    (root : FutsuuPos) (cert : SigmaLongestCert) (pv : List Movement) : Bool :=
  isValidFutsuuBlackPosB root &&
  match buildCertNodes root cert with
  | none => false
  | some builtNodes =>
      if hNe : 0 < builtNodes.size then
        let keys := builtNodes.map (fun nd => posExactKey nd.pos)
        let (sortedKeys, perm, invPerm) := buildSortedIndexTable keys
        verifySortedIndexTableB keys sortedKeys perm invPerm &&
        ((builtNodes[0]'hNe).orHeight == pv.length) &&
        (List.range builtNodes.size).all (fun i =>
          if hi : i < builtNodes.size then
            checkOrNodeB builtNodes sortedKeys (builtNodes[i]'hi)
          else false) &&
        verifyPvOnCertB builtNodes 0 pv
      else false

-- ============================================================================
-- 5. Induced Attacker Strategy `σ` & Complete Soundness Proof
-- ============================================================================

/-- Computable attacker strategy `σ` induced by `builtNodes`:
    - On any explicit node position `builtNodes[i].pos`, returns `some (builtNodes[i].checkMove)`.
    - Elsewhere, returns the first 1-ply checkmating move in `Spec.allCandidateMovements` if one exists. -/
def inducedStrategy (builtNodes : Array BuiltOrNode) : AttackerStrategy :=
  fun p =>
    match (List.range builtNodes.size).find? (fun i =>
      if hi : i < builtNodes.size then
        let nd := builtNodes[i]'hi
        Generated.same_full_position nd.pos.toPosAux nd.pos.blackHand nd.pos.whiteHand
          p.toPosAux p.blackHand p.whiteHand
      else false) with
    | some i =>
        if hi : i < builtNodes.size then
          some (builtNodes[i]'hi).checkMove
        else none
    | none =>
        Spec.allCandidateMovements.find? (fun m1 =>
          match applyBlackFutsuuCheck p m1 with
          | some q1 => isCheckmateWhitePosB q1
          | none => false)

private theorem inducedStrategy_at_node {builtNodes : Array BuiltOrNode}
    (hDistinct : ∀ (i j : Nat) (hi : i < builtNodes.size) (hj : j < builtNodes.size),
      i ≠ j → (builtNodes[i]'hi).pos ≠ (builtNodes[j]'hj).pos)
    (i : Nat) (hi : i < builtNodes.size) :
    inducedStrategy builtNodes (builtNodes[i]'hi).pos = some (builtNodes[i]'hi).checkMove := by
  unfold inducedStrategy
  let pred : Nat → Bool := fun j =>
    if hj : j < builtNodes.size then
      let nd := builtNodes[j]'hj
      Generated.same_full_position nd.pos.toPosAux nd.pos.blackHand nd.pos.whiteHand
        (builtNodes[i]'hi).pos.toPosAux (builtNodes[i]'hi).pos.blackHand (builtNodes[i]'hi).pos.whiteHand
    else false
  have hPredI : pred i = true := by
    dsimp only [pred]
    simp only [hi, ↓reduceDIte]
    exact (same_full_position_iff_eq _ _).mpr rfl
  have hFindNone : (List.range builtNodes.size).find? pred ≠ none := by
    intro hNone
    have hFalse := (List.find?_eq_none.mp hNone) i (List.mem_range.mpr hi)
    rw [hPredI] at hFalse
    contradiction
  change (match (List.range builtNodes.size).find? pred with
    | some idx =>
        if hIdx : idx < builtNodes.size then
          some (builtNodes[idx]'hIdx).checkMove
        else none
    | none => _) = some (builtNodes[i]'hi).checkMove
  cases hFind : (List.range builtNodes.size).find? pred with
  | none => exact False.elim (hFindNone hFind)
  | some j =>
      have hjMem : j ∈ List.range builtNodes.size := List.mem_of_find?_eq_some hFind
      have hj : j < builtNodes.size := List.mem_range.mp hjMem
      have hPredJ : pred j = true := List.find?_some hFind
      dsimp only [pred] at hPredJ
      simp only [hj, ↓reduceDIte] at hPredJ
      have hPosEq : (builtNodes[j]'hj).pos = (builtNodes[i]'hi).pos :=
        (same_full_position_iff_eq _ _).mp hPredJ
      have hjiEq : j = i :=
        Classical.byContradiction (fun hNe => hDistinct j i hj hi hNe hPosEq)
      subst hjiEq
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

private theorem inducedStrategy_mate1 {builtNodes : Array BuiltOrNode} {p' q1 : FutsuuPos}
    {m1 : Movement}
    (hValidP' : ValidFutsuuBlackPos p')
    (hNotExplicit : ∀ (j : Nat) (hj : j < builtNodes.size), (builtNodes[j]'hj).pos ≠ p')
    (hChk1 : applyBlackFutsuuCheck p' m1 = some q1)
    (hNoEv1 : ∀ m p'', applyWhiteFutsuuEvasion q1 m ≠ some p'') :
    StrategyForcesOr (inducedStrategy builtNodes) p' 1 := by
  have hVQ1 : ValidFutsuuWhitePos q1 := (applyBlackFutsuuCheck_preserve hValidP' hChk1).1
  have hCmB1 : isCheckmateWhitePosB q1 = true :=
    (isCheckmateWhitePosB_iff_no_evasion q1).mpr ⟨hVQ1.turnIsWhite, hNoEv1⟩
  have hLegF1 : IsLegalFutsuuCheck p' m1 :=
    (applyBlackFutsuuCheck_isSome_iff p' m1).mp (by simp [hChk1])
  have hSpecChk1 : Spec.IsLegalCheck p'.toSpecPos m1 := by
    unfold IsLegalFutsuuCheck isLegalFutsuuCheckB at hLegF1
    simp only [Bool.and_eq_true] at hLegF1
    exact hLegF1.1.2
  have hInCand : m1 ∈ Spec.allCandidateMovements :=
    Spec.mem_allCandidateMovements_of_isLegalCheck hSpecChk1
  -- Show `(List.range builtNodes.size).find? ... = none`
  let nodePred : Nat → Bool := fun j =>
    if hj : j < builtNodes.size then
      let nd := builtNodes[j]'hj
      Generated.same_full_position nd.pos.toPosAux nd.pos.blackHand nd.pos.whiteHand
        p'.toPosAux p'.blackHand p'.whiteHand
    else false
  have hNodeNone : (List.range builtNodes.size).find? nodePred = none := by
    rw [List.find?_eq_none]
    intro j hjMem
    have hj : j < builtNodes.size := List.mem_range.mp hjMem
    dsimp only [nodePred]
    simp only [hj, ↓reduceDIte, Bool.not_eq_true]
    cases hEqB : Generated.same_full_position (builtNodes[j]'hj).pos.toPosAux
        (builtNodes[j]'hj).pos.blackHand (builtNodes[j]'hj).pos.whiteHand
        p'.toPosAux p'.blackHand p'.whiteHand with
    | false => rfl
    | true => exact False.elim (hNotExplicit j hj ((same_full_position_iff_eq _ _).mp hEqB))
  let matePred : Movement → Bool := fun m =>
    match applyBlackFutsuuCheck p' m with
    | some q => isCheckmateWhitePosB q
    | none => false
  have hMatePredM1 : matePred m1 = true := by
    dsimp only [matePred]
    rw [hChk1]
    exact hCmB1
  have hFindMateNe : Spec.allCandidateMovements.find? matePred ≠ none := by
    intro hNone
    have hFalse := (List.find?_eq_none.mp hNone) m1 hInCand
    rw [hMatePredM1] at hFalse
    contradiction
  cases hFindMate : Spec.allCandidateMovements.find? matePred with
  | none => exact False.elim (hFindMateNe hFindMate)
  | some mStar =>
      have hSigP' : inducedStrategy builtNodes p' = some mStar := by
        unfold inducedStrategy
        change (match (List.range builtNodes.size).find? nodePred with
          | some i => if hi : i < builtNodes.size then some (builtNodes[i]'hi).checkMove else none
          | none => Spec.allCandidateMovements.find? matePred) = some mStar
        rw [hNodeNone, hFindMate]
      have hPredStar : matePred mStar = true := List.find?_some hFindMate
      dsimp only [matePred] at hPredStar
      cases hChkStar : applyBlackFutsuuCheck p' mStar with
      | none => rw [hChkStar] at hPredStar; contradiction
      | some qStar =>
          rw [hChkStar] at hPredStar
          obtain ⟨hQStarW, hQStarNoEv⟩ := (isCheckmateWhitePosB_iff_no_evasion qStar).mp hPredStar
          exact StrategyForcesOr.step hValidP'.turnIsBlack hSigP' hChkStar
            (StrategyForcesAnd.checkmate hQStarW hQStarNoEv)

private theorem checkAllEvasionsList_sound
    {builtNodes : Array BuiltOrNode}
    {sortedKeys : Array (List Nat)}
    {q : FutsuuPos}
    {edges : List (Movement × CertEdgeTarget)}
    {hmax : Nat}
    {evs : List Movement}
    {initHit : Bool}
    (hOk : checkAllEvasionsList builtNodes sortedKeys q edges hmax evs initHit = true) :
    (∀ ev ∈ evs, ∃ ch, checkSingleEvasionEdge builtNodes sortedKeys q edges hmax ev = some ch) ∧
    (initHit = true ∨
      ∃ ev ∈ evs, checkSingleEvasionEdge builtNodes sortedKeys q edges hmax ev = some hmax) := by
  induction evs generalizing initHit with
  | nil =>
      simp only [checkAllEvasionsList] at hOk
      exact ⟨fun _ h => False.elim (List.not_mem_nil h), Or.inl hOk⟩
  | cons ev rest ih =>
      simp only [checkAllEvasionsList] at hOk
      cases hEdge : checkSingleEvasionEdge builtNodes sortedKeys q edges hmax ev with
      | none => rw [hEdge] at hOk; contradiction
      | some ch =>
          rw [hEdge] at hOk
          obtain ⟨hAllRest, hHitRest⟩ := ih hOk
          refine ⟨?_, ?_⟩
          · intro m hm
            rcases List.mem_cons.mp hm with rfl | hInRest
            · exact ⟨ch, hEdge⟩
            · exact hAllRest m hInRest
          · rcases hHitRest with hInitOr | ⟨evStar, hMemStar, hEqStar⟩
            · simp only [Bool.or_eq_true, beq_iff_eq] at hInitOr
              rcases hInitOr with hInit | rfl
              · exact Or.inl hInit
              · exact Or.inr ⟨ev, List.mem_cons_self, hEdge⟩
            · exact Or.inr ⟨evStar, List.mem_cons_of_mem ev hMemStar, hEqStar⟩

private theorem checkSingleEvasionEdge_sound
    {builtNodes : Array BuiltOrNode}
    {keys sortedKeys : Array (List Nat)}
    {perm : Array Nat}
    {q : FutsuuPos}
    {edges : List (Movement × CertEdgeTarget)}
    {hmax ch : Nat}
    {ev : Movement}
    (hKeysDef : keys = builtNodes.map (fun nd => posExactKey nd.pos))
    (hChain : isChainLexLt sortedKeys.toList = true)
    (hKeyMap : ∀ (j : Nat) (hj : j < keys.size),
      ∃ (u : Nat) (hu : u < sortedKeys.size),
        perm[u]? = some j ∧ sortedKeys[u]'hu = keys[j]'hj)
    (hVQ : ValidFutsuuWhitePos q)
    (hIH : ∀ (idx : Nat) (hIdx : idx < builtNodes.size),
      (builtNodes[idx]'hIdx).orHeight ≤ hmax →
      StrategyForcesOr (inducedStrategy builtNodes) (builtNodes[idx]'hIdx).pos
        (builtNodes[idx]'hIdx).orHeight)
    (hEdge : checkSingleEvasionEdge builtNodes sortedKeys q edges hmax ev = some ch) :
    ∃ p',
      applyWhiteFutsuuEvasion q ev = some p' ∧
      ch ≤ hmax ∧
      StrategyForcesOr (inducedStrategy builtNodes) p' ch := by
  unfold checkSingleEvasionEdge at hEdge
  cases hEv : applyWhiteFutsuuEvasion q ev with
  | none => rw [hEv] at hEdge; simp at hEdge
  | some rawP' =>
      rw [hEv] at hEdge
      dsimp only at hEdge
      have hVP' : ValidFutsuuBlackPos rawP' := (applyWhiteFutsuuEvasion_preserve hVQ hEv).1
      cases hFind : edges.find? (fun e => e.1 == ev) with
      | none => rw [hFind] at hEdge; simp at hEdge
      | some pair =>
          rw [hFind] at hEdge
          rcases pair with ⟨_, target⟩
          cases target with
          | node idx =>
              dsimp only at hEdge
              simp only [reifyPos_eq] at hEdge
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
                    simp only [↓reduceIte, Option.some.injEq] at hEdge
                    subst hEdge
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
                    have hPosEq : (builtNodes[idx]'hIdx).pos = rawP' :=
                      (same_full_position_iff_eq _ _).mp hCond.1
                    have hOrChild := hIH idx hIdx hCond.2
                    rw [hPosEq] at hOrChild
                    exact ⟨rawP', rfl, hCond.2, hOrChild⟩
              · simp [hIdx] at hEdge
          | mate1 m1 =>
              dsimp only at hEdge
              simp only [reifyPos_eq] at hEdge
              cases hCond :
                  (notInSortedKeysB sortedKeys (posExactKey rawP') && decide (1 ≤ hmax)) with
              | false => rw [hCond] at hEdge; simp at hEdge
              | true =>
                  rw [hCond] at hEdge
                  simp only [↓reduceIte] at hEdge
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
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
                              simp only [↓reduceIte, Option.some.injEq] at hEdge
                              subst hEdge
                              have ⟨_, _, hTkKp1⟩ := must_turn_king_pos_spec (pos := q1.toPosAux) hVE1
                              have hTurnAux1 : q1.toPosAux.turn = .white := by
                                dsimp [FutsuuPos.toPosAux, PositionAux.turn]; exact hVQ1.turnIsWhite
                              rw [hTurnAux1] at hTkKp1
                              have hValAtt1 := find_attacker_valid q1.toPosAux .white
                                q1.toPosAux.must_turn_king_pos att1 hTkKp1 hAtt1
                              have hNoEv1 := (is_checkmate_pos_iff q1 hVQ1 att1 hValAtt1).mp hCm1
                              have hNotAll := notInSortedKeysB_sound hChain hCond.1
                              have hNotExplicit : ∀ (j : Nat) (hj : j < builtNodes.size),
                                  (builtNodes[j]'hj).pos ≠ rawP' := by
                                intro j hj hEqPos
                                have hjK : j < keys.size := by rw [hKeysDef, Array.size_map]; exact hj
                                obtain ⟨u, hu, _, hSu⟩ := hKeyMap j hjK
                                have hKeyEq : keys[j]'hjK = posExactKey rawP' := by
                                  subst hKeysDef
                                  simp [Array.getElem_map, hEqPos]
                                exact hNotAll u hu (hSu.trans hKeyEq)
                              exact ⟨rawP', rfl, hCond.2,
                                inducedStrategy_mate1 hVP' hNotExplicit hChk1 hNoEv1⟩

private theorem all_nodes_strategyForcesOr
    {builtNodes : Array BuiltOrNode}
    {keys sortedKeys : Array (List Nat)}
    {perm : Array Nat}
    (hKeysDef : keys = builtNodes.map (fun nd => posExactKey nd.pos))
    (hChain : isChainLexLt sortedKeys.toList = true)
    (hKeyMap : ∀ (j : Nat) (hj : j < keys.size),
      ∃ (u : Nat) (hu : u < sortedKeys.size),
        perm[u]? = some j ∧ sortedKeys[u]'hu = keys[j]'hj)
    (hDistinct : ∀ (i j : Nat) (hi : i < builtNodes.size) (hj : j < builtNodes.size),
      i ≠ j → (builtNodes[i]'hi).pos ≠ (builtNodes[j]'hj).pos)
    (hValidNodes : ∀ (i : Nat) (hi : i < builtNodes.size),
      ValidFutsuuBlackPos (builtNodes[i]'hi).pos)
    (hCheckAll : ∀ (i : Nat) (hi : i < builtNodes.size),
      checkOrNodeB builtNodes sortedKeys (builtNodes[i]'hi) = true) :
    ∀ (i : Nat) (hi : i < builtNodes.size),
      StrategyForcesOr (inducedStrategy builtNodes) (builtNodes[i]'hi).pos
        (builtNodes[i]'hi).orHeight := by
  have byHeight : ∀ (h : Nat) (i : Nat) (hi : i < builtNodes.size),
      (builtNodes[i]'hi).orHeight = h →
      StrategyForcesOr (inducedStrategy builtNodes) (builtNodes[i]'hi).pos h := by
    intro h
    induction h using Nat.strongRecOn with
    | ind h ih =>
        intro i hi hEqH
        let nd := builtNodes[i]'hi
        have hVP : ValidFutsuuBlackPos nd.pos := hValidNodes i hi
        have hSig : inducedStrategy builtNodes nd.pos = some nd.checkMove :=
          inducedStrategy_at_node hDistinct i hi
        have hNodeOk : checkOrNodeB builtNodes sortedKeys nd = true := hCheckAll i hi
        unfold checkOrNodeB at hNodeOk
        cases hChk : applyBlackFutsuuCheck nd.pos nd.checkMove with
        | none => rw [hChk] at hNodeOk; simp at hNodeOk
        | some q =>
            rw [hChk] at hNodeOk
            dsimp only at hNodeOk
            simp only [reifyPos_eq] at hNodeOk
            have hVQ : ValidFutsuuWhitePos q := (applyBlackFutsuuCheck_preserve hVP hChk).1
            have hVE := validFutsuuWhitePos_toValidEvasionPos hVQ
            cases hAtt : Generated.find_attacker q.toPosAux .white false with
            | none => rw [hAtt] at hNodeOk; simp at hNodeOk
            | some att =>
                rw [hAtt] at hNodeOk
                dsimp only at hNodeOk
                have ⟨_, _, hTkKp⟩ := must_turn_king_pos_spec (pos := q.toPosAux) hVE
                have hTurnAux : q.toPosAux.turn = .white := by
                  dsimp [FutsuuPos.toPosAux, PositionAux.turn]; exact hVQ.turnIsWhite
                rw [hTurnAux] at hTkKp
                have hValAtt : ValidAttacker q.toPosAux.spec.board q.toPosAux.turn
                    q.toPosAux.must_turn_king_pos att := by
                  rw [hTurnAux]
                  exact find_attacker_valid q.toPosAux .white q.toPosAux.must_turn_king_pos att hTkKp hAtt
                let evs := (Generated.gen_evasions q.toPosAux att false).map HintedMovement.core
                change (match evs with
                  | [] => nd.orHeight == 1
                  | _ :: _ =>
                      decide (2 ≤ nd.orHeight) &&
                      checkAllEvasionsList builtNodes sortedKeys q nd.edges (nd.orHeight - 2) evs false) = true
                  at hNodeOk
                -- Completeness: every legal White evasion of `q` is in `evs`!
                have hEvsComp : ∀ m p', applyWhiteFutsuuEvasion q m = some p' → m ∈ evs := by
                  intro m p' hEv
                  have hIsSome : (applyWhiteFutsuuEvasion q m).isSome = true := by simp [hEv]
                  have hLegF := (applyWhiteFutsuuEvasion_isSome_iff q m).mp hIsSome
                  unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB at hLegF
                  rw [Bool.and_eq_true] at hLegF
                  exact gen_evasions_complete q.toPosAux hVE att hValAtt false m hLegF.2
                cases hEvs : evs with
                | nil =>
                    rw [hEvs] at hNodeOk
                    have hH1 : nd.orHeight = 1 := eq_of_beq hNodeOk
                    have hEq1 : h = 1 := hEqH.symm.trans hH1
                    subst hEq1
                    have hNoEv : ∀ m p', applyWhiteFutsuuEvasion q m ≠ some p' := by
                      intro m p' hEv
                      have hMem := hEvsComp m p' hEv
                      rw [hEvs] at hMem
                      cases hMem
                    exact StrategyForcesOr.step hVP.turnIsBlack hSig hChk
                      (StrategyForcesAnd.checkmate hVQ.turnIsWhite hNoEv)
                | cons ev0 evRest =>
                    rw [hEvs] at hNodeOk
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hNodeOk
                    rcases hNodeOk with ⟨hGe2, hAllOk⟩
                    have hNdH : nd.orHeight = h := hEqH
                    let hmax := nd.orHeight - 2
                    have hMaxEq : hmax = h - 2 := by dsimp [hmax]; omega
                    have hHDecomp : h = (hmax + 1) + 1 := by omega
                    rw [hHDecomp]
                    have hChildIH : ∀ (idx : Nat) (hIdx : idx < builtNodes.size),
                        (builtNodes[idx]'hIdx).orHeight ≤ hmax →
                        StrategyForcesOr (inducedStrategy builtNodes) (builtNodes[idx]'hIdx).pos
                          (builtNodes[idx]'hIdx).orHeight := by
                      intro idx hIdx hLeMax
                      exact ih (builtNodes[idx]'hIdx).orHeight (by omega) idx hIdx rfl
                    obtain ⟨hEachEv, hHitEv⟩ := checkAllEvasionsList_sound hAllOk
                    have hHitWitness : ∃ evStar ∈ (ev0 :: evRest),
                        checkSingleEvasionEdge builtNodes sortedKeys q nd.edges hmax evStar = some hmax := by
                      rcases hHitEv with hFalse | hEx
                      · contradiction
                      · exact hEx
                    rcases hHitWitness with ⟨evStar, _, hEdgeStar⟩
                    obtain ⟨pStar, hEvStarApp, _, hOrStar⟩ :=
                      checkSingleEvasionEdge_sound hKeysDef hChain hKeyMap hVQ hChildIH hEdgeStar
                    refine StrategyForcesOr.step hVP.turnIsBlack hSig hChk
                      (StrategyForcesAnd.evade evStar pStar hVQ.turnIsWhite ?_ hEvStarApp hOrStar)
                    intro m p' hEvM
                    have hMemM : m ∈ ev0 :: evRest := by rw [← hEvs]; exact hEvsComp m p' hEvM
                    obtain ⟨ch, hEdgeM⟩ := hEachEv m hMemM
                    obtain ⟨p1, hEvM1, hChLe, hOr1⟩ :=
                      checkSingleEvasionEdge_sound hKeysDef hChain hKeyMap hVQ hChildIH hEdgeM
                    rw [hEvM] at hEvM1
                    injection hEvM1 with hpEq
                    subst hpEq
                    exact StrategyForcesOrLe.mk hChLe hOr1
  intro i hi
  exact byHeight (builtNodes[i]'hi).orHeight i hi rfl

private theorem verifyPvOnCertB_sound
    {builtNodes : Array BuiltOrNode}
    (hDistinct : ∀ (i j : Nat) (hi : i < builtNodes.size) (hj : j < builtNodes.size),
      i ≠ j → (builtNodes[i]'hi).pos ≠ (builtNodes[j]'hj).pos)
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
        rw [hmEq]; exact inducedStrategy_at_node hDistinct curIdx hIdx
      cases hChk : applyBlackFutsuuCheck nd.pos m with
      | none => rw [hChk] at hCmOk; simp at hCmOk
      | some q =>
          rw [hChk] at hCmOk
          dsimp only at hCmOk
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
        rw [hmEq]; exact inducedStrategy_at_node hDistinct curIdx hIdx
      cases hFind : nd.edges.find? (fun e => e.1 == mEv) with
      | none => rw [hFind] at hStepOk; simp at hStepOk
      | some pair =>
          rw [hFind] at hStepOk
          rcases pair with ⟨_, target⟩
          cases target with
          | mate1 _ => simp at hStepOk
          | node nextIdx =>
              dsimp only at hStepOk
              by_cases hNext : nextIdx < builtNodes.size
              · simp only [hNext, ↓reduceDIte] at hStepOk
                cases hChk : applyBlackFutsuuCheck nd.pos mChk with
                | none => rw [hChk] at hStepOk; simp at hStepOk
                | some q =>
                    rw [hChk] at hStepOk
                    dsimp only at hStepOk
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
                        have hSub := verifyPvOnCertB_sound hDistinct hValidNodes rest nextIdx hNext hRestOk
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
        let keys := builtNodes.map (fun nd => posExactKey nd.pos)
        let tbl := buildSortedIndexTable keys
        let sortedKeys := tbl.1
        let perm := tbl.2.1
        let invPerm := tbl.2.2
        change (verifySortedIndexTableB keys sortedKeys perm invPerm &&
          ((builtNodes[0]'hNe).orHeight == pv.length) &&
          (List.range builtNodes.size).all (fun i =>
            if hi : i < builtNodes.size then
              checkOrNodeB builtNodes sortedKeys (builtNodes[i]'hi)
            else false) &&
          verifyPvOnCertB builtNodes 0 pv) = true at hBody
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hBody
        rcases hBody with ⟨⟨⟨hTableOk, hHeightEqB⟩, hNodesAll⟩, hPvOk⟩
        obtain ⟨_, hRoot0, hValidNodes⟩ := buildCertNodes_valid hValidRoot hBuild
        obtain ⟨hChain, hKeyMap, hKeyDistinct⟩ := verifySortedIndexTableB_sound hTableOk
        have hDistinct : ∀ (i j : Nat) (hi : i < builtNodes.size) (hj : j < builtNodes.size),
            i ≠ j → (builtNodes[i]'hi).pos ≠ (builtNodes[j]'hj).pos := by
          intro i j hi hj hNeIJ hEqPos
          have hiK : i < keys.size := by simp [keys, hi]
          have hjK : j < keys.size := by simp [keys, hj]
          have hKEq : keys[i]'hiK = keys[j]'hjK := by
            simp [keys, Array.getElem_map, hEqPos]
          exact hKeyDistinct i j hiK hjK hNeIJ hKEq
        have hCheckAll : ∀ (i : Nat) (hi : i < builtNodes.size),
            checkOrNodeB builtNodes sortedKeys (builtNodes[i]'hi) = true := by
          intro i hi
          have hRow := hNodesAll i hi
          simpa [hi] using hRow
        have hForcesAll := all_nodes_strategyForcesOr (keys := keys) (perm := perm)
          rfl hChain hKeyMap hDistinct hValidNodes hCheckAll
        let σ := inducedStrategy builtNodes
        have hForces0 : StrategyForcesOr σ (builtNodes[0]'hNe).pos (builtNodes[0]'hNe).orHeight :=
          hForcesAll 0 hNe
        have hHeightEq : (builtNodes[0]'hNe).orHeight = pv.length := eq_of_beq hHeightEqB
        rw [hRoot0, hHeightEq] at hForces0
        have hPlay0 : IsSigmaPlayout σ (builtNodes[0]'hNe).pos pv :=
          verifyPvOnCertB_sound hDistinct hValidNodes pv 0 hNe hPvOk
        rw [hRoot0] at hPlay0
        have hMateRoot : IsMateOr root :=
          (strategyForces_implies_isMate σ).1 pv.length root hForces0
        have hLongest : IsSigmaLongestPv root pv :=
          ⟨σ, pv.length, hForces0, hPlay0,
            fun pv' hPlay' => (strategyForces_playout_le σ).1 pv.length root hForces0 pv' hPlay'⟩
        obtain ⟨states, hValidPv, hNodup, hOdd⟩ := sigmaPlayout_validPv_and_nodup hForces0 hPlay0
        exact ⟨hValidRoot, hMateRoot, hLongest, states, hValidPv, hNodup, hOdd⟩
      · simp [hNe] at hBody

-- ============================================================================
-- 6. Axiom Verification Guard
-- ============================================================================

/-- info: 'Fmrs.Proofs.verifySigmaLongestCertB_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verifySigmaLongestCertB_sound

end Fmrs.Proofs
