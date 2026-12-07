import Fmrs.Spec
import Fmrs.Primitives

namespace Fmrs.FutsuuSpec

/-!
# Ground-Truth Formal Specification of Ordinary Tsume Shogi (`FutsuuSpec.lean`)

Defines the exact game-theoretic semantics of ordinary tsume shogi (`普通詰将棋`):
1. `FutsuuPos`: full position state with exact piece counts in both hands (`MKey`),
   board configuration (`Square → Cell`), and side to move (`Color`).
2. `SameTotalPieces`: conservation of the 7 base piece kinds across board + both hands.
3. `isUchifuzumeB`: pawn-drop checkmate prohibition (`打ち歩詰め`).
4. `applyBlackFutsuuCheck` and `applyWhiteFutsuuEvasion`: exact legal transitions
   updating board and both hands.
5. `IsMateOr` / `IsMateAnd`: mutual inductive forced-checkmate relation (finite forced mate
   under continuous check; perpetual check has no finite proof tree and is therefore `¬IsMateOr`;
   all legal defender evasions including futile interpositions are universally quantified).
6. `coinductive_nomate_principle`: general coinductive disproof / cycle-closure soundness principle.
-/

/-- Full ordinary-tsume position with exact hand counts for both sides. -/
structure FutsuuPos where
  board : Square → Cell
  blackHand : MKey
  whiteHand : MKey
  turn : Color := .black

namespace FutsuuPos

/-- Project exact hand counts to presence booleans (`Spec.SpecPos`) for move legality. -/
def toSpecPos (p : FutsuuPos) : Spec.SpecPos :=
  { board := p.board
    blackHand := fun k => decide (p.blackHand.kindCount k > 0)
    turn := p.turn
    whiteHand := fun k => decide (p.whiteHand.kindCount k > 0) }

/-- Wrap as `PositionAux` read-only view. -/
def toPosAux (p : FutsuuPos) : PositionAux :=
  ⟨p.toSpecPos⟩

@[simp] theorem toSpecPos_board (p : FutsuuPos) : p.toSpecPos.board = p.board := rfl
@[simp] theorem toSpecPos_turn (p : FutsuuPos) : p.toSpecPos.turn = p.turn := rfl

theorem toSpecPos_handValid (p : FutsuuPos) :
    ∀ c k, Spec.hasHand p.toSpecPos c k = true → k.isHandKind = true := by
  intro c k h
  unfold Spec.hasHand toSpecPos at h
  cases c <;> dsimp only [Color.isBlack] at h
  · simp only [↓reduceIte, decide_eq_true_eq] at h
    cases hk : k.isHandKind
    · rw [MKey.kindCount_non_hand hk] at h; omega
    · rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
    cases hk : k.isHandKind
    · rw [MKey.kindCount_non_hand hk] at h; omega
    · rfl

end FutsuuPos

/-- Well-formed Black-to-move (OR) node in ordinary tsume (allows Black's own king to be
    in counter-check `逆王手`, matching `ValidAnyBlackPos`). -/
structure ValidFutsuuBlackPos (p : FutsuuPos) : Prop where
  turnIsBlack : p.turn = .black
  whiteKingExists : ∃ wk, p.board wk = .piece .white .king ∧
    ∀ sq, p.board sq = .piece .white .king → sq = wk
  blackKingUnique : ∀ sq1 sq2,
    p.board sq1 = .piece .black .king → p.board sq2 = .piece .black .king → sq1 = sq2
  whiteNotInCheck : Spec.isKingAttacked p.board .white = false

/-- Well-formed White-to-move (AND) node in ordinary tsume (White's king is in check,
    Black's king is safe). -/
structure ValidFutsuuWhitePos (q : FutsuuPos) : Prop where
  turnIsWhite : q.turn = .white
  whiteKingExists : ∃ wk, q.board wk = .piece .white .king ∧
    ∀ sq, q.board sq = .piece .white .king → sq = wk
  blackKingUnique : ∀ sq1 sq2,
    q.board sq1 = .piece .black .king → q.board sq2 = .piece .black .king → sq1 = sq2
  whiteInCheck : Spec.isKingAttacked q.board .white = true
  blackNotInCheck : Spec.isKingAttacked q.board .black = false

theorem validFutsuuWhitePos_toValidEvasionPos {q : FutsuuPos}
    (hValid : ValidFutsuuWhitePos q) : Spec.ValidEvasionPos q.toSpecPos := {
  turnKingExists := by
    rw [FutsuuPos.toSpecPos_turn, hValid.turnIsWhite]
    exact hValid.whiteKingExists
  oppKingUnique := by
    rw [FutsuuPos.toSpecPos_turn, hValid.turnIsWhite]
    exact hValid.blackKingUnique
  handValid := q.toSpecPos_handValid
  turnInCheck := by
    rw [FutsuuPos.toSpecPos_turn, hValid.turnIsWhite]
    exact hValid.whiteInCheck
  oppNotInCheck := by
    rw [FutsuuPos.toSpecPos_turn, hValid.turnIsWhite]
    exact hValid.blackNotInCheck
}

-- ============================================================================
-- Piece Conservation (`SameTotalPieces`) & Same-Board Hand Sum Identity
-- ============================================================================

/-- Number of pieces on `board` whose unpromoted base kind equals `k`. -/
def boardBaseCount (board : Square → Cell) (k : Kind) : Nat :=
  (Square.allSquares.filter (fun sq =>
    match board sq with
    | .piece _ pk => pk.maybe_unpromote == k
    | _ => false)).length

/-- Total count of base kind `k` across board and both hands. -/
def totalKindCount (p : FutsuuPos) (k : Kind) : Nat :=
  boardBaseCount p.board k + p.blackHand.kindCount k + p.whiteHand.kindCount k

/-- Two positions share the exact same total count of each hand-eligible piece kind. -/
def SameTotalPieces (p q : FutsuuPos) : Prop :=
  ∀ k : Kind, k.isHandKind = true → totalKindCount p k = totalKindCount q k

theorem sameTotalPieces_refl (p : FutsuuPos) : SameTotalPieces p p := by
  intro _ _; rfl

theorem sameTotalPieces_symm {p q : FutsuuPos} (h : SameTotalPieces p q) :
    SameTotalPieces q p := by
  intro k hk; exact (h k hk).symm

theorem sameTotalPieces_trans {p q r : FutsuuPos}
    (h1 : SameTotalPieces p q) (h2 : SameTotalPieces q r) : SameTotalPieces p r := by
  intro k hk; exact (h1 k hk).trans (h2 k hk)

/-- Fundamental Same-Board Hand Conservation Identity:
    Whenever `p` and `q` have the same `board` and `SameTotalPieces p q`,
    the sum of Black and White hand counts for every kind `k` is identical! -/
theorem sameBoard_hand_sum_eq {p q : FutsuuPos}
    (hBoard : p.board = q.board)
    (hTot : SameTotalPieces p q)
    (k : Kind) :
    p.blackHand.kindCount k + p.whiteHand.kindCount k =
      q.blackHand.kindCount k + q.whiteHand.kindCount k := by
  cases hk : k.isHandKind
  · simp [MKey.kindCount_non_hand hk]
  · have hEq := hTot k hk
    unfold totalKindCount at hEq
    rw [hBoard] at hEq
    omega

-- ============================================================================
-- Pawn-Drop Checkmate (`打ち歩詰め`) & Exact State Transitions
-- ============================================================================

/-- `SpecPos` immediately after Black drops a pawn on `dst` (for White's evasion check). -/
def afterPawnDropSpec (p : FutsuuPos) (dst : Square) : Spec.SpecPos :=
  { board := fun sq => if sq == dst then .piece .black .pawn else p.board sq
    blackHand := fun k => decide ((p.blackHand.decKind .pawn).kindCount k > 0)
    turn := .white
    whiteHand := fun k => decide (p.whiteHand.kindCount k > 0) }

/-- Ground-truth `打ち歩詰め` predicate: `m` is a pawn drop leaving White with zero legal evasions. -/
def isUchifuzumeB (p : FutsuuPos) (m : Movement) : Bool :=
  match m with
  | .drop dst .pawn => (Spec.allLegalEvasions (afterPawnDropSpec p dst) false).isEmpty
  | _ => false

/-- Decidable legality of a Black check move in ordinary tsume:
    must be a legal check in `Spec.isLegalCheckB` AND not `打ち歩詰め`. -/
def isLegalFutsuuCheckB (p : FutsuuPos) (m : Movement) : Bool :=
  (p.turn == .black) && Spec.isLegalCheckB p.toSpecPos m && !isUchifuzumeB p m

def IsLegalFutsuuCheck (p : FutsuuPos) (m : Movement) : Prop :=
  isLegalFutsuuCheckB p m = true

/-- Exact hand update when `mover` executes `m` on `board`. -/
def updateHandsOnMove (mover : Color) (blackHand whiteHand : MKey)
    (board : Square → Cell) (m : Movement) : MKey × MKey :=
  match m with
  | .drop _ k =>
      if mover.isBlack then (blackHand.decKind k, whiteHand)
      else (blackHand, whiteHand.decKind k)
  | .move _ dst _ =>
      match board dst with
      | .piece _ ck =>
          let baseK := ck.maybe_unpromote
          if mover.isBlack then (blackHand.incKind baseK, whiteHand)
          else (blackHand, whiteHand.incKind baseK)
      | _ => (blackHand, whiteHand)

/-- Execute a legal Black check in ordinary tsume, returning the resulting White-to-move `FutsuuPos`. -/
def applyBlackFutsuuCheck (p : FutsuuPos) (m : Movement) : Option FutsuuPos :=
  if isLegalFutsuuCheckB p m then
    match Spec.applyBlackMove p.toSpecPos m with
    | none => none
    | some board' =>
        let (bh', wh') := updateHandsOnMove .black p.blackHand p.whiteHand p.board m
        some { board := board', blackHand := bh', whiteHand := wh', turn := .white }
  else none

/-- Decidable legality of a White evasion move in ordinary tsume (`shouldReturnCheck = false`). -/
def isLegalFutsuuEvasionB (q : FutsuuPos) (m : Movement) : Bool :=
  (q.turn == .white) && Spec.isLegalEvasionB q.toSpecPos false m

def IsLegalFutsuuEvasion (q : FutsuuPos) (m : Movement) : Prop :=
  isLegalFutsuuEvasionB q m = true

/-- Execute a legal White evasion in ordinary tsume, returning the resulting Black-to-move `FutsuuPos`. -/
def applyWhiteFutsuuEvasion (q : FutsuuPos) (m : Movement) : Option FutsuuPos :=
  if isLegalFutsuuEvasionB q m then
    match Spec.applyTurnMove q.toSpecPos m with
    | none => none
    | some board' =>
        let (bh', wh') := updateHandsOnMove .white q.blackHand q.whiteHand q.board m
        some { board := board', blackHand := bh', whiteHand := wh', turn := .black }
  else none

theorem applyBlackFutsuuCheck_isSome_iff (p : FutsuuPos) (m : Movement) :
    (applyBlackFutsuuCheck p m).isSome = true ↔ IsLegalFutsuuCheck p m := by
  unfold applyBlackFutsuuCheck IsLegalFutsuuCheck isLegalFutsuuCheckB Spec.isLegalCheckB
  cases hTurn : (p.turn == .black) <;> simp
  cases hApp : Spec.applyBlackMove p.toSpecPos m <;> simp

theorem applyWhiteFutsuuEvasion_isSome_iff (q : FutsuuPos) (m : Movement) :
    (applyWhiteFutsuuEvasion q m).isSome = true ↔ IsLegalFutsuuEvasion q m := by
  unfold applyWhiteFutsuuEvasion IsLegalFutsuuEvasion isLegalFutsuuEvasionB Spec.isLegalEvasionB
  cases hTurn : (q.turn == .white) <;> simp
  cases hApp : Spec.applyTurnMove q.toSpecPos m <;> simp
  rename_i board'
  cases Spec.isKingAttacked board' q.turn <;> simp

-- ============================================================================
-- Game-Theoretic Forced Checkmate (`IsMateOr` / `IsMateAnd`) & Coinduction
-- ============================================================================

mutual
  /-- Attacker (Black) has a finite forced checkmate from OR-node `p`. -/
  inductive IsMateOr : FutsuuPos → Prop where
    | step {p : FutsuuPos} (m : Movement) (q : FutsuuPos) :
        applyBlackFutsuuCheck p m = some q →
        IsMateAnd q →
        IsMateOr p

  /-- Defender (White) is mated on EVERY legal evasion from AND-node `q`
      (base case: immediate checkmate when no `m` has `applyWhiteFutsuuEvasion q m = some p'`). -/
  inductive IsMateAnd : FutsuuPos → Prop where
    | step {q : FutsuuPos} :
        (∀ m : Movement, ∀ p' : FutsuuPos,
          applyWhiteFutsuuEvasion q m = some p' → IsMateOr p') →
        IsMateAnd q
end

theorem isMateOr_iff (p : FutsuuPos) :
    IsMateOr p ↔ ∃ m q, applyBlackFutsuuCheck p m = some q ∧ IsMateAnd q := by
  constructor
  · rintro ⟨m, q, h1, h2⟩; exact ⟨m, q, h1, h2⟩
  · rintro ⟨m, q, h1, h2⟩; exact IsMateOr.step m q h1 h2

theorem isMateAnd_iff (q : FutsuuPos) :
    IsMateAnd q ↔ ∀ m p', applyWhiteFutsuuEvasion q m = some p' → IsMateOr p' := by
  constructor
  · rintro ⟨h⟩; exact h
  · intro h; exact IsMateAnd.step h

/-- **General Coinductive Disproof Principle**:
    Any pair of invariants `(BadOr, BadAnd)` closed under:
    - every legal check from `BadOr` lands in `BadAnd`, and
    - every `BadAnd` position has at least one legal evasion landing in `BadOr`
    is disjoint from `IsMateOr` and `IsMateAnd` (handling arbitrary transpositions,
    dominance relations, and perpetual-check cycles). -/
theorem coinductive_nomate_principle
    (BadOr BadAnd : FutsuuPos → Prop)
    (hOr : ∀ p, BadOr p → ∀ m q, applyBlackFutsuuCheck p m = some q → BadAnd q)
    (hAnd : ∀ q, BadAnd q → ∃ m p', applyWhiteFutsuuEvasion q m = some p' ∧ BadOr p') :
    (∀ p, IsMateOr p → ¬ BadOr p) ∧ (∀ q, IsMateAnd q → ¬ BadAnd q) := by
  have stepOr : ∀ {p : FutsuuPos} (m : Movement) (q : FutsuuPos),
      applyBlackFutsuuCheck p m = some q → IsMateAnd q → ¬ BadAnd q → ¬ BadOr p := by
    intro p m q hChk _ ihAnd hBadP
    exact ihAnd (hOr p hBadP m q hChk)
  have stepAnd : ∀ {q : FutsuuPos},
      (∀ m p', applyWhiteFutsuuEvasion q m = some p' → IsMateOr p') →
      (∀ m p', applyWhiteFutsuuEvasion q m = some p' → ¬ BadOr p') →
      ¬ BadAnd q := by
    intro q _ ihOr hBadQ
    rcases hAnd q hBadQ with ⟨m, p', hEv, hBadP'⟩
    exact ihOr m p' hEv hBadP'
  exact ⟨fun p hM => @IsMateOr.rec (fun x _ => ¬ BadOr x) (fun y _ => ¬ BadAnd y) stepOr stepAnd p hM,
         fun q hM => @IsMateAnd.rec (fun x _ => ¬ BadOr x) (fun y _ => ¬ BadAnd y) stepOr stepAnd q hM⟩

-- ============================================================================
-- Principal Variation (`pv`) Trajectory & Checkmate Specification
-- ============================================================================

/-- Single-ply legal step in ordinary tsume according to `cur.turn`:
    at Black's turn applies `applyBlackFutsuuCheck`, and at White's turn applies
    `applyWhiteFutsuuEvasion`. -/
def applyFutsuuStep (cur : FutsuuPos) (m : Movement) : Option FutsuuPos :=
  if cur.turn.isBlack then applyBlackFutsuuCheck cur m
  else applyWhiteFutsuuEvasion cur m

/-- Execute a move sequence `pv` from `cur`, returning all `pv.length + 1` visited
    full `FutsuuPos` states `[s_0, s_1, ..., s_k]` iff every step is legal. -/
def pvStatesFrom (cur : FutsuuPos) : List Movement → Option (List FutsuuPos)
  | [] => some [cur]
  | m :: rest =>
      match applyFutsuuStep cur m with
      | none => none
      | some nxt =>
          match pvStatesFrom nxt rest with
          | none => none
          | some tail => some (cur :: tail)

/-- Decidable checkmate check on a White-to-move `FutsuuPos`. -/
def isCheckmateWhitePosB (q : FutsuuPos) : Bool :=
  (q.turn == .white) && (Spec.allLegalEvasions q.toSpecPos false).isEmpty

/-- Ground-truth specification of a valid checkmating output procedure `pv` from `root`:
    1. `root` is Black to move (`root.turn = .black`),
    2. Every move in `pv` is a legal check (even plies) or legal evasion (odd plies),
       producing the full visited state list `states` (`states.length = pv.length + 1`),
    3. The final reached position `lastPos` is White to move and has zero legal evasions
       (checkmate). -/
def IsValidCheckmatingPv (root : FutsuuPos) (pv : List Movement) (states : List FutsuuPos) : Prop :=
  root.turn = .black ∧
  pvStatesFrom root pv = some states ∧
  ∃ lastPos, states.getLast? = some lastPos ∧
    lastPos.turn = .white ∧
    (∀ m p', applyWhiteFutsuuEvasion lastPos m ≠ some p')

-- ============================================================================
-- Attacker Strategy (`σ`) & `σ`-Longest Principal Variation Specification
-- ============================================================================

/-- An attacker strategy maps each Black-to-move position to at most one chosen check move. -/
abbrev AttackerStrategy := FutsuuPos → Option Movement

/-- A playout `pv` from `pos` under attacker strategy `σ`:
    - At every Black turn (OR node), Black plays the unique move prescribed by `σ pos = some m`.
    - At every White turn (AND node), White may play ANY legal evasion (`applyWhiteFutsuuEvasion`),
      with no `無駄合` restriction.
    - The playout terminates when White has zero legal evasions (checkmate). -/
inductive IsSigmaPlayout (σ : AttackerStrategy) : FutsuuPos → List Movement → Prop where
  | checkmate {q : FutsuuPos} :
      q.turn = .white →
      (∀ m p', applyWhiteFutsuuEvasion q m ≠ some p') →
      IsSigmaPlayout σ q []
  | orStep {p q : FutsuuPos} {m : Movement} {rest : List Movement} :
      p.turn = .black →
      σ p = some m →
      applyBlackFutsuuCheck p m = some q →
      IsSigmaPlayout σ q rest →
      IsSigmaPlayout σ p (m :: rest)
  | andStep {q p' : FutsuuPos} {m : Movement} {rest : List Movement} :
      q.turn = .white →
      applyWhiteFutsuuEvasion q m = some p' →
      IsSigmaPlayout σ p' rest →
      IsSigmaPlayout σ q (m :: rest)

mutual
  /-- Strategy `σ` forces checkmate from OR position `p` with exact worst-case defender resistance
      `h` plies (`h = hq + 1`). -/
  inductive StrategyForcesOr (σ : AttackerStrategy) : FutsuuPos → Nat → Prop where
    | step {p q : FutsuuPos} {m : Movement} {hq : Nat} :
        p.turn = .black →
        σ p = some m →
        applyBlackFutsuuCheck p m = some q →
        StrategyForcesAnd σ q hq →
        StrategyForcesOr σ p (hq + 1)

  /-- Strategy `σ` forces checkmate from OR position `p` with worst-case resistance `≤ hmax`. -/
  inductive StrategyForcesOrLe (σ : AttackerStrategy) : FutsuuPos → Nat → Prop where
    | mk {p : FutsuuPos} {h hmax : Nat} :
        h ≤ hmax →
        StrategyForcesOr σ p h →
        StrategyForcesOrLe σ p hmax

  /-- Strategy `σ` forces checkmate from AND position `q` against ALL legal White evasions
      (with zero `無駄合` exclusion) with exact worst-case defender resistance `h` plies:
      - `0` when `q` is immediate checkmate,
      - `hmax + 1` when every legal evasion lands in `StrategyForcesOrLe σ p' hmax`
        and at least one legal evasion `(mStar, pStar)` achieves exact height `hmax`. -/
  inductive StrategyForcesAnd (σ : AttackerStrategy) : FutsuuPos → Nat → Prop where
    | checkmate {q : FutsuuPos} :
        q.turn = .white →
        (∀ m p', applyWhiteFutsuuEvasion q m ≠ some p') →
        StrategyForcesAnd σ q 0
    | evade {q : FutsuuPos} {hmax : Nat} (mStar : Movement) (pStar : FutsuuPos) :
        q.turn = .white →
        (∀ m p', applyWhiteFutsuuEvasion q m = some p' → StrategyForcesOrLe σ p' hmax) →
        applyWhiteFutsuuEvasion q mStar = some pStar →
        StrategyForcesOr σ pStar hmax →
        StrategyForcesAnd σ q (hmax + 1)
end

/-- `pv` is a `σ`-longest checkmating procedure from `root`:
    there exists a complete forced-checkmate attacker strategy `σ` from `root` such that
    `pv` is a valid playout of `σ` and no legal defender playout against `σ` exceeds `pv.length`. -/
def IsSigmaLongestPv (root : FutsuuPos) (pv : List Movement) : Prop :=
  ∃ (σ : AttackerStrategy) (H : Nat),
    StrategyForcesOr σ root H ∧
    IsSigmaPlayout σ root pv ∧
    (∀ pv', IsSigmaPlayout σ root pv' → pv'.length ≤ pv.length)

end Fmrs.FutsuuSpec
