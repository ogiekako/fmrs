import Fmrs.Basic

namespace Fmrs

inductive Cell where
  | empty
  | stone
  | piece (color : Color) (kind : Kind)
  deriving DecidableEq, Repr, Inhabited

namespace Cell

def isOccupied : Cell → Bool
  | .empty => false
  | _ => true

def isBlack : Cell → Bool
  | .piece .black _ => true
  | _ => false

def isWhite : Cell → Bool
  | .piece .white _ => true
  | _ => false

def isStone : Cell → Bool
  | .stone => true
  | _ => false

def kind? : Cell → Option Kind
  | .piece _ k => some k
  | _ => none

end Cell

-- Pure specification of Shogi piece geometry and legal check generation for Black.
namespace Spec

/-- Step vectors `(dc, dr)` for single-step movement of `(color, kind)`. -/
def stepDirs (c : Color) (k : Kind) : List (Int × Int) :=
  let fwd : Int := if c.isBlack then -1 else 1
  let back : Int := -fwd
  match k with
  | .pawn => [(0, fwd)]
  | .knight => [(-1, 2 * fwd), (1, 2 * fwd)]
  | .silver => [(-1, -1), (-1, 1), (0, fwd), (1, -1), (1, 1)]
  | .gold | .proPawn | .proLance | .proKnight | .proSilver =>
      [(-1, fwd), (-1, 0), (0, fwd), (0, back), (1, fwd), (1, 0)]
  | .king | .proBishop | .proRook =>
      [(-1, -1), (-1, 0), (-1, 1), (0, -1), (0, 1), (1, -1), (1, 0), (1, 1)]
  | .lance | .bishop | .rook => []

/-- Slide unit vectors `(dc, dr)` for ray movement of `(color, kind)`. -/
def slideDirs (c : Color) (k : Kind) : List (Int × Int) :=
  let fwd : Int := if c.isBlack then -1 else 1
  match k with
  | .lance => [(0, fwd)]
  | .bishop | .proBishop => [(-1, -1), (-1, 1), (1, -1), (1, 1)]
  | .rook | .proRook => [(-1, 0), (0, -1), (0, 1), (1, 0)]
  | _ => []

def sqAtInt? (c r : Int) : Option Square :=
  if hc : 0 ≤ c ∧ c < 9 then
    if hr : 0 ≤ r ∧ r < 9 then
      some (Square.mkColRow ⟨c.toNat, by omega⟩ ⟨r.toNat, by omega⟩)
    else none
  else none

/-- True iff all squares strictly between `src` and `src + dist * (dc, dr)` are `.empty`. -/
def clearRayAux (board : Square → Cell) (sc sr dc dr : Int) : Nat → Bool
  | 0 => true
  | 1 => true
  | n + 2 =>
      let i : Int := (n + 1 : Nat)
      match sqAtInt? (sc + i * dc) (sr + i * dr) with
      | some mid => (board mid == .empty) && clearRayAux board sc sr dc dr (n + 1)
      | none => false

/-- Pure coordinate definition: piece `(c, k)` at `src` attacks `dst` on `board`
    (ignoring what sits on `src` and `dst`, checking only intermediate blockers). -/
def attacks (board : Square → Cell) (c : Color) (k : Kind) (src dst : Square) : Bool :=
  let dc := dst.colInt - src.colInt
  let dr := dst.rowInt - src.rowInt
  let stepHit := (stepDirs c k).any (fun d => dc == d.1 && dr == d.2)
  let slideHit := (slideDirs c k).any (fun d =>
    (List.range 8).any (fun m =>
      let dist : Nat := m + 1
      let distI : Int := dist
      dc == distI * d.1 && dr == distI * d.2 &&
        clearRayAux board src.colInt src.rowInt d.1 d.2 dist))
  stepHit || slideHit

/-- True iff square `target` is attacked by at least one piece of `attackerColor` on `board`. -/
def isSquareAttackedBy (board : Square → Cell) (attackerColor : Color) (target : Square) : Bool :=
  Square.allSquares.any (fun sq =>
    match board sq with
    | .piece c k => (c == attackerColor) && attacks board c k sq target
    | _ => false)

/-- True iff any king of `kingColor` on `board` is attacked by `kingColor.opposite`. -/
def isKingAttacked (board : Square → Cell) (kingColor : Color) : Bool :=
  Square.allSquares.any (fun ksq =>
    (board ksq == .piece kingColor .king) &&
      isSquareAttackedBy board kingColor.opposite ksq)

def isBlackPromotableSq (sq : Square) : Bool :=
  sq.row.val < 3

def isBlackMovableDest (dst : Square) (k : Kind) : Bool :=
  match k with
  | .pawn | .lance => dst.row.val != 0
  | .knight => dst.row.val >= 2
  | _ => true

def colHasBlackPawn (board : Square → Cell) (col : Fin 9) : Bool :=
  (List.range 9).any (fun r =>
    if hr : r < 9 then
      board (Square.mkColRow col ⟨r, hr⟩) == .piece .black .pawn
    else false)

structure SpecPos where
  board : Square → Cell
  blackHand : Kind → Bool
  turn : Color := .black
  whiteHand : Kind → Bool := fun _ => false

/-- Apply a Black move on `SpecPos`, returning `some newBoard` iff the move itself is
    pseudo-legal (piece ownership, empty/enemy destination, ray clearance, promotion/dead-square
    rules, two-pawn rule). King safety and check delivery are checked on `newBoard`. -/
def applyBlackMove (p : SpecPos) (m : Movement) : Option (Square → Cell) :=
  match m with
  | .drop dst k =>
      if !k.isHandKind || !p.blackHand k then none
      else if p.board dst != .empty then none
      else if !isBlackMovableDest dst k then none
      else if k == .pawn && colHasBlackPawn p.board dst.col then none
      else
        some (fun sq => if sq == dst then .piece .black k else p.board sq)
  | .move src dst promote =>
      match p.board src with
      | .piece .black k =>
          let dstOk := match p.board dst with
            | .empty => true
            | .piece .white _ => true
            | _ => false
          if !dstOk then none
          else if !attacks p.board .black k src dst then none
          else if promote then
            match k.promote with
            | some pk =>
                if isBlackPromotableSq src || isBlackPromotableSq dst then
                  some (fun sq =>
                    if sq == dst then .piece .black pk
                    else if sq == src then .empty
                    else p.board sq)
                else none
            | none => none
          else
            if !isBlackMovableDest dst k then none
            else
              some (fun sq =>
                if sq == dst then .piece .black k
                else if sq == src then .empty
                else p.board sq)
      | _ => none

/-- Decidable ground-truth specification: `m` is a legal checking move for Black in `p`
    (pawn-drop mate is checked on White's reply per fmrs semantics). -/
def isLegalCheckB (p : SpecPos) (m : Movement) : Bool :=
  match applyBlackMove p m with
  | none => false
  | some board' =>
      isKingAttacked board' .white && !isKingAttacked board' .black

def IsLegalCheck (p : SpecPos) (m : Movement) : Prop :=
  isLegalCheckB p m = true

/-- Ground-truth hint validity for `HintedMovement`. -/
def ValidHints (p : SpecPos) : HintedMovement → Prop
  | .drop _ _ => True
  | .move src srcKind dst _ capKind =>
      p.board src = .piece .black srcKind ∧
      capKind = (p.board dst).kind?

/-- Well-formedness preconditions on a Black-to-move position entering normal check generation:
    1. Exactly one White king exists on the board.
    2. At most one Black king exists on the board.
    3. Only hand-eligible kinds can be present in `blackHand`.
    4. Neither White's king nor Black's king is currently in check
       (when Black's king is in check, `fmrs` delegates to `attack_preventing_movements`). -/
structure ValidBlackPos (p : SpecPos) : Prop where
  whiteKingExists : ∃ wk, p.board wk = .piece .white .king ∧
    ∀ sq, p.board sq = .piece .white .king → sq = wk
  blackKingUnique : ∀ sq1 sq2,
    p.board sq1 = .piece .black .king → p.board sq2 = .piece .black .king → sq1 = sq2
  handValid : ∀ k, p.blackHand k = true → k.isHandKind = true
  whiteNotInCheck : isKingAttacked p.board .white = false
  blackNotInCheck : isKingAttacked p.board .black = false

/-- Exhaustive executable reference enumerator over all possible `Movement`s. -/
def allCandidateMovements : List Movement :=
  let drops := Kind.handKinds.flatMap (fun k =>
    Square.allSquares.map (fun dst => Movement.drop dst k))
  let moves := Square.allSquares.flatMap (fun src =>
    Square.allSquares.flatMap (fun dst =>
      [Movement.move src dst false, Movement.move src dst true]))
  drops ++ moves

def allLegalChecks (p : SpecPos) : List Movement :=
  allCandidateMovements.filter (isLegalCheckB p)

theorem mem_allCandidateMovements_of_isLegalCheck {p : SpecPos} {m : Movement}
    (h : IsLegalCheck p m) : m ∈ allCandidateMovements := by
  unfold allCandidateMovements
  rw [List.mem_append]
  cases m with
  | drop pos kind =>
      left
      rw [List.mem_flatMap]
      have hHand : kind.isHandKind = true := by
        unfold IsLegalCheck isLegalCheckB applyBlackMove at h
        cases hk : kind.isHandKind
        · simp [hk] at h
        · rfl
      refine ⟨kind, (Kind.mem_handKinds_iff kind).mpr hHand, ?_⟩
      rw [List.mem_map]
      exact ⟨pos, Square.mem_allSquares pos, rfl⟩
  | move src dst prom =>
      right
      rw [List.mem_flatMap]
      refine ⟨src, Square.mem_allSquares src, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨dst, Square.mem_allSquares dst, ?_⟩
      cases prom <;> simp

theorem mem_allLegalChecks_iff (p : SpecPos) (m : Movement) :
    m ∈ allLegalChecks p ↔ IsLegalCheck p m := by
  unfold allLegalChecks
  rw [List.mem_filter]
  constructor
  · intro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨mem_allCandidateMovements_of_isLegalCheck h, h⟩

-- ============================================================================
-- Color-Generic Turn Move & Check Evasion Specification
-- ============================================================================

def isPromotableSq (c : Color) (sq : Square) : Bool :=
  if c.isBlack then sq.row.val < 3 else sq.row.val ≥ 6

def isMovableDest (c : Color) (dst : Square) (k : Kind) : Bool :=
  if c.isBlack then
    isBlackMovableDest dst k
  else
    match k with
    | .pawn | .lance => dst.row.val != 8
    | .knight => dst.row.val ≤ 6
    | _ => true

def colHasPawn (board : Square → Cell) (c : Color) (col : Fin 9) : Bool :=
  (List.range 9).any (fun r =>
    if hr : r < 9 then
      board (Square.mkColRow col ⟨r, hr⟩) == .piece c .pawn
    else false)

def hasHand (p : SpecPos) (c : Color) (k : Kind) : Bool :=
  if c.isBlack then p.blackHand k else p.whiteHand k

/-- Apply a move for `p.turn` on `SpecPos`, returning `some newBoard` iff pseudo-legal. -/
def applyTurnMove (p : SpecPos) (m : Movement) : Option (Square → Cell) :=
  let turn := p.turn
  let opp := turn.opposite
  match m with
  | .drop dst k =>
      if !k.isHandKind || !hasHand p turn k then none
      else if p.board dst != .empty then none
      else if !isMovableDest turn dst k then none
      else if k == .pawn && colHasPawn p.board turn dst.col then none
      else
        some (fun sq => if sq == dst then .piece turn k else p.board sq)
  | .move src dst promote =>
      match p.board src with
      | .piece c k =>
          if c != turn then none
          else
            let dstOk := match p.board dst with
              | .empty => true
              | .piece cd _ => cd == opp
              | .stone => false
            if !dstOk then none
            else if !attacks p.board turn k src dst then none
            else if promote then
              match k.promote with
              | some pk =>
                  if isPromotableSq turn src || isPromotableSq turn dst then
                    some (fun sq =>
                      if sq == dst then .piece turn pk
                      else if sq == src then .empty
                      else p.board sq)
                  else none
              | none => none
            else
              if !isMovableDest turn dst k then none
              else
                some (fun sq =>
                  if sq == dst then .piece turn k
                  else if sq == src then .empty
                  else p.board sq)
      | _ => none

/-- Decidable ground-truth specification for check evasion (and counter-check evasion when
    `shouldReturnCheck = true`). -/
def isLegalEvasionB (p : SpecPos) (shouldReturnCheck : Bool) (m : Movement) : Bool :=
  match applyTurnMove p m with
  | none => false
  | some board' =>
      !isKingAttacked board' p.turn &&
      (!shouldReturnCheck || isKingAttacked board' p.turn.opposite)

def IsLegalEvasion (p : SpecPos) (shouldReturnCheck : Bool) (m : Movement) : Prop :=
  isLegalEvasionB p shouldReturnCheck m = true

/-- Ground-truth hint validity for `HintedMovement` on `p.turn`. -/
def ValidTurnHints (p : SpecPos) : HintedMovement → Prop
  | .drop _ _ => True
  | .move src srcKind dst _ capKind =>
      p.board src = .piece p.turn srcKind ∧
      capKind = (p.board dst).kind?

/-- Well-formedness preconditions on a position entering check evasion (`attack_prevent`):
    1. Exactly one king of `p.turn` exists on the board.
    2. At most one king of `p.turn.opposite` exists on the board.
    3. Only hand-eligible kinds can be held in hand.
    4. `p.turn`'s king IS currently in check (`isKingAttacked p.board p.turn = true`).
    5. `p.turn.opposite`'s king is NOT currently in check (`isKingAttacked p.board p.turn.opposite = false`). -/
structure ValidEvasionPos (p : SpecPos) : Prop where
  turnKingExists : ∃ tk, p.board tk = .piece p.turn .king ∧
    ∀ sq, p.board sq = .piece p.turn .king → sq = tk
  oppKingUnique : ∀ sq1 sq2,
    p.board sq1 = .piece p.turn.opposite .king →
    p.board sq2 = .piece p.turn.opposite .king → sq1 = sq2
  handValid : ∀ c k, hasHand p c k = true → k.isHandKind = true
  turnInCheck : isKingAttacked p.board p.turn = true
  oppNotInCheck : isKingAttacked p.board p.turn.opposite = false

def allLegalEvasions (p : SpecPos) (shouldReturnCheck : Bool) : List Movement :=
  allCandidateMovements.filter (isLegalEvasionB p shouldReturnCheck)

end Spec
end Fmrs
