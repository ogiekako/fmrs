import Fmrs.Spec
import Fmrs.BitBoard

namespace Fmrs

/-- Layer 1 primitives corresponding 1-to-1 to `fmrs_core` bitboard/position queries
    whose Rust implementations are exhaustively verified in `exhaustive_primitive_tests.rs`. -/

def occBoard (occ : BitBoard) : Square → Cell :=
  fun sq => if occ.contains sq then .stone else .empty

theorem clearRayAux_congr {b1 b2 : Square → Cell}
    (h : ∀ sq, (b1 sq == .empty) = (b2 sq == .empty))
    (sc sr dc dr : Int) (dist : Nat) :
    Spec.clearRayAux b1 sc sr dc dr dist = Spec.clearRayAux b2 sc sr dc dr dist := by
  induction dist with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => rfl
      | succ m =>
          simp only [Spec.clearRayAux]
          cases Spec.sqAtInt? (sc + ↑(m + 1) * dc) (sr + ↑(m + 1) * dr) with
          | none => rfl
          | some mid =>
              dsimp only
              rw [h mid, ih]

theorem attacks_congr {b1 b2 : Square → Cell}
    (h : ∀ sq, (b1 sq == .empty) = (b2 sq == .empty))
    (c : Color) (k : Kind) (src dst : Square) :
    Spec.attacks b1 c k src dst = Spec.attacks b2 c k src dst := by
  unfold Spec.attacks
  dsimp only
  congr 1
  apply List.any_congr rfl
  intro d
  apply List.any_congr rfl
  intro m
  rw [clearRayAux_congr h]

def power (c : Color) (sq : Square) (k : Kind) : BitBoard :=
  BitBoard.buildFromPred (fun dst => Spec.attacks (fun _ => .empty) c k sq dst)

def pawn_power (c : Color) (sq : Square) : BitBoard := power c sq .pawn
def knight_power (c : Color) (sq : Square) : BitBoard := power c sq .knight
def silver_power (c : Color) (sq : Square) : BitBoard := power c sq .silver
def gold_power (c : Color) (sq : Square) : BitBoard := power c sq .gold
def king_power (sq : Square) : BitBoard := power .black sq .king
def lance_power (c : Color) (sq : Square) : BitBoard := power c sq .lance
def bishop_power (sq : Square) : BitBoard := power .black sq .bishop
def rook_power (sq : Square) : BitBoard := power .black sq .rook

def lion_king_power (sq : Square) : BitBoard :=
  BitBoard.buildFromPred (fun dst =>
    let dc := (dst.colInt - sq.colInt).natAbs
    let dr := (dst.rowInt - sq.rowInt).natAbs
    let cheb := Nat.max dc dr
    1 ≤ cheb && cheb ≤ 2)

def king_then_king_or_night_power (c : Color) (sq : Square) : BitBoard :=
  (king_power sq).foldSquares BitBoard.EMPTY (fun acc s1 =>
    (acc ||| king_power s1) ||| knight_power c s1)

def king_zone_lance_power (c : Color) (sq : Square) : BitBoard :=
  (king_power sq).foldSquares BitBoard.EMPTY (fun acc s1 =>
    acc ||| lance_power c s1)

def king_zone_bishop_power (sq : Square) : BitBoard :=
  (king_power sq).foldSquares BitBoard.EMPTY (fun acc s1 =>
    acc ||| bishop_power s1)

def king_zone_rook_power (sq : Square) : BitBoard :=
  (king_power sq).foldSquares BitBoard.EMPTY (fun acc s1 =>
    acc ||| rook_power s1)

def ortho_step_power (sq : Square) : BitBoard :=
  (king_power sq).andNot (bishop_power sq)

def diag_step_power (sq : Square) : BitBoard :=
  (king_power sq).andNot (rook_power sq)

def pawn_step_bb (c : Color) (bb : BitBoard) : BitBoard :=
  bb.foldSquares BitBoard.EMPTY (fun acc s => acc ||| pawn_power c s)

def pawn_advance_sq (c : Color) (src : Square) : Square :=
  if c.isBlack then
    if h : src.row.val > 0 then
      ⟨src.val - 1, by omega⟩
    else
      src
  else
    if h : src.row.val < 8 then
      have hlt : src.val + 1 < 81 := by
        have hr : src.val % 9 < 8 := h
        have hc : src.val < 81 := src.isLt
        omega
      ⟨src.val + 1, hlt⟩
    else
      src

def knight_step_bb (c : Color) (bb : BitBoard) : BitBoard :=
  bb.foldSquares BitBoard.EMPTY (fun acc s => acc ||| knight_power c s)

def silver_step_bb (c : Color) (bb : BitBoard) : BitBoard :=
  bb.foldSquares BitBoard.EMPTY (fun acc s => acc ||| silver_power c s)

def gold_step_bb (c : Color) (bb : BitBoard) : BitBoard :=
  bb.foldSquares BitBoard.EMPTY (fun acc s => acc ||| gold_power c s)

def king_step_bb (bb : BitBoard) : BitBoard :=
  bb.foldSquares BitBoard.EMPTY (fun acc s => acc ||| king_power s)

def BitBoard.colMaskBb (bb : BitBoard) : BitBoard :=
  BitBoard.buildFromPred (fun dst => bb.toList.any (fun s => s.col == dst.col))

def betweenPred (a b sq : Square) : Bool :=
  let dc := b.colInt - a.colInt
  let dr := b.rowInt - a.rowInt
  if a == b then false
  else if !(dc == 0 || dr == 0 || dc.natAbs == dr.natAbs) then false
  else
    let sc := if dc > 0 then (1 : Int) else if dc < 0 then -1 else 0
    let sr := if dr > 0 then (1 : Int) else if dr < 0 then -1 else 0
    let steps := Nat.max dc.natAbs dr.natAbs
    (List.range 8).any (fun m =>
      let k := m + 1
      k < steps &&
        sq.colInt == a.colInt + (k : Int) * sc &&
        sq.rowInt == a.rowInt + (k : Int) * sr)

def rook_between (a b : Square) : BitBoard :=
  BitBoard.buildFromPred (fun sq =>
    (a.col == b.col || a.row == b.row) && betweenPred a b sq)

def bishop_between (a b : Square) : BitBoard :=
  BitBoard.buildFromPred (fun sq =>
    let dc := (b.colInt - a.colInt).natAbs
    let dr := (b.rowInt - a.rowInt).natAbs
    (a != b) && (dc == dr) && betweenPred a b sq)

def ordered_between (a b : Square) : List Square :=
  let dc := b.colInt - a.colInt
  let dr := b.rowInt - a.rowInt
  if a == b then []
  else if !(dc == 0 || dr == 0 || dc.natAbs == dr.natAbs) then []
  else
    let sc := if dc > 0 then (1 : Int) else if dc < 0 then -1 else 0
    let sr := if dr > 0 then (1 : Int) else if dr < 0 then -1 else 0
    let steps := Nat.max dc.natAbs dr.natAbs
    (List.range 8).filterMap (fun m =>
      let k := m + 1
      if k < steps then
        Spec.sqAtInt? (a.colInt + (k : Int) * sc) (a.rowInt + (k : Int) * sr)
      else none)

def lance_reachable (occ : BitBoard) (c : Color) (sq : Square) : BitBoard :=
  BitBoard.buildFromPred (fun dst => Spec.attacks (occBoard occ) c .lance sq dst)

def bishop_reachable (occ : BitBoard) (sq : Square) : BitBoard :=
  BitBoard.buildFromPred (fun dst => Spec.attacks (occBoard occ) .black .bishop sq dst)

def pro_bishop_reachable (occ : BitBoard) (sq : Square) : BitBoard :=
  BitBoard.buildFromPred (fun dst => Spec.attacks (occBoard occ) .black .proBishop sq dst)

def rook_reachable (occ : BitBoard) (sq : Square) : BitBoard :=
  BitBoard.buildFromPred (fun dst => Spec.attacks (occBoard occ) .black .rook sq dst)

def pro_rook_reachable (occ : BitBoard) (sq : Square) : BitBoard :=
  BitBoard.buildFromPred (fun dst => Spec.attacks (occBoard occ) .black .proRook sq dst)

/-- Position wrapper matching `PositionAux` read-only methods used by `black_kernel.rs`. -/
structure PositionAux where
  spec : Spec.SpecPos

namespace PositionAux

def occupied_bb (pos : PositionAux) : BitBoard :=
  BitBoard.buildFromPred (fun sq => (pos.spec.board sq).isOccupied)

def black_bb (pos : PositionAux) : BitBoard :=
  BitBoard.buildFromPred (fun sq => (pos.spec.board sq).isBlack)

def white_bb (pos : PositionAux) : BitBoard :=
  BitBoard.buildFromPred (fun sq => (pos.spec.board sq).isWhite)

def color_bb (pos : PositionAux) (c : Color) : BitBoard :=
  if c.isBlack then pos.black_bb else pos.white_bb

def color_bb_and_stone (pos : PositionAux) (c : Color) : BitBoard :=
  let other := if c.isBlack then pos.white_bb else pos.black_bb
  pos.occupied_bb.andNot other

def kind_bb (pos : PositionAux) (k : Kind) : BitBoard :=
  BitBoard.buildFromPred (fun sq => (pos.spec.board sq).kind? == some k)

def bitboard (pos : PositionAux) (c : Color) (k : Kind) : BitBoard :=
  pos.kind_bb k &&& pos.color_bb c

def isGoldishKind : Kind → Bool
  | .gold | .proPawn | .proLance | .proKnight | .proSilver => true
  | _ => false

def isPawnSilverGoldishKind : Kind → Bool
  | .pawn | .silver | .gold | .proPawn | .proLance | .proKnight | .proSilver => true
  | _ => false

def isBishopishKind : Kind → Bool
  | .bishop | .proBishop => true
  | _ => false

def isRookishKind : Kind → Bool
  | .rook | .proRook => true
  | _ => false

def isPromotedOrKingKind : Kind → Bool
  | .king | .proPawn | .proLance | .proKnight | .proSilver | .proBishop | .proRook => true
  | _ => false

def goldish (pos : PositionAux) : BitBoard :=
  BitBoard.buildFromPred (fun sq =>
    match (pos.spec.board sq).kind? with
    | some k => isGoldishKind k
    | none => false)

def pawn_silver_goldish (pos : PositionAux) : BitBoard :=
  BitBoard.buildFromPred (fun sq =>
    match (pos.spec.board sq).kind? with
    | some k => isPawnSilverGoldishKind k
    | none => false)

def bishopish (pos : PositionAux) : BitBoard :=
  BitBoard.buildFromPred (fun sq =>
    match (pos.spec.board sq).kind? with
    | some k => isBishopishKind k
    | none => false)

def rookish (pos : PositionAux) : BitBoard :=
  BitBoard.buildFromPred (fun sq =>
    match (pos.spec.board sq).kind? with
    | some k => isRookishKind k
    | none => false)

def kind_bb_promote_layer (pos : PositionAux) : BitBoard :=
  BitBoard.buildFromPred (fun sq =>
    match (pos.spec.board sq).kind? with
    | some k => isPromotedOrKingKind k
    | none => false)

def king_pos (pos : PositionAux) (c : Color) : Option Square :=
  (pos.bitboard c .king).toList.head?

def white_king_pos (pos : PositionAux) : Square :=
  (pos.bitboard .white .king).singleton

def black_king_pos (pos : PositionAux) : Option Square :=
  pos.king_pos .black

def get_kind (pos : PositionAux) (sq : Square) : Option Kind :=
  (pos.spec.board sq).kind?

def must_get_kind (pos : PositionAux) (sq : Square) : Kind :=
  match (pos.spec.board sq).kind? with
  | some k => k
  | none => .king

def black_hand_kinds (pos : PositionAux) : List Kind :=
  Kind.handKinds.filter (fun k => pos.spec.blackHand k)

def black_col_has_pawn (pos : PositionAux) (sq : Square) : Bool :=
  Spec.colHasBlackPawn pos.spec.board sq.col

def turn (pos : PositionAux) : Color :=
  pos.spec.turn

def must_king_pos (pos : PositionAux) (c : Color) : Square :=
  (pos.bitboard c .king).singleton

def must_turn_king_pos (pos : PositionAux) : Square :=
  pos.must_king_pos pos.turn

def capturable_by (pos : PositionAux) (c : Color) : BitBoard :=
  if c.isBlack then pos.white_bb else pos.black_bb

def hand_kinds (pos : PositionAux) (c : Color) : List Kind :=
  Kind.handKinds.filter (fun k => Spec.hasHand pos.spec c k)

def has_hand (pos : PositionAux) (c : Color) (k : Kind) : Bool :=
  k.isHandKind && Spec.hasHand pos.spec c k

def col_has_pawn_at (pos : PositionAux) (c : Color) (sq : Square) : Bool :=
  Spec.colHasPawn pos.spec.board c sq.col

def no_pawn_cols_mask (pos : PositionAux) (c : Color) : BitBoard :=
  BitBoard.buildFromPred (fun sq => !(Spec.colHasPawn pos.spec.board c sq.col))

def after_black_drop_for_white (pos : PositionAux) (sq : Square) (kind : Kind) : PositionAux :=
  ⟨{ pos.spec with
     board := fun s => if s == sq then .piece .black kind else pos.spec.board s
     turn := .white }⟩

end PositionAux

/-- Three-valued game-theoretic verdict mirroring `futsuu::types::Verdict`. -/
inductive Verdict where
  | unknown
  | mate
  | noMate
  deriving DecidableEq, Repr, Inhabited

/-- Hand count vector mirroring `futsuu::types::MKey`. -/
structure MKey where
  pawn : Nat := 0
  lance : Nat := 0
  knight : Nat := 0
  silver : Nat := 0
  gold : Nat := 0
  bishop : Nat := 0
  rook : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace MKey

def EMPTY : MKey := {}

def kindCount (m : MKey) : Kind → Nat
  | .pawn => m.pawn
  | .lance => m.lance
  | .knight => m.knight
  | .silver => m.silver
  | .gold => m.gold
  | .bishop => m.bishop
  | .rook => m.rook
  | _ => 0

def withKindCount (m : MKey) (k : Kind) (v : Nat) : MKey :=
  match k with
  | .pawn => { m with pawn := v }
  | .lance => { m with lance := v }
  | .knight => { m with knight := v }
  | .silver => { m with silver := v }
  | .gold => { m with gold := v }
  | .bishop => { m with bishop := v }
  | .rook => { m with rook := v }
  | _ => m

def incKind (m : MKey) (k : Kind) : MKey :=
  if k.isHandKind then m.withKindCount k (m.kindCount k + 1) else m

def decKind (m : MKey) (k : Kind) : MKey :=
  if k.isHandKind then m.withKindCount k (m.kindCount k - 1) else m

def isEmpty (m : MKey) : Bool :=
  m == EMPTY

def geAll (a b : MKey) : Bool :=
  decide (a.pawn ≥ b.pawn) &&
  decide (a.lance ≥ b.lance) &&
  decide (a.knight ≥ b.knight) &&
  decide (a.silver ≥ b.silver) &&
  decide (a.gold ≥ b.gold) &&
  decide (a.bishop ≥ b.bishop) &&
  decide (a.rook ≥ b.rook)

def max (a b : MKey) : MKey :=
  { pawn := Nat.max a.pawn b.pawn
    lance := Nat.max a.lance b.lance
    knight := Nat.max a.knight b.knight
    silver := Nat.max a.silver b.silver
    gold := Nat.max a.gold b.gold
    bishop := Nat.max a.bishop b.bishop
    rook := Nat.max a.rook b.rook }

def min (a b : MKey) : MKey :=
  { pawn := Nat.min a.pawn b.pawn
    lance := Nat.min a.lance b.lance
    knight := Nat.min a.knight b.knight
    silver := Nat.min a.silver b.silver
    gold := Nat.min a.gold b.gold
    bishop := Nat.min a.bishop b.bishop
    rook := Nat.min a.rook b.rook }

@[ext] theorem ext {a b : MKey} (h : ∀ k : Kind, a.kindCount k = b.kindCount k) : a = b := by
  cases a; cases b
  simp only [mk.injEq]
  exact ⟨h .pawn, h .lance, h .knight, h .silver, h .gold, h .bishop, h .rook⟩

@[simp] theorem kindCount_empty (k : Kind) : EMPTY.kindCount k = 0 := by
  cases k <;> rfl

@[simp] theorem kindCount_non_hand {m : MKey} {k : Kind} (h : k.isHandKind = false) :
    m.kindCount k = 0 := by
  cases k <;> simp [Kind.isHandKind, kindCount] at h ⊢

@[simp] theorem kindCount_withKindCount (m : MKey) (k q : Kind) (v : Nat) :
    (m.withKindCount k v).kindCount q =
      if q == k ∧ k.isHandKind = true then v else m.kindCount q := by
  cases k <;> cases q <;> simp [withKindCount, kindCount, Kind.isHandKind]

@[simp] theorem kindCount_incKind (m : MKey) (k q : Kind) :
    (m.incKind k).kindCount q =
      if q == k ∧ k.isHandKind = true then m.kindCount k + 1 else m.kindCount q := by
  cases k <;> cases q <;> simp [incKind, withKindCount, kindCount, Kind.isHandKind]

@[simp] theorem kindCount_decKind (m : MKey) (k q : Kind) :
    (m.decKind k).kindCount q =
      if q == k ∧ k.isHandKind = true then m.kindCount k - 1 else m.kindCount q := by
  cases k <;> cases q <;> simp [decKind, withKindCount, kindCount, Kind.isHandKind]

@[simp] theorem kindCount_max (a b : MKey) (k : Kind) :
    (a.max b).kindCount k = Nat.max (a.kindCount k) (b.kindCount k) := by
  cases k <;> rfl

@[simp] theorem kindCount_min (a b : MKey) (k : Kind) :
    (a.min b).kindCount k = Nat.min (a.kindCount k) (b.kindCount k) := by
  cases k <;> rfl

theorem geAll_eq_true_iff (a b : MKey) :
    a.geAll b = true ↔ ∀ k : Kind, a.kindCount k ≥ b.kindCount k := by
  unfold geAll
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hp, hl⟩, hn⟩, hs⟩, hg⟩, hb⟩, hr⟩ k
    cases k <;> simp [kindCount] <;> omega
  · intro hall
    exact ⟨⟨⟨⟨⟨⟨hall .pawn, hall .lance⟩, hall .knight⟩, hall .silver⟩, hall .gold⟩, hall .bishop⟩, hall .rook⟩

end MKey

structure Attacker where
  pos : Square
  kind : Kind
  double_check : Option (Square × Kind)
  deriving DecidableEq, Repr, Inhabited

namespace Attacker

def single (pos : Square) (kind : Kind) : Attacker :=
  { pos := pos, kind := kind, double_check := none }

def with_second (self : Attacker) (pos2 : Square) (kind2 : Kind) : Attacker :=
  { pos := self.pos, kind := self.kind, double_check := some (pos2, kind2) }

def first_pos (self : Attacker) : Square := self.pos
def first_kind (self : Attacker) : Kind := self.kind
def has_double_check (self : Attacker) : Bool := self.double_check.isSome

end Attacker

def promotable (sq : Square) (c : Color) : Bool :=
  Spec.isPromotableSq c sq

def promotable_mask (c : Color) : BitBoard :=
  BitBoard.buildFromPred (fun sq => Spec.isPromotableSq c sq)

def is_movable (c : Color) (dst : Square) (k : Kind) : Bool :=
  Spec.isMovableDest c dst k

def movable_dest_mask (c : Color) (k : Kind) : BitBoard :=
  BitBoard.buildFromPred (fun dst => Spec.isMovableDest c dst k)

def filter_drop_kinds (hand : List Kind) (c : Color) (dst : Square) (allow_pawn : Bool) : List Kind :=
  hand.filter (fun k => (!(k == .pawn) || allow_pawn) && is_movable c dst k)

def reachable_core (occ : BitBoard) (c : Color) (sq : Square) (k : Kind) : BitBoard :=
  match k with
  | .lance => lance_reachable occ c sq
  | .bishop => bishop_reachable occ sq
  | .rook => rook_reachable occ sq
  | .proBishop => pro_bishop_reachable occ sq
  | .proRook => pro_rook_reachable occ sq
  | _ => power c sq k

def reachable_sub (pos : PositionAux) (c : Color) (sq : Square) (k : Kind) : BitBoard :=
  match k with
  | .lance => lance_reachable pos.occupied_bb c sq
  | .bishop => bishop_reachable pos.occupied_bb sq
  | .rook => rook_reachable pos.occupied_bb sq
  | .proBishop => pro_bishop_reachable pos.occupied_bb sq
  | .proRook => pro_rook_reachable pos.occupied_bb sq
  | _ => power c sq k

def reachable (pos : PositionAux) (c : Color) (sq : Square) (k : Kind)
    (capture_same_color : Bool) : BitBoard :=
  let exclude := if bne c.isWhite capture_same_color then
    pos.color_bb_and_stone .white
  else
    pos.color_bb_and_stone .black
  (reachable_sub pos c sq k).andNot exclude

class IntoList (α : Type) (β : outParam Type) where
  toIterList : α → List β

instance : IntoList BitBoard Square where
  toIterList bb := bb.toList

instance : IntoList (List α) α where
  toIterList xs := xs

def emit_drop (_pos : PositionAux) (sq : Square) (kind : Kind) : List HintedMovement :=
  [.drop sq kind]

def emit_drops (pos : PositionAux) (dests : BitBoard) (kind : Kind) : List HintedMovement :=
  dests.toList.flatMap (fun sq => emit_drop pos sq kind)

def emit_drops_at (pos : PositionAux) (sq : Square) (kinds : List Kind) : List HintedMovement :=
  kinds.flatMap (fun kind => emit_drop pos sq kind)

def emit_move (pos : PositionAux) (source : Square) (source_kind : Kind)
    (dest : Square) (promote : Bool) : List HintedMovement :=
  [.move source source_kind dest promote (pos.get_kind dest)]

def emit_moves_from (pos : PositionAux) (source : Square) (source_kind : Kind)
    (dests : BitBoard) (promote : Bool) : List HintedMovement :=
  dests.toList.flatMap (fun dest => emit_move pos source source_kind dest promote)

end Fmrs
