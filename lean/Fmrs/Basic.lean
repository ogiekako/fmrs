namespace Fmrs

inductive Color where
  | black
  | white
  deriving DecidableEq, Repr, Inhabited

namespace Color

def opposite : Color → Color
  | .black => .white
  | .white => .black

def isBlack : Color → Bool
  | .black => true
  | .white => false

def isWhite : Color → Bool
  | .black => false
  | .white => true

@[simp] theorem opposite_opposite (c : Color) : c.opposite.opposite = c := by
  cases c <;> rfl

end Color

inductive Kind where
  | pawn
  | lance
  | knight
  | silver
  | gold
  | bishop
  | rook
  | king
  | proPawn
  | proLance
  | proKnight
  | proSilver
  | proBishop
  | proRook
  deriving DecidableEq, Repr, Inhabited

namespace Kind

def toIdx : Kind → Nat
  | .pawn => 0
  | .lance => 1
  | .knight => 2
  | .silver => 3
  | .gold => 4
  | .bishop => 5
  | .rook => 6
  | .king => 7
  | .proPawn => 8
  | .proLance => 9
  | .proKnight => 10
  | .proSilver => 11
  | .proBishop => 12
  | .proRook => 13

def ofFin : Fin 14 → Kind
  | ⟨0, _⟩ => .pawn
  | ⟨1, _⟩ => .lance
  | ⟨2, _⟩ => .knight
  | ⟨3, _⟩ => .silver
  | ⟨4, _⟩ => .gold
  | ⟨5, _⟩ => .bishop
  | ⟨6, _⟩ => .rook
  | ⟨7, _⟩ => .king
  | ⟨8, _⟩ => .proPawn
  | ⟨9, _⟩ => .proLance
  | ⟨10, _⟩ => .proKnight
  | ⟨11, _⟩ => .proSilver
  | ⟨12, _⟩ => .proBishop
  | ⟨13, _⟩ => .proRook

def toFin (k : Kind) : Fin 14 :=
  match k with
  | .pawn => ⟨0, by decide⟩
  | .lance => ⟨1, by decide⟩
  | .knight => ⟨2, by decide⟩
  | .silver => ⟨3, by decide⟩
  | .gold => ⟨4, by decide⟩
  | .bishop => ⟨5, by decide⟩
  | .rook => ⟨6, by decide⟩
  | .king => ⟨7, by decide⟩
  | .proPawn => ⟨8, by decide⟩
  | .proLance => ⟨9, by decide⟩
  | .proKnight => ⟨10, by decide⟩
  | .proSilver => ⟨11, by decide⟩
  | .proBishop => ⟨12, by decide⟩
  | .proRook => ⟨13, by decide⟩

@[simp] theorem ofFin_toFin (k : Kind) : ofFin (toFin k) = k := by
  cases k <;> rfl

@[simp] theorem toFin_ofFin (i : Fin 14) : toFin (ofFin i) = i := by
  revert i; decide

def promote : Kind → Option Kind
  | .pawn => some .proPawn
  | .lance => some .proLance
  | .knight => some .proKnight
  | .silver => some .proSilver
  | .bishop => some .proBishop
  | .rook => some .proRook
  | _ => none

def maybe_unpromote : Kind → Kind
  | .proPawn => .pawn
  | .proLance => .lance
  | .proKnight => .knight
  | .proSilver => .silver
  | .proBishop => .bishop
  | .proRook => .rook
  | k => k

def isHandKind : Kind → Bool
  | .pawn | .lance | .knight | .silver | .gold | .bishop | .rook => true
  | _ => false

@[simp] theorem maybe_unpromote_isHandKind (k : Kind) :
    k ≠ .king → k.maybe_unpromote.isHandKind = true := by
  cases k <;> simp [maybe_unpromote, isHandKind]

@[simp] theorem maybe_unpromote_of_isHandKind {k : Kind} (h : k.isHandKind = true) :
    k.maybe_unpromote = k := by
  cases k <;> simp [isHandKind, maybe_unpromote] at h ⊢

def isLinePiece : Kind → Bool
  | .lance | .bishop | .rook | .proBishop | .proRook => true
  | _ => false

def handKinds : List Kind :=
  [.pawn, .lance, .knight, .silver, .gold, .bishop, .rook]

def allKinds : List Kind :=
  [.pawn, .lance, .knight, .silver, .gold, .bishop, .rook,
   .king, .proPawn, .proLance, .proKnight, .proSilver, .proBishop, .proRook]

theorem mem_allKinds (k : Kind) : k ∈ allKinds := by
  cases k <;> decide

theorem nodup_allKinds : allKinds.Nodup := by decide
theorem nodup_handKinds : handKinds.Nodup := by decide

theorem mem_handKinds_iff (k : Kind) : k ∈ handKinds ↔ k.isHandKind = true := by
  cases k <;> decide

end Kind

abbrev Square := Fin 81

namespace Square

def col (sq : Square) : Fin 9 :=
  ⟨sq.val / 9, by omega⟩

def row (sq : Square) : Fin 9 :=
  ⟨sq.val % 9, by omega⟩

def mkColRow (c r : Fin 9) : Square :=
  ⟨c.val * 9 + r.val, by omega⟩

def colInt (sq : Square) : Int := sq.val / 9
def rowInt (sq : Square) : Int := sq.val % 9

@[simp] theorem mkColRow_col_row (sq : Square) : mkColRow sq.col sq.row = sq := by
  ext
  simp [mkColRow, col, row]
  omega

@[simp] theorem col_mkColRow (c r : Fin 9) : (mkColRow c r).col = c := by
  ext
  simp [mkColRow, col]
  omega

@[simp] theorem row_mkColRow (c r : Fin 9) : (mkColRow c r).row = r := by
  ext
  simp [mkColRow, row]

def allSquares : List Square :=
  (List.range 81).pmap (fun n hn => ⟨n, hn⟩) (fun _ h => List.mem_range.mp h)

theorem mem_allSquares (sq : Square) : sq ∈ allSquares := by
  simp [allSquares, List.mem_pmap]
  exact ⟨sq.val, sq.isLt, rfl⟩

theorem nodup_allSquares : allSquares.Nodup := by decide

end Square

/-- Move identity matching `fmrs_core::position::Movement` equality (`PartialEq`). -/
inductive Movement where
  | drop (pos : Square) (kind : Kind)
  | move (source : Square) (dest : Square) (promote : Bool)
  deriving DecidableEq, Repr

/-- Full move emitted by the generator including kind hints. -/
inductive HintedMovement where
  | drop (pos : Square) (kind : Kind)
  | move (source : Square) (sourceKind : Kind) (dest : Square) (promote : Bool)
      (captureKind : Option Kind)
  deriving DecidableEq, Repr

namespace HintedMovement

def core : HintedMovement → Movement
  | .drop pos kind => .drop pos kind
  | .move source _ dest promote _ => .move source dest promote

end HintedMovement

end Fmrs
