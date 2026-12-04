import Fmrs.Basic

namespace Fmrs

structure BitBoard where
  val : BitVec 81
  deriving DecidableEq, Repr, Inhabited

namespace BitBoard

def EMPTY : BitBoard := ⟨0#81⟩
def FULL : BitBoard := ⟨BitVec.allOnes 81⟩

def ofPred (p : Square → Bool) : BitBoard :=
  ⟨BitVec.ofBoolListLE ((Square.allSquares).map p) |>.setWidth 81⟩

def contains (bb : BitBoard) (sq : Square) : Bool :=
  bb.val.getLsbD sq.val

@[ext] theorem ext {a b : BitBoard} (h : ∀ sq : Square, a.contains sq = b.contains sq) : a = b := by
  cases a with | mk va =>
  cases b with | mk vb =>
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h ⟨i, hi⟩

def isEmpty (bb : BitBoard) : Bool :=
  bb == EMPTY

def bitAnd (a b : BitBoard) : BitBoard := ⟨a.val &&& b.val⟩
def bitOr (a b : BitBoard) : BitBoard := ⟨a.val ||| b.val⟩
def bitXor (a b : BitBoard) : BitBoard := ⟨a.val ^^^ b.val⟩
def andNot (a b : BitBoard) : BitBoard := ⟨a.val &&& ~~~b.val⟩

instance : AndOp BitBoard := ⟨bitAnd⟩
instance : OrOp BitBoard := ⟨bitOr⟩
instance : XorOp BitBoard := ⟨bitXor⟩

def withSq (bb : BitBoard) (sq : Square) : BitBoard :=
  ⟨bb.val ||| (1#81 <<< sq.val)⟩

def without (bb : BitBoard) (sq : Square) : BitBoard :=
  ⟨bb.val &&& ~~~(1#81 <<< sq.val)⟩

def toList (bb : BitBoard) : List Square :=
  Square.allSquares.filter (fun sq => bb.contains sq)

def countOnes (bb : BitBoard) : Nat :=
  bb.toList.length

def isSingleton (bb : BitBoard) : Bool :=
  bb.countOnes == 1

def firstSq (bb : BitBoard) : Option Square :=
  bb.toList.head?

def singleton (bb : BitBoard) : Square :=
  match bb.toList with
  | sq :: _ => sq
  | [] => ⟨0, by decide⟩

def foldSquares (bb : BitBoard) (init : α) (f : α → Square → α) : α :=
  bb.toList.foldl f init

@[simp] theorem contains_empty (sq : Square) : EMPTY.contains sq = false := by
  simp [EMPTY, contains]

@[simp] theorem contains_full (sq : Square) : FULL.contains sq = true := by
  revert sq; decide

@[simp] theorem contains_and (a b : BitBoard) (sq : Square) :
    (a &&& b).contains sq = (a.contains sq && b.contains sq) := by
  change (a.val &&& b.val).getLsbD sq.val = _
  simp [contains]

@[simp] theorem contains_or (a b : BitBoard) (sq : Square) :
    (a ||| b).contains sq = (a.contains sq || b.contains sq) := by
  change (a.val ||| b.val).getLsbD sq.val = _
  simp [contains]

@[simp] theorem contains_xor (a b : BitBoard) (sq : Square) :
    (a ^^^ b).contains sq = bne (a.contains sq) (b.contains sq) := by
  change (a.val ^^^ b.val).getLsbD sq.val = _
  simp [contains]

@[simp] theorem contains_andNot (a b : BitBoard) (sq : Square) :
    (a.andNot b).contains sq = (a.contains sq && !b.contains sq) := by
  simp [andNot, contains, sq.isLt]

@[simp] theorem contains_withSq (bb : BitBoard) (s sq : Square) :
    (bb.withSq s).contains sq = (bb.contains sq || (sq == s)) := by
  change (bb.val ||| (1#81 <<< s.val)).getLsbD sq.val = _
  simp only [contains, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h : sq.val = s.val
  · have hsq : sq = s := Fin.eq_of_val_eq h
    subst hsq
    simp [sq.isLt]
  · have hne : (sq == s) = false := beq_false_of_ne (fun heq => h (congrArg Fin.val heq))
    by_cases hlt : sq.val < s.val
    · simp [hlt, sq.isLt, hne]
    · have hsub : sq.val - s.val ≠ 0 := by omega
      simp [hlt, sq.isLt, hsub, hne]

@[simp] theorem contains_without (bb : BitBoard) (s sq : Square) :
    (bb.without s).contains sq = (bb.contains sq && !(sq == s)) := by
  change (bb.val &&& ~~~(1#81 <<< s.val)).getLsbD sq.val = _
  simp only [contains, BitVec.getLsbD_and, BitVec.getLsbD_not, sq.isLt, BitVec.getLsbD_shiftLeft]
  by_cases h : sq.val = s.val
  · have hsq : sq = s := Fin.eq_of_val_eq h
    subst hsq
    simp [sq.isLt]
  · have hne : (sq == s) = false := beq_false_of_ne (fun heq => h (congrArg Fin.val heq))
    by_cases hlt : sq.val < s.val
    · simp [hlt, sq.isLt, hne]
    · have hsub : sq.val - s.val ≠ 0 := by omega
      simp [hlt, sq.isLt, hsub, hne]

def buildFromPred (p : Square → Bool) : BitBoard :=
  Square.allSquares.foldl (fun acc sq => if p sq then acc.withSq sq else acc) EMPTY

private theorem foldl_withSq_contains (p : Square → Bool) (l : List Square) (init : BitBoard) (sq : Square) :
    (l.foldl (fun acc s => if p s then acc.withSq s else acc) init).contains sq =
      (init.contains sq || l.any (fun s => p s && (sq == s))) := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.any_cons]
      rw [ih]
      cases hp : p hd <;> simp [Bool.or_assoc]

@[simp] theorem contains_buildFromPred (p : Square → Bool) (sq : Square) :
    (buildFromPred p).contains sq = p sq := by
  unfold buildFromPred
  rw [foldl_withSq_contains]
  simp only [contains_empty, Bool.false_or]
  cases hp : p sq
  · apply Bool.eq_false_iff.mpr
    intro h
    rw [List.any_eq_true] at h
    rcases h with ⟨s, _, hs⟩
    rw [Bool.and_eq_true] at hs
    have heq : sq = s := eq_of_beq hs.2
    subst heq
    rw [hp] at hs
    exact Bool.noConfusion hs.1
  · apply List.any_eq_true.mpr
    refine ⟨sq, Square.mem_allSquares sq, ?_⟩
    simp [hp]

theorem mem_toList (bb : BitBoard) (sq : Square) :
    sq ∈ bb.toList ↔ bb.contains sq = true := by
  simp [toList, Square.mem_allSquares]

theorem nodup_toList (bb : BitBoard) : bb.toList.Nodup := by
  exact List.Pairwise.filter _ Square.nodup_allSquares

theorem isEmpty_eq_true_iff (bb : BitBoard) :
    bb.isEmpty = true ↔ ∀ sq, bb.contains sq = false := by
  unfold isEmpty
  constructor
  · intro h sq
    have heq : bb = EMPTY := eq_of_beq h
    subst heq
    simp
  · intro h
    apply beq_iff_eq.mpr
    ext sq
    simp [h sq]

theorem isEmpty_eq_false_iff (bb : BitBoard) :
    bb.isEmpty = false ↔ ∃ sq, bb.contains sq = true := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hall
    have hall' : ∀ sq, bb.contains sq = false := by
      intro sq
      cases hc : bb.contains sq
      · rfl
      · exfalso; exact hall ⟨sq, hc⟩
    have ht := (isEmpty_eq_true_iff bb).mpr hall'
    rw [h] at ht
    exact Bool.noConfusion ht
  · rintro ⟨sq, hsq⟩
    cases he : bb.isEmpty
    · rfl
    · have hf := (isEmpty_eq_true_iff bb).mp he sq
      rw [hsq] at hf
      exact Bool.noConfusion hf

theorem countOnes_eq_one_iff (bb : BitBoard) :
    bb.countOnes = 1 ↔ ∃ b, bb.contains b = true ∧ ∀ x, bb.contains x = true → x = b := by
  unfold countOnes
  constructor
  · intro hlen
    cases hlist : bb.toList with
    | nil => rw [hlist] at hlen; contradiction
    | cons b rest =>
        rw [hlist, List.length_cons] at hlen
        have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hrest
        have hmem : ∀ x, x ∈ bb.toList ↔ x = b := by
          intro x; rw [hlist]; simp
        refine ⟨b, (mem_toList bb b).mp ((hmem b).mpr rfl), ?_⟩
        intro x hx
        exact (hmem x).mp ((mem_toList bb x).mpr hx)
  · rintro ⟨b, hb, huniq⟩
    have hsub : bb.toList = [b] := by
      have hnd := nodup_toList bb
      have hmem : b ∈ bb.toList := (mem_toList bb b).mpr hb
      cases hlist : bb.toList with
      | nil => rw [hlist] at hmem; contradiction
      | cons a rest =>
          have ha : a = b := huniq a ((mem_toList bb a).mp (by rw [hlist]; simp))
          subst ha
          cases rest with
          | nil => rfl
          | cons c rest2 =>
              have hc : c = a := huniq c ((mem_toList bb c).mp (by rw [hlist]; simp))
              subst hc
              rw [hlist] at hnd
              simp at hnd
    rw [hsub]
    rfl

theorem singleton_of_countOnes_eq_one {bb : BitBoard} (h : bb.countOnes = 1) :
    bb.contains bb.singleton = true ∧ ∀ x, bb.contains x = true → x = bb.singleton := by
  unfold countOnes singleton at *
  cases hlist : bb.toList with
  | nil => rw [hlist] at h; contradiction
  | cons b rest =>
      rw [hlist, List.length_cons] at h
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hrest
      simp only
      constructor
      · exact (mem_toList bb b).mp (by rw [hlist]; simp)
      · intro x hx
        have hm := (mem_toList bb x).mpr hx
        rw [hlist] at hm
        simpa using hm

theorem firstSq_eq_none_iff (bb : BitBoard) :
    bb.firstSq = none ↔ ∀ sq, bb.contains sq = false := by
  unfold firstSq
  constructor
  · intro h sq
    cases hl : bb.toList with
    | nil =>
        cases hc : bb.contains sq
        · rfl
        · exfalso
          have hm := (mem_toList bb sq).mpr hc
          rw [hl] at hm
          contradiction
    | cons _ _ => rw [hl] at h; contradiction
  · intro hall
    cases hl : bb.toList with
    | nil => rfl
    | cons a _ =>
        exfalso
        have hm : a ∈ bb.toList := by rw [hl]; simp
        have hc := (mem_toList bb a).mp hm
        rw [hall a] at hc
        contradiction

theorem firstSq_some_contains {bb : BitBoard} {sq : Square}
    (h : bb.firstSq = some sq) : bb.contains sq = true := by
  unfold firstSq at h
  cases hl : bb.toList with
  | nil => rw [hl] at h; contradiction
  | cons a _ =>
      rw [hl] at h
      cases h
      exact (mem_toList bb sq).mp (by rw [hl]; simp)

theorem if_not_isEmpty_and (a b : BitBoard) :
    (if !a.isEmpty then b &&& a else EMPTY) = (b &&& a) := by
  by_cases ha : a.isEmpty = true
  · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    ext sq
    simp [(isEmpty_eq_true_iff a).mp ha sq]
  · have haF : a.isEmpty = false := Bool.eq_false_iff.mpr ha
    simp [haF]

theorem if_not_isEmpty_and3 (a b c : BitBoard) :
    (if !a.isEmpty then b &&& a &&& c else EMPTY) = (b &&& a &&& c) := by
  by_cases ha : a.isEmpty = true
  · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    ext sq
    simp [(isEmpty_eq_true_iff a).mp ha sq]
  · have haF : a.isEmpty = false := Bool.eq_false_iff.mpr ha
    simp [haF]

def ROW1 : BitBoard := buildFromPred (fun sq => sq.row.val == 0)
def ROW2 : BitBoard := buildFromPred (fun sq => sq.row.val == 1)
def ROW3 : BitBoard := buildFromPred (fun sq => sq.row.val == 2)
def BLACK_PROMOTABLE : BitBoard := buildFromPred (fun sq => sq.row.val < 3)

def rayFrom (origin through : Square) : BitBoard :=
  buildFromPred (fun sq =>
    let dc := through.colInt - origin.colInt
    let dr := through.rowInt - origin.rowInt
    if origin == through then false
    else if !(dc == 0 || dr == 0 || dc.natAbs == dr.natAbs) then false
    else
      let sc := if dc > 0 then (1 : Int) else if dc < 0 then -1 else 0
      let sr := if dr > 0 then (1 : Int) else if dr < 0 then -1 else 0
      (List.range 8).any (fun m =>
        let k : Int := (m + 1 : Nat)
        sq.colInt == origin.colInt + k * sc && sq.rowInt == origin.rowInt + k * sr))

end BitBoard
end Fmrs
