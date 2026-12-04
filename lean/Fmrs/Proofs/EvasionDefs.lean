import Fmrs.Generated.EvasionKernel
import Fmrs.Proofs.Phases

namespace Fmrs.Proofs

/-!
# Shared Definitions & King Lemmas for Check Evasion Proofs (`EvasionDefs.lean`)

Provides `moveTurnBoard`, `ValidAttacker`, and basic `ValidEvasionPos` board/king
characterizations shared across `EvasionBoardLemmas.lean` and `EvasionPhases.lean`.
-/

/-- Post-move board constructor for moving a `turn` piece from `src` to `dst` as `fk`. -/
def moveTurnBoard (board : Square → Cell) (turn : Color) (src dst : Square) (fk : Kind) : Square → Cell :=
  fun sq =>
    if sq == dst then .piece turn fk
    else if sq == src then .empty
    else board sq

/-- Semantic invariant of an `Attacker` descriptor for `kingColor`'s king at `kingSq`:
    - `(att.pos, att.kind)` is an enemy piece currently attacking `kingSq`.
    - When `att.double_check = none`, `att.pos` is the unique enemy square attacking `kingSq`.
    - When `att.double_check = some (pos2, kind2)`, `pos2 ≠ att.pos` is a second enemy piece
      currently attacking `kingSq`. -/
structure ValidAttacker (board : Square → Cell) (kingColor : Color) (kingSq : Square) (att : Attacker) : Prop where
  firstPiece : board att.pos = .piece kingColor.opposite att.kind
  firstAttacks : Spec.attacks board kingColor.opposite att.kind att.pos kingSq = true
  secondSpec :
    match att.double_check with
    | none =>
        ∀ sq k, board sq = .piece kingColor.opposite k →
          Spec.attacks board kingColor.opposite k sq kingSq = true →
          sq = att.pos
    | some (pos2, kind2) =>
        pos2 ≠ att.pos ∧
        board pos2 = .piece kingColor.opposite kind2 ∧
        Spec.attacks board kingColor.opposite kind2 pos2 kingSq = true

@[simp] theorem contains_capturable_by (pos : PositionAux) (c : Color) (sq : Square) :
    (pos.capturable_by c).contains sq = (pos.color_bb c.opposite).contains sq := by
  cases c <;> simp [PositionAux.capturable_by, PositionAux.color_bb, Color.isBlack, Color.opposite]

theorem contains_color_bb_iff_piece (pos : PositionAux) (c : Color) (sq : Square) :
    (pos.color_bb c).contains sq = true ↔ ∃ k, pos.spec.board sq = .piece c k := by
  rw [contains_color_bb]
  cases h : pos.spec.board sq with
  | empty => cases c <;> simp [Color.isBlack, Cell.isBlack, Cell.isWhite]
  | stone => cases c <;> simp [Color.isBlack, Cell.isBlack, Cell.isWhite]
  | piece c' k =>
      cases c <;> cases c' <;> simp [Color.isBlack, Cell.isBlack, Cell.isWhite]

theorem not_contains_color_bb_and_stone (pos : PositionAux) (c : Color) (sq : Square) :
    (!(pos.color_bb_and_stone c).contains sq) =
      match pos.spec.board sq with
      | .empty => true
      | .piece cd _ => cd == c.opposite
      | .stone => false := by
  unfold PositionAux.color_bb_and_stone
  cases h : pos.spec.board sq with
  | empty => cases c <;> simp [Color.isBlack, h, Cell.isOccupied, Cell.isBlack, Cell.isWhite]
  | stone => cases c <;> simp [Color.isBlack, h, Cell.isOccupied, Cell.isBlack, Cell.isWhite]
  | piece cd kd =>
      cases c <;> cases cd <;>
        simp [Color.isBlack, Color.opposite, h, Cell.isOccupied, Cell.isBlack, Cell.isWhite]

theorem must_king_pos_of_unique {pos : PositionAux} {c : Color} {ksq : Square}
    (hAt : pos.spec.board ksq = .piece c .king)
    (hUniq : ∀ sq, pos.spec.board sq = .piece c .king → sq = ksq) :
    pos.must_king_pos c = ksq ∧ pos.king_pos c = some ksq := by
  have hCount : (pos.bitboard c .king).countOnes = 1 := by
    rw [BitBoard.countOnes_eq_one_iff]
    refine ⟨ksq, by simp [hAt], ?_⟩
    intro x hx
    rw [contains_bitboard, beq_iff_eq] at hx
    exact hUniq x hx
  have ⟨hSingMem, _⟩ := BitBoard.singleton_of_countOnes_eq_one hCount
  have hSingEq : (pos.bitboard c .king).singleton = ksq := by
    rw [contains_bitboard, beq_iff_eq] at hSingMem
    exact hUniq _ hSingMem
  unfold PositionAux.must_king_pos PositionAux.king_pos
  rw [hSingEq]
  have hList : (pos.bitboard c .king).toList = [ksq] := by
    unfold BitBoard.countOnes at hCount
    cases hl : (pos.bitboard c .king).toList with
    | nil => rw [hl] at hCount; contradiction
    | cons a rest =>
        rw [hl, List.length_cons] at hCount
        have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hr
        have ha : (pos.bitboard c .king).contains a = true :=
          (BitBoard.mem_toList _ a).mp (by rw [hl]; simp)
        rw [contains_bitboard, beq_iff_eq] at ha
        rw [hUniq a ha]
  exact ⟨rfl, by rw [hList]; rfl⟩

theorem must_turn_king_pos_spec {pos : PositionAux} (hValid : Spec.ValidEvasionPos pos.spec) :
    pos.spec.board pos.must_turn_king_pos = .piece pos.turn .king ∧
    (∀ sq, pos.spec.board sq = .piece pos.turn .king ↔ sq = pos.must_turn_king_pos) ∧
    pos.king_pos pos.turn = some pos.must_turn_king_pos := by
  rcases hValid.turnKingExists with ⟨tk, htkAt, htkUniq⟩
  have ⟨hMust, hKp⟩ := must_king_pos_of_unique (pos := pos) (c := pos.turn) htkAt htkUniq
  unfold PositionAux.must_turn_king_pos
  rw [hMust]
  refine ⟨htkAt, ?_, hKp⟩
  intro sq
  constructor
  · exact htkUniq sq
  · rintro rfl; exact htkAt

theorem king_pos_some_iff_of_unique {pos : PositionAux} {c : Color}
    (hUniq : ∀ sq1 sq2, pos.spec.board sq1 = .piece c .king → pos.spec.board sq2 = .piece c .king → sq1 = sq2)
    (ksq : Square) :
    pos.king_pos c = some ksq ↔ pos.spec.board ksq = .piece c .king := by
  unfold PositionAux.king_pos
  constructor
  · intro h
    cases hl : (pos.bitboard c .king).toList with
    | nil => rw [hl] at h; contradiction
    | cons a rest =>
        rw [hl] at h
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        have hm : a ∈ (pos.bitboard c .king).toList := by rw [hl]; simp
        have hc := (BitBoard.mem_toList _ a).mp hm
        rw [contains_bitboard, beq_iff_eq] at hc
        exact hc
  · intro hAt
    have hm : ksq ∈ (pos.bitboard c .king).toList := by
      rw [BitBoard.mem_toList, contains_bitboard, beq_iff_eq]
      exact hAt
    cases hl : (pos.bitboard c .king).toList with
    | nil => rw [hl] at hm; contradiction
    | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq]
        have ha : a ∈ (pos.bitboard c .king).toList := by rw [hl]; simp
        have hca := (BitBoard.mem_toList _ a).mp ha
        rw [contains_bitboard, beq_iff_eq] at hca
        exact hUniq a ksq hca hAt

theorem king_pos_none_iff_of_unique {pos : PositionAux} {c : Color}
    (hUniq : ∀ sq1 sq2, pos.spec.board sq1 = .piece c .king → pos.spec.board sq2 = .piece c .king → sq1 = sq2) :
    pos.king_pos c = none ↔ ∀ sq, pos.spec.board sq ≠ .piece c .king := by
  constructor
  · intro hnone sq hsq
    have hsome := (king_pos_some_iff_of_unique hUniq sq).mpr hsq
    rw [hnone] at hsome
    contradiction
  · intro hall
    cases h : pos.king_pos c with
    | none => rfl
    | some ksq =>
        exfalso
        exact hall ksq ((king_pos_some_iff_of_unique hUniq ksq).mp h)

@[simp] theorem pos_turn_eq (pos : PositionAux) : pos.turn = pos.spec.turn := rfl

theorem no_pre_attack_opp_king {pos : PositionAux} (hValid : Spec.ValidEvasionPos pos.spec)
    {ok sq : Square} {k : Kind}
    (hOk : pos.spec.board ok = .piece pos.turn.opposite .king)
    (hPiece : pos.spec.board sq = .piece pos.turn k) :
    Spec.attacks pos.spec.board pos.turn k sq ok = false := by
  cases hatt : Spec.attacks pos.spec.board pos.turn k sq ok
  · rfl
  · exfalso
    have hInCheck : Spec.isKingAttacked pos.spec.board pos.spec.turn.opposite = true := by
      unfold Spec.isKingAttacked
      rw [List.any_eq_true]
      refine ⟨ok, Square.mem_allSquares ok, ?_⟩
      rw [Bool.and_eq_true, beq_iff_eq]
      refine ⟨hOk, ?_⟩
      unfold Spec.isSquareAttackedBy
      rw [List.any_eq_true]
      refine ⟨sq, Square.mem_allSquares sq, ?_⟩
      simp only [hPiece, pos_turn_eq, Color.opposite_opposite, beq_self_eq_true, Bool.true_and]
      exact hatt
    rw [hValid.oppNotInCheck] at hInCheck
    contradiction

theorem turn_king_not_in_own_pinned_bb (pos : PositionAux) {c : Color} {tk : Square}
    (hTk : pos.king_pos c = some tk) :
    (Generated.compute_pinned_bb pos c c).contains tk = false := by
  cases hp : (Generated.compute_pinned_bb pos c c).contains tk
  · rfl
  · exfalso
    rcases (contains_compute_pinned_bb_iff pos c c tk).mp hp with
      ⟨tk', hkp', _, _, _, _, _, hBet, _⟩
    have heq : tk' = tk := Option.some.inj (hkp'.symm.trans hTk)
    subst tk'
    rw [betweenPred_irrefl_left] at hBet
    contradiction

end Fmrs.Proofs
