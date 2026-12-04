import Fmrs.Generated.BlackKernel
import Fmrs.Proofs.Geometry

namespace Fmrs.Proofs

/-!
# Board State, Pin Characterization, and Post-Move Check/Safety Lemmas (`BoardLemmas.lean`)

Connects `PositionAux` bitboard queries and `Generated` helpers (`compute_pinned_bb`,
`restrict_by_pin`, `is_black_king_attacked_after_move`) to the pure ground-truth
specification `Spec`.
-/

-- ============================================================================
-- 1. `PositionAux` BitBoard Membership Lemmas
-- ============================================================================

@[simp] theorem contains_occupied_bb (pos : PositionAux) (sq : Square) :
    pos.occupied_bb.contains sq = (pos.spec.board sq).isOccupied := by
  simp [PositionAux.occupied_bb]

@[simp] theorem contains_black_bb (pos : PositionAux) (sq : Square) :
    pos.black_bb.contains sq = (pos.spec.board sq).isBlack := by
  simp [PositionAux.black_bb]

@[simp] theorem contains_white_bb (pos : PositionAux) (sq : Square) :
    pos.white_bb.contains sq = (pos.spec.board sq).isWhite := by
  simp [PositionAux.white_bb]

@[simp] theorem contains_color_bb (pos : PositionAux) (c : Color) (sq : Square) :
    (pos.color_bb c).contains sq =
      (if c.isBlack then (pos.spec.board sq).isBlack else (pos.spec.board sq).isWhite) := by
  cases c <;> simp [PositionAux.color_bb, Color.isBlack]

theorem not_contains_color_bb_and_stone_black (pos : PositionAux) (sq : Square) :
    (!(pos.color_bb_and_stone .black).contains sq) =
      match pos.spec.board sq with
      | .empty => true
      | .piece .white _ => true
      | _ => false := by
  unfold PositionAux.color_bb_and_stone
  cases h : pos.spec.board sq with
  | empty => simp [Color.isBlack, h, Cell.isOccupied, Cell.isWhite]
  | stone => simp [Color.isBlack, h, Cell.isOccupied, Cell.isWhite]
  | piece c k =>
      cases c <;> simp [Color.isBlack, h, Cell.isOccupied, Cell.isWhite]

@[simp] theorem contains_kind_bb (pos : PositionAux) (k : Kind) (sq : Square) :
    (pos.kind_bb k).contains sq = ((pos.spec.board sq).kind? == some k) := by
  simp [PositionAux.kind_bb]

@[simp] theorem contains_bitboard (pos : PositionAux) (c : Color) (k : Kind) (sq : Square) :
    (pos.bitboard c k).contains sq = (pos.spec.board sq == .piece c k) := by
  unfold PositionAux.bitboard
  cases h : pos.spec.board sq with
  | empty => cases c <;> simp [h, Cell.kind?, Cell.isBlack, Cell.isWhite]
  | stone => cases c <;> simp [h, Cell.kind?, Cell.isBlack, Cell.isWhite]
  | piece c' k' =>
      cases c <;> cases c' <;> cases k' <;> cases k <;>
        simp [h, Color.isBlack, Cell.kind?, Cell.isBlack, Cell.isWhite] <;> decide

theorem contains_bishop_split_unpromoted (pos : PositionAux) (sq : Square) :
    (((pos.bishopish &&& pos.black_bb).andNot pos.kind_bb_promote_layer)).contains sq =
      (pos.spec.board sq == .piece .black .bishop) := by
  simp only [BitBoard.contains_andNot, BitBoard.contains_and, PositionAux.bishopish,
    PositionAux.kind_bb_promote_layer, BitBoard.contains_buildFromPred, contains_black_bb]
  cases h : pos.spec.board sq with
  | empty => rfl
  | stone => rfl
  | piece c k =>
      cases c <;> cases k <;> rfl

theorem contains_bishop_split_promoted (pos : PositionAux) (sq : Square) :
    (((pos.bishopish &&& pos.black_bb) &&& pos.kind_bb_promote_layer)).contains sq =
      (pos.spec.board sq == .piece .black .proBishop) := by
  simp only [BitBoard.contains_and, PositionAux.bishopish,
    PositionAux.kind_bb_promote_layer, BitBoard.contains_buildFromPred, contains_black_bb]
  cases h : pos.spec.board sq with
  | empty => rfl
  | stone => rfl
  | piece c k =>
      cases c <;> cases k <;> rfl

theorem contains_rook_split_unpromoted (pos : PositionAux) (sq : Square) :
    (((pos.rookish &&& pos.black_bb).andNot pos.kind_bb_promote_layer)).contains sq =
      (pos.spec.board sq == .piece .black .rook) := by
  simp only [BitBoard.contains_andNot, BitBoard.contains_and, PositionAux.rookish,
    PositionAux.kind_bb_promote_layer, BitBoard.contains_buildFromPred, contains_black_bb]
  cases h : pos.spec.board sq with
  | empty => rfl
  | stone => rfl
  | piece c k =>
      cases c <;> cases k <;> rfl

theorem contains_rook_split_promoted (pos : PositionAux) (sq : Square) :
    (((pos.rookish &&& pos.black_bb) &&& pos.kind_bb_promote_layer)).contains sq =
      (pos.spec.board sq == .piece .black .proRook) := by
  simp only [BitBoard.contains_and, PositionAux.rookish,
    PositionAux.kind_bb_promote_layer, BitBoard.contains_buildFromPred, contains_black_bb]
  cases h : pos.spec.board sq with
  | empty => rfl
  | stone => rfl
  | piece c k =>
      cases c <;> cases k <;> rfl

theorem occBoard_empty_eq (pos : PositionAux) (sq : Square) :
    (occBoard pos.occupied_bb sq == .empty) = (pos.spec.board sq == .empty) := by
  unfold occBoard
  rw [contains_occupied_bb]
  cases pos.spec.board sq <;> rfl

@[simp] theorem contains_reachable_sub (pos : PositionAux) (c : Color) (sq : Square)
    (k : Kind) (dst : Square) :
    (reachable_sub pos c sq k).contains dst = Spec.attacks pos.spec.board c k sq dst := by
  unfold reachable_sub
  cases k with
  | lance =>
      unfold lance_reachable
      rw [BitBoard.contains_buildFromPred]
      exact attacks_congr (occBoard_empty_eq pos) c .lance sq dst
  | bishop =>
      unfold bishop_reachable
      rw [BitBoard.contains_buildFromPred]
      rw [attacks_congr (occBoard_empty_eq pos) .black .bishop sq dst]
      exact (bishop_attacks_color_indep pos.spec.board c sq dst).symm
  | rook =>
      unfold rook_reachable
      rw [BitBoard.contains_buildFromPred]
      rw [attacks_congr (occBoard_empty_eq pos) .black .rook sq dst]
      exact (rook_attacks_color_indep pos.spec.board c sq dst).symm
  | proBishop =>
      unfold pro_bishop_reachable
      rw [BitBoard.contains_buildFromPred]
      rw [attacks_congr (occBoard_empty_eq pos) .black .proBishop sq dst]
      cases c <;> rfl
  | proRook =>
      unfold pro_rook_reachable
      rw [BitBoard.contains_buildFromPred]
      rw [attacks_congr (occBoard_empty_eq pos) .black .proRook sq dst]
      cases c <;> rfl
  | pawn | knight | silver | gold | king | proPawn | proLance | proKnight | proSilver =>
      exact (attacks_non_line_eq_power pos.spec.board c _ rfl sq dst).symm

theorem contains_reachable_black_false (pos : PositionAux) (sq : Square) (k : Kind) (dst : Square) :
    (reachable pos .black sq k false).contains dst =
      (Spec.attacks pos.spec.board .black k sq dst && !(pos.color_bb_and_stone .black).contains dst) := by
  unfold reachable
  simp [Color.isWhite]

theorem contains_reachable_white_true (pos : PositionAux) (sq : Square) (k : Kind) (dst : Square) :
    (reachable pos .white sq k true).contains dst =
      (Spec.attacks pos.spec.board .white k sq dst && !(pos.color_bb_and_stone .black).contains dst) := by
  unfold reachable
  simp [Color.isWhite]

-- ============================================================================
-- 2. Well-Formedness (`ValidBlackPos`) & King Position Lemmas
-- ============================================================================

theorem white_king_pos_spec {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec) :
    pos.spec.board pos.white_king_pos = .piece .white .king ∧
    (∀ sq, pos.spec.board sq = .piece .white .king ↔ sq = pos.white_king_pos) ∧
    pos.king_pos .white = some pos.white_king_pos := by
  rcases hValid.whiteKingExists with ⟨wk, hwkAt, hwkUniq⟩
  have hCount : (pos.bitboard .white .king).countOnes = 1 := by
    rw [BitBoard.countOnes_eq_one_iff]
    refine ⟨wk, ?_, ?_⟩
    · simp [hwkAt]
    · intro x hx
      rw [contains_bitboard, beq_iff_eq] at hx
      exact hwkUniq x hx
  have ⟨hSingMem, hSingUniq⟩ := BitBoard.singleton_of_countOnes_eq_one hCount
  have hSingEq : (pos.bitboard .white .king).singleton = wk := by
    rw [contains_bitboard, beq_iff_eq] at hSingMem
    exact hwkUniq _ hSingMem
  unfold PositionAux.white_king_pos PositionAux.king_pos
  rw [hSingEq]
  have hList : (pos.bitboard .white .king).toList = [wk] := by
    unfold BitBoard.countOnes at hCount
    cases hl : (pos.bitboard .white .king).toList with
    | nil => rw [hl] at hCount; contradiction
    | cons a rest =>
        rw [hl, List.length_cons] at hCount
        have hr : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hr
        have ha : (pos.bitboard .white .king).contains a = true :=
          (BitBoard.mem_toList _ a).mp (by rw [hl]; simp)
        rw [contains_bitboard, beq_iff_eq] at ha
        rw [hwkUniq a ha]
  refine ⟨hwkAt, ?_, ?_⟩
  · intro sq
    constructor
    · exact hwkUniq sq
    · intro h; subst h; exact hwkAt
  · rw [hList]; rfl

theorem black_king_pos_some_iff {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec) (bk : Square) :
    pos.black_king_pos = some bk ↔ pos.spec.board bk = .piece .black .king := by
  unfold PositionAux.black_king_pos PositionAux.king_pos
  constructor
  · intro h
    cases hl : (pos.bitboard .black .king).toList with
    | nil => rw [hl] at h; contradiction
    | cons a rest =>
        rw [hl] at h
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        have hm : a ∈ (pos.bitboard .black .king).toList := by rw [hl]; simp
        have hc := (BitBoard.mem_toList _ a).mp hm
        rw [contains_bitboard, beq_iff_eq] at hc
        exact hc
  · intro hbk
    have hm : bk ∈ (pos.bitboard .black .king).toList := by
      rw [BitBoard.mem_toList, contains_bitboard, beq_iff_eq]
      exact hbk
    cases hl : (pos.bitboard .black .king).toList with
    | nil => rw [hl] at hm; contradiction
    | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq]
        have ha : a ∈ (pos.bitboard .black .king).toList := by rw [hl]; simp
        have hca := (BitBoard.mem_toList _ a).mp ha
        rw [contains_bitboard, beq_iff_eq] at hca
        exact hValid.blackKingUnique a bk hca hbk

theorem black_king_pos_none_iff {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec) :
    pos.black_king_pos = none ↔ ∀ sq, pos.spec.board sq ≠ .piece .black .king := by
  constructor
  · intro hnone sq hsq
    have hsome := (black_king_pos_some_iff hValid sq).mpr hsq
    rw [hnone] at hsome
    contradiction
  · intro hall
    cases h : pos.black_king_pos with
    | none => rfl
    | some bk =>
        exfalso
        exact hall bk ((black_king_pos_some_iff hValid bk).mp h)

theorem no_pre_attack_white_king {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec)
    {sq : Square} {k : Kind} (hPiece : pos.spec.board sq = .piece .black k) :
    Spec.attacks pos.spec.board .black k sq pos.white_king_pos = false := by
  have ⟨hwk, _, _⟩ := white_king_pos_spec hValid
  cases hatt : Spec.attacks pos.spec.board .black k sq pos.white_king_pos
  · rfl
  · exfalso
    have hInCheck : Spec.isKingAttacked pos.spec.board .white = true := by
      unfold Spec.isKingAttacked
      rw [List.any_eq_true]
      refine ⟨pos.white_king_pos, Square.mem_allSquares _, ?_⟩
      rw [Bool.and_eq_true, beq_iff_eq]
      refine ⟨hwk, ?_⟩
      unfold Spec.isSquareAttackedBy
      rw [List.any_eq_true]
      refine ⟨sq, Square.mem_allSquares sq, ?_⟩
      simp [hPiece, Color.opposite, hatt]
    rw [hValid.whiteNotInCheck] at hInCheck
    contradiction

theorem no_pre_attack_black_king {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec)
    {bk sq : Square} {k : Kind}
    (hBk : pos.spec.board bk = .piece .black .king)
    (hPiece : pos.spec.board sq = .piece .white k) :
    Spec.attacks pos.spec.board .white k sq bk = false := by
  cases hatt : Spec.attacks pos.spec.board .white k sq bk
  · rfl
  · exfalso
    have hInCheck : Spec.isKingAttacked pos.spec.board .black = true := by
      unfold Spec.isKingAttacked
      rw [List.any_eq_true]
      refine ⟨bk, Square.mem_allSquares bk, ?_⟩
      rw [Bool.and_eq_true, beq_iff_eq]
      refine ⟨hBk, ?_⟩
      unfold Spec.isSquareAttackedBy
      rw [List.any_eq_true]
      refine ⟨sq, Square.mem_allSquares sq, ?_⟩
      simp [hPiece, Color.opposite, hatt]
    rw [hValid.blackNotInCheck] at hInCheck
    contradiction

-- ============================================================================
-- 3. `compute_pinned_bb` Complete Characterization
-- ============================================================================

theorem foldSquares_or_contains (cands init : BitBoard) (step : BitBoard → Square → BitBoard)
    (P : Square → Square → Bool)
    (hStep : ∀ acc a b, (step acc a).contains b = (acc.contains b || P a b)) (b : Square) :
    (cands.foldSquares init step).contains b =
      (init.contains b || cands.toList.any (fun a => P a b)) := by
  unfold BitBoard.foldSquares
  induction cands.toList generalizing init with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, List.any_cons]
      rw [ih, hStep, Bool.or_assoc]

theorem contains_check_pin_between_iff (acc blocker_bb occupied between : BitBoard) (b : Square) :
    (Generated.check_pin_between acc blocker_bb occupied between).contains b =
      (acc.contains b ||
        decide (between.contains b = true ∧ occupied.contains b = true ∧
                blocker_bb.contains b = true ∧
                ∀ m, between.contains m = true → occupied.contains m = true → m = b)) := by
  unfold Generated.check_pin_between BitBoard.isSingleton
  dsimp only
  by_cases hc1 : (between &&& occupied).countOnes == 1
  · have hc1' : (between &&& occupied).countOnes = 1 := of_decide_eq_true hc1
    have ⟨hSingIn, hSingUniq⟩ := BitBoard.singleton_of_countOnes_eq_one hc1'
    rw [BitBoard.contains_and, Bool.and_eq_true] at hSingIn
    simp only [hc1, ↓reduceIte]
    by_cases hblk : blocker_bb.contains (between &&& occupied).singleton
    · simp only [hblk, ↓reduceIte, BitBoard.contains_withSq]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      constructor
      · rintro rfl
        refine ⟨hSingIn.1, hSingIn.2, hblk, ?_⟩
        intro m hm1 hm2
        exact hSingUniq m (by simp [hm1, hm2])
      · rintro ⟨hb1, hb2, _, huniq⟩
        exact hSingUniq b (by simp [hb1, hb2])
    · simp only [hblk, Bool.false_eq_true, ↓reduceIte]
      have hNot : ¬(between.contains b = true ∧ occupied.contains b = true ∧
          blocker_bb.contains b = true ∧
          ∀ m, between.contains m = true → occupied.contains m = true → m = b) := by
        rintro ⟨hb1, hb2, hb3, _⟩
        have heq : b = (between &&& occupied).singleton := hSingUniq b (by simp [hb1, hb2])
        rw [← heq] at hblk
        exact hblk hb3
      simp [hNot]
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
    have hNot : ¬(between.contains b = true ∧ occupied.contains b = true ∧
        blocker_bb.contains b = true ∧
        ∀ m, between.contains m = true → occupied.contains m = true → m = b) := by
      rintro ⟨hb1, hb2, _, huniq⟩
      have hc1' : (between &&& occupied).countOnes = 1 := by
        rw [BitBoard.countOnes_eq_one_iff]
        refine ⟨b, by simp [hb1, hb2], ?_⟩
        intro m hm
        rw [BitBoard.contains_and, Bool.and_eq_true] at hm
        exact huniq m hm.1 hm.2
      exact hc1 (beq_iff_eq.mpr hc1')
    simp [hNot]

/-- Exact characterization of `Generated.compute_pinned_bb`:
    `b` is in `compute_pinned_bb pos kingColor blockerColor` iff the `kingColor` king
    sits at `kingSq`, `b` holds a `blockerColor` piece, and there is an enemy piece
    `(kingColor.opposite, attKind)` at `attSq` able to reach `kingSq` on an empty board
    such that `b` is the unique occupied square strictly between `kingSq` and `attSq`. -/
theorem contains_compute_pinned_bb_iff (pos : PositionAux)
    (kingColor blockerColor : Color) (b : Square) :
    (Generated.compute_pinned_bb pos kingColor blockerColor).contains b = true ↔
      ∃ kingSq, pos.king_pos kingColor = some kingSq ∧
        (pos.color_bb blockerColor).contains b = true ∧
        ∃ attSq attKind,
          pos.spec.board attSq = .piece kingColor.opposite attKind ∧
          (power kingColor kingSq attKind).contains attSq = true ∧
          betweenPred kingSq attSq b = true ∧
          (∀ m, betweenPred kingSq attSq m = true → (pos.spec.board m).isOccupied = true → m = b) := by
  unfold Generated.compute_pinned_bb
  cases hkp : pos.king_pos kingColor with
  | none =>
      simp
  | some kingSq =>
      dsimp only
      let stepPin := fun (betFn : Square → BitBoard) (acc : BitBoard) (a : Square) =>
        Generated.check_pin_between acc (pos.color_bb blockerColor) pos.occupied_bb (betFn a)
      let predPin := fun (betFn : Square → BitBoard) (a sq : Square) =>
        decide ((betFn a).contains sq = true ∧ pos.occupied_bb.contains sq = true ∧
                (pos.color_bb blockerColor).contains sq = true ∧
                ∀ m, (betFn a).contains m = true → pos.occupied_bb.contains m = true → m = sq)
      have hStep : ∀ betFn acc a sq, (stepPin betFn acc a).contains sq = (acc.contains sq || predPin betFn a sq) := by
        intro betFn acc a sq
        exact contains_check_pin_between_iff acc _ _ (betFn a) sq
      let lance_attackers := pos.bitboard kingColor.opposite .lance &&& lance_power kingColor kingSq
      let bishop_attackers := (pos.bishopish &&& pos.color_bb kingColor.opposite) &&& bishop_power kingSq
      let rook_attackers := (pos.rookish &&& pos.color_bb kingColor.opposite) &&& rook_power kingSq
      have hLanceSubRook : ∀ sq, (lance_power kingColor kingSq).contains sq = true →
          (rook_power kingSq).contains sq = true := by
        intro sq hlp
        unfold lance_power rook_power power at *
        rw [BitBoard.contains_buildFromPred] at hlp ⊢
        unfold Spec.attacks at hlp ⊢
        have hStepL : Spec.stepDirs kingColor .lance = [] := by cases kingColor <;> rfl
        have hStepR : Spec.stepDirs .black .rook = [] := rfl
        simp only [hStepL, hStepR, List.any_nil, Bool.false_or, List.any_eq_true] at hlp ⊢
        rcases hlp with ⟨d, hd, hray⟩
        refine ⟨d, ?_, hray⟩
        cases kingColor <;> simp [Spec.slideDirs, Color.isBlack] at hd ⊢ <;> subst hd <;> simp
      let ortho_att := pos.color_bb kingColor.opposite &&& rook_power kingSq
      let diag_att := pos.color_bb kingColor.opposite &&& bishop_power kingSq
      have hLEq : (if !ortho_att.isEmpty then pos.kind_bb .lance &&& ortho_att &&& lance_power kingColor kingSq else BitBoard.EMPTY) = lance_attackers := by
        rw [BitBoard.if_not_isEmpty_and3]
        ext sq
        simp only [ortho_att, lance_attackers, PositionAux.bitboard, BitBoard.contains_and]
        cases hlp : (lance_power kingColor kingSq).contains sq
        · simp
        · simp [hLanceSubRook sq hlp]
      have hBEq : (if !diag_att.isEmpty then pos.bishopish &&& diag_att else BitBoard.EMPTY) = bishop_attackers := by
        rw [BitBoard.if_not_isEmpty_and]
        ext sq
        simp [diag_att, bishop_attackers, Bool.and_assoc]
      have hREq : (if !ortho_att.isEmpty then pos.rookish &&& ortho_att else BitBoard.EMPTY) = rook_attackers := by
        rw [BitBoard.if_not_isEmpty_and]
        ext sq
        simp [ortho_att, rook_attackers, Bool.and_assoc]
      have hOuterEq :
          ((if (pos.color_bb blockerColor).isEmpty then BitBoard.EMPTY
            else if (ortho_att ||| diag_att).isEmpty then BitBoard.EMPTY
            else if ((lance_attackers ||| bishop_attackers) ||| rook_attackers).isEmpty then BitBoard.EMPTY
            else
              rook_attackers.foldSquares
                (bishop_attackers.foldSquares
                  (lance_attackers.foldSquares BitBoard.EMPTY (stepPin (rook_between kingSq)))
                  (stepPin (bishop_between kingSq)))
                (stepPin (rook_between kingSq))).contains b) =
          ((rook_attackers.foldSquares
              (bishop_attackers.foldSquares
                (lance_attackers.foldSquares BitBoard.EMPTY (stepPin (rook_between kingSq)))
                (stepPin (bishop_between kingSq)))
              (stepPin (rook_between kingSq))).contains b) := by
        by_cases hbe : (pos.color_bb blockerColor).isEmpty = true
        · simp only [hbe, ↓reduceIte, BitBoard.contains_empty]
          rw [foldSquares_or_contains _ _ _ _ (hStep (rook_between kingSq)),
              foldSquares_or_contains _ _ _ _ (hStep (bishop_between kingSq)),
              foldSquares_or_contains _ _ _ _ (hStep (rook_between kingSq))]
          have hnb : (pos.color_bb blockerColor).contains b = false :=
            (BitBoard.isEmpty_eq_true_iff _).mp hbe b
          have hPredF : ∀ betFn a, predPin betFn a b = false := by
            intro betFn a
            simp only [predPin, hnb, Bool.false_eq_true, false_and, and_false, decide_false]
          simp [hPredF]
        · have hbeF : (pos.color_bb blockerColor).isEmpty = false := Bool.eq_false_iff.mpr hbe
          simp only [hbeF, Bool.false_eq_true, ↓reduceIte]
          by_cases hode : (ortho_att ||| diag_att).isEmpty = true
          · simp only [hode, ↓reduceIte, BitBoard.contains_empty]
            rw [foldSquares_or_contains _ _ _ _ (hStep (rook_between kingSq)),
                foldSquares_or_contains _ _ _ _ (hStep (bishop_between kingSq)),
                foldSquares_or_contains _ _ _ _ (hStep (rook_between kingSq))]
            symm
            apply Bool.eq_false_iff.mpr
            intro hOr
            simp only [BitBoard.contains_empty, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
              BitBoard.mem_toList] at hOr
            have hNotOD := (BitBoard.isEmpty_eq_true_iff _).mp hode
            rcases hOr with (⟨a, ha, _⟩ | ⟨a, ha, _⟩) | ⟨a, ha, _⟩
            · simp only [lance_attackers, PositionAux.bitboard, BitBoard.contains_and, Bool.and_eq_true] at ha
              have hr := hLanceSubRook a ha.2
              have hf := hNotOD a; simp [ortho_att, ha.1.2, hr] at hf
            · simp only [bishop_attackers, BitBoard.contains_and, Bool.and_eq_true] at ha
              have hf := hNotOD a; simp [diag_att, ha.1.2, ha.2] at hf
            · simp only [rook_attackers, BitBoard.contains_and, Bool.and_eq_true] at ha
              have hf := hNotOD a; simp [ortho_att, ha.1.2, ha.2] at hf
          · have hodeF : (ortho_att ||| diag_att).isEmpty = false := Bool.eq_false_iff.mpr hode
            simp only [hodeF, Bool.false_eq_true, ↓reduceIte]
            by_cases hae : ((lance_attackers ||| bishop_attackers) ||| rook_attackers).isEmpty = true
            · simp only [hae, ↓reduceIte, BitBoard.contains_empty]
              rw [foldSquares_or_contains _ _ _ _ (hStep (rook_between kingSq)),
                  foldSquares_or_contains _ _ _ _ (hStep (bishop_between kingSq)),
                  foldSquares_or_contains _ _ _ _ (hStep (rook_between kingSq))]
              symm
              apply Bool.eq_false_iff.mpr
              intro hOr
              simp only [BitBoard.contains_empty, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
                BitBoard.mem_toList] at hOr
              rcases hOr with (⟨a, ha, _⟩ | ⟨a, ha, _⟩) | ⟨a, ha, _⟩
              · have hf := (BitBoard.isEmpty_eq_true_iff _).mp hae a; simp [ha] at hf
              · have hf := (BitBoard.isEmpty_eq_true_iff _).mp hae a; simp [ha] at hf
              · have hf := (BitBoard.isEmpty_eq_true_iff _).mp hae a; simp [ha] at hf
            · have haeF : ((lance_attackers ||| bishop_attackers) ||| rook_attackers).isEmpty = false :=
                Bool.eq_false_iff.mpr hae
              simp [haeF]
      change (if (pos.color_bb blockerColor).isEmpty then BitBoard.EMPTY
            else if (ortho_att ||| diag_att).isEmpty then BitBoard.EMPTY
            else if (((if !ortho_att.isEmpty then pos.kind_bb .lance &&& ortho_att &&& lance_power kingColor kingSq else BitBoard.EMPTY) |||
                      (if !diag_att.isEmpty then pos.bishopish &&& diag_att else BitBoard.EMPTY)) |||
                     (if !ortho_att.isEmpty then pos.rookish &&& ortho_att else BitBoard.EMPTY)).isEmpty then BitBoard.EMPTY
            else
              (if !ortho_att.isEmpty then pos.rookish &&& ortho_att else BitBoard.EMPTY).foldSquares
                ((if !diag_att.isEmpty then pos.bishopish &&& diag_att else BitBoard.EMPTY).foldSquares
                  ((if !ortho_att.isEmpty then pos.kind_bb .lance &&& ortho_att &&& lance_power kingColor kingSq else BitBoard.EMPTY).foldSquares
                    BitBoard.EMPTY (stepPin (rook_between kingSq)))
                  (stepPin (bishop_between kingSq)))
                (stepPin (rook_between kingSq))).contains b = true ↔ _
      rw [hLEq, hBEq, hREq, hOuterEq,
          foldSquares_or_contains _ _ _ _ (hStep (rook_between kingSq)),
          foldSquares_or_contains _ _ _ _ (hStep (bishop_between kingSq)),
          foldSquares_or_contains _ _ _ _ (hStep (rook_between kingSq))]
      dsimp only [lance_attackers, bishop_attackers, rook_attackers]
      simp only [BitBoard.contains_empty, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
        BitBoard.mem_toList, predPin, decide_eq_true_eq, Option.some.injEq, exists_eq_left']
      constructor
      · intro hDisj
        rcases hDisj with (⟨attSq, hAttIn, hBetB, _, hBlkB, hUniq⟩ |
                           ⟨attSq, hAttIn, hBetB, _, hBlkB, hUniq⟩) |
                          ⟨attSq, hAttIn, hBetB, _, hBlkB, hUniq⟩
        · -- Lance attacker
          rw [BitBoard.contains_and, Bool.and_eq_true, contains_bitboard, beq_iff_eq] at hAttIn
          have hEqBet := lance_power_rook_between hAttIn.2
          rw [hEqBet b] at hBetB
          refine ⟨hBlkB, attSq, .lance, hAttIn.1, hAttIn.2, hBetB, ?_⟩
          intro m hm hocc
          exact hUniq m (by rw [hEqBet m]; exact hm) (by simpa using hocc)
        · -- Bishop / ProBishop attacker
          simp only [BitBoard.contains_and, Bool.and_eq_true] at hAttIn
          rcases hAttIn with ⟨⟨hBish, hColAtt⟩, hBishPow⟩
          have hEqBet := bishop_power_bishop_between hBishPow
          rw [hEqBet b] at hBetB
          simp only [PositionAux.bishopish, BitBoard.contains_buildFromPred] at hBish
          cases hCell : pos.spec.board attSq with
          | empty => simp [hCell, Cell.kind?] at hBish
          | stone => simp [hCell, Cell.kind?] at hBish
          | piece c k =>
              have hc : c = kingColor.opposite := by
                rw [contains_color_bb] at hColAtt
                rw [hCell] at hColAtt
                cases kingColor <;> cases c <;> simp [Color.opposite, Color.isBlack, Cell.isBlack, Cell.isWhite] at hColAtt ⊢
              subst hc
              have hk : k = .bishop ∨ k = .proBishop := by
                rw [hCell] at hBish
                cases k <;> simp [Cell.kind?, PositionAux.isBishopishKind] at hBish ⊢
              have hPowK : (power kingColor kingSq k).contains attSq = true := by
                rcases hk with rfl | rfl
                · unfold bishop_power at hBishPow
                  unfold power at hBishPow ⊢
                  rw [BitBoard.contains_buildFromPred] at hBishPow ⊢
                  rwa [bishop_attacks_color_indep]
                · unfold power
                  rw [BitBoard.contains_buildFromPred, proBishop_attacks_eq]
                  unfold bishop_power power at hBishPow
                  rw [BitBoard.contains_buildFromPred] at hBishPow
                  rw [bishop_attacks_color_indep _ kingColor, hBishPow]
                  rfl
              refine ⟨hBlkB, attSq, k, hCell, hPowK, hBetB, ?_⟩
              intro m hm hocc
              exact hUniq m (by rw [hEqBet m]; exact hm) (by simpa using hocc)
        · -- Rook / ProRook attacker
          simp only [BitBoard.contains_and, Bool.and_eq_true] at hAttIn
          rcases hAttIn with ⟨⟨hRook, hColAtt⟩, hRookPow⟩
          have hEqBet := rook_power_rook_between hRookPow
          rw [hEqBet b] at hBetB
          simp only [PositionAux.rookish, BitBoard.contains_buildFromPred] at hRook
          cases hCell : pos.spec.board attSq with
          | empty => simp [hCell, Cell.kind?] at hRook
          | stone => simp [hCell, Cell.kind?] at hRook
          | piece c k =>
              have hc : c = kingColor.opposite := by
                rw [contains_color_bb] at hColAtt
                rw [hCell] at hColAtt
                cases kingColor <;> cases c <;> simp [Color.opposite, Color.isBlack, Cell.isBlack, Cell.isWhite] at hColAtt ⊢
              subst hc
              have hk : k = .rook ∨ k = .proRook := by
                rw [hCell] at hRook
                cases k <;> simp [Cell.kind?, PositionAux.isRookishKind] at hRook ⊢
              have hPowK : (power kingColor kingSq k).contains attSq = true := by
                rcases hk with rfl | rfl
                · unfold rook_power at hRookPow
                  unfold power at hRookPow ⊢
                  rw [BitBoard.contains_buildFromPred] at hRookPow ⊢
                  rwa [rook_attacks_color_indep]
                · unfold power
                  rw [BitBoard.contains_buildFromPred, proRook_attacks_eq]
                  unfold rook_power power at hRookPow
                  rw [BitBoard.contains_buildFromPred] at hRookPow
                  rw [rook_attacks_color_indep _ kingColor, hRookPow]
                  rfl
              refine ⟨hBlkB, attSq, k, hCell, hPowK, hBetB, ?_⟩
              intro m hm hocc
              exact hUniq m (by rw [hEqBet m]; exact hm) (by simpa using hocc)
      · rintro ⟨hBlkB, attSq, attKind, hAttCell, hPowAtt, hBetB, hUniq⟩
        have hOccB : pos.occupied_bb.contains b = true := by
          rw [contains_color_bb] at hBlkB
          rw [contains_occupied_bb]
          cases hcb : pos.spec.board b with
          | empty => cases blockerColor <;> simp [hcb, Color.isBlack, Cell.isBlack, Cell.isWhite] at hBlkB
          | stone => rfl
          | piece _ _ => rfl
        have hColAtt : (pos.color_bb kingColor.opposite).contains attSq = true := by
          rw [contains_color_bb, hAttCell]
          cases kingColor <;> simp [Color.opposite, Color.isBlack, Cell.isBlack, Cell.isWhite]
        have ⟨_, hCases⟩ := line_piece_power_of_between kingColor attKind kingSq attSq b hPowAtt hBetB
        rcases hCases with ⟨rfl, hLancePow⟩ | ⟨hBishKind, hBishPow⟩ | ⟨hRookKind, hRookPow⟩
        · left; left
          have hEqBet := lance_power_rook_between hLancePow
          refine ⟨attSq, ?_, ?_, hOccB, hBlkB, ?_⟩
          · simp [hAttCell, hLancePow]
          · rw [hEqBet b]; exact hBetB
          · intro m hm hocc
            rw [hEqBet m] at hm
            exact hUniq m hm (by simpa using hocc)
        · left; right
          have hEqBet := bishop_power_bishop_between hBishPow
          refine ⟨attSq, ?_, ?_, hOccB, hBlkB, ?_⟩
          · simp [PositionAux.bishopish, hAttCell, Cell.kind?, hBishKind, hColAtt, hBishPow]
          · rw [hEqBet b]; exact hBetB
          · intro m hm hocc
            rw [hEqBet m] at hm
            exact hUniq m hm (by simpa using hocc)
        · right
          have hEqBet := rook_power_rook_between hRookPow
          refine ⟨attSq, ?_, ?_, hOccB, hBlkB, ?_⟩
          · simp [PositionAux.rookish, hAttCell, Cell.kind?, hRookKind, hColAtt, hRookPow]
          · rw [hEqBet b]; exact hBetB
          · intro m hm hocc
            rw [hEqBet m] at hm
            exact hUniq m hm (by simpa using hocc)

-- ============================================================================
-- 4. Post-Move Board Lemmas: Drop & Move Safety + Check Characterization
-- ============================================================================

theorem betweenPred_irrefl_left (a b : Square) : betweenPred a b a = false := by
  cases h : betweenPred a b a
  · rfl
  · exfalso; exact (ne_endpoints_of_betweenPred h).1 rfl

theorem betweenPred_irrefl_right (a b : Square) : betweenPred a b b = false := by
  rw [betweenPred_symm]
  exact betweenPred_irrefl_left b a

theorem attacks_mono_empty {b1 b2 : Square → Cell}
    (hMono : ∀ m, (b1 m == .empty) = true → (b2 m == .empty) = true)
    {c : Color} {k : Kind} {src dst : Square}
    (hAtt : Spec.attacks b1 c k src dst = true) :
    Spec.attacks b2 c k src dst = true := by
  rw [attacks_eq_power_and_clear] at hAtt ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hAtt ⊢
  refine ⟨hAtt.1, ?_⟩
  intro m hm
  rcases hAtt.2 m hm with hnb | he1
  · left; exact hnb
  · right; exact hMono m he1

theorem drop_preserves_black_king_safe {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec)
    (dst : Square) (k : Kind) (hk : k.isHandKind = true) :
    let board' := fun sq => if sq == dst then Cell.piece .black k else pos.spec.board sq
    Spec.isKingAttacked board' .black = false := by
  intro board'
  have hkNeKing : k ≠ .king := by
    intro h; subst h; simp [Kind.isHandKind] at hk
  cases hAtt : Spec.isKingAttacked board' .black
  · rfl
  · exfalso
    unfold Spec.isKingAttacked at hAtt
    rw [List.any_eq_true] at hAtt
    rcases hAtt with ⟨bk, _, hbkConj⟩
    rw [Bool.and_eq_true, beq_iff_eq] at hbkConj
    rcases hbkConj with ⟨hbkCell, hSqAtt⟩
    have hbkNe : bk ≠ dst := by
      intro heq; subst heq
      simp [board'] at hbkCell
      exact hkNeKing hbkCell
    have hbkOrig : pos.spec.board bk = .piece .black .king := by
      simpa [board', hbkNe] using hbkCell
    unfold Spec.isSquareAttackedBy at hSqAtt
    rw [List.any_eq_true] at hSqAtt
    rcases hSqAtt with ⟨a, _, haAtt⟩
    have haNe : a ≠ dst := by
      intro heq; subst heq
      simp [board', Color.opposite] at haAtt
    have haOrig : board' a = pos.spec.board a := by
      simp [board', haNe]
    rw [haOrig] at haAtt
    cases hCellA : pos.spec.board a with
    | empty => simp [hCellA] at haAtt
    | stone => simp [hCellA] at haAtt
    | piece ca ka =>
        rw [hCellA] at haAtt
        simp only [Color.opposite, Bool.and_eq_true, beq_iff_eq] at haAtt
        rcases haAtt with ⟨rfl, hRay⟩
        have hMono : ∀ m, (board' m == .empty) = true → (pos.spec.board m == .empty) = true := by
          intro m hm
          by_cases hmd : m = dst
          · subst hmd; simp [board'] at hm
          · simpa [board', hmd] using hm
        have hPre := attacks_mono_empty hMono hRay
        rw [no_pre_attack_black_king hValid hbkOrig hCellA] at hPre
        contradiction

theorem drop_checks_white_eq {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec)
    (dst : Square) (k : Kind) (hEmpty : pos.spec.board dst = .empty) :
    let board' := fun sq => if sq == dst then Cell.piece .black k else pos.spec.board sq
    Spec.isKingAttacked board' .white = Spec.attacks pos.spec.board .white k pos.white_king_pos dst := by
  intro board'
  have ⟨hwkAt, hwkUniq, _⟩ := white_king_pos_spec hValid
  let wk := pos.white_king_pos
  change pos.spec.board wk = .piece .white .king at hwkAt
  have hwkNeDst : wk ≠ dst := by
    intro heq; rw [heq, hEmpty] at hwkAt; cases hwkAt
  have hMono : ∀ m, (board' m == .empty) = true → (pos.spec.board m == .empty) = true := by
    intro m hm
    by_cases hmd : m = dst
    · subst hmd; simp [board'] at hm
    · simpa [board', hmd] using hm
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hCheck
    unfold Spec.isKingAttacked at hCheck
    rw [List.any_eq_true] at hCheck
    rcases hCheck with ⟨ksq, _, hksq⟩
    rw [Bool.and_eq_true, beq_iff_eq] at hksq
    rcases hksq with ⟨hksqCell, hSqAtt⟩
    have hksqNeDst : ksq ≠ dst := by
      intro heq; subst heq; simp [board'] at hksqCell
    have hksqOrig : pos.spec.board ksq = .piece .white .king := by
      simpa [board', hksqNeDst] using hksqCell
    have hksqEq : ksq = wk := (hwkUniq ksq).mp hksqOrig
    subst ksq
    unfold Spec.isSquareAttackedBy at hSqAtt
    rw [List.any_eq_true] at hSqAtt
    rcases hSqAtt with ⟨a, _, haAtt⟩
    by_cases haDst : a = dst
    · subst haDst
      simp only [board', beq_self_eq_true, ↓reduceIte, Color.opposite, Bool.true_and] at haAtt
      rw [attacks_opposite_symm pos.spec.board .white k wk a]
      dsimp only [Color.opposite]
      rw [attacks_eq_power_and_clear] at haAtt ⊢
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at haAtt ⊢
      refine ⟨haAtt.1, ?_⟩
      intro m hm
      rcases haAtt.2 m hm with hnb | hem
      · left; exact hnb
      · right; exact hMono m hem
    · have haOrig : board' a = pos.spec.board a := by simp [board', haDst]
      rw [haOrig] at haAtt
      cases hCellA : pos.spec.board a with
      | empty => simp [hCellA] at haAtt
      | stone => simp [hCellA] at haAtt
      | piece ca ka =>
          rw [hCellA] at haAtt
          simp only [Color.opposite, Bool.and_eq_true, beq_iff_eq] at haAtt
          rcases haAtt with ⟨rfl, hRay⟩
          have hPre := attacks_mono_empty hMono hRay
          rw [no_pre_attack_white_king hValid hCellA] at hPre
          contradiction
  · intro hRev
    unfold Spec.isKingAttacked
    rw [List.any_eq_true]
    refine ⟨wk, Square.mem_allSquares wk, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq]
    refine ⟨by simp [board', hwkNeDst, hwkAt], ?_⟩
    unfold Spec.isSquareAttackedBy
    rw [List.any_eq_true]
    refine ⟨dst, Square.mem_allSquares dst, ?_⟩
    simp only [board', beq_self_eq_true, ↓reduceIte, Color.opposite, Bool.true_and]
    rw [attacks_opposite_symm pos.spec.board .white k wk dst] at hRev
    dsimp only [Color.opposite] at hRev
    rw [attacks_eq_power_and_clear] at hRev ⊢
    simp only [Bool.and_eq_true, List.all_eq_true] at hRev ⊢
    refine ⟨hRev.1, ?_⟩
    intro m hm
    cases hbm : betweenPred dst wk m
    · simp
    · simp only [Bool.not_true, Bool.false_or]
      have hmOrig := hRev.2 m hm
      rw [hbm, Bool.not_true, Bool.false_or] at hmOrig
      have hmNeDst : m ≠ dst := by
        intro heq; subst m
        rw [betweenPred_irrefl_left dst wk] at hbm
        contradiction
      simp [hmNeDst, beq_iff_eq.mp hmOrig]

/-- Post-move board constructor for moving a Black piece from `src` to `dst` as `fk`. -/
def moveBoard (board : Square → Cell) (src dst : Square) (fk : Kind) : Square → Cell :=
  fun sq =>
    if sq == dst then .piece .black fk
    else if sq == src then .empty
    else board sq

/-- Non-king Black move leaves Black's king safe iff `dst` passes `restrict_by_pin`. -/
theorem non_king_move_black_safe_iff {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec)
    {src dst : Square} {k fk : Kind}
    (hSrc : pos.spec.board src = .piece .black k)
    (hkNeKing : k ≠ .king)
    (hfkNeKing : fk ≠ .king)
    (hDstOk : (!(pos.color_bb_and_stone .black).contains dst) = true)
    (hMove : Spec.attacks pos.spec.board .black k src dst = true) :
    let pbb := Generated.compute_pinned_bb pos .black .black
    Spec.isKingAttacked (moveBoard pos.spec.board src dst fk) .black = false ↔
      (Generated.restrict_by_pin pos.black_king_pos pbb src BitBoard.FULL).contains dst = true := by
  intro pbb
  have hSrcNeDst : src ≠ dst := by
    intro heq; subst heq
    rw [attacks_irreflexive] at hMove; contradiction
  let board' := moveBoard pos.spec.board src dst fk
  cases hBkOpt : pos.black_king_pos with
  | none =>
      have hNoBk := (black_king_pos_none_iff hValid).mp hBkOpt
      have hSafe : Spec.isKingAttacked board' .black = false := by
        cases hc : Spec.isKingAttacked board' .black
        · rfl
        · exfalso
          unfold Spec.isKingAttacked at hc
          rw [List.any_eq_true] at hc
          rcases hc with ⟨ksq, _, hksq⟩
          rw [Bool.and_eq_true, beq_iff_eq] at hksq
          unfold board' moveBoard at hksq
          by_cases hd : ksq == dst
          · simp [hd, hfkNeKing] at hksq
          · by_cases hs : ksq == src
            · simp [hd, hs] at hksq
            · simp [hd, hs] at hksq
              exact hNoBk ksq hksq.1
      have hPinEmpty : pbb.contains src = false := by
        cases hp : pbb.contains src
        · rfl
        · exfalso
          rcases (contains_compute_pinned_bb_iff pos .black .black src).mp hp with ⟨bk, hkp, _⟩
          have : pos.black_king_pos = some bk := hkp
          rw [hBkOpt] at this; contradiction
      unfold Generated.restrict_by_pin
      dsimp only [board'] at hSafe
      simp [hSafe, hPinEmpty]
  | some bk =>
      have hBkAt : pos.spec.board bk = .piece .black .king :=
        (black_king_pos_some_iff hValid bk).mp hBkOpt
      have hBkNeSrc : bk ≠ src := by
        intro heq; rw [heq, hSrc] at hBkAt; cases hBkAt; exact hkNeKing rfl
      have hBkNeDst : bk ≠ dst := by
        intro heq; rw [← heq] at hDstOk
        rw [not_contains_color_bb_and_stone_black, hBkAt] at hDstOk
        contradiction
      have hBoard'Bk : ∀ ksq, (board' ksq = .piece .black .king) ↔ ksq = bk := by
        intro ksq
        constructor
        · intro hk
          unfold board' moveBoard at hk
          by_cases hd : ksq == dst
          · simp [hd, hfkNeKing] at hk
          · by_cases hs : ksq == src
            · simp [hd, hs] at hk
            · simp [hd, hs] at hk
              exact hValid.blackKingUnique ksq bk hk hBkAt
        · rintro rfl
          unfold board' moveBoard
          simp [hBkNeDst, hBkNeSrc, hBkAt]
      unfold Generated.restrict_by_pin
      dsimp only
      constructor
      · intro hSafe
        cases hPinned : pbb.contains src
        · simp
        · simp only [↓reduceIte, BitBoard.contains_and, BitBoard.contains_full, Bool.true_and]
          cases hRay : (BitBoard.rayFrom bk src).contains dst
          · exfalso
            rcases (contains_compute_pinned_bb_iff pos .black .black src).mp hPinned with
              ⟨bk', hkp', _, attSq, attKind, hAttCell, hPowAtt, hBetSrc, hUniq⟩
            have hbkEq : bk' = bk := by
              have : pos.black_king_pos = some bk' := hkp'
              exact Option.some.inj (this.symm.trans hBkOpt)
            subst bk'
            dsimp only [Color.opposite] at hAttCell
            have hAttOcc : (pos.spec.board attSq == .empty) = false := by simp [hAttCell]
            have hNotAttOrBet : ¬(dst = attSq ∨ betweenPred bk attSq dst = true) := by
              intro hOr
              have hIn := (rayFrom_iff_att_or_between_of_attacks hBetSrc hAttOcc hMove).mpr hOr
              rw [hRay] at hIn; contradiction
            have hDstNeAtt : dst ≠ attSq := fun h => hNotAttOrBet (Or.inl h)
            have hNotBetDst : betweenPred bk attSq dst = false := by
              cases hb : betweenPred bk attSq dst
              · rfl
              · exfalso; exact hNotAttOrBet (Or.inr hb)
            have hAttNeSrc : attSq ≠ src := by
              intro heq; rw [heq, hSrc] at hAttCell; cases hAttCell
            have hCheck : Spec.isKingAttacked board' .black = true := by
              unfold Spec.isKingAttacked
              rw [List.any_eq_true]
              refine ⟨bk, Square.mem_allSquares bk, ?_⟩
              rw [Bool.and_eq_true, beq_iff_eq]
              refine ⟨(hBoard'Bk bk).mpr rfl, ?_⟩
              unfold Spec.isSquareAttackedBy
              rw [List.any_eq_true]
              refine ⟨attSq, Square.mem_allSquares attSq, ?_⟩
              have hAttAfter : board' attSq = .piece .white attKind := by
                unfold board' moveBoard
                simp [Ne.symm hDstNeAtt, hAttNeSrc, hAttCell]
              rw [hAttAfter]
              simp only [Color.opposite, beq_self_eq_true, Bool.true_and]
              rw [attacks_eq_power_and_clear, Bool.and_eq_true, List.all_eq_true]
              have hPowSymm : (power .white attSq attKind).contains bk = true := by
                have hs := power_opposite_symm .black attKind bk attSq
                dsimp only [Color.opposite] at hs
                rwa [← hs]
              refine ⟨hPowSymm, ?_⟩
              intro m _
              rw [betweenPred_symm]
              cases hbm : betweenPred bk attSq m
              · simp
              · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
                have hmNeDst : m ≠ dst := by
                  intro heq; subst heq; rw [hNotBetDst] at hbm; contradiction
                unfold board' moveBoard
                simp only [beq_false_of_ne hmNeDst, Bool.false_eq_true, ↓reduceIte]
                by_cases hms : m == src
                · simp [hms]
                · simp only [hms, Bool.false_eq_true, ↓reduceIte]
                  cases hcm : pos.spec.board m with
                  | empty => rfl
                  | stone =>
                      exfalso
                      have := hUniq m hbm (by simp [hcm, Cell.isOccupied])
                      exact hms (beq_iff_eq.mpr this)
                  | piece _ _ =>
                      exfalso
                      have := hUniq m hbm (by simp [hcm, Cell.isOccupied])
                      exact hms (beq_iff_eq.mpr this)
            rw [hSafe] at hCheck; contradiction
          · rfl
      · intro hPinOk
        cases hCheck : Spec.isKingAttacked board' .black
        · rfl
        · exfalso
          unfold Spec.isKingAttacked at hCheck
          rw [List.any_eq_true] at hCheck
          rcases hCheck with ⟨ksq, _, hksq⟩
          rw [Bool.and_eq_true, beq_iff_eq] at hksq
          have hksqEq : ksq = bk := (hBoard'Bk ksq).mp hksq.1
          subst ksq
          have hSqAtt := hksq.2
          unfold Spec.isSquareAttackedBy at hSqAtt
          rw [List.any_eq_true] at hSqAtt
          rcases hSqAtt with ⟨attSq, _, hAttB⟩
          have hAttNeDst : attSq ≠ dst := by
            intro heq; subst heq
            unfold board' moveBoard at hAttB
            simp [Color.opposite] at hAttB
          have hAttNeSrc : attSq ≠ src := by
            intro heq; subst attSq
            unfold board' moveBoard at hAttB
            simp [hSrcNeDst] at hAttB
          have hAttOrig : board' attSq = pos.spec.board attSq := by
            unfold board' moveBoard
            simp [hAttNeDst, hAttNeSrc]
          rw [hAttOrig] at hAttB
          cases hCellAtt : pos.spec.board attSq with
          | empty => simp [hCellAtt] at hAttB
          | stone => simp [hCellAtt] at hAttB
          | piece ca attKind =>
              rw [hCellAtt] at hAttB
              simp only [Color.opposite, Bool.and_eq_true, beq_iff_eq] at hAttB
              rcases hAttB with ⟨rfl, hRayAfter⟩
              have hPreFalse := no_pre_attack_black_king hValid hBkAt hCellAtt
              rw [attacks_eq_power_and_clear, Bool.and_eq_true, List.all_eq_true] at hRayAfter
              rcases hRayAfter with ⟨hPowW, hClearAfter⟩
              have hPowB : (power .black bk attKind).contains attSq = true := by
                have hs := power_opposite_symm .black attKind bk attSq
                dsimp only [Color.opposite] at hs
                rw [hs]
                exact hPowW
              have hExistsBlocked : ∃ m0, betweenPred bk attSq m0 = true ∧ (pos.spec.board m0).isOccupied = true := by
                apply Classical.byContradiction
                intro hNone
                have hClearBefore : Spec.attacks pos.spec.board .white attKind attSq bk = true := by
                  rw [attacks_eq_power_and_clear, Bool.and_eq_true, List.all_eq_true]
                  refine ⟨hPowW, ?_⟩
                  intro m _
                  rw [betweenPred_symm]
                  cases hbm : betweenPred bk attSq m
                  · simp
                  · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
                    cases hcm : pos.spec.board m with
                    | empty => rfl
                    | stone => exfalso; exact hNone ⟨m, hbm, by simp [hcm, Cell.isOccupied]⟩
                    | piece _ _ => exfalso; exact hNone ⟨m, hbm, by simp [hcm, Cell.isOccupied]⟩
                rw [hPreFalse] at hClearBefore; contradiction
              rcases hExistsBlocked with ⟨m0, hBetM0, hOccM0⟩
              have hEveryOccIsSrc : ∀ m, betweenPred bk attSq m = true → (pos.spec.board m).isOccupied = true → m = src := by
                intro m hbm hoccm
                have hca := hClearAfter m (Square.mem_allSquares m)
                rw [betweenPred_symm, hbm] at hca
                simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hca
                unfold board' moveBoard at hca
                by_cases hmd : m == dst
                · simp [hmd] at hca
                · by_cases hms : m == src
                  · exact eq_of_beq hms
                  · simp [hmd, hms] at hca
                    rw [hca] at hoccm; contradiction
              have hm0Eq : m0 = src := hEveryOccIsSrc m0 hBetM0 hOccM0
              subst m0
              have hSrcPinned : pbb.contains src = true := by
                rw [contains_compute_pinned_bb_iff]
                refine ⟨bk, hBkOpt, ?_, attSq, attKind, hCellAtt, hPowB, hBetM0, hEveryOccIsSrc⟩
                simp [Color.isBlack, hSrc, Cell.isBlack]
              have hNotBetDst : betweenPred bk attSq dst = false := by
                cases hbd : betweenPred bk attSq dst
                · rfl
                · exfalso
                  have hca := hClearAfter dst (Square.mem_allSquares dst)
                  rw [betweenPred_symm, hbd] at hca
                  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hca
                  unfold board' moveBoard at hca
                  simp at hca
              have hAttOcc : (pos.spec.board attSq == .empty) = false := by simp [hCellAtt]
              have hDstNotInRay : (BitBoard.rayFrom bk src).contains dst = false := by
                cases hr : (BitBoard.rayFrom bk src).contains dst
                · rfl
                · exfalso
                  rcases (rayFrom_iff_att_or_between_of_attacks hBetM0 hAttOcc hMove).mp hr with rfl | hbd
                  · exact hAttNeDst rfl
                  · rw [hNotBetDst] at hbd; contradiction
              simp [hSrcPinned, hDstNotInRay] at hPinOk

/-- `Generated.is_black_king_attacked_after_move` matches `Spec.isKingAttacked board' .black`
    when Black's king moves from `king_src` to `king_dst ≠ white_king_pos`. -/
theorem king_move_black_attacked_eq {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec)
    {king_src king_dst : Square}
    (hSrc : pos.spec.board king_src = .piece .black .king)
    (hNe : king_src ≠ king_dst)
    (hDstNeWk : king_dst ≠ pos.white_king_pos) :
    let board' := moveBoard pos.spec.board king_src king_dst .king
    Generated.is_black_king_attacked_after_move pos king_src king_dst =
      Spec.isKingAttacked board' .black := by
  intro board'
  have ⟨hwkAt, _, _⟩ := white_king_pos_spec hValid
  have hBoard'Bk : ∀ ksq, (board' ksq = .piece .black .king) ↔ ksq = king_dst := by
    intro ksq
    constructor
    · intro hk
      unfold board' moveBoard at hk
      by_cases hd : ksq == king_dst
      · exact eq_of_beq hd
      · by_cases hs : ksq == king_src
        · simp [hd, hs] at hk
        · simp [hd, hs] at hk
          have heq := hValid.blackKingUnique ksq king_src hk hSrc
          exfalso; exact hs (beq_iff_eq.mpr heq)
    · rintro rfl
      unfold board' moveBoard
      simp
  let occ_after := (pos.occupied_bb.without king_src).withSq king_dst
  let white_after := pos.white_bb.without king_dst
  have hOccEq : ∀ m, (occBoard occ_after m == .empty) = (board' m == .empty) := by
    intro m
    unfold occBoard occ_after board' moveBoard
    by_cases hd : m == king_dst
    · have hm : m = king_dst := eq_of_beq hd
      subst hm; simp; rfl
    · by_cases hs : m == king_src
      · have hm : m = king_src := eq_of_beq hs
        subst hm; simp [hd]
      · simp only [BitBoard.contains_withSq, BitBoard.contains_without, contains_occupied_bb,
          hd, hs, Bool.or_false, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        cases pos.spec.board m <;> rfl
  have hWhiteAfter : ∀ a, white_after.contains a = (board' a).isWhite := by
    intro a
    unfold white_after board' moveBoard
    by_cases hd : a == king_dst
    · have ha : a = king_dst := eq_of_beq hd
      subst ha; simp [Cell.isWhite]
    · by_cases hs : a == king_src
      · have ha : a = king_src := eq_of_beq hs
        subst a; simp [hd, hSrc, Cell.isWhite]
      · simp [hd, hs, contains_white_bb]
  have hOrigKindOnWhite : ∀ a ak, board' a = .piece .white ak ↔
      (white_after.contains a = true ∧ pos.spec.board a = .piece .white ak) := by
    intro a ak
    constructor
    · intro hba
      have hw : white_after.contains a = true := by rw [hWhiteAfter, hba]; rfl
      have had : a ≠ king_dst := by
        intro heq; subst a; unfold white_after at hw; simp at hw
      have has : a ≠ king_src := by
        intro heq; subst a; unfold board' moveBoard at hba
        simp [hNe] at hba
      unfold board' moveBoard at hba
      simp only [beq_false_of_ne had, beq_false_of_ne has, Bool.false_eq_true, ↓reduceIte] at hba
      exact ⟨hw, hba⟩
    · rintro ⟨hw, hpa⟩
      have had : a ≠ king_dst := by
        intro heq; subst heq; unfold white_after at hw; simp at hw
      have has : a ≠ king_src := by
        intro heq; subst heq; rw [hSrc] at hpa; cases hpa
      unfold board' moveBoard
      simp [had, has, hpa]
  apply Bool.eq_iff_iff.mpr
  unfold Generated.is_black_king_attacked_after_move
  dsimp only
  simp only [Bool.or_eq_true, Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff,
    BitBoard.contains_and, Bool.and_eq_true]
  constructor
  · intro hHit
    unfold Spec.isKingAttacked
    rw [List.any_eq_true]
    refine ⟨king_dst, Square.mem_allSquares king_dst, ?_⟩
    rw [Bool.and_eq_true, beq_iff_eq]
    refine ⟨(hBoard'Bk king_dst).mpr rfl, ?_⟩
    unfold Spec.isSquareAttackedBy
    rw [List.any_eq_true]
    -- Helper: given an attacker `a` with `board' a = .piece .white ak` and `Spec.attacks board' .black ak king_dst a = true`
    have mkWitness : ∀ a ak, board' a = .piece .white ak →
        Spec.attacks board' .black ak king_dst a = true →
        ∃ sq ∈ Square.allSquares,
          (match board' sq with
           | .piece c k => (c == Color.black.opposite) && Spec.attacks board' c k sq king_dst
           | _ => false) = true := by
      intro a ak hba hAttRev
      refine ⟨a, Square.mem_allSquares a, ?_⟩
      rw [hba]
      simp only [Color.opposite, beq_self_eq_true, Bool.true_and]
      rw [attacks_opposite_symm board' .white ak a king_dst]
      exact hAttRev
    rcases hHit with (((((((⟨a, ⟨hp, hk⟩, hw⟩ | ⟨a, ⟨hp, hk⟩, hw⟩) | ⟨a, ⟨hp, hk⟩, hw⟩) |
                           ⟨a, ⟨hp, hg⟩, hw⟩) | hKingPow) |
                          ⟨a, ⟨⟨hp, hbr⟩, hpr⟩, hw⟩) |
                         ⟨a, ⟨hl, hk⟩, hw⟩) |
                        ⟨a, ⟨hb, hbi⟩, hw⟩) |
                       ⟨a, ⟨hr, hri⟩, hw⟩
    · -- Pawn
      rw [contains_kind_bb, beq_iff_eq] at hk
      have hpa : pos.spec.board a = .piece .white .pawn := by
        have hw' := hw; unfold white_after at hw'; simp only [BitBoard.contains_without, contains_white_bb, Bool.and_eq_true] at hw'
        cases hc : pos.spec.board a with
        | empty => simp [hc, Cell.isWhite] at hw'
        | stone => simp [hc, Cell.isWhite] at hw'
        | piece c k =>
            rw [hc] at hk hw'; cases c <;> simp [Cell.isWhite, Cell.kind?] at hk hw'; subst hk; rfl
      exact mkWitness a .pawn ((hOrigKindOnWhite a .pawn).mpr ⟨hw, hpa⟩)
        (by rw [attacks_non_line_eq_power _ .black .pawn rfl]; exact hp)
    · -- Knight
      rw [contains_kind_bb, beq_iff_eq] at hk
      have hpa : pos.spec.board a = .piece .white .knight := by
        have hw' := hw; unfold white_after at hw'; simp only [BitBoard.contains_without, contains_white_bb, Bool.and_eq_true] at hw'
        cases hc : pos.spec.board a with
        | empty => simp [hc, Cell.isWhite] at hw'
        | stone => simp [hc, Cell.isWhite] at hw'
        | piece c k =>
            rw [hc] at hk hw'; cases c <;> simp [Cell.isWhite, Cell.kind?] at hk hw'; subst hk; rfl
      exact mkWitness a .knight ((hOrigKindOnWhite a .knight).mpr ⟨hw, hpa⟩)
        (by rw [attacks_non_line_eq_power _ .black .knight rfl]; exact hp)
    · -- Silver
      rw [contains_kind_bb, beq_iff_eq] at hk
      have hpa : pos.spec.board a = .piece .white .silver := by
        have hw' := hw; unfold white_after at hw'; simp only [BitBoard.contains_without, contains_white_bb, Bool.and_eq_true] at hw'
        cases hc : pos.spec.board a with
        | empty => simp [hc, Cell.isWhite] at hw'
        | stone => simp [hc, Cell.isWhite] at hw'
        | piece c k =>
            rw [hc] at hk hw'; cases c <;> simp [Cell.isWhite, Cell.kind?] at hk hw'; subst hk; rfl
      exact mkWitness a .silver ((hOrigKindOnWhite a .silver).mpr ⟨hw, hpa⟩)
        (by rw [attacks_non_line_eq_power _ .black .silver rfl]; exact hp)
    · -- Goldish
      simp only [PositionAux.goldish, BitBoard.contains_buildFromPred] at hg
      have hw' := hw; unfold white_after at hw'; simp only [BitBoard.contains_without, contains_white_bb, Bool.and_eq_true] at hw'
      cases hc : pos.spec.board a with
      | empty => simp [hc, Cell.isWhite] at hw'
      | stone => simp [hc, Cell.isWhite] at hw'
      | piece c k =>
          rw [hc] at hg hw'
          cases c <;> simp [Cell.isWhite, Cell.kind?] at hw' hg
          exact mkWitness a k ((hOrigKindOnWhite a k).mpr ⟨hw, hc⟩)
            (by rw [goldish_attacks_eq_gold _ .black k hg, attacks_non_line_eq_power _ .black .gold rfl]; exact hp)
    · -- White King
      have hwkWhite : white_after.contains pos.white_king_pos = true := by
        unfold white_after
        simp [contains_white_bb, hwkAt, Cell.isWhite, beq_false_of_ne (Ne.symm hDstNeWk)]
      exact mkWitness pos.white_king_pos .king
        ((hOrigKindOnWhite pos.white_king_pos .king).mpr ⟨hwkWhite, hwkAt⟩)
        (by rw [attacks_non_line_eq_power _ .black .king rfl]; exact hKingPow)
    · -- King-step of ProBishop / ProRook
      simp only [BitBoard.contains_or, PositionAux.bishopish, PositionAux.rookish,
        PositionAux.kind_bb_promote_layer, BitBoard.contains_buildFromPred] at hbr hpr
      have hw' := hw; unfold white_after at hw'; simp only [BitBoard.contains_without, contains_white_bb, Bool.and_eq_true] at hw'
      cases hc : pos.spec.board a with
      | empty => simp [hc, Cell.isWhite] at hw'
      | stone => simp [hc, Cell.isWhite] at hw'
      | piece c k =>
          rw [hc] at hbr hpr hw'
          cases c <;> simp [Cell.isWhite] at hw'
          have hkCases : k = .proBishop ∨ k = .proRook := by
            cases k <;> simp [Cell.kind?, PositionAux.isBishopishKind, PositionAux.isRookishKind,
              PositionAux.isPromotedOrKingKind] at hbr hpr ⊢
          rcases hkCases with rfl | rfl
          · exact mkWitness a .proBishop ((hOrigKindOnWhite a .proBishop).mpr ⟨hw, hc⟩)
              (by rw [proBishop_attacks_eq, hp, Bool.or_true])
          · exact mkWitness a .proRook ((hOrigKindOnWhite a .proRook).mpr ⟨hw, hc⟩)
              (by rw [proRook_attacks_eq, hp, Bool.or_true])
    · -- Lance slide
      rw [contains_kind_bb, beq_iff_eq] at hk
      have hw' := hw; unfold white_after at hw'; simp only [BitBoard.contains_without, contains_white_bb, Bool.and_eq_true] at hw'
      have hpa : pos.spec.board a = .piece .white .lance := by
        cases hc : pos.spec.board a with
        | empty => simp [hc, Cell.isWhite] at hw'
        | stone => simp [hc, Cell.isWhite] at hw'
        | piece c k => rw [hc] at hk hw'; cases c <;> simp [Cell.isWhite, Cell.kind?] at hk hw'; subst hk; rfl
      unfold lance_reachable at hl
      rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq] at hl
      exact mkWitness a .lance ((hOrigKindOnWhite a .lance).mpr ⟨hw, hpa⟩) hl
    · -- Bishop / ProBishop slide
      simp only [PositionAux.bishopish, BitBoard.contains_buildFromPred] at hbi
      have hw' := hw; unfold white_after at hw'; simp only [BitBoard.contains_without, contains_white_bb, Bool.and_eq_true] at hw'
      unfold bishop_reachable at hb
      rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq] at hb
      cases hc : pos.spec.board a with
      | empty => simp [hc, Cell.isWhite] at hw'
      | stone => simp [hc, Cell.isWhite] at hw'
      | piece c k =>
          rw [hc] at hbi hw'; cases c <;> simp [Cell.isWhite] at hw'
          have hkCases : k = .bishop ∨ k = .proBishop := by
            cases k <;> simp [Cell.kind?, PositionAux.isBishopishKind] at hbi ⊢
          rcases hkCases with rfl | rfl
          · exact mkWitness a .bishop ((hOrigKindOnWhite a .bishop).mpr ⟨hw, hc⟩) hb
          · exact mkWitness a .proBishop ((hOrigKindOnWhite a .proBishop).mpr ⟨hw, hc⟩)
              (by rw [proBishop_attacks_eq, hb, Bool.true_or])
    · -- Rook / ProRook slide
      simp only [PositionAux.rookish, BitBoard.contains_buildFromPred] at hri
      have hw' := hw; unfold white_after at hw'; simp only [BitBoard.contains_without, contains_white_bb, Bool.and_eq_true] at hw'
      unfold rook_reachable at hr
      rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq] at hr
      cases hc : pos.spec.board a with
      | empty => simp [hc, Cell.isWhite] at hw'
      | stone => simp [hc, Cell.isWhite] at hw'
      | piece c k =>
          rw [hc] at hri hw'; cases c <;> simp [Cell.isWhite] at hw'
          have hkCases : k = .rook ∨ k = .proRook := by
            cases k <;> simp [Cell.kind?, PositionAux.isRookishKind] at hri ⊢
          rcases hkCases with rfl | rfl
          · exact mkWitness a .rook ((hOrigKindOnWhite a .rook).mpr ⟨hw, hc⟩) hr
          · exact mkWitness a .proRook ((hOrigKindOnWhite a .proRook).mpr ⟨hw, hc⟩)
              (by rw [proRook_attacks_eq, hr, Bool.true_or])
  · intro hCheck
    unfold Spec.isKingAttacked at hCheck
    rw [List.any_eq_true] at hCheck
    rcases hCheck with ⟨ksq, _, hksq⟩
    rw [Bool.and_eq_true, beq_iff_eq] at hksq
    have hksqEq : ksq = king_dst := (hBoard'Bk ksq).mp hksq.1
    subst ksq
    have hSqAtt := hksq.2
    unfold Spec.isSquareAttackedBy at hSqAtt
    rw [List.any_eq_true] at hSqAtt
    rcases hSqAtt with ⟨a, _, haAtt⟩
    cases hba : board' a with
    | empty => simp [hba] at haAtt
    | stone => simp [hba] at haAtt
    | piece ca ak =>
        rw [hba] at haAtt
        simp only [Color.opposite, Bool.and_eq_true, beq_iff_eq] at haAtt
        rcases haAtt with ⟨rfl, hAttW⟩
        have ⟨hw, hpa⟩ := (hOrigKindOnWhite a ak).mp hba
        have hAttB : Spec.attacks board' .black ak king_dst a = true := by
          rw [attacks_opposite_symm board' .black ak king_dst a]
          exact hAttW
        cases ak with
        | pawn =>
            left; left; left; left; left; left; left; left
            rw [attacks_non_line_eq_power _ .black .pawn rfl] at hAttB
            exact ⟨a, ⟨hAttB, by simp [hpa, Cell.kind?]⟩, hw⟩
        | knight =>
            left; left; left; left; left; left; left; right
            rw [attacks_non_line_eq_power _ .black .knight rfl] at hAttB
            exact ⟨a, ⟨hAttB, by simp [hpa, Cell.kind?]⟩, hw⟩
        | silver =>
            left; left; left; left; left; left; right
            rw [attacks_non_line_eq_power _ .black .silver rfl] at hAttB
            exact ⟨a, ⟨hAttB, by simp [hpa, Cell.kind?]⟩, hw⟩
        | gold | proPawn | proLance | proKnight | proSilver =>
            left; left; left; left; left; right
            rw [goldish_attacks_eq_gold _ .black _ rfl, attacks_non_line_eq_power _ .black .gold rfl] at hAttB
            exact ⟨a, ⟨hAttB, by simp [PositionAux.goldish, hpa, Cell.kind?, PositionAux.isGoldishKind]⟩, hw⟩
        | king =>
            left; left; left; left; right
            have ⟨_, hwkUniq, _⟩ := white_king_pos_spec hValid
            have haEqWk : a = pos.white_king_pos := (hwkUniq a).mp hpa
            subst haEqWk
            rw [attacks_non_line_eq_power _ .black .king rfl] at hAttB
            exact hAttB
        | lance =>
            left; left; right
            have hl : (lance_reachable occ_after .black king_dst).contains a = true := by
              unfold lance_reachable
              rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq]
              exact hAttB
            exact ⟨a, ⟨hl, by simp [hpa, Cell.kind?]⟩, hw⟩
        | bishop =>
            left; right
            have hb : (bishop_reachable occ_after king_dst).contains a = true := by
              unfold bishop_reachable
              rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq]
              exact hAttB
            exact ⟨a, ⟨hb, by simp [PositionAux.bishopish, hpa, Cell.kind?, PositionAux.isBishopishKind]⟩, hw⟩
        | rook =>
            right
            have hr : (rook_reachable occ_after king_dst).contains a = true := by
              unfold rook_reachable
              rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq]
              exact hAttB
            exact ⟨a, ⟨hr, by simp [PositionAux.rookish, hpa, Cell.kind?, PositionAux.isRookishKind]⟩, hw⟩
        | proBishop =>
            rw [proBishop_attacks_eq, Bool.or_eq_true] at hAttB
            rcases hAttB with hbSlide | hkStep
            · left; right
              have hb : (bishop_reachable occ_after king_dst).contains a = true := by
                unfold bishop_reachable
                rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq]
                exact hbSlide
              exact ⟨a, ⟨hb, by simp [PositionAux.bishopish, hpa, Cell.kind?, PositionAux.isBishopishKind]⟩, hw⟩
            · left; left; left; right
              refine ⟨a, ⟨⟨hkStep, ?_⟩, ?_⟩, hw⟩
              · simp [PositionAux.bishopish, hpa, Cell.kind?, PositionAux.isBishopishKind]
              · simp [PositionAux.kind_bb_promote_layer, hpa, Cell.kind?, PositionAux.isPromotedOrKingKind]
        | proRook =>
            rw [proRook_attacks_eq, Bool.or_eq_true] at hAttB
            rcases hAttB with hrSlide | hkStep
            · right
              have hr : (rook_reachable occ_after king_dst).contains a = true := by
                unfold rook_reachable
                rw [BitBoard.contains_buildFromPred, attacks_congr hOccEq]
                exact hrSlide
              exact ⟨a, ⟨hr, by simp [PositionAux.rookish, hpa, Cell.kind?, PositionAux.isRookishKind]⟩, hw⟩
            · left; left; left; right
              refine ⟨a, ⟨⟨hkStep, ?_⟩, ?_⟩, hw⟩
              · simp [PositionAux.rookish, hpa, Cell.kind?, PositionAux.isRookishKind]
              · simp [PositionAux.kind_bb_promote_layer, hpa, Cell.kind?, PositionAux.isPromotedOrKingKind]

/-- Complete characterization of White-king check after a Black board move `src → dst` (final kind `fk`):
    `board'` checks White's king iff EITHER `fk` at `dst` directly checks `wk` (computable on the
    pre-move board via `Spec.attacks pos.spec.board .white fk wk dst`), OR `src` was a discovered-check
    blocker in `compute_pinned_bb pos .white .black` moving off `rayFrom wk src`. -/
theorem move_checks_white_iff {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec)
    {src dst : Square} {k fk : Kind}
    (hSrc : pos.spec.board src = .piece .black k)
    (hKind : fk = k ∨ k.promote = some fk)
    (hDstOk : (!(pos.color_bb_and_stone .black).contains dst) = true)
    (hMove : Spec.attacks pos.spec.board .black k src dst = true) :
    let wk := pos.white_king_pos
    let board' := moveBoard pos.spec.board src dst fk
    Spec.isKingAttacked board' .white = true ↔
      (Spec.attacks pos.spec.board .white fk wk dst = true ∨
       ((Generated.compute_pinned_bb pos .white .black).contains src = true ∧
        (BitBoard.rayFrom wk src).contains dst = false)) := by
  intro wk board'
  let _ := hDstOk
  have ⟨hwkAt, hwkUniq, hwkKingPos⟩ := white_king_pos_spec hValid
  change pos.spec.board wk = .piece .white .king at hwkAt
  have hPreNoWk := no_pre_attack_white_king hValid hSrc
  have hDstNeWk : dst ≠ wk := by
    intro heq; subst heq; rw [hPreNoWk] at hMove; contradiction
  have hSrcNeWk : src ≠ wk := by
    intro heq; rw [heq, hwkAt] at hSrc; cases hSrc
  have hSrcNeDst : src ≠ dst := by
    intro heq; subst heq; rw [attacks_irreflexive] at hMove; contradiction
  have hBoard'Wk : ∀ ksq, (board' ksq = .piece .white .king) ↔ ksq = wk := by
    intro ksq
    constructor
    · intro hk
      unfold board' moveBoard at hk
      by_cases hd : ksq == dst
      · simp [hd] at hk
      · by_cases hs : ksq == src
        · simp [hd, hs] at hk
        · simp [hd, hs] at hk
          exact (hwkUniq ksq).mp hk
    · rintro rfl
      unfold board' moveBoard
      simp [Ne.symm hDstNeWk, Ne.symm hSrcNeWk, hwkAt]
  have hSrcEmptyAfter : board' src = .empty := by
    unfold board' moveBoard
    simp [hSrcNeDst]
  have hFrame : ∀ m, m ≠ src → m ≠ dst → (board' m == .empty) = (pos.spec.board m == .empty) := by
    intro m hms hmd
    unfold board' moveBoard
    simp [hmd, hms]
  have hDirectEq : Spec.attacks board' .black fk dst wk = Spec.attacks pos.spec.board .white fk wk dst :=
    direct_check_unchanged_after_move hPreNoWk hMove hKind hSrcEmptyAfter hFrame
  constructor
  · intro hCheck
    unfold Spec.isKingAttacked at hCheck
    rw [List.any_eq_true] at hCheck
    rcases hCheck with ⟨ksq, _, hksq⟩
    rw [Bool.and_eq_true, beq_iff_eq] at hksq
    have hksqEq : ksq = wk := (hBoard'Wk ksq).mp hksq.1
    subst ksq
    have hSqAtt := hksq.2
    unfold Spec.isSquareAttackedBy at hSqAtt
    rw [List.any_eq_true] at hSqAtt
    rcases hSqAtt with ⟨attSq, _, hAttB⟩
    by_cases hAttDst : attSq = dst
    · subst hAttDst
      left
      unfold board' moveBoard at hAttB
      simp only [beq_self_eq_true, ↓reduceIte, Color.opposite, Bool.true_and] at hAttB
      rwa [← hDirectEq]
    · right
      have hAttNeSrc : attSq ≠ src := by
        intro heq; subst heq
        rw [hSrcEmptyAfter] at hAttB
        contradiction
      have hAttOrig : board' attSq = pos.spec.board attSq := by
        unfold board' moveBoard
        simp [beq_false_of_ne hAttDst, beq_false_of_ne hAttNeSrc]
      rw [hAttOrig] at hAttB
      cases hCellAtt : pos.spec.board attSq with
      | empty => simp [hCellAtt] at hAttB
      | stone => simp [hCellAtt] at hAttB
      | piece ca attKind =>
          rw [hCellAtt] at hAttB
          simp only [Color.opposite, Bool.and_eq_true, beq_iff_eq] at hAttB
          rcases hAttB with ⟨rfl, hRayAfter⟩
          have hPreFalse := no_pre_attack_white_king hValid hCellAtt
          rw [attacks_eq_power_and_clear, Bool.and_eq_true, List.all_eq_true] at hRayAfter
          rcases hRayAfter with ⟨hPowB, hClearAfter⟩
          have hPowW : (power .white wk attKind).contains attSq = true := by
            have hs := power_opposite_symm .white attKind wk attSq
            dsimp only [Color.opposite] at hs
            rw [hs]
            exact hPowB
          have hExistsBlocked : ∃ m0, betweenPred wk attSq m0 = true ∧ (pos.spec.board m0).isOccupied = true := by
            apply Classical.byContradiction
            intro hNone
            have hClearBefore : Spec.attacks pos.spec.board .black attKind attSq wk = true := by
              rw [attacks_eq_power_and_clear, Bool.and_eq_true, List.all_eq_true]
              refine ⟨hPowB, ?_⟩
              intro m _
              rw [betweenPred_symm]
              cases hbm : betweenPred wk attSq m
              · simp
              · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
                cases hcm : pos.spec.board m with
                | empty => rfl
                | stone => exfalso; exact hNone ⟨m, hbm, by simp [hcm, Cell.isOccupied]⟩
                | piece _ _ => exfalso; exact hNone ⟨m, hbm, by simp [hcm, Cell.isOccupied]⟩
            rw [hPreFalse] at hClearBefore; contradiction
          rcases hExistsBlocked with ⟨m0, hBetM0, hOccM0⟩
          have hEveryOccIsSrc : ∀ m, betweenPred wk attSq m = true → (pos.spec.board m).isOccupied = true → m = src := by
            intro m hbm hoccm
            have hca := hClearAfter m (Square.mem_allSquares m)
            rw [betweenPred_symm, hbm] at hca
            simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hca
            unfold board' moveBoard at hca
            by_cases hmd : m == dst
            · simp [hmd] at hca
            · by_cases hms : m == src
              · exact eq_of_beq hms
              · simp [hmd, hms] at hca
                rw [hca] at hoccm; contradiction
          have hm0Eq : m0 = src := hEveryOccIsSrc m0 hBetM0 hOccM0
          subst m0
          have hSrcBlocker : (Generated.compute_pinned_bb pos .white .black).contains src = true := by
            rw [contains_compute_pinned_bb_iff]
            refine ⟨wk, hwkKingPos, ?_, attSq, attKind, hCellAtt, hPowW, hBetM0, hEveryOccIsSrc⟩
            simp [Color.isBlack, hSrc, Cell.isBlack]
          have hNotBetDst : betweenPred wk attSq dst = false := by
            cases hbd : betweenPred wk attSq dst
            · rfl
            · exfalso
              have hca := hClearAfter dst (Square.mem_allSquares dst)
              rw [betweenPred_symm, hbd] at hca
              simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hca
              unfold board' moveBoard at hca
              simp at hca
          have hAttOcc : (pos.spec.board attSq == .empty) = false := by simp [hCellAtt]
          have hDstNotInRay : (BitBoard.rayFrom wk src).contains dst = false := by
            cases hr : (BitBoard.rayFrom wk src).contains dst
            · rfl
            · exfalso
              rcases (rayFrom_iff_att_or_between_of_attacks hBetM0 hAttOcc hMove).mp hr with rfl | hbd
              · exact hAttDst rfl
              · rw [hNotBetDst] at hbd; contradiction
          exact ⟨hSrcBlocker, hDstNotInRay⟩
  · rintro (hDirect | ⟨hSrcBlocker, hDstNotInRay⟩)
    · unfold Spec.isKingAttacked
      rw [List.any_eq_true]
      refine ⟨wk, Square.mem_allSquares wk, ?_⟩
      rw [Bool.and_eq_true, beq_iff_eq]
      refine ⟨(hBoard'Wk wk).mpr rfl, ?_⟩
      unfold Spec.isSquareAttackedBy
      rw [List.any_eq_true]
      refine ⟨dst, Square.mem_allSquares dst, ?_⟩
      have hDstAfter : board' dst = .piece .black fk := by unfold board' moveBoard; simp
      rw [hDstAfter]
      simp only [Color.opposite, beq_self_eq_true, Bool.true_and]
      rwa [hDirectEq]
    · rcases (contains_compute_pinned_bb_iff pos .white .black src).mp hSrcBlocker with
        ⟨wk', hkp', _, attSq, attKind, hAttCell, hPowW, hBetSrc, hUniq⟩
      have hwkEq : wk' = wk := Option.some.inj (hkp'.symm.trans hwkKingPos)
      subst wk'
      dsimp only [Color.opposite] at hAttCell
      have hAttOcc : (pos.spec.board attSq == .empty) = false := by simp [hAttCell]
      have hNotAttOrBet : ¬(dst = attSq ∨ betweenPred wk attSq dst = true) := by
        intro hOr
        have hIn := (rayFrom_iff_att_or_between_of_attacks hBetSrc hAttOcc hMove).mpr hOr
        rw [hDstNotInRay] at hIn; contradiction
      have hDstNeAtt : dst ≠ attSq := fun h => hNotAttOrBet (Or.inl h)
      have hNotBetDst : betweenPred wk attSq dst = false := by
        cases hb : betweenPred wk attSq dst
        · rfl
        · exfalso; exact hNotAttOrBet (Or.inr hb)
      have hAttNeSrc : attSq ≠ src := by
        intro heq; subst heq
        rw [betweenPred_irrefl_right] at hBetSrc; contradiction
      unfold Spec.isKingAttacked
      rw [List.any_eq_true]
      refine ⟨wk, Square.mem_allSquares wk, ?_⟩
      rw [Bool.and_eq_true, beq_iff_eq]
      refine ⟨(hBoard'Wk wk).mpr rfl, ?_⟩
      unfold Spec.isSquareAttackedBy
      rw [List.any_eq_true]
      refine ⟨attSq, Square.mem_allSquares attSq, ?_⟩
      have hAttAfter : board' attSq = .piece .black attKind := by
        unfold board' moveBoard
        simp [Ne.symm hDstNeAtt, hAttNeSrc, hAttCell]
      rw [hAttAfter]
      simp only [Color.opposite, beq_self_eq_true, Bool.true_and]
      rw [attacks_eq_power_and_clear, Bool.and_eq_true, List.all_eq_true]
      have hPowB : (power .black attSq attKind).contains wk = true := by
        have hs := power_opposite_symm .white attKind wk attSq
        dsimp only [Color.opposite] at hs
        rwa [← hs]
      refine ⟨hPowB, ?_⟩
      intro m _
      rw [betweenPred_symm]
      cases hbm : betweenPred wk attSq m
      · simp
      · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
        have hmNeDst : m ≠ dst := by
          intro heq; subst heq; rw [hNotBetDst] at hbm; contradiction
        unfold board' moveBoard
        simp only [beq_false_of_ne hmNeDst, Bool.false_eq_true, ↓reduceIte]
        by_cases hms : m == src
        · simp [hms]
        · simp only [hms, Bool.false_eq_true, ↓reduceIte]
          cases hcm : pos.spec.board m with
          | empty => rfl
          | stone =>
              exfalso
              have := hUniq m hbm (by simp [hcm, Cell.isOccupied])
              exact hms (beq_iff_eq.mpr this)
          | piece _ _ =>
              exfalso
              have := hUniq m hbm (by simp [hcm, Cell.isOccupied])
              exact hms (beq_iff_eq.mpr this)

/-- If the fast pre-check `line_attackers_on_lines` in `gen_discovered` is empty,
    then `compute_pinned_bb pos .white .black` is also empty. -/
theorem blockers_empty_of_line_attackers_empty (pos : PositionAux)
    (hValid : Spec.ValidBlackPos pos.spec)
    (hEmpty : (((((pos.bishopish &&& bishop_power pos.white_king_pos) |||
                  (pos.rookish &&& rook_power pos.white_king_pos)) |||
                 (pos.bitboard .black .lance &&& lance_power .white pos.white_king_pos)) &&&
                pos.black_bb)).isEmpty = true) :
    ∀ b, (Generated.compute_pinned_bb pos .white .black).contains b = false := by
  intro b
  cases hb : (Generated.compute_pinned_bb pos .white .black).contains b
  · rfl
  · exfalso
    have ⟨_, _, hwkKingPos⟩ := white_king_pos_spec hValid
    rcases (contains_compute_pinned_bb_iff pos .white .black b).mp hb with
      ⟨wk, hkp, _, attSq, attKind, hAttCell, hPowW, hBetB, _⟩
    have hwkEq : wk = pos.white_king_pos := Option.some.inj (hkp.symm.trans hwkKingPos)
    subst wk
    dsimp only [Color.opposite] at hAttCell
    have ⟨_, hCases⟩ := line_piece_power_of_between .white attKind pos.white_king_pos attSq b hPowW hBetB
    have hNotIn := (BitBoard.isEmpty_eq_true_iff _).mp hEmpty attSq
    rcases hCases with ⟨rfl, hLance⟩ | ⟨hBish, hBishPow⟩ | ⟨hRook, hRookPow⟩
    · simp [hAttCell, hLance, Cell.isBlack] at hNotIn
    · simp [PositionAux.bishopish, hAttCell, Cell.kind?, hBish, hBishPow, Cell.isBlack] at hNotIn
    · simp [PositionAux.rookish, hAttCell, Cell.kind?, hRook, hRookPow, Cell.isBlack] at hNotIn

-- ============================================================================
-- 5. Bulk Step BitBoard & Discovered Blocker Mask Equivalence Helpers
-- ============================================================================

theorem contains_pawn_step_bb (c : Color) (bb : BitBoard) (dst : Square) :
    (pawn_step_bb c bb).contains dst =
      bb.toList.any (fun s => (pawn_power c s).contains dst) := by
  unfold pawn_step_bb
  rw [foldSquares_or_contains _ _ _ (fun s x => (pawn_power c s).contains x)]
  · simp
  · intro acc s x; simp

theorem contains_knight_step_bb (c : Color) (bb : BitBoard) (dst : Square) :
    (knight_step_bb c bb).contains dst =
      bb.toList.any (fun s => (knight_power c s).contains dst) := by
  unfold knight_step_bb
  rw [foldSquares_or_contains _ _ _ (fun s x => (knight_power c s).contains x)]
  · simp
  · intro acc s x; simp

theorem contains_silver_step_bb (c : Color) (bb : BitBoard) (dst : Square) :
    (silver_step_bb c bb).contains dst =
      bb.toList.any (fun s => (silver_power c s).contains dst) := by
  unfold silver_step_bb
  rw [foldSquares_or_contains _ _ _ (fun s x => (silver_power c s).contains x)]
  · simp
  · intro acc s x; simp

theorem contains_gold_step_bb (c : Color) (bb : BitBoard) (dst : Square) :
    (gold_step_bb c bb).contains dst =
      bb.toList.any (fun s => (gold_power c s).contains dst) := by
  unfold gold_step_bb
  rw [foldSquares_or_contains _ _ _ (fun s x => (gold_power c s).contains x)]
  · simp
  · intro acc s x; simp

theorem contains_king_step_bb (bb : BitBoard) (dst : Square) :
    (king_step_bb bb).contains dst =
      bb.toList.any (fun s => (king_power s).contains dst) := by
  unfold king_step_bb
  rw [foldSquares_or_contains _ _ _ (fun s x => (king_power s).contains x)]
  · simp
  · intro acc s x; simp

theorem pawn_advance_sq_spec (c : Color) (src dst : Square) :
    (pawn_power c src).contains dst = true ↔
      (pawn_power c.opposite dst).contains src = true ∧ pawn_advance_sq c src = dst := by
  have hSymm : (pawn_power c src).contains dst = (pawn_power c.opposite dst).contains src := by
    unfold pawn_power
    exact power_opposite_symm c .pawn src dst
  constructor
  · intro hFwd
    refine ⟨hSymm.symm.trans hFwd, ?_⟩
    unfold pawn_power power at hFwd
    rw [BitBoard.contains_buildFromPred] at hFwd
    cases c with
    | black =>
        simp only [Spec.attacks, Spec.stepDirs, Spec.slideDirs, Color.isBlack, ↓reduceIte,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq,
          Square.colInt, Square.rowInt] at hFwd
        have hs : src.val < 81 := src.isLt
        have hd : dst.val < 81 := dst.isLt
        have hgt : src.row.val > 0 := by simp [Square.row]; omega
        ext
        simp only [pawn_advance_sq, Color.isBlack, ↓reduceIte, hgt, ↓reduceDIte]
        omega
    | white =>
        simp only [Spec.attacks, Spec.stepDirs, Spec.slideDirs, Color.isBlack, Bool.false_eq_true,
          ↓reduceIte, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq,
          Square.colInt, Square.rowInt] at hFwd
        have hs : src.val < 81 := src.isLt
        have hd : dst.val < 81 := dst.isLt
        have hlt : src.row.val < 8 := by simp [Square.row]; omega
        ext
        simp only [pawn_advance_sq, Color.isBlack, Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
        omega
  · rintro ⟨hOpp, _⟩
    exact hSymm.trans hOpp

theorem pawn_step_bb_iff_pawn_advance (c : Color) (targets : BitBoard) (src : Square) :
    (pawn_step_bb c.opposite targets).contains src = true ↔
      ∃ dst, targets.contains dst = true ∧
        (pawn_power c src).contains dst = true ∧
        pawn_advance_sq c src = dst := by
  rw [contains_pawn_step_bb, List.any_eq_true]
  constructor
  · rintro ⟨dst, hMem, hPowOpp⟩
    have hD : targets.contains dst = true := (BitBoard.mem_toList _ _).mp hMem
    have hFwd : (pawn_power c src).contains dst = true := by
      unfold pawn_power at hPowOpp ⊢
      rwa [power_opposite_symm c .pawn src dst]
    exact ⟨dst, hD, hFwd, ((pawn_advance_sq_spec c src dst).mp hFwd).2⟩
  · rintro ⟨dst, hD, hFwd, _⟩
    refine ⟨dst, (BitBoard.mem_toList _ _).mpr hD, ?_⟩
    unfold pawn_power at hFwd ⊢
    rwa [← power_opposite_symm c .pawn src dst]

@[simp] theorem contains_colMaskBb (bb : BitBoard) (dst : Square) :
    bb.colMaskBb.contains dst = bb.toList.any (fun s => s.col == dst.col) := by
  unfold BitBoard.colMaskBb
  rw [BitBoard.contains_buildFromPred]

@[simp] theorem contains_promotable_mask (c : Color) (sq : Square) :
    (promotable_mask c).contains sq = Spec.isPromotableSq c sq := by
  unfold promotable_mask
  rw [BitBoard.contains_buildFromPred]

@[simp] theorem contains_movable_dest_mask (c : Color) (k : Kind) (sq : Square) :
    (movable_dest_mask c k).contains sq = Spec.isMovableDest c sq k := by
  unfold movable_dest_mask
  rw [BitBoard.contains_buildFromPred]

theorem compute_discovered_blockers_with_masks_eq (pos : PositionAux)
    (hValid : Spec.ValidBlackPos pos.spec) :
    Generated.compute_discovered_blockers_with_masks
        pos pos.white_king_pos pos.occupied_bb pos.black_bb
        (pos.bishopish &&& pos.black_bb) (pos.rookish &&& pos.black_bb) =
      Generated.compute_pinned_bb pos .white .black := by
  have ⟨_, _, hwkKp⟩ := white_king_pos_spec hValid
  unfold Generated.compute_discovered_blockers_with_masks Generated.compute_pinned_bb
  rw [hwkKp]
  dsimp only [Color.opposite]
  have hColorB : pos.color_bb .black = pos.black_bb := rfl
  rw [hColorB]
  let ortho_att := pos.black_bb &&& rook_power pos.white_king_pos
  let diag_b := (pos.bishopish &&& pos.black_bb) &&& bishop_power pos.white_king_pos
  let diag_all := pos.black_bb &&& bishop_power pos.white_king_pos
  have hBishEq : (if !diag_all.isEmpty then pos.bishopish &&& diag_all else BitBoard.EMPTY) = diag_b := by
    rw [BitBoard.if_not_isEmpty_and]
    ext sq; simp [diag_all, diag_b, Bool.and_assoc]
  have hRookEq : (if !ortho_att.isEmpty then pos.rookish &&& ortho_att else BitBoard.EMPTY) =
      ((pos.rookish &&& pos.black_bb) &&& ortho_att) := by
    rw [BitBoard.if_not_isEmpty_and]
    ext sq
    simp only [ortho_att, BitBoard.contains_and]
    cases (pos.rookish.contains sq) <;> cases (pos.black_bb.contains sq) <;> simp
  let lance_att := if !ortho_att.isEmpty then pos.kind_bb .lance &&& ortho_att &&& lance_power .white pos.white_king_pos else BitBoard.EMPTY
  let fR := fun acc attacker_pos => Generated.check_pin_between acc pos.black_bb pos.occupied_bb (rook_between pos.white_king_pos attacker_pos)
  let fB := fun acc attacker_pos => Generated.check_pin_between acc pos.black_bb pos.occupied_bb (bishop_between pos.white_king_pos attacker_pos)
  change (if pos.black_bb.isEmpty then BitBoard.EMPTY
    else if (ortho_att ||| diag_b).isEmpty then BitBoard.EMPTY
    else if ((lance_att ||| diag_b) ||| ((pos.rookish &&& pos.black_bb) &&& ortho_att)).isEmpty then BitBoard.EMPTY
    else ((pos.rookish &&& pos.black_bb) &&& ortho_att).foldSquares (diag_b.foldSquares (lance_att.foldSquares BitBoard.EMPTY fR) fB) fR) =
    (if pos.black_bb.isEmpty then BitBoard.EMPTY
    else if (ortho_att ||| diag_all).isEmpty then BitBoard.EMPTY
    else if ((lance_att ||| (if !diag_all.isEmpty then pos.bishopish &&& diag_all else BitBoard.EMPTY)) |||
             (if !ortho_att.isEmpty then pos.rookish &&& ortho_att else BitBoard.EMPTY)).isEmpty then BitBoard.EMPTY
    else (if !ortho_att.isEmpty then pos.rookish &&& ortho_att else BitBoard.EMPTY).foldSquares
           ((if !diag_all.isEmpty then pos.bishopish &&& diag_all else BitBoard.EMPTY).foldSquares
             (lance_att.foldSquares BitBoard.EMPTY fR) fB) fR)
  rw [hBishEq, hRookEq]
  by_cases hbe : pos.black_bb.isEmpty = true
  · simp [hbe]
  · have hbeF : pos.black_bb.isEmpty = false := Bool.eq_false_iff.mpr hbe
    simp only [hbeF, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : (ortho_att ||| diag_b).isEmpty = true
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (ortho_att ||| diag_all).isEmpty = true
      · simp [h2]
      · have h2F : (ortho_att ||| diag_all).isEmpty = false := Bool.eq_false_iff.mpr h2
        simp only [h2F, Bool.false_eq_true, ↓reduceIte]
        have h3 : ((lance_att ||| diag_b) ||| ((pos.rookish &&& pos.black_bb) &&& ortho_att)).isEmpty = true := by
          rw [BitBoard.isEmpty_eq_true_iff]
          intro sq
          have hn := (BitBoard.isEmpty_eq_true_iff _).mp h1 sq
          dsimp only [lance_att]
          rw [BitBoard.if_not_isEmpty_and3]
          simp only [BitBoard.contains_or, BitBoard.contains_and] at hn ⊢
          cases ho : ortho_att.contains sq
          · simp [ho] at hn ⊢; exact hn
          · simp [ho] at hn
        rw [h3]; simp
    · have h1F : (ortho_att ||| diag_b).isEmpty = false := Bool.eq_false_iff.mpr h1
      have h2F : (ortho_att ||| diag_all).isEmpty = false := by
        rcases (BitBoard.isEmpty_eq_false_iff _).mp h1F with ⟨sq, hsq⟩
        apply (BitBoard.isEmpty_eq_false_iff _).mpr
        refine ⟨sq, ?_⟩
        simp only [diag_b, diag_all, BitBoard.contains_or, BitBoard.contains_and, Bool.or_eq_true, Bool.and_eq_true] at hsq ⊢
        rcases hsq with ho | ⟨⟨_, hb⟩, hp⟩
        · exact Or.inl ho
        · exact Or.inr ⟨hb, hp⟩
      simp [h1F, h2F]

end Fmrs.Proofs
