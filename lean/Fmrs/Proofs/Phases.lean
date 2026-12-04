import Fmrs.Proofs.BoardLemmas

namespace Fmrs.Proofs

/-!
# Phase-by-Phase Characterization & No-Duplicates (`Phases.lean`)

Proves exact membership (`↔`) and `Nodup` (on `Movement` cores) for each of the
four check-generation phases in `Fmrs.Generated`:
1. `gen_drops`
2. `gen_non_leap_direct`
3. `gen_leap_direct`
4. `gen_discovered`
-/

-- ============================================================================
-- 0. List / Nodup Combinators (Core Lean 4 `List.Pairwise` based)
-- ============================================================================

@[simp] theorem toIterList_bitboard (bb : BitBoard) : IntoList.toIterList bb = bb.toList := rfl
@[simp] theorem toIterList_list (xs : List α) : IntoList.toIterList xs = xs := rfl

theorem nodup_append_disjoint {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hDisj : ∀ x, x ∈ l1 → x ∈ l2 → False) :
    (l1 ++ l2).Nodup := by
  rw [List.nodup_append]
  exact ⟨h1, h2, fun a ha b hb hab => by subst hab; exact hDisj a ha hb⟩

theorem nodup_flatMap_disjoint {xs : List α} {f : α → List β}
    (hxs : xs.Nodup)
    (hf : ∀ x ∈ xs, (f x).Nodup)
    (hDisj : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ z, z ∈ f x → z ∈ f y → False) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      rw [List.nodup_cons] at hxs
      rcases hxs with ⟨haNotMem, htlNodup⟩
      simp only [List.flatMap_cons]
      apply nodup_append_disjoint (hf a (by simp))
        (ih htlNodup (fun x hx => hf x (by simp [hx]))
          (fun x hx y hy hne => hDisj x (by simp [hx]) y (by simp [hy]) hne))
      intro z hza hztl
      rw [List.mem_flatMap] at hztl
      rcases hztl with ⟨b, hb, hzb⟩
      have hab : a ≠ b := fun heq => by subst heq; exact haNotMem hb
      exact hDisj a (by simp) b (by simp [hb]) hab z hza hzb

theorem nodup_of_nodup_map {l : List α} (f : α → β) (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at h ⊢
      exact ⟨fun ha => h.1 ⟨a, ha, rfl⟩, ih h.2⟩

theorem king_not_in_own_pinned_bb (pos : PositionAux) {bk : Square}
    (hBk : pos.black_king_pos = some bk) :
    (Generated.compute_pinned_bb pos .black .black).contains bk = false := by
  cases hp : (Generated.compute_pinned_bb pos .black .black).contains bk
  · rfl
  · exfalso
    rcases (contains_compute_pinned_bb_iff pos .black .black bk).mp hp with
      ⟨bk', hkp', _, attSq, _, _, _, hBet, _⟩
    have heq : bk' = bk := by
      have : pos.black_king_pos = some bk' := hkp'
      exact Option.some.inj (this.symm.trans hBk)
    subst bk'
    rw [betweenPred_irrefl_left] at hBet
    contradiction

theorem restrict_by_pin_contains (bkOpt : Option Square) (pbb : BitBoard)
    (src : Square) (raw : BitBoard) (dst : Square) :
    (Generated.restrict_by_pin bkOpt pbb src raw).contains dst =
      (raw.contains dst &&
       (Generated.restrict_by_pin bkOpt pbb src BitBoard.FULL).contains dst) := by
  unfold Generated.restrict_by_pin
  by_cases hp : pbb.contains src
  · cases bkOpt <;> simp [hp]
  · simp [hp]

private theorem contains_promo_filter (bb : BitBoard) (src dst : Square) :
    (if BitBoard.BLACK_PROMOTABLE.contains src then bb else bb &&& BitBoard.BLACK_PROMOTABLE).contains dst =
      (bb.contains dst && (Spec.isBlackPromotableSq src || Spec.isBlackPromotableSq dst)) := by
  cases hsp : BitBoard.BLACK_PROMOTABLE.contains src <;>
    simp [BitBoard.BLACK_PROMOTABLE, Spec.isBlackPromotableSq] at hsp ⊢
  · cases hdp : decide (dst.row.val < 3) <;> simp [hsp]
  · simp [hsp]

-- ============================================================================
-- 1. Phase Predicate Definitions
-- ============================================================================

def IsDropEmit (pos : PositionAux) (hm : HintedMovement) : Prop :=
  ∃ dst kind,
    hm = .drop dst kind ∧
    kind.isHandKind = true ∧
    pos.spec.blackHand kind = true ∧
    pos.spec.board dst = .empty ∧
    ¬(kind = .pawn ∧ Spec.colHasBlackPawn pos.spec.board dst.col = true) ∧
    Spec.attacks pos.spec.board .white kind pos.white_king_pos dst = true

def IsBaseMove (pos : PositionAux) (src : Square) (k : Kind)
    (dst : Square) (promote : Bool) (fk : Kind) : Prop :=
  pos.spec.board src = .piece .black k ∧
  (!(pos.color_bb_and_stone .black).contains dst) = true ∧
  Spec.attacks pos.spec.board .black k src dst = true ∧
  ((promote = false ∧ fk = k ∧ Spec.isBlackMovableDest dst k = true) ∨
   (promote = true ∧ k.promote = some fk ∧
    (Spec.isBlackPromotableSq src = true ∨ Spec.isBlackPromotableSq dst = true))) ∧
  (Generated.restrict_by_pin pos.black_king_pos
      (Generated.compute_pinned_bb pos .black .black) src BitBoard.FULL).contains dst = true ∧
  (k = .king → Generated.is_black_king_attacked_after_move pos src dst = false)

def IsNonLeapDirectEmit (pos : PositionAux) (hm : HintedMovement) : Prop :=
  ∃ src k dst promote fk,
    hm = .move src k dst promote (pos.get_kind dst) ∧
    PositionAux.isPawnSilverGoldishKind k = true ∧
    IsBaseMove pos src k dst promote fk ∧
    Spec.attacks pos.spec.board .white fk pos.white_king_pos dst = true

def isLeapDirectKind : Kind → Bool
  | .lance | .knight | .bishop | .proBishop | .rook | .proRook => true
  | _ => false

def IsLeapDirectEmit (pos : PositionAux) (hm : HintedMovement) : Prop :=
  ∃ src k dst promote fk,
    hm = .move src k dst promote (pos.get_kind dst) ∧
    isLeapDirectKind k = true ∧
    IsBaseMove pos src k dst promote fk ∧
    Spec.attacks pos.spec.board .white fk pos.white_king_pos dst = true

def IsPureDiscoveredEmit (pos : PositionAux) (hm : HintedMovement) : Prop :=
  ∃ src k dst promote fk,
    hm = .move src k dst promote (pos.get_kind dst) ∧
    IsBaseMove pos src k dst promote fk ∧
    Spec.attacks pos.spec.board .white fk pos.white_king_pos dst = false ∧
    (Generated.compute_pinned_bb pos .white .black).contains src = true ∧
    (BitBoard.rayFrom pos.white_king_pos src).contains dst = false

-- ============================================================================
-- 2. Phase 1: `gen_drops`
-- ============================================================================

theorem mem_gen_drops_iff (pos : PositionAux) (hm : HintedMovement) :
    hm ∈ Generated.gen_drops pos ↔ IsDropEmit pos hm := by
  unfold Generated.gen_drops IsDropEmit PositionAux.black_hand_kinds emit_drop
    PositionAux.black_col_has_pawn
  dsimp only [toIterList_list, toIterList_bitboard]
  simp only [List.mem_flatMap, List.mem_filter, Kind.mem_handKinds_iff]
  constructor
  · rintro ⟨kind, ⟨hHandKind, hHasHand⟩, hInIf⟩
    by_cases hPawnCol : (kind == .pawn) && Spec.colHasBlackPawn pos.spec.board pos.white_king_pos.col
    · simp [hPawnCol] at hInIf
    · simp only [hPawnCol, Bool.not_false, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList,
        BitBoard.contains_andNot, contains_reachable_sub, contains_occupied_bb,
        Bool.and_eq_true, Bool.not_eq_true', List.mem_singleton] at hInIf
      rcases hInIf with ⟨dst, ⟨hAtt, hNotOcc⟩, rfl⟩
      have hEmpty : pos.spec.board dst = .empty := by
        cases hc : pos.spec.board dst <;> simp [hc, Cell.isOccupied] at hNotOcc ⊢
      refine ⟨dst, kind, rfl, hHandKind, hHasHand, hEmpty, ?_, hAtt⟩
      rintro ⟨rfl, hColP⟩
      have hPow : (power .white pos.white_king_pos .pawn).contains dst = true := by
        rwa [attacks_non_line_eq_power _ .white .pawn rfl] at hAtt
      have hSameCol := white_pawn_power_same_col pos.white_king_pos dst hPow
      rw [hSameCol] at hColP
      exact hPawnCol (by simp [hColP])
  · rintro ⟨dst, kind, rfl, hHandKind, hHasHand, hEmpty, hNoNifu, hAtt⟩
    refine ⟨kind, ⟨hHandKind, hHasHand⟩, ?_⟩
    have hPawnColF : ((kind == .pawn) && Spec.colHasBlackPawn pos.spec.board pos.white_king_pos.col) = false := by
      cases hk : (kind == .pawn)
      · simp
      · have hkeq : kind = .pawn := eq_of_beq hk
        subst hkeq
        have hPow : (power .white pos.white_king_pos .pawn).contains dst = true := by
          rwa [attacks_non_line_eq_power _ .white .pawn rfl] at hAtt
        have hSameCol := white_pawn_power_same_col pos.white_king_pos dst hPow
        cases hcp : Spec.colHasBlackPawn pos.spec.board pos.white_king_pos.col
        · rfl
        · exfalso; rw [← hSameCol] at hcp; exact hNoNifu ⟨rfl, hcp⟩
    simp only [hPawnColF, Bool.not_false, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList,
      BitBoard.contains_andNot, contains_reachable_sub, contains_occupied_bb,
      Bool.and_eq_true, Bool.not_eq_true', List.mem_singleton]
    exact ⟨dst, ⟨hAtt, by simp [hEmpty, Cell.isOccupied]⟩, rfl⟩

theorem nodup_gen_drops_core (pos : PositionAux) :
    ((Generated.gen_drops pos).map HintedMovement.core).Nodup := by
  unfold Generated.gen_drops PositionAux.black_hand_kinds emit_drop
  dsimp only [toIterList_list, toIterList_bitboard]
  rw [List.map_flatMap]
  apply nodup_flatMap_disjoint
  · exact List.Pairwise.filter _ Kind.nodup_handKinds
  · intro kind _
    by_cases hc : !((kind == .pawn) && pos.black_col_has_pawn pos.white_king_pos)
    · simp only [hc, ↓reduceIte, List.map_flatMap]
      apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
      · intro dst _; simp [HintedMovement.core]
      · intro d1 _ d2 _ hne z hz1 hz2
        simp [HintedMovement.core] at hz1 hz2
        subst hz1; cases hz2; exact hne rfl
    · simp [hc]
  · intro k1 _ k2 _ hkne z hz1 hz2
    by_cases hc1 : !((k1 == .pawn) && pos.black_col_has_pawn pos.white_king_pos) <;>
    by_cases hc2 : !((k2 == .pawn) && pos.black_col_has_pawn pos.white_king_pos)
    · simp only [hc1, ↓reduceIte, List.map_flatMap] at hz1
      simp only [hc2, ↓reduceIte, List.map_flatMap] at hz2
      simp [HintedMovement.core] at hz1 hz2
      rcases hz1 with ⟨d1, _, rfl⟩
      rcases hz2 with ⟨d2, _, heq⟩
      cases heq; exact hkne rfl
    · simp [hc2] at hz2
    · simp [hc1] at hz1
    · simp [hc1] at hz1

-- ============================================================================
-- 3. Phase 2: `gen_non_leap_direct`
-- ============================================================================

theorem mem_gen_non_leap_direct_iff {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec)
    (hm : HintedMovement) :
    let bk := pos.black_king_pos
    let pbb := Generated.compute_pinned_bb pos .black .black
    hm ∈ Generated.gen_non_leap_direct pos bk pbb ↔ IsNonLeapDirectEmit pos hm := by
  intro bk pbb
  have ⟨hwkAt, _, _⟩ := white_king_pos_spec hValid
  unfold Generated.gen_non_leap_direct IsNonLeapDirectEmit emit_move
  dsimp only [toIterList_bitboard]
  let wk := pos.white_king_pos
  cases hCandsEmpty : ((pos.pawn_silver_goldish &&& lion_king_power wk) &&& pos.black_bb).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList]
    constructor
    · rintro ⟨src, hSrcInCands, hInSrc⟩
      have hSrcCopy := hSrcInCands
      simp only [BitBoard.contains_and, PositionAux.pawn_silver_goldish,
        BitBoard.contains_buildFromPred, contains_black_bb, Bool.and_eq_true] at hSrcCopy
      rcases hSrcCopy with ⟨⟨hPSG, _⟩, hBlack⟩
      cases hCellSrc : pos.spec.board src with
      | empty => simp [hCellSrc, Cell.isBlack] at hBlack
      | stone => simp [hCellSrc, Cell.isBlack] at hBlack
      | piece cs k =>
          rw [hCellSrc] at hBlack hPSG
          cases cs <;> simp [Cell.isBlack, Cell.kind?] at hBlack hPSG
          have hMustKind : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCellSrc, Cell.kind?]
          rw [hMustKind] at hInSrc
          let raw_range := power .black src k &&& (king_power wk).andNot (pos.color_bb_and_stone .black)
          let att_range := Generated.restrict_by_pin bk pbb src raw_range
          by_cases hRangeEmpty : !att_range.isEmpty
          · dsimp only [att_range, raw_range, wk] at hRangeEmpty
            simp only [hRangeEmpty, ↓reduceIte, List.mem_append,
              List.mem_flatMap, BitBoard.mem_toList] at hInSrc
            have hkNeKing : k ≠ .king := by intro heq; subst heq; simp [PositionAux.isPawnSilverGoldishKind] at hPSG
            have hnlK : k.isLinePiece = false := by
              cases k <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.isLinePiece] at hPSG ⊢
            rcases hInSrc with ⟨dst, hDstIn, hEm⟩ | hPromBranch
            · simp only [List.mem_singleton] at hEm
              subst hEm
              rw [BitBoard.contains_and, restrict_by_pin_contains, BitBoard.contains_and,
                  BitBoard.contains_andNot, Bool.and_eq_true, Bool.and_eq_true,
                  Bool.and_eq_true, Bool.and_eq_true] at hDstIn
              rcases hDstIn with ⟨⟨⟨hPowSrc, hKingWk, hNotBlackStone⟩, hPinOk⟩, hAttUnp⟩
              have hAttW : Spec.attacks pos.spec.board .white k wk dst = true := by
                rw [attacks_non_line_eq_power _ .white k hnlK]
                cases k <;> simp [PositionAux.isPawnSilverGoldishKind] at hPSG <;>
                  try exact hAttUnp
                all_goals (rw [goldish_power_eq_gold .white _ rfl]; exact hAttUnp)
              have hMovable := reverse_attack_is_movable pos.spec.board k wk dst hAttW
              have hMoveB : Spec.attacks pos.spec.board .black k src dst = true := by
                rwa [attacks_non_line_eq_power _ .black k hnlK]
              refine ⟨src, k, dst, false, k, rfl, hPSG, ?_, hAttW⟩
              refine ⟨hCellSrc, hNotBlackStone, hMoveB, Or.inl ⟨rfl, rfl, hMovable⟩, hPinOk, ?_⟩
              intro hKing; exfalso; exact hkNeKing hKing
            · by_cases hPS : (k == .pawn) || (k == .silver)
              · simp only [hPS, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList, List.mem_singleton] at hPromBranch
                rcases hPromBranch with ⟨dst, hDstIn, rfl⟩
                rw [BitBoard.contains_and, restrict_by_pin_contains, BitBoard.contains_and,
                    BitBoard.contains_andNot, Bool.and_eq_true, Bool.and_eq_true,
                    Bool.and_eq_true, Bool.and_eq_true] at hDstIn
                rcases hDstIn with ⟨⟨⟨hPowSrc, _, hNotBlackStone⟩, hPinOk⟩, hAttProm⟩
                have hkCases : (k = .pawn ∧ k.promote = some .proPawn ∧ PositionAux.isGoldishKind .proPawn = true) ∨
                               (k = .silver ∧ k.promote = some .proSilver ∧ PositionAux.isGoldishKind .proSilver = true) := by
                  cases k <;> simp at hPS <;> decide
                have hZoneAndGold : (power .white wk .gold).contains dst = true ∧
                    (Spec.isBlackPromotableSq src = true ∨ Spec.isBlackPromotableSq dst = true) := by
                  rw [contains_promo_filter, Bool.and_eq_true, Bool.or_eq_true] at hAttProm
                  exact hAttProm
                have hMoveB : Spec.attacks pos.spec.board .black k src dst = true := by
                  rwa [attacks_non_line_eq_power _ .black k hnlK]
                rcases hkCases with ⟨rfl, hpr, hg⟩ | ⟨rfl, hpr, hg⟩
                · refine ⟨src, .pawn, dst, true, .proPawn, rfl, hPSG, ?_, ?_⟩
                  · exact ⟨hCellSrc, hNotBlackStone, hMoveB, Or.inr ⟨rfl, hpr, hZoneAndGold.2⟩, hPinOk,
                      fun hK => by cases hK⟩
                  · rw [goldish_attacks_eq_gold _ .white .proPawn hg, attacks_non_line_eq_power _ .white .gold rfl]
                    exact hZoneAndGold.1
                · refine ⟨src, .silver, dst, true, .proSilver, rfl, hPSG, ?_, ?_⟩
                  · exact ⟨hCellSrc, hNotBlackStone, hMoveB, Or.inr ⟨rfl, hpr, hZoneAndGold.2⟩, hPinOk,
                      fun hK => by cases hK⟩
                  · rw [goldish_attacks_eq_gold _ .white .proSilver hg, attacks_non_line_eq_power _ .white .gold rfl]
                    exact hZoneAndGold.1
              · simp [hPS] at hPromBranch
          · dsimp only [att_range, raw_range, wk] at hRangeEmpty
            simp [hRangeEmpty] at hInSrc
    · rintro ⟨src, k, dst, promote, fk, rfl, hkPSG, hBase, hAttW⟩
      rcases hBase with ⟨hSrc, hNotBlackStone, hMoveB, hPromOrUnp, hPinOk, _⟩
      have hSrcNeWk : src ≠ wk := by intro heq; rw [heq, hwkAt] at hSrc; cases hSrc
      have hnlK : k.isLinePiece = false := by
        cases k <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.isLinePiece] at hkPSG ⊢
      have hPowSrc : (power .black src k).contains dst = true := by
        rwa [← attacks_non_line_eq_power pos.spec.board .black k hnlK]
      have hFkPSG : PositionAux.isPawnSilverGoldishKind fk = true := by
        rcases hPromOrUnp with ⟨_, rfl, _⟩ | ⟨_, hpr, _⟩
        · exact hkPSG
        · cases k <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.promote] at hkPSG hpr <;> subst hpr <;> rfl
      have hnlFk : fk.isLinePiece = false := by
        cases fk <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.isLinePiece] at hFkPSG ⊢
      have hPowW : (power .white wk fk).contains dst = true := by
        rwa [← attacks_non_line_eq_power pos.spec.board .white fk hnlFk]
      have hDstKing := non_leap_dest_in_king_power wk dst fk hFkPSG hPowW
      have hSrcLion := non_leap_src_in_lion_king_power wk src dst k hkPSG hSrcNeWk hPowSrc hDstKing
      have hSrcInCands : ((pos.pawn_silver_goldish &&& lion_king_power wk) &&& pos.black_bb).contains src = true := by
        simp [PositionAux.pawn_silver_goldish, hSrc, Cell.kind?, hkPSG, hSrcLion, Cell.isBlack]
      refine ⟨src, hSrcInCands, ?_⟩
      have hMustKind : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hSrc, Cell.kind?]
      rw [hMustKind]
      let raw_range := power .black src k &&& (king_power wk).andNot (pos.color_bb_and_stone .black)
      let att_range := Generated.restrict_by_pin bk pbb src raw_range
      have hDstInAttRange : att_range.contains dst = true := by
        dsimp only [att_range, raw_range]
        rw [restrict_by_pin_contains, BitBoard.contains_and, BitBoard.contains_andNot,
            Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨hPowSrc, hDstKing, hNotBlackStone⟩, hPinOk⟩
      have hNotEmpty : (!att_range.isEmpty) = true := by
        rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
        exact ⟨dst, hDstInAttRange⟩
      dsimp only [att_range, raw_range, wk] at hNotEmpty
      simp only [hNotEmpty, ↓reduceIte, List.mem_append]
      rcases hPromOrUnp with ⟨rfl, hfkEq, _⟩ | ⟨rfl, hpr, hZone⟩
      · subst fk
        left
        rw [List.mem_flatMap]
        refine ⟨dst, ?_, by simp⟩
        rw [BitBoard.mem_toList, BitBoard.contains_and, Bool.and_eq_true]
        refine ⟨hDstInAttRange, ?_⟩
        dsimp only [wk] at hPowW
        cases k <;> simp [PositionAux.isPawnSilverGoldishKind] at hkPSG <;>
          try exact hPowW
        all_goals (rw [← goldish_power_eq_gold .white _ rfl]; exact hPowW)
      · right
        have hPS : ((k == .pawn) || (k == .silver)) = true := by
          cases k <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.promote] at hkPSG hpr <;> rfl
        have hGoldFk : PositionAux.isGoldishKind fk = true := by
          cases k <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.promote] at hkPSG hpr <;>
            subst hpr <;> rfl
        have hPowGold : (power .white pos.white_king_pos .gold).contains dst = true := by
          rwa [← goldish_power_eq_gold .white fk hGoldFk]
        simp only [hPS, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList, BitBoard.contains_and,
          Bool.and_eq_true, List.mem_singleton]
        refine ⟨dst, ⟨hDstInAttRange, ?_⟩, rfl⟩
        rw [contains_promo_filter, Bool.and_eq_true, Bool.or_eq_true]
        exact ⟨hPowGold, hZone⟩
  · simp only [↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨src, k, dst, promote, fk, _, hkPSG, hBase, hAttW⟩
    rcases hBase with ⟨hSrc, _, hMove, hPromOrUnp, _, _⟩
    have hSrcNeWk : src ≠ wk := by intro heq; rw [heq, hwkAt] at hSrc; cases hSrc
    have hPowMove : (power .black src k).contains dst = true := by
      have hnl : k.isLinePiece = false := by
        cases k <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.isLinePiece] at hkPSG ⊢
      rwa [← attacks_non_line_eq_power pos.spec.board .black k hnl]
    have hFkPSG : PositionAux.isPawnSilverGoldishKind fk = true := by
      rcases hPromOrUnp with ⟨_, rfl, _⟩ | ⟨_, hpr, _⟩
      · exact hkPSG
      · cases k <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.promote] at hkPSG hpr <;> subst hpr <;> rfl
    have hPowW : (power .white wk fk).contains dst = true := by
      have hnl : fk.isLinePiece = false := by
        cases fk <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.isLinePiece] at hFkPSG ⊢
      rwa [← attacks_non_line_eq_power pos.spec.board .white fk hnl]
    have hDstKing := non_leap_dest_in_king_power wk dst fk hFkPSG hPowW
    have hSrcLion := non_leap_src_in_lion_king_power wk src dst k hkPSG hSrcNeWk hPowMove hDstKing
    have hInCands : ((pos.pawn_silver_goldish &&& lion_king_power wk) &&& pos.black_bb).contains src = true := by
      simp [PositionAux.pawn_silver_goldish, hSrc, Cell.kind?, hkPSG, hSrcLion, Cell.isBlack]
    have hEmptyF := (BitBoard.isEmpty_eq_true_iff _).mp hCandsEmpty src
    rw [hInCands] at hEmptyF; contradiction

theorem nodup_gen_non_leap_direct_core (pos : PositionAux)
    (bk : Option Square) (pbb : BitBoard) :
    ((Generated.gen_non_leap_direct pos bk pbb).map HintedMovement.core).Nodup := by
  unfold Generated.gen_non_leap_direct emit_move
  dsimp only [toIterList_bitboard]
  split
  · simp
  · rw [List.map_flatMap]
    apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
    · intro src _
      split
      · rw [List.map_append]
        apply nodup_append_disjoint
        · rw [List.map_flatMap]
          apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
          · intro d _; simp [HintedMovement.core]
          · intro d1 _ d2 _ hne z hz1 hz2
            simp [HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
        · split
          · rw [List.map_flatMap]
            apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
            · intro d _; simp [HintedMovement.core]
            · intro d1 _ d2 _ hne z hz1 hz2
              simp [HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
          · simp
        · intro z hz1 hz2
          split at hz2
          · rw [List.map_flatMap] at hz1 hz2
            simp [HintedMovement.core] at hz1 hz2
            rcases hz1 with ⟨d1, _, rfl⟩
            rcases hz2 with ⟨d2, _, heq⟩
            cases heq
          · simp at hz2
      · simp
    · intro s1 _ s2 _ hsne z hz1 hz2
      split at hz1 <;> try (simp at hz1; done)
      split at hz2 <;> try (simp at hz2; done)
      have hsrc1 : ∃ d p, z = Movement.move s1 d p := by
        simp only [List.mem_map, List.mem_append, List.mem_flatMap] at hz1
        rcases hz1 with ⟨hm, ⟨d, _, h1⟩ | h2, rfl⟩
        · simp at h1; subst h1; exact ⟨d, false, rfl⟩
        · split at h2 <;> try (simp at h2; done)
          rw [List.mem_flatMap] at h2; rcases h2 with ⟨d, _, h2'⟩
          simp at h2'; subst h2'; exact ⟨d, true, rfl⟩
      have hsrc2 : ∃ d p, z = Movement.move s2 d p := by
        simp only [List.mem_map, List.mem_append, List.mem_flatMap] at hz2
        rcases hz2 with ⟨hm, ⟨d, _, h1⟩ | h2, rfl⟩
        · simp at h1; subst h1; exact ⟨d, false, rfl⟩
        · split at h2 <;> try (simp at h2; done)
          rw [List.mem_flatMap] at h2; rcases h2 with ⟨d, _, h2'⟩
          simp at h2'; subst h2'; exact ⟨d, true, rfl⟩
      rcases hsrc1 with ⟨d1, p1, rfl⟩
      rcases hsrc2 with ⟨d2, p2, heq⟩
      cases heq; exact hsne rfl

-- ============================================================================
-- 4. Phase 3: `gen_leap_direct`
-- ============================================================================

private theorem mem_unp_and_prom_pair_nodup {s : Square} {k : Kind} {pos : PositionAux}
    {bbUnp bbProm : BitBoard} :
    (((IntoList.toIterList bbUnp).flatMap (fun dest => emit_move pos s k dest false) ++
      (IntoList.toIterList bbProm).flatMap (fun dest => emit_move pos s k dest true)).map
        HintedMovement.core).Nodup := by
  dsimp only [toIterList_bitboard]
  rw [List.map_append]
  apply nodup_append_disjoint
  · rw [List.map_flatMap]
    apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
    · intro d _; simp [emit_move, HintedMovement.core]
    · intro d1 _ d2 _ hne z hz1 hz2
      simp [emit_move, HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
  · rw [List.map_flatMap]
    apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
    · intro d _; simp [emit_move, HintedMovement.core]
    · intro d1 _ d2 _ hne z hz1 hz2
      simp [emit_move, HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
  · intro z hz1 hz2
    rw [List.map_flatMap] at hz1 hz2
    simp [emit_move, HintedMovement.core] at hz1 hz2
    rcases hz1 with ⟨d1, _, rfl⟩
    rcases hz2 with ⟨d2, _, heq⟩
    cases heq

private theorem src_of_mem_gen_lance_or_knight {pos : PositionAux} {bk : Option Square}
    {pbb : BitBoard} {sk : Kind} {attackers promo_gold : BitBoard} {z : Movement}
    (hz : z ∈ (Generated.gen_lance_or_knight_direct pos bk pbb sk attackers promo_gold).map
      HintedMovement.core) :
    ∃ s ∈ attackers.toList, ∃ d p, z = .move s d p := by
  unfold Generated.gen_lance_or_knight_direct emit_move at hz
  dsimp only [toIterList_bitboard] at hz
  split at hz
  · simp at hz
  · simp only [List.mem_map, List.mem_flatMap, List.mem_append] at hz
    rcases hz with ⟨hm, ⟨s, hs, ⟨d, _, h1⟩ | ⟨d, _, h2⟩⟩, rfl⟩
    · simp at h1; subst h1; exact ⟨s, hs, d, false, rfl⟩
    · simp at h2; subst h2; exact ⟨s, hs, d, true, rfl⟩

theorem mem_gen_lance_or_knight_direct_iff (pos : PositionAux)
    {sk pk : Kind} (hSk : (sk = .lance ∧ pk = .proLance) ∨ (sk = .knight ∧ pk = .proKnight))
    (hm : HintedMovement) :
    let bk := pos.black_king_pos
    let pbb := Generated.compute_pinned_bb pos .black .black
    let wk := pos.white_king_pos
    let promo_gold := reachable pos .white wk .gold true
    hm ∈ Generated.gen_lance_or_knight_direct pos bk pbb sk (pos.bitboard .black sk) promo_gold ↔
      ∃ src dst promote fk,
        hm = .move src sk dst promote (pos.get_kind dst) ∧
        IsBaseMove pos src sk dst promote fk ∧
        Spec.attacks pos.spec.board .white fk wk dst = true := by
  intro bk pbb wk promo_gold
  have hSkInfo : sk ≠ .king ∧ sk.promote = some pk ∧ PositionAux.isGoldishKind pk = true := by
    rcases hSk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rcases hSkInfo with ⟨hSkNeKing, hSkProm, hPkGold⟩
  unfold Generated.gen_lance_or_knight_direct emit_move
  dsimp only [toIterList_bitboard]
  by_cases hEmp : (pos.bitboard .black sk).isEmpty
  · simp only [hEmp, ↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨src, _, _, _, _, hBase, _⟩
    have hIn : (pos.bitboard .black sk).contains src = true := by simp [hBase.1]
    have hF := (BitBoard.isEmpty_eq_true_iff _).mp hEmp src
    rw [hIn] at hF; contradiction
  · simp only [hEmp, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList,
      List.mem_append]
    constructor
    · rintro ⟨src, hSrcIn, ⟨dst, hDstIn, hEm⟩ | ⟨dst, hDstIn, hEm⟩⟩
      · simp only [List.mem_singleton] at hEm; subst hEm
        rw [contains_bitboard, beq_iff_eq] at hSrcIn
        rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
            contains_reachable_white_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hDstIn
        rcases hDstIn with ⟨⟨hMoveB, hPinOk⟩, hAttW, hNotBS⟩
        have hMov := reverse_attack_is_movable pos.spec.board sk wk dst hAttW
        refine ⟨src, dst, false, sk, rfl, ?_, hAttW⟩
        exact ⟨hSrcIn, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, hMov⟩, hPinOk, fun hK => absurd hK hSkNeKing⟩
      · simp only [List.mem_singleton] at hEm; subst hEm
        rw [contains_bitboard, beq_iff_eq] at hSrcIn
        rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
            Bool.and_eq_true, Bool.and_eq_true] at hDstIn
        rcases hDstIn with ⟨⟨hMoveB, hPinOk⟩, hPromDst⟩
        have hZoneAndGold : Spec.attacks pos.spec.board .white .gold wk dst = true ∧
            (!(pos.color_bb_and_stone .black).contains dst) = true ∧
            (Spec.isBlackPromotableSq src = true ∨ Spec.isBlackPromotableSq dst = true) := by
          dsimp only [promo_gold] at hPromDst
          rw [contains_promo_filter, contains_reachable_white_true,
              Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hPromDst
          exact ⟨hPromDst.1.1, hPromDst.1.2, hPromDst.2⟩
        have hAttPk : Spec.attacks pos.spec.board .white pk wk dst = true := by
          rw [goldish_attacks_eq_gold _ .white pk hPkGold]; exact hZoneAndGold.1
        refine ⟨src, dst, true, pk, rfl, ?_, hAttPk⟩
        exact ⟨hSrcIn, hZoneAndGold.2.1, hMoveB, Or.inr ⟨rfl, hSkProm, hZoneAndGold.2.2⟩,
          hPinOk, fun hK => absurd hK hSkNeKing⟩
    · rintro ⟨src, dst, promote, fk, rfl, hBase, hAttW⟩
      rcases hBase with ⟨hSrc, hNotBS, hMoveB, hPromOrUnp, hPinOk, _⟩
      refine ⟨src, by simp [hSrc], ?_⟩
      rcases hPromOrUnp with ⟨rfl, rfl, _⟩ | ⟨rfl, hpr, hZone⟩
      · left
        refine ⟨dst, ?_, by simp⟩
        rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
            contains_reachable_white_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨hMoveB, hPinOk⟩, hAttW, hNotBS⟩
      · right
        have hfkEq : fk = pk := by rw [hSkProm] at hpr; exact (Option.some.inj hpr).symm
        subst hfkEq
        have hGoldW : Spec.attacks pos.spec.board .white .gold wk dst = true := by
          rwa [← goldish_attacks_eq_gold _ .white fk hPkGold]
        refine ⟨dst, ?_, by simp⟩
        dsimp only [promo_gold]
        rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
            contains_promo_filter, contains_reachable_white_true,
            Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true]
        exact ⟨⟨hMoveB, hPinOk⟩, ⟨hGoldW, hNotBS⟩, hZone⟩

private theorem king_reach_pro_bishop_eq (pos : PositionAux) :
    let wk := pos.white_king_pos
    let excl := pos.color_bb_and_stone .black
    ((bishop_reachable pos.occupied_bb wk).andNot excl ||| (king_power wk).andNot excl) =
      reachable pos .white wk .proBishop true := by
  ext dst
  simp only [BitBoard.contains_or, BitBoard.contains_andNot, contains_reachable_white_true]
  unfold bishop_reachable
  rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
      proBishop_attacks_eq, bishop_attacks_color_indep _ .white]
  cases Spec.attacks pos.spec.board .black .bishop pos.white_king_pos dst <;>
  cases (king_power pos.white_king_pos).contains dst <;>
  cases (pos.color_bb_and_stone .black).contains dst <;> rfl

private theorem king_reach_pro_rook_eq (pos : PositionAux) :
    let wk := pos.white_king_pos
    let excl := pos.color_bb_and_stone .black
    ((rook_reachable pos.occupied_bb wk).andNot excl ||| (king_power wk).andNot excl) =
      reachable pos .white wk .proRook true := by
  ext dst
  simp only [BitBoard.contains_or, BitBoard.contains_andNot, contains_reachable_white_true]
  unfold rook_reachable
  rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
      proRook_attacks_eq, rook_attacks_color_indep _ .white]
  cases Spec.attacks pos.spec.board .black .rook pos.white_king_pos dst <;>
  cases (king_power pos.white_king_pos).contains dst <;>
  cases (pos.color_bb_and_stone .black).contains dst <;> rfl

theorem mem_gen_leap_direct_iff (pos : PositionAux) (hm : HintedMovement) :
    let bk := pos.black_king_pos
    let pbb := Generated.compute_pinned_bb pos .black .black
    hm ∈ Generated.gen_leap_direct pos bk pbb ↔ IsLeapDirectEmit pos hm := by
  intro bk pbb
  let wk := pos.white_king_pos
  unfold Generated.gen_leap_direct IsLeapDirectEmit
  simp only [List.mem_append]
  -- Decompose into 3 sections: (Lance/Knight), (Bishop/ProBishop), (Rook/ProRook)
  have hSec1 : (hm ∈ if (!(pos.bitboard .black .lance).isEmpty || !(pos.bitboard .black .knight).isEmpty) then
      Generated.gen_lance_or_knight_direct pos bk pbb .lance (pos.bitboard .black .lance) (reachable pos .white wk .gold true) ++
      Generated.gen_lance_or_knight_direct pos bk pbb .knight (pos.bitboard .black .knight) (reachable pos .white wk .gold true)
    else []) ↔
      ∃ src k dst promote fk,
        hm = .move src k dst promote (pos.get_kind dst) ∧
        (k = .lance ∨ k = .knight) ∧
        IsBaseMove pos src k dst promote fk ∧
        Spec.attacks pos.spec.board .white fk wk dst = true := by
    by_cases hLK : !(pos.bitboard .black .lance).isEmpty || !(pos.bitboard .black .knight).isEmpty
    · simp only [hLK, ↓reduceIte, List.mem_append]
      rw [show hm ∈ Generated.gen_lance_or_knight_direct pos bk pbb .lance (pos.bitboard .black .lance) (reachable pos .white wk .gold true) ↔ _ from
            mem_gen_lance_or_knight_direct_iff pos (Or.inl ⟨rfl, rfl⟩) hm,
          show hm ∈ Generated.gen_lance_or_knight_direct pos bk pbb .knight (pos.bitboard .black .knight) (reachable pos .white wk .gold true) ↔ _ from
            mem_gen_lance_or_knight_direct_iff pos (Or.inr ⟨rfl, rfl⟩) hm]
      constructor
      · rintro (⟨src, dst, pr, fk, h1, h2, h3⟩ | ⟨src, dst, pr, fk, h1, h2, h3⟩)
        · exact ⟨src, .lance, dst, pr, fk, h1, Or.inl rfl, h2, h3⟩
        · exact ⟨src, .knight, dst, pr, fk, h1, Or.inr rfl, h2, h3⟩
      · rintro ⟨src, k, dst, pr, fk, h1, rfl | rfl, h2, h3⟩
        · left; exact ⟨src, dst, pr, fk, h1, h2, h3⟩
        · right; exact ⟨src, dst, pr, fk, h1, h2, h3⟩
    · simp only [hLK, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨src, k, _, _, _, _, rfl | rfl, hBase, _⟩
      · have hE : (pos.bitboard .black .lance).isEmpty = true := by
          cases he : (pos.bitboard .black .lance).isEmpty <;> simp_all
        have hF := (BitBoard.isEmpty_eq_true_iff _).mp hE src
        simp [hBase.1] at hF
      · have hE : (pos.bitboard .black .knight).isEmpty = true := by
          cases he : (pos.bitboard .black .knight).isEmpty <;> simp_all
        have hF := (BitBoard.isEmpty_eq_true_iff _).mp hE src
        simp [hBase.1] at hF
  rw [hSec1]
  -- Helper for Bishop/ProBishop section
  have hSec2 : (let promote_layer := pos.kind_bb_promote_layer
      let bishopish_black := pos.bishopish &&& pos.black_bb
      hm ∈ if !bishopish_black.isEmpty then
        let bishop_bb := bishopish_black.andNot promote_layer
        let pro_bishop_bb := bishopish_black &&& promote_layer
        let occ := pos.occupied_bb
        let excl := pos.color_bb_and_stone .black
        let king_reach_bishop := if !bishop_bb.isEmpty then (bishop_reachable occ wk).andNot excl else BitBoard.EMPTY
        let king_reach_pro_bishop := if !bishop_bb.isEmpty then king_reach_bishop ||| (king_power wk).andNot excl else reachable pos .white wk .proBishop true
        let king_reach_pro_bishop_restricted := king_reach_pro_bishop &&& BitBoard.BLACK_PROMOTABLE
        (IntoList.toIterList bishop_bb).flatMap (fun attacker_pos =>
          let raw_reach := reachable_sub pos .black attacker_pos .bishop
          let attacker_reachable := Generated.restrict_by_pin bk pbb attacker_pos raw_reach
          (IntoList.toIterList (attacker_reachable &&& king_reach_bishop)).flatMap (fun dest =>
            emit_move pos attacker_pos .bishop dest false) ++
          (let promo_cands := if BitBoard.BLACK_PROMOTABLE.contains attacker_pos then king_reach_pro_bishop else king_reach_pro_bishop_restricted
           (IntoList.toIterList (attacker_reachable &&& promo_cands)).flatMap (fun dest =>
             emit_move pos attacker_pos .bishop dest true))) ++
        (IntoList.toIterList pro_bishop_bb).flatMap (fun attacker_pos =>
          let raw_reach := reachable_sub pos .black attacker_pos .proBishop
          let attacker_reachable := Generated.restrict_by_pin bk pbb attacker_pos raw_reach
          (IntoList.toIterList (attacker_reachable &&& king_reach_pro_bishop)).flatMap (fun dest =>
            emit_move pos attacker_pos .proBishop dest false))
      else []) ↔
      ∃ src k dst promote fk,
        hm = .move src k dst promote (pos.get_kind dst) ∧
        (k = .bishop ∨ k = .proBishop) ∧
        IsBaseMove pos src k dst promote fk ∧
        Spec.attacks pos.spec.board .white fk wk dst = true := by
    dsimp only [toIterList_bitboard]
    let bishopish_black := pos.bishopish &&& pos.black_bb
    by_cases hBB : !bishopish_black.isEmpty
    · simp only [bishopish_black, hBB, ↓reduceIte, List.mem_append, List.mem_flatMap, BitBoard.mem_toList]
      let bishop_bb := (pos.bishopish &&& pos.black_bb).andNot pos.kind_bb_promote_layer
      have hKRPB : (if !bishop_bb.isEmpty then
          (if !bishop_bb.isEmpty then (bishop_reachable pos.occupied_bb wk).andNot (pos.color_bb_and_stone .black) else BitBoard.EMPTY) |||
            (king_power wk).andNot (pos.color_bb_and_stone .black)
        else reachable pos .white wk .proBishop true) = reachable pos .white wk .proBishop true := by
        by_cases hne : !bishop_bb.isEmpty
        · simp only [hne, ↓reduceIte]; exact king_reach_pro_bishop_eq pos
        · simp [hne]
      rw [hKRPB]
      constructor
      · rintro (⟨src, hSrcB, hInB⟩ | ⟨src, hSrcPB, dst, hDstPB, hEm⟩)
        · rw [contains_bishop_split_unpromoted, beq_iff_eq] at hSrcB
          have hBishNotEmpty : (!bishop_bb.isEmpty) = true := by
            rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
            exact ⟨src, by rw [contains_bishop_split_unpromoted, beq_iff_eq]; exact hSrcB⟩
          dsimp only [bishop_bb] at hBishNotEmpty
          simp only [hBishNotEmpty, ↓reduceIte, emit_move, List.mem_singleton] at hInB
          rcases hInB with ⟨dst, hDstIn, rfl⟩ | ⟨dst, hDstIn, rfl⟩
          · rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                BitBoard.contains_andNot, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hDstIn
            rcases hDstIn with ⟨⟨hMoveB, hPinOk⟩, hBishW, hNotBS⟩
            unfold bishop_reachable at hBishW
            rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
                ← bishop_attacks_color_indep _ .white] at hBishW
            refine ⟨src, .bishop, dst, false, .bishop, rfl, Or.inl rfl, ?_, hBishW⟩
            exact ⟨hSrcB, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, rfl⟩, hPinOk, fun hK => by cases hK⟩
          · rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                Bool.and_eq_true, Bool.and_eq_true] at hDstIn
            rcases hDstIn with ⟨⟨hMoveB, hPinOk⟩, hPromIn⟩
            rw [contains_promo_filter, contains_reachable_white_true,
                Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hPromIn
            refine ⟨src, .bishop, dst, true, .proBishop, rfl, Or.inl rfl, ?_, hPromIn.1.1⟩
            exact ⟨hSrcB, hPromIn.1.2, hMoveB, Or.inr ⟨rfl, rfl, hPromIn.2⟩, hPinOk, fun hK => by cases hK⟩
        · simp only [emit_move, List.mem_singleton] at hEm; subst hEm
          rw [contains_bishop_split_promoted, beq_iff_eq] at hSrcPB
          rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
              contains_reachable_white_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hDstPB
          rcases hDstPB with ⟨⟨hMoveB, hPinOk⟩, hAttW, hNotBS⟩
          refine ⟨src, .proBishop, dst, false, .proBishop, rfl, Or.inr rfl, ?_, hAttW⟩
          exact ⟨hSrcPB, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, rfl⟩, hPinOk, fun hK => by cases hK⟩
      · rintro ⟨src, k, dst, pr, fk, rfl, rfl | rfl, hBase, hAttW⟩
        · left
          rcases hBase with ⟨hSrc, hNotBS, hMoveB, hPromOrUnp, hPinOk, _⟩
          have hSrcInB : bishop_bb.contains src = true := by
            rw [contains_bishop_split_unpromoted, beq_iff_eq]; exact hSrc
          have hBishNotEmpty : (!bishop_bb.isEmpty) = true := by
            rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]; exact ⟨src, hSrcInB⟩
          dsimp only [bishop_bb] at hBishNotEmpty
          refine ⟨src, hSrcInB, ?_⟩
          simp only [hBishNotEmpty, ↓reduceIte, emit_move, List.mem_singleton]
          rcases hPromOrUnp with ⟨rfl, rfl, _⟩ | ⟨rfl, hpr, hZone⟩
          · left
            refine ⟨dst, ?_, rfl⟩
            rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                BitBoard.contains_andNot, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
            refine ⟨⟨hMoveB, hPinOk⟩, ?_, hNotBS⟩
            unfold bishop_reachable
            rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)]
            exact hAttW
          · right
            have hfkEq : fk = .proBishop := by simp [Kind.promote] at hpr; exact hpr.symm
            subst hfkEq
            refine ⟨dst, ?_, rfl⟩
            rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                contains_promo_filter, contains_reachable_white_true,
                Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true]
            exact ⟨⟨hMoveB, hPinOk⟩, ⟨hAttW, hNotBS⟩, hZone⟩
        · right
          rcases hBase with ⟨hSrc, hNotBS, hMoveB, ⟨rfl, rfl, _⟩ | ⟨_, hpr, _⟩, hPinOk, _⟩
          · refine ⟨src, by rw [contains_bishop_split_promoted, beq_iff_eq]; exact hSrc, dst, ?_, by simp [emit_move]⟩
            rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                contains_reachable_white_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
            exact ⟨⟨hMoveB, hPinOk⟩, hAttW, hNotBS⟩
          · simp [Kind.promote] at hpr
    · simp only [bishopish_black, hBB, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨src, k, _, _, _, _, rfl | rfl, hBase, _⟩ <;>
      · have hE : bishopish_black.isEmpty = true := by cases he : bishopish_black.isEmpty <;> simp_all
        have hF := (BitBoard.isEmpty_eq_true_iff _).mp hE src
        simp [bishopish_black, PositionAux.bishopish, hBase.1, Cell.kind?, PositionAux.isBishopishKind, Cell.isBlack] at hF
  -- Helper for Rook/ProRook section
  have hSec3 : (let promote_layer := pos.kind_bb_promote_layer
      let rookish_black := pos.rookish &&& pos.black_bb
      hm ∈ if !rookish_black.isEmpty then
        let rook_bb := rookish_black.andNot promote_layer
        let pro_rook_bb := rookish_black &&& promote_layer
        let occ := pos.occupied_bb
        let excl := pos.color_bb_and_stone .black
        let king_reach_rook := if !rook_bb.isEmpty then (rook_reachable occ wk).andNot excl else BitBoard.EMPTY
        let king_reach_pro_rook := if !rook_bb.isEmpty then king_reach_rook ||| (king_power wk).andNot excl else reachable pos .white wk .proRook true
        let king_reach_pro_rook_restricted := king_reach_pro_rook &&& BitBoard.BLACK_PROMOTABLE
        (IntoList.toIterList rook_bb).flatMap (fun attacker_pos =>
          let raw_reach := reachable_sub pos .black attacker_pos .rook
          let attacker_reachable := Generated.restrict_by_pin bk pbb attacker_pos raw_reach
          (IntoList.toIterList (attacker_reachable &&& king_reach_rook)).flatMap (fun dest =>
            emit_move pos attacker_pos .rook dest false) ++
          (let promo_cands := if BitBoard.BLACK_PROMOTABLE.contains attacker_pos then king_reach_pro_rook else king_reach_pro_rook_restricted
           (IntoList.toIterList (attacker_reachable &&& promo_cands)).flatMap (fun dest =>
             emit_move pos attacker_pos .rook dest true))) ++
        (IntoList.toIterList pro_rook_bb).flatMap (fun attacker_pos =>
          let raw_reach := reachable_sub pos .black attacker_pos .proRook
          let attacker_reachable := Generated.restrict_by_pin bk pbb attacker_pos raw_reach
          (IntoList.toIterList (attacker_reachable &&& king_reach_pro_rook)).flatMap (fun dest =>
            emit_move pos attacker_pos .proRook dest false))
      else []) ↔
      ∃ src k dst promote fk,
        hm = .move src k dst promote (pos.get_kind dst) ∧
        (k = .rook ∨ k = .proRook) ∧
        IsBaseMove pos src k dst promote fk ∧
        Spec.attacks pos.spec.board .white fk wk dst = true := by
    dsimp only [toIterList_bitboard]
    let rookish_black := pos.rookish &&& pos.black_bb
    by_cases hRB : !rookish_black.isEmpty
    · simp only [rookish_black, hRB, ↓reduceIte, List.mem_append, List.mem_flatMap, BitBoard.mem_toList]
      let rook_bb := (pos.rookish &&& pos.black_bb).andNot pos.kind_bb_promote_layer
      have hKRPR : (if !rook_bb.isEmpty then
          (if !rook_bb.isEmpty then (rook_reachable pos.occupied_bb wk).andNot (pos.color_bb_and_stone .black) else BitBoard.EMPTY) |||
            (king_power wk).andNot (pos.color_bb_and_stone .black)
        else reachable pos .white wk .proRook true) = reachable pos .white wk .proRook true := by
        by_cases hne : !rook_bb.isEmpty
        · simp only [hne, ↓reduceIte]; exact king_reach_pro_rook_eq pos
        · simp [hne]
      rw [hKRPR]
      constructor
      · rintro (⟨src, hSrcR, hInR⟩ | ⟨src, hSrcPR, dst, hDstPR, hEm⟩)
        · rw [contains_rook_split_unpromoted, beq_iff_eq] at hSrcR
          have hRookNotEmpty : (!rook_bb.isEmpty) = true := by
            rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
            exact ⟨src, by rw [contains_rook_split_unpromoted, beq_iff_eq]; exact hSrcR⟩
          dsimp only [rook_bb] at hRookNotEmpty
          simp only [hRookNotEmpty, ↓reduceIte, emit_move, List.mem_singleton] at hInR
          rcases hInR with ⟨dst, hDstIn, rfl⟩ | ⟨dst, hDstIn, rfl⟩
          · rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                BitBoard.contains_andNot, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hDstIn
            rcases hDstIn with ⟨⟨hMoveB, hPinOk⟩, hRookW, hNotBS⟩
            unfold rook_reachable at hRookW
            rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
                ← rook_attacks_color_indep _ .white] at hRookW
            refine ⟨src, .rook, dst, false, .rook, rfl, Or.inl rfl, ?_, hRookW⟩
            exact ⟨hSrcR, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, rfl⟩, hPinOk, fun hK => by cases hK⟩
          · rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                Bool.and_eq_true, Bool.and_eq_true] at hDstIn
            rcases hDstIn with ⟨⟨hMoveB, hPinOk⟩, hPromIn⟩
            rw [contains_promo_filter, contains_reachable_white_true,
                Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hPromIn
            refine ⟨src, .rook, dst, true, .proRook, rfl, Or.inl rfl, ?_, hPromIn.1.1⟩
            exact ⟨hSrcR, hPromIn.1.2, hMoveB, Or.inr ⟨rfl, rfl, hPromIn.2⟩, hPinOk, fun hK => by cases hK⟩
        · simp only [emit_move, List.mem_singleton] at hEm; subst hEm
          rw [contains_rook_split_promoted, beq_iff_eq] at hSrcPR
          rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
              contains_reachable_white_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hDstPR
          rcases hDstPR with ⟨⟨hMoveB, hPinOk⟩, hAttW, hNotBS⟩
          refine ⟨src, .proRook, dst, false, .proRook, rfl, Or.inr rfl, ?_, hAttW⟩
          exact ⟨hSrcPR, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, rfl⟩, hPinOk, fun hK => by cases hK⟩
      · rintro ⟨src, k, dst, pr, fk, rfl, rfl | rfl, hBase, hAttW⟩
        · left
          rcases hBase with ⟨hSrc, hNotBS, hMoveB, hPromOrUnp, hPinOk, _⟩
          have hSrcInR : rook_bb.contains src = true := by
            rw [contains_rook_split_unpromoted, beq_iff_eq]; exact hSrc
          have hRookNotEmpty : (!rook_bb.isEmpty) = true := by
            rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]; exact ⟨src, hSrcInR⟩
          dsimp only [rook_bb] at hRookNotEmpty
          refine ⟨src, hSrcInR, ?_⟩
          simp only [hRookNotEmpty, ↓reduceIte, emit_move, List.mem_singleton]
          rcases hPromOrUnp with ⟨rfl, rfl, _⟩ | ⟨rfl, hpr, hZone⟩
          · left
            refine ⟨dst, ?_, rfl⟩
            rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                BitBoard.contains_andNot, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
            refine ⟨⟨hMoveB, hPinOk⟩, ?_, hNotBS⟩
            unfold rook_reachable
            rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos)]
            exact hAttW
          · right
            have hfkEq : fk = .proRook := by simp [Kind.promote] at hpr; exact hpr.symm
            subst hfkEq
            refine ⟨dst, ?_, rfl⟩
            rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                contains_promo_filter, contains_reachable_white_true,
                Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true]
            exact ⟨⟨hMoveB, hPinOk⟩, ⟨hAttW, hNotBS⟩, hZone⟩
        · right
          rcases hBase with ⟨hSrc, hNotBS, hMoveB, ⟨rfl, rfl, _⟩ | ⟨_, hpr, _⟩, hPinOk, _⟩
          · refine ⟨src, by rw [contains_rook_split_promoted, beq_iff_eq]; exact hSrc, dst, ?_, by simp [emit_move]⟩
            rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                contains_reachable_white_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
            exact ⟨⟨hMoveB, hPinOk⟩, hAttW, hNotBS⟩
          · simp [Kind.promote] at hpr
    · simp only [rookish_black, hRB, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨src, k, _, _, _, _, rfl | rfl, hBase, _⟩ <;>
      · have hE : rookish_black.isEmpty = true := by cases he : rookish_black.isEmpty <;> simp_all
        have hF := (BitBoard.isEmpty_eq_true_iff _).mp hE src
        simp [rookish_black, PositionAux.rookish, hBase.1, Cell.kind?, PositionAux.isRookishKind, Cell.isBlack] at hF
  dsimp only at hSec2 hSec3 ⊢
  rw [hSec2, hSec3]
  constructor
  · rintro (⟨src, k, dst, pr, fk, h1, h2, h3, h4⟩ |
            ⟨src, k, dst, pr, fk, h1, h2, h3, h4⟩ |
            ⟨src, k, dst, pr, fk, h1, h2, h3, h4⟩)
    · refine ⟨src, k, dst, pr, fk, h1, ?_, h3, h4⟩; rcases h2 with rfl | rfl <;> rfl
    · refine ⟨src, k, dst, pr, fk, h1, ?_, h3, h4⟩; rcases h2 with rfl | rfl <;> rfl
    · refine ⟨src, k, dst, pr, fk, h1, ?_, h3, h4⟩; rcases h2 with rfl | rfl <;> rfl
  · rintro ⟨src, k, dst, pr, fk, h1, hLeap, h3, h4⟩
    cases k <;> simp [isLeapDirectKind] at hLeap
    · left; exact ⟨src, .lance, dst, pr, fk, h1, Or.inl rfl, h3, h4⟩
    · left; exact ⟨src, .knight, dst, pr, fk, h1, Or.inr rfl, h3, h4⟩
    · right; left; exact ⟨src, .bishop, dst, pr, fk, h1, Or.inl rfl, h3, h4⟩
    · right; right; exact ⟨src, .rook, dst, pr, fk, h1, Or.inl rfl, h3, h4⟩
    · right; left; exact ⟨src, .proBishop, dst, pr, fk, h1, Or.inr rfl, h3, h4⟩
    · right; right; exact ⟨src, .proRook, dst, pr, fk, h1, Or.inr rfl, h3, h4⟩

theorem nodup_gen_leap_direct_core (pos : PositionAux)
    (bk : Option Square) (pbb : BitBoard) :
    ((Generated.gen_leap_direct pos bk pbb).map HintedMovement.core).Nodup := by
  -- Helper: any move emitted by a source-square loop over `bb` has `source ∈ bb`
  have nodupSingleOnly : ∀ (bb : BitBoard) (k : Kind) (destFn : Square → BitBoard),
      (((IntoList.toIterList bb).flatMap (fun s =>
        (IntoList.toIterList (destFn s)).flatMap (fun d => emit_move pos s k d false))).map
          HintedMovement.core).Nodup := by
    intro bb k destFn
    dsimp only [toIterList_bitboard]
    rw [List.map_flatMap]
    apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
    · intro s _
      rw [List.map_flatMap]
      apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
      · intro d _; simp [emit_move, HintedMovement.core]
      · intro d1 _ d2 _ hne z hz1 hz2
        simp [emit_move, HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
    · intro s1 _ s2 _ hsne z hz1 hz2
      rw [List.map_flatMap] at hz1 hz2
      simp [emit_move, HintedMovement.core] at hz1 hz2
      rcases hz1 with ⟨d1, _, rfl⟩
      rcases hz2 with ⟨d2, _, heq⟩
      cases heq; exact hsne rfl
  have nodupPairLoop : ∀ (bb : BitBoard) (k : Kind) (unpFn promFn : Square → BitBoard),
      (((IntoList.toIterList bb).flatMap (fun s =>
        (IntoList.toIterList (unpFn s)).flatMap (fun d => emit_move pos s k d false) ++
        (IntoList.toIterList (promFn s)).flatMap (fun d => emit_move pos s k d true))).map
          HintedMovement.core).Nodup := by
    intro bb k unpFn promFn
    dsimp only [toIterList_bitboard]
    rw [List.map_flatMap]
    apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
    · intro s _; exact mem_unp_and_prom_pair_nodup
    · intro s1 _ s2 _ hsne z hz1 hz2
      simp only [List.mem_map, List.mem_append, List.mem_flatMap, emit_move, List.mem_singleton] at hz1 hz2
      have h1 : ∃ d p, z = .move s1 d p := by
        rcases hz1 with ⟨hm, ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩, rfl⟩
        · exact ⟨d, false, rfl⟩
        · exact ⟨d, true, rfl⟩
      have h2 : ∃ d p, z = .move s2 d p := by
        rcases hz2 with ⟨hm, ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩, rfl⟩
        · exact ⟨d, false, rfl⟩
        · exact ⟨d, true, rfl⟩
      rcases h1 with ⟨d1, p1, rfl⟩; rcases h2 with ⟨d2, p2, heq⟩
      cases heq; exact hsne rfl
  unfold Generated.gen_leap_direct
  dsimp only
  rw [List.map_append, List.map_append]
  -- Extract source kind ownership from each sub-list to establish pairwise disjointness!
  have hOwnLK : ∀ z ∈ (if (!(pos.bitboard .black .lance).isEmpty || !(pos.bitboard .black .knight).isEmpty) then
      Generated.gen_lance_or_knight_direct pos bk pbb .lance (pos.bitboard .black .lance) (reachable pos .white pos.white_king_pos .gold true) ++
      Generated.gen_lance_or_knight_direct pos bk pbb .knight (pos.bitboard .black .knight) (reachable pos .white pos.white_king_pos .gold true)
    else []).map HintedMovement.core,
      ∃ s d p, z = .move s d p ∧ (pos.spec.board s = .piece .black .lance ∨ pos.spec.board s = .piece .black .knight) := by
    intro z hz
    split at hz <;> try (simp at hz; done)
    rw [List.map_append, List.mem_append] at hz
    rcases hz with hzL | hzN
    · rcases src_of_mem_gen_lance_or_knight hzL with ⟨s, hs, d, p, rfl⟩
      rw [BitBoard.mem_toList, contains_bitboard, beq_iff_eq] at hs
      exact ⟨s, d, p, rfl, Or.inl hs⟩
    · rcases src_of_mem_gen_lance_or_knight hzN with ⟨s, hs, d, p, rfl⟩
      rw [BitBoard.mem_toList, contains_bitboard, beq_iff_eq] at hs
      exact ⟨s, d, p, rfl, Or.inr hs⟩
  apply nodup_append_disjoint
  · -- Lance + Knight Nodup
    split
    · rw [List.map_append]
      apply nodup_append_disjoint
      · unfold Generated.gen_lance_or_knight_direct
        split
        · simp
        · exact nodupPairLoop _ .lance _ _
      · unfold Generated.gen_lance_or_knight_direct
        split
        · simp
        · exact nodupPairLoop _ .knight _ _
      · intro z hzL hzN
        rcases src_of_mem_gen_lance_or_knight hzL with ⟨s1, hs1, d1, p1, rfl⟩
        rcases src_of_mem_gen_lance_or_knight hzN with ⟨s2, hs2, d2, p2, heq⟩
        cases heq
        rw [BitBoard.mem_toList, contains_bitboard, beq_iff_eq] at hs1 hs2
        rw [hs1] at hs2; contradiction
    · simp
  · apply nodup_append_disjoint
    · -- Bishop + ProBishop Nodup
      split
      · rw [List.map_append]
        apply nodup_append_disjoint (nodupPairLoop _ .bishop _ _) (nodupSingleOnly _ .proBishop _)
        intro z hzB hzPB
        dsimp only [toIterList_bitboard] at hzB hzPB
        simp only [List.mem_map, List.mem_flatMap, List.mem_append, emit_move, List.mem_singleton] at hzB hzPB
        rcases hzB with ⟨_, ⟨s1, hs1, ⟨d1, _, rfl⟩ | ⟨d1, _, rfl⟩⟩, rfl⟩ <;>
        rcases hzPB with ⟨_, ⟨s2, hs2, d2, _, rfl⟩, heq⟩
        · cases heq
          rw [BitBoard.mem_toList, contains_bishop_split_unpromoted, beq_iff_eq] at hs1
          rw [BitBoard.mem_toList, contains_bishop_split_promoted, beq_iff_eq] at hs2
          rw [hs1] at hs2; contradiction
        · cases heq
      · simp
    · -- Rook + ProRook Nodup
      split
      · rw [List.map_append]
        apply nodup_append_disjoint (nodupPairLoop _ .rook _ _) (nodupSingleOnly _ .proRook _)
        intro z hzR hzPR
        dsimp only [toIterList_bitboard] at hzR hzPR
        simp only [List.mem_map, List.mem_flatMap, List.mem_append, emit_move, List.mem_singleton] at hzR hzPR
        rcases hzR with ⟨_, ⟨s1, hs1, ⟨d1, _, rfl⟩ | ⟨d1, _, rfl⟩⟩, rfl⟩ <;>
        rcases hzPR with ⟨_, ⟨s2, hs2, d2, _, rfl⟩, heq⟩
        · cases heq
          rw [BitBoard.mem_toList, contains_rook_split_unpromoted, beq_iff_eq] at hs1
          rw [BitBoard.mem_toList, contains_rook_split_promoted, beq_iff_eq] at hs2
          rw [hs1] at hs2; contradiction
        · cases heq
      · simp
    · -- Disjoint (Bishop/ProBishop) vs (Rook/ProRook)
      intro z hzB hzR
      split at hzB <;> try (simp at hzB; done)
      split at hzR <;> try (simp at hzR; done)
      dsimp only [toIterList_bitboard] at hzB hzR
      simp only [List.map_append, List.mem_append, List.mem_map, List.mem_flatMap, emit_move, List.mem_singleton] at hzB hzR
      have hsB : ∃ s d p, z = .move s d p ∧ (pos.spec.board s = .piece .black .bishop ∨ pos.spec.board s = .piece .black .proBishop) := by
        rcases hzB with ⟨_, ⟨s, hs, ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩⟩, rfl⟩ | ⟨_, ⟨s, hs, d, _, rfl⟩, rfl⟩
        · rw [BitBoard.mem_toList, contains_bishop_split_unpromoted, beq_iff_eq] at hs; exact ⟨s, d, false, rfl, Or.inl hs⟩
        · rw [BitBoard.mem_toList, contains_bishop_split_unpromoted, beq_iff_eq] at hs; exact ⟨s, d, true, rfl, Or.inl hs⟩
        · rw [BitBoard.mem_toList, contains_bishop_split_promoted, beq_iff_eq] at hs; exact ⟨s, d, false, rfl, Or.inr hs⟩
      have hsR : ∃ s d p, z = .move s d p ∧ (pos.spec.board s = .piece .black .rook ∨ pos.spec.board s = .piece .black .proRook) := by
        rcases hzR with ⟨_, ⟨s, hs, ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩⟩, rfl⟩ | ⟨_, ⟨s, hs, d, _, rfl⟩, rfl⟩
        · rw [BitBoard.mem_toList, contains_rook_split_unpromoted, beq_iff_eq] at hs; exact ⟨s, d, false, rfl, Or.inl hs⟩
        · rw [BitBoard.mem_toList, contains_rook_split_unpromoted, beq_iff_eq] at hs; exact ⟨s, d, true, rfl, Or.inl hs⟩
        · rw [BitBoard.mem_toList, contains_rook_split_promoted, beq_iff_eq] at hs; exact ⟨s, d, false, rfl, Or.inr hs⟩
      rcases hsB with ⟨s1, d1, p1, rfl, h1 | h1⟩ <;> rcases hsR with ⟨s2, d2, p2, heq, h2 | h2⟩ <;>
        (cases heq; rw [h1] at h2; contradiction)
  · -- Disjoint (Lance/Knight) vs (Bishop/ProBishop ++ Rook/ProRook)
    intro z hzLK hzBR
    rcases hOwnLK z hzLK with ⟨s1, d1, p1, rfl, h1 | h1⟩
    all_goals (
      rw [List.mem_append] at hzBR
      rcases hzBR with hzB | hzR
      · split at hzB <;> try (simp at hzB; done)
        dsimp only [toIterList_bitboard] at hzB
        simp only [List.map_append, List.mem_append, List.mem_map, List.mem_flatMap, emit_move, List.mem_singleton] at hzB
        rcases hzB with ⟨_, ⟨s2, hs2, ⟨d2, _, rfl⟩ | ⟨d2, _, rfl⟩⟩, heq⟩ | ⟨_, ⟨s2, hs2, d2, _, rfl⟩, heq⟩
        · cases heq; rw [BitBoard.mem_toList, contains_bishop_split_unpromoted, beq_iff_eq] at hs2; rw [h1] at hs2; contradiction
        · cases heq; rw [BitBoard.mem_toList, contains_bishop_split_unpromoted, beq_iff_eq] at hs2; rw [h1] at hs2; contradiction
        · cases heq; rw [BitBoard.mem_toList, contains_bishop_split_promoted, beq_iff_eq] at hs2; rw [h1] at hs2; contradiction
      · split at hzR <;> try (simp at hzR; done)
        dsimp only [toIterList_bitboard] at hzR
        simp only [List.map_append, List.mem_append, List.mem_map, List.mem_flatMap, emit_move, List.mem_singleton] at hzR
        rcases hzR with ⟨_, ⟨s2, hs2, ⟨d2, _, rfl⟩ | ⟨d2, _, rfl⟩⟩, heq⟩ | ⟨_, ⟨s2, hs2, d2, _, rfl⟩, heq⟩
        · cases heq; rw [BitBoard.mem_toList, contains_rook_split_unpromoted, beq_iff_eq] at hs2; rw [h1] at hs2; contradiction
        · cases heq; rw [BitBoard.mem_toList, contains_rook_split_unpromoted, beq_iff_eq] at hs2; rw [h1] at hs2; contradiction
        · cases heq; rw [BitBoard.mem_toList, contains_rook_split_promoted, beq_iff_eq] at hs2; rw [h1] at hs2; contradiction
    )

-- ============================================================================
-- 5. Phase 4: `gen_discovered`
-- ============================================================================

theorem mem_gen_discovered_iff {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec)
    (hm : HintedMovement) :
    let bk := pos.black_king_pos
    let pbb := Generated.compute_pinned_bb pos .black .black
    hm ∈ Generated.gen_discovered pos bk pbb ↔ IsPureDiscoveredEmit pos hm := by
  intro bk pbb
  let wk := pos.white_king_pos
  unfold Generated.gen_discovered IsPureDiscoveredEmit emit_move
  dsimp only [toIterList_bitboard]
  cases hLA : ((((pos.bishopish &&& bishop_power wk) |||
                 (pos.rookish &&& rook_power wk)) |||
                (pos.bitboard .black .lance &&& lance_power .white wk)) &&& pos.black_bb).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hBlkEmp : (Generated.compute_pinned_bb pos .white .black).isEmpty
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap,
        BitBoard.mem_toList, List.mem_append]
      constructor
      · rintro ⟨src, hSrcBlk, hInLoop⟩
        have hSrcBlack : (pos.color_bb .black).contains src = true := by
          rcases (contains_compute_pinned_bb_iff pos .white .black src).mp hSrcBlk with ⟨_, _, hb, _⟩
          exact hb
        cases hCellSrc : pos.spec.board src with
        | empty => simp [Color.isBlack, hCellSrc, Cell.isBlack] at hSrcBlack
        | stone => simp [Color.isBlack, hCellSrc, Cell.isBlack] at hSrcBlack
        | piece cs k =>
            rw [contains_color_bb, hCellSrc] at hSrcBlack
            cases cs <;> simp [Color.isBlack, Cell.isBlack] at hSrcBlack
            have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCellSrc, Cell.kind?]
            rw [hMust] at hInLoop
            rcases hInLoop with ⟨dst, hDstUnp, hIfKing⟩ | hPromArm
            · rw [BitBoard.contains_and, BitBoard.contains_andNot, restrict_by_pin_contains,
                  BitBoard.contains_andNot, contains_reachable_black_false, contains_reachable_sub,
                  Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                  Bool.and_eq_true, Bool.and_eq_true] at hDstUnp
              rcases hDstUnp with ⟨⟨⟨⟨⟨hMoveB, hNotBS⟩, hNotRayB⟩, hPinOk⟩, hNotDirectB⟩, hMovRaw⟩
              have hNotRay : (BitBoard.rayFrom pos.white_king_pos src).contains dst = false := by
                rwa [Bool.not_eq_true'] at hNotRayB
              have hNotDirect : Spec.attacks pos.spec.board .white k pos.white_king_pos dst = false := by
                rwa [Bool.not_eq_true'] at hNotDirectB
              have hMovable : Spec.isBlackMovableDest dst k = true := by
                cases k <;> simp only [BitBoard.contains_andNot, BitBoard.contains_full, Bool.true_and,
                  BitBoard.contains_or, BitBoard.ROW1, BitBoard.ROW2, BitBoard.contains_buildFromPred,
                  Spec.isBlackMovableDest] at hMovRaw ⊢
                all_goals try exact hMovRaw
                simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hMovRaw
                simp only [ge_iff_le, decide_eq_true_eq]
                omega
              by_cases hKCheck : !((k == .king) && Generated.is_black_king_attacked_after_move pos src dst)
              · simp only [hKCheck, ↓reduceIte, List.mem_singleton] at hIfKing
                subst hIfKing
                refine ⟨src, k, dst, false, k, rfl, ?_, hNotDirect, hSrcBlk, hNotRay⟩
                refine ⟨hCellSrc, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, hMovable⟩, hPinOk, ?_⟩
                intro hkKing; subst hkKing
                cases hAttK : Generated.is_black_king_attacked_after_move pos src dst
                · rfl
                · simp [hAttK] at hKCheck
              · simp [hKCheck] at hIfKing
            · cases hpr : k.promote with
              | none => simp [hpr] at hPromArm
              | some pk =>
                  simp only [hpr, List.mem_flatMap, BitBoard.mem_toList, List.mem_singleton] at hPromArm
                  rcases hPromArm with ⟨dst, hDstProm, rfl⟩
                  rw [BitBoard.contains_and, BitBoard.contains_andNot, restrict_by_pin_contains,
                      BitBoard.contains_andNot, contains_reachable_black_false, contains_reachable_sub,
                      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                      Bool.and_eq_true, Bool.and_eq_true] at hDstProm
                  rcases hDstProm with ⟨⟨⟨⟨⟨hMoveB, hNotBS⟩, hNotRayB⟩, hPinOk⟩, hNotDirectB⟩, hPromLegal⟩
                  have hNotRay : (BitBoard.rayFrom pos.white_king_pos src).contains dst = false := by
                    rwa [Bool.not_eq_true'] at hNotRayB
                  have hNotDirect : Spec.attacks pos.spec.board .white pk pos.white_king_pos dst = false := by
                    rwa [Bool.not_eq_true'] at hNotDirectB
                  have hZone : Spec.isBlackPromotableSq src = true ∨ Spec.isBlackPromotableSq dst = true := by
                    cases hsp : BitBoard.BLACK_PROMOTABLE.contains src
                    · rw [hsp] at hPromLegal
                      simp only [Bool.false_eq_true, ↓reduceIte, BitBoard.BLACK_PROMOTABLE,
                        BitBoard.contains_buildFromPred, decide_eq_true_eq] at hPromLegal
                      exact Or.inr (by simp [Spec.isBlackPromotableSq, hPromLegal])
                    · simp only [BitBoard.BLACK_PROMOTABLE, BitBoard.contains_buildFromPred, decide_eq_true_eq] at hsp
                      exact Or.inl (by simp [Spec.isBlackPromotableSq, hsp])
                  have hkNeKing : k ≠ .king := by intro heq; subst heq; simp [Kind.promote] at hpr
                  refine ⟨src, k, dst, true, pk, rfl, ?_, hNotDirect, hSrcBlk, hNotRay⟩
                  exact ⟨hCellSrc, hNotBS, hMoveB, Or.inr ⟨rfl, hpr, hZone⟩, hPinOk, fun hK => absurd hK hkNeKing⟩
      · rintro ⟨src, k, dst, promote, fk, rfl, hBase, hNotDirect, hSrcBlk, hNotRay⟩
        rcases hBase with ⟨hSrc, hNotBS, hMoveB, hPromOrUnp, hPinOk, hKingSafe⟩
        refine ⟨src, hSrcBlk, ?_⟩
        have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hSrc, Cell.kind?]
        rw [hMust]
        rcases hPromOrUnp with ⟨rfl, hfkEq, hMovable⟩ | ⟨rfl, hpr, hZone⟩
        · subst fk
          left
          refine ⟨dst, ?_, ?_⟩
          · rw [BitBoard.contains_and, BitBoard.contains_andNot, restrict_by_pin_contains,
                BitBoard.contains_andNot, contains_reachable_black_false, contains_reachable_sub,
                Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                Bool.and_eq_true, Bool.and_eq_true]
            have hMovRaw : (match k with
                | .pawn => BitBoard.FULL.andNot BitBoard.ROW1
                | .lance => BitBoard.FULL.andNot BitBoard.ROW1
                | .knight => BitBoard.FULL.andNot (BitBoard.ROW1 ||| BitBoard.ROW2)
                | _ => BitBoard.FULL).contains dst = true := by
              cases k <;> simp only [BitBoard.contains_andNot, BitBoard.contains_full, Bool.true_and,
                BitBoard.contains_or, BitBoard.ROW1, BitBoard.ROW2, BitBoard.contains_buildFromPred,
                Spec.isBlackMovableDest] at hMovable ⊢
              all_goals try exact hMovable
              simp only [ge_iff_le, decide_eq_true_eq] at hMovable
              simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
              omega
            exact ⟨⟨⟨⟨⟨hMoveB, hNotBS⟩, by rw [Bool.not_eq_true']; exact hNotRay⟩, hPinOk⟩,
                    by rw [Bool.not_eq_true']; exact hNotDirect⟩, hMovRaw⟩
          · have hKOk : (!((k == .king) && Generated.is_black_king_attacked_after_move pos src dst)) = true := by
              by_cases hk : k = .king
              · subst hk; simp [hKingSafe rfl]
              · simp [beq_false_of_ne hk]
            simp [hKOk]
        · right
          rw [hpr]
          simp only [List.mem_flatMap, BitBoard.mem_toList, List.mem_singleton]
          refine ⟨dst, ?_, rfl⟩
          rw [BitBoard.contains_and, BitBoard.contains_andNot, restrict_by_pin_contains,
              BitBoard.contains_andNot, contains_reachable_black_false, contains_reachable_sub,
              Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
              Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨⟨⟨⟨hMoveB, hNotBS⟩, by rw [Bool.not_eq_true']; exact hNotRay⟩, hPinOk⟩,
                  by rw [Bool.not_eq_true']; exact hNotDirect⟩, ?_⟩
          cases hsp : BitBoard.BLACK_PROMOTABLE.contains src
          · simp only [Bool.false_eq_true, ↓reduceIte, BitBoard.BLACK_PROMOTABLE,
              BitBoard.contains_buildFromPred, decide_eq_true_eq]
            rcases hZone with hzs | hzd
            · exfalso; simp [BitBoard.BLACK_PROMOTABLE, Spec.isBlackPromotableSq] at hsp hzs; omega
            · simpa [Spec.isBlackPromotableSq] using hzd
          · simp
    · simp only [↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨src, _, _, _, _, _, _, _, hBlk, _⟩
      have hF := (BitBoard.isEmpty_eq_true_iff _).mp hBlkEmp src
      rw [hBlk] at hF; contradiction
  · simp only [↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨src, _, _, _, _, _, _, _, hBlk, _⟩
    have hEmp := blockers_empty_of_line_attackers_empty pos hValid hLA src
    rw [hBlk] at hEmp; contradiction

theorem nodup_gen_discovered_core (pos : PositionAux)
    (bk : Option Square) (pbb : BitBoard) :
    ((Generated.gen_discovered pos bk pbb).map HintedMovement.core).Nodup := by
  unfold Generated.gen_discovered emit_move
  dsimp only [toIterList_bitboard]
  split
  · simp
  · split
    · simp
    · rw [List.map_flatMap]
      apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
      · intro src _
        rw [List.map_append]
        apply nodup_append_disjoint
        · rw [List.map_flatMap]
          apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
          · intro d _
            split <;> simp [HintedMovement.core]
          · intro d1 _ d2 _ hne z hz1 hz2
            split at hz1 <;> try (simp at hz1; done)
            split at hz2 <;> try (simp at hz2; done)
            simp [HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
        · split
          · rw [List.map_flatMap]
            apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
            · intro d _; simp [HintedMovement.core]
            · intro d1 _ d2 _ hne z hz1 hz2
              simp [HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
          · simp
        · intro z hz1 hz2
          simp only [List.mem_map, List.mem_flatMap] at hz1
          rcases hz1 with ⟨hm1, ⟨d1, _, h1⟩, rfl⟩
          split at h1 <;> try (simp at h1; done)
          simp at h1; subst h1
          split at hz2 <;> try (simp at hz2; done)
          simp only [List.mem_map, List.mem_flatMap] at hz2
          rcases hz2 with ⟨hm2, ⟨d2, _, h2⟩, heq⟩
          simp at h2; subst h2
          cases heq
      · intro s1 _ s2 _ hsne z hz1 hz2
        have h1 : ∃ d p, z = .move s1 d p := by
          simp only [List.mem_map, List.mem_append, List.mem_flatMap] at hz1
          rcases hz1 with ⟨hm, ⟨d, _, h⟩ | hprom, rfl⟩
          · split at h <;> try (simp at h; done)
            simp at h; subst h; exact ⟨d, false, rfl⟩
          · split at hprom <;> try (simp at hprom; done)
            rw [List.mem_flatMap] at hprom; rcases hprom with ⟨d, _, h⟩
            simp at h; subst h; exact ⟨d, true, rfl⟩
        have h2 : ∃ d p, z = .move s2 d p := by
          simp only [List.mem_map, List.mem_append, List.mem_flatMap] at hz2
          rcases hz2 with ⟨hm, ⟨d, _, h⟩ | hprom, rfl⟩
          · split at h <;> try (simp at h; done)
            simp at h; subst h; exact ⟨d, false, rfl⟩
          · split at hprom <;> try (simp at hprom; done)
            rw [List.mem_flatMap] at hprom; rcases hprom with ⟨d, _, h⟩
            simp at h; subst h; exact ⟨d, true, rfl⟩
        rcases h1 with ⟨d1, p1, rfl⟩
        rcases h2 with ⟨d2, p2, heq⟩
        cases heq; exact hsne rfl

end Fmrs.Proofs
