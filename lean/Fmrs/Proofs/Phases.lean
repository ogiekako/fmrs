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
and proves `gen_black_checks_eq` equating the mask-sharing `gen_black_checks`
with the concatenation of the four phases.
-/

-- ============================================================================
-- 0. List / Nodup Combinators (Core Lean 4 `List.Pairwise` based)
-- ============================================================================

@[simp] theorem toIterList_bitboard (bb : BitBoard) : IntoList.toIterList bb = bb.toList := rfl
@[simp] theorem toIterList_list (xs : List α) : IntoList.toIterList xs = xs := rfl

theorem list_if_isEmpty_flatMap (xs : List α) (f : α → List β) :
    (if xs.isEmpty then [] else xs.flatMap f) = xs.flatMap f := by
  cases xs <;> rfl

theorem list_flatMap_congr {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.flatMap_cons]
      rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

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

theorem is_pin_allowed_opt_eq (bkOpt : Option Square) (pbb : BitBoard)
    (src dst : Square) :
    Generated.is_pin_allowed_opt bkOpt pbb src dst =
      (Generated.restrict_by_pin bkOpt pbb src BitBoard.FULL).contains dst := by
  unfold Generated.is_pin_allowed_opt Generated.restrict_by_pin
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

private theorem gen_drops_legacy_eq (pos : PositionAux) :
    Generated.gen_drops pos =
      pos.black_hand_kinds.flatMap (fun kind =>
        if !((kind == .pawn) && pos.black_col_has_pawn pos.white_king_pos) then
          emit_drops pos ((reachable_sub pos .white pos.white_king_pos kind).andNot pos.occupied_bb) kind
        else []) := by
  unfold Generated.gen_drops Generated.gen_drops_with_masks
  dsimp only [toIterList_list]
  rw [list_if_isEmpty_flatMap]
  apply list_flatMap_congr
  intro kind hMem
  simp only [PositionAux.black_hand_kinds, List.mem_filter, Kind.mem_handKinds_iff] at hMem
  rcases hMem with ⟨hHK, hHas⟩
  have hHasB : pos.has_hand .black kind = true := by
    simp [PositionAux.has_hand, Spec.hasHand, Color.isBlack, hHK, hHas]
  cases kind <;> simp [Kind.isHandKind] at hHK <;>
    simp [hHasB, reachable_sub, pawn_power, knight_power, silver_power, gold_power]

theorem gen_drops_with_masks_eq (pos : PositionAux) :
    let wk := pos.white_king_pos
    let occ := pos.occupied_bb
    let bishopish_black := pos.bishopish &&& pos.black_bb
    let rookish_black := pos.rookish &&& pos.black_bb
    let wk_bishop := if !bishopish_black.isEmpty || pos.has_hand .black .bishop then bishop_reachable occ wk else BitBoard.EMPTY
    let wk_rook := if !rookish_black.isEmpty || pos.has_hand .black .rook then rook_reachable occ wk else BitBoard.EMPTY
    Generated.gen_drops_with_masks pos wk occ (pawn_power .white wk) (knight_power .white wk)
      (silver_power .white wk) (gold_power .white wk) wk_bishop wk_rook =
      Generated.gen_drops pos := by
  unfold Generated.gen_drops Generated.gen_drops_with_masks
  dsimp only [toIterList_list]
  rw [list_if_isEmpty_flatMap, list_if_isEmpty_flatMap]
  apply list_flatMap_congr
  intro kind hMem
  simp only [PositionAux.black_hand_kinds, List.mem_filter, Kind.mem_handKinds_iff] at hMem
  rcases hMem with ⟨hHK, hHas⟩
  have hHasB : pos.has_hand .black kind = true := by
    simp [PositionAux.has_hand, Spec.hasHand, Color.isBlack, hHK, hHas]
  cases kind <;> simp [Kind.isHandKind] at hHK <;> simp [hHasB]

theorem mem_gen_drops_iff (pos : PositionAux) (hm : HintedMovement) :
    hm ∈ Generated.gen_drops pos ↔ IsDropEmit pos hm := by
  rw [gen_drops_legacy_eq]
  unfold IsDropEmit PositionAux.black_hand_kinds emit_drops emit_drop
    PositionAux.black_col_has_pawn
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
  rw [gen_drops_legacy_eq]
  unfold PositionAux.black_hand_kinds emit_drops emit_drop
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

private theorem black_pawn_advance_promotable {src dst : Square}
    (hPow : (pawn_power .black src).contains dst = true)
    (hZone : Spec.isBlackPromotableSq src = true ∨ Spec.isBlackPromotableSq dst = true) :
    BitBoard.BLACK_PROMOTABLE.contains dst = true := by
  have hAdv := ((pawn_advance_sq_spec .black src dst).mp hPow).2
  unfold BitBoard.BLACK_PROMOTABLE
  rw [BitBoard.contains_buildFromPred]
  unfold Spec.isBlackPromotableSq at hZone
  rcases hZone with hzs | hzd
  · rw [decide_eq_true_eq] at hzs ⊢
    simp only [Square.row] at hzs ⊢
    unfold pawn_advance_sq at hAdv
    simp only [Color.isBlack, ↓reduceIte, Square.row] at hAdv
    by_cases hg : src.val % 9 > 0
    · simp only [hg, ↓reduceDIte] at hAdv
      have hEq : src.val - 1 = dst.val := congrArg Fin.val hAdv
      omega
    · simp only [hg, ↓reduceDIte] at hAdv
      subst hAdv
      exact hzs
  · exact hzd

theorem mem_gen_non_leap_direct_iff {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec)
    (hm : HintedMovement) :
    let bk := pos.black_king_pos
    let pbb := Generated.compute_pinned_bb pos .black .black
    hm ∈ Generated.gen_non_leap_direct pos bk pbb ↔ IsNonLeapDirectEmit pos hm := by
  intro bk pbb
  have ⟨hwkAt, _, _⟩ := white_king_pos_spec hValid
  unfold Generated.gen_non_leap_direct Generated.gen_non_leap_direct_with_masks IsNonLeapDirectEmit
  dsimp only [toIterList_bitboard]
  let wk := pos.white_king_pos
  let excl := pos.color_bb_and_stone .black
  cases hCandsEmpty : ((pos.pawn_silver_goldish &&& lion_king_power wk) &&& pos.black_bb).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
    -- Characterize each of the 3 blocks: Pawn, Silver, Goldish
    have hPawnIff : (hm ∈ if !(pos.kind_bb .pawn &&& pos.black_bb).isEmpty then
        (pawn_step_bb .white ((pawn_power .white wk ||| (gold_power .white wk &&& BitBoard.BLACK_PROMOTABLE)).andNot excl) &&&
          (pos.kind_bb .pawn &&& pos.black_bb)).toList.flatMap (fun src =>
            let dest := pawn_advance_sq .black src
            if Generated.is_pin_allowed_opt bk pbb src dest then
              (if (pawn_power .white wk).contains dest then emit_move pos src .pawn dest false else []) ++
              (if (BitBoard.BLACK_PROMOTABLE.contains src || BitBoard.BLACK_PROMOTABLE.contains dest) &&
                  (gold_power .white wk).contains dest then emit_move pos src .pawn dest true else [])
            else [])
        else []) ↔
        ∃ src dst promote fk,
          hm = .move src .pawn dst promote (pos.get_kind dst) ∧
          IsBaseMove pos src .pawn dst promote fk ∧
          Spec.attacks pos.spec.board .white fk wk dst = true := by
      by_cases hpEmp : !(pos.kind_bb .pawn &&& pos.black_bb).isEmpty
      · simp only [hpEmp, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList]
        constructor
        · rintro ⟨src, hSrcIn, hInBody⟩
          rw [BitBoard.contains_and, Bool.and_eq_true] at hSrcIn
          rcases hSrcIn with ⟨hStep, hPawnBB⟩
          have hSrcBoard : pos.spec.board src = .piece .black .pawn := by
            have : (pos.bitboard .black .pawn).contains src = true := by
              simpa [PositionAux.bitboard, Color.isBlack] using hPawnBB
            rwa [contains_bitboard, beq_iff_eq] at this
          rcases (pawn_step_bb_iff_pawn_advance .black _ src).mp hStep with ⟨dst, hTarg, hPowB, hAdvEq⟩
          rw [hAdvEq] at hInBody
          by_cases hPin : Generated.is_pin_allowed_opt bk pbb src dst
          · simp only [hPin, ↓reduceIte, List.mem_append] at hInBody
            rw [is_pin_allowed_opt_eq] at hPin
            rw [BitBoard.contains_andNot, Bool.and_eq_true] at hTarg
            have hNotBS : (!excl.contains dst) = true := hTarg.2
            have hMoveB : Spec.attacks pos.spec.board .black .pawn src dst = true := by
              rw [attacks_non_line_eq_power _ .black .pawn rfl]; exact hPowB
            rcases hInBody with hUnp | hProm
            · by_cases hw : (pawn_power .white wk).contains dst
              · simp only [hw, ↓reduceIte, emit_move, List.mem_singleton] at hUnp
                subst hUnp
                have hAttW : Spec.attacks pos.spec.board .white .pawn wk dst = true := by
                  rw [attacks_non_line_eq_power _ .white .pawn rfl]; exact hw
                have hMov := reverse_attack_is_movable pos.spec.board .pawn wk dst hAttW
                exact ⟨src, dst, false, .pawn, rfl,
                  ⟨hSrcBoard, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, hMov⟩, hPin, fun hK => by cases hK⟩, hAttW⟩
              · simp [hw] at hUnp
            · by_cases hprCond : (BitBoard.BLACK_PROMOTABLE.contains src || BitBoard.BLACK_PROMOTABLE.contains dst) &&
                  (gold_power .white wk).contains dst
              · simp only [hprCond, ↓reduceIte, emit_move, List.mem_singleton] at hProm
                subst hProm
                simp only [Bool.and_eq_true, Bool.or_eq_true, BitBoard.BLACK_PROMOTABLE,
                  BitBoard.contains_buildFromPred, decide_eq_true_eq] at hprCond
                have hZone : Spec.isBlackPromotableSq src = true ∨ Spec.isBlackPromotableSq dst = true := by
                  rcases hprCond.1 with hs | hd
                  · exact Or.inl (by simp [Spec.isBlackPromotableSq, hs])
                  · exact Or.inr (by simp [Spec.isBlackPromotableSq, hd])
                have hAttW : Spec.attacks pos.spec.board .white .proPawn wk dst = true := by
                  rw [goldish_attacks_eq_gold _ .white .proPawn rfl, attacks_non_line_eq_power _ .white .gold rfl]
                  exact hprCond.2
                exact ⟨src, dst, true, .proPawn, rfl,
                  ⟨hSrcBoard, hNotBS, hMoveB, Or.inr ⟨rfl, rfl, hZone⟩, hPin, fun hK => by cases hK⟩, hAttW⟩
              · simp [hprCond] at hProm
          · simp [hPin] at hInBody
        · rintro ⟨src, dst, promote, fk, rfl, hBase, hAttW⟩
          rcases hBase with ⟨hSrcBoard, hNotBS, hMoveB, hPromOrUnp, hPin, _⟩
          have hPowB : (pawn_power .black src).contains dst = true := by
            unfold pawn_power; rwa [← attacks_non_line_eq_power _ .black .pawn rfl]
          have hAdv := ((pawn_advance_sq_spec .black src dst).mp hPowB).2
          have hPawnBB : (pos.kind_bb .pawn &&& pos.black_bb).contains src = true := by
            have : (pos.bitboard .black .pawn).contains src = true := by
              rw [contains_bitboard, beq_iff_eq]; exact hSrcBoard
            simpa [PositionAux.bitboard, Color.isBlack] using this
          have hPinOpt : Generated.is_pin_allowed_opt bk pbb src dst = true := by
            rwa [is_pin_allowed_opt_eq]
          have hExclF : excl.contains dst = false := by
            cases he : excl.contains dst
            · rfl
            · dsimp only [excl] at he; rw [he] at hNotBS; contradiction
          rcases hPromOrUnp with ⟨rfl, rfl, _⟩ | ⟨rfl, hpr, hZone⟩
          · have hw : (pawn_power .white wk).contains dst = true := by
              unfold pawn_power; rwa [← attacks_non_line_eq_power _ .white .pawn rfl]
            have hTarg : ((pawn_power .white wk ||| (gold_power .white wk &&& BitBoard.BLACK_PROMOTABLE)).andNot excl).contains dst = true := by
              simp [BitBoard.contains_andNot, hw, hExclF]
            have hStep : (pawn_step_bb .white ((pawn_power .white wk ||| (gold_power .white wk &&& BitBoard.BLACK_PROMOTABLE)).andNot excl)).contains src = true :=
              (pawn_step_bb_iff_pawn_advance .black _ src).mpr ⟨dst, hTarg, hPowB, hAdv⟩
            refine ⟨src, by simp [hStep, hPawnBB], ?_⟩
            simp [hAdv, hPinOpt, hw, emit_move]
          · have hfkEq : fk = .proPawn := by simp [Kind.promote] at hpr; exact hpr.symm
            subst hfkEq
            have hGoldW : (gold_power .white wk).contains dst = true := by
              unfold gold_power
              rw [← attacks_non_line_eq_power _ .white .gold rfl, ← goldish_attacks_eq_gold _ .white .proPawn rfl]
              exact hAttW
            have hDstProm : BitBoard.BLACK_PROMOTABLE.contains dst = true :=
              black_pawn_advance_promotable hPowB hZone
            have hTarg : ((pawn_power .white wk ||| (gold_power .white wk &&& BitBoard.BLACK_PROMOTABLE)).andNot excl).contains dst = true := by
              simp [BitBoard.contains_andNot, hGoldW, hDstProm, hExclF]
            have hStep : (pawn_step_bb .white ((pawn_power .white wk ||| (gold_power .white wk &&& BitBoard.BLACK_PROMOTABLE)).andNot excl)).contains src = true :=
              (pawn_step_bb_iff_pawn_advance .black _ src).mpr ⟨dst, hTarg, hPowB, hAdv⟩
            refine ⟨src, by simp [hStep, hPawnBB], ?_⟩
            simp [hAdv, hPinOpt, hDstProm, hGoldW, emit_move]
      · simp only [hpEmp, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
        rintro ⟨src, _, _, _, _, hBase, _⟩
        have hE : (pos.kind_bb .pawn &&& pos.black_bb).isEmpty = true := by
          cases he : (pos.kind_bb .pawn &&& pos.black_bb).isEmpty <;> simp_all
        have hF := (BitBoard.isEmpty_eq_true_iff _).mp hE src
        have hIn : (pos.kind_bb .pawn &&& pos.black_bb).contains src = true := by
          simp [PositionAux.kind_bb, hBase.1, Cell.kind?, Cell.isBlack]
        rw [hIn] at hF; contradiction
    have hSilverIff : (hm ∈ if !(((pos.kind_bb .silver &&& lion_king_power wk) &&& pos.black_bb).isEmpty) then
        (((pos.kind_bb .silver &&& lion_king_power wk) &&& pos.black_bb).toList).flatMap (fun src =>
          let raw_range := silver_power .black src &&& (king_power wk).andNot excl
          let attacker_range := Generated.restrict_by_pin bk pbb src raw_range
          if !attacker_range.isEmpty then
            emit_moves_from pos src .silver (attacker_range &&& silver_power .white wk) false ++
            emit_moves_from pos src .silver (attacker_range &&&
              (if BitBoard.BLACK_PROMOTABLE.contains src then gold_power .white wk
               else gold_power .white wk &&& BitBoard.BLACK_PROMOTABLE)) true
          else [])
        else []) ↔
        ∃ src dst promote fk,
          hm = .move src .silver dst promote (pos.get_kind dst) ∧
          IsBaseMove pos src .silver dst promote fk ∧
          Spec.attacks pos.spec.board .white fk wk dst = true := by
      let silver_cands := (pos.kind_bb .silver &&& lion_king_power wk) &&& pos.black_bb
      by_cases hsEmp : !silver_cands.isEmpty
      · simp only [silver_cands, hsEmp, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList]
        constructor
        · rintro ⟨src, hSrcIn, hInBody⟩
          simp only [BitBoard.contains_and, PositionAux.kind_bb, BitBoard.contains_buildFromPred,
            contains_black_bb, Bool.and_eq_true] at hSrcIn
          rcases hSrcIn with ⟨⟨hKindS, _⟩, hBlackS⟩
          have hSrcBoard : pos.spec.board src = .piece .black .silver := by
            cases hc : pos.spec.board src with
            | empty => simp [hc, Cell.isBlack] at hBlackS
            | stone => simp [hc, Cell.isBlack] at hBlackS
            | piece cs k =>
                cases cs <;> simp [hc, Cell.isBlack, Cell.kind?] at hBlackS hKindS
                subst hKindS; rfl
          let raw_range := silver_power .black src &&& (king_power wk).andNot excl
          let attacker_range := Generated.restrict_by_pin bk pbb src raw_range
          by_cases hRE : !attacker_range.isEmpty
          · dsimp only [attacker_range, raw_range] at hRE
            simp only [hRE, ↓reduceIte, List.mem_append, emit_moves_from,
              List.mem_flatMap, BitBoard.mem_toList, emit_move, List.mem_singleton] at hInBody
            rcases hInBody with ⟨dst, hDstIn, rfl⟩ | ⟨dst, hDstIn, rfl⟩
            · rw [BitBoard.contains_and, restrict_by_pin_contains, BitBoard.contains_and,
                  BitBoard.contains_andNot, Bool.and_eq_true, Bool.and_eq_true,
                  Bool.and_eq_true, Bool.and_eq_true] at hDstIn
              rcases hDstIn with ⟨⟨⟨hPowB, _, hNotBS⟩, hPinOk⟩, hSilW⟩
              have hMoveB : Spec.attacks pos.spec.board .black .silver src dst = true := by
                rw [attacks_non_line_eq_power _ .black .silver rfl]; exact hPowB
              have hAttW : Spec.attacks pos.spec.board .white .silver wk dst = true := by
                rw [attacks_non_line_eq_power _ .white .silver rfl]; exact hSilW
              have hMov := reverse_attack_is_movable pos.spec.board .silver wk dst hAttW
              exact ⟨src, dst, false, .silver, rfl,
                ⟨hSrcBoard, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, hMov⟩, hPinOk, fun hK => by cases hK⟩, hAttW⟩
            · rw [BitBoard.contains_and, restrict_by_pin_contains, BitBoard.contains_and,
                  BitBoard.contains_andNot, contains_promo_filter,
                  Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
                  Bool.and_eq_true, Bool.or_eq_true] at hDstIn
              rcases hDstIn with ⟨⟨⟨hPowB, _, hNotBS⟩, hPinOk⟩, hGoldW, hZone⟩
              have hMoveB : Spec.attacks pos.spec.board .black .silver src dst = true := by
                rw [attacks_non_line_eq_power _ .black .silver rfl]; exact hPowB
              have hAttW : Spec.attacks pos.spec.board .white .proSilver wk dst = true := by
                rw [goldish_attacks_eq_gold _ .white .proSilver rfl, attacks_non_line_eq_power _ .white .gold rfl]
                exact hGoldW
              exact ⟨src, dst, true, .proSilver, rfl,
                ⟨hSrcBoard, hNotBS, hMoveB, Or.inr ⟨rfl, rfl, hZone⟩, hPinOk, fun hK => by cases hK⟩, hAttW⟩
          · dsimp only [attacker_range, raw_range] at hRE
            simp [hRE] at hInBody
        · rintro ⟨src, dst, promote, fk, rfl, hBase, hAttW⟩
          rcases hBase with ⟨hSrcBoard, hNotBS, hMoveB, hPromOrUnp, hPinOk, _⟩
          have hSrcNeWk : src ≠ wk := by intro heq; rw [heq, hwkAt] at hSrcBoard; cases hSrcBoard
          have hPowB : (power .black src .silver).contains dst = true := by
            rwa [← attacks_non_line_eq_power _ .black .silver rfl]
          have hFkPSG : PositionAux.isPawnSilverGoldishKind fk = true := by
            rcases hPromOrUnp with ⟨_, rfl, _⟩ | ⟨_, hpr, _⟩
            · rfl
            · simp [Kind.promote] at hpr; subst hpr; rfl
          have hnlFk : fk.isLinePiece = false := by
            cases fk <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.isLinePiece] at hFkPSG ⊢
          have hPowW : (power .white wk fk).contains dst = true := by
            rwa [← attacks_non_line_eq_power _ .white fk hnlFk]
          have hDstKing := non_leap_dest_in_king_power wk dst fk hFkPSG hPowW
          have hSrcLion := non_leap_src_in_lion_king_power wk src dst .silver rfl hSrcNeWk hPowB hDstKing
          have hSrcIn : ((pos.kind_bb .silver &&& lion_king_power wk) &&& pos.black_bb).contains src = true := by
            simp [PositionAux.kind_bb, hSrcBoard, Cell.kind?, hSrcLion, Cell.isBlack]
          refine ⟨src, hSrcIn, ?_⟩
          let raw_range := silver_power .black src &&& (king_power wk).andNot excl
          let attacker_range := Generated.restrict_by_pin bk pbb src raw_range
          have hDstAtt : attacker_range.contains dst = true := by
            dsimp only [attacker_range, raw_range]
            rw [restrict_by_pin_contains, BitBoard.contains_and, BitBoard.contains_andNot,
                Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
            exact ⟨⟨hPowB, hDstKing, hNotBS⟩, hPinOk⟩
          have hRE : (!attacker_range.isEmpty) = true := by
            rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]; exact ⟨dst, hDstAtt⟩
          dsimp only [attacker_range, raw_range] at hRE
          simp only [hRE, ↓reduceIte, List.mem_append, emit_moves_from,
            List.mem_flatMap, BitBoard.mem_toList, emit_move, List.mem_singleton]
          rcases hPromOrUnp with ⟨rfl, rfl, _⟩ | ⟨rfl, hpr, hZone⟩
          · left
            exact ⟨dst, by rw [BitBoard.contains_and, Bool.and_eq_true]; exact ⟨hDstAtt, hPowW⟩, rfl⟩
          · right
            have hfkEq : fk = .proSilver := by simp [Kind.promote] at hpr; exact hpr.symm
            subst hfkEq
            have hGoldW : (gold_power .white wk).contains dst = true := by
              unfold gold_power; rwa [← goldish_power_eq_gold .white .proSilver rfl]
            refine ⟨dst, ?_, rfl⟩
            rw [BitBoard.contains_and, contains_promo_filter, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true]
            exact ⟨hDstAtt, hGoldW, hZone⟩
      · simp only [silver_cands, hsEmp, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
        rintro ⟨src, dst, promote, fk, _, hBase, hAttW⟩
        rcases hBase with ⟨hSrcBoard, _, hMoveB, hPromOrUnp, _, _⟩
        have hSrcNeWk : src ≠ wk := by intro heq; rw [heq, hwkAt] at hSrcBoard; cases hSrcBoard
        have hPowB : (power .black src .silver).contains dst = true := by
          rwa [← attacks_non_line_eq_power _ .black .silver rfl]
        have hFkPSG : PositionAux.isPawnSilverGoldishKind fk = true := by
          rcases hPromOrUnp with ⟨_, rfl, _⟩ | ⟨_, hpr, _⟩
          · rfl
          · simp [Kind.promote] at hpr; subst hpr; rfl
        have hnlFk : fk.isLinePiece = false := by
          cases fk <;> simp [PositionAux.isPawnSilverGoldishKind, Kind.isLinePiece] at hFkPSG ⊢
        have hPowW : (power .white wk fk).contains dst = true := by
          rwa [← attacks_non_line_eq_power _ .white fk hnlFk]
        have hDstKing := non_leap_dest_in_king_power wk dst fk hFkPSG hPowW
        have hSrcLion := non_leap_src_in_lion_king_power wk src dst .silver rfl hSrcNeWk hPowB hDstKing
        have hIn : silver_cands.contains src = true := by
          simp [silver_cands, PositionAux.kind_bb, hSrcBoard, Cell.kind?, hSrcLion, Cell.isBlack]
        have hE : silver_cands.isEmpty = true := by cases he : silver_cands.isEmpty <;> simp_all
        have hF := (BitBoard.isEmpty_eq_true_iff _).mp hE src
        rw [hIn] at hF; contradiction
    have hGoldishIff : (hm ∈ if !(((pos.goldish &&& lion_king_power wk) &&& pos.black_bb).isEmpty) &&
          !(((king_power wk).andNot excl &&& gold_power .white wk).isEmpty) then
        (((pos.goldish &&& lion_king_power wk) &&& pos.black_bb).toList).flatMap (fun src =>
          let raw_dests := gold_power .black src &&& ((king_power wk).andNot excl &&& gold_power .white wk)
          let dests := Generated.restrict_by_pin bk pbb src raw_dests
          if !dests.isEmpty then
            emit_moves_from pos src (pos.must_get_kind src) dests false
          else [])
        else []) ↔
        ∃ src k dst promote fk,
          hm = .move src k dst promote (pos.get_kind dst) ∧
          PositionAux.isGoldishKind k = true ∧
          IsBaseMove pos src k dst promote fk ∧
          Spec.attacks pos.spec.board .white fk wk dst = true := by
      let gold_cands := (pos.goldish &&& lion_king_power wk) &&& pos.black_bb
      let target_gold := (king_power wk).andNot excl &&& gold_power .white wk
      by_cases hgCond : !gold_cands.isEmpty && !target_gold.isEmpty
      · simp only [gold_cands, target_gold, hgCond, ↓reduceIte, List.mem_flatMap, BitBoard.mem_toList]
        constructor
        · rintro ⟨src, hSrcIn, hInBody⟩
          simp only [BitBoard.contains_and, PositionAux.goldish, BitBoard.contains_buildFromPred,
            contains_black_bb, Bool.and_eq_true] at hSrcIn
          rcases hSrcIn with ⟨⟨hGoldK, _⟩, hBlackG⟩
          cases hCellSrc : pos.spec.board src with
          | empty => simp [hCellSrc, Cell.isBlack] at hBlackG
          | stone => simp [hCellSrc, Cell.isBlack] at hBlackG
          | piece cs k =>
              cases cs <;> simp [hCellSrc, Cell.isBlack, Cell.kind?] at hBlackG hGoldK
              have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCellSrc, Cell.kind?]
              rw [hMust] at hInBody
              let raw_dests := gold_power .black src &&& ((king_power wk).andNot excl &&& gold_power .white wk)
              let dests := Generated.restrict_by_pin bk pbb src raw_dests
              by_cases hdEmp : !dests.isEmpty
              · dsimp only [dests, raw_dests] at hdEmp
                simp only [hdEmp, ↓reduceIte, emit_moves_from, List.mem_flatMap,
                  BitBoard.mem_toList, emit_move, List.mem_singleton] at hInBody
                rcases hInBody with ⟨dst, hDstIn, rfl⟩
                rw [restrict_by_pin_contains, BitBoard.contains_and, BitBoard.contains_and,
                    BitBoard.contains_andNot, Bool.and_eq_true, Bool.and_eq_true,
                    Bool.and_eq_true, Bool.and_eq_true] at hDstIn
                rcases hDstIn with ⟨⟨hPowG, ⟨_, hNotBS⟩, hGoldW⟩, hPinOk⟩
                have hnlK : k.isLinePiece = false := by
                  cases k <;> simp [PositionAux.isGoldishKind, Kind.isLinePiece] at hGoldK ⊢
                have hMoveB : Spec.attacks pos.spec.board .black k src dst = true := by
                  rw [attacks_non_line_eq_power _ .black k hnlK, goldish_power_eq_gold .black k hGoldK]
                  exact hPowG
                have hAttW : Spec.attacks pos.spec.board .white k wk dst = true := by
                  rw [goldish_attacks_eq_gold _ .white k hGoldK, attacks_non_line_eq_power _ .white .gold rfl]
                  exact hGoldW
                have hMov := reverse_attack_is_movable pos.spec.board k wk dst hAttW
                have hkNeKing : k ≠ .king := by intro rfl; simp [PositionAux.isGoldishKind] at hGoldK
                exact ⟨src, k, dst, false, k, rfl, hGoldK,
                  ⟨hCellSrc, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, hMov⟩, hPinOk, fun hK => absurd hK hkNeKing⟩, hAttW⟩
              · dsimp only [dests, raw_dests] at hdEmp
                simp [hdEmp] at hInBody
        · rintro ⟨src, k, dst, promote, fk, rfl, hGoldK, hBase, hAttW⟩
          rcases hBase with ⟨hSrcBoard, hNotBS, hMoveB, hPromOrUnp, hPinOk, _⟩
          have hUnp : promote = false ∧ fk = k := by
            rcases hPromOrUnp with ⟨rfl, rfl, _⟩ | ⟨_, hpr, _⟩
            · exact ⟨rfl, rfl⟩
            · exfalso; cases k <;> simp [PositionAux.isGoldishKind, Kind.promote] at hGoldK hpr
          rcases hUnp with ⟨rfl, hfkEq⟩
          subst fk
          have hSrcNeWk : src ≠ wk := by intro heq; rw [heq, hwkAt] at hSrcBoard; cases hSrcBoard
          have hnlK : k.isLinePiece = false := by
            cases k <;> simp [PositionAux.isGoldishKind] at hGoldK <;> rfl
          have hPowB : (power .black src k).contains dst = true := by
            rwa [← attacks_non_line_eq_power _ .black k hnlK]
          have hPowGoldB : (gold_power .black src).contains dst = true := by
            unfold gold_power; rwa [← goldish_power_eq_gold .black k hGoldK]
          have hPowW : (power .white wk k).contains dst = true := by
            rwa [← attacks_non_line_eq_power _ .white k hnlK]
          have hGoldW : (gold_power .white wk).contains dst = true := by
            unfold gold_power; rwa [← goldish_power_eq_gold .white k hGoldK]
          have hkPSG : PositionAux.isPawnSilverGoldishKind k = true := by
            cases k <;> simp [PositionAux.isGoldishKind, PositionAux.isPawnSilverGoldishKind] at hGoldK ⊢
          have hDstKing := non_leap_dest_in_king_power wk dst k hkPSG hPowW
          have hSrcLion := non_leap_src_in_lion_king_power wk src dst k hkPSG hSrcNeWk hPowB hDstKing
          have hSrcIn : ((pos.goldish &&& lion_king_power wk) &&& pos.black_bb).contains src = true := by
            simp [PositionAux.goldish, hSrcBoard, Cell.kind?, hGoldK, hSrcLion, Cell.isBlack]
          refine ⟨src, hSrcIn, ?_⟩
          have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hSrcBoard, Cell.kind?]
          rw [hMust]
          let raw_dests := gold_power .black src &&& ((king_power wk).andNot excl &&& gold_power .white wk)
          let dests := Generated.restrict_by_pin bk pbb src raw_dests
          have hDstIn : dests.contains dst = true := by
            dsimp only [dests, raw_dests]
            rw [restrict_by_pin_contains, BitBoard.contains_and, BitBoard.contains_and,
                BitBoard.contains_andNot, Bool.and_eq_true, Bool.and_eq_true,
                Bool.and_eq_true, Bool.and_eq_true]
            exact ⟨⟨hPowGoldB, ⟨hDstKing, hNotBS⟩, hGoldW⟩, hPinOk⟩
          have hdEmp : (!dests.isEmpty) = true := by
            rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]; exact ⟨dst, hDstIn⟩
          dsimp only [dests, raw_dests] at hdEmp
          simp only [hdEmp, ↓reduceIte, emit_moves_from, List.mem_flatMap,
            BitBoard.mem_toList, emit_move, List.mem_singleton]
          exact ⟨dst, hDstIn, rfl⟩
      · simp only [gold_cands, target_gold, hgCond, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
        rintro ⟨src, k, dst, promote, fk, _, hGoldK, hBase, hAttW⟩
        rcases hBase with ⟨hSrcBoard, hNotBS, hMoveB, hPromOrUnp, _, _⟩
        have hfkEq : fk = k := by
          rcases hPromOrUnp with ⟨_, rfl, _⟩ | ⟨_, hpr, _⟩
          · rfl
          · exfalso; cases k <;> simp [PositionAux.isGoldishKind, Kind.promote] at hGoldK hpr
        subst fk
        have hSrcNeWk : src ≠ wk := by intro heq; rw [heq, hwkAt] at hSrcBoard; cases hSrcBoard
        have hnlK : k.isLinePiece = false := by
          cases k <;> simp [PositionAux.isGoldishKind] at hGoldK <;> rfl
        have hPowB : (power .black src k).contains dst = true := by
          rwa [← attacks_non_line_eq_power _ .black k hnlK]
        have hPowW : (power .white wk k).contains dst = true := by
          rwa [← attacks_non_line_eq_power _ .white k hnlK]
        have hGoldW : (gold_power .white wk).contains dst = true := by
          unfold gold_power; rwa [← goldish_power_eq_gold .white k hGoldK]
        have hkPSG : PositionAux.isPawnSilverGoldishKind k = true := by
          cases k <;> simp [PositionAux.isGoldishKind, PositionAux.isPawnSilverGoldishKind] at hGoldK ⊢
        have hDstKing := non_leap_dest_in_king_power wk dst k hkPSG hPowW
        have hSrcLion := non_leap_src_in_lion_king_power wk src dst k hkPSG hSrcNeWk hPowB hDstKing
        have hExclF : excl.contains dst = false := by
          cases he : excl.contains dst
          · rfl
          · dsimp only [excl] at he; rw [he] at hNotBS; contradiction
        have hGC : (!gold_cands.isEmpty) = true := by
          rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
          exact ⟨src, by simp [gold_cands, PositionAux.goldish, hSrcBoard, Cell.kind?, hGoldK, hSrcLion, Cell.isBlack]⟩
        have hTG : (!target_gold.isEmpty) = true := by
          rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
          exact ⟨dst, by simp [target_gold, BitBoard.contains_andNot, hDstKing, hExclF, hGoldW]⟩
        exact hgCond (by simp [hGC, hTG])
    rw [hPawnIff, hSilverIff, hGoldishIff]
    constructor
    · rintro (⟨src, dst, pr, fk, h1, h2, h3⟩ | ⟨src, dst, pr, fk, h1, h2, h3⟩ | ⟨src, k, dst, pr, fk, h1, hg, h2, h3⟩)
      · exact ⟨src, .pawn, dst, pr, fk, h1, rfl, h2, h3⟩
      · exact ⟨src, .silver, dst, pr, fk, h1, rfl, h2, h3⟩
      · refine ⟨src, k, dst, pr, fk, h1, ?_, h2, h3⟩
        cases k <;> simp [PositionAux.isGoldishKind, PositionAux.isPawnSilverGoldishKind] at hg ⊢
    · rintro ⟨src, k, dst, pr, fk, h1, hkPSG, h2, h3⟩
      cases k <;> simp [PositionAux.isPawnSilverGoldishKind] at hkPSG
      · left; exact ⟨src, dst, pr, fk, h1, h2, h3⟩
      · right; left; exact ⟨src, dst, pr, fk, h1, h2, h3⟩
      all_goals (right; right; exact ⟨src, _, dst, pr, fk, h1, rfl, h2, h3⟩)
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
  unfold Generated.gen_non_leap_direct Generated.gen_non_leap_direct_with_masks
  dsimp only [toIterList_bitboard]
  split
  · simp
  · rw [List.map_append, List.map_append]
    -- Ownership of source square kind in each of the 3 blocks
    have hOwnPawn : ∀ z ∈ (if !(pos.kind_bb .pawn &&& pos.black_bb).isEmpty then
        (pawn_step_bb .white ((pawn_power .white pos.white_king_pos |||
          (gold_power .white pos.white_king_pos &&& BitBoard.BLACK_PROMOTABLE)).andNot (pos.color_bb_and_stone .black)) &&&
          (pos.kind_bb .pawn &&& pos.black_bb)).toList.flatMap (fun src =>
            let dest := pawn_advance_sq .black src
            if Generated.is_pin_allowed_opt bk pbb src dest then
              (if (pawn_power .white pos.white_king_pos).contains dest then emit_move pos src .pawn dest false else []) ++
              (if (BitBoard.BLACK_PROMOTABLE.contains src || BitBoard.BLACK_PROMOTABLE.contains dest) &&
                  (gold_power .white pos.white_king_pos).contains dest then emit_move pos src .pawn dest true else [])
            else [])
        else []).map HintedMovement.core,
        ∃ s d p, z = .move s d p ∧ (pos.spec.board s).kind? = some .pawn := by
      intro z hz
      split at hz <;> try (simp at hz; done)
      simp only [List.mem_map, List.mem_flatMap, BitBoard.mem_toList] at hz
      rcases hz with ⟨hm, ⟨s, hs, hIn⟩, rfl⟩
      have hk : (pos.spec.board s).kind? = some .pawn := by
        simp [PositionAux.kind_bb] at hs; exact hs.2.1
      split at hIn <;> try (simp at hIn; done)
      rw [List.mem_append] at hIn
      rcases hIn with h1 | h2
      · split at h1 <;> simp [emit_move] at h1; subst h1; exact ⟨s, _, false, rfl, hk⟩
      · split at h2 <;> simp [emit_move] at h2; subst h2; exact ⟨s, _, true, rfl, hk⟩
    have hOwnSilver : ∀ z ∈ (if !(((pos.kind_bb .silver &&& lion_king_power pos.white_king_pos) &&& pos.black_bb).isEmpty) then
        (((pos.kind_bb .silver &&& lion_king_power pos.white_king_pos) &&& pos.black_bb).toList).flatMap (fun src =>
          let raw_range := silver_power .black src &&& (king_power pos.white_king_pos).andNot (pos.color_bb_and_stone .black)
          let attacker_range := Generated.restrict_by_pin bk pbb src raw_range
          if !attacker_range.isEmpty then
            emit_moves_from pos src .silver (attacker_range &&& silver_power .white pos.white_king_pos) false ++
            emit_moves_from pos src .silver (attacker_range &&&
              (if BitBoard.BLACK_PROMOTABLE.contains src then gold_power .white pos.white_king_pos
               else gold_power .white pos.white_king_pos &&& BitBoard.BLACK_PROMOTABLE)) true
          else [])
        else []).map HintedMovement.core,
        ∃ s d p, z = .move s d p ∧ (pos.spec.board s).kind? = some .silver := by
      intro z hz
      split at hz <;> try (simp at hz; done)
      simp only [List.mem_map, List.mem_flatMap, BitBoard.mem_toList] at hz
      rcases hz with ⟨hm, ⟨s, hs, hIn⟩, rfl⟩
      have hk : (pos.spec.board s).kind? = some .silver := by
        simp [PositionAux.kind_bb] at hs; exact hs.1.1
      split at hIn <;> try (simp at hIn; done)
      simp only [List.mem_append, emit_moves_from, List.mem_flatMap, emit_move, List.mem_singleton] at hIn
      rcases hIn with ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩
      · exact ⟨s, d, false, rfl, hk⟩
      · exact ⟨s, d, true, rfl, hk⟩
    have hOwnGold : ∀ z ∈ (if !(((pos.goldish &&& lion_king_power pos.white_king_pos) &&& pos.black_bb).isEmpty) &&
          !(((king_power pos.white_king_pos).andNot (pos.color_bb_and_stone .black) &&& gold_power .white pos.white_king_pos).isEmpty) then
        (((pos.goldish &&& lion_king_power pos.white_king_pos) &&& pos.black_bb).toList).flatMap (fun src =>
          let raw_dests := gold_power .black src &&& ((king_power pos.white_king_pos).andNot (pos.color_bb_and_stone .black) &&& gold_power .white pos.white_king_pos)
          let dests := Generated.restrict_by_pin bk pbb src raw_dests
          if !dests.isEmpty then
            emit_moves_from pos src (pos.must_get_kind src) dests false
          else [])
        else []).map HintedMovement.core,
        ∃ s k d p, z = .move s d p ∧ (pos.spec.board s).kind? = some k ∧ PositionAux.isGoldishKind k = true := by
      intro z hz
      split at hz <;> try (simp at hz; done)
      simp only [List.mem_map, List.mem_flatMap, BitBoard.mem_toList] at hz
      rcases hz with ⟨hm, ⟨s, hs, hIn⟩, rfl⟩
      simp only [PositionAux.goldish, BitBoard.contains_and, BitBoard.contains_buildFromPred, Bool.and_eq_true] at hs
      cases hk : (pos.spec.board s).kind? with
      | none => simp [hk] at hs
      | some k =>
          have hgk : PositionAux.isGoldishKind k = true := by simpa [hk] using hs.1.1
          split at hIn <;> try (simp at hIn; done)
          simp only [emit_moves_from, List.mem_flatMap, emit_move, List.mem_singleton] at hIn
          rcases hIn with ⟨d, _, rfl⟩
          exact ⟨s, k, d, false, rfl, hk, hgk⟩
    apply nodup_append_disjoint
    · -- Pawn block Nodup
      split
      · rw [List.map_flatMap]
        apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
        · intro s _
          split
          · rw [List.map_append]
            apply nodup_append_disjoint
            · split <;> simp [emit_move, HintedMovement.core]
            · split <;> simp [emit_move, HintedMovement.core]
            · intro z hz1 hz2
              split at hz1 <;> simp [emit_move, HintedMovement.core] at hz1
              split at hz2 <;> simp [emit_move, HintedMovement.core] at hz2
              subst hz1; cases hz2
          · simp
        · intro s1 _ s2 _ hsne z hz1 hz2
          split at hz1 <;> try (simp at hz1; done)
          split at hz2 <;> try (simp at hz2; done)
          rw [List.map_append, List.mem_append] at hz1 hz2
          have h1 : ∃ d p, z = .move s1 d p := by
            rcases hz1 with h | h <;> (split at h <;> simp [emit_move, HintedMovement.core] at h; subst h; exact ⟨_, _, rfl⟩)
          have h2 : ∃ d p, z = .move s2 d p := by
            rcases hz2 with h | h <;> (split at h <;> simp [emit_move, HintedMovement.core] at h; subst h; exact ⟨_, _, rfl⟩)
          rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
          cases heq; exact hsne rfl
      · simp
    · apply nodup_append_disjoint
      · -- Silver block Nodup
        split
        · rw [List.map_flatMap]
          apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
          · intro s _
            split
            · rw [List.map_append]
              apply nodup_append_disjoint
              · unfold emit_moves_from
                rw [List.map_flatMap]
                apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
                · intro d _; simp [emit_move, HintedMovement.core]
                · intro d1 _ d2 _ hne z hz1 hz2
                  simp [emit_move, HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
              · unfold emit_moves_from
                rw [List.map_flatMap]
                apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
                · intro d _; simp [emit_move, HintedMovement.core]
                · intro d1 _ d2 _ hne z hz1 hz2
                  simp [emit_move, HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
              · intro z hz1 hz2
                unfold emit_moves_from at hz1 hz2
                rw [List.map_flatMap] at hz1 hz2
                simp [emit_move, HintedMovement.core] at hz1 hz2
                rcases hz1 with ⟨d1, _, h1⟩; rcases hz2 with ⟨d2, _, h2⟩
                rw [h1] at h2; cases h2
            · simp
          · intro s1 _ s2 _ hsne z hz1 hz2
            split at hz1 <;> try (simp at hz1; done)
            split at hz2 <;> try (simp at hz2; done)
            simp only [List.map_append, List.mem_append, emit_moves_from, List.map_flatMap,
              List.mem_flatMap, emit_move, List.map_singleton, List.mem_singleton, HintedMovement.core] at hz1 hz2
            have h1 : ∃ d p, z = .move s1 d p := by
              rcases hz1 with ⟨d, _, h⟩ | ⟨d, _, h⟩ <;> exact ⟨d, _, h⟩
            have h2 : ∃ d p, z = .move s2 d p := by
              rcases hz2 with ⟨d, _, h⟩ | ⟨d, _, h⟩ <;> exact ⟨d, _, h⟩
            rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, heq⟩
            cases heq; exact hsne rfl
        · simp
      · -- Goldish block Nodup
        split
        · rw [List.map_flatMap]
          apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
          · intro s _
            split
            · unfold emit_moves_from
              rw [List.map_flatMap]
              apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
              · intro d _; simp [emit_move, HintedMovement.core]
              · intro d1 _ d2 _ hne z hz1 hz2
                simp [emit_move, HintedMovement.core] at hz1 hz2; subst hz1; cases hz2; exact hne rfl
            · simp
          · intro s1 _ s2 _ hsne z hz1 hz2
            split at hz1 <;> try (simp at hz1; done)
            split at hz2 <;> try (simp at hz2; done)
            unfold emit_moves_from at hz1 hz2
            rw [List.map_flatMap] at hz1 hz2
            simp [emit_move, HintedMovement.core] at hz1 hz2
            rcases hz1 with ⟨d1, _, h1⟩; rcases hz2 with ⟨d2, _, h2⟩
            rw [h1] at h2; cases h2; exact hsne rfl
        · simp
      · -- Disjoint Silver vs Goldish
        intro z hzS hzG
        rcases hOwnSilver z hzS with ⟨s1, d1, p1, rfl, hk1⟩
        rcases hOwnGold _ hzG with ⟨s2, k2, d2, p2, heq, hk2, hg2⟩
        cases heq; rw [hk1] at hk2; cases hk2; simp [PositionAux.isGoldishKind] at hg2
    · -- Disjoint Pawn vs (Silver ++ Goldish)
      intro z hzP hzSG
      rcases hOwnPawn z hzP with ⟨s1, d1, p1, rfl, hk1⟩
      rw [List.mem_append] at hzSG
      rcases hzSG with hzS | hzG
      · rcases hOwnSilver _ hzS with ⟨s2, d2, p2, heq, hk2⟩
        cases heq; rw [hk1] at hk2; cases hk2
      · rcases hOwnGold _ hzG with ⟨s2, k2, d2, p2, heq, hk2, hg2⟩
        cases heq; rw [hk1] at hk2; cases hk2; simp [PositionAux.isGoldishKind] at hg2

-- ============================================================================
-- 4. Phase 3: `gen_leap_direct`
-- ============================================================================

private theorem mem_unp_and_prom_pair_nodup {s : Square} {k : Kind} {pos : PositionAux}
    {bbUnp bbProm : BitBoard} :
    ((emit_moves_from pos s k bbUnp false ++
      emit_moves_from pos s k bbProm true).map HintedMovement.core).Nodup := by
  unfold emit_moves_from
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
    {pbb occ : BitBoard} {sk : Kind} {attackers no_prom promo_gold : BitBoard} {z : Movement}
    (hz : z ∈ (Generated.gen_lance_or_knight_direct pos bk pbb occ sk attackers no_prom promo_gold).map
      HintedMovement.core) :
    ∃ s ∈ attackers.toList, ∃ d p, z = .move s d p := by
  unfold Generated.gen_lance_or_knight_direct emit_moves_from emit_move at hz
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
    let occ := pos.occupied_bb
    let excl := pos.color_bb_and_stone .black
    let attackers := pos.kind_bb sk &&& pos.black_bb
    let no_prom := (reachable_sub pos .white wk sk).andNot excl
    let promo_gold := (gold_power .white wk).andNot excl
    hm ∈ (if !attackers.isEmpty then
            Generated.gen_lance_or_knight_direct pos bk pbb occ sk attackers no_prom promo_gold
          else []) ↔
      ∃ src dst promote fk,
        hm = .move src sk dst promote (pos.get_kind dst) ∧
        IsBaseMove pos src sk dst promote fk ∧
        Spec.attacks pos.spec.board .white fk wk dst = true := by
  intro bk pbb wk occ excl attackers no_prom promo_gold
  have hSkInfo : sk ≠ .king ∧ sk.promote = some pk ∧ PositionAux.isGoldishKind pk = true := by
    rcases hSk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  rcases hSkInfo with ⟨hSkNeKing, hSkProm, hPkGold⟩
  have hAttEq : attackers = pos.bitboard .black sk := by
    ext sq; simp [attackers, PositionAux.bitboard, Color.isBlack]
  have hNoPromEq : no_prom = reachable pos .white wk sk true := by
    ext sq; simp [no_prom, excl, reachable, Color.isWhite]
  have hPromGoldEq : promo_gold = reachable pos .white wk .gold true := by
    ext sq; simp [promo_gold, excl, reachable, Color.isWhite, reachable_sub, gold_power]
  have hRawEq : ∀ src, (if sk == .lance then lance_reachable occ .black src else knight_power .black src) =
      reachable_sub pos .black src sk := by
    intro src; rcases hSk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [occ, reachable_sub, knight_power]
  by_cases hEmp : attackers.isEmpty
  · simp only [hEmp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
    rintro ⟨src, _, _, _, _, hBase, _⟩
    have hIn : attackers.contains src = true := by rw [hAttEq]; simp [hBase.1]
    have hF := (BitBoard.isEmpty_eq_true_iff _).mp hEmp src
    rw [hIn] at hF; contradiction
  · simp only [hEmp, Bool.not_false, ↓reduceIte, Generated.gen_lance_or_knight_direct,
      Bool.false_eq_true, toIterList_bitboard, emit_moves_from, emit_move,
      List.mem_flatMap, BitBoard.mem_toList, List.mem_append]
    rw [hAttEq, hNoPromEq, hPromGoldEq]
    constructor
    · rintro ⟨src, hSrcIn, ⟨dst, hDstIn, hEm⟩ | ⟨dst, hDstIn, hEm⟩⟩
      · simp only [List.mem_singleton] at hEm; subst hEm
        rw [contains_bitboard, beq_iff_eq] at hSrcIn
        rw [hRawEq src] at hDstIn
        rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
            contains_reachable_white_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hDstIn
        rcases hDstIn with ⟨⟨hMoveB, hPinOk⟩, hAttW, hNotBS⟩
        have hMov := reverse_attack_is_movable pos.spec.board sk wk dst hAttW
        refine ⟨src, dst, false, sk, rfl, ?_, hAttW⟩
        exact ⟨hSrcIn, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, hMov⟩, hPinOk, fun hK => absurd hK hSkNeKing⟩
      · simp only [List.mem_singleton] at hEm; subst hEm
        rw [contains_bitboard, beq_iff_eq] at hSrcIn
        rw [hRawEq src] at hDstIn
        rw [BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
            Bool.and_eq_true, Bool.and_eq_true] at hDstIn
        rcases hDstIn with ⟨⟨hMoveB, hPinOk⟩, hPromDst⟩
        rw [contains_promo_filter, contains_reachable_white_true,
            Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hPromDst
        have hAttPk : Spec.attacks pos.spec.board .white pk wk dst = true := by
          rw [goldish_attacks_eq_gold _ .white pk hPkGold]; exact hPromDst.1.1
        refine ⟨src, dst, true, pk, rfl, ?_, hAttPk⟩
        exact ⟨hSrcIn, hPromDst.1.2, hMoveB, Or.inr ⟨rfl, hSkProm, hPromDst.2⟩,
          hPinOk, fun hK => absurd hK hSkNeKing⟩
    · rintro ⟨src, dst, promote, fk, rfl, hBase, hAttW⟩
      rcases hBase with ⟨hSrc, hNotBS, hMoveB, hPromOrUnp, hPinOk, _⟩
      refine ⟨src, by simp [hSrc], ?_⟩
      rw [hRawEq src]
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

theorem gen_leap_direct_with_masks_eq (pos : PositionAux)
    (bk : Option Square) (pbb : BitBoard) :
    let wk := pos.white_king_pos
    let occ := pos.occupied_bb
    let black_bb := pos.black_bb
    let excl := pos.color_bb_and_stone .black
    let bishopish_black := pos.bishopish &&& black_bb
    let rookish_black := pos.rookish &&& black_bb
    let wk_bishop := if !bishopish_black.isEmpty || pos.has_hand .black .bishop then bishop_reachable occ wk else BitBoard.EMPTY
    let wk_rook := if !rookish_black.isEmpty || pos.has_hand .black .rook then rook_reachable occ wk else BitBoard.EMPTY
    Generated.gen_leap_direct_with_masks pos wk occ black_bb excl
      (knight_power .white wk) (gold_power .white wk) ((king_power wk).andNot excl)
      wk_bishop wk_rook bishopish_black rookish_black bk pbb =
    Generated.gen_leap_direct pos bk pbb := by
  unfold Generated.gen_leap_direct Generated.gen_leap_direct_with_masks
  dsimp only
  congr 1
  congr 1
  · by_cases hb : !((pos.bishopish &&& pos.black_bb).isEmpty)
    · simp [hb]
    · simp [hb]
  · by_cases hr : !((pos.rookish &&& pos.black_bb).isEmpty)
    · simp [hr]
    · simp [hr]

theorem mem_gen_leap_direct_iff (pos : PositionAux) (hm : HintedMovement) :
    let bk := pos.black_king_pos
    let pbb := Generated.compute_pinned_bb pos .black .black
    hm ∈ Generated.gen_leap_direct pos bk pbb ↔ IsLeapDirectEmit pos hm := by
  intro bk pbb
  let wk := pos.white_king_pos
  let occ := pos.occupied_bb
  let excl := pos.color_bb_and_stone .black
  unfold Generated.gen_leap_direct Generated.gen_leap_direct_with_masks IsLeapDirectEmit
  dsimp only
  simp only [List.mem_append]
  have hSec1 : (hm ∈ if (!(pos.kind_bb .lance &&& pos.black_bb).isEmpty || !(pos.kind_bb .knight &&& pos.black_bb).isEmpty) then
      (if !(pos.kind_bb .lance &&& pos.black_bb).isEmpty then
        Generated.gen_lance_or_knight_direct pos bk pbb occ .lance (pos.kind_bb .lance &&& pos.black_bb)
          ((lance_reachable occ .white wk).andNot excl) ((gold_power .white wk).andNot excl)
       else []) ++
      (if !(pos.kind_bb .knight &&& pos.black_bb).isEmpty then
        Generated.gen_lance_or_knight_direct pos bk pbb occ .knight (pos.kind_bb .knight &&& pos.black_bb)
          ((knight_power .white wk).andNot excl) ((gold_power .white wk).andNot excl)
       else [])
    else []) ↔
      ∃ src k dst promote fk,
        hm = .move src k dst promote (pos.get_kind dst) ∧
        (k = .lance ∨ k = .knight) ∧
        IsBaseMove pos src k dst promote fk ∧
        Spec.attacks pos.spec.board .white fk wk dst = true := by
    by_cases hLK : !(pos.kind_bb .lance &&& pos.black_bb).isEmpty || !(pos.kind_bb .knight &&& pos.black_bb).isEmpty
    · simp only [hLK, ↓reduceIte, List.mem_append]
      have hL := mem_gen_lance_or_knight_direct_iff pos (Or.inl ⟨rfl, rfl⟩) hm
      have hN := mem_gen_lance_or_knight_direct_iff pos (Or.inr ⟨rfl, rfl⟩) hm
      dsimp only [reachable_sub] at hL hN
      dsimp only [knight_power] at hN ⊢
      rw [hL, hN]
      constructor
      · rintro (⟨src, dst, pr, fk, h1, h2, h3⟩ | ⟨src, dst, pr, fk, h1, h2, h3⟩)
        · exact ⟨src, .lance, dst, pr, fk, h1, Or.inl rfl, h2, h3⟩
        · exact ⟨src, .knight, dst, pr, fk, h1, Or.inr rfl, h2, h3⟩
      · rintro ⟨src, k, dst, pr, fk, h1, rfl | rfl, h2, h3⟩
        · left; exact ⟨src, dst, pr, fk, h1, h2, h3⟩
        · right; exact ⟨src, dst, pr, fk, h1, h2, h3⟩
    · simp only [hLK, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨src, k, _, _, _, _, rfl | rfl, hBase, _⟩
      · have hE : (pos.kind_bb .lance &&& pos.black_bb).isEmpty = true := by
          cases he : (pos.kind_bb .lance &&& pos.black_bb).isEmpty <;> simp_all
        have hF := (BitBoard.isEmpty_eq_true_iff _).mp hE src
        simp [PositionAux.kind_bb, hBase.1, Cell.kind?, Cell.isBlack] at hF
      · have hE : (pos.kind_bb .knight &&& pos.black_bb).isEmpty = true := by
          cases he : (pos.kind_bb .knight &&& pos.black_bb).isEmpty <;> simp_all
        have hF := (BitBoard.isEmpty_eq_true_iff _).mp hE src
        simp [PositionAux.kind_bb, hBase.1, Cell.kind?, Cell.isBlack] at hF
  rw [hSec1]
  -- Bishop/ProBishop section
  have hSec2 : (let promote_layer := pos.kind_bb_promote_layer
      let bishopish_black := pos.bishopish &&& pos.black_bb
      let wk_bishop := if !bishopish_black.isEmpty then bishop_reachable occ wk else BitBoard.EMPTY
      hm ∈ if !bishopish_black.isEmpty then
        let bishop_bb := bishopish_black.andNot promote_layer
        let pro_bishop_bb := bishopish_black &&& promote_layer
        let king_reach_bishop := wk_bishop.andNot excl
        let king_reach_pro_bishop := king_reach_bishop ||| (king_power wk).andNot excl
        let king_reach_pro_bishop_restricted := king_reach_pro_bishop &&& BitBoard.BLACK_PROMOTABLE
        (IntoList.toIterList bishop_bb).flatMap (fun attacker_pos =>
          let raw_reach := bishop_reachable occ attacker_pos
          let attacker_reachable := Generated.restrict_by_pin bk pbb attacker_pos raw_reach
          emit_moves_from pos attacker_pos .bishop (attacker_reachable &&& king_reach_bishop) false ++
          (let promo_cands := if BitBoard.BLACK_PROMOTABLE.contains attacker_pos then king_reach_pro_bishop else king_reach_pro_bishop_restricted
           emit_moves_from pos attacker_pos .bishop (attacker_reachable &&& promo_cands) true)) ++
        (IntoList.toIterList pro_bishop_bb).flatMap (fun attacker_pos =>
          let raw_reach := pro_bishop_reachable occ attacker_pos
          let attacker_reachable := Generated.restrict_by_pin bk pbb attacker_pos raw_reach
          emit_moves_from pos attacker_pos .proBishop (attacker_reachable &&& king_reach_pro_bishop) false)
      else []) ↔
      ∃ src k dst promote fk,
        hm = .move src k dst promote (pos.get_kind dst) ∧
        (k = .bishop ∨ k = .proBishop) ∧
        IsBaseMove pos src k dst promote fk ∧
        Spec.attacks pos.spec.board .white fk wk dst = true := by
    dsimp only [toIterList_bitboard]
    let bishopish_black := pos.bishopish &&& pos.black_bb
    by_cases hBB : !bishopish_black.isEmpty
    · simp only [bishopish_black, hBB, ↓reduceIte, emit_moves_from, List.mem_append, List.mem_flatMap, BitBoard.mem_toList]
      have hKRPB := king_reach_pro_bishop_eq pos
      dsimp only at hKRPB
      rw [hKRPB]
      constructor
      · rintro (⟨src, hSrcB, hInB⟩ | ⟨src, hSrcPB, dst, hDstPB, hEm⟩)
        · rw [contains_bishop_split_unpromoted, beq_iff_eq] at hSrcB
          simp only [emit_move, List.mem_singleton] at hInB
          rcases hInB with ⟨dst, hDstIn, rfl⟩ | ⟨dst, hDstIn, rfl⟩
          · have hRawEq : bishop_reachable occ src = reachable_sub pos .black src .bishop := rfl
            rw [hRawEq, BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                BitBoard.contains_andNot, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hDstIn
            rcases hDstIn with ⟨⟨hMoveB, hPinOk⟩, hBishW, hNotBS⟩
            unfold bishop_reachable at hBishW
            rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
                ← bishop_attacks_color_indep _ .white] at hBishW
            exact ⟨src, .bishop, dst, false, .bishop, rfl, Or.inl rfl,
              ⟨hSrcB, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, rfl⟩, hPinOk, fun hK => by cases hK⟩, hBishW⟩
          · have hRawEq : bishop_reachable occ src = reachable_sub pos .black src .bishop := rfl
            rw [hRawEq, BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                contains_promo_filter, contains_reachable_white_true,
                Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hDstIn
            rcases hDstIn with ⟨⟨hMoveB, hPinOk⟩, ⟨hAttW, hNotBS⟩, hZone⟩
            exact ⟨src, .bishop, dst, true, .proBishop, rfl, Or.inl rfl,
              ⟨hSrcB, hNotBS, hMoveB, Or.inr ⟨rfl, rfl, hZone⟩, hPinOk, fun hK => by cases hK⟩, hAttW⟩
        · simp only [emit_move, List.mem_singleton] at hEm; subst hEm
          rw [contains_bishop_split_promoted, beq_iff_eq] at hSrcPB
          have hRawEq : pro_bishop_reachable occ src = reachable_sub pos .black src .proBishop := rfl
          rw [hRawEq, BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
              contains_reachable_white_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hDstPB
          rcases hDstPB with ⟨⟨hMoveB, hPinOk⟩, hAttW, hNotBS⟩
          exact ⟨src, .proBishop, dst, false, .proBishop, rfl, Or.inr rfl,
            ⟨hSrcPB, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, rfl⟩, hPinOk, fun hK => by cases hK⟩, hAttW⟩
      · rintro ⟨src, k, dst, pr, fk, rfl, rfl | rfl, hBase, hAttW⟩
        · left
          rcases hBase with ⟨hSrc, hNotBS, hMoveB, hPromOrUnp, hPinOk, _⟩
          refine ⟨src, by rw [contains_bishop_split_unpromoted, beq_iff_eq]; exact hSrc, ?_⟩
          simp only [emit_move, List.mem_singleton]
          have hRawEq : bishop_reachable occ src = reachable_sub pos .black src .bishop := rfl
          rw [hRawEq]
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
            have hRawEq : pro_bishop_reachable occ src = reachable_sub pos .black src .proBishop := rfl
            rw [hRawEq, BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                contains_reachable_white_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
            exact ⟨⟨hMoveB, hPinOk⟩, hAttW, hNotBS⟩
          · simp [Kind.promote] at hpr
    · simp only [bishopish_black, hBB, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
      rintro ⟨src, k, _, _, _, _, rfl | rfl, hBase, _⟩ <;>
      · have hE : bishopish_black.isEmpty = true := by cases he : bishopish_black.isEmpty <;> simp_all
        have hF := (BitBoard.isEmpty_eq_true_iff _).mp hE src
        simp [bishopish_black, PositionAux.bishopish, hBase.1, Cell.kind?, PositionAux.isBishopishKind, Cell.isBlack] at hF
  -- Rook/ProRook section
  have hSec3 : (let promote_layer := pos.kind_bb_promote_layer
      let rookish_black := pos.rookish &&& pos.black_bb
      let wk_rook := if !rookish_black.isEmpty then rook_reachable occ wk else BitBoard.EMPTY
      hm ∈ if !rookish_black.isEmpty then
        let rook_bb := rookish_black.andNot promote_layer
        let pro_rook_bb := rookish_black &&& promote_layer
        let king_reach_rook := wk_rook.andNot excl
        let king_reach_pro_rook := king_reach_rook ||| (king_power wk).andNot excl
        let king_reach_pro_rook_restricted := king_reach_pro_rook &&& BitBoard.BLACK_PROMOTABLE
        (IntoList.toIterList rook_bb).flatMap (fun attacker_pos =>
          let raw_reach := rook_reachable occ attacker_pos
          let attacker_reachable := Generated.restrict_by_pin bk pbb attacker_pos raw_reach
          emit_moves_from pos attacker_pos .rook (attacker_reachable &&& king_reach_rook) false ++
          (let promo_cands := if BitBoard.BLACK_PROMOTABLE.contains attacker_pos then king_reach_pro_rook else king_reach_pro_rook_restricted
           emit_moves_from pos attacker_pos .rook (attacker_reachable &&& promo_cands) true)) ++
        (IntoList.toIterList pro_rook_bb).flatMap (fun attacker_pos =>
          let raw_reach := pro_rook_reachable occ attacker_pos
          let attacker_reachable := Generated.restrict_by_pin bk pbb attacker_pos raw_reach
          emit_moves_from pos attacker_pos .proRook (attacker_reachable &&& king_reach_pro_rook) false)
      else []) ↔
      ∃ src k dst promote fk,
        hm = .move src k dst promote (pos.get_kind dst) ∧
        (k = .rook ∨ k = .proRook) ∧
        IsBaseMove pos src k dst promote fk ∧
        Spec.attacks pos.spec.board .white fk wk dst = true := by
    dsimp only [toIterList_bitboard]
    let rookish_black := pos.rookish &&& pos.black_bb
    by_cases hRB : !rookish_black.isEmpty
    · simp only [rookish_black, hRB, ↓reduceIte, emit_moves_from, List.mem_append, List.mem_flatMap, BitBoard.mem_toList]
      have hKRPR := king_reach_pro_rook_eq pos
      dsimp only at hKRPR
      rw [hKRPR]
      constructor
      · rintro (⟨src, hSrcR, hInR⟩ | ⟨src, hSrcPR, dst, hDstPR, hEm⟩)
        · rw [contains_rook_split_unpromoted, beq_iff_eq] at hSrcR
          simp only [emit_move, List.mem_singleton] at hInR
          rcases hInR with ⟨dst, hDstIn, rfl⟩ | ⟨dst, hDstIn, rfl⟩
          · have hRawEq : rook_reachable occ src = reachable_sub pos .black src .rook := rfl
            rw [hRawEq, BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                BitBoard.contains_andNot, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hDstIn
            rcases hDstIn with ⟨⟨hMoveB, hPinOk⟩, hRookW, hNotBS⟩
            unfold rook_reachable at hRookW
            rw [BitBoard.contains_buildFromPred, attacks_congr (occBoard_empty_eq pos),
                ← rook_attacks_color_indep _ .white] at hRookW
            exact ⟨src, .rook, dst, false, .rook, rfl, Or.inl rfl,
              ⟨hSrcR, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, rfl⟩, hPinOk, fun hK => by cases hK⟩, hRookW⟩
          · have hRawEq : rook_reachable occ src = reachable_sub pos .black src .rook := rfl
            rw [hRawEq, BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
                contains_promo_filter, contains_reachable_white_true,
                Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true] at hDstIn
            rcases hDstIn with ⟨⟨hMoveB, hPinOk⟩, ⟨hAttW, hNotBS⟩, hZone⟩
            exact ⟨src, .rook, dst, true, .proRook, rfl, Or.inl rfl,
              ⟨hSrcR, hNotBS, hMoveB, Or.inr ⟨rfl, rfl, hZone⟩, hPinOk, fun hK => by cases hK⟩, hAttW⟩
        · simp only [emit_move, List.mem_singleton] at hEm; subst hEm
          rw [contains_rook_split_promoted, beq_iff_eq] at hSrcPR
          have hRawEq : pro_rook_reachable occ src = reachable_sub pos .black src .proRook := rfl
          rw [hRawEq, BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
              contains_reachable_white_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hDstPR
          rcases hDstPR with ⟨⟨hMoveB, hPinOk⟩, hAttW, hNotBS⟩
          exact ⟨src, .proRook, dst, false, .proRook, rfl, Or.inr rfl,
            ⟨hSrcPR, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, rfl⟩, hPinOk, fun hK => by cases hK⟩, hAttW⟩
      · rintro ⟨src, k, dst, pr, fk, rfl, rfl | rfl, hBase, hAttW⟩
        · left
          rcases hBase with ⟨hSrc, hNotBS, hMoveB, hPromOrUnp, hPinOk, _⟩
          refine ⟨src, by rw [contains_rook_split_unpromoted, beq_iff_eq]; exact hSrc, ?_⟩
          simp only [emit_move, List.mem_singleton]
          have hRawEq : rook_reachable occ src = reachable_sub pos .black src .rook := rfl
          rw [hRawEq]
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
            have hRawEq : pro_rook_reachable occ src = reachable_sub pos .black src .proRook := rfl
            rw [hRawEq, BitBoard.contains_and, restrict_by_pin_contains, contains_reachable_sub,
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
  have nodupSingleOnly : ∀ (bb : BitBoard) (k : Kind) (destFn : Square → BitBoard),
      (((IntoList.toIterList bb).flatMap (fun s =>
        emit_moves_from pos s k (destFn s) false)).map HintedMovement.core).Nodup := by
    intro bb k destFn
    dsimp only [toIterList_bitboard]
    unfold emit_moves_from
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
        emit_moves_from pos s k (unpFn s) false ++
        emit_moves_from pos s k (promFn s) true)).map HintedMovement.core).Nodup := by
    intro bb k unpFn promFn
    dsimp only [toIterList_bitboard]
    rw [List.map_flatMap]
    apply nodup_flatMap_disjoint (BitBoard.nodup_toList _)
    · intro s _; exact mem_unp_and_prom_pair_nodup
    · intro s1 _ s2 _ hsne z hz1 hz2
      simp only [List.mem_map, List.mem_append, emit_moves_from, List.mem_flatMap, emit_move, List.mem_singleton] at hz1 hz2
      have h1 : ∃ d p, z = .move s1 d p := by
        rcases hz1 with ⟨hm, ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩, rfl⟩ <;> exact ⟨d, _, rfl⟩
      have h2 : ∃ d p, z = .move s2 d p := by
        rcases hz2 with ⟨hm, ⟨d, _, rfl⟩ | ⟨d, _, rfl⟩, rfl⟩ <;> exact ⟨d, _, rfl⟩
      rcases h1 with ⟨d1, p1, rfl⟩; rcases h2 with ⟨d2, p2, heq⟩
      cases heq; exact hsne rfl
  unfold Generated.gen_leap_direct Generated.gen_leap_direct_with_masks
  dsimp only
  rw [List.map_append, List.map_append]
  have hBitEq : ∀ k, (pos.kind_bb k &&& pos.black_bb) = pos.bitboard .black k := by
    intro k; ext sq; simp [PositionAux.bitboard, Color.isBlack]
  have hOwnLK : ∀ z ∈ (if (!(pos.kind_bb .lance &&& pos.black_bb).isEmpty || !(pos.kind_bb .knight &&& pos.black_bb).isEmpty) then
      (if !(pos.kind_bb .lance &&& pos.black_bb).isEmpty then
        Generated.gen_lance_or_knight_direct pos bk pbb pos.occupied_bb .lance (pos.kind_bb .lance &&& pos.black_bb)
          ((lance_reachable pos.occupied_bb .white pos.white_king_pos).andNot (pos.color_bb_and_stone .black))
          ((gold_power .white pos.white_king_pos).andNot (pos.color_bb_and_stone .black))
       else []) ++
      (if !(pos.kind_bb .knight &&& pos.black_bb).isEmpty then
        Generated.gen_lance_or_knight_direct pos bk pbb pos.occupied_bb .knight (pos.kind_bb .knight &&& pos.black_bb)
          ((knight_power .white pos.white_king_pos).andNot (pos.color_bb_and_stone .black))
          ((gold_power .white pos.white_king_pos).andNot (pos.color_bb_and_stone .black))
       else [])
    else []).map HintedMovement.core,
      ∃ s d p, z = .move s d p ∧ (pos.spec.board s = .piece .black .lance ∨ pos.spec.board s = .piece .black .knight) := by
    intro z hz
    split at hz <;> try (simp at hz; done)
    rw [List.map_append, List.mem_append] at hz
    rcases hz with hzL | hzN
    · split at hzL <;> try (simp at hzL; done)
      rcases src_of_mem_gen_lance_or_knight hzL with ⟨s, hs, d, p, rfl⟩
      rw [hBitEq .lance, BitBoard.mem_toList, contains_bitboard, beq_iff_eq] at hs
      exact ⟨s, d, p, rfl, Or.inl hs⟩
    · split at hzN <;> try (simp at hzN; done)
      rcases src_of_mem_gen_lance_or_knight hzN with ⟨s, hs, d, p, rfl⟩
      rw [hBitEq .knight, BitBoard.mem_toList, contains_bitboard, beq_iff_eq] at hs
      exact ⟨s, d, p, rfl, Or.inr hs⟩
  apply nodup_append_disjoint
  · split
    · rw [List.map_append]
      apply nodup_append_disjoint
      · split
        · unfold Generated.gen_lance_or_knight_direct
          split
          · simp
          · exact nodupPairLoop _ .lance _ _
        · simp
      · split
        · unfold Generated.gen_lance_or_knight_direct
          split
          · simp
          · exact nodupPairLoop _ .knight _ _
        · simp
      · intro z hzL hzN
        split at hzL <;> try (simp at hzL; done)
        split at hzN <;> try (simp at hzN; done)
        rcases src_of_mem_gen_lance_or_knight hzL with ⟨s1, hs1, d1, p1, rfl⟩
        rcases src_of_mem_gen_lance_or_knight hzN with ⟨s2, hs2, d2, p2, heq⟩
        cases heq
        rw [hBitEq .lance, BitBoard.mem_toList, contains_bitboard, beq_iff_eq] at hs1
        rw [hBitEq .knight, BitBoard.mem_toList, contains_bitboard, beq_iff_eq] at hs2
        rw [hs1] at hs2; contradiction
    · simp
  · apply nodup_append_disjoint
    · split
      · rw [List.map_append]
        apply nodup_append_disjoint (nodupPairLoop _ .bishop _ _) (nodupSingleOnly _ .proBishop _)
        intro z hzB hzPB
        dsimp only [toIterList_bitboard] at hzB hzPB
        simp only [List.mem_map, List.mem_flatMap, List.mem_append, emit_moves_from, emit_move, List.mem_singleton] at hzB hzPB
        rcases hzB with ⟨_, ⟨s1, hs1, ⟨d1, _, rfl⟩ | ⟨d1, _, rfl⟩⟩, rfl⟩ <;>
        rcases hzPB with ⟨_, ⟨s2, hs2, d2, _, rfl⟩, heq⟩
        · cases heq
          rw [BitBoard.mem_toList, contains_bishop_split_unpromoted, beq_iff_eq] at hs1
          rw [BitBoard.mem_toList, contains_bishop_split_promoted, beq_iff_eq] at hs2
          rw [hs1] at hs2; contradiction
        · cases heq
      · simp
    · split
      · rw [List.map_append]
        apply nodup_append_disjoint (nodupPairLoop _ .rook _ _) (nodupSingleOnly _ .proRook _)
        intro z hzR hzPR
        dsimp only [toIterList_bitboard] at hzR hzPR
        simp only [List.mem_map, List.mem_flatMap, List.mem_append, emit_moves_from, emit_move, List.mem_singleton] at hzR hzPR
        rcases hzR with ⟨_, ⟨s1, hs1, ⟨d1, _, rfl⟩ | ⟨d1, _, rfl⟩⟩, rfl⟩ <;>
        rcases hzPR with ⟨_, ⟨s2, hs2, d2, _, rfl⟩, heq⟩
        · cases heq
          rw [BitBoard.mem_toList, contains_rook_split_unpromoted, beq_iff_eq] at hs1
          rw [BitBoard.mem_toList, contains_rook_split_promoted, beq_iff_eq] at hs2
          rw [hs1] at hs2; contradiction
        · cases heq
      · simp
    · intro z hzB hzR
      split at hzB <;> try (simp at hzB; done)
      split at hzR <;> try (simp at hzR; done)
      dsimp only [toIterList_bitboard] at hzB hzR
      simp only [List.map_append, List.mem_append, List.mem_map, List.mem_flatMap, emit_moves_from, emit_move, List.mem_singleton] at hzB hzR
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
  · intro z hzLK hzBR
    rcases hOwnLK z hzLK with ⟨s1, d1, p1, rfl, h1 | h1⟩
    all_goals (
      rw [List.mem_append] at hzBR
      rcases hzBR with hzB | hzR
      · split at hzB <;> try (simp at hzB; done)
        dsimp only [toIterList_bitboard] at hzB
        simp only [List.map_append, List.mem_append, List.mem_map, List.mem_flatMap, emit_moves_from, emit_move, List.mem_singleton] at hzB
        rcases hzB with ⟨_, ⟨s2, hs2, ⟨d2, _, rfl⟩ | ⟨d2, _, rfl⟩⟩, heq⟩ | ⟨_, ⟨s2, hs2, d2, _, rfl⟩, heq⟩
        · cases heq; rw [BitBoard.mem_toList, contains_bishop_split_unpromoted, beq_iff_eq] at hs2; rw [h1] at hs2; contradiction
        · cases heq; rw [BitBoard.mem_toList, contains_bishop_split_unpromoted, beq_iff_eq] at hs2; rw [h1] at hs2; contradiction
        · cases heq; rw [BitBoard.mem_toList, contains_bishop_split_promoted, beq_iff_eq] at hs2; rw [h1] at hs2; contradiction
      · split at hzR <;> try (simp at hzR; done)
        dsimp only [toIterList_bitboard] at hzR
        simp only [List.map_append, List.mem_append, List.mem_map, List.mem_flatMap, emit_moves_from, emit_move, List.mem_singleton] at hzR
        rcases hzR with ⟨_, ⟨s2, hs2, ⟨d2, _, rfl⟩ | ⟨d2, _, rfl⟩⟩, heq⟩ | ⟨_, ⟨s2, hs2, d2, _, rfl⟩, heq⟩
        · cases heq; rw [BitBoard.mem_toList, contains_rook_split_unpromoted, beq_iff_eq] at hs2; rw [h1] at hs2; contradiction
        · cases heq; rw [BitBoard.mem_toList, contains_rook_split_unpromoted, beq_iff_eq] at hs2; rw [h1] at hs2; contradiction
        · cases heq; rw [BitBoard.mem_toList, contains_rook_split_promoted, beq_iff_eq] at hs2; rw [h1] at hs2; contradiction
    )

-- ============================================================================
-- 5. Phase 4: `gen_discovered`
-- ============================================================================

private theorem wk_direct_reach_eq (pos : PositionAux) {wk_bishop wk_rook : BitBoard} {fk : Kind}
    (hBish : fk = .bishop ∨ fk = .proBishop → wk_bishop = bishop_reachable pos.occupied_bb pos.white_king_pos)
    (hRook : fk = .rook ∨ fk = .proRook → wk_rook = rook_reachable pos.occupied_bb pos.white_king_pos) :
    Generated.wk_direct_reach pos pos.white_king_pos
      (pawn_power .white pos.white_king_pos) (knight_power .white pos.white_king_pos)
      (silver_power .white pos.white_king_pos) (gold_power .white pos.white_king_pos)
      (king_power pos.white_king_pos) wk_bishop wk_rook fk =
    reachable_sub pos .white pos.white_king_pos fk := by
  cases fk with
  | pawn => rfl
  | lance => rfl
  | knight => rfl
  | silver => rfl
  | gold => rfl
  | king =>
      ext dst; simp [Generated.wk_direct_reach, reachable_sub, king_power, power, Spec.attacks, Spec.stepDirs, Spec.slideDirs]
  | bishop =>
      simp [Generated.wk_direct_reach, hBish (Or.inl rfl), reachable_sub]
  | proBishop =>
      simp only [Generated.wk_direct_reach, hBish (Or.inr rfl), reachable_sub]
      ext dst
      simp only [BitBoard.contains_or]
      unfold bishop_reachable pro_bishop_reachable
      rw [BitBoard.contains_buildFromPred, BitBoard.contains_buildFromPred, proBishop_attacks_eq]
  | rook =>
      simp [Generated.wk_direct_reach, hRook (Or.inl rfl), reachable_sub]
  | proRook =>
      simp only [Generated.wk_direct_reach, hRook (Or.inr rfl), reachable_sub]
      ext dst
      simp only [BitBoard.contains_or]
      unfold rook_reachable pro_rook_reachable
      rw [BitBoard.contains_buildFromPred, BitBoard.contains_buildFromPred, proRook_attacks_eq]
  | proPawn =>
      simp only [Generated.wk_direct_reach, reachable_sub, gold_power]
      exact (goldish_power_eq_gold .white .proPawn rfl pos.white_king_pos).symm
  | proLance =>
      simp only [Generated.wk_direct_reach, reachable_sub, gold_power]
      exact (goldish_power_eq_gold .white .proLance rfl pos.white_king_pos).symm
  | proKnight =>
      simp only [Generated.wk_direct_reach, reachable_sub, gold_power]
      exact (goldish_power_eq_gold .white .proKnight rfl pos.white_king_pos).symm
  | proSilver =>
      simp only [Generated.wk_direct_reach, reachable_sub, gold_power]
      exact (goldish_power_eq_gold .white .proSilver rfl pos.white_king_pos).symm

private theorem king_branch_emit_eq (pos : PositionAux) (src : Square) (k : Kind) (bb : BitBoard) :
    (if k == .king then
       bb.toList.flatMap (fun d =>
         if !(Generated.is_black_king_attacked_after_move pos src d) then
           emit_move pos src k d false
         else [])
     else emit_moves_from pos src k bb false) =
    bb.toList.flatMap (fun d =>
      if !((k == .king) && Generated.is_black_king_attacked_after_move pos src d) then
        emit_move pos src k d false
      else []) := by
  unfold emit_moves_from
  cases hk : (k == .king) <;> simp

private theorem gen_discovered_legacy_eq (pos : PositionAux)
    (bk : Option Square) (pbb : BitBoard) :
    Generated.gen_discovered pos bk pbb =
      let blockers_bb := Generated.compute_pinned_bb pos .white .black
      if blockers_bb.isEmpty then []
      else
        blockers_bb.toList.flatMap (fun blocker_pos =>
          let blocker_kind := pos.must_get_kind blocker_pos
          let raw_cands := ((reachable pos .black blocker_pos blocker_kind false)).andNot
            (BitBoard.rayFrom pos.white_king_pos blocker_pos)
          let blocker_dest_cands := Generated.restrict_by_pin bk pbb blocker_pos raw_cands
          let direct_unpromoted := reachable_sub pos .white pos.white_king_pos blocker_kind
          let unpromoted_legal := match blocker_kind with
            | .pawn | .lance => BitBoard.FULL.andNot BitBoard.ROW1
            | .knight => BitBoard.FULL.andNot (BitBoard.ROW1 ||| BitBoard.ROW2)
            | _ => BitBoard.FULL
          let pure_unpromoted := blocker_dest_cands.andNot direct_unpromoted &&& unpromoted_legal
          pure_unpromoted.toList.flatMap (fun blocker_dest =>
            if !((blocker_kind == .king) && Generated.is_black_king_attacked_after_move pos blocker_pos blocker_dest) then
              emit_move pos blocker_pos blocker_kind blocker_dest false
            else []) ++
          (match blocker_kind.promote with
           | some promoted_kind =>
               let direct_promoted := reachable_sub pos .white pos.white_king_pos promoted_kind
               let promoted_legal := if BitBoard.BLACK_PROMOTABLE.contains blocker_pos then BitBoard.FULL else BitBoard.BLACK_PROMOTABLE
               let pure_promoted := blocker_dest_cands.andNot direct_promoted &&& promoted_legal
               pure_promoted.toList.flatMap (fun blocker_dest =>
                 emit_move pos blocker_pos blocker_kind blocker_dest true)
           | none => [])) := by
  unfold Generated.gen_discovered Generated.gen_discovered_with_masks
  dsimp only [toIterList_bitboard]
  cases hEmp : (Generated.compute_pinned_bb pos .white .black).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply list_flatMap_congr
    intro src hSrcMem
    rw [BitBoard.mem_toList] at hSrcMem
    have hSrcBlack : (pos.color_bb .black).contains src = true := by
      rcases (contains_compute_pinned_bb_iff pos .white .black src).mp hSrcMem with ⟨_, _, hb, _⟩
      exact hb
    cases hCell : pos.spec.board src with
    | empty => simp [Color.isBlack, hCell, Cell.isBlack] at hSrcBlack
    | stone => simp [Color.isBlack, hCell, Cell.isBlack] at hSrcBlack
    | piece cs k =>
        rw [contains_color_bb, hCell] at hSrcBlack
        cases cs <;> simp [Color.isBlack, Cell.isBlack] at hSrcBlack
        have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
        have hReachEq : (reachable_core pos.occupied_bb .black src k).andNot (pos.color_bb_and_stone .black) =
            reachable pos .black src k false := by
          ext d; simp [reachable, reachable_core, reachable_sub, Color.isWhite]
        have hBishNonEmp : ∀ {fk}, (fk = k ∨ k.promote = some fk) → (fk = .bishop ∨ fk = .proBishop) →
            (!((pos.bishopish &&& pos.black_bb).isEmpty)) = true := by
          intro fk hfk hbp
          have hkBP : PositionAux.isBishopishKind k = true := by
            rcases hfk with rfl | hpr
            · rcases hbp with rfl | rfl <;> rfl
            · cases k <;> simp [Kind.promote] at hpr <;> subst hpr <;>
                rcases hbp with h | h <;> cases h <;> rfl
          rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
          exact ⟨src, by simp [PositionAux.bishopish, hCell, Cell.kind?, hkBP, Cell.isBlack]⟩
        have hRookNonEmp : ∀ {fk}, (fk = k ∨ k.promote = some fk) → (fk = .rook ∨ fk = .proRook) →
            (!((pos.rookish &&& pos.black_bb).isEmpty)) = true := by
          intro fk hfk hrp
          have hkRP : PositionAux.isRookishKind k = true := by
            rcases hfk with rfl | hpr
            · rcases hrp with rfl | rfl <;> rfl
            · cases k <;> simp [Kind.promote] at hpr <;> subst hpr <;>
                rcases hrp with h | h <;> cases h <;> rfl
          rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
          exact ⟨src, by simp [PositionAux.rookish, hCell, Cell.kind?, hkRP, Cell.isBlack]⟩
        rw [hMust, hReachEq]
        have hUnpEq := wk_direct_reach_eq pos
          (wk_bishop := if !(pos.bishopish &&& pos.black_bb).isEmpty then bishop_reachable pos.occupied_bb pos.white_king_pos else BitBoard.EMPTY)
          (wk_rook := if !(pos.rookish &&& pos.black_bb).isEmpty then rook_reachable pos.occupied_bb pos.white_king_pos else BitBoard.EMPTY)
          (fk := k)
          (fun hbp => by simp [hBishNonEmp (Or.inl rfl) hbp])
          (fun hrp => by simp [hRookNonEmp (Or.inl rfl) hrp])
        rw [hUnpEq, king_branch_emit_eq]
        congr 1
        cases hpr : k.promote with
        | none => rfl
        | some pk =>
            dsimp only
            have hPromEq := wk_direct_reach_eq pos
              (wk_bishop := if !(pos.bishopish &&& pos.black_bb).isEmpty then bishop_reachable pos.occupied_bb pos.white_king_pos else BitBoard.EMPTY)
              (wk_rook := if !(pos.rookish &&& pos.black_bb).isEmpty then rook_reachable pos.occupied_bb pos.white_king_pos else BitBoard.EMPTY)
              (fk := pk)
              (fun hbp => by simp [hBishNonEmp (Or.inr hpr) hbp])
              (fun hrp => by simp [hRookNonEmp (Or.inr hpr) hrp])
            rw [hPromEq]
            rfl
  · simp

theorem gen_discovered_with_masks_eq (pos : PositionAux)
    (hValid : Spec.ValidBlackPos pos.spec)
    (bk : Option Square) (pbb : BitBoard) :
    let wk := pos.white_king_pos
    let occ := pos.occupied_bb
    let black_bb := pos.black_bb
    let excl := pos.color_bb_and_stone .black
    let bishopish_black := pos.bishopish &&& black_bb
    let rookish_black := pos.rookish &&& black_bb
    let wk_bishop := if !bishopish_black.isEmpty || pos.has_hand .black .bishop then bishop_reachable occ wk else BitBoard.EMPTY
    let wk_rook := if !rookish_black.isEmpty || pos.has_hand .black .rook then rook_reachable occ wk else BitBoard.EMPTY
    let blockers_bb := Generated.compute_discovered_blockers_with_masks pos wk occ black_bb bishopish_black rookish_black
    Generated.gen_discovered_with_masks pos wk occ excl blockers_bb
      (pawn_power .white wk) (knight_power .white wk) (silver_power .white wk)
      (gold_power .white wk) (king_power wk) wk_bishop wk_rook bk pbb =
    Generated.gen_discovered pos bk pbb := by
  dsimp only
  rw [compute_discovered_blockers_with_masks_eq pos hValid]
  unfold Generated.gen_discovered Generated.gen_discovered_with_masks
  dsimp only [toIterList_bitboard]
  cases hEmp : (Generated.compute_pinned_bb pos .white .black).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply list_flatMap_congr
    intro src hSrcMem
    rw [BitBoard.mem_toList] at hSrcMem
    have hSrcBlack : (pos.color_bb .black).contains src = true := by
      rcases (contains_compute_pinned_bb_iff pos .white .black src).mp hSrcMem with ⟨_, _, hb, _⟩
      exact hb
    cases hCell : pos.spec.board src with
    | empty => simp [Color.isBlack, hCell, Cell.isBlack] at hSrcBlack
    | stone => simp [Color.isBlack, hCell, Cell.isBlack] at hSrcBlack
    | piece cs k =>
        rw [contains_color_bb, hCell] at hSrcBlack
        cases cs <;> simp [Color.isBlack, Cell.isBlack] at hSrcBlack
        have hMust : pos.must_get_kind src = k := by simp [PositionAux.must_get_kind, hCell, Cell.kind?]
        have hBishNonEmp : ∀ {fk}, (fk = k ∨ k.promote = some fk) → (fk = .bishop ∨ fk = .proBishop) →
            (!((pos.bishopish &&& pos.black_bb).isEmpty)) = true := by
          intro fk hfk hbp
          have hkBP : PositionAux.isBishopishKind k = true := by
            rcases hfk with rfl | hpr
            · rcases hbp with rfl | rfl <;> rfl
            · cases k <;> simp [Kind.promote] at hpr <;> subst hpr <;>
                rcases hbp with h | h <;> cases h <;> rfl
          rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
          exact ⟨src, by simp [PositionAux.bishopish, hCell, Cell.kind?, hkBP, Cell.isBlack]⟩
        have hRookNonEmp : ∀ {fk}, (fk = k ∨ k.promote = some fk) → (fk = .rook ∨ fk = .proRook) →
            (!((pos.rookish &&& pos.black_bb).isEmpty)) = true := by
          intro fk hfk hrp
          have hkRP : PositionAux.isRookishKind k = true := by
            rcases hfk with rfl | hpr
            · rcases hrp with rfl | rfl <;> rfl
            · cases k <;> simp [Kind.promote] at hpr <;> subst hpr <;>
                rcases hrp with h | h <;> cases h <;> rfl
          rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
          exact ⟨src, by simp [PositionAux.rookish, hCell, Cell.kind?, hkRP, Cell.isBlack]⟩
        rw [hMust]
        have hUnp1 := wk_direct_reach_eq pos
          (wk_bishop := if !(pos.bishopish &&& pos.black_bb).isEmpty || pos.has_hand .black .bishop then bishop_reachable pos.occupied_bb pos.white_king_pos else BitBoard.EMPTY)
          (wk_rook := if !(pos.rookish &&& pos.black_bb).isEmpty || pos.has_hand .black .rook then rook_reachable pos.occupied_bb pos.white_king_pos else BitBoard.EMPTY)
          (fk := k)
          (fun hbp => by simp [hBishNonEmp (Or.inl rfl) hbp])
          (fun hrp => by simp [hRookNonEmp (Or.inl rfl) hrp])
        have hUnp2 := wk_direct_reach_eq pos
          (wk_bishop := if !(pos.bishopish &&& pos.black_bb).isEmpty then bishop_reachable pos.occupied_bb pos.white_king_pos else BitBoard.EMPTY)
          (wk_rook := if !(pos.rookish &&& pos.black_bb).isEmpty then rook_reachable pos.occupied_bb pos.white_king_pos else BitBoard.EMPTY)
          (fk := k)
          (fun hbp => by simp [hBishNonEmp (Or.inl rfl) hbp])
          (fun hrp => by simp [hRookNonEmp (Or.inl rfl) hrp])
        rw [hUnp1, hUnp2]
        congr 1
        cases hpr : k.promote with
        | none => rfl
        | some pk =>
            dsimp only
            have hProm1 := wk_direct_reach_eq pos
              (wk_bishop := if !(pos.bishopish &&& pos.black_bb).isEmpty || pos.has_hand .black .bishop then bishop_reachable pos.occupied_bb pos.white_king_pos else BitBoard.EMPTY)
              (wk_rook := if !(pos.rookish &&& pos.black_bb).isEmpty || pos.has_hand .black .rook then rook_reachable pos.occupied_bb pos.white_king_pos else BitBoard.EMPTY)
              (fk := pk)
              (fun hbp => by simp [hBishNonEmp (Or.inr hpr) hbp])
              (fun hrp => by simp [hRookNonEmp (Or.inr hpr) hrp])
            have hProm2 := wk_direct_reach_eq pos
              (wk_bishop := if !(pos.bishopish &&& pos.black_bb).isEmpty then bishop_reachable pos.occupied_bb pos.white_king_pos else BitBoard.EMPTY)
              (wk_rook := if !(pos.rookish &&& pos.black_bb).isEmpty then rook_reachable pos.occupied_bb pos.white_king_pos else BitBoard.EMPTY)
              (fk := pk)
              (fun hbp => by simp [hBishNonEmp (Or.inr hpr) hbp])
              (fun hrp => by simp [hRookNonEmp (Or.inr hpr) hrp])
            rw [hProm1, hProm2]
  · simp

theorem mem_gen_discovered_iff {pos : PositionAux} (_hValid : Spec.ValidBlackPos pos.spec)
    (hm : HintedMovement) :
    let bk := pos.black_king_pos
    let pbb := Generated.compute_pinned_bb pos .black .black
    hm ∈ Generated.gen_discovered pos bk pbb ↔ IsPureDiscoveredEmit pos hm := by
  intro bk pbb
  rw [gen_discovered_legacy_eq]
  unfold IsPureDiscoveredEmit emit_move
  dsimp only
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

theorem nodup_gen_discovered_core (pos : PositionAux)
    (bk : Option Square) (pbb : BitBoard) :
    ((Generated.gen_discovered pos bk pbb).map HintedMovement.core).Nodup := by
  rw [gen_discovered_legacy_eq]
  unfold emit_move
  dsimp only
  split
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

-- ============================================================================
-- 6. Master Decomposition of `gen_black_checks`
-- ============================================================================

theorem gen_black_checks_eq (pos : PositionAux) (hValid : Spec.ValidBlackPos pos.spec) :
    let bk := pos.black_king_pos
    let pbb := Generated.compute_pinned_bb pos .black .black
    Generated.gen_black_checks pos =
      Generated.gen_drops pos ++
      (Generated.gen_non_leap_direct pos bk pbb ++
       (Generated.gen_leap_direct pos bk pbb ++
        Generated.gen_discovered pos bk pbb)) := by
  unfold Generated.gen_black_checks
  dsimp only
  rw [gen_drops_with_masks_eq pos,
      gen_leap_direct_with_masks_eq pos,
      gen_discovered_with_masks_eq pos hValid]
  rfl

end Fmrs.Proofs
