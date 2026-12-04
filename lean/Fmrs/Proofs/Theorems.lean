import Fmrs.Proofs.Phases

namespace Fmrs.Proofs

/-!
# Main Correctness Theorems for Black Check Generation (`Theorems.lean`)

Establishes for every well-formed Black-to-move position (`Spec.ValidBlackPos`):
1. **Soundness (`gen_black_checks_sound`)**: Every emitted move has valid hints and is a legal check (`Spec.IsLegalCheck`).
2. **Completeness (`gen_black_checks_complete`)**: Every legal check in `Spec.IsLegalCheck` is emitted.
3. **No Duplicates (`gen_black_checks_nodup` & `gen_black_checks_hinted_nodup`)**: No move is emitted more than once (`List.Nodup`).
-/

private theorem non_king_kind_partition {k : Kind} (hne : k ≠ .king) :
    (PositionAux.isPawnSilverGoldishKind k = true ∧ isLeapDirectKind k = false) ∨
    (PositionAux.isPawnSilverGoldishKind k = false ∧ isLeapDirectKind k = true) := by
  cases k <;> simp [PositionAux.isPawnSilverGoldishKind, isLeapDirectKind] at hne ⊢

private theorem psg_and_leap_disjoint (k : Kind) :
    ¬(PositionAux.isPawnSilverGoldishKind k = true ∧ isLeapDirectKind k = true) := by
  cases k <;> decide

private theorem black_king_cannot_direct_check {pos : PositionAux}
    {src dst : Square} {promote : Bool} {fk : Kind}
    (hBase : IsBaseMove pos src .king dst promote fk) :
    Spec.attacks pos.spec.board .white fk pos.white_king_pos dst = false := by
  rcases hBase with ⟨_, _, _, hPromOrUnp, _, hKingSafe⟩
  have hfkEq : fk = .king := by
    rcases hPromOrUnp with ⟨_, rfl, _⟩ | ⟨_, hpr, _⟩
    · rfl
    · simp [Kind.promote] at hpr
  subst hfkEq
  cases hAtt : Spec.attacks pos.spec.board .white .king pos.white_king_pos dst
  · rfl
  · exfalso
    rw [attacks_non_line_eq_power _ .white .king rfl] at hAtt
    have hPowB : (king_power pos.white_king_pos).contains dst = true := by
      unfold king_power power at *
      rw [BitBoard.contains_buildFromPred] at hAtt ⊢
      exact hAtt
    have hPowSym := king_power_symm dst pos.white_king_pos
    rw [hPowB] at hPowSym
    have hSafeF := hKingSafe rfl
    unfold Generated.is_black_king_attacked_after_move at hSafeF
    simp [hPowSym] at hSafeF

private theorem final_kind_ne_king {k fk : Kind} {promote : Bool}
    (hkNe : k ≠ .king)
    (hPromOrUnp : (promote = false ∧ fk = k ∧ Spec.isBlackMovableDest dst k = true) ∨
                  (promote = true ∧ k.promote = some fk ∧
                   (Spec.isBlackPromotableSq src = true ∨ Spec.isBlackPromotableSq dst = true))) :
    fk ≠ .king := by
  rcases hPromOrUnp with ⟨_, rfl, _⟩ | ⟨_, hpr, _⟩
  · exact hkNe
  · cases k <;> simp [Kind.promote] at hpr <;> subst hpr <;> decide

private theorem isDropEmit_iff_isLegalCheck {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec)
    (dst : Square) (kind : Kind) :
    IsDropEmit pos (.drop dst kind) ↔ Spec.IsLegalCheck pos.spec (.drop dst kind) := by
  unfold IsDropEmit Spec.IsLegalCheck Spec.isLegalCheckB Spec.applyBlackMove
  constructor
  · rintro ⟨dst', kind', hinj, hHandKind, hHasHand, hEmpty, hNoNifu, hAttW⟩
    cases hinj
    have hMovable := reverse_attack_is_movable pos.spec.board kind pos.white_king_pos dst hAttW
    have hPawnCond : ((kind == .pawn) && Spec.colHasBlackPawn pos.spec.board dst.col) = false := by
      cases hk : (kind == .pawn)
      · simp
      · have hkeq : kind = .pawn := eq_of_beq hk
        subst hkeq
        cases hcp : Spec.colHasBlackPawn pos.spec.board dst.col
        · rfl
        · exfalso; exact hNoNifu ⟨rfl, hcp⟩
    dsimp only
    simp only [hHandKind, hHasHand, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      hEmpty, bne_self_eq_false, hMovable, hPawnCond, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨by rw [drop_checks_white_eq hValid dst kind hEmpty]; exact hAttW,
           drop_preserves_black_king_safe hValid dst kind hHandKind⟩
  · intro hLeg
    dsimp only at hLeg
    by_cases h1 : !kind.isHandKind || !pos.spec.blackHand kind
    · simp [h1] at hLeg
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hLeg
      have hHandKind : kind.isHandKind = true := by cases hc : kind.isHandKind <;> simp_all
      have hHasHand : pos.spec.blackHand kind = true := by cases hc : pos.spec.blackHand kind <;> simp_all
      by_cases h2 : pos.spec.board dst != .empty
      · simp [h2] at hLeg
      · have hEmpty : pos.spec.board dst = .empty := by
          cases hc : pos.spec.board dst <;> simp [hc] at h2 ⊢
        simp only [hEmpty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hLeg
        by_cases h3 : !Spec.isBlackMovableDest dst kind
        · simp [h3] at hLeg
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hLeg
          by_cases h4 : (kind == .pawn) && Spec.colHasBlackPawn pos.spec.board dst.col
          · simp [h4] at hLeg
          · simp only [h4, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hLeg
            rw [drop_checks_white_eq hValid dst kind hEmpty] at hLeg
            refine ⟨dst, kind, rfl, hHandKind, hHasHand, hEmpty, ?_, hLeg.1⟩
            rintro ⟨rfl, hcp⟩
            simp [hcp] at h4

private theorem isBaseMove_and_check_iff_isLegalCheck {pos : PositionAux}
    (hValid : Spec.ValidBlackPos pos.spec) (src dst : Square) (promote : Bool) :
    (∃ k fk,
      IsBaseMove pos src k dst promote fk ∧
      (Spec.attacks pos.spec.board .white fk pos.white_king_pos dst = true ∨
       (Spec.attacks pos.spec.board .white fk pos.white_king_pos dst = false ∧
        (Generated.compute_pinned_bb pos .white .black).contains src = true ∧
        (BitBoard.rayFrom pos.white_king_pos src).contains dst = false))) ↔
    Spec.IsLegalCheck pos.spec (.move src dst promote) := by
  unfold Spec.IsLegalCheck Spec.isLegalCheckB Spec.applyBlackMove
  constructor
  · rintro ⟨k, fk, hBase, hCheckDisj⟩
    rcases hBase with ⟨hSrc, hNotBS, hMoveB, hPromOrUnp, hPinOk, hKingSafe⟩
    have hDstCases : pos.spec.board dst = .empty ∨ ∃ kd, pos.spec.board dst = .piece .white kd := by
      have hnb := hNotBS
      rw [not_contains_color_bb_and_stone_black] at hnb
      cases hc : pos.spec.board dst with
      | empty => exact Or.inl rfl
      | stone => rw [hc] at hnb; contradiction
      | piece c kd =>
          cases c with
          | black => rw [hc] at hnb; contradiction
          | white => exact Or.inr ⟨kd, rfl⟩
    have hKindRel : fk = k ∨ k.promote = some fk := by
      rcases hPromOrUnp with ⟨_, rfl, _⟩ | ⟨_, hpr, _⟩
      · exact Or.inl rfl
      · exact Or.inr hpr
    have hWhiteCheck : Spec.isKingAttacked (moveBoard pos.spec.board src dst fk) .white = true := by
      have hiff := move_checks_white_iff hValid hSrc hKindRel hNotBS hMoveB
      dsimp only at hiff
      rw [hiff]
      rcases hCheckDisj with hD | ⟨_, hB, hR⟩
      · exact Or.inl hD
      · exact Or.inr ⟨hB, hR⟩
    have hBlackSafe : Spec.isKingAttacked (moveBoard pos.spec.board src dst fk) .black = false := by
      by_cases hk : k = .king
      · subst hk
        have hfkKing : fk = .king := by
          rcases hPromOrUnp with ⟨_, rfl, _⟩ | ⟨_, hpr, _⟩
          · rfl
          · simp [Kind.promote] at hpr
        subst hfkKing
        have hNe : src ≠ dst := by intro heq; subst heq; rw [attacks_irreflexive] at hMoveB; contradiction
        have hPreW := no_pre_attack_white_king hValid hSrc
        have hDstNeWk : dst ≠ pos.white_king_pos := by intro heq; subst heq; rw [hPreW] at hMoveB; contradiction
        have heqK := king_move_black_attacked_eq hValid hSrc hNe hDstNeWk
        dsimp only at heqK
        rw [← heqK]
        exact hKingSafe rfl
      · have hfkNe := final_kind_ne_king hk hPromOrUnp
        have hiffS := non_king_move_black_safe_iff hValid hSrc hk hfkNe hNotBS hMoveB
        dsimp only at hiffS
        exact hiffS.mpr hPinOk
    dsimp only
    rw [hSrc]
    have hGoalAfterDst : (if (!Spec.attacks pos.spec.board .black k src dst) then none
        else if promote then
          match k.promote with
          | some pk =>
              if Spec.isBlackPromotableSq src || Spec.isBlackPromotableSq dst then
                some (moveBoard pos.spec.board src dst pk)
              else none
          | none => none
        else if !Spec.isBlackMovableDest dst k then none
        else some (moveBoard pos.spec.board src dst k)) = some (moveBoard pos.spec.board src dst fk) := by
      simp only [hMoveB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rcases hPromOrUnp with ⟨rfl, rfl, hMov⟩ | ⟨rfl, hpr, hZone⟩
      · simp [hMov]
      · simp only [↓reduceIte, hpr]
        have hZoneB : (Spec.isBlackPromotableSq src || Spec.isBlackPromotableSq dst) = true := by
          rcases hZone with h1 | h2
          · simp [h1]
          · simp [h2]
        simp [hZoneB]
    rcases hDstCases with hDstC | ⟨kd, hDstC⟩
    · rw [hDstC]; dsimp only
      change (match (if (!Spec.attacks pos.spec.board .black k src dst) then none
          else if promote then
            match k.promote with
            | some pk =>
                if Spec.isBlackPromotableSq src || Spec.isBlackPromotableSq dst then
                  some (moveBoard pos.spec.board src dst pk)
                else none
            | none => none
          else if !Spec.isBlackMovableDest dst k then none
          else some (moveBoard pos.spec.board src dst k)) with
        | none => false
        | some board' => Spec.isKingAttacked board' .white && !Spec.isKingAttacked board' .black) = true
      rw [hGoalAfterDst]
      simp [hWhiteCheck, hBlackSafe]
    · rw [hDstC]; dsimp only
      change (match (if (!Spec.attacks pos.spec.board .black k src dst) then none
          else if promote then
            match k.promote with
            | some pk =>
                if Spec.isBlackPromotableSq src || Spec.isBlackPromotableSq dst then
                  some (moveBoard pos.spec.board src dst pk)
                else none
            | none => none
          else if !Spec.isBlackMovableDest dst k then none
          else some (moveBoard pos.spec.board src dst k)) with
        | none => false
        | some board' => Spec.isKingAttacked board' .white && !Spec.isKingAttacked board' .black) = true
      rw [hGoalAfterDst]
      simp [hWhiteCheck, hBlackSafe]
  · intro hLeg
    dsimp only at hLeg
    cases hSrc : pos.spec.board src with
    | empty => simp [hSrc] at hLeg
    | stone => simp [hSrc] at hLeg
    | piece cs k =>
        cases cs with
        | white => simp [hSrc] at hLeg
        | black =>
            rw [hSrc] at hLeg
            dsimp only at hLeg
            have hNotBS : (!(pos.color_bb_and_stone .black).contains dst) = true := by
              rw [not_contains_color_bb_and_stone_black]
              cases hc : pos.spec.board dst with
              | empty => rfl
              | stone => simp [hc] at hLeg
              | piece cd kd =>
                  cases cd with
                  | black => simp [hc] at hLeg
                  | white => rfl
            have hLegAfterDst : (match (if (!Spec.attacks pos.spec.board .black k src dst) then none
                else if promote then
                  match k.promote with
                  | some pk =>
                      if Spec.isBlackPromotableSq src || Spec.isBlackPromotableSq dst then
                        some (moveBoard pos.spec.board src dst pk)
                      else none
                  | none => none
                else if !Spec.isBlackMovableDest dst k then none
                else some (moveBoard pos.spec.board src dst k)) with
              | none => false
              | some board' => Spec.isKingAttacked board' .white && !Spec.isKingAttacked board' .black) = true := by
              cases hc : pos.spec.board dst with
              | empty => rw [hc] at hLeg; exact hLeg
              | stone => simp [hc] at hLeg
              | piece cd kd =>
                  cases cd with
                  | black => simp [hc] at hLeg
                  | white => rw [hc] at hLeg; exact hLeg
            clear hLeg
            rename_i _
            have hLeg := hLegAfterDst
            clear hLegAfterDst
            by_cases hMoveB : Spec.attacks pos.spec.board .black k src dst
            · simp only [hMoveB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLeg
              cases promote with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hLeg
                  by_cases hMov : Spec.isBlackMovableDest dst k
                  · simp only [hMov, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hLeg
                    change Spec.isKingAttacked (moveBoard pos.spec.board src dst k) .white = true ∧
                           Spec.isKingAttacked (moveBoard pos.spec.board src dst k) .black = false at hLeg
                    rcases hLeg with ⟨hWhiteC, hBlackS⟩
                    have hPinAndKing :
                        (Generated.restrict_by_pin pos.black_king_pos
                          (Generated.compute_pinned_bb pos .black .black) src BitBoard.FULL).contains dst = true ∧
                        (k = .king → Generated.is_black_king_attacked_after_move pos src dst = false) := by
                      by_cases hk : k = .king
                      · subst hk
                        have hBkSome : pos.black_king_pos = some src :=
                          (black_king_pos_some_iff hValid src).mpr hSrc
                        have hNotPinned := king_not_in_own_pinned_bb pos hBkSome
                        have hNe : src ≠ dst := by intro heq; subst heq; rw [attacks_irreflexive] at hMoveB; contradiction
                        have hPreW := no_pre_attack_white_king hValid hSrc
                        have hDstNeWk : dst ≠ pos.white_king_pos := by intro heq; subst heq; rw [hPreW] at hMoveB; contradiction
                        refine ⟨by unfold Generated.restrict_by_pin; simp [hNotPinned], ?_⟩
                        intro _
                        have heqK := king_move_black_attacked_eq hValid hSrc hNe hDstNeWk
                        dsimp only at heqK
                        rw [heqK]
                        exact hBlackS
                      · have hiffS := non_king_move_black_safe_iff hValid hSrc hk hk hNotBS hMoveB
                        dsimp only at hiffS
                        exact ⟨hiffS.mp hBlackS, fun hK => absurd hK hk⟩
                    have hiffW := move_checks_white_iff hValid hSrc (Or.inl rfl) hNotBS hMoveB
                    dsimp only at hiffW
                    rw [hiffW] at hWhiteC
                    refine ⟨k, k, ⟨hSrc, hNotBS, hMoveB, Or.inl ⟨rfl, rfl, hMov⟩, hPinAndKing.1, hPinAndKing.2⟩, ?_⟩
                    by_cases hDir : Spec.attacks pos.spec.board .white k pos.white_king_pos dst
                    · exact Or.inl hDir
                    · rcases hWhiteC with hD | ⟨hB, hR⟩
                      · exact Or.inl hD
                      · have hDirF : Spec.attacks pos.spec.board .white k pos.white_king_pos dst = false :=
                          Bool.eq_false_iff.mpr hDir
                        exact Or.inr ⟨hDirF, hB, hR⟩
                  · simp [hMov] at hLeg
              | true =>
                  simp only [↓reduceIte] at hLeg
                  cases hpr : k.promote with
                  | none => simp [hpr] at hLeg
                  | some fk =>
                      simp only [hpr] at hLeg
                      by_cases hZoneB : Spec.isBlackPromotableSq src || Spec.isBlackPromotableSq dst
                      · simp only [hZoneB, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hLeg
                        change Spec.isKingAttacked (moveBoard pos.spec.board src dst fk) .white = true ∧
                               Spec.isKingAttacked (moveBoard pos.spec.board src dst fk) .black = false at hLeg
                        rcases hLeg with ⟨hWhiteC, hBlackS⟩
                        have hkNe : k ≠ .king := by intro heq; subst heq; simp [Kind.promote] at hpr
                        have hZoneOr : Spec.isBlackPromotableSq src = true ∨ Spec.isBlackPromotableSq dst = true := by
                          simpa [Bool.or_eq_true] using hZoneB
                        have hfkNe := final_kind_ne_king hkNe (Or.inr ⟨rfl, hpr, hZoneOr⟩)
                        have hiffS := non_king_move_black_safe_iff hValid hSrc hkNe hfkNe hNotBS hMoveB
                        dsimp only at hiffS
                        have hPinOk := hiffS.mp hBlackS
                        have hiffW := move_checks_white_iff hValid hSrc (Or.inr hpr) hNotBS hMoveB
                        dsimp only at hiffW
                        rw [hiffW] at hWhiteC
                        refine ⟨k, fk, ⟨hSrc, hNotBS, hMoveB, Or.inr ⟨rfl, hpr, hZoneOr⟩, hPinOk,
                                fun hK => absurd hK hkNe⟩, ?_⟩
                        by_cases hDir : Spec.attacks pos.spec.board .white fk pos.white_king_pos dst
                        · exact Or.inl hDir
                        · rcases hWhiteC with hD | ⟨hB, hR⟩
                          · exact Or.inl hD
                          · exact Or.inr ⟨Bool.eq_false_iff.mpr hDir, hB, hR⟩
                      · simp [hZoneB] at hLeg
            · simp [hMoveB] at hLeg

/-- Master Equivalence: membership in `Generated.gen_black_checks pos` iff one of the 4 disjoint phase predicates holds. -/
theorem mem_gen_black_checks_iff {pos : PositionAux} (hValid : Spec.ValidBlackPos pos.spec)
    (hm : HintedMovement) :
    hm ∈ Generated.gen_black_checks pos ↔
      (IsDropEmit pos hm ∨
       IsNonLeapDirectEmit pos hm ∨
       IsLeapDirectEmit pos hm ∨
       IsPureDiscoveredEmit pos hm) := by
  unfold Generated.gen_black_checks
  dsimp only
  simp only [List.mem_append, mem_gen_drops_iff, mem_gen_non_leap_direct_iff hValid,
    mem_gen_leap_direct_iff, mem_gen_discovered_iff hValid]

/-- **Main Theorem 1 (Soundness & Hint Validity)**:
    Every hinted move emitted by `Generated.gen_black_checks` has accurate kind/capture
    hints and its core `Movement` is a legal check according to `Spec.IsLegalCheck`. -/
theorem gen_black_checks_sound (pos : PositionAux) (hValid : Spec.ValidBlackPos pos.spec) :
    ∀ hm ∈ Generated.gen_black_checks pos,
      Spec.ValidHints pos.spec hm ∧ Spec.IsLegalCheck pos.spec hm.core := by
  intro hm hMem
  rw [mem_gen_black_checks_iff hValid] at hMem
  rcases hMem with hDrop | hNonLeap | hLeap | hDisc
  · have hCopy := hDrop
    rcases hDrop with ⟨dst, kind, rfl, _⟩
    exact ⟨trivial, (isDropEmit_iff_isLegalCheck hValid dst kind).mp hCopy⟩
  · rcases hNonLeap with ⟨src, k, dst, pr, fk, rfl, _, hBase, hDir⟩
    refine ⟨⟨hBase.1, rfl⟩, ?_⟩
    exact (isBaseMove_and_check_iff_isLegalCheck hValid src dst pr).mp ⟨k, fk, hBase, Or.inl hDir⟩
  · rcases hLeap with ⟨src, k, dst, pr, fk, rfl, _, hBase, hDir⟩
    refine ⟨⟨hBase.1, rfl⟩, ?_⟩
    exact (isBaseMove_and_check_iff_isLegalCheck hValid src dst pr).mp ⟨k, fk, hBase, Or.inl hDir⟩
  · rcases hDisc with ⟨src, k, dst, pr, fk, rfl, hBase, hNotDir, hBlk, hNotRay⟩
    refine ⟨⟨hBase.1, rfl⟩, ?_⟩
    exact (isBaseMove_and_check_iff_isLegalCheck hValid src dst pr).mp
      ⟨k, fk, hBase, Or.inr ⟨hNotDir, hBlk, hNotRay⟩⟩

/-- **Main Theorem 2 (Completeness)**:
    Every `m : Movement` satisfying `Spec.IsLegalCheck` is emitted by `Generated.gen_black_checks`. -/
theorem gen_black_checks_complete (pos : PositionAux) (hValid : Spec.ValidBlackPos pos.spec) :
    ∀ m : Movement,
      Spec.IsLegalCheck pos.spec m →
        m ∈ (Generated.gen_black_checks pos).map HintedMovement.core := by
  intro m hLeg
  cases m with
  | drop dst kind =>
      have hDrop := (isDropEmit_iff_isLegalCheck hValid dst kind).mpr hLeg
      rw [List.mem_map]
      refine ⟨.drop dst kind, ?_, rfl⟩
      rw [mem_gen_black_checks_iff hValid]
      exact Or.inl hDrop
  | move src dst promote =>
      rcases (isBaseMove_and_check_iff_isLegalCheck hValid src dst promote).mpr hLeg with
        ⟨k, fk, hBase, hDir | ⟨hNotDir, hBlk, hNotRay⟩⟩
      · -- Direct check: `k` cannot be `.king`!
        have hkNeKing : k ≠ .king := by
          intro rfl
          have hf := black_king_cannot_direct_check hBase
          rw [hDir] at hf; contradiction
        rw [List.mem_map]
        refine ⟨.move src k dst promote (pos.get_kind dst), ?_, rfl⟩
        rw [mem_gen_black_checks_iff hValid]
        rcases non_king_kind_partition hkNeKing with ⟨hPSG, _⟩ | ⟨_, hLeap⟩
        · exact Or.inr (Or.inl ⟨src, k, dst, promote, fk, rfl, hPSG, hBase, hDir⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨src, k, dst, promote, fk, rfl, hLeap, hBase, hDir⟩))
      · -- Pure discovered check
        rw [List.mem_map]
        refine ⟨.move src k dst promote (pos.get_kind dst), ?_, rfl⟩
        rw [mem_gen_black_checks_iff hValid]
        exact Or.inr (Or.inr (Or.inr ⟨src, k, dst, promote, fk, rfl, hBase, hNotDir, hBlk, hNotRay⟩))

/-- **Main Theorem 3 (No Duplicates on `Movement`)**:
    `Generated.gen_black_checks` never emits two moves with the same `Movement` identity. -/
theorem gen_black_checks_nodup (pos : PositionAux) (hValid : Spec.ValidBlackPos pos.spec) :
    ((Generated.gen_black_checks pos).map HintedMovement.core).Nodup := by
  unfold Generated.gen_black_checks
  dsimp only
  rw [List.map_append, List.map_append, List.map_append]
  let bk := pos.black_king_pos
  let pbb := Generated.compute_pinned_bb pos .black .black
  -- Helper: extract final kind uniqueness from `(src, promote)` on `pos`
  have fkUniq : ∀ {src dst : Square} {k1 k2 fk1 fk2 : Kind} {pr : Bool},
      IsBaseMove pos src k1 dst pr fk1 →
      IsBaseMove pos src k2 dst pr fk2 →
      k1 = k2 ∧ fk1 = fk2 := by
    intro src dst k1 k2 fk1 fk2 pr hb1 hb2
    have hkEq : k1 = k2 := by
      have h1 := hb1.1; have h2 := hb2.1
      rw [h1] at h2; cases h2; rfl
    subst hkEq
    refine ⟨rfl, ?_⟩
    rcases hb1.2.2.2.1 with ⟨hpr1, rfl, _⟩ | ⟨hpr1, hp1, _⟩ <;>
    rcases hb2.2.2.2.1 with ⟨hpr2, rfl, _⟩ | ⟨hpr2, hp2, _⟩
    · rfl
    · rw [hpr1] at hpr2; contradiction
    · rw [hpr1] at hpr2; contradiction
    · rw [hp1] at hp2; exact Option.some.inj hp2
  apply nodup_append_disjoint (nodup_gen_drops_core pos)
  · apply nodup_append_disjoint (nodup_gen_non_leap_direct_core pos bk pbb)
    · apply nodup_append_disjoint (nodup_gen_leap_direct_core pos bk pbb)
        (nodup_gen_discovered_core pos bk pbb)
      -- Disjoint: `gen_leap_direct` vs `gen_discovered`
      intro z hzLeap hzDisc
      rw [List.mem_map] at hzLeap hzDisc
      rcases hzLeap with ⟨hm1, hm1In, rfl⟩
      rcases hzDisc with ⟨hm2, hm2In, heq⟩
      simp only [bk, pbb, mem_gen_leap_direct_iff] at hm1In
      simp only [bk, pbb, mem_gen_discovered_iff hValid] at hm2In
      rcases hm1In with ⟨s1, k1, d1, p1, fk1, rfl, _, hb1, hDir⟩
      rcases hm2In with ⟨s2, k2, d2, p2, fk2, rfl, hb2, hNotDir, _, _⟩
      simp [HintedMovement.core] at heq
      rcases heq with ⟨rfl, rfl, rfl⟩
      have ⟨_, hfk⟩ := fkUniq hb1 hb2
      subst hfk
      rw [hDir] at hNotDir; contradiction
    · -- Disjoint: `gen_non_leap_direct` vs (`gen_leap_direct` ++ `gen_discovered`)
      intro z hzNL hzRest
      rw [List.mem_map] at hzNL
      rcases hzNL with ⟨hm1, hm1In, rfl⟩
      simp only [bk, pbb, mem_gen_non_leap_direct_iff hValid] at hm1In
      rcases hm1In with ⟨s1, k1, d1, p1, fk1, rfl, hPSG, hb1, hDir⟩
      rw [List.mem_append] at hzRest
      rcases hzRest with hzLeap | hzDisc
      · rw [List.mem_map] at hzLeap
        rcases hzLeap with ⟨hm2, hm2In, heq⟩
        simp only [mem_gen_leap_direct_iff] at hm2In
        rcases hm2In with ⟨s2, k2, d2, p2, fk2, rfl, hLeap, hb2, _⟩
        simp [HintedMovement.core] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        have ⟨hk, _⟩ := fkUniq hb1 hb2
        subst hk
        exact psg_and_leap_disjoint k1 ⟨hPSG, hLeap⟩
      · rw [List.mem_map] at hzDisc
        rcases hzDisc with ⟨hm2, hm2In, heq⟩
        simp only [mem_gen_discovered_iff hValid] at hm2In
        rcases hm2In with ⟨s2, k2, d2, p2, fk2, rfl, hb2, hNotDir, _, _⟩
        simp [HintedMovement.core] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        have ⟨_, hfk⟩ := fkUniq hb1 hb2
        subst hfk
        rw [hDir] at hNotDir; contradiction
  · -- Disjoint: `gen_drops` vs all board moves
    intro z hzDrop hzMoves
    rw [List.mem_map] at hzDrop
    rcases hzDrop with ⟨hm1, hm1In, rfl⟩
    rw [mem_gen_drops_iff] at hm1In
    rcases hm1In with ⟨dst, kind, rfl, _⟩
    simp only [List.mem_append, List.mem_map] at hzMoves
    rcases hzMoves with ⟨hm2, hm2In, heq⟩ | ⟨hm2, hm2In, heq⟩ | ⟨hm2, hm2In, heq⟩
    · simp only [mem_gen_non_leap_direct_iff hValid] at hm2In
      rcases hm2In with ⟨_, _, _, _, _, rfl, _⟩; cases heq
    · simp only [mem_gen_leap_direct_iff] at hm2In
      rcases hm2In with ⟨_, _, _, _, _, rfl, _⟩; cases heq
    · simp only [mem_gen_discovered_iff hValid] at hm2In
      rcases hm2In with ⟨_, _, _, _, _, rfl, _⟩; cases heq

/-- Corollary: the hinted list itself has no duplicates (`List.Nodup`). -/
theorem gen_black_checks_hinted_nodup (pos : PositionAux) (hValid : Spec.ValidBlackPos pos.spec) :
    (Generated.gen_black_checks pos).Nodup :=
  nodup_of_nodup_map HintedMovement.core (gen_black_checks_nodup pos hValid)

/-- info: 'Fmrs.Proofs.gen_black_checks_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gen_black_checks_sound

/-- info: 'Fmrs.Proofs.gen_black_checks_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gen_black_checks_complete

/-- info: 'Fmrs.Proofs.gen_black_checks_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gen_black_checks_nodup

/-- info: 'Fmrs.Proofs.gen_black_checks_hinted_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gen_black_checks_hinted_nodup

end Fmrs.Proofs
