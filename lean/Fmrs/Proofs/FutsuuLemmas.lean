import Fmrs.FutsuuSpec
import Fmrs.Generated.FutsuuKernel
import Fmrs.Proofs.EvasionTheorems

namespace Fmrs.Proofs

open Fmrs.FutsuuSpec

/-!
# Foundational Lemmas for Ordinary Tsume Verification (`FutsuuLemmas.lean`)

Establishes:
1. Total piece conservation (`SameTotalPieces`) and well-formedness preservation across
   `applyBlackFutsuuCheck` and `applyWhiteFutsuuEvasion`.
2. Full-position uniqueness from `(board, blackHand, turn)` under `SameTotalPieces`.
3. Hand-independence of board moves and monotonicity of drops.
4. Board-only invariance of `打ち歩詰め` (`uchifuzume_board_only`) and exact equivalence
   between `Generated.is_pawn_drop_uchifuzume` and `FutsuuSpec.isUchifuzumeB`.
5. Soundness, completeness, and `Nodup` of `Generated.gen_raw_black_checks` filtered by
   `Generated.accept_futsuu_check_drop` wrt `FutsuuSpec.IsLegalFutsuuCheck`.
6. Checkmate leaf equivalence (`is_checkmate_pos_iff`) and drop-check completeness
   (`can_drop_check_kind_complete`).
7. Two-sided hand monotonicity (`mate_two_sided_monotone`) for `IsMateOr` and `IsMateAnd`.
-/

-- ============================================================================
-- 1. Point-Update Counting & `SameTotalPieces` Conservation
-- ============================================================================

private def cellMatchesBase (c : Cell) (k : Kind) : Bool :=
  match c with
  | .piece _ pk => pk.maybe_unpromote == k
  | _ => false

private theorem boardBaseCount_eq_filter (board : Square → Cell) (k : Kind) :
    boardBaseCount board k =
      (Square.allSquares.filter (fun sq => cellMatchesBase (board sq) k)).length := rfl

private theorem filter_length_point_upd {l : List Square} (hNodup : l.Nodup)
    {dst : Square} (hMem : dst ∈ l) (f : Cell → Bool) (b : Square → Cell) (cNew : Cell) :
    (l.filter (fun s => f (if s == dst then cNew else b s))).length +
      (if f (b dst) then 1 else 0) =
    (l.filter (fun s => f (b s))).length +
      (if f cNew then 1 else 0) := by
  induction l with
  | nil => cases hMem
  | cons hd tl ih =>
      rcases List.nodup_cons.mp hNodup with ⟨hNotMem, hNodupTl⟩
      rcases List.mem_cons.mp hMem with hEq | hMemTl
      · subst hEq
        have hCongr : tl.filter (fun s => f (if s == dst then cNew else b s)) =
            tl.filter (fun s => f (b s)) := by
          apply List.filter_congr
          intro s hs
          have hne : s ≠ dst := fun heq => hNotMem (heq ▸ hs)
          simp [beq_false_of_ne hne]
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte]
        rw [hCongr]
        cases f cNew <;> cases f (b dst) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      · have hne : hd ≠ dst := fun heq => hNotMem (heq ▸ hMemTl)
        have hstep := ih hNodupTl hMemTl
        simp only [List.filter_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        cases f (b hd) <;>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem boardBaseCount_upd (b : Square → Cell) (dst : Square) (cNew : Cell) (k : Kind) :
    boardBaseCount (fun s => if s == dst then cNew else b s) k +
      (if cellMatchesBase (b dst) k then 1 else 0) =
    boardBaseCount b k +
      (if cellMatchesBase cNew k then 1 else 0) :=
  filter_length_point_upd Square.nodup_allSquares (Square.mem_allSquares dst)
    (fun c => cellMatchesBase c k) b cNew

private theorem maybe_unpromote_of_promote {k pk : Kind} (h : k.promote = some pk) :
    pk.maybe_unpromote = k.maybe_unpromote := by
  cases k <;> simp [Kind.promote] at h <;> subst h <;> rfl

private theorem boardBaseCount_moveTurnBoard (b : Square → Cell) (turn : Color)
    {src dst : Square} (hNe : src ≠ dst) {sk fk : Kind}
    (hSrc : b src = .piece turn sk)
    (hRel : fk = sk ∨ sk.promote = some fk) (k : Kind) :
    boardBaseCount (moveTurnBoard b turn src dst fk) k +
      (if cellMatchesBase (b dst) k then 1 else 0) =
    boardBaseCount b k := by
  let b1 : Square → Cell := fun s => if s == src then .empty else b s
  have hEqMove : moveTurnBoard b turn src dst fk =
      (fun s => if s == dst then .piece turn fk else b1 s) := rfl
  have h1 := boardBaseCount_upd b src .empty k
  change boardBaseCount b1 k + (if cellMatchesBase (b src) k then 1 else 0) =
    boardBaseCount b k + (if cellMatchesBase .empty k then 1 else 0) at h1
  have h2 := boardBaseCount_upd b1 dst (.piece turn fk) k
  have hb1Dst : b1 dst = b dst := by
    dsimp only [b1]
    rw [beq_false_of_ne hNe.symm]
    rfl
  rw [hb1Dst] at h2
  have hBaseEq : fk.maybe_unpromote = sk.maybe_unpromote := by
    rcases hRel with rfl | hpr
    · rfl
    · exact maybe_unpromote_of_promote hpr
  have hMatchEq : cellMatchesBase (.piece turn fk) k = cellMatchesBase (b src) k := by
    simp [cellMatchesBase, hSrc, hBaseEq]
  have hEmptyMatch : cellMatchesBase .empty k = false := rfl
  rw [hEqMove]
  rw [hEmptyMatch] at h1
  rw [hMatchEq] at h2
  cases hc1 : cellMatchesBase (b src) k <;> cases hc2 : cellMatchesBase (b dst) k <;>
    simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;> omega

theorem unpack_applyTurnMove_move (sp : Spec.SpecPos) (src dst : Square) (pr : Bool)
    (board' : Square → Cell) (hApp : Spec.applyTurnMove sp (.move src dst pr) = some board') :
    ∃ sk fk,
      sp.board src = .piece sp.turn sk ∧
      (match sp.board dst with
       | .empty => true
       | .piece cd _ => cd == sp.turn.opposite
       | .stone => false) = true ∧
      Spec.attacks sp.board sp.turn sk src dst = true ∧
      (sk = fk ∨ sk.promote = some fk) ∧
      board' = moveTurnBoard sp.board sp.turn src dst fk := by
  unfold Spec.applyTurnMove at hApp
  dsimp only at hApp
  cases hSrc : sp.board src with
  | empty => simp [hSrc] at hApp
  | stone => simp [hSrc] at hApp
  | piece cs sk =>
      rw [hSrc] at hApp
      dsimp only at hApp
      cases hcs : cs != sp.turn with
      | true => rw [hcs] at hApp; simp at hApp
      | false =>
          simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hApp
          have hcsEq : cs = sp.turn := eq_of_beq (by simpa [bne] using hcs)
          subst hcsEq
          have hDstOk : (match sp.board dst with
              | .empty => true
              | .piece cd _ => cd == sp.turn.opposite
              | .stone => false) = true := by
            cases hd : sp.board dst with
            | empty => rfl
            | stone => simp [hd] at hApp
            | piece cd kd =>
                cases hcd : (cd == sp.turn.opposite) with
                | true => exact hcd
                | false => simp [hd, hcd] at hApp
          have hElimDst : ∃ u : Unit,
              u = () ∧
              (if !Spec.attacks sp.board sp.turn sk src dst then none
               else if pr then
                 match sk.promote with
                 | some pk =>
                   if Spec.isPromotableSq sp.turn src || Spec.isPromotableSq sp.turn dst then
                     some (moveTurnBoard sp.board sp.turn src dst pk)
                   else none
                 | none => none
               else
                 if !Spec.isMovableDest sp.turn dst sk then none
                 else some (moveTurnBoard sp.board sp.turn src dst sk)) = some board' := by
            refine ⟨(), rfl, ?_⟩
            unfold moveTurnBoard
            cases hd : sp.board dst with
            | empty =>
                simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hApp
                exact hApp
            | stone => simp [hd] at hDstOk
            | piece cd kd =>
                have hcd : (cd == sp.turn.opposite) = true := by simpa [hd] using hDstOk
                simp only [hd, hcd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hApp
                exact hApp
          rcases hElimDst with ⟨_, _, hAppStep⟩
          cases hAtt : Spec.attacks sp.board sp.turn sk src dst with
          | false => rw [hAtt] at hAppStep; simp at hAppStep
          | true =>
              rw [hAtt] at hAppStep
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAppStep
              cases pr with
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hAppStep
                  cases hMov : Spec.isMovableDest sp.turn dst sk with
                  | false => rw [hMov] at hAppStep; simp at hAppStep
                  | true =>
                      rw [hMov] at hAppStep
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hAppStep
                      exact ⟨sk, sk, rfl, hDstOk, hAtt, Or.inl rfl, hAppStep.symm⟩
              | true =>
                  simp only [↓reduceIte] at hAppStep
                  cases hpr : sk.promote with
                  | none => rw [hpr] at hAppStep; simp at hAppStep
                  | some pk =>
                      rw [hpr] at hAppStep
                      dsimp only at hAppStep
                      cases hZ : (Spec.isPromotableSq sp.turn src || Spec.isPromotableSq sp.turn dst) with
                      | false => rw [hZ] at hAppStep; simp at hAppStep
                      | true =>
                          rw [hZ] at hAppStep
                          simp only [↓reduceIte, Option.some.injEq] at hAppStep
                          exact ⟨sk, pk, rfl, hDstOk, hAtt, Or.inr hpr, hAppStep.symm⟩

-- ============================================================================
-- 2. Unpacking `applyBlackFutsuuCheck` & `applyWhiteFutsuuEvasion` + Preservation
-- ============================================================================

theorem validAnyBlackPos_of_futsuu {p : FutsuuPos} (hValid : ValidFutsuuBlackPos p) :
    ValidAnyBlackPos p.toSpecPos := {
  turnIsBlack := hValid.turnIsBlack
  whiteKingExists := hValid.whiteKingExists
  blackKingUnique := hValid.blackKingUnique
  handValid := p.toSpecPos_handValid
  whiteNotInCheck := hValid.whiteNotInCheck
}

theorem applyBlackFutsuuCheck_preserve {p q : FutsuuPos} {m : Movement}
    (hValid : ValidFutsuuBlackPos p)
    (hStep : applyBlackFutsuuCheck p m = some q) :
    ValidFutsuuWhitePos q ∧ SameTotalPieces p q := by
  unfold applyBlackFutsuuCheck at hStep
  cases hCond : isLegalFutsuuCheckB p m with
  | false => rw [hCond] at hStep; simp at hStep
  | true =>
      simp only [hCond, ↓reduceIte] at hStep
      unfold isLegalFutsuuCheckB Spec.isLegalCheckB at hCond
      cases hApp : Spec.applyBlackMove p.toSpecPos m with
      | none => simp [hApp] at hCond
      | some board' =>
          rw [hApp] at hStep hCond
          simp only [Bool.and_eq_true, Bool.not_eq_true', Option.some.injEq] at hCond hStep
          rcases hCond with ⟨⟨_, hWChk, hBSafe⟩, _⟩
          rcases hValid.whiteKingExists with ⟨wk, hwkAt, hwkUniq⟩
          cases m with
          | drop dst dk =>
              unfold Spec.applyBlackMove at hApp
              dsimp only [FutsuuPos.toSpecPos] at hApp
              by_cases hd1 : !dk.isHandKind || !decide (p.blackHand.kindCount dk > 0)
              · simp [hd1] at hApp
              · simp only [hd1, Bool.false_eq_true, ↓reduceIte] at hApp
                have hHandK : dk.isHandKind = true := by cases hc : dk.isHandKind <;> simp_all
                have hHasCnt : p.blackHand.kindCount dk > 0 := by
                  cases hc : decide (p.blackHand.kindCount dk > 0) <;> simp_all
                by_cases hd2 : p.board dst != .empty
                · simp [hd2] at hApp
                · have hEmpty : p.board dst = .empty := by
                    cases hc : p.board dst <;> simp [hc] at hd2 ⊢
                  simp only [hEmpty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hApp
                  by_cases hd3 : !Spec.isBlackMovableDest dst dk
                  · simp [hd3] at hApp
                  · simp only [hd3, Bool.false_eq_true, ↓reduceIte] at hApp
                    by_cases hd4 : (dk == .pawn) && Spec.colHasBlackPawn p.board dst.col
                    · simp [hd4] at hApp
                    · simp only [hd4, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hApp
                      subst hApp
                      unfold updateHandsOnMove at hStep
                      simp only [Color.isBlack, ↓reduceIte] at hStep
                      subst hStep
                      have hwkNeDst : wk ≠ dst := by intro heq; rw [heq, hEmpty] at hwkAt; cases hwkAt
                      have hdkNeKing : dk ≠ .king := by intro rfl; simp [Kind.isHandKind] at hHandK
                      refine ⟨?_, ?_⟩
                      · refine {
                          turnIsWhite := rfl
                          whiteKingExists := ⟨wk, by simp [hwkNeDst, hwkAt], fun sq hsq => by
                            by_cases hsd : sq == dst
                            · simp [hsd] at hsq
                            · simp [hsd] at hsq; exact hwkUniq sq hsq⟩
                          blackKingUnique := fun s1 s2 h1 h2 => by
                            by_cases hd1s : s1 == dst
                            · simp [hd1s, hdkNeKing] at h1
                            · by_cases hd2s : s2 == dst
                              · simp [hd2s, hdkNeKing] at h2
                              · simp [hd1s] at h1; simp [hd2s] at h2
                                exact hValid.blackKingUnique s1 s2 h1 h2
                          whiteInCheck := hWChk
                          blackNotInCheck := hBSafe
                        }
                      · intro k hk
                        unfold totalKindCount
                        dsimp only
                        have hUpd := boardBaseCount_upd p.board dst (.piece .black dk) k
                        have hEmpM : cellMatchesBase (p.board dst) k = false := by
                          simp [cellMatchesBase, hEmpty]
                        simp only [hEmpM, Bool.false_eq_true, ↓reduceIte] at hUpd
                        have hNewM : cellMatchesBase (.piece .black dk) k = (k == dk) := by
                          unfold cellMatchesBase
                          dsimp only
                          rw [Kind.maybe_unpromote_of_isHandKind hHandK]
                          cases dk <;> cases k <;> rfl
                        rw [hNewM] at hUpd
                        rw [MKey.kindCount_decKind]
                        cases hkeq : (k == dk) with
                        | true =>
                            have hkEq : k = dk := eq_of_beq hkeq
                            subst hkEq
                            simp only [beq_self_eq_true, hHandK, and_self, ↓reduceIte] at hUpd ⊢
                            omega
                        | false =>
                            simp only [hkeq, Bool.false_eq_true, false_and, ↓reduceIte] at hUpd ⊢
                            omega
          | move src dst pr =>
              rcases unpack_applyTurnMove_move p.toSpecPos src dst pr board'
                (by rw [applyTurnMove_black_eq_applyBlackMove p.toSpecPos hValid.turnIsBlack]; exact hApp) with
                ⟨sk, fk, hSrc, hDstOk, hAtt, hRelSym, hBoardEq⟩
              dsimp only [FutsuuPos.toSpecPos] at hSrc hDstOk hAtt hBoardEq
              rw [hValid.turnIsBlack] at hSrc hDstOk hAtt hBoardEq
              dsimp only [Color.opposite] at hDstOk
              have hNe : src ≠ dst := by
                intro heq; subst src; rw [attacks_irreflexive] at hAtt; contradiction
              have hPreNoWk : Spec.attacks p.board .black sk src wk = false := by
                cases ha : Spec.attacks p.board .black sk src wk
                · rfl
                · exfalso
                  have hInChk : Spec.isKingAttacked p.board .white = true := by
                    unfold Spec.isKingAttacked
                    rw [List.any_eq_true]
                    refine ⟨wk, Square.mem_allSquares wk, ?_⟩
                    rw [Bool.and_eq_true, beq_iff_eq]
                    refine ⟨hwkAt, ?_⟩
                    unfold Spec.isSquareAttackedBy
                    rw [List.any_eq_true]
                    exact ⟨src, Square.mem_allSquares src, by simp [hSrc, Color.opposite, ha]⟩
                  rw [hValid.whiteNotInCheck] at hInChk; contradiction
              have hDstNeWk : dst ≠ wk := by
                intro heq; subst dst; rw [hPreNoWk] at hAtt; contradiction
              have hSrcNeWk : src ≠ wk := by
                intro heq; rw [heq, hwkAt] at hSrc; cases hSrc
              have hRel : fk = sk ∨ sk.promote = some fk := by
                rcases hRelSym with rfl | hpr
                · exact Or.inl rfl
                · exact Or.inr hpr
              subst hBoardEq
              unfold updateHandsOnMove at hStep
              simp only [Color.isBlack, ↓reduceIte] at hStep
              subst hStep
              refine ⟨?_, ?_⟩
              · refine {
                  turnIsWhite := rfl
                  whiteKingExists := ⟨wk, by
                    unfold moveTurnBoard
                    simp [beq_false_of_ne hDstNeWk.symm, beq_false_of_ne hSrcNeWk.symm, hwkAt],
                    fun sq hsq => by
                      unfold moveTurnBoard at hsq
                      by_cases hd : sq == dst
                      · simp [hd] at hsq
                      · by_cases hs : sq == src
                        · simp [hd, hs] at hsq
                        · simp [hd, hs] at hsq; exact hwkUniq sq hsq⟩
                  blackKingUnique := fun s1 s2 h1 h2 => by
                    unfold moveTurnBoard at h1 h2
                    by_cases hfk : fk = .king
                    · subst hfk
                      have hsk : sk = .king := by
                        rcases hRel with rfl | hpr
                        · rfl
                        · cases sk <;> simp [Kind.promote] at hpr
                      subst hsk
                      have hOnlyDst : ∀ s, (if s == dst then Cell.piece .black .king
                          else if s == src then .empty else p.board s) = .piece .black .king → s = dst := by
                        intro s hs
                        by_cases hd : s == dst
                        · exact eq_of_beq hd
                        · by_cases hss : s == src
                          · simp [hd, hss] at hs
                          · simp only [hd, hss, Bool.false_eq_true, ↓reduceIte] at hs
                            exact False.elim (hss (beq_iff_eq.mpr (hValid.blackKingUnique s src hs hSrc)))
                      exact (hOnlyDst s1 h1).trans (hOnlyDst s2 h2).symm
                    · by_cases hd1 : s1 == dst
                      · simp [hd1, hfk] at h1
                      · by_cases hs1 : s1 == src
                        · simp [hd1, hs1] at h1
                        · by_cases hd2 : s2 == dst
                          · simp [hd2, hfk] at h2
                          · by_cases hs2 : s2 == src
                            · simp [hd2, hs2] at h2
                            · simp only [hd1, hs1, hd2, hs2, Bool.false_eq_true, ↓reduceIte] at h1 h2
                              exact hValid.blackKingUnique s1 s2 h1 h2
                  whiteInCheck := hWChk
                  blackNotInCheck := hBSafe
                }
              · intro k hk
                unfold totalKindCount
                dsimp only
                have hMoveCnt := boardBaseCount_moveTurnBoard p.board .black hNe hSrc hRel k
                cases hDstCell : p.board dst with
                | empty =>
                    simp only [hDstCell, cellMatchesBase, Bool.false_eq_true, ↓reduceIte] at hMoveCnt ⊢
                    omega
                | stone => simp [hDstCell] at hDstOk
                | piece cd ck =>
                    rw [hDstCell] at hDstOk
                    have hcdW : cd = .white := eq_of_beq hDstOk
                    subst hcdW
                    have hckNeKing : ck ≠ .king := by
                      intro rfl
                      exact hDstNeWk (hwkUniq dst hDstCell)
                    have hBaseHand : ck.maybe_unpromote.isHandKind = true :=
                      Kind.maybe_unpromote_isHandKind ck hckNeKing
                    simp only [hDstCell] at hMoveCnt ⊢
                    dsimp only [cellMatchesBase] at hMoveCnt
                    rw [MKey.kindCount_incKind]
                    cases hkeq : (k == ck.maybe_unpromote) with
                    | true =>
                        have hkEq : k = ck.maybe_unpromote := eq_of_beq hkeq
                        rw [hkEq] at hMoveCnt ⊢
                        simp only [beq_self_eq_true, hBaseHand, and_self, ↓reduceIte] at hMoveCnt ⊢
                        omega
                    | false =>
                        have hRev : (ck.maybe_unpromote == k) = false := by
                          cases h : (ck.maybe_unpromote == k)
                          · rfl
                          · exact False.elim (by simp [eq_of_beq h] at hkeq)
                        simp only [hRev, Bool.false_eq_true, ↓reduceIte] at hMoveCnt
                        simp only [Bool.false_eq_true, false_and, ↓reduceIte]
                        omega

theorem applyWhiteFutsuuEvasion_preserve {q p' : FutsuuPos} {m : Movement}
    (hValid : ValidFutsuuWhitePos q)
    (hStep : applyWhiteFutsuuEvasion q m = some p') :
    ValidFutsuuBlackPos p' ∧ SameTotalPieces q p' := by
  have hVE := validFutsuuWhitePos_toValidEvasionPos hValid
  unfold applyWhiteFutsuuEvasion at hStep
  cases hCond : isLegalFutsuuEvasionB q m with
  | false => rw [hCond] at hStep; simp at hStep
  | true =>
      simp only [hCond, ↓reduceIte] at hStep
      unfold isLegalFutsuuEvasionB Spec.isLegalEvasionB at hCond
      cases hApp : Spec.applyTurnMove q.toSpecPos m with
      | none => simp [hApp] at hCond
      | some board' =>
          rw [hApp] at hStep hCond
          simp only [FutsuuPos.toSpecPos_turn, hValid.turnIsWhite, Bool.not_false, Bool.true_or,
            Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', Option.some.injEq] at hCond hStep
          have hWSafe : Spec.isKingAttacked board' .white = false := hCond.2
          rcases hValid.whiteKingExists with ⟨wk, hwkAt, hwkUniq⟩
          cases m with
          | drop dst dk =>
              unfold Spec.applyTurnMove Spec.hasHand at hApp
              dsimp only [FutsuuPos.toSpecPos] at hApp
              rw [hValid.turnIsWhite] at hApp
              simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hApp
              by_cases hd1 : !dk.isHandKind || !decide (q.whiteHand.kindCount dk > 0)
              · simp [hd1] at hApp
              · simp only [hd1, Bool.false_eq_true, ↓reduceIte] at hApp
                have hHandK : dk.isHandKind = true := by cases hc : dk.isHandKind <;> simp_all
                have hHasCnt : q.whiteHand.kindCount dk > 0 := by
                  cases hc : decide (q.whiteHand.kindCount dk > 0) <;> simp_all
                by_cases hd2 : q.board dst != .empty
                · simp [hd2] at hApp
                · have hEmpty : q.board dst = .empty := by
                    cases hc : q.board dst <;> simp [hc] at hd2 ⊢
                  simp only [hEmpty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hApp
                  by_cases hd3 : !Spec.isMovableDest .white dst dk
                  · simp [hd3] at hApp
                  · simp only [hd3, Bool.false_eq_true, ↓reduceIte] at hApp
                    by_cases hd4 : (dk == .pawn) && Spec.colHasPawn q.board .white dst.col
                    · simp [hd4] at hApp
                    · simp only [hd4, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hApp
                      subst hApp
                      unfold updateHandsOnMove at hStep
                      simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hStep
                      subst hStep
                      have hwkNeDst : wk ≠ dst := by intro heq; rw [heq, hEmpty] at hwkAt; cases hwkAt
                      have hdkNeKing : dk ≠ .king := by intro rfl; simp [Kind.isHandKind] at hHandK
                      refine ⟨?_, ?_⟩
                      · refine {
                          turnIsBlack := rfl
                          whiteKingExists := ⟨wk, by simp [hwkNeDst, hwkAt], fun sq hsq => by
                            by_cases hsd : sq == dst
                            · simp [hsd, hdkNeKing] at hsq
                            · simp [hsd] at hsq; exact hwkUniq sq hsq⟩
                          blackKingUnique := fun s1 s2 h1 h2 => by
                            by_cases hd1s : s1 == dst
                            · simp [hd1s] at h1
                            · by_cases hd2s : s2 == dst
                              · simp [hd2s] at h2
                              · simp [hd1s] at h1; simp [hd2s] at h2
                                exact hValid.blackKingUnique s1 s2 h1 h2
                          whiteNotInCheck := hWSafe
                        }
                      · intro k hk
                        unfold totalKindCount
                        dsimp only
                        have hUpd := boardBaseCount_upd q.board dst (.piece .white dk) k
                        have hEmpM : cellMatchesBase (q.board dst) k = false := by
                          simp [cellMatchesBase, hEmpty]
                        simp only [hEmpM, Bool.false_eq_true, ↓reduceIte] at hUpd
                        have hNewM : cellMatchesBase (.piece .white dk) k = (k == dk) := by
                          unfold cellMatchesBase
                          dsimp only
                          rw [Kind.maybe_unpromote_of_isHandKind hHandK]
                          cases dk <;> cases k <;> rfl
                        rw [hNewM] at hUpd
                        rw [MKey.kindCount_decKind]
                        cases hkeq : (k == dk) with
                        | true =>
                            have hkEq : k = dk := eq_of_beq hkeq
                            subst hkEq
                            simp only [beq_self_eq_true, hHandK, and_self, ↓reduceIte] at hUpd ⊢
                            omega
                        | false =>
                            simp only [hkeq, Bool.false_eq_true, false_and, ↓reduceIte] at hUpd ⊢
                            omega
          | move src dst pr =>
              rcases unpack_applyTurnMove_move q.toSpecPos src dst pr board' hApp with
                ⟨sk, fk, hSrc, hDstOk, hAtt, hRelSym, hBoardEq⟩
              dsimp only [FutsuuPos.toSpecPos] at hSrc hDstOk hAtt hBoardEq
              rw [hValid.turnIsWhite] at hSrc hDstOk hAtt hBoardEq
              dsimp only [Color.opposite] at hDstOk
              have hNe : src ≠ dst := by
                intro heq; subst src; rw [attacks_irreflexive] at hAtt; contradiction
              have hRel : fk = sk ∨ sk.promote = some fk := by
                rcases hRelSym with rfl | hpr
                · exact Or.inl rfl
                · exact Or.inr hpr
              have hNoCapBk : q.board dst ≠ .piece .black .king := by
                intro hBkAt
                have hPre := no_pre_attack_opp_king (pos := ⟨q.toSpecPos⟩) hVE
                  (by dsimp only [PositionAux.spec, PositionAux.turn, FutsuuPos.toSpecPos]; rw [hValid.turnIsWhite]; exact hBkAt)
                  (by dsimp only [PositionAux.spec, PositionAux.turn, FutsuuPos.toSpecPos]; rw [hValid.turnIsWhite]; exact hSrc)
                dsimp only [PositionAux.spec, PositionAux.turn, FutsuuPos.toSpecPos] at hPre
                rw [hValid.turnIsWhite] at hPre
                rw [hPre] at hAtt; contradiction
              subst hBoardEq
              unfold updateHandsOnMove at hStep
              simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hStep
              subst hStep
              refine ⟨?_, ?_⟩
              · refine {
                  turnIsBlack := rfl
                  whiteKingExists := by
                    by_cases hsk : sk = .king
                    · subst hsk
                      have hfk : fk = .king := by
                        rcases hRel with rfl | hpr
                        · rfl
                        · simp [Kind.promote] at hpr
                      subst hfk
                      have hSrcEqWk : src = wk := hwkUniq src hSrc
                      subst hSrcEqWk
                      refine ⟨dst, by unfold moveTurnBoard; simp, fun sq hsq => ?_⟩
                      unfold moveTurnBoard at hsq
                      by_cases hd : sq == dst
                      · exact eq_of_beq hd
                      · by_cases hs : sq == src
                        · simp [hd, hs] at hsq
                        · simp only [hd, hs, Bool.false_eq_true, ↓reduceIte] at hsq
                          exact False.elim (hs (beq_iff_eq.mpr (hwkUniq sq hsq)))
                    · have hfkNe : fk ≠ .king := by
                        rcases hRel with rfl | hpr
                        · exact hsk
                        · cases sk <;> simp [Kind.promote] at hpr <;> subst hpr <;> decide
                      have hWkNeSrc : wk ≠ src := by
                        intro heq; rw [heq, hSrc] at hwkAt; cases hwkAt; exact hsk rfl
                      have hWkNeDst : wk ≠ dst := by
                        intro heq; rw [← heq, hwkAt] at hDstOk; simp at hDstOk
                      refine ⟨wk, by
                        unfold moveTurnBoard
                        simp [beq_false_of_ne hWkNeDst, beq_false_of_ne hWkNeSrc, hwkAt],
                        fun sq hsq => ?_⟩
                      unfold moveTurnBoard at hsq
                      by_cases hd : sq == dst
                      · simp [hd, hfkNe] at hsq
                      · by_cases hs : sq == src
                        · simp [hd, hs] at hsq
                        · simp only [hd, hs, Bool.false_eq_true, ↓reduceIte] at hsq
                          exact hwkUniq sq hsq
                  blackKingUnique := fun s1 s2 h1 h2 => by
                    unfold moveTurnBoard at h1 h2
                    by_cases hd1 : s1 == dst
                    · simp [hd1] at h1
                    · by_cases hs1 : s1 == src
                      · simp [hd1, hs1] at h1
                      · by_cases hd2 : s2 == dst
                        · simp [hd2] at h2
                        · by_cases hs2 : s2 == src
                          · simp [hd2, hs2] at h2
                          · simp only [hd1, hs1, hd2, hs2, Bool.false_eq_true, ↓reduceIte] at h1 h2
                            exact hValid.blackKingUnique s1 s2 h1 h2
                  whiteNotInCheck := hWSafe
                }
              · intro k hk
                unfold totalKindCount
                dsimp only
                have hMoveCnt := boardBaseCount_moveTurnBoard q.board .white hNe hSrc hRel k
                cases hDstCell : q.board dst with
                | empty =>
                    simp only [hDstCell, cellMatchesBase, Bool.false_eq_true, ↓reduceIte] at hMoveCnt ⊢
                    omega
                | stone => simp [hDstCell] at hDstOk
                | piece cd ck =>
                    rw [hDstCell] at hDstOk
                    have hcdB : cd = .black := eq_of_beq hDstOk
                    subst hcdB
                    have hckNeKing : ck ≠ .king := by
                      intro rfl
                      exact hNoCapBk hDstCell
                    have hBaseHand : ck.maybe_unpromote.isHandKind = true :=
                      Kind.maybe_unpromote_isHandKind ck hckNeKing
                    simp only [hDstCell] at hMoveCnt ⊢
                    dsimp only [cellMatchesBase] at hMoveCnt
                    rw [MKey.kindCount_incKind]
                    cases hkeq : (k == ck.maybe_unpromote) with
                    | true =>
                        have hkEq : k = ck.maybe_unpromote := eq_of_beq hkeq
                        rw [hkEq] at hMoveCnt ⊢
                        simp only [beq_self_eq_true, hBaseHand, and_self, ↓reduceIte] at hMoveCnt ⊢
                        omega
                    | false =>
                        have hRev : (ck.maybe_unpromote == k) = false := by
                          cases h : (ck.maybe_unpromote == k)
                          · rfl
                          · exact False.elim (by simp [eq_of_beq h] at hkeq)
                        simp only [hRev, Bool.false_eq_true, ↓reduceIte] at hMoveCnt
                        simp only [Bool.false_eq_true, false_and, ↓reduceIte]
                        omega

/-- Under `SameTotalPieces`, `(board, blackHand, turn)` uniquely determines the entire `FutsuuPos`
    (including `whiteHand`)! -/
theorem futsuuPos_eq_of_board_blackHand_turn_eq {p q : FutsuuPos}
    (hTot : SameTotalPieces p q)
    (hBoard : p.board = q.board)
    (hBh : p.blackHand = q.blackHand)
    (hTurn : p.turn = q.turn) :
    p = q := by
  have hWh : p.whiteHand = q.whiteHand := by
    ext k
    have hSum := sameBoard_hand_sum_eq hBoard hTot k
    rw [hBh] at hSum
    omega
  cases p; cases q
  simp only [FutsuuPos.mk.injEq] at *
  exact ⟨hBoard, hBh, hWh, hTurn⟩

-- ============================================================================
-- 3. Move Legality Congruence, `打ち歩詰め` Board-Invariance & Kernel Parity
-- ============================================================================

theorem isLegalCheckB_move_congr {p1 p2 : Spec.SpecPos} (hBoard : p1.board = p2.board)
    (src dst : Square) (pr : Bool) :
    Spec.isLegalCheckB p1 (.move src dst pr) = Spec.isLegalCheckB p2 (.move src dst pr) := by
  unfold Spec.isLegalCheckB Spec.applyBlackMove
  rw [hBoard]

theorem isLegalCheckB_drop_congr {p1 p2 : Spec.SpecPos} (hBoard : p1.board = p2.board)
    (dst : Square) (k : Kind) (hHand : p1.blackHand k = p2.blackHand k) :
    Spec.isLegalCheckB p1 (.drop dst k) = Spec.isLegalCheckB p2 (.drop dst k) := by
  unfold Spec.isLegalCheckB Spec.applyBlackMove
  dsimp only
  rw [hBoard, hHand]

theorem isLegalEvasionB_move_congr {p1 p2 : Spec.SpecPos}
    (hBoard : p1.board = p2.board) (hTurn : p1.turn = p2.turn)
    (b : Bool) (src dst : Square) (pr : Bool) :
    Spec.isLegalEvasionB p1 b (.move src dst pr) = Spec.isLegalEvasionB p2 b (.move src dst pr) := by
  unfold Spec.isLegalEvasionB Spec.applyTurnMove
  rw [hBoard, hTurn]

theorem isLegalEvasionB_drop_congr_white {p1 p2 : Spec.SpecPos}
    (hBoard : p1.board = p2.board) (hT1 : p1.turn = .white) (hT2 : p2.turn = .white)
    (b : Bool) (dst : Square) (k : Kind) (hWh : p1.whiteHand k = p2.whiteHand k) :
    Spec.isLegalEvasionB p1 b (.drop dst k) = Spec.isLegalEvasionB p2 b (.drop dst k) := by
  unfold Spec.isLegalEvasionB Spec.applyTurnMove Spec.hasHand
  simp [hBoard, hT1, hT2, Color.isBlack, hWh]

/-- Placing a Black pawn on an empty square `dst` when White's king was not previously in check
    produces a valid White evasion state with `Attacker.single dst .pawn` whenever it checks White's king
    and leaves Black's king safe. -/
private theorem validEvasion_and_attacker_after_pawn_drop {board : Square → Cell}
    (bh1 wh1 : Kind → Bool)
    (hWkEx : ∃ wk, board wk = .piece .white .king ∧ ∀ sq, board sq = .piece .white .king → sq = wk)
    (hBkUniq : ∀ s1 s2, board s1 = .piece .black .king → board s2 = .piece .black .king → s1 = s2)
    (hHandV : ∀ (c : Color) (k : Kind), (if c.isBlack then bh1 k else wh1 k) = true → k.isHandKind = true)
    (hWNotChk : Spec.isKingAttacked board .white = false)
    {dst : Square} (hEmpty : board dst = .empty)
    (hWChkAfter : Spec.isKingAttacked (fun sq => if sq == dst then .piece .black .pawn else board sq) .white = true)
    (hBSafeAfter : Spec.isKingAttacked (fun sq => if sq == dst then .piece .black .pawn else board sq) .black = false) :
    let sp : Spec.SpecPos := { board := fun sq => if sq == dst then .piece .black .pawn else board sq,
                               blackHand := bh1, turn := .white, whiteHand := wh1 }
    Spec.ValidEvasionPos sp ∧
    ValidAttacker sp.board .white (PositionAux.mk sp).must_turn_king_pos (Attacker.single dst .pawn) := by
  intro sp
  rcases hWkEx with ⟨wk, hwkAt, hwkUniq⟩
  have hwkNeDst : wk ≠ dst := by intro heq; rw [heq, hEmpty] at hwkAt; cases hwkAt
  have hVE : Spec.ValidEvasionPos sp := {
    turnKingExists := ⟨wk, by simp [sp, hwkNeDst, hwkAt], fun sq hsq => by
      dsimp only [sp] at hsq
      by_cases hsd : sq == dst
      · simp [hsd] at hsq
      · simp [hsd] at hsq; exact hwkUniq sq hsq⟩
    oppKingUnique := fun s1 s2 h1 h2 => by
      dsimp only [sp, Color.opposite] at h1 h2
      by_cases hd1 : s1 == dst
      · simp [hd1] at h1
      · by_cases hd2 : s2 == dst
        · simp [hd2] at h2
        · simp [hd1] at h1; simp [hd2] at h2; exact hBkUniq s1 s2 h1 h2
    handValid := hHandV
    turnInCheck := hWChkAfter
    oppNotInCheck := hBSafeAfter
  }
  have ⟨hMustAt, _, _⟩ := must_turn_king_pos_spec (pos := ⟨sp⟩) hVE
  have hMustEqWk : (PositionAux.mk sp).must_turn_king_pos = wk := by
    dsimp only [PositionAux.spec, PositionAux.turn, sp] at hMustAt
    cases hmd : ((PositionAux.mk sp).must_turn_king_pos == dst) with
    | true => rw [hmd] at hMustAt; simp at hMustAt
    | false =>
        rw [hmd] at hMustAt
        simp only [Bool.false_eq_true, ↓reduceIte] at hMustAt
        exact hwkUniq _ hMustAt
  rw [hMustEqWk]
  have hMono : ∀ m, (sp.board m == .empty) = true → (board m == .empty) = true := by
    intro m hm
    dsimp only [sp] at hm
    by_cases hmd : m == dst
    · simp [hmd] at hm
    · simpa [hmd] using hm
  have hOnlyDst : ∀ sq k, sp.board sq = .piece .black k →
      Spec.attacks sp.board .black k sq wk = true → sq = dst := by
    intro sq k hCell hRay
    by_cases hsd : sq = dst
    · exact hsd
    · exfalso
      have hOrigCell : board sq = .piece .black k := by
        dsimp only [sp] at hCell; simpa [beq_false_of_ne hsd] using hCell
      have hPreRay := attacks_mono_empty hMono hRay
      have hInChk : Spec.isKingAttacked board .white = true := by
        unfold Spec.isKingAttacked
        rw [List.any_eq_true]
        refine ⟨wk, Square.mem_allSquares wk, ?_⟩
        rw [Bool.and_eq_true, beq_iff_eq]
        refine ⟨hwkAt, ?_⟩
        unfold Spec.isSquareAttackedBy
        rw [List.any_eq_true]
        exact ⟨sq, Square.mem_allSquares sq, by simp [hOrigCell, Color.opposite, hPreRay]⟩
      rw [hWNotChk] at hInChk; contradiction
  have hDstAttWk : Spec.attacks sp.board .black .pawn dst wk = true := by
    unfold Spec.isKingAttacked at hWChkAfter
    rw [List.any_eq_true] at hWChkAfter
    rcases hWChkAfter with ⟨ksq, _, hksq⟩
    rw [Bool.and_eq_true, beq_iff_eq] at hksq
    have hksqEq : ksq = wk := by
      by_cases hkd : ksq == dst
      · simp [hkd] at hksq
      · have hOrig : board ksq = .piece .white .king := by simpa [hkd] using hksq.1
        exact hwkUniq ksq hOrig
    subst hksqEq
    have hSqAtt := hksq.2
    unfold Spec.isSquareAttackedBy at hSqAtt
    rw [List.any_eq_true] at hSqAtt
    rcases hSqAtt with ⟨a, _, ha⟩
    change (match sp.board a with
      | .piece c k => c == Color.white.opposite && Spec.attacks sp.board c k a ksq
      | _ => false) = true at ha
    cases hCellA : sp.board a with
    | empty => rw [hCellA] at ha; simp at ha
    | stone => rw [hCellA] at ha; simp at ha
    | piece ca ka =>
        rw [hCellA] at ha
        rw [Bool.and_eq_true] at ha
        rcases ha with ⟨haCol, hRayA⟩
        simp only [Color.opposite, beq_iff_eq] at haCol
        subst haCol
        have haEq := hOnlyDst a ka hCellA hRayA
        subst haEq
        have hDstPiece : sp.board a = .piece .black .pawn := by dsimp only [sp]; simp
        rw [hDstPiece] at hCellA
        cases hCellA
        exact hRayA
  refine ⟨hVE, {
    firstPiece := by dsimp only [sp, Attacker.single, Color.opposite]; simp
    firstAttacks := hDstAttWk
    secondSpec := hOnlyDst
  }⟩

/-- **Board-Only Invariance of `打ち歩詰め` (`uchifuzume_board_only`)**:
    Whenever `p1` and `p2` share the same board (`p1.board = p2.board`), `ValidFutsuuBlackPos p1` holds,
    and dropping a pawn on `dst` checks White's king while leaving Black's king safe,
    `isUchifuzumeB p1 (.drop dst .pawn) = isUchifuzumeB p2 (.drop dst .pawn)` AND
    both equal `Generated.is_pawn_drop_uchifuzume p1.toPosAux dst` — completely independent
    of `blackHand` and `whiteHand`! -/
theorem uchifuzume_kernel_eq_and_board_only {p1 p2 : FutsuuPos}
    (hValid : ValidFutsuuBlackPos p1)
    (hBoard : p1.board = p2.board)
    {dst : Square}
    (hEmpty : p1.board dst = .empty)
    (hWChkAfter : Spec.isKingAttacked (fun sq => if sq == dst then .piece .black .pawn else p1.board sq) .white = true)
    (hBSafeAfter : Spec.isKingAttacked (fun sq => if sq == dst then .piece .black .pawn else p1.board sq) .black = false) :
    Generated.is_pawn_drop_uchifuzume p1.toPosAux dst = isUchifuzumeB p1 (.drop dst .pawn) ∧
    isUchifuzumeB p1 (.drop dst .pawn) = isUchifuzumeB p2 (.drop dst .pawn) := by
  let afterK := p1.toPosAux.after_black_drop_for_white dst .pawn
  have ⟨hVE_K, hAtt_K⟩ := validEvasion_and_attacker_after_pawn_drop
    p1.toSpecPos.blackHand p1.toSpecPos.whiteHand
    hValid.whiteKingExists hValid.blackKingUnique p1.toSpecPos_handValid
    hValid.whiteNotInCheck hEmpty hWChkAfter hBSafeAfter
  have ⟨hVE_1, hAtt_1⟩ := validEvasion_and_attacker_after_pawn_drop
    (afterPawnDropSpec p1 dst).blackHand (afterPawnDropSpec p1 dst).whiteHand
    hValid.whiteKingExists hValid.blackKingUnique
    (fun c k h => by
      cases c <;> dsimp only [Color.isBlack, afterPawnDropSpec] at h
      · simp only [↓reduceIte, decide_eq_true_eq] at h
        cases hk : k.isHandKind
        · rw [MKey.kindCount_non_hand hk] at h; omega
        · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
        cases hk : k.isHandKind
        · rw [MKey.kindCount_non_hand hk] at h; omega
        · rfl)
    hValid.whiteNotInCheck hEmpty hWChkAfter hBSafeAfter
  have hBoard2Eq : (fun sq => if sq == dst then Cell.piece .black .pawn else p2.board sq) =
      (fun sq => if sq == dst then Cell.piece .black .pawn else p1.board sq) := by
    rw [hBoard]
  have ⟨hVE_2, hAtt_2⟩ := validEvasion_and_attacker_after_pawn_drop (board := p2.board) (dst := dst)
    (afterPawnDropSpec p2 dst).blackHand (afterPawnDropSpec p2 dst).whiteHand
    (by rw [← hBoard]; exact hValid.whiteKingExists)
    (by rw [← hBoard]; exact hValid.blackKingUnique)
    (fun c k h => by
      cases c <;> dsimp only [Color.isBlack, afterPawnDropSpec] at h
      · simp only [↓reduceIte, decide_eq_true_eq] at h
        cases hk : k.isHandKind
        · rw [MKey.kindCount_non_hand hk] at h; omega
        · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
        cases hk : k.isHandKind
        · rw [MKey.kindCount_non_hand hk] at h; omega
        · rfl)
    (by rw [← hBoard]; exact hValid.whiteNotInCheck)
    (by rw [← hBoard]; exact hEmpty)
    (by rw [hBoard2Eq]; exact hWChkAfter)
    (by rw [hBoard2Eq]; exact hBSafeAfter)
  -- Helper: any `ValidEvasionPos` with `Attacker.single dst .pawn` has NO legal drop evasions!
  have noDropEv : ∀ (sp : Spec.SpecPos) (hve : Spec.ValidEvasionPos sp)
      (hatt : ValidAttacker sp.board .white (PositionAux.mk sp).must_turn_king_pos (Attacker.single dst .pawn))
      (hT : sp.turn = .white) (ed : Square) (ek : Kind),
      Spec.isLegalEvasionB sp false (.drop ed ek) = false := by
    intro sp hve hatt hT ed ek
    cases hLeg : Spec.isLegalEvasionB sp false (.drop ed ek)
    · rfl
    · exfalso
      have hatt' : ValidAttacker sp.board (PositionAux.mk sp).turn (PositionAux.mk sp).must_turn_king_pos
          (Attacker.single dst .pawn) := by
        dsimp only [PositionAux.turn]; rwa [hT]
      rcases (drop_isLegalEvasion_iff (pos := ⟨sp⟩) hve hatt' false ed ek).mp hLeg with ⟨_, hLine, _⟩
      simp [Attacker.single, Kind.isLinePiece] at hLine
  -- Therefore `isLegalEvasionB` agrees across `afterK.spec`, `afterPawnDropSpec p1 dst`, and `afterPawnDropSpec p2 dst` for ALL `m`!
  have hEvEq_K_1 : ∀ m, Spec.isLegalEvasionB afterK.spec false m =
      Spec.isLegalEvasionB (afterPawnDropSpec p1 dst) false m := by
    intro m
    cases m with
    | drop ed ek =>
        rw [noDropEv afterK.spec hVE_K hAtt_K rfl ed ek,
            noDropEv (afterPawnDropSpec p1 dst) hVE_1 hAtt_1 rfl ed ek]
    | move s d pr =>
        exact isLegalEvasionB_move_congr rfl rfl false s d pr
  have hEvEq_1_2 : ∀ m, Spec.isLegalEvasionB (afterPawnDropSpec p1 dst) false m =
      Spec.isLegalEvasionB (afterPawnDropSpec p2 dst) false m := by
    intro m
    cases m with
    | drop ed ek =>
        rw [noDropEv (afterPawnDropSpec p1 dst) hVE_1 hAtt_1 rfl ed ek,
            noDropEv (afterPawnDropSpec p2 dst) hVE_2 hAtt_2 rfl ed ek]
    | move s d pr =>
        exact isLegalEvasionB_move_congr (p1 := afterPawnDropSpec p1 dst) (p2 := afterPawnDropSpec p2 dst)
          hBoard2Eq.symm rfl false s d pr
  refine ⟨?_, ?_⟩
  · unfold Generated.is_pawn_drop_uchifuzume isUchifuzumeB Spec.allLegalEvasions
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', has_evasion_eq_false_iff, List.isEmpty_iff, List.filter_eq_nil_iff]
    rw [gen_evasions_nil_iff_no_legal_evasion afterK hVE_K (Attacker.single dst .pawn) hAtt_K false]
    constructor
    · intro hNo m _
      unfold Spec.IsLegalEvasion at hNo
      cases hb : Spec.isLegalEvasionB (afterPawnDropSpec p1 dst) false m
      · exact Bool.noConfusion
      · exfalso; apply hNo m; rw [hEvEq_K_1 m]; exact hb
    · intro hNo m hLeg
      unfold Spec.IsLegalEvasion at hLeg
      rw [hEvEq_K_1 m] at hLeg
      have hMemCand : m ∈ Spec.allCandidateMovements := by
        unfold Spec.allCandidateMovements
        rw [List.mem_append]
        cases m with
        | drop ed ek =>
            rw [noDropEv (afterPawnDropSpec p1 dst) hVE_1 hAtt_1 rfl ed ek] at hLeg
            contradiction
        | move s d pr =>
            right
            rw [List.mem_flatMap]
            refine ⟨s, Square.mem_allSquares s, ?_⟩
            rw [List.mem_flatMap]
            refine ⟨d, Square.mem_allSquares d, ?_⟩
            cases pr <;> simp
      exact hNo m hMemCand hLeg
  · unfold isUchifuzumeB Spec.allLegalEvasions
    dsimp only
    congr 1
    apply List.filter_congr
    intro m _
    exact hEvEq_1_2 m

-- ============================================================================
-- 4. Futsuu Check Generator, Checkmate Leaf & `can_drop_check_kind` Theorems
-- ============================================================================

/-- Pure list model of `FmrsPos::generate_check_fast` combining `Generated.gen_raw_black_checks`
    and `Generated.accept_futsuu_check_drop`. -/
def gen_futsuu_checks_list (pos : PositionAux) : List HintedMovement :=
  (Generated.gen_raw_black_checks pos).filter (fun hm =>
    match hm with
    | .drop sq k => Generated.accept_futsuu_check_drop pos sq k
    | .move _ _ _ _ _ => true)

theorem pawn_drop_legal_unpack {p : FutsuuPos} {dst : Square}
    (hLeg : Spec.IsLegalCheck p.toSpecPos (.drop dst .pawn)) :
    p.board dst = .empty ∧
    Spec.isKingAttacked (fun sq => if sq == dst then .piece .black .pawn else p.board sq) .white = true ∧
    Spec.isKingAttacked (fun sq => if sq == dst then .piece .black .pawn else p.board sq) .black = false := by
  unfold Spec.IsLegalCheck Spec.isLegalCheckB Spec.applyBlackMove at hLeg
  dsimp only [FutsuuPos.toSpecPos] at hLeg
  by_cases h1 : !Kind.pawn.isHandKind || !decide (p.blackHand.kindCount .pawn > 0)
  · simp [h1] at hLeg
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hLeg
    by_cases h2 : p.board dst != .empty
    · simp [h2] at hLeg
    · have hEmpty : p.board dst = .empty := by
        cases hc : p.board dst <;> simp [hc] at h2 ⊢
      simp only [hEmpty, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hLeg
      by_cases h3 : !Spec.isBlackMovableDest dst .pawn
      · simp [h3] at hLeg
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hLeg
        by_cases h4 : Spec.colHasBlackPawn p.board dst.col
        · simp [h4] at hLeg
        · simp only [beq_self_eq_true, Bool.true_and, h4, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true, Bool.not_eq_true'] at hLeg
          exact ⟨hEmpty, hLeg.1, hLeg.2⟩

/-- **Full Ordinary-Tsume Check Generator Theorem**:
    `gen_futsuu_checks_list` is sound (with valid hints), complete, and duplicate-free
    with respect to `FutsuuSpec.IsLegalFutsuuCheck`. -/
theorem gen_futsuu_checks_correct (p : FutsuuPos) (hValid : ValidFutsuuBlackPos p) :
    (∀ hm ∈ gen_futsuu_checks_list p.toPosAux,
      Spec.ValidHints p.toSpecPos hm ∧ IsLegalFutsuuCheck p hm.core) ∧
    (∀ m : Movement,
      IsLegalFutsuuCheck p m → m ∈ (gen_futsuu_checks_list p.toPosAux).map HintedMovement.core) ∧
    ((gen_futsuu_checks_list p.toPosAux).map HintedMovement.core).Nodup := by
  have hAny := validAnyBlackPos_of_futsuu hValid
  have hRawEq : Generated.gen_raw_black_checks p.toPosAux = black_advance_full p.toPosAux := rfl
  obtain ⟨hSoundR, hCompR, hNodupR⟩ := black_advance_full_correct p.toPosAux hAny
  refine ⟨?_, ?_, ?_⟩
  · intro hm hMem
    unfold gen_futsuu_checks_list at hMem
    rw [hRawEq, List.mem_filter] at hMem
    rcases hMem with ⟨hInRaw, hFilt⟩
    obtain ⟨hVH, hLegSpec⟩ := hSoundR hm hInRaw
    refine ⟨hVH, ?_⟩
    unfold IsLegalFutsuuCheck isLegalFutsuuCheckB
    simp only [hValid.turnIsBlack, beq_self_eq_true, Bool.true_and]
    rw [Bool.and_eq_true]
    refine ⟨hLegSpec, ?_⟩
    cases hm with
    | move _ _ _ _ _ => simp [HintedMovement.core, isUchifuzumeB]
    | drop dst dk =>
        dsimp only [HintedMovement.core] at hLegSpec ⊢
        unfold Generated.accept_futsuu_check_drop at hFilt
        cases hpk : (dk == .pawn) with
        | true =>
            have hdk : dk = .pawn := eq_of_beq hpk
            subst hdk
            simp only [beq_self_eq_true, ↓reduceIte] at hFilt
            obtain ⟨hEmp, hWC, hBS⟩ := pawn_drop_legal_unpack hLegSpec
            obtain ⟨hEqU, _⟩ := uchifuzume_kernel_eq_and_board_only hValid rfl hEmp hWC hBS
            rwa [← hEqU]
        | false =>
            have hdkNe : dk ≠ .pawn := ne_of_beq_false hpk
            cases dk <;> simp [isUchifuzumeB] at hdkNe ⊢
  · intro m hLegF
    unfold IsLegalFutsuuCheck isLegalFutsuuCheckB at hLegF
    simp only [Bool.and_eq_true] at hLegF
    rcases hLegF with ⟨⟨_, hLegS⟩, hNoUchi⟩
    have hInMap := hCompR m hLegS
    rw [List.mem_map] at hInMap
    rcases hInMap with ⟨hm, hmIn, hmCore⟩
    rw [List.mem_map]
    refine ⟨hm, ?_, hmCore⟩
    unfold gen_futsuu_checks_list
    rw [hRawEq, List.mem_filter]
    refine ⟨hmIn, ?_⟩
    cases hm with
    | move _ _ _ _ _ => rfl
    | drop dst dk =>
        dsimp only [HintedMovement.core] at hmCore
        subst hmCore
        unfold Generated.accept_futsuu_check_drop
        by_cases hpk : dk == .pawn
        · have hdk : dk = .pawn := eq_of_beq hpk
          subst hdk
          simp only [beq_self_eq_true, ↓reduceIte]
          obtain ⟨hEmp, hWC, hBS⟩ := pawn_drop_legal_unpack hLegS
          obtain ⟨hEqU, _⟩ := uchifuzume_kernel_eq_and_board_only hValid rfl hEmp hWC hBS
          rwa [hEqU]
        · simp [hpk]
  · unfold gen_futsuu_checks_list
    rw [hRawEq]
    exact List.Nodup.sublist (List.Sublist.map HintedMovement.core (List.filter_sublist)) hNodupR

/-- **Checkmate Leaf Equivalence (`is_checkmate_pos_iff`)**:
    `Generated.is_checkmate_pos` returns `true` iff White has zero legal evasions in `FutsuuSpec`. -/
theorem is_checkmate_pos_iff (q : FutsuuPos) (hValid : ValidFutsuuWhitePos q)
    (att : Attacker)
    (hAtt : ValidAttacker q.board .white q.toPosAux.must_turn_king_pos att) :
    Generated.is_checkmate_pos q.toPosAux att = true ↔
      ∀ m p', applyWhiteFutsuuEvasion q m ≠ some p' := by
  have hVE := validFutsuuWhitePos_toValidEvasionPos hValid
  have hAtt' : ValidAttacker q.toPosAux.spec.board q.toPosAux.turn q.toPosAux.must_turn_king_pos att := by
    dsimp only [FutsuuPos.toPosAux, PositionAux.turn]
    rwa [FutsuuPos.toSpecPos_turn, hValid.turnIsWhite]
  unfold Generated.is_checkmate_pos
  rw [Bool.not_eq_true', has_evasion_eq_false_iff,
      gen_evasions_nil_iff_no_legal_evasion q.toPosAux hVE att hAtt' false]
  constructor
  · intro hNo m p' hSome
    have hIsSome : (applyWhiteFutsuuEvasion q m).isSome = true := by simp [hSome]
    rw [applyWhiteFutsuuEvasion_isSome_iff] at hIsSome
    unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB at hIsSome
    rw [Bool.and_eq_true] at hIsSome
    exact hNo m hIsSome.2
  · intro hNone m hLeg
    have hLegF : IsLegalFutsuuEvasion q m := by
      unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB
      rw [Bool.and_eq_true]
      exact ⟨beq_iff_eq.mpr hValid.turnIsWhite, hLeg⟩
    have hIsSome := (applyWhiteFutsuuEvasion_isSome_iff q m).mpr hLegF
    cases hApp : applyWhiteFutsuuEvasion q m with
    | none => rw [hApp] at hIsSome; contradiction
    | some p' => exact hNone m p' hApp

/-- **Completeness of `can_drop_check_kind`**:
    Whenever a position `p'` sharing the same board as `p` (`p'.board = p.board`, `ValidFutsuuBlackPos p`)
    has a legal futsuu drop check `Movement.drop dst k`, `Generated.can_drop_check_kind p.toPosAux k = true`. -/
theorem can_drop_check_kind_complete {p p' : FutsuuPos}
    (hValid : ValidFutsuuBlackPos p)
    (hBoard : p.board = p'.board)
    {dst : Square} {k : Kind}
    (hLeg : IsLegalFutsuuCheck p' (.drop dst k)) :
    Generated.can_drop_check_kind p.toPosAux k = true := by
  have hValid' : ValidFutsuuBlackPos p' := {
    turnIsBlack := by
      unfold IsLegalFutsuuCheck isLegalFutsuuCheckB at hLeg
      simp only [Bool.and_eq_true, beq_iff_eq] at hLeg
      exact hLeg.1.1
    whiteKingExists := by rw [← hBoard]; exact hValid.whiteKingExists
    blackKingUnique := by rw [← hBoard]; exact hValid.blackKingUnique
    whiteNotInCheck := by rw [← hBoard]; exact hValid.whiteNotInCheck
  }
  unfold IsLegalFutsuuCheck isLegalFutsuuCheckB at hLeg
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLeg
  rcases hLeg with ⟨⟨_, hLegS⟩, hNoUchi'⟩
  -- Unpack `Spec.isLegalCheckB p'.toSpecPos (.drop dst k) = true`
  unfold Spec.isLegalCheckB Spec.applyBlackMove at hLegS
  dsimp only [FutsuuPos.toSpecPos] at hLegS
  by_cases hc1 : !k.isHandKind || !decide (p'.blackHand.kindCount k > 0)
  · simp [hc1] at hLegS
  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hLegS
    have hHandK : k.isHandKind = true := by cases hc : k.isHandKind <;> simp_all
    by_cases hc2 : p'.board dst != .empty
    · simp [hc2] at hLegS
    · have hEmpty' : p'.board dst = .empty := by
        cases hc : p'.board dst <;> simp [hc] at hc2 ⊢
      simp only [hEmpty', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hLegS
      by_cases hc3 : !Spec.isBlackMovableDest dst k
      · simp [hc3] at hLegS
      · simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hLegS
        by_cases hc4 : (k == .pawn) && Spec.colHasBlackPawn p'.board dst.col
        · simp [hc4] at hLegS
        · simp only [hc4, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hLegS
          rcases hLegS with ⟨hWChk', hBSafe'⟩
          have hEmpty : p.board dst = .empty := by rwa [hBoard]
          rcases hValid.whiteKingExists with ⟨wk, hwkAt, hwkUniq⟩
          have hWkEq : p.toPosAux.white_king_pos = wk := by
            have ⟨hMust, _⟩ := must_king_pos_of_unique (pos := p.toPosAux) (c := .white) hwkAt hwkUniq
            exact hMust
          -- Extract reverse attack `Spec.attacks p.board .white k wk dst = true`
          have hBoardAfterEq : (fun sq => if sq == dst then Cell.piece .black k else p'.board sq) =
              (fun sq => if sq == dst then Cell.piece .black k else p.board sq) := by
            rw [hBoard]
          rw [hBoardAfterEq] at hWChk' hBSafe'
          have hWkNeDst : wk ≠ dst := by intro heq; rw [heq, hEmpty] at hwkAt; cases hwkAt
          have hMono : ∀ m, ((if m == dst then Cell.piece .black k else p.board m) == .empty) = true →
              (p.board m == .empty) = true := by
            intro m hm
            by_cases hmd : m == dst
            · simp [hmd] at hm
            · simpa [hmd] using hm
          have hRevAtt : Spec.attacks p.board .white k wk dst = true := by
            unfold Spec.isKingAttacked at hWChk'
            rw [List.any_eq_true] at hWChk'
            rcases hWChk' with ⟨ksq, _, hksq⟩
            rw [Bool.and_eq_true, beq_iff_eq] at hksq
            have hksqEq : wk = ksq := by
              by_cases hkd : ksq == dst
              · simp [hkd] at hksq
              · exact (hwkUniq ksq (by simpa [hkd] using hksq.1)).symm
            subst ksq
            have hSqAtt := hksq.2
            unfold Spec.isSquareAttackedBy at hSqAtt
            rw [List.any_eq_true] at hSqAtt
            rcases hSqAtt with ⟨a, _, ha⟩
            by_cases haDst : a = dst
            · subst a
              simp only [beq_self_eq_true, ↓reduceIte, Color.opposite, Bool.true_and] at ha
              rw [attacks_opposite_symm p.board .white k wk dst]
              dsimp only [Color.opposite]
              exact attacks_mono_empty hMono ha
            · exfalso
              dsimp only at ha
              have haOrig : (if a == dst then Cell.piece .black k else p.board a) = p.board a := by
                simp [haDst]
              rw [haOrig] at ha
              cases hCellA : p.board a with
              | empty => simp [hCellA] at ha
              | stone => simp [hCellA] at ha
              | piece ca ka =>
                  rw [hCellA] at ha
                  rw [Bool.and_eq_true] at ha
                  rcases ha with ⟨haCol, haRay⟩
                  simp only [Color.opposite, beq_iff_eq] at haCol
                  subst haCol
                  have hPre := attacks_mono_empty hMono haRay
                  have hInChk : Spec.isKingAttacked p.board .white = true := by
                    unfold Spec.isKingAttacked
                    rw [List.any_eq_true]
                    refine ⟨wk, Square.mem_allSquares wk, ?_⟩
                    rw [Bool.and_eq_true, beq_iff_eq]
                    refine ⟨hwkAt, ?_⟩
                    unfold Spec.isSquareAttackedBy
                    rw [List.any_eq_true]
                    exact ⟨a, Square.mem_allSquares a, by simp [hCellA, Color.opposite, hPre]⟩
                  rw [hValid.whiteNotInCheck] at hInChk; contradiction
          have hNotOcc : p.toPosAux.occupied_bb.contains dst = false := by
            simp [PositionAux.occupied_bb, FutsuuPos.toPosAux, hEmpty, Cell.isOccupied]
          have hOccCongr : ∀ m, (occBoard p.toPosAux.occupied_bb m == .empty) = (p.board m == .empty) := by
            intro m
            unfold occBoard
            rw [contains_occupied_bb]
            exact (by cases (p.board m) <;> rfl :
              ((if (p.board m).isOccupied = true then Cell.stone else Cell.empty) == Cell.empty) =
              (p.board m == Cell.empty))
          unfold Generated.can_drop_check_kind
          rw [hWkEq]
          cases k with
          | king | proPawn | proLance | proKnight | proSilver | proBishop | proRook =>
              simp [Kind.isHandKind] at hHandK
          | knight =>
              dsimp only
              rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
              refine ⟨dst, ?_⟩
              rw [BitBoard.contains_andNot, hNotOcc, Bool.not_false, Bool.and_true]
              unfold knight_power
              rwa [← attacks_non_line_eq_power p.board .white .knight rfl]
          | silver =>
              dsimp only
              rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
              refine ⟨dst, ?_⟩
              rw [BitBoard.contains_andNot, hNotOcc, Bool.not_false, Bool.and_true]
              rwa [← attacks_non_line_eq_power p.board .white .silver rfl]
          | gold =>
              dsimp only
              rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
              refine ⟨dst, ?_⟩
              rw [BitBoard.contains_andNot, hNotOcc, Bool.not_false, Bool.and_true]
              rwa [← attacks_non_line_eq_power p.board .white .gold rfl]
          | lance =>
              dsimp only
              rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
              refine ⟨dst, ?_⟩
              rw [BitBoard.contains_andNot, hNotOcc, Bool.not_false, Bool.and_true]
              unfold lance_reachable
              rw [BitBoard.contains_buildFromPred, attacks_congr hOccCongr]
              exact hRevAtt
          | bishop =>
              dsimp only
              rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
              refine ⟨dst, ?_⟩
              rw [BitBoard.contains_andNot, hNotOcc, Bool.not_false, Bool.and_true]
              unfold bishop_reachable
              rw [BitBoard.contains_buildFromPred, attacks_congr hOccCongr, bishop_attacks_color_indep]
              rw [bishop_attacks_color_indep] at hRevAtt
              exact hRevAtt
          | rook =>
              dsimp only
              rw [Bool.not_eq_true', BitBoard.isEmpty_eq_false_iff]
              refine ⟨dst, ?_⟩
              rw [BitBoard.contains_andNot, hNotOcc, Bool.not_false, Bool.and_true]
              unfold rook_reachable
              rw [BitBoard.contains_buildFromPred, attacks_congr hOccCongr, rook_attacks_color_indep]
              rw [rook_attacks_color_indep] at hRevAtt
              exact hRevAtt
          | pawn =>
              dsimp only
              let sqs := (pawn_power .white wk).andNot p.toPosAux.occupied_bb
              have hDstInPow : (pawn_power .white wk).contains dst = true := by
                unfold pawn_power
                rwa [← attacks_non_line_eq_power p.board .white .pawn rfl]
              have hDstInSqs : sqs.contains dst = true := by
                dsimp only [sqs]
                rw [BitBoard.contains_andNot, hDstInPow, hNotOcc]; rfl
              -- `pawn_power .white wk` has at most 1 square, so `sqs.firstSq = some dst`!
              have hPowUnique : ∀ s, (pawn_power .white wk).contains s = true → s = dst := by
                intro s hs
                unfold pawn_power power at hs hDstInPow
                rw [BitBoard.contains_buildFromPred] at hs hDstInPow
                unfold Spec.attacks Spec.stepDirs Spec.slideDirs Color.isBlack at hs hDstInPow
                simp only [Bool.false_eq_true, ↓reduceIte, List.any_cons, List.any_nil,
                  Bool.or_false, Bool.and_eq_true, beq_iff_eq] at hs hDstInPow
                apply eq_of_colInt_rowInt_eq <;> omega
              cases hFS : sqs.firstSq with
              | none =>
                  have hFalse := (BitBoard.firstSq_eq_none_iff sqs).mp hFS dst
                  rw [hDstInSqs] at hFalse; contradiction
              | some sq =>
                  have hSqIn : sqs.contains sq = true := BitBoard.firstSq_some_contains hFS
                  dsimp only [sqs] at hSqIn
                  rw [BitBoard.contains_andNot, Bool.and_eq_true] at hSqIn
                  have hSqEq : sq = dst := hPowUnique sq hSqIn.1
                  subst hSqEq
                  dsimp only
                  have hNoNifu : p.toPosAux.black_col_has_pawn sq = false := by
                    unfold PositionAux.black_col_has_pawn
                    dsimp only [FutsuuPos.toPosAux, FutsuuPos.toSpecPos]
                    rw [hBoard]
                    simpa using hc4
                  obtain ⟨hEqU, hEqU12⟩ :=
                    uchifuzume_kernel_eq_and_board_only hValid hBoard hEmpty hWChk' hBSafe'
                  simp [hNoNifu, hEqU, hEqU12, hNoUchi']

-- ============================================================================
-- 5. Two-Sided Hand Monotonicity (`mate_two_sided_monotone`)
-- ============================================================================

private theorem updateHandsOnMove_mono (mover : Color)
    (bh1 bh2 wh1 wh2 : MKey) (b : Square → Cell) (m : Movement)
    (hBh : bh2.geAll bh1 = true) (hWh : wh1.geAll wh2 = true) :
    (updateHandsOnMove mover bh2 wh2 b m).1.geAll (updateHandsOnMove mover bh1 wh1 b m).1 = true ∧
    (updateHandsOnMove mover bh1 wh1 b m).2.geAll (updateHandsOnMove mover bh2 wh2 b m).2 = true := by
  have hBhAll := (MKey.geAll_eq_true_iff bh2 bh1).mp hBh
  have hWhAll := (MKey.geAll_eq_true_iff wh1 wh2).mp hWh
  rw [MKey.geAll_eq_true_iff, MKey.geAll_eq_true_iff]
  unfold updateHandsOnMove
  cases mover <;> cases m with
  | drop d dk =>
      simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun k => ?_, fun k => ?_⟩
      all_goals
        try rw [MKey.kindCount_decKind, MKey.kindCount_decKind]
        have := hBhAll k; have := hBhAll dk; have := hWhAll k; have := hWhAll dk
        first | omega | (split <;> omega)
  | move s d pr =>
      dsimp only
      cases b d with
      | empty => exact ⟨hBhAll, hWhAll⟩
      | stone => exact ⟨hBhAll, hWhAll⟩
      | piece _ ck =>
          simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun k => ?_, fun k => ?_⟩
          all_goals
            try rw [MKey.kindCount_incKind, MKey.kindCount_incKind]
            have := hBhAll k; have := hBhAll ck.maybe_unpromote
            have := hWhAll k; have := hWhAll ck.maybe_unpromote
            first | omega | (split <;> omega)

/-- **Master Two-Sided Hand Monotonicity Theorem**:
    Adding pieces to Attacker's hand (`p'.blackHand ≥ p.blackHand`) and/or removing pieces
    from Defender's hand (`p'.whiteHand ≤ p.whiteHand`) on the same board preserves forced
    checkmate (`IsMateOr` and `IsMateAnd`). -/
theorem mate_two_sided_monotone :
    (∀ (p : FutsuuPos), IsMateOr p →
      ∀ (p' : FutsuuPos),
        ValidFutsuuBlackPos p →
        p'.board = p.board →
        p'.turn = p.turn →
        p'.blackHand.geAll p.blackHand = true →
        p.whiteHand.geAll p'.whiteHand = true →
        IsMateOr p') ∧
    (∀ (q : FutsuuPos), IsMateAnd q →
      ∀ (q' : FutsuuPos),
        ValidFutsuuWhitePos q →
        q'.board = q.board →
        q'.turn = q.turn →
        q'.blackHand.geAll q.blackHand = true →
        q.whiteHand.geAll q'.whiteHand = true →
        IsMateAnd q') := by
  let motiveOr : ∀ (p : FutsuuPos), IsMateOr p → Prop := fun p _ =>
    ∀ (p' : FutsuuPos),
      ValidFutsuuBlackPos p →
      p'.board = p.board →
      p'.turn = p.turn →
      p'.blackHand.geAll p.blackHand = true →
      p.whiteHand.geAll p'.whiteHand = true →
      IsMateOr p'
  let motiveAnd : ∀ (q : FutsuuPos), IsMateAnd q → Prop := fun q _ =>
    ∀ (q' : FutsuuPos),
      ValidFutsuuWhitePos q →
      q'.board = q.board →
      q'.turn = q.turn →
      q'.blackHand.geAll q.blackHand = true →
      q.whiteHand.geAll q'.whiteHand = true →
      IsMateAnd q'
  have stepOr : ∀ {p : FutsuuPos} (m : Movement) (q : FutsuuPos)
      (hChk : applyBlackFutsuuCheck p m = some q)
      (hMAnd : IsMateAnd q)
      (ihAnd : motiveAnd q hMAnd),
      motiveOr p (IsMateOr.step m q hChk hMAnd) := by
    intro p m q hChk _ ihAnd p' hVP hB hT hBh hWh
    obtain ⟨hVQ, _⟩ := applyBlackFutsuuCheck_preserve hVP hChk
    have hBhAll := (MKey.geAll_eq_true_iff p'.blackHand p.blackHand).mp hBh
    have hLegP : IsLegalFutsuuCheck p m :=
      (applyBlackFutsuuCheck_isSome_iff p m).mp (by simp [hChk])
    unfold IsLegalFutsuuCheck isLegalFutsuuCheckB at hLegP
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLegP
    rcases hLegP with ⟨⟨hTurnB, hSpecP⟩, hNoUchiP⟩
    have hAppEq : Spec.applyBlackMove p'.toSpecPos m = Spec.applyBlackMove p.toSpecPos m := by
      cases m with
      | move s d pr =>
          unfold Spec.applyBlackMove; simp [hB]
      | drop d dk =>
          unfold Spec.isLegalCheckB at hSpecP
          unfold Spec.applyBlackMove at hSpecP ⊢
          dsimp only at hSpecP ⊢
          cases hk1 : dk.isHandKind with
          | false => simp [hk1] at hSpecP
          | true =>
              cases hk2 : p.toSpecPos.blackHand dk with
              | false => simp [hk1, hk2] at hSpecP
              | true =>
                  have hCnt : p.blackHand.kindCount dk > 0 := by
                    dsimp only [FutsuuPos.toSpecPos] at hk2
                    exact of_decide_eq_true hk2
                  have hHk2' : p'.toSpecPos.blackHand dk = true := by
                    dsimp only [FutsuuPos.toSpecPos]
                    exact decide_eq_true (by have := hBhAll dk; omega)
                  have hBSpec : p'.toSpecPos.board = p.toSpecPos.board := hB
                  rw [hHk2', hBSpec]
    have hSpecP' : Spec.isLegalCheckB p'.toSpecPos m = true := by
      unfold Spec.isLegalCheckB at hSpecP ⊢
      rw [hAppEq]; exact hSpecP
    have hNoUchiP' : isUchifuzumeB p' m = false := by
      cases m with
      | move _ _ _ => rfl
      | drop d dk =>
          cases dk with
          | pawn =>
              obtain ⟨hEmp, hWC, hBS⟩ := pawn_drop_legal_unpack hSpecP
              obtain ⟨_, hEqU⟩ := uchifuzume_kernel_eq_and_board_only hVP hB.symm hEmp hWC hBS
              rw [← hEqU]; exact hNoUchiP
          | _ => rfl
    have hLegP' : isLegalFutsuuCheckB p' m = true := by
      unfold isLegalFutsuuCheckB
      rw [hT, hTurnB, hSpecP', hNoUchiP']
      rfl
    unfold applyBlackFutsuuCheck at hChk
    have hLegPB : isLegalFutsuuCheckB p m = true := by
      unfold isLegalFutsuuCheckB; simp [hTurnB, hSpecP, hNoUchiP]
    simp only [hLegPB, ↓reduceIte] at hChk
    cases hAppP : Spec.applyBlackMove p.toSpecPos m with
    | none => rw [hAppP] at hChk; contradiction
    | some board' =>
        rw [hAppP] at hChk
        simp only [Option.some.injEq] at hChk
        let q' : FutsuuPos := {
          board := board'
          blackHand := (updateHandsOnMove .black p'.blackHand p'.whiteHand p.board m).1
          whiteHand := (updateHandsOnMove .black p'.blackHand p'.whiteHand p.board m).2
          turn := .white
        }
        have hChk' : applyBlackFutsuuCheck p' m = some q' := by
          unfold applyBlackFutsuuCheck
          simp [hLegP', hAppEq, hAppP, hB, q']
        obtain ⟨hBhNext, hWhNext⟩ :=
          updateHandsOnMove_mono .black p.blackHand p'.blackHand p.whiteHand p'.whiteHand p.board m hBh hWh
        refine IsMateOr.step m q' hChk' (ihAnd q' hVQ ?_ ?_ ?_ ?_)
        · rw [← hChk]
        · rw [← hChk]
        · rw [← hChk]; exact hBhNext
        · rw [← hChk]; exact hWhNext
  have stepAnd : ∀ {q : FutsuuPos}
      (hAll : ∀ m p1, applyWhiteFutsuuEvasion q m = some p1 → IsMateOr p1)
      (ihOr : ∀ m p1 (h : applyWhiteFutsuuEvasion q m = some p1), motiveOr p1 (hAll m p1 h)),
      motiveAnd q (IsMateAnd.step hAll) := by
    intro q _ ihOr q' hVQ hB hT hBh hWh
    have hWhAll := (MKey.geAll_eq_true_iff q.whiteHand q'.whiteHand).mp hWh
    refine IsMateAnd.step (fun m p1' hEv' => ?_)
    have hLegQ' : IsLegalFutsuuEvasion q' m :=
      (applyWhiteFutsuuEvasion_isSome_iff q' m).mp (by simp [hEv'])
    unfold IsLegalFutsuuEvasion isLegalFutsuuEvasionB at hLegQ'
    rw [Bool.and_eq_true] at hLegQ'
    rcases hLegQ' with ⟨_, hSpecQ'⟩
    have hAppEq : Spec.applyTurnMove q.toSpecPos m = Spec.applyTurnMove q'.toSpecPos m := by
      cases m with
      | move s d pr =>
          unfold Spec.applyTurnMove
          simp [hB, hT]
      | drop d dk =>
          unfold Spec.isLegalEvasionB at hSpecQ'
          unfold Spec.applyTurnMove Spec.hasHand at hSpecQ' ⊢
          dsimp only [FutsuuPos.toSpecPos] at hSpecQ' ⊢
          rw [hT, hVQ.turnIsWhite] at hSpecQ' ⊢
          simp only [Color.isBlack, Bool.false_eq_true, ↓reduceIte] at hSpecQ' ⊢
          cases hk1 : dk.isHandKind with
          | false => simp [hk1] at hSpecQ'
          | true =>
              cases hk2 : decide (q'.whiteHand.kindCount dk > 0) with
              | false => simp [hk1, hk2] at hSpecQ'
              | true =>
                  have hCnt' : q'.whiteHand.kindCount dk > 0 := of_decide_eq_true hk2
                  have hCntQ : q.whiteHand.kindCount dk > 0 := by have := hWhAll dk; omega
                  simp [hCntQ, hB]
    have hSpecQ : Spec.isLegalEvasionB q.toSpecPos false m = true := by
      unfold Spec.isLegalEvasionB at hSpecQ' ⊢
      rw [FutsuuPos.toSpecPos_turn, hT, hVQ.turnIsWhite] at hSpecQ'
      rw [hAppEq, FutsuuPos.toSpecPos_turn, hVQ.turnIsWhite]
      exact hSpecQ'
    have hLegQB : isLegalFutsuuEvasionB q m = true := by
      unfold isLegalFutsuuEvasionB
      simp [hVQ.turnIsWhite, hSpecQ]
    have hLegQ'B : isLegalFutsuuEvasionB q' m = true := by
      unfold isLegalFutsuuEvasionB
      simp [hT, hVQ.turnIsWhite, hSpecQ']
    unfold applyWhiteFutsuuEvasion at hEv'
    simp only [hLegQ'B, ↓reduceIte] at hEv'
    cases hAppQ' : Spec.applyTurnMove q'.toSpecPos m with
    | none => rw [hAppQ'] at hEv'; contradiction
    | some board' =>
        rw [hAppQ'] at hEv'
        simp only [Option.some.injEq] at hEv'
        let p1 : FutsuuPos := {
          board := board'
          blackHand := (updateHandsOnMove .white q.blackHand q.whiteHand q.board m).1
          whiteHand := (updateHandsOnMove .white q.blackHand q.whiteHand q.board m).2
          turn := .black
        }
        have hEv : applyWhiteFutsuuEvasion q m = some p1 := by
          unfold applyWhiteFutsuuEvasion
          simp [hLegQB, hAppEq, hAppQ', p1]
        obtain ⟨hVP1, _⟩ := applyWhiteFutsuuEvasion_preserve hVQ hEv
        obtain ⟨hBhNext, hWhNext⟩ :=
          updateHandsOnMove_mono .white q.blackHand q'.blackHand q.whiteHand q'.whiteHand q.board m hBh hWh
        refine ihOr m p1 hEv p1' hVP1 ?_ ?_ ?_ ?_
        · rw [← hEv']
        · rw [← hEv']
        · rw [← hEv']; simp only [hB]; exact hBhNext
        · rw [← hEv']; simp only [hB]; exact hWhNext
  exact ⟨fun p hM => @IsMateOr.rec motiveOr motiveAnd stepOr stepAnd p hM,
         fun q hM => @IsMateAnd.rec motiveOr motiveAnd stepOr stepAnd q hM⟩

-- ============================================================================
-- 8. Exact Full-Position Equality (`Generated.same_board_pos`, `Generated.same_full_position`)
-- ============================================================================

private theorem cell_eq_of_layer_preds {c1 c2 : Cell}
    (hOcc : c1.isOccupied = c2.isOccupied)
    (hBlk : c1.isBlack = c2.isBlack)
    (hWht : c1.isWhite = c2.isWhite)
    (hKind : ∀ k : Kind, (c1.kind? == some k) = (c2.kind? == some k)) :
    c1 = c2 := by
  cases c1 with
  | empty =>
      cases c2 with
      | empty => rfl
      | stone => cases hOcc
      | piece _ _ => cases hOcc
  | stone =>
      cases c2 with
      | empty => cases hOcc
      | stone => rfl
      | piece col2 _ =>
          cases col2
          · cases hBlk
          · cases hWht
  | piece col1 k1 =>
      cases c2 with
      | empty => cases hOcc
      | stone =>
          cases col1
          · cases hBlk
          · cases hWht
      | piece col2 k2 =>
          have hColEq : col1 = col2 := by
            cases col1 <;> cases col2 <;> first | rfl | cases hBlk
          have hKEq : k1 = k2 := by
            have hk := hKind k1
            simp only [Cell.kind?, beq_self_eq_true] at hk
            exact (Option.some.inj (eq_of_beq hk.symm)).symm
          rw [hColEq, hKEq]

/-- `Generated.same_board_pos` holds iff the two 81-square boards are extensionally equal. -/
theorem same_board_pos_iff_board_eq (p q : FutsuuPos) :
    Generated.same_board_pos p.toPosAux q.toPosAux = true ↔ p.board = q.board := by
  constructor
  · intro h
    simp only [Generated.same_board_pos, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hOcc, hBlk⟩, hWht⟩, hPa⟩, hLa⟩, hKn⟩, hSi⟩, hGo⟩, hBi⟩, hRo⟩, hKi⟩,
      hPPa⟩, hPLa⟩, hPKn⟩, hPSi⟩, hPBi⟩, hPRo⟩
    funext sq
    have bbEq {f : PositionAux → BitBoard} (hf : f p.toPosAux = f q.toPosAux) :
        (f p.toPosAux).contains sq = (f q.toPosAux).contains sq :=
      congrArg (fun bb => bb.contains sq) hf
    have hOccSq := bbEq hOcc
    have hBlkSq := bbEq hBlk
    have hWhtSq := bbEq hWht
    simp only [PositionAux.occupied_bb, PositionAux.black_bb, PositionAux.white_bb,
      FutsuuPos.toPosAux, FutsuuPos.toSpecPos_board, BitBoard.contains_buildFromPred] at hOccSq hBlkSq hWhtSq
    apply cell_eq_of_layer_preds hOccSq hBlkSq hWhtSq
    intro k
    have hkBb : p.toPosAux.kind_bb k = q.toPosAux.kind_bb k := by
      cases k
      · exact hPa
      · exact hLa
      · exact hKn
      · exact hSi
      · exact hGo
      · exact hBi
      · exact hRo
      · exact hKi
      · exact hPPa
      · exact hPLa
      · exact hPKn
      · exact hPSi
      · exact hPBi
      · exact hPRo
    have hkSq := congrArg (fun bb => bb.contains sq) hkBb
    simpa only [PositionAux.kind_bb, FutsuuPos.toPosAux, FutsuuPos.toSpecPos_board,
      BitBoard.contains_buildFromPred] using hkSq
  · intro hB
    have hOcc : p.toPosAux.occupied_bb = q.toPosAux.occupied_bb := by
      simp [PositionAux.occupied_bb, FutsuuPos.toPosAux, hB]
    have hBlk : p.toPosAux.black_bb = q.toPosAux.black_bb := by
      simp [PositionAux.black_bb, FutsuuPos.toPosAux, hB]
    have hWht : p.toPosAux.white_bb = q.toPosAux.white_bb := by
      simp [PositionAux.white_bb, FutsuuPos.toPosAux, hB]
    have hK : ∀ k, p.toPosAux.kind_bb k = q.toPosAux.kind_bb k := by
      intro k; simp [PositionAux.kind_bb, FutsuuPos.toPosAux, hB]
    simp [Generated.same_board_pos, hOcc, hBlk, hWht, hK]

/-- `Generated.same_full_position` (transpiled directly from `futsuu_kernel.rs`) returns `true`
    iff `p = q` as complete `FutsuuPos` states `(board, blackHand, whiteHand, turn)`. -/
theorem same_full_position_iff_eq (p q : FutsuuPos) :
    Generated.same_full_position p.toPosAux p.blackHand p.whiteHand
      q.toPosAux q.blackHand q.whiteHand = true ↔ p = q := by
  constructor
  · intro h
    simp only [Generated.same_full_position, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hTurnB, hBhB⟩, hWhB⟩, hBoardB⟩
    have hTurn : p.turn = q.turn := by
      have ht := eq_of_beq hTurnB
      simpa [PositionAux.turn, FutsuuPos.toPosAux] using ht
    have hBh : p.blackHand = q.blackHand := eq_of_beq hBhB
    have hWh : p.whiteHand = q.whiteHand := eq_of_beq hWhB
    have hBoard : p.board = q.board := (same_board_pos_iff_board_eq p q).mp hBoardB
    cases p; cases q
    dsimp only at hBoard hBh hWh hTurn
    subst hBoard; subst hBh; subst hWh; subst hTurn
    rfl
  · rintro rfl
    have hBoardB : Generated.same_board_pos p.toPosAux p.toPosAux = true :=
      (same_board_pos_iff_board_eq p p).mpr rfl
    simp [Generated.same_full_position, hBoardB]

end Fmrs.Proofs
