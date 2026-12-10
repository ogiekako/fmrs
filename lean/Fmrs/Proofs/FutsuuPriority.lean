import Fmrs.FutsuuPrimitives
import Fmrs.Generated.FutsuuKernel

namespace Fmrs.Proofs

open Fmrs
open Fmrs.Generated

/-!
# Formal Verification of `futsuu` Priority Ordering & Mate-Length Update Rules (`FutsuuPriority.lean`)

Mechanically verifies all priority invariants of the transpiled `futsuu_kernel.rs` functions
across the entire input space (zero `sorry`s, standard axioms only):

1. **Bitwise Packing & Overflow Absence**:
   - Every packed field in `pack_and_sort_key_mt`, `pack_or_sort_key`, `pack_or_sort_key_mt`,
     and `pack_or_sort_key_pv` is pairwise disjoint (no bit collisions) and strictly fits in
     its Rust register width (`low < 2^64`, `key < 2^128`), ensuring exact equivalence between
     the `Nat` model and fixed-width Rust `u64`/`u128` arithmetic.
2. **Defender (AND-Node) Post-Search Priority (`pack_and_sort_key_mt`)**:
   - For proven children (`pn = 0`, matching `dn, is_rep, rep_plus1`):
     - **1st**: Longest resistance (`max sh` up to `8191`), strictly ahead of `inc`/`nouse2`/`tie15`.
     - **2nd**: Avoiding surplus pieces (`inc = false` before `inc = true`), strictly ahead of `nouse2`/`tie15`.
     - **3rd**: Fewer surplus pieces (`min nouse2` up to `63`), strictly ahead of `tie15`.
3. **Attacker (OR-Node) Priority (`pack_or_sort_key`, `pack_or_sort_key_mt`, `pack_or_sort_key_pv`)**:
   - Shortest mate (`min sh`) strictly precedes avoiding surplus (`!inc`) and `nouse2`;
     on exact `sh` ties, avoiding surplus (`inc = false`) strictly precedes `inc = true`.
4. **Transposition-Table Mate-Length Update (`tsumi_should_update_sh`)**:
   - When not forced (`force_sh = false ∨ existing_protect = true`), never worsens `sh`
     regardless of `hinc`, always accepts strictly shorter `sh`, and on equal `sh` updates
     iff `existing_hinc = true ∧ new_hinc = false`.
-/

-- ============================================================================
-- 1. Bitwise Packing Lemmas (`<<<`, `|||`, `&&&` ↔ Exact Linear Arithmetic)
-- ============================================================================

private theorem bool_ite_le_one (b : Bool) : (if b then 1 else 0) ≤ 1 := by
  cases b <;> decide

private theorem bool_not_ite_le_one (b : Bool) : (if b then 0 else 1) ≤ 1 := by
  cases b <;> decide

private theorem pow2_eq_two_mul_pred {m : Nat} (hm : 1 ≤ m) :
    2 ^ m = 2 * 2 ^ (m - 1) := by
  have heq : m = (m - 1) + 1 := by omega
  calc 2 ^ m = 2 ^ ((m - 1) + 1) := by rw [← heq]
    _ = 2 ^ (m - 1) * 2 := Nat.pow_succ 2 (m - 1)
    _ = 2 * 2 ^ (m - 1) := Nat.mul_comm _ _

private theorem nat_testBit_mul_pow2_lt {q k i : Nat} (hi : i < k) :
    (q * 2 ^ k).testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
  have hpow2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := pow2_eq_two_mul_pred (by omega)
  have hdiv : q * 2 ^ k / 2 ^ i = q * 2 ^ (k - i) := by
    have hmul : q * 2 ^ k = (q * 2 ^ (k - i)) * 2 ^ i := by
      rw [hpow]; ac_rfl
    rw [hmul, Nat.mul_div_cancel _ (Nat.two_pow_pos i)]
  rw [hdiv, hpow2, show q * (2 * 2 ^ (k - i - 1)) = (q * 2 ^ (k - i - 1)) * 2 by ac_rfl]
  simp

private theorem nat_testBit_lt_pow2 {y k i : Nat} (hy : y < 2 ^ k) (hi : k ≤ i) :
    y.testBit i = false := by
  have hlt : y < 2 ^ i := Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hi)
  exact Nat.testBit_lt_two_pow hlt

private theorem nat_lor_mul_pow2_eq_add {q y k : Nat} (hy : y < 2 ^ k) :
    (q * 2 ^ k) ||| y = q * 2 ^ k + y := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < k
  · have hq0 : (q * 2 ^ k).testBit i = false := nat_testBit_mul_pow2_lt hi
    rw [hq0, Bool.false_or]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
    have hpow2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := pow2_eq_two_mul_pred (by omega)
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (q * 2 ^ k + y) / 2 ^ i = q * 2 ^ (k - i) + y / 2 ^ i := by
      have hmul : q * 2 ^ k = 2 ^ i * (q * 2 ^ (k - i)) := by
        rw [hpow]; ac_rfl
      rw [hmul, Nat.mul_add_div (Nat.two_pow_pos i)]
    rw [hdiv, hpow2]
    have hmod : (q * (2 * 2 ^ (k - i - 1)) + y / 2 ^ i) % 2 = (y / 2 ^ i) % 2 := by
      have : q * (2 * 2 ^ (k - i - 1)) = (q * 2 ^ (k - i - 1)) * 2 := by ac_rfl
      rw [this, Nat.mul_add_mod_self_right]
    rw [hmod]
  · have hge : k ≤ i := Nat.le_of_not_lt hi
    have hy0 : y.testBit i = false := nat_testBit_lt_pow2 hy hge
    rw [hy0, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have hdiv1 : (q * 2 ^ k + y) / 2 ^ i = q / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm q (2 ^ k),
        Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hy, Nat.add_zero]
    have hdiv2 : (q * 2 ^ k) / 2 ^ i = q / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
    rw [hdiv1, hdiv2]

private theorem nat_land_mask_lt {a k : Nat} :
    a &&& (2 ^ k - 1) < 2 ^ k := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt a (Nat.two_pow_pos k)

-- ============================================================================
-- 2. Linear Decomposition & Overflow-Freedom of Packed Sort Keys
-- ============================================================================

private theorem pack_and_sort_key_mt_linear_aux
    (dn is_rep_bit inv_rep pn sh_ord inc_bit nouse2 tie : Nat)
    (_hdn : dn ≤ 524287) (hrep : is_rep_bit ≤ 1) (hinv : inv_rep ≤ 65535)
    (hpn : pn ≤ 524287) (hsh : sh_ord ≤ 8191) (hinc : inc_bit ≤ 1)
    (hno : nouse2 ≤ 63) (htie : tie < 2 ^ 15) :
    (dn <<< 84 ||| is_rep_bit <<< 82 ||| inv_rep <<< 66 ||| pn <<< 36 |||
      (sh_ord <<< 22 ||| inc_bit <<< 21 ||| nouse2 <<< 15 ||| tie)) =
      dn * 2 ^ 84 + is_rep_bit * 2 ^ 82 + inv_rep * 2 ^ 66 + pn * 2 ^ 36 +
      sh_ord * 2 ^ 22 + inc_bit * 2 ^ 21 + nouse2 * 2 ^ 15 + tie := by
  simp only [Nat.shiftLeft_eq]
  have h1 : sh_ord * 2 ^ 22 ||| inc_bit * 2 ^ 21 = sh_ord * 2 ^ 22 + inc_bit * 2 ^ 21 :=
    nat_lor_mul_pow2_eq_add (k := 22) (by omega)
  have h2 : (sh_ord * 2 ^ 22 + inc_bit * 2 ^ 21) ||| nouse2 * 2 ^ 15 =
      sh_ord * 2 ^ 22 + inc_bit * 2 ^ 21 + nouse2 * 2 ^ 15 := by
    have heq : sh_ord * 2 ^ 22 + inc_bit * 2 ^ 21 = (sh_ord * 2 + inc_bit) * 2 ^ 21 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 21) (by omega)]
  have h3 : (sh_ord * 2 ^ 22 + inc_bit * 2 ^ 21 + nouse2 * 2 ^ 15) ||| tie =
      sh_ord * 2 ^ 22 + inc_bit * 2 ^ 21 + nouse2 * 2 ^ 15 + tie := by
    have heq : sh_ord * 2 ^ 22 + inc_bit * 2 ^ 21 + nouse2 * 2 ^ 15 =
        (sh_ord * 128 + inc_bit * 64 + nouse2) * 2 ^ 15 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 15) htie]
  have h4 : dn * 2 ^ 84 ||| is_rep_bit * 2 ^ 82 = dn * 2 ^ 84 + is_rep_bit * 2 ^ 82 :=
    nat_lor_mul_pow2_eq_add (k := 84) (by omega)
  have h5 : (dn * 2 ^ 84 + is_rep_bit * 2 ^ 82) ||| inv_rep * 2 ^ 66 =
      dn * 2 ^ 84 + is_rep_bit * 2 ^ 82 + inv_rep * 2 ^ 66 := by
    have heq : dn * 2 ^ 84 + is_rep_bit * 2 ^ 82 = (dn * 4 + is_rep_bit) * 2 ^ 82 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 82) (by omega)]
  have h6 : (dn * 2 ^ 84 + is_rep_bit * 2 ^ 82 + inv_rep * 2 ^ 66) ||| pn * 2 ^ 36 =
      dn * 2 ^ 84 + is_rep_bit * 2 ^ 82 + inv_rep * 2 ^ 66 + pn * 2 ^ 36 := by
    have heq : dn * 2 ^ 84 + is_rep_bit * 2 ^ 82 + inv_rep * 2 ^ 66 =
        (dn * 2 ^ 18 + is_rep_bit * 2 ^ 16 + inv_rep) * 2 ^ 66 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 66) (by omega)]
  have hlow_lt : sh_ord * 2 ^ 22 + inc_bit * 2 ^ 21 + nouse2 * 2 ^ 15 + tie < 2 ^ 36 := by omega
  have h7 : (dn * 2 ^ 84 + is_rep_bit * 2 ^ 82 + inv_rep * 2 ^ 66 + pn * 2 ^ 36) |||
      (sh_ord * 2 ^ 22 + inc_bit * 2 ^ 21 + nouse2 * 2 ^ 15 + tie) =
      dn * 2 ^ 84 + is_rep_bit * 2 ^ 82 + inv_rep * 2 ^ 66 + pn * 2 ^ 36 +
      (sh_ord * 2 ^ 22 + inc_bit * 2 ^ 21 + nouse2 * 2 ^ 15 + tie) := by
    have heq : dn * 2 ^ 84 + is_rep_bit * 2 ^ 82 + inv_rep * 2 ^ 66 + pn * 2 ^ 36 =
        (dn * 2 ^ 48 + is_rep_bit * 2 ^ 46 + inv_rep * 2 ^ 30 + pn) * 2 ^ 36 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 36) hlow_lt]
  rw [h1, h2, h3, h4, h5, h6, h7]
  omega

private theorem pack_and_sort_key_mt_linear
    (dn_raw : Nat) (is_rep : Bool) (rep_plus1 pn_raw sh_raw : Nat)
    (inc : Bool) (nouse2_raw tie15 : Nat) :
    pack_and_sort_key_mt dn_raw is_rep rep_plus1 pn_raw sh_raw inc nouse2_raw tie15 =
      dn_raw.min INFINATE * 2 ^ 84 + (if is_rep then 1 else 0) * 2 ^ 82 +
      (65535 - rep_plus1) * 2 ^ 66 + pn_raw.min INFINATE * 2 ^ 36 +
      (if pn_raw == 0 then 8191 - sh_raw.min 8191 else sh_raw.min 8191) * 2 ^ 22 +
      (if inc then 1 else 0) * 2 ^ 21 + nouse2_raw.min 63 * 2 ^ 15 + (tie15 &&& 32767) := by
  unfold pack_and_sort_key_mt u64_from u128_from
  dsimp only
  apply pack_and_sort_key_mt_linear_aux
  · exact Nat.min_le_right _ _
  · exact bool_ite_le_one is_rep
  · exact Nat.sub_le _ _
  · exact Nat.min_le_right _ _
  · have : sh_raw.min 8191 ≤ 8191 := Nat.min_le_right _ _
    split <;> omega
  · exact bool_ite_le_one inc
  · exact Nat.min_le_right _ _
  · exact nat_land_mask_lt (a := tie15) (k := 15)

/-- `pack_and_sort_key_mt` never overflows `u128`. -/
theorem pack_and_sort_key_mt_lt_u128
    (dn_raw : Nat) (is_rep : Bool) (rep_plus1 pn_raw sh_raw : Nat)
    (inc : Bool) (nouse2_raw tie15 : Nat) :
    pack_and_sort_key_mt dn_raw is_rep rep_plus1 pn_raw sh_raw inc nouse2_raw tie15 < 2 ^ 128 := by
  rw [pack_and_sort_key_mt_linear]
  have hdn : dn_raw.min INFINATE ≤ 524287 := Nat.min_le_right _ _
  have hpn : pn_raw.min INFINATE ≤ 524287 := Nat.min_le_right _ _
  have hrep : (if is_rep then 1 else 0) ≤ 1 := bool_ite_le_one is_rep
  have hinc : (if inc then 1 else 0) ≤ 1 := bool_ite_le_one inc
  have hno : nouse2_raw.min 63 ≤ 63 := Nat.min_le_right _ _
  have hshc : sh_raw.min 8191 ≤ 8191 := Nat.min_le_right _ _
  have hsh : (if pn_raw == 0 then 8191 - sh_raw.min 8191 else sh_raw.min 8191) ≤ 8191 := by
    split <;> omega
  have htie : tie15 &&& 32767 < 2 ^ 15 := nat_land_mask_lt (a := tie15) (k := 15)
  omega

-- ============================================================================
-- 3. Defender (AND-Node) Post-Search Priority Theorems (`pack_and_sort_key_mt`)
-- ============================================================================

/-- **Defender 1st Priority (Longest Resistance)**:
    For proven children (`pn = 0`, matching `dn, is_rep, rep_plus1`), a strictly longer
    resistance `sh1 > sh2` (within the 13-bit range `sh1 ≤ 8191`) ALWAYS sorts before `sh2`,
    regardless of `inc` (surplus pieces), `nouse2`, or `tie15`. -/
theorem pack_and_sort_key_mt_longest_first
    (dn_raw : Nat) (is_rep : Bool) (rep_plus1 : Nat)
    (sh1 sh2 : Nat) (hsh1 : sh1 ≤ 8191) (hgt : sh2 < sh1)
    (inc1 inc2 : Bool) (nouse2_1 nouse2_2 tie15_1 tie15_2 : Nat) :
    pack_and_sort_key_mt dn_raw is_rep rep_plus1 0 sh1 inc1 nouse2_1 tie15_1 <
    pack_and_sort_key_mt dn_raw is_rep rep_plus1 0 sh2 inc2 nouse2_2 tie15_2 := by
  rw [pack_and_sort_key_mt_linear, pack_and_sort_key_mt_linear]
  have hinc1 : (if inc1 then 1 else 0) ≤ 1 := bool_ite_le_one inc1
  have hinc2 : (if inc2 then 1 else 0) ≤ 1 := bool_ite_le_one inc2
  have hno1 : nouse2_1.min 63 ≤ 63 := Nat.min_le_right _ _
  have hno2 : nouse2_2.min 63 ≤ 63 := Nat.min_le_right _ _
  have htie1 : tie15_1 &&& 32767 < 2 ^ 15 := nat_land_mask_lt (a := tie15_1) (k := 15)
  have htie2 : tie15_2 &&& 32767 < 2 ^ 15 := nat_land_mask_lt (a := tie15_2) (k := 15)
  have hm1 : sh1.min 8191 = sh1 := Nat.min_eq_left hsh1
  have hm2 : sh2.min 8191 = sh2 := Nat.min_eq_left (by omega)
  rw [hm1, hm2]
  simp only [beq_self_eq_true, ↓reduceIte]
  omega

/-- **Defender 2nd Priority (Avoid Surplus on Equal Resistance)**:
    For equal `(dn, is_rep, rep_plus1, pn)` and equal clamped `sh`, avoiding surplus
    (`inc = false`) ALWAYS sorts before surplus (`inc = true`), regardless of `nouse2` or `tie15`. -/
theorem pack_and_sort_key_mt_avoid_surplus_second
    (dn_raw : Nat) (is_rep : Bool) (rep_plus1 pn_raw sh : Nat)
    (nouse2_1 nouse2_2 tie15_1 tie15_2 : Nat) :
    pack_and_sort_key_mt dn_raw is_rep rep_plus1 pn_raw sh false nouse2_1 tie15_1 <
    pack_and_sort_key_mt dn_raw is_rep rep_plus1 pn_raw sh true nouse2_2 tie15_2 := by
  rw [pack_and_sort_key_mt_linear, pack_and_sort_key_mt_linear]
  have hno1 : nouse2_1.min 63 ≤ 63 := Nat.min_le_right _ _
  have hno2 : nouse2_2.min 63 ≤ 63 := Nat.min_le_right _ _
  have htie1 : tie15_1 &&& 32767 < 2 ^ 15 := nat_land_mask_lt (a := tie15_1) (k := 15)
  have htie2 : tie15_2 &&& 32767 < 2 ^ 15 := nat_land_mask_lt (a := tie15_2) (k := 15)
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- **Defender 3rd Priority (Fewer Surplus Pieces on Equal `sh` and `inc`)**:
    For equal `(dn, is_rep, rep_plus1, pn, sh, inc)`, strictly fewer surplus pieces
    (`nouse2_1 < nouse2_2 ≤ 63`) ALWAYS sorts first, regardless of `tie15`. -/
theorem pack_and_sort_key_mt_min_nouse2_third
    (dn_raw : Nat) (is_rep : Bool) (rep_plus1 pn_raw sh : Nat) (inc : Bool)
    (nouse2_1 nouse2_2 : Nat) (hno2 : nouse2_2 ≤ 63) (hlt : nouse2_1 < nouse2_2)
    (tie15_1 tie15_2 : Nat) :
    pack_and_sort_key_mt dn_raw is_rep rep_plus1 pn_raw sh inc nouse2_1 tie15_1 <
    pack_and_sort_key_mt dn_raw is_rep rep_plus1 pn_raw sh inc nouse2_2 tie15_2 := by
  rw [pack_and_sort_key_mt_linear, pack_and_sort_key_mt_linear]
  have htie1 : tie15_1 &&& 32767 < 2 ^ 15 := nat_land_mask_lt (a := tie15_1) (k := 15)
  have htie2 : tie15_2 &&& 32767 < 2 ^ 15 := nat_land_mask_lt (a := tie15_2) (k := 15)
  have hm1 : nouse2_1.min 63 = nouse2_1 := Nat.min_eq_left (by omega)
  have hm2 : nouse2_2.min 63 = nouse2_2 := Nat.min_eq_left hno2
  rw [hm1, hm2]
  omega

-- ============================================================================
-- 4. Attacker (OR-Node) Priority Theorems (`pack_or_sort_key`, `_mt`, `_pv`)
-- ============================================================================

private theorem pack_or_sort_key_linear_aux
    (pn dn not_imm sh inc_bit pr_bit cu_bit nouse2 tie : Nat)
    (hdn : dn ≤ 524287) (hni : not_imm ≤ 1) (hsh : sh ≤ 2047)
    (hinc : inc_bit ≤ 1) (hpr : pr_bit ≤ 1) (hcu : cu_bit ≤ 1)
    (hno : nouse2 ≤ 63) (htie : tie < 2 ^ 13) :
    (pn <<< 64 ||| dn <<< 36 |||
      (not_imm <<< 33 ||| sh <<< 22 ||| inc_bit <<< 21 ||| pr_bit <<< 20 |||
       cu_bit <<< 19 ||| nouse2 <<< 13 ||| tie)) =
      pn * 2 ^ 64 + dn * 2 ^ 36 + not_imm * 2 ^ 33 + sh * 2 ^ 22 +
      inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie := by
  simp only [Nat.shiftLeft_eq]
  have h1 : not_imm * 2 ^ 33 ||| sh * 2 ^ 22 = not_imm * 2 ^ 33 + sh * 2 ^ 22 :=
    nat_lor_mul_pow2_eq_add (k := 33) (by omega)
  have h2 : (not_imm * 2 ^ 33 + sh * 2 ^ 22) ||| inc_bit * 2 ^ 21 =
      not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 := by
    have heq : not_imm * 2 ^ 33 + sh * 2 ^ 22 = (not_imm * 2 ^ 11 + sh) * 2 ^ 22 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 22) (by omega)]
  have h3 : (not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21) ||| pr_bit * 2 ^ 20 =
      not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 := by
    have heq : not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 =
        (not_imm * 2 ^ 12 + sh * 2 + inc_bit) * 2 ^ 21 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 21) (by omega)]
  have h4 : (not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20) ||| cu_bit * 2 ^ 19 =
      not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 := by
    have heq : not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 =
        (not_imm * 2 ^ 13 + sh * 4 + inc_bit * 2 + pr_bit) * 2 ^ 20 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 20) (by omega)]
  have h5 : (not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19) ||| nouse2 * 2 ^ 13 =
      not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 := by
    have heq : not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 =
        (not_imm * 2 ^ 14 + sh * 8 + inc_bit * 4 + pr_bit * 2 + cu_bit) * 2 ^ 19 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 19) (by omega)]
  have h6 : (not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13) ||| tie =
      not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie := by
    have heq : not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 =
        (not_imm * 2 ^ 20 + sh * 2 ^ 9 + inc_bit * 2 ^ 8 + pr_bit * 2 ^ 7 + cu_bit * 2 ^ 6 + nouse2) * 2 ^ 13 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 13) htie]
  have h7 : pn * 2 ^ 64 ||| dn * 2 ^ 36 = pn * 2 ^ 64 + dn * 2 ^ 36 :=
    nat_lor_mul_pow2_eq_add (k := 64) (by omega)
  have hlow_lt : not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 +
      cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie < 2 ^ 36 := by omega
  have h8 : (pn * 2 ^ 64 + dn * 2 ^ 36) |||
      (not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie) =
      pn * 2 ^ 64 + dn * 2 ^ 36 +
      (not_imm * 2 ^ 33 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie) := by
    have heq : pn * 2 ^ 64 + dn * 2 ^ 36 = (pn * 2 ^ 28 + dn) * 2 ^ 36 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 36) hlow_lt]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  omega

private theorem pack_or_sort_key_linear
    (pn_raw dn_raw sh_raw : Nat) (inc pr cu : Bool) (nouse2_raw tie13 : Nat) :
    pack_or_sort_key pn_raw dn_raw sh_raw inc pr cu nouse2_raw tie13 =
      pn_raw.min INFINATE * 2 ^ 64 +
      (if (decide (pn_raw > 0) && decide (pn_raw < INFINATE)) then INFINATE - dn_raw.min INFINATE else dn_raw.min INFINATE) * 2 ^ 36 +
      (if (pn_raw == 0 && sh_raw == 0) then 0 else 1) * 2 ^ 33 +
      sh_raw.min 2047 * 2 ^ 22 + (if inc then 1 else 0) * 2 ^ 21 +
      (if pr then 1 else 0) * 2 ^ 20 + (if cu then 1 else 0) * 2 ^ 19 +
      nouse2_raw.min 63 * 2 ^ 13 + (tie13 &&& 8191) := by
  unfold pack_or_sort_key u64_from u128_from
  dsimp only
  apply pack_or_sort_key_linear_aux
  · have hdn_c : dn_raw.min INFINATE ≤ 524287 := Nat.min_le_right _ _
    simp only [INFINATE] at hdn_c ⊢; split <;> omega
  · exact bool_not_ite_le_one _
  · exact Nat.min_le_right _ _
  · exact bool_ite_le_one inc
  · exact bool_ite_le_one pr
  · exact bool_ite_le_one cu
  · exact Nat.min_le_right _ _
  · exact nat_land_mask_lt (a := tie13) (k := 13)

private theorem pack_or_sort_key_mt_linear_aux
    (pn dn not_imm sh inc_bit pr_bit cu_bit nouse2 tie : Nat)
    (hdn : dn ≤ 524287) (hni : not_imm ≤ 1) (hsh : sh ≤ 8191)
    (hinc : inc_bit ≤ 1) (hpr : pr_bit ≤ 1) (hcu : cu_bit ≤ 1)
    (hno : nouse2 ≤ 63) (htie : tie < 2 ^ 13) :
    (pn <<< 68 ||| dn <<< 38 |||
      (not_imm <<< 35 ||| sh <<< 22 ||| inc_bit <<< 21 ||| pr_bit <<< 20 |||
       cu_bit <<< 19 ||| nouse2 <<< 13 ||| tie)) =
      pn * 2 ^ 68 + dn * 2 ^ 38 + not_imm * 2 ^ 35 + sh * 2 ^ 22 +
      inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie := by
  simp only [Nat.shiftLeft_eq]
  have h1 : not_imm * 2 ^ 35 ||| sh * 2 ^ 22 = not_imm * 2 ^ 35 + sh * 2 ^ 22 :=
    nat_lor_mul_pow2_eq_add (k := 35) (by omega)
  have h2 : (not_imm * 2 ^ 35 + sh * 2 ^ 22) ||| inc_bit * 2 ^ 21 =
      not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 := by
    have heq : not_imm * 2 ^ 35 + sh * 2 ^ 22 = (not_imm * 2 ^ 13 + sh) * 2 ^ 22 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 22) (by omega)]
  have h3 : (not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21) ||| pr_bit * 2 ^ 20 =
      not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 := by
    have heq : not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 =
        (not_imm * 2 ^ 14 + sh * 2 + inc_bit) * 2 ^ 21 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 21) (by omega)]
  have h4 : (not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20) ||| cu_bit * 2 ^ 19 =
      not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 := by
    have heq : not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 =
        (not_imm * 2 ^ 15 + sh * 4 + inc_bit * 2 + pr_bit) * 2 ^ 20 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 20) (by omega)]
  have h5 : (not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19) ||| nouse2 * 2 ^ 13 =
      not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 := by
    have heq : not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 =
        (not_imm * 2 ^ 16 + sh * 8 + inc_bit * 4 + pr_bit * 2 + cu_bit) * 2 ^ 19 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 19) (by omega)]
  have h6 : (not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13) ||| tie =
      not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie := by
    have heq : not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 =
        (not_imm * 2 ^ 22 + sh * 2 ^ 9 + inc_bit * 2 ^ 8 + pr_bit * 2 ^ 7 + cu_bit * 2 ^ 6 + nouse2) * 2 ^ 13 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 13) htie]
  have h7 : pn * 2 ^ 68 ||| dn * 2 ^ 38 = pn * 2 ^ 68 + dn * 2 ^ 38 :=
    nat_lor_mul_pow2_eq_add (k := 68) (by omega)
  have hlow_lt : not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 +
      cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie < 2 ^ 38 := by omega
  have h8 : (pn * 2 ^ 68 + dn * 2 ^ 38) |||
      (not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie) =
      pn * 2 ^ 68 + dn * 2 ^ 38 +
      (not_imm * 2 ^ 35 + sh * 2 ^ 22 + inc_bit * 2 ^ 21 + pr_bit * 2 ^ 20 + cu_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie) := by
    have heq : pn * 2 ^ 68 + dn * 2 ^ 38 = (pn * 2 ^ 30 + dn) * 2 ^ 38 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 38) hlow_lt]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  omega

private theorem pack_or_sort_key_mt_linear
    (pn_raw dn_raw sh_raw : Nat) (inc pr cu : Bool) (nouse2_raw tie13 : Nat) :
    pack_or_sort_key_mt pn_raw dn_raw sh_raw inc pr cu nouse2_raw tie13 =
      pn_raw.min INFINATE * 2 ^ 68 +
      (if (decide (pn_raw > 0) && decide (pn_raw < INFINATE)) then INFINATE - dn_raw.min INFINATE else dn_raw.min INFINATE) * 2 ^ 38 +
      (if (pn_raw == 0 && sh_raw == 0) then 0 else 1) * 2 ^ 35 +
      sh_raw.min 8191 * 2 ^ 22 + (if inc then 1 else 0) * 2 ^ 21 +
      (if pr then 1 else 0) * 2 ^ 20 + (if cu then 1 else 0) * 2 ^ 19 +
      nouse2_raw.min 63 * 2 ^ 13 + (tie13 &&& 8191) := by
  unfold pack_or_sort_key_mt u64_from u128_from
  dsimp only
  apply pack_or_sort_key_mt_linear_aux
  · have hdn_c : dn_raw.min INFINATE ≤ 524287 := Nat.min_le_right _ _
    simp only [INFINATE] at hdn_c ⊢; split <;> omega
  · exact bool_not_ite_le_one _
  · exact Nat.min_le_right _ _
  · exact bool_ite_le_one inc
  · exact bool_ite_le_one pr
  · exact bool_ite_le_one cu
  · exact Nat.min_le_right _ _
  · exact nat_land_mask_lt (a := tie13) (k := 13)

private theorem pack_or_sort_key_pv_linear_aux
    (pn dn cu_bit not_imm not_pr sh inc_bit nouse2 tie : Nat)
    (hdn : dn ≤ 524287) (hcu : cu_bit ≤ 1) (hni : not_imm ≤ 1) (hnpr : not_pr ≤ 1)
    (hsh : sh ≤ 8191) (hinc : inc_bit ≤ 1) (hno : nouse2 ≤ 63) (htie : tie < 2 ^ 13) :
    (pn <<< 68 ||| dn <<< 38 |||
      (cu_bit <<< 35 ||| not_imm <<< 34 ||| not_pr <<< 33 ||| sh <<< 20 |||
       inc_bit <<< 19 ||| nouse2 <<< 13 ||| tie)) =
      pn * 2 ^ 68 + dn * 2 ^ 38 + cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 +
      not_pr * 2 ^ 33 + sh * 2 ^ 20 + inc_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie := by
  simp only [Nat.shiftLeft_eq]
  have h1 : cu_bit * 2 ^ 35 ||| not_imm * 2 ^ 34 = cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 :=
    nat_lor_mul_pow2_eq_add (k := 35) (by omega)
  have h2 : (cu_bit * 2 ^ 35 + not_imm * 2 ^ 34) ||| not_pr * 2 ^ 33 =
      cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 := by
    have heq : cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 = (cu_bit * 2 + not_imm) * 2 ^ 34 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 34) (by omega)]
  have h3 : (cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33) ||| sh * 2 ^ 20 =
      cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 + sh * 2 ^ 20 := by
    have heq : cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 =
        (cu_bit * 4 + not_imm * 2 + not_pr) * 2 ^ 33 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 33) (by omega)]
  have h4 : (cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 + sh * 2 ^ 20) ||| inc_bit * 2 ^ 19 =
      cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 + sh * 2 ^ 20 + inc_bit * 2 ^ 19 := by
    have heq : cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 + sh * 2 ^ 20 =
        (cu_bit * 2 ^ 15 + not_imm * 2 ^ 14 + not_pr * 2 ^ 13 + sh) * 2 ^ 20 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 20) (by omega)]
  have h5 : (cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 + sh * 2 ^ 20 + inc_bit * 2 ^ 19) ||| nouse2 * 2 ^ 13 =
      cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 + sh * 2 ^ 20 + inc_bit * 2 ^ 19 + nouse2 * 2 ^ 13 := by
    have heq : cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 + sh * 2 ^ 20 + inc_bit * 2 ^ 19 =
        (cu_bit * 2 ^ 16 + not_imm * 2 ^ 15 + not_pr * 2 ^ 14 + sh * 2 + inc_bit) * 2 ^ 19 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 19) (by omega)]
  have h6 : (cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 + sh * 2 ^ 20 + inc_bit * 2 ^ 19 + nouse2 * 2 ^ 13) ||| tie =
      cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 + sh * 2 ^ 20 + inc_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie := by
    have heq : cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 + sh * 2 ^ 20 + inc_bit * 2 ^ 19 + nouse2 * 2 ^ 13 =
        (cu_bit * 2 ^ 22 + not_imm * 2 ^ 21 + not_pr * 2 ^ 20 + sh * 2 ^ 7 + inc_bit * 2 ^ 6 + nouse2) * 2 ^ 13 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 13) htie]
  have h7 : pn * 2 ^ 68 ||| dn * 2 ^ 38 = pn * 2 ^ 68 + dn * 2 ^ 38 :=
    nat_lor_mul_pow2_eq_add (k := 68) (by omega)
  have hlow_lt : cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 + sh * 2 ^ 20 +
      inc_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie < 2 ^ 38 := by omega
  have h8 : (pn * 2 ^ 68 + dn * 2 ^ 38) |||
      (cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 + sh * 2 ^ 20 + inc_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie) =
      pn * 2 ^ 68 + dn * 2 ^ 38 +
      (cu_bit * 2 ^ 35 + not_imm * 2 ^ 34 + not_pr * 2 ^ 33 + sh * 2 ^ 20 + inc_bit * 2 ^ 19 + nouse2 * 2 ^ 13 + tie) := by
    have heq : pn * 2 ^ 68 + dn * 2 ^ 38 = (pn * 2 ^ 30 + dn) * 2 ^ 38 := by omega
    rw [heq, nat_lor_mul_pow2_eq_add (k := 38) hlow_lt]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  omega

private theorem pack_or_sort_key_pv_linear
    (pn_raw dn_raw sh_raw : Nat) (inc pr cu : Bool) (nouse2_raw tie13 : Nat) :
    pack_or_sort_key_pv pn_raw dn_raw sh_raw inc pr cu nouse2_raw tie13 =
      pn_raw.min INFINATE * 2 ^ 68 +
      (if (decide (pn_raw > 0) && decide (pn_raw < INFINATE)) then INFINATE - dn_raw.min INFINATE else dn_raw.min INFINATE) * 2 ^ 38 +
      (if cu then 1 else 0) * 2 ^ 35 + (if (pn_raw == 0 && sh_raw == 0) then 0 else 1) * 2 ^ 34 +
      (if pr then 0 else 1) * 2 ^ 33 + sh_raw.min 8191 * 2 ^ 20 +
      (if inc then 1 else 0) * 2 ^ 19 + nouse2_raw.min 63 * 2 ^ 13 + (tie13 &&& 8191) := by
  unfold pack_or_sort_key_pv u64_from u128_from
  dsimp only
  apply pack_or_sort_key_pv_linear_aux
  · have hdn_c : dn_raw.min INFINATE ≤ 524287 := Nat.min_le_right _ _
    simp only [INFINATE] at hdn_c ⊢; split <;> omega
  · exact bool_ite_le_one cu
  · exact bool_not_ite_le_one _
  · exact bool_not_ite_le_one pr
  · exact Nat.min_le_right _ _
  · exact bool_ite_le_one inc
  · exact Nat.min_le_right _ _
  · exact nat_land_mask_lt (a := tie13) (k := 13)

/-- `pack_or_sort_key` never overflows `u128`. -/
theorem pack_or_sort_key_lt_u128
    (pn_raw dn_raw sh_raw : Nat) (inc pr cu : Bool) (nouse2_raw tie13 : Nat) :
    pack_or_sort_key pn_raw dn_raw sh_raw inc pr cu nouse2_raw tie13 < 2 ^ 128 := by
  rw [pack_or_sort_key_linear]
  have hpn : pn_raw.min INFINATE ≤ 524287 := Nat.min_le_right _ _
  have hdn_c : dn_raw.min INFINATE ≤ 524287 := Nat.min_le_right _ _
  have hdn : (if (decide (pn_raw > 0) && decide (pn_raw < INFINATE)) then INFINATE - dn_raw.min INFINATE else dn_raw.min INFINATE) ≤ 524287 := by
    simp only [INFINATE] at hdn_c ⊢; split <;> omega
  have hni : (if (pn_raw == 0 && sh_raw == 0) then 0 else 1) ≤ 1 := bool_not_ite_le_one _
  have hsh : sh_raw.min 2047 ≤ 2047 := Nat.min_le_right _ _
  have hinc : (if inc then 1 else 0) ≤ 1 := bool_ite_le_one inc
  have hpr : (if pr then 1 else 0) ≤ 1 := bool_ite_le_one pr
  have hcu : (if cu then 1 else 0) ≤ 1 := bool_ite_le_one cu
  have hno : nouse2_raw.min 63 ≤ 63 := Nat.min_le_right _ _
  have htie : tie13 &&& 8191 < 2 ^ 13 := nat_land_mask_lt (a := tie13) (k := 13)
  omega

/-- `pack_or_sort_key_mt` never overflows `u128`. -/
theorem pack_or_sort_key_mt_lt_u128
    (pn_raw dn_raw sh_raw : Nat) (inc pr cu : Bool) (nouse2_raw tie13 : Nat) :
    pack_or_sort_key_mt pn_raw dn_raw sh_raw inc pr cu nouse2_raw tie13 < 2 ^ 128 := by
  rw [pack_or_sort_key_mt_linear]
  have hpn : pn_raw.min INFINATE ≤ 524287 := Nat.min_le_right _ _
  have hdn_c : dn_raw.min INFINATE ≤ 524287 := Nat.min_le_right _ _
  have hdn : (if (decide (pn_raw > 0) && decide (pn_raw < INFINATE)) then INFINATE - dn_raw.min INFINATE else dn_raw.min INFINATE) ≤ 524287 := by
    simp only [INFINATE] at hdn_c ⊢; split <;> omega
  have hni : (if (pn_raw == 0 && sh_raw == 0) then 0 else 1) ≤ 1 := bool_not_ite_le_one _
  have hsh : sh_raw.min 8191 ≤ 8191 := Nat.min_le_right _ _
  have hinc : (if inc then 1 else 0) ≤ 1 := bool_ite_le_one inc
  have hpr : (if pr then 1 else 0) ≤ 1 := bool_ite_le_one pr
  have hcu : (if cu then 1 else 0) ≤ 1 := bool_ite_le_one cu
  have hno : nouse2_raw.min 63 ≤ 63 := Nat.min_le_right _ _
  have htie : tie13 &&& 8191 < 2 ^ 13 := nat_land_mask_lt (a := tie13) (k := 13)
  omega

/-- `pack_or_sort_key_pv` never overflows `u128`. -/
theorem pack_or_sort_key_pv_lt_u128
    (pn_raw dn_raw sh_raw : Nat) (inc pr cu : Bool) (nouse2_raw tie13 : Nat) :
    pack_or_sort_key_pv pn_raw dn_raw sh_raw inc pr cu nouse2_raw tie13 < 2 ^ 128 := by
  rw [pack_or_sort_key_pv_linear]
  have hpn : pn_raw.min INFINATE ≤ 524287 := Nat.min_le_right _ _
  have hdn_c : dn_raw.min INFINATE ≤ 524287 := Nat.min_le_right _ _
  have hdn : (if (decide (pn_raw > 0) && decide (pn_raw < INFINATE)) then INFINATE - dn_raw.min INFINATE else dn_raw.min INFINATE) ≤ 524287 := by
    simp only [INFINATE] at hdn_c ⊢; split <;> omega
  have hcu : (if cu then 1 else 0) ≤ 1 := bool_ite_le_one cu
  have hni : (if (pn_raw == 0 && sh_raw == 0) then 0 else 1) ≤ 1 := bool_not_ite_le_one _
  have hnpr : (if pr then 0 else 1) ≤ 1 := bool_not_ite_le_one pr
  have hsh : sh_raw.min 8191 ≤ 8191 := Nat.min_le_right _ _
  have hinc : (if inc then 1 else 0) ≤ 1 := bool_ite_le_one inc
  have hno : nouse2_raw.min 63 ≤ 63 := Nat.min_le_right _ _
  have htie : tie13 &&& 8191 < 2 ^ 13 := nat_land_mask_lt (a := tie13) (k := 13)
  omega

/-- `pack_or_sort_key` strictly prioritizes shorter `sh` over `inc`, `pr`, `cu`, `nouse2`, `tie13`. -/
theorem pack_or_sort_key_shortest_first
    (pn_raw dn_raw sh1 sh2 : Nat) (hsh2 : sh2 ≤ 2047) (hlt : sh1 < sh2)
    (inc1 inc2 pr1 pr2 cu1 cu2 : Bool) (nouse2_1 nouse2_2 tie13_1 tie13_2 : Nat) :
    pack_or_sort_key pn_raw dn_raw sh1 inc1 pr1 cu1 nouse2_1 tie13_1 <
    pack_or_sort_key pn_raw dn_raw sh2 inc2 pr2 cu2 nouse2_2 tie13_2 := by
  rw [pack_or_sort_key_linear, pack_or_sort_key_linear]
  have hni1 : (if (pn_raw == 0 && sh1 == 0) then 0 else 1) ≤ 1 := bool_not_ite_le_one _
  have hinc1 : (if inc1 then 1 else 0) ≤ 1 := bool_ite_le_one inc1
  have hinc2 : (if inc2 then 1 else 0) ≤ 1 := bool_ite_le_one inc2
  have hpr1 : (if pr1 then 1 else 0) ≤ 1 := bool_ite_le_one pr1
  have hpr2 : (if pr2 then 1 else 0) ≤ 1 := bool_ite_le_one pr2
  have hcu1 : (if cu1 then 1 else 0) ≤ 1 := bool_ite_le_one cu1
  have hcu2 : (if cu2 then 1 else 0) ≤ 1 := bool_ite_le_one cu2
  have hno1 : nouse2_1.min 63 ≤ 63 := Nat.min_le_right _ _
  have hno2 : nouse2_2.min 63 ≤ 63 := Nat.min_le_right _ _
  have htie1 : tie13_1 &&& 8191 < 2 ^ 13 := nat_land_mask_lt (a := tie13_1) (k := 13)
  have htie2 : tie13_2 &&& 8191 < 2 ^ 13 := nat_land_mask_lt (a := tie13_2) (k := 13)
  have hm1 : sh1.min 2047 = sh1 := Nat.min_eq_left (by omega)
  have hm2 : sh2.min 2047 = sh2 := Nat.min_eq_left hsh2
  rw [hm1, hm2]
  have hsh2_ne : (sh2 == 0) = false := beq_false_of_ne (by omega)
  rw [hsh2_ne, Bool.and_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- `pack_or_sort_key_mt` strictly prioritizes shorter `sh` (up to 8191) over `inc`, `pr`, `cu`, `nouse2`, `tie13`. -/
theorem pack_or_sort_key_mt_shortest_first
    (pn_raw dn_raw sh1 sh2 : Nat) (hsh2 : sh2 ≤ 8191) (hlt : sh1 < sh2)
    (inc1 inc2 pr1 pr2 cu1 cu2 : Bool) (nouse2_1 nouse2_2 tie13_1 tie13_2 : Nat) :
    pack_or_sort_key_mt pn_raw dn_raw sh1 inc1 pr1 cu1 nouse2_1 tie13_1 <
    pack_or_sort_key_mt pn_raw dn_raw sh2 inc2 pr2 cu2 nouse2_2 tie13_2 := by
  rw [pack_or_sort_key_mt_linear, pack_or_sort_key_mt_linear]
  have hni1 : (if (pn_raw == 0 && sh1 == 0) then 0 else 1) ≤ 1 := bool_not_ite_le_one _
  have hinc1 : (if inc1 then 1 else 0) ≤ 1 := bool_ite_le_one inc1
  have hinc2 : (if inc2 then 1 else 0) ≤ 1 := bool_ite_le_one inc2
  have hpr1 : (if pr1 then 1 else 0) ≤ 1 := bool_ite_le_one pr1
  have hpr2 : (if pr2 then 1 else 0) ≤ 1 := bool_ite_le_one pr2
  have hcu1 : (if cu1 then 1 else 0) ≤ 1 := bool_ite_le_one cu1
  have hcu2 : (if cu2 then 1 else 0) ≤ 1 := bool_ite_le_one cu2
  have hno1 : nouse2_1.min 63 ≤ 63 := Nat.min_le_right _ _
  have hno2 : nouse2_2.min 63 ≤ 63 := Nat.min_le_right _ _
  have htie1 : tie13_1 &&& 8191 < 2 ^ 13 := nat_land_mask_lt (a := tie13_1) (k := 13)
  have htie2 : tie13_2 &&& 8191 < 2 ^ 13 := nat_land_mask_lt (a := tie13_2) (k := 13)
  have hm1 : sh1.min 8191 = sh1 := Nat.min_eq_left (by omega)
  have hm2 : sh2.min 8191 = sh2 := Nat.min_eq_left hsh2
  rw [hm1, hm2]
  have hsh2_ne : (sh2 == 0) = false := beq_false_of_ne (by omega)
  rw [hsh2_ne, Bool.and_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- `pack_or_sort_key_mt` prefers avoiding surplus (`inc = false`) on equal `sh`. -/
theorem pack_or_sort_key_mt_avoid_surplus_second
    (pn_raw dn_raw sh : Nat) (pr1 pr2 cu1 cu2 : Bool) (nouse2_1 nouse2_2 tie13_1 tie13_2 : Nat) :
    pack_or_sort_key_mt pn_raw dn_raw sh false pr1 cu1 nouse2_1 tie13_1 <
    pack_or_sort_key_mt pn_raw dn_raw sh true pr2 cu2 nouse2_2 tie13_2 := by
  rw [pack_or_sort_key_mt_linear, pack_or_sort_key_mt_linear]
  have hpr1 : (if pr1 then 1 else 0) ≤ 1 := bool_ite_le_one pr1
  have hpr2 : (if pr2 then 1 else 0) ≤ 1 := bool_ite_le_one pr2
  have hcu1 : (if cu1 then 1 else 0) ≤ 1 := bool_ite_le_one cu1
  have hcu2 : (if cu2 then 1 else 0) ≤ 1 := bool_ite_le_one cu2
  have hno1 : nouse2_1.min 63 ≤ 63 := Nat.min_le_right _ _
  have hno2 : nouse2_2.min 63 ≤ 63 := Nat.min_le_right _ _
  have htie1 : tie13_1 &&& 8191 < 2 ^ 13 := nat_land_mask_lt (a := tie13_1) (k := 13)
  have htie2 : tie13_2 &&& 8191 < 2 ^ 13 := nat_land_mask_lt (a := tie13_2) (k := 13)
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- `pack_or_sort_key_pv` strictly prioritizes shorter `sh` (up to 8191) over `inc`, `nouse2`, `tie13`
    (for equal `pn, dn, cu, pr`). -/
theorem pack_or_sort_key_pv_shortest_first
    (pn_raw dn_raw sh1 sh2 : Nat) (hsh2 : sh2 ≤ 8191) (hlt : sh1 < sh2)
    (inc1 inc2 : Bool) (pr cu : Bool) (nouse2_1 nouse2_2 tie13_1 tie13_2 : Nat) :
    pack_or_sort_key_pv pn_raw dn_raw sh1 inc1 pr cu nouse2_1 tie13_1 <
    pack_or_sort_key_pv pn_raw dn_raw sh2 inc2 pr cu nouse2_2 tie13_2 := by
  rw [pack_or_sort_key_pv_linear, pack_or_sort_key_pv_linear]
  have hni1 : (if (pn_raw == 0 && sh1 == 0) then 0 else 1) ≤ 1 := bool_not_ite_le_one _
  have hinc1 : (if inc1 then 1 else 0) ≤ 1 := bool_ite_le_one inc1
  have hinc2 : (if inc2 then 1 else 0) ≤ 1 := bool_ite_le_one inc2
  have hno1 : nouse2_1.min 63 ≤ 63 := Nat.min_le_right _ _
  have hno2 : nouse2_2.min 63 ≤ 63 := Nat.min_le_right _ _
  have htie1 : tie13_1 &&& 8191 < 2 ^ 13 := nat_land_mask_lt (a := tie13_1) (k := 13)
  have htie2 : tie13_2 &&& 8191 < 2 ^ 13 := nat_land_mask_lt (a := tie13_2) (k := 13)
  have hm1 : sh1.min 8191 = sh1 := Nat.min_eq_left (by omega)
  have hm2 : sh2.min 8191 = sh2 := Nat.min_eq_left hsh2
  rw [hm1, hm2]
  have hsh2_ne : (sh2 == 0) = false := beq_false_of_ne (by omega)
  rw [hsh2_ne, Bool.and_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- `pack_or_sort_key_pv` prefers avoiding surplus (`inc = false`) on equal `sh`. -/
theorem pack_or_sort_key_pv_avoid_surplus_second
    (pn_raw dn_raw sh : Nat) (pr cu : Bool) (nouse2_1 nouse2_2 tie13_1 tie13_2 : Nat) :
    pack_or_sort_key_pv pn_raw dn_raw sh false pr cu nouse2_1 tie13_1 <
    pack_or_sort_key_pv pn_raw dn_raw sh true pr cu nouse2_2 tie13_2 := by
  rw [pack_or_sort_key_pv_linear, pack_or_sort_key_pv_linear]
  have hno1 : nouse2_1.min 63 ≤ 63 := Nat.min_le_right _ _
  have hno2 : nouse2_2.min 63 ≤ 63 := Nat.min_le_right _ _
  have htie1 : tie13_1 &&& 8191 < 2 ^ 13 := nat_land_mask_lt (a := tie13_1) (k := 13)
  have htie2 : tie13_2 &&& 8191 < 2 ^ 13 := nat_land_mask_lt (a := tie13_2) (k := 13)
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

-- ============================================================================
-- 5. Transposition-Table Mate-Length Update Theorems (`tsumi_should_update_sh`)
-- ============================================================================

/-- When not forced (`force_sh = false ∨ existing_protect = true`), `tsumi_should_update_sh`
    NEVER overwrites an existing shorter `sh` with a strictly longer `new_sh`, regardless of `hinc`. -/
theorem tsumi_should_update_sh_never_worsens_sh
    (force_sh existing_protect : Bool) (existing_sh new_sh : Nat)
    (existing_hinc new_hinc : Bool)
    (hNotForced : force_sh = false ∨ existing_protect = true)
    (hWorse : existing_sh < new_sh) :
    tsumi_should_update_sh force_sh existing_protect existing_sh existing_hinc new_sh new_hinc = false := by
  unfold tsumi_should_update_sh
  have hne : (existing_sh == new_sh) = false := beq_false_of_ne (by omega)
  have hnotgt : decide (existing_sh > new_sh) = false := decide_eq_false (by omega)
  rcases hNotForced with rfl | rfl <;> simp [hne, hnotgt]

/-- Strictly shorter `new_sh < existing_sh` is always accepted by `tsumi_should_update_sh`. -/
theorem tsumi_should_update_sh_accepts_shorter
    (force_sh existing_protect : Bool) (existing_sh new_sh : Nat)
    (existing_hinc new_hinc : Bool)
    (hShorter : new_sh < existing_sh) :
    tsumi_should_update_sh force_sh existing_protect existing_sh existing_hinc new_sh new_hinc = true := by
  unfold tsumi_should_update_sh
  have hgt : decide (existing_sh > new_sh) = true := decide_eq_true hShorter
  simp [hgt]

/-- On equal `sh` (when not forced), `tsumi_should_update_sh` updates iff clearing surplus
    (`existing_hinc = true ∧ new_hinc = false`). -/
theorem tsumi_should_update_sh_tie_iff_clears_hinc
    (force_sh existing_protect : Bool) (sh : Nat)
    (existing_hinc new_hinc : Bool)
    (hNotForced : force_sh = false ∨ existing_protect = true) :
    tsumi_should_update_sh force_sh existing_protect sh existing_hinc sh new_hinc = true ↔
      (existing_hinc = true ∧ new_hinc = false) := by
  unfold tsumi_should_update_sh
  rcases hNotForced with rfl | rfl <;> cases existing_hinc <;> cases new_hinc <;> simp

-- ============================================================================
-- 6. Axiom Verification Guards (Standard Axioms Only)
-- ============================================================================

/-- info: 'Fmrs.Proofs.pack_and_sort_key_mt_lt_u128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pack_and_sort_key_mt_lt_u128

/-- info: 'Fmrs.Proofs.pack_and_sort_key_mt_longest_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pack_and_sort_key_mt_longest_first

/-- info: 'Fmrs.Proofs.pack_and_sort_key_mt_avoid_surplus_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pack_and_sort_key_mt_avoid_surplus_second

/-- info: 'Fmrs.Proofs.pack_and_sort_key_mt_min_nouse2_third' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pack_and_sort_key_mt_min_nouse2_third

/-- info: 'Fmrs.Proofs.pack_or_sort_key_lt_u128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pack_or_sort_key_lt_u128

/-- info: 'Fmrs.Proofs.pack_or_sort_key_mt_lt_u128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pack_or_sort_key_mt_lt_u128

/-- info: 'Fmrs.Proofs.pack_or_sort_key_pv_lt_u128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pack_or_sort_key_pv_lt_u128

/-- info: 'Fmrs.Proofs.pack_or_sort_key_shortest_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pack_or_sort_key_shortest_first

/-- info: 'Fmrs.Proofs.pack_or_sort_key_mt_shortest_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pack_or_sort_key_mt_shortest_first

/-- info: 'Fmrs.Proofs.pack_or_sort_key_mt_avoid_surplus_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pack_or_sort_key_mt_avoid_surplus_second

/-- info: 'Fmrs.Proofs.pack_or_sort_key_pv_shortest_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pack_or_sort_key_pv_shortest_first

/-- info: 'Fmrs.Proofs.pack_or_sort_key_pv_avoid_surplus_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pack_or_sort_key_pv_avoid_surplus_second

/-- info: 'Fmrs.Proofs.tsumi_should_update_sh_never_worsens_sh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tsumi_should_update_sh_never_worsens_sh

/-- info: 'Fmrs.Proofs.tsumi_should_update_sh_accepts_shorter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms tsumi_should_update_sh_accepts_shorter

/-- info: 'Fmrs.Proofs.tsumi_should_update_sh_tie_iff_clears_hinc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tsumi_should_update_sh_tie_iff_clears_hinc

end Fmrs.Proofs
