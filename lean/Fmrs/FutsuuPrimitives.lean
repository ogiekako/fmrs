import Fmrs.Primitives
import Fmrs.Generated.EvasionKernel

namespace Fmrs

/-- Layer 1 primitive mirroring `attack_prevent::has_evasion`: returns `true` iff
    `Generated.gen_evasions pos att should_return_check` emits at least one move. -/
def has_evasion (pos : PositionAux) (att : Attacker) (should_return_check : Bool) : Bool :=
  !(Generated.gen_evasions pos att should_return_check).isEmpty

@[simp] theorem has_evasion_eq_false_iff (pos : PositionAux) (att : Attacker) (b : Bool) :
    has_evasion pos att b = false ↔ Generated.gen_evasions pos att b = [] := by
  unfold has_evasion
  cases h : Generated.gen_evasions pos att b <;> simp

@[simp] theorem has_evasion_eq_true_iff (pos : PositionAux) (att : Attacker) (b : Bool) :
    has_evasion pos att b = true ↔ Generated.gen_evasions pos att b ≠ [] := by
  unfold has_evasion
  cases h : Generated.gen_evasions pos att b <;> simp

/-- Mirror of `futsuu::types::INFINATE` (`0x0007_FFFF = 524287`). -/
def INFINATE : Nat := 524287

/-- Lossless integer widening mirrors (`u64::from`, `u128::from` on unsigned integers). -/
@[inline] def u64_from (x : Nat) : Nat := x
@[inline] def u128_from (x : Nat) : Nat := x

end Fmrs
