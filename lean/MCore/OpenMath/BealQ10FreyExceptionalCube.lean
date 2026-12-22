import Mathlib

namespace MCore.OpenMath.BealQ10

theorem exceptional_exponent (e v : Nat)
    (he : 3 ≤ e) (hv : 1 ≤ v) (h : e*v < 4) :
    e = 3 ∧ v = 1 := by
  have h1 : e ≤ e*v := by
    calc
      e = e*1 := by simp
      _ ≤ e*v := Nat.mul_le_mul_left e hv
  have he3 : e = 3 := by omega
  subst e
  omega

theorem two_adic_branch_split (e v : Nat)
    (he : 3 ≤ e) (hv : 1 ≤ v) :
    4 ≤ e*v ∨ (e = 3 ∧ v = 1) := by
  by_cases h : 4 ≤ e*v
  · exact Or.inl h
  · exact Or.inr (exceptional_exponent e v he hv (by omega))

theorem exceptional_discriminant_value (e v : Nat)
    (he : 3 ≤ e) (hv : 1 ≤ v) (h : e*v < 4) :
    4+2*(e*v) = 10 := by
  obtain ⟨rfl,rfl⟩ := exceptional_exponent e v he hv h
  decide

#print axioms MCore.OpenMath.BealQ10.two_adic_branch_split
#print axioms MCore.OpenMath.BealQ10.exceptional_discriminant_value
end MCore.OpenMath.BealQ10
