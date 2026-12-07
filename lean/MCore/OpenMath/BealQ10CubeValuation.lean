import MCore.OpenMath.BealQ10FourthFactorization

namespace MCore.OpenMath.BealQ10

theorem cube_zero_mod16_implies_mod4 (b : Nat)
    (h : b ^ 3 % 16 = 0) : b % 4 = 0 := by
  have hr : b ^ 3 % 16 = (b % 16) ^ 3 % 16 := by
    simp [Nat.pow_mod]
  have hb : b % 16 < 16 := Nat.mod_lt _ (by decide)
  have hm : b % 16 % 4 = b % 4 := by omega
  rw [hr] at h
  rw [← hm]
  interval_cases (b % 16) <;> norm_num at *

theorem odd_fourth_endpoints_cube_mod4 (a b c : Nat)
    (ha : a % 2 = 1) (hc : c % 2 = 1)
    (he : a ^ 4 + b ^ 3 = c ^ 4) : b % 4 = 0 :=
  cube_zero_mod16_implies_mod4 b
    (odd_fourth_endpoints_force_div16 a b c 3 ha hc he)

#print axioms MCore.OpenMath.BealQ10.odd_fourth_endpoints_cube_mod4
end MCore.OpenMath.BealQ10
