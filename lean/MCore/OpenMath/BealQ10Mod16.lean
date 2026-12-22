import MCore.OpenMath.BealQ10FLT3Integration
import Mathlib

namespace MCore.OpenMath.BealQ10

theorem fourth_mod16 (a : Nat) :
    a ^ 4 % 16 = if a % 2 = 0 then 0 else 1 := by
  have h : a ^ 4 % 16 = (a % 16) ^ 4 % 16 := by
    simp [Nat.pow_mod]
  rw [h]
  have hb : a % 16 < 16 := Nat.mod_lt _ (by decide)
  have hp : a % 16 % 2 = a % 2 := by omega
  rw [← hp]
  interval_cases (a % 16) <;> decide

theorem even_large_power_mod16 (c p : Nat)
    (hc : c % 2 = 0) (hp : 4 ≤ p) : c ^ p % 16 = 0 := by
  have h4 : c ^ 4 % 16 = 0 := by simp [fourth_mod16, hc]
  have he : p = 4 + (p - 4) := by omega
  rw [he, pow_add, Nat.mul_mod, h4]
  simp

theorem two_odd_fourths_excluded (a b c p : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hc : c % 2 = 0) (hp : 4 ≤ p)
    (he : a ^ 4 + b ^ 4 = c ^ p) : False := by
  have h := congrArg (fun n : Nat => n % 16) he
  change (a ^ 4 + b ^ 4) % 16 = c ^ p % 16 at h
  rw [Nat.add_mod, fourth_mod16 a, fourth_mod16 b,
    even_large_power_mod16 c p hc hp] at h
  simp [ha, hb] at h

#print axioms MCore.OpenMath.BealQ10.two_odd_fourths_excluded
end MCore.OpenMath.BealQ10
