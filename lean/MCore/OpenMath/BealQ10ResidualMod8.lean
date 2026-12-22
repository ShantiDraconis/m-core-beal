import Mathlib

namespace MCore.OpenMath.BealQ10

theorem odd_square_mod8 (a : Nat) (ha : a % 2 = 1) :
    a ^ 2 % 8 = 1 := by
  have h : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := by simp [Nat.pow_mod]
  rw [h]
  have hb : a % 8 < 8 := Nat.mod_lt _ (by decide)
  have hp : a % 8 % 2 = 1 := by omega
  interval_cases (a % 8) <;> norm_num at *

theorem odd_power_mod8 (a k : Nat) (ha : a % 2 = 1) :
    a ^ (2*k+1) % 8 = a % 8 := by
  rw [pow_add, pow_mul, pow_one, Nat.mul_mod]
  have h : (a ^ 2) ^ k % 8 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih, odd_square_mod8 a ha]
  rw [h]
  simp

theorem residual_even_rhs_mod8 (a b c k l z : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hc : c % 2 = 0) (hz : 3 ≤ z)
    (he : a ^ (2*k+1) + b ^ (2*l+1) = c ^ z) :
    (a+b) % 8 = 0 := by
  have hcube : c ^ 3 % 8 = 0 := by
    have h : c ^ 3 % 8 = (c % 8) ^ 3 % 8 := by simp [Nat.pow_mod]
    rw [h]
    have hbnd : c % 8 < 8 := Nat.mod_lt _ (by decide)
    have hp : c % 8 % 2 = 0 := by omega
    interval_cases (c % 8) <;> norm_num at *
  have hcz : c ^ z % 8 = 0 := by
    have hs : z = 3 + (z-3) := by omega
    rw [hs, pow_add, Nat.mul_mod, hcube]
    simp
  have h := congrArg (fun n : Nat => n % 8) he
  change (a ^ (2*k+1) + b ^ (2*l+1)) % 8 = c ^ z % 8 at h
  rw [Nat.add_mod, odd_power_mod8 a k ha, odd_power_mod8 b l hb, hcz] at h
  rwa [Nat.add_mod]

#print axioms MCore.OpenMath.BealQ10.residual_even_rhs_mod8
end MCore.OpenMath.BealQ10
