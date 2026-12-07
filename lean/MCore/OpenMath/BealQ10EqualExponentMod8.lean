import MCore.OpenMath.BealQ10ResidualMod8

namespace MCore.OpenMath.BealQ10

theorem even_power_mod8 (a n : Nat) (ha : a % 2 = 0)
    (hn : 3 ≤ n) : a ^ n % 8 = 0 := by
  have hc : a ^ 3 % 8 = 0 := by
    have h : a ^ 3 % 8 = (a % 8) ^ 3 % 8 := by simp [Nat.pow_mod]
    rw [h]
    have hb : a % 8 < 8 := Nat.mod_lt _ (by decide)
    have hp : a % 8 % 2 = 0 := by omega
    interval_cases (a % 8) <;> norm_num at *
  calc
    a ^ n % 8 = a ^ (3 + (n-3)) % 8 := by congr 2 <;> omega
    _ = 0 := by rw [pow_add, Nat.mul_mod, hc]; simp

theorem residual_even_left_mod8 (a b c x k l : Nat)
    (ha : a % 2 = 0) (hb : b % 2 = 1) (hc : c % 2 = 1)
    (hx : 3 ≤ x)
    (he : a ^ x + b ^ (2*k+1) = c ^ (2*l+1)) :
    b % 8 = c % 8 := by
  have h := congrArg (fun n : Nat => n % 8) he
  change (a ^ x + b ^ (2*k+1)) % 8 = c ^ (2*l+1) % 8 at h
  rw [Nat.add_mod, even_power_mod8 a x ha hx,
    odd_power_mod8 b k hb, odd_power_mod8 c l hc] at h
  simpa using h

theorem residual_even_middle_mod8 (a b c y k l : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 0) (hc : c % 2 = 1)
    (hy : 3 ≤ y)
    (he : a ^ (2*k+1) + b ^ y = c ^ (2*l+1)) :
    a % 8 = c % 8 :=
  residual_even_left_mod8 b a c y k l hb ha hc hy
    (by simpa [Nat.add_comm] using he)

#print axioms MCore.OpenMath.BealQ10.residual_even_left_mod8
#print axioms MCore.OpenMath.BealQ10.residual_even_middle_mod8
end MCore.OpenMath.BealQ10
