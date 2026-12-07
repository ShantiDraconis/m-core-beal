import MCore.OpenMath.BealQ10Mod16

namespace MCore.OpenMath.BealQ10

theorem two_odd_fourths_excluded_all (a b c p : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hc : c % 2 = 0) (hp : 2 < p)
    (he : a ^ 4 + b ^ 4 = c ^ p) : False := by
  have ha16 : a ^ 4 % 16 = 1 := by simp [fourth_mod16, ha]
  have hb16 : b ^ 4 % 16 = 1 := by simp [fourth_mod16, hb]
  have ha4 : a ^ 4 % 4 = 1 := by omega
  have hb4 : b ^ 4 % 4 = 1 := by omega
  have hc4 : c ^ 2 % 4 = 0 := by
    have h : c ^ 2 % 4 = (c % 4) ^ 2 % 4 := by simp [Nat.pow_mod]
    rw [h]
    have hbnd : c % 4 < 4 := Nat.mod_lt _ (by decide)
    have hpar : c % 4 % 2 = 0 := by omega
    interval_cases (c % 4) <;> simp_all
  have hcp : c ^ p % 4 = 0 := by
    have hsplit : p = 2 + (p - 2) := by omega
    rw [hsplit, pow_add, Nat.mul_mod, hc4]
    simp
  have h := congrArg (fun n : Nat => n % 4) he
  change (a ^ 4 + b ^ 4) % 4 = c ^ p % 4 at h
  rw [Nat.add_mod, ha4, hb4, hcp] at h
  norm_num at h

#print axioms MCore.OpenMath.BealQ10.two_odd_fourths_excluded_all
end MCore.OpenMath.BealQ10
