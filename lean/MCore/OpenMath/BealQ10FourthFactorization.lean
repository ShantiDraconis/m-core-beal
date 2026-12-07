import MCore.OpenMath.BealQ10Mod4

namespace MCore.OpenMath.BealQ10

theorem fourth_difference_factorization (a c : Int) :
    c ^ 4 - a ^ 4 = (c - a) * (c + a) * (c ^ 2 + a ^ 2) := by
  ring

theorem fourth_endpoints_factorization (a b c p : Nat)
    (h : a ^ 4 + b ^ p = c ^ 4) :
    (b : Int) ^ p =
      ((c : Int) - a) * ((c : Int) + a) *
      ((c : Int) ^ 2 + (a : Int) ^ 2) := by
  have hi : (a : Int) ^ 4 + (b : Int) ^ p = (c : Int) ^ 4 := by
    exact_mod_cast h
  rw [← fourth_difference_factorization]
  linarith

theorem odd_fourth_endpoints_force_div16 (a b c p : Nat)
    (ha : a % 2 = 1) (hc : c % 2 = 1)
    (h : a ^ 4 + b ^ p = c ^ 4) :
    b ^ p % 16 = 0 := by
  have hm := congrArg (fun n : Nat => n % 16) h
  change (a ^ 4 + b ^ p) % 16 = c ^ 4 % 16 at hm
  rw [Nat.add_mod, fourth_mod16 a, fourth_mod16 c] at hm
  simp [ha, hc] at hm
  omega

#print axioms MCore.OpenMath.BealQ10.fourth_endpoints_factorization
#print axioms MCore.OpenMath.BealQ10.odd_fourth_endpoints_force_div16
end MCore.OpenMath.BealQ10
