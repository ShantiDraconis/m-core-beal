import MCore.OpenMath.BealQ10FourthFactorization

namespace MCore.OpenMath.BealQ10

def DarmonMerelPositive : Prop :=
  ∀ x y z p : Nat, 0 < x → 0 < y → 0 < z → 3 ≤ p →
    x ^ p + y ^ p = 2 * z ^ p → x = y

theorem extracted_progression (a c r s t : Int) (p : Nat)
    (hu : c - a = r ^ p) (hv : c + a = s ^ p)
    (hw : c ^ 2 + a ^ 2 = t ^ p) :
    (r ^ 2) ^ p + (s ^ 2) ^ p = 2 * t ^ p := by
  rw [← pow_mul, ← pow_mul]
  rw [Nat.mul_comm 2 p]
  rw [pow_mul, pow_mul]
  rw [← hu, ← hv, ← hw]
  ring

theorem extracted_factors_excluded (dm : DarmonMerelPositive)
    (a c r s t p : Nat) (ha : 0 < a)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hp : 3 ≤ p)
    (hu : (c : Int) - a = (r : Int) ^ p)
    (hv : (c : Int) + a = (s : Int) ^ p)
    (hw : (c : Int) ^ 2 + (a : Int) ^ 2 = (t : Int) ^ p) : False := by
  have hi := extracted_progression (a : Int) (c : Int) (r : Int) (s : Int) (t : Int) p hu hv hw
  have hn : (r ^ 2) ^ p + (s ^ 2) ^ p = 2 * t ^ p := by exact_mod_cast hi
  have he := dm (r ^ 2) (s ^ 2) t p (by positivity) (by positivity) ht hp hn
  have hrs : r = s := by nlinarith
  subst s
  omega

#print axioms MCore.OpenMath.BealQ10.extracted_progression
#print axioms MCore.OpenMath.BealQ10.extracted_factors_excluded
end MCore.OpenMath.BealQ10
