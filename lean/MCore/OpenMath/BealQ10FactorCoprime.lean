import MCore.OpenMath.BealQ10FourthFactorization

namespace MCore.OpenMath.BealQ10

theorem factor_prime_exclusion (a c q : Nat)
    (hca : a ≤ c) (hq : Nat.Prime q) (hodd : q ≠ 2)
    (hcop : Nat.Coprime a c) (hu : q ∣ c-a)
    (hv : q ∣ c+a) : False := by
  have hsum : q ∣ (c-a)+(c+a) := dvd_add hu hv
  have hc2 : q ∣ 2*c := by
    convert hsum using 1 <;> omega
  have hc : q ∣ c := by
    rcases hq.dvd_mul.mp hc2 with h | h
    · have hh := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h
      rcases hh with hh | hh
      · exact False.elim (by have := hq.two_le; omega)
      · exact False.elim (hodd hh)
    · exact h
  have ha : q ∣ a := by
    have hh : q ∣ c - (c-a) := Nat.dvd_sub hc hu
    convert hh using 1 <;> omega
  have hg : q ∣ Nat.gcd a c := Nat.dvd_gcd ha hc
  change Nat.gcd a c = 1 at hcop
  rw [hcop] at hg
  have hle := Nat.le_of_dvd (by decide : 0 < (1 : Nat)) hg
  have := hq.two_le
  omega

#print axioms MCore.OpenMath.BealQ10.factor_prime_exclusion
end MCore.OpenMath.BealQ10
