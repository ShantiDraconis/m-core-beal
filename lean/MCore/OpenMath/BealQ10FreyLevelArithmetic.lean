import MCore.OpenMath.BealQ10FreyInvariants
import Mathlib

namespace MCore.OpenMath.BealQ10

theorem discriminant_power_divisibility (a b c : Int) (x y z : Nat)
    (he : a^x+b^y=c^z) :
    a^(2*x) ∣ freyDelta (a^x) (b^y) ∧
    b^(2*y) ∣ freyDelta (a^x) (b^y) ∧
    c^(2*z) ∣ freyDelta (a^x) (b^y) := by
  rw [frey_delta_beal a b c x y z he]
  refine ⟨⟨16*b^(2*y)*c^(2*z), by ring⟩,
    ⟨16*a^(2*x)*c^(2*z), by ring⟩,
    ⟨16*a^(2*x)*b^(2*y), by ring⟩⟩

-- Arithmetic condition for removing a multiplicative prime whose
-- minimal discriminant valuation is 2*e*v. Not a level-lowering theorem.
theorem removal_valuation_iff (p e v : Nat)
    (hp : Nat.Prime p) (hodd : p ≠ 2) :
    p ∣ 2*e*v ↔ p ∣ e ∨ p ∣ v := by
  have h2 : ¬ p ∣ 2 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) h
    have hge := hp.two_le
    omega
  rw [hp.dvd_mul, hp.dvd_mul]
  simp [h2]

theorem distinct_prime_removal_iff (p q v : Nat)
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hodd : p ≠ 2) (hne : p ≠ q) :
    p ∣ 2*q*v ↔ p ∣ v := by
  rw [removal_valuation_iff p q v hp hodd]
  have hn : ¬ p ∣ q := by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h1 | h2
    · exact hp.ne_one h1
    · exact hne h2
  simp [hn]

#print axioms MCore.OpenMath.BealQ10.discriminant_power_divisibility
#print axioms MCore.OpenMath.BealQ10.distinct_prime_removal_iff
end MCore.OpenMath.BealQ10
