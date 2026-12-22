import Mathlib
import MCore.BealSpecification

namespace MCore.BealGcdRecovered

def tripleGcd (d : BealData) : Nat := Nat.gcd (Nat.gcd d.a d.b) d.c

theorem divisor_iff (d : BealData) (q : Nat) :
    q ∣ tripleGcd d ↔ q ∣ d.a ∧ q ∣ d.b ∧ q ∣ d.c := by
  unfold tripleGcd
  rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
  exact and_assoc

theorem commonDivisor_of_gcd (d : BealData) (h : 1 < tripleGcd d) :
    ∃ q, CommonDivisor q d.a d.b d.c :=
  ⟨tripleGcd d, h, (divisor_iff d _).mp (dvd_refl _)⟩

#print axioms MCore.BealGcdRecovered.divisor_iff
#print axioms MCore.BealGcdRecovered.commonDivisor_of_gcd
end MCore.BealGcdRecovered
