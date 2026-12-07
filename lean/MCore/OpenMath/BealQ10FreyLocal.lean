import MCore.OpenMath.BealQ10FreyInvariants
import Mathlib

namespace MCore.OpenMath.BealQ10

def freyC4 (A B : Int) := (freyB2 A B)^2 - 24*freyB4 A B

theorem frey_c4_identity (A B : Int) :
    freyC4 A B = 16*(A^2+A*B+B^2) := by
  unfold freyC4 freyB2 freyB4
  ring

theorem local_c4_unit {K : Type*} [Field K]
    (A B : K) (h16 : (16 : K) ≠ 0)
    (hab : A ≠ 0 ∨ B ≠ 0)
    (h : A*B*(A+B) = 0) :
    16*(A^2+A*B+B^2) ≠ 0 := by
  apply mul_ne_zero h16
  rcases mul_eq_zero.mp h with hAB | hC
  · rcases mul_eq_zero.mp hAB with hA | hB
    · have hb : B ≠ 0 := hab.resolve_left (not_not_intro hA)
      simpa [hA] using pow_ne_zero 2 hb
    · have ha : A ≠ 0 := hab.resolve_right (not_not_intro hB)
      simpa [hB] using pow_ne_zero 2 ha
  · have hB : B = -A := by linear_combination hC
    have ha : A ≠ 0 := by
      intro hA
      rcases hab with h1 | h2
      · exact h1 hA
      · exact h2 (by simp [hB,hA])
    have he : A^2+A*B+B^2 = A^2 := by rw [hB]; ring
    rw [he]
    exact pow_ne_zero 2 ha

#print axioms MCore.OpenMath.BealQ10.frey_c4_identity
#print axioms MCore.OpenMath.BealQ10.local_c4_unit
end MCore.OpenMath.BealQ10
