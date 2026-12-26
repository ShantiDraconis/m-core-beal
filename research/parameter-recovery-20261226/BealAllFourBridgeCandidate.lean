import MCore.BealEffective.ReducedFamilies
import Mathlib.NumberTheory.FLT.Four

namespace MCore.BealEffective.OpenMath
/-- Independent elimination of the classical four/four/four case.
The type is the exact original ATK_Q1_AllFour after unfolding. -/
theorem allFour_proved : ∀ r : ReducedPrimitiveCandidate,
    AllFour r.x r.y r.z → False := by
  intro r h
  rw [AllFour] at h
  have hh := r.equation
  rw [h.1,h.2.1,h.2.2] at hh
  exact fermatLastTheoremFour r.a r.b r.c (Nat.ne_of_gt r.a_pos)
    (Nat.ne_of_gt r.b_pos) (Nat.ne_of_gt r.c_pos) hh

theorem antiAllFour_refuted : ¬ ∃ r : ReducedPrimitiveCandidate, AllFour r.x r.y r.z := by
  rintro ⟨r,h⟩
  exact allFour_proved r h
end MCore.BealEffective.OpenMath
#print axioms MCore.BealEffective.OpenMath.allFour_proved
#print axioms MCore.BealEffective.OpenMath.antiAllFour_refuted
