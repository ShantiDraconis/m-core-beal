import MCore.OpenMath.BealQ10PrimitiveFamilyCut
import Mathlib.NumberTheory.FLT.Four

namespace MCore.OpenMath.BealQ10

/- Optional external diagonal proof. The dependency-free core exposes it as an obligation. -/
theorem allFour_eliminated_mathlib : AllFourEliminated := by
  intro r h4
  rcases h4 with ⟨hx, hy, hz⟩
  have hne : r.a ^ 4 + r.b ^ 4 ≠ r.c ^ 4 :=
    fermatLastTheoremFour
      r.a r.b r.c
      (Nat.ne_of_gt r.a_pos)
      (Nat.ne_of_gt r.b_pos)
      (Nat.ne_of_gt r.c_pos)
  apply hne
  simpa [hx, hy, hz] using r.equation


theorem SixFamilyMinCut.eliminates_seven
    (K : SixFamilyMinCut) (r : PrimitiveReducedCandidate)
    (h : SevenFamilySplit r.x r.y r.z) : False :=
  K.eliminates_seven_with_diagonal allFour_eliminated_mathlib r h

theorem sixFamilyMinCut_closes_Q10 (K : SixFamilyMinCut) :
    MCore.OpenMath.BealProbe.MaterialPrimitiveExclusion :=
  sixFamilyMinCut_closes_Q10_with_diagonal allFour_eliminated_mathlib K

#print axioms MCore.OpenMath.BealQ10.allFour_eliminated_mathlib
#print axioms MCore.OpenMath.BealQ10.sixFamilyMinCut_closes_Q10
end MCore.OpenMath.BealQ10
