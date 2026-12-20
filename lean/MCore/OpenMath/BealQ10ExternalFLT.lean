import MCore.OpenMath.BealQ10SixFamilyMinCut
import Theorems.Thm_fermat_last_theorem

namespace MCore.OpenMath.BealQ10

/-- Full FLT, imported from the pinned complete Lean formalization, kills the equal-odd-prime family. -/
theorem equalOddPrime_eliminated_external : EqualOddPrimeEliminated := by
  intro r hEq
  rcases hEq with ⟨p, hp, hx, hy, hz⟩
  have hp3 : 3 ≤ p := by omega
  have hne :=
    fermat_last_theorem p hp3 r.a r.b r.c r.a_pos r.b_pos r.c_pos
  apply hne
  simpa [hx, hy, hz] using r.equation

/-- Both diagonal witnesses, if these external imports build and audit cleanly. -/
theorem diagonalFamilyMinCut_external : DiagonalFamilyMinCut :=
  ⟨allFour_eliminated_mathlib, equalOddPrime_eliminated_external⟩

def FiveMixedFamilyMinCut.toSix (K : FiveMixedFamilyMinCut) : SixFamilyMinCut :=
  K.toSixWithDiagonal diagonalFamilyMinCut_external

theorem fiveMixedFamilyMinCut_closes_Q10 (K : FiveMixedFamilyMinCut) :
    MCore.OpenMath.BealProbe.MaterialPrimitiveExclusion :=
  fiveMixedFamilyMinCut_closes_Q10_with_diagonal diagonalFamilyMinCut_external K

#print axioms MCore.OpenMath.BealQ10.diagonalFamilyMinCut_external
#print axioms MCore.OpenMath.BealQ10.equalOddPrime_eliminated_external
#print axioms MCore.OpenMath.BealQ10.fiveMixedFamilyMinCut_closes_Q10

end MCore.OpenMath.BealQ10
