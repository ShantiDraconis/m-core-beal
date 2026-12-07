import MCore.OpenMath.BealQ10PrimitiveFamilyClosure
import Mathlib.NumberTheory.FLT.Three

namespace MCore.OpenMath.BealQ10

theorem primitive_three_eliminated (r : PrimitiveReducedCandidate)
    (hx : r.x = 3) (hy : r.y = 3) (hz : r.z = 3) : False := by
  apply fermatLastTheoremThree r.a r.b r.c
    (Nat.ne_of_gt r.a_pos) (Nat.ne_of_gt r.b_pos) (Nat.ne_of_gt r.c_pos)
  simpa [hx, hy, hz] using r.equation

theorem equalPrime_from_large
    (large : ∀ (r : PrimitiveReducedCandidate) (p : Nat),
      OddPrimeExponent p → 3 < p →
      r.x = p → r.y = p → r.z = p → False)
    (r : PrimitiveReducedCandidate) (h : EqualOddPrime r.x r.y r.z) :
    False := by
  rcases h with ⟨p, hp, hx, hy, hz⟩
  by_cases h3 : p = 3
  · subst p
    exact primitive_three_eliminated r hx hy hz
  · have hp2 := hp.2
    have hp3 : 3 < p := by omega
    exact large r p hp hp3 hx hy hz

#print axioms MCore.OpenMath.BealQ10.primitive_three_eliminated
#print axioms MCore.OpenMath.BealQ10.equalPrime_from_large
end MCore.OpenMath.BealQ10
