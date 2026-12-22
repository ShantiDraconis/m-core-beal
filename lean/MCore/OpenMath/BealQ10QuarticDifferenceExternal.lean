import MCore.OpenMath.BealQ10PrimitiveFamilyClosure
import Mathlib

namespace MCore.OpenMath.BealQ10

-- External dependency: Cao (1999), quartic difference theorem.
def QuarticDifferenceExclusion : Prop :=
  ∀ a b c p : Nat, 0 < a → 0 < b → 0 < c →
    Nat.Coprime a c → OddPrimeExponent p →
    a ^ 4 + b ^ p = c ^ 4 → False

theorem fourth_rhs_left_excluded (H : QuarticDifferenceExclusion)
    (r : PrimitiveReducedCandidate)
    (hx : r.x = 4) (hz : r.z = 4)
    (hp : OddPrimeExponent r.y)
    (hc : Nat.Coprime r.a r.c) : False := by
  apply H r.a r.b r.c r.y r.a_pos r.b_pos r.c_pos hc hp
  simpa [hx, hz] using r.equation

theorem fourth_rhs_right_excluded (H : QuarticDifferenceExclusion)
    (r : PrimitiveReducedCandidate)
    (hy : r.y = 4) (hz : r.z = 4)
    (hp : OddPrimeExponent r.x)
    (hc : Nat.Coprime r.b r.c) : False := by
  apply H r.b r.a r.c r.x r.b_pos r.a_pos r.c_pos hc hp
  simpa [hy, hz, Nat.add_comm] using r.equation

#print axioms MCore.OpenMath.BealQ10.fourth_rhs_left_excluded
#print axioms MCore.OpenMath.BealQ10.fourth_rhs_right_excluded
end MCore.OpenMath.BealQ10
