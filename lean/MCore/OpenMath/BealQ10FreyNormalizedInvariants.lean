import MCore.OpenMath.BealQ10FreyLocal
import MCore.OpenMath.BealQ10FreyIntegralModel

namespace MCore.OpenMath.BealQ10

def normalizedC4 (d e : Int) := (1+4*d)^2+48*e
def normalizedDelta (d e : Int) :=
  (1+4*d)^2*e^2+64*e^3

theorem normalized_invariant_scaling (A B d e : Int)
    (hd : B-A-1 = 4*d) (he : A*B = 16*e) :
    freyC4 A B = 16*normalizedC4 d e ∧
    freyDelta A B = 4096*normalizedDelta d e := by
  have h : B-A = 1+4*d := by omega
  constructor
  · unfold freyC4 freyB2 freyB4 normalizedC4
    rw [h,he]
    ring
  · unfold freyDelta freyB2 freyB4 freyB8 normalizedDelta
    rw [h,he]
    ring

theorem normalized_c4_odd (d e : Int) :
    normalizedC4 d e % 2 = 1 := by
  have h : normalizedC4 d e = 2*(4*d+8*d^2+24*e)+1 := by
    unfold normalizedC4
    ring
  rw [h]
  omega

#print axioms MCore.OpenMath.BealQ10.normalized_invariant_scaling
#print axioms MCore.OpenMath.BealQ10.normalized_c4_odd
end MCore.OpenMath.BealQ10
