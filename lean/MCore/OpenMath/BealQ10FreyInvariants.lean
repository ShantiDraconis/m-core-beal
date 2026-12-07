import Mathlib

namespace MCore.OpenMath.BealQ10

-- Weierstrass coefficients a1=a3=a6=0, a2=B-A, a4=-A*B.
def freyB2 (A B : Int) := 4*(B-A)
def freyB4 (A B : Int) := -2*A*B
def freyB8 (A B : Int) := -(A*B)^2
def freyDelta (A B : Int) :=
  -(freyB2 A B)^2 * freyB8 A B - 8*(freyB4 A B)^3

theorem frey_delta_identity (A B : Int) :
    freyDelta A B = 16*A^2*B^2*(A+B)^2 := by
  unfold freyDelta freyB2 freyB4 freyB8
  ring

theorem frey_delta_nonzero (A B : Int) (ha : 0 < A) (hb : 0 < B) :
    freyDelta A B ≠ 0 := by
  rw [frey_delta_identity]
  positivity

theorem frey_delta_beal (a b c : Int) (x y z : Nat)
    (he : a^x+b^y=c^z) :
    freyDelta (a^x) (b^y) = 16*a^(2*x)*b^(2*y)*c^(2*z) := by
  rw [frey_delta_identity, he]
  simp only [pow_mul]
  ring

#print axioms MCore.OpenMath.BealQ10.frey_delta_identity
#print axioms MCore.OpenMath.BealQ10.frey_delta_beal
end MCore.OpenMath.BealQ10
