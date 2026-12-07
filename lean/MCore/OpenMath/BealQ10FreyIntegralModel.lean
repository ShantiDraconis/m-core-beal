import Mathlib

namespace MCore.OpenMath.BealQ10

theorem frey_integral_rescaling (A B d e u v : Int)
    (hd : B-A-1 = 4*d) (he : A*B = 16*e) :
    (8*v+4*u)^2 - (4*u)*(4*u-A)*(4*u+B) =
      64*(v^2+u*v-u^3-d*u^2+e*u) := by
  linear_combination (-16*u^2)*hd + (4*u)*he

theorem frey_integral_coefficients (A B : Int)
    (ha : 16 ∣ A) (hb : 4 ∣ B-1) :
    ∃ d e : Int, B-A-1 = 4*d ∧ A*B = 16*e := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  refine ⟨l-4*k,k*B,?_,?_⟩
  · omega
  · rw [hk]; ring

#print axioms MCore.OpenMath.BealQ10.frey_integral_rescaling
#print axioms MCore.OpenMath.BealQ10.frey_integral_coefficients
end MCore.OpenMath.BealQ10
