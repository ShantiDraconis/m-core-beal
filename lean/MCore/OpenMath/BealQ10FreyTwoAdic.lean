import MCore.OpenMath.BealQ10FreyLocal

namespace MCore.OpenMath.BealQ10

theorem frey_c4_factor_odd (A B : Int)
    (h : A % 2 = 1 ∨ B % 2 = 1) :
    (A^2+A*B+B^2) % 2 = 1 := by
  have he : (A^2+A*B+B^2) % 2 =
      ((A%2)^2+(A%2)*(B%2)+(B%2)^2)%2 := by
    simp [Int.add_emod, Int.mul_emod, pow_two]
  rw [he]
  have ha : A%2 = 0 ∨ A%2 = 1 := by omega
  have hb : B%2 = 0 ∨ B%2 = 1 := by omega
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    simp_all

theorem frey_c4_exact_two_factor (A B : Int)
    (h : A % 2 = 1 ∨ B % 2 = 1) :
    ∃ t : Int, freyC4 A B = 16*t ∧ t%2 = 1 :=
  ⟨A^2+A*B+B^2, frey_c4_identity A B, frey_c4_factor_odd A B h⟩

#print axioms MCore.OpenMath.BealQ10.frey_c4_exact_two_factor
end MCore.OpenMath.BealQ10
