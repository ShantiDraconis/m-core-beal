import MCore.OpenMath.BealQ10ResidualTerminal
import Mathlib.Data.Nat.Prime.Basic

namespace MCore.OpenMath.BealQ10
theorem oddPrime_real : ∀ p, OddPrimeExponent p → Odd p := by
  intro p h
  rw [← Nat.not_even_iff_odd]
  intro he
  have hdiv := even_iff_two_dvd.mp he
  rcases h.1.2 2 hdiv with h2 | h2
  · exact (by decide : (2 : Nat) ≠ 1) h2
  · exact (Nat.ne_of_gt h.2) h2.symm

theorem residual_terminal_without_oddPrime
    (H3 : QuarticCubeExclusion) (H4 : SquareQuarticExclusion)
    (HD : QuarticDifferenceExclusion) (HE : SignedEqualPrimeQuarticExclusion)
    (equal : ∀ r : PrimitiveReducedCandidate, EqualOddPrime r.x r.y r.z → False)
    (K : ResidualCutCertificate) :
    MCore.OpenMath.BealProbe.MaterialPrimitiveExclusion :=
  residual_terminal H3 H4 HD HE oddPrime_real equal K
end MCore.OpenMath.BealQ10
#print axioms MCore.OpenMath.BealQ10.oddPrime_real
#print axioms MCore.OpenMath.BealQ10.residual_terminal_without_oddPrime
