import MCore.OpenMath.BealQ10QuarticDifferenceExternal

namespace MCore.OpenMath.BealQ10

-- Bennett et al., Generalized Fermat equations: A miscellany, Prop. 23.
def QuarticCubeExclusion : Prop :=
  ∀ a b c : Nat, 0 < a → 0 < b → 0 < c →
    Nat.Coprime a b → a ^ 4 + b ^ 4 = c ^ 3 → False

-- Ellenberg et al., as stated in Reverse engineered Diophantine equations
-- over Q, Theorem 1.4. https://www.numdam.org/item/JTNB_2023__35_3_897_0.pdf
def SquareQuarticExclusion : Prop :=
  ∀ u b c n : Nat, 0 < u → 0 < b → 0 < c →
    Nat.Coprime u b → 4 ≤ n → u ^ 2 + b ^ 4 = c ^ n → False

theorem quartic_sum_excluded
    (H3 : QuarticCubeExclusion) (H4 : SquareQuarticExclusion)
    (a b c p : Nat) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : Nat.Coprime a b) (hp : 2 < p)
    (he : a ^ 4 + b ^ 4 = c ^ p) : False := by
  by_cases h : p = 3
  · subst p
    exact H3 a b c ha hb hc hab he
  · have hn : 4 ≤ p := by omega
    apply H4 (a ^ 2) b c p (by positivity) hb hc (hab.pow_left 2) hn
    calc
      (a ^ 2) ^ 2 + b ^ 4 = a ^ 4 + b ^ 4 := by ring
      _ = c ^ p := he

-- Pairwise coprimality remains an explicit input until its bridge is checked.
theorem t53_external_closure
    (H3 : QuarticCubeExclusion) (H4 : SquareQuarticExclusion)
    (HD : QuarticDifferenceExclusion)
    (r : PrimitiveReducedCandidate)
    (hab : Nat.Coprime r.a r.b) (hac : Nat.Coprime r.a r.c)
    (hbc : Nat.Coprime r.b r.c)
    (h : TwoFourPrime r.x r.y r.z) : False := by
  rcases h with h | h | h
  · rcases h with ⟨hx, hy, hp⟩
    apply quartic_sum_excluded H3 H4 r.a r.b r.c r.z
      r.a_pos r.b_pos r.c_pos hab hp.2
    simpa [hx, hy] using r.equation
  · exact fourth_rhs_left_excluded HD r h.1 h.2.1 h.2.2 hac
  · exact fourth_rhs_right_excluded HD r h.1 h.2.1 h.2.2 hbc

#print axioms MCore.OpenMath.BealQ10.t53_external_closure
end MCore.OpenMath.BealQ10
