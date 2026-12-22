import MCore.OpenMath.BealQ10T53ExternalClosure

namespace MCore.OpenMath.BealQ10

-- Bruin, and Darmon–Merel–Poonen, via square substitution.
-- External theorem contract, not an axiom or a certified inhabitant.
def SignedEqualPrimeQuarticExclusion : Prop :=
  ∀ x y z : Int, ∀ p : Nat,
    x ≠ 0 → y ≠ 0 → z ≠ 0 →
    Nat.Coprime x.natAbs y.natAbs →
    OddPrimeExponent p →
    x ^ p + y ^ p = z ^ 4 → False

theorem t54_rhs_quartic
    (H : SignedEqualPrimeQuarticExclusion)
    (r : PrimitiveReducedCandidate)
    (hp : OddPrimeExponent r.x)
    (hy : r.y = r.x) (hz : r.z = 4)
    (hab : Nat.Coprime r.a r.b) : False := by
  apply H (r.a : Int) (r.b : Int) (r.c : Int) r.x
    (by exact_mod_cast (Nat.ne_of_gt r.a_pos))
    (by exact_mod_cast (Nat.ne_of_gt r.b_pos))
    (by exact_mod_cast (Nat.ne_of_gt r.c_pos))
    (by simpa using hab) hp
  have he : r.a ^ r.x + r.b ^ r.x = r.c ^ 4 := by
    simpa [hy, hz] using r.equation
  exact_mod_cast he

theorem signed_orientation (b c a : Int) (p : Nat)
    (hodd : Odd p) (h : a ^ 4 + b ^ p = c ^ p) :
    c ^ p + (-b) ^ p = a ^ 4 := by
  rw [hodd.neg_pow]
  linarith

#print axioms MCore.OpenMath.BealQ10.t54_rhs_quartic
#print axioms MCore.OpenMath.BealQ10.signed_orientation
end MCore.OpenMath.BealQ10
