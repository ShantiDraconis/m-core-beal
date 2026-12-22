import Mathlib

namespace MCore.OpenMath.BealQ10

-- For any positive modulus, a primitive residue triple survives.
-- This is a local witness only, not an integer solution.
theorem local_survivor (m x y z : Nat) (hx : x ≠ 0) :
    ((m ^ x + 1 ^ y) % m) = (1 ^ z) % m := by
  cases x with
  | zero => contradiction
  | succ k =>
    rw [pow_succ, Nat.add_mod]
    simp

theorem local_survivor_coprime (m : Nat) :
    Nat.Coprime m 1 ∧ Nat.Coprime m 1 ∧ Nat.Coprime 1 1 := by
  simp

#print axioms MCore.OpenMath.BealQ10.local_survivor
#print axioms MCore.OpenMath.BealQ10.local_survivor_coprime
end MCore.OpenMath.BealQ10
