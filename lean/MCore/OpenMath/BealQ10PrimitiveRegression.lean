import MCore.OpenMath.BealQ10PrimitiveFamilyCut
namespace MCore.OpenMath.BealQ10.Audit

/- Regression: the former unrestricted mixed-family propositions are false.
   Each exact historical witness is rejected by the corrected no-common condition. -/
open MCore.OpenMath.BealQ10
private theorem prime3 : MCore.IsPrime 3 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  have hs : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases hs with rfl | rfl | rfl | rfl
  · exact False.elim ((by decide : ¬ 0 ∣ 3) hd)
  · exact Or.inl rfl
  · exact False.elim ((by decide : ¬ 2 ∣ 3) hd)
  · exact Or.inr rfl
private theorem prime5 : MCore.IsPrime 5 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
  have hs : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by decide : ¬ 0 ∣ 5) hd)
  · exact Or.inl rfl
  · exact False.elim ((by decide : ¬ 2 ∣ 5) hd)
  · exact False.elim ((by decide : ¬ 3 ∣ 5) hd)
  · exact False.elim ((by decide : ¬ 4 ∣ 5) hd)
  · exact Or.inr rfl
private theorem prime7 : MCore.IsPrime 7 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hle : d ≤ 7 := Nat.le_of_dvd (by decide) hd
  have hs : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by decide : ¬ 0 ∣ 7) hd)
  · exact Or.inl rfl
  · exact False.elim ((by decide : ¬ 2 ∣ 7) hd)
  · exact False.elim ((by decide : ¬ 3 ∣ 7) hd)
  · exact False.elim ((by decide : ¬ 4 ∣ 7) hd)
  · exact False.elim ((by decide : ¬ 5 ∣ 7) hd)
  · exact False.elim ((by decide : ¬ 6 ∣ 7) hd)
  · exact Or.inr rfl

def twoFourPrimeWitness : ReducedCandidate where
  a := 4
  b := 4
  c := 8
  x := 4
  y := 4
  z := 3
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  x_reduced := ⟨by decide, Or.inl rfl⟩
  y_reduced := ⟨by decide, Or.inl rfl⟩
  z_reduced := ⟨by decide, Or.inr prime3⟩
  equation := by decide

theorem twoFourPrimeNotEliminated :
    ¬ (∀ r : ReducedCandidate, TwoFourPrime r.x r.y r.z → False) := by
  intro h
  exact h twoFourPrimeWitness (Or.inl ⟨rfl, rfl, ⟨prime3, by decide⟩⟩)

#print axioms twoFourPrimeNotEliminated

def oneFourEqualPrimesWitness : ReducedCandidate where
  a := 2
  b := 2
  c := 2
  x := 3
  y := 3
  z := 4
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  x_reduced := ⟨by decide, Or.inr prime3⟩
  y_reduced := ⟨by decide, Or.inr prime3⟩
  z_reduced := ⟨by decide, Or.inl rfl⟩
  equation := by decide

theorem oneFourEqualPrimesNotEliminated :
    ¬ (∀ r : ReducedCandidate, OneFourEqualPrimes r.x r.y r.z → False) := by
  intro h
  exact h oneFourEqualPrimesWitness (Or.inr (Or.inr ⟨rfl, ⟨prime3, by decide⟩, rfl⟩))

#print axioms oneFourEqualPrimesNotEliminated

def oneFourDistinctPrimesWitness : ReducedCandidate where
  a := 32
  b := 8
  c := 16
  x := 3
  y := 5
  z := 4
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  x_reduced := ⟨by decide, Or.inr prime3⟩
  y_reduced := ⟨by decide, Or.inr prime5⟩
  z_reduced := ⟨by decide, Or.inl rfl⟩
  equation := by decide

theorem oneFourDistinctPrimesNotEliminated :
    ¬ (∀ r : ReducedCandidate, OneFourDistinctPrimes r.x r.y r.z → False) := by
  intro h
  exact h oneFourDistinctPrimesWitness (Or.inr (Or.inr ⟨rfl, ⟨prime3, by decide⟩, ⟨prime5, by decide⟩, by decide⟩))

#print axioms oneFourDistinctPrimesNotEliminated

def twoEqualOddPrimesWitness : ReducedCandidate where
  a := 8
  b := 8
  c := 4
  x := 3
  y := 3
  z := 5
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  x_reduced := ⟨by decide, Or.inr prime3⟩
  y_reduced := ⟨by decide, Or.inr prime3⟩
  z_reduced := ⟨by decide, Or.inr prime5⟩
  equation := by decide

theorem twoEqualOddPrimesNotEliminated :
    ¬ (∀ r : ReducedCandidate, TwoEqualOddPrimes r.x r.y r.z → False) := by
  intro h
  exact h twoEqualOddPrimesWitness (Or.inl ⟨⟨prime3, by decide⟩, rfl, ⟨prime5, by decide⟩, by decide⟩)

#print axioms twoEqualOddPrimesNotEliminated

def threeDistinctOddPrimesWitness : ReducedCandidate where
  a := 128
  b := 32
  c := 4096
  x := 5
  y := 7
  z := 3
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  x_reduced := ⟨by decide, Or.inr prime5⟩
  y_reduced := ⟨by decide, Or.inr prime7⟩
  z_reduced := ⟨by decide, Or.inr prime3⟩
  equation := by decide

theorem threeDistinctOddPrimesNotEliminated :
    ¬ (∀ r : ReducedCandidate, ThreeDistinctOddPrimes r.x r.y r.z → False) := by
  intro h
  exact h threeDistinctOddPrimesWitness (⟨⟨prime5, by decide⟩, ⟨prime7, by decide⟩, ⟨prime3, by decide⟩, by decide, by decide, by decide⟩)

#print axioms threeDistinctOddPrimesNotEliminated


theorem twoFourPrimeRejectedByPrimitivity :
    ¬ NoCommonDivisor twoFourPrimeWitness.a twoFourPrimeWitness.b twoFourPrimeWitness.c := by
  intro h
  exact h ⟨2, by decide, by decide, by decide, by decide⟩

#print axioms twoFourPrimeRejectedByPrimitivity

theorem oneFourEqualPrimesRejectedByPrimitivity :
    ¬ NoCommonDivisor oneFourEqualPrimesWitness.a oneFourEqualPrimesWitness.b oneFourEqualPrimesWitness.c := by
  intro h
  exact h ⟨2, by decide, by decide, by decide, by decide⟩

#print axioms oneFourEqualPrimesRejectedByPrimitivity

theorem oneFourDistinctPrimesRejectedByPrimitivity :
    ¬ NoCommonDivisor oneFourDistinctPrimesWitness.a oneFourDistinctPrimesWitness.b oneFourDistinctPrimesWitness.c := by
  intro h
  exact h ⟨2, by decide, by decide, by decide, by decide⟩

#print axioms oneFourDistinctPrimesRejectedByPrimitivity

theorem twoEqualOddPrimesRejectedByPrimitivity :
    ¬ NoCommonDivisor twoEqualOddPrimesWitness.a twoEqualOddPrimesWitness.b twoEqualOddPrimesWitness.c := by
  intro h
  exact h ⟨2, by decide, by decide, by decide, by decide⟩

#print axioms twoEqualOddPrimesRejectedByPrimitivity

theorem threeDistinctOddPrimesRejectedByPrimitivity :
    ¬ NoCommonDivisor threeDistinctOddPrimesWitness.a threeDistinctOddPrimesWitness.b threeDistinctOddPrimesWitness.c := by
  intro h
  exact h ⟨2, by decide, by decide, by decide, by decide⟩

#print axioms threeDistinctOddPrimesRejectedByPrimitivity

end MCore.OpenMath.BealQ10.Audit
