import MCore.OpenMath.BealQ10PrimitiveReduced

namespace MCore.OpenMath.BealQ10

/- All seven obligations quantify only over primitive reduced candidates.
   Historical unrestricted mixed-family obligations were false; see audit. -/
def AllFourEliminated : Prop :=
  ∀ r : PrimitiveReducedCandidate, AllFour r.x r.y r.z → False

def EqualOddPrimeEliminated : Prop :=
  ∀ r : PrimitiveReducedCandidate, EqualOddPrime r.x r.y r.z → False

def TwoFourPrimeEliminated : Prop :=
  ∀ r : PrimitiveReducedCandidate, TwoFourPrime r.x r.y r.z → False

def OneFourEqualPrimesEliminated : Prop :=
  ∀ r : PrimitiveReducedCandidate, OneFourEqualPrimes r.x r.y r.z → False

def OneFourDistinctPrimesEliminated : Prop :=
  ∀ r : PrimitiveReducedCandidate, OneFourDistinctPrimes r.x r.y r.z → False

def TwoEqualOddPrimesEliminated : Prop :=
  ∀ r : PrimitiveReducedCandidate, TwoEqualOddPrimes r.x r.y r.z → False

def ThreeDistinctOddPrimesEliminated : Prop :=
  ∀ r : PrimitiveReducedCandidate, ThreeDistinctOddPrimes r.x r.y r.z → False

structure SixFamilyMinCut : Prop where
  equalOddPrime : EqualOddPrimeEliminated
  twoFourPrime : TwoFourPrimeEliminated
  oneFourEqualPrimes : OneFourEqualPrimesEliminated
  oneFourDistinctPrimes : OneFourDistinctPrimesEliminated
  twoEqualOddPrimes : TwoEqualOddPrimesEliminated
  threeDistinctOddPrimes : ThreeDistinctOddPrimesEliminated

theorem SixFamilyMinCut.eliminates_seven_with_diagonal
    (K : SixFamilyMinCut)
    (hFour : AllFourEliminated)
    (r : PrimitiveReducedCandidate)
    (h : SevenFamilySplit r.x r.y r.z) :
    False := by
  rcases h with hA | h
  · exact hFour r hA
  rcases h with hB | h
  · exact K.equalOddPrime r hB
  rcases h with hC | h
  · exact K.twoFourPrime r hC
  rcases h with hD | h
  · exact K.oneFourEqualPrimes r hD
  rcases h with hE | h
  · exact K.oneFourDistinctPrimes r hE
  rcases h with hF | hG
  · exact K.twoEqualOddPrimes r hF
  · exact K.threeDistinctOddPrimes r hG

/-- Six material eliminators are sufficient for the full Q10 endpoint. -/
theorem sixFamilyMinCut_closes_Q10_with_diagonal
    (hFour : AllFourEliminated) (K : SixFamilyMinCut) :
    MCore.OpenMath.BealProbe.MaterialPrimitiveExclusion := by
  intro d hd
  rcases primitive_seven_family_preserving d hd with ⟨r, hs⟩
  exact K.eliminates_seven_with_diagonal hFour r hs


/-- The five mixed obligations after separating the two diagonal ones. -/
structure FiveMixedFamilyMinCut : Prop where
  twoFourPrime : TwoFourPrimeEliminated
  oneFourEqualPrimes : OneFourEqualPrimesEliminated
  oneFourDistinctPrimes : OneFourDistinctPrimesEliminated
  twoEqualOddPrimes : TwoEqualOddPrimesEliminated
  threeDistinctOddPrimes : ThreeDistinctOddPrimesEliminated

/-- Keep both diagonal proofs explicit until supplied by a verified theorem. -/
structure DiagonalFamilyMinCut : Prop where
  allFour : AllFourEliminated
  equalOddPrime : EqualOddPrimeEliminated

def FiveMixedFamilyMinCut.toSixWithDiagonal (K : FiveMixedFamilyMinCut)
    (D : DiagonalFamilyMinCut) : SixFamilyMinCut where
  equalOddPrime := D.equalOddPrime
  twoFourPrime := K.twoFourPrime
  oneFourEqualPrimes := K.oneFourEqualPrimes
  oneFourDistinctPrimes := K.oneFourDistinctPrimes
  twoEqualOddPrimes := K.twoEqualOddPrimes
  threeDistinctOddPrimes := K.threeDistinctOddPrimes

theorem fiveMixedFamilyMinCut_closes_Q10_with_diagonal
    (D : DiagonalFamilyMinCut) (K : FiveMixedFamilyMinCut) :
    MCore.OpenMath.BealProbe.MaterialPrimitiveExclusion :=
  sixFamilyMinCut_closes_Q10_with_diagonal D.allFour (K.toSixWithDiagonal D)

/-- The fully primitive candidate contradicts the actual Beal proposition. -/
theorem primitiveReduced_impossible_of_beal
    (h : MCore.BealConjecture) (r : PrimitiveReducedCandidate) : False := by
  let d : MCore.BealData := {
    a := r.a, b := r.b, c := r.c, x := r.x, y := r.y, z := r.z
    a_pos := r.a_pos, b_pos := r.b_pos, c_pos := r.c_pos
    x_gt_two := r.x_reduced.1, y_gt_two := r.y_reduced.1, z_gt_two := r.z_reduced.1
    equation := r.equation
  }
  rcases h d with ⟨p, hp, hpa, hpb, hpc⟩
  exact r.no_common ⟨p, hp.1, hpa, hpb, hpc⟩

theorem diagonalFamilyMinCut_of_beal (h : MCore.BealConjecture) :
    DiagonalFamilyMinCut :=
  ⟨fun r _ => primitiveReduced_impossible_of_beal h r,
   fun r _ => primitiveReduced_impossible_of_beal h r⟩

theorem fiveMixedFamilyMinCut_of_beal (h : MCore.BealConjecture) :
    FiveMixedFamilyMinCut :=
  ⟨fun r _ => primitiveReduced_impossible_of_beal h r,
   fun r _ => primitiveReduced_impossible_of_beal h r,
   fun r _ => primitiveReduced_impossible_of_beal h r,
   fun r _ => primitiveReduced_impossible_of_beal h r,
   fun r _ => primitiveReduced_impossible_of_beal h r⟩

#print axioms MCore.OpenMath.BealQ10.SixFamilyMinCut.eliminates_seven_with_diagonal
#print axioms MCore.OpenMath.BealQ10.sixFamilyMinCut_closes_Q10_with_diagonal
#print axioms MCore.OpenMath.BealQ10.fiveMixedFamilyMinCut_closes_Q10_with_diagonal
#print axioms MCore.OpenMath.BealQ10.primitiveReduced_impossible_of_beal
#print axioms MCore.OpenMath.BealQ10.diagonalFamilyMinCut_of_beal
#print axioms MCore.OpenMath.BealQ10.fiveMixedFamilyMinCut_of_beal
end MCore.OpenMath.BealQ10
