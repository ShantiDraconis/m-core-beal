import MCore.OpenMath.BealQ10PrimitiveFamilyCut

namespace MCore.OpenMath.BealQ10

/-- Five mixed primitive obligations; the two diagonal obligations remain explicit
    in the root until a compatible external proof is actually verified. -/
def FinalMixedExclusion : Prop := FiveMixedFamilyMinCut

theorem finalMixedExclusion_closes_Q10
    (D : DiagonalFamilyMinCut) (h : FinalMixedExclusion) :
    MCore.OpenMath.BealProbe.MaterialPrimitiveExclusion :=
  fiveMixedFamilyMinCut_closes_Q10_with_diagonal D h

/-- There is no default inhabitant. All seven material exclusions must be supplied. -/
structure FinalMixedProducer : Type where
  diagonal : DiagonalFamilyMinCut
  mixed : FinalMixedExclusion

theorem finalMixedProducer_closes_Q10 (P : FinalMixedProducer) :
    MCore.OpenMath.BealProbe.MaterialPrimitiveExclusion :=
  finalMixedExclusion_closes_Q10 P.diagonal P.mixed

#print axioms MCore.OpenMath.BealQ10.finalMixedExclusion_closes_Q10
#print axioms MCore.OpenMath.BealQ10.finalMixedProducer_closes_Q10
end MCore.OpenMath.BealQ10
