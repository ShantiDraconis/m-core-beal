# Beal Q10: primitive-domain repair and source provenance

**Date: 20 December 2026 UTC.** Research coordination: Tiago Paschoalatto Fagliari (ShantiDraconis), AI-assisted formalization and audit.

## Exact finding

The historical unrestricted ReducedCandidate was a valid forgetful data structure, but not a valid domain for primitive exclusions. All five unrestricted mixed obligations are false. The primitive-preserving structure had already been implemented on [6 October 2026 at 16:26:28 UTC](https://github.com/ShantiDraconis/m-core-beal/commit/3272a0adb0fe8311a4dd7ec5363cadff9a1fecdc). The new repair wires that structure into each quantified exclusion and preserves the historical source snapshots.

## Verified replay

- Lean 4.33.1, fresh isolated transitive build: 50 modules, 124 distinct axiom reports.
- Zero sorryAx in the successfully compiled and reported core. Standard axiom policy: propext, Classical.choice, Quot.sound.
- 5 old mixed obligations refuted by exact arithmetic witnesses; 5 corresponding nonprimitive witnesses rejected by the corrected domain.
- FinalRoot is equivalent to the classical Beal proposition. The equivalence is not an unconditional proof of Beal.
- Seven primitive material obligations remain explicit; the two diagonal witnesses may be supplied by compatible FLT proofs and five mixed witnesses by independent verified exclusions.
- [Exact machine-readable certificate](BEAL_PRIMITIVITY_REPAIR_20261220.json) · [kernel replay log](BEAL_PRIMITIVITY_REPLAY_20261220.log) · [replay script](replay_beal_primitive_repair.py).

## Historical provenance and precise corrections

| Historical file | Original recorded commit UTC (SHA) | Corrected source | Verification |
|---|---|---|---|
| BealQ10EndpointGapFixedPoint.lean | [2026-10-06T17:21:48Z — 805eb4dbba08cdf0adbb5c4ffb28d55c2e09aecf](https://github.com/ShantiDraconis/m-core-beal/blob/805eb4dbba08cdf0adbb5c4ffb28d55c2e09aecf/lean/MCore/OpenMath/BealQ10EndpointGapFixedPoint.lean) | [BealQ10EndpointGapFixedPoint.lean](../lean/MCore/OpenMath/BealQ10EndpointGapFixedPoint.lean) | CORE_KERNEL_PASS |
| BealQ10EndpointLattice.lean | [2026-10-06T18:59:10Z — abe92eb361091bd21aba8835b25ba895b003f9fa](https://github.com/ShantiDraconis/m-core-beal/blob/abe92eb361091bd21aba8835b25ba895b003f9fa/lean/MCore/OpenMath/BealQ10EndpointLattice.lean) | [BealQ10EndpointLattice.lean](../lean/MCore/OpenMath/BealQ10EndpointLattice.lean) | CORE_KERNEL_PASS |
| BealQ10ExternalFLT.lean | [2026-10-06T16:34:21Z — a35f272d601f71bc6eec6a3d6949ad54092ac2d2](https://github.com/ShantiDraconis/m-core-beal/blob/a35f272d601f71bc6eec6a3d6949ad54092ac2d2/lean/MCore/OpenMath/BealQ10ExternalFLT.lean) | [BealQ10ExternalFLT.lean](../lean/MCore/OpenMath/BealQ10ExternalFLT.lean) | EXTERNAL_BUILD_PENDING |
| BealQ10FinalMixedLeaf.lean | [2026-10-06T16:41:33Z — 825e5e8024f41c018a4ddcd39c357e604970f790](https://github.com/ShantiDraconis/m-core-beal/blob/825e5e8024f41c018a4ddcd39c357e604970f790/lean/MCore/OpenMath/BealQ10FinalMixedLeaf.lean) | [BealQ10FinalMixedLeaf.lean](../lean/MCore/OpenMath/BealQ10FinalMixedLeaf.lean) | CORE_KERNEL_PASS |
| BealQ10FinalRoot.lean | [2026-10-06T16:43:12Z — af41d43bb6d9c75799e9a96aa7bf763d1b6cb6b1](https://github.com/ShantiDraconis/m-core-beal/blob/af41d43bb6d9c75799e9a96aa7bf763d1b6cb6b1/lean/MCore/OpenMath/BealQ10FinalRoot.lean) | [BealQ10FinalRoot.lean](../lean/MCore/OpenMath/BealQ10FinalRoot.lean) | CORE_KERNEL_PASS |
| BealQ10PrimitiveReduced.lean | [2026-10-06T16:26:28Z — 3272a0adb0fe8311a4dd7ec5363cadff9a1fecdc](https://github.com/ShantiDraconis/m-core-beal/blob/3272a0adb0fe8311a4dd7ec5363cadff9a1fecdc/lean/MCore/OpenMath/BealQ10PrimitiveReduced.lean) | [BealQ10PrimitiveReduced.lean](../lean/MCore/OpenMath/BealQ10PrimitiveReduced.lean) | CORE_KERNEL_PASS |
| BealQ10SevenFamilies.lean | [2026-10-06T15:27:13Z — a402518f5a3923b30eb8e11e753ac957f5e47933](https://github.com/ShantiDraconis/m-core-beal/blob/a402518f5a3923b30eb8e11e753ac957f5e47933/lean/MCore/OpenMath/BealQ10SevenFamilies.lean) | [BealQ10SevenFamilies.lean](../lean/MCore/OpenMath/BealQ10SevenFamilies.lean) | CORE_KERNEL_PASS |
| BealQ10SixFamilyMinCut.lean | [2026-10-06T16:08:57Z — fe4266c46512fc1447a637ff2a58f4c7f393fdd8](https://github.com/ShantiDraconis/m-core-beal/blob/fe4266c46512fc1447a637ff2a58f4c7f393fdd8/lean/MCore/OpenMath/BealQ10SixFamilyMinCut.lean) | [BealQ10SixFamilyMinCut.lean](../lean/MCore/OpenMath/BealQ10SixFamilyMinCut.lean) | EXTERNAL_BUILD_PENDING |
| BealQ10TerminalCycle.lean | [2026-10-06T17:40:55Z — 78822610b735c0882a86d67aeb6b075673c8d8a2](https://github.com/ShantiDraconis/m-core-beal/blob/78822610b735c0882a86d67aeb6b075673c8d8a2/lean/MCore/OpenMath/BealQ10TerminalCycle.lean) | [BealQ10TerminalCycle.lean](../lean/MCore/OpenMath/BealQ10TerminalCycle.lean) | CORE_KERNEL_PASS |
| BealQ10TerminalOrbit.lean | [2026-10-06T17:24:00Z — c6672898a63021813d90a29363dbbc82fddb33fb](https://github.com/ShantiDraconis/m-core-beal/blob/c6672898a63021813d90a29363dbbc82fddb33fb/lean/MCore/OpenMath/BealQ10TerminalOrbit.lean) | [BealQ10TerminalOrbit.lean](../lean/MCore/OpenMath/BealQ10TerminalOrbit.lean) | CORE_KERNEL_PASS |
| ForcingKernel.lean | [2026-10-06T19:02:50Z — a15a5d2da34b2ee5c687a45b681014e0d27b471d](https://github.com/ShantiDraconis/m-core-beal/blob/a15a5d2da34b2ee5c687a45b681014e0d27b471d/lean/MCore/OpenMath/ForcingKernel.lean) | [ForcingKernel.lean](../lean/MCore/OpenMath/ForcingKernel.lean) | CORE_KERNEL_PASS |
| BealQ10PrimitiveFamilyCut.lean | New repair source (20 Dec 2026) | [BealQ10PrimitiveFamilyCut.lean](../lean/MCore/OpenMath/BealQ10PrimitiveFamilyCut.lean) | CORE_KERNEL_PASS |
| BealQ10PrimitiveRegression.lean | New repair source (20 Dec 2026) | [BealQ10PrimitiveRegression.lean](../lean/MCore/OpenMath/BealQ10PrimitiveRegression.lean) | CORE_KERNEL_PASS |
| BealQ10SortedSignatureBridge.lean | New repair source (20 Dec 2026) | [BealQ10SortedSignatureBridge.lean](../lean/MCore/OpenMath/BealQ10SortedSignatureBridge.lean) | CORE_KERNEL_PASS |

The original exponent reduction is [dff69f5b5cb61442894af14e42109290ab83c3e3 — 6 Oct 2026, 14:01:34 UTC](https://github.com/ShantiDraconis/m-core-beal/blob/dff69f5b5cb61442894af14e42109290ab83c3e3/lean/MCore/OpenMath/BealQ10ExponentReduction.lean). The existing T11 pairwise argument is reused, not reattributed to the December repair. The recorded commit dates show the repository history, not priority of whole-conjecture solution.

## What was wrong and what now passes

1. All seven family eliminators now take PrimitiveReducedCandidate. Every genuine primitive witness travels through [`primitive_seven_family_preserving`](../lean/MCore/OpenMath/BealQ10PrimitiveReduced.lean#L154).
2. [`primitiveReduced_pairwise`](../lean/MCore/OpenMath/BealQ10PrimitiveReduced.lean#L135) and [`primitiveReduced_powered_pairwise`](../lean/MCore/OpenMath/BealQ10PrimitiveReduced.lean#L145) prove the no-common-divisor condition implies the required pairwise primitive powers.
3. The old false obligations have explicit negative controls; the actual corrected domain rejects each witness. See the table below.
4. [`fiveMixedFamilyMinCut_closes_Q10_with_diagonal`](../lean/MCore/OpenMath/BealQ10PrimitiveFamilyCut.lean#L87) exposes both diagonal obligations. No external proof is presumed.
5. [`finalRoot_iff_beal`](../lean/MCore/OpenMath/BealQ10FinalRoot.lean#L58) and [`externalBealCommonDivisor_iff_beal`](../lean/MCore/OpenMath/BealQ10FinalRoot.lean#L69) prove bidirectional statement transport without an external theorem assumption hidden as an axiom.
6. [`sortedSignatureMinCut_iff_finalRoot`](../lean/MCore/OpenMath/BealQ10SortedSignatureBridge.lean#L217) proves equivalence of the two complete exclusion bundles (four general sorted families plus three exceptional cases versus the seven primitive M-Core families). [`primitiveReduced_powerSum`](../lean/MCore/OpenMath/BealQ10SortedSignatureBridge.lean#L26) gives pairwise gcd=1 and all-order positive powered-sum semantics.
7. [`reopenIter_succ_terminal`](../lean/MCore/OpenMath/BealQ10TerminalOrbit.lean#L28) was repaired to unfold the structural recursion explicitly; [`terminalCycleClosed`](../lean/MCore/OpenMath/BealQ10TerminalCycle.lean#L49) now conjoins propositions instead of proof terms; endpoint collapse now matches decidable Booleans rather than propositions. These structural identities do not construct a root inhabitant.

| Old mixed family | Exact counterexample to old domain | Kernel negative proof | Corrected domain rejection | Source of still-required primitive exclusion |
|---|---|---|---|---|
| twoFourPrime | 4^4+4^4=8^3 | [`twoFourPrimeNotEliminated`](../lean/MCore/OpenMath/BealQ10PrimitiveRegression.lean#L59) | [`twoFourPrimeRejectedByPrimitivity`](../lean/MCore/OpenMath/BealQ10PrimitiveRegression.lean#L155) | [small344](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/SmallSignatures.lean#L50) / [bulk](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Pair.lean#L220) |
| oneFourEqualPrimes | 2^3+2^3=2^4 | [`oneFourEqualPrimesNotEliminated`](../lean/MCore/OpenMath/BealQ10PrimitiveRegression.lean#L81) | [`oneFourEqualPrimesRejectedByPrimitivity`](../lean/MCore/OpenMath/BealQ10PrimitiveRegression.lean#L162) | [small334](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/SmallSignatures.lean#L37) / [bulk](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Pair.lean#L220) |
| oneFourDistinctPrimes | 32^3+8^5=16^4 | [`oneFourDistinctPrimesNotEliminated`](../lean/MCore/OpenMath/BealQ10PrimitiveRegression.lean#L103) | [`oneFourDistinctPrimesRejectedByPrimitivity`](../lean/MCore/OpenMath/BealQ10PrimitiveRegression.lean#L169) | [mixed345](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Edwards/Main.lean#L15) / [mixed34](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Mordell/Signature34.lean#L94) / [bulk](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Pair.lean#L220) |
| twoEqualOddPrimes | 8^3+8^3=4^5 | [`twoEqualOddPrimesNotEliminated`](../lean/MCore/OpenMath/BealQ10PrimitiveRegression.lean#L125) | [`twoEqualOddPrimesRejectedByPrimitivity`](../lean/MCore/OpenMath/BealQ10PrimitiveRegression.lean#L176) | [mixed33](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/TwoCubes/Main.lean#L25) / [bulk](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Pair.lean#L220) |
| threeDistinctOddPrimes | 128^5+32^7=4096^3 | [`threeDistinctOddPrimesNotEliminated`](../lean/MCore/OpenMath/BealQ10PrimitiveRegression.lean#L147) | [`threeDistinctOddPrimesRejectedByPrimitivity`](../lean/MCore/OpenMath/BealQ10PrimitiveRegression.lean#L183) | [bulk](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Pair.lean#L220) |

## External proof locations: read but not locally replayed

OpenAI source snapshot: [25d68c071b4859f800ddbe07a3d51f37830104d2](https://github.com/openai/math/commit/25d68c071b4859f800ddbe07a3d51f37830104d2). Beal release file commit: [b114a055eff859a44125453ac48797b1e16702db](https://github.com/openai/math/commit/b114a055eff859a44125453ac48797b1e16702db), 15 December 2026, 07:37:17 UTC. Proof edition 14 December 2026.

| Exact obligation | External proof source | Status |
|---|---|---|
| bulk | [Pair.lean:220](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Pair.lean#L220) | Source located, independent kernel replay pending |
| mixed33 | [Main.lean:25](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/TwoCubes/Main.lean#L25) | Source located, independent kernel replay pending |
| mixed345 | [Main.lean:15](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Edwards/Main.lean#L15) | Source located, independent kernel replay pending |
| mixed34 | [Signature34.lean:94](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Mordell/Signature34.lean#L94) | Source located, independent kernel replay pending |
| small333 | [SmallSignatures.lean:18](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/SmallSignatures.lean#L18) | Source located, independent kernel replay pending |
| small334 | [SmallSignatures.lean:37](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/SmallSignatures.lean#L37) | Source located, independent kernel replay pending |
| small344 | [SmallSignatures.lean:50](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/SmallSignatures.lean#L50) | Source located, independent kernel replay pending |
| endpoint | [Main.lean:31](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Main.lean#L31) | Source located, independent kernel replay pending |

The shortest faithful integration is to import their actual proved OAI.NumberTheory.Beal.conjecture (not the ComparatorChallenges statement with a placeholder) under a compatible dependency lock, transport its prime witness to a common-divisor witness, then apply [`externalBealCommonDivisor_to_finalRoot`](../lean/MCore/OpenMath/BealQ10FinalRoot.lean#L96). A proposed adapter for that environment is:

```lean
-- Proposed external adapter; NOT independently compiled in this audit.
import OAI.NumberTheory.Beal.Main
import MCore.OpenMath.BealQ10SortedSignatureBridge
namespace MCore.OpenMath.BealQ10
theorem importedOpenAIBeal_to_finalRoot : FinalRoot := by
  apply externalBealCommonDivisor_to_finalRoot
  intro a b c x y z ha hb hc hx hy hz heq
  obtain ⟨p, hp, hpa, hpb, hpc⟩ :=
    OAI.NumberTheory.Beal.conjecture a b c x y z ha hb hc hx hy hz heq
  exact ⟨p, hp.one_lt, hpa, hpb, hpc⟩
end MCore.OpenMath.BealQ10
```

This proposed adapter is not included in the default build or certified. OpenAI pins Lean 4.34.1 and Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612; this historical project uses Lean 4.33.1 and its old Mathlib pin specifies 4.33.0. External diagonal FLT wrappers and the OpenAI source need compatible independent replay and transitive axiom checks.

## Certification policy

Never substitute a structural implication or a comparator challenge with a placeholder for an inhabited terminal theorem. Preserve all mathematical hypotheses, record exact source hashes and commit dates, verify each correction under its actual declared domain, and record open obligations explicitly. The source and log demonstrate corrections, not priority, appropriation, or a completed proof by either party.

**Final state: OPEN_MATH. No unconditional Beal proof was obtained in this repair.**
