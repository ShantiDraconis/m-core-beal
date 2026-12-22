import MCore.OpenMath.BealQ10FinalRoot

namespace MCore.OpenMath.BealQ10

/-- Primitive sum of the powered terms, with all three orientations allowed.
    Pairwise gcd=1 is the elementary form of pairwise Nat.Coprime. -/
structure PrimitivePowerSum (a b c : Nat) : Prop where
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  ab : Nat.gcd a b = 1
  bc : Nat.gcd b c = 1
  ac : Nat.gcd a c = 1
  eqn : a = b + c ∨ b = a + c ∨ c = a + b

theorem gcd_one_of_noPair
    {u v : Nat} (hu : 0 < u)
    (h : ¬ ∃ q : Nat, MCore.T11PairCommonDivisor q u v) :
    Nat.gcd u v = 1 := by
  have hp : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left _ hu
  by_cases he : Nat.gcd u v = 1
  · exact he
  · have hgt : 1 < Nat.gcd u v := by omega
    exact False.elim (h ⟨Nat.gcd u v, hgt, Nat.gcd_dvd_left u v, Nat.gcd_dvd_right u v⟩)

theorem primitiveReduced_powerSum (r : PrimitiveReducedCandidate) :
    PrimitivePowerSum (r.a ^ r.x) (r.b ^ r.y) (r.c ^ r.z) := by
  rcases primitiveReduced_powered_pairwise r with ⟨hab, hac, hbc⟩
  exact ⟨Nat.pow_pos r.a_pos, Nat.pow_pos r.b_pos, Nat.pow_pos r.c_pos,
    gcd_one_of_noPair (Nat.pow_pos r.a_pos) hab,
    gcd_one_of_noPair (Nat.pow_pos r.b_pos) hbc,
    gcd_one_of_noPair (Nat.pow_pos r.a_pos) hac,
    Or.inr (Or.inr r.equation.symm)⟩

theorem PrimitivePowerSum.bac {a b c : Nat} (h : PrimitivePowerSum a b c) :
    PrimitivePowerSum b a c := by
  exact ⟨h.b_pos, h.a_pos, h.c_pos, by simpa [Nat.gcd_comm] using h.ab,
    h.ac, h.bc, by have := h.eqn; omega⟩

theorem PrimitivePowerSum.acb {a b c : Nat} (h : PrimitivePowerSum a b c) :
    PrimitivePowerSum a c b := by
  exact ⟨h.a_pos, h.c_pos, h.b_pos, h.ac, by simpa [Nat.gcd_comm] using h.bc,
    h.ab, by have := h.eqn; omega⟩

theorem PrimitivePowerSum.bca {a b c : Nat} (h : PrimitivePowerSum a b c) :
    PrimitivePowerSum b c a := h.bac.acb

theorem PrimitivePowerSum.cab {a b c : Nat} (h : PrimitivePowerSum a b c) :
    PrimitivePowerSum c a b := h.acb.bac

theorem PrimitivePowerSum.cba {a b c : Nat} (h : PrimitivePowerSum a b c) :
    PrimitivePowerSum c b a := h.bca.bac

/-- Signature exclusion matches the mathematical interface of an all-orders
    primitive sum. No exclusion is provided by a mere signature label. -/
def SortedPowerExclude (i j k : Nat) : Prop :=
  ∀ {a b c : Nat}, ¬ PrimitivePowerSum (a ^ i) (b ^ j) (c ^ k)

/-- Four general sorted exclusion families plus three exceptional signatures.
    Independent core interface; external spectral, descent and finite
    exclusions must be supplied by their own audited proofs. -/
structure SortedSignatureMinCut : Prop where
  bulk : ∀ {i j k : Nat}, ReducedExponent i → ReducedExponent j →
    ReducedExponent k → i ≤ j → j ≤ k → (4 ≤ i ∨ 5 ≤ j) → SortedPowerExclude i j k
  mixed33 : ∀ {k : Nat}, MCore.IsPrime k → 5 ≤ k → SortedPowerExclude 3 3 k
  mixed345 : SortedPowerExclude 3 4 5
  mixed34 : ∀ {k : Nat}, MCore.IsPrime k → 7 ≤ k → SortedPowerExclude 3 4 k
  small333 : SortedPowerExclude 3 3 3
  small334 : SortedPowerExclude 3 3 4
  small344 : SortedPowerExclude 3 4 4

private theorem not_prime_six : ¬ MCore.IsPrime 6 := by
  intro hp
  have h := hp.2 2 (by decide)
  omega

theorem sortedSignatureMinCut_eliminates_sorted
    (K : SortedSignatureMinCut) {i j k : Nat}
    (hi : ReducedExponent i) (hj : ReducedExponent j) (hk : ReducedExponent k)
    (hij : i ≤ j) (hjk : j ≤ k) : SortedPowerExclude i j k := by
  by_cases hb : 4 ≤ i ∨ 5 ≤ j
  · exact K.bulk hi hj hk hij hjk hb
  have hi3 : i = 3 := by have := hi.1; omega
  subst i
  have hj34 : j = 3 ∨ j = 4 := by omega
  rcases hj34 with rfl | rfl
  · have hkCases : k = 3 ∨ k = 4 ∨ 5 ≤ k := by omega
    rcases hkCases with rfl | rfl | hk5
    · exact K.small333
    · exact K.small334
    · exact K.mixed33 (hk.2.resolve_left (by omega)) hk5
  · have hkCases : k = 4 ∨ k = 5 ∨ k = 6 ∨ 7 ≤ k := by omega
    rcases hkCases with rfl | rfl | rfl | hk7
    · exact K.small344
    · exact K.mixed345
    · exact False.elim (not_prime_six (hk.2.resolve_left (by decide)))
    · exact K.mixed34 (hk.2.resolve_left (by omega)) hk7

/-- All six orders are handled without changing the primitive-sum condition. -/
theorem sortedSignatureMinCut_eliminates_candidate
    (K : SortedSignatureMinCut) (r : PrimitiveReducedCandidate) : False := by
  have h := primitiveReduced_powerSum r
  rcases Nat.le_total r.x r.y with hxy | hyx
  · rcases Nat.le_total r.y r.z with hyz | hzy
    · exact sortedSignatureMinCut_eliminates_sorted K r.x_reduced r.y_reduced r.z_reduced hxy hyz h
    · rcases Nat.le_total r.x r.z with hxz | hzx
      · exact sortedSignatureMinCut_eliminates_sorted K r.x_reduced r.z_reduced r.y_reduced hxz hzy h.acb
      · exact sortedSignatureMinCut_eliminates_sorted K r.z_reduced r.x_reduced r.y_reduced hzx hxy h.cab
  · rcases Nat.le_total r.x r.z with hxz | hzx
    · exact sortedSignatureMinCut_eliminates_sorted K r.y_reduced r.x_reduced r.z_reduced hyx hxz h.bac
    · rcases Nat.le_total r.y r.z with hyz | hzy
      · exact sortedSignatureMinCut_eliminates_sorted K r.y_reduced r.z_reduced r.x_reduced hyz hzx h.bca
      · exact sortedSignatureMinCut_eliminates_sorted K r.z_reduced r.y_reduced r.x_reduced hzy hyx h.cba

/-- Seven concrete M-Core obligations follow from the four sorted families and
    three exceptional cases, provided that all seven exclusion proofs are supplied. -/
theorem sortedSignatureMinCut_to_finalRoot (K : SortedSignatureMinCut) : FinalRoot := by
  exact ⟨⟨fun r _ => sortedSignatureMinCut_eliminates_candidate K r,
           fun r _ => sortedSignatureMinCut_eliminates_candidate K r⟩,
         ⟨fun r _ => sortedSignatureMinCut_eliminates_candidate K r,
          fun r _ => sortedSignatureMinCut_eliminates_candidate K r,
          fun r _ => sortedSignatureMinCut_eliminates_candidate K r,
          fun r _ => sortedSignatureMinCut_eliminates_candidate K r,
          fun r _ => sortedSignatureMinCut_eliminates_candidate K r⟩⟩

theorem sortedSignatureMinCut_to_beal (K : SortedSignatureMinCut) :
    MCore.BealConjecture :=
  finalRoot_closes_beal (sortedSignatureMinCut_to_finalRoot K)

private theorem root_pos_of_pow_pos {a n : Nat} (hn : 0 < n)
    (ha : 0 < a ^ n) : 0 < a := by
  cases a with
  | zero =>
    have hnne : n ≠ 0 := Nat.ne_of_gt hn
    simp [Nat.zero_pow hn] at ha
  | succ a => exact Nat.zero_lt_succ a

private theorem beal_excludes_oriented_sum (B : MCore.BealConjecture)
    {a b c i j k : Nat}
    (hi : ReducedExponent i) (hj : ReducedExponent j) (hk : ReducedExponent k)
    (P : PrimitivePowerSum (a ^ i) (b ^ j) (c ^ k))
    (eq : a ^ i + b ^ j = c ^ k) : False := by
  have hi0 : 0 < i := Nat.lt_trans (by decide : 0 < 2) hi.1
  have hj0 : 0 < j := Nat.lt_trans (by decide : 0 < 2) hj.1
  have hk0 : 0 < k := Nat.lt_trans (by decide : 0 < 2) hk.1
  let d : MCore.BealData := {
    a := a
    b := b
    c := c
    x := i
    y := j
    z := k
    a_pos := root_pos_of_pow_pos hi0 P.a_pos
    b_pos := root_pos_of_pow_pos hj0 P.b_pos
    c_pos := root_pos_of_pow_pos hk0 P.c_pos
    x_gt_two := hi.1
    y_gt_two := hj.1
    z_gt_two := hk.1
    equation := eq
  }
  rcases B d with ⟨q, hq, hqa, hqb, _⟩
  have hd : q ∣ Nat.gcd (a ^ i) (b ^ j) :=
    Nat.dvd_gcd (MCore.T11_dvd_pow_of_dvd hi0 hqa)
      (MCore.T11_dvd_pow_of_dvd hj0 hqb)
  rw [P.ab] at hd
  exact Nat.not_le_of_gt hq.1 (Nat.le_of_dvd (by decide : 0 < (1 : Nat)) hd)

theorem beal_to_sortedPowerExclude (B : MCore.BealConjecture)
    {i j k : Nat} (hi : ReducedExponent i) (hj : ReducedExponent j)
    (hk : ReducedExponent k) : SortedPowerExclude i j k := by
  intro a b c P
  rcases P.eqn with e | e | e
  · exact beal_excludes_oriented_sum B hj hk hi P.bca e.symm
  · exact beal_excludes_oriented_sum B hi hk hj P.acb e.symm
  · exact beal_excludes_oriented_sum B hi hj hk P e.symm

private theorem reduced_three : ReducedExponent 3 := by
  refine ⟨by decide, Or.inr ⟨by decide, ?_⟩⟩
  intro d hd
  have hle : d ≤ 3 := Nat.le_of_dvd (by decide) hd
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact False.elim ((by decide : ¬ 0 ∣ 3) hd)
  · exact Or.inl rfl
  · exact False.elim ((by decide : ¬ 2 ∣ 3) hd)
  · exact Or.inr rfl

private theorem reduced_four : ReducedExponent 4 := ⟨by decide, Or.inl rfl⟩

private theorem reduced_five : ReducedExponent 5 := by
  refine ⟨by decide, Or.inr ⟨by decide, ?_⟩⟩
  intro d hd
  have hle : d ≤ 5 := Nat.le_of_dvd (by decide) hd
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim ((by decide : ¬ 0 ∣ 5) hd)
  · exact Or.inl rfl
  · exact False.elim ((by decide : ¬ 2 ∣ 5) hd)
  · exact False.elim ((by decide : ¬ 3 ∣ 5) hd)
  · exact False.elim ((by decide : ¬ 4 ∣ 5) hd)
  · exact Or.inr rfl

theorem beal_to_sortedSignatureMinCut (B : MCore.BealConjecture) :
    SortedSignatureMinCut := by
  exact {
    bulk := fun hi hj hk _ _ _ => beal_to_sortedPowerExclude B hi hj hk
    mixed33 := fun hp hk => beal_to_sortedPowerExclude B reduced_three reduced_three
      ⟨by omega, Or.inr hp⟩
    mixed345 := beal_to_sortedPowerExclude B reduced_three reduced_four reduced_five
    mixed34 := fun hp hk => beal_to_sortedPowerExclude B reduced_three reduced_four
      ⟨by omega, Or.inr hp⟩
    small333 := beal_to_sortedPowerExclude B reduced_three reduced_three reduced_three
    small334 := beal_to_sortedPowerExclude B reduced_three reduced_three reduced_four
    small344 := beal_to_sortedPowerExclude B reduced_three reduced_four reduced_four
  }

theorem sortedSignatureMinCut_iff_finalRoot :
    SortedSignatureMinCut ↔ FinalRoot :=
  ⟨sortedSignatureMinCut_to_finalRoot,
    fun R => beal_to_sortedSignatureMinCut (finalRoot_closes_beal R)⟩

#print axioms MCore.OpenMath.BealQ10.beal_to_sortedPowerExclude
#print axioms MCore.OpenMath.BealQ10.beal_to_sortedSignatureMinCut
#print axioms MCore.OpenMath.BealQ10.sortedSignatureMinCut_iff_finalRoot
#print axioms MCore.OpenMath.BealQ10.primitiveReduced_powerSum
#print axioms MCore.OpenMath.BealQ10.sortedSignatureMinCut_eliminates_sorted
#print axioms MCore.OpenMath.BealQ10.sortedSignatureMinCut_eliminates_candidate
#print axioms MCore.OpenMath.BealQ10.sortedSignatureMinCut_to_finalRoot
#print axioms MCore.OpenMath.BealQ10.sortedSignatureMinCut_to_beal
end MCore.OpenMath.BealQ10
