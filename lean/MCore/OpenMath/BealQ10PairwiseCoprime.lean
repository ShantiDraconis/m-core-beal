import MCore.OpenMath.BealQ10PrimitiveReduced
import Mathlib

namespace MCore.OpenMath.BealQ10

theorem primitive_pairwise (r : PrimitiveReducedCandidate) :
    Nat.Coprime r.a r.b ∧ Nat.Coprime r.a r.c ∧ Nat.Coprime r.b r.c := by
  have aux : ∀ q : Nat, MCore.IsPrime q →
      (q ∣ r.a ∧ q ∣ r.b) ∨ (q ∣ r.a ∧ q ∣ r.c) ∨
      (q ∣ r.b ∧ q ∣ r.c) → False := by
    intro q hq h
    have hx : 0 < r.x := by have := r.x_reduced.1; omega
    have hy : 0 < r.y := by have := r.y_reduced.1; omega
    have hz : 0 < r.z := by have := r.z_reduced.1; omega
    rcases h with ⟨ha,hb⟩ | ⟨ha,hc⟩ | ⟨hb,hc⟩
    · have hh : q ∣ r.c ^ r.z := by
        rw [← r.equation]
        exact dvd_add (dvd_pow ha (Nat.ne_of_gt hx)) (dvd_pow hb (Nat.ne_of_gt hy))
      exact r.no_common ⟨q,hq.1,ha,hb,prime_dvd_pow_reflect hq hh⟩
    · have hh : q ∣ r.c ^ r.z - r.a ^ r.x :=
        Nat.dvd_sub (dvd_pow hc (Nat.ne_of_gt hz)) (dvd_pow ha (Nat.ne_of_gt hx))
      rw [← r.equation, Nat.add_sub_cancel_left] at hh
      exact r.no_common ⟨q,hq.1,ha,prime_dvd_pow_reflect hq hh,hc⟩
    · have hh : q ∣ r.c ^ r.z - r.b ^ r.y :=
        Nat.dvd_sub (dvd_pow hc (Nat.ne_of_gt hz)) (dvd_pow hb (Nat.ne_of_gt hy))
      rw [← r.equation, Nat.add_sub_cancel] at hh
      exact r.no_common ⟨q,hq.1,prime_dvd_pow_reflect hq hh,hb,hc⟩
  have bridge (a b : Nat) (ha : 0 < a)
      (H : ∀ q, MCore.IsPrime q → q ∣ a → q ∣ b → False) :
      Nat.Coprime a b := by
    change Nat.gcd a b = 1
    have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
    by_contra hn
    have hgt : 1 < Nat.gcd a b := by omega
    rcases MCore.primeDivisorProperty_proved _ hgt with ⟨q,hq,hd⟩
    exact H q hq (dvd_trans hd (Nat.gcd_dvd_left a b))
      (dvd_trans hd (Nat.gcd_dvd_right a b))
  exact ⟨bridge r.a r.b r.a_pos (fun q hq ha hb => aux q hq (Or.inl ⟨ha,hb⟩)),
    bridge r.a r.c r.a_pos (fun q hq ha hc => aux q hq (Or.inr (Or.inl ⟨ha,hc⟩))),
    bridge r.b r.c r.b_pos (fun q hq hb hc => aux q hq (Or.inr (Or.inr ⟨hb,hc⟩)))⟩

#print axioms MCore.OpenMath.BealQ10.primitive_pairwise
end MCore.OpenMath.BealQ10
