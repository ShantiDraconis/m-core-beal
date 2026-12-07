import Mathlib
import MCore.BealSpecification

namespace MCore

theorem localPrime_of_natPrime {p : Nat} (hp : Nat.Prime p) :
    IsPrime p := by
  refine ⟨hp.one_lt, ?_⟩
  intro d hd
  exact (Nat.dvd_prime hp).mp hd

theorem prime_two_bases_ab (d : BealData) {p : Nat}
    (hp : Nat.Prime p) (ha : p ∣ d.a) (hb : p ∣ d.b) :
    p ∣ d.c := by
  have h : p ∣ d.a ^ d.x + d.b ^ d.y :=
    dvd_add (dvd_pow ha (by omega)) (dvd_pow hb (by omega))
  rw [d.equation] at h
  exact hp.dvd_of_dvd_pow h

theorem prime_two_bases_ac (d : BealData) {p : Nat}
    (hp : Nat.Prime p) (ha : p ∣ d.a) (hc : p ∣ d.c) :
    p ∣ d.b := by
  have hsum : p ∣ d.a ^ d.x + d.b ^ d.y := by
    rw [d.equation]
    exact dvd_pow hc (by omega)
  exact hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right (dvd_pow ha (by omega))).mpr hsum)

theorem primitive_ab (d : BealData) (h : BealCounterexample d)
    {p : Nat} (hp : Nat.Prime p) (ha : p ∣ d.a) :
    ¬ p ∣ d.b := by
  intro hb
  exact h ⟨p, localPrime_of_natPrime hp, ha, hb, prime_two_bases_ab d hp ha hb⟩

theorem primitive_ac (d : BealData) (h : BealCounterexample d)
    {p : Nat} (hp : Nat.Prime p) (ha : p ∣ d.a) :
    ¬ p ∣ d.c := by
  intro hc
  exact h ⟨p, localPrime_of_natPrime hp, ha, prime_two_bases_ac d hp ha hc, hc⟩

theorem prime_two_bases_bc (d : BealData) {p : Nat}
    (hp : Nat.Prime p) (hb : p ∣ d.b) (hc : p ∣ d.c) :
    p ∣ d.a := by
  have hsum : p ∣ d.b ^ d.y + d.a ^ d.x := by
    rw [Nat.add_comm, d.equation]
    exact dvd_pow hc (by omega)
  exact hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_right (dvd_pow hb (by omega))).mpr hsum)

theorem primitive_bc (d : BealData) (h : BealCounterexample d)
    {p : Nat} (hp : Nat.Prime p) (hb : p ∣ d.b) :
    ¬ p ∣ d.c := by
  intro hc
  exact h ⟨p, localPrime_of_natPrime hp, prime_two_bases_bc d hp hb hc, hb, hc⟩

#print axioms MCore.primitive_bc
#print axioms MCore.primitive_ab
#print axioms MCore.primitive_ac

end MCore
