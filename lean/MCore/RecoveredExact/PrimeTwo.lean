import MCore.BealSpecification
namespace MCore.RecoveredExact
theorem isPrime_two : MCore.IsPrime 2 := by
  constructor
  · decide
  · intro d hd
    have hdle : d ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hd0 : d ≠ 0 := by
      intro he
      subst d
      simp at hd
    omega
#print axioms MCore.RecoveredExact.isPrime_two
#check MCore.RecoveredExact.isPrime_two
end MCore.RecoveredExact
