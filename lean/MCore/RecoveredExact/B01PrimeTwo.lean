import MCore.B01ConductorLevel
import MCore.RecoveredExact.PrimeTwo

namespace MCore.B01ConductorLevel

theorem four_not_dvd_proved {d : T59ResidualCandidate} {N : Nat}
    (hN : B01ConductorLevel d N) : ¬ 4 ∣ N :=
  four_not_dvd hN MCore.RecoveredExact.isPrime_two

#print axioms MCore.RecoveredExact.isPrime_two
#print axioms MCore.B01ConductorLevel.four_not_dvd_proved
#check MCore.B01ConductorLevel.four_not_dvd_proved

end MCore.B01ConductorLevel
