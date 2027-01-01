import Opn.Soundness
import Opn.CertsV.K5.P0

namespace Opn.Cert.CertsV.K5
open Opn.Cert

theorem un0 : ∀ N, ¬ Sat 5 st0 N := check_sound allUnsat_nil c0 st0 ok0
theorem un1 : ∀ N, ¬ Sat 5 st1 N := check_sound (allUnsat_cons un0 allUnsat_nil) c1 st1 ok1

/-- No odd perfect number has exactly 5 distinct prime factors. -/
theorem omega_ne : ∀ N : ℕ, Odd N → N.Perfect → N.primeFactors.card ≠ 5 :=
  fun N ho hp hk => un1 N (sat_root ho hp hk)

end Opn.Cert.CertsV.K5
