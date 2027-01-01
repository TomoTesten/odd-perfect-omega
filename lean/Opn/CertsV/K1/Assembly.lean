import Opn.Soundness
import Opn.CertsV.K1.P0

namespace Opn.Cert.CertsV.K1
open Opn.Cert

theorem un0 : ∀ N, ¬ Sat 1 st0 N := check_sound allUnsat_nil c0 st0 ok0

/-- No odd perfect number has exactly 1 distinct prime factors. -/
theorem omega_ne : ∀ N : ℕ, Odd N → N.Perfect → N.primeFactors.card ≠ 1 :=
  fun N ho hp hk => un0 N (sat_root ho hp hk)

end Opn.Cert.CertsV.K1
