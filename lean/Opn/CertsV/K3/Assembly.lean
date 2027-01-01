import Opn.Soundness
import Opn.CertsV.K3.P0

namespace Opn.Cert.CertsV.K3
open Opn.Cert

theorem un0 : ∀ N, ¬ Sat 3 st0 N := check_sound allUnsat_nil c0 st0 ok0

/-- No odd perfect number has exactly 3 distinct prime factors. -/
theorem omega_ne : ∀ N : ℕ, Odd N → N.Perfect → N.primeFactors.card ≠ 3 :=
  fun N ho hp hk => un0 N (sat_root ho hp hk)

end Opn.Cert.CertsV.K3
