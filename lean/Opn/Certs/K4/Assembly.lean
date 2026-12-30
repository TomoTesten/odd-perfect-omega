import Opn.Soundness
import Opn.Certs.K4.P0

namespace Opn.Cert.K4
open Opn.Cert

theorem un0 : ∀ N, ¬ Sat 4 st0 N := check_sound allUnsat_nil c0 st0 ok0
theorem un1 : ∀ N, ¬ Sat 4 st1 N := check_sound (allUnsat_cons un0 allUnsat_nil) c1 st1 ok1
theorem un2 : ∀ N, ¬ Sat 4 st2 N := check_sound (allUnsat_cons un1 allUnsat_nil) c2 st2 ok2

/-- No odd perfect number has exactly 4 distinct prime factors. -/
theorem omega_ne : ∀ N : ℕ, Odd N → N.Perfect → N.primeFactors.card ≠ 4 :=
  fun N ho hp hk => un2 N (sat_root ho hp hk)

end Opn.Cert.K4
