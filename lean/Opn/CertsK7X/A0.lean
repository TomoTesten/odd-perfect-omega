import Opn.Soundness
import Opn.CertsK7X.T0
import Opn.CertsK7X.A1
import Opn.CertsK7X.A2
import Opn.CertsK7X.A3
import Opn.CertsK7X.A4
import Opn.CertsK7X.A5

namespace Opn.Cert.CertsK7X.T0
open Opn.Cert

theorem un0 : ∀ N, ¬ Sat 7 st0 N := check_sound allUnsat_nil c0 st0 ok0
theorem un1 : ∀ N, ¬ Sat 7 st1 N := check_sound allUnsat_nil c1 st1 ok1
theorem un2 : ∀ N, ¬ Sat 7 st2 N := check_sound allUnsat_nil c2 st2 ok2
theorem un3 : ∀ N, ¬ Sat 7 st3 N := check_sound allUnsat_nil c3 st3 ok3
theorem un4 : ∀ N, ¬ Sat 7 st4 N := check_sound allUnsat_nil c4 st4 ok4
theorem un5 : ∀ N, ¬ Sat 7 st5 N := check_sound allUnsat_nil c5 st5 ok5
theorem un6 : ∀ N, ¬ Sat 7 st6 N := check_sound (allUnsat_cons Opn.Cert.CertsK7X.T2.root_un (allUnsat_cons Opn.Cert.CertsK7X.T3.root_un allUnsat_nil)) c6 st6 ok6
theorem un7 : ∀ N, ¬ Sat 7 st7 N := check_sound (allUnsat_cons un5 (allUnsat_cons un6 allUnsat_nil)) c7 st7 ok7
theorem un8 : ∀ N, ¬ Sat 7 st8 N := check_sound (allUnsat_cons un4 (allUnsat_cons un7 (allUnsat_cons Opn.Cert.CertsK7X.T4.root_un allUnsat_nil))) c8 st8 ok8
theorem un9 : ∀ N, ¬ Sat 7 st9 N := check_sound (allUnsat_cons un0 (allUnsat_cons un1 (allUnsat_cons un2 (allUnsat_cons un3 (allUnsat_cons un8 (allUnsat_cons Opn.Cert.CertsK7X.T1.root_un (allUnsat_cons Opn.Cert.CertsK7X.T5.root_un allUnsat_nil))))))) c9 st9 ok9
theorem root_un : ∀ N, ¬ Sat 7 st9 N := un9

/-- No odd perfect number has exactly 7 distinct prime factors. -/
theorem omega_ne : ∀ N : ℕ, Odd N → N.Perfect → N.primeFactors.card ≠ 7 :=
  fun N ho hp hk => root_un N (sat_root ho hp hk)

end Opn.Cert.CertsK7X.T0
