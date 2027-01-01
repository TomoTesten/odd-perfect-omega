import Opn.Soundness
import Opn.CertsK7X.T11

namespace Opn.Cert.CertsK7X.T11
open Opn.Cert

theorem un0 : ∀ N, ¬ Sat 7 st0 N := check_sound allUnsat_nil c0 st0 ok0
theorem un1 : ∀ N, ¬ Sat 7 st1 N := check_sound (allUnsat_cons un0 allUnsat_nil) c1 st1 ok1
theorem un2 : ∀ N, ¬ Sat 7 st2 N := check_sound (allUnsat_cons un1 allUnsat_nil) c2 st2 ok2
theorem un3 : ∀ N, ¬ Sat 7 st3 N := check_sound (allUnsat_cons un2 allUnsat_nil) c3 st3 ok3
theorem root_un : ∀ N, ¬ Sat 7 st3 N := un3

end Opn.Cert.CertsK7X.T11
