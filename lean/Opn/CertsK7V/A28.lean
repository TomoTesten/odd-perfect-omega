import Opn.Soundness
import Opn.CertsK7V.T28

namespace Opn.Cert.CertsK7V.T28
open Opn.Cert

theorem un0 : ∀ N, ¬ Sat 7 st0 N := check_sound allUnsat_nil c0 st0 ok0
theorem un1 : ∀ N, ¬ Sat 7 st1 N := check_sound (allUnsat_cons un0 allUnsat_nil) c1 st1 ok1
theorem un2 : ∀ N, ¬ Sat 7 st2 N := check_sound (allUnsat_cons un1 allUnsat_nil) c2 st2 ok2
theorem root_un : ∀ N, ¬ Sat 7 st2 N := un2

end Opn.Cert.CertsK7V.T28
