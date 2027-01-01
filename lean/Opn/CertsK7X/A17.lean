import Opn.Soundness
import Opn.CertsK7X.T17

namespace Opn.Cert.CertsK7X.T17
open Opn.Cert

theorem un0 : ∀ N, ¬ Sat 7 st0 N := check_sound allUnsat_nil c0 st0 ok0
theorem root_un : ∀ N, ¬ Sat 7 st0 N := un0

end Opn.Cert.CertsK7X.T17
