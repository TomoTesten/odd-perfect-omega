import Opn.Soundness
import Opn.CertsK7.T120

namespace Opn.Cert.CertsK7.T120
open Opn.Cert

theorem un0 : ∀ N, ¬ Sat 7 st0 N := check_sound allUnsat_nil c0 st0 ok0
theorem root_un : ∀ N, ¬ Sat 7 st0 N := un0

end Opn.Cert.CertsK7.T120
