import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsV.K5
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 1, 0⟩], [], 4⟩
noncomputable def st1 : St := ⟨[], [], 3⟩
end Opn.Cert.CertsV.K5
