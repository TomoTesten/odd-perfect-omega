import Opn.CertsV.K3.States

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsV.K3
open Opn.Cert

noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 3 .small [] (.fixOk 3 2 (.ok [(13, .small)] 0) (.upw [2, 1]) (.fixOk 3 4 (.ok [(11, .small)] 0) (.vru 3 []) (.vru 3 [2, 1]))) (.upw [2, 1, 2, 1, 2, 3, 2, 1]))
theorem ok0 : check 3 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsV.K3
