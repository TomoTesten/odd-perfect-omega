import Opn.CertsV.K2.States

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsV.K2
open Opn.Cert

noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.upw [1, 2, 1])
theorem ok0 : check 2 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsV.K2
