import Opn.CertsV.K0.States

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsV.K0
open Opn.Cert

noncomputable def T0 : List St := []
noncomputable def c0 : Cert := .up
theorem ok0 : check 0 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsV.K0
