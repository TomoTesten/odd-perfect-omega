import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T11
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 10, 0⟩, ⟨5, false, 5, 1⟩], [], 6⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := .low
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T11
