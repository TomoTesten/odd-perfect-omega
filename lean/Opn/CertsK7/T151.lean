import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T151
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨19, false, 8, 0⟩, ⟨97, false, 6, 2⟩, ⟨18089, false, 5, 1⟩, ⟨19489, false, 1, 0⟩], [], 19490⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 19489 2 (.bad 79 .small) (.jump 521705 (.xscan 521710 3 [] .up)))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T151
