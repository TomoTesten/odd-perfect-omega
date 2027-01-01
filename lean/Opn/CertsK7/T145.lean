import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T145
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨19, false, 8, 0⟩, ⟨97, false, 6, 2⟩, ⟨12689, false, 1, 2⟩], [], 12690⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 12689 2 (.bad 109 .small) (.jump 33669 (.vru 5 [3, 2, 11, 2, 151, 2, 3, 2, 7, 2, 1])))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T145
