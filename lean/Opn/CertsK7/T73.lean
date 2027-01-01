import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T73
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨19, false, 8, 0⟩, ⟨97, false, 6, 2⟩, ⟨10169, false, 1, 2⟩], [], 10170⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 10169 2 (.bad 13 .small) (.jump 98329 (.vru 5 [7, 2, 3, 2, 107, 2, 5, 2, 3, 2, 29, 2, 43, 2, 3, 2, 5, 2, 1])))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T73
