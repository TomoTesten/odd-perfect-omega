import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7X.T19
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, false, 58, 2⟩, ⟨17, false, 34, 2⟩, ⟨257, false, 18, 2⟩, ⟨86183, false, 4, 0⟩], [], 86184⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 86183 4 (.bad 11 .small) (.fixBad 86183 6 (.bad 29 .small) (.fixBad 86183 8 (.bad 37 .small) (.jump 273551 (.split 273551 .small [] .low (.vru 3 [2, 7, 2, 3, 2, 29, 2, 11, 2, 3, 2, 71, 2, 5, 2, 3, 2, 1]))))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7X.T19
