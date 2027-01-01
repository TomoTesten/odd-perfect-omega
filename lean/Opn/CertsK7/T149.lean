import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T149
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨19, false, 8, 0⟩, ⟨97, false, 6, 2⟩, ⟨14669, false, 1, 2⟩], [], 14670⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 14669 2 (.bad 7 .small) (.jump 24790 (.vru 5 [2, 13, 2, 1])))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T149
