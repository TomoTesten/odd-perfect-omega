import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T38
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 10, 0⟩, ⟨7, false, 12, 0⟩, ⟨37, false, 8, 2⟩, ⟨97, false, 6, 2⟩], [], 432⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 433 .small [2] (.typ 433 (.fixBad 433 1 (.bad 31 .small) (.jump 440 (.upw [2, 3, 2, 1]))) (.fixOk 433 2 (.ok [(1693, .small)] 0) .up (.jump 440 (.upw [2, 3, 2, 1])))) (.upw [2, 3, 2, 19, 2, 1, 2, 3, 2, 1]))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T38
