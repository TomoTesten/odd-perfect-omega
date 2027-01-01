import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T2
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 2, 0⟩, ⟨13, false, 14, 2⟩, ⟨5, false, 22, 2⟩, ⟨47, false, 10, 0⟩], [], 2720⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 2729 .small [2, 3, 2, 7, 2, 5, 2, 3, 2] (.typ 2729 (.vr 5) (.fixOk 2729 2 (.ok [(7450171, (.pratt 3 (.cons 2 .small (.cons 3 .small (.cons 5 .small (.cons 7 .small (.cons 13 .small (.cons 2729 .small .nil))))))))] 0) (.vru 5 []) (.fixBad 2729 4 (.bad 251 .small) (.jump 2752 (.vru 5 [2, 1]))))) (.split 2731 .small [2] (.fixBad 2731 2 (.bad 61 .small) (.fixBad 2731 4 (.bad 11 .small) (.jump 2749 (.split 2749 .small [] (.typ 2749 (.vr 5) .low) (.vru 5 [2, 3, 2, 1]))))) (.vru 5 [2, 3, 2, 5, 2, 7, 2, 3, 2, 1, 2, 13, 2, 3, 2, 41, 2, 1])))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T2
