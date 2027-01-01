import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T43
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 10, 0⟩, ⟨7, false, 12, 0⟩, ⟨83, false, 6, 0⟩, ⟨89, false, 6, 2⟩], [], 98⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 101 .small [2, 3, 2] (.typ 101 (.fixBad 101 1 (.bad 17 .small) (.jump 111 (.upw [3, 2, 1]))) (.fixOk 101 2 (.ok [(10303, .small)] 0) .up (.fixBad 101 4 (.bad 5 .small) (.jump 111 (.upw [3, 2, 1]))))) (.split 103 .small [2] (.fixOk 103 2 (.ok [(3571, .small)] 0) .up (.fixOk 103 4 (.ok [(10332211, (.pratt 2 (.cons 2 .small (.cons 3 .small (.cons 5 .small (.cons 7 .small (.cons 49201 .small .nil)))))))] 0) .up (.jump 109 (.xscan 109 7 [] .up)))) (.upw [2, 3, 2, 1, 2, 1])))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T43
