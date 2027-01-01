import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T54
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 14, 0⟩, ⟨7, false, 18, 0⟩, ⟨59, false, 8, 0⟩, ⟨83, false, 8, 0⟩], [], 138⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 139 .small [2] (.fixBad 139 2 (.bad 13 .small) (.fixBad 139 4 (.bad 41 .small) (.fixBad 139 6 (.bad 29 .small) (.jump 169 (.upw [13, 2, 3, 2, 1]))))) (.split 149 .small [2, 3, 2, 11, 2, 5, 2, 3, 2] (.typ 149 (.fixBad 149 1 (.bad 5 .small) (.fixBad 149 5 (.bad 5 .small) (.jump 156 (.upw [2, 1])))) (.fixBad 149 2 (.bad 31 .small) (.fixBad 149 4 (.over [(251, .small)] 1976951) (.fixOk 149 6 (.ok [(11016462577051, (.pratt 2 (.cons 2 .small (.cons 3 .small (.cons 5 .small (.cons 7 .small (.cons 31 .small (.cons 103 .small (.cons 149 .small (.cons 7351 .small .nil))))))))))] 0) .up (.jump 156 (.upw [2, 1])))))) (.upw [2, 1, 2, 3, 2, 5, 2, 1])))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T54
