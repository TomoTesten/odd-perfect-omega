import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T3
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 2, 0⟩, ⟨13, false, 10, 2⟩, ⟨5, true, 6, 0⟩, ⟨19531, false, 4, 0⟩, ⟨103, false, 6, 0⟩], [], 114⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 127 .small [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.vru 5 []) (.split 131 .small [2, 3, 2] (.fixOk 131 2 (.ok [(17293, .small)] 0) .up (.fixBad 131 4 (.bad 61 .small) (.jump 209 (.upw [11, 2, 1])))) (.split 137 .small [2, 7, 2, 3, 2] (.typ 137 (.vr 5) (.vru 5 [])) (.split 139 .small [2] (.vru 5 []) (.split 149 .small [2, 3, 2, 11, 2, 5, 2, 3, 2] (.typ 149 (.fixOk 149 1 (.ok [] 0) (.vr 5) (.jump 175 (.upw [5, 2, 3, 2, 1]))) (.vru 5 [])) (.split 151 .small [2] (.fixBad 151 2 (.bad 7 .small) (.fixOk 151 4 (.ok [(104670301, (.pratt 11 (.cons 2 .small (.cons 3 .small (.cons 5 .small (.cons 7 .small (.cons 49843 .small .nil)))))))] 0) .up (.jump 173 (.xscan 173 7 [] .up)))) (.split 157 .small [2, 3, 2, 5, 2] (.typ 157 (.vr 5) (.vru 5 [])) (.upw [2, 3, 2, 7, 2, 1, 2, 3, 2, 1]))))))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T3
