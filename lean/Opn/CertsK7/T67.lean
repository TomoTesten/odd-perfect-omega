import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T67
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨7, false, 12, 0⟩, ⟨19, false, 8, 0⟩, ⟨23, false, 8, 0⟩, ⟨31, false, 8, 0⟩], [], 830⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 839 .small [2, 3, 2, 7, 2, 5, 2, 3, 2] (.vru 3 []) (.split 853 .small [2, 29, 2, 3, 2, 5, 2, 7, 2, 3, 2, 23, 2] (.typ 853 (.vr 3) (.fixBad 853 2 (.bad 43 .small) (.jump 953 (.xscan 953 5 [] .up)))) (.split 857 .small [2, 3, 2] (.typ 857 (.fixBad 857 1 (.bad 11 .small) (.jump 948 (.upw [2, 13, 2, 3, 2, 1]))) (.vru 3 [])) (.split 859 .small [2] (.fixOk 859 2 (.ok [(246247, .small)] 0) .up (.jump 945 (.upw [3, 2, 1]))) (.split 863 .small [2, 3, 2] (.vru 3 []) (.split 877 .small [2, 5, 2, 3, 2, 11, 2, 13, 2, 3, 2, 5, 2] (.typ 877 (.vr 3) (.fixBad 877 2 (.bad 37 .small) (.jump 924 (.upw [2, 5, 2, 3, 2, 1])))) (.split 881 .small [2, 3, 2] (.typ 881 (.fixOk 881 1 (.ok [] 0) (.vr 3) (.jump 920 (.upw [2, 3, 2, 13, 2, 5, 2, 3, 2, 1]))) (.vru 3 [])) (.split 883 .small [2] (.fixOk 883 2 (.ok [(260191, .small)] 0) .up (.jump 918 (.upw [2, 1]))) (.split 887 .small [2, 3, 2] (.vru 3 []) (.upw [2, 7, 2, 3, 2, 19, 2, 5, 2, 3, 2, 29, 2, 17, 2, 3, 2, 5, 2, 1, 2, 3, 2, 1]))))))))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T67
