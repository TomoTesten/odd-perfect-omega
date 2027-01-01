import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7X.T30
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 42, 0⟩, ⟨5, false, 30, 2⟩, ⟨37, false, 14, 2⟩, ⟨41, false, 14, 2⟩], [], 42⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.jump 80 (.split 83 .small [2, 3, 2] (.fixBad 83 2 (.bad 19 .small) (.jump 3071 (.vru 3 [37, 2, 7, 2, 3, 2, 17, 2, 1]))) (.split 89 .small [2, 5, 2, 3, 2] (.typ 89 (.vr 3) (.jump 870 (.vru 3 [2, 13, 2, 3, 2, 5, 2, 1]))) (.split 97 .small [2, 7, 2, 3, 2, 5, 2] (.typ 97 (.vr 3) (.jump 480 (.vru 5 [2, 13, 2, 3, 2, 5, 2, 1]))) (.split 101 .small [2, 3, 2] (.typ 101 (.vr 3) (.fixOk 101 2 (.ok [(10303, .small)] 0) (.jump 417 (.upw [3, 2, 1])) (.fixBad 101 4 (.bad 31 .small) (.fixBad 101 6 (.bad 71 .small) (.fixBad 101 8 (.bad 19 .small) (.jump 401 (.split 401 .small [] (.typ 401 (.vr 3) .low) (.vru 3 [2, 13, 2, 3, 2, 11, 2, 1])))))))) (.split 103 .small [2] (.jump 372 (.vru 5 [2, 1])) (.split 107 .small [2, 3, 2] (.jump 327 (.vru 3 [3, 2, 7, 2, 1])) (.split 109 .small [2] (.typ 109 (.vr 3) (.jump 309 (.vru 5 [3, 2, 1]))) (.split 113 .small [2, 3, 2] (.typ 113 (.vr 3) (.fixBad 113 2 (.bad 13 .small) (.fixBad 113 4 (.bad 11 .small) (.fixBad 113 6 (.bad 7 .small) (.fixBad 113 8 (.bad 13 .small) (.jump 281 (.split 281 .small [] (.typ 281 (.vr 3) .low) (.vru 3 [2, 1])))))))) (.split 127 .small [2, 5, 2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2] (.jump 220 (.vru 5 [2, 13, 2, 1])) (.split 131 .small [2, 3, 2] (.jump 209 (.vru 3 [11, 2, 1])) (.split 137 .small [2, 7, 2, 3, 2] (.typ 137 (.vr 3) (.jump 195 (.vru 3 [3, 2, 1]))) (.split 139 .small [2] (.fixBad 139 2 (.bad 13 .small) (.fixOk 139 4 (.ok [(9170881, (.pratt 19 (.cons 2 .small (.cons 3 .small (.cons 5 .small (.cons 41 .small (.cons 233 .small .nil)))))))] 0) (.jump 191 (.vrn 5 25 6556510925292968749 [298023223876953124] [])) (.fixBad 139 6 (.bad 29 .small) (.fixBad 139 8 (.bad 13 .small) (.jump 191 (.split 191 .small [] .low (.vru 5 [2, 1]))))))) (.split 149 .small [2, 3, 2, 11, 2, 5, 2, 3, 2] (.jump 174 (.vrn 3 18 2324522933 [387420488] [2, 5, 2, 3, 2, 1])) (.split 151 .small [2] (.jump 172 (.vru 3 [2, 1])) (.split 157 .small [2, 3, 2, 5, 2] (.jump 164 (.vrn 5 13 21972656249 [1220703124] [2, 3, 2, 1])) (.vru 3 [2, 3, 2, 7, 2, 1, 2, 3, 2, 1])))))))))))))))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7X.T30
