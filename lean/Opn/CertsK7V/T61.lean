import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T61
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 30, 0⟩, ⟨7, true, 2, 0⟩, ⟨19, false, 12, 0⟩, ⟨13, false, 14, 2⟩, ⟨643, false, 6, 0⟩], [], 2448⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 2459 .small [2, 31, 2, 3, 2, 11, 2, 5, 2, 3, 2] (.vru 3 []) (.split 2467 .small [2, 23, 2, 3, 2, 5, 2] (.fixBad 2467 2 (.bad 271 .small) (.fixBad 2467 4 (.bad 11 .small) (.jump 2636 (.upw [2, 3, 2, 7, 2, 19, 2, 3, 2, 5, 2, 1])))) (.split 2473 .small [2, 3, 2, 7, 2] (.typ 2473 (.vr 3) (.fixBad 2473 2 (.bad 73 .small) (.fixBad 2473 4 (.bad 11 .small) (.jump 2629 (.upw [11, 2, 3, 2, 1]))))) (.split 2477 .small [2, 3, 2] (.typ 2477 (.vr 3) (.vru 3 [])) (.split 2503 .small [2, 37, 2, 3, 2, 13, 2, 5, 2, 3, 2, 19, 2, 47, 2, 3, 2, 5, 2, 11, 2, 3, 2, 41, 2] (.fixBad 2503 2 (.bad 163 .small) (.fixBad 2503 4 (.bad 1061 .small) (.jump 2596 (.upw [2, 7, 2, 23, 2, 3, 2, 19, 2, 5, 2, 3, 2, 1])))) (.split 2521 .small [2, 3, 2, 23, 2, 13, 2, 3, 2, 7, 2, 5, 2, 3, 2, 11, 2] (.typ 2521 (.vr 3) (.fixBad 2521 2 (.bad 577 .small) (.fixBad 2521 4 (.bad 5 .small) (.jump 2577 (.upw [3, 2, 1]))))) (.split 2531 .small [2, 3, 2, 5, 2, 7, 2, 3, 2] (.vru 3 []) (.split 2539 .small [2, 17, 2, 3, 2, 43, 2] (.fixOk 2539 2 (.ok [(2149687, (.pratt 11 (.cons 2 .small (.cons 3 .small (.cons 7 .small (.cons 11 .small (.cons 47 .small .nil)))))))] 0) .up (.fixBad 2539 4 (.bad 11 .small) (.jump 2559 (.upw [3, 2, 13, 2, 11, 2, 3, 2, 17, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2, 1])))) (.split 2543 .small [2, 3, 2] (.vru 3 []) (.upw [2, 5, 2, 3, 2, 1, 2, 1]))))))))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T61
