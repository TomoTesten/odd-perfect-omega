import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T24
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, true, 2, 0⟩, ⟨31, false, 8, 0⟩, ⟨53, false, 6, 2⟩], [], 84⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 89 .small [2, 5, 2, 3, 2] (.typ 89 (.fixOk 89 1 (.ok [] 0) (.vr 3) (.fixBad 89 5 (.bad 7 .small) (.jump 106 (.scan 106 [] (.split 107 .small [] (.fixBad 107 2 (.bad 7 .small) (.fixBad 107 4 (.over [(211, .small)] 627091) (.jump 23052 (.upw [2, 1])))) (.scan 212 [(.w 109 [2, 3, 2, 17, 2, 11, 2, 3, 2, 7, 2, 5, 2, 3, 2, 31, 2, 1]), (.w 113 [2, 11, 2, 3, 2, 7, 2, 19, 2, 3, 2, 1]), (.d 119 7), (.d 121 11)] .up)))))) (.fixOk 89 2 (.ok [(8011, .small)] 0) (.vru 3 []) (.fixBad 89 4 (.over [(131, .small), (691, .small), (701, .small)] 0) (.jump 106 (.vru 3 [2, 1]))))) (.vru 3 [2, 7, 2, 3, 2, 5, 2, 1, 2, 3, 2, 1]))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T24
