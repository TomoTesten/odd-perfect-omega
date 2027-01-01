import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7X.T17
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 42, 0⟩, ⟨5, true, 6, 0⟩, ⟨19531, true, 2, 0⟩, ⟨127159831, false, 4, 0⟩], [], 6⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.jump 16 (.split 17 .small [2] (.typ 17 (.vr 3) (.fixOk 17 2 (.ok [(307, .small)] 0) (.jump 1225 (.upw [5, 2, 3, 2, 1])) (.jump 258 (.vru 3 [2, 7, 2, 3, 2, 1])))) (.split 19 .small [2] (.jump 95 (.vru 3 [5, 2, 1])) (.win 42 [] (.upw [1, 2, 3, 2, 1, 2, 7, 2, 3, 2, 1])))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7X.T17
