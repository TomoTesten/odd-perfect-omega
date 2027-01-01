import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T33
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 30, 0⟩, ⟨5, false, 22, 2⟩, ⟨19, false, 12, 0⟩, ⟨131, false, 8, 0⟩, ⟨617, false, 1, 2⟩], [], 618⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 617 2 (.bad 97 .small) (.fixOk 617 4 (.ok [(145159381141, (.pratt 2 (.cons 2 .small (.cons 3 .small (.cons 5 .small (.cons 103 .small (.cons 617 .small (.cons 38069 .small .nil))))))))] 0) (.typ 145159381141 (.vr 3) (.vru 3 [])) (.jump 843 (.vru 3 [3, 2, 5, 2, 7, 2, 3, 2, 23, 2, 1]))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T33
