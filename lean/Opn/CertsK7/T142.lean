import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T142
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨19, false, 8, 0⟩, ⟨97, false, 6, 2⟩, ⟨11549, false, 1, 2⟩], [], 11550⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixOk 11549 2 (.ok [(133390951, (.pratt 23 (.cons 2 .small (.cons 3 .small (.cons 5 .small (.cons 7 .small (.cons 11 .small (.cons 11549 .small .nil))))))))] 0) (.vru 5 []) (.jump 45617 (.vru 5 [11, 2, 7, 2, 3, 2, 43, 2, 5, 2, 3, 2, 103, 2, 1])))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T142
