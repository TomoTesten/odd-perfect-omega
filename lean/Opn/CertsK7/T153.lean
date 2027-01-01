import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T153
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨19, false, 8, 0⟩, ⟨97, false, 6, 2⟩, ⟨18089, false, 1, 2⟩], [], 18090⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixOk 18089 2 (.ok [(327230011, (.pratt 11 (.cons 2 .small (.cons 3 .small (.cons 5 .small (.cons 67 .small (.cons 18089 .small .nil)))))))] 0) (.vru 5 []) (.jump 18787 (.split 18787 .small [] .low (.vru 5 [2, 3, 2, 19, 2, 1]))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T153
