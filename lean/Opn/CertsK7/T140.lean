import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T140
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨19, false, 8, 0⟩, ⟨97, false, 6, 2⟩, ⟨11549, false, 5, 1⟩, ⟨48817, false, 1, 0⟩], [], 48818⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixOk 48817 2 (.ok [(794382769, (.pratt 17 (.cons 2 .small (.cons 3 .small (.cons 113 .small (.cons 16273 .small .nil))))))] 0) .up (.jump 696070 (.xscan 696077 3 [] .up)))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T140
