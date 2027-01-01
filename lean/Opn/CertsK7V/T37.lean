import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T37
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, false, 58, 2⟩, ⟨17, false, 32, 2⟩, ⟨271, false, 16, 0⟩, ⟨4759, false, 12, 0⟩], [], 4760⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 17 32 (.bad 67 .small) (.fixBad 271 16 (.over [(40189, .small), (314850970169, (.pratt 3 (.cons 2 .small (.cons 7 .small (.cons 17 .small (.cons 23 .small (.cons 137 .small (.cons 104959 .small .nil)))))))), (67127727457261655724157, (.pratt 2 (.cons 2 .small (.cons 3 .small (.cons 17 .small (.cons 7907 .small (.cons 41615971611938327 (.pratt 5 (.cons 2 .small (.cons 51481 .small (.cons 404187677123 (.pratt 2 (.cons 2 .small (.cons 19 .small (.cons 10636517819 (.pratt 2 (.cons 2 .small (.cons 31 .small (.cons 5869 .small (.cons 29231 .small .nil))))) .nil)))) .nil)))) .nil)))))))] 0) (.jump 145197 (.vru 17 [3, 2, 23, 2, 7, 2, 3, 2, 5, 2, 1]))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T37
