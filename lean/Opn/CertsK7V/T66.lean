import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T66
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 70, 0⟩, ⟨5, false, 48, 2⟩, ⟨17, false, 28, 2⟩, ⟨257, false, 14, 2⟩, ⟨3754733257489862401973357979128773, false, 1, 0⟩, ⟨119881, false, 1, 2⟩], [], 119882⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixOk 119881 2 (.ok [(4790524681, (.pratt 13 (.cons 2 .small (.cons 3 .small (.cons 5 .small (.cons 37 .small (.cons 89 .small (.cons 449 .small .nil))))))))] 0) .up (.jump 144566 (.upw [2, 3, 2, 1])))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T66
