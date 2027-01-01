import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T42
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 10, 0⟩, ⟨7, false, 12, 0⟩, ⟨83, false, 6, 0⟩, ⟨89, false, 6, 2⟩, ⟨97, false, 1, 2⟩], [], 98⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixOk 97 2 (.ok [(3169, .small)] 0) .up (.fixBad 97 4 (.bad 31 .small) (.jump 117 (.upw [3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 1]))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T42
