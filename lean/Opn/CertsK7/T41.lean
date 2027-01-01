import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T41
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 10, 0⟩, ⟨7, false, 12, 0⟩, ⟨83, false, 6, 0⟩, ⟨89, false, 6, 2⟩, ⟨97, false, 9, 1⟩], [], 98⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.jump 117 (.upw [3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 1]))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T41
