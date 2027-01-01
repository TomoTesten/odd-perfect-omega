import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T52
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 14, 0⟩, ⟨7, false, 18, 0⟩, ⟨59, false, 8, 0⟩, ⟨83, false, 8, 0⟩, ⟨137, false, 5, 1⟩], [], 138⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 137 5 (.bad 23 .small) (.jump 172 (.upw [2, 1])))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T52
