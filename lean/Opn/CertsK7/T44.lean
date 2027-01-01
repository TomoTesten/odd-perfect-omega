import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T44
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 10, 0⟩, ⟨7, false, 12, 0⟩, ⟨83, false, 6, 0⟩], [], 90⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.upw [2, 7, 2, 3, 2, 5, 2, 1, 2, 3, 2, 1, 2, 1])
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T44
