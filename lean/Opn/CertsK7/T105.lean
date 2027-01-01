import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T105
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨19, false, 8, 0⟩, ⟨101, false, 6, 2⟩, ⟨2791, false, 4, 0⟩, ⟨6701, false, 1, 0⟩], [], 6702⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.typ 6701 (.vr 5) (.vru 3 []))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T105
