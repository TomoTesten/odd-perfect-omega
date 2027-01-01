import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T102
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨17, false, 10, 2⟩, ⟨263, false, 6, 0⟩, ⟨13907, false, 4, 0⟩], [], 13908⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.jump 30805 (.vru 5 [5, 2, 3, 2, 1]))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T102
