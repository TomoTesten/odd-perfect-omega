import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T135
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨29, false, 9, 1⟩, ⟨41, false, 8, 0⟩, ⟨283, false, 6, 0⟩], [], 1092⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.scan 1646 [(.w 1163 [7, 2, 3, 2, 5, 2, 11, 2, 3, 2, 19, 2, 1])] .up)
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T135
