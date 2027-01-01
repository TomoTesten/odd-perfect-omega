import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7X.T14
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 10, 0⟩, ⟨23, false, 16, 0⟩, ⟨3851, false, 6, 0⟩], [], 8⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.vrn 23 3 13931 [11364, 9111, 12125, 1086, 8401, 10403, 9392, 7047, 3966, 5485, 6682, 8201, 5120, 2775, 1764, 3766, 11081, 42, 3056, 803, 12166] [2, 3, 2, 1, 2, 1, 2, 3, 2, 1])
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7X.T14
