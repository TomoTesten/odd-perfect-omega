import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7X.T2
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 2, 0⟩, ⟨13, false, 18, 2⟩, ⟨5, false, 30, 2⟩, ⟨67, false, 12, 0⟩], [], 264⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.win 292 [] (.vru 5 [1, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 1]))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7X.T2
