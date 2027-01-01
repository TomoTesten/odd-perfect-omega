import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7X.T23
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 42, 0⟩, ⟨5, false, 30, 2⟩, ⟨19, false, 16, 0⟩, ⟨131, false, 10, 0⟩, ⟨563, false, 1, 0⟩], [], 970⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.vru 3 [2, 1])
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7X.T23
