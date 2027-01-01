import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T84
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨7, true, 2, 0⟩, ⟨19, false, 8, 0⟩, ⟨13, false, 10, 2⟩, ⟨491, false, 4, 0⟩, ⟨4013, false, 1, 2⟩], [], 4014⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.vru 3 [])
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T84
