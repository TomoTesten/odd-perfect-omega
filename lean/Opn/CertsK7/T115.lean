import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T115
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨17, false, 10, 2⟩, ⟨349, false, 4, 2⟩, ⟨1531, false, 4, 0⟩, ⟨2557, false, 1, 0⟩], [], 2558⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.typ 2557 (.vr 3) .low)
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T115
