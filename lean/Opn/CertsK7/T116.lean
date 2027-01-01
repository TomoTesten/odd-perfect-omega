import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T116
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨17, false, 10, 2⟩, ⟨349, false, 4, 2⟩, ⟨1531, false, 4, 0⟩], [], 2558⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.vru 5 [2, 3, 2, 13, 2, 11, 2, 3, 2, 17, 2, 7, 2, 3, 2, 31, 2, 5, 2, 3, 2, 1])
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T116
