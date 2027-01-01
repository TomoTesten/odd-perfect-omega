import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T12
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 10, 0⟩, ⟨5, true, 1, 1⟩, ⟨73, false, 6, 0⟩, ⟨2707, false, 4, 0⟩, ⟨107197, false, 1, 0⟩], [], 107198⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.jump 520464 (.upw [2, 5, 2, 3, 2, 461, 2, 7, 2, 3, 2, 5, 2, 263, 2, 3, 2, 13, 2, 277, 2, 3, 2, 11, 2, 17, 2, 3, 2, 83, 2, 5, 2, 3, 2, 7, 2, 71, 2, 3, 2, 5, 2, 13, 2, 3, 2, 227, 2, 7, 2, 3, 2, 229, 2, 313, 2, 3, 2, 17, 2, 5, 2, 3, 2, 1]))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T12
