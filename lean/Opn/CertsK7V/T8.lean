import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T8
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 14, 0⟩, ⟨5, true, 1, 1⟩, ⟨97, false, 8, 0⟩, ⟨461, false, 6, 0⟩, ⟨613, false, 6, 0⟩], [], 141662⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.upw [2, 3, 2, 5, 2, 1])
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T8
