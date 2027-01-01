import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7X.T35
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, false, 58, 2⟩, ⟨17, false, 34, 2⟩, ⟨257, false, 18, 2⟩, ⟨123637, true, 2, 0⟩, ⟨5095410469, false, 1, 0⟩], [], 123638⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.jump 139461 (.upw [3, 2, 89, 2, 5, 2, 3, 2, 11, 2, 211, 2, 3, 2, 5, 2, 13, 2, 3, 2, 101, 2, 1]))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7X.T35
