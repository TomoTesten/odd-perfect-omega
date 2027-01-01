import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T41
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 14, 0⟩, ⟨7, false, 18, 0⟩, ⟨37, false, 10, 2⟩, ⟨73, false, 8, 2⟩, ⟨1031, false, 6, 0⟩], [], 1032⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.jump 5488 (.upw [2, 11, 2, 17, 2, 3, 2, 5, 2, 23, 2, 3, 2, 1]))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T41
