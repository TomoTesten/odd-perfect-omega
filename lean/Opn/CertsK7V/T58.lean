import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T58
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 30, 0⟩, ⟨5, false, 22, 2⟩, ⟨17, false, 12, 2⟩, ⟨349, false, 6, 2⟩, ⟨1093, true, 2, 0⟩, ⟨398581, false, 1, 2⟩], [], 1094⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.vru 17 [])
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T58
