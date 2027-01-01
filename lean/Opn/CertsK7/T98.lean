import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T98
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨19, false, 8, 0⟩, ⟨101, false, 6, 2⟩, ⟨2131, false, 4, 0⟩, ⟨27817, false, 1, 2⟩], [], 27818⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.vru 5 [])
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T98
