import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T119
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨19, false, 8, 0⟩, ⟨149, false, 5, 1⟩, ⟨271, false, 6, 0⟩, ⟨25253, false, 4, 0⟩], [], 1241033⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.xscan 1241057 3 [] .up)
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T119
