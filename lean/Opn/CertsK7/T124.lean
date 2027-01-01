import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T124
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 30, 0⟩, ⟨5, false, 20, 2⟩, ⟨17, false, 12, 2⟩, ⟨509, false, 5, 1⟩, ⟨659, false, 6, 0⟩, ⟨2333, false, 4, 0⟩], [], 2334⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.jump 381553800 (.xscan 381554366 2 [] .up))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T124
