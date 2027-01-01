import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T23
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, true, 2, 0⟩, ⟨31, false, 8, 0⟩, ⟨53, false, 6, 2⟩, ⟨83, false, 6, 0⟩], [], 116⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.vru 3 [2, 3, 2, 7, 2, 11, 2, 3, 2, 5, 2, 1])
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T23
