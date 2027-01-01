import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T58
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨7, false, 12, 0⟩, ⟨11, false, 10, 0⟩, ⟨37, false, 8, 2⟩, ⟨97, false, 6, 2⟩, ⟨3119, false, 1, 0⟩], [], 3120⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.vru 3 [])
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T58
