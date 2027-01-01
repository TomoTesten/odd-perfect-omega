import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T63
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 10, 0⟩, ⟨5, true, 1, 1⟩, ⟨73, false, 6, 0⟩, ⟨3109, false, 4, 0⟩, ⟨17041, false, 4, 0⟩], [], 2868538⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := .up
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T63
