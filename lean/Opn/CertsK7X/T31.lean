import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7X.T31
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 42, 0⟩, ⟨5, false, 30, 2⟩, ⟨37, false, 14, 2⟩, ⟨41, true, 12, 0⟩, ⟨11831, false, 1, 0⟩, ⟨110969, false, 1, 0⟩, ⟨17615988547, false, 1, 0⟩], [], 42⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := .up
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7X.T31
