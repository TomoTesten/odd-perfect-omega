import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T34
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, true, 10, 0⟩, ⟨12207031, false, 1, 0⟩, ⟨19, false, 8, 0⟩, ⟨223, false, 6, 0⟩, ⟨229, false, 1, 0⟩], [], 230⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.typ 229 (.vr 3) (.vru 5 []))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T34
