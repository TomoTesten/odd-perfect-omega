import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7X.T37
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 42, 0⟩, ⟨5, false, 30, 2⟩, ⟨17, false, 18, 2⟩, ⟨347, false, 8, 0⟩, ⟨1901, false, 8, 2⟩], [], 1993⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 1993 .small [] (.typ 1993 (.vr 3) .low) (.vru 3 [2, 3, 2, 1]))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7X.T37
