import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T57
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 30, 0⟩, ⟨5, false, 22, 2⟩, ⟨17, false, 12, 2⟩, ⟨349, false, 6, 2⟩, ⟨1093, false, 4, 2⟩], [], 1094⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 1093 4 (.bad 11 .small) (.jump 7744 (.vru 5 [2, 5, 2, 61, 2, 3, 2, 23, 2, 1])))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T57
