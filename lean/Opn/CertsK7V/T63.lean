import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T63
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 30, 0⟩, ⟨5, false, 22, 2⟩, ⟨17, false, 12, 2⟩, ⟨521, false, 6, 2⟩, ⟨541, false, 1, 0⟩], [], 542⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.typ 541 (.vr 3) (.fixBad 541 2 (.bad 7 .small) (.fixBad 541 4 (.bad 101 .small) (.jump 7016 (.vru 17 [2, 3, 2, 1])))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T63
