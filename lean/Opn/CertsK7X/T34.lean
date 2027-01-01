import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7X.T34
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, false, 58, 2⟩, ⟨17, false, 34, 2⟩, ⟨257, false, 18, 2⟩, ⟨123637, false, 4, 2⟩], [], 123638⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 123637 4 (.bad 601 .small) (.fixBad 123637 6 (.bad 337 .small) (.jump 139457 (.split 139457 .small [] (.typ 139457 (.vr 3) .low) (.vru 5 [2, 1])))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7X.T34
