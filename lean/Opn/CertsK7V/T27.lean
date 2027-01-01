import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T27
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 14, 0⟩, ⟨7, false, 18, 0⟩, ⟨29, false, 10, 2⟩, ⟨139, false, 8, 0⟩, ⟨55933, false, 1, 0⟩], [], 55934⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.typ 55933 (.fixBad 55933 1 (.bad 27967 .small) (.jump 64585 (.upw [5, 2, 3, 2, 7, 2, 1]))) (.fixBad 55933 2 (.bad 37 .small) (.jump 64585 (.upw [5, 2, 3, 2, 7, 2, 1]))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T27
