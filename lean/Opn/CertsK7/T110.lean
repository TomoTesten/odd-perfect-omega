import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T110
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨19, false, 8, 0⟩, ⟨97, false, 6, 2⟩, ⟨10529, false, 1, 2⟩], [], 10530⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 10529 2 (.bad 607 .small) (.jump 73896 (.split 73897 .small [2] (.typ 73897 (.vr 3) (.vru 5 [])) (.vru 5 [2, 3, 2, 67, 2, 263, 2, 3, 2, 1]))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T110
