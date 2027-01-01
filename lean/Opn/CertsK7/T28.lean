import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T28
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 10, 0⟩, ⟨7, false, 12, 0⟩, ⟨29, false, 8, 2⟩, ⟨139, false, 6, 0⟩, ⟨56773, false, 1, 2⟩], [], 56774⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 56773 2 (.bad 211 .small) (.jump 63500 (.upw [2, 3, 2, 11, 2, 5, 2, 3, 2, 41, 2, 7, 2, 3, 2, 5, 2, 19, 2, 3, 2, 1])))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T28
