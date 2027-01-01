import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T66
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨7, false, 12, 0⟩, ⟨19, false, 8, 0⟩, ⟨23, false, 8, 0⟩, ⟨31, false, 8, 0⟩, ⟨829, false, 1, 2⟩], [], 830⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 829 2 (.bad 211 .small) (.jump 985 (.upw [5, 2, 3, 2, 23, 2, 1])))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T66
