import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T68
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, false, 58, 2⟩, ⟨17, false, 34, 2⟩, ⟨257, false, 18, 2⟩, ⟨90697, false, 10, 2⟩], [], 90698⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.jump 236232 (.vru 5 [2, 23, 2, 3, 2, 337, 2, 101, 2, 3, 2, 7, 2, 5, 2, 3, 2, 13, 2, 31, 2, 3, 2, 5, 2, 7, 2, 3, 2, 1]))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T68
