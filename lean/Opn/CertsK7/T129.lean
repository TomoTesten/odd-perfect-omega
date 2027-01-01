import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T129
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, false, 58, 2⟩, ⟨17, false, 34, 2⟩, ⟨257, false, 18, 2⟩, ⟨118891, false, 8, 0⟩], [], 118892⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.jump 146032 (.vru 17 [2, 1]))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T129
