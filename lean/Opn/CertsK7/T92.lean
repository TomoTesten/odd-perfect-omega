import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T92
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨7, true, 2, 0⟩, ⟨19, false, 8, 0⟩, ⟨13, false, 10, 2⟩, ⟨719, false, 4, 0⟩, ⟨1949, false, 1, 1⟩], [], 1950⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 1949 1 (.bad 5 .small) (.jump 2293 (.xscan 2293 5 [] .up)))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T92
