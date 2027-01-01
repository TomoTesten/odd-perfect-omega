import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T17
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 12, 0⟩, ⟨797161, false, 5, 1⟩, ⟨7, true, 2, 0⟩, ⟨19, true, 4, 0⟩, ⟨151, false, 4, 0⟩, ⟨911, false, 1, 0⟩], [], 8⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.fixBad 151 4 (.bad 5 .small) (.fixBad 151 6 (.over [(1499, .small)] 7960598843) (.fixOk 911 2 (.ok [(830833, .small)] 0) .up (.fixBad 911 4 (.bad 5 .small) (.jump 13 (.split 13 .small [] .low .up))))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T17
