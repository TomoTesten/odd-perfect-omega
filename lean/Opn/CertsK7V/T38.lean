import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T38
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, false, 58, 2⟩, ⟨17, false, 32, 2⟩, ⟨271, false, 16, 0⟩, ⟨4759, true, 10, 0⟩, ⟨124415633, false, 1, 0⟩, ⟨47904174601602860855005200697, false, 1, 0⟩], [], 4760⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := .up
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T38
