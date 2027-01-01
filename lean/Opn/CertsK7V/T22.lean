import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T22
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 70, 0⟩, ⟨5, false, 48, 2⟩, ⟨17, false, 28, 2⟩, ⟨257, false, 14, 2⟩, ⟨3754733257489862401973357979128773, false, 1, 0⟩, ⟨76249, false, 4, 2⟩], [], 466442⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := .up
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T22
