import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7X.T40
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 42, 0⟩, ⟨5, false, 30, 2⟩, ⟨17, false, 18, 2⟩, ⟨439, false, 8, 0⟩, ⟨751, false, 8, 0⟩], [], 3323⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 3323 .small [] .low (.vru 17 [2, 5, 2, 3, 2, 1]))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7X.T40
