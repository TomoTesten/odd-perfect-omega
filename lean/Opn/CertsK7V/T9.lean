import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7V.T9
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 14, 0⟩, ⟨5, true, 1, 1⟩, ⟨97, false, 8, 0⟩, ⟨461, false, 6, 0⟩], [], 614⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.scan 618 [(.w 617 [2, 11, 2, 13, 2, 3, 2, 5, 2, 37, 2, 3, 2, 7, 2, 181, 2, 3, 2, 53, 2, 1])] (.split 619 .small [] (.fixBad 619 2 (.bad 19 .small) (.fixBad 619 4 (.bad 61 .small) (.jump 43673 (.upw [7, 2, 5, 2, 3, 2, 31, 2, 11, 2, 3, 2, 5, 2, 7, 2, 3, 2, 1])))) (.scan 1220 [(.d 623 7), (.d 629 17), (.w 631 [2, 3, 2, 5, 2, 1]), (.d 637 7), (.w 641 [2, 41, 2, 3, 2, 5, 2, 1]), (.w 643 [2, 1]), (.w 647 [2, 47, 2, 5, 2, 3, 2, 11, 2, 1]), (.d 671 11)] .up)))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7V.T9
