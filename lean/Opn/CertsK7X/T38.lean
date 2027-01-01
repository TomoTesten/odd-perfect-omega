import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7X.T38
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 42, 0⟩, ⟨5, false, 30, 2⟩, ⟨17, false, 18, 2⟩, ⟨347, false, 8, 0⟩], [], 1902⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 1907 .small [2, 11, 2, 3, 2] (.fixBad 1907 2 (.bad 13 .small) (.fixBad 1907 4 (.bad 11 .small) (.fixBad 1907 6 (.bad 127 .small) (.jump 1987 (.split 1987 .small [] .low (.vru 5 [2, 3, 2, 11, 2, 1])))))) (.split 1913 .small [2, 23, 2, 3, 2] (.typ 1913 (.vr 3) (.jump 1980 (.vru 5 [2, 7, 2, 3, 2, 5, 2, 1]))) (.split 1931 .small [2, 5, 2, 3, 2, 19, 2, 17, 2, 3, 2, 5, 2, 41, 2, 3, 2] (.jump 1961 (.vru 3 [37, 2, 13, 2, 3, 2, 7, 2, 11, 2, 3, 2, 1])) (.win 1986 [(1937, 13), (1943, 29)] (.vru 3 [1, 2, 3, 2, 11, 2, 1])))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7X.T38
