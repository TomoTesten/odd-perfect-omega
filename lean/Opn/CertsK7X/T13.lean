import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7X.T13
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 10, 0⟩, ⟨23, false, 16, 0⟩, ⟨3851, false, 6, 0⟩, ⟨7, false, 24, 0⟩], [], 14⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 17 .small [2, 3, 2] (.jump 32 (.vrn 7 8 3376853 [2387947, 2387948, 3376853, 3376854, 5764800] [2, 3, 2, 5, 2, 1])) (.split 19 .small [2] (.fixOk 19 2 (.ok [(127, .small)] 0) (.jump 37 (.vrn 3 2 53 [8] [])) (.fixOk 19 4 (.ok [(151, .small), (911, .small)] 0) .up (.fixOk 19 6 (.ok [(701, .small), (70841, .small)] 0) .up (.fixBad 19 8 (.over [(127, .small), (523, .small), (29989, .small)] 0) (.fixOk 19 10 (.ok [(104281, .small), (62060021, (.pratt 2 (.cons 2 .small (.cons 5 .small (.cons 11 .small (.cons 282091 .small .nil))))))] 0) .up (.fixBad 19 12 (.over [(599, .small), (29251, .small), (133338869, (.pratt 2 (.cons 2 .small (.cons 13 .small (.cons 29 .small (.cons 3049 .small .nil))))))] 0) (.fixBad 19 14 (.over [(31, .small), (127, .small), (151, .small), (211, .small), (911, .small), (2460181, (.pratt 2 (.cons 2 .small (.cons 3 .small (.cons 5 .small (.cons 131 .small (.cons 313 .small .nil)))))))] 0) (.jump 29 (.split 29 .small [] (.typ 29 (.fixBad 29 1 (.bad 5 .small) .low) .low) (.vrn 7 9 25447151 [25447151, 25447152, 14906455, 14906456, 40353606] [2, 1])))))))))) (.vrn 7 5 1353 [1353, 1354, 15453, 15454, 16806] [2, 3, 2, 0, 2, 5, 2, 3, 2, 1, 2, 1])))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7X.T13
