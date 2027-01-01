import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T7
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 2, 0⟩, ⟨13, false, 10, 2⟩, ⟨5, false, 16, 2⟩, ⟨101, false, 6, 2⟩, ⟨181, false, 6, 2⟩], [], 234⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 239 .small [2, 5, 2, 3, 2] (.vru 5 []) (.split 241 .small [2] (.typ 241 (.vr 5) (.fixOk 241 2 (.ok [(19441, .small)] 0) .up (.fixBad 241 4 (.bad 61 .small) (.jump 386 (.upw [2, 3, 2, 1]))))) (.split 251 .small [2, 3, 2, 5, 2, 13, 2, 3, 2] (.fixBad 251 2 (.bad 43 .small) (.fixBad 251 4 (.bad 11 .small) (.jump 363 (.upw [3, 2, 5, 2, 1])))) (.split 257 .small [2, 11, 2, 3, 2] (.typ 257 (.vr 5) (.vru 5 [])) (.split 263 .small [2, 7, 2, 3, 2] (.vru 5 []) (.split 269 .small [2, 5, 2, 3, 2] (.typ 269 (.fixOk 269 1 (.ok [] 0) (.vr 5) (.jump 331 (.xscan 331 6 [] .up))) (.vru 5 [])) (.split 271 .small [2] (.fixOk 271 2 (.ok [(24571, .small)] 0) .up (.fixBad 271 4 (.bad 251 .small) (.jump 328 (.upw [2, 7, 2, 1])))) (.split 277 .small [2, 3, 2, 5, 2] (.typ 277 (.vr 5) (.vru 5 [])) (.split 281 .small [2, 3, 2] (.typ 281 (.vr 5) (.fixBad 281 2 (.bad 109 .small) (.fixBad 281 4 (.bad 31 .small) (.jump 314 (.upw [2, 3, 2, 1]))))) (.split 283 .small [2] (.vru 5 []) (.upw [2, 3, 2, 7, 2, 17, 2, 3, 2, 1, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 1])))))))))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T7
