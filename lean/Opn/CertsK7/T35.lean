import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T35
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, true, 10, 0⟩, ⟨12207031, false, 1, 0⟩, ⟨19, false, 8, 0⟩, ⟨223, false, 6, 0⟩], [], 230⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.split 233 .small [2, 3, 2] (.typ 233 (.vr 5) (.vru 5 [])) (.split 239 .small [2, 5, 2, 3, 2] (.vru 5 []) (.split 241 .small [2] (.typ 241 (.vr 3) (.fixOk 241 2 (.ok [(19441, .small)] 0) .up (.fixBad 241 4 (.bad 61 .small) (.jump 550 (.upw [2, 19, 2, 7, 2, 3, 2, 1]))))) (.split 251 .small [2, 3, 2, 5, 2, 13, 2, 3, 2] (.vru 3 []) (.split 257 .small [2, 11, 2, 3, 2] (.typ 257 (.vr 5) (.vru 5 [])) (.split 263 .small [2, 7, 2, 3, 2] (.vru 5 []) (.split 269 .small [2, 5, 2, 3, 2] (.typ 269 (.fixOk 269 1 (.ok [] 0) (.vr 3) (.jump 444 (.upw [2, 5, 2, 3, 2, 1]))) (.vru 5 [])) (.split 271 .small [2] (.fixOk 271 2 (.ok [(24571, .small)] 0) .up (.fixBad 271 4 (.bad 251 .small) (.jump 439 (.xscan 439 8 [] .up)))) (.split 277 .small [2, 3, 2, 5, 2] (.typ 277 (.vr 3) (.vru 5 [])) (.split 281 .small [2, 3, 2] (.typ 281 (.vr 5) (.vru 3 [])) (.split 283 .small [2] (.vru 5 []) (.split 293 .small [2, 3, 2, 7, 2, 17, 2, 3, 2] (.typ 293 (.vr 5) (.vru 5 [])) (.split 307 .small [2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2] (.vru 5 []) (.split 311 .small [2, 3, 2] (.vru 3 []) (.split 313 .small [2] (.typ 313 (.vr 3) (.vru 5 [])) (.split 317 .small [2, 3, 2] (.typ 317 (.vr 5) (.vru 5 [])) (.split 331 .small [2, 11, 2, 3, 2, 17, 2, 5, 2, 3, 2, 7, 2] (.fixBad 331 2 (.bad 7 .small) (.jump 339 (.upw [3, 2, 11, 2, 7, 2, 3, 2, 1]))) (.upw [2, 3, 2, 5, 2, 1, 2, 3, 2, 11, 2, 7, 2, 3, 2, 1]))))))))))))))))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T35
