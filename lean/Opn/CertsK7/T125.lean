import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsK7.T125
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩, ⟨17, false, 10, 2⟩, ⟨509, false, 5, 1⟩, ⟨659, false, 4, 0⟩], [], 2334⟩
noncomputable def T0 : List St := []
noncomputable def c0 : Cert := (.scan 2338 [] (.split 2339 .small [] (.fixOk 2339 2 (.ok [(5473261, (.pratt 11 (.cons 2 .small (.cons 3 .small (.cons 5 .small (.cons 13 .small (.cons 2339 .small .nil)))))))] 0) .up (.jump 906921 (.xscan 906931 3 [] .up))) (.scan 2340 [] (.split 2341 .small [] (.fixBad 2341 2 (.bad 37 .small) (.jump 681178 (.xscan 681184 3 [] .up))) (.scan 2346 [] (.split 2347 .small [] (.fixBad 2347 2 (.bad 7 .small) (.jump 390542 (.upw [2, 3, 2, 5, 2, 109, 2, 3, 2, 7, 2, 1]))) (.scan 2356 [(.w 2351 [3, 2, 11, 2, 7, 2, 3, 2, 13, 2, 5, 2, 3, 2, 1]), (.d 2353 13)] (.split 2357 .small [] (.fixBad 2357 2 (.bad 37 .small) (.jump 228884 (.upw [2, 3, 2, 1]))) (.scan 2422 [(.d 2359 7), (.d 2363 17), (.d 2369 23), (.w 2371 [3, 2, 1]), (.w 2377 [2, 1]), (.w 2381 [2, 11, 2, 5, 2, 3, 2, 109, 2, 17, 2, 3, 2, 5, 2, 1]), (.w 2383 [3, 2, 23, 2, 5, 2, 3, 2, 1]), (.d 2387 7), (.w 2393 [2, 1]), (.d 2401 7), (.w 2411 [2, 97, 2, 1]), (.d 2419 41)] (.split 2423 .small [] (.fixBad 2423 2 (.bad 31 .small) (.jump 62773 (.xscan 62773 4 [] .up))) (.scan 4665 [(.d 2431 11), (.w 2437 [2, 3, 2, 101, 2, 53, 2, 3, 2, 1]), (.d 2453 11), (.d 2461 23), (.d 2587 13), (.d 2743 13), (.d 2779 7), (.d 2813 29)] .up)))))))))))
theorem ok0 : check 7 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.CertsK7.T125
