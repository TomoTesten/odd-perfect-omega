import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.CertsV.K6
open Opn.Cert

noncomputable def st0 : St := ⟨[⟨3, true, 2, 0⟩, ⟨13, false, 4, 2⟩], [], 4⟩
noncomputable def st1 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 10, 0⟩, ⟨7, false, 12, 0⟩], [], 30⟩
noncomputable def st2 : St := ⟨[⟨3, true, 6, 0⟩, ⟨1093, false, 1, 0⟩], [], 4⟩
noncomputable def st3 : St := ⟨[⟨3, false, 22, 0⟩, ⟨5, false, 16, 2⟩], [], 15⟩
noncomputable def st4 : St := ⟨[⟨3, false, 22, 0⟩, ⟨7, false, 1, 0⟩], [], 8⟩
noncomputable def st5 : St := ⟨[⟨3, false, 12, 0⟩], [], 4⟩
noncomputable def st6 : St := ⟨[⟨3, false, 4, 0⟩], [], 4⟩
noncomputable def st7 : St := ⟨[], [], 3⟩
end Opn.Cert.CertsV.K6
