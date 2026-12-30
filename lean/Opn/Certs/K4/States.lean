import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.K4
open Opn.Cert

def st0 : St := ⟨[⟨3, false, 60, 0⟩], [], 4⟩
def st1 : St := ⟨[⟨3, false, 1, 0⟩], [], 4⟩
def st2 : St := ⟨[], [], 3⟩
end Opn.Cert.K4
