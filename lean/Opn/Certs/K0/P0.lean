import Opn.Certs.K0.States

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.K0
open Opn.Cert

def T0 : List St := []
def c0 : Cert := .up
theorem ok0 : check 0 T0 st0 c0 = true := by decide +kernel

end Opn.Cert.K0
