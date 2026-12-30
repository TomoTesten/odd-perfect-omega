import Opn.Checker

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Opn.Cert.K5
open Opn.Cert

def st0 : St := ⟨[⟨3, true, 2, 0⟩, ⟨13, false, 22, 2⟩], [], 4⟩
def st1 : St := ⟨[⟨3, true, 2, 0⟩, ⟨13, false, 1, 0⟩], [], 4⟩
def st2 : St := ⟨[⟨3, true, 4, 0⟩, ⟨11, false, 10, 0⟩], [], 4⟩
def st3 : St := ⟨[⟨3, true, 6, 0⟩, ⟨1093, false, 1, 0⟩], [], 4⟩
def st4 : St := ⟨[⟨3, true, 12, 0⟩, ⟨797161, false, 1, 0⟩], [], 4⟩
def st5 : St := ⟨[⟨3, true, 70, 0⟩, ⟨3754733257489862401973357979128773, false, 1, 0⟩], [], 4⟩
def st6 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, true, 1, 1⟩], [], 9⟩
def st7 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, false, 61, 1⟩], [], 18⟩
def st8 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, false, 58, 2⟩, ⟨17, false, 1, 1⟩], [], 18⟩
def st9 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, false, 58, 2⟩, ⟨17, false, 4, 2⟩], [], 18⟩
def st10 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, false, 58, 2⟩], [], 24⟩
def st11 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, false, 46, 2⟩], [], 6⟩
def st12 : St := ⟨[⟨3, false, 84, 0⟩, ⟨5, false, 1, 2⟩], [], 6⟩
def st13 : St := ⟨[⟨3, false, 84, 0⟩, ⟨7, false, 48, 0⟩], [], 8⟩
def st14 : St := ⟨[⟨3, false, 84, 0⟩], [], 4⟩
def st15 : St := ⟨[⟨3, false, 22, 0⟩], [], 4⟩
def st16 : St := ⟨[⟨3, false, 8, 0⟩], [], 4⟩
def st17 : St := ⟨[], [], 3⟩
end Opn.Cert.K5
