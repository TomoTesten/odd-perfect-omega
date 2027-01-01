/-!
# The certificate checker (computable, kernel-reducible)

Mirrors `claude/certgen.py` exactly (see its docstring for the specification).
All functions use structural recursion (or explicit fuel) so that `decide +kernel` can evaluate
them.  Rationals are pairs `(num, den)` of naturals; nothing here needs to be in lowest terms
except where `Nat.gcd` is applied explicitly.

Soundness is proved in `Opn/Soundness.lean`.
-/

namespace Opn.Cert

/-! ## Primality certificates -/

mutual
inductive PCert where
  | small : PCert
  | pratt (a : Nat) (fs : PFs) : PCert
inductive PFs where
  | nil : PFs
  | cons (r : Nat) (c : PCert) (rest : PFs) : PFs
end

/-- `b ^ e % m` by binary exponentiation; correct whenever `e < 2 ^ fuel` (fuel `e` suffices;
`Nat.log2` is not kernel-accelerated). -/
def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let r := powModAux f (b * b % m) (e / 2) m
      if e % 2 = 1 then r * (b % m) % m else r

def powMod (b e m : Nat) : Nat := powModAux e (b % m) e m

/-- trial division: no divisor `d` with `2 ≤ d`, `d * d ≤ n`, starting at `d`. -/
def noSmallDiv : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, n, d => if n < d * d then true else (n % d != 0) && noSmallDiv f n (d + 1)

/-- divide out all factors `r` (fuel-bounded). -/
def stripAll : Nat → Nat → Nat → Nat
  | 0, n, _ => n
  | f + 1, n, r => if 1 < r ∧ n % r = 0 ∧ 0 < n then stripAll f (n / r) r else n

def stripFuel (n : Nat) : Nat := n

/-- `1024!` as a literal (`Opn.Cert.F1024_eq`): one gcd replaces trial division for
`1025 ≤ q < 2^20` (kernel cost study, `Opn/Exp/Checker2.lean`). -/
def F1024 : Nat := 541852879605885728307692194468385473800155396353801344448287027068321061207337660373314098413621458671907918845708980753931994165770187368260454133333721939108367528012764993769768292516937891165755680659663747947314518404886677672556125188694335251213677274521963430770133713205796248433128870088436171654690237518390452944732277808402932158722061853806162806063925435310822186848239287130261690914211362251144684713888587881629252104046295315949943900357882410243934315037444113890806181406210863953275235375885018598451582229599654558541242789130902486944298610923153307579131675745146436304024890820442907734561827369030502252796926553072967370990758747793127635104702469889667961462133026237158973227857814631807156427767644064591085076564783456324457736853810336981776080498707767046394272605341416779125697733374568037475186676265961665615884681450263337042522664141862157046825684773360944326737493676674915098953768112945831626643856479027816385730291542667725665642276826058264393884514911976419675509290208592713156362983290989441052732125187249527501314071676405516936190781821236701912295767363117054126589929916482008515781751955466910902838729232224509906388638147771255227782631322385756948819393658889908993670874516860653098411020299853816281564334981847105777839534742531499622103488807584513705769839763993103929665046046121166651345131149513657400869056334867859885025601787284982567787314407216524272262997319791568603629406624740101482697559533155736658800562921274680657285201570401940692285557800611429055755324549794008939849146812639860750085263298820224719585505344773711590656682821041417265040658600683844945104354998812886801316551551714673388323340851763819713591312372548673734783537316341517369387565212899726597964903241208727348690699802996369265070088758384854547542272771024255049902319275830918157448205196421072837204937293516175341957775422453152442280391372407717891661203061040255830055033886790052116025408740454620938384367637886658769912790922323717371343176067483352513629123362885893627132294183565884010418727869354439077085278288558308427090461075019007184933139915558212752392329879780649639075333845719173822840501869570463626600235265587502335595489311637509380219119860471335771652403999403296360245577257963673286654348957325740999710567131623272345766761937651408103999193633908286420510098577454524068106897392493138287362226257920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

mutual
def checkP : Nat → PCert → Bool
  | q, .small => 2 ≤ q && q < 2 ^ 20 &&
      (if q < 1025 then noSmallDiv 1024 q 2 else Nat.gcd q F1024 == 1)
  | q, .pratt a fs => 2 ≤ q && powMod a (q - 1) q == 1 && checkFs q a fs (q - 1)
/-- `m` is what is left of `q - 1` after stripping the primes already listed. -/
def checkFs : Nat → Nat → PFs → Nat → Bool
  | _, _, .nil, m => m == 1
  | q, a, .cons r c rest, m =>
    checkP r c && (q - 1) % r == 0 && powMod a ((q - 1) / r) q != 1 &&
      checkFs q a rest (stripAll (stripFuel m) m r)
end

/-! ## States -/

/-- `fixd = true`: exponent exactly `e`, `t = 1` iff special.
    `fixd = false`: exponent `≥ e`, `t ∈ {0 untyped, 1 special, 2 non-special}`. -/
structure Entry where
  p : Nat
  fixd : Bool
  e : Nat
  t : Nat
deriving Repr, DecidableEq

structure St where
  K : List Entry
  A : List Nat
  q0 : Nat
deriving Repr, DecidableEq

def sig (p e : Nat) : Nat := (p ^ (e + 1) - 1) / (p - 1)

def specialUsed (K : List Entry) : Bool := K.any fun x => x.t == 1

def listed (K : List Entry) (q : Nat) : Bool := K.any fun x => x.p == q

def hasOpen (K : List Entry) : Bool := K.any fun x => !x.fixd

/-- smallest admissible exponent of an entry. -/
def eminEff (su : Bool) (x : Entry) : Nat :=
  if x.fixd then x.e
  else if x.t == 1 then x.e + (17 - x.e % 4) % 4     -- next value ≡ 1 (mod 4)
  else if x.t == 2 || x.p % 4 == 3 || su then
    (if x.e < 2 then 2 else x.e + x.e % 2)           -- next even value ≥ 2
  else (if x.e < 1 then 1 else x.e)

/-- lower bound `L` (as num, den). -/
def lowB (K : List Entry) : Nat × Nat :=
  let su := specialUsed K
  K.foldl (fun acc x => let m := eminEff su x; (acc.1 * sig x.p m, acc.2 * x.p ^ m)) (1, 1)

/-- upper bound `U` (as num, den), with `u` unknown primes each `≥ q0`. -/
def upB (K : List Entry) (q0 u : Nat) : Nat × Nat :=
  let f := K.foldl (fun acc x =>
    if x.fixd then (acc.1 * sig x.p x.e, acc.2 * x.p ^ x.e) else (acc.1 * x.p, acc.2 * (x.p - 1)))
    (1, 1)
  (f.1 * q0 ^ u, f.2 * (q0 - 1) ^ u)

/-! ## Certificates -/

inductive Chain where
  | ok (news : List (Nat × PCert)) (anon : Nat)
  | bad (q : Nat) (c : PCert)
  | over (news : List (Nat × PCert)) (anon : Nat)

inductive LastW where
  | one
  | np (d1 d2 : Nat)
  | pp (q f : Nat) (c : PCert)

/-- SCAN exception for a candidate `p`: a proper divisor `w`, or a witness scan `ws` for the
other unknown prime (see `scanW`). -/
inductive ScanExc where
  | d (p w : Nat)
  | w (p : Nat) (ws : List Nat)

def ScanExc.p : ScanExc → Nat
  | .d p _ => p
  | .w p _ => p

inductive Cert where
  | low | up | exact
  | last (w : LastW)
  | jump (q0 : Nat) (c : Cert)
  | split (q : Nat) (pc : PCert) (gapw : List Nat) (ci co : Cert)
  | typ (p : Nat) (cs cn : Cert)
  | fixOk (p e : Nat) (ch : Chain) (cf cr : Cert)
  | fixBad (p e : Nat) (ch : Chain) (cr : Cert)
  /-- a subtree checked separately: the current state must be one of the trusted states `T`. -/
  | hole
  /-- EXPB (lifting the exponent): fully listed state, the open prime `p` cannot have any exponent. -/
  | expb (p : Nat)
  /-- UP with the unknown primes bounded by the first `u` candidates `≥ q0` (see `upScan`). -/
  | upw (ws : List Nat)
  /-- VR: valuation count for the Fermat prime `r` (special prime listed), `Opn/VrRule.lean`. -/
  | vr (r : Nat)
  /-- VRU: the special prime is unlisted and `≡ -1 (mod r^t)`, so it is large (`Opn/VruRule.lean`). -/
  | vru (r : Nat) (ws : List Nat)
  /-- SCAN: no unlisted prime in `[q0, b]` (two unknown primes), child `q0 := b + 1`. -/
  | scan (b : Nat) (exc : List ScanExc) (c : Cert)
  /-- XSCAN: one unlisted prime left; no prime in `[q0, b]` passes EXPB as that prime
  (exceptions: `(p, w)`, `w` a proper divisor of `p`), child `q0 := b + 1`. -/
  | xscan (b E : Nat) (exc : List (Nat × Nat)) (c : Cert)

/-- replace the entry for `p` -/
def setEntry (K : List Entry) (x : Entry) : List Entry :=
  K.map fun y => if y.p == x.p then x else y

def findEntry (K : List Entry) (p : Nat) : Option Entry := K.find? fun y => y.p == p

def oddPart (n : Nat) : Nat := stripAll (stripFuel n) n 2

def stripListed (K : List Entry) (n : Nat) : Nat :=
  K.foldl (fun m x => stripAll (stripFuel m) m x.p) n

/-- remove `gcd(m, a)` repeatedly. -/
def stripGcd : Nat → Nat → Nat → Nat
  | 0, m, _ => m
  | f + 1, m, a => let g := Nat.gcd m a; if 1 < g ∧ 0 < m then stripGcd f (m / g) a else m

def stripAnon (A : List Nat) (n : Nat) : Nat := A.foldl (fun m a => stripGcd (stripFuel m) m a) n

/-- Process the news of a chain: every news prime is certified, divides `m`, is `≥ q0`;
returns the remaining cofactor, or `none` on failure. -/
def processNews (q0 : Nat) : List (Nat × PCert) → Nat → Option Nat
  | [], m => some m
  | (q, c) :: rest, m =>
    if checkP q c && q0 ≤ q && m % q == 0 then processNews q0 rest (stripAll (stripFuel m) m q)
    else none

def newsEntries (news : List (Nat × PCert)) : List Entry :=
  news.map fun qc => ⟨qc.1, false, 1, 0⟩

def dropDiv (A : List Nat) (qs : List Nat) : List Nat :=
  A.filter fun a => qs.all fun q => a % q != 0

/-- anonymous cofactor validity: divides the remaining cofactor, `> 1`, coprime to listed primes
and to the other anonymous cofactors. -/
def anonOk (K : List Entry) (A : List Nat) (rem anon : Nat) : Bool :=
  anon == 0 ||
    (1 < anon && rem % anon == 0 && K.all (fun x => anon % x.p != 0) &&
      A.all (fun a => Nat.gcd a anon == 1))

/-- the state after fixing `p ^ e` with chain data `news, anon`; `none` if invalid. -/
def chainState (st : St) (x : Entry) (e : Nat) (news : List (Nat × PCert)) (anon : Nat) :
    Option St :=
  let K1 := setEntry st.K ⟨x.p, true, e, if x.t == 1 then 1 else 0⟩
  let s := stripAnon st.A (stripListed K1 (oddPart (sig x.p e)))
  match processNews st.q0 news s with
  | none => none
  | some rem =>
    let K2 := K1 ++ newsEntries news
    let A1 := dropDiv st.A (news.map (·.1))
    if anonOk K2 A1 rem anon then
      some ⟨K2, if anon == 0 then A1 else A1 ++ [anon], st.q0⟩
    else none

/-- the exponent split is admissible: `e` is the minimal admissible exponent, and the type is
decided (special, non-special, or forced non-special). -/
def fixAdmissible (K : List Entry) (x : Entry) (e : Nat) : Bool :=
  !x.fixd && e == eminEff (specialUsed K) x &&
    (x.t == 1 || x.t == 2 || x.p % 4 == 3 || specialUsed K)

def stepOf (x : Entry) : Nat := if x.t == 1 then 4 else 2

/-- gap witnesses: every `n ∈ [q0, q)` is listed or has a proper divisor. -/
def gapOk (K : List Entry) : Nat → List Nat → Nat → Bool
  | n, [], q => n == q
  | n, w :: ws, q =>
    (if w == 0 then listed K n else (1 < w && w < n && n % w == 0)) && gapOk K (n + 1) ws q

def lastOk (k : Nat) (st : St) (w : LastW) : Bool :=
  let L := lowB st.K
  let su := specialUsed st.K
  -- target 2 / L = (2 L.den) / L.num in lowest terms
  let g := Nat.gcd (2 * L.2) L.1
  let num := 2 * L.2 / g
  let den := L.1 / g
  st.K.length + 1 == k && st.A.isEmpty && !hasOpen st.K && 0 < L.1 &&
  match w with
  | .one => den == 1
  | .np d1 d2 => 1 < d1 && 1 < d2 && Nat.gcd d1 d2 == 1 && den % d1 == 0 && den % d2 == 0
  | .pp q f c =>
    checkP q c && 1 ≤ f && q ^ f == den &&
      (sig q f != num || listed st.K q || q < st.q0 ||
        !((f % 2 == 1 && !su && q % 4 == 1 && f % 4 == 1) || (f % 2 == 0 && su)))

/-- least `j ≥ j0` (within fuel) with `r ^ (j+1) ∤ p ^ (r-1) - 1`, tested as `p^(r-1) mod r^(j+1) ≠ 1`. -/
def vBound : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | f + 1, p, r, j => if powMod p (r - 1) (r ^ (j + 1)) != 1 then some j else vBound f p r (j + 1)

/-- an upper bound for `C_p = ∏_{r ≠ p listed} r ^ v_r(p^(r-1) - 1)`. -/
def cBound (p : Nat) : List Entry → Option Nat
  | [] => some 1
  | x :: K =>
    if x.p == p then cBound p K else
      match vBound 256 p x.p 1, cBound p K with
      | some j, some c => some (x.p ^ j * c)
      | _, _ => none

def expbOk (k : Nat) (st : St) (p : Nat) : Bool :=
  st.K.length == k && st.A.isEmpty &&
  match findEntry st.K p with
  | none => false
  | some x =>
    !x.fixd &&
    match cBound p st.K with
    | none => false
    | some C => 2 * C * (eminEff (specialUsed st.K) x + 1) < p ^ eminEff (specialUsed st.K) x

/-- Scan `n, n+1, …` with one witness per integer: `0` = listed, `1` = candidate,
`w ≥ 2` = a proper divisor. Returns `∏ c/(c-1)` (num, den) over the first `u` candidates. -/
def upScan (K : List Entry) : Nat → List Nat → Nat → Option (Nat × Nat)
  | _, _, 0 => some (1, 1)
  | _, [], _ + 1 => none
  | n, w :: ws, u + 1 =>
    if w == 0 then (if listed K n then upScan K (n + 1) ws (u + 1) else none)
    else if w == 1 then
      (if 2 ≤ n then
        (match upScan K (n + 1) ws u with
         | some r => some (n * r.1, (n - 1) * r.2)
         | none => none)
       else none)
    else (if w < n && n % w == 0 then upScan K (n + 1) ws (u + 1) else none)

/-! ## Valuation rules (VR, VRU) and SCAN; soundness in `VrRule`, `VruRule`, `ScanRule` -/

/-- the Fermat primes `r` (so `r - 1` is a power of two). -/
def isFermat (r : Nat) : Bool := r == 3 || r == 5 || r == 17 || r == 257 || r == 65537

/-- candidate valuation (verified afterwards, so fuel exhaustion is harmless). -/
def vCount : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | f + 1, r, n => if n % r == 0 && n != 0 then vCount f r (n / r) + 1 else 0

/-- a verified upper bound on `v_r(n)`. -/
def vUp (r n : Nat) : Option Nat :=
  if n % r ^ (vCount 256 r n + 1) != 0 then some (vCount 256 r n) else none

def vrTerm (r m : Nat) (x : Entry) : Option Nat :=
  if x.p == r then some 0
  else if x.fixd then vUp r (sig x.p x.e)
  else if x.p % r == 1 then some (m - 1)
  else if x.t == 1 && x.p % r == r - 1 then
    (match vUp r (x.p + 1) with
     | some c => some (c + m)
     | none => none)
  else some 0

def vrSum (r m : Nat) : List Entry → Option Nat
  | [] => some 0
  | x :: L => match vrTerm r m x, vrSum r m L with
    | some a, some b => some (a + b)
    | _, _ => none

/-- no listed entry can carry the odd exponent (so the special prime is unlisted). -/
def noSpecial (K : List Entry) : Bool :=
  K.all fun x => if x.fixd then x.e % 2 == 0 else (x.t == 2 || x.p % 4 == 3)

def vrM (k : Nat) (st : St) (r : Nat) : Nat :=
  (st.K.filter fun x => x.p % r == 1).length + (k - st.K.length)

def vrOk (k : Nat) (st : St) (r : Nat) : Bool :=
  match findEntry st.K r with
  | none => false
  | some y =>
    (isFermat r && specialUsed st.K) &&
    (match vrSum r (vrM k st r) st.K with
     | none => false
     | some B => decide (B + (k - st.K.length) * (vrM k st r - 1) <
        eminEff (specialUsed st.K) y))

/-- the forced valuation `v_r(π + 1)` (`0` when the rule gives nothing). -/
def vruT (k : Nat) (st : St) (r : Nat) : Nat :=
  match findEntry st.K r with
  | none => 0
  | some y =>
    if isFermat r then
      match vrSum r (vrM k st r) st.K with
      | none => 0
      | some B => eminEff (specialUsed st.K) y - (B + (k - st.K.length) * (vrM k st r - 1) + 1)
    else 0

def vruOk (k : Nat) (st : St) (r : Nat) (ws : List Nat) : Bool :=
  noSpecial st.K && 1 ≤ k - st.K.length &&
  match upScan st.K st.q0 ws (k - st.K.length - 1) with
  | none => false
  | some w =>
    (upB st.K st.q0 0).1 * w.1 * (2 * r ^ vruT k st r - 1) <
      2 * ((upB st.K st.q0 0).2 * w.2 * (2 * r ^ vruT k st r - 1 - 1))

/-- increase `J` while `A (J²+J+1) ≤ 2 B J²` fails (at most `f` steps). -/
def scanJ (A B : Nat) : Nat → Nat → Nat
  | 0, J => J
  | f + 1, J => if A * (J * J + J + 1) ≤ 2 * B * (J * J) then J else scanJ A B f (J + 1)

def scanJ0 (a1 b1 p : Nat) : Nat :=
  scanJ (a1 * (p * p + p + 1)) (b1 * (p * p)) 4
    ((a1 * (p * p + p + 1) + (2 * (b1 * (p * p)) - a1 * (p * p + p + 1)) - 1) /
      (2 * (b1 * (p * p)) - a1 * (p * p + p + 1)))

def scanFin (a2 b2 p J : Nat) : Bool := 2 ≤ J && a2 * p * J ≤ 2 * b2 * (p - 1) * (J - 1)

def scanOk (a1 b1 a2 b2 p : Nat) : Bool :=
  2 * (b1 * (p * p)) ≤ a1 * (p * p + p + 1) || scanFin a2 b2 p (scanJ0 a1 b1 p)

def scanSkip (K : List Entry) (n : Nat) : Bool :=
  n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || listed K n

def scanLin (K : List Entry) (a1 b1 a2 b2 : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | len + 1, n => (scanSkip K n || scanOk a1 b1 a2 b2 n) && scanLin K a1 b1 a2 b2 len (n + 1)

def scanBlk (K : List Entry) (a1 b1 a2 b2 : Nat) : Nat → Nat → Nat → Bool
  | 0, lo, len => scanLin K a1 b1 a2 b2 len lo
  | d + 1, lo, len =>
    if len ≤ 64 then scanLin K a1 b1 a2 b2 len lo
    else scanBlk K a1 b1 a2 b2 d lo (len / 2) &&
      scanBlk K a1 b1 a2 b2 d (lo + len / 2) (len - len / 2)

/-- scan `c, c+1, …` for the other unknown prime: `0` listed, `w ≥ 2` a proper divisor,
`1` the first candidate (then `s ≥ c` and the bound must close). -/
def scanW (K : List Entry) (a2 b2 p : Nat) : Nat → List Nat → Bool
  | _, [] => false
  | c, w :: ws =>
    if w == 0 then listed K c && scanW K a2 b2 p (c + 1) ws
    else if w == 1 then scanFin a2 b2 p c
    else (w < c && c % w == 0) && scanW K a2 b2 p (c + 1) ws

def scanExcOk (K : List Entry) (a1 b1 a2 b2 : Nat) : ScanExc → Bool
  | .d p w => 1 < w && w < p && p % w == 0
  | .w p ws => scanW K a2 b2 p (scanJ0 a1 b1 p) ws

def scanChk (K : List Entry) (a1 b1 a2 b2 b : Nat) : Nat → List ScanExc → Bool
  | lo, [] => scanBlk K a1 b1 a2 b2 64 lo (b + 1 - lo)
  | lo, e :: es =>
    (lo ≤ e.p && scanBlk K a1 b1 a2 b2 64 lo (e.p - lo) && scanExcOk K a1 b1 a2 b2 e) &&
      scanChk K a1 b1 a2 b2 b (e.p + 1) es

def scanState (k : Nat) (st : St) (b : Nat) (exc : List ScanExc) : Bool :=
  k - st.K.length == 2 && specialUsed st.K && 5 < st.q0 &&
  scanChk st.K (lowB st.K).1 (lowB st.K).2 (upB st.K st.q0 0).1 (upB st.K st.q0 0).2 b st.q0 exc

/-- may the unlisted prime `n` have exponent `a`? (even, or `n` special: `n ≡ a ≡ 1 (mod 4)`) -/
def xAllow (su : Bool) (n a : Nat) : Bool := a % 2 == 0 || (!su && n % 4 == 1 && a % 4 == 1)

/-- exponents `1..a`: each is excluded, or `σ(n^a)` has an odd prime factor outside `K`. -/
def xLow (K : List Entry) (su : Bool) (n : Nat) : Nat → Bool
  | 0 => true
  | a + 1 => (!xAllow su n (a + 1) || stripListed K (oddPart (sig n (a + 1))) != 1) &&
      xLow K su n a

/-- `n` cannot be the one unlisted prime: EXPB excludes exponents `≥ E`, `xLow` the others. -/
def xOk (K : List Entry) (su : Bool) (E n : Nat) : Bool :=
  match cBound n K with
  | none => false
  | some C => 2 * C * (E + 1) < n ^ E && xLow K su n (E - 1)

def xLin (K : List Entry) (su : Bool) (E : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | len + 1, n => (scanSkip K n || xOk K su E n) && xLin K su E len (n + 1)

def xBlk (K : List Entry) (su : Bool) (E : Nat) : Nat → Nat → Nat → Bool
  | 0, lo, len => xLin K su E len lo
  | d + 1, lo, len =>
    if len ≤ 64 then xLin K su E len lo
    else xBlk K su E d lo (len / 2) && xBlk K su E d (lo + len / 2) (len - len / 2)

def xChk (K : List Entry) (su : Bool) (E b : Nat) : Nat → List (Nat × Nat) → Bool
  | lo, [] => xBlk K su E 64 lo (b + 1 - lo)
  | lo, pw :: es =>
    (lo ≤ pw.1 && xBlk K su E 64 lo (pw.1 - lo) && 1 < pw.2 && pw.2 < pw.1 &&
      pw.1 % pw.2 == 0) && xChk K su E b (pw.1 + 1) es

def xscanState (k : Nat) (st : St) (b E : Nat) (exc : List (Nat × Nat)) : Bool :=
  st.K.length + 1 == k && 5 < st.q0 && xChk st.K (specialUsed st.K) E b st.q0 exc

/-- The checker. -/
def check (k : Nat) (T : List St) : St → Cert → Bool
  | st, .low =>
    let L := lowB st.K
    st.K.length + st.A.length ≤ k &&
    (2 * L.2 < L.1 ||
      (L.1 == 2 * L.2 && (st.K.length + st.A.length < k || !st.A.isEmpty)))
  | st, .up =>
    let U := upB st.K st.q0 (k - st.K.length)
    st.K.length + st.A.length ≤ k && 2 ≤ st.q0 && U.1 < 2 * U.2
  | st, .exact =>
    let L := lowB st.K
    st.K.length == k && st.A.isEmpty && !hasOpen st.K &&
      !(L.1 == 2 * L.2 && specialUsed st.K)
  | st, .last w => lastOk k st w
  | st, .jump J c =>
    let L := lowB st.K
    st.q0 < J && L.1 < 2 * L.2 && (J - 1) * (2 * L.2 - L.1) < L.1 && check k T ⟨st.K, st.A, J⟩ c
  | st, .split q pc gapw ci co =>
    checkP q pc && gapOk st.K st.q0 gapw q && !listed st.K q &&
      check k T ⟨st.K ++ [⟨q, false, 1, 0⟩], dropDiv st.A [q], q + 1⟩ ci &&
      check k T ⟨st.K, st.A, q + 1⟩ co
  | st, .typ p cs cn =>
    match findEntry st.K p with
    | none => false
    | some x =>
      !x.fixd && x.t == 0 && p % 4 == 1 && !specialUsed st.K &&
        check k T ⟨setEntry st.K ⟨p, false, x.e, 1⟩, st.A, st.q0⟩ cs &&
        check k T ⟨setEntry st.K ⟨p, false, x.e, 2⟩, st.A, st.q0⟩ cn
  | st, .fixOk p e ch cf cr =>
    match findEntry st.K p with
    | none => false
    | some x =>
      fixAdmissible st.K x e &&
      check k T ⟨setEntry st.K ⟨p, false, e + stepOf x, x.t⟩, st.A, st.q0⟩ cr &&
      match ch with
      | .ok news anon =>
        match chainState st x e news anon with
        | none => false
        | some st2 => st2.K.length + st2.A.length ≤ k && check k T st2 cf
      | _ => false
  | st, .fixBad p e ch cr =>
    match findEntry st.K p with
    | none => false
    | some x =>
      fixAdmissible st.K x e &&
      check k T ⟨setEntry st.K ⟨p, false, e + stepOf x, x.t⟩, st.A, st.q0⟩ cr &&
      match ch with
      | .bad q c =>
        checkP q c && q < st.q0 && !listed st.K q && q != x.p && q % 2 == 1 &&
          sig p e % q == 0
      | .over news anon =>
        match chainState st x e news anon with
        | none => false
        | some st2 => k < st2.K.length + st2.A.length
      | .ok _ _ => false
  | st, .hole => T.contains st
  | st, .expb p => expbOk k st p
  | st, .vr r => vrOk k st r
  | st, .vru r ws => vruOk k st r ws
  | st, .scan b exc c => scanState k st b exc && check k T ⟨st.K, st.A, b + 1⟩ c
  | st, .xscan b E exc c => xscanState k st b E exc && check k T ⟨st.K, st.A, b + 1⟩ c
  | st, .upw ws =>
    st.K.length + st.A.length ≤ k && 2 ≤ st.q0 &&
    match upScan st.K st.q0 ws (k - st.K.length) with
    | none => false
    | some r => (upB st.K st.q0 0).1 * r.1 < 2 * ((upB st.K st.q0 0).2 * r.2)

def root : St := ⟨[], [], 3⟩

end Opn.Cert
