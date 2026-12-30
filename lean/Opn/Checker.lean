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

/-- `b ^ e % m` by binary exponentiation; correct whenever `e < 2 ^ fuel`. -/
def powModAux : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let r := powModAux f (b * b % m) (e / 2) m
      if e % 2 = 1 then r * (b % m) % m else r

def powMod (b e m : Nat) : Nat := powModAux (Nat.log2 e + 1) (b % m) e m

/-- trial division: no divisor `d` with `2 ≤ d`, `d * d ≤ n`, starting at `d`. -/
def noSmallDiv : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f + 1, n, d => if n < d * d then true else (n % d != 0) && noSmallDiv f n (d + 1)

/-- divide out all factors `r` (fuel-bounded). -/
def stripAll : Nat → Nat → Nat → Nat
  | 0, n, _ => n
  | f + 1, n, r => if 1 < r ∧ n % r = 0 ∧ 0 < n then stripAll f (n / r) r else n

def stripFuel (n : Nat) : Nat := Nat.log2 n + 1

mutual
def checkP : Nat → PCert → Bool
  | q, .small => 2 ≤ q && q < 2 ^ 20 && noSmallDiv 1024 q 2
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

def root : St := ⟨[], [], 3⟩

end Opn.Cert
