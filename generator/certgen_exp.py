#!/usr/bin/env python3
"""Certificate generator: no odd perfect number has exactly k distinct prime factors.

The semantics here are EXACTLY those of the Lean checker (lean/Opn/Checker.lean) and of the
reference checker certcheck.py.  Keep the three in sync.

State  (K, A, q0):
  K  : dict p -> ('fix', e, sp) | ('open', emin, typ)      typ: 0 untyped, 1 special, 2 non-special
  A  : tuple of anonymous cofactors c > 1 (each has a prime factor of N that is not listed and not
       shared with another entry of A; pairwise coprime and coprime to all listed primes)
  q0 : every prime q < q0 dividing N is listed in K
Semantics Sat(N): N odd perfect, omega(N) = k, fix => v_p(N) = e (and sp says whether p is the
Euler prime), open => p | N, v_p(N) >= emin, typ respected; anonymous as above; q0 invariant.

Tree nodes (JSON lists):
  ["LOW"]  ["UP"]  ["EXACT"]
  ["LAST", w]       w = ["one"] (b = 1) | ["np", d1, d2]  (coprime divisors > 1 of b: b not a prime power)
                    w = ["pp", q, f, cert]  (b = q^f, q prime, and q^f cannot be the last prime power)
  ["JUMP", q0new, child]
  ["SPLIT", q, cert, gapw, in_child, out_child]      gapw[i] = divisor witness for q0+i (0 = listed prime)
  ["TYP", p, sp_child, ns_child]
  ["FIX", p, e, chain, fix_child, rest_child]
       chain = ["OK", [[q, cert], ...], anon_c_or_0]   new primes of sigma(p^e) and anonymous cofactor
             | ["BAD", q, cert]                        q prime, q | sigma(p^e), q < q0, q not listed
             | ["OVER", [[q, cert], ...], anon_c_or_0] too many primes
       fix_child is null when chain is BAD/OVER.
  ["TAILSTOP"]   (unresolved; must not occur in a finished certificate)
Primality certificates: ["SMALL"] for q < 2^20 (checked by trial division) or
  ["PRATT", a, [[r, cert_r], ...]] with r the distinct primes of q - 1 (Lucas test).
"""
import json
import os
import sys
import time
from fractions import Fraction as F
from functools import lru_cache
from math import gcd

from sympy import factorint, isprime
import certcheck

sys.setrecursionlimit(1_000_000)
TWO = F(2)
HARDCAP = 10 ** int(os.environ.get("HARDX","60"))
EXPB = os.environ.get("EXPB", "0") == "1"
LADDERCAP = 10 ** int(os.environ.get("LADDERX", "40"))
LADDER = float(os.environ.get("LADDER","0"))
IVL = int(os.environ.get("IVL", "0"))
V3 = int(os.environ.get("V3", "0"))
VRPI = int(os.environ.get("VRPI", "0"))          # PROTOTYPE (no Lean support yet): VR with an open special prime pi = -1 mod r
VRU = int(os.environ.get("VRU", "0"))            # valuation rule with the special prime unlisted: forces pi = -1 mod prod r^t              # 3-adic valuation bound on the exponent of 3 (Nielsen 2007, Prop. 7 type)
XSCAN = int(os.environ.get("XSCAN", "0"))      # max integers per XSCAN (one unknown prime, EXPB per candidate)
LADDER2 = int(os.environ.get("LADDER2", "0"))  # ladder also with r >= 2 unknowns when the window has > LADDER2 primes
XSCANE = int(os.environ.get("XSCANE", "8"))    # largest EXPB exponent E tried in XSCAN
XMARGIN = int(os.environ.get("XMARGIN", "1000"))
QUICKOVER = int(os.environ.get("QUICKOVER", "0"))  # chain OVER from an anonymous cofactor (no factoring) when it already exceeds k
UNB = int(os.environ.get("UNB", "0"))            # r >= 1 and U_K >= 2 (next-prime window unbounded): ladder the open prime with the largest gap
SCAN = int(os.environ.get("SCAN", "0"))          # SCAN rule (r = 2, special prime known): max integers per SCAN node; 0 = off   # experimental INTERVAL rule (needs Lean support before use in certificates)
SKIPFIX = 10 ** int(os.environ["SKIPFIX"]) if os.environ.get("SKIPFIX") else 0   # r>=1: do not FIX open p with p^emin >= SKIPFIX
UPMODE = os.environ.get("UPMODE","simple")
CAP = 10 ** int(os.environ.get("CAPX","40"))            # exponent branching stops (tail) once p^e >= CAP
SMALL = 2 ** 20
B_TRIAL = 10 ** 6
FULL_FACTOR = 10 ** 45


@lru_cache(maxsize=None)
def sig(p, e):
    return (p ** (e + 1) - 1) // (p - 1)


@lru_cache(maxsize=None)
def h(p, e):
    return F(sig(p, e), p ** e)


import flint
import gmpy2
from gmpy2 import mpz


def _sieve(n):
    b = bytearray([1]) * (n + 1)
    b[0] = b[1] = 0
    for i in range(2, int(n ** 0.5) + 1):
        if b[i]:
            b[i * i::i] = bytearray(len(b[i * i::i]))
    return [i for i in range(n + 1) if b[i]]


_PR = _sieve(B_TRIAL)
_TREE = [[mpz(p) for p in _PR]]
while len(_TREE[-1]) > 1:
    _L = _TREE[-1]
    _TREE.append([_L[i] * _L[i + 1] if i + 1 < len(_L) else _L[i] for i in range(0, len(_L), 2)])


def small_primes_dividing(n):
    """all primes < B_TRIAL dividing n (product tree + gcd)"""
    g = gmpy2.gcd(mpz(n), _TREE[-1][0])
    if g == 1:
        return []
    idx = [0]
    for lev in range(len(_TREE) - 1, 0, -1):
        below = _TREE[lev - 1]
        idx = [j for i in idx for j in (2 * i, 2 * i + 1)
               if j < len(below) and gmpy2.gcd(g, below[j]) > 1]
    return [_PR[i] for i in idx]


def rho(n, budget):
    """Brent's rho with gmpy2: a nontrivial factor of composite n, or None within budget"""
    n = mpz(n)
    for c in (1, 3, 5, 7):
        y, r, q, g, it = mpz(2), 1, mpz(1), mpz(1), 0
        x = ys = y
        while g == 1 and it < budget:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(128, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = gmpy2.gcd(q, n)
                k += 128
            it += 2 * r
            r *= 2
        if g == n:
            g = mpz(1)
            while g == 1:
                ys = (ys * ys + c) % n
                g = gmpy2.gcd(abs(x - ys), n)
        if 1 < g < n:
            return int(g)
        if g == 1:
            return None
    return None


def factor_parts(n, budget):
    """-> (dict prime->mult found, unfactored cofactor u); n = prod q^m * u, u has no factor < B_TRIAL"""
    if n < FULL_FACTOR:
        return {int(q): int(m) for q, m in flint.fmpz(n).factor()}, 1
    fac = {}
    for q in small_primes_dividing(n):
        while n % q == 0:
            n //= q
            fac[q] = fac.get(q, 0) + 1
    rest, todo = 1, [n] if n > 1 else []
    while todo:
        x = todo.pop()
        if isprime(x):
            fac[x] = fac.get(x, 0) + 1
            continue
        d = rho(x, budget)
        if d is None:
            rest *= x
        else:
            todo += [d, x // d]
    return fac, rest


@lru_cache(maxsize=None)
def pcert_try(q, budget=200000):
    """primality certificate for prime q, or None if q - 1 cannot be factored within budget"""
    if q < SMALL:
        return ["SMALL"]
    fac, rest = factor_parts(q - 1, budget)
    if rest != 1:
        return None
    rs = sorted(fac)
    for a in range(2, 1000):
        if pow(a, q - 1, q) == 1 and all(pow(a, (q - 1) // r, q) != 1 for r in rs):
            subs = [pcert_try(r, budget) for r in rs]
            if any(c is None for c in subs):
                return None
            return ["PRATT", a, [[r, c] for r, c in zip(rs, subs)]]
    raise RuntimeError(f"no Lucas witness for {q}")


def pcert(q):
    """primality certificate for prime q (must succeed)"""
    c = pcert_try(q)
    if c is not None:
        return c
    c = pcert_try(q, 10 ** 8)
    if c is None:
        raise RuntimeError(f"cannot certify {q}")
    return c


@lru_cache(maxsize=None)
def split_factor(n):
    """n odd > 1 -> (sorted distinct certified primes found, cofactor c) with c = 1 or c > 1 unfactored.
    A prime whose certificate cannot be built quickly stays in the cofactor."""
    budget = 300000 if n < FULL_FACTOR else 30000
    fac, rest = factor_parts(n, budget)
    primes, c = [], rest
    for q, m in fac.items():
        if pcert_try(q) is not None:
            primes.append(q)
        else:
            c *= q ** m
    return tuple(sorted(primes)), c


def special_used(K):
    return any((s[0] == 'fix' and s[2]) or (s[0] == 'open' and s[2] == 1) for s in K.values())


def emin_eff(p, s, su):
    kind, e, t = s
    if kind == 'fix':
        return e
    if t == 1:                                   # special: e = 1 mod 4
        while e % 4 != 1:
            e += 1
        return e
    if t == 2 or p % 4 == 3 or su:               # non-special: even >= 2
        e = max(e, 2)
        return e + (e % 2)
    return max(e, 1)                             # untyped, could still be special


def bounds(K, A, q0, k):
    su = special_used(K)
    L, U = F(1), F(1)
    for p, s in K.items():
        L *= h(p, emin_eff(p, s, su))
        U *= h(p, s[1]) if s[0] == 'fix' else F(p, p - 1)
    r = k - len(K) - len(A)
    u = k - len(K)                 # ALL unlisted primes of N, anonymous ones included, are >= q0
    if u > 0:
        if UPMODE == 'simple':
            U *= F(q0, q0 - 1) ** u
        elif UPMODE == 'odd':
            q = q0 if q0 % 2 else q0 + 1
            for i in range(u):
                U *= F(q + 2*i, q + 2*i - 1)
        else:
            q = q0; c = 0
            while c < u:
                if q not in K and isprime(q):
                    U *= F(q, q - 1); c += 1
                q += 1
    return L, U, r, su



def scan_estimate(K, A, q0, L, su, k):
    """rough number of primes the SPLIT/JUMP scan would visit before UP closes the state."""
    import math
    UK = F(1)
    for p, s in K.items():
        UK *= h(p, s[1]) if s[0] == 'fix' else F(p, p - 1)
    u = k - len(K)
    if UK >= TWO:
        return 0.0          # raising exponents cannot close this state
    a, b = L.numerator, L.denominator
    J = max(q0, -(-a // (2 * b - a)))
    # smallest Q with UK * (Q/(Q-1))^u < 2  <=>  Q/(Q-1) < (2/UK)^(1/u)
    if u == 1:
        Q = UK / (TWO - UK)               # exact: UK * Q/(Q-1) < 2  <=>  Q > UK/(2-UK)
        if Q <= J:
            return 0.0
        return float(Q - J) / max(1.0, math.log(J))
    import mpmath
    mpmath.mp.prec = 400
    x = (mpmath.mpf(2) * UK.denominator / UK.numerator) ** (mpmath.mpf(1) / u)
    Q = 1 / (x - 1) + 1 if x > 1 else mpmath.inf
    if Q <= J:
        return 0.0
    return float((Q - J) / max(1, mpmath.log(J)))



def _c_r(p, r):
    j = 1
    while gmpy2.powmod(p, r - 1, gmpy2.mpz(r) ** (j + 1)) == 1:
        j += 1
    return j


def expb_closes(K, su):
    """EXPB (claude/lte_rule.md): fully listed state; some open p has p^e > 2*C_p*(e+1)."""
    S = list(K)
    for p, s in K.items():
        if s[0] != 'open':
            continue
        e = emin_eff(p, s, su)
        C = 1
        for r in S:
            if r != p:
                C *= r ** _c_r(p, r)
        if p ** e > 2 * C * (e + 1):
            return p
    return None



def simple_up(K, q0, k):
    U = F(1)
    for p, s in K.items():
        U *= h(p, s[1]) if s[0] == 'fix' else F(p, p - 1)
    u = k - len(K)
    return U * F(q0, q0 - 1) ** u if u > 0 else U



def ivl_ok(K, q0, b, k, su):
    """INTERVAL rule: the smallest unlisted prime p lies in [q0, b] => contradiction?
    L >= L_K * hlow(b) forces every other unlisted prime >= J; U <= U_K * q0/(q0-1) * prod of the first
    u-1 unlisted primes >= J."""
    LK, UK = F(1), F(1)
    for p, s in K.items():
        LK *= h(p, emin_eff(p, s, su))
        UK *= h(p, s[1]) if s[0] == 'fix' else F(p, p - 1)
    hl = F(b * b + b + 1, b * b) if su else F(b + 1, b)
    Lp = LK * hl
    if Lp >= TWO:
        return True
    a, c = Lp.numerator, Lp.denominator
    J = max(q0, -(-a // (2 * c - a)))
    U = UK * F(q0, q0 - 1)
    if U >= TWO:
        return False
    u = k - len(K) - 1
    q = J
    while u > 0:
        if q not in K and isprime(q):
            U *= F(q, q - 1); u -= 1
            if U >= TWO:
                return False
        q += 1
    return U < TWO


def ivl_max(K, q0, k, su):
    """largest b >= q0 with ivl_ok, or None."""
    if not ivl_ok(K, q0, q0, k, su):
        return None
    lo, step = q0, 1
    while ivl_ok(K, q0, q0 + step, k, su):
        lo = q0 + step; step *= 2
        if step > 10 ** 30:
            return lo
    hi = q0 + step                      # fails
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if ivl_ok(K, q0, mid, k, su): lo = mid
        else: hi = mid
    return lo


def scan_ok(a1, b1, a2, b2, p):
    """SCAN closure for one candidate smallest unknown prime p (both unknown primes have even exponent >= 2).
    L' = L_K * (p^2+p+1)/p^2 = A/B; the other unknown prime s needs L'(1+1/s+1/s^2) <= 2, so s >= J;
    contradiction if U_K * p/(p-1) * J/(J-1) <= 2."""
    A = a1 * (p * p + p + 1); B = b1 * p * p
    if 2 * B <= A:
        return True
    J = lean_scan_j0(A, B)                     # exactly Opn.Cert.scanJ0
    return 2 <= J and a2 * p * J <= 2 * b2 * (p - 1) * (J - 1)


def lean_scan_j0(A, B):
    D = 2 * B - A
    J = (A + D - 1) // D
    for _ in range(4):
        if A * (J * J + J + 1) <= 2 * B * J * J:
            return J
        J += 1
    return J


def scan_end(K, q0, su, maxlen):
    """SCAN over [q0, b]: every wheel candidate p (p coprime to 30, p not listed) either passes scan_ok,
    or is an exception: ('d', p, divisor) for composite p, or ('w', p, ws) with a UPW-style witness list for
    the integers s >= J(p) up to the first candidate c with U_K p/(p-1) c/(c-1) <= 2.
    Returns (b, exceptions) or None if the first candidate is a genuine case (an unexcluded s-candidate)."""
    LK, UK = F(1), F(1)
    for p, s in K.items():
        LK *= h(p, emin_eff(p, s, su))
        UK *= h(p, s[1]) if s[0] == 'fix' else F(p, p - 1)
    a1, b1, a2, b2 = LK.numerator, LK.denominator, UK.numerator, UK.denominator
    lo, hi = max(q0, 2), max(q0, 2)
    while a2 * hi * hi >= 2 * b2 * (hi - 1) ** 2:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if a2 * mid * mid < 2 * b2 * (mid - 1) ** 2: hi = mid
        else: lo = mid
    end = min(hi - 1, q0 + maxlen - 1)
    exc = []
    p = q0
    while p <= end:
        if p % 2 and p % 3 and p % 5 and p not in K and not scan_ok(a1, b1, a2, b2, p):
            if not isprime(p):
                exc.append(('d', p, small_div(p))); p += 1; continue
            A_ = a1 * (p * p + p + 1); B_ = b1 * p * p
            J = lean_scan_j0(A_, B_)
            ws = []; c = J; ok = False
            while len(ws) < 64:
                if c in K:
                    ws.append(0)
                elif c >= 2 and not isprime(c):
                    ws.append(2 if c % 2 == 0 else small_div(c))
                else:
                    ws.append(1)
                    ok = a2 * p * c <= 2 * b2 * (p - 1) * (c - 1)
                    break
                c += 1
            if not ok:
                return ((p - 1), exc) if p > q0 else None
            exc.append(('w', p, ws))
        p += 1
    return end, exc


LVL = int(os.environ.get("LVL", "0"))          # level refinement of the mod-1 count


LVLW = int(os.environ.get("LVLW", "0"))      # listed x: a listed q is a level witness only if x^(H r^c) = 1 mod q


def _wit(xp, H, r, q):
    c = 0
    n = q - 1
    while n % r == 0:
        n //= r; c += 1
    return pow(xp, H * r ** c, q) == 1


LVL2 = int(os.environ.get("LVL2", "0"))
VRU2 = int(os.environ.get("VRU2", "0"))
XS2 = int(os.environ.get("XS2", "0"))
VRNCHEAP = int(os.environ.get("VRNCHEAP", "0"))
WIN3 = int(os.environ.get("WIN3", "0"))        # measurement: window rule for u >= 3 (no Lean yet)
WIN3MAX = int(os.environ.get("WIN3MAX", "200000"))
WIN3MIN = int(os.environ.get("WIN3MIN", "3"))
WIN3VRN = int(os.environ.get("WIN3VRN", "1"))
WIN3STOP = int(os.environ.get("WIN3STOP", "0"))
WIN3U = int(os.environ.get("WIN3U", "3"))      # smallest number of unknown primes for WIN  # test the out-state every WIN3STOP primes   # 0: window closure by LOW/UP/VR/VRU only (no witnesses)


def lean_K(K):
    """generator dict -> Lean entry tuple (p, fixd, e, t); insertion order as in the certificate."""
    return tuple((p, s[0] == 'fix', s[1], (1 if s[2] else 0) if s[0] == 'fix' else s[2])
                 for p, s in K.items())


def state_closes(K, q0, k):
    """the in-branch state closes at once: LOW, UP, VR, or a jump to ceil(L/(2-L)) that closes by
    UP / VRU / VRN (the shapes seen in SPLIT chains)."""
    su = special_used(K)
    L, U, _r, _su = bounds(K, (), q0, k)
    if L > TWO or U < TWO:
        return True
    for rr in (3, 5, 17, 257):
        if rr in K:
            br = vr_bound(K, (), k, rr)
            if br is not None and (K[rr][1] if K[rr][0] == 'fix' else emin_eff(rr, K[rr], su)) > br:
                return True
    ec = early_close if WIN3VRN else vru_simple_close
    if ec(K, (), q0, k, su):
        return True
    a_, b_ = L.numerator, L.denominator
    if 2 * b_ <= a_:
        return True
    j_ = -(-a_ // (2 * b_ - a_))
    return j_ > q0 and (bounds(K, (), j_, k)[1] < TWO or ec(K, (), j_, k, su))


def vru_simple_close(K, A, j, k, su):
    """VRU with the plain bound (unknowns >= j): no witnesses needed."""
    if A or su or not VRU:
        return False
    M = vru_modulus(K, k)
    return bool(M and M > 1 and bounds(K, (), j, k - 1)[1] * F(2 * M - 1, 2 * M - 2) < TWO)


def win_closes(K, k, q):
    """q as the smallest unknown prime is impossible (both types when q may be special)."""
    su = special_used(K)
    types = [2] if (su or q % 4 == 3) else [1, 2]
    for t in types:
        K2 = dict(K); K2[q] = ('open', 1, t)
        if not state_closes(K2, q + 1, k):
            return False
    return True   # choose the closing VRN prime with fewest classes        # measurement only: research SCAN2 window rule
_P2 = None      # VR/VRU: special prime = -1 mod r gets two witnesses      # two witnesses per level for x != 1 mod r


def lev2(K, u, r, xp, m):
    """x != 1 mod r (order d > 1): level i gives two distinct primes = 1 mod r^(i+1) (from
    Phi_{r^(i+1)}(x) and from the rest of the geometric sum of x^(d r^i)), so
    j <= t + floor(#{q != x: q = 1 mod r^(t+1)} / 2)."""
    others = u if xp is not None else u - 1
    mx = max(K) if K else 0
    best = None
    rt = r
    for t in range(1, 8):
        c = sum(1 for p in K if p != xp and p % rt == 1)
        v = max(t - 1 + (c + others) // 2, 0)
        best = v if best is None else min(best, v)
        if rt > mx:
            break
        rt *= r
    return best


def lev(K, u, r, xp, m, H=1):
    """bound on the level count for x: v_r(sigma(x^E)) <= v_r(x^d - 1) + j, and for x = 1 mod r simply
    v <= j, where level i needs its own prime q = 1 mod r^i (q != x) in N, so
    j <= t - 1 + #{q != x in N: q = 1 mod r^t} for every t >= 1.  xp = None: x unlisted.
    LVL=0: the old count (m - 1 for x = 1 mod r and for unlisted x; m otherwise)."""
    if not LVL:
        return max(m - 1, 0) if (xp is None or xp % r == 1) else m
    others = u if xp is not None else u - 1
    mx = max(K) if K else 0
    best = None
    rt = r
    for t in range(1, 8):                 # Lean levT = 6: moduli r^1 .. r^7
        if LVLW and xp is not None:
            c = sum(1 for p in K if p != xp and p % rt == 1 and _wit(xp, H, r, p))
        else:
            c = sum(1 for p in K if p != xp and p % rt == 1)
        v = max(t - 1 + c + others, 0)
        best = v if best is None else min(best, v)
        if rt > mx:
            break
        rt *= r
    return best


def vr_bound(K, A, k, r):
    """Upper bound on E_r = v_r(sigma(N)) for a Fermat prime r (3, 5, 17, 257) with r | N, special prime known;
    None if not applicable.  For r - 1 a power of 2 the multiplicative order of x mod r is odd only for
    x = 1 mod r, so a non-special x (even E_x) contributes only if x = 1 mod r, and then
    v_r(sigma(x^E)) = v_r(E+1) <= m-1 (m = number of primes of N that are 1 mod r: level r^i gives a prime
    q | N with ord_q(x) = r^i, so q = 1 mod r, q != x, distinct for distinct i).  The special prime pi
    (E = 1 mod 4) contributes only if pi = 1 or -1 mod r; for pi = -1 mod r we need its exponent fixed."""
    if r not in K:
        return None
    sp = [p for p, s in K.items() if (s[0] == 'fix' and s[2]) or (s[0] == 'open' and s[2] == 1)]
    if not sp:
        return None
    pi = sp[0]
    unk = k - len(K)
    m = sum(1 for p in K if p % r == 1) + unk
    B = 0
    for p, s in K.items():
        if p == r:
            continue
        if p % r == 1:
            B += vp(s[1] + 1, r) if s[0] == 'fix' else lev(K, unk, r, p, m)
        elif p == pi and p % r == r - 1:
            if s[0] != 'fix':
                if not VRPI:
                    return None
                B += vp(p + 1, r) + (lev2(K, unk, r, p, m) if VRU2 else m)   # v_sigma_neg_le
                continue
            B += vp(sig(p, s[1]), r)
    B += unk * lev(K, unk, r, None, m)
    return B



def vru_modulus(K, k, best=None):
    """Special prime not listed and no listed entry can be special.  For each Fermat prime r in K with
    E_r > B_r + (m_r - 1), the special prime pi satisfies pi = -1 mod r^t, t = E_r - B_r - m_r
    (v_r(sigma(pi^e)) = v_r(pi+1) + v_r((e+1)/2), the latter <= m_r by the Phi_{2 r^i} argument).
    Returns M = max r^t (the Lean rule uses one r; VRUPROD=1: the product), best[0] = that r."""
    if best is None:
        best = [0]
    for p, s in K.items():
        if s[0] == 'fix':
            if s[2] or s[1] % 2 == 1:
                return None
        elif not (s[2] == 2 or p % 4 == 3):        # Lean noSpecial: t = 2 or p = 3 mod 4
            return None
    u = k - len(K)
    if u < 1:
        return None
    M = 1
    for r in (3, 5, 17, 257, 65537):
        if r not in K:
            continue
        sr = K[r]
        Er = sr[1] if sr[0] == 'fix' else emin_eff(r, sr, False)
        m = sum(1 for p in K if p % r == 1) + u
        B = 0
        for p, s in K.items():
            if p == r:
                continue
            if s[0] == 'fix':
                B += vp(sig(p, s[1]), r)
            elif p % r == 1:
                B += lev(K, u, r, p, m)
        if VRU2:
            L1 = lev(K, u, r, None, m); L2 = lev2(K, u, r, None, m)
            B += (u - 1) * L1
            if Er > B + L1:
                t = Er - B - L2
                if t >= 1:
                    if os.environ.get("VRUPROD"):
                        M *= r ** t
                    elif r ** t > M:
                        M = r ** t; best[0] = r
            continue
        B += (u - 1) * max(m - 1, 0)          # unlisted primes other than pi (Lean vruT: m - 1)
        if Er > B + max(m - 1, 0):           # pi = 1 mod r would give at most m - 1
            t = Er - B - m
            if t >= 1:
                if os.environ.get("VRUPROD"):
                    M *= r ** t
                elif r ** t > M:
                    M = r ** t; best[0] = r
    return M

VRN = int(os.environ.get("VRN", "0"))          # non-Fermat valuation rule (Opn/NonferRule.lean)
VRNMAX = int(os.environ.get("VRNMAX", "1000"))  # largest r tried
EARLY = int(os.environ.get("EARLY", "0"))      # JUMP to ceil(L/(2-L)) before exponent work (no new rule)


VRNREP = int(os.environ.get("VRNREP", "0"))   # odd / 1-mod-4 representative of the lifted class


def nf_rep(z, r, M):
    """least x >= z, x = z mod M, that the unknown prime can be: odd, and = 1 mod 4 when the class
    has even order (then x must be the special prime).  Mirror of Opn.Cert.nfRep."""
    o = r - 1
    while o % 2 == 0:
        o //= 2
    if pow(z, o, r) == 1:
        return z if z % 2 == 1 else z + M
    for j in range(4):
        if (z + j * M) % 4 == 1:
            return z + j * M


RADX = int(os.environ.get("RADX", "0"))       # skip lift candidates that are listed / have a small factor


def rad_adv(z, r, M, q0, K):
    """least candidate >= max(q0, rep) in the class of the unlisted prime that is not listed and has no
    prime factor < 128 (at most RADX steps)."""
    from math import gcd
    o = r - 1
    while o % 2 == 0:
        o //= 2
    if pow(z, o, r) == 1:
        rep = z if z % 2 == 1 else z + M
        step = 2 * M
    else:
        rep = nf_rep(z, r, M)
        step = 4 * M
    a = rep
    if a < q0:
        a += -(-(q0 - a) // step) * step
    for _ in range(RADX):
        if a in K or 1 < gcd(a, _SMALL_PR) < a:        # Lean smallDiv
            a += step
            continue
        break
    return a


SMALLP = [p for p in range(3, 128) if all(p % d for d in range(2, p))]
_SMALL_PR = 1
for _p in SMALLP:
    _SMALL_PR *= _p


def nf_h(r, ev):
    o = r - 1
    while o % 2 == 0:
        o //= 2
    return o if ev else 2 * o


def _v_pow(x, d, r):
    c = 0
    for _ in range(256):
        if pow(x, d, r ** (c + 1)) != 1:
            return c
        c += 1
    return None


@lru_cache(maxsize=None)
def nf_classes(r, su):
    H = nf_h(r, su)
    return tuple(a for a in range(2, r) if pow(a, H, r) == 1)


FORCE = int(os.environ.get("FORCE", "0"))     # sigma-product leftover (Codex localrules.forced)


def _smallprod(b):
    from math import prod
    return prod(range(2, b))


def force_reason(K, q0, k):
    """S = prod sigma(p^e) (fixed) * (p+1) (open special) divides 2N.  'excess': v_p(S/2) > e for a
    fixed p; 'forced': the part of S/2 prime to the listed primes is > 1 and cannot consist of unlisted
    primes >= q0 (it is < q0, or no unlisted prime is left, or it has a prime factor < min(q0, 1000))."""
    from math import gcd
    S = 1
    for p, (kind, e, t) in K.items():
        if kind == 'fix':
            S *= sig(p, e)
        elif t == 1:
            S *= p + 1
    if S % 2 == 0:
        S //= 2
    for p, (kind, e, t) in K.items():
        if kind == 'fix' and S % p ** (e + 1) == 0:
            return 'excess'
        while S % p == 0:
            S //= p
    if S > 1 and (S < q0 or len(K) == k or gcd(S, _smallprod(min(q0, 1000))) > 1):
        return 'forced'
    return None


def early_close(K, A, j, k, su):
    """the state (K, A, j) closes at once by VRU or VRN (the JUMP to j is then worth it)."""
    if A:
        return False
    if VRU and not su:
        M = vru_modulus(K, k)
        if M and M > 1:
            P = 2 * M - 1
            if bounds(K, (), j, k - 1)[1] * F(P, P - 1) < TWO:
                return True
    if VRN and vrn_try(K, j, k, su):
        return True
    if FORCE and force_reason(K, j, k):
        return True
    return False


def vrn_try(K, q0, k, su):
    """Emit ['VRN', r, n, P, ls, ws] (mirror of Opn.Cert.nfOk) or None."""
    u = k - len(K)
    if u < 1:
        return None
    best = None
    cands = []
    for r in K:
        if r < 3 or r > VRNMAX:
            continue
        E = emin_eff(r, K[r], su)
        m = sum(1 for x in K if x % r == 1) + u
        B = 0
        for p, s in K.items():
            if p == r:
                continue
            if s[0] == 'fix':
                B += vp(sig(p, s[1]), r); continue
            if p % r == 1:
                B += lev(K, u, r, p, m); continue
            H = nf_h(r, s[2] != 1 and (s[2] == 2 or p % 4 == 3 or su))
            if pow(p, H, r) != 1:
                continue
            c = _v_pow(p, H, r)
            if c is None:
                B = None; break
            B += c + (lev2(K, u, r, p, m) if LVL2 else lev(K, u, r, p, m, H) if LVL else m)
        if B is None:
            continue
        rest = E - B
        if rest <= 0:
            continue
        mu = lev(K, u, r, None, m) if LVL else m
        if LVL2:
            if u * mu >= rest:                   # unknowns = 1 mod r alone could cover the rest
                continue
            mu = lev2(K, u, r, None, m)          # unknowns != 1 mod r: two witnesses per level
        n = (rest - 1) // u - mu + 1          # largest n with u*(n-1+mu) < rest
        if n < 1:
            continue
        n = min(n, 200)
        M = r ** n
        ls = [pow(a, r ** (n - 1), M) for a in nf_classes(r, su)]
        if VRNREP and RADX:
            P = min((rad_adv(z, r, M, q0, K) for z in ls), default=max(q0, 2))
        elif VRNREP:
            P = min((max(q0, nf_rep(z, r, M)) for z in ls), default=max(q0, 2))
        else:
            P = min((max(q0, z) for z in ls), default=max(q0, 2))
        if VRNCHEAP:
            cands.append((r, n, P, ls))
        elif best is None or P > best[2]:
            best = (r, n, P, ls)
    Uk = F(1)
    for p_, s_ in K.items():
        Uk *= h(p_, s_[1]) if s_[0] == 'fix' else F(p_, p_ - 1)
    q = q0; c = 0
    while c < u - 1:
        if q not in K and isprime(q):
            Uk *= F(q, q - 1); c += 1
        q += 1
    if VRNCHEAP:                                 # kernel cost: fewest classes among the closing r
        ok = [cd for cd in cands if Uk * F(cd[2], cd[2] - 1) < TWO]
        if not ok:
            return None
        best = min(ok, key=lambda cd: (len(cd[3]), -cd[2]))
    if best is None:
        return None
    r, n, P, ls = best
    if Uk * F(P, P - 1) < TWO:
        return ["VRN", r, n, P, ls, upw_witness(K, q0, u - 1)]
    return None


def v3_bound(K, A, k):
    return vr_bound(K, A, k, 3)


def vp(n, p):
    c = 0
    while n % p == 0:
        n //= p; c += 1
    return c

def upw_witness(K, q0, u):
    """witness list for Checker.upScan: 0 listed, 1 candidate (unlisted prime), else a proper divisor."""
    ws = []
    n = q0
    while u > 0:
        if n in K:
            ws.append(0)
        elif n >= 2 and isprime(n):
            ws.append(1); u -= 1
        else:
            ws.append(2 if n % 2 == 0 else small_div(n))
        n += 1
    return ws


_SMALLP = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
           101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193,
           197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293)


def small_div(n):
    """a proper divisor of the composite n (Lean witnesses need any divisor 1 < w < n)."""
    for q in _SMALLP:
        if n % q == 0 and q < n:
            return q
    return min(factorint(n))


@lru_cache(maxsize=4)
def primorial_upto(n):
    from sympy import primerange
    P = 1
    for q in primerange(3, n):
        P *= q
    return P


class Gen:
    def __init__(self, k):
        self.k = k
        self.nodes = 0
        self.tags = {}
        self.unresolved = 0
        self.t0 = time.time()

    def tag(self, t):
        self.tags[t] = self.tags.get(t, 0) + 1

    def chain(self, K, A, q0, p, e, sp):
        """fix p^e and add the primes of sigma(p^e). Returns (chain_json, K2, A2)."""
        K2 = dict(K)
        K2[p] = ('fix', e, sp)
        s = sig(p, e)
        while s % 2 == 0:
            s //= 2
        for q in K2:
            while s % q == 0:
                s //= q
        for c in A:                      # primes shared with an anonymous cofactor are not new
            g = gcd(s, c)
            while g > 1:
                s //= g
                g = gcd(s, c)
        if QUICKOVER and s > 1:
            if len(K2) + len(A) + 1 > self.k:            # r = 0: any new factor is too many
                return ["OVER", [], s], None, None
            if len(K2) + len(A) + 2 > self.k and s >= B_TRIAL:   # r = 1: a small prime factor + rest
                g = gcd(s, primorial_upto(10 ** 5))
                if g > 1:
                    q = min(factorint(g))
                    rest = s
                    while rest % q == 0:
                        rest //= q
                    if rest > 1 and q >= q0:
                        return ["OVER", [[q, pcert(q)]], rest], None, None
        primes, c = split_factor(s) if s > 1 else ((), 1)
        new = []
        A2 = list(A)
        for q in primes:
            if q < q0:
                return ["BAD", q, pcert(q)], None, None
            new.append([q, pcert(q)])
            K2[q] = ('open', 1, 0)
            A2 = [a for a in A2 if a % q != 0]
        anon = 0
        if c > 1 and all(gcd(c, a) == 1 for a in A2):
            anon = c
            A2.append(c)
        if len(K2) + len(A2) > self.k:
            return ["OVER", new, anon], None, None
        return ["OK", new, anon], K2, tuple(A2)

    def node(self, K, A, q0):
        self.nodes += 1
        if self.nodes % 100000 == 0:
            print(f"   ... {self.nodes} nodes {time.time()-self.t0:.0f}s", flush=True)
        k = self.k
        L, U, r, su = bounds(K, A, q0, k)
        opens = sorted(p for p, s in K.items() if s[0] == 'open')
        if L > TWO or (L == TWO and (r > 0 or A)):     # equality: an unlisted prime gives a factor > 1
            self.tag('LOW'); return ["LOW"]
        if U < TWO:
            if UPMODE == 'simple' or simple_up(K, q0, k) < TWO:
                self.tag('UP'); return ["UP"]
            self.tag('UPW'); return ["UPW", upw_witness(K, q0, k - len(K))]
        if V3:
            for rr in (3, 5, 17, 257):
                if rr in K:
                    br = vr_bound(K, A, k, rr)
                    if br is not None and (K[rr][1] if K[rr][0] == 'fix' else emin_eff(rr, K[rr], su)) > br:
                        self.tag('V3' if rr == 3 else 'V%d' % rr); return ["VR", rr]
        if EARLY and k > len(K) and L < TWO:
            a_, b_ = L.numerator, L.denominator
            j_ = -(-a_ // (2 * b_ - a_))
            if j_ > q0 and (bounds(K, A, j_, k)[1] < TWO or (EARLY >= 2 and early_close(K, A, j_, k, su))):
                self.tag('EJUMP'); return ["JUMP", j_, self.node(K, A, j_)]
        if VRU and not su:
            best = [0]
            M = vru_modulus(K, k, best)
            if M and M > 1:
                P = 2 * M - 1                       # pi >= 2M - 1, pi + 1 = 2 * M * odd
                u = k - len(K)
                Uk = F(1)
                for p_, s_ in K.items():
                    Uk *= h(p_, s_[1]) if s_[0] == 'fix' else F(p_, p_ - 1)
                if os.environ.get("VRUSIMPLE"):
                    Uk *= F(q0, q0 - 1) ** (u - 1)
                else:
                    q = q0; c = 0
                    while c < u - 1:
                        if q not in K and isprime(q):
                            Uk *= F(q, q - 1); c += 1
                        q += 1
                if Uk * F(P, P - 1) < TWO:
                    self.tag('VRU'); return ["VRU", best[0], upw_witness(K, q0, u - 1)]
        if FORCE:
            fr = force_reason(K, q0, k)
            if fr:
                self.tag('FORCE'); return ["FORCE", fr]
        if VRN:
            res = vrn_try(K, q0, k, su)
            if res:
                self.tag('VRN'); self.tags['#cls'] = self.tags.get('#cls', 0) + len(res[4]); return res
        if EXPB and r == 0 and not A and opens:
            pe = expb_closes(K, su)
            if pe:
                self.tag('EXPB'); return ["EXPB", pe]
        if r == 0 and not opens and not A:
            self.tag('EXACT')
            if L == TWO and su:
                raise RuntimeError(f"SOLUTION?! {K}")
            return ["EXACT"]
        if r == 1 and not opens and not A:
            self.tag('LAST')
            return ["LAST", self.last_witness(K, L, q0, su)]
        small = [p for p in opens if p ** emin_eff(p, K[p], su) < CAP]
        if SKIPFIX and r >= 1:
            small = [p for p in small if p ** emin_eff(p, K[p], su) < SKIPFIX]
        if not small and r == 0 and opens:
            small = [p for p in opens if p ** emin_eff(p, K[p], su) < HARDCAP]
        if not small and opens and LADDER and ((r == 1 and len(K) == k - 1) or (LADDER2 and r >= 2)):
            est = scan_estimate(K, A, q0, L, su, k)
            if est > (LADDER if r == 1 else LADDER2):
                if r >= 2:
                    self.tag('LAD2')
                # raise the exponent of the open prime with the largest gap p/(p-1) - h(p, emin)
                cand = [p for p in opens if p ** emin_eff(p, K[p], su) < LADDERCAP]
                if cand:
                    small = [max(cand, key=lambda p: F(p, p - 1) - h(p, emin_eff(p, K[p], su)))]
        if UNB and not small and opens and r >= 1:
            UK = F(1)
            for p_, s_ in K.items():
                UK *= h(p_, s_[1]) if s_[0] == 'fix' else F(p_, p_ - 1)
            if UK >= TWO:
                cand = [p for p in opens if p ** emin_eff(p, K[p], su) < LADDERCAP]
                if cand:
                    self.tag('UNB')
                    small = [max(cand, key=lambda p: F(p, p - 1) - h(p, emin_eff(p, K[p], su)))]
        if small:
            p = small[0]
            _, e0, t = K[p]
            if t == 0 and p % 4 == 1 and not su:
                self.tag('TYP')
                Ks = dict(K); Ks[p] = ('open', e0, 1)
                Kn = dict(K); Kn[p] = ('open', e0, 2)
                return ["TYP", p, self.node(Ks, A, q0), self.node(Kn, A, q0)]
            e = emin_eff(p, K[p], su)
            isp = (t == 1)
            step = 4 if isp else 2
            self.tag('FIX')
            ch, K2, A2 = self.chain(K, A, q0, p, e, isp)
            fixc = self.node(K2, A2, q0) if K2 is not None else None
            if fixc is None:
                self.tag('CHAINX')
            Kr = dict(K); Kr[p] = ('open', e + step, t)
            restc = self.node(Kr, A, q0)
            return ["FIX", p, e, ch, fixc, restc]
        if r == 0:
            self.tag('TAILSTOP'); self.unresolved += 1
            return ["TAILSTOP"]
        a, b = L.numerator, L.denominator
        J = -(-a // (2 * b - a))                      # ceil(L / (2 - L))
        if J > q0:
            self.tag('JUMP')
            return ["JUMP", J, self.node(K, A, J)]
        if XSCAN and r == 1 and len(K) == k - 1 and q0 > 5:
            res = self.xscan_end(K, q0, su)
            if res is not None:
                b, E, exc = res
                self.tag('XSCAN'); self.xscan_ints = getattr(self, 'xscan_ints', 0) + (b - q0 + 1)
                return ["XSCAN", b, E, exc, self.node(K, A, b + 1)]
        if SCAN and not A and r == 2 and su and q0 > 5:
            res = scan_end(K, q0, su, SCAN)
            if res is not None and res[0] >= q0:
                b, exc = res
                self.tag('SCAN'); self.scan_ints = getattr(self, 'scan_ints', 0) + (b - q0 + 1)
                self.scan_exc = getattr(self, 'scan_exc', 0) + len(exc)
                return ["SCAN", b, exc, self.node(K, A, b + 1)]
        if WIN3 and not A and r >= WIN3U and q0 > 5:       # WIN (Opn/WinRule.lean); decided by the mirror
            KL = lean_K(K)
            q = q0; npr = 0; nint = 0; exc = []
            while q < q0 + WIN3MAX:
                if q % 2 and q % 3 and q % 5 and q not in K:
                    if WIN3STOP and npr and npr % WIN3STOP == 0 and isprime(q) and state_closes(K, q, k):
                        break                  # the out-state closes by itself: end the window here
                    nint += 1
                    if not certcheck.q_close(k, KL, q):
                        if isprime(q):
                            break
                        exc.append([q, small_div(q)])
                    elif isprime(q):
                        npr += 1
                q += 1
            while exc and exc[-1][0] >= q:
                exc.pop()
            if npr >= WIN3MIN:
                self.tag('WIN3'); self.tags['#w3int'] = self.tags.get('#w3int', 0) + nint
                self.tags['#w3pr'] = self.tags.get('#w3pr', 0) + npr
                return ["WIN", q - 1, exc, self.node(K, A, q)]
        if IVL and not A and r >= 2:
            b = ivl_max(K, q0, k, su)
            if b is not None:
                self.tag('IVL')
                return ["IVL", b, self.node(K, A, b + 1)]
        q = q0
        gapw = []
        while True:
            if q in K:
                gapw.append(0)
            elif q > 1 and isprime(q):
                break
            else:
                gapw.append(2 if q % 2 == 0 else small_div(q))
            q += 1
        self.tag('SPLIT')
        Ki = dict(K); Ki[q] = ('open', 1, 0)
        Ai = tuple(c for c in A if c % q != 0)
        return ["SPLIT", q, pcert(q), gapw, self.node(Ki, Ai, q + 1), self.node(K, A, q + 1)]

    def xscan_end(self, K, q0, su):
        """XSCAN from q0: largest b such that every unlisted n in [q0, b] passes xOk (or is
        composite, with a divisor); stops before a failing prime, at the window end, or after
        XSCAN integers. E = smallest exponent with 2 C0 (E+1) X < q0^E, C0 = prod K, X = margin."""
        UK = F(1)
        for p_, s_ in K.items():
            UK *= h(p_, s_[1]) if s_[0] == 'fix' else F(p_, p_ - 1)
        if UK >= TWO:
            return None
        Q = (2 * UK.denominator) // (2 * UK.denominator - UK.numerator)   # floor(2/(2-U))
        end = min(Q, q0 + XSCAN - 1)
        C0 = 1
        for p_ in K:
            C0 *= p_
        E = None
        for E_ in range(2, XSCANE + 1):
            if 2 * C0 * (E_ + 1) * XMARGIN < q0 ** E_:
                E = E_; break
        if E is None:
            return None
        Kl = [(p_,) for p_ in K]
        exc = []
        n = q0
        while n <= end:
            if not (n % 2 == 0 or n % 3 == 0 or n % 5 == 0 or n in K):
                if not certcheck.x_ok(Kl, su, E, n):
                    if isprime(n):
                        break
                    exc.append([n, small_div(n)])
            n += 1
        b = n - 1
        if b < q0 or (n <= end and b - q0 < 30):
            return None
        return b, E, exc

    def last_witness(self, K, L, q0, su):
        x = TWO / L
        a, b = x.numerator, x.denominator
        if b == 1:
            return ["one"]
        fac = factorint(b)
        if len(fac) >= 2:
            ps = sorted(fac)
            d1 = ps[0] ** fac[ps[0]]
            return ["np", d1, b // d1]
        (q, f), = fac.items()
        ok = (q not in K and q >= q0 and
              ((f % 2 == 1 and not su and q % 4 == 1 and f % 4 == 1) or (f % 2 == 0 and su)))
        if ok and sig(q, f) == a:
            raise RuntimeError(f"SOLUTION?! {K} {q}^{f}")
        return ["pp", q, f, pcert(q)]


def main():
    k = int(sys.argv[1])
    out = sys.argv[2] if len(sys.argv) > 2 else f"certs/k{k}.json"
    G = Gen(k)
    tree = G.node({}, (), 3)
    if os.environ.get("NOOUT"):
        print(f"k={k} nodes={G.nodes} tags={G.tags} unres={G.unresolved} t={time.time()-G.t0:.0f}s", flush=True); return
    os.makedirs(os.path.dirname(out) or ".", exist_ok=True)
    with open(out, "w") as fh:
        fh.write(json.dumps({"k": k, "tree": tree}, separators=(",", ":"), default=int))
    print(f"k={k}: nodes={G.nodes} tags={G.tags} unresolved={G.unresolved} "
          f"time={time.time()-G.t0:.1f}s -> {out} ({os.path.getsize(out)} bytes)", flush=True)


if __name__ == "__main__":
    import threading
    threading.stack_size(1024 * 1024 * 1024)
    t = threading.Thread(target=main)
    t.start()
    t.join()
