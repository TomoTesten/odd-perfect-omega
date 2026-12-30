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

sys.setrecursionlimit(1_000_000)
TWO = F(2)
CAP = 10 ** 40            # exponent branching stops (tail) once p^e >= CAP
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
        U *= F(q0, q0 - 1) ** u
    return L, U, r, su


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
            self.tag('UP'); return ["UP"]
        if r == 0 and not opens and not A:
            self.tag('EXACT')
            if L == TWO and su:
                raise RuntimeError(f"SOLUTION?! {K}")
            return ["EXACT"]
        if r == 1 and not opens and not A:
            self.tag('LAST')
            return ["LAST", self.last_witness(K, L, q0, su)]
        small = [p for p in opens if p ** emin_eff(p, K[p], su) < CAP]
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
        q = q0
        gapw = []
        while True:
            if q in K:
                gapw.append(0)
            elif q > 1 and isprime(q):
                break
            else:
                gapw.append(2 if q % 2 == 0 else min(factorint(q)))
            q += 1
        self.tag('SPLIT')
        Ki = dict(K); Ki[q] = ('open', 1, 0)
        Ai = tuple(c for c in A if c % q != 0)
        return ["SPLIT", q, pcert(q), gapw, self.node(Ki, Ai, q + 1), self.node(K, A, q + 1)]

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
    out = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "certs", f"k{k}.json")
    G = Gen(k)
    tree = G.node({}, (), 3)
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
