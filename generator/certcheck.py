#!/usr/bin/env python3
"""Reference checker: a line-by-line mirror of lean/Opn/Checker.lean (Nat semantics).

State: (K, A, q0) with K a tuple of entries (p, fixd, e, t).
check(k, st, tree, T, on_node) returns True/False; `on_node(st, tree)` is called on every node
(used by cert2lean.py to learn the state at chunk roots).
Usage: certcheck.py K   -- independent re-check of certs/k{K}.json
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
from math import gcd

sys.setrecursionlimit(1_000_000)


def nat_sub(a, b):
    return a - b if a >= b else 0


def log2(n):
    return n.bit_length() - 1 if n > 0 else 0


def pow_mod(b, e, m):
    return pow(b, e, m)


def no_small_div(f, n, d):
    while True:
        if f == 0:
            return False
        if n < d * d:
            return True
        if n % d == 0:
            return False
        f -= 1
        d += 1


def strip_all(f, n, r):
    while f > 0 and 1 < r and n % r == 0 and 0 < n:
        n //= r
        f -= 1
    return n


def strip_fuel(n):
    return log2(n) + 1


def check_p(q, c):
    if c[0] == "SMALL":
        return 2 <= q < 2 ** 20 and no_small_div(1024, q, 2)
    a, fs = c[1], c[2]
    if not (2 <= q and pow_mod(a, q - 1, q) == 1):
        return False
    m = q - 1
    for r, cr in fs:
        if not (check_p(r, cr) and (q - 1) % r == 0 and pow_mod(a, (q - 1) // r, q) != 1):
            return False
        m = strip_all(strip_fuel(m), m, r)
    return m == 1


def sig(p, e):
    return nat_sub(p ** (e + 1), 1) // nat_sub(p, 1) if p > 1 else 0


def special_used(K):
    return any(x[3] == 1 for x in K)


def listed(K, q):
    return any(x[0] == q for x in K)


def has_open(K):
    return any(not x[1] for x in K)


def emin_eff(su, x):
    p, fixd, e, t = x
    if fixd:
        return e
    if t == 1:
        return e + (17 - e % 4) % 4
    if t == 2 or p % 4 == 3 or su:
        return 2 if e < 2 else e + e % 2
    return 1 if e < 1 else e


def low_b(K):
    su = special_used(K)
    a, b = 1, 1
    for x in K:
        m = emin_eff(su, x)
        a, b = a * sig(x[0], m), b * x[0] ** m
    return a, b


def up_b(K, q0, u):
    a, b = 1, 1
    for x in K:
        if x[1]:
            a, b = a * sig(x[0], x[2]), b * x[0] ** x[2]
        else:
            a, b = a * x[0], b * nat_sub(x[0], 1)
    return a * q0 ** u, b * nat_sub(q0, 1) ** u


def set_entry(K, x):
    return tuple(x if y[0] == x[0] else y for y in K)


def find_entry(K, p):
    for y in K:
        if y[0] == p:
            return y
    return None


def odd_part(n):
    return strip_all(strip_fuel(n), n, 2)


def strip_listed(K, n):
    for x in K:
        n = strip_all(strip_fuel(n), n, x[0])
    return n


def strip_gcd(f, m, a):
    while f > 0:
        g = gcd(m, a)
        if 1 < g and 0 < m:
            m //= g
            f -= 1
        else:
            break
    return m


def strip_anon(A, n):
    for a in A:
        n = strip_gcd(strip_fuel(n), n, a)
    return n


def process_news(q0, news, m):
    for q, c in news:
        if check_p(q, c) and q0 <= q and m % q == 0:
            m = strip_all(strip_fuel(m), m, q)
        else:
            return None
    return m


def drop_div(A, qs):
    return tuple(a for a in A if all(a % q != 0 for q in qs))


def anon_ok(K, A, rem, anon):
    return anon == 0 or (1 < anon and rem % anon == 0 and all(anon % x[0] != 0 for x in K)
                         and all(gcd(a, anon) == 1 for a in A))


def chain_state(st, x, e, news, anon):
    K, A, q0 = st
    K1 = set_entry(K, (x[0], True, e, 1 if x[3] == 1 else 0))
    s = strip_anon(A, strip_listed(K1, odd_part(sig(x[0], e))))
    rem = process_news(q0, news, s)
    if rem is None:
        return None
    K2 = K1 + tuple((q, False, 1, 0) for q, _ in news)
    A1 = drop_div(A, [q for q, _ in news])
    if anon_ok(K2, A1, rem, anon):
        return (K2, A1 if anon == 0 else A1 + (anon,), q0)
    return None


def fix_admissible(K, x, e):
    su = special_used(K)
    return (not x[1]) and e == emin_eff(su, x) and (x[3] in (1, 2) or x[0] % 4 == 3 or su)


def step_of(x):
    return 4 if x[3] == 1 else 2


def gap_ok(K, n, ws, q):
    for w in ws:
        if w == 0:
            if not listed(K, n):
                return False
        elif not (1 < w < n and n % w == 0):
            return False
        n += 1
    return n == q


def last_ok(k, st, w):
    K, A, q0 = st
    L = low_b(K)
    su = special_used(K)
    g = gcd(2 * L[1], L[0])
    num, den = 2 * L[1] // g, L[0] // g
    if not (len(K) + 1 == k and not A and not has_open(K) and 0 < L[0]):
        return False
    if w[0] == "one":
        return den == 1
    if w[0] == "np":
        d1, d2 = w[1], w[2]
        return 1 < d1 and 1 < d2 and gcd(d1, d2) == 1 and den % d1 == 0 and den % d2 == 0
    q, f, c = w[1], w[2], w[3]
    return (check_p(q, c) and 1 <= f and q ** f == den and
            (sig(q, f) != num or listed(K, q) or q < q0 or
             not ((f % 2 == 1 and not su and q % 4 == 1 and f % 4 == 1) or (f % 2 == 0 and su))))


def check(k, st, t, T=(), on_node=None):
    if on_node:
        on_node(st, t)
    K, A, q0 = st
    tag = t[0]
    if tag == "LOW":
        L = low_b(K)
        return len(K) + len(A) <= k and (2 * L[1] < L[0] or
                                         (L[0] == 2 * L[1] and (len(K) + len(A) < k or len(A) > 0)))
    if tag == "UP":
        U = up_b(K, q0, nat_sub(k, len(K)))
        return len(K) + len(A) <= k and 2 <= q0 and U[0] < 2 * U[1]
    if tag == "EXACT":
        L = low_b(K)
        return len(K) == k and not A and not has_open(K) and not (L[0] == 2 * L[1] and special_used(K))
    if tag == "LAST":
        return last_ok(k, st, t[1])
    if tag == "JUMP":
        J = t[1]
        L = low_b(K)
        return q0 < J and L[0] < 2 * L[1] and (J - 1) * (2 * L[1] - L[0]) < L[0] and \
            check(k, (K, A, J), t[2], T, on_node)
    if tag == "SPLIT":
        q, pc, gapw, ci, co = t[1:]
        return (check_p(q, pc) and gap_ok(K, q0, gapw, q) and not listed(K, q) and
                check(k, (K + ((q, False, 1, 0),), drop_div(A, [q]), q + 1), ci, T, on_node) and
                check(k, (K, A, q + 1), co, T, on_node))
    if tag == "TYP":
        p = t[1]
        x = find_entry(K, p)
        if x is None:
            return False
        return ((not x[1]) and x[3] == 0 and p % 4 == 1 and not special_used(K) and
                check(k, (set_entry(K, (p, False, x[2], 1)), A, q0), t[2], T, on_node) and
                check(k, (set_entry(K, (p, False, x[2], 2)), A, q0), t[3], T, on_node))
    if tag == "FIX":
        p, e, ch, fc, rc = t[1:]
        x = find_entry(K, p)
        if x is None or not fix_admissible(K, x, e):
            return False
        if not check(k, (set_entry(K, (p, False, e + step_of(x), x[3])), A, q0), rc, T, on_node):
            return False
        if ch[0] == "OK":
            st2 = chain_state(st, x, e, ch[1], ch[2])
            return st2 is not None and len(st2[0]) + len(st2[1]) <= k and check(k, st2, fc, T, on_node)
        if ch[0] == "BAD":
            q, c = ch[1], ch[2]
            return (check_p(q, c) and q < q0 and not listed(K, q) and q != x[0] and q % 2 == 1
                    and sig(p, e) % q == 0)
        st2 = chain_state(st, x, e, ch[1], ch[2])
        return st2 is not None and k < len(st2[0]) + len(st2[1])
    if tag == "HOLE":
        return st in T
    return False


ROOT = ((), (), 3)

if __name__ == "__main__":
    k = int(sys.argv[1])
    d = json.load(open(os.path.join(HERE, "certs", f"k{k}.json")))
    cnt = [0]
    ok = check(k, ROOT, d["tree"], on_node=lambda s, t: cnt.__setitem__(0, cnt[0] + 1))
    print(f"k={k}: reference check {'PASSED' if ok else 'FAILED'} ({cnt[0]} nodes)")
