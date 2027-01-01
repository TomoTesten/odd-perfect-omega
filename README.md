# Odd perfect numbers: kernel-checked lower bounds on ω(N)

A Lean 4 / Mathlib proof that **every odd perfect number has at least eight distinct prime factors**:

```lean
theorem Opn.odd_perfect_omega_ge_eight (N : ℕ) (ho : Odd N) (hp : N.Perfect) :
    8 ≤ N.primeFactors.card
```

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. The proof has no
`sorry` and no `native_decide`. Every certificate is evaluated by the Lean kernel
(`decide +kernel`).

The bound is classical. ω ≥ 8 is due to Chein (1979) and Hagis (1980); Nielsen proved ω ≥ 9 (2007)
and ω ≥ 10 (2015). To our knowledge this is the first unconditional formal proof of ω ≥ 8. The
repository is about the method: **one** soundness theorem for a uniform checker. A bound
ω ≥ k + 1 then needs only a certificate for k, with no new Lean proof.

## How it works

| Part | File | Role |
|---|---|---|
| Semantics `Sat k st N` (what a search state means) | `lean/Opn/Semantics.lean` | definitions: read these |
| Certificate format and the checker `check k T st c` | `lean/Opn/Checker.lean` | covered by `check_sound` |
| Soundness `check_sound` | `lean/Opn/Sound*.lean`, `VrRule`, `VruRule`, `ScanRule`, `XscanRule`, `Lte`, `Valuation`, `Nonfer`, `NonferRule`, `TwoWit`, `WinRule` | proved |
| Certificates k = 0..6 (k = 6: 7,662 nodes) | `lean/Opn/CertsV/K*/` | evaluated by the kernel |
| Certificate k = 7 (1,001,948 nodes in 155 tasks) | `lean/Opn/CertsK7/T*.lean`, `A*.lean` | evaluated by the kernel |
| Certificate k = 7, smaller (455,471 nodes in 74 tasks; extended VR, SKIPFIX off) | `lean/Opn/CertsK7V/` | evaluated by the kernel |
| Certificate k = 7, smallest (62,334 nodes in 45 tasks; VRN, levels, WIN) | `lean/Opn/CertsK7X/` | evaluated by the kernel |
| Final theorems | `lean/Opn/OmegaV.lean` (ω ≥ 7), `lean/Opn/OmegaEight.lean`, `lean/Opn/OmegaEightV.lean` and `lean/Opn/OmegaEightX.lean` (ω ≥ 8, three certificates) | |
| Generator, Python mirror checker, Lean emitters | `generator/` | untrusted |

The rules of the checker:

| Rule | Idea | Status |
|---|---|---|
| LOW, UP, UPW, JUMP | abundancy bounds | classical |
| SPLIT, TYP, FIX (OK, BAD, OVER), LAST, EXACT | branching on the next prime, the Euler type and the exponent; factor chains | classical |
| VR | p-adic count for a Fermat prime r ∈ {3, 5, 17, 257, 65537}; an open special prime π ≡ −1 (mod r) counts v_r(π+1) + m | Nielsen 2007, Prop. 7; formalized here |
| VRU | the same count with the special prime unlisted forces π ≡ −1 (mod 2r^t) | Nielsen 2007, Prop. 7; formalized here |
| EXPB | p^a ≤ 2·C_p·(a+1) by lifting the exponent, once the prime set is known | classical argument, kernel-checked form new |
| SCAN | closes every candidate in [q0, b] for two unknown primes by cross-multiplication | interval closure is also in adamrsophie (`ival_sound`); our test is different |
| XSCAN | one unknown prime: EXPB bounds its exponent and every small exponent leaves an unlisted factor of σ(q^a); no primality certificates | new |
| VRN | p-adic count for a non-Fermat listed prime r: the kernel tests x^H ≡ 1 (mod r), H the odd part of r − 1 (doubled unless the exponent is even); a forced class mod r^n gives a large unlisted prime for UPW | Nielsen 2007, Prop. 14 (non-Fermat half); formalized here |
| levels, two witnesses | level i of v_r(σ(x^E)) needs a prime ≡ 1 (mod r^(i+1)); for x ≢ 1 (mod r) each level gives two such primes | new, elementary (no Zsigmondy) |
| WIN | every candidate q in [q0, b] for the smallest unknown prime closes at once (LOW, UP, VR or VRU, witnesses computed in the kernel), for both possible types | new |
| HOLE | the state is closed by another task's theorem | engineering |

Generator heuristics: exponent ladders (LADDER, LADDER2), unbounded windows (UNB), SKIPFIX and CAP.
These affect only the size of the certificate.

## Building

You need [elan](https://github.com/leanprover/elan). The Lean version is pinned in
`lean/lean-toolchain`.

```bash
cd lean
lake exe cache get                                   # Mathlib build cache
lake build Opn                                       # checker + soundness
lake build Opn.OmegaV                                # ω ≥ 7 (K0..K6), under a minute
LEAN_NUM_THREADS=2 lake build Opn.OmegaEight         # ω ≥ 8 (K7, 1,001,948 nodes)
LEAN_NUM_THREADS=2 lake build Opn.OmegaEightV        # ω ≥ 8 (K7V, 455,471 nodes; ~47 min)
LEAN_NUM_THREADS=2 lake build Opn.OmegaEightX        # ω ≥ 8 (K7X, 62,334 nodes; ~10 min)
```

Measured on a 12-core desktop with 31 GB RAM: a clean build of everything up to `Opn.OmegaEight` took 1 h 42 min wall time with two Lean
processes, 3.2 CPU-hours of kernel time in the chunk files, and at most 7.0 GB per process. We ran it
under `systemd-run --user --scope -p MemoryMax=20G -p MemorySwapMax=0 nice -n 19`. `lake` has no `-j`
option; `LEAN_NUM_THREADS` limits the number of parallel jobs.

## Regenerating the k = 7 certificate

The generator needs Python ≥ 3.11 with `sympy`, `python-flint` and `gmpy2`.

```bash
cd generator
export CAPX=14 HARDX=40 EXPB=1 LADDER=50 LADDERX=40 UPMODE=primes SKIPFIX=10 V3=1 \
       SCAN=100000 VRU=1 UNB=1 QUICKOVER=1 XSCAN=100000 LADDER2=10000
python3 certpipe.py 7 8 20000 pipe7 2           # 155 tasks, each re-checked by certcheck (~4 min, 8 workers)
IW=100 python3 certpipe2lean.py pipe7 CertsK7 800   # 310 Lean files (~2 min)
```

The smaller certificate `CertsK7V` (455,471 nodes, 74 tasks) uses the same settings with
`SKIPFIX=` (off) and `VRPI=1` (open special prime in VR), written with
`IW=100 python3 certpipe2lean.py pipe7v CertsK7V 800`. The smallest certificate `CertsK7X` (62,334 nodes, 45 tasks, ~2 min with 2 workers) needs the
current generator and the settings of `settings_k7.txt`, which lists all three commands.

`certpipe.py K WORKERS BUDGET OUT MEM_GB` cuts the search into tasks of at most BUDGET nodes. A
subtree beyond the budget becomes a `.hole` leaf and a new task. `certpipe2lean.py` cuts chunks by
kernel weight (1 per node, plus 1 per IW integers of a SCAN or XSCAN range), because kernel memory
grows with the arithmetic in one declaration.

`./build_all.sh` runs the whole build, with both ω ≥ 8 proofs and the axiom checks.

## Limits of the classical method

`paper/opn_omega.tex`, Section "Limits", proves that every certificate built only from
abundancy-local rules has at least LB(k) nodes: LB(5) = 117, LB(6) = 18,212,
LB(7) = 610,948,396, LB(8) > 2.1·10^16. Our k = 7 certificate has 1,001,948 nodes. Counting every
SCAN/XSCAN candidate as a node gives 6,690,860, still more than 90 times below LB(7).

For k = 8 (ω ≥ 9) a 4-hour run of the generator (smaller-certificate settings, 8 cores) reached
3.47·10^8 nodes and was far from finished. With the newer rules a count reached 1.5·10^8 nodes in
about 15 hours, and its frontier was still growing. 92% of the frontier is the Fermat configuration
3, 5, 17, 257 with a fifth prime just above 65537. The number of choices for the sixth prime there is
estimated at about 4·10^8. Closing it needs a second large unknown prime (Nielsen 2007, Props. 10
and 21), and that argument relies on Wieferich-prime searches (paper, Discussion).

## Related work

[adamrsophie/OddPerfectNumber](https://github.com/adamrsophie/OddPerfectNumber) formalizes ω ≥ 7
unconditionally, and ω ≥ 8 and more under extra hypotheses (3 ∤ N, or equal non-special exponents),
together with many other results. The two developments use different checkers and certificates.

## License

Apache-2.0. Author: Tomo Testen (independent researcher). The code and the draft were developed with
the help of AI assistants. Every mathematical claim is checked by the Lean kernel.
