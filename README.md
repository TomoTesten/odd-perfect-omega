# Odd perfect numbers: kernel-checked lower bounds on ω(N)

A Lean 4 / Mathlib proof that **every odd perfect number has at least seven distinct prime factors**:

```lean
theorem Opn.odd_perfect_omega_ge_seven (N : ℕ) (ho : Odd N) (hp : N.Perfect) :
    7 ≤ N.primeFactors.card
```

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. The proof has no `sorry`
and no `native_decide`. Every certificate is evaluated by the Lean kernel (`decide +kernel`).

The bound itself is classical (Pomerance 1974; ω ≥ 8 is due to Chein 1979 and Hagis 1980, and
ω ≥ 10 to Nielsen 2015). This repository is about the *method*: **one** soundness theorem for a
uniform checker. A bound ω ≥ k + 1 then needs only a certificate, with no new Lean proof.

## How it works

| Part | File | Role |
|---|---|---|
| Semantics `Sat k st N` (what a search state means) | `lean/Opn/Semantics.lean` | definitions: read these |
| Certificate format and the computable checker `check k T st c` | `lean/Opn/Checker.lean` | its correctness is covered by `check_sound` |
| Soundness `check_sound`: an accepted certificate rules out every N in its state | `lean/Opn/Sound*.lean`, `lean/Opn/Helpers.lean` | proved |
| Certificates for k = 0..6 (k = 6: 1,023,826 nodes in 1,167 chunks) | `lean/Opn/Certs/K*/` | evaluated by the kernel |
| Final theorems | `lean/Opn/OmegaSix.lean`, `lean/Opn/OmegaSeven.lean` | |
| Certificate generator, reference checker, Lean emitter | `generator/` | untrusted |

The checker's rules are: lower and upper abundancy bounds (`LOW`, `UP`), complete factorizations (`EXACT`,
`LAST`), skipping primes that would make the abundancy too large (`JUMP`), branching on whether the next prime
divides N (`SPLIT`), on the Euler type of a prime (`TYP`), and on its exponent, with the primes of σ(p^e) added
(`FIX`, factor chains). Primality comes from trial division below 2^20 and from Pratt certificates above it.

The paper is in `paper/opn_omega.tex`.

## Building

You need [elan](https://github.com/leanprover/elan). The Lean version is pinned in `lean/lean-toolchain`.

```bash
cd lean
lake exe cache get          # Mathlib build cache
lake build Opn              # checker + soundness (~1 min)
lake build Opn.OmegaSix     # ω ≥ 6, certificates K0..K5 (~4 min, ~4.5 GB)
./build_all.sh              # everything incl. ω ≥ 7 (K6): ~65 min on 12 cores, ~3.4 GB per process
```

## Regenerating the certificates

The generator needs Python ≥ 3.11 with `sympy`, `python-flint` and `gmpy2`.

```bash
cd generator
python3 certgen.py 6            # -> certs/k6.json  (~18 min)
python3 certcheck.py 6          # independent Python re-check of the tree
python3 cert2lean.py 6 800 4    # -> lean/Opn/Certs/K6/*.lean  (chunks of ≥ 800 nodes, 4 per file)
```

## Related work

[adamrsophie/OddPerfectNumber](https://github.com/adamrsophie/OddPerfectNumber) independently formalizes
ω ≥ 7, together with many conditional results. The two developments use different checkers and certificates.

## License

Apache-2.0. Author: Tomo Testen (independent researcher). The code and the draft were developed with
the help of AI assistants. Every mathematical claim is checked by the Lean kernel.
