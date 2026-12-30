import Opn.Euler

/-!
# Product formula and the LOW / UP bounds

* `abund_eq_prod`: `abund N = ∏_{p ∣ N} abund (p ^ v_p(N))`.
* `prod_le_abund`: for any set `S` of prime factors, `∏_{p∈S} abund(p^{v_p}) ≤ abund N`
  (every factor is `≥ 1`).  This is the LOW rule.
* `abund_lt_prod`: if `S ⊆ primeFactors` misses at least one prime factor,
  `abund N < ∏_{p ∈ S} abund(p^{v_p}) * ∏_{p ∈ rest} p/(p-1)`.  This is the UP rule.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Opn

theorem one_le_abund_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : 1 ≤ abund (p ^ e) := by
  rw [abund_prime_pow hp, sum_range_succ']
  simp only [pow_zero]
  have : 0 ≤ ∑ j ∈ range e, ((p : ℚ)⁻¹) ^ (j + 1) := sum_nonneg fun _ _ => by positivity
  linarith

theorem abund_eq_prod {N : ℕ} (hN : N ≠ 0) :
    abund N = ∏ p ∈ N.primeFactors, abund (p ^ N.factorization p) := by
  have h1 : (σ 1 N : ℚ) = ∏ p ∈ N.primeFactors, (σ 1 (p ^ N.factorization p) : ℚ) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (σ 1) hN]
    simp [Finsupp.prod]
  have h2 : (N : ℚ) = ∏ p ∈ N.primeFactors, ((p ^ N.factorization p : ℕ) : ℚ) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN]
    simp [Finsupp.prod]
  unfold abund
  rw [h1, h2, ← prod_div_distrib]

/-- LOW: a partial product of the local abundancies is a lower bound. -/
theorem prod_le_abund {N : ℕ} (hN : N ≠ 0) {S : Finset ℕ} (hS : S ⊆ N.primeFactors) :
    ∏ p ∈ S, abund (p ^ N.factorization p) ≤ abund N := by
  rw [abund_eq_prod hN, ← prod_sdiff hS]
  have hge : ∀ p ∈ N.primeFactors, 1 ≤ abund (p ^ N.factorization p) := fun p hp =>
    one_le_abund_prime_pow (Nat.prime_of_mem_primeFactors hp) _
  have h1 : 1 ≤ ∏ p ∈ N.primeFactors \ S, abund (p ^ N.factorization p) :=
    one_le_prod₀ fun p hp => hge p (mem_sdiff.1 hp).1
  have h0 : 0 ≤ ∏ p ∈ S, abund (p ^ N.factorization p) :=
    prod_nonneg fun p hp => le_trans zero_le_one (hge p (hS hp))
  nlinarith

/-- Strict product inequality over `ℚ` for positive factors. -/
theorem prod_lt_prod_pos {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℚ}
    (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) (hs : s.Nonempty) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs (by simp)
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have ha0 := hf a (mem_insert_self a s)
    have hag := hfg a (mem_insert_self a s)
    have hf' : ∀ i ∈ s, 0 < f i := fun i hi => hf i (mem_insert_of_mem hi)
    have hfg' : ∀ i ∈ s, f i < g i := fun i hi => hfg i (mem_insert_of_mem hi)
    have hP : 0 < ∏ i ∈ s, f i := prod_pos hf'
    rcases s.eq_empty_or_nonempty with h | h
    · subst h; simpa using hag
    · have := ih hf' hfg' h
      nlinarith

/-- UP: replacing the unknown local factors by `p/(p-1)` gives a strict upper bound
(as soon as at least one prime factor is unknown). -/
theorem abund_lt_prod {N : ℕ} (hN : N ≠ 0) {S : Finset ℕ} (hS : S ⊆ N.primeFactors)
    (hne : (N.primeFactors \ S).Nonempty) :
    abund N < (∏ p ∈ S, abund (p ^ N.factorization p)) *
      ∏ p ∈ N.primeFactors \ S, ((p : ℚ) / (p - 1)) := by
  rw [abund_eq_prod hN, ← prod_sdiff hS, mul_comm]
  have hge : ∀ p ∈ N.primeFactors, 1 ≤ abund (p ^ N.factorization p) := fun p hp =>
    one_le_abund_prime_pow (Nat.prime_of_mem_primeFactors hp) _
  have h0 : 0 < ∏ p ∈ S, abund (p ^ N.factorization p) :=
    prod_pos fun p hp => lt_of_lt_of_le zero_lt_one (hge p (hS hp))
  apply mul_lt_mul_of_pos_left _ h0
  apply prod_lt_prod_pos
  · intro p hp; exact lt_of_lt_of_le zero_lt_one (hge p (mem_sdiff.1 hp).1)
  · intro p hp
    exact abund_prime_pow_lt (Nat.prime_of_mem_primeFactors (mem_sdiff.1 hp).1) _
  · exact hne

end Opn
