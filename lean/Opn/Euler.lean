import Opn.Chain

/-!
# Euler's form of an odd perfect number

If `N` is odd and perfect, there is exactly one prime `p` with odd exponent; moreover
`p ≡ 1 (mod 4)` and `v_p(N) ≡ 1 (mod 4)`, and every other exponent is even.
This is the `EULER` rule of the certificate.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Opn

theorem sigma_pp_mod_two {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1) (e : ℕ) :
    σ 1 (p ^ e) % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sigma_prime_pow_succ hp]
    have h := Nat.mul_mod p (σ 1 (p ^ e)) 2
    rw [hodd, one_mul, Nat.mod_mod] at h
    omega

theorem sigma_pp_mod_four_one {p : ℕ} (hp : p.Prime) (h1 : p % 4 = 1) (e : ℕ) :
    σ 1 (p ^ e) % 4 = (e + 1) % 4 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sigma_prime_pow_succ hp]
    have h := Nat.mul_mod p (σ 1 (p ^ e)) 4
    rw [h1, one_mul, Nat.mod_mod] at h
    omega

theorem sigma_pp_mod_four_three {p : ℕ} (hp : p.Prime) (h3 : p % 4 = 3) (e : ℕ) :
    σ 1 (p ^ e) % 4 = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sigma_prime_pow_succ hp]
    have h := Nat.mul_mod p (σ 1 (p ^ e)) 4
    rw [h3] at h
    split_ifs at ih ⊢ <;> omega

theorem euler_form {N : ℕ} (hoddN : Odd N) (hN : N.Perfect) :
    ∃ p, p.Prime ∧ p ∣ N ∧ p % 4 = 1 ∧ N.factorization p % 4 = 1 ∧
      ∀ q, q ≠ p → Even (N.factorization q) := by
  have hN0 : N ≠ 0 := hN.2.ne'
  have hσ : σ 1 N = 2 * N := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).1 hN
  set f : ℕ → ℕ := fun p => σ 1 (p ^ N.factorization p) with hf
  have hprod : σ 1 N = ∏ p ∈ N.primeFactors, f p := by
    rw [isMultiplicative_sigma.multiplicative_factorization (σ 1) hN0]
    simp [Finsupp.prod, hf]
  have hne : ∀ p ∈ N.primeFactors, f p ≠ 0 := fun p hp =>
    (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'
  have h2N : ¬ 2 ∣ N := by
    rintro ⟨k, rfl⟩; exact (Nat.not_even_iff_odd.2 hoddN) (even_two_mul k)
  have hv : (σ 1 N).factorization 2 = 1 := by
    rw [hσ, Nat.factorization_mul two_ne_zero hN0, add_apply,
      Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd h2N]
  have hsum : ∑ p ∈ N.primeFactors, (f p).factorization 2 = 1 := by
    rw [← hv, hprod, Nat.factorization_prod hne, sum_apply]
  -- parity facts for each prime factor
  have hpodd : ∀ p ∈ N.primeFactors, p % 2 = 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rcases hpp.eq_two_or_odd with h | h
    · exact absurd (h ▸ Nat.dvd_of_mem_primeFactors hp) h2N
    · exact h
  have hzero : ∀ p ∈ N.primeFactors, (f p).factorization 2 = 0 → Even (N.factorization p) := by
    intro p hp h0
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hnd : ¬ 2 ∣ f p := by
      intro hd
      have := (Nat.Prime.pow_dvd_iff_le_factorization (k := 1) Nat.prime_two (hne p hp)).1
        (by simpa using hd)
      omega
    have := sigma_pp_mod_two hpp (hpodd p hp) (N.factorization p)
    change ¬ 2 ∣ σ 1 (p ^ N.factorization p) at hnd
    rw [Nat.even_iff]
    omega
  -- some prime carries the factor 2
  obtain ⟨p, hpS, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  have hp1 : (f p).factorization 2 = 1 := by
    have := Finset.single_le_sum (f := fun p => (f p).factorization 2) (fun _ _ => Nat.zero_le _)
      hpS
    simp only [hsum] at this
    omega
  have hpp := Nat.prime_of_mem_primeFactors hpS
  -- `f p ≡ 2 (mod 4)`
  have hdiv2 : 2 ∣ f p := by
    have := (Nat.Prime.pow_dvd_iff_le_factorization (k := 1) Nat.prime_two (hne p hpS)).2
      (by omega)
    simpa using this
  have hndiv4 : ¬ 4 ∣ f p := by
    intro h4
    have := (Nat.Prime.pow_dvd_iff_le_factorization (k := 2) Nat.prime_two (hne p hpS)).1
      (by simpa using h4)
    omega
  have hmod4 : f p % 4 = 2 := by omega
  refine ⟨p, hpp, Nat.dvd_of_mem_primeFactors hpS, ?_, ?_, ?_⟩
  · have := hpodd p hpS
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
    · exact h
    · have := sigma_pp_mod_four_three hpp h (N.factorization p)
      simp only [hf] at hmod4
      split_ifs at this <;> omega
  · have := hpodd p hpS
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
    · have := sigma_pp_mod_four_one hpp h (N.factorization p)
      simp only [hf] at hmod4
      omega
    · have := sigma_pp_mod_four_three hpp h (N.factorization p)
      simp only [hf] at hmod4
      split_ifs at this <;> omega
  · intro q hqp
    by_cases hq : q ∈ N.primeFactors
    · apply hzero q hq
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun p => (f p).factorization 2) (s := {p, q}) (t := N.primeFactors)
        (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (Ne.symm hqp), hsum, hp1] at hle
      omega
    · rw [Finsupp.notMem_support_iff.1 (by simpa using hq)]
      exact ⟨0, rfl⟩
end Opn
