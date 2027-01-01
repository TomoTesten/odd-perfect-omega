import Mathlib
import Opn.Chain

/-!
# A lifting-the-exponent bound used by the EXPB rule

For an odd prime `r` not dividing `p`, and any `n ≠ 0`:
`v_r(p^n - 1) ≤ v_r(p^(r-1) - 1) + v_r(n)`.
No multiplicative order is needed: `p^n - 1 ∣ (p^(r-1))^n - 1`, and LTE applies to the base `p^(r-1)`.
-/

namespace Opn.Lte

theorem fermat_dvd {r p : ℕ} (hr : r.Prime) (hrp : ¬ r ∣ p) : r ∣ p ^ (r - 1) - 1 := by
  have h := Nat.ModEq.pow_totient (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hr).2 hrp))
  rw [Nat.totient_prime hr] at h
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hrp)))).1 h.symm

theorem vr_pow_sub_one_le {r p n : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrp : ¬ r ∣ p) (hp : 1 < p)
    (hn : n ≠ 0) :
    (p ^ n - 1).factorization r ≤ (p ^ (r - 1) - 1).factorization r + n.factorization r := by
  have hr1 : 1 < r - 1 + 1 := by have := hr.two_le; omega
  have hx : 1 < p ^ (r - 1) := Nat.one_lt_pow (by have := hr.two_le; omega) hp
  -- p^n - 1 divides (p^(r-1))^n - 1
  have hdvd : p ^ n - 1 ∣ (p ^ (r - 1)) ^ n - 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ n) 1 (r - 1)
  have hne : (p ^ (r - 1)) ^ n - 1 ≠ 0 := by
    have : 1 < (p ^ (r - 1)) ^ n := Nat.one_lt_pow hn hx
    omega
  have hle := (Nat.factorization_le_iff_dvd (by
    have : 1 < p ^ n := Nat.one_lt_pow hn hp
    omega) hne).2 hdvd r
  refine hle.trans (le_of_eq ?_)
  -- LTE for the base p^(r-1)
  have : Fact r.Prime := ⟨hr⟩
  have hodd : Odd r := hr.odd_of_ne_two hr2
  have hxr : ¬ r ∣ p ^ (r - 1) := fun h => hrp (hr.dvd_of_dvd_pow h)
  have h := Nat.multiplicity_pow_sub_pow (x := p ^ (r - 1)) (y := 1) hodd hx
    (fermat_dvd hr hrp) hxr hn
  simp only [one_pow] at h
  rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr, Nat.factorization_def _ hr]
  exact h

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- `C_p := ∏_{r ∈ S \ {p}} r ^ v_r(p^(r-1) - 1)`. -/
def cP (S : Finset ℕ) (p : ℕ) : ℕ := ∏ r ∈ S.erase p, r ^ (p ^ (r - 1) - 1).factorization r

theorem le_sigma_pp {p a : ℕ} (hp : p.Prime) : p ^ a ≤ σ 1 (p ^ a) := by
  rw [sigma_one_apply_prime_pow hp]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_self a))

theorem sigma_pp_dvd {p a : ℕ} (hp : p.Prime) : σ 1 (p ^ a) ∣ p ^ (a + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hp]
  have h := Nat.geomSum_eq hp.two_le (a + 1)
  have hd : p - 1 ∣ p ^ (a + 1) - 1 := by
    simpa [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 (a + 1)
  rw [h]
  exact Nat.div_dvd_of_dvd hd

/-- EXPB bound: for an odd perfect number `N` and `p ∣ N`, with `a = v_p(N)`:
`p ^ a ≤ 2 * C_p * (a + 1)`, `C_p` computed from the prime set of `N` alone. -/
theorem expb_bound {N p : ℕ} (hodd : Odd N) (hN : N.Perfect) (hpN : p ∈ N.primeFactors) :
    p ^ N.factorization p ≤ 2 * cP N.primeFactors p * (N.factorization p + 1) := by
  set a := N.factorization p with ha
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpN
  have hN0 : N ≠ 0 := hN.2.ne'
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hpN))
  have hp1 : 1 < p := hp.one_lt
  set m := σ 1 (p ^ a) with hm
  have hσN : σ 1 N = 2 * N := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).1 hN
  have hm2N : m ∣ 2 * N := hσN ▸ sigma_ordProj_dvd hp hN0
  have hmP : m ∣ p ^ (a + 1) - 1 := sigma_pp_dvd hp
  have hm0 : m ≠ 0 := by
    have := le_sigma_pp (a := a) hp
    have : 0 < p ^ a := pow_pos hp.pos _
    omega
  have hC0 : cP N.primeFactors p ≠ 0 := by
    rw [cP, Finset.prod_ne_zero_iff]
    intro r hr
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).ne_zero
  have hD0 : 2 * cP N.primeFactors p * (a + 1) ≠ 0 := by positivity
  have hPpos : p ^ (a + 1) - 1 ≠ 0 := by
    have : 1 < p ^ (a + 1) := Nat.one_lt_pow (Nat.succ_ne_zero a) hp1
    omega
  have hdvd : m ∣ 2 * cP N.primeFactors p * (a + 1) := by
    refine (Nat.factorization_le_iff_dvd hm0 hD0).1 ?_
    rw [Finsupp.le_def]
    intro q
    rw [Nat.factorization_mul (by positivity) (Nat.succ_ne_zero a),
      Nat.factorization_mul (by norm_num) hC0]
    simp only [FunLike.coe_add, Pi.add_apply]
    by_cases hq : q.Prime
    swap
    · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
    have h2N := (Nat.factorization_le_iff_dvd hm0 (by positivity)).2 hm2N q
    rw [Nat.factorization_mul (by norm_num) hN0] at h2N
    simp only [FunLike.coe_add, Pi.add_apply] at h2N
    by_cases hq2 : q = 2
    · subst hq2
      have : N.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun h => (Nat.not_even_iff_odd.2 hodd)
          (even_iff_two_dvd.2 h))
      rw [this, Nat.Prime.factorization_self Nat.prime_two] at h2N
      have : 1 ≤ (2 : ℕ).factorization 2 := by rw [Nat.Prime.factorization_self Nat.prime_two]
      omega
    have h2q : (2 : ℕ).factorization q = 0 := by
      rw [Nat.Prime.factorization Nat.prime_two]
      simp [Ne.symm hq2]
    by_cases hqN : q ∈ N.primeFactors
    swap
    · have : N.factorization q = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      omega
    by_cases hqp : q = p
    · subst hqp
      have : m.factorization q = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro h
        have h1 := dvd_trans h hmP
        have h2 : q ∣ q ^ (a + 1) := dvd_pow_self q (Nat.succ_ne_zero a)
        have h3 : q ∣ q ^ (a + 1) - (q ^ (a + 1) - 1) := Nat.dvd_sub h2 h1
        rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hp.pos)] at h3
        exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
      omega
    -- q an odd prime of N other than p
    have hqp' : ¬ q ∣ p := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 h)
    have hmq := (Nat.factorization_le_iff_dvd hm0 hPpos).2 hmP q
    have hlte := vr_pow_sub_one_le (n := a + 1) hq hq2 hqp' hp1 (Nat.succ_ne_zero a)
    have hCq : (p ^ (q - 1) - 1).factorization q ≤ (cP N.primeFactors p).factorization q := by
      rw [← hq.pow_dvd_iff_le_factorization hC0]
      exact Finset.dvd_prod_of_mem (fun r => r ^ (p ^ (r - 1) - 1).factorization r)
        (Finset.mem_erase.2 ⟨hqp, hqN⟩)
    simp only [Nat.succ_eq_add_one] at *
    omega
  exact (le_sigma_pp hp).trans (Nat.le_of_dvd (by positivity) hdvd)

end Opn.Lte
