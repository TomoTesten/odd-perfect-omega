import Opn.Abundancy

/-!
# Chain lemma

If `p ^ e` is the exact power of `p` in `N` (i.e. `e = N.factorization p`), then
`σ(p^e) ∣ σ(N)`; for perfect `N` every odd prime factor of `σ(p^e)` divides `N`.
This is the `CHAIN` rule of the certificate.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Opn

theorem sigma_ordProj_dvd {N p : ℕ} (hp : p.Prime) (hN : N ≠ 0) :
    σ 1 (p ^ N.factorization p) ∣ σ 1 N := by
  have hcop : (p ^ N.factorization p).Coprime (ordCompl[p] N) :=
    (Nat.coprime_ordCompl hp hN).pow_left _
  conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N p]
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
  exact dvd_mul_right _ _

/-- CHAIN: an odd prime dividing `σ(p^e)` (exact power) divides the perfect number `N`. -/
theorem prime_dvd_of_dvd_sigma_ordProj {N p q : ℕ} (hN : N.Perfect) (hp : p.Prime)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ σ 1 (p ^ N.factorization p)) : q ∣ N := by
  have hN0 : N ≠ 0 := hN.2.ne'
  have h2 : σ 1 N = 2 * N := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).1 hN
  have : q ∣ 2 * N := h2 ▸ dvd_trans hdvd (sigma_ordProj_dvd hp hN0)
  rcases (Nat.Prime.dvd_mul hq).1 this with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h) hq2
  · exact h

end Opn
