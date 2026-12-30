import Mathlib

/-!
# Abundancy index

`abund n = σ(n) / n` as a rational number, with the basic facts used by the certificate checker:
* multiplicativity on coprime arguments,
* the closed form `abund (p ^ e) = ∑_{j ≤ e} p⁻ʲ`,
* strict monotonicity in the exponent,
* the bound `abund (p ^ e) < p / (p - 1)`,
* `abund N = 2` for a perfect number.
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace Opn

/-- The abundancy index `σ(n)/n`. -/
noncomputable def abund (n : ℕ) : ℚ := (σ 1 n : ℚ) / n

theorem abund_mul {a b : ℕ} (h : a.Coprime b) : abund (a * b) = abund a * abund b := by
  unfold abund
  rw [isMultiplicative_sigma.map_mul_of_coprime h]
  push_cast
  rw [div_mul_div_comm]

theorem abund_one : abund 1 = 1 := by simp [abund]

theorem sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ (e + 1)) = p * σ 1 (p ^ e) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, sum_range_succ', mul_sum]
  simp [pow_succ, mul_comm]

/-- Closed form: `abund (p ^ e) = ∑_{j=0}^{e} (1/p)^j`. -/
theorem abund_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abund (p ^ e) = ∑ j ∈ range (e + 1), ((p : ℚ)⁻¹) ^ j := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  induction e with
  | zero => simp [abund]
  | succ e ih =>
    rw [sum_range_succ, ← ih]
    unfold abund
    rw [sigma_prime_pow_succ hp, inv_pow]
    push_cast
    field_simp
    ring

theorem abund_prime_pow_lt_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abund (p ^ e) < abund (p ^ (e + 1)) := by
  rw [abund_prime_pow hp, abund_prime_pow hp, sum_range_succ (n := e + 1)]
  have : (0 : ℚ) < (p : ℚ)⁻¹ := by
    have := hp.pos
    positivity
  linarith [pow_pos this (e + 1)]

theorem abund_prime_pow_strictMono {p : ℕ} (hp : p.Prime) : StrictMono fun e => abund (p ^ e) :=
  strictMono_nat_of_lt_succ (abund_prime_pow_lt_succ hp)

theorem abund_prime_pow_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    abund (p ^ e) < (p : ℚ) / (p - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  set x : ℚ := (p : ℚ)⁻¹ with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := inv_lt_one_of_one_lt₀ hp1
  rw [abund_prime_pow hp, geom_sum_eq hx1.ne]
  have hxn : 0 < x ^ (e + 1) := pow_pos hx0 _
  have h1x : 0 < 1 - x := by linarith
  have key : (p : ℚ) / (p - 1) = 1 / (1 - x) := by
    rw [hx]; field_simp
  have key2 : (x ^ (e + 1) - 1) / (x - 1) = (1 - x ^ (e + 1)) / (1 - x) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [key, key2]
  exact (div_lt_div_iff_of_pos_right h1x).2 (by linarith)

/-- A perfect number has abundancy exactly 2. -/
theorem abund_of_perfect {N : ℕ} (h : N.Perfect) : abund N = 2 := by
  have hpos := h.2
  have := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).1 h
  unfold abund
  rw [sigma_one_apply, this]
  have : (N : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast
  field_simp

end Opn
