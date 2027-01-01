import Mathlib
import Opn.Valuation

/-!
# Valuation bounds for a non-Fermat prime `r` (NONFER)

For an odd prime `r` and a prime `x ≢ 1 (mod r)` with `x^h ≡ 1 (mod r)` and `h ∣ E + 1`,

  `v_r(σ(x^E)) = v_r(x^h - 1) + v_r((E+1)/h)`,

and each level `r^(i+1) ∣ (E+1)/h` gives a prime `q ∣ σ(x^E)` with `ord_q(x^h) = r^(i+1)`; these are
distinct primes `q ≡ 1 (mod r)`, `q ≠ x`.  This generalises `Opn.Val.v_sigma_neg_le` (the case
`h = 2`).  Nielsen (2007), Lemma 13 and Proposition 14, use the same count.
-/

namespace Opn.Val

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- Level count for a base with `x^h ≡ 1 (mod r)`, `x ≢ 1`, `h ∣ E+1`:
`v_r(σ(x^E)) ≤ v_r(x^h - 1) + #{q ∈ S : q ≡ 1 (mod r), q ≠ x}`. -/
theorem v_sigma_ord_le {r x E h : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hx : x.Prime)
    (hx1 : x % r ≠ 1) (hh : 0 < h) (hxh : x ^ h % r = 1) (hhE : h ∣ E + 1) (S : Finset ℕ)
    (hS : ∀ q, q.Prime → q ∣ σ 1 (x ^ E) → q % r = 1 → q ∈ S) :
    (σ 1 (x ^ E)).factorization r ≤ (x ^ h - 1).factorization r +
      (S.filter (fun q => q % r = 1 ∧ q ≠ x)).card := by
  have : Fact r.Prime := ⟨hr⟩
  have hodd : Odd r := hr.odd_of_ne_two hr2
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hx2 : 2 ≤ x := hx.two_le
  obtain ⟨n, hEn⟩ := hhE
  have hn0 : n ≠ 0 := by rintro rfl; simp at hEn
  have hxx : 2 ≤ x ^ h := le_trans hx2 (Nat.le_self_pow (by omega) x)
  have hdvd : r ∣ x ^ h - 1 := by
    have := Nat.mod_add_div (x ^ h) r
    have h1 : x ^ h - 1 = r * (x ^ h / r) := by omega
    exact h1 ▸ dvd_mul_right r _
  have hrx : ¬ r ∣ x ^ h := by
    intro h'; have := Nat.mod_eq_zero_of_dvd h'; omega
  have hL := Nat.multiplicity_pow_sub_pow (x := x ^ h) (y := 1) hodd (by omega)
    (by simpa using hdvd) hrx hn0
  simp only [one_pow] at hL
  have hL' : ((x ^ h) ^ n - 1).factorization r =
      (x ^ h - 1).factorization r + n.factorization r := by
    rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr, Nat.factorization_def _ hr]
    exact hL
  have hpow : (x ^ h) ^ n = x ^ (E + 1) := by rw [← pow_mul, hEn]
  have hx1' : ¬ r ∣ x - 1 := by
    intro h'
    apply hx1
    obtain ⟨c, hc⟩ := h'
    have : x = r * c + 1 := by omega
    rw [this, Nat.mul_add_mod]; exact Nat.one_mod_eq_one.2 (by omega)
  have hv1 : (x - 1).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hx1'
  have hx10 : x - 1 ≠ 0 := by omega
  have hm := sigma_pp_mul (E := E) hx
  have hs0 : σ 1 (x ^ E) ≠ 0 := (sigma_pp_pos hx).ne'
  have hf : (x ^ (E + 1) - 1).factorization r =
      (σ 1 (x ^ E)).factorization r + (x - 1).factorization r := by
    rw [← hm, Nat.factorization_mul hs0 hx10]; rfl
  rw [← hpow] at hf
  have hσ : (σ 1 (x ^ E)).factorization r = (x ^ h - 1).factorization r + n.factorization r := by
    omega
  rw [hσ]
  apply Nat.add_le_add_left
  set j := n.factorization r with hj
  have hrn : r ^ j ∣ n := Nat.ordProj_dvd n r
  have key : ∀ i, i < j → ∃ q, q.Prime ∧ q ∈ S ∧ q % r = 1 ∧ q ≠ x ∧
      orderOf ((x ^ h : ℕ) : ZMod q) = r ^ (i + 1) := by
    intro i hi
    have hy : 2 ≤ (x ^ h) ^ r ^ i :=
      le_trans hxx (Nat.le_self_pow (pow_ne_zero _ hr.ne_zero) _)
    have hyr : (x ^ h) ^ r ^ i % r = 1 := by
      rw [Nat.pow_mod, hxh, one_pow, Nat.one_mod_eq_one.2 (by omega)]
    obtain ⟨q, hq, hqd, hqr⟩ := exists_prime_geom hr hr2 hy hyr
    have : Fact q.Prime := ⟨hq⟩
    have hord := orderOf_eq hr hqr hqd hy
    have hx0 : ((x ^ h : ℕ) : ZMod q) ≠ 0 := by
      intro h0
      have : ((x ^ h : ℕ) : ZMod q) ^ r ^ (i + 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
      rw [h0, zero_pow (pow_ne_zero _ hr.ne_zero)] at this
      exact zero_ne_one this
    have hqm : q % r = 1 := by
      have h1 := ZMod.orderOf_dvd_card_sub_one hx0
      rw [hord] at h1
      have h2 : r ∣ q - 1 := dvd_trans (dvd_pow_self r (Nat.succ_ne_zero i)) h1
      have hq2 := hq.two_le
      obtain ⟨c, hc⟩ := h2
      have : q = r * c + 1 := by omega
      rw [this, Nat.mul_add_mod]; exact Nat.one_mod_eq_one.2 (by omega)
    have hqs : q ∣ σ 1 (x ^ E) := by
      have hxn : ((x ^ h : ℕ) : ZMod q) ^ n = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hord]
        exact dvd_trans (pow_dvd_pow r (by omega)) hrn
      have hxE : (x : ZMod q) ^ (E + 1) = 1 := by
        rw [hEn, pow_mul]; push_cast at hxn; exact hxn
      have h1 : q ∣ x ^ (E + 1) - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hx.pos)]
        push_cast; rw [hxE, sub_self]
      rw [← hm] at h1
      rcases (Nat.Prime.dvd_mul hq).1 h1 with h' | h'
      · exact h'
      · exfalso
        have h1' : (x : ZMod q) = 1 := by
          have := (ZMod.natCast_eq_zero_iff _ q).2 h'
          rw [Nat.cast_sub hx.one_lt.le] at this
          push_cast at this
          exact sub_eq_zero.1 this
        have : ((x ^ h : ℕ) : ZMod q) = 1 := by push_cast; rw [h1', one_pow]
        rw [this, orderOf_one] at hord
        have : 1 < r ^ (i + 1) := Nat.one_lt_pow (Nat.succ_ne_zero i) hr.one_lt
        omega
    have hqx : q ≠ x := by
      rintro rfl
      apply hx0
      push_cast
      rw [ZMod.natCast_self, zero_pow (by omega)]
    exact ⟨q, hq, hS q hq hqs hqm, hqm, hqx, hord⟩
  choose! f hf using key
  have hinj : Set.InjOn f (range j : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (hf a (Finset.mem_range.1 ha)).2.2.2.2
    have hb' := (hf b (Finset.mem_range.1 hb)).2.2.2.2
    rw [hab] at ha'
    rw [ha'] at hb'
    have := Nat.pow_right_injective hr.two_le hb'
    omega
  have hmaps : ∀ a ∈ range j, f a ∈ S.filter (fun q => q % r = 1 ∧ q ≠ x) := by
    intro a ha
    obtain ⟨-, hS', hm', hne, -⟩ := hf a (Finset.mem_range.1 ha)
    exact Finset.mem_filter.2 ⟨hS', hm', hne⟩
  have := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using this

/-- level form of `v_sigma_ord_le`: levels `≥ t` need distinct primes `q ≡ 1 (mod r^(t+1))`. -/
theorem v_sigma_ord_le_lev {r x E h : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hx : x.Prime)
    (hx1 : x % r ≠ 1) (hh : 0 < h) (hxh : x ^ h % r = 1) (hhE : h ∣ E + 1) (S : Finset ℕ) (t : ℕ)
    (hS : ∀ q, q.Prime → q ∣ σ 1 (x ^ E) → q % r = 1 → q ∈ S) :
    (σ 1 (x ^ E)).factorization r ≤ (x ^ h - 1).factorization r +
      (t + (S.filter (fun q => q % r ^ (t + 1) = 1 ∧ q ≠ x)).card) := by
  have : Fact r.Prime := ⟨hr⟩
  have hodd : Odd r := hr.odd_of_ne_two hr2
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hx2 : 2 ≤ x := hx.two_le
  obtain ⟨n, hEn⟩ := hhE
  have hn0 : n ≠ 0 := by rintro rfl; simp at hEn
  have hxx : 2 ≤ x ^ h := le_trans hx2 (Nat.le_self_pow (by omega) x)
  have hdvd : r ∣ x ^ h - 1 := by
    have := Nat.mod_add_div (x ^ h) r
    have h1 : x ^ h - 1 = r * (x ^ h / r) := by omega
    exact h1 ▸ dvd_mul_right r _
  have hrx : ¬ r ∣ x ^ h := by
    intro h'; have := Nat.mod_eq_zero_of_dvd h'; omega
  have hL := Nat.multiplicity_pow_sub_pow (x := x ^ h) (y := 1) hodd (by omega)
    (by simpa using hdvd) hrx hn0
  simp only [one_pow] at hL
  have hL' : ((x ^ h) ^ n - 1).factorization r =
      (x ^ h - 1).factorization r + n.factorization r := by
    rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr, Nat.factorization_def _ hr]
    exact hL
  have hpow : (x ^ h) ^ n = x ^ (E + 1) := by rw [← pow_mul, hEn]
  have hx1' : ¬ r ∣ x - 1 := by
    intro h'
    apply hx1
    obtain ⟨c, hc⟩ := h'
    have : x = r * c + 1 := by omega
    rw [this, Nat.mul_add_mod]; exact Nat.one_mod_eq_one.2 (by omega)
  have hv1 : (x - 1).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hx1'
  have hx10 : x - 1 ≠ 0 := by omega
  have hm := sigma_pp_mul (E := E) hx
  have hs0 : σ 1 (x ^ E) ≠ 0 := (sigma_pp_pos hx).ne'
  have hf : (x ^ (E + 1) - 1).factorization r =
      (σ 1 (x ^ E)).factorization r + (x - 1).factorization r := by
    rw [← hm, Nat.factorization_mul hs0 hx10]; rfl
  rw [← hpow] at hf
  have hσ : (σ 1 (x ^ E)).factorization r = (x ^ h - 1).factorization r + n.factorization r := by
    omega
  rw [hσ]
  apply Nat.add_le_add_left
  set j := n.factorization r with hj
  have hrn : r ^ j ∣ n := Nat.ordProj_dvd n r
  have key : ∀ i, i < j → ∃ q, q.Prime ∧ q ∈ S ∧ q % r = 1 ∧ q ≠ x ∧
      orderOf ((x ^ h : ℕ) : ZMod q) = r ^ (i + 1) := by
    intro i hi
    have hy : 2 ≤ (x ^ h) ^ r ^ i :=
      le_trans hxx (Nat.le_self_pow (pow_ne_zero _ hr.ne_zero) _)
    have hyr : (x ^ h) ^ r ^ i % r = 1 := by
      rw [Nat.pow_mod, hxh, one_pow, Nat.one_mod_eq_one.2 (by omega)]
    obtain ⟨q, hq, hqd, hqr⟩ := exists_prime_geom hr hr2 hy hyr
    have : Fact q.Prime := ⟨hq⟩
    have hord := orderOf_eq hr hqr hqd hy
    have hx0 : ((x ^ h : ℕ) : ZMod q) ≠ 0 := by
      intro h0
      have : ((x ^ h : ℕ) : ZMod q) ^ r ^ (i + 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
      rw [h0, zero_pow (pow_ne_zero _ hr.ne_zero)] at this
      exact zero_ne_one this
    have hqm : q % r = 1 := by
      have h1 := ZMod.orderOf_dvd_card_sub_one hx0
      rw [hord] at h1
      have h2 : r ∣ q - 1 := dvd_trans (dvd_pow_self r (Nat.succ_ne_zero i)) h1
      have hq2 := hq.two_le
      obtain ⟨c, hc⟩ := h2
      have : q = r * c + 1 := by omega
      rw [this, Nat.mul_add_mod]; exact Nat.one_mod_eq_one.2 (by omega)
    have hqs : q ∣ σ 1 (x ^ E) := by
      have hxn : ((x ^ h : ℕ) : ZMod q) ^ n = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hord]
        exact dvd_trans (pow_dvd_pow r (by omega)) hrn
      have hxE : (x : ZMod q) ^ (E + 1) = 1 := by
        rw [hEn, pow_mul]; push_cast at hxn; exact hxn
      have h1 : q ∣ x ^ (E + 1) - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hx.pos)]
        push_cast; rw [hxE, sub_self]
      rw [← hm] at h1
      rcases (Nat.Prime.dvd_mul hq).1 h1 with h' | h'
      · exact h'
      · exfalso
        have h1' : (x : ZMod q) = 1 := by
          have := (ZMod.natCast_eq_zero_iff _ q).2 h'
          rw [Nat.cast_sub hx.one_lt.le] at this
          push_cast at this
          exact sub_eq_zero.1 this
        have : ((x ^ h : ℕ) : ZMod q) = 1 := by push_cast; rw [h1', one_pow]
        rw [this, orderOf_one] at hord
        have : 1 < r ^ (i + 1) := Nat.one_lt_pow (Nat.succ_ne_zero i) hr.one_lt
        omega
    have hqx : q ≠ x := by
      rintro rfl
      apply hx0
      push_cast
      rw [ZMod.natCast_self, zero_pow (by omega)]
    exact ⟨q, hq, hS q hq hqs hqm, hqm, hqx, hord⟩
  choose! f hf using key
  have hinj : Set.InjOn f (range j : Set ℕ) := by
    intro a ha b hb hab
    have ha' := (hf a (Finset.mem_range.1 ha)).2.2.2.2
    have hb' := (hf b (Finset.mem_range.1 hb)).2.2.2.2
    rw [hab] at ha'
    rw [ha'] at hb'
    have := Nat.pow_right_injective hr.two_le hb'
    omega
  have hmaps : ∀ a ∈ Finset.Ico t j, f a ∈ S.filter (fun q => q % r ^ (t + 1) = 1 ∧ q ≠ x) := by
    intro a ha
    obtain ⟨hta, haj⟩ := Finset.mem_Ico.1 ha
    obtain ⟨hq, hS', -, hne, hord⟩ := hf a haj
    have hd := dvd_sub_one_of_orderOf hq hord (by positivity)
    have hd2 : r ^ (t + 1) ∣ f a - 1 := dvd_trans (pow_dvd_pow r (by omega)) hd
    have hq2 := hq.two_le
    have hM : 1 < r ^ (t + 1) := Nat.one_lt_pow (Nat.succ_ne_zero t) hr.one_lt
    refine Finset.mem_filter.2 ⟨hS', ?_, hne⟩
    obtain ⟨c, hc⟩ := hd2
    have : f a = r ^ (t + 1) * c + 1 := by omega
    rw [this, Nat.mul_add_mod]; exact Nat.one_mod_eq_one.2 hM.ne'
  have hinj' : Set.InjOn f (Finset.Ico t j : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    exact hinj (by simp only [Finset.coe_range, Set.mem_Iio]; omega)
      (by simp only [Finset.coe_range, Set.mem_Iio]; omega) hab
  have := Finset.card_le_card_of_injOn f hmaps hinj'
  simp only [Nat.card_Ico] at this
  omega

/-- Unique lift: `x^h ≡ y^h (mod r^n)`, `x ≡ y (mod r)`, `r ∤ h`, `r ∤ y` give `x ≡ y (mod r^n)`. -/
theorem lift_modEq {r n h : ℕ} {x y : ℤ} (hr : r.Prime) (hh : ¬ (r : ℤ) ∣ h)
    (hy : ¬ (r : ℤ) ∣ y) (hxy : (r : ℤ) ∣ x - y) (hpow : ((r : ℤ) ^ n) ∣ x ^ h - y ^ h) :
    ((r : ℤ) ^ n) ∣ x - y := by
  have hrp : Prime (r : ℤ) := Nat.prime_iff_prime_int.1 hr
  set G := ∑ i ∈ range h, x ^ i * y ^ (h - 1 - i) with hG
  have hmul : G * (x - y) = x ^ h - y ^ h := (Commute.all x y).geom_sum₂_mul h
  -- G ≡ h * y^(h-1) (mod r)
  have hGmod : (r : ℤ) ∣ G - h * y ^ (h - 1) := by
    have e : ∀ i ∈ range h, x ^ i * y ^ (h - 1 - i) - y ^ (h - 1) =
        (x ^ i - y ^ i) * y ^ (h - 1 - i) := by
      intro i hi
      have : i + (h - 1 - i) = h - 1 := by have := Finset.mem_range.1 hi; omega
      rw [sub_mul, ← pow_add, this]
    have : G - h * y ^ (h - 1) = ∑ i ∈ range h, (x ^ i - y ^ i) * y ^ (h - 1 - i) := by
      rw [← Finset.sum_congr rfl e, Finset.sum_sub_distrib, hG]
      simp
    rw [this]
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_left (dvd_trans hxy (sub_dvd_pow_sub_pow x y i)) _
  have hGr : ¬ (r : ℤ) ∣ G := by
    intro hd
    have : (r : ℤ) ∣ h * y ^ (h - 1) := by
      have := dvd_sub hd hGmod; simpa using this
    rcases hrp.dvd_or_dvd this with h1 | h1
    · exact hh h1
    · exact hy (hrp.dvd_of_dvd_pow h1)
  have hcop : IsCoprime ((r : ℤ) ^ n) G :=
    IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hrp).2 hGr)
  exact hcop.dvd_of_dvd_mul_left (hmul ▸ hpow)

end Opn.Val
