import Mathlib
import Opn.Lte

/-!
# The `r`-adic valuation bound used by the VR rule

For an odd perfect number `N` and an odd prime `r ∣ N`, `σ(N) = 2N` gives
`v_r(N) = ∑_{x ∣ N prime} v_r(σ(x^{v_x(N)}))`.  The terms are bounded as follows.

* `x = r`: the term is `0` (`σ(r^E) ≡ 1 mod r`).
* `x ≡ 1 (mod r)`: `v_r(σ(x^E)) = v_r(E+1) =: j`, and for every level `1 ≤ i ≤ j` the number
  `G = 1 + y + ⋯ + y^(r-1)` with `y = x^(r^(i-1))` has `v_r(G) = 1` and `G > r`, so it has a prime
  factor `q ≠ r` with `ord_q(x) = r^i`.  These `q` are distinct primes of `N`, `q ≡ 1 (mod r)`,
  `q ≠ x`.  Hence `j ≤ #{q ∣ N prime : q ≡ 1 (mod r), q ≠ x}`.
* `r - 1` a power of two (`r` a Fermat prime): if `x ≢ 1 (mod r)` and `E` is even, or
  `x ≢ ±1 (mod r)` and `E ≡ 1 (mod 4)`, then `r ∤ σ(x^E)` (the order of `x` mod `r` is a power of
  two dividing `E + 1`).

This is a special case of the valuation arguments in Nielsen (2007), Proposition 7.
-/

namespace Opn.Val

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

/-- `σ(x^E) * (x - 1) = x^(E+1) - 1` for a prime `x`. -/
theorem sigma_pp_mul {x E : ℕ} (hx : x.Prime) :
    σ 1 (x ^ E) * (x - 1) = x ^ (E + 1) - 1 := by
  rw [sigma_one_apply_prime_pow hx, Nat.geomSum_eq hx.two_le]
  have hd : x - 1 ∣ x ^ (E + 1) - 1 := by
    simpa [one_pow] using Nat.sub_dvd_pow_sub_pow x 1 (E + 1)
  exact Nat.div_mul_cancel hd

theorem sigma_pp_pos {x E : ℕ} (hx : x.Prime) : 0 < σ 1 (x ^ E) := by
  rw [sigma_one_apply_prime_pow hx]
  exact Finset.sum_pos (fun i _ => pow_pos hx.pos i) (by simp)

/-- `r ∤ σ(r^E)`. -/
theorem not_dvd_sigma_self {r E : ℕ} (hr : r.Prime) : ¬ r ∣ σ 1 (r ^ E) := by
  rw [sigma_one_apply_prime_pow hr, Finset.sum_range_succ']
  intro h
  have h1 : r ∣ ∑ i ∈ range E, r ^ (i + 1) :=
    Finset.dvd_sum (fun i _ => dvd_pow_self r (Nat.succ_ne_zero i))
  have : r ∣ r ^ 0 := (Nat.dvd_add_right h1).1 h
  rw [pow_zero] at this
  exact hr.one_lt.ne' (Nat.dvd_one.1 this)

/-- LTE: for `x ≡ 1 (mod r)`, `v_r(σ(x^E)) = v_r(E + 1)`. -/
theorem v_sigma_eq {r x E : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hx : x.Prime) (hxr : x % r = 1) :
    (σ 1 (x ^ E)).factorization r = (E + 1).factorization r := by
  have : Fact r.Prime := ⟨hr⟩
  have hodd : Odd r := hr.odd_of_ne_two hr2
  have hx1 : 1 < x := hx.one_lt
  have hdvd : r ∣ x - 1 := by
    have := Nat.mod_add_div x r
    have h1 : x - 1 = r * (x / r) := by omega
    exact h1 ▸ dvd_mul_right r _
  have hrx : ¬ r ∣ x := by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have h := Nat.multiplicity_pow_sub_pow (x := x) (y := 1) hodd hx1 (by simpa using hdvd) hrx
    (Nat.succ_ne_zero E)
  simp only [one_pow] at h
  have hL : (x ^ (E + 1) - 1).factorization r =
      (x - 1).factorization r + (E + 1).factorization r := by
    rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr, Nat.factorization_def _ hr]
    exact h
  have hs0 : σ 1 (x ^ E) ≠ 0 := (sigma_pp_pos hx).ne'
  have hx10 : x - 1 ≠ 0 := by omega
  have hm := sigma_pp_mul (E := E) hx
  have hf : (x ^ (E + 1) - 1).factorization r =
      (σ 1 (x ^ E)).factorization r + (x - 1).factorization r := by
    rw [← hm, Nat.factorization_mul hs0 hx10]; rfl
  omega

/-- `v_r(1 + y + ⋯ + y^(r-1)) = 1` for `y ≡ 1 (mod r)`, `y ≥ 2`. -/
theorem v_geom_eq_one {r y : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hy : 2 ≤ y) (hyr : y % r = 1) :
    (∑ t ∈ range r, y ^ t).factorization r = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hodd : Odd r := hr.odd_of_ne_two hr2
  have hdvd : r ∣ y - 1 := by
    have := Nat.mod_add_div y r
    have h1 : y - 1 = r * (y / r) := by omega
    exact h1 ▸ dvd_mul_right r _
  have hry : ¬ r ∣ y := by
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have h := Nat.multiplicity_pow_sub_pow (x := y) (y := 1) hodd (by omega) (by simpa using hdvd)
    hry hr.ne_zero
  simp only [one_pow] at h
  have hL : (y ^ r - 1).factorization r = (y - 1).factorization r + r.factorization r := by
    rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr, Nat.factorization_def _ hr]
    exact h
  have hrr : r.factorization r = 1 := hr.factorization_self
  have hG : (∑ t ∈ range r, y ^ t) * (y - 1) = y ^ r - 1 := by
    rw [Nat.geomSum_eq hy]
    have hd : y - 1 ∣ y ^ r - 1 := by simpa [one_pow] using Nat.sub_dvd_pow_sub_pow y 1 r
    exact Nat.div_mul_cancel hd
  have hG0 : (∑ t ∈ range r, y ^ t) ≠ 0 := by
    have : 0 < ∑ t ∈ range r, y ^ t :=
      Finset.sum_pos (fun i _ => pow_pos (by omega) i) (by simp [hr.ne_zero])
    omega
  have hy10 : y - 1 ≠ 0 := by omega
  have hf : (y ^ r - 1).factorization r =
      (∑ t ∈ range r, y ^ t).factorization r + (y - 1).factorization r := by
    rw [← hG, Nat.factorization_mul hG0 hy10]; rfl
  omega

theorem succ_lt_two_pow {n : ℕ} (h : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

/-- The geometric sum `1 + y + ⋯ + y^(r-1)` (`y ≡ 1 mod r`, `y ≥ 2`) has a prime factor `≠ r`. -/
theorem exists_prime_geom {r y : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hy : 2 ≤ y) (hyr : y % r = 1) :
    ∃ q, q.Prime ∧ q ∣ ∑ t ∈ range r, y ^ t ∧ q ≠ r := by
  set G := ∑ t ∈ range r, y ^ t with hGdef
  have hv := v_geom_eq_one hr hr2 hy hyr
  rw [← hGdef] at hv
  have hG0 : G ≠ 0 := by
    have : 0 < G := Finset.sum_pos (fun i _ => pow_pos (by omega) i) (by simp [hr.ne_zero])
    omega
  -- G > r
  have hGr : r < G := by
    have h2 : 2 ≤ r := hr.two_le
    have : ∑ t ∈ range r, 2 ^ t ≤ G :=
      Finset.sum_le_sum (fun t _ => Nat.pow_le_pow_left hy t)
    have hg2 : ∑ t ∈ range r, (2 : ℕ) ^ t = 2 ^ r - 1 := by
      rw [Nat.geomSum_eq le_rfl]; simp
    have : r < 2 ^ r - 1 := by
      have h3 : r + 1 < 2 ^ r := succ_lt_two_pow h2
      omega
    omega
  -- G = r * c with r ∤ c, c > 1
  obtain ⟨c, hc⟩ : r ∣ G := by
    have : 0 < G.factorization r := by omega
    exact (hr.dvd_iff_one_le_factorization hG0).2 this
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hG0 hc
  have hrc : ¬ r ∣ c := by
    intro h
    have : r ^ 2 ∣ G := by rw [hc, pow_two]; exact Nat.mul_dvd_mul_left r h
    have := (hr.pow_dvd_iff_le_factorization hG0).1 this
    omega
  have hc1 : c ≠ 1 := by rintro rfl; omega
  refine ⟨c.minFac, Nat.minFac_prime hc1, ?_, ?_⟩
  · exact dvd_trans (Nat.minFac_dvd c) (hc ▸ dvd_mul_left c r)
  · intro h; exact hrc (h ▸ Nat.minFac_dvd c)

/-- A prime `q ≠ r` dividing `1 + y + ⋯ + y^(r-1)`, `y = x^(r^n)`, has `ord_q(x) = r^(n+1)`. -/
theorem orderOf_eq {r x q n : ℕ} [hq : Fact q.Prime] (hr : r.Prime) (hqr : q ≠ r)
    (hd : q ∣ ∑ t ∈ range r, (x ^ r ^ n) ^ t) (hy : 2 ≤ x ^ r ^ n) :
    orderOf (x : ZMod q) = r ^ (n + 1) := by
  have hG : (∑ t ∈ range r, (x ^ r ^ n) ^ t) * (x ^ r ^ n - 1) = (x ^ r ^ n) ^ r - 1 := by
    rw [Nat.geomSum_eq hy]
    have hd' : x ^ r ^ n - 1 ∣ (x ^ r ^ n) ^ r - 1 := by
      simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (x ^ r ^ n) 1 r
    exact Nat.div_mul_cancel hd'
  have hfin : (x : ZMod q) ^ r ^ (n + 1) = 1 := by
    have h1 : q ∣ (x ^ r ^ n) ^ r - 1 := hG ▸ dvd_mul_of_dvd_left hd _
    have hle : 1 ≤ (x ^ r ^ n) ^ r := Nat.one_le_pow _ _ (by omega)
    have := (ZMod.natCast_eq_zero_iff _ q).2 h1
    rw [Nat.cast_sub hle] at this
    rw [pow_succ, pow_mul]
    push_cast at this
    exact (sub_eq_zero.1 this)
  have hnot : ¬ (x : ZMod q) ^ r ^ n = 1 := by
    intro h1
    have hG' : ((∑ t ∈ range r, (x ^ r ^ n) ^ t : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).2 hd
    push_cast at hG'
    rw [h1] at hG'
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hG'
    have := (ZMod.natCast_eq_zero_iff r q).1 hG'
    exact hqr ((Nat.prime_dvd_prime_iff_eq hq.out hr).1 this)
  have : Fact r.Prime := ⟨hr⟩
  exact orderOf_eq_prime_pow hnot hfin

/-- an element of order `n > 0` in `(ZMod q)ˣ` forces `n ∣ q - 1`. -/
theorem dvd_sub_one_of_orderOf {q n : ℕ} (hq : q.Prime) {y : ZMod q} (h : orderOf y = n)
    (hn : 0 < n) : n ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hy : y ≠ 0 := by
    rintro rfl
    have h1 := pow_orderOf_eq_one (0 : ZMod q)
    rw [h, zero_pow hn.ne'] at h1
    exact zero_ne_one h1
  rw [← h]; exact ZMod.orderOf_dvd_card_sub_one hy

/-- Counting lemma: for `x ≡ 1 (mod r)`, `v_r(σ(x^E))` is at most the number of primes `q ≠ x`,
`q ≡ 1 (mod r)`, in any set `S` containing all prime factors of `σ(x^E)`. -/
theorem v_sigma_le_card {r x E : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hx : x.Prime)
    (hxr : x % r = 1) (S : Finset ℕ)
    (hS : ∀ q, q.Prime → q ∣ σ 1 (x ^ E) → q % r = 1 → q ∈ S) :
    (σ 1 (x ^ E)).factorization r ≤ (S.filter (fun q => q % r = 1 ∧ q ≠ x)).card := by
  set j := (σ 1 (x ^ E)).factorization r with hj
  have hjE : j = (E + 1).factorization r := v_sigma_eq hr hr2 hx hxr
  have hrE : r ^ j ∣ E + 1 := by
    rw [hjE]; exact Nat.ordProj_dvd (E + 1) r
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  -- for each level n < j choose a prime
  have key : ∀ n, n < j → ∃ q, q.Prime ∧ q ∈ S ∧ q % r = 1 ∧ q ≠ x ∧
      orderOf (x : ZMod q) = r ^ (n + 1) := by
    intro n hn
    have hy : 2 ≤ x ^ r ^ n := le_trans hx.two_le (Nat.le_self_pow (pow_ne_zero _ hr.ne_zero) x)
    have hyr : x ^ r ^ n % r = 1 := by
      rw [Nat.pow_mod, hxr, one_pow, Nat.one_mod_eq_one.2 (by omega)]
    obtain ⟨q, hq, hqd, hqr⟩ := exists_prime_geom hr hr2 hy hyr
    have : Fact q.Prime := ⟨hq⟩
    have hord := orderOf_eq hr hqr hqd hy
    have hx0 : (x : ZMod q) ≠ 0 := by
      intro h0
      have : (x : ZMod q) ^ r ^ (n + 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
      rw [h0, zero_pow (pow_ne_zero _ hr.ne_zero)] at this
      exact zero_ne_one this
    -- q ≡ 1 mod r
    have hqm : q % r = 1 := by
      have h1 := ZMod.orderOf_dvd_card_sub_one hx0
      rw [hord] at h1
      have h2 : r ∣ q - 1 := dvd_trans (dvd_pow_self r (Nat.succ_ne_zero n)) h1
      have hq2 := hq.two_le
      obtain ⟨c, hc⟩ := h2
      have : q = r * c + 1 := by omega
      rw [this, Nat.mul_add_mod]; exact Nat.one_mod_eq_one.2 (by omega)
    -- q ∣ σ(x^E)
    have hqs : q ∣ σ 1 (x ^ E) := by
      have hxE : (x : ZMod q) ^ (E + 1) = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hord]
        exact dvd_trans (pow_dvd_pow r (by omega)) hrE
      have h1 : q ∣ x ^ (E + 1) - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hx.pos)]
        push_cast; rw [hxE, sub_self]
      have hm := sigma_pp_mul (E := E) hx
      rw [← hm] at h1
      rcases (Nat.Prime.dvd_mul hq).1 h1 with h | h
      · exact h
      · exfalso
        have : (x : ZMod q) = 1 := by
          have := (ZMod.natCast_eq_zero_iff _ q).2 h
          rw [Nat.cast_sub hx.one_lt.le] at this
          push_cast at this
          exact sub_eq_zero.1 this
        rw [this, orderOf_one] at hord
        have : 1 < r ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) hr.one_lt
        omega
    have hqx : q ≠ x := by
      rintro rfl
      exact hx0 (ZMod.natCast_self q)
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
    obtain ⟨-, hS', hm, hne, -⟩ := hf a (Finset.mem_range.1 ha)
    exact Finset.mem_filter.2 ⟨hS', hm, hne⟩
  have := Finset.card_le_card_of_injOn f hmaps hinj
  simpa using this

/-- level form of `v_sigma_le_card`: levels `≥ t` need distinct primes `q ≡ 1 (mod r^(t+1))`. -/
theorem v_sigma_le_card_lev {r x E : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hx : x.Prime)
    (hxr : x % r = 1) (S : Finset ℕ) (t : ℕ)
    (hS : ∀ q, q.Prime → q ∣ σ 1 (x ^ E) → q % r = 1 → q ∈ S) :
    (σ 1 (x ^ E)).factorization r ≤ (t + (S.filter (fun q => q % r ^ (t + 1) = 1 ∧ q ≠ x)).card) := by
  set j := (σ 1 (x ^ E)).factorization r with hj
  have hjE : j = (E + 1).factorization r := v_sigma_eq hr hr2 hx hxr
  have hrE : r ^ j ∣ E + 1 := by
    rw [hjE]; exact Nat.ordProj_dvd (E + 1) r
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  -- for each level n < j choose a prime
  have key : ∀ n, n < j → ∃ q, q.Prime ∧ q ∈ S ∧ q % r = 1 ∧ q ≠ x ∧
      orderOf (x : ZMod q) = r ^ (n + 1) := by
    intro n hn
    have hy : 2 ≤ x ^ r ^ n := le_trans hx.two_le (Nat.le_self_pow (pow_ne_zero _ hr.ne_zero) x)
    have hyr : x ^ r ^ n % r = 1 := by
      rw [Nat.pow_mod, hxr, one_pow, Nat.one_mod_eq_one.2 (by omega)]
    obtain ⟨q, hq, hqd, hqr⟩ := exists_prime_geom hr hr2 hy hyr
    have : Fact q.Prime := ⟨hq⟩
    have hord := orderOf_eq hr hqr hqd hy
    have hx0 : (x : ZMod q) ≠ 0 := by
      intro h0
      have : (x : ZMod q) ^ r ^ (n + 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
      rw [h0, zero_pow (pow_ne_zero _ hr.ne_zero)] at this
      exact zero_ne_one this
    -- q ≡ 1 mod r
    have hqm : q % r = 1 := by
      have h1 := ZMod.orderOf_dvd_card_sub_one hx0
      rw [hord] at h1
      have h2 : r ∣ q - 1 := dvd_trans (dvd_pow_self r (Nat.succ_ne_zero n)) h1
      have hq2 := hq.two_le
      obtain ⟨c, hc⟩ := h2
      have : q = r * c + 1 := by omega
      rw [this, Nat.mul_add_mod]; exact Nat.one_mod_eq_one.2 (by omega)
    -- q ∣ σ(x^E)
    have hqs : q ∣ σ 1 (x ^ E) := by
      have hxE : (x : ZMod q) ^ (E + 1) = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hord]
        exact dvd_trans (pow_dvd_pow r (by omega)) hrE
      have h1 : q ∣ x ^ (E + 1) - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hx.pos)]
        push_cast; rw [hxE, sub_self]
      have hm := sigma_pp_mul (E := E) hx
      rw [← hm] at h1
      rcases (Nat.Prime.dvd_mul hq).1 h1 with h | h
      · exact h
      · exfalso
        have : (x : ZMod q) = 1 := by
          have := (ZMod.natCast_eq_zero_iff _ q).2 h
          rw [Nat.cast_sub hx.one_lt.le] at this
          push_cast at this
          exact sub_eq_zero.1 this
        rw [this, orderOf_one] at hord
        have : 1 < r ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) hr.one_lt
        omega
    have hqx : q ≠ x := by
      rintro rfl
      exact hx0 (ZMod.natCast_self q)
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

/-- For the special prime `x ≡ -1 (mod r)` with odd exponent `E`:
`v_r(σ(x^E)) ≤ v_r(x+1) + #{q ∈ S : q ≡ 1 (mod r), q ≠ x}`.  LTE on the base `x^2` gives
`v_r(σ(x^E)) = v_r(x+1) + v_r((E+1)/2)`; each level `r^(i+1) ∣ (E+1)/2` gives a prime `q ∣ σ(x^E)`
with `ord_q(x^2) = r^(i+1)` (the geometric-sum lemma applied to `x^2 ≡ 1 mod r`). -/
theorem v_sigma_neg_le {r x E : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hx : x.Prime)
    (hxr : x % r = r - 1) (hE : E % 2 = 1) (S : Finset ℕ)
    (hS : ∀ q, q.Prime → q ∣ σ 1 (x ^ E) → q % r = 1 → q ∈ S) :
    (σ 1 (x ^ E)).factorization r ≤ (x + 1).factorization r +
      (S.filter (fun q => q % r = 1 ∧ q ≠ x)).card := by
  have : Fact r.Prime := ⟨hr⟩
  have hodd : Odd r := hr.odd_of_ne_two hr2
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hx2 : 2 ≤ x := hx.two_le
  set n := (E + 1) / 2 with hn
  have hEn : E + 1 = 2 * n := by omega
  have hn0 : n ≠ 0 := by omega
  have hxx : 2 ≤ x ^ 2 := le_trans hx2 (Nat.le_self_pow (by norm_num) x)
  have hx2r : x ^ 2 % r = 1 := by
    have hq := Nat.mod_add_div x r
    set c := x / r
    have hx' : x = r * c + (r - 1) := by omega
    have : x ^ 2 = r * (r * c * c + 2 * c * (r - 1) + (r - 2)) + 1 := by
      rw [hx']
      have h1 : r - 1 + 1 = r := by omega
      have h2 : r - 2 + 2 = r := by omega
      zify [(by omega : 1 ≤ r), (by omega : 2 ≤ r)]
      ring
    rw [this, Nat.mul_add_mod, Nat.one_mod_eq_one.2 (by omega)]
  have hdvd : r ∣ x ^ 2 - 1 := by
    have := Nat.mod_add_div (x ^ 2) r
    have h1 : x ^ 2 - 1 = r * (x ^ 2 / r) := by omega
    exact h1 ▸ dvd_mul_right r _
  have hrx : ¬ r ∣ x ^ 2 := by
    intro h; have := Nat.mod_eq_zero_of_dvd h; omega
  have h := Nat.multiplicity_pow_sub_pow (x := x ^ 2) (y := 1) hodd (by omega)
    (by simpa using hdvd) hrx hn0
  simp only [one_pow] at h
  have hL : ((x ^ 2) ^ n - 1).factorization r =
      (x ^ 2 - 1).factorization r + n.factorization r := by
    rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr, Nat.factorization_def _ hr]
    exact h
  have hpow : (x ^ 2) ^ n = x ^ (E + 1) := by rw [← pow_mul, hEn]
  have hsq : x ^ 2 - 1 = (x - 1) * (x + 1) := by
    have h1 : 1 ≤ x := by omega
    have h2 : 1 ≤ x ^ 2 := by omega
    zify [h1, h2]; ring
  have hx1 : ¬ r ∣ x - 1 := by
    intro h
    have h3 := Nat.mod_eq_zero_of_dvd h
    have hq := Nat.mod_add_div x r
    have : x - 1 = r * (x / r) + (r - 2) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r - 2 < r)] at h3
    omega
  have hv1 : (x - 1).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hx1
  have hx10 : x - 1 ≠ 0 := by omega
  have hfac : (x ^ 2 - 1).factorization r = (x + 1).factorization r := by
    rw [hsq, Nat.factorization_mul hx10 (by omega)]
    simp only [FunLike.coe_add, Pi.add_apply, hv1, zero_add]
  have hm := sigma_pp_mul (E := E) hx
  have hs0 : σ 1 (x ^ E) ≠ 0 := (sigma_pp_pos hx).ne'
  have hf : (x ^ (E + 1) - 1).factorization r =
      (σ 1 (x ^ E)).factorization r + (x - 1).factorization r := by
    rw [← hm, Nat.factorization_mul hs0 hx10]; rfl
  rw [← hpow] at hf
  have hσ : (σ 1 (x ^ E)).factorization r = (x + 1).factorization r + n.factorization r := by
    omega
  rw [hσ]
  apply Nat.add_le_add_left
  -- levels
  set j := n.factorization r with hj
  have hrn : r ^ j ∣ n := Nat.ordProj_dvd n r
  have key : ∀ i, i < j → ∃ q, q.Prime ∧ q ∈ S ∧ q % r = 1 ∧ q ≠ x ∧
      orderOf ((x ^ 2 : ℕ) : ZMod q) = r ^ (i + 1) := by
    intro i hi
    have hy : 2 ≤ (x ^ 2) ^ r ^ i :=
      le_trans hxx (Nat.le_self_pow (pow_ne_zero _ hr.ne_zero) _)
    have hyr : (x ^ 2) ^ r ^ i % r = 1 := by
      rw [Nat.pow_mod, hx2r, one_pow, Nat.one_mod_eq_one.2 (by omega)]
    obtain ⟨q, hq, hqd, hqr⟩ := exists_prime_geom hr hr2 hy hyr
    have : Fact q.Prime := ⟨hq⟩
    have hord := orderOf_eq hr hqr hqd hy
    have hx0 : ((x ^ 2 : ℕ) : ZMod q) ≠ 0 := by
      intro h0
      have : ((x ^ 2 : ℕ) : ZMod q) ^ r ^ (i + 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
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
      have hxn : ((x ^ 2 : ℕ) : ZMod q) ^ n = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hord]
        exact dvd_trans (pow_dvd_pow r (by omega)) hrn
      have hxE : (x : ZMod q) ^ (E + 1) = 1 := by
        rw [hEn, pow_mul]; push_cast at hxn; exact hxn
      have h1 : q ∣ x ^ (E + 1) - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hx.pos)]
        push_cast; rw [hxE, sub_self]
      rw [← hm] at h1
      rcases (Nat.Prime.dvd_mul hq).1 h1 with h | h
      · exact h
      · exfalso
        have h1' : (x : ZMod q) = 1 := by
          have := (ZMod.natCast_eq_zero_iff _ q).2 h
          rw [Nat.cast_sub hx.one_lt.le] at this
          push_cast at this
          exact sub_eq_zero.1 this
        have : ((x ^ 2 : ℕ) : ZMod q) = 1 := by push_cast; rw [h1', one_pow]
        rw [this, orderOf_one] at hord
        have : 1 < r ^ (i + 1) := Nat.one_lt_pow (Nat.succ_ne_zero i) hr.one_lt
        omega
    have hqx : q ≠ x := by
      rintro rfl
      apply hx0
      push_cast
      rw [ZMod.natCast_self, zero_pow (by norm_num)]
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

/-- level form of `v_sigma_neg_le`: levels `≥ t` need distinct primes `q ≡ 1 (mod r^(t+1))`. -/
theorem v_sigma_neg_le_lev {r x E : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hx : x.Prime)
    (hxr : x % r = r - 1) (hE : E % 2 = 1) (S : Finset ℕ) (t : ℕ)
    (hS : ∀ q, q.Prime → q ∣ σ 1 (x ^ E) → q % r = 1 → q ∈ S) :
    (σ 1 (x ^ E)).factorization r ≤ (x + 1).factorization r +
      (t + (S.filter (fun q => q % r ^ (t + 1) = 1 ∧ q ≠ x)).card) := by
  have : Fact r.Prime := ⟨hr⟩
  have hodd : Odd r := hr.odd_of_ne_two hr2
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hx2 : 2 ≤ x := hx.two_le
  set n := (E + 1) / 2 with hn
  have hEn : E + 1 = 2 * n := by omega
  have hn0 : n ≠ 0 := by omega
  have hxx : 2 ≤ x ^ 2 := le_trans hx2 (Nat.le_self_pow (by norm_num) x)
  have hx2r : x ^ 2 % r = 1 := by
    have hq := Nat.mod_add_div x r
    set c := x / r
    have hx' : x = r * c + (r - 1) := by omega
    have : x ^ 2 = r * (r * c * c + 2 * c * (r - 1) + (r - 2)) + 1 := by
      rw [hx']
      have h1 : r - 1 + 1 = r := by omega
      have h2 : r - 2 + 2 = r := by omega
      zify [(by omega : 1 ≤ r), (by omega : 2 ≤ r)]
      ring
    rw [this, Nat.mul_add_mod, Nat.one_mod_eq_one.2 (by omega)]
  have hdvd : r ∣ x ^ 2 - 1 := by
    have := Nat.mod_add_div (x ^ 2) r
    have h1 : x ^ 2 - 1 = r * (x ^ 2 / r) := by omega
    exact h1 ▸ dvd_mul_right r _
  have hrx : ¬ r ∣ x ^ 2 := by
    intro h; have := Nat.mod_eq_zero_of_dvd h; omega
  have h := Nat.multiplicity_pow_sub_pow (x := x ^ 2) (y := 1) hodd (by omega)
    (by simpa using hdvd) hrx hn0
  simp only [one_pow] at h
  have hL : ((x ^ 2) ^ n - 1).factorization r =
      (x ^ 2 - 1).factorization r + n.factorization r := by
    rw [Nat.factorization_def _ hr, Nat.factorization_def _ hr, Nat.factorization_def _ hr]
    exact h
  have hpow : (x ^ 2) ^ n = x ^ (E + 1) := by rw [← pow_mul, hEn]
  have hsq : x ^ 2 - 1 = (x - 1) * (x + 1) := by
    have h1 : 1 ≤ x := by omega
    have h2 : 1 ≤ x ^ 2 := by omega
    zify [h1, h2]; ring
  have hx1 : ¬ r ∣ x - 1 := by
    intro h
    have h3 := Nat.mod_eq_zero_of_dvd h
    have hq := Nat.mod_add_div x r
    have : x - 1 = r * (x / r) + (r - 2) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : r - 2 < r)] at h3
    omega
  have hv1 : (x - 1).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hx1
  have hx10 : x - 1 ≠ 0 := by omega
  have hfac : (x ^ 2 - 1).factorization r = (x + 1).factorization r := by
    rw [hsq, Nat.factorization_mul hx10 (by omega)]
    simp only [FunLike.coe_add, Pi.add_apply, hv1, zero_add]
  have hm := sigma_pp_mul (E := E) hx
  have hs0 : σ 1 (x ^ E) ≠ 0 := (sigma_pp_pos hx).ne'
  have hf : (x ^ (E + 1) - 1).factorization r =
      (σ 1 (x ^ E)).factorization r + (x - 1).factorization r := by
    rw [← hm, Nat.factorization_mul hs0 hx10]; rfl
  rw [← hpow] at hf
  have hσ : (σ 1 (x ^ E)).factorization r = (x + 1).factorization r + n.factorization r := by
    omega
  rw [hσ]
  apply Nat.add_le_add_left
  -- levels
  set j := n.factorization r with hj
  have hrn : r ^ j ∣ n := Nat.ordProj_dvd n r
  have key : ∀ i, i < j → ∃ q, q.Prime ∧ q ∈ S ∧ q % r = 1 ∧ q ≠ x ∧
      orderOf ((x ^ 2 : ℕ) : ZMod q) = r ^ (i + 1) := by
    intro i hi
    have hy : 2 ≤ (x ^ 2) ^ r ^ i :=
      le_trans hxx (Nat.le_self_pow (pow_ne_zero _ hr.ne_zero) _)
    have hyr : (x ^ 2) ^ r ^ i % r = 1 := by
      rw [Nat.pow_mod, hx2r, one_pow, Nat.one_mod_eq_one.2 (by omega)]
    obtain ⟨q, hq, hqd, hqr⟩ := exists_prime_geom hr hr2 hy hyr
    have : Fact q.Prime := ⟨hq⟩
    have hord := orderOf_eq hr hqr hqd hy
    have hx0 : ((x ^ 2 : ℕ) : ZMod q) ≠ 0 := by
      intro h0
      have : ((x ^ 2 : ℕ) : ZMod q) ^ r ^ (i + 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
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
      have hxn : ((x ^ 2 : ℕ) : ZMod q) ^ n = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one, hord]
        exact dvd_trans (pow_dvd_pow r (by omega)) hrn
      have hxE : (x : ZMod q) ^ (E + 1) = 1 := by
        rw [hEn, pow_mul]; push_cast at hxn; exact hxn
      have h1 : q ∣ x ^ (E + 1) - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hx.pos)]
        push_cast; rw [hxE, sub_self]
      rw [← hm] at h1
      rcases (Nat.Prime.dvd_mul hq).1 h1 with h | h
      · exact h
      · exfalso
        have h1' : (x : ZMod q) = 1 := by
          have := (ZMod.natCast_eq_zero_iff _ q).2 h
          rw [Nat.cast_sub hx.one_lt.le] at this
          push_cast at this
          exact sub_eq_zero.1 this
        have : ((x ^ 2 : ℕ) : ZMod q) = 1 := by push_cast; rw [h1', one_pow]
        rw [this, orderOf_one] at hord
        have : 1 < r ^ (i + 1) := Nat.one_lt_pow (Nat.succ_ne_zero i) hr.one_lt
        omega
    have hqx : q ≠ x := by
      rintro rfl
      apply hx0
      push_cast
      rw [ZMod.natCast_self, zero_pow (by norm_num)]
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

/-- For `r - 1 = 2^a`: `r ∣ σ(x^E)` with `x ≠ r` forces the order of `x` mod `r` to be a power of
two dividing `E + 1`. -/
theorem order_pow_two {r x E a : ℕ} (hr : r.Prime) (ha : r - 1 = 2 ^ a) (hx : x.Prime)
    (h : r ∣ σ 1 (x ^ E)) :
    ∃ b, orderOf (x : ZMod r) = 2 ^ b ∧ 2 ^ b ∣ E + 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hxE : (x : ZMod r) ^ (E + 1) = 1 := by
    have h1 : r ∣ x ^ (E + 1) - 1 := by
      rw [← sigma_pp_mul hx]; exact dvd_mul_of_dvd_left h _
    have := (ZMod.natCast_eq_zero_iff _ r).2 h1
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hx.pos)] at this
    push_cast at this
    exact sub_eq_zero.1 this
  have hx0 : (x : ZMod r) ≠ 0 := by
    intro h0; rw [h0, zero_pow (Nat.succ_ne_zero E)] at hxE; exact zero_ne_one hxE
  have hd := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ha] at hd
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
  exact ⟨b, hb, hb ▸ orderOf_dvd_of_pow_eq_one hxE⟩

theorem mod_eq_one_of_cast {r x : ℕ} [Fact r.Prime] (h : (x : ZMod r) = 1) : x % r = 1 := by
  have hr := (Fact.out : r.Prime)
  have := (ZMod.natCast_eq_natCast_iff' x 1 r).1 (by simpa using h)
  rw [this]; exact Nat.one_mod_eq_one.2 hr.one_lt.ne'

theorem not_dvd_even {r x E a : ℕ} (hr : r.Prime) (ha : r - 1 = 2 ^ a) (hx : x.Prime)
    (hE : E % 2 = 0) (hx1 : x % r ≠ 1) : ¬ r ∣ σ 1 (x ^ E) := by
  intro h
  obtain ⟨b, hb, hbE⟩ := order_pow_two hr ha hx h
  have : Fact r.Prime := ⟨hr⟩
  have hb0 : b = 0 := by
    rcases b with _ | b
    · rfl
    · exfalso
      have : 2 ∣ E + 1 := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero b)) hbE
      omega
  rw [hb0, pow_zero, orderOf_eq_one_iff] at hb
  exact hx1 (mod_eq_one_of_cast hb)

theorem not_dvd_special {r x E a : ℕ} (hr : r.Prime) (ha : r - 1 = 2 ^ a) (hx : x.Prime)
    (hE : E % 4 = 1) (hx1 : x % r ≠ 1) (hxm : x % r ≠ r - 1) :
    ¬ r ∣ σ 1 (x ^ E) := by
  intro h
  obtain ⟨b, hb, hbE⟩ := order_pow_two hr ha hx h
  have : Fact r.Prime := ⟨hr⟩
  have hb1 : b ≤ 1 := by
    by_contra hlt
    have : 4 ∣ E + 1 := dvd_trans (pow_dvd_pow 2 (by omega : 2 ≤ b)) hbE
    omega
  have hsq : (x : ZMod r) ^ 2 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hb]
    exact pow_dvd_pow 2 hb1
  rcases sq_eq_one_iff.1 hsq with h1 | h1
  · exact hx1 (mod_eq_one_of_cast h1)
  · apply hxm
    have h2 : ((x + 1 : ℕ) : ZMod r) = 0 := by push_cast; rw [h1]; ring
    have h3 := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ r).1 h2)
    have hr2 := hr.two_le
    have hxlt := Nat.mod_lt x hr.pos
    rw [Nat.add_mod, Nat.one_mod_eq_one.2 (by omega)] at h3
    rcases Nat.lt_or_ge (x % r + 1) r with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at h3; omega
    · omega

/-- Decomposition: `v_r(N) = ∑_{x ∈ primeFactors N} v_r(σ(x^{v_x(N)}))` for an odd perfect `N`
and a prime `r ≠ 2`. -/
theorem v_decomp {N r : ℕ} (hN : N.Perfect) (hr2 : r ≠ 2) :
    N.factorization r =
      ∑ x ∈ N.primeFactors, (σ 1 (x ^ N.factorization x)).factorization r := by
  have hN0 : N ≠ 0 := hN.2.ne'
  have hσN : σ 1 N = 2 * N := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).1 hN
  have hmul : σ 1 N = ∏ x ∈ N.primeFactors, σ 1 (x ^ N.factorization x) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (σ 1) hN0]
    rfl
  have h2 : (2 * N).factorization r = N.factorization r := by
    rw [Nat.factorization_mul (by norm_num) hN0]
    simp only [FunLike.coe_add, Pi.add_apply]
    have : (2 : ℕ).factorization r = 0 := by
      rw [Nat.Prime.factorization Nat.prime_two]; simp [Ne.symm hr2]
    omega
  rw [← h2, ← hσN, hmul, Nat.factorization_prod]
  · simp
  · intro x hx
    exact (sigma_pp_pos (Nat.prime_of_mem_primeFactors hx)).ne'

end Opn.Val
