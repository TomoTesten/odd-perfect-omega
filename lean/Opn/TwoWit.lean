import Opn.Nonfer

/-!
# Two witnesses per level (VRN, base `x ≢ 1 (mod r)`)

Let `r` be an odd prime, `x ≥ 3` odd with `x ≢ 1 (mod r)`, `0 < h < r` and `x^h ≡ 1 (mod r)`.
For every level `i` with `h r^(i+1) ∣ E + 1` there are two distinct primes `q` dividing `σ(x^E)`
with `ord_q(x^h) = r^(i+1)`:

* `q₂ ∣ G₂ = 1 + A + ⋯ + A^(r-1)`, `A = x^(r^i)`: then `ord_q₂(x) = r^(i+1)` (`Opn.Val.orderOf_eq`),
  and `q₂ ∣ A^r - 1`;
* `q₁ ∣ G₁ = 1 + y + ⋯ + y^(r-1)`, `y = A^h`, with `q₁ ≠ r` and `q₁ ∤ A^r - 1`.  It exists because
  otherwise `G₁ ∣ r (A^r - 1)` (for a prime `p ≠ r` of `G₁` dividing `A^r - 1`, LTE gives
  `v_p(G₁) = v_p((A^r)^h - 1) = v_p(A^r - 1)`, and `v_r(G₁) = 1`), while `G₁ > y^(r-1) ≥ r A^r`.

So the level count of `Opn.Val.v_sigma_ord_le_lev` improves to `t + #{q ≡ 1 (mod r^(t+1))} / 2`.
-/

namespace Opn.Val

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

theorem le_three_pow_sub_two : ∀ r : ℕ, 3 ≤ r → r ≤ 3 ^ (r - 2) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 3 ^ (n + 1 - 2) = 3 * 3 ^ (n - 2) := by
      rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ]; ring
    rw [this]; omega

theorem geom_mul {y : ℕ} (hy : 1 ≤ y) (n : ℕ) :
    (∑ t ∈ range n, y ^ t) * (y - 1) = y ^ n - 1 := by
  have h1 : 1 ≤ y ^ n := Nat.one_le_pow _ _ hy
  zify [hy, h1]
  exact geom_sum_mul (y : ℤ) n

/-- the new prime: a prime `q ≠ r` of `1 + y + ⋯ + y^(r-1)`, `y = A^h`, that does not divide
`A^r - 1`. -/
theorem exists_new_prime {r A h : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hA : 3 ≤ A)
    (hh2 : 2 ≤ h) (hhr : h < r) (hAh : A ^ h % r = 1) :
    ∃ q, q.Prime ∧ q ∣ ∑ t ∈ range r, (A ^ h) ^ t ∧ q ≠ r ∧ ¬ q ∣ A ^ r - 1 := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  set y := A ^ h with hyd
  set G := ∑ t ∈ range r, y ^ t with hG
  have hy2 : 2 ≤ y := le_trans (by omega) (Nat.le_self_pow (by omega) A)
  have hG0 : 0 < G := Finset.sum_pos (fun i _ => pow_pos (by omega) i) (by simp [hr.ne_zero])
  have hAr1 : 1 ≤ A ^ r := Nat.one_le_pow _ _ (by omega)
  -- size: G > r (A^r - 1)
  have hsize : r * (A ^ r - 1) < G := by
    have hs : G = (∑ t ∈ range (r - 1), y ^ t) + y ^ (r - 1) := by
      rw [hG, ← Finset.sum_range_succ, Nat.sub_add_cancel (by omega)]
    have h1 : 1 ≤ ∑ t ∈ range (r - 1), y ^ t := by
      have : y ^ 0 ≤ ∑ t ∈ range (r - 1), y ^ t :=
        Finset.single_le_sum (f := fun t => y ^ t) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 (by omega))
      simpa using this
    have h2 : A ^ r * r ≤ y ^ (r - 1) := by
      have e1 : A ^ r * A ^ (r - 2) = A ^ (2 * (r - 1)) := by
        rw [← pow_add]; congr 1; omega
      have e2 : A ^ (2 * (r - 1)) ≤ y ^ (r - 1) := by
        rw [hyd, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hh2)
      have e3 : r ≤ A ^ (r - 2) :=
        le_trans (le_three_pow_sub_two r hr3) (Nat.pow_le_pow_left hA _)
      calc A ^ r * r ≤ A ^ r * A ^ (r - 2) := Nat.mul_le_mul_left _ e3
        _ = A ^ (2 * (r - 1)) := e1
        _ ≤ y ^ (r - 1) := e2
    have : r * (A ^ r - 1) ≤ A ^ r * r := by
      rw [mul_comm (A ^ r) r]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega
  by_contra hne
  push Not at hne
  have hAr0 : A ^ r - 1 ≠ 0 := by
    have : 3 ≤ A ^ r := le_trans hA (Nat.le_self_pow (by omega) A)
    omega
  have hdvd : G ∣ r * (A ^ r - 1) := by
    rw [← Nat.factorization_le_iff_dvd hG0.ne' (Nat.mul_ne_zero hr.ne_zero hAr0)]
    intro p
    rw [Nat.factorization_mul hr.ne_zero hAr0, Finsupp.add_apply]
    by_cases hpG : p ∣ G
    swap
    · rw [Nat.factorization_eq_zero_of_not_dvd hpG]; exact Nat.zero_le _
    by_cases hpP : p.Prime
    swap
    · rw [Nat.factorization_eq_zero_of_not_prime _ hpP]; exact Nat.zero_le _
    by_cases hpr : p = r
    · subst hpr
      have hyr : y % p = 1 := hAh
      rw [hG, v_geom_eq_one hr hr2 hy2 hyr, hr.factorization_self]
      omega
    · have hpA := hne p hpP hpG hpr
      have : Fact p.Prime := ⟨hpP⟩
      have hord : orderOf (y : ZMod p) = r := by
        have := orderOf_eq (x := y) (n := 0) hr hpr (by simpa using hpG) (by simpa using hy2)
        simpa using this
      have hrp : r ∣ p - 1 := by
        have hy0 : (y : ZMod p) ≠ 0 := by
          intro h0
          have := pow_orderOf_eq_one (y : ZMod p)
          rw [hord, h0, zero_pow hr.ne_zero] at this
          exact zero_ne_one this
        rw [← hord]; exact ZMod.orderOf_dvd_card_sub_one hy0
      have hpgt : r < p := by
        have := Nat.le_of_dvd (by have := hpP.two_le; omega) hrp
        omega
      have hph : ¬ p ∣ h := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
      have hp2 : p ≠ 2 := by omega
      have hpy : ¬ p ∣ y - 1 := by
        intro hd
        have h1 : (y : ZMod p) = 1 := by
          have := (ZMod.natCast_eq_zero_iff _ p).2 hd
          rw [Nat.cast_sub (by omega)] at this
          push_cast at this
          exact sub_eq_zero.1 this
        rw [h1, orderOf_one] at hord
        omega
      have hpAr : ¬ p ∣ A ^ r := by
        intro hd
        have h1 : p ∣ A ^ r - (A ^ r - 1) := Nat.dvd_sub hd hpA
        rw [Nat.sub_sub_self hAr1] at h1
        exact hpP.one_lt.ne' (Nat.dvd_one.1 h1)
      have hL := Nat.multiplicity_pow_sub_pow (p := p) (x := A ^ r) (y := 1)
        (hpP.odd_of_ne_two hp2) (by omega) (by simpa using hpA) (by simpa using hpAr)
        (n := h) (by omega)
      simp only [one_pow] at hL
      have hL' : ((A ^ r) ^ h - 1).factorization p = (A ^ r - 1).factorization p := by
        rw [Nat.factorization_def _ hpP, Nat.factorization_def _ hpP]
        show multiplicity p _ = multiplicity p _
        rw [hL, multiplicity_eq_zero_of_not_dvd hph, add_zero]
      have hGy := geom_mul (y := y) (by omega) r
      have hyr' : y ^ r = (A ^ r) ^ h := by rw [hyd, ← pow_mul, ← pow_mul, mul_comm]
      have hy10 : y - 1 ≠ 0 := by omega
      have hfac : (G * (y - 1)).factorization p = G.factorization p + (y - 1).factorization p := by
        rw [Nat.factorization_mul hG0.ne' hy10]; rfl
      rw [hGy, hyr', hL', Nat.factorization_eq_zero_of_not_dvd hpy, add_zero] at hfac
      omega
  have := Nat.le_of_dvd (Nat.mul_pos hr.pos (by omega)) hdvd
  omega

/-- two witnesses per level: the level count of `v_sigma_ord_le_lev` halves. -/
theorem v_sigma_ord_le_lev2 {r x E h : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hx : x.Prime) (hx3 : 3 ≤ x)
    (hx1 : x % r ≠ 1) (hh : 0 < h) (hhr : h < r) (hxh : x ^ h % r = 1) (hhE : h ∣ E + 1) (S : Finset ℕ) (t : ℕ)
    (hS : ∀ q, q.Prime → q ∣ σ 1 (x ^ E) → q % r = 1 → q ∈ S) :
    (σ 1 (x ^ E)).factorization r ≤ (x ^ h - 1).factorization r +
      (t + (S.filter (fun q => q % r ^ (t + 1) = 1 ∧ q ≠ x)).card / 2) := by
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
  have hprops : ∀ i, i < j → ∀ q, q.Prime → orderOf ((x ^ h : ℕ) : ZMod q) = r ^ (i + 1) →
      q ∈ S ∧ q % r = 1 ∧ q ≠ x := by
    intro i hi q hq hord
    have : Fact q.Prime := ⟨hq⟩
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
    exact ⟨hS q hq hqs hqm, hqm, hqx⟩
  have hh2 : 2 ≤ h := by
    by_contra h1
    have : h = 1 := by omega
    subst this
    simp at hxh
    exact hx1 hxh
  have hcop : Nat.Coprime r h :=
    (Nat.Prime.coprime_iff_not_dvd hr).2 (fun hd => by have := Nat.le_of_dvd hh hd; omega)
  have key2 : ∀ i, i < j → ∃ q1 q2, q1.Prime ∧ q2.Prime ∧ q1 ≠ q2 ∧
      orderOf ((x ^ h : ℕ) : ZMod q1) = r ^ (i + 1) ∧
      orderOf ((x ^ h : ℕ) : ZMod q2) = r ^ (i + 1) := by
    intro i hi
    set A := x ^ r ^ i with hA
    have hA3 : 3 ≤ A := le_trans hx3 (Nat.le_self_pow (pow_ne_zero _ hr.ne_zero) x)
    have hAx : A ^ h = (x ^ h) ^ r ^ i := by rw [hA, ← pow_mul, ← pow_mul, mul_comm]
    have hAh : A ^ h % r = 1 := by
      rw [hAx, Nat.pow_mod, hxh, one_pow, Nat.one_mod_eq_one.2 (by omega)]
    obtain ⟨q1, hq1, hq1d, hq1r, hq1A⟩ := exists_new_prime hr hr2 hA3 hh2 hhr hAh
    have hy : 2 ≤ (x ^ h) ^ r ^ i := by
      rw [← hAx]; exact le_trans (by omega) (Nat.le_self_pow (by omega) A)
    have hord1 : orderOf ((x ^ h : ℕ) : ZMod q1) = r ^ (i + 1) := by
      have : Fact q1.Prime := ⟨hq1⟩
      exact orderOf_eq (x := x ^ h) (n := i) hr hq1r (by rw [← hAx]; exact hq1d) hy
    set G2 := ∑ t ∈ range r, A ^ t with hG2
    have hmul := geom_mul (y := A) (by omega) r
    rw [← hG2] at hmul
    have hG2ge : 2 ≤ G2 := by
      have : A ^ 1 ≤ G2 := Finset.single_le_sum (f := fun t => A ^ t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
      simp only [pow_one] at this
      omega
    have hrG2 : ¬ r ∣ G2 := by
      intro hd
      have h1 : r ∣ A ^ r - 1 := hmul ▸ dvd_mul_of_dvd_left hd _
      have : Fact r.Prime := ⟨hr⟩
      have hz : (A : ZMod r) ^ r = 1 := by
        have := (ZMod.natCast_eq_zero_iff _ r).2 h1
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))] at this
        push_cast at this
        exact sub_eq_zero.1 this
      have e : (A : ZMod r) ^ r = (x : ZMod r) := by
        rw [hA]; push_cast; rw [← pow_mul, ← pow_succ, ZMod.pow_card_pow]
      rw [e] at hz
      apply hx1
      have := (ZMod.natCast_eq_natCast_iff' x 1 r).1 (by simpa using hz)
      rw [this, Nat.one_mod_eq_one.2 hr.one_lt.ne']
    set q2 := G2.minFac with hq2d
    have hq2 : q2.Prime := Nat.minFac_prime (by omega)
    have hq2G : q2 ∣ G2 := Nat.minFac_dvd G2
    have hq2r : q2 ≠ r := fun he => hrG2 (he ▸ hq2G)
    have hAge : 2 ≤ x ^ r ^ i := by rw [← hA]; omega
    have hordx : orderOf (x : ZMod q2) = r ^ (i + 1) := by
      have : Fact q2.Prime := ⟨hq2⟩
      exact orderOf_eq (x := x) (n := i) hr hq2r hq2G hAge
    have hord2 : orderOf ((x ^ h : ℕ) : ZMod q2) = r ^ (i + 1) := by
      push_cast
      rw [orderOf_pow' _ (by omega : h ≠ 0), hordx, (Nat.Coprime.pow_left (i + 1) hcop).gcd_eq_one,
        Nat.div_one]
    have hq2A : q2 ∣ A ^ r - 1 := hmul ▸ dvd_mul_of_dvd_left hq2G _
    have hne : q1 ≠ q2 := fun he => hq1A (he ▸ hq2A)
    exact ⟨q1, q2, hq1, hq2, hne, hord1, hord2⟩
  choose! f1 f2 hf using key2
  set D := (Finset.Ico t j) ×ˢ (Finset.univ : Finset Bool) with hD
  let g : ℕ × Bool → ℕ := fun p => cond p.2 (f1 p.1) (f2 p.1)
  have hgp : ∀ p ∈ D, p.1 < j ∧ (g p).Prime ∧
      orderOf ((x ^ h : ℕ) : ZMod (g p)) = r ^ (p.1 + 1) := by
    rintro ⟨a, b⟩ hp
    have ha := (Finset.mem_Ico.1 (Finset.mem_product.1 hp).1)
    obtain ⟨h1, h2, -, h4, h5⟩ := hf a ha.2
    cases b
    · exact ⟨ha.2, h2, h5⟩
    · exact ⟨ha.2, h1, h4⟩
  have hmaps : ∀ p ∈ D, g p ∈ S.filter (fun q => q % r ^ (t + 1) = 1 ∧ q ≠ x) := by
    intro p hp
    obtain ⟨hpj, hq, hord⟩ := hgp p hp
    have hta := (Finset.mem_Ico.1 (Finset.mem_product.1 hp).1).1
    obtain ⟨hS', -, hne⟩ := hprops p.1 hpj (g p) hq hord
    have hd := dvd_sub_one_of_orderOf hq hord (by positivity)
    have hd2 : r ^ (t + 1) ∣ g p - 1 := dvd_trans (pow_dvd_pow r (by omega)) hd
    have hq2 := hq.two_le
    have hM : 1 < r ^ (t + 1) := Nat.one_lt_pow (Nat.succ_ne_zero t) hr.one_lt
    refine Finset.mem_filter.2 ⟨hS', ?_, hne⟩
    obtain ⟨c, hc⟩ := hd2
    have : g p = r ^ (t + 1) * c + 1 := by omega
    rw [this, Nat.mul_add_mod]; exact Nat.one_mod_eq_one.2 hM.ne'
  have hinj : Set.InjOn g (D : Set (ℕ × Bool)) := by
    rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' hab
    obtain ⟨hpj, -, ho⟩ := hgp _ hp
    obtain ⟨hpj', -, ho'⟩ := hgp _ hp'
    have ho2 : orderOf ((x ^ h : ℕ) : ZMod (g (a, b))) = r ^ (a' + 1) := by rw [hab]; exact ho'
    have haa : a = a' := by
      have := Nat.pow_right_injective hr.two_le (ho.symm.trans ho2)
      omega
    subst haa
    have hne := (hf a hpj).2.2.1
    have hab' : cond b (f1 a) (f2 a) = cond b' (f1 a) (f2 a) := hab
    cases b <;> cases b'
    · rfl
    · exact absurd (show f2 a = f1 a from hab') (Ne.symm hne)
    · exact absurd (show f1 a = f2 a from hab') hne
    · rfl
  have hcard := Finset.card_le_card_of_injOn g hmaps hinj
  rw [hD, Finset.card_product, Nat.card_Ico, Finset.card_univ, Fintype.card_bool] at hcard
  omega

end Opn.Val
