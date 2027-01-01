import Opn.VruRule
import Opn.Nonfer
import Opn.TwoWit

/-!
# The VRN rule (valuation count for a listed prime `r` in `K`)

`nfOk k st r n P ls ws` holds when `r ≥ 3` is listed and the count
`B + u (n - 1 + m) < emin(r)` (`u` unlisted primes, `m = vrM`) forces an unlisted prime `x` with
`x ≢ 1 (mod r)`, `x^H ≡ 1 (mod r)` and `r^n ∣ x^H - 1`, where `H = nfH r su` is the odd part of
`r - 1` (doubled if the special prime is not listed): every order of a contributing base divides
`H` (Euler form).  The class `a = x mod r` is covered by a lift `z ∈ ls` (`z ≡ a (mod r)`,
`z^H ≡ 1 (mod r^n)`, `z < r^n`), so `x ≡ z (mod r^n)` (unique lift, `Opn.Val.lift_modEq`) and
`x ≥ max(q0, z) ≥ P`.  The rule closes the state as VRU does, with `x` in place of the special
prime.  This is the kernel form of Nielsen (2007), Lemmas 11–13 and Proposition 14; the orders
`ord_r(x)` appear only in the proof.
-/

namespace Opn.Cert

open ArithmeticFunction Finset Opn
open scoped ArithmeticFunction.sigma

/-- least `d` in `[d0, d0 + f)` with `a^d ≡ 1 (mod r)`, else `0` (used in proofs only). -/
def ordLoop (a r : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, d => if powMod a d r == 1 then d else ordLoop a r f (d + 1)

/-- the multiplicative order of `a` mod `r` (`0` if none is found below `r + 1`). -/
def ordR (a r : Nat) : Nat := ordLoop a r r 1

theorem ordLoop_spec (a r : Nat) : ∀ (f d0 : Nat), 0 < d0 → 0 < ordLoop a r f d0 →
    d0 ≤ ordLoop a r f d0 ∧ a ^ ordLoop a r f d0 % r = 1 ∧
      ∀ d, d0 ≤ d → d < ordLoop a r f d0 → a ^ d % r ≠ 1
  | 0, d0, _, h => by simp [ordLoop] at h
  | f + 1, d0, hd0, h => by
    unfold ordLoop at h ⊢
    split_ifs with h1
    · simp only [beq_iff_eq] at h1
      rw [powMod_eq] at h1
      exact ⟨le_refl _, h1, fun d hd hd' => by omega⟩
    · rw [if_neg h1] at h
      obtain ⟨h2, h3, h4⟩ := ordLoop_spec a r f (d0 + 1) (by omega) h
      refine ⟨by omega, h3, fun d hd hd' => ?_⟩
      rcases Nat.eq_or_lt_of_le hd with rfl | hlt
      · simp only [beq_iff_eq] at h1; rwa [powMod_eq] at h1
      · exact h4 d hlt hd'

theorem ordR_spec {a r : Nat} (h : 0 < ordR a r) :
    a ^ ordR a r % r = 1 ∧ ∀ d, 0 < d → d < ordR a r → a ^ d % r ≠ 1 := by
  obtain ⟨-, h2, h3⟩ := ordLoop_spec a r r 1 (by norm_num) h
  exact ⟨h2, fun d hd hd' => h3 d hd hd'⟩

theorem ordLoop_pos (a r : Nat) : ∀ (f d0 j : Nat), 0 < d0 → d0 ≤ j → j < d0 + f →
    a ^ j % r = 1 → 0 < ordLoop a r f d0
  | 0, d0, j, _, h1, h2, _ => by omega
  | f + 1, d0, j, hd0, h1, h2, h3 => by
    unfold ordLoop
    split_ifs with h
    · omega
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exfalso; apply h; simp only [beq_iff_eq]; rw [powMod_eq]; exact h3
      · exact ordLoop_pos a r f (d0 + 1) j (by omega) (by omega) (by omega) h3

/-- for `a` coprime to the prime `r`, `0 < ordR a r ≤ r - 1`. -/
theorem ordR_pos_le {r a : Nat} (hr : r.Prime) (ha : ¬ r ∣ a) :
    0 < ordR a r ∧ ordR a r ≤ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hF : a ^ (r - 1) % r = 1 := by
    have h1 : (a : ZMod r) ^ (r - 1) = 1 :=
      ZMod.pow_card_sub_one_eq_one (by rwa [Ne, ZMod.natCast_eq_zero_iff])
    have := (ZMod.natCast_eq_natCast_iff' (a ^ (r - 1)) 1 r).1 (by push_cast; exact h1)
    rw [this, Nat.one_mod_eq_one.2 hr.one_lt.ne']
  have hr2 := hr.two_le
  have h0 : 0 < ordR a r := ordLoop_pos a r r 1 (r - 1) (by omega) (by omega) (by omega) hF
  refine ⟨h0, ?_⟩
  by_contra hlt
  exact (ordR_spec h0).2 (r - 1) (by omega) (by omega) hF

/-- `ordR` computes the order in `ZMod r`. -/
theorem orderOf_eq_ordR {r x : Nat} (hr : 1 < r) (h : 0 < ordR (x % r) r) :
    orderOf (x : ZMod r) = ordR (x % r) r := by
  obtain ⟨h1, h2⟩ := ordR_spec h
  have key : ∀ d, ((x : ZMod r) ^ d = 1 ↔ (x % r) ^ d % r = 1) := by
    intro d
    rw [← Nat.pow_mod, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    rw [Nat.one_mod_eq_one.2 (by omega)]
  rw [orderOf_eq_iff h]
  exact ⟨(key _).2 h1, fun d hd hd0 => by rw [Ne, key]; exact h2 d hd0 hd⟩

theorem vPowLoop_spec (x d r : Nat) (hr : 1 < r) (hx : 0 < x) :
    ∀ (f c0 c : Nat), vPowLoop x d r f c0 = some c → ¬ r ^ (c + 1) ∣ x ^ d - 1
  | 0, c0, c, h => by simp [vPowLoop] at h
  | f + 1, c0, c, h => by
    unfold vPowLoop at h
    split_ifs at h with h1
    · simp only [Option.some.injEq] at h
      subst h
      simp only [bne_iff_ne, ne_eq] at h1
      rw [powMod_eq] at h1
      intro hd
      apply h1
      have hM : 1 < r ^ (c0 + 1) := Nat.one_lt_pow (by omega) hr
      have h1' : 1 ≤ x ^ d := Nat.one_le_pow _ _ hx
      obtain ⟨q, hq⟩ := hd
      have : x ^ d = r ^ (c0 + 1) * q + 1 := by omega
      rw [this, Nat.mul_add_mod, Nat.one_mod_eq_one.2 (by omega)]
    · exact vPowLoop_spec x d r hr hx f (c0 + 1) c h


theorem oddPart_mul (n : ℕ) : ∃ j, n = 2 ^ j * oddPart n := by
  unfold oddPart; exact stripAll_spec _ n 2

theorem dvd_oddPart {d n : ℕ} (hd : d ∣ n) (hodd : d % 2 = 1) : d ∣ oddPart n := by
  obtain ⟨j, hj⟩ := oddPart_mul n
  have hc : Nat.Coprime d (2 ^ j) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  rw [hj, mul_comm] at hd
  exact hc.dvd_of_dvd_mul_right hd

theorem nfH_dvd {r d : ℕ} (hd : d ∣ r - 1) (ev : Bool) (hev : ev = true → d % 2 = 1)
    (h4 : d % 4 ≠ 0) : d ∣ nfH r ev := by
  unfold nfH
  cases ev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases Nat.even_or_odd d with ⟨d', hd'⟩ | ho
    · have hd'o : d' % 2 = 1 := by omega
      have : d' ∣ r - 1 := dvd_trans ⟨2, by omega⟩ hd
      have := dvd_oddPart this hd'o
      rw [hd', ← two_mul]
      exact Nat.mul_dvd_mul_left 2 this
    · exact dvd_mul_of_dvd_right (dvd_oddPart hd (Nat.odd_iff.1 ho)) 2
  · simp only [↓reduceIte]
    exact dvd_oddPart hd (hev rfl)

theorem not_dvd_nfH {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (ev : Bool) : ¬ r ∣ nfH r ev := by
  intro h
  obtain ⟨j, hj⟩ := oddPart_mul (r - 1)
  have h1 : nfH r ev ∣ 2 * (r - 1) := by
    unfold nfH
    split_ifs
    · exact dvd_mul_of_dvd_right ⟨2 ^ j, by rw [mul_comm]; exact hj⟩ 2
    · exact Nat.mul_dvd_mul_left 2 ⟨2 ^ j, by rw [mul_comm]; exact hj⟩
  have h2 := dvd_trans h h1
  rcases (Nat.Prime.dvd_mul hr).1 h2 with h3 | h3
  · have := Nat.le_of_dvd (by norm_num) h3; omega
  · have := Nat.le_of_dvd (by omega) h3; omega

theorem pow_sub_one_dvd {x d H : ℕ} (h : d ∣ H) : x ^ d - 1 ∣ x ^ H - 1 := by
  obtain ⟨c, rfl⟩ := h
  rw [pow_mul]
  simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (x ^ d) 1 c

theorem not_dvd_mod_of_prime {r x : ℕ} (hr : r.Prime) (hx : x.Prime) (hne : x ≠ r) :
    ¬ r ∣ x % r := by
  intro hd
  have h0 : x % r = 0 := by
    have := Nat.mod_lt x hr.pos
    obtain ⟨t, ht⟩ := hd
    rcases t with _ | t
    · omega
    · have : r * (t + 1) ≥ r := Nat.le_mul_of_pos_right r (by omega)
      omega
  have hrx : r ∣ x := Nat.dvd_of_mod_eq_zero h0
  exact hne ((Nat.prime_dvd_prime_iff_eq hr hx).1 hrx).symm

theorem rep4_le {x z M j : ℕ} (hxM : x = M * j + z) (hx4 : x % 4 = 1) (hM : M % 2 = 1) :
    rep4 z M ≤ x := by
  unfold rep4
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with h | h | h | h
  · subst h; simp only [mul_zero, zero_add] at hxM; split_ifs <;> omega
  · subst h; simp only [mul_one] at hxM; split_ifs <;> omega
  · subst h; split_ifs <;> omega
  · have : M * 3 ≤ M * j := Nat.mul_le_mul_left M h
    split_ifs <;> omega

theorem nfCov_spec {r : ℕ} {su : Bool} {f a : ℕ} {ls : List ℕ} (h : nfCov r su f a ls = true) :
    ∀ b, a ≤ b → b < a + f → nfIncl r su b = true → ∃ z ∈ ls, z % r = b := by
  induction f generalizing a ls with
  | zero => intro b h1 h2; omega
  | succ f ih =>
    intro b h1 h2 hb
    unfold nfCov at h
    split_ifs at h with hi
    · match ls, h with
      | z :: t, h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
        · exact ⟨z, List.mem_cons_self .., h.1⟩
        · obtain ⟨w, hw, hw'⟩ := ih h.2 b (by omega) (by omega) hb
          exact ⟨w, List.mem_cons_of_mem _ hw, hw'⟩
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact absurd hb hi
      · exact ih h b (by omega) (by omega) hb

section
variable {k : ℕ} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

omit hS in
/-- `r ∣ σ(x^E)` forces `ord_r(x) ∣ E + 1`. -/
theorem ord_dvd_of_dvd_sigma {r x : ℕ} (hr : r.Prime) (hx : x ∈ N.primeFactors)
    (h0 : 0 < ordR (x % r) r) (hd : r ∣ σ 1 (x ^ N.factorization x)) :
    ordR (x % r) r ∣ N.factorization x + 1 := by
  have hxP := Nat.prime_of_mem_primeFactors hx
  have hm := Opn.Val.sigma_pp_mul (E := N.factorization x) hxP
  have h1 : r ∣ x ^ (N.factorization x + 1) - 1 := hm ▸ dvd_mul_of_dvd_left hd _
  have : Fact r.Prime := ⟨hr⟩
  have hz : (x : ZMod r) ^ (N.factorization x + 1) = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ r).2 h1
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hxP.pos)] at this
    push_cast at this
    exact sub_eq_zero.1 this
  rw [← orderOf_eq_ordR hr.one_lt h0]
  exact orderOf_dvd_of_pow_eq_one hz

/-- `r ∣ σ(x^E)` forces `ord_r(x) ∣ H` (Euler form: `4 ∤ E + 1`, and `E + 1` odd when `ev`). -/
theorem ord_dvd_nfH {r x : ℕ} (hr : r.Prime) (hx : x ∈ N.primeFactors) (hxr : ¬ r ∣ x % r)
    (hd : r ∣ σ 1 (x ^ N.factorization x)) (ev : Bool)
    (hev : ev = true → N.factorization x % 2 = 0) :
    0 < ordR (x % r) r ∧ ordR (x % r) r ∣ nfH r ev := by
  obtain ⟨h0, -⟩ := ordR_pos_le hr hxr
  have hdE := ord_dvd_of_dvd_sigma hr hx h0 hd
  have : Fact r.Prime := ⟨hr⟩
  have hx0 : (x : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h'
    exact hxr (by rw [Nat.mod_eq_zero_of_dvd h']; exact dvd_zero r)
  have hdr : ordR (x % r) r ∣ r - 1 := by
    rw [← orderOf_eq_ordR hr.one_lt h0]
    exact ZMod.orderOf_dvd_card_sub_one hx0
  obtain ⟨c, hc⟩ := hdE
  refine ⟨h0, nfH_dvd hdr ev ?_ ?_⟩
  · intro he
    have := hev he
    by_contra hne
    have : 2 ∣ N.factorization x + 1 := by
      rw [hc]; exact dvd_mul_of_dvd_left (by omega) _
    omega
  · intro h4
    have h4' : 4 ∣ N.factorization x + 1 := by
      rw [hc]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h4) _
    by_cases hodd : N.factorization x % 2 = 1
    · have := (odd_exp_mod4 hS.odd hS.perf hodd).2
      omega
    · omega

/-- general term bound for `x ≢ 1 (mod r)`: `v_r(σ(x^E)) ≤ v_r(x^d - 1) + m`, `d = ord_r(x)`. -/
theorem nf_term_le {r x : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hx : x ∈ N.primeFactors)
    (hx1 : x % r ≠ 1) (h0 : 0 < ordR (x % r) r) :
    (σ 1 (x ^ N.factorization x)).factorization r ≤
      (x ^ ordR (x % r) r - 1).factorization r + vrM k st r := by
  have hxP := Nat.prime_of_mem_primeFactors hx
  by_cases hd : r ∣ σ 1 (x ^ N.factorization x)
  · have hdE := ord_dvd_of_dvd_sigma hr hx h0 hd
    have hxh : x ^ ordR (x % r) r % r = 1 := by
      rw [Nat.pow_mod]; exact (ordR_spec h0).1
    have hle := Opn.Val.v_sigma_ord_le hr (by omega) hxP hx1 h0 hxh hdE N.primeFactors
      (fun q hq hqd hqm => sigma_prime_mem hS hx hq hqd hqm hr3)
    have hsub : N.primeFactors.filter (fun q => q % r = 1 ∧ q ≠ x) ⊆
        N.primeFactors.filter fun q => q % r = 1 := by
      intro q hq
      simp only [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, hq.2.1⟩
    have h1 := Finset.card_le_card hsub
    have := card_mod_one_le hS r
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega

/-- the term with the fixed exponent `H`: `r^(c+1) ∤ x^H - 1` gives `v_r(σ(x^E)) ≤ c + m`. -/
theorem nf_term_H_le {r x c : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hx : x ∈ N.primeFactors)
    (hx1 : x % r ≠ 1) (hxr : ¬ r ∣ x % r) (ev : Bool)
    (hev : ev = true → N.factorization x % 2 = 0) (hc : ¬ r ^ (c + 1) ∣ x ^ nfH r ev - 1) :
    (σ 1 (x ^ N.factorization x)).factorization r ≤ c + vrM k st r := by
  have hxP := Nat.prime_of_mem_primeFactors hx
  by_cases hd : r ∣ σ 1 (x ^ N.factorization x)
  · obtain ⟨h0, hdH⟩ := ord_dvd_nfH hS hr hx hxr hd ev hev
    have hle := nf_term_le hS hr hr3 hx hx1 h0
    have hne0 : x ^ ordR (x % r) r - 1 ≠ 0 := by
      have : 2 ≤ x ^ ordR (x % r) r := le_trans hxP.two_le (Nat.le_self_pow (by omega) x)
      omega
    have hv : (x ^ ordR (x % r) r - 1).factorization r ≤ c := by
      by_contra hlt
      exact hc (dvd_trans ((hr.pow_dvd_iff_le_factorization hne0).2 (by omega))
        (pow_sub_one_dvd hdH))
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega

/-- level form of `nf_term_le`. -/
theorem nf_term_le_lev {r x : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hx : x ∈ N.primeFactors)
    (hx1 : x % r ≠ 1) (h0 : 0 < ordR (x % r) r) (t : ℕ) :
    (σ 1 (x ^ N.factorization x)).factorization r ≤ (x ^ ordR (x % r) r - 1).factorization r +
      (t + (N.primeFactors.filter fun q => q % r ^ (t + 1) = 1 ∧ q ≠ x).card) := by
  have hxP := Nat.prime_of_mem_primeFactors hx
  by_cases hd : r ∣ σ 1 (x ^ N.factorization x)
  · have hdE := ord_dvd_of_dvd_sigma hr hx h0 hd
    have hxh : x ^ ordR (x % r) r % r = 1 := by
      rw [Nat.pow_mod]; exact (ordR_spec h0).1
    exact Opn.Val.v_sigma_ord_le_lev hr (by omega) hxP hx1 h0 hxh hdE N.primeFactors t
      (fun q hq hqd hqm => sigma_prime_mem hS hx hq hqd hqm hr3)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega

/-- level form of `nf_term_H_le`. -/
theorem nf_term_H_le_lev {r x c : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hx : x ∈ N.primeFactors)
    (hx1 : x % r ≠ 1) (hxr : ¬ r ∣ x % r) (ev : Bool)
    (hev : ev = true → N.factorization x % 2 = 0) (hc : ¬ r ^ (c + 1) ∣ x ^ nfH r ev - 1) (t : ℕ) :
    (σ 1 (x ^ N.factorization x)).factorization r ≤
      c + (t + (N.primeFactors.filter fun q => q % r ^ (t + 1) = 1 ∧ q ≠ x).card) := by
  have hxP := Nat.prime_of_mem_primeFactors hx
  by_cases hd : r ∣ σ 1 (x ^ N.factorization x)
  · obtain ⟨h0, hdH⟩ := ord_dvd_nfH hS hr hx hxr hd ev hev
    have hle := nf_term_le_lev hS hr hr3 hx hx1 h0 t
    have hne0 : x ^ ordR (x % r) r - 1 ≠ 0 := by
      have : 2 ≤ x ^ ordR (x % r) r := le_trans hxP.two_le (Nat.le_self_pow (by omega) x)
      omega
    have hv : (x ^ ordR (x % r) r - 1).factorization r ≤ c := by
      by_contra hlt
      exact hc (dvd_trans ((hr.pow_dvd_iff_le_factorization hne0).2 (by omega))
        (pow_sub_one_dvd hdH))
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega

omit hS in
theorem levB2_ge {K : List Entry} {xp r u ℓ : ℕ} :
    ∀ T, (∀ t, ℓ ≤ t + (levCnt K xp (r ^ (t + 1)) + u) / 2) → ℓ ≤ levB2 K xp r u T
  | 0, h => by simpa [levB2] using h 0
  | T + 1, h => by
    unfold levB2
    exact le_min (levB2_ge T h) (h (T + 1))

theorem three_le_of_mem {x : ℕ} (hx : x ∈ N.primeFactors) : 3 ≤ x := by
  have hxp := Nat.prime_of_mem_primeFactors hx
  have h2 : x ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.2 hS.odd) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hx))
  have := hxp.two_le
  omega

/-- two-witness form of `nf_term_le_lev`. -/
theorem nf_term_le_lev2 {r x : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hx : x ∈ N.primeFactors)
    (hx1 : x % r ≠ 1) (hxr : ¬ r ∣ x % r) (h0 : 0 < ordR (x % r) r) (t : ℕ) :
    (σ 1 (x ^ N.factorization x)).factorization r ≤ (x ^ ordR (x % r) r - 1).factorization r +
      (t + (N.primeFactors.filter fun q => q % r ^ (t + 1) = 1 ∧ q ≠ x).card / 2) := by
  have hxP := Nat.prime_of_mem_primeFactors hx
  by_cases hd : r ∣ σ 1 (x ^ N.factorization x)
  · have hdE := ord_dvd_of_dvd_sigma hr hx h0 hd
    have hxh : x ^ ordR (x % r) r % r = 1 := by
      rw [Nat.pow_mod]; exact (ordR_spec h0).1
    have hlt : ordR (x % r) r < r := by
      have := (ordR_pos_le hr hxr).2; omega
    exact Opn.Val.v_sigma_ord_le_lev2 hr (by omega) hxP (three_le_of_mem hS hx) hx1 h0 hlt hxh hdE
      N.primeFactors t (fun q hq hqd hqm => sigma_prime_mem hS hx hq hqd hqm hr3)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega

/-- two-witness form of `nf_term_H_le_lev`. -/
theorem nf_term_H_le_lev2 {r x c : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hx : x ∈ N.primeFactors)
    (hx1 : x % r ≠ 1) (hxr : ¬ r ∣ x % r) (ev : Bool)
    (hev : ev = true → N.factorization x % 2 = 0) (hc : ¬ r ^ (c + 1) ∣ x ^ nfH r ev - 1) (t : ℕ) :
    (σ 1 (x ^ N.factorization x)).factorization r ≤
      c + (t + (N.primeFactors.filter fun q => q % r ^ (t + 1) = 1 ∧ q ≠ x).card / 2) := by
  have hxP := Nat.prime_of_mem_primeFactors hx
  by_cases hd : r ∣ σ 1 (x ^ N.factorization x)
  · obtain ⟨h0, hdH⟩ := ord_dvd_nfH hS hr hx hxr hd ev hev
    have hle := nf_term_le_lev2 hS hr hr3 hx hx1 hxr h0 t
    have hne0 : x ^ ordR (x % r) r - 1 ≠ 0 := by
      have : 2 ≤ x ^ ordR (x % r) r := le_trans hxP.two_le (Nat.le_self_pow (by omega) x)
      omega
    have hv : (x ^ ordR (x % r) r - 1).factorization r ≤ c := by
      by_contra hlt
      exact hc (dvd_trans ((hr.pow_dvd_iff_le_factorization hne0).2 (by omega))
        (pow_sub_one_dvd hdH))
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega

/-- the term vanishes when `x^H ≢ 1 (mod r)`. -/
theorem nf_term_H_zero {r x : ℕ} (hr : r.Prime) (hx : x ∈ N.primeFactors) (hxr : ¬ r ∣ x % r)
    (ev : Bool) (hev : ev = true → N.factorization x % 2 = 0) (hH : x ^ nfH r ev % r ≠ 1) :
    (σ 1 (x ^ N.factorization x)).factorization r = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  obtain ⟨h0, hdH⟩ := ord_dvd_nfH hS hr hx hxr hd ev hev
  apply hH
  obtain ⟨c, hc⟩ := hdH
  rw [hc, pow_mul, Nat.pow_mod, Nat.pow_mod x, (ordR_spec h0).1, one_pow,
    Nat.one_mod_eq_one.2 hr.one_lt.ne']

theorem nf_listed_le {r m' t : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hm : m' = vrM k st r)
    {x : Entry} (hx : x ∈ st.K) (h : nfTerm r m' (specialUsed st.K) st.K (k - st.K.length) x = some t) :
    (σ 1 (x.p ^ N.factorization x.p)).factorization r ≤ t := by
  obtain ⟨hxP, hxN, hfx, hox⟩ := hS.ent x hx
  have hN0 : N ≠ 0 := hS.perf.2.ne'
  have hxmem : x.p ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨hxP, hxN, hN0⟩
  have hσ0 : σ 1 (x.p ^ N.factorization x.p) ≠ 0 := (Opn.Val.sigma_pp_pos hxP).ne'
  set ev := (x.t != 1 && (x.t == 2 || x.p % 4 == 3 || specialUsed st.K)) with hevd
  have hev : ev = true → N.factorization x.p % 2 = 0 := by
    intro he
    simp only [hevd, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at he
    exact entry_even hS hx he.1 (by tauto)
  unfold nfTerm at h
  split_ifs at h with h1 h2 h3 h4
  · simp only [Option.some.injEq] at h
    subst h
    simp only [beq_iff_eq] at h1
    rw [h1]
    exact le_of_eq (Nat.factorization_eq_zero_of_not_dvd (Opn.Val.not_dvd_sigma_self hr))
  · have hE := (hfx h2).1
    have hv := vUp_spec h
    rw [sig_eq hxP, ← hE] at hv
    by_contra hlt
    exact hv ((hr.pow_dvd_iff_le_factorization hσ0).2 (by omega))
  · simp only [Option.some.injEq] at h
    subst h
    exact term_le_lev_listed hS hr hr3 hx (by simpa using h3)
  · simp only [Option.some.injEq] at h
    subst h
    simp only [beq_iff_eq] at h1
    simp only [bne_iff_ne, ne_eq] at h4
    rw [powMod_eq] at h4
    exact le_of_eq (nf_term_H_zero hS hr hxmem (not_dvd_mod_of_prime hr hxP h1) ev hev h4)
  · split at h
    · rename_i c hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [beq_iff_eq] at h1 h3
      have hv := vPowLoop_spec x.p _ r hr.one_lt hxP.pos 256 0 c hc
      suffices hl : (σ 1 (x.p ^ N.factorization x.p)).factorization r - c ≤
          levB2 st.K x.p r (k - st.K.length) levT by omega
      apply levB2_ge
      intro t
      have := nf_term_H_le_lev2 hS hr hr3 hxmem h3 (not_dvd_mod_of_prime hr hxP h1) ev hev hv t
      have := cnt_le hS (r ^ (t + 1)) x.p
      have := Nat.div_le_div_right (c := 2) this
      omega
    · simp at h

theorem nfSum_le {r m' : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hm : m' = vrM k st r) :
    ∀ (L : List Entry) (B : ℕ), (∀ x ∈ L, x ∈ st.K) →
      nfSum r m' (specialUsed st.K) st.K (k - st.K.length) L = some B →
      (L.map fun x => (σ 1 (x.p ^ N.factorization x.p)).factorization r).sum ≤ B
  | [], B, _, h => by simp [nfSum] at h; simp [h]
  | x :: L, B, hL, h => by
    unfold nfSum at h
    split at h
    · rename_i a1 b1 ha1 hb1
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.map_cons, List.sum_cons]
      have e1 := nf_listed_le hS hr hr3 hm (hL x List.mem_cons_self) ha1
      have e2 := nfSum_le hr hr3 hm L b1 (fun y hy => hL y (List.mem_cons_of_mem _ hy)) hb1
      omega
    · simp at h


theorem nf_sound {r n P : ℕ} {ls ws : List ℕ} (h : nfOk k st r n P ls ws = true) : False := by
  unfold nfOk at h
  split at h
  · exact absurd h (by simp)
  rename_i y hy
  obtain ⟨hyK, hyp⟩ := findEntry_spec hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hr3, hn⟩, hu⟩, hP2⟩, hBm⟩, hcov⟩, hls⟩, hw⟩ := h
  split at hBm
  · exact absurd hBm (by simp)
  rename_i B hB
  simp only [decide_eq_true_eq] at hBm
  have hrP : r.Prime := hyp ▸ (hS.ent y hyK).1
  have hr2 : r ≠ 2 := by omega
  have hN0 := N_ne_zero hS
  have hE := eminEff_le hS hyK
  rw [hyp] at hE
  have hdec := Opn.Val.v_decomp hS.perf hr2
  set c := fun x => (σ 1 (x ^ N.factorization x)).factorization r with hc
  have hK : ∑ x ∈ Kset st, c x ≤ B := by
    unfold Kset
    rw [List.sum_toFinset _ hS.nodup, List.map_map]
    exact nfSum_le hS hrP hr3 rfl st.K B (fun x hx => hx) hB
  set R := N.primeFactors \ Kset st with hR
  have hRcard : R.card = k - st.K.length := by
    rw [hR, Finset.card_sdiff_of_subset (Kset_sub hS), hS.card, Kset_card hS]
  have hsplit : ∑ x ∈ R, c x + ∑ x ∈ Kset st, c x = ∑ x ∈ N.primeFactors, c x :=
    Finset.sum_sdiff (Kset_sub hS)
  have hunl : ∀ x ∈ R, x ≠ r := by
    intro x hx hxr
    apply (Finset.mem_sdiff.1 hx).2
    rw [hxr, ← hyp]
    exact mem_Kset.2 (List.mem_map_of_mem hyK)
  have hev : ∀ x ∈ R, specialUsed st.K = true → N.factorization x % 2 = 0 := fun x hx hsu =>
    unlisted_even hS hsu (Finset.mem_sdiff.1 hx).1 (Finset.mem_sdiff.1 hx).2
  -- an unlisted prime x with r^n ∣ x^H - 1
  have hex : ∃ x ∈ R, x % r ≠ 1 ∧ nfIncl r (specialUsed st.K) (x % r) = true ∧
      r ^ n ∣ x ^ nfH r (specialUsed st.K) - 1 ∧ r ∣ σ 1 (x ^ N.factorization x) := by
    by_contra hne
    push Not at hne
    have hU : ∑ x ∈ R, c x ≤
        (k - st.K.length) * max (n - 1 + levB2 st.K 0 r (k - st.K.length - 1) levT)
          (levB st.K 0 r (k - st.K.length - 1) levT) := by
      set L := levB st.K 0 r (k - st.K.length - 1) levT with hL
      set L2 := levB2 st.K 0 r (k - st.K.length - 1) levT with hL2
      rw [← hRcard, ← smul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro x hx
      obtain ⟨hxP, hxK⟩ := Finset.mem_sdiff.1 hx
      have hxp := Nat.prime_of_mem_primeFactors hxP
      have hxr := not_dvd_mod_of_prime hrP hxp (hunl x hx)
      show (σ 1 (x ^ N.factorization x)).factorization r ≤ max (n - 1 + L2) L
      rw [hL, hL2]
      by_cases hx1 : x % r = 1
      · have := term_le_lev_unl hS hrP hr3 hxP hxK hx1
        omega
      · by_cases hin : nfIncl r (specialUsed st.K) (x % r) = true
        · by_cases hdv : r ^ n ∣ x ^ nfH r (specialUsed st.K) - 1
          · rw [Nat.factorization_eq_zero_of_not_dvd (hne x hx hx1 hin hdv)]
            omega
          have hnd := hdv
          suffices hl : (σ 1 (x ^ N.factorization x)).factorization r - (n - 1) ≤
              levB2 st.K 0 r (k - st.K.length - 1) levT by omega
          apply levB2_ge
          intro t
          have := nf_term_H_le_lev2 hS hrP hr3 hxP hx1 hxr (specialUsed st.K) (hev x hx)
            (c := n - 1) (by rwa [Nat.sub_add_cancel hn]) t
          have := cnt_le_unl hS (r ^ (t + 1)) hxP hxK
          have := Nat.div_le_div_right (c := 2) this
          omega
        · have hH : x ^ nfH r (specialUsed st.K) % r ≠ 1 := by
            intro h1
            apply hin
            unfold nfIncl
            rw [powMod_eq, ← Nat.pow_mod, h1]
            rfl
          rw [nf_term_H_zero hS hrP hxP hxr _ (hev x hx) hH]
          omega
    have : N.factorization r = ∑ x ∈ N.primeFactors, c x := hdec
    omega
  obtain ⟨x, hxR, hx1, hin, hdvx, hσx⟩ := hex
  obtain ⟨hxP, hxK⟩ := Finset.mem_sdiff.1 hxR
  have hxp := Nat.prime_of_mem_primeFactors hxP
  have hxr := not_dvd_mod_of_prime hrP hxp (hunl x hxR)
  have ha2 : 2 ≤ x % r := by
    rcases Nat.lt_or_ge (x % r) 2 with hl | hl
    · exfalso
      interval_cases hxv : x % r
      · exact hxr (dvd_zero r)
      · exact hx1 rfl
    · exact hl
  have har : x % r < r := Nat.mod_lt x hrP.pos
  obtain ⟨z, hzl, hzr⟩ := nfCov_spec hcov (x % r) ha2 (by omega) hin
  have hz := List.all_eq_true.1 hls z hzl
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hz
  obtain ⟨⟨⟨hzlt, -⟩, hzpow⟩, hPz⟩ := hz
  rw [powMod_eq] at hzpow
  set H := nfH r (specialUsed st.K) with hHd
  -- lift: x ≡ z (mod r^n)
  have hlift : ((r : ℤ) ^ n) ∣ (x : ℤ) - z := by
    apply Opn.Val.lift_modEq hrP
    · intro hdv
      exact not_dvd_nfH hrP hr3 (specialUsed st.K) (by exact_mod_cast hdv)
    · intro hdv
      have : r ∣ z := by exact_mod_cast hdv
      have : z % r = 0 := Nat.mod_eq_zero_of_dvd this
      omega
    · have : x ≡ z [MOD r] := by unfold Nat.ModEq; omega
      have := (Nat.modEq_iff_dvd.1 this)
      have h' : (r : ℤ) ∣ -((z : ℤ) - x) := (dvd_neg).2 this
      simpa using h'
    · have hx1' : x ^ H % r ^ n = 1 % r ^ n := by
        have h1 : 1 ≤ x ^ H := Nat.one_le_pow _ _ hxp.pos
        obtain ⟨q, hq⟩ := hdvx
        have : x ^ H = r ^ n * q + 1 := by omega
        rw [this, Nat.mul_add_mod]
      have hM : 1 < r ^ n := Nat.one_lt_pow (by omega) hrP.one_lt
      have hz1 : z ^ H % r ^ n = 1 % r ^ n := by
        rw [hzpow, Nat.one_mod_eq_one.2 hM.ne']
      have hmod : z ^ H ≡ x ^ H [MOD r ^ n] := by
        unfold Nat.ModEq; rw [hz1, hx1']
      have := Nat.modEq_iff_dvd.1 hmod
      push_cast at this
      simpa using this
  have hxz : x % r ^ n = z := by
    have hmod : z ≡ x [MOD r ^ n] := by
      apply (Nat.modEq_iff_dvd).2
      push_cast
      exact hlift
    unfold Nat.ModEq at hmod
    rw [Nat.mod_eq_of_lt hzlt] at hmod
    exact hmod.symm
  have hzx : z ≤ x := hxz ▸ Nat.mod_le x (r ^ n)
  have hq0 := unlisted_ge hS hxP hxK
  have hxodd : x % 2 = 1 := by
    have h2 : ¬ 2 ∣ x := fun h2 =>
      (Nat.not_even_iff_odd.2 hS.odd) (even_iff_two_dvd.2 (dvd_trans h2 (Nat.dvd_of_mem_primeFactors hxP)))
    omega
  have hModd : r ^ n % 2 = 1 := Nat.odd_iff.1 (Odd.pow (hrP.odd_of_ne_two hr2))
  have hxM : x = r ^ n * (x / r ^ n) + z := by
    have := Nat.div_add_mod x (r ^ n); omega
  have hcop2 : Nat.Coprime 2 (r ^ n) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
  have hcop4 : Nat.Coprime 4 (r ^ n) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.Coprime.pow_left 2 hcop2
  -- the class of x: x ≥ rep, step ∣ x - rep
  have hcase : (nfRepS r z (r ^ n)).1 ≤ x ∧ (nfRepS r z (r ^ n)).2 ∣ x - (nfRepS r z (r ^ n)).1 ∧
      0 < (nfRepS r z (r ^ n)).2 := by
    have hM0 : 0 < r ^ n := pow_pos hrP.pos n
    unfold nfRepS
    split_ifs with hod hz2
    · refine ⟨hzx, ?_, by omega⟩
      apply hcop2.mul_dvd_of_dvd_of_dvd
      · exact (Nat.dvd_iff_mod_eq_zero ..).2 (by omega)
      · exact ⟨x / r ^ n, by omega⟩
    · have hj : 1 ≤ x / r ^ n := by
        by_contra h0
        have h00 : x / r ^ n = 0 := Nat.lt_one_iff.1 (not_le.1 h0)
        rw [h00, mul_zero, zero_add] at hxM
        omega
      have hle : r ^ n ≤ r ^ n * (x / r ^ n) := Nat.le_mul_of_pos_right _ hj
      refine ⟨by omega, ?_, by omega⟩
      apply hcop2.mul_dvd_of_dvd_of_dvd
      · exact (Nat.dvd_iff_mod_eq_zero ..).2 (by omega)
      · exact ⟨x / r ^ n - 1, by rw [Nat.mul_sub, mul_one]; omega⟩
    · have hodd' : N.factorization x % 2 = 1 := by
        by_contra hev
        have hev' : N.factorization x % 2 = 0 := by omega
        obtain ⟨h0, hdH⟩ := ord_dvd_nfH hS hrP hxP hxr hσx true (fun _ => hev')
        apply hod
        rw [powMod_eq]
        have hzr' : z % r = x % r := by
          rw [← hxz, Nat.mod_mod_of_dvd _ (dvd_pow_self r (by omega))]
        obtain ⟨c0, hc0⟩ := hdH
        simp only [nfH, ↓reduceIte] at hc0
        rw [Nat.pow_mod, hzr', ← Nat.pow_mod, hc0, pow_mul, Nat.pow_mod, Nat.pow_mod x,
          (ordR_spec h0).1, one_pow, Nat.one_mod_eq_one.2 hrP.one_lt.ne']
      have hx4 := (odd_exp_mod4 hS.odd hS.perf hodd').1
      have hle := rep4_le hxM hx4 hModd
      refine ⟨hle, ?_, by omega⟩
      -- rep4 z M = z + j M with j < 4 and rep4 ≡ 1 (mod 4)
      obtain ⟨j, hj, hjd⟩ : ∃ j, rep4 z (r ^ n) = z + r ^ n * j ∧ rep4 z (r ^ n) % 4 = 1 := by
        unfold rep4
        split_ifs with h1 h2 h3
        · exact ⟨0, by ring, h1⟩
        · exact ⟨1, by ring, h2⟩
        · exact ⟨2, by ring, h3⟩
        · exact ⟨3, by ring, by omega⟩
      apply hcop4.mul_dvd_of_dvd_of_dvd
      · exact (Nat.dvd_iff_mod_eq_zero ..).2 (by omega)
      · have hjx : j ≤ x / r ^ n := by
          by_contra hlt
          have : r ^ n * (x / r ^ n + 1) ≤ r ^ n * j := Nat.mul_le_mul_left _ (by omega)
          rw [Nat.mul_succ] at this
          omega
        refine ⟨x / r ^ n - j, ?_⟩
        rw [Nat.mul_sub, hj]
        have : r ^ n * j ≤ r ^ n * (x / r ^ n) := Nat.mul_le_mul_left _ hjx
        omega
  obtain ⟨hrepx, hstep, hstep0⟩ := hcase
  set rep := (nfRepS r z (r ^ n)).1 with hrepd
  set stp := (nfRepS r z (r ^ n)).2 with hstpd
  -- x is not skipped: unlisted and prime
  have hxnl : (findEntry st.K x).isSome = false := by
    cases hf : findEntry st.K x with
    | none => rfl
    | some y =>
      obtain ⟨hyK', hyp'⟩ := findEntry_spec hf
      exact absurd (mem_Kset.2 (hyp' ▸ List.mem_map_of_mem hyK')) hxK
  have hxsd : smallDiv x = false := by
    unfold smallDiv
    have hd : Nat.gcd x smallPR ∣ x := Nat.gcd_dvd_left _ _
    rcases (Nat.dvd_prime hxp).1 hd with h | h <;> rw [h] <;> simp
  have hrad : ∀ f a, a ≤ x → stp ∣ x - a → radAdv st.K stp f a ≤ x := by
    intro f
    induction f with
    | zero => intro a ha _; exact ha
    | succ f ih =>
      intro a ha hd
      unfold radAdv
      split_ifs with hskip
      · have hne : a ≠ x := by
          rintro rfl
          rw [hxnl, hxsd] at hskip
          simp at hskip
        obtain ⟨c, hc⟩ := hd
        have hc1 : 1 ≤ c := by
          rcases c with _ | c
          · omega
          · omega
        have : stp ≤ stp * c := Nat.le_mul_of_pos_right _ hc1
        apply ih
        · omega
        · exact ⟨c - 1, by rw [Nat.mul_sub, mul_one]; omega⟩
      · exact ha
  have hstart : radStart st.q0 rep stp ≤ x ∧ stp ∣ x - radStart st.q0 rep stp := by
    unfold radStart
    split_ifs with hq
    · exact ⟨hrepx, hstep⟩
    · obtain ⟨c, hc⟩ := hstep
      have hcq : st.q0 - rep ≤ stp * c := by omega
      have hdiv : (st.q0 - rep + stp - 1) / stp ≤ c := by
        rw [Nat.div_le_iff_le_mul_add_pred hstep0]
        have := Nat.mul_comm stp c
        omega
      have hle : (st.q0 - rep + stp - 1) / stp * stp ≤ c * stp := Nat.mul_le_mul_right _ hdiv
      refine ⟨by rw [mul_comm] at hc; omega, ⟨c - (st.q0 - rep + stp - 1) / stp, ?_⟩⟩
      rw [Nat.mul_sub]
      have := Nat.mul_comm stp ((st.q0 - rep + stp - 1) / stp)
      omega
  have hPx : P ≤ x := le_trans hPz (hrad 6 _ hstart.1 hstart.2)
  -- closure: abundancy with x ≥ P and the other u - 1 unlisted primes from the scan
  split at hw
  · exact absurd hw (by simp)
  rename_i w hwv
  simp only [decide_eq_true_eq] at hw
  have h2 : abund N = 2 := abund_of_perfect hS.perf
  rw [abund_eq_prod hN0, ← prod_sdiff (Kset_sub hS)] at h2
  have hRc1 : (R.erase x).card = k - st.K.length - 1 := by
    rw [Finset.card_erase_of_mem hxR, hRcard]
  have hRS : ∀ s ∈ R.erase x, s.Prime ∧ st.q0 ≤ s ∧ s ∉ st.K.map Entry.p := by
    intro s hs
    obtain ⟨hsN, hsK⟩ := mem_sdiff.1 (Finset.mem_of_mem_erase hs)
    exact ⟨Nat.prime_of_mem_primeFactors hsN, unlisted_ge hS hsN hsK, fun h => hsK (mem_Kset.2 h)⟩
  obtain ⟨hw2, hscan⟩ := upScan_spec st.K ws st.q0 _ w hwv (R.erase x) hRS hRc1
  have hKb : ∏ p ∈ Kset st, abund (p ^ N.factorization p) ≤ (st.K.map upLocal).prod := by
    rw [← prodK_eq hS]
    apply list_prod_le
    intro x hx
    obtain ⟨hp, hpN, hf, ho⟩ := hS.ent x hx
    refine ⟨le_trans zero_le_one (one_le_abund_prime_pow hp _), ?_⟩
    unfold upLocal
    split_ifs with hfx
    · rw [(hf hfx).1]
    · exact le_of_lt (abund_prime_pow_lt hp _)
  have hab : ∀ p ∈ R, 0 ≤ abund (p ^ N.factorization p) := fun p hp =>
    le_trans zero_le_one
      (one_le_abund_prime_pow (Nat.prime_of_mem_primeFactors (mem_sdiff.1 hp).1) _)
  have hO : ∏ p ∈ R.erase x, abund (p ^ N.factorization p) ≤ (w.1 : ℚ) / w.2 := by
    refine le_trans ?_ hscan
    apply prod_le_prod₀
    · intro p hp; exact hab p (Finset.mem_of_mem_erase hp)
    · intro p hp
      exact le_of_lt (abund_prime_pow_lt
        (Nat.prime_of_mem_primeFactors (mem_sdiff.1 (Finset.mem_of_mem_erase hp)).1) _)
  have hxb : abund (x ^ N.factorization x) ≤ (P : ℚ) / (P - 1) :=
    le_trans (le_of_lt (abund_prime_pow_lt hxp _)) (ratio_anti hP2 hPx)
  have hRb : ∏ p ∈ R, abund (p ^ N.factorization p) ≤ (P : ℚ) / (P - 1) * ((w.1 : ℚ) / w.2) := by
    rw [← Finset.mul_prod_erase R _ hxR]
    exact mul_le_mul hxb hO (prod_nonneg fun p hp => hab p (Finset.mem_of_mem_erase hp))
      (ratio_nonneg hP2)
  have hKpos : 0 ≤ ∏ p ∈ Kset st, abund (p ^ N.factorization p) := prod_nonneg fun p hp =>
    le_trans zero_le_one (one_le_abund_prime_pow (Nat.prime_of_mem_primeFactors (Kset_sub hS hp)) _)
  have hUf : ((upB st.K st.q0 0).1 : ℚ) / (upB st.K st.q0 0).2 = (st.K.map upLocal).prod := by
    rw [upB_eq]; simp only [pow_zero, mul_one]; exact upB_fold_eq hS
  have hfpos : 0 < (upB st.K st.q0 0).2 := by
    rw [upB_eq]; simp only [pow_zero, mul_one]
    rcases Nat.eq_zero_or_pos (upFold st.K).2 with h0 | h0
    · exfalso
      have := hUf; rw [upB_eq] at this; simp only [pow_zero, mul_one, h0, Nat.cast_zero,
        div_zero] at this
      rw [← this] at hKb
      have h1 : (1 : ℚ) ≤ ∏ p ∈ Kset st, abund (p ^ N.factorization p) :=
        one_le_prod₀ fun p hp => one_le_abund_prime_pow
          (Nat.prime_of_mem_primeFactors (Kset_sub hS hp)) _
      linarith
    · exact h0
  have hPsub : ((P - 1 : ℕ) : ℚ) = (P : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hf : ((upB st.K st.q0 0).1 : ℚ) * w.1 * P < 2 * ((upB st.K st.q0 0).2 * w.2 * ((P : ℚ) - 1)) := by
    rw [← hPsub]; exact_mod_cast hw
  have hw2' : (0 : ℚ) < w.2 := by exact_mod_cast hw2
  have hb' : (0 : ℚ) < (upB st.K st.q0 0).2 := by exact_mod_cast hfpos
  have hP1 : (1 : ℚ) < P := by exact_mod_cast hP2
  have hf2 : (st.K.map upLocal).prod * ((P : ℚ) / (P - 1) * ((w.1 : ℚ) / w.2)) < 2 := by
    rw [← hUf, div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ (by
      have : (0 : ℚ) < (P : ℚ) - 1 := by linarith
      positivity)]
    linarith
  have : (2 : ℚ) ≤ (st.K.map upLocal).prod * ((P : ℚ) / (P - 1) * ((w.1 : ℚ) / w.2)) := by
    calc (2 : ℚ) = (∏ p ∈ R, abund (p ^ N.factorization p)) *
          ∏ p ∈ Kset st, abund (p ^ N.factorization p) := h2.symm
      _ ≤ ((P : ℚ) / (P - 1) * ((w.1 : ℚ) / w.2)) * (st.K.map upLocal).prod :=
          mul_le_mul hRb hKb hKpos (by
            have := ratio_nonneg hP2
            positivity)
      _ = _ := mul_comm _ _
  linarith

end

end Opn.Cert
