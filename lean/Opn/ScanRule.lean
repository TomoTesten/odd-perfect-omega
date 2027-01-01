import Opn.VrRule
import Opn.SoundUpw

/-!
# The SCAN rule (two unknown primes, special prime listed)

State with exactly two unlisted primes `p, s` (`k - |K| = 2`) and the special prime listed, so both
have even exponents `≥ 2`. With `L = a1/b1 = lowB K` and `U = a2/b2 = upB K q0 0`:
* lower: `L (1 + 1/p + 1/p²)(1 + 1/s + 1/s²) ≤ 2`, so with `A = a1 (p²+p+1)`, `B = b1 p²`
  either `2B ≤ A` (contradiction) or `s ≥ J`, `J` the bound of `scanJ0`;
* upper: `2 < U · p/(p-1) · s/(s-1) ≤ U · p/(p-1) · J/(J-1)`.
`scanOk p` checks `U p/(p-1) J/(J-1) ≤ 2`. SCAN closes every unlisted `p ∈ [q0, b]`: integers
divisible by 2, 3, 5 or listed are skipped, the others pass `scanOk` or carry an exception
(a proper divisor of `p`, or a witness scan for `s` from `J`). The child has `q0 := b + 1`.
-/

namespace Opn.Cert

open ArithmeticFunction Finset Opn

/-! ### Coverage -/

theorem scanLin_spec (K : List Entry) (a1 b1 a2 b2 : Nat) :
    ∀ len n, scanLin K a1 b1 a2 b2 len n = true → ∀ q, n ≤ q → q < n + len →
      (scanSkip K q || scanOk a1 b1 a2 b2 q) = true := by
  intro len
  induction len with
  | zero => intro n _ q h1 h2; omega
  | succ len ih =>
    intro n h q h1 h2
    simp only [scanLin, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact ih (n + 1) h.2 q h3 (by omega)

theorem scanBlk_spec (K : List Entry) (a1 b1 a2 b2 : Nat) :
    ∀ d lo len, scanBlk K a1 b1 a2 b2 d lo len = true → ∀ q, lo ≤ q → q < lo + len →
      (scanSkip K q || scanOk a1 b1 a2 b2 q) = true := by
  intro d
  induction d with
  | zero => intro lo len h; exact scanLin_spec K a1 b1 a2 b2 len lo h
  | succ d ih =>
    intro lo len h q h1 h2
    simp only [scanBlk] at h
    split_ifs at h
    · exact scanLin_spec K a1 b1 a2 b2 len lo h q h1 h2
    · simp only [Bool.and_eq_true] at h
      by_cases h3 : q < lo + len / 2
      · exact ih lo (len / 2) h.1 q h1 h3
      · exact ih (lo + len / 2) (len - len / 2) h.2 q (by omega) (by omega)

theorem scanChk_spec (K : List Entry) (a1 b1 a2 b2 b : Nat) :
    ∀ exc lo, scanChk K a1 b1 a2 b2 b lo exc = true → ∀ q, lo ≤ q → q ≤ b →
      (scanSkip K q || scanOk a1 b1 a2 b2 q) = true ∨
        ∃ e ∈ exc, e.p = q ∧ scanExcOk K a1 b1 a2 b2 e = true := by
  intro exc
  induction exc with
  | nil =>
    intro lo h q h1 h2
    left
    exact scanBlk_spec K a1 b1 a2 b2 64 lo _ h q h1 (by omega)
  | cons e es ih =>
    intro lo h q h1 h2
    simp only [scanChk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hle, hblk⟩, hexc⟩, hrest⟩ := h
    by_cases h3 : q < e.p
    · left; exact scanBlk_spec K a1 b1 a2 b2 64 lo _ hblk q h1 (by omega)
    by_cases h4 : q = e.p
    · right; exact ⟨e, List.mem_cons_self, h4.symm, hexc⟩
    rcases ih (e.p + 1) hrest q (by omega) h2 with h5 | ⟨e', he', h6, h7⟩
    · left; exact h5
    · right; exact ⟨e', List.mem_cons_of_mem _ he', h6, h7⟩

/-! ### Arithmetic -/

/-- `s ≥ J`, `J/(J-1)` closes ⇒ `s/(s-1)` closes. -/
theorem ratio_close {a2 b2 p c s : ℕ} (hc : 2 ≤ c) (hcs : c ≤ s) (hp : 1 ≤ p)
    (h1 : a2 * p * c ≤ 2 * b2 * (p - 1) * (c - 1))
    (hup : 2 * b2 * (p - 1) * (s - 1) < a2 * p * s) : False := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 hup
  have e1 : a2 * (p' + 1) * (c' + 1) * s' ≤ 2 * b2 * p' * c' * s' := by
    have := Nat.mul_le_mul_right s' h1; linarith
  have e2 : 2 * b2 * p' * s' * c' < a2 * (p' + 1) * (s' + 1) * c' :=
    Nat.mul_lt_mul_of_pos_right hup (by omega)
  have e3 : a2 * (p' + 1) * (c' + 1) * s' ≥ a2 * (p' + 1) * (s' + 1) * c' := by
    have : (c' + 1) * s' ≥ (s' + 1) * c' := by nlinarith
    calc a2 * (p' + 1) * (c' + 1) * s' = a2 * (p' + 1) * ((c' + 1) * s') := by ring
      _ ≥ a2 * (p' + 1) * ((s' + 1) * c') := Nat.mul_le_mul_left _ this
      _ = a2 * (p' + 1) * (s' + 1) * c' := by ring
  have e4 : 2 * b2 * p' * c' * s' = 2 * b2 * p' * s' * c' := by ring
  omega

theorem scanJ_le {A B s : ℕ} (hs : A * (s * s + s + 1) ≤ 2 * B * (s * s)) :
    ∀ f J, J ≤ s → scanJ A B f J ≤ s := by
  intro f
  induction f with
  | zero => intro J h; simpa [scanJ] using h
  | succ f ih =>
    intro J h
    simp only [scanJ]
    split_ifs with h1
    · exact h
    · have : J ≠ s := by rintro rfl; exact h1 hs
      exact ih (J + 1) (by omega)

theorem scanJ0_le {a1 b1 p s : ℕ} (hA : ¬ 2 * (b1 * (p * p)) ≤ a1 * (p * p + p + 1))
    (hs : a1 * (p * p + p + 1) * (s * s + s + 1) ≤ 2 * (b1 * (p * p)) * (s * s)) :
    scanJ0 a1 b1 p ≤ s := by
  unfold scanJ0
  set A := a1 * (p * p + p + 1)
  set B := b1 * (p * p)
  apply scanJ_le (by linarith)
  set D := 2 * B - A with hD
  have hD0 : 0 < D := by omega
  have hAD : A ≤ D * s := by
    by_contra hlt
    push Not at hlt
    have h2 : 2 * B = A + D := by omega
    have : A * (s * s + s + 1) > (2 * B) * (s * s) := by
      rw [h2]; nlinarith
    omega
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hD0]
  have : s.succ * D = D * s + D := by rw [Nat.succ_mul, Nat.mul_comm]
  omega

theorem scanOk_false {a1 b1 a2 b2 p s : ℕ} (hb1 : 0 < b1) (hp : 2 ≤ p) (hs2 : 2 ≤ s)
    (hok : scanOk a1 b1 a2 b2 p = true)
    (hlow : a1 * (p * p + p + 1) * (s * s + s + 1) ≤ 2 * (b1 * (p * p)) * (s * s))
    (hup : 2 * b2 * (p - 1) * (s - 1) < a2 * p * s) : False := by
  by_cases hA : 2 * (b1 * (p * p)) ≤ a1 * (p * p + p + 1)
  · have hB : 0 < b1 * (p * p) := Nat.mul_pos hb1 (by nlinarith)
    have h3 : 2 * (b1 * (p * p)) * (s * s) < a1 * (p * p + p + 1) * (s * s + s + 1) := by
      have h4 : 2 * (b1 * (p * p)) * (s * s) ≤ a1 * (p * p + p + 1) * (s * s) :=
        Nat.mul_le_mul_right _ hA
      have h5 : a1 * (p * p + p + 1) * (s * s) < a1 * (p * p + p + 1) * (s * s + s + 1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      omega
    omega
  · simp only [scanOk, Bool.or_eq_true, decide_eq_true_eq, hA, false_or, scanFin,
      Bool.and_eq_true] at hok
    exact ratio_close hok.1 (scanJ0_le hA hlow) (by omega) hok.2 hup

theorem scanW_false (K : List Entry) {a2 b2 p s : ℕ} (hp : 2 ≤ p) (hsP : s.Prime)
    (hsK : s ∉ K.map Entry.p) (hup : 2 * b2 * (p - 1) * (s - 1) < a2 * p * s) :
    ∀ ws c, c ≤ s → scanW K a2 b2 p c ws = true → False := by
  intro ws
  induction ws with
  | nil => intro c _ h; simp [scanW] at h
  | cons w ws ih =>
    intro c hc h
    simp only [scanW] at h
    split_ifs at h with h0 h1
    · simp only [Bool.and_eq_true] at h
      have : c ≠ s := by
        rintro rfl; exact hsK ((listed_iff K c).1 h.1)
      exact ih (c + 1) (by omega) h.2
    · simp only [scanFin, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ratio_close h.1 hc (by omega) h.2 hup
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨hwc, hmod⟩, hrest⟩ := h
      have : c ≠ s := by
        rintro rfl
        rcases (Nat.dvd_prime hsP).1 (Nat.dvd_of_mod_eq_zero hmod) with h2 | h2
        · exact h1 (by simpa using h2)
        · omega
      exact ih (c + 1) (by omega) hrest

/-! ### Soundness -/

section
variable {k : ℕ} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

/-- an unlisted prime factor in `[q0, b]` contradicts a passing scan. -/
theorem scan_no_prime {b : ℕ} {exc : List ScanExc} (h : scanState k st b exc = true)
    {q : ℕ} (hqN : q ∈ N.primeFactors) (hqK : q ∉ Kset st) (hq0 : st.q0 ≤ q) (hqb : q ≤ b) :
    False := by
  simp only [scanState, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hk2, hsu⟩, h5⟩, hchk⟩ := h
  have hN0 := N_ne_zero hS
  have hqP := Nat.prime_of_mem_primeFactors hqN
  set R := N.primeFactors \ Kset st with hR
  have hRcard : R.card = 2 := by
    rw [card_sdiff_of_subset (Kset_sub hS), Kset_card hS, hS.card]; omega
  have hqR : q ∈ R := mem_sdiff.2 ⟨hqN, hqK⟩
  -- the other unlisted prime
  obtain ⟨s, hsR, hsq, hRqs⟩ : ∃ s ∈ R, s ≠ q ∧ R = {q, s} := by
    obtain ⟨x, y, hxy, hxyR⟩ := Finset.card_eq_two.1 hRcard
    rw [hxyR] at hqR
    rcases Finset.mem_insert.1 hqR with h | h
    · subst h; exact ⟨y, by rw [hxyR]; simp, Ne.symm hxy, hxyR⟩
    · rw [Finset.mem_singleton] at h; subst h
      exact ⟨x, by rw [hxyR]; simp, hxy, by rw [hxyR, Finset.pair_comm]⟩
  obtain ⟨hsN, hsK⟩ := mem_sdiff.1 hsR
  have hsP := Nat.prime_of_mem_primeFactors hsN
  -- exponents ≥ 2
  have hexp : ∀ x ∈ R, 2 ≤ N.factorization x := by
    intro x hx
    obtain ⟨hxN, hxK⟩ := mem_sdiff.1 hx
    have hev := unlisted_even hS hsu hxN hxK
    have h1 : 1 ≤ N.factorization x := ((Nat.prime_of_mem_primeFactors hxN).dvd_iff_one_le_factorization
      hN0).1 (Nat.dvd_of_mem_primeFactors hxN)
    omega
  -- abundancy split
  have h2 : abund N = 2 := abund_of_perfect hS.perf
  rw [abund_eq_prod hN0, ← prod_sdiff (Kset_sub hS), ← hR, hRqs,
    Finset.prod_pair (Ne.symm hsq)] at h2
  set X := ∏ p ∈ Kset st, abund (p ^ N.factorization p) with hX
  set aq := abund (q ^ N.factorization q)
  set as := abund (s ^ N.factorization s)
  have hX1 : 1 ≤ X := one_le_prod₀ fun p hp => one_le_abund_prime_pow
    (Nat.prime_of_mem_primeFactors (Kset_sub hS hp)) _
  -- lower bounds
  have hL := lowB_le_prodK hS
  have hb1 := lowB_den_pos hS
  have lowq : 1 + 1 / (q : ℚ) + 1 / (q : ℚ) ^ 2 ≤ aq := by
    have := (abund_prime_pow_strictMono hqP).monotone (hexp q hqR)
    rw [abund_prime_pow hqP] at this
    simpa [Finset.sum_range_succ, one_div] using this
  have lows : 1 + 1 / (s : ℚ) + 1 / (s : ℚ) ^ 2 ≤ as := by
    have := (abund_prime_pow_strictMono hsP).monotone (hexp s hsR)
    rw [abund_prime_pow hsP] at this
    simpa [Finset.sum_range_succ, one_div] using this
  set a1 := (lowB st.K).1
  set b1 := (lowB st.K).2
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hqP.pos
  have hs0' : (0 : ℚ) < s := by exact_mod_cast hsP.pos
  have hb1' : (0 : ℚ) < b1 := by exact_mod_cast hb1
  have hlowQ : (a1 : ℚ) / b1 * (1 + 1 / (q : ℚ) + 1 / (q : ℚ) ^ 2) *
      (1 + 1 / (s : ℚ) + 1 / (s : ℚ) ^ 2) ≤ 2 := by
    rw [← h2]
    have h3 : (a1 : ℚ) / b1 * (1 + 1 / (q : ℚ) + 1 / (q : ℚ) ^ 2) *
        (1 + 1 / (s : ℚ) + 1 / (s : ℚ) ^ 2) ≤ X * (aq * as) := by
      rw [mul_assoc]
      exact mul_le_mul hL (mul_le_mul lowq lows (by positivity) (le_trans (by positivity) lowq))
        (by positivity) (by linarith)
    linarith [h3]
  have hlow : a1 * (q * q + q + 1) * (s * s + s + 1) ≤ 2 * (b1 * (q * q)) * (s * s) := by
    have e : (a1 : ℚ) / b1 * (1 + 1 / (q : ℚ) + 1 / (q : ℚ) ^ 2) *
        (1 + 1 / (s : ℚ) + 1 / (s : ℚ) ^ 2) =
        ((a1 * (q * q + q + 1) * (s * s + s + 1) : ℕ) : ℚ) / ((b1 * (q * q) * (s * s) : ℕ) : ℚ) := by
      push_cast; field_simp
    have hpos : (0 : ℚ) < ((b1 * (q * q) * (s * s) : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hb1 (Nat.mul_pos hqP.pos hqP.pos))
        (Nat.mul_pos hsP.pos hsP.pos)
    rw [e, div_le_iff₀ hpos] at hlowQ
    have : ((a1 * (q * q + q + 1) * (s * s + s + 1) : ℕ) : ℚ) ≤
        ((2 * (b1 * (q * q)) * (s * s) : ℕ) : ℚ) := by
      push_cast at hlowQ ⊢; linarith
    exact_mod_cast this
  -- upper bound
  have hK : X ≤ (st.K.map upLocal).prod := by
    rw [hX, ← prodK_eq hS]
    apply list_prod_le
    intro x hx
    obtain ⟨hp, hpN, hf, ho⟩ := hS.ent x hx
    refine ⟨le_trans zero_le_one (one_le_abund_prime_pow hp _), ?_⟩
    unfold upLocal
    split_ifs with hfx
    · rw [(hf hfx).1]
    · exact le_of_lt (abund_prime_pow_lt hp _)
  have hUf : ((upB st.K st.q0 0).1 : ℚ) / (upB st.K st.q0 0).2 = (st.K.map upLocal).prod := by
    rw [upB_eq]; simp only [pow_zero, mul_one]; exact upB_fold_eq hS
  set a2 := (upB st.K st.q0 0).1
  set b2 := (upB st.K st.q0 0).2
  have hb2 : 0 < b2 := by
    rcases Nat.eq_zero_or_pos b2 with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero, div_zero] at hUf
      rw [← hUf] at hK
      linarith
    · exact h0
  have hb2' : (0 : ℚ) < b2 := by exact_mod_cast hb2
  have hq1 : (1 : ℚ) < q := by exact_mod_cast hqP.one_lt
  have hs1 : (1 : ℚ) < s := by exact_mod_cast hsP.one_lt
  have upq := abund_prime_pow_lt hqP (N.factorization q)
  have ups := abund_prime_pow_lt hsP (N.factorization s)
  have haq1 : 1 ≤ aq := one_le_abund_prime_pow hqP _
  have has1 : 1 ≤ as := one_le_abund_prime_pow hsP _
  have hupQ : (2 : ℚ) < (a2 : ℚ) / b2 * ((q : ℚ) / (q - 1)) * ((s : ℚ) / (s - 1)) := by
    rw [hUf, ← h2]
    calc aq * as * X = (X * aq) * as := by ring
      _ < ((st.K.map upLocal).prod * ((q : ℚ) / (q - 1))) * ((s : ℚ) / (s - 1)) := by
        apply mul_lt_mul'' _ ups (mul_nonneg (by linarith) (by linarith)) (by linarith)
        exact mul_lt_mul' hK upq (by linarith) (by linarith)
  have hup : 2 * b2 * (q - 1) * (s - 1) < a2 * q * s := by
    have e : (a2 : ℚ) / b2 * ((q : ℚ) / (q - 1)) * ((s : ℚ) / (s - 1)) =
        (a2 * q * s : ℚ) / (b2 * (q - 1) * (s - 1)) := by
      field_simp
    rw [e, lt_div_iff₀ (by have : (0 : ℚ) < q - 1 := by linarith
                           have : (0 : ℚ) < s - 1 := by linarith
                           positivity)] at hupQ
    have hq1n : 1 ≤ q := hqP.one_lt.le
    have hs1n : 1 ≤ s := hsP.one_lt.le
    have : ((2 * b2 * (q - 1) * (s - 1) : ℕ) : ℚ) < ((a2 * q * s : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hq1n, Nat.cast_sub hs1n]; linarith
    exact_mod_cast this
  -- the scan covers q
  have hq5 : 5 < q := by omega
  have hskip : scanSkip st.K q = false := by
    simp only [scanSkip, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro h0
      rcases (Nat.dvd_prime hqP).1 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    · intro h0
      rcases (Nat.dvd_prime hqP).1 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    · intro h0
      rcases (Nat.dvd_prime hqP).1 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
    · cases hl : listed st.K q
      · rfl
      · exact absurd (mem_Kset.2 ((listed_iff st.K q).1 hl)) hqK
  rcases scanChk_spec st.K a1 b1 a2 b2 b exc st.q0 hchk q hq0 hqb with hc | ⟨e, -, hep, hex⟩
  · rw [hskip, Bool.false_or] at hc
    exact scanOk_false hb1 hqP.two_le hsP.two_le hc hlow hup
  · cases e with
    | d p w =>
      simp only [ScanExc.p] at hep; subst hep
      simp only [scanExcOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hex
      obtain ⟨⟨h1, h2⟩, h3⟩ := hex
      rcases (Nat.dvd_prime hqP).1 (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega
    | w p ws =>
      simp only [ScanExc.p] at hep; subst hep
      simp only [scanExcOk] at hex
      by_cases hA : 2 * (b1 * (p * p)) ≤ a1 * (p * p + p + 1)
      · exact scanOk_false hb1 hqP.two_le hsP.two_le
          (by simp [scanOk, hA]) hlow hup
      · exact scanW_false st.K hqP.two_le hsP (fun h => hsK (mem_Kset.2 h)) hup ws _
          (scanJ0_le hA hlow) hex

theorem scan_step {b : ℕ} {exc : List ScanExc} (h : scanState k st b exc = true) :
    Sat k ⟨st.K, st.A, b + 1⟩ N where
  odd := hS.odd
  perf := hS.perf
  card := hS.card
  ent := hS.ent
  nodup := hS.nodup
  anon := hS.anon
  apw := hS.apw
  q0 q hq hqN hqb := by
    dsimp only at hqb
    by_contra hK
    have hqP : q ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqN, N_ne_zero hS⟩
    have hqK : q ∉ Kset st := fun h => hK (mem_Kset.1 h)
    by_cases hlt : q < st.q0
    · exact hK (hS.q0 q hq hqN hlt)
    · exact scan_no_prime hS h hqP hqK (by omega) (by omega)

end

end Opn.Cert
