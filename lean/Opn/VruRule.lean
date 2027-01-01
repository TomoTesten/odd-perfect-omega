import Opn.VrRule
import Opn.SoundUpw

/-!
# The VRU rule (valuation bound with the special prime unlisted)

If no listed entry can carry the odd exponent, the special prime `π` is unlisted.  For a listed
Fermat prime `r` the valuation count of `Opn.Cert.vrOk` then leaves a gap
`t = emin(r) - (B + u (m - 1) + 1)`, which `π` must cover: `v_r(σ(π^e)) ≤ v_r(π + 1) + m`
(`Opn.Val.v_sigma_neg_le`, and `≤ m - 1` or `0` when `π ≢ -1 (mod r)`).  So `2 r^t ∣ π + 1`
and `π ≥ P := 2 r^t - 1`.  The rule closes the state when UP over the other `u - 1` unlisted
primes (bounded by a candidate scan, as in UPW) and `π/(π-1) ≤ P/(P-1)` stays below `2`.
-/

namespace Opn.Cert

open ArithmeticFunction Finset Opn
open scoped ArithmeticFunction.sigma

section
variable {k : ℕ} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

/-- a prime `q ≡ 1 (mod r)` dividing `σ(x^E)`, `x ∣ N`, divides `N`. -/
theorem sigma_prime_mem {r x q : ℕ} (hx : x ∈ N.primeFactors) (hq : q.Prime)
    (hqd : q ∣ σ 1 (x ^ N.factorization x)) (hqm : q % r = 1) (hr3 : 3 ≤ r) :
    q ∈ N.primeFactors := by
  have hxP := Nat.prime_of_mem_primeFactors hx
  have hN0 : N ≠ 0 := hS.perf.2.ne'
  have hσN : σ 1 N = 2 * N := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hS.perf.2).1 hS.perf
  have hdv : σ 1 (x ^ N.factorization x) ∣ 2 * N := hσN ▸ sigma_ordProj_dvd hxP hN0
  have h2N : q ∣ 2 * N := dvd_trans hqd hdv
  have hq2 : q ≠ 2 := by
    rintro rfl
    rw [Nat.mod_eq_of_lt (by omega)] at hqm
    omega
  have : q ∣ N := (Nat.Coprime.dvd_mul_left
    ((Nat.coprime_primes hq Nat.prime_two).2 hq2)).1 h2N
  exact Nat.mem_primeFactors.2 ⟨hq, this, hN0⟩

/-- the special prime is unlisted when `noSpecial` holds. -/
theorem special_unlisted (hns : noSpecial st.K = true) {π : ℕ} (hπ : N.factorization π % 2 = 1) :
    π ∉ Kset st := by
  intro hK
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (mem_Kset.1 hK)
  have h := List.all_eq_true.1 hns x hx
  obtain ⟨-, -, hf, ho⟩ := hS.ent x hx
  cases hfx : x.fixd
  · simp only [hfx, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · have := ((ho hfx).2.2 h); omega
    · have := (odd_exp_mod4 hS.odd hS.perf hπ).1; omega
  · simp only [hfx, ↓reduceIte, beq_iff_eq] at h
    have := (hf hfx).1; omega

/-- the forced divisibility `2 r^t ∣ π + 1`. -/
theorem vru_dvd (hns : noSpecial st.K = true) (hu : 1 ≤ k - st.K.length) {π : ℕ}
    (hπN : π ∈ N.primeFactors) (hπ : N.factorization π % 2 = 1) (r : ℕ) :
    2 * r ^ vruT k st r ∣ π + 1 := by
  have hπP := Nat.prime_of_mem_primeFactors hπN
  have hπ4 := odd_exp_mod4 hS.odd hS.perf hπ
  have h2 : 2 ∣ π + 1 := by omega
  unfold vruT
  split
  · simpa using h2
  rename_i y hy
  obtain ⟨hyK, hyp⟩ := findEntry_spec hy
  split
  swap
  · simpa using h2
  rename_i hcond
  obtain ⟨hr3, a, hpow⟩ := isFermat_spec hcond
  split
  · simpa using h2
  rename_i B hB
  have hrP : r.Prime := hyp ▸ (hS.ent y hyK).1
  have hr2 : r ≠ 2 := by omega
  set m := vrM k st r with hm
  set u := k - st.K.length with hu'
  have hE := eminEff_le hS hyK
  rw [hyp] at hE
  have hdec := Opn.Val.v_decomp hS.perf hr2
  set c := fun x => (σ 1 (x ^ N.factorization x)).factorization r with hc
  have hπK := special_unlisted hS hns hπ
  -- listed part
  have hK : ∑ x ∈ Kset st, c x ≤ B := by
    unfold Kset
    rw [List.sum_toFinset _ hS.nodup, List.map_map]
    exact vrSum_le hS hrP hr3 hpow (Or.inr hns) rfl st.K B (fun x hx => hx) hB
  set R := N.primeFactors \ Kset st with hR
  have hπR : π ∈ R := Finset.mem_sdiff.2 ⟨hπN, hπK⟩
  have hRcard : R.card = u := by
    rw [Finset.card_sdiff_of_subset (Kset_sub hS), hS.card, Kset_card hS]
  -- the other unlisted primes have even exponents
  have hO : ∑ x ∈ R.erase π, c x ≤ (u - 1) * (m - 1) := by
    have hcard : (R.erase π).card = u - 1 := by rw [Finset.card_erase_of_mem hπR, hRcard]
    rw [← hcard, ← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro q hq
    obtain ⟨hqπ, hqR⟩ := Finset.mem_erase.1 hq
    obtain ⟨hqP, hqK⟩ := Finset.mem_sdiff.1 hqR
    by_cases hqr : q % r = 1
    · exact term_le_of_mod_one hS hrP hr3 hqP hqr
    · have hev : N.factorization q % 2 = 0 := by
        by_contra ho
        exact hqπ (odd_exp_unique hS.odd hS.perf (by omega) hπ)
      have : c q = 0 := Nat.factorization_eq_zero_of_not_dvd
        (Opn.Val.not_dvd_even hrP hpow (Nat.prime_of_mem_primeFactors hqP) hev hqr)
      omega
  -- the special prime
  have hπc : c π ≤ (π + 1).factorization r + m := by
    by_cases h1 : π % r = 1
    · have := term_le_of_mod_one hS hrP hr3 hπN h1
      show (σ 1 (π ^ N.factorization π)).factorization r ≤ (π + 1).factorization r + vrM k st r
      omega
    by_cases h2 : π % r = r - 1
    · have hle := Opn.Val.v_sigma_neg_le hrP hr2 hπP h2 hπ N.primeFactors
        (fun q hq hqd hqm => sigma_prime_mem hS hπN hq hqd hqm hr3)
      have hsub : N.primeFactors.filter (fun q => q % r = 1 ∧ q ≠ π) ⊆
          N.primeFactors.filter fun q => q % r = 1 := by
        intro q hq
        simp only [Finset.mem_filter] at hq ⊢
        exact ⟨hq.1, hq.2.1⟩
      have h3 := Finset.card_le_card hsub
      have h4 := card_mod_one_le hS r
      show (σ 1 (π ^ N.factorization π)).factorization r ≤ (π + 1).factorization r + vrM k st r
      omega
    · have : c π = 0 := Nat.factorization_eq_zero_of_not_dvd
        (Opn.Val.not_dvd_special hrP hpow hπP hπ4.2 h1 h2)
      omega
  have hsplit : ∑ x ∈ R, c x + ∑ x ∈ Kset st, c x = ∑ x ∈ N.primeFactors, c x :=
    Finset.sum_sdiff (Kset_sub hS)
  have hsplitR := Finset.add_sum_erase R c hπR
  have htot : N.factorization r = ∑ x ∈ N.primeFactors, c x := hdec
  -- arithmetic
  have hmu : u ≤ m := by rw [hm]; unfold vrM; omega
  obtain ⟨u', hu''⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
  have hmul : u * (m - 1) = (u - 1) * (m - 1) + (m - 1) := by
    rw [hu'', Nat.succ_mul]; simp
  have hv : eminEff (specialUsed st.K) y - (B + u * (m - 1) + 1) ≤ (π + 1).factorization r := by
    omega
  have hrt : r ^ (eminEff (specialUsed st.K) y - (B + u * (m - 1) + 1)) ∣ π + 1 :=
    (hrP.pow_dvd_iff_le_factorization (by omega)).2 hv
  have hcop : Nat.Coprime 2 (r ^ (eminEff (specialUsed st.K) y - (B + u * (m - 1) + 1))) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hrP).2 (Ne.symm hr2))
  exact hcop.mul_dvd_of_dvd_of_dvd h2 hrt

theorem vru_sound {r : ℕ} {ws : List ℕ} (h : vruOk k st r ws = true) : False := by
  unfold vruOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hns, hu⟩, h⟩ := h
  split at h
  · exact absurd h (by simp)
  rename_i w hw
  simp only [decide_eq_true_eq] at h
  obtain ⟨π, hπP, hπN, hπ⟩ := exists_odd_exp hS.odd hS.perf
  have hN0 := N_ne_zero hS
  have hπmem : π ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨hπP, hπN, hN0⟩
  have hπK := special_unlisted hS hns hπ
  have hdvd := vru_dvd hS hns hu hπmem hπ r
  set P := 2 * r ^ vruT k st r - 1 with hP
  have hPπ : P ≤ π := by
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hP2 : 2 ≤ P := by
    by_contra hlt
    have : P - 1 = 0 := by omega
    rw [this, mul_zero, mul_zero] at h
    omega
  -- abundancy
  have h2 : abund N = 2 := abund_of_perfect hS.perf
  rw [abund_eq_prod hN0, ← prod_sdiff (Kset_sub hS)] at h2
  set R := N.primeFactors \ Kset st
  have hπR : π ∈ R := Finset.mem_sdiff.2 ⟨hπmem, hπK⟩
  have hRcard : (R.erase π).card = k - st.K.length - 1 := by
    rw [Finset.card_erase_of_mem hπR, card_sdiff_of_subset (Kset_sub hS), Kset_card hS, hS.card]
  have hRS : ∀ s ∈ R.erase π, s.Prime ∧ st.q0 ≤ s ∧ s ∉ st.K.map Entry.p := by
    intro s hs
    obtain ⟨hsN, hsK⟩ := mem_sdiff.1 (Finset.mem_of_mem_erase hs)
    exact ⟨Nat.prime_of_mem_primeFactors hsN, unlisted_ge hS hsN hsK, fun h => hsK (mem_Kset.2 h)⟩
  obtain ⟨hw2, hscan⟩ := upScan_spec st.K ws st.q0 _ w hw (R.erase π) hRS hRcard
  have hK : ∏ p ∈ Kset st, abund (p ^ N.factorization p) ≤ (st.K.map upLocal).prod := by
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
  have hO : ∏ p ∈ R.erase π, abund (p ^ N.factorization p) ≤ (w.1 : ℚ) / w.2 := by
    refine le_trans ?_ hscan
    apply prod_le_prod₀
    · intro p hp; exact hab p (Finset.mem_of_mem_erase hp)
    · intro p hp
      exact le_of_lt (abund_prime_pow_lt
        (Nat.prime_of_mem_primeFactors (mem_sdiff.1 (Finset.mem_of_mem_erase hp)).1) _)
  have hπb : abund (π ^ N.factorization π) ≤ (P : ℚ) / (P - 1) :=
    le_trans (le_of_lt (abund_prime_pow_lt hπP _)) (ratio_anti hP2 hPπ)
  have hRb : ∏ p ∈ R, abund (p ^ N.factorization p) ≤ (P : ℚ) / (P - 1) * ((w.1 : ℚ) / w.2) := by
    rw [← Finset.mul_prod_erase R _ hπR]
    exact mul_le_mul hπb hO (prod_nonneg fun p hp => hab p (Finset.mem_of_mem_erase hp))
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
      rw [← this] at hK
      have h1 : (1 : ℚ) ≤ ∏ p ∈ Kset st, abund (p ^ N.factorization p) :=
        one_le_prod₀ fun p hp => one_le_abund_prime_pow
          (Nat.prime_of_mem_primeFactors (Kset_sub hS hp)) _
      linarith
    · exact h0
  have hP1 : (1 : ℚ) < P := by exact_mod_cast hP2
  have hPsub : ((P - 1 : ℕ) : ℚ) = (P : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hf : ((upB st.K st.q0 0).1 : ℚ) * w.1 * P < 2 * ((upB st.K st.q0 0).2 * w.2 * ((P : ℚ) - 1)) := by
    rw [← hPsub]; exact_mod_cast h
  have hw2' : (0 : ℚ) < w.2 := by exact_mod_cast hw2
  have hb' : (0 : ℚ) < (upB st.K st.q0 0).2 := by exact_mod_cast hfpos
  have hf2 : (st.K.map upLocal).prod * ((P : ℚ) / (P - 1) * ((w.1 : ℚ) / w.2)) < 2 := by
    rw [← hUf, div_mul_div_comm, div_mul_div_comm, div_lt_iff₀ (by positivity)]
    linarith
  have : (2 : ℚ) ≤ (st.K.map upLocal).prod * ((P : ℚ) / (P - 1) * ((w.1 : ℚ) / w.2)) := by
    calc (2 : ℚ) = (∏ p ∈ R, abund (p ^ N.factorization p)) *
          ∏ p ∈ Kset st, abund (p ^ N.factorization p) := h2.symm
      _ ≤ ((P : ℚ) / (P - 1) * ((w.1 : ℚ) / w.2)) * (st.K.map upLocal).prod :=
          mul_le_mul hRb hK hKpos (by
            have := ratio_nonneg hP2
            positivity)
      _ = _ := mul_comm _ _
  linarith

end

end Opn.Cert
