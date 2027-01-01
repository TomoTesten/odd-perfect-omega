import Opn.SoundLeaves

/-!
# Soundness of the UPW rule (UP with candidate scan)

The unlisted primes of `N` are distinct, unlisted, and `≥ q0`, and a scanned integer is either
listed, composite (it has a proper divisor), or a candidate. So the `i`-th smallest unlisted
prime is at least the `i`-th candidate, and `t ↦ t/(t-1)` is decreasing.
-/

namespace Opn.Cert

open ArithmeticFunction Finset Opn

theorem ratio_anti {m n : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) :
    (m : ℚ) / (m - 1) ≤ (n : ℚ) / (n - 1) := by
  have hn' : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hm' : (n : ℚ) ≤ m := by exact_mod_cast hm
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem ratio_nonneg {m : ℕ} (hm : 2 ≤ m) : (0 : ℚ) ≤ (m : ℚ) / (m - 1) := by
  have : (2 : ℚ) ≤ m := by exact_mod_cast hm
  apply div_nonneg <;> linarith

/-- The scan bounds the product over any `u` unlisted primes `≥ n`. -/
theorem upScan_spec (K : List Entry) :
    ∀ (ws : List ℕ) (n u : ℕ) (r : ℕ × ℕ), upScan K n ws u = some r →
      ∀ S : Finset ℕ, (∀ s ∈ S, s.Prime ∧ n ≤ s ∧ s ∉ K.map Entry.p) → S.card = u →
        0 < r.2 ∧ ∏ s ∈ S, ((s : ℚ) / (s - 1)) ≤ (r.1 : ℚ) / r.2 := by
  intro ws
  induction ws with
  | nil =>
    intro n u r h S hS hc
    cases u with
    | zero =>
      simp only [upScan, Option.some.injEq] at h; subst h
      rw [Finset.card_eq_zero.1 hc]; simp
    | succ u => simp [upScan] at h
  | cons w ws ih =>
    intro n u r h S hS hc
    cases u with
    | zero =>
      simp only [upScan, Option.some.injEq] at h; subst h
      rw [Finset.card_eq_zero.1 hc]; simp
    | succ u =>
      -- elements of S that are not `n` are `≥ n + 1`
      have hshift : n ∉ S → ∀ s ∈ S, s.Prime ∧ n + 1 ≤ s ∧ s ∉ K.map Entry.p := by
        intro hnS s hs
        obtain ⟨h1, h2, h3⟩ := hS s hs
        refine ⟨h1, ?_, h3⟩
        rcases Nat.lt_or_eq_of_le h2 with h4 | h4
        · omega
        · exact absurd (h4 ▸ hs) hnS
      simp only [upScan] at h
      by_cases hw0 : w = 0
      · simp only [hw0, beq_self_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hl
          have hnS : n ∉ S := fun hn => (hS n hn).2.2 ((listed_iff K n).1 hl)
          exact ih (n + 1) (u + 1) r h S (hshift hnS) hc
        · simp at h
      have hb0 : (w == 0) = false := by simpa using hw0
      simp only [hb0, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hw1 : w = 1
      · simp only [hw1, beq_self_eq_true, ↓reduceIte] at h
        split at h
        swap
        · simp at h
        rename_i hn2
        split at h
        swap
        · simp at h
        rename_i r' hr'
        simp only [Option.some.injEq] at h
        subst h
        -- remove the least element of S
        have hne : S.Nonempty := Finset.card_pos.1 (by omega)
        set m := S.min' hne with hm
        have hmS : m ∈ S := Finset.min'_mem S hne
        have hcard' : (S.erase m).card = u := by rw [Finset.card_erase_of_mem hmS, hc]; rfl
        have hS' : ∀ s ∈ S.erase m, s.Prime ∧ n + 1 ≤ s ∧ s ∉ K.map Entry.p := by
          intro s hs
          obtain ⟨hsm, hsS⟩ := Finset.mem_erase.1 hs
          obtain ⟨h1, h2, h3⟩ := hS s hsS
          have : m ≤ s := Finset.min'_le S s hsS
          have hmn : n ≤ m := (hS m hmS).2.1
          refine ⟨h1, ?_, h3⟩
          omega
        obtain ⟨hpos, hle⟩ := ih (n + 1) u r' hr' (S.erase m) hS' hcard'
        have hm2 : 2 ≤ m := (hS m hmS).1.two_le
        have hnm : n ≤ m := (hS m hmS).2.1
        refine ⟨Nat.mul_pos (by omega) hpos, ?_⟩
        rw [← Finset.mul_prod_erase S _ hmS]
        have hrat := ratio_anti hn2 hnm
        have hn2' : (2 : ℚ) ≤ n := by exact_mod_cast hn2
        calc (m : ℚ) / (m - 1) * ∏ s ∈ S.erase m, (s : ℚ) / (s - 1)
            ≤ (n : ℚ) / (n - 1) * ((r'.1 : ℚ) / r'.2) :=
              mul_le_mul hrat hle (Finset.prod_nonneg fun s hs => ratio_nonneg
                (hS' s hs).1.two_le) (ratio_nonneg hn2)
          _ = ((n * r'.1 : ℕ) : ℚ) / ((n - 1) * r'.2 : ℕ) := by
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
              push_cast
              rw [mul_div_mul_comm]
      · have hb1 : (w == 1) = false := by simpa using hw1
        simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hdiv
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
          obtain ⟨hwn, hmod⟩ := hdiv
          have hnS : n ∉ S := by
            intro hn
            have hp := (hS n hn).1
            have hdvd : w ∣ n := Nat.dvd_of_mod_eq_zero hmod
            rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
            · exact hw1 h1
            · omega
          exact ih (n + 1) (u + 1) r h S (hshift hnS) hc
        · simp at h

section
variable {k : ℕ} {T : List St} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

theorem upw_sound {ws : List ℕ} (h : check k T st (.upw ws) = true) : False := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, hq0⟩, h⟩ := h
  split at h
  · exact absurd h (by simp)
  rename_i r hr
  simp only [decide_eq_true_eq] at h
  have hN0 := N_ne_zero hS
  have h2 : abund N = 2 := abund_of_perfect hS.perf
  rw [abund_eq_prod hN0, ← prod_sdiff (Kset_sub hS)] at h2
  set R := N.primeFactors \ Kset st
  have hRcard : R.card = k - st.K.length := by
    rw [card_sdiff_of_subset (Kset_sub hS), Kset_card hS, hS.card]
  have hRS : ∀ s ∈ R, s.Prime ∧ st.q0 ≤ s ∧ s ∉ st.K.map Entry.p := by
    intro s hs
    obtain ⟨hsN, hsK⟩ := mem_sdiff.1 hs
    exact ⟨Nat.prime_of_mem_primeFactors hsN, unlisted_ge hS hsN hsK, fun h => hsK (mem_Kset.2 h)⟩
  obtain ⟨hr2, hscan⟩ := upScan_spec st.K ws st.q0 _ r hr R hRS hRcard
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
  have hR : ∏ p ∈ R, abund (p ^ N.factorization p) ≤ ∏ p ∈ R, ((p : ℚ) / (p - 1)) := by
    apply prod_le_prod₀
    · intro p hp
      exact le_trans zero_le_one
        (one_le_abund_prime_pow (Nat.prime_of_mem_primeFactors (mem_sdiff.1 hp).1) _)
    · intro p hp
      exact le_of_lt (abund_prime_pow_lt (Nat.prime_of_mem_primeFactors (mem_sdiff.1 hp).1) _)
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
      have hle := le_trans hKpos hK
      rw [← this] at hK
      -- the listed part of the abundancy is ≥ 1, contradiction with ≤ 0
      have h1 : (1 : ℚ) ≤ ∏ p ∈ Kset st, abund (p ^ N.factorization p) :=
        one_le_prod₀ fun p hp => one_le_abund_prime_pow
          (Nat.prime_of_mem_primeFactors (Kset_sub hS hp)) _
      linarith
    · exact h0
  have hf : ((upB st.K st.q0 0).1 : ℚ) * r.1 < 2 * ((upB st.K st.q0 0).2 * r.2) := by
    exact_mod_cast h
  have hf2 : (st.K.map upLocal).prod * ((r.1 : ℚ) / r.2) < 2 := by
    rw [← hUf, div_mul_div_comm, div_lt_iff₀ (by positivity)]
    linarith
  have hRpos : 0 ≤ ∏ p ∈ R, abund (p ^ N.factorization p) := prod_nonneg fun p hp =>
    le_trans zero_le_one (one_le_abund_prime_pow (Nat.prime_of_mem_primeFactors (mem_sdiff.1 hp).1) _)
  have : (2 : ℚ) ≤ (st.K.map upLocal).prod * ((r.1 : ℚ) / r.2) := by
    calc (2 : ℚ) = (∏ p ∈ R, abund (p ^ N.factorization p)) *
          ∏ p ∈ Kset st, abund (p ^ N.factorization p) := h2.symm
      _ ≤ ((r.1 : ℚ) / r.2) * (st.K.map upLocal).prod :=
          mul_le_mul (hR.trans hscan) hK hKpos (by positivity)
      _ = _ := mul_comm _ _
  linarith

end

end Opn.Cert
