import Opn.SoundTree
import Opn.Valuation

/-!
# The VR rule (valuation bound for a Fermat prime `r` in `K`)

`vrOk k st r` holds when `r` is listed, `r ≥ 3`, `r - 1` is a power of two, the special prime is
listed, and `B + (k - |K|) * (m - 1) < emin(r)`, where
`m = #{x ∈ K : x.p ≡ 1 (mod r)} + (k - |K|)` and `B = ∑_{x ∈ K} term x` with
* `term x = 0` for `x.p = r`,
* `term x = c` for a fixed entry, where `c` is checked to satisfy `r^(c+1) ∤ σ(x.p^x.e)`,
* `term x = m - 1` for an open entry with `x.p ≡ 1 (mod r)`,
* `term x = 0` for any other open entry, unless it is the special entry with `x.p ≡ -1 (mod r)`
  (then the rule does not apply).
Soundness: `v_r(N) = ∑_{x ∣ N} v_r(σ(x^{E_x}))` (`Opn.Val.v_decomp`) and the term bounds of
`Opn.Val`.  (The definitions are in `Opn.Checker`.)
-/

namespace Opn.Cert

open ArithmeticFunction Finset Opn
open scoped ArithmeticFunction.sigma

theorem isFermat_spec {r : ℕ} (h : isFermat r = true) : 3 ≤ r ∧ ∃ a, r - 1 = 2 ^ a := by
  have : r = 3 ∨ r = 5 ∨ r = 17 ∨ r = 257 ∨ r = 65537 := by
    simp only [isFermat, Bool.or_eq_true, beq_iff_eq] at h; tauto
  rcases this with rfl | rfl | rfl | rfl | rfl
  exacts [⟨by norm_num, 1, rfl⟩, ⟨by norm_num, 2, rfl⟩, ⟨by norm_num, 4, rfl⟩,
    ⟨by norm_num, 8, rfl⟩, ⟨by norm_num, 16, rfl⟩]

theorem vUp_spec {r n c : ℕ} (h : vUp r n = some c) : ¬ r ^ (c + 1) ∣ n := by
  unfold vUp at h
  split at h
  · rename_i hne
    simp only [Option.some.injEq] at h
    subst h
    intro hd
    simp only [bne_iff_ne, ne_eq] at hne
    exact hne (Nat.mod_eq_zero_of_dvd hd)
  · simp at h

section
variable {k : ℕ} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

theorem card_mod_one_le (r : ℕ) :
    (N.primeFactors.filter fun q => q % r = 1).card ≤ vrM k st r := by
  have hsub : N.primeFactors.filter (fun q => q % r = 1) ⊆
      ((st.K.filter fun x => x.p % r == 1).map Entry.p).toFinset ∪ (N.primeFactors \ Kset st) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    by_cases hk : q ∈ Kset st
    · apply Finset.mem_union_left
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (mem_Kset.1 hk)
      rw [List.mem_toFinset]
      exact List.mem_map_of_mem (List.mem_filter.2 ⟨hx, by simpa using hq.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hq.1, hk⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((st.K.filter fun x => x.p % r == 1).map Entry.p).toFinset
    (N.primeFactors \ Kset st)
  have h3 : (N.primeFactors \ Kset st).card = k - st.K.length := by
    rw [Finset.card_sdiff_of_subset (Kset_sub hS), hS.card, Kset_card hS]
  have h4 := List.toFinset_card_le ((st.K.filter fun x => x.p % r == 1).map Entry.p)
  rw [List.length_map] at h4
  unfold vrM
  omega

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

/-- listed primes `≠ xp` plus unlisted primes bound the primes `≡ 1 (mod M)` other than `xp`. -/
theorem cnt_le (M xp : ℕ) :
    (N.primeFactors.filter fun q => q % M = 1 ∧ q ≠ xp).card ≤
      levCnt st.K xp M + (k - st.K.length) := by
  have hsub : N.primeFactors.filter (fun q => q % M = 1 ∧ q ≠ xp) ⊆
      ((st.K.filter fun y => y.p != xp && y.p % M == 1).map Entry.p).toFinset ∪
        (N.primeFactors \ Kset st) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    by_cases hk : q ∈ Kset st
    · apply Finset.mem_union_left
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (mem_Kset.1 hk)
      rw [List.mem_toFinset]
      refine List.mem_map_of_mem (List.mem_filter.2 ⟨hx, ?_⟩)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
      exact ⟨hq.2.2, hq.2.1⟩
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hq.1, hk⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ((st.K.filter fun y => y.p != xp && y.p % M == 1).map Entry.p).toFinset (N.primeFactors \ Kset st)
  have h3 : (N.primeFactors \ Kset st).card = k - st.K.length := by
    rw [Finset.card_sdiff_of_subset (Kset_sub hS), hS.card, Kset_card hS]
  have h4 := List.toFinset_card_le ((st.K.filter fun y => y.p != xp && y.p % M == 1).map Entry.p)
  rw [List.length_map] at h4
  unfold levCnt
  omega

/-- for an unlisted `x`: all listed primes plus the other `u - 1` unlisted ones. -/
theorem cnt_le_unl (M : ℕ) {x : ℕ} (hx : x ∈ N.primeFactors) (hxK : x ∉ Kset st) :
    (N.primeFactors.filter fun q => q % M = 1 ∧ q ≠ x).card ≤
      levCnt st.K 0 M + (k - st.K.length - 1) := by
  have hsub : N.primeFactors.filter (fun q => q % M = 1 ∧ q ≠ x) ⊆
      ((st.K.filter fun y => y.p != 0 && y.p % M == 1).map Entry.p).toFinset ∪
        (N.primeFactors \ Kset st).erase x := by
    intro q hq
    rw [Finset.mem_filter] at hq
    by_cases hk : q ∈ Kset st
    · apply Finset.mem_union_left
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (mem_Kset.1 hk)
      rw [List.mem_toFinset]
      refine List.mem_map_of_mem (List.mem_filter.2 ⟨hy, ?_⟩)
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
      exact ⟨(hS.ent y hy).1.ne_zero, hq.2.1⟩
    · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hq.2.2, Finset.mem_sdiff.2 ⟨hq.1, hk⟩⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ((st.K.filter fun y => y.p != 0 && y.p % M == 1).map Entry.p).toFinset
    ((N.primeFactors \ Kset st).erase x)
  have h3 : (N.primeFactors \ Kset st).card = k - st.K.length := by
    rw [Finset.card_sdiff_of_subset (Kset_sub hS), hS.card, Kset_card hS]
  have h3' := Finset.card_erase_of_mem (Finset.mem_sdiff.2 ⟨hx, hxK⟩)
  have h4 := List.toFinset_card_le ((st.K.filter fun y => y.p != 0 && y.p % M == 1).map Entry.p)
  rw [List.length_map] at h4
  unfold levCnt
  omega

omit hS in
theorem levB_ge {K : List Entry} {xp r u ℓ : ℕ} :
    ∀ T, (∀ t, ℓ ≤ t + levCnt K xp (r ^ (t + 1)) + u) → ℓ ≤ levB K xp r u T
  | 0, h => by simpa [levB] using h 0
  | T + 1, h => by
    unfold levB
    exact le_min (levB_ge T h) (h (T + 1))

/-- level form of the mod-1 term. -/
theorem lev_of_mod_one {r x : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hx : x ∈ N.primeFactors)
    (hxr : x % r = 1) (t : ℕ) :
    (σ 1 (x ^ N.factorization x)).factorization r ≤
      t + (N.primeFactors.filter fun q => q % r ^ (t + 1) = 1 ∧ q ≠ x).card :=
  Opn.Val.v_sigma_le_card_lev (E := N.factorization x) hr (by omega)
    (Nat.prime_of_mem_primeFactors hx) hxr N.primeFactors t
    (fun q hq hqd hqm => sigma_prime_mem hS hx hq hqd hqm hr3)

theorem term_le_lev_listed {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) {y : Entry} (hy : y ∈ st.K)
    (hyr : y.p % r = 1) :
    (σ 1 (y.p ^ N.factorization y.p)).factorization r ≤ levB st.K y.p r (k - st.K.length) levT := by
  obtain ⟨hxP, hxN, -, -⟩ := hS.ent y hy
  have hxmem : y.p ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨hxP, hxN, hS.perf.2.ne'⟩
  apply levB_ge
  intro t
  have := lev_of_mod_one hS hr hr3 hxmem hyr t
  have := cnt_le hS (r ^ (t + 1)) y.p
  omega

theorem term_le_lev_unl {r x : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hx : x ∈ N.primeFactors)
    (hxK : x ∉ Kset st) (hxr : x % r = 1) :
    (σ 1 (x ^ N.factorization x)).factorization r ≤ levB st.K 0 r (k - st.K.length - 1) levT := by
  apply levB_ge
  intro t
  have := lev_of_mod_one hS hr hr3 hx hxr t
  have := cnt_le_unl hS (r ^ (t + 1)) hx hxK
  omega

/-- a prime factor `x ≡ 1 (mod r)` contributes at most `m - 1`. -/
theorem term_le_of_mod_one {r x : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hx : x ∈ N.primeFactors)
    (hxr : x % r = 1) :
    (σ 1 (x ^ N.factorization x)).factorization r ≤ vrM k st r - 1 := by
  have hxP := Nat.prime_of_mem_primeFactors hx
  have hN0 : N ≠ 0 := hS.perf.2.ne'
  have hσN : σ 1 N = 2 * N := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hS.perf.2).1 hS.perf
  have hdv : σ 1 (x ^ N.factorization x) ∣ 2 * N := hσN ▸ sigma_ordProj_dvd hxP hN0
  have hle := Opn.Val.v_sigma_le_card (E := N.factorization x) hr (by omega) hxP hxr
    N.primeFactors (by
      intro q hq hqd hqm
      have h2N : q ∣ 2 * N := dvd_trans hqd hdv
      have hq2 : q ≠ 2 := by
        rintro rfl
        rw [Nat.mod_eq_of_lt (by omega)] at hqm
        omega
      have : q ∣ N := (Nat.Coprime.dvd_mul_left
        ((Nat.coprime_primes hq Nat.prime_two).2 hq2)).1 h2N
      exact Nat.mem_primeFactors.2 ⟨hq, this, hN0⟩)
  have hsub : N.primeFactors.filter (fun q => q % r = 1 ∧ q ≠ x) ⊆
      (N.primeFactors.filter fun q => q % r = 1).erase x := by
    intro q hq
    simp only [Finset.mem_filter] at hq
    exact Finset.mem_erase.2 ⟨hq.2.2, Finset.mem_filter.2 ⟨hq.1, hq.2.1⟩⟩
  have hxm : x ∈ N.primeFactors.filter fun q => q % r = 1 := Finset.mem_filter.2 ⟨hx, hxr⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hxm] at h1
  have := card_mod_one_le hS r
  omega

/-- the special prime `x ≡ -1 (mod r)` (odd exponent) contributes at most `v_r(x+1) + m`. -/
theorem term_le_of_neg {r x c : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hx : x ∈ N.primeFactors)
    (hxr : x % r = r - 1) (hodd : N.factorization x % 2 = 1) (hc : ¬ r ^ (c + 1) ∣ x + 1) :
    (σ 1 (x ^ N.factorization x)).factorization r ≤ c + vrM k st r := by
  have hxP := Nat.prime_of_mem_primeFactors hx
  have hN0 : N ≠ 0 := hS.perf.2.ne'
  have hσN : σ 1 N = 2 * N := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hS.perf.2).1 hS.perf
  have hdv : σ 1 (x ^ N.factorization x) ∣ 2 * N := hσN ▸ sigma_ordProj_dvd hxP hN0
  have hle := Opn.Val.v_sigma_neg_le (E := N.factorization x) hr (by omega) hxP hxr hodd
    N.primeFactors (by
      intro q hq hqd hqm
      have h2N : q ∣ 2 * N := dvd_trans hqd hdv
      have hq2 : q ≠ 2 := by
        rintro rfl
        rw [Nat.mod_eq_of_lt (by omega)] at hqm
        omega
      have : q ∣ N := (Nat.Coprime.dvd_mul_left
        ((Nat.coprime_primes hq Nat.prime_two).2 hq2)).1 h2N
      exact Nat.mem_primeFactors.2 ⟨hq, this, hN0⟩)
  have hv : (x + 1).factorization r ≤ c := by
    by_contra hlt
    exact hc ((hr.pow_dvd_iff_le_factorization (by omega)).2 (by omega))
  have hsub : N.primeFactors.filter (fun q => q % r = 1 ∧ q ≠ x) ⊆
      N.primeFactors.filter fun q => q % r = 1 := by
    intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1⟩
  have h1 := Finset.card_le_card hsub
  have := card_mod_one_le hS r
  omega

/-- an unlisted prime factor has an even exponent once the special prime is listed. -/
theorem unlisted_even (hsu : specialUsed st.K = true) {q : ℕ} (hq : q ∈ N.primeFactors)
    (hqK : q ∉ Kset st) : N.factorization q % 2 = 0 := by
  by_contra hodd
  obtain ⟨z, hz, hzo⟩ := specialUsed_spec hS hsu
  have := odd_exp_unique hS.odd hS.perf (by omega : N.factorization q % 2 = 1) hzo
  exact hqK (mem_Kset.2 (this ▸ List.mem_map_of_mem hz))

theorem term_le {r m' t : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) {a : ℕ} (ha : r - 1 = 2 ^ a)
    (hsu : specialUsed st.K = true ∨ noSpecial st.K = true) (hm : m' = vrM k st r) {x : Entry} (hx : x ∈ st.K)
    (h : vrTerm r m' st.K (k - st.K.length) x = some t) :
    (σ 1 (x.p ^ N.factorization x.p)).factorization r ≤ t := by
  obtain ⟨hxP, hxN, hfx, hox⟩ := hS.ent x hx
  have hN0 : N ≠ 0 := hS.perf.2.ne'
  have hxmem : x.p ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨hxP, hxN, hN0⟩
  have hσ0 : σ 1 (x.p ^ N.factorization x.p) ≠ 0 := (Opn.Val.sigma_pp_pos hxP).ne'
  unfold vrTerm at h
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
  · split at h
    · rename_i c hc
      simp only [Option.some.injEq] at h
      subst h hm
      simp only [Bool.and_eq_true, beq_iff_eq] at h4
      exact term_le_of_neg hS hr hr3 hxmem h4.2 (entry_t1_odd hS hx h4.1) (vUp_spec hc)
    · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    simp only [beq_iff_eq, Bool.and_eq_true, not_and] at h1 h3 h4
    have hx2 : h2 = h2 := rfl
    have hfx' : x.fixd = false := by simpa using h2
    apply le_of_eq
    apply Nat.factorization_eq_zero_of_not_dvd
    by_cases ht : x.t = 1
    · have hodd := entry_t1_odd hS hx ht
      have h41 := (odd_exp_mod4 hS.odd hS.perf hodd).2
      exact Opn.Val.not_dvd_special hr ha hxP h41 h3 (h4 ht)
    · have hforce : x.t = 2 ∨ x.p % 4 = 3 ∨ specialUsed st.K = true := by
        rcases hsu with hsu | hns
        · exact Or.inr (Or.inr hsu)
        · unfold noSpecial at hns
          have := List.all_eq_true.1 hns x hx
          simp only [hfx', Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at this
          rcases this with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      have hev := entry_even hS hx ht hforce
      exact Opn.Val.not_dvd_even hr ha hxP hev h3

theorem vrSum_le {r m' : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) {a : ℕ} (ha : r - 1 = 2 ^ a)
    (hsu : specialUsed st.K = true ∨ noSpecial st.K = true) (hm : m' = vrM k st r) :
    ∀ (L : List Entry) (B : ℕ), (∀ x ∈ L, x ∈ st.K) → vrSum r m' st.K (k - st.K.length) L = some B →
      (L.map fun x => (σ 1 (x.p ^ N.factorization x.p)).factorization r).sum ≤ B
  | [], B, _, h => by simp [vrSum] at h; simp [h]
  | x :: L, B, hL, h => by
    unfold vrSum at h
    split at h
    · rename_i a1 b1 ha1 hb1
      simp only [Option.some.injEq] at h
      subst h
      simp only [List.map_cons, List.sum_cons]
      have e1 := term_le hS hr hr3 ha hsu hm (hL x List.mem_cons_self) ha1
      have e2 := vrSum_le hr hr3 ha hsu hm L b1 (fun y hy => hL y (List.mem_cons_of_mem _ hy)) hb1
      omega
    · simp at h

theorem vr_sound {r : ℕ} (h : vrOk k st r = true) : False := by
  unfold vrOk at h
  split at h
  · exact absurd h (by simp)
  rename_i y hy
  obtain ⟨hyK, hyp⟩ := findEntry_spec hy
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hF, hsu⟩, h⟩ := h
  obtain ⟨hr3, a, hpow⟩ := isFermat_spec hF
  split at h
  · exact absurd h (by simp)
  rename_i B hB
  simp only [decide_eq_true_eq] at h
  have hrP : r.Prime := hyp ▸ (hS.ent y hyK).1
  have hr2 : r ≠ 2 := by omega
  have hE := eminEff_le hS hyK
  rw [hyp] at hE
  have hdec := Opn.Val.v_decomp hS.perf hr2
  set c := fun x => (σ 1 (x ^ N.factorization x)).factorization r with hc
  -- listed part
  have hK : ∑ x ∈ Kset st, c x ≤ B := by
    unfold Kset
    rw [List.sum_toFinset _ hS.nodup, List.map_map]
    exact vrSum_le hS hrP hr3 hpow (Or.inl hsu) rfl st.K B (fun x hx => hx) hB
  -- unlisted part
  have hU : ∑ x ∈ N.primeFactors \ Kset st, c x ≤
      (k - st.K.length) * levB st.K 0 r (k - st.K.length - 1) levT := by
    set L := levB st.K 0 r (k - st.K.length - 1) levT with hL
    have hcard : (N.primeFactors \ Kset st).card = k - st.K.length := by
      rw [Finset.card_sdiff_of_subset (Kset_sub hS), hS.card, Kset_card hS]
    rw [← hcard, ← smul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro q hq
    obtain ⟨hqP, hqK⟩ := Finset.mem_sdiff.1 hq
    by_cases hqr : q % r = 1
    · rw [hL]; exact term_le_lev_unl hS hrP hr3 hqP hqK hqr
    · have hev := unlisted_even hS hsu hqP hqK
      have : c q = 0 := Nat.factorization_eq_zero_of_not_dvd
        (Opn.Val.not_dvd_even hrP hpow (Nat.prime_of_mem_primeFactors hqP) hev hqr)
      omega
  have hsplit := Finset.sum_sdiff (f := c) (Kset_sub hS)
  have : N.factorization r = ∑ x ∈ N.primeFactors, c x := hdec
  omega

end

end Opn.Cert
