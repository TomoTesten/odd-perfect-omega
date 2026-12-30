import Opn.SoundBase

/-!
# Soundness, part 2: the leaf rules LOW, UP, EXACT
-/

namespace Opn.Cert

open ArithmeticFunction Finset Opn
open scoped ArithmeticFunction.sigma

theorem ratio_lt_iff {a b : ℕ} (hb : 0 < b) : 2 * b < a ↔ (2 : ℚ) < (a : ℚ) / b := by
  rw [lt_div_iff₀ (by exact_mod_cast hb)]; norm_cast

/-- the fold inside `upB` -/
def upFold (K : List Entry) : ℕ × ℕ :=
  K.foldl (fun (acc : ℕ × ℕ) x =>
    if x.fixd then (acc.1 * sig x.p x.e, acc.2 * x.p ^ x.e) else (acc.1 * x.p, acc.2 * (x.p - 1)))
    (1, 1)

theorem upB_eq (K : List Entry) (q0 u : ℕ) :
    upB K q0 u = ((upFold K).1 * q0 ^ u, (upFold K).2 * (q0 - 1) ^ u) := rfl

/-- the upper-bound fold as a product of local factors -/
noncomputable def upLocal (x : Entry) : ℚ :=
  if x.fixd then abund (x.p ^ x.e) else (x.p : ℚ) / (x.p - 1)

section

variable {k : ℕ} {T : List St} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

theorem lowB_den_pos : 0 < (lowB st.K).2 := by
  unfold lowB; rw [foldl_pair]
  simp only [one_mul]
  apply List.prod_pos
  intro m hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
  exact pow_pos (hS.ent x hx).1.pos _

theorem low_sound (h : check k T st .low = true) : False := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨-, h⟩ := h
  have hb := lowB_den_pos hS
  have hle := lowB_le_two hS
  rcases h with hgt | ⟨heq, hc⟩
  · exact absurd hle (not_le.2 ((ratio_lt_iff hb).1 hgt))
  · have hL : ((lowB st.K).1 : ℚ) / (lowB st.K).2 = 2 := by
      rw [heq]; push_cast; field_simp
    obtain ⟨q, hq, hqK⟩ : ∃ q ∈ N.primeFactors, q ∉ Kset st := by
      rcases hc with hlt | hA
      · exact exists_unlisted hS (by omega)
      · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hA
        exact ⟨_, (minFac_anon_unlisted hS ha).1, (minFac_anon_unlisted hS ha).2⟩
    have := lowB_mul_le_of_unlisted hS hq hqK
    rw [hL] at this
    have hq0 : (0 : ℚ) < 1 / q := by
      have := (Nat.prime_of_mem_primeFactors hq).pos
      positivity
    linarith

theorem upB_fold_eq :
    ((upFold st.K).1 : ℚ) / (upFold st.K).2 = (st.K.map upLocal).prod := by
  have hf : upFold st.K = st.K.foldl (fun (acc : ℕ × ℕ) x =>
      (acc.1 * (if x.fixd then sig x.p x.e else x.p),
       acc.2 * (if x.fixd then x.p ^ x.e else x.p - 1))) (1, 1) := by
    unfold upFold
    congr 1
    funext acc x
    split_ifs <;> rfl
  rw [hf, foldl_pair]
  simp only [one_mul]
  rw [list_prod_div]
  congr 1
  apply List.map_congr_left
  intro x hx
  have hp := (hS.ent x hx).1
  unfold upLocal
  split_ifs
  · rw [abund_prime_pow_eq hp]
  · rw [Nat.cast_sub hp.one_le]; simp

theorem abund_le_upB :
    (2 : ℚ) ≤ ((upB st.K st.q0 (k - st.K.length)).1 : ℚ) / (upB st.K st.q0 (k - st.K.length)).2
      ∨ st.q0 < 2 := by
  by_cases hq0 : st.q0 < 2
  · exact Or.inr hq0
  left
  push Not at hq0
  have hN0 := N_ne_zero hS
  have h2 : abund N = 2 := abund_of_perfect hS.perf
  rw [abund_eq_prod hN0, ← prod_sdiff (Kset_sub hS)] at h2
  set R := N.primeFactors \ Kset st
  have hRcard : R.card = k - st.K.length := by
    rw [card_sdiff_of_subset (Kset_sub hS), Kset_card hS, hS.card]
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
  have hq0' : (1 : ℚ) < st.q0 := by exact_mod_cast hq0
  have hR : ∏ p ∈ R, abund (p ^ N.factorization p) ≤ ((st.q0 : ℚ) / (st.q0 - 1)) ^ R.card := by
    rw [← prod_const]
    apply prod_le_prod₀
    · intro p hp
      exact le_trans zero_le_one
        (one_le_abund_prime_pow (Nat.prime_of_mem_primeFactors (mem_sdiff.1 hp).1) _)
    · intro p hp
      obtain ⟨hpN, hpK⟩ := mem_sdiff.1 hp
      have hpp := Nat.prime_of_mem_primeFactors hpN
      have hge : st.q0 ≤ p := unlisted_ge hS hpN hpK
      refine le_trans (le_of_lt (abund_prime_pow_lt hpp _)) ?_
      have hp1 : (1 : ℚ) < p := by exact_mod_cast hpp.one_lt
      have hge' : (st.q0 : ℚ) ≤ p := by exact_mod_cast hge
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  have hUpos : 0 ≤ (st.K.map upLocal).prod := le_trans (prod_nonneg fun p hp =>
      le_trans zero_le_one (one_le_abund_prime_pow
        (Nat.prime_of_mem_primeFactors (Kset_sub hS hp)) _)) hK
  have hupB : ((upB st.K st.q0 (k - st.K.length)).1 : ℚ) / (upB st.K st.q0 (k - st.K.length)).2
      = (st.K.map upLocal).prod * ((st.q0 : ℚ) / (st.q0 - 1)) ^ (k - st.K.length) := by
    rw [upB_eq]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ st.q0), mul_div_mul_comm, upB_fold_eq hS, div_pow]
    push_cast
    ring
  rw [hupB, ← hRcard]
  calc (2 : ℚ) = (∏ p ∈ R, abund (p ^ N.factorization p)) *
        ∏ p ∈ Kset st, abund (p ^ N.factorization p) := h2.symm
    _ ≤ ((st.q0 : ℚ) / (st.q0 - 1)) ^ R.card * (st.K.map upLocal).prod :=
        mul_le_mul hR hK (prod_nonneg fun p hp => le_trans zero_le_one (one_le_abund_prime_pow
          (Nat.prime_of_mem_primeFactors (Kset_sub hS hp)) _)) (by positivity)
    _ = _ := mul_comm _ _

theorem up_sound (h : check k T st .up = true) : False := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, hq0⟩, hlt⟩ := h
  rcases abund_le_upB hS with h2 | h2
  · have hb : (0 : ℚ) < (upB st.K st.q0 (k - st.K.length)).2 := by
      rcases Nat.eq_zero_or_pos (upB st.K st.q0 (k - st.K.length)).2 with h0 | h0
      · rw [h0] at hlt; omega
      · exact_mod_cast h0
    rw [le_div_iff₀ hb] at h2
    have : ((upB st.K st.q0 (k - st.K.length)).1 : ℚ) < 2 * (upB st.K st.q0 (k - st.K.length)).2 :=
      by exact_mod_cast hlt
    linarith
  · omega

theorem exact_sound (h : check k T st .exact = true) : False := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨hlen, hA⟩, hopen⟩, hnot⟩ := h
  have hN0 := N_ne_zero hS
  have hall : Kset st = N.primeFactors :=
    eq_of_subset_of_card_le (Kset_sub hS) (by rw [hS.card, Kset_card hS, hlen])
  have hfix : ∀ x ∈ st.K, x.fixd = true := by
    intro x hx
    unfold hasOpen at hopen
    by_contra hc
    have : st.K.any (fun x => !x.fixd) = true := List.any_eq_true.2 ⟨x, hx, by simpa using hc⟩
    rw [this] at hopen; exact absurd hopen (by simp)
  have hL : ((lowB st.K).1 : ℚ) / (lowB st.K).2 = 2 := by
    rw [lowB_eq hS, ← abund_of_perfect hS.perf, abund_eq_prod hN0, ← hall, ← prodK_eq hS]
    congr 1
    apply List.map_congr_left
    intro x hx
    obtain ⟨-, -, hf, -⟩ := hS.ent x hx
    simp [eminEff, hfix x hx, (hf (hfix x hx)).1]
  have hb := lowB_den_pos hS
  have hL' : (lowB st.K).1 = 2 * (lowB st.K).2 := by
    rw [div_eq_iff (by exact_mod_cast hb.ne')] at hL
    exact_mod_cast hL
  have hsu : specialUsed st.K = true := by
    obtain ⟨q, hq, hqN, hqv⟩ := exists_odd_exp hS.odd hS.perf
    have hqK : q ∈ Kset st := hall ▸ Nat.mem_primeFactors.2 ⟨hq, hqN, hN0⟩
    rw [mem_Kset, List.mem_map] at hqK
    obtain ⟨x, hx, rfl⟩ := hqK
    obtain ⟨-, -, hf, -⟩ := hS.ent x hx
    have ht : x.t = 1 := ((hf (hfix x hx)).2).2 hqv
    exact List.any_eq_true.2 ⟨x, hx, by simp [ht]⟩
  rw [hL', hsu] at hnot
  simp at hnot

end

end Opn.Cert
