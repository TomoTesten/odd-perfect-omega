import Opn.SoundTree

/-!
# Soundness, part 4: FIX (exponent split and factor chains)
-/

namespace Opn.Cert

open ArithmeticFunction Finset Opn
open scoped ArithmeticFunction.sigma

theorem emin_t1 {su : Bool} {x : Entry} (hfx : x.fixd = false) (ht : x.t = 1) :
    eminEff su x % 4 = 1 := by
  unfold eminEff; simp only [hfx, ht]; simp; omega

theorem emin_even {su : Bool} {x : Entry} (hfx : x.fixd = false) (ht : x.t ≠ 1)
    (hf : x.t = 2 ∨ x.p % 4 = 3 ∨ su = true) : eminEff su x % 2 = 0 := by
  unfold eminEff
  have hb : (x.t == 2 || x.p % 4 == 3 || su) = true := by
    rcases hf with h | h | h <;> simp [h]
  simp only [hfx, beq_iff_eq, ht, hb]
  simp only [Bool.false_eq_true, if_false, if_true]
  split_ifs <;> omega

theorem sigma_two_mul {N : ℕ} (hN : N.Perfect) : σ 1 N = 2 * N := by
  rw [sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hN.2).1 hN

theorem newsEntries_map (news : List (ℕ × PCert)) :
    (newsEntries news).map Entry.p = news.map (·.1) := by
  simp [newsEntries, List.map_map, Function.comp_def]

theorem mem_newsEntries {news : List (ℕ × PCert)} {y : Entry} (hy : y ∈ newsEntries news) :
    ∃ qc ∈ news, y = ⟨qc.1, false, 1, 0⟩ := by
  unfold newsEntries at hy
  obtain ⟨qc, hqc, rfl⟩ := List.mem_map.1 hy
  exact ⟨qc, hqc, rfl⟩

section

variable {k : ℕ} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

theorem sat_mk {K' : List Entry} {A' : List ℕ} {q0' : ℕ} (hent : ∀ y ∈ K', EntryOk N y)
    (hnd : (K'.map Entry.p).Nodup)
    (hanon : ∀ a ∈ A', 1 < a ∧ a ∣ N ∧ ∀ y ∈ K', Nat.Coprime a y.p)
    (hpw : A'.Pairwise Nat.Coprime)
    (hq0 : ∀ q, q.Prime → q ∣ N → q < q0' → q ∈ K'.map Entry.p) : Sat k ⟨K', A', q0'⟩ N :=
  ⟨hS.odd, hS.perf, hS.card, hent, hnd, hanon, hpw, hq0⟩

theorem fixAdm_spec {x : Entry} {e : ℕ} (hadm : fixAdmissible st.K x e = true) :
    x.fixd = false ∧ e = eminEff (specialUsed st.K) x ∧
      (x.t = 1 ∨ x.t = 2 ∨ x.p % 4 = 3 ∨ specialUsed st.K = true) := by
  unfold fixAdmissible at hadm
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.or_eq_true] at hadm
  obtain ⟨⟨h1, h2⟩, h3⟩ := hadm
  refine ⟨h1, h2, ?_⟩
  rcases h3 with ((h | h) | h) | h <;> simp [h]

/-- FIX, branch "exponent is larger": the exponent is at least `e + step`. -/
theorem fix_cases {x : Entry} {e : ℕ} (hx : x ∈ st.K) (hadm : fixAdmissible st.K x e = true) :
    N.factorization x.p = e ∨
      Sat k ⟨setEntry st.K ⟨x.p, false, e + stepOf x, x.t⟩, st.A, st.q0⟩ N := by
  obtain ⟨hfx, he, hforce⟩ := fixAdm_spec hS hadm
  obtain ⟨hp, hpN, -, ho⟩ := hS.ent x hx
  obtain ⟨-, ht1, ht2⟩ := ho hfx
  have hle := eminEff_le hS hx
  rw [← he] at hle
  by_cases hv : N.factorization x.p = e
  · exact Or.inl hv
  right
  have hstep : e + stepOf x ≤ N.factorization x.p := by
    by_cases ht : x.t = 1
    · have hv1 := ht1 ht
      have h4 := (odd_exp_mod4 hS.odd hS.perf hv1).2
      have he4 := emin_t1 (su := specialUsed st.K) hfx ht
      rw [← he] at he4
      have : stepOf x = 4 := by simp [stepOf, ht]
      omega
    · have hf' : x.t = 2 ∨ x.p % 4 = 3 ∨ specialUsed st.K = true := by
        rcases hforce with h | h | h | h
        · exact absurd h ht
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hev := entry_even hS hx ht hf'
      have he2 := emin_even (su := specialUsed st.K) hfx ht hf'
      rw [← he] at he2
      have : stepOf x = 2 := by simp [stepOf, ht]
      omega
  exact sat_setEntry hS hx rfl ⟨hp, hpN, fun h => by simp at h, fun _ => ⟨hstep, ht1, ht2⟩⟩

/-- FIX with chain BAD: impossible when the exponent is exactly `e`. -/
theorem fix_bad {x : Entry} {e q : ℕ} (hx : x ∈ st.K) (hv : N.factorization x.p = e)
    (hq : q.Prime) (hq0 : q < st.q0) (hnl : listed st.K q = false) (hq2 : q % 2 = 1)
    (hdvd : sig x.p e % q = 0) : False := by
  have hp := (hS.ent x hx).1
  have hd : q ∣ σ 1 (x.p ^ N.factorization x.p) := by
    rw [hv, ← sig_eq hp]; exact Nat.dvd_of_mod_eq_zero hdvd
  have hqN := prime_dvd_of_dvd_sigma_ordProj hS.perf hp hq (by omega) hd
  have := (listed_iff _ _).2 (hS.q0 q hq hqN hq0)
  rw [this] at hnl; exact absurd hnl (by simp)

/-- FIX with a chain: the new state is satisfied. -/
theorem chain_step {x : Entry} {e anon : ℕ} {news : List (ℕ × PCert)} {st2 : St}
    (hx : x ∈ st.K) (hadm : fixAdmissible st.K x e = true) (hv : N.factorization x.p = e)
    (h : chainState st x e news anon = some st2) : Sat k st2 N := by
  obtain ⟨hfx, -, hforce⟩ := fixAdm_spec hS hadm
  obtain ⟨hp, hpN, -, -⟩ := hS.ent x hx
  have hN0 := N_ne_zero hS
  set z : Entry := ⟨x.p, true, e, if x.t = 1 then 1 else 0⟩ with hz
  have hok : EntryOk N z := by
    refine ⟨hp, hpN, fun _ => ⟨hv, ?_⟩, fun h => by simp [z] at h⟩
    by_cases ht : x.t = 1
    · simp only [z, ht, if_true, true_iff]
      exact entry_t1_odd hS hx ht
    · have hf' : x.t = 2 ∨ x.p % 4 = 3 ∨ specialUsed st.K = true := by
        rcases hforce with h | h | h | h
        · exact absurd h ht
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hev := entry_even hS hx ht hf'
      simp only [z, ht, if_false]
      omega
  have hS1 : Sat k ⟨setEntry st.K z, st.A, st.q0⟩ N := sat_setEntry hS hx rfl hok
  set K1 := setEntry st.K z with hK1
  -- the odd part of σ(p^e) divides N
  have hsigpos : 0 < sig x.p e := by
    rw [sig_eq hp]; exact sigma_pos _ _ (pow_ne_zero _ hp.ne_zero)
  have hsig : sig x.p e ∣ 2 * N := by
    rw [sig_eq hp, ← hv, ← sigma_two_mul hS.perf]
    exact sigma_ordProj_dvd hp hN0
  set m := oddPart (sig x.p e) with hm
  have hmpos : 0 < m := Nat.pos_of_dvd_of_pos (oddPart_dvd _) hsigpos
  have hmN : m ∣ N := by
    have hc : Nat.Coprime m 2 := prime_coprime_of_not_dvd Nat.prime_two (oddPart_odd hsigpos)
    exact hc.dvd_of_dvd_mul_left ((oddPart_dvd _).trans hsig)
  set s := stripAnon st.A (stripListed K1 m) with hs
  have hspos : 0 < s := stripAnon_pos _ (stripListed_pos _ hmpos)
  have hsN : s ∣ N := (stripAnon_dvd _ _).trans ((stripListed_dvd _ _).trans hmN)
  have hsK : ∀ y ∈ K1, ¬ y.p ∣ s := by
    intro y hy hd
    have hy2 : 2 ≤ y.p := (hS1.ent y hy).1.two_le
    exact not_dvd_stripListed hmpos hy2 ((listed_iff _ _).2 (List.mem_map_of_mem hy))
      (hd.trans (stripAnon_dvd _ _))
  -- unfold the chain
  unfold chainState at h
  simp only [beq_iff_eq] at h
  split at h
  · exact absurd h (by simp)
  rename_i rem hrem
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨hanonOk, rfl⟩ := h
  obtain ⟨hnews, hnodup, hremd, hrempos, hnrem⟩ := processNews_spec news s rem hrem hspos
  set A1 := dropDiv st.A (news.map (·.1)) with hA1
  have hA1sub : A1.Sublist st.A := dropDiv_sub _ _
  -- the new entries
  have hK2ent : ∀ y ∈ K1 ++ newsEntries news, EntryOk N y := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hS1.ent y hy
    · obtain ⟨qc, hqc, rfl⟩ := mem_newsEntries hy
      obtain ⟨hq, -, hqs⟩ := hnews qc hqc
      have hqN := hqs.trans hsN
      exact ⟨hq, hqN, fun h => by simp at h, fun _ =>
        ⟨(hq.dvd_iff_one_le_factorization hN0).1 hqN, fun h => by simp at h,
          fun h => by simp at h⟩⟩
  have hK2p : ∀ y ∈ K1 ++ newsEntries news, y.p.Prime := fun y hy => (hK2ent y hy).1
  -- the anonymous cofactor
  have hanon' : anon ≠ 0 → 1 < anon ∧ anon ∣ rem ∧
      (∀ y ∈ K1 ++ newsEntries news, ¬ y.p ∣ anon) ∧ ∀ a ∈ A1, Nat.Coprime a anon := by
    intro ha0
    unfold anonOk at hanonOk
    simp only [Bool.or_eq_true, beq_iff_eq, ha0, false_or, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, bne_iff_ne, ne_eq] at hanonOk
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hanonOk
    exact ⟨h1, Nat.dvd_of_mod_eq_zero h2, fun y hy hd => h3 y hy (Nat.mod_eq_zero_of_dvd hd),
      fun a ha => h4 a ha⟩
  have hA1ok : ∀ a ∈ A1, 1 < a ∧ a ∣ N ∧ ∀ y ∈ K1 ++ newsEntries news, Nat.Coprime a y.p := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := hS1.anon a (hA1sub.subset ha)
    refine ⟨h1, h2, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact h3 y hy
    · obtain ⟨qc, hqc, rfl⟩ := mem_newsEntries hy
      exact prime_coprime_of_not_dvd (hnews qc hqc).1
        (dropDiv_spec ha (List.mem_map_of_mem hqc))
  apply sat_mk hS hK2ent
  · -- nodup
    rw [List.map_append, newsEntries_map, List.nodup_append]
    refine ⟨hS1.nodup, hnodup, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    obtain ⟨qc, hqc, hqe⟩ := List.mem_map.1 hb
    exact hsK y hy (hqe ▸ (hnews qc hqc).2.2)
  · intro a ha
    by_cases ha0 : anon = 0
    · rw [if_pos ha0] at ha
      exact hA1ok a ha
    · rw [if_neg ha0] at ha
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hA1ok a ha
      · obtain ⟨h1, h2, h3, -⟩ := hanon' ha0
        exact ⟨h1, h2.trans (hremd.trans hsN), fun y hy =>
          prime_coprime_of_not_dvd (hK2p y hy) (h3 y hy)⟩
  · by_cases ha0 : anon = 0
    · rw [if_pos ha0]
      exact hS.apw.sublist hA1sub
    · rw [if_neg ha0, List.pairwise_append]
      refine ⟨hS.apw.sublist hA1sub, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb'
      rw [List.mem_singleton] at hb'
      subst hb'
      exact (hanon' ha0).2.2.2 a ha
  · intro q hq hqN hlt
    rw [List.map_append]
    exact List.mem_append_left _ (hS1.q0 q hq hqN hlt)

end

end Opn.Cert
