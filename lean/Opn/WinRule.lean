import Opn.VruRule

/-!
# The WIN rule (window of single-prime closures)

In a state without anonymous cofactors, let `q` be the smallest unlisted prime factor of `N`.
Then the state `K ++ [⟨q, open, 1, 0⟩]` with `q0 := q + 1` holds (as after a SPLIT), and after
TYP the entry for `q` has type 1 (odd exponent, only possible when `q ≡ 1 mod 4` and no entry is
special) or type 2. WIN checks, for every integer `q ∈ [q0, b]` not divisible by 2, 3, 5 and
unlisted, that each possible typed state closes at once (`leafQ`: LOW, UP, VR or VRU with the
candidate witnesses `1, 1, …`, directly or after the JUMP to the largest admissible target).
Integers that fail carry a proper divisor. So no unlisted prime of `N` lies in `[q0, b]` and the
child has `q0 := b + 1`. No primality certificates and no per-prime subtrees are needed.
-/

namespace Opn.Cert

open ArithmeticFunction Finset Opn

/-! ### Coverage -/

theorem wLin_spec (k : Nat) (K : List Entry) :
    ∀ len n, wLin k K len n = true → ∀ q, n ≤ q → q < n + len →
      (scanSkip K q || qClose k K q) = true := by
  intro len
  induction len with
  | zero => intro n _ q h1 h2; omega
  | succ len ih =>
    intro n h q h1 h2
    simp only [wLin, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact ih (n + 1) h.2 q h3 (by omega)

theorem wBlk_spec (k : Nat) (K : List Entry) :
    ∀ d lo len, wBlk k K d lo len = true → ∀ q, lo ≤ q → q < lo + len →
      (scanSkip K q || qClose k K q) = true := by
  intro d
  induction d with
  | zero => intro lo len h; exact wLin_spec k K len lo h
  | succ d ih =>
    intro lo len h q h1 h2
    simp only [wBlk] at h
    split_ifs at h
    · exact wLin_spec k K len lo h q h1 h2
    · simp only [Bool.and_eq_true] at h
      by_cases h3 : q < lo + len / 2
      · exact ih lo (len / 2) h.1 q h1 h3
      · exact ih (lo + len / 2) (len - len / 2) h.2 q (by omega) (by omega)

theorem wChk_spec (k : Nat) (K : List Entry) (b : Nat) :
    ∀ exc lo, wChk k K b lo exc = true → ∀ q, lo ≤ q → q ≤ b →
      (scanSkip K q || qClose k K q) = true ∨
        ∃ pw ∈ exc, pw.1 = q ∧ 1 < pw.2 ∧ pw.2 < pw.1 ∧ pw.1 % pw.2 = 0 := by
  intro exc
  induction exc with
  | nil =>
    intro lo h q h1 h2
    left
    exact wBlk_spec k K 64 lo _ h q h1 (by omega)
  | cons pw es ih =>
    intro lo h q h1 h2
    simp only [wChk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hle, hblk⟩, hw1⟩, hw2⟩, hw3⟩, hrest⟩ := h
    by_cases h3 : q < pw.1
    · left; exact wBlk_spec k K 64 lo _ hblk q h1 (by omega)
    by_cases h4 : q = pw.1
    · right; exact ⟨pw, List.mem_cons_self, h4.symm, hw1, hw2, hw3⟩
    rcases ih (pw.1 + 1) hrest q (by omega) h2 with h5 | ⟨e', he', h6⟩
    · left; exact h5
    · right; exact ⟨e', List.mem_cons_of_mem _ he', h6⟩

theorem setEntry_append_new {K : List Entry} {x z : Entry} (hz : z.p = x.p)
    (hK : x.p ∉ K.map Entry.p) : setEntry (K ++ [x]) z = K ++ [z] := by
  unfold setEntry
  rw [List.map_append]
  congr 1
  · conv_rhs => rw [← List.map_id K]
    apply List.map_congr_left
    intro y hy
    have hne : y.p ≠ z.p := fun h => hK (hz ▸ h ▸ List.mem_map_of_mem hy)
    simp [hne]
  · simp [hz]

/-! ### Closures -/

section
variable {k : ℕ} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

theorem lowOk_false (h : lowOk k st = true) : False :=
  low_sound (T := []) hS (by simpa only [check, lowOk] using h)

theorem upOk_false (h : upOk k st = true) : False :=
  up_sound (T := []) hS (by simpa only [check, upOk] using h)

theorem closeAt_false (h : closeAt k st = true) : False := by
  simp only [closeAt, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ((h | h) | ⟨r, -, h⟩) | ⟨r, -, h⟩
  · exact lowOk_false hS h
  · exact upOk_false hS h
  · exact vr_sound hS h
  · exact vru_sound hS h

theorem leafQ_false (h : leafQ k st = true) : False := by
  unfold leafQ at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact closeAt_false hS h
  · rcases hL : lowB st.K with ⟨a, b⟩
    rw [hL] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, -⟩, h3⟩, h4⟩ := h
    have hJ := jump_step (J := jumpJ a b) hS (by rw [hL]; exact h1) (by rw [hL]; exact h3)
    exact closeAt_false hJ h4

/-- the state after adding the smallest unlisted prime factor `q` (no anonymous cofactors). -/
theorem win_in {q : ℕ} (hq : q.Prime) (hqN : q ∣ N) (hqK : q ∉ st.K.map Entry.p)
    (hA : st.A = []) (hmin : ∀ r, r.Prime → r ∣ N → r < q → r ∈ st.K.map Entry.p) :
    Sat k ⟨st.K ++ [⟨q, false, 1, 0⟩], [], q + 1⟩ N where
  odd := hS.odd
  perf := hS.perf
  card := hS.card
  ent y hy := by
    rcases List.mem_append.1 hy with hy | hy
    · exact hS.ent y hy
    · rw [List.mem_singleton] at hy
      subst hy
      refine ⟨hq, hqN, fun h => by simp at h, fun _ => ⟨?_, fun h => by simp at h,
        fun h => by simp at h⟩⟩
      exact (hq.dvd_iff_one_le_factorization (N_ne_zero hS)).1 hqN
  nodup := by
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append_comm]
    exact List.nodup_cons.2 ⟨hqK, hS.nodup⟩
  anon a ha := by simp at ha
  apw := List.Pairwise.nil
  q0 r hr hrN hlt := by
    dsimp only at hlt
    by_cases hrq : r = q
    · subst hrq; simp
    · exact List.map_append .. ▸ List.mem_append_left _ (hmin r hr hrN (by omega))

theorem qClose_false {q : ℕ} (hq : q.Prime) (hqN : q ∣ N) (hqK : q ∉ st.K.map Entry.p)
    (hA : st.A = []) (hmin : ∀ r, r.Prime → r ∣ N → r < q → r ∈ st.K.map Entry.p)
    (h : qClose k st.K q = true) : False := by
  have hS1 := win_in hS hq hqN hqK hA hmin
  simp only [qClose, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq, Bool.not_eq_false'] at h
  obtain ⟨h1, h2⟩ := h
  rcases typ_step hS1 (x := ⟨q, false, 1, 0⟩) (by simp) rfl with hs | hs
  · dsimp only at hs
    rw [setEntry_append_new (x := ⟨q, false, 1, 0⟩) (z := ⟨q, false, 1, 1⟩) rfl hqK] at hs
    rcases h1 with (h1 | h1) | h1
    · -- q ≢ 1 (mod 4): type 1 is impossible
      have hv := entry_t1_odd hs (x := ⟨q, false, 1, 1⟩) (by simp) rfl
      exact h1 (odd_exp_mod4 hS.odd hS.perf hv).1
    · -- a listed entry is special: type 1 is impossible
      have hv := entry_t1_odd hs (x := ⟨q, false, 1, 1⟩) (by simp) rfl
      obtain ⟨y, hy, hyv⟩ := specialUsed_spec hS h1
      have hyq : y.p = q := odd_exp_unique hS.odd hS.perf hyv hv
      exact hqK (hyq ▸ List.mem_map_of_mem hy)
    · exact leafQ_false hs h1
  · dsimp only at hs
    rw [setEntry_append_new (x := ⟨q, false, 1, 0⟩) (z := ⟨q, false, 1, 2⟩) rfl hqK] at hs
    exact leafQ_false hs h2

theorem win_step {b : ℕ} {exc : List (Nat × Nat)} (h : winState k st b exc = true) :
    Sat k ⟨st.K, st.A, b + 1⟩ N where
  odd := hS.odd
  perf := hS.perf
  card := hS.card
  ent := hS.ent
  nodup := hS.nodup
  anon := hS.anon
  apw := hS.apw
  q0 q hq hqN hqb := by
    classical
    dsimp only at hqb
    by_contra hK
    have hex : ∃ r, r.Prime ∧ r ∣ N ∧ r ∉ st.K.map Entry.p ∧ r < b + 1 := ⟨q, hq, hqN, hK, hqb⟩
    obtain ⟨hr, hrN, hrK, hrb⟩ := Nat.find_spec hex
    have hmin : ∀ s, s.Prime → s ∣ N → s < Nat.find hex → s ∈ st.K.map Entry.p := by
      intro s hs hsN hsr
      by_contra hsK
      exact Nat.find_min hex hsr ⟨hs, hsN, hsK, by omega⟩
    simp only [winState, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
    obtain ⟨⟨hA, hq5⟩, hchk⟩ := h
    have hr0 : st.q0 ≤ Nat.find hex := by
      by_contra hlt
      exact hrK (hS.q0 _ hr hrN (by omega))
    rcases wChk_spec k st.K b exc st.q0 hchk _ hr0 (by omega) with hc | ⟨pw, -, h1, h2, h3, h4⟩
    · have hskip : scanSkip st.K (Nat.find hex) = false := by
        simp only [scanSkip, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro h0
          rcases (Nat.dvd_prime hr).1 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
        · intro h0
          rcases (Nat.dvd_prime hr).1 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
        · intro h0
          rcases (Nat.dvd_prime hr).1 (Nat.dvd_of_mod_eq_zero h0) with h | h <;> omega
        · cases hl : listed st.K (Nat.find hex)
          · rfl
          · exact absurd ((listed_iff st.K _).1 hl) hrK
      rw [hskip, Bool.false_or] at hc
      exact qClose_false hS hr hrN hrK hA hmin hc
    · rw [h1] at h4 h3
      rcases (Nat.dvd_prime hr).1 (Nat.dvd_of_mod_eq_zero h4) with h | h <;> omega

end

end Opn.Cert
