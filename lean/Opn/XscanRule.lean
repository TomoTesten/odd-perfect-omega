import Opn.SoundExpb
import Opn.VrRule
import Opn.SoundFix

/-!
# The XSCAN rule (one unknown prime)

State with exactly one unlisted prime `q` (`|K| + 1 = k`). Then the prime set of `N` is
`K ∪ {q}` and EXPB (`Opn.Lte.expb_bound`) applies to `q`: `q ^ a ≤ 2 C_q (a + 1)` with
`C_q ≤ cBound q K`, which excludes `a ≥ E` once `2 C (E+1) < q^E`. An exponent `a < E` is even,
or `q` is the special prime and `q ≡ a ≡ 1 (mod 4)` (Euler); then `σ(q^a) ∣ 2N` has all its odd
prime factors in `K` (they divide `N` and differ from `q`), which `xLow` refutes by stripping the
listed primes. XSCAN closes every unlisted `q ∈ [q0, b]`: integers divisible by 2, 3, 5 or listed
are skipped, the others pass `xOk` or carry a proper divisor. No primality certificates are
needed. The child has `q0 := b + 1`.
-/

namespace Opn.Cert

open ArithmeticFunction Finset Opn Opn.Lte
open scoped ArithmeticFunction.sigma

theorem xLin_spec (K : List Entry) (su : Bool) (E : Nat) :
    ∀ len n, xLin K su E len n = true → ∀ q, n ≤ q → q < n + len →
      (scanSkip K q || xOk K su E q) = true := by
  intro len
  induction len with
  | zero => intro n _ q h1 h2; omega
  | succ len ih =>
    intro n h q h1 h2
    simp only [xLin, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact ih (n + 1) h.2 q h3 (by omega)

theorem xBlk_spec (K : List Entry) (su : Bool) (E : Nat) :
    ∀ d lo len, xBlk K su E d lo len = true → ∀ q, lo ≤ q → q < lo + len →
      (scanSkip K q || xOk K su E q) = true := by
  intro d
  induction d with
  | zero => intro lo len h; exact xLin_spec K su E len lo h
  | succ d ih =>
    intro lo len h q h1 h2
    simp only [xBlk] at h
    split_ifs at h
    · exact xLin_spec K su E len lo h q h1 h2
    · simp only [Bool.and_eq_true] at h
      by_cases h3 : q < lo + len / 2
      · exact ih lo (len / 2) h.1 q h1 h3
      · exact ih (lo + len / 2) (len - len / 2) h.2 q (by omega) (by omega)

theorem xChk_spec (K : List Entry) (su : Bool) (E b : Nat) :
    ∀ exc lo, xChk K su E b lo exc = true → ∀ q, lo ≤ q → q ≤ b →
      (scanSkip K q || xOk K su E q) = true ∨
        ∃ pw ∈ exc, pw.1 = q ∧ 1 < pw.2 ∧ pw.2 < pw.1 ∧ pw.1 % pw.2 = 0 := by
  intro exc
  induction exc with
  | nil =>
    intro lo h q h1 h2
    left
    exact xBlk_spec K su E 64 lo _ h q h1 (by omega)
  | cons pw es ih =>
    intro lo h q h1 h2
    simp only [xChk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hle, hblk⟩, hw1⟩, hw2⟩, hw3⟩, hrest⟩ := h
    by_cases h3 : q < pw.1
    · left; exact xBlk_spec K su E 64 lo _ hblk q h1 (by omega)
    by_cases h4 : q = pw.1
    · right; exact ⟨pw, List.mem_cons_self, h4.symm, hw1, hw2, hw3⟩
    rcases ih (pw.1 + 1) hrest q (by omega) h2 with h5 | ⟨e', he', h6⟩
    · left; exact h5
    · right; exact ⟨e', List.mem_cons_of_mem _ he', h6⟩

theorem xLow_spec (K : List Entry) (su : Bool) (n : Nat) :
    ∀ m, xLow K su n m = true → ∀ a, 1 ≤ a → a ≤ m →
      (!xAllow su n a || stripListed K (oddPart (sig n a)) != 1) = true := by
  intro m
  induction m with
  | zero => intro _ a h1 h2; omega
  | succ m ih =>
    intro h a h1 h2
    simp only [xLow, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h2 with h3 | h3
    · subst h3; exact h.1
    · exact ih h.2 a h1 (by omega)

section
variable {k : ℕ} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

theorem xscan_no_prime {b E : ℕ} {exc : List (Nat × Nat)} (h : xscanState k st b E exc = true)
    {q : ℕ} (hqN : q ∈ N.primeFactors) (hqK : q ∉ Kset st) (hq0 : st.q0 ≤ q) (hqb : q ≤ b) :
    False := by
  simp only [xscanState, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hlen, h5⟩, hchk⟩ := h
  have hN0 := N_ne_zero hS
  have hqP := Nat.prime_of_mem_primeFactors hqN
  -- the prime set of `N` is `K ∪ {q}`
  have hset : insert q (Kset st) = N.primeFactors := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hqN (Kset_sub hS))
    rw [hS.card, Finset.card_insert_of_notMem hqK, Kset_card hS]; omega
  have hcP : cP N.primeFactors q = cP (Kset st) q := by
    rw [← hset]; unfold cP; rw [Finset.erase_insert hqK, Finset.erase_eq_of_notMem hqK]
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
  rcases xChk_spec st.K _ E b exc st.q0 hchk q hq0 hqb with hc | ⟨pw, -, hp1, hw1, hw2, hw3⟩
  · rw [hskip, Bool.false_or] at hc
    unfold xOk at hc
    split at hc
    · exact absurd hc (by simp)
    rename_i C hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hexp, hlow⟩ := hc
    set a := N.factorization q with ha
    have h1 : 1 ≤ a :=
      (hqP.dvd_iff_one_le_factorization hN0).1 (Nat.dvd_of_mem_primeFactors hqN)
    by_cases haE : E ≤ a
    · -- EXPB
      have hcb : cP (Kset st) q ≤ C :=
        cBound_spec hqP st.K C hS.nodup (fun y hy => (hS.ent y hy).1) hC
      have hbound := expb_bound hS.odd hS.perf hqN
      rw [← ha] at hbound
      have hlt := expb_mono (by omega) haE hexp
      have : 2 * cP N.primeFactors q * (a + 1) ≤ 2 * C * (a + 1) := by
        rw [hcP]; gcongr
      omega
    · -- a small exponent: σ(q^a) has an odd prime factor outside `K ∪ {q}`
      have hxl := xLow_spec st.K _ q (E - 1) hlow a h1 (by omega)
      have hallow : xAllow (specialUsed st.K) q a = true := by
        unfold xAllow
        by_cases hev : a % 2 = 0
        · simp [hev]
        · have hsu : specialUsed st.K = false := by
            cases hsu : specialUsed st.K
            · rfl
            · have := unlisted_even hS hsu hqN hqK; omega
          obtain ⟨h4, h4'⟩ := odd_exp_mod4 hS.odd hS.perf (by omega : N.factorization q % 2 = 1)
          have h4a : a % 4 = 1 := by rw [ha]; exact h4'
          simp [hsu, h4, h4a]
      rw [hallow, Bool.not_true, Bool.false_or, bne_iff_ne] at hxl
      have hsig : sig q a = σ 1 (q ^ a) := sig_eq hqP
      have hσ0 : 0 < sig q a := by
        rw [hsig]; exact ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hqP.ne_zero)
      have ho0 : 0 < oddPart (sig q a) := stripAll_pos hσ0
      obtain ⟨l, hlP, hlm⟩ := Nat.exists_prime_and_dvd hxl
      have hlo : l ∣ oddPart (sig q a) := dvd_trans hlm (stripListed_dvd _ _)
      have hlσ : l ∣ σ 1 (q ^ a) := hsig ▸ dvd_trans hlo (oddPart_dvd _)
      have hl2 : l ≠ 2 := fun h2 => oddPart_odd hσ0 (h2 ▸ hlo)
      have hσN : σ 1 N = 2 * N := sigma_two_mul hS.perf
      have hl2N : l ∣ 2 * N := hσN ▸ dvd_trans hlσ (sigma_ordProj_dvd hqP hN0)
      have hlN : l ∣ N := by
        rcases (Nat.Prime.dvd_mul hlP).1 hl2N with h2 | h2
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hlP Nat.prime_two).1 h2) hl2
        · exact h2
      have hlPF : l ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨hlP, hlN, hN0⟩
      rw [← hset] at hlPF
      rcases Finset.mem_insert.1 hlPF with hlq | hlK
      · subst hlq; exact Opn.Val.not_dvd_sigma_self hqP hlσ
      · have hl : listed st.K l = true := (listed_iff st.K l).2 (mem_Kset.1 hlK)
        exact not_dvd_stripListed ho0 hlP.two_le hl hlm
  · rw [hp1] at hw2 hw3
    rcases (Nat.dvd_prime hqP).1 (Nat.dvd_of_mod_eq_zero hw3) with h | h <;> omega

theorem xscan_step {b E : ℕ} {exc : List (Nat × Nat)} (h : xscanState k st b E exc = true) :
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
    · exact xscan_no_prime hS h hqP hqK (by omega) (by omega)

end

end Opn.Cert
