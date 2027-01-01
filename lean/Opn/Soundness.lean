import Opn.SoundFix
import Opn.SoundExpb
import Opn.SoundUpw
import Opn.VruRule
import Opn.NonferRule
import Opn.ScanRule
import Opn.XscanRule
import Opn.WinRule

/-!
# Soundness, part 5: LAST and the main theorem

`check_sound`: if a certificate passes the checker (with trusted states `T` that are themselves
unsatisfiable), then no odd perfect number satisfies the state.
-/

namespace Opn.Cert

open ArithmeticFunction Finset Opn
open scoped ArithmeticFunction.sigma

theorem sig_coprime {s f : ℕ} (hs : s.Prime) : Nat.Coprime (sig s f) (s ^ f) := by
  apply Nat.Coprime.pow_right
  rw [sig_eq hs, sigma_one_apply_prime_pow hs, Finset.sum_range_succ']
  have : ∑ i ∈ range f, s ^ (i + 1) = s * ∑ i ∈ range f, s ^ i := by
    rw [Finset.mul_sum]; congr 1; funext i; ring
  rw [this, pow_zero]
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hs).2 fun h => ?_)
  have := (Nat.dvd_add_right (dvd_mul_right s _)).1 h
  exact hs.one_lt.ne' (Nat.dvd_one.1 this)

theorem frac_unique {a b c d : ℕ} (hab : Nat.Coprime a b) (hcd : Nat.Coprime c d) (hb : 0 < b)
    (hd : 0 < d) (h : a * d = c * b) : b = d ∧ a = c := by
  have h1 : b ∣ d := hab.symm.dvd_of_dvd_mul_left ⟨c, by rw [h]; ring⟩
  have h2 : d ∣ b := hcd.symm.dvd_of_dvd_mul_left ⟨a, by rw [← h]; ring⟩
  have hbd := Nat.dvd_antisymm h1 h2
  subst hbd
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hd h⟩

theorem prime_dvd_of_dvd_pow {s f d : ℕ} (hs : s.Prime) (hd1 : 1 < d) (hd : d ∣ s ^ f) :
    s ∣ d := by
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hs).1 hd
  have hi : i ≠ 0 := by rintro rfl; simp at hd1
  exact dvd_pow_self s hi

section

variable {k : ℕ} {T : List St} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

theorem all_fixed (hopen : hasOpen st.K = false) : ∀ x ∈ st.K, x.fixd = true := by
  intro x hx
  unfold hasOpen at hopen
  by_contra hc
  have : st.K.any (fun x => !x.fixd) = true := List.any_eq_true.2 ⟨x, hx, by simpa using hc⟩
  rw [this] at hopen; exact absurd hopen (by simp)

theorem last_sound {w : LastW} (h : lastOk k st w = true) : False := by
  unfold lastOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hlen, hA⟩, hopen⟩, hL0⟩, hw⟩ := h
  have hN0 := N_ne_zero hS
  have hfix := all_fixed hS hopen
  obtain ⟨s, hsP, hsK⟩ := exists_unlisted hS (by omega)
  have hs := Nat.prime_of_mem_primeFactors hsP
  have hsN := Nat.dvd_of_mem_primeFactors hsP
  have hall : N.primeFactors = insert s (Kset st) := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hsP (Kset_sub hS))
    rw [card_insert_of_notMem hsK, Kset_card hS, hS.card]; omega
  set f := N.factorization s with hfdef
  have hf1 : 1 ≤ f := (hs.dvd_iff_one_le_factorization hN0).1 hsN
  have hL : ((lowB st.K).1 : ℚ) / (lowB st.K).2 =
      ∏ p ∈ Kset st, abund (p ^ N.factorization p) := by
    rw [lowB_eq hS, ← prodK_eq hS]
    congr 1
    apply List.map_congr_left
    intro x hx
    obtain ⟨-, -, hf, -⟩ := hS.ent x hx
    simp [eminEff, hfix x hx, (hf (hfix x hx)).1]
  have h2 : abund (s ^ f) * (((lowB st.K).1 : ℚ) / (lowB st.K).2) = 2 := by
    rw [hL]
    have := abund_of_perfect hS.perf
    rw [abund_eq_prod hN0, hall, prod_insert hsK] at this
    exact this
  have hb := lowB_den_pos hS
  set a := (lowB st.K).1 with ha
  set b := (lowB st.K).2 with hbdef
  have hcross : sig s f * a = 2 * b * s ^ f := by
    have hpos : ((s ^ f : ℕ) : ℚ) * (b : ℚ) ≠ 0 :=
      (mul_pos (by exact_mod_cast pow_pos hs.pos f) (by exact_mod_cast hb)).ne'
    rw [abund_prime_pow_eq hs, div_mul_div_comm, div_eq_iff hpos] at h2
    have : sig s f * a = 2 * (s ^ f * b) := by exact_mod_cast h2
    rw [this]; ring
  set g := Nat.gcd (2 * b) a with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hL0
  have hcop : Nat.Coprime (2 * b / g) (a / g) := Nat.coprime_div_gcd_div_gcd hg
  have hnum : 2 * b / g * g = 2 * b := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hden : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hdenpos : 0 < a / g := Nat.div_pos (Nat.gcd_le_right _ hL0) hg
  have hcross' : sig s f * (a / g) = 2 * b / g * s ^ f := by
    apply Nat.eq_of_mul_eq_mul_right hg
    calc sig s f * (a / g) * g = sig s f * a := by rw [mul_assoc, hden]
      _ = 2 * b * s ^ f := hcross
      _ = 2 * b / g * s ^ f * g := by
        rw [mul_right_comm (2 * b / g) (s ^ f) g, hnum]
  obtain ⟨hden_eq, hnum_eq⟩ :=
    frac_unique (sig_coprime hs) hcop (pow_pos hs.pos f) hdenpos hcross'
  cases w with
  | one =>
    simp only [beq_iff_eq] at hw
    rw [← hden_eq] at hw
    have := Nat.one_lt_pow (by omega : f ≠ 0) hs.one_lt
    omega
  | np d1 d2 =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw
    have hd1 := prime_dvd_of_dvd_pow hs h1 (hden_eq ▸ Nat.dvd_of_mod_eq_zero h4)
    have hd2 := prime_dvd_of_dvd_pow hs h2 (hden_eq ▸ Nat.dvd_of_mod_eq_zero h5)
    have := Nat.dvd_gcd hd1 hd2
    rw [h3] at this
    exact hs.one_lt.ne' (Nat.dvd_one.1 this)
  | pp q f' c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, bne_iff_ne,
      ne_eq, Bool.not_eq_true'] at hw
    obtain ⟨⟨⟨hc, hf'⟩, hqf⟩, hrest⟩ := hw
    have hq := checkP_sound q c hc
    have hqs : q = s := by
      have : q ∣ s ^ f := by rw [hden_eq, ← hqf]; exact dvd_pow_self q (by omega)
      exact (Nat.prime_dvd_prime_iff_eq hq hs).1 (hq.dvd_of_dvd_pow this)
    subst hqs
    have hff : f' = f := by
      have : q ^ f' = q ^ f := by rw [hqf, hden_eq]
      exact Nat.pow_right_injective hq.two_le this
    subst hff
    rcases hrest with ((h | h) | h) | h
    · exact h hnum_eq
    · exact hsK (mem_Kset.2 ((listed_iff _ _).1 h))
    · have := unlisted_ge hS hsP hsK; omega
    · by_cases hpar : f % 2 = 1
      · have hm4 := odd_exp_mod4 hS.odd hS.perf hpar
        have hsu : specialUsed st.K = false := by
          by_contra hc'
          obtain ⟨y, hy, hyo⟩ := specialUsed_spec hS (by simpa using hc')
          have hyq := odd_exp_unique hS.odd hS.perf hyo hpar
          exact hsK (mem_Kset.2 (hyq ▸ List.mem_map_of_mem hy))
        have h4 : f % 4 = 1 := hfdef ▸ hm4.2
        simp [hpar, hm4.1, h4, hsu] at h
      · have hsu : specialUsed st.K = true := by
          obtain ⟨r, hr, hrN, hro⟩ := exists_odd_exp hS.odd hS.perf
          have hrq : r ≠ q := by rintro rfl; exact hpar hro
          have hrP : r ∈ insert q (Kset st) := hall ▸ Nat.mem_primeFactors.2 ⟨hr, hrN, hN0⟩
          rcases mem_insert.1 hrP with h' | h'
          · exact absurd h' hrq
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (mem_Kset.1 h')
            obtain ⟨-, -, hf, -⟩ := hS.ent y hy
            have ht : y.t = 1 := ((hf (hfix y hy)).2).2 hro
            exact List.any_eq_true.2 ⟨y, hy, by simp [ht]⟩
        have hev : f % 2 = 0 := by omega
        simp [hev, hsu] at h

end

/-- **Main soundness theorem.** -/
theorem check_sound {k : ℕ} {T : List St} (hT : ∀ s ∈ T, ∀ N, ¬ Sat k s N) :
    ∀ (c : Cert) (st : St), check k T st c = true → ∀ N, ¬ Sat k st N := by
  intro c
  induction c with
  | low => intro st h N hS; exact low_sound hS h
  | up => intro st h N hS; exact up_sound hS h
  | exact => intro st h N hS; exact exact_sound hS h
  | last w =>
    intro st h N hS
    simp only [check] at h
    exact last_sound hS h
  | jump J c ih =>
    intro st h N hS
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨-, h2⟩, h3⟩, h4⟩ := h
    exact ih _ h4 N (jump_step hS h2 h3)
  | split q pc gapw ci co ihi iho =>
    intro st h N hS
    simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨hp, hg⟩, hl⟩, hci⟩, hco⟩ := h
    by_cases hqN : q ∣ N
    · exact ihi _ hci N (split_in hS (checkP_sound q pc hp) hg hl hqN)
    · exact iho _ hco N (split_out hS hg hqN)
  | typ p cs cn ihs ihn =>
    intro st h N hS
    simp only [check] at h
    split at h
    · exact absurd h (by simp)
    rename_i x hfe
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hfx, -⟩, -⟩, -⟩, hcs⟩, hcn⟩ := h
    obtain ⟨hx, hxp⟩ := findEntry_spec hfe
    subst hxp
    rcases typ_step hS hx hfx with h1 | h1
    · exact ihs _ hcs N h1
    · exact ihn _ hcn N h1
  | fixOk p e ch cf cr ihf ihr =>
    intro st h N hS
    simp only [check] at h
    split at h
    · exact absurd h (by simp)
    rename_i x hfe
    obtain ⟨hx, hxp⟩ := findEntry_spec hfe
    subst hxp
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hadm, hcr⟩, hch⟩ := h
    rcases fix_cases hS hx hadm with hv | hS2
    · rcases ch with ⟨news, anon⟩ | ⟨_, _⟩ | ⟨_, _⟩
      · simp only at hch
        split at hch
        · exact absurd hch (by simp)
        rename_i st2 hcs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hch
        exact ihf _ hch.2 N (chain_step hS hx hadm hv hcs)
      · simp at hch
      · simp at hch
    · exact ihr _ hcr N hS2
  | fixBad p e ch cr ihr =>
    intro st h N hS
    simp only [check] at h
    split at h
    · exact absurd h (by simp)
    rename_i x hfe
    obtain ⟨hx, hxp⟩ := findEntry_spec hfe
    subst hxp
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hadm, hcr⟩, hch⟩ := h
    rcases fix_cases hS hx hadm with hv | hS2
    · rcases ch with ⟨_, _⟩ | ⟨q, c⟩ | ⟨news, anon⟩
      · simp at hch
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne, ne_eq,
          beq_iff_eq] at hch
        obtain ⟨⟨⟨⟨⟨hc, hq0⟩, hnl⟩, -⟩, hq2⟩, hd⟩ := hch
        exact fix_bad hS hx hv (checkP_sound q c hc) hq0 hnl hq2 hd
      · simp only at hch
        split at hch
        · exact absurd hch (by simp)
        rename_i st2 hcs
        simp only [decide_eq_true_eq] at hch
        have := count_le (chain_step hS hx hadm hv hcs)
        omega
    · exact ihr _ hcr N hS2
  | hole =>
    intro st h N hS
    simp only [check] at h
    exact hT st (List.contains_iff_mem.1 h) N hS
  | expb p => intro st h N hS; exact expb_sound hS h
  | upw ws => intro st h N hS; exact upw_sound hS h
  | vr r => intro st h N hS; exact vr_sound hS h
  | vru r ws => intro st h N hS; exact vru_sound hS h
  | vrn r n P ls ws => intro st h N hS; exact nf_sound hS h
  | scan b exc c ih =>
    intro st h N hS
    simp only [check, Bool.and_eq_true] at h
    exact ih _ h.2 N (scan_step hS h.1)
  | win b exc c ih =>
    intro st h N hS
    simp only [check, Bool.and_eq_true] at h
    exact ih _ h.2 N (win_step hS h.1)
  | xscan b E exc c ih =>
    intro st h N hS
    simp only [check, Bool.and_eq_true] at h
    exact ih _ h.2 N (xscan_step hS h.1)

theorem sat_root {k N : ℕ} (hodd : Odd N) (hperf : N.Perfect) (hk : N.primeFactors.card = k) :
    Sat k root N where
  odd := hodd
  perf := hperf
  card := hk
  ent := by simp [root]
  nodup := by simp [root]
  anon := by simp [root]
  apw := by simp [root]
  q0 q hq hqN hlt := by
    exfalso
    have h2 : q = 2 := by have := hq.two_le; simp [root] at hlt; omega
    subst h2
    obtain ⟨m, rfl⟩ := hodd
    omega

/-- A certificate for the root state excludes `ω(N) = k`. -/
theorem omega_ne_of_cert {k : ℕ} {c : Cert} (hc : check k [] root c = true) :
    ∀ N : ℕ, Odd N → N.Perfect → N.primeFactors.card ≠ k :=
  fun N ho hp hk => check_sound (by simp) c root hc N (sat_root ho hp hk)

end Opn.Cert

namespace Opn.Cert

theorem allUnsat_nil {k : ℕ} : ∀ s ∈ ([] : List St), ∀ N, ¬ Sat k s N := by simp

theorem allUnsat_cons {k : ℕ} {s : St} {T : List St} (h1 : ∀ N, ¬ Sat k s N)
    (h2 : ∀ x ∈ T, ∀ N, ¬ Sat k x N) : ∀ x ∈ s :: T, ∀ N, ¬ Sat k x N := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact h1
  · exact h2 x hx

end Opn.Cert
