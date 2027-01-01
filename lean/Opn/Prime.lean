import Mathlib
import Opn.Checker

/-!
# Soundness of the primality certificates

`checkP q c = true → q.Prime`, via trial division (`small`) or Lucas' test (`pratt`).
-/

namespace Opn.Cert

theorem powModAux_eq : ∀ (f b e m : ℕ), e < 2 ^ f → powModAux f b e m = b ^ e % m
  | 0, b, e, m, h => by
    have : e = 0 := by simpa using h
    subst this; simp [powModAux]
  | f + 1, b, e, m, h => by
    unfold powModAux
    by_cases he : e = 0
    · subst he; simp
    · rw [if_neg he]
      have h2 : e / 2 < 2 ^ f := by
        rw [pow_succ] at h; omega
      rw [powModAux_eq f _ _ m h2]
      have hsplit : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      split_ifs with hodd
      · rw [show (b * b % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m from (Nat.pow_mod _ _ _).symm,
          ← Nat.mul_mod]
        conv_rhs => rw [hsplit, hodd, pow_succ, pow_mul, sq]
      · have h0 : e % 2 = 0 := by omega
        conv_rhs => rw [hsplit, h0, add_zero, pow_mul]
        rw [Nat.pow_mod, sq]
        simp [Nat.mul_mod, Nat.pow_mod]

theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m := by
  unfold powMod
  rw [powModAux_eq _ _ _ _ Nat.lt_two_pow_self, ← Nat.pow_mod]

theorem noSmallDiv_sound : ∀ (f n d : ℕ), noSmallDiv f n d = true →
    ∀ d', d ≤ d' → d' * d' ≤ n → ¬ d' ∣ n
  | 0, n, d, h => by simp [noSmallDiv] at h
  | f + 1, n, d, h => by
    intro d' hd hdn
    unfold noSmallDiv at h
    split_ifs at h with hlt
    · have : d * d ≤ d' * d' := Nat.mul_le_mul hd hd
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hd with rfl | hlt'
      · exact fun hdv => h.1 (Nat.mod_eq_zero_of_dvd hdv)
      · exact noSmallDiv_sound f n (d + 1) h.2 d' hlt' hdn

theorem prime_of_noSmallDiv {n : ℕ} (h2 : 2 ≤ n) (h : noSmallDiv 1024 n 2 = true) : n.Prime := by
  by_contra hp
  have hmf := Nat.minFac_sq_le_self (by omega) hp
  have hmp : (n.minFac).Prime := Nat.minFac_prime (by omega)
  exact noSmallDiv_sound 1024 n 2 h n.minFac hmp.two_le (by nlinarith [hmf])
    (Nat.minFac_dvd n)

theorem stripAll_spec : ∀ (f n r : ℕ), ∃ j, n = r ^ j * stripAll f n r
  | 0, n, r => ⟨0, by simp [stripAll]⟩
  | f + 1, n, r => by
    unfold stripAll
    split_ifs with h
    · obtain ⟨j, hj⟩ := stripAll_spec f (n / r) r
      refine ⟨j + 1, ?_⟩
      have : n = r * (n / r) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.2.1)).symm
      conv_lhs => rw [this, hj]
      ring
    · exact ⟨0, by simp⟩

/-- a prime `s ≠ r` dividing `n` (with `r` prime) still divides `stripAll f n r`. -/
theorem dvd_stripAll {f n r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hsr : s ≠ r) (hd : s ∣ n) :
    s ∣ stripAll f n r := by
  obtain ⟨j, hj⟩ := stripAll_spec f n r
  rw [hj] at hd
  rcases (Nat.Prime.dvd_mul hs).1 hd with h | h
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hs hr).1 (hs.dvd_of_dvd_pow h)) hsr
  · exact h

mutual
theorem F1024_eq : F1024 = Nat.factorial 1024 := by decide +kernel

/-- `1025 ≤ q < 2^20` with no prime factor `≤ 1024` is prime. -/
theorem prime_of_gcd {q : ℕ} (h1 : 1025 ≤ q) (h2 : q < 2 ^ 20) (hg : Nat.gcd q F1024 = 1) :
    q.Prime := by
  by_contra hp
  have hmf := Nat.minFac_sq_le_self (by omega) hp
  have hmp : (q.minFac).Prime := Nat.minFac_prime (by omega)
  have hlt : q.minFac ≤ 1024 := by
    by_contra hgt
    push Not at hgt
    have : 1025 * 1025 ≤ q.minFac ^ 2 := by nlinarith
    omega
  have hd : q.minFac ∣ Nat.gcd q F1024 :=
    Nat.dvd_gcd (Nat.minFac_dvd q) (F1024_eq ▸ Nat.dvd_factorial hmp.pos hlt)
  rw [hg] at hd
  exact hmp.one_lt.ne' (Nat.dvd_one.1 hd)

theorem checkP_sound : ∀ (q : ℕ) (c : PCert), checkP q c = true → q.Prime
  | q, .small, h => by
    simp only [checkP, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h2, h20⟩, h⟩ := h
    split_ifs at h with hlt
    · exact prime_of_noSmallDiv h2 h
    · exact prime_of_gcd (by omega) h20 (by simpa using h)
  | q, .pratt a fs, h => by
    simp only [checkP, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨h2, hpow⟩, hfs⟩ := h
    have hq1 : 1 < q := h2
    apply lucas_primality q (a : ZMod q)
    · have : ((a ^ (q - 1) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
        rw [ZMod.natCast_eq_natCast_iff', ← powMod_eq, hpow, Nat.mod_eq_of_lt hq1]
      simpa using this
    · intro r hr hrd heq
      obtain ⟨hne⟩ := checkFs_sound q a fs (q - 1) hfs r hr hrd
      apply hne
      have : ((a ^ ((q - 1) / r) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using heq
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hq1] at this
      rw [powMod_eq, this]
/-- every prime dividing `m` is listed, with a Lucas non-residue condition. -/
theorem checkFs_sound : ∀ (q a : ℕ) (fs : PFs) (m : ℕ), checkFs q a fs m = true →
    ∀ s, s.Prime → s ∣ m → Nonempty (powMod a ((q - 1) / s) q ≠ 1)
  | q, a, .nil, m, h, s, hs, hsm => by
    simp only [checkFs, beq_iff_eq] at h
    subst h
    exact absurd (Nat.le_of_dvd one_pos hsm) (by have := hs.two_le; omega)
  | q, a, .cons r c rest, m, h, s, hs, hsm => by
    simp only [checkFs, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨hc, _⟩, hpw⟩, hrest⟩ := h
    have hr := checkP_sound r c hc
    by_cases hsr : s = r
    · subst hsr; exact ⟨hpw⟩
    · exact checkFs_sound q a rest _ hrest s hs (dvd_stripAll hr hs hsr hsm)
end

end Opn.Cert
