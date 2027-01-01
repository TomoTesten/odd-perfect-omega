import Mathlib
import Opn.Prime
namespace Opn.Cert

theorem stripAll_dvd (f n r : ℕ) : stripAll f n r ∣ n := by
  obtain ⟨j, hj⟩ := stripAll_spec f n r
  exact ⟨r ^ j, hj.trans (mul_comm _ _)⟩

theorem stripAll_pos {f n r : ℕ} (hn : 0 < n) : 0 < stripAll f n r :=
  Nat.pos_of_dvd_of_pos (stripAll_dvd ..) hn

private theorem div_bound {n r f : ℕ} (hr : 2 ≤ r) (h : n < 2 ^ (f + 1)) :
    n / r < 2 ^ f := by
  rw [pow_succ] at h
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).2
    (h.trans_le (Nat.mul_le_mul_left _ hr))

private theorem stripAll_aux {n r f : ℕ} (hr : 2 ≤ r) (hn : 0 < n)
    (hf : n < 2 ^ f) : ¬ r ∣ stripAll f n r := by
  induction f generalizing n with
  | zero => simp at hf; omega
  | succ f ih =>
    rw [stripAll]
    split
    · rename_i h
      exact ih (Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero h.2.1))
        (by omega)) (div_bound hr hf)
    · rename_i h
      exact fun hd => h ⟨hr, Nat.mod_eq_zero_of_dvd hd, hn⟩

theorem not_dvd_stripAll {n r : ℕ} (hr : 2 ≤ r) (hn : 0 < n) :
    ¬ r ∣ stripAll (stripFuel n) n r :=
  stripAll_aux hr hn Nat.lt_two_pow_self

theorem stripGcd_dvd (f m a : ℕ) : stripGcd f m a ∣ m := by
  induction f generalizing m with
  | zero => simp [stripGcd]
  | succ f ih =>
    simp only [stripGcd]
    split
    · exact dvd_trans (ih _) ⟨_, (Nat.div_mul_cancel (Nat.gcd_dvd_left m a)).symm⟩
    · exact dvd_refl _

theorem stripGcd_pos {f m a : ℕ} (hm : 0 < m) : 0 < stripGcd f m a :=
  Nat.pos_of_dvd_of_pos (stripGcd_dvd ..) hm

private theorem stripGcd_aux {m a f : ℕ} (hm : 0 < m) (hf : m < 2 ^ f) :
    Nat.Coprime (stripGcd f m a) a := by
  induction f generalizing m with
  | zero => simp at hf; omega
  | succ f ih =>
    simp only [stripGcd]
    split
    · rename_i h
      exact ih (Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m a))
        (by omega)) (div_bound h.1 hf)
    · rename_i h
      have := Nat.gcd_pos_of_pos_left a hm
      show Nat.gcd m a = 1
      omega

theorem coprime_stripGcd {m a : ℕ} (hm : 0 < m) :
    Nat.Coprime (stripGcd (stripFuel m) m a) a :=
  stripGcd_aux hm Nat.lt_two_pow_self

theorem oddPart_dvd (n : ℕ) : oddPart n ∣ n := stripAll_dvd ..

theorem oddPart_odd {n : ℕ} (hn : 0 < n) : ¬ 2 ∣ oddPart n :=
  not_dvd_stripAll le_rfl hn

theorem listed_iff (K : List Entry) (q : ℕ) : listed K q = true ↔ q ∈ K.map Entry.p := by
  simp [listed, List.mem_map]

theorem stripListed_dvd (K : List Entry) (n : ℕ) : stripListed K n ∣ n := by
  induction K generalizing n with
  | nil => exact dvd_refl _
  | cons x xs ih => exact dvd_trans (ih _) (stripAll_dvd (stripFuel n) n x.p)

theorem stripListed_pos (K : List Entry) {n : ℕ} (hn : 0 < n) : 0 < stripListed K n :=
  Nat.pos_of_dvd_of_pos (stripListed_dvd ..) hn

theorem not_dvd_stripListed {K : List Entry} {n q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (hl : listed K q = true) : ¬ q ∣ stripListed K n := by
  rw [listed_iff] at hl
  induction K generalizing n with
  | nil => simp at hl
  | cons x xs ih =>
    rw [List.map_cons, List.mem_cons] at hl
    change ¬ q ∣ stripListed xs (stripAll (stripFuel n) n x.p)
    rcases hl with rfl | hl
    · exact fun hd => not_dvd_stripAll hq hn (dvd_trans hd (stripListed_dvd ..))
    · exact ih (stripAll_pos hn) hl

theorem stripAnon_dvd (A : List ℕ) (n : ℕ) : stripAnon A n ∣ n := by
  induction A generalizing n with
  | nil => exact dvd_refl _
  | cons a as ih => exact dvd_trans (ih _) (stripGcd_dvd (stripFuel n) n a)

theorem stripAnon_pos (A : List ℕ) {n : ℕ} (hn : 0 < n) : 0 < stripAnon A n :=
  Nat.pos_of_dvd_of_pos (stripAnon_dvd ..) hn

theorem coprime_stripAnon {A : List ℕ} {n a : ℕ} (hn : 0 < n) (ha : a ∈ A) :
    Nat.Coprime (stripAnon A n) a := by
  induction A generalizing n with
  | nil => simp at ha
  | cons x xs ih =>
    change Nat.Coprime (stripAnon xs (stripGcd (stripFuel n) n x)) a
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.Coprime.of_dvd_left (stripAnon_dvd ..) (coprime_stripGcd hn)
    · exact ih (stripGcd_pos hn) ha

-- Keep both hypotheses for callers using the prime-specific interface.
set_option linter.unusedVariables false in
theorem not_dvd_stripAnon_of {A : List ℕ} {n q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (h : ¬ q ∣ n) : ¬ q ∣ stripAnon A n :=
  fun hd => h (dvd_trans hd (stripAnon_dvd ..))

-- Keep both hypotheses for callers using the prime-specific interface.
set_option linter.unusedVariables false in
theorem not_dvd_stripListed_of {K : List Entry} {n q : ℕ} (hn : 0 < n) (hq : q.Prime)
    (h : ¬ q ∣ n) : ¬ q ∣ stripListed K n :=
  fun hd => h (dvd_trans hd (stripListed_dvd ..))

theorem foldl_pair {α : Type*} (L : List α) (f g : α → ℕ) (a b : ℕ) :
    L.foldl (fun acc x => (acc.1 * f x, acc.2 * g x)) (a, b) =
      (a * (L.map f).prod, b * (L.map g).prod) := by
  induction L generalizing a b with
  | nil => simp
  | cons x xs ih => simp [ih, mul_assoc]

theorem gapOk_sound {K : List Entry} : ∀ (ws : List ℕ) (n q : ℕ), gapOk K n ws q = true →
    ∀ r, n ≤ r → r < q → r.Prime → listed K r = true
  | [], n, q, h, r, hn, hr, _ => by simp [gapOk] at h; omega
  | w :: ws, n, q, h, r, hn, hr, hp => by
    rw [gapOk, Bool.and_eq_true] at h
    rcases hn.eq_or_lt with rfl | hlt
    · obtain ⟨hw, _⟩ := h
      split at hw
      · exact hw
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
        rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hw.2) with h1 | h2 <;> omega
    · exact gapOk_sound ws _ _ h.2 r hlt hr hp

theorem gapOk_le {K : List Entry} {n q : ℕ} {ws : List ℕ} :
    gapOk K n ws q = true → n ≤ q := by
  induction ws generalizing n with
  | nil => simp [gapOk]; omega
  | cons w ws ih =>
    intro h
    rw [gapOk, Bool.and_eq_true] at h
    exact Nat.le_of_succ_le (ih h.2)

theorem processNews_spec {q0 : ℕ} : ∀ (news : List (ℕ × PCert)) (m rem : ℕ),
    processNews q0 news m = some rem → 0 < m →
      (∀ qc ∈ news, qc.1.Prime ∧ q0 ≤ qc.1 ∧ qc.1 ∣ m) ∧
      (news.map (·.1)).Nodup ∧ rem ∣ m ∧ 0 < rem ∧ (∀ qc ∈ news, ¬ qc.1 ∣ rem)
  | [], m, rem, h, hm => by
    simp [processNews] at h
    subst rem
    simp [hm]
  | (q, c) :: rest, m, rem, h, hm => by
    rw [processNews] at h
    split at h
    · rename_i ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
      have hp := checkP_sound q c ht.1.1
      have hd := stripAll_dvd (stripFuel m) m q
      have hn := not_dvd_stripAll hp.two_le hm
      obtain ⟨hall, hnd, hdrem, hpos, hex⟩ :=
        processNews_spec rest _ rem h (stripAll_pos hm)
      refine ⟨?_, ?_, dvd_trans hdrem hd, hpos, ?_⟩
      · intro qc hqc
        rcases List.mem_cons.mp hqc with rfl | hqc
        · exact ⟨hp, ht.1.2, Nat.dvd_of_mod_eq_zero ht.2⟩
        · obtain ⟨hp', hle, hd'⟩ := hall qc hqc
          exact ⟨hp', hle, dvd_trans hd' hd⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, hnd⟩
        intro hmem
        obtain ⟨qc, hqc, he⟩ := List.mem_map.mp hmem
        apply hn
        exact dvd_trans (dvd_of_eq he.symm) (hall qc hqc).2.2
      · intro qc hqc
        rcases List.mem_cons.mp hqc with rfl | hqc
        · exact fun hd' => hn (dvd_trans hd' hdrem)
        · exact hex qc hqc
    · contradiction

theorem dropDiv_sub (A qs : List ℕ) : (dropDiv A qs).Sublist A :=
  List.filter_sublist

theorem dropDiv_spec {A qs : List ℕ} {a q : ℕ} (ha : a ∈ dropDiv A qs)
    (hq : q ∈ qs) : ¬ q ∣ a := by
  have h := List.all_eq_true.mp (List.mem_filter.mp ha).2 q hq
  exact fun hd => (bne_iff_ne.mp h) (Nat.mod_eq_zero_of_dvd hd)

end Opn.Cert
