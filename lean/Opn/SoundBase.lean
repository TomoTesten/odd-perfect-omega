import Opn.Semantics
import Opn.Codex.Helpers

/-!
# Soundness, part 1: products, counting, unlisted primes
-/

namespace Opn.Cert

open ArithmeticFunction Finset Opn
open scoped ArithmeticFunction.sigma

theorem list_prod_div {α : Type*} (L : List α) (f g : α → ℕ) :
    ((L.map f).prod : ℚ) / ((L.map g).prod : ℚ) = (L.map fun x => (f x : ℚ) / g x).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    rw [← ih, mul_div_mul_comm]

theorem list_prod_le {α : Type*} (L : List α) (f g : α → ℚ)
    (h : ∀ x ∈ L, 0 ≤ f x ∧ f x ≤ g x) : (L.map f).prod ≤ (L.map g).prod := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hx := h x (by simp)
    have hrest := ih (fun y hy => h y (by simp [hy]))
    have h0 : 0 ≤ (xs.map f).prod := List.prod_nonneg (by
      intro a ha; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
      exact (h y (by simp [hy])).1)
    exact mul_le_mul hx.2 hrest h0 (le_trans hx.1 hx.2)

theorem abund_prime_pow_eq {p e : ℕ} (hp : p.Prime) :
    abund (p ^ e) = (sig p e : ℚ) / ((p ^ e : ℕ) : ℚ) := by
  rw [sig_eq hp]; rfl

/-- a prime dividing two coprime numbers: impossible -/
theorem not_prime_dvd_coprime {q a b : ℕ} (hq : q.Prime) (hab : Nat.Coprime a b)
    (ha : q ∣ a) (hb : q ∣ b) : False := by
  have := Nat.dvd_gcd ha hb
  rw [Nat.Coprime.gcd_eq_one hab] at this
  exact hq.not_dvd_one this

section

variable {k : ℕ} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

theorem N_ne_zero : N ≠ 0 := hS.perf.2.ne'

/-- the listed primes as a finset -/
noncomputable def Kset (st : St) : Finset ℕ := (st.K.map Entry.p).toFinset

omit hS in
theorem mem_Kset {st : St} {q : ℕ} : q ∈ Kset st ↔ q ∈ st.K.map Entry.p := by
  simp [Kset]

theorem Kset_sub : Kset st ⊆ N.primeFactors := by
  intro q hq
  rw [mem_Kset, List.mem_map] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨hp, hpN, -, -⟩ := hS.ent x hx
  exact Nat.mem_primeFactors.2 ⟨hp, hpN, N_ne_zero hS⟩

theorem Kset_card : (Kset st).card = st.K.length := by
  rw [Kset, List.toFinset_card_of_nodup hS.nodup, List.length_map]

/-- product of the true local abundancies over the listed primes -/
theorem prodK_eq :
    (st.K.map fun x => abund (x.p ^ N.factorization x.p)).prod =
      ∏ p ∈ Kset st, abund (p ^ N.factorization p) := by
  rw [Kset, List.prod_toFinset _ hS.nodup, List.map_map]
  rfl

theorem lowB_eq :
    ((lowB st.K).1 : ℚ) / (lowB st.K).2 =
      (st.K.map fun x => abund (x.p ^ eminEff (specialUsed st.K) x)).prod := by
  unfold lowB
  rw [foldl_pair]
  simp only [one_mul]
  rw [list_prod_div]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [abund_prime_pow_eq (hS.ent x hx).1]

theorem lowB_le_prodK :
    ((lowB st.K).1 : ℚ) / (lowB st.K).2 ≤ ∏ p ∈ Kset st, abund (p ^ N.factorization p) := by
  rw [lowB_eq hS, ← prodK_eq hS]
  apply list_prod_le
  intro x hx
  have hp := (hS.ent x hx).1
  refine ⟨le_trans zero_le_one (one_le_abund_prime_pow hp _), ?_⟩
  exact (abund_prime_pow_strictMono hp).monotone (eminEff_le hS hx)

theorem lowB_le_two : ((lowB st.K).1 : ℚ) / (lowB st.K).2 ≤ 2 := by
  have := prod_le_abund (N_ne_zero hS) (Kset_sub hS)
  rw [abund_of_perfect hS.perf] at this
  exact le_trans (lowB_le_prodK hS) this

/-- an unlisted prime factor `q` gives `L * (1 + 1/q) ≤ 2`. -/
theorem lowB_mul_le_of_unlisted {q : ℕ} (hq : q ∈ N.primeFactors) (hqK : q ∉ Kset st) :
    ((lowB st.K).1 : ℚ) / (lowB st.K).2 * (1 + 1 / q) ≤ 2 := by
  have hsub : insert q (Kset st) ⊆ N.primeFactors := insert_subset hq (Kset_sub hS)
  have h := prod_le_abund (N_ne_zero hS) hsub
  rw [prod_insert hqK, abund_of_perfect hS.perf] at h
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hv : 1 ≤ N.factorization q :=
    (hqp.dvd_iff_one_le_factorization (N_ne_zero hS)).1 (Nat.dvd_of_mem_primeFactors hq)
  have h1 : 1 + 1 / (q : ℚ) ≤ abund (q ^ N.factorization q) := by
    have := (abund_prime_pow_strictMono hqp).monotone hv
    rw [abund_prime_pow hqp] at this
    simpa [Finset.sum_range_succ, one_div] using this
  have hP : 0 ≤ ∏ p ∈ Kset st, abund (p ^ N.factorization p) :=
    prod_nonneg fun p hp => le_trans zero_le_one
      (one_le_abund_prime_pow (Nat.prime_of_mem_primeFactors (Kset_sub hS hp)) _)
  calc ((lowB st.K).1 : ℚ) / (lowB st.K).2 * (1 + 1 / q)
      ≤ (∏ p ∈ Kset st, abund (p ^ N.factorization p)) * abund (q ^ N.factorization q) :=
        mul_le_mul (lowB_le_prodK hS) h1 (by positivity) hP
    _ = abund (q ^ N.factorization q) * ∏ p ∈ Kset st, abund (p ^ N.factorization p) :=
        mul_comm _ _
    _ ≤ 2 := h

theorem minFac_anon_unlisted {a : ℕ} (ha : a ∈ st.A) :
    a.minFac ∈ N.primeFactors ∧ a.minFac ∉ Kset st := by
  obtain ⟨ha1, haN, hcop⟩ := hS.anon a ha
  have hmp : a.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨Nat.mem_primeFactors.2 ⟨hmp, dvd_trans (Nat.minFac_dvd a) haN, N_ne_zero hS⟩, ?_⟩
  intro hK
  rw [mem_Kset, List.mem_map] at hK
  obtain ⟨x, hx, hxe⟩ := hK
  have hc := hcop x hx
  rw [hxe] at hc
  exact not_prime_dvd_coprime hmp hc (Nat.minFac_dvd a) dvd_rfl

/-- counting: listed primes and anonymous cofactors give distinct prime factors. -/
theorem count_le : st.K.length + st.A.length ≤ k := by
  classical
  haveI : Std.Symm Nat.Coprime := ⟨fun a b h => Nat.Coprime.symm h⟩
  have hAnd : st.A.Nodup := by
    refine List.Pairwise.imp_of_mem ?_ hS.apw
    intro a b ha _ hab heq
    subst heq
    have := (hS.anon a ha).1
    rw [Nat.coprime_self] at hab; omega
  have hinj : (st.A.map Nat.minFac).Nodup := by
    rw [List.nodup_map_iff_inj_on hAnd]
    intro a ha b hb hab
    by_contra hne
    have hcop : Nat.Coprime a b := hS.apw.forall ha hb hne
    have ha1 := (hS.anon a ha).1
    have hmp : a.minFac.Prime := Nat.minFac_prime (by omega)
    have hdb : a.minFac ∣ b := hab ▸ Nat.minFac_dvd b
    exact not_prime_dvd_coprime hmp hcop (Nat.minFac_dvd a) hdb
  set P2 := (st.A.map Nat.minFac).toFinset
  have hP2 : P2.card = st.A.length := by
    rw [List.toFinset_card_of_nodup hinj, List.length_map]
  have hdisj : Disjoint (Kset st) P2 := by
    rw [Finset.disjoint_left]
    intro q hqK hqA
    simp only [P2, List.mem_toFinset, List.mem_map] at hqA
    obtain ⟨a, ha, rfl⟩ := hqA
    exact (minFac_anon_unlisted hS ha).2 hqK
  have hsub : Kset st ∪ P2 ⊆ N.primeFactors := by
    apply union_subset (Kset_sub hS)
    intro q hq
    simp only [P2, List.mem_toFinset, List.mem_map] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    exact (minFac_anon_unlisted hS ha).1
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, Kset_card hS, hP2, hS.card] at this
  exact this

theorem exists_unlisted (h : st.K.length < k) : ∃ q ∈ N.primeFactors, q ∉ Kset st := by
  by_contra hcon
  push Not at hcon
  have := card_le_card (show N.primeFactors ⊆ Kset st from hcon)
  rw [Kset_card hS, hS.card] at this
  omega

/-- every unlisted prime factor is `≥ q0`. -/
theorem unlisted_ge {q : ℕ} (hq : q ∈ N.primeFactors) (hqK : q ∉ Kset st) : st.q0 ≤ q := by
  by_contra hlt
  push Not at hlt
  exact hqK (mem_Kset.2 (hS.q0 q (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq) hlt))

end

end Opn.Cert
