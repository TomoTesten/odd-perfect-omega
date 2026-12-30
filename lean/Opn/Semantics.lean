import Opn.Bounds
import Opn.Prime

/-!
# Semantics of checker states

`Sat k st N`: `N` is an odd perfect number with `k` distinct prime factors that is consistent
with the state `st`.  Consequences of Euler's theorem for the entries.
-/

namespace Opn.Cert

open ArithmeticFunction Finset Opn
open scoped ArithmeticFunction.sigma

theorem sig_eq {p e : ℕ} (hp : p.Prime) : sig p e = σ 1 (p ^ e) := by
  rw [sig, sigma_one_apply_prime_pow hp, Nat.geomSum_eq hp.two_le]

/-- An entry is consistent with `N`. -/
def EntryOk (N : ℕ) (x : Entry) : Prop :=
  x.p.Prime ∧ x.p ∣ N ∧
  (x.fixd = true → N.factorization x.p = x.e ∧ (x.t = 1 ↔ N.factorization x.p % 2 = 1)) ∧
  (x.fixd = false → x.e ≤ N.factorization x.p ∧ (x.t = 1 → N.factorization x.p % 2 = 1) ∧
    (x.t = 2 → N.factorization x.p % 2 = 0))

structure Sat (k : ℕ) (st : St) (N : ℕ) : Prop where
  odd : Odd N
  perf : N.Perfect
  card : N.primeFactors.card = k
  ent : ∀ x ∈ st.K, EntryOk N x
  nodup : (st.K.map Entry.p).Nodup
  anon : ∀ a ∈ st.A, 1 < a ∧ a ∣ N ∧ ∀ x ∈ st.K, Nat.Coprime a x.p
  apw : st.A.Pairwise Nat.Coprime
  q0 : ∀ q, q.Prime → q ∣ N → q < st.q0 → q ∈ st.K.map Entry.p

section Euler

variable {N : ℕ} (hodd : Odd N) (hperf : N.Perfect)
include hodd hperf

theorem odd_exp_unique {q r : ℕ} (hq : N.factorization q % 2 = 1)
    (hr : N.factorization r % 2 = 1) : q = r := by
  obtain ⟨p, -, -, -, -, hev⟩ := euler_form hodd hperf
  by_contra hne
  by_cases hqp : q = p
  · subst hqp
    have := hev r (Ne.symm hne)
    rw [Nat.even_iff] at this; omega
  · have := hev q hqp
    rw [Nat.even_iff] at this; omega

theorem odd_exp_mod4 {q : ℕ} (hq : N.factorization q % 2 = 1) :
    q % 4 = 1 ∧ N.factorization q % 4 = 1 := by
  obtain ⟨p, -, -, hp4, hv4, hev⟩ := euler_form hodd hperf
  by_cases hqp : q = p
  · subst hqp; exact ⟨hp4, hv4⟩
  · have := hev q hqp
    rw [Nat.even_iff] at this; omega

theorem exists_odd_exp : ∃ q, q.Prime ∧ q ∣ N ∧ N.factorization q % 2 = 1 := by
  obtain ⟨p, hp, hpN, -, hv4, -⟩ := euler_form hodd hperf
  exact ⟨p, hp, hpN, by omega⟩

end Euler

section Entries

variable {k : ℕ} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

theorem entry_t1_odd {x : Entry} (hx : x ∈ st.K) (ht : x.t = 1) :
    N.factorization x.p % 2 = 1 := by
  obtain ⟨-, -, hf, ho⟩ := hS.ent x hx
  cases hfx : x.fixd
  · exact (ho hfx).2.1 ht
  · exact ((hf hfx).2).1 ht

theorem specialUsed_spec (h : specialUsed st.K = true) :
    ∃ y ∈ st.K, N.factorization y.p % 2 = 1 := by
  unfold specialUsed at h
  obtain ⟨y, hy, hyt⟩ := List.any_eq_true.1 h
  exact ⟨y, hy, entry_t1_odd hS hy (by simpa using hyt)⟩

theorem entry_p_eq_of_mem {x y : Entry} (hx : x ∈ st.K) (hy : y ∈ st.K) (h : x.p = y.p) :
    x = y :=
  List.inj_on_of_nodup_map hS.nodup hx hy h

/-- an entry not of special type has even exponent, provided it is forced to be
non-special (type 2, or `p ≡ 3 mod 4`, or some entry is special). -/
theorem entry_even {x : Entry} (hx : x ∈ st.K) (ht : x.t ≠ 1)
    (hforce : x.t = 2 ∨ x.p % 4 = 3 ∨ specialUsed st.K = true) :
    N.factorization x.p % 2 = 0 := by
  obtain ⟨-, -, hf, ho⟩ := hS.ent x hx
  by_contra hodd'
  have hv : N.factorization x.p % 2 = 1 := by omega
  rcases hforce with h2 | h3 | hsu
  · cases hfx : x.fixd
    · exact hodd' ((ho hfx).2.2 h2)
    · exact ht (((hf hfx).2).2 hv)
  · have := (odd_exp_mod4 hS.odd hS.perf hv).1; omega
  · unfold specialUsed at hsu
    obtain ⟨z, hz, hzt⟩ := List.any_eq_true.1 hsu
    have hzt' : z.t = 1 := by simpa using hzt
    have hzv := entry_t1_odd hS hz hzt'
    have hzx : z.p = x.p := odd_exp_unique hS.odd hS.perf hzv hv
    have := entry_p_eq_of_mem hS hz hx hzx
    subst this; exact ht hzt'

theorem entry_v_pos {x : Entry} (hx : x ∈ st.K) : 1 ≤ N.factorization x.p := by
  obtain ⟨hp, hpN, -, -⟩ := hS.ent x hx
  exact (hp.dvd_iff_one_le_factorization hS.perf.2.ne').1 hpN

theorem eminEff_le {x : Entry} (hx : x ∈ st.K) :
    eminEff (specialUsed st.K) x ≤ N.factorization x.p := by
  obtain ⟨hp, hpN, hf, ho⟩ := hS.ent x hx
  have hv1 := entry_v_pos hS hx
  unfold eminEff
  cases hfx : x.fixd
  · have ⟨hle, h1, h2⟩ := ho hfx
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases ht1 : x.t = 1
    · have hv := h1 ht1
      have := (odd_exp_mod4 hS.odd hS.perf hv).2
      simp only [ht1, beq_self_eq_true, ↓reduceIte]
      omega
    · simp only [beq_iff_eq, ht1, ↓reduceIte]
      by_cases hc : (x.t == 2 || x.p % 4 == 3 || specialUsed st.K) = true
      · have hforce : x.t = 2 ∨ x.p % 4 = 3 ∨ specialUsed st.K = true := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with (h | h) | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        have hev := entry_even hS hx ht1 hforce
        rw [if_pos hc]
        split_ifs <;> omega
      · rw [if_neg hc]
        split_ifs <;> omega
  · simp only [↓reduceIte]
    exact le_of_eq ((hf hfx).1.symm)

end Entries

end Opn.Cert
