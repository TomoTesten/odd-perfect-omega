import Opn.SoundTree
import Opn.Lte

/-!
# Soundness of the EXPB rule

A fully listed state (`|K| = k`, no anonymous cofactors) whose open prime `p` satisfies
`p ^ e > 2 * C * (e + 1)` (with `e = eminEff`, `C ≥ C_p` from `cBound`) is unsatisfiable,
by `Opn.Lte.expb_bound`.
-/

namespace Opn.Cert

open Opn Opn.Lte

theorem powMod_ne_one_not_dvd {p r j : ℕ} (hr : 1 < r) (hp : 0 < p)
    (h : powMod p (r - 1) (r ^ (j + 1)) ≠ 1) : ¬ r ^ (j + 1) ∣ p ^ (r - 1) - 1 := by
  intro hd
  apply h
  rw [powMod_eq]
  have hM : 1 < r ^ (j + 1) := Nat.one_lt_pow (Nat.succ_ne_zero j) hr
  have h1 : 1 ≤ p ^ (r - 1) := Nat.one_le_pow _ _ hp
  have := (Nat.modEq_iff_dvd' h1).2 hd
  rw [Nat.ModEq, Nat.mod_eq_of_lt hM] at this
  exact this.symm

theorem vBound_spec : ∀ (f p r j c : ℕ), 1 < r → 0 < p → vBound f p r j = some c →
    ¬ r ^ (c + 1) ∣ p ^ (r - 1) - 1
  | 0, _, _, _, _, _, _, h => by simp [vBound] at h
  | f + 1, p, r, j, c, hr, hp, h => by
    unfold vBound at h
    split at h
    · rename_i hne
      simp only [Option.some.injEq] at h
      subst h
      exact powMod_ne_one_not_dvd hr hp (by simpa using hne)
    · exact vBound_spec f p r (j + 1) c hr hp h

/-- `cBound` bounds the product `cP` over the listed primes other than `p`. -/
theorem cBound_spec {p : ℕ} (hp : p.Prime) :
    ∀ (L : List Entry) (C : ℕ), (L.map Entry.p).Nodup → (∀ x ∈ L, x.p.Prime) →
      cBound p L = some C → cP (L.map Entry.p).toFinset p ≤ C
  | [], C, _, _, h => by
    simp only [cBound, Option.some.injEq] at h
    subst h; simp [cP]
  | x :: L, C, hnd, hpr, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hprL : ∀ y ∈ L, y.p.Prime := fun y hy => hpr y (List.mem_cons_of_mem _ hy)
    have hxP : x.p.Prime := hpr x List.mem_cons_self
    unfold cBound at h
    by_cases hxp : x.p = p
    · simp only [hxp, beq_self_eq_true, ↓reduceIte] at h
      have := cBound_spec hp L C hnd.2 hprL h
      unfold cP at this ⊢
      rw [List.map_cons, List.toFinset_cons, hxp, Finset.erase_insert_eq_erase]
      exact this
    · have hb : (x.p == p) = false := by simpa using hxp
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i j c hj hc
        simp only [Option.some.injEq] at h
        subst h
        have ih := cBound_spec hp L c hnd.2 hprL hc
        have hnot : x.p ∉ (L.map Entry.p).toFinset.erase p := by
          intro hm; exact hnd.1 (List.mem_toFinset.1 (Finset.mem_of_mem_erase hm))
        unfold cP at ih ⊢
        rw [List.map_cons, List.toFinset_cons, Finset.erase_insert_of_ne hxp,
          Finset.prod_insert hnot]
        apply Nat.mul_le_mul _ ih
        apply Nat.pow_le_pow_right hxP.pos
        have hnd' := vBound_spec 256 p x.p 1 j hxP.one_lt hp.pos hj
        have hne : p ^ (x.p - 1) - 1 ≠ 0 := by
          have : 1 < p ^ (x.p - 1) := Nat.one_lt_pow (by have := hxP.two_le; omega) hp.one_lt
          omega
        by_contra hlt
        exact hnd' ((hxP.pow_dvd_iff_le_factorization hne).2 (by omega))
      · simp at h

theorem expb_mono {p C e a : ℕ} (hp : 3 ≤ p) (he : e ≤ a) (h : 2 * C * (e + 1) < p ^ e) :
    2 * C * (a + 1) < p ^ a := by
  induction a, he using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [pow_succ]
    have : 2 * C * (n + 1 + 1) ≤ 2 * (2 * C * (n + 1)) := by nlinarith
    nlinarith

section
variable {k : ℕ} {T : List St} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

theorem expb_sound {p : ℕ} (h : check k T st (.expb p) = true) : False := by
  simp only [check, expbOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hlen, -⟩, h⟩ := h
  split at h
  · exact absurd h (by simp)
  rename_i x hfe
  obtain ⟨hx, hxp⟩ := findEntry_spec hfe
  subst hxp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨-, h⟩ := h
  split at h
  · exact absurd h (by simp)
  rename_i C hC
  simp only [decide_eq_true_eq] at h
  have hP : x.p.Prime := (hS.ent x hx).1
  -- the listed primes are all primes of N
  have hset : Kset st = N.primeFactors :=
    Finset.eq_of_subset_of_card_le (Kset_sub hS) (by rw [hS.card, Kset_card hS, hlen])
  have hpN : x.p ∈ N.primeFactors := Kset_sub hS (mem_Kset.2 (List.mem_map_of_mem hx))
  have hbound := expb_bound hS.odd hS.perf hpN
  have hcP : cP N.primeFactors x.p ≤ C := by
    rw [← hset]
    exact cBound_spec hP st.K C hS.nodup (fun y hy => (hS.ent y hy).1) hC
  have hp3 : 3 ≤ x.p := by
    have h2 := hP.two_le
    have : x.p ≠ 2 := by
      rintro h2'
      have : 2 ∣ N := h2' ▸ (hS.ent x hx).2.1
      exact (Nat.not_even_iff_odd.2 hS.odd) (even_iff_two_dvd.2 this)
    omega
  have hlt := expb_mono hp3 (eminEff_le hS hx) h
  have : 2 * cP N.primeFactors x.p * (N.factorization x.p + 1) ≤
      2 * C * (N.factorization x.p + 1) := by gcongr
  omega

end

end Opn.Cert
