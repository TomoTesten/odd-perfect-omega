import Opn.SoundLeaves

/-!
# Soundness, part 3: state transitions JUMP, SPLIT, TYP, and entry updates
-/

namespace Opn.Cert

open ArithmeticFunction Finset Opn
open scoped ArithmeticFunction.sigma

/-! ### `setEntry` / `findEntry` -/

theorem map_p_setEntry (K : List Entry) (z : Entry) :
    (setEntry K z).map Entry.p = K.map Entry.p := by
  unfold setEntry
  rw [List.map_map]
  apply List.map_congr_left
  intro y _
  by_cases h : y.p = z.p <;> simp [h]

theorem length_setEntry (K : List Entry) (z : Entry) : (setEntry K z).length = K.length := by
  simp [setEntry]

theorem mem_setEntry {K : List Entry} {z y : Entry} (hy : y ∈ setEntry K z) :
    y = z ∨ y ∈ K := by
  unfold setEntry at hy
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
  by_cases h : a.p = z.p <;> simp [h, ha]

theorem findEntry_spec {K : List Entry} {p : ℕ} {x : Entry} (h : findEntry K p = some x) :
    x ∈ K ∧ x.p = p := by
  unfold findEntry at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem prime_coprime_of_not_dvd {q a : ℕ} (hq : q.Prime) (h : ¬ q ∣ a) : Nat.Coprime a q :=
  Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).2 h)

section

variable {k : ℕ} {st : St} {N : ℕ} (hS : Sat k st N)
include hS

/-- replacing an entry by a consistent one keeps `Sat`. -/
theorem sat_setEntry {x z : Entry} (hx : x ∈ st.K) (hz : z.p = x.p) (hok : EntryOk N z) :
    Sat k ⟨setEntry st.K z, st.A, st.q0⟩ N where
  odd := hS.odd
  perf := hS.perf
  card := hS.card
  ent y hy := by
    rcases mem_setEntry hy with rfl | hy
    · exact hok
    · exact hS.ent y hy
  nodup := by simpa [map_p_setEntry] using hS.nodup
  anon a ha := by
    obtain ⟨h1, h2, h3⟩ := hS.anon a ha
    refine ⟨h1, h2, fun y hy => ?_⟩
    rcases mem_setEntry hy with rfl | hy
    · rw [hz]; exact h3 x hx
    · exact h3 y hy
  apw := hS.apw
  q0 q hq hqN hlt := by simpa [map_p_setEntry] using hS.q0 q hq hqN hlt

theorem jump_step {J : ℕ} (hlt : (lowB st.K).1 < 2 * (lowB st.K).2)
    (hJ : (J - 1) * (2 * (lowB st.K).2 - (lowB st.K).1) < (lowB st.K).1) :
    Sat k ⟨st.K, st.A, J⟩ N where
  odd := hS.odd
  perf := hS.perf
  card := hS.card
  ent := hS.ent
  nodup := hS.nodup
  anon := hS.anon
  apw := hS.apw
  q0 q hq hqN hqJ := by
    dsimp only at hqJ
    by_contra hK
    have hqP : q ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqN, N_ne_zero hS⟩
    have hqK : q ∉ Kset st := fun h => hK (mem_Kset.1 h)
    have h := lowB_mul_le_of_unlisted hS hqP hqK
    set a := (lowB st.K).1
    set b := (lowB st.K).2
    have hb : (0 : ℚ) < b := by exact_mod_cast lowB_den_pos hS
    have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.pos
    have e : (a : ℚ) / b * (1 + 1 / q) = (a * (q + 1)) / (b * q) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at h
    have hn : a * (q + 1) ≤ 2 * (b * q) := by exact_mod_cast h
    obtain ⟨d, hd⟩ : ∃ d, 2 * b = a + d := ⟨2 * b - a, by omega⟩
    have h2 : 2 * (b * q) = a * q + d * q := by rw [← mul_assoc, hd, add_mul]
    have h3 : a * (q + 1) = a * q + a := by ring
    have h4 : a ≤ d * q := by omega
    have h5 : d * q ≤ d * (J - 1) := Nat.mul_le_mul_left _ (by omega)
    have h6 : 2 * b - a = d := by omega
    rw [h6, mul_comm] at hJ
    omega

theorem split_common {q : ℕ} {gapw : List ℕ} (hgap : gapOk st.K st.q0 gapw q = true)
    {r : ℕ} (hr : r.Prime) (hrN : r ∣ N) (hlt : r < q) : r ∈ st.K.map Entry.p := by
  by_cases h0 : r < st.q0
  · exact hS.q0 r hr hrN h0
  · exact (listed_iff _ _).1 (gapOk_sound gapw st.q0 q hgap r (by omega) hlt hr)

theorem split_in {q : ℕ} {gapw : List ℕ} (hq : q.Prime) (hgap : gapOk st.K st.q0 gapw q = true)
    (hnl : listed st.K q = false) (hqN : q ∣ N) :
    Sat k ⟨st.K ++ [⟨q, false, 1, 0⟩], dropDiv st.A [q], q + 1⟩ N where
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
    have hqK : q ∉ st.K.map Entry.p := fun h => by
      rw [← listed_iff] at h; rw [h] at hnl; exact absurd hnl (by simp)
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append_comm]
    exact List.nodup_cons.2 ⟨hqK, hS.nodup⟩
  anon a ha := by
    have haA : a ∈ st.A := (dropDiv_sub _ _).subset ha
    have hnd : ¬ q ∣ a := dropDiv_spec ha (List.mem_singleton_self q)
    obtain ⟨h1, h2, h3⟩ := hS.anon a haA
    refine ⟨h1, h2, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact h3 y hy
    · rw [List.mem_singleton] at hy
      subst hy
      exact prime_coprime_of_not_dvd hq hnd
  apw := hS.apw.sublist (dropDiv_sub _ _)
  q0 r hr hrN hlt := by
    dsimp only at hlt
    by_cases hrq : r = q
    · subst hrq; simp
    · exact List.map_append .. ▸ List.mem_append_left _
        (split_common hS hgap hr hrN (by omega))

theorem split_out {q : ℕ} {gapw : List ℕ} (hgap : gapOk st.K st.q0 gapw q = true)
    (hqN : ¬ q ∣ N) : Sat k ⟨st.K, st.A, q + 1⟩ N where
  odd := hS.odd
  perf := hS.perf
  card := hS.card
  ent := hS.ent
  nodup := hS.nodup
  anon := hS.anon
  apw := hS.apw
  q0 r hr hrN hlt := by
    dsimp only at hlt
    have hrq : r ≠ q := fun h => hqN (h ▸ hrN)
    exact split_common hS hgap hr hrN (by omega)

/-- TYP: an untyped open entry gets type 1 (odd exponent) or 2 (even exponent). -/
theorem typ_step {x : Entry} (hx : x ∈ st.K) (hfx : x.fixd = false) :
    Sat k ⟨setEntry st.K ⟨x.p, false, x.e, 1⟩, st.A, st.q0⟩ N ∨
      Sat k ⟨setEntry st.K ⟨x.p, false, x.e, 2⟩, st.A, st.q0⟩ N := by
  obtain ⟨hp, hpN, -, ho⟩ := hS.ent x hx
  obtain ⟨hle, -, -⟩ := ho hfx
  rcases Nat.mod_two_eq_zero_or_one (N.factorization x.p) with hev | hod
  · right
    exact sat_setEntry hS hx rfl ⟨hp, hpN, fun h => by simp at h,
      fun _ => ⟨hle, fun h => by simp at h, fun _ => hev⟩⟩
  · left
    exact sat_setEntry hS hx rfl ⟨hp, hpN, fun h => by simp at h,
      fun _ => ⟨hle, fun _ => hod, fun h => by simp at h⟩⟩

end

end Opn.Cert
