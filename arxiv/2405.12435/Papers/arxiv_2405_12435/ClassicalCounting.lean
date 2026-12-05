module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v1),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2405_12435.ClassicalEquiv
public import Papers.arxiv_2405_12435.SeriesEval

import Mathlib.Tactic.Ring

/-!
# Classical-Equivalent Counts (`2-12`, `3-12`, `23-1`) and the `11-1` / `1-11` Bijection

This module completes the closed-form enumerations of classical-equivalent vincular patterns on
Catalan words (`2-12`, `3-12`, `23-1`, together with the combined counting packages for types
`(1, 2)` and `(2, 1)`) and establishes the explicit run-relocation bijection between `C_n(11-1)`
and `C_n(1-11)` preserving both largest-letter and last-letter statistics, from Toufik Mansour
and Mark Shattuck, *"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v1`),
proved under standard Lean axioms:

- **Fibonacci and ternary closed forms for `1 ≤ n`**:
  - `c12 2 1 2 n = Nat.fib (2 * n - 1)` and `c21 2 3 1 n = Nat.fib (2 * n - 1)`,
  - `2 * c12 3 1 2 n = 3 ^ (n - 1) + 1` and `c12 3 1 2 n = (3 ^ (n - 1) + 1) / 2`,
  - `prop_type12_classical_counts` and `prop_type21_classical_counts`.
- **Run-relocation bijection `C_n(11-1) ≃ C_n(1-11)`** (`collapseAdj`, `adjDoubleSet`,
  `expandFirstAux`, `expandLast`, `catalanAvoid21_111_equiv_catalanAvoid12_111`): collapsing equal
  adjacent pairs of `π ∈ C_n(11-1)` to its level-free skeleton `collapseAdj π` and moving each
  doubled value `x ∈ adjDoubleSet π` from its final occurrence to its initial occurrence yields a
  bijection onto `C_n(1-11)` preserving `maxLetter` and `List.getLast?`, implying
  `c21 1 1 1 n = c12 1 1 1 n`, `card_catalanAvoid21_111_maxLetter_eq`, and
  `card_catalanAvoid21_111_lastLetter_eq`.

## Main declarations

- `Papers.arxiv_2405_12435.c12_212_eq`
- `Papers.arxiv_2405_12435.two_mul_c12_312_eq`, `Papers.arxiv_2405_12435.c12_312_eq`
- `Papers.arxiv_2405_12435.c21_231_eq`
- `Papers.arxiv_2405_12435.prop_type12_classical_counts`
- `Papers.arxiv_2405_12435.prop_type21_classical_counts`
- `Papers.arxiv_2405_12435.collapseAdj`, `Papers.arxiv_2405_12435.adjDoubleSet`
- `Papers.arxiv_2405_12435.expandFirstAux`, `Papers.arxiv_2405_12435.expandLast`
- `Papers.arxiv_2405_12435.catalanAvoid21_111_equiv_catalanAvoid12_111`
- `Papers.arxiv_2405_12435.c21_111_eq_c12_111`
- `Papers.arxiv_2405_12435.card_catalanAvoid21_111_maxLetter_eq`
- `Papers.arxiv_2405_12435.card_catalanAvoid21_111_lastLetter_eq`

## Source correspondence

- `main.tex`:
  - Section 2, Proposition `\label{(1,2)prop}` (lines 162–164): `c12_212_eq`,
    `two_mul_c12_312_eq`, `c12_312_eq`, `prop_type12_classical_counts`.
  - Section 3, Proposition `\label{(2,1)prop}` (lines 488–490): `c21_231_eq`,
    `prop_type21_classical_counts`.
  - Section 3, Proposition `\label{11-1prop}` (lines 496–501):
    `catalanAvoid21_111_equiv_catalanAvoid12_111`, `c21_111_eq_c12_111`,
    `card_catalanAvoid21_111_maxLetter_eq`, `card_catalanAvoid21_111_lastLetter_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12435

open Finset

/-! ### Enumerations for `2-1-2`, `2-3-1`, and `3-1-2` -/

private lemma replicate_one_mem_catalanWords (m : ℕ) :
    List.replicate m 1 ∈ catalanWords m := by
  refine mem_catalanWords_iff.mpr ⟨List.length_replicate, ⟨⟨fun x hx ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩⟩
  · simp only [List.mem_replicate] at hx; omega
  · simp only [List.length_replicate] at hi; simp [List.getElem_replicate]
  · intro hne; cases m with | zero => simp at hne | succ _ => simp

private lemma avoidsClassical3_replicate_one (p₁ p₂ p₃ m : ℕ) (hne : ¬ (p₁ = p₂ ∧ p₂ = p₃)) :
    AvoidsClassical3 p₁ p₂ p₃ (List.replicate m 1) := by
  intro ⟨i, j, k, hij, hjk, hk, hiso⟩
  simp only [List.length_replicate] at hk
  simp only [List.getElem_replicate] at hiso
  exact hne ⟨hiso.eq_first_second.mp rfl, hiso.eq_second_third.mp rfl⟩

private lemma eq_replicate_one_of_all_le_one {v : List ℕ} (hv : IsCatalanWord v)
    (h1 : ∀ x ∈ v, x ≤ 1) : v = List.replicate v.length 1 :=
  List.ext_getElem (by simp) fun i hi _ ↦ by
    have hp := hv.1.1 _ (List.getElem_mem hi); have hl := h1 _ (List.getElem_mem hi)
    simp only [List.getElem_replicate]; omega

private lemma avoidsClassical3_sublist_left {p₁ p₂ p₃ : ℕ} {u v : List ℕ}
    (h : AvoidsClassical3 p₁ p₂ p₃ (u ++ v)) : AvoidsClassical3 p₁ p₂ p₃ u :=
  fun ⟨i, j, k, hij, hjk, hk, hiso⟩ ↦ h ⟨i, j, k, hij, hjk, by simp; omega, by
    simpa [List.getElem_append_left (Nat.lt_trans (Nat.lt_trans hij hjk) hk),
      List.getElem_append_left (Nat.lt_trans hjk hk), List.getElem_append_left hk] using hiso⟩

private lemma avoidsClassical3_sublist_right {p₁ p₂ p₃ : ℕ} {u v : List ℕ}
    (h : AvoidsClassical3 p₁ p₂ p₃ (u ++ v)) : AvoidsClassical3 p₁ p₂ p₃ v :=
  fun ⟨i, j, k, hij, hjk, hk, hiso⟩ ↦ h ⟨u.length + i, u.length + j, u.length + k,
    by omega, by omega, by simp; omega, by
      simpa [List.getElem_append_right (by omega : u.length ≤ u.length + i),
        List.getElem_append_right (by omega : u.length ≤ u.length + j),
        List.getElem_append_right (by omega : u.length ≤ u.length + k)] using hiso⟩

private lemma avoidsClassical3_cons_one_of_first_gt {p₁ p₂ p₃ : ℕ} (hgt : p₂ < p₁ ∨ p₃ < p₁)
    {u : List ℕ} (hu : IsCatalanWord u) :
    AvoidsClassical3 p₁ p₂ p₃ (1 :: u) ↔ AvoidsClassical3 p₁ p₂ p₃ u := by
  refine ⟨avoidsClassical3_tail, fun h ⟨i, j, k, hij, hjk, hk, hiso⟩ ↦ ?_⟩
  rcases i with _ | i'
  · have hj1 : 1 ≤ (1 :: u)[j] :=
      (isCatalanWord_cons_one hu).1.1 _ (List.getElem_mem (Nat.lt_trans hjk hk))
    have hk1 : 1 ≤ (1 :: u)[k] := (isCatalanWord_cons_one hu).1.1 _ (List.getElem_mem hk)
    rcases hgt with hlt | hlt
    · have := hiso.2.1.mpr hlt; simp only [List.getElem_cons_zero] at this; omega
    · have := hiso.2.2.2.1.mpr hlt; simp only [List.getElem_cons_zero] at this; omega
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact h ⟨i', j', k', by omega, by omega, by simpa using hk, by simpa using hiso⟩

private lemma avoidsClassical3_cons_one_map_add_one_of_first_gt {p₁ p₂ p₃ : ℕ}
    (hgt : p₂ < p₁ ∨ p₃ < p₁) {u : List ℕ} (hu : IsCatalanWord u) :
    AvoidsClassical3 p₁ p₂ p₃ (1 :: u.map (· + 1)) ↔ AvoidsClassical3 p₁ p₂ p₃ u := by
  constructor
  · intro h; exact avoidsClassical3_map_add_one.mp (avoidsClassical3_tail h)
  · intro h ⟨i, j, k, hij, hjk, hk, hiso⟩
    rcases i with _ | i'
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hkl : k' < u.length := by simp only [List.length_cons, List.length_map] at hk; omega
      have hj2 : 2 ≤ (1 :: u.map (· + 1))[j' + 1] := by
        simp only [List.getElem_cons_succ, List.getElem_map]
        have := hu.1.1 _ (List.getElem_mem (by omega : j' < u.length)); omega
      have hk2 : 2 ≤ (1 :: u.map (· + 1))[k' + 1] := by
        simp only [List.getElem_cons_succ, List.getElem_map]
        have := hu.1.1 _ (List.getElem_mem hkl); omega
      rcases hgt with hlt | hlt
      · have := hiso.2.1.mpr hlt; simp only [List.getElem_cons_zero] at this; omega
      · have := hiso.2.2.2.1.mpr hlt; simp only [List.getElem_cons_zero] at this; omega
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact (avoidsClassical3_map_add_one.mpr h)
        ⟨i', j', k', by omega, by omega, by simpa using hk, by simpa using hiso⟩

private lemma sum_fib_two_mul_sub_one :
    ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, Nat.fib (2 * r - 1) = Nat.fib (2 * m)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_fib_two_mul_sub_one m,
      show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
      Nat.fib_add_two]

private lemma fib_two_mul_sub_one_of_rec {f : ℕ → ℕ} (hf1 : f 1 = 1) (hf2 : f 2 = 2)
    (hrec : ∀ m : ℕ, f (m + 2) = 2 * f (m + 1) + ∑ r ∈ Finset.Icc 1 m, f r) :
    ∀ n : ℕ, 1 ≤ n → f n = Nat.fib (2 * n - 1) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [hf1]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn2) with rfl | hn3
      · simp [hf2, Nat.fib_add_two]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        rw [hrec m, ih (m + 1) (by omega) (by omega)]
        have hs : ∑ r ∈ Finset.Icc 1 m, f r = ∑ r ∈ Finset.Icc 1 m, Nat.fib (2 * r - 1) :=
          Finset.sum_congr rfl fun r hr ↦ ih r (by simp only [Finset.mem_Icc] at hr; omega)
            (Finset.mem_Icc.mp hr).1
        rw [hs, sum_fib_two_mul_sub_one m, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
          show 2 * (m + 2) - 1 = 2 * m + 3 by omega, Nat.fib_add_two (n := 2 * m + 1),
          Nat.fib_add_two (n := 2 * m)]
        ring

private lemma sum_Icc_sub_one (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 2 (m + 1), f (k - 1) = ∑ r ∈ Finset.Icc 1 m, f r :=
  Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
    (fun k₁ h₁ k₂ h₂ h ↦ by simp only [Finset.mem_Icc] at h₁ h₂; omega)
    (fun r hr ↦ ⟨r + 1,
      Finset.mem_Icc.mpr ⟨by simp at hr; omega, by simp at hr; omega⟩, by omega⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_sub_rev (f : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 2 (m + 1), f (m + 2 - k) = ∑ r ∈ Finset.Icc 1 m, f r :=
  Finset.sum_bij (fun k _ ↦ m + 2 - k)
    (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
    (fun k₁ h₁ k₂ h₂ h ↦ by simp only [Finset.mem_Icc] at h₁ h₂; omega)
    (fun r hr ↦ ⟨m + 2 - r,
      Finset.mem_Icc.mpr ⟨by simp at hr; omega, by simp at hr; omega⟩, by simp at hr; omega⟩)
    (fun _ _ ↦ rfl)

private lemma exists_two_of_gt_one {v : List ℕ} (hv : IsCatalanWord v) (hne : v ≠ [])
    {j : ℕ} (hj : j < v.length) (hgt : 1 < v[j]'hj) :
    ∃ r, ∃ (hr : 0 < r ∧ r < v.length), v[r]'hr.2 = 2 := by
  have hv0 : v[0]'(List.length_pos_iff.mpr hne) = 1 := by
    simpa [List.head_eq_getElem] using hv.2 hne
  obtain ⟨r, hr, hvr⟩ : ∃ r, ∃ (hr : r < v.length), v[r]'hr = 2 := by
    by_cases h2 : v[j]'hj = 2
    · exact ⟨j, hj, h2⟩
    · obtain ⟨r, hrl, hwr⟩ :=
        exists_lt_eq_of_isCatalanWord hv hj (by omega) (by omega : 2 < v[j]'hj)
      exact ⟨r, Nat.lt_trans hrl hj, hwr⟩
  have hr0 : 0 < r := by
    by_contra hz; have h0 : r = 0 := by omega
    simp [h0] at hvr; omega
  exact ⟨r, ⟨hr0, hr⟩, hvr⟩

private lemma avoidsClassical3_212_split_iff {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l)
    {u v : List ℕ} (hul : u.length = k - 1) (huc : IsCatalanWord u)
    (hvl : v.length = l) (hvc : IsCatalanWord v) :
    AvoidsClassical3 2 1 2 ((1 :: u.map (· + 1)) ++ v) ↔
      AvoidsClassical3 2 1 2 u ∧ v = List.replicate l 1 := by
  have hplen : (1 :: u.map (· + 1)).length = k := by simp [hul]; omega
  constructor
  · intro hav; refine ⟨avoidsClassical3_map_add_one.mp (avoidsClassical3_tail
      (avoidsClassical3_sublist_left hav)), ?_⟩
    suffices hle1 : ∀ x ∈ v, x ≤ 1 from hvl ▸ eq_replicate_one_of_all_le_one hvc hle1
    intro x hx; by_contra hgt
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨r, ⟨hr0, hrlen⟩, hvr⟩ :=
      exists_two_of_gt_one hvc (List.ne_nil_of_length_pos (by omega)) hj (by omega)
    have hu0 : u[0]'(by omega) = 1 := by
      simpa [List.head_eq_getElem] using huc.2 (List.ne_nil_of_length_pos (by omega))
    have hv0 : v[0]'(by omega) = 1 := by
      simpa [List.head_eq_getElem] using hvc.2 (List.ne_nil_of_length_pos (by omega))
    have hwlen : ((1 :: u.map (· + 1)) ++ v).length = k + l := by
      rw [List.length_append, hplen, hvl]
    have hw1 : ((1 :: u.map (· + 1)) ++ v)[1]'(by omega) = 2 := by
      rw [List.getElem_append_left (by omega : 1 < (1 :: u.map (· + 1)).length)]; simp [hu0]
    have hwk : ((1 :: u.map (· + 1)) ++ v)[k]'(by omega) = 1 := by
      rw [List.getElem_append_right (by omega : (1 :: u.map (· + 1)).length ≤ k)]
      simp [hplen, hv0]
    have hwkr : ((1 :: u.map (· + 1)) ++ v)[k + r]'(by omega) = 2 := by
      rw [List.getElem_append_right (by omega : (1 :: u.map (· + 1)).length ≤ k + r)]
      simp [hplen, hvr]
    exact hav ⟨1, k, k + r, by omega, by omega, by omega, by rw [isTripleOrderIso_iff]; omega⟩
  · rintro ⟨hu, rfl⟩ ⟨a, b, c, hab, hbc, hc, hiso⟩
    have hwlen : ((1 :: u.map (· + 1)) ++ List.replicate l 1).length = k + l := by
      rw [List.length_append, hplen, List.length_replicate]
    have hwc_cat := isCatalanWord_append_catalan (isCatalanWord_cons_one_map_add_one huc)
      (mem_catalanWords_iff.mp (replicate_one_mem_catalanWords l)).2 (by simp)
    have hb : b < ((1 :: u.map (· + 1)) ++ List.replicate l 1).length := Nat.lt_trans hbc hc
    have hwb1 : 1 ≤ ((1 :: u.map (· + 1)) ++ List.replicate l 1)[b]'hb :=
      hwc_cat.1.1 _ (List.getElem_mem hb)
    have hbc_lt := hiso.2.2.2.2.1.mpr (by omega)
    have hc_lt : c < k := by
      by_contra hge
      have hwc1 : ((1 :: u.map (· + 1)) ++ List.replicate l 1)[c]'hc = 1 := by
        rw [List.getElem_append_right (by omega : (1 :: u.map (· + 1)).length ≤ c)]; simp [hplen]
      omega
    have ha0 : 0 < a := Nat.pos_of_ne_zero fun ha ↦ by
      subst ha
      have hwa1 : ((1 :: u.map (· + 1)) ++ List.replicate l 1)[0] = 1 := rfl
      have hba := hiso.2.1.mpr (by omega : 1 < 2); omega
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [List.getElem_append_left (by omega : a' + 1 < (1 :: u.map (· + 1)).length),
      List.getElem_append_left (by omega : b' + 1 < (1 :: u.map (· + 1)).length),
      List.getElem_append_left (by omega : c' + 1 < (1 :: u.map (· + 1)).length)] at hiso
    simp only [List.getElem_cons_succ, List.getElem_map, isTripleOrderIso_add_one] at hiso
    exact hu ⟨a', b', c', by omega, by omega, by omega, hiso⟩

/-- Explicit count `c_n(2-1-2) = Nat.fib (2 * n - 1)` for `1 ≤ n`. -/
theorem cClassical3_212_eq {n : ℕ} (hn : 1 ≤ n) :
    cClassical3 2 1 2 n = Nat.fib (2 * n - 1) := by
  refine fib_two_mul_sub_one_of_rec (by decide) (by decide) (fun m ↦ ?_) n hn
  have hs := card_catalanWords_filter_split (n := m) (Q := AvoidsClassical3 2 1 2)
    fun u _ hc ↦ avoidsClassical3_cons_one_of_first_gt (Or.inl (by omega)) hc
  have ht2 : ((catalanWords (m + 1)).filter
      (fun u ↦ AvoidsClassical3 2 1 2 (1 :: u.map (· + 1)))).card =
      cClassical3 2 1 2 (m + 1) := by
    rw [cClassical3_eq_card, catalanAvoidClassical3_eq_filter]; congr 1
    exact Finset.filter_congr fun u hu ↦
      avoidsClassical3_cons_one_map_add_one_of_first_gt (Or.inl (by omega))
        (mem_catalanWords_iff.mp hu).2
  have hterm : ∀ k ∈ Finset.Icc 2 (m + 1),
      (((catalanWords (k - 1)) ×ˢ (catalanWords (m + 2 - k))).filter
        (fun p ↦ AvoidsClassical3 2 1 2 ((1 :: p.1.map (· + 1)) ++ p.2))).card =
        cClassical3 2 1 2 (k - 1) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have heq : ((catalanWords (k - 1)) ×ˢ (catalanWords (m + 2 - k))).filter
          (fun p ↦ AvoidsClassical3 2 1 2 ((1 :: p.1.map (· + 1)) ++ p.2)) =
        ((catalanWords (k - 1)).filter (AvoidsClassical3 2 1 2)) ×ˢ
          {List.replicate (m + 2 - k) 1} := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hu, hv⟩, hav⟩ ↦
        let ⟨hau, hrv⟩ := (avoidsClassical3_212_split_iff hk.1 (by omega)
          (mem_catalanWords_iff.mp hu).1 (mem_catalanWords_iff.mp hu).2
          (mem_catalanWords_iff.mp hv).1 (mem_catalanWords_iff.mp hv).2).mp hav
        ⟨⟨hu, hau⟩, hrv⟩,
        fun ⟨⟨hu, hau⟩, hrv⟩ ↦ by
          subst hrv; have hrep := replicate_one_mem_catalanWords (m + 2 - k)
          exact ⟨⟨hu, hrep⟩, (avoidsClassical3_212_split_iff hk.1 (by omega)
            (mem_catalanWords_iff.mp hu).1 (mem_catalanWords_iff.mp hu).2
            (mem_catalanWords_iff.mp hrep).1 (mem_catalanWords_iff.mp hrep).2).mpr ⟨hau, rfl⟩⟩⟩
    rw [heq, Finset.card_product, Finset.card_singleton, mul_one, cClassical3_eq_card,
      catalanAvoidClassical3_eq_filter]
  have hc1 : ((catalanWords (m + 1)).filter (AvoidsClassical3 2 1 2)).card =
      cClassical3 2 1 2 (m + 1) := by
    rw [cClassical3_eq_card, catalanAvoidClassical3_eq_filter]
  rw [cClassical3_eq_card 2 1 2 (m + 2), catalanAvoidClassical3_eq_filter, hs, ht2, hc1,
    Finset.sum_congr rfl hterm, sum_Icc_sub_one, ← two_mul]

private lemma avoidsClassical3_231_split_iff {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l)
    {u v : List ℕ} (hul : u.length = k - 1) (huc : IsCatalanWord u)
    (hvl : v.length = l) (hvc : IsCatalanWord v) :
    AvoidsClassical3 2 3 1 ((1 :: u.map (· + 1)) ++ v) ↔
      u = List.replicate (k - 1) 1 ∧ AvoidsClassical3 2 3 1 v := by
  have hplen : (1 :: u.map (· + 1)).length = k := by simp [hul]; omega
  constructor
  · intro hav; refine ⟨?_, avoidsClassical3_sublist_right hav⟩
    suffices hle1 : ∀ x ∈ u, x ≤ 1 from hul ▸ eq_replicate_one_of_all_le_one huc hle1
    intro x hx; by_contra hgt
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have hu0 : u[0]'(by omega) = 1 := by
      simpa [List.head_eq_getElem] using huc.2 (List.ne_nil_of_length_pos (by omega))
    have hv0 : v[0]'(by omega) = 1 := by
      simpa [List.head_eq_getElem] using hvc.2 (List.ne_nil_of_length_pos (by omega))
    have hj0 : 0 < j := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; omega
    have hwlen : ((1 :: u.map (· + 1)) ++ v).length = k + l := by
      rw [List.length_append, hplen, hvl]
    have hw1 : ((1 :: u.map (· + 1)) ++ v)[1]'(by omega) = 2 := by
      rw [List.getElem_append_left (by omega : 1 < (1 :: u.map (· + 1)).length)]; simp [hu0]
    have hwj : ((1 :: u.map (· + 1)) ++ v)[j + 1]'(by omega) = u[j]'hj + 1 := by
      rw [List.getElem_append_left (by omega : j + 1 < (1 :: u.map (· + 1)).length)]; simp
    have hwk : ((1 :: u.map (· + 1)) ++ v)[k]'(by omega) = 1 := by
      rw [List.getElem_append_right (by omega : (1 :: u.map (· + 1)).length ≤ k)]
      simp [hplen, hv0]
    exact hav ⟨1, j + 1, k, by omega, by omega, by omega, by rw [isTripleOrderIso_iff]; omega⟩
  · rintro ⟨rfl, hv⟩
    set p := 1 :: (List.replicate (k - 1) 1).map (· + 1)
    rintro ⟨a, b, c, hab, hbc, hc, hiso⟩
    have hc_lt := hiso.2.2.2.1.mpr (by omega); have ha_lt := hiso.1.mpr (by omega)
    have hrep_len : p.length = k := by simp [p]; omega
    have hwlen : (p ++ v).length = k + l := by rw [List.length_append, hrep_len, hvl]
    have hwc_cat : IsCatalanWord (p ++ v) := isCatalanWord_append_catalan
      (isCatalanWord_cons_one_map_add_one
        (mem_catalanWords_iff.mp (replicate_one_mem_catalanWords (k - 1))).2) hvc (by simp [p])
    have ha0 : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; have hw0 : (p ++ v)[0] = 1 := rfl
      have hc1 := hwc_cat.1.1 _ (List.getElem_mem hc); omega
    have hkb : k ≤ b := by
      by_contra hlt
      have ha1 : (p ++ v)[a]'(by omega) = 2 := by
        rw [List.getElem_append_left (by omega : a < p.length)]
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩; simp [p]
      have hb1 : (p ++ v)[b]'(by omega) = 2 := by
        rw [List.getElem_append_left (by omega : b < p.length)]
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩; simp [p]
      omega
    by_cases hka : k ≤ a
    · rw [List.getElem_append_right (by omega : p.length ≤ a),
        List.getElem_append_right (by omega : p.length ≤ b),
        List.getElem_append_right (by omega : p.length ≤ c)] at hiso
      simp only [hrep_len] at hiso
      exact hv ⟨a - k, b - k, c - k, by omega, by omega, by omega, hiso⟩
    · have ha_eq : (p ++ v)[a]'(by omega) = 2 := by
        rw [List.getElem_append_left (by omega : a < p.length)]
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩; simp [p]
      have hb_eq : (p ++ v)[b]'(by omega) = v[b - k]'(by omega) := by
        rw [List.getElem_append_right (by omega : p.length ≤ b)]; congr 1; omega
      have hc_eq : (p ++ v)[c]'hc = v[c - k]'(by omega) := by
        rw [List.getElem_append_right (by omega : p.length ≤ c)]; congr 1; omega
      have hwb : 2 < v[b - k]'(by omega) := by rw [← hb_eq]; omega
      have h1 := hvc.1.1 _ (List.getElem_mem (by omega : c - k < v.length))
      have hwc' : v[c - k]'(by omega) = 1 := by rw [← hc_eq]; omega
      obtain ⟨r, hrb, hr2⟩ := exists_lt_eq_of_isCatalanWord hvc (by omega : b - k < v.length)
        (by omega) hwb
      exact hv ⟨r, b - k, c - k, hrb, by omega, by omega, by rw [isTripleOrderIso_iff]; omega⟩

/-- Explicit count `c_n(2-3-1) = Nat.fib (2 * n - 1)` for `1 ≤ n`. -/
theorem cClassical3_231_eq {n : ℕ} (hn : 1 ≤ n) :
    cClassical3 2 3 1 n = Nat.fib (2 * n - 1) := by
  refine fib_two_mul_sub_one_of_rec (by decide) (by decide) (fun m ↦ ?_) n hn
  have hs := card_catalanWords_filter_split (n := m) (Q := AvoidsClassical3 2 3 1)
    fun u _ hc ↦ avoidsClassical3_cons_one_of_first_gt (Or.inr (by omega)) hc
  have ht2 : ((catalanWords (m + 1)).filter
      (fun u ↦ AvoidsClassical3 2 3 1 (1 :: u.map (· + 1)))).card =
      cClassical3 2 3 1 (m + 1) := by
    rw [cClassical3_eq_card, catalanAvoidClassical3_eq_filter]; congr 1
    exact Finset.filter_congr fun u hu ↦
      avoidsClassical3_cons_one_map_add_one_of_first_gt (Or.inr (by omega))
        (mem_catalanWords_iff.mp hu).2
  have hterm : ∀ k ∈ Finset.Icc 2 (m + 1),
      (((catalanWords (k - 1)) ×ˢ (catalanWords (m + 2 - k))).filter
        (fun p ↦ AvoidsClassical3 2 3 1 ((1 :: p.1.map (· + 1)) ++ p.2))).card =
        cClassical3 2 3 1 (m + 2 - k) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    have heq : ((catalanWords (k - 1)) ×ˢ (catalanWords (m + 2 - k))).filter
          (fun p ↦ AvoidsClassical3 2 3 1 ((1 :: p.1.map (· + 1)) ++ p.2)) =
        {List.replicate (k - 1) 1} ×ˢ
          ((catalanWords (m + 2 - k)).filter (AvoidsClassical3 2 3 1)) := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
      exact ⟨fun ⟨⟨hu, hv⟩, hav⟩ ↦
        let ⟨hru, hav'⟩ := (avoidsClassical3_231_split_iff hk.1 (by omega)
          (mem_catalanWords_iff.mp hu).1 (mem_catalanWords_iff.mp hu).2
          (mem_catalanWords_iff.mp hv).1 (mem_catalanWords_iff.mp hv).2).mp hav
        ⟨hru, hv, hav'⟩,
        fun ⟨hru, hv, hav'⟩ ↦ by
          subst hru; have hrep := replicate_one_mem_catalanWords (k - 1)
          exact ⟨⟨hrep, hv⟩, (avoidsClassical3_231_split_iff hk.1 (by omega)
            (mem_catalanWords_iff.mp hrep).1 (mem_catalanWords_iff.mp hrep).2
            (mem_catalanWords_iff.mp hv).1 (mem_catalanWords_iff.mp hv).2).mpr ⟨rfl, hav'⟩⟩⟩
    rw [heq, Finset.card_product, Finset.card_singleton, one_mul, cClassical3_eq_card,
      catalanAvoidClassical3_eq_filter]
  have hc1 : ((catalanWords (m + 1)).filter (AvoidsClassical3 2 3 1)).card =
      cClassical3 2 3 1 (m + 1) := by
    rw [cClassical3_eq_card, catalanAvoidClassical3_eq_filter]
  rw [cClassical3_eq_card 2 3 1 (m + 2), catalanAvoidClassical3_eq_filter, hs, ht2, hc1,
    Finset.sum_congr rfl hterm, sum_Icc_sub_rev, ← two_mul]

private lemma avoidsClassical3_312_split_iff {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l)
    {u v : List ℕ} (hul : u.length = k - 1) (huc : IsCatalanWord u)
    (hvl : v.length = l) (hvc : IsCatalanWord v) :
    AvoidsClassical3 3 1 2 ((1 :: u.map (· + 1)) ++ v) ↔
      (u = List.replicate (k - 1) 1 ∧ AvoidsClassical3 3 1 2 v) ∨
        (AvoidsClassical3 3 1 2 u ∧ v = List.replicate l 1) := by
  have hplen : (1 :: u.map (· + 1)).length = k := by simp [hul]; omega
  constructor
  · intro hav
    have hu :=
      avoidsClassical3_map_add_one.mp (avoidsClassical3_tail (avoidsClassical3_sublist_left hav))
    have hv := avoidsClassical3_sublist_right hav
    by_cases hru : ∀ x ∈ u, x ≤ 1
    · exact Or.inl ⟨hul ▸ eq_replicate_one_of_all_le_one huc hru, hv⟩
    · refine Or.inr ⟨hu, ?_⟩
      suffices hrv : ∀ x ∈ v, x ≤ 1 from hvl ▸ eq_replicate_one_of_all_le_one hvc hrv
      intro y hy; by_contra hy1; push Not at hru
      obtain ⟨x, hx, hx2⟩ := hru
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hy
      obtain ⟨t, ⟨ht0, htl⟩, ht2⟩ :=
        exists_two_of_gt_one hvc (List.ne_nil_of_length_pos (by omega)) hr (by omega)
      have hv0 : v[0]'(by omega) = 1 := by
        simpa [List.head_eq_getElem] using hvc.2 (List.ne_nil_of_length_pos (by omega))
      have hwlen : ((1 :: u.map (· + 1)) ++ v).length = k + l := by
        rw [List.length_append, hplen, hvl]
      have hwj : ((1 :: u.map (· + 1)) ++ v)[j + 1]'(by omega) = u[j]'hj + 1 := by
        rw [List.getElem_append_left (by omega : j + 1 < (1 :: u.map (· + 1)).length)]; simp
      have hwk : ((1 :: u.map (· + 1)) ++ v)[k]'(by omega) = 1 := by
        rw [List.getElem_append_right (by omega : (1 :: u.map (· + 1)).length ≤ k)]
        simp [hplen, hv0]
      have hwkt : ((1 :: u.map (· + 1)) ++ v)[k + t]'(by omega) = 2 := by
        rw [List.getElem_append_right (by omega : (1 :: u.map (· + 1)).length ≤ k + t)]
        simp [hplen, ht2]
      exact hav ⟨j + 1, k, k + t, by omega, by omega, by omega,
        by rw [isTripleOrderIso_iff]; omega⟩
  · rintro (⟨rfl, hv⟩ | ⟨hu, rfl⟩) ⟨a, b, c, hab, hbc, hc, hiso⟩
    · have hrep_len : (1 :: (List.replicate (k - 1) 1).map (· + 1)).length = k := by simp; omega
      have hwlen : ((1 :: (List.replicate (k - 1) 1).map (· + 1)) ++ v).length = k + l := by
        rw [List.length_append, hrep_len, hvl]
      have hwc_cat : IsCatalanWord ((1 :: (List.replicate (k - 1) 1).map (· + 1)) ++ v) :=
        isCatalanWord_append_catalan (isCatalanWord_cons_one_map_add_one
          (mem_catalanWords_iff.mp (replicate_one_mem_catalanWords (k - 1))).2) hvc (by simp)
      have hb : b < ((1 :: (List.replicate (k - 1) 1).map (· + 1)) ++ v).length :=
        Nat.lt_trans hbc hc
      have hka : k ≤ a := by
        by_contra hlt
        have hwa : ((1 :: (List.replicate (k - 1) 1).map (· + 1)) ++ v)[a]'(by omega) ≤ 2 := by
          rw [List.getElem_append_left
            (by omega : a < (1 :: (List.replicate (k - 1) 1).map (· + 1)).length)]
          cases a with | zero => simp | succ a' => simp
        have hwb : 1 ≤ ((1 :: (List.replicate (k - 1) 1).map (· + 1)) ++ v)[b]'hb :=
          hwc_cat.1.1 _ (List.getElem_mem hb)
        have hbc' := hiso.2.2.2.2.1.mpr (by omega)
        have hca' := hiso.2.2.2.1.mpr (by omega)
        omega
      rw [List.getElem_append_right
          (by omega : (1 :: (List.replicate (k - 1) 1).map (· + 1)).length ≤ a),
        List.getElem_append_right
          (by omega : (1 :: (List.replicate (k - 1) 1).map (· + 1)).length ≤ b),
        List.getElem_append_right
          (by omega : (1 :: (List.replicate (k - 1) 1).map (· + 1)).length ≤ c)]
        at hiso
      simp only [hrep_len] at hiso
      exact hv ⟨a - k, b - k, c - k, by omega, by omega, by omega, hiso⟩
    · have hwlen : ((1 :: u.map (· + 1)) ++ List.replicate l 1).length = k + l := by
        rw [List.length_append, hplen, List.length_replicate]
      have hwc_cat := isCatalanWord_append_catalan (isCatalanWord_cons_one_map_add_one huc)
        (mem_catalanWords_iff.mp (replicate_one_mem_catalanWords l)).2 (by simp)
      have hb : b < ((1 :: u.map (· + 1)) ++ List.replicate l 1).length := Nat.lt_trans hbc hc
      have hwb : 1 ≤ ((1 :: u.map (· + 1)) ++ List.replicate l 1)[b]'hb :=
        hwc_cat.1.1 _ (List.getElem_mem hb)
      have hbc' := hiso.2.2.2.2.1.mpr (by omega)
      have hck : c < k := by
        by_contra hge
        have hwc1 : ((1 :: u.map (· + 1)) ++ List.replicate l 1)[c]'hc = 1 := by
          rw [List.getElem_append_right (by omega : (1 :: u.map (· + 1)).length ≤ c)]
          simp [hplen]
        omega
      have ha0 : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ by
        subst h0
        have hw0 : ((1 :: u.map (· + 1)) ++ List.replicate l 1)[0] = 1 := rfl
        have hba := hiso.2.1.mpr (by omega); omega
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      rw [List.getElem_append_left (by omega : a' + 1 < (1 :: u.map (· + 1)).length),
        List.getElem_append_left (by omega : b' + 1 < (1 :: u.map (· + 1)).length),
        List.getElem_append_left (by omega : c' + 1 < (1 :: u.map (· + 1)).length)] at hiso
      simp only [List.getElem_cons_succ, List.getElem_map, isTripleOrderIso_add_one] at hiso
      exact hu ⟨a', b', c', by omega, by omega, by omega, hiso⟩

private lemma two_mul_sum_three_pow :
    ∀ m : ℕ, 2 * ∑ r ∈ Finset.Icc 1 m, 3 ^ (r - 1) = 3 ^ m - 1
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, two_mul_sum_three_pow m,
      show m + 1 - 1 = m by omega]
    have hp : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ']; omega

/-- Exact doubled count `2 * c_n(3-1-2) = 3 ^ (n - 1) + 1` for `1 ≤ n`. -/
theorem two_mul_cClassical3_312_eq {n : ℕ} (hn : 1 ≤ n) :
    2 * cClassical3 3 1 2 n = 3 ^ (n - 1) + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have : cClassical3 3 1 2 1 = 1 := by decide
      simp [this]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hs := card_catalanWords_filter_split (n := m) (Q := AvoidsClassical3 3 1 2)
        fun u _ hc ↦ avoidsClassical3_cons_one_of_first_gt (Or.inl (by omega)) hc
      have ht2 : ((catalanWords (m + 1)).filter
          (fun u ↦ AvoidsClassical3 3 1 2 (1 :: u.map (· + 1)))).card =
          cClassical3 3 1 2 (m + 1) := by
        rw [cClassical3_eq_card, catalanAvoidClassical3_eq_filter]; congr 1
        exact Finset.filter_congr fun u hu ↦
          avoidsClassical3_cons_one_map_add_one_of_first_gt (Or.inl (by omega))
            (mem_catalanWords_iff.mp hu).2
      have hterm : ∀ k ∈ Finset.Icc 2 (m + 1),
          (((catalanWords (k - 1)) ×ˢ (catalanWords (m + 2 - k))).filter
            (fun p ↦ AvoidsClassical3 3 1 2 ((1 :: p.1.map (· + 1)) ++ p.2))).card + 1 =
            cClassical3 3 1 2 (m + 2 - k) + cClassical3 3 1 2 (k - 1) := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        let S₁ := ({List.replicate (k - 1) 1} : Finset (List ℕ)) ×ˢ
          ((catalanWords (m + 2 - k)).filter (AvoidsClassical3 3 1 2))
        let S₂ := ((catalanWords (k - 1)).filter (AvoidsClassical3 3 1 2)) ×ˢ
          ({List.replicate (m + 2 - k) 1} : Finset (List ℕ))
        have hu_eq : ((catalanWords (k - 1)) ×ˢ (catalanWords (m + 2 - k))).filter
            (fun p ↦ AvoidsClassical3 3 1 2 ((1 :: p.1.map (· + 1)) ++ p.2)) = S₁ ∪ S₂ := by
          ext ⟨u, v⟩
          simp only [S₁, S₂, Finset.mem_filter, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton]
          constructor
          · rintro ⟨⟨hu, hv⟩, hav⟩
            rcases (avoidsClassical3_312_split_iff hk.1 (by omega)
              (mem_catalanWords_iff.mp hu).1 (mem_catalanWords_iff.mp hu).2
              (mem_catalanWords_iff.mp hv).1 (mem_catalanWords_iff.mp hv).2).mp hav with
              ⟨rfl, hav'⟩ | ⟨hau', rfl⟩ <;> [exact Or.inl ⟨rfl, hv, hav'⟩;
                exact Or.inr ⟨⟨hu, hau'⟩, rfl⟩]
          · rintro (⟨rfl, hv, hav'⟩ | ⟨⟨hu, hau'⟩, rfl⟩)
            · have hrep := replicate_one_mem_catalanWords (k - 1)
              exact ⟨⟨hrep, hv⟩, (avoidsClassical3_312_split_iff hk.1 (by omega)
                (mem_catalanWords_iff.mp hrep).1 (mem_catalanWords_iff.mp hrep).2
                (mem_catalanWords_iff.mp hv).1 (mem_catalanWords_iff.mp hv).2).mpr
                (Or.inl ⟨rfl, hav'⟩)⟩
            · have hrep := replicate_one_mem_catalanWords (m + 2 - k)
              exact ⟨⟨hu, hrep⟩, (avoidsClassical3_312_split_iff hk.1 (by omega)
                (mem_catalanWords_iff.mp hu).1 (mem_catalanWords_iff.mp hu).2
                (mem_catalanWords_iff.mp hrep).1 (mem_catalanWords_iff.mp hrep).2).mpr
                (Or.inr ⟨hau', rfl⟩)⟩
        have hinter : S₁ ∩ S₂ = {(List.replicate (k - 1) 1, List.replicate (m + 2 - k) 1)} := by
          ext ⟨u, v⟩
          simp only [S₁, S₂, Finset.mem_inter, Finset.mem_product, Finset.mem_singleton,
            Finset.mem_filter, Prod.mk.injEq]
          exact ⟨fun ⟨⟨hu, _⟩, ⟨_, hv⟩⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ by
            rw [hu, hv]; exact ⟨⟨rfl, replicate_one_mem_catalanWords _,
              avoidsClassical3_replicate_one 3 1 2 _ (by decide)⟩,
              ⟨⟨replicate_one_mem_catalanWords _,
                avoidsClassical3_replicate_one 3 1 2 _ (by decide)⟩, rfl⟩⟩⟩
        have huc := Finset.card_union_add_card_inter S₁ S₂
        rw [← hu_eq, hinter, Finset.card_singleton] at huc
        simpa [S₁, S₂, Finset.card_product, cClassical3_eq_card,
          catalanAvoidClassical3_eq_filter] using huc
      have hcongr := Finset.sum_congr rfl hterm
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
        Finset.sum_add_distrib, sum_Icc_sub_rev, sum_Icc_sub_one, ← two_mul] at hcongr
      have h2s : 2 * ∑ r ∈ Finset.Icc 1 m, cClassical3 3 1 2 r =
          ∑ r ∈ Finset.Icc 1 m, (3 ^ (r - 1) + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_Icc] at hr; exact ih r (by omega) hr.1
      rw [h2s, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
        show m + 1 - 1 = m by omega] at hcongr
      have h3 := two_mul_sum_three_pow m
      have ih1 := ih (m + 1) (by omega) (by omega)
      have hc1 : ((catalanWords (m + 1)).filter (AvoidsClassical3 3 1 2)).card =
          cClassical3 3 1 2 (m + 1) := by
        rw [cClassical3_eq_card, catalanAvoidClassical3_eq_filter]
      have hc : cClassical3 3 1 2 (m + 2) = 2 * cClassical3 3 1 2 (m + 1) +
          ∑ k ∈ Finset.Icc 2 (m + 1),
            (((catalanWords (k - 1)) ×ˢ (catalanWords (m + 2 - k))).filter
              (fun p ↦ AvoidsClassical3 3 1 2 ((1 :: p.1.map (· + 1)) ++ p.2))).card := by
        rw [cClassical3_eq_card 3 1 2 (m + 2), catalanAvoidClassical3_eq_filter,
          hs, ht2, hc1, ← two_mul]
      have hpow1 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by omega)
      rw [hc, mul_add]
      rw [show m + 1 - 1 = m by omega] at ih1
      rw [show m + 2 - 1 = m + 1 by omega, pow_succ']; omega

/-- Explicit count `c_n(3-1-2) = (3 ^ (n - 1) + 1) / 2` for `1 ≤ n`. -/
theorem cClassical3_312_eq {n : ℕ} (hn : 1 ≤ n) :
    cClassical3 3 1 2 n = (3 ^ (n - 1) + 1) / 2 := by
  have h := two_mul_cClassical3_312_eq hn; omega

/-! ### Public vincular counting formulas and combined packages for types `(1, 2)` and `(2, 1)` -/

/-- For `1 ≤ n`, the number of Catalan words of length `n` avoiding `2-12` is `F_{2n - 1}`. -/
theorem c12_212_eq {n : ℕ} (hn : 1 ≤ n) : c12 2 1 2 n = Nat.fib (2 * n - 1) := by
  rw [c12_212_eq_cClassical3, cClassical3_212_eq hn]

/-- Exact doubled count `2 * c_n(3-12) = 3 ^ (n - 1) + 1` for `1 ≤ n`, witnessing that
`(3 ^ (n - 1) + 1) / 2` is an exact division without remainder. -/
theorem two_mul_c12_312_eq {n : ℕ} (hn : 1 ≤ n) : 2 * c12 3 1 2 n = 3 ^ (n - 1) + 1 := by
  rw [c12_312_eq_cClassical3, two_mul_cClassical3_312_eq hn]

/-- For `1 ≤ n`, the number of Catalan words of length `n` avoiding `3-12` is
`(3 ^ (n - 1) + 1) / 2`. -/
theorem c12_312_eq {n : ℕ} (hn : 1 ≤ n) : c12 3 1 2 n = (3 ^ (n - 1) + 1) / 2 := by
  rw [c12_312_eq_cClassical3, cClassical3_312_eq hn]

/-- For `1 ≤ n`, the number of Catalan words of length `n` avoiding `23-1` is `F_{2n - 1}`. -/
theorem c21_231_eq {n : ℕ} (hn : 1 ≤ n) : c21 2 3 1 n = Nat.fib (2 * n - 1) := by
  rw [c21_231_eq_cClassical3, cClassical3_231_eq hn]

/-- Combined explicit counting formulas for all five classical-equivalent vincular patterns of
type `(1, 2)` (`1-12`, `1-21`, `1-23`, `2-12`, `3-12`) on Catalan words of length `n ≥ 1`. -/
theorem prop_type12_classical_counts {n : ℕ} (hn : 1 ≤ n) :
    c12 1 1 2 n = 2 ^ (n - 1) ∧ c12 1 2 1 n = 2 ^ (n - 1) ∧ c12 1 2 3 n = 2 ^ (n - 1) ∧
    c12 2 1 2 n = Nat.fib (2 * n - 1) ∧ c12 3 1 2 n = (3 ^ (n - 1) + 1) / 2 :=
  ⟨c12_112_eq hn, c12_121_eq hn, c12_123_eq hn, c12_212_eq hn, c12_312_eq hn⟩

/-- Combined explicit counting formulas for all four classical-equivalent vincular patterns of
type `(2, 1)` (`12-1`, `12-3`, `12-2`, `23-1`) on Catalan words of length `n ≥ 1`. -/
theorem prop_type21_classical_counts {n : ℕ} (hn : 1 ≤ n) :
    c21 1 2 1 n = 2 ^ (n - 1) ∧ c21 1 2 3 n = 2 ^ (n - 1) ∧
    c21 1 2 2 n = Nat.choose n 2 + 1 ∧ c21 2 3 1 n = Nat.fib (2 * n - 1) :=
  ⟨c21_121_eq hn, c21_123_eq hn, c21_122_eq hn, c21_231_eq hn⟩

/-! ### Run-relocation bijection between `C_n(11-1)` and `C_n(1-11)` -/

/-- Collapses maximal runs of equal adjacent entries of `w : List ℕ` to single letters. -/
def collapseAdj : List ℕ → List ℕ
  | [] => []
  | [x] => [x]
  | x :: y :: xs => if x = y then collapseAdj (y :: xs) else x :: collapseAdj (y :: xs)

@[simp] theorem collapseAdj_nil : collapseAdj [] = [] := by rfl
@[simp] theorem collapseAdj_singleton (x : ℕ) : collapseAdj [x] = [x] := by rfl

theorem collapseAdj_cons_cons (x y : ℕ) (xs : List ℕ) :
    collapseAdj (x :: y :: xs) =
      if x = y then collapseAdj (y :: xs) else x :: collapseAdj (y :: xs) := by rfl

@[simp] theorem collapseAdj_cons_eq (x : ℕ) (xs : List ℕ) :
    collapseAdj (x :: x :: xs) = collapseAdj (x :: xs) := by simp [collapseAdj_cons_cons]

theorem collapseAdj_cons_ne {x y : ℕ} (hxy : x ≠ y) (xs : List ℕ) :
    collapseAdj (x :: y :: xs) = x :: collapseAdj (y :: xs) := by
  simp [collapseAdj_cons_cons, hxy]

private lemma exists_collapseAdj_cons (x : ℕ) (xs : List ℕ) :
    ∃ tl, collapseAdj (x :: xs) = x :: tl := by
  induction xs generalizing x with
  | nil => exact ⟨[], collapseAdj_singleton x⟩
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst hxy; simpa using ih x
    · exact ⟨collapseAdj (y :: ys), collapseAdj_cons_ne hxy ys⟩

private lemma mem_collapseAdj {w : List ℕ} {z : ℕ} : z ∈ collapseAdj w ↔ z ∈ w := by
  match w with
  | [] | [_] => simp
  | x :: y :: xs =>
    by_cases hxy : x = y
    · subst hxy; rw [collapseAdj_cons_eq, mem_collapseAdj (w := x :: xs)]; simp
    · rw [collapseAdj_cons_ne hxy, List.mem_cons, mem_collapseAdj (w := y :: xs)]; simp

private lemma collapseAdj_cons_of_not_mem {x : ℕ} {xs : List ℕ} (hx : x ∉ xs) :
    collapseAdj (x :: xs) = x :: collapseAdj xs := by
  cases xs with
  | nil => simp
  | cons y ys => exact collapseAdj_cons_ne (fun h ↦ hx (by simp [h])) ys

private lemma avoidsLevels_collapseAdj (w : List ℕ) : AvoidsLevels (collapseAdj w) := by
  match w with
  | [] | [_] => simp
  | x :: y :: xs =>
    have ih := avoidsLevels_collapseAdj (y :: xs)
    by_cases hxy : x = y
    · subst hxy; simpa using ih
    · obtain ⟨tl, htl⟩ := exists_collapseAdj_cons y xs
      rw [collapseAdj_cons_ne hxy, htl]; rw [htl] at ih
      exact avoidsLevels_cons_cons.mpr ⟨hxy, ih⟩

private lemma isStepWord_collapseAdj {w : List ℕ} (hw : IsStepWord w) :
    IsStepWord (collapseAdj w) := by
  match w with
  | [] => simp
  | [_] => simpa using hw
  | x :: y :: xs =>
    obtain ⟨hx1, hxy_le, htail⟩ := isStepWord_cons_cons.mp hw
    have ih := isStepWord_collapseAdj htail
    by_cases hxy : x = y
    · subst hxy; simpa using ih
    · obtain ⟨tl, htl⟩ := exists_collapseAdj_cons y xs
      rw [collapseAdj_cons_ne hxy, htl]; rw [htl] at ih
      exact isStepWord_cons_cons.mpr ⟨hx1, hxy_le, ih⟩

private lemma isCatalanWord_collapseAdj {w : List ℕ} (hw : IsCatalanWord w) :
    IsCatalanWord (collapseAdj w) := by
  cases w with
  | nil => simp
  | cons a ws =>
    obtain ⟨rfl, hs⟩ := isCatalanWord_cons_iff.mp hw
    obtain ⟨tl, htl⟩ := exists_collapseAdj_cons 1 ws
    have hs' := isStepWord_collapseAdj hs; rw [htl] at hs' ⊢
    exact isCatalanWord_cons_iff.mpr ⟨rfl, hs'⟩

/-- Finite set of letters appearing in at least one equal adjacent pair of `w : List ℕ`. -/
def adjDoubleSet : List ℕ → Finset ℕ
  | [] | [_] => ∅
  | x :: y :: xs =>
      if x = y then insert x (adjDoubleSet (y :: xs)) else adjDoubleSet (y :: xs)

@[simp] theorem adjDoubleSet_nil : adjDoubleSet [] = ∅ := by rfl
@[simp] theorem adjDoubleSet_singleton (x : ℕ) : adjDoubleSet [x] = ∅ := by rfl

theorem adjDoubleSet_cons_cons (x y : ℕ) (xs : List ℕ) :
    adjDoubleSet (x :: y :: xs) =
      if x = y then insert x (adjDoubleSet (y :: xs)) else adjDoubleSet (y :: xs) := by rfl

@[simp] theorem adjDoubleSet_cons_eq (x : ℕ) (xs : List ℕ) :
    adjDoubleSet (x :: x :: xs) = insert x (adjDoubleSet (x :: xs)) := by
  simp [adjDoubleSet_cons_cons]

theorem adjDoubleSet_cons_ne {x y : ℕ} (hxy : x ≠ y) (xs : List ℕ) :
    adjDoubleSet (x :: y :: xs) = adjDoubleSet (y :: xs) := by simp [adjDoubleSet_cons_cons, hxy]

private lemma adjDoubleSet_cons_of_not_mem {x : ℕ} {xs : List ℕ} (hx : x ∉ xs) :
    adjDoubleSet (x :: xs) = adjDoubleSet xs := by
  cases xs with
  | nil => simp
  | cons y ys => exact adjDoubleSet_cons_ne (fun h ↦ hx (by simp [h])) ys

private lemma mem_of_mem_adjDoubleSet {w : List ℕ} {z : ℕ} (hz : z ∈ adjDoubleSet w) : z ∈ w := by
  match w with
  | [] | [_] => simp at hz
  | x :: y :: xs =>
    by_cases hxy : x = y
    · subst hxy
      rcases Finset.mem_insert.mp (by simpa using hz) with rfl | hz'
      · simp
      · exact List.mem_cons_of_mem x (mem_of_mem_adjDoubleSet hz')
    · rw [adjDoubleSet_cons_ne hxy] at hz
      exact List.mem_cons_of_mem x (mem_of_mem_adjDoubleSet hz)

/-- Expands a word by doubling each letter `x ∈ S` at its final occurrence (`x ∉ xs`). -/
def expandLast (S : Finset ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x ∈ S ∧ x ∉ xs then x :: x :: expandLast S xs else x :: expandLast S xs

@[simp] theorem expandLast_nil (S : Finset ℕ) : expandLast S [] = [] := by rfl

theorem expandLast_cons (S : Finset ℕ) (x : ℕ) (xs : List ℕ) :
    expandLast S (x :: xs) =
      if x ∈ S ∧ x ∉ xs then x :: x :: expandLast S xs else x :: expandLast S xs := by rfl

private lemma exists_expandLast_cons (S : Finset ℕ) (x : ℕ) (xs : List ℕ) :
    ∃ tl, expandLast S (x :: xs) = x :: tl := by
  rw [expandLast_cons]; split_ifs <;> exact ⟨_, rfl⟩

private lemma mem_expandLast {S : Finset ℕ} {u : List ℕ} {z : ℕ} :
    z ∈ expandLast S u ↔ z ∈ u := by
  induction u with
  | nil => simp
  | cons x xs ih => rw [expandLast_cons]; split_ifs <;> simp [ih]

private lemma expandLast_congr {S T : Finset ℕ} {u : List ℕ}
    (h : ∀ z ∈ u, (z ∈ S ↔ z ∈ T)) : expandLast S u = expandLast T u := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    simp only [expandLast_cons, h x List.mem_cons_self,
      ih fun z hz ↦ h z (List.mem_cons_of_mem x hz)]

private lemma maxLetter_expandLast (S : Finset ℕ) (u : List ℕ) :
    maxLetter (expandLast S u) = maxLetter u := by
  induction u with
  | nil => simp
  | cons x xs ih => rw [expandLast_cons]; split_ifs <;> simp [ih]

private lemma getLast?_expandLast (S : Finset ℕ) (u : List ℕ) :
    (expandLast S u).getLast? = u.getLast? := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => rw [expandLast_cons]; split_ifs <;> simp
    | cons y ys =>
      obtain ⟨tl, htl⟩ := exists_expandLast_cons S y ys
      rw [expandLast_cons, htl]; rw [htl] at ih; split_ifs <;> simpa using ih

private lemma length_expandLast {S : Finset ℕ} {u : List ℕ} (hSu : ∀ z ∈ S, z ∈ u) :
    (expandLast S u).length = u.length + S.card := by
  induction u generalizing S with
  | nil =>
    have hS : S = ∅ := by
      ext z; simp only [Finset.notMem_empty, iff_false]
      exact fun hz ↦ List.not_mem_nil (hSu z hz)
    simp [hS]
  | cons x xs ih =>
    rw [expandLast_cons]
    by_cases hx_mem : x ∈ xs
    · have hcond : ¬ (x ∈ S ∧ x ∉ xs) := fun h ↦ h.2 hx_mem
      have hSu' : ∀ z ∈ S, z ∈ xs := fun z hz ↦ by
        rcases List.mem_cons.mp (hSu z hz) with rfl | h <;> [exact hx_mem; exact h]
      simp [hcond, ih hSu']; omega
    · by_cases hxS : x ∈ S
      · have hcong : expandLast S xs = expandLast (S.erase x) xs :=
          expandLast_congr fun z hz ↦ by have hzx : z ≠ x := fun h ↦ hx_mem (h ▸ hz); simp [hzx]
        have hSu' : ∀ z ∈ S.erase x, z ∈ xs := fun z hz ↦ by
          obtain ⟨hzx, hzS⟩ := Finset.mem_erase.mp hz
          exact (List.mem_cons.mp (hSu z hzS)).resolve_left hzx
        have hcard : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hxS
        simp [hxS, hx_mem, hcong, ih hSu']; omega
      · have hSu' : ∀ z ∈ S, z ∈ xs := fun z hz ↦
          (List.mem_cons.mp (hSu z hz)).resolve_left fun h ↦ hxS (h ▸ hz)
        simp [hxS, ih hSu']; omega

private lemma isStepWord_expandLast {S : Finset ℕ} {u : List ℕ} (hu : IsStepWord u) :
    IsStepWord (expandLast S u) := by
  match u with
  | [] => simp
  | [x] =>
    have hx1 := isStepWord_singleton.mp hu; rw [expandLast_cons]; split_ifs
    · simp only [expandLast_nil]
      exact isStepWord_cons_cons.mpr ⟨hx1, by omega, by simpa using hx1⟩
    · simpa using hx1
  | x :: y :: ys =>
    obtain ⟨hx1, hxy, htail⟩ := isStepWord_cons_cons.mp hu
    obtain ⟨tl, htl⟩ := exists_expandLast_cons S y ys
    have ih := isStepWord_expandLast (S := S) htail; rw [htl] at ih; rw [expandLast_cons, htl]
    split_ifs
    · exact isStepWord_cons_cons.mpr ⟨hx1, by omega, isStepWord_cons_cons.mpr ⟨hx1, hxy, ih⟩⟩
    · exact isStepWord_cons_cons.mpr ⟨hx1, hxy, ih⟩

private lemma isCatalanWord_expandLast {S : Finset ℕ} {u : List ℕ} (hu : IsCatalanWord u) :
    IsCatalanWord (expandLast S u) := by
  cases u with
  | nil => simp
  | cons a us =>
    obtain ⟨rfl, hs⟩ := isCatalanWord_cons_iff.mp hu
    obtain ⟨tl, htl⟩ := exists_expandLast_cons S 1 us
    have hs' := isStepWord_expandLast (S := S) hs; rw [htl] at hs' ⊢
    exact isCatalanWord_cons_iff.mpr ⟨rfl, hs'⟩

private lemma collapseAdj_expandLast (S : Finset ℕ) {u : List ℕ} (hu : AvoidsLevels u) :
    collapseAdj (expandLast S u) = u := by
  match u with
  | [] => simp
  | [x] => rw [expandLast_cons]; split_ifs <;> simp
  | x :: y :: ys =>
    obtain ⟨hxy, htail⟩ := avoidsLevels_cons_cons.mp hu
    obtain ⟨tl, htl⟩ := exists_expandLast_cons S y ys
    have ih := collapseAdj_expandLast S htail; rw [htl] at ih; rw [expandLast_cons, htl]
    split_ifs <;> simp [collapseAdj_cons_ne hxy, ih]

private lemma mem_adjDoubleSet_expandLast {S : Finset ℕ} {u : List ℕ} (hu : AvoidsLevels u)
    {z : ℕ} : z ∈ adjDoubleSet (expandLast S u) ↔ z ∈ S ∧ z ∈ u := by
  match u with
  | [] => simp
  | [x] =>
    rw [expandLast_cons]; split_ifs with h
    · simp only [expandLast_nil, adjDoubleSet_cons_eq, adjDoubleSet_singleton,
        Finset.mem_insert, Finset.notMem_empty, or_false, List.mem_singleton]
      exact ⟨by rintro rfl; exact ⟨h.1, rfl⟩, fun ⟨_, hzx⟩ ↦ hzx⟩
    · simp only [List.not_mem_nil, not_false_eq_true, and_true] at h
      simp only [expandLast_nil, adjDoubleSet_singleton, Finset.notMem_empty,
        List.mem_singleton, false_iff, not_and]
      rintro hzS rfl; exact h hzS
  | x :: y :: ys =>
    obtain ⟨hxy, htail⟩ := avoidsLevels_cons_cons.mp hu
    obtain ⟨tl, htl⟩ := exists_expandLast_cons S y ys
    have ih := mem_adjDoubleSet_expandLast (S := S) htail (z := z)
    rw [htl] at ih; rw [expandLast_cons, htl]
    split_ifs with h
    · rw [adjDoubleSet_cons_eq, adjDoubleSet_cons_ne hxy, Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨hzS, hzy⟩)
        · exact ⟨h.1, List.mem_cons_self⟩
        · exact ⟨hzS, List.mem_cons_of_mem x hzy⟩
      · rintro ⟨hzS, hzu⟩
        rcases List.mem_cons.mp hzu with rfl | hzy <;> [exact Or.inl rfl; exact Or.inr ⟨hzS, hzy⟩]
    · rw [adjDoubleSet_cons_ne hxy, ih]
      refine ⟨fun ⟨hzS, hzy⟩ ↦ ⟨hzS, List.mem_cons_of_mem x hzy⟩, fun ⟨hzS, hzu⟩ ↦ ?_⟩
      rcases List.mem_cons.mp hzu with rfl | hzy
      · exact ⟨hzS, by by_contra hn; exact h ⟨hzS, hn⟩⟩
      · exact ⟨hzS, hzy⟩

private lemma adjDoubleSet_expandLast {S : Finset ℕ} {u : List ℕ} (hu : AvoidsLevels u)
    (hSu : ∀ z ∈ S, z ∈ u) : adjDoubleSet (expandLast S u) = S := by
  ext z; rw [mem_adjDoubleSet_expandLast hu]; exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, hSu z hz⟩⟩

private lemma isTripleOrderIso_111_iff {a b c : ℕ} :
    IsTripleOrderIso a b c 1 1 1 ↔ a = b ∧ b = c := by rw [isTripleOrderIso_iff]; omega

private lemma avoidsVincular21_111_cons_eq {x : ℕ} {xs : List ℕ} :
    AvoidsVincular21 1 1 1 (x :: x :: xs) ↔ x ∉ xs ∧ AvoidsVincular21 1 1 1 xs := by
  refine ⟨fun h ↦ ⟨fun hx ↦ ?_, fun ⟨i, k, hik, hk, hiso⟩ ↦ ?_⟩,
    fun ⟨hx, hxs⟩ ⟨i, k, hik, hk, hiso⟩ ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact h ⟨0, j + 2, by omega, by simp; omega, by simp [isTripleOrderIso_111_iff]⟩
  · exact h ⟨i + 2, k + 2, by omega, by simp; omega, by simpa using hiso⟩
  · obtain ⟨hab, hbc⟩ := isTripleOrderIso_111_iff.mp hiso
    rcases i with _ | _ | i'
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      have hk' : k' < xs.length := by simpa using hk
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hab hbc
      exact hx (hbc ▸ List.getElem_mem hk')
    · have h0 : 0 < xs.length := by simp only [List.length_cons] at hk; omega
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hab
      exact hx (hab ▸ List.getElem_mem h0)
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      exact hxs ⟨i', k', by omega, by simpa using hk, by simpa using hiso⟩

private lemma avoidsVincular21_111_cons_ne {x y : ℕ} (hxy : x ≠ y) {xs : List ℕ} :
    AvoidsVincular21 1 1 1 (x :: y :: xs) ↔ AvoidsVincular21 1 1 1 (y :: xs) := by
  refine ⟨fun h ⟨i, k, hik, hk, hiso⟩ ↦
      h ⟨i + 1, k + 1, by omega, by simpa using hk, by simpa using hiso⟩,
    fun h ⟨i, k, hik, hk, hiso⟩ ↦ ?_⟩
  rcases i with _ | i'
  · exact hxy (by simpa using (isTripleOrderIso_111_iff.mp hiso).1)
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact h ⟨i', k', by omega, by simpa using hk, by simpa using hiso⟩

private lemma avoidsVincular21_111_expandLast {S : Finset ℕ} {u : List ℕ} (hu : AvoidsLevels u) :
    AvoidsVincular21 1 1 1 (expandLast S u) := by
  match u with
  | [] => simp only [expandLast_nil]; rintro ⟨_, _, _, hk, _⟩; simp at hk
  | [x] => rw [expandLast_cons]; split_ifs <;> (rintro ⟨_, _, _, hk, _⟩; simp at hk; omega)
  | x :: y :: ys =>
    obtain ⟨hxy, htail⟩ := avoidsLevels_cons_cons.mp hu
    obtain ⟨tl, htl⟩ := exists_expandLast_cons S y ys
    have ih := avoidsVincular21_111_expandLast (S := S) htail
    rw [expandLast_cons]; split_ifs with h
    · exact avoidsVincular21_111_cons_eq.mpr ⟨by rw [mem_expandLast]; exact h.2, ih⟩
    · rw [htl] at ih ⊢; exact (avoidsVincular21_111_cons_ne hxy).mpr ih

private lemma expandLast_adjDoubleSet_collapseAdj {w : List ℕ} (hw : AvoidsVincular21 1 1 1 w) :
    expandLast (adjDoubleSet w) (collapseAdj w) = w := by
  match w with
  | [] => simp
  | [x] => simp [expandLast_cons]
  | x :: y :: xs =>
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨hx_not_mem, hxs⟩ := avoidsVincular21_111_cons_eq.mp hw
      have hcol : collapseAdj (x :: x :: xs) = x :: collapseAdj xs := by
        rw [collapseAdj_cons_eq, collapseAdj_cons_of_not_mem hx_not_mem]
      have hadj : adjDoubleSet (x :: x :: xs) = insert x (adjDoubleSet xs) := by
        rw [adjDoubleSet_cons_eq, adjDoubleSet_cons_of_not_mem hx_not_mem]
      have hx_col : x ∉ collapseAdj xs := by rwa [mem_collapseAdj]
      have hcong : expandLast (insert x (adjDoubleSet xs)) (collapseAdj xs) =
          expandLast (adjDoubleSet xs) (collapseAdj xs) :=
        expandLast_congr fun z hz ↦ by have hzx : z ≠ x := fun h ↦ hx_col (h ▸ hz); simp [hzx]
      rw [hcol, hadj, expandLast_cons]
      simp [hx_col, hcong, expandLast_adjDoubleSet_collapseAdj hxs]
    · have hyxs := (avoidsVincular21_111_cons_ne hxy).mp hw
      have hcond : ¬ (x ∈ adjDoubleSet (y :: xs) ∧ x ∉ collapseAdj (y :: xs)) := fun ⟨h1, h2⟩ ↦
        h2 (mem_collapseAdj.mpr (mem_of_mem_adjDoubleSet h1))
      rw [collapseAdj_cons_ne hxy, adjDoubleSet_cons_ne hxy, expandLast_cons]
      simp [hcond, expandLast_adjDoubleSet_collapseAdj hyxs]

/-- Expands a word from left to right, doubling each letter `x ∈ S` at its first occurrence
outside `seen`. -/
def expandFirstAux (S seen : Finset ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs =>
      if x ∈ S ∧ x ∉ seen then x :: x :: expandFirstAux S (insert x seen) xs
      else x :: expandFirstAux S (insert x seen) xs

@[simp] theorem expandFirstAux_nil (S seen : Finset ℕ) : expandFirstAux S seen [] = [] := by rfl

theorem expandFirstAux_cons (S seen : Finset ℕ) (x : ℕ) (xs : List ℕ) :
    expandFirstAux S seen (x :: xs) =
      if x ∈ S ∧ x ∉ seen then x :: x :: expandFirstAux S (insert x seen) xs
      else x :: expandFirstAux S (insert x seen) xs := by rfl

private lemma exists_expandFirstAux_cons (S seen : Finset ℕ) (x : ℕ) (xs : List ℕ) :
    ∃ tl, expandFirstAux S seen (x :: xs) = x :: tl := by
  rw [expandFirstAux_cons]; split_ifs <;> exact ⟨_, rfl⟩

private lemma expandFirstAux_congr {S T seen : Finset ℕ} {u : List ℕ}
    (h : ∀ z, z ∉ seen → (z ∈ S ↔ z ∈ T)) :
    expandFirstAux S seen u = expandFirstAux T seen u := by
  induction u generalizing seen with
  | nil => simp
  | cons x xs ih =>
    have hcond : (x ∈ S ∧ x ∉ seen) ↔ (x ∈ T ∧ x ∉ seen) :=
      ⟨fun ⟨hxS, hxs⟩ ↦ ⟨(h x hxs).mp hxS, hxs⟩, fun ⟨hxT, hxs⟩ ↦ ⟨(h x hxs).mpr hxT, hxs⟩⟩
    simp only [expandFirstAux_cons, hcond,
      ih fun z hzs ↦ h z fun hm ↦ hzs (Finset.mem_insert_of_mem hm)]

private lemma maxLetter_expandFirstAux (S seen : Finset ℕ) (u : List ℕ) :
    maxLetter (expandFirstAux S seen u) = maxLetter u := by
  induction u generalizing seen with
  | nil => simp
  | cons x xs ih => rw [expandFirstAux_cons]; split_ifs <;> simp [ih]

private lemma getLast?_expandFirstAux (S seen : Finset ℕ) (u : List ℕ) :
    (expandFirstAux S seen u).getLast? = u.getLast? := by
  induction u generalizing seen with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => rw [expandFirstAux_cons]; split_ifs <;> simp
    | cons y ys =>
      obtain ⟨tl, htl⟩ := exists_expandFirstAux_cons S (insert x seen) y ys
      have ih' := ih (insert x seen)
      rw [expandFirstAux_cons, htl]; rw [htl] at ih'; split_ifs <;> simpa using ih'

private lemma length_expandFirstAux {S seen : Finset ℕ} {u : List ℕ}
    (hSu : ∀ z ∈ S, z ∉ seen → z ∈ u) :
    (expandFirstAux S seen u).length = u.length + (S \ seen).card := by
  induction u generalizing seen with
  | nil =>
    have hS : S \ seen = ∅ := by
      ext z; simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
      exact fun hzS hzs ↦ List.not_mem_nil (hSu z hzS hzs)
    simp [hS]
  | cons x xs ih =>
    have hSu' : ∀ z ∈ S, z ∉ insert x seen → z ∈ xs := fun z hzS hzins ↦ by
      simp only [Finset.mem_insert, not_or] at hzins
      exact (List.mem_cons.mp (hSu z hzS hzins.2)).resolve_left hzins.1
    rw [expandFirstAux_cons]
    split_ifs with hx
    · have hsdiff : S \ insert x seen = (S \ seen).erase x := by ext z; simp [and_left_comm]
      have hcard := Finset.card_erase_add_one (Finset.mem_sdiff.mpr hx)
      simp only [List.length_cons, ih hSu', hsdiff]; omega
    · have hsdiff : S \ insert x seen = S \ seen := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun ⟨hzS, _, hzs⟩ ↦ ⟨hzS, hzs⟩,
          fun ⟨hzS, hzs⟩ ↦ ⟨hzS, by rintro rfl; exact hx ⟨hzS, hzs⟩, hzs⟩⟩
      simp only [List.length_cons, ih hSu', hsdiff]; omega

private lemma isStepWord_expandFirstAux {S seen : Finset ℕ} {u : List ℕ} (hu : IsStepWord u) :
    IsStepWord (expandFirstAux S seen u) := by
  match u with
  | [] => simp
  | [x] =>
    have hx1 := isStepWord_singleton.mp hu; rw [expandFirstAux_cons]; split_ifs
    · simp only [expandFirstAux_nil]
      exact isStepWord_cons_cons.mpr ⟨hx1, by omega, by simpa using hx1⟩
    · simpa using hx1
  | x :: y :: ys =>
    obtain ⟨hx1, hxy, htail⟩ := isStepWord_cons_cons.mp hu
    obtain ⟨tl, htl⟩ := exists_expandFirstAux_cons S (insert x seen) y ys
    have ih := isStepWord_expandFirstAux (S := S) (seen := insert x seen) htail
    rw [htl] at ih; rw [expandFirstAux_cons, htl]; split_ifs
    · exact isStepWord_cons_cons.mpr ⟨hx1, by omega, isStepWord_cons_cons.mpr ⟨hx1, hxy, ih⟩⟩
    · exact isStepWord_cons_cons.mpr ⟨hx1, hxy, ih⟩

private lemma isCatalanWord_expandFirstAux {S seen : Finset ℕ} {u : List ℕ}
    (hu : IsCatalanWord u) : IsCatalanWord (expandFirstAux S seen u) := by
  cases u with
  | nil => simp
  | cons a us =>
    obtain ⟨rfl, hs⟩ := isCatalanWord_cons_iff.mp hu
    have hs' := isStepWord_expandFirstAux (S := S) (seen := seen) hs
    obtain ⟨tl, htl⟩ := exists_expandFirstAux_cons S seen 1 us
    rw [htl] at hs' ⊢; exact isCatalanWord_cons_iff.mpr ⟨rfl, hs'⟩

private lemma collapseAdj_expandFirstAux (S seen : Finset ℕ) {u : List ℕ} (hu : AvoidsLevels u) :
    collapseAdj (expandFirstAux S seen u) = u := by
  match u with
  | [] => simp
  | [x] => rw [expandFirstAux_cons]; split_ifs <;> simp
  | x :: y :: ys =>
    obtain ⟨hxy, htail⟩ := avoidsLevels_cons_cons.mp hu
    obtain ⟨tl, htl⟩ := exists_expandFirstAux_cons S (insert x seen) y ys
    have ih := collapseAdj_expandFirstAux S (insert x seen) htail
    rw [htl] at ih; rw [expandFirstAux_cons, htl]
    split_ifs <;> simp [collapseAdj_cons_ne hxy, ih]

private lemma mem_adjDoubleSet_expandFirstAux {S seen : Finset ℕ} {u : List ℕ}
    (hu : AvoidsLevels u) {z : ℕ} :
    z ∈ adjDoubleSet (expandFirstAux S seen u) ↔ z ∈ S ∧ z ∉ seen ∧ z ∈ u := by
  match u with
  | [] => simp
  | [x] =>
    rw [expandFirstAux_cons]; split_ifs with h
    · simp only [expandFirstAux_nil, adjDoubleSet_cons_eq, adjDoubleSet_singleton,
        Finset.mem_insert, Finset.notMem_empty, or_false, List.mem_singleton]
      exact ⟨by rintro rfl; exact ⟨h.1, h.2, rfl⟩, fun ⟨_, _, hzx⟩ ↦ hzx⟩
    · simp only [expandFirstAux_nil, adjDoubleSet_singleton, Finset.notMem_empty,
        List.mem_singleton, false_iff, not_and]
      rintro hzS hzs rfl; exact h ⟨hzS, hzs⟩
  | x :: y :: ys =>
    obtain ⟨hxy, htail⟩ := avoidsLevels_cons_cons.mp hu
    obtain ⟨tl, htl⟩ := exists_expandFirstAux_cons S (insert x seen) y ys
    have ih := mem_adjDoubleSet_expandFirstAux (S := S) (seen := insert x seen) htail (z := z)
    rw [htl] at ih; rw [expandFirstAux_cons, htl]
    split_ifs with h
    · rw [adjDoubleSet_cons_eq, adjDoubleSet_cons_ne hxy, Finset.mem_insert, ih,
        Finset.mem_insert, not_or]
      constructor
      · rintro (rfl | ⟨hzS, ⟨_, hzs⟩, hzy⟩)
        · exact ⟨h.1, h.2, List.mem_cons_self⟩
        · exact ⟨hzS, hzs, List.mem_cons_of_mem x hzy⟩
      · rintro ⟨hzS, hzs, hzu⟩
        by_cases hzx : z = x
        · exact Or.inl hzx
        · exact Or.inr ⟨hzS, ⟨hzx, hzs⟩, (List.mem_cons.mp hzu).resolve_left hzx⟩
    · rw [adjDoubleSet_cons_ne hxy, ih, Finset.mem_insert, not_or]
      refine ⟨fun ⟨hzS, ⟨_, hzs⟩, hzy⟩ ↦ ⟨hzS, hzs, List.mem_cons_of_mem x hzy⟩,
        fun ⟨hzS, hzs, hzu⟩ ↦ ?_⟩
      have hzx : z ≠ x := by rintro rfl; exact h ⟨hzS, hzs⟩
      exact ⟨hzS, ⟨hzx, hzs⟩, (List.mem_cons.mp hzu).resolve_left hzx⟩

private lemma adjDoubleSet_expandFirstAux_empty {S : Finset ℕ} {u : List ℕ} (hu : AvoidsLevels u)
    (hSu : ∀ z ∈ S, z ∈ u) : adjDoubleSet (expandFirstAux S ∅ u) = S := by
  ext z; rw [mem_adjDoubleSet_expandFirstAux hu]
  simp only [Finset.notMem_empty, not_false_eq_true, true_and]
  exact ⟨fun h ↦ h.1, fun hz ↦ ⟨hz, hSu z hz⟩⟩

private def AvoidsSeenPair (seen : Finset ℕ) : List ℕ → Prop
  | [] | [_] => True
  | x :: y :: xs => (x = y → x ∉ seen) ∧ AvoidsSeenPair (insert x seen) (y :: xs)

private lemma avoidsSeenPair_iff {seen : Finset ℕ} {w : List ℕ} :
    AvoidsSeenPair seen w ↔
      (∀ j : ℕ, (hj : j + 1 < w.length) →
        w[j]'(Nat.lt_of_succ_lt hj) = w[j + 1]'hj → w[j]'(Nat.lt_of_succ_lt hj) ∉ seen) ∧
      AvoidsVincular12 1 1 1 w := by
  match w with
  | [] | [_] =>
    simp only [AvoidsSeenPair, true_iff]
    exact ⟨fun _ hj ↦ by simp at hj, fun ⟨_, _, _, hj, _⟩ ↦ by simp at hj⟩
  | x :: y :: xs =>
    simp only [AvoidsSeenPair, avoidsSeenPair_iff (seen := insert x seen) (w := y :: xs)]
    constructor
    · rintro ⟨hxy_seen, hpair, hav⟩
      refine ⟨fun j hj heq ↦ ?_, fun ⟨i, j, hij, hj, hiso⟩ ↦ ?_⟩
      · cases j with
        | zero => exact hxy_seen (by simpa using heq)
        | succ j' =>
          have hm := hpair j' (by simpa using hj) (by simpa using heq)
          exact fun h ↦ hm (Finset.mem_insert_of_mem h)
      · obtain ⟨hij_eq, hjj1_eq⟩ := isTripleOrderIso_111_iff.mp hiso
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hj' : j' + 1 < (y :: xs).length := by simpa using hj
        cases i with
        | zero =>
          have hm := hpair j' hj' (by simpa using hjj1_eq)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hij_eq
          exact hm (hij_eq ▸ Finset.mem_insert_self x seen)
        | succ i' => exact hav ⟨i', j', by omega, hj', by simpa using hiso⟩
    · rintro ⟨hpair, hav⟩
      refine ⟨fun hxy ↦ hpair 0 (by simp) (by simpa using hxy), fun j' hj' heq ↦ ?_,
        fun ⟨i', j', hij', hj', hiso⟩ ↦
          hav ⟨i' + 1, j' + 1, by omega, by simpa using hj', by simpa using hiso⟩⟩
      rw [Finset.mem_insert, not_or]
      refine ⟨fun hzx ↦ hav ⟨0, j' + 1, by omega, by simpa using hj', ?_⟩,
        hpair (j' + 1) (by simpa using hj') (by simpa using heq)⟩
      rw [isTripleOrderIso_111_iff]
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      exact ⟨hzx.symm, heq⟩

private lemma avoidsVincular12_111_iff_avoidsSeenPair_empty {w : List ℕ} :
    AvoidsVincular12 1 1 1 w ↔ AvoidsSeenPair ∅ w := by rw [avoidsSeenPair_iff]; simp

private lemma not_mem_seen_of_mem_adjDoubleSet {seen : Finset ℕ} {w : List ℕ}
    (hw : AvoidsSeenPair seen w) {z : ℕ} (hz : z ∈ adjDoubleSet w) : z ∉ seen := by
  match w with
  | [] | [_] => simp at hz
  | x :: y :: xs =>
    obtain ⟨hxy_seen, htail⟩ := hw
    by_cases hxy : x = y
    · subst hxy
      rcases Finset.mem_insert.mp (by simpa using hz) with rfl | hz'
      · exact hxy_seen rfl
      · exact fun h ↦ not_mem_seen_of_mem_adjDoubleSet htail hz' (Finset.mem_insert_of_mem h)
    · rw [adjDoubleSet_cons_ne hxy] at hz
      exact fun h ↦ not_mem_seen_of_mem_adjDoubleSet htail hz (Finset.mem_insert_of_mem h)

private lemma avoidsSeenPair_expandFirstAux (S seen : Finset ℕ) {u : List ℕ}
    (hu : AvoidsLevels u) : AvoidsSeenPair seen (expandFirstAux S seen u) := by
  match u with
  | [] => trivial
  | [x] => rw [expandFirstAux_cons]; split_ifs with h <;> [exact ⟨fun _ ↦ h.2, trivial⟩; trivial]
  | x :: y :: ys =>
    obtain ⟨hxy, htail⟩ := avoidsLevels_cons_cons.mp hu
    obtain ⟨tl, htl⟩ := exists_expandFirstAux_cons S (insert x seen) y ys
    have ih := avoidsSeenPair_expandFirstAux S (insert x seen) htail
    rw [htl] at ih; rw [expandFirstAux_cons, htl]; split_ifs with h
    · exact ⟨fun _ ↦ h.2, fun h' ↦ (hxy h').elim, by simpa [Finset.insert_idem] using ih⟩
    · exact ⟨fun h' ↦ (hxy h').elim, ih⟩

private lemma avoidsVincular12_111_expandFirstAux (S : Finset ℕ) {u : List ℕ}
    (hu : AvoidsLevels u) : AvoidsVincular12 1 1 1 (expandFirstAux S ∅ u) :=
  avoidsVincular12_111_iff_avoidsSeenPair_empty.mpr (avoidsSeenPair_expandFirstAux S ∅ hu)

private lemma expandFirstAux_adjDoubleSet_collapseAdj {seen : Finset ℕ} {w : List ℕ}
    (hw : AvoidsSeenPair seen w) :
    expandFirstAux (adjDoubleSet w) seen (collapseAdj w) = w := by
  match w with
  | [] => rfl
  | [x] => simp [expandFirstAux_cons]
  | x :: y :: xs =>
    obtain ⟨hxy_seen, hnext⟩ := hw
    by_cases hxy : x = y
    · subst hxy
      have hx_not_seen := hxy_seen rfl
      cases xs with
      | nil => simp [expandFirstAux_cons, hx_not_seen]
      | cons z zs =>
        obtain ⟨hxz_seen, hzs⟩ := hnext
        have hxz : x ≠ z := fun h ↦ hxz_seen h (Finset.mem_insert_self x seen)
        simp only [Finset.insert_idem] at hzs
        have hcol : collapseAdj (x :: x :: z :: zs) = x :: collapseAdj (z :: zs) := by
          rw [collapseAdj_cons_eq, collapseAdj_cons_ne hxz]
        have hadj : adjDoubleSet (x :: x :: z :: zs) = insert x (adjDoubleSet (z :: zs)) := by
          rw [adjDoubleSet_cons_eq, adjDoubleSet_cons_ne hxz]
        have hcong := expandFirstAux_congr (S := insert x (adjDoubleSet (z :: zs)))
          (T := adjDoubleSet (z :: zs)) (seen := insert x seen) (u := collapseAdj (z :: zs))
          fun v hv ↦ by
            have hvx : v ≠ x := fun h ↦ hv (h ▸ Finset.mem_insert_self x seen); simp [hvx]
        rw [hcol, hadj, expandFirstAux_cons]
        simp [hx_not_seen, hcong, expandFirstAux_adjDoubleSet_collapseAdj hzs]
    · have hx_not_adj : x ∉ adjDoubleSet (y :: xs) := fun hx_adj ↦
        not_mem_seen_of_mem_adjDoubleSet hnext hx_adj (Finset.mem_insert_self x seen)
      rw [collapseAdj_cons_ne hxy, adjDoubleSet_cons_ne hxy, expandFirstAux_cons]
      simp [hx_not_adj, expandFirstAux_adjDoubleSet_collapseAdj hnext]

/-- Explicit run-relocation bijection `C_n(11-1) ≃ C_n(1-11)` sending `π` to
`expandFirstAux (adjDoubleSet π) ∅ (collapseAdj π)` with inverse
`π' ↦ expandLast (adjDoubleSet π') (collapseAdj π')`. -/
def catalanAvoid21_111_equiv_catalanAvoid12_111 (n : ℕ) :
    catalanAvoid21 1 1 1 n ≃ catalanAvoid12 1 1 1 n where
  toFun w :=
    let u := collapseAdj w.1; let S := adjDoubleSet w.1
    ⟨expandFirstAux S ∅ u, by
      obtain ⟨hlen, hcat, hav⟩ := mem_catalanAvoid21_iff.mp w.2
      have hSu : ∀ z ∈ S, z ∈ u := fun z hz ↦ mem_collapseAdj.mpr (mem_of_mem_adjDoubleSet hz)
      have hlen_w : w.1.length = u.length + S.card := by
        have hl := length_expandLast hSu; rwa [expandLast_adjDoubleSet_collapseAdj hav] at hl
      have hlen' : (expandFirstAux S ∅ u).length = n := by
        have hl := length_expandFirstAux (S := S) (seen := ∅) (u := u) fun z hz _ ↦ hSu z hz
        simp only [Finset.sdiff_empty] at hl; omega
      exact mem_catalanAvoid12_iff.mpr ⟨hlen',
        isCatalanWord_expandFirstAux (isCatalanWord_collapseAdj hcat),
        avoidsVincular12_111_expandFirstAux S (avoidsLevels_collapseAdj w.1)⟩⟩
  invFun w :=
    let u := collapseAdj w.1; let S := adjDoubleSet w.1
    ⟨expandLast S u, by
      obtain ⟨hlen, hcat, hav⟩ := mem_catalanAvoid12_iff.mp w.2
      have hSu : ∀ z ∈ S, z ∈ u := fun z hz ↦ mem_collapseAdj.mpr (mem_of_mem_adjDoubleSet hz)
      have hlen_w : w.1.length = u.length + S.card := by
        have hl := length_expandFirstAux (S := S) (seen := ∅) (u := u) fun z hz _ ↦ hSu z hz
        simp only [Finset.sdiff_empty] at hl
        rwa [expandFirstAux_adjDoubleSet_collapseAdj
          (avoidsVincular12_111_iff_avoidsSeenPair_empty.mp hav)] at hl
      exact mem_catalanAvoid21_iff.mpr ⟨by rw [length_expandLast hSu]; omega,
        isCatalanWord_expandLast (isCatalanWord_collapseAdj hcat),
        avoidsVincular21_111_expandLast (avoidsLevels_collapseAdj w.1)⟩⟩
  left_inv w := by
    obtain ⟨_, _, hav⟩ := mem_catalanAvoid21_iff.mp w.2
    have hlev := avoidsLevels_collapseAdj w.1
    have hSu : ∀ z ∈ adjDoubleSet w.1, z ∈ collapseAdj w.1 :=
      fun z hz ↦ mem_collapseAdj.mpr (mem_of_mem_adjDoubleSet hz)
    ext1; dsimp only
    rw [collapseAdj_expandFirstAux _ _ hlev, adjDoubleSet_expandFirstAux_empty hlev hSu,
      expandLast_adjDoubleSet_collapseAdj hav]
  right_inv w := by
    obtain ⟨_, _, hav⟩ := mem_catalanAvoid12_iff.mp w.2
    have hlev := avoidsLevels_collapseAdj w.1
    have hSu : ∀ z ∈ adjDoubleSet w.1, z ∈ collapseAdj w.1 :=
      fun z hz ↦ mem_collapseAdj.mpr (mem_of_mem_adjDoubleSet hz)
    ext1; dsimp only
    rw [collapseAdj_expandLast _ hlev, adjDoubleSet_expandLast hlev hSu,
      expandFirstAux_adjDoubleSet_collapseAdj
        (avoidsVincular12_111_iff_avoidsSeenPair_empty.mp hav)]

/-- The bijection `catalanAvoid21_111_equiv_catalanAvoid12_111` preserves `maxLetter`. -/
@[simp]
theorem maxLetter_catalanAvoid21_111_equiv_catalanAvoid12_111
    (n : ℕ) (w : catalanAvoid21 1 1 1 n) :
    maxLetter (catalanAvoid21_111_equiv_catalanAvoid12_111 n w).1 = maxLetter w.1 := by
  obtain ⟨_, _, hav⟩ := mem_catalanAvoid21_iff.mp w.2
  change maxLetter (expandFirstAux (adjDoubleSet w.1) ∅ (collapseAdj w.1)) = maxLetter w.1
  rw [maxLetter_expandFirstAux, ← maxLetter_expandLast (adjDoubleSet w.1) (collapseAdj w.1),
    expandLast_adjDoubleSet_collapseAdj hav]

/-- The bijection `catalanAvoid21_111_equiv_catalanAvoid12_111` preserves `List.getLast?`. -/
@[simp]
theorem getLast?_catalanAvoid21_111_equiv_catalanAvoid12_111
    (n : ℕ) (w : catalanAvoid21 1 1 1 n) :
    (catalanAvoid21_111_equiv_catalanAvoid12_111 n w).1.getLast? = w.1.getLast? := by
  obtain ⟨_, _, hav⟩ := mem_catalanAvoid21_iff.mp w.2
  change (expandFirstAux (adjDoubleSet w.1) ∅ (collapseAdj w.1)).getLast? = w.1.getLast?
  rw [getLast?_expandFirstAux, ← getLast?_expandLast (adjDoubleSet w.1) (collapseAdj w.1),
    expandLast_adjDoubleSet_collapseAdj hav]

/-- Equality of avoidance counts `c_n(11-1) = c_n(1-11)` for all `n`. -/
theorem c21_111_eq_c12_111 (n : ℕ) : c21 1 1 1 n = c12 1 1 1 n := by
  rw [c21_eq_card, c12_eq_card, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (catalanAvoid21_111_equiv_catalanAvoid12_111 n)

private lemma card_catalanAvoid21_111_filter_eq (n : ℕ) (P : List ℕ → Prop) [DecidablePred P]
    (hP : ∀ w : catalanAvoid21 1 1 1 n,
      P (catalanAvoid21_111_equiv_catalanAvoid12_111 n w).1 ↔ P w.1) :
    ((catalanAvoid21 1 1 1 n).filter P).card = ((catalanAvoid12 1 1 1 n).filter P).card := by
  let e := catalanAvoid21_111_equiv_catalanAvoid12_111 n
  refine Finset.card_bij (fun w hw ↦ (e ⟨w, (Finset.mem_filter.mp hw).1⟩).1)
    (fun w hw ↦ Finset.mem_filter.mpr
      ⟨(e ⟨w, (Finset.mem_filter.mp hw).1⟩).2,
        (hP ⟨w, (Finset.mem_filter.mp hw).1⟩).mpr (Finset.mem_filter.mp hw).2⟩)
    (fun w₁ hw₁ w₂ hw₂ heq ↦ congrArg Subtype.val (e.injective (Subtype.ext heq)))
    (fun w' hw' ↦ by
      obtain ⟨hw12, hp'⟩ := Finset.mem_filter.mp hw'
      let w := e.symm ⟨w', hw12⟩
      have hew : (e w).1 = w' := congrArg Subtype.val (e.apply_symm_apply ⟨w', hw12⟩)
      exact ⟨w.1, Finset.mem_filter.mpr ⟨w.2, (hP w).mp (hew.symm ▸ hp')⟩, hew⟩)

/-- Equality of largest-letter refinements between `C_n(11-1)` and `C_n(1-11)`. -/
theorem card_catalanAvoid21_111_maxLetter_eq (n m : ℕ) :
    ((catalanAvoid21 1 1 1 n).filter (fun w ↦ maxLetter w = m)).card =
      ((catalanAvoid12 1 1 1 n).filter (fun w ↦ maxLetter w = m)).card :=
  card_catalanAvoid21_111_filter_eq n _ fun w ↦ by simp

/-- Equality of last-letter refinements between `C_n(11-1)` and `C_n(1-11)`. -/
theorem card_catalanAvoid21_111_lastLetter_eq (n a : ℕ) :
    ((catalanAvoid21 1 1 1 n).filter (fun w ↦ w.getLast? = some a)).card =
      ((catalanAvoid12 1 1 1 n).filter (fun w ↦ w.getLast? = some a)).card :=
  card_catalanAvoid21_111_filter_eq n _ fun w ↦ by simp

end Papers.arxiv_2405_12435
