module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Mark Shattuck, "Avoidance
   of vincular patterns by Catalan words", arXiv:2405.12435 (v2),
   https://arxiv.org/abs/2405.12435. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2405_12435.Basic

import Mathlib.Tactic.Ring

/-!
# Classical Pattern Equivalences and Elementary Counts (`1-1-2`, `1-2-1`, `1-2-3`, `1-2-2`)

This module formalizes the logical equivalences between vincular and classical `3`-letter pattern
avoidance on Catalan words, together with the Catalan-word first-return decomposition and direct
closed-form enumerations for `1-12`, `1-21`, `1-23`, `12-1`, `12-3`, and `12-2`, from Toufik
Mansour and Mark Shattuck, *"Avoidance of vincular patterns by Catalan words"*
(`arXiv:2405.12435v2`), proved under standard Lean axioms:

- **Type `(1, 2)` equivalences** (`avoidsVincular12_112_iff_avoidsClassical3`,
  `avoidsVincular12_121_iff_avoidsClassical3`, `avoidsVincular12_123_iff_avoidsClassical3`,
  `avoidsVincular12_212_iff_avoidsClassical3`, `avoidsVincular12_312_iff_avoidsClassical3`): on
  Catalan words, avoidance of `1-12`, `1-21`, `1-23`, `2-12`, and `3-12` coincides with avoidance
  of the corresponding classical `3`-letter patterns.
- **Type `(2, 1)` equivalences** (`avoidsVincular21_121_iff_avoidsClassical3`,
  `avoidsVincular21_122_iff_avoidsClassical3`, `avoidsVincular21_123_iff_avoidsClassical3`,
  `avoidsVincular21_231_iff_avoidsClassical3`): on Catalan words, avoidance of `12-1`, `12-2`,
  `12-3`, and `23-1` coincides with classical `3`-letter avoidance.
- **First-return Catalan decomposition** (`card_catalanWords_filter_split`) and closed-form
  enumerations for `1 ≤ n`:
  - `c12 1 1 2 n = c12 1 2 1 n = c12 1 2 3 n = 2 ^ (n - 1)`,
  - `c21 1 2 1 n = c21 1 2 3 n = 2 ^ (n - 1)`,
  - `c21 1 2 2 n = Nat.choose n 2 + 1`.

## Main declarations

- `Papers.arxiv_2405_12435.avoidsVincular12_112_iff_avoidsClassical3`
- `Papers.arxiv_2405_12435.avoidsVincular12_121_iff_avoidsClassical3`
- `Papers.arxiv_2405_12435.avoidsVincular12_123_iff_avoidsClassical3`
- `Papers.arxiv_2405_12435.avoidsVincular12_212_iff_avoidsClassical3`
- `Papers.arxiv_2405_12435.avoidsVincular12_312_iff_avoidsClassical3`
- `Papers.arxiv_2405_12435.avoidsVincular21_121_iff_avoidsClassical3`
- `Papers.arxiv_2405_12435.avoidsVincular21_122_iff_avoidsClassical3`
- `Papers.arxiv_2405_12435.avoidsVincular21_123_iff_avoidsClassical3`
- `Papers.arxiv_2405_12435.avoidsVincular21_231_iff_avoidsClassical3`
- `Papers.arxiv_2405_12435.c12_112_eq`, `Papers.arxiv_2405_12435.c12_121_eq`,
  `Papers.arxiv_2405_12435.c12_123_eq`
- `Papers.arxiv_2405_12435.c21_121_eq`, `Papers.arxiv_2405_12435.c21_123_eq`,
  `Papers.arxiv_2405_12435.c21_122_eq`

## Source correspondence

- `main.tex`:
  - Section 2 (lines 156–164, Proposition `\label{(1,2)prop}`): type `(1, 2)` equivalences to
    classical patterns (`1-12`, `1-21`, `1-23`, `2-12`, `3-12`) and counts `c_n(1-12) =
    c_n(1-21) = c_n(1-23) = 2^{n-1}`.
  - Section 3 (lines 486–490, Proposition `\label{(2,1)prop}`): type `(2, 1)` equivalences to
    classical patterns (`12-1`, `12-2`, `12-3`, `23-1`) and counts `c_n(12-1) = c_n(12-3) =
    2^{n-1}` and `c_n(12-2) = \binom{n}{2} + 1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12435

open Finset

/-! ### Explicit characterization helpers and discrete intermediate-value property -/

/-- Pairwise `<`-equivalence characterization of `IsTripleOrderIso`. -/
theorem isTripleOrderIso_iff (x y z p₁ p₂ p₃ : ℕ) :
    IsTripleOrderIso x y z p₁ p₂ p₃ ↔
      (x < y ↔ p₁ < p₂) ∧ (y < x ↔ p₂ < p₁) ∧
      (x < z ↔ p₁ < p₃) ∧ (z < x ↔ p₃ < p₁) ∧
      (y < z ↔ p₂ < p₃) ∧ (z < y ↔ p₃ < p₂) :=
  Iff.rfl

/-- Cardinality characterization `c12 p₁ p₂ p₃ n = (catalanAvoid12 p₁ p₂ p₃ n).card`. -/
theorem c12_eq_card (p₁ p₂ p₃ n : ℕ) :
    c12 p₁ p₂ p₃ n = (catalanAvoid12 p₁ p₂ p₃ n).card :=
  rfl

/-- Cardinality characterization `c21 p₁ p₂ p₃ n = (catalanAvoid21 p₁ p₂ p₃ n).card`. -/
theorem c21_eq_card (p₁ p₂ p₃ n : ℕ) :
    c21 p₁ p₂ p₃ n = (catalanAvoid21 p₁ p₂ p₃ n).card :=
  rfl

/-- Cardinality characterization
`cClassical3 p₁ p₂ p₃ n = (catalanAvoidClassical3 p₁ p₂ p₃ n).card`. -/
theorem cClassical3_eq_card (p₁ p₂ p₃ n : ℕ) :
    cClassical3 p₁ p₂ p₃ n = (catalanAvoidClassical3 p₁ p₂ p₃ n).card :=
  rfl

/-- Filter characterization of `catalanAvoidClassical3`. -/
theorem catalanAvoidClassical3_eq_filter (p₁ p₂ p₃ n : ℕ) :
    catalanAvoidClassical3 p₁ p₂ p₃ n =
      (catalanWords n).filter (AvoidsClassical3 p₁ p₂ p₃) := by
  ext w
  simp [mem_catalanAvoidClassical3_iff, and_assoc]

private lemma exists_adjacent_step_hit {w : List ℕ}
    (hstep : ∀ i : ℕ, (hi : i + 1 < w.length) → w[i + 1] ≤ w[i] + 1)
    {a b x : ℕ} (hab : a < b) (hb : b < w.length) (hax : w[a] < x) (hxb : x ≤ w[b]) :
    ∃ (r : ℕ) (_ : a < r) (_ : r ≤ b) (hr : r < w.length),
      w[r - 1]'(by omega) = x - 1 ∧ w[r]'hr = x := by
  classical
  let P : ℕ → Prop := fun r ↦ a < r ∧ r ≤ b ∧ ∃ hr : r < w.length, x ≤ w[r]
  have hex : ∃ r, P r := ⟨b, hab, le_rfl, hb, hxb⟩
  let r₀ := Nat.find hex
  have hr₀ : P r₀ := Nat.find_spec hex
  rcases hr₀ with ⟨har₀, hr₀b, hr₀len, hxle⟩
  have hprev_lt : w[r₀ - 1] < x := by
    by_cases hpred : a < r₀ - 1
    · have hnot : ¬ P (r₀ - 1) := Nat.find_min hex (by omega)
      by_contra hge
      push Not at hge
      exact hnot ⟨hpred, by omega, by omega, hge⟩
    · have heq : r₀ - 1 = a := by omega
      simpa [heq] using hax
  have hs : w[r₀] ≤ w[r₀ - 1] + 1 := by
    have hidx : r₀ - 1 + 1 = r₀ := by omega
    simpa [hidx] using hstep (r₀ - 1) (by omega)
  exact ⟨r₀, har₀, hr₀b, hr₀len, by omega, by omega⟩

/-- Every positive integer `1 ≤ b < w[j]` in a Catalan word `w` occurs at some index `i < j`. -/
theorem exists_lt_eq_of_isCatalanWord {w : List ℕ} (hw : IsCatalanWord w)
    {j b : ℕ} (hj : j < w.length) (hb1 : 1 ≤ b) (hbj : b < w[j]) :
    ∃ (i : ℕ) (hij : i < j), w[i]'(Nat.lt_trans hij hj) = b := by
  have hw0 : w[0] = 1 := by
    have hne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    simpa [List.head_eq_getElem] using hw.2 hne
  by_cases hb_eq : b = 1
  · have hj0 : 0 < j := by
      by_contra hjz
      have hj0' : j = 0 := by omega
      subst hj0'
      omega
    exact ⟨0, hj0, by rw [hw0, hb_eq]⟩
  · have hj0 : 0 < j := by
      by_contra hjz
      have h0 : j = 0 := by omega
      subst h0
      omega
    obtain ⟨r, har, hrb, _, _, hwr⟩ :=
      exists_adjacent_step_hit hw.1.2 hj0 hj (by rw [hw0]; omega) (le_of_lt hbj)
    refine ⟨r, ?_, hwr⟩
    rcases lt_or_eq_of_le hrb with hlt | rfl
    · exact hlt
    · omega

private lemma catalanAvoid12_eq_catalanAvoidClassical3_of_iff {p₁ p₂ p₃ : ℕ}
    (hiff : ∀ {w : List ℕ}, IsCatalanWord w →
      (AvoidsVincular12 p₁ p₂ p₃ w ↔ AvoidsClassical3 p₁ p₂ p₃ w)) (n : ℕ) :
    catalanAvoid12 p₁ p₂ p₃ n = catalanAvoidClassical3 p₁ p₂ p₃ n := by
  ext w
  simp only [mem_catalanAvoid12_iff, mem_catalanAvoidClassical3_iff]
  exact ⟨fun ⟨hl, hc, ha⟩ ↦ ⟨hl, hc, (hiff hc).mp ha⟩,
    fun ⟨hl, hc, ha⟩ ↦ ⟨hl, hc, (hiff hc).mpr ha⟩⟩

private lemma c12_eq_cClassical3_of_iff {p₁ p₂ p₃ : ℕ}
    (hiff : ∀ {w : List ℕ}, IsCatalanWord w →
      (AvoidsVincular12 p₁ p₂ p₃ w ↔ AvoidsClassical3 p₁ p₂ p₃ w)) (n : ℕ) :
    c12 p₁ p₂ p₃ n = cClassical3 p₁ p₂ p₃ n := by
  rw [c12_eq_card, cClassical3_eq_card, catalanAvoid12_eq_catalanAvoidClassical3_of_iff hiff n]

private lemma catalanAvoid21_eq_catalanAvoidClassical3_of_iff {p₁ p₂ p₃ : ℕ}
    (hiff : ∀ {w : List ℕ}, IsCatalanWord w →
      (AvoidsVincular21 p₁ p₂ p₃ w ↔ AvoidsClassical3 p₁ p₂ p₃ w)) (n : ℕ) :
    catalanAvoid21 p₁ p₂ p₃ n = catalanAvoidClassical3 p₁ p₂ p₃ n := by
  ext w
  simp only [mem_catalanAvoid21_iff, mem_catalanAvoidClassical3_iff]
  exact ⟨fun ⟨hl, hc, ha⟩ ↦ ⟨hl, hc, (hiff hc).mp ha⟩,
    fun ⟨hl, hc, ha⟩ ↦ ⟨hl, hc, (hiff hc).mpr ha⟩⟩

private lemma c21_eq_cClassical3_of_iff {p₁ p₂ p₃ : ℕ}
    (hiff : ∀ {w : List ℕ}, IsCatalanWord w →
      (AvoidsVincular21 p₁ p₂ p₃ w ↔ AvoidsClassical3 p₁ p₂ p₃ w)) (n : ℕ) :
    c21 p₁ p₂ p₃ n = cClassical3 p₁ p₂ p₃ n := by
  rw [c21_eq_card, cClassical3_eq_card, catalanAvoid21_eq_catalanAvoidClassical3_of_iff hiff n]

/-! ### Type `(1, 2)` and type `(2, 1)` equivalences to classical `3`-letter patterns -/

/-- On Catalan words, avoiding `1-12` is equivalent to avoiding classical `1-1-2`. -/
theorem avoidsVincular12_112_iff_avoidsClassical3 {w : List ℕ} (hw : IsCatalanWord w) :
    AvoidsVincular12 1 1 2 w ↔ AvoidsClassical3 1 1 2 w := by
  refine ⟨fun h ⟨i, j, k, hij, hjk, hk, hiso⟩ ↦ h ?_, avoidsVincular12_of_avoidsClassical3⟩
  have hij_eq := hiso.eq_first_second.mpr rfl
  have hjk_lt := hiso.2.2.2.2.1.mpr (by omega)
  obtain ⟨r, hjr, hrk, _, _, hcur⟩ :=
    exists_adjacent_step_hit hw.1.2 hjk hk (Nat.lt_succ_self w[j]) hjk_lt
  have hcur' : w[r - 1 + 1] = w[j] + 1 := by simpa [show r - 1 + 1 = r by omega] using hcur
  exact ⟨i, r - 1, by omega, by omega, by rw [isTripleOrderIso_iff]; omega⟩

/-- On Catalan words, avoiding `1-21` is equivalent to avoiding classical `1-2-1`. -/
theorem avoidsVincular12_121_iff_avoidsClassical3 {w : List ℕ} (hw : IsCatalanWord w) :
    AvoidsVincular12 1 2 1 w ↔ AvoidsClassical3 1 2 1 w := by
  refine ⟨fun h ⟨i, j, k, hij, hjk, hk, hiso⟩ ↦ h ?_, avoidsVincular12_of_avoidsClassical3⟩
  have hik_eq := hiso.eq_first_third.mpr rfl
  have hij_lt := hiso.1.mpr (by omega)
  classical
  let S : Finset ℕ := (Finset.Ico j k).filter fun r ↦ ∃ hr : r < w.length, w[i] < w[r]
  have hjS : j ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hjk⟩, Nat.lt_trans hjk hk, hij_lt⟩
  let r := S.max' ⟨j, hjS⟩
  have hrS := Finset.max'_mem S ⟨j, hjS⟩
  have hr_mem := Finset.mem_Ico.mp (Finset.mem_filter.mp hrS).1
  obtain ⟨hr_len, hr_gt⟩ := (Finset.mem_filter.mp hrS).2
  have hr_gt' : w[i] < w[r]'hr_len := hr_gt
  have hr1_le : w[r + 1] ≤ w[i] := by
    rcases Nat.lt_or_eq_of_le hr_mem.2 with hlt | heq
    · by_contra hgt; push Not at hgt
      have hmem : r + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, hlt⟩, Nat.lt_trans hlt hk, hgt⟩
      have := Finset.le_max' S (r + 1) hmem; omega
    · simp [show r + 1 = k by omega, hik_eq]
  have hb1 : 1 ≤ w[r + 1] := hw.1.1 _ (List.getElem_mem (by omega))
  obtain ⟨i', hi'j, hi'eq⟩ :=
    exists_lt_eq_of_isCatalanWord hw (Nat.lt_trans hjk hk) hb1 (lt_of_le_of_lt hr1_le hij_lt)
  exact ⟨i', r, by omega, by omega, by rw [isTripleOrderIso_iff]; omega⟩

/-- On Catalan words, avoiding `1-23` is equivalent to avoiding classical `1-2-3`. -/
theorem avoidsVincular12_123_iff_avoidsClassical3 {w : List ℕ} (hw : IsCatalanWord w) :
    AvoidsVincular12 1 2 3 w ↔ AvoidsClassical3 1 2 3 w := by
  refine ⟨fun h ⟨i, j, k, hij, hjk, hk, hiso⟩ ↦ h ?_, avoidsVincular12_of_avoidsClassical3⟩
  have hij_lt := hiso.1.mpr (by omega)
  have hjk_lt := hiso.2.2.2.2.1.mpr (by omega)
  obtain ⟨r, hjr, hrk, _, _, hcur⟩ :=
    exists_adjacent_step_hit hw.1.2 hjk hk (Nat.lt_succ_self w[j]) hjk_lt
  have hcur' : w[r - 1 + 1] = w[j] + 1 := by simpa [show r - 1 + 1 = r by omega] using hcur
  exact ⟨i, r - 1, by omega, by omega, by rw [isTripleOrderIso_iff]; omega⟩

/-- On Catalan words, avoiding `2-12` is equivalent to avoiding classical `2-1-2`. -/
theorem avoidsVincular12_212_iff_avoidsClassical3 {w : List ℕ} (hw : IsCatalanWord w) :
    AvoidsVincular12 2 1 2 w ↔ AvoidsClassical3 2 1 2 w := by
  refine ⟨fun h ⟨i, j, k, hij, hjk, hk, hiso⟩ ↦ h ?_, avoidsVincular12_of_avoidsClassical3⟩
  have hik_eq := hiso.eq_first_third.mpr rfl
  have hjk_lt := hiso.2.2.2.2.1.mpr (by omega)
  obtain ⟨r, hjr, hrk, _, _, hcur⟩ := exists_adjacent_step_hit hw.1.2 hjk hk hjk_lt le_rfl
  have hcur' : w[r - 1 + 1] = w[k] := by simpa [show r - 1 + 1 = r by omega] using hcur
  exact ⟨i, r - 1, by omega, by omega, by rw [isTripleOrderIso_iff]; omega⟩

/-- On Catalan words, avoiding `3-12` is equivalent to avoiding classical `3-1-2`. -/
theorem avoidsVincular12_312_iff_avoidsClassical3 {w : List ℕ} (hw : IsCatalanWord w) :
    AvoidsVincular12 3 1 2 w ↔ AvoidsClassical3 3 1 2 w := by
  refine ⟨fun h ⟨i, j, k, hij, hjk, hk, hiso⟩ ↦ h ?_, avoidsVincular12_of_avoidsClassical3⟩
  have hjk_lt := hiso.2.2.2.2.1.mpr (by omega)
  have hki_lt := hiso.2.2.2.1.mpr (by omega)
  obtain ⟨r, hjr, hrk, _, _, hcur⟩ := exists_adjacent_step_hit hw.1.2 hjk hk hjk_lt le_rfl
  have hcur' : w[r - 1 + 1] = w[k] := by simpa [show r - 1 + 1 = r by omega] using hcur
  exact ⟨i, r - 1, by omega, by omega, by rw [isTripleOrderIso_iff]; omega⟩

/-- Equality of avoidance subsets `C_n(1-12) = C_n(1-1-2)`. -/
theorem catalanAvoid12_eq_catalanAvoidClassical3_112 (n : ℕ) :
    catalanAvoid12 1 1 2 n = catalanAvoidClassical3 1 1 2 n :=
  catalanAvoid12_eq_catalanAvoidClassical3_of_iff avoidsVincular12_112_iff_avoidsClassical3 n

/-- Equality of avoidance subsets `C_n(1-21) = C_n(1-2-1)`. -/
theorem catalanAvoid12_eq_catalanAvoidClassical3_121 (n : ℕ) :
    catalanAvoid12 1 2 1 n = catalanAvoidClassical3 1 2 1 n :=
  catalanAvoid12_eq_catalanAvoidClassical3_of_iff avoidsVincular12_121_iff_avoidsClassical3 n

/-- Equality of avoidance subsets `C_n(1-23) = C_n(1-2-3)`. -/
theorem catalanAvoid12_eq_catalanAvoidClassical3_123 (n : ℕ) :
    catalanAvoid12 1 2 3 n = catalanAvoidClassical3 1 2 3 n :=
  catalanAvoid12_eq_catalanAvoidClassical3_of_iff avoidsVincular12_123_iff_avoidsClassical3 n

/-- Equality of avoidance subsets `C_n(2-12) = C_n(2-1-2)`. -/
theorem catalanAvoid12_eq_catalanAvoidClassical3_212 (n : ℕ) :
    catalanAvoid12 2 1 2 n = catalanAvoidClassical3 2 1 2 n :=
  catalanAvoid12_eq_catalanAvoidClassical3_of_iff avoidsVincular12_212_iff_avoidsClassical3 n

/-- Equality of avoidance subsets `C_n(3-12) = C_n(3-1-2)`. -/
theorem catalanAvoid12_eq_catalanAvoidClassical3_312 (n : ℕ) :
    catalanAvoid12 3 1 2 n = catalanAvoidClassical3 3 1 2 n :=
  catalanAvoid12_eq_catalanAvoidClassical3_of_iff avoidsVincular12_312_iff_avoidsClassical3 n

/-- Equality of counts `c_n(1-12) = c_n(1-1-2)`. -/
theorem c12_112_eq_cClassical3 (n : ℕ) : c12 1 1 2 n = cClassical3 1 1 2 n :=
  c12_eq_cClassical3_of_iff avoidsVincular12_112_iff_avoidsClassical3 n

/-- Equality of counts `c_n(1-21) = c_n(1-2-1)`. -/
theorem c12_121_eq_cClassical3 (n : ℕ) : c12 1 2 1 n = cClassical3 1 2 1 n :=
  c12_eq_cClassical3_of_iff avoidsVincular12_121_iff_avoidsClassical3 n

/-- Equality of counts `c_n(1-23) = c_n(1-2-3)`. -/
theorem c12_123_eq_cClassical3 (n : ℕ) : c12 1 2 3 n = cClassical3 1 2 3 n :=
  c12_eq_cClassical3_of_iff avoidsVincular12_123_iff_avoidsClassical3 n

/-- Equality of counts `c_n(2-12) = c_n(2-1-2)`. -/
theorem c12_212_eq_cClassical3 (n : ℕ) : c12 2 1 2 n = cClassical3 2 1 2 n :=
  c12_eq_cClassical3_of_iff avoidsVincular12_212_iff_avoidsClassical3 n

/-- Equality of counts `c_n(3-12) = c_n(3-1-2)`. -/
theorem c12_312_eq_cClassical3 (n : ℕ) : c12 3 1 2 n = cClassical3 3 1 2 n :=
  c12_eq_cClassical3_of_iff avoidsVincular12_312_iff_avoidsClassical3 n

/-- On Catalan words, avoiding `12-1` is equivalent to avoiding classical `1-2-1`. -/
theorem avoidsVincular21_121_iff_avoidsClassical3 {w : List ℕ} (hw : IsCatalanWord w) :
    AvoidsVincular21 1 2 1 w ↔ AvoidsClassical3 1 2 1 w := by
  refine ⟨fun h ⟨i, j, k, hij, hjk, hk, hiso⟩ ↦ h ?_, avoidsVincular21_of_avoidsClassical3⟩
  have hik_eq := hiso.eq_first_third.mpr rfl
  have hij_lt := hiso.1.mpr (by omega)
  obtain ⟨r, hir, hrj, _, _, hcur⟩ :=
    exists_adjacent_step_hit hw.1.2 hij (Nat.lt_trans hjk hk) (Nat.lt_succ_self w[i]) hij_lt
  have hcur' : w[r - 1 + 1] = w[i] + 1 := by simpa [show r - 1 + 1 = r by omega] using hcur
  exact ⟨r - 1, k, by omega, hk, by rw [isTripleOrderIso_iff]; omega⟩

/-- On Catalan words, avoiding `12-2` is equivalent to avoiding classical `1-2-2`. -/
theorem avoidsVincular21_122_iff_avoidsClassical3 {w : List ℕ} (hw : IsCatalanWord w) :
    AvoidsVincular21 1 2 2 w ↔ AvoidsClassical3 1 2 2 w := by
  refine ⟨fun h ⟨i, j, k, hij, hjk, hk, hiso⟩ ↦ h ?_, avoidsVincular21_of_avoidsClassical3⟩
  have hij_lt := hiso.1.mpr (by omega)
  have hjk_eq := hiso.eq_second_third.mpr rfl
  obtain ⟨r, hir, hrj, _, _, hcur⟩ :=
    exists_adjacent_step_hit hw.1.2 hij (Nat.lt_trans hjk hk) hij_lt le_rfl
  have hcur' : w[r - 1 + 1] = w[j] := by simpa [show r - 1 + 1 = r by omega] using hcur
  exact ⟨r - 1, k, by omega, hk, by rw [isTripleOrderIso_iff]; omega⟩

/-- On Catalan words, avoiding `12-3` is equivalent to avoiding classical `1-2-3`. -/
theorem avoidsVincular21_123_iff_avoidsClassical3 {w : List ℕ} (hw : IsCatalanWord w) :
    AvoidsVincular21 1 2 3 w ↔ AvoidsClassical3 1 2 3 w := by
  refine ⟨fun h ⟨i, j, k, hij, hjk, hk, hiso⟩ ↦ h ?_, avoidsVincular21_of_avoidsClassical3⟩
  have hij_lt := hiso.1.mpr (by omega)
  have hjk_lt := hiso.2.2.2.2.1.mpr (by omega)
  obtain ⟨r, hir, hrj, _, _, hcur⟩ :=
    exists_adjacent_step_hit hw.1.2 hij (Nat.lt_trans hjk hk) hij_lt le_rfl
  have hcur' : w[r - 1 + 1] = w[j] := by simpa [show r - 1 + 1 = r by omega] using hcur
  exact ⟨r - 1, k, by omega, hk, by rw [isTripleOrderIso_iff]; omega⟩

/-- On Catalan words, avoiding `23-1` is equivalent to avoiding classical `2-3-1`. -/
theorem avoidsVincular21_231_iff_avoidsClassical3 {w : List ℕ} (hw : IsCatalanWord w) :
    AvoidsVincular21 2 3 1 w ↔ AvoidsClassical3 2 3 1 w := by
  refine ⟨fun h ⟨i, j, k, hij, hjk, hk, hiso⟩ ↦ h ?_, avoidsVincular21_of_avoidsClassical3⟩
  have hij_lt := hiso.1.mpr (by omega)
  have hki_lt := hiso.2.2.2.1.mpr (by omega)
  obtain ⟨r, hir, hrj, _, _, hcur⟩ :=
    exists_adjacent_step_hit hw.1.2 hij (Nat.lt_trans hjk hk) (Nat.lt_succ_self w[i]) hij_lt
  have hcur' : w[r - 1 + 1] = w[i] + 1 := by simpa [show r - 1 + 1 = r by omega] using hcur
  exact ⟨r - 1, k, by omega, hk, by rw [isTripleOrderIso_iff]; omega⟩

/-- Equality of avoidance subsets `C_n(12-1) = C_n(1-2-1)`. -/
theorem catalanAvoid21_eq_catalanAvoidClassical3_121 (n : ℕ) :
    catalanAvoid21 1 2 1 n = catalanAvoidClassical3 1 2 1 n :=
  catalanAvoid21_eq_catalanAvoidClassical3_of_iff avoidsVincular21_121_iff_avoidsClassical3 n

/-- Equality of avoidance subsets `C_n(12-2) = C_n(1-2-2)`. -/
theorem catalanAvoid21_eq_catalanAvoidClassical3_122 (n : ℕ) :
    catalanAvoid21 1 2 2 n = catalanAvoidClassical3 1 2 2 n :=
  catalanAvoid21_eq_catalanAvoidClassical3_of_iff avoidsVincular21_122_iff_avoidsClassical3 n

/-- Equality of avoidance subsets `C_n(12-3) = C_n(1-2-3)`. -/
theorem catalanAvoid21_eq_catalanAvoidClassical3_123 (n : ℕ) :
    catalanAvoid21 1 2 3 n = catalanAvoidClassical3 1 2 3 n :=
  catalanAvoid21_eq_catalanAvoidClassical3_of_iff avoidsVincular21_123_iff_avoidsClassical3 n

/-- Equality of avoidance subsets `C_n(23-1) = C_n(2-3-1)`. -/
theorem catalanAvoid21_eq_catalanAvoidClassical3_231 (n : ℕ) :
    catalanAvoid21 2 3 1 n = catalanAvoidClassical3 2 3 1 n :=
  catalanAvoid21_eq_catalanAvoidClassical3_of_iff avoidsVincular21_231_iff_avoidsClassical3 n

/-- Equality of counts `c_n(12-1) = c_n(1-2-1)`. -/
theorem c21_121_eq_cClassical3 (n : ℕ) : c21 1 2 1 n = cClassical3 1 2 1 n :=
  c21_eq_cClassical3_of_iff avoidsVincular21_121_iff_avoidsClassical3 n

/-- Equality of counts `c_n(12-2) = c_n(1-2-2)`. -/
theorem c21_122_eq_cClassical3 (n : ℕ) : c21 1 2 2 n = cClassical3 1 2 2 n :=
  c21_eq_cClassical3_of_iff avoidsVincular21_122_iff_avoidsClassical3 n

/-- Equality of counts `c_n(12-3) = c_n(1-2-3)`. -/
theorem c21_123_eq_cClassical3 (n : ℕ) : c21 1 2 3 n = cClassical3 1 2 3 n :=
  c21_eq_cClassical3_of_iff avoidsVincular21_123_iff_avoidsClassical3 n

/-- Equality of counts `c_n(23-1) = c_n(2-3-1)`. -/
theorem c21_231_eq_cClassical3 (n : ℕ) : c21 2 3 1 n = cClassical3 2 3 1 n :=
  c21_eq_cClassical3_of_iff avoidsVincular21_231_iff_avoidsClassical3 n

/-! ### Shared Catalan-word shift and first-return decomposition helpers -/

/-- Shifting all three values by `1` preserves `IsTripleOrderIso`. -/
theorem isTripleOrderIso_add_one (x y z p₁ p₂ p₃ : ℕ) :
    IsTripleOrderIso (x + 1) (y + 1) (z + 1) p₁ p₂ p₃ ↔ IsTripleOrderIso x y z p₁ p₂ p₃ := by
  simp [isTripleOrderIso_iff]

/-- Shifting every letter of a word up by `1` preserves classical `3`-letter pattern avoidance. -/
theorem avoidsClassical3_map_add_one {p₁ p₂ p₃ : ℕ} {u : List ℕ} :
    AvoidsClassical3 p₁ p₂ p₃ (u.map (· + 1)) ↔ AvoidsClassical3 p₁ p₂ p₃ u := by
  constructor
  · intro h ⟨i, j, k, hij, hjk, hk, hiso⟩
    apply h ⟨i, j, k, hij, hjk, by simpa using hk, ?_⟩
    simpa [isTripleOrderIso_add_one] using hiso
  · intro h ⟨i, j, k, hij, hjk, hk, hiso⟩
    have hk' : k < u.length := by simpa using hk
    apply h ⟨i, j, k, hij, hjk, hk', ?_⟩
    simpa [isTripleOrderIso_add_one] using hiso

/-- Dropping the head of a classical-avoiding word preserves classical `3`-letter avoidance. -/
theorem avoidsClassical3_tail {p₁ p₂ p₃ : ℕ} {a : ℕ} {u : List ℕ}
    (h : AvoidsClassical3 p₁ p₂ p₃ (a :: u)) : AvoidsClassical3 p₁ p₂ p₃ u := by
  intro ⟨i, j, k, hij, hjk, hk, hiso⟩
  exact h ⟨i + 1, j + 1, k + 1, by omega, by omega, by simpa using hk, by simpa using hiso⟩

private lemma avoidsClassical3_dropLast {p₁ p₂ p₃ : ℕ} {w : List ℕ}
    (h : AvoidsClassical3 p₁ p₂ p₃ w) : AvoidsClassical3 p₁ p₂ p₃ w.dropLast := by
  intro ⟨i, j, k, hij, hjk, hk, hiso⟩
  have hdl : w.dropLast.length = w.length - 1 := @List.length_dropLast _ w
  have hk' : k < w.length := by omega
  have hi' : i < w.dropLast.length := by omega
  have hj' : j < w.dropLast.length := by omega
  apply h ⟨i, j, k, hij, hjk, hk', ?_⟩
  simpa [List.getElem_dropLast hi', List.getElem_dropLast hj', List.getElem_dropLast hk]
    using hiso

/-- Prepending `1` to a Catalan word preserves `IsCatalanWord`. -/
theorem isCatalanWord_cons_one {u : List ℕ} (hu : IsCatalanWord u) :
    IsCatalanWord (1 :: u) := by
  rcases u with _ | ⟨a, us⟩
  · simp
  · have ha : a = 1 := hu.2 (List.cons_ne_nil a us); subst ha
    exact isCatalanWord_cons_iff.mpr ⟨rfl, isStepWord_cons_cons.mpr ⟨by omega, by omega, hu.1⟩⟩

/-- Prepending `1` to a `+ 1`-shifted Catalan word yields a Catalan word. -/
theorem isCatalanWord_cons_one_map_add_one {u : List ℕ} (hu : IsCatalanWord u) :
    IsCatalanWord (1 :: u.map (· + 1)) := by
  refine ⟨⟨fun x hx ↦ ?_, fun i hi ↦ ?_⟩, fun _ ↦ rfl⟩
  · rcases List.mem_cons.mp hx with rfl | hx'
    · omega
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx'; omega
  · simp only [List.length_cons, List.length_map] at hi
    cases i with
    | zero =>
      rcases u with _ | ⟨a, as⟩
      · simp at hi
      · have ha : a = 1 := hu.2 (by simp); simp [ha]
    | succ j =>
      simp only [List.getElem_cons_succ, List.getElem_map]
      have := hu.1.2 j (by omega); omega

private lemma isCatalanWord_tail_map_sub_one {w : List ℕ} (hw : IsCatalanWord w)
    (hlen : 2 ≤ w.length) (h2 : ∀ x ∈ w.tail, 2 ≤ x) :
    IsCatalanWord (w.tail.map (· - 1)) := by
  rcases w with _ | ⟨a, _ | ⟨b, ws⟩⟩ <;> try (simp at hlen; done)
  have ha : a = 1 := hw.2 (by simp); subst ha
  have hb1 : b ≤ 2 := by simpa using hw.1.2 0 (by simp)
  have hb2 : 2 ≤ b := h2 b (by simp)
  have hbeq : b = 2 := by omega
  subst hbeq
  refine isCatalanWord_cons_iff.mpr ⟨rfl, ⟨fun y hy ↦ ?_, fun i hi ↦ ?_⟩⟩
  · rcases List.mem_cons.mp hy with rfl | hy'
    · omega
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy'; have := h2 z (by simp [hz]); omega
  · simp only [List.length_cons, List.length_map] at hi
    have hs := hw.1.2 (i + 1) (by simp only [List.length_cons]; omega)
    cases i with
    | zero =>
      rcases ws with _ | ⟨c, cs⟩
      · simp at hi
      · have hc2 : 2 ≤ c := h2 c (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map] at hs ⊢
        omega
    | succ j =>
      have hj1 : 2 ≤ ws[j]'(by omega) :=
        h2 _ (by simp [List.getElem_mem (by omega : j < ws.length)])
      have hj2 : 2 ≤ ws[j + 1]'(by omega) :=
        h2 _ (by simp [List.getElem_mem (by omega : j + 1 < ws.length)])
      simp only [List.getElem_cons_succ, List.getElem_map] at hs ⊢; omega

private lemma cons_one_map_sub_one_eq {w : List ℕ} (hw : IsCatalanWord w) (hne : w ≠ [])
    (h2 : ∀ x ∈ w.tail, 2 ≤ x) : 1 :: (w.tail.map (· - 1)).map (· + 1) = w := by
  rcases w with _ | ⟨a, ws⟩
  · exact (hne rfl).elim
  · have ha : a = 1 := hw.2 hne; subst ha
    simp only [List.tail_cons, List.map_map, List.cons.injEq, true_and]
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hiw : i < ws.length := by simpa using hi
    have := h2 (ws[i]'hiw) (by simp [List.getElem_mem hiw])
    simp only [List.getElem_map, Function.comp_apply]; omega

private lemma isCatalanWord_dropLast {w : List ℕ} (hw : IsCatalanWord w) :
    IsCatalanWord w.dropLast := by
  rcases w with _ | ⟨a, ws⟩
  · simp
  · by_cases hnil : ws = []
    · subst hnil; simp
    · have hdl : (a :: ws).dropLast ≠ [] := by
        intro h; have hlen := @List.length_dropLast _ (a :: ws); rw [h] at hlen
        simp only [List.length_nil, List.length_cons] at hlen
        exact hnil (List.length_eq_zero_iff.mp (by omega))
      rw [← List.dropLast_append_getLast (List.cons_ne_nil a ws)] at hw
      exact ((isCatalanWord_concat_iff hdl _).mp hw).1

private lemma isCatalanWord_take {w : List ℕ} (hw : IsCatalanWord w) {k : ℕ} (hk : 1 ≤ k) :
    IsCatalanWord (w.take k) := by
  refine ⟨⟨fun x hx ↦ hw.1.1 x (List.mem_of_mem_take hx), fun i hi ↦ ?_⟩, fun hne ↦ ?_⟩
  · have hik : i + 1 < k ∧ i + 1 < w.length := by simpa [List.length_take] using hi
    rw [List.getElem_take, List.getElem_take]; exact hw.1.2 i hik.2
  · rcases w with _ | ⟨a, ws⟩
    · simp at hne
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      simpa [List.take_succ_cons] using hw.2 (List.cons_ne_nil a ws)

/-- Concatenating a nonempty Catalan word `u` with a Catalan word `v` yields a Catalan word. -/
theorem isCatalanWord_append_catalan {u v : List ℕ} (hu : IsCatalanWord u)
    (hv : IsCatalanWord v) (hu_ne : u ≠ []) : IsCatalanWord (u ++ v) := by
  refine ⟨⟨fun x hx ↦ ?_, fun i hi ↦ ?_⟩,
    fun _ ↦ by rw [List.head_append_of_ne_nil hu_ne]; exact hu.2 hu_ne⟩
  · rcases List.mem_append.mp hx with h | h <;> [exact hu.1.1 x h; exact hv.1.1 x h]
  · rw [List.length_append] at hi
    by_cases h1 : i + 1 < u.length
    · rw [List.getElem_append_left h1, List.getElem_append_left (Nat.lt_of_succ_lt h1)]
      exact hu.1.2 i h1
    · by_cases h2 : u.length ≤ i
      · rw [List.getElem_append_right h2, List.getElem_append_right (by omega)]
        simpa [show i + 1 - u.length = i - u.length + 1 by omega]
          using hv.1.2 (i - u.length) (by omega)
      · have hiu : i < u.length := Nat.lt_of_not_ge h2
        have hv_ne : v ≠ [] := by intro h; simp [h] at hi; omega
        have hv0 : v[0]'(List.length_pos_iff.mpr hv_ne) = 1 := by
          rw [← List.head_eq_getElem_zero hv_ne]; exact hv.2 hv_ne
        rw [List.getElem_append_left hiu, List.getElem_append_right (Nat.le_of_not_lt h1)]
        simp only [show i + 1 - u.length = 0 by omega, hv0]
        have := hu.1.1 _ (List.getElem_mem hiu); omega

private lemma catalanAvoidClassical3_one (p₁ p₂ p₃ : ℕ) :
    catalanAvoidClassical3 p₁ p₂ p₃ 1 = {[1]} := by
  ext w; simp only [mem_catalanAvoidClassical3_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, hcat, _⟩
    rcases w with _ | ⟨a, _ | ⟨b, ws⟩⟩ <;> try (simp at hlen; done)
    have ha : a = 1 := by simpa using hcat
    subst ha; rfl
  · rintro rfl; refine ⟨rfl, by simp, fun ⟨i, j, k, hij, hjk, hk, _⟩ ↦ by simp at hk; omega⟩

/-- First-return decomposition of filtered Catalan words of length `n + 2` according to whether
the second letter is `1`, `1` never reappears after index `0`, or the first return to `1` occurs
at index `k ∈ {2, …, n + 1}`. -/
theorem card_catalanWords_filter_split {n : ℕ} {Q : List ℕ → Prop} [DecidablePred Q]
    (h1 : ∀ u, u ≠ [] → IsCatalanWord u → (Q (1 :: u) ↔ Q u)) :
    ((catalanWords (n + 2)).filter Q).card =
      ((catalanWords (n + 1)).filter Q).card +
        ((catalanWords (n + 1)).filter (fun u ↦ Q (1 :: u.map (· + 1)))).card +
          ∑ k ∈ Finset.Icc 2 (n + 1),
            (((catalanWords (k - 1)) ×ˢ (catalanWords (n + 2 - k))).filter
              (fun p ↦ Q ((1 :: p.1.map (· + 1)) ++ p.2))).card := by
  classical
  let S := (catalanWords (n + 2)).filter Q
  change S.card = _
  rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun w ↦ w[1]? = some 1)]
  have hS1 :
      (S.filter (fun w ↦ w[1]? = some 1)).card = ((catalanWords (n + 1)).filter Q).card := by
    refine (Finset.card_bij (fun u _ ↦ 1 :: u) ?_ ?_ ?_).symm
    · intro u hu; obtain ⟨huC, hq⟩ := Finset.mem_filter.mp hu
      obtain ⟨hl, hc⟩ := mem_catalanWords_iff.mp huC
      have hne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hw1 : (1 :: u)[1]? = some 1 := by
        rcases u with _ | ⟨a, _⟩
        · exact (hne rfl).elim
        · have ha : a = 1 := hc.2 (by simp); simp [ha]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_catalanWords_iff.mpr ⟨by simp [hl],
        isCatalanWord_cons_one hc⟩, (h1 u hne hc).mpr hq⟩, hw1⟩
    · exact fun _ _ _ _ h ↦ (List.cons.inj h).2
    · intro w hw; obtain ⟨hwS, hw1⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwC, hqw⟩ := Finset.mem_filter.mp hwS
      obtain ⟨hlen, hcat⟩ := mem_catalanWords_iff.mp hwC
      rcases w with _ | ⟨a, _ | ⟨b, bs⟩⟩ <;> try (simp at hlen; done)
      have ha : a = 1 := hcat.2 (by simp); subst ha
      have hb : b = 1 := by simpa using hw1
      subst hb
      have htc : IsCatalanWord (1 :: bs) :=
        isCatalanWord_cons_iff.mpr ⟨rfl, (isStepWord_cons_cons.mp hcat.1).2.2⟩
      exact ⟨1 :: bs, Finset.mem_filter.mpr ⟨mem_catalanWords_iff.mpr ⟨by simpa using hlen, htc⟩,
        (h1 (1 :: bs) (by simp) htc).mp hqw⟩, rfl⟩
  let S₂ := S.filter (fun w ↦ ¬ w[1]? = some 1)
  have hS₂_2 : ∀ w ∈ S₂, w[1]? = some 2 := by
    intro w hw; obtain ⟨hwS, hnot⟩ := Finset.mem_filter.mp hw
    obtain ⟨hlen, hcat⟩ := mem_catalanWords_iff.mp (Finset.mem_filter.mp hwS).1
    have h0 : w[0]'(by omega) = 1 := by
      simpa [List.head_eq_getElem] using hcat.2 (List.ne_nil_of_length_pos (by omega))
    have h1p : 1 ≤ w[1]'(by omega) := hcat.1.1 _ (List.getElem_mem (by omega : 1 < w.length))
    have h1s : w[1]'(by omega) ≤ 2 := by simpa [h0] using hcat.1.2 0 (by omega)
    rw [List.getElem?_eq_getElem (by omega : 1 < w.length)]
    have hne1 : w[1]'(by omega) ≠ 1 := fun heq ↦
      hnot (by rw [List.getElem?_eq_getElem (by omega : 1 < w.length), heq])
    simp only [Option.some.injEq]; omega
  rw [hS1, show S.filter (fun w ↦ ¬ w[1]? = some 1) = S₂ from rfl,
    ← Finset.card_filter_add_card_filter_not (s := S₂) (p := fun w ↦ 1 ∉ w.drop 1), add_assoc]
  congr 1; congr 1
  · refine (Finset.card_bij (fun u _ ↦ 1 :: u.map (· + 1)) ?_ ?_ ?_).symm
    · intro u hu; obtain ⟨huC, hqu⟩ := Finset.mem_filter.mp hu
      obtain ⟨hl, hc⟩ := mem_catalanWords_iff.mp huC
      have hne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hw1 : ¬ (1 :: u.map (· + 1))[1]? = some 1 := by
        rcases u with _ | ⟨a, _⟩
        · exact (hne rfl).elim
        · have ha : a = 1 := hc.2 (by simp); simp [ha]
      have hno1 : 1 ∉ (1 :: u.map (· + 1)).drop 1 := by
        simp only [List.drop_succ_cons, List.drop_zero, List.mem_map]
        rintro ⟨x, hx, hx1⟩; have := hc.1.1 x hx; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_catalanWords_iff.mpr ⟨by simp [hl], isCatalanWord_cons_one_map_add_one hc⟩, hqu⟩,
        hw1⟩, hno1⟩
    · exact fun _ _ _ _ h ↦
        List.map_injective_iff.mpr (fun _ _ hab ↦ by omega) (List.cons.inj h).2
    · intro w hw; obtain ⟨hw2, hno1⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwS, _⟩ := Finset.mem_filter.mp hw2
      obtain ⟨hwC, hqw⟩ := Finset.mem_filter.mp hwS
      obtain ⟨hlen, hcat⟩ := mem_catalanWords_iff.mp hwC
      have h2 : ∀ x ∈ w.tail, 2 ≤ x := fun x hx ↦ by
        have := hcat.1.1 x (List.mem_of_mem_tail hx)
        have hx' : x ∈ w.drop 1 := by simpa using hx
        have hne1 : x ≠ 1 := fun heq ↦ hno1 (heq ▸ hx')
        omega
      have hsub := isCatalanWord_tail_map_sub_one hcat (by omega) h2
      have heq := cons_one_map_sub_one_eq hcat (List.ne_nil_of_length_pos (by omega)) h2
      exact ⟨w.tail.map (· - 1), Finset.mem_filter.mpr ⟨mem_catalanWords_iff.mpr
        ⟨by simp [hlen], hsub⟩, by rwa [heq]⟩, heq⟩
  · let T := S₂.filter (fun w ↦ ¬ 1 ∉ w.drop 1)
    let retIdx (w : List ℕ) : ℕ :=
      if h : ∃ j, 1 ≤ j ∧ j < n + 2 ∧ w[j]? = some 1 then Nat.find h else 0
    have hfiber :
        T.card = ∑ k ∈ Finset.Icc 2 (n + 1), (T.filter (fun w ↦ retIdx w = k)).card := by
      refine Finset.card_eq_sum_card_fiberwise fun w hw ↦ ?_
      have hwT : w ∈ S₂.filter (fun w ↦ ¬ 1 ∉ w.drop 1) := hw
      obtain ⟨hw2, hmem1⟩ := Finset.mem_filter.mp hwT; rw [not_not] at hmem1
      obtain ⟨i, hi, hi1⟩ := List.getElem_of_mem hmem1
      have hlen : w.length = n + 2 := (mem_catalanWords_iff.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).1).1
      have hi' : 1 + i < n + 2 := by simp only [List.length_drop] at hi; omega
      have hex : ∃ j, 1 ≤ j ∧ j < n + 2 ∧ w[j]? = some 1 :=
        ⟨1 + i, by omega, hi', List.getElem?_eq_some_iff.mpr
          ⟨by omega, by simpa [Nat.add_comm] using hi1⟩⟩
      obtain ⟨hk1, hkn, hwk⟩ := Nat.find_spec hex
      have hne1 : Nat.find hex ≠ 1 := fun h1 ↦ by
        have hw2' := hS₂_2 w hw2; rw [← h1] at hw2'; rw [hw2'] at hwk; simp at hwk
      simp only [Finset.mem_coe, Finset.mem_Icc, retIdx, hex, ↓reduceDIte]; omega
    rw [hfiber]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    refine (Finset.card_bij (fun p _ ↦ (1 :: p.1.map (· + 1)) ++ p.2) ?_ ?_ ?_).symm
    · rintro ⟨u, v⟩ hp; obtain ⟨huv, hq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      dsimp only at hu hv
      obtain ⟨hul, huc⟩ := mem_catalanWords_iff.mp hu
      obtain ⟨hvl, hvc⟩ := mem_catalanWords_iff.mp hv
      have hu0 : u[0]'(by omega) = 1 := by
        simpa [List.head_eq_getElem] using huc.2 (List.ne_nil_of_length_pos (by omega))
      have hv0 : v[0]'(by omega) = 1 := by
        simpa [List.head_eq_getElem] using hvc.2 (List.ne_nil_of_length_pos (by omega))
      let w := (1 :: u.map (· + 1)) ++ v
      have hwl : w.length = n + 2 := by simp [w, hul, hvl]; omega
      have hwc := isCatalanWord_append_catalan
        (isCatalanWord_cons_one_map_add_one huc) hvc (by simp)
      have hw1 : ¬ w[1]? = some 1 := by
        have hl1 : 1 < (1 :: u.map (· + 1)).length := by simp [hul]; omega
        rw [List.getElem?_eq_getElem (by omega : 1 < w.length)]
        have heq1 : w[1]'(by omega) = (1 :: u.map (· + 1))[1]'hl1 := List.getElem_append_left hl1
        simp only [heq1, List.getElem_cons_succ, List.getElem_map, hu0, Option.some.injEq]; omega
      have hmem1 : ¬ 1 ∉ w.drop 1 := by
        rw [not_not, show w.drop 1 = u.map (· + 1) ++ v by simp [w]]
        exact List.mem_append_right _ (by rw [← hv0]; exact List.getElem_mem _)
      have hplen : (1 :: u.map (· + 1)).length = k := by simp [hul]; omega
      have hwk : w[k]? = some 1 := List.getElem?_eq_some_iff.mpr ⟨by omega, by
        have hget := List.getElem_append_right (bs := v)
          (by omega : (1 :: u.map (· + 1)).length ≤ k) (h₂ := by
            show k < ((1 :: u.map (· + 1)) ++ v).length
            rw [List.length_append, hplen, hvl]; omega)
        change ((1 :: u.map (· + 1)) ++ v)[k]'_ = 1
        rw [hget]; simp [hplen, hv0]⟩
      have hex : ∃ j, 1 ≤ j ∧ j < n + 2 ∧ w[j]? = some 1 := ⟨k, by omega, by omega, hwk⟩
      have hret : retIdx w = k := by
        simp only [retIdx, hex, ↓reduceDIte]
        refine (Nat.find_eq_iff hex).mpr ⟨⟨by omega, by omega, hwk⟩, fun j hj ⟨hj1, _, hjw⟩ ↦ ?_⟩
        have hjlt : j < (1 :: u.map (· + 1)).length := by omega
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have heqj : w[j' + 1]'(by omega) = (1 :: u.map (· + 1))[j' + 1]'hjlt :=
          List.getElem_append_left hjlt
        obtain ⟨_, hjw''⟩ := List.getElem?_eq_some_iff.mp hjw
        rw [heqj] at hjw''
        simp only [List.getElem_cons_succ, List.getElem_map] at hjw''
        have := huc.1.1 _ (List.getElem_mem (by simp [hplen] at hjlt; omega : j' < u.length))
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_catalanWords_iff.mpr ⟨hwl, hwc⟩, hq⟩, hw1⟩, hmem1⟩, hret⟩
    · rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
      have hu₁ :=
        (mem_catalanWords_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₁).1).1).1
      have hu₂ :=
        (mem_catalanWords_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp h₂).1).1).1
      have hlen_eq : (1 :: u₁.map (· + 1)).length = (1 :: u₂.map (· + 1)).length := by
        simp [hu₁, hu₂]
      exact Prod.ext (List.map_injective_iff.mpr (fun _ _ hab ↦ by omega)
        (List.cons.inj (List.append_inj_left heq hlen_eq)).2) (List.append_inj_right heq hlen_eq)
    · intro w hw; obtain ⟨hwT, hret⟩ := Finset.mem_filter.mp hw
      obtain ⟨hw2, hmem1⟩ := Finset.mem_filter.mp hwT; rw [not_not] at hmem1
      obtain ⟨hwS, _⟩ := Finset.mem_filter.mp hw2
      obtain ⟨hwC, hqw⟩ := Finset.mem_filter.mp hwS
      obtain ⟨hlen, hcat⟩ := mem_catalanWords_iff.mp hwC
      obtain ⟨i, hi, hi1⟩ := List.getElem_of_mem hmem1
      have hi' : 1 + i < n + 2 := by simp only [List.length_drop] at hi; omega
      have hex : ∃ j, 1 ≤ j ∧ j < n + 2 ∧ w[j]? = some 1 :=
        ⟨1 + i, by omega, hi', List.getElem?_eq_some_iff.mpr
          ⟨by omega, by simpa [Nat.add_comm] using hi1⟩⟩
      simp only [retIdx, hex, ↓reduceDIte] at hret
      have hspec := Nat.find_spec hex; rw [hret] at hspec
      have htake_cat := isCatalanWord_take hcat (by omega : 1 ≤ k)
      have htake_len : (w.take k).length = k := List.length_take_of_le (by omega)
      have h2 : ∀ x ∈ (w.take k).tail, 2 ≤ x := fun x hx ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (by simpa using hx : x ∈ (w.take k).drop 1)
        have hj1 : 1 + j < k := by simp only [List.length_drop, htake_len] at hj; omega
        have hjw : 1 + j < w.length := by omega
        rw [List.getElem_drop, List.getElem_take]
        have hpos := hcat.1.1 _ (List.getElem_mem hjw)
        have hne1 : w[1 + j]'hjw ≠ 1 := fun heq ↦
          (Nat.find_min hex (by rw [hret]; exact hj1))
            ⟨by omega, by omega, List.getElem?_eq_some_iff.mpr ⟨hjw, heq⟩⟩
        omega
      let u := ((w.take k).tail).map (· - 1); let v := w.drop k
      have hu_cat := isCatalanWord_tail_map_sub_one htake_cat (by omega) h2
      have htake_eq : 1 :: u.map (· + 1) = w.take k :=
        cons_one_map_sub_one_eq htake_cat (List.ne_nil_of_length_pos (by omega)) h2
      have hwk := List.getElem?_eq_some_iff.mp hspec.2.2
      have hv_cat : IsCatalanWord v := ⟨⟨fun x hx ↦ hcat.1.1 x (List.mem_of_mem_drop hx),
        fun i hi ↦ by
          have hik : k + i + 1 < w.length := by simp only [v, List.length_drop] at hi; omega
          simpa [v, List.getElem_drop, show k + (i + 1) = k + i + 1 by omega] using
            hcat.1.2 (k + i) hik⟩,
        fun _ ↦ by rw [List.head_eq_getElem_zero]; simpa [v] using hwk.2⟩
      have hw_eq : (1 :: u.map (· + 1)) ++ v = w := by rw [htake_eq, List.take_append_drop]
      have hu_len : u.length = k - 1 := by rw [List.length_map, List.length_tail, htake_len]
      refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_catalanWords_iff.mpr ⟨hu_len, hu_cat⟩,
          mem_catalanWords_iff.mpr ⟨by simp [v, hlen], hv_cat⟩⟩, by rwa [hw_eq]⟩, hw_eq⟩

/-! ### Direct enumerations for `1-1-2`, `1-2-1`, `1-2-3`, and `1-2-2` -/

private lemma avoidsClassical3_112_append_one {u : List ℕ} (hpos : ∀ x ∈ u, 1 ≤ x) :
    AvoidsClassical3 1 1 2 (u ++ [1]) ↔ AvoidsClassical3 1 1 2 u := by
  constructor
  · intro h ⟨i, j, k, hij, hjk, hk, hiso⟩
    apply h ⟨i, j, k, hij, hjk, by simp; omega, ?_⟩
    simpa [List.getElem_append_left (Nat.lt_trans (Nat.lt_trans hij hjk) hk),
      List.getElem_append_left (Nat.lt_trans hjk hk), List.getElem_append_left hk] using hiso
  · intro h ⟨i, j, k, hij, hjk, hk, hiso⟩
    simp only [List.length_append, List.length_singleton] at hk
    have hjk_lt : (u ++ [1])[j] < (u ++ [1])[k] := hiso.2.2.2.2.1.mpr (by omega)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk_lt | hk_eq
    · apply h ⟨i, j, k, hij, hjk, hk_lt, ?_⟩
      simpa [List.getElem_append_left (Nat.lt_trans (Nat.lt_trans hij hjk) hk_lt),
        List.getElem_append_left (Nat.lt_trans hjk hk_lt), List.getElem_append_left hk_lt]
        using hiso
    · have hk1 : (u ++ [1])[k] = 1 := by simp [hk_eq]
      have hj1 : 1 ≤ (u ++ [1])[j] := by
        rw [List.getElem_append_left (by omega)]
        exact hpos _ (List.getElem_mem _)
      omega

private lemma avoidsClassical3_112_cons_one_map_add_one {u : List ℕ} (hpos : ∀ x ∈ u, 1 ≤ x) :
    AvoidsClassical3 1 1 2 (1 :: u.map (· + 1)) ↔ AvoidsClassical3 1 1 2 u := by
  constructor
  · intro h; exact avoidsClassical3_map_add_one.mp (avoidsClassical3_tail h)
  · intro h ⟨i, j, k, hij, hjk, hk, hiso⟩
    rcases i with _ | i'
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hj' : j' < u.length := by simp only [List.length_cons, List.length_map] at hk; omega
      have hij_eq := hiso.eq_first_second.mpr rfl
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map] at hij_eq
      have hposj := hpos _ (List.getElem_mem hj'); omega
    · have htail : AvoidsClassical3 1 1 2 (u.map (· + 1)) := avoidsClassical3_map_add_one.mpr h
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact htail ⟨i', j', k', by omega, by omega, by simpa using hk, by simpa using hiso⟩

private lemma avoids112_tail_ge2 {n : ℕ} {w : List ℕ} (hlen : w.length = n + 1)
    (hcat : IsCatalanWord w) (hav : AvoidsClassical3 1 1 2 w)
    (hlast : w.getLast? ≠ some 1) : ∀ x ∈ w.tail, 2 ≤ x := by
  intro x hx
  have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
  rcases w with _ | ⟨a, ws⟩
  · simp at hlen
  · have ha : a = 1 := hcat.2 hw_ne; subst ha
    have hn_len : n < (1 :: ws).length := by omega
    have hlast2 : 2 ≤ (1 :: ws)[n]'hn_len := by
      have h1 := hcat.1.1 _ (List.getElem_mem hn_len)
      have hgl : (1 :: ws).getLast? = some ((1 :: ws)[n]'hn_len) := by
        rw [List.getLast?_eq_some_getLast hw_ne, List.getLast_eq_getElem hw_ne]
        congr 1; simp [hlen]
      by_contra hlt; exact hlast (by simpa [show (1 :: ws)[n]'hn_len = 1 by omega] using hgl)
    simp only [List.tail_cons] at hx; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    by_contra hx1
    have hpos : 1 ≤ ws[j] := hcat.1.1 _ (List.mem_cons_of_mem 1 (List.getElem_mem hj))
    have hwsj : ws[j] = 1 := by omega
    have hlt : j + 1 < n := by
      simp only [List.length_cons] at hlen; by_contra hge
      have hjn : j + 1 = n := by omega
      have hwn : (1 :: ws)[n]'hn_len = (1 :: ws)[j + 1]'(by omega) := by congr 1; exact hjn.symm
      have hwn1 : (1 :: ws)[n]'hn_len = 1 := by simpa [hwsj] using hwn
      omega
    apply hav ⟨0, j + 1, n, by omega, hlt, hn_len, ?_⟩
    have hiso : IsTripleOrderIso 1 1 ((1 :: ws)[n]'hn_len) 1 1 2 := by
      rw [isTripleOrderIso_iff]; omega
    simpa [hwsj] using hiso

private lemma cClassical3_112_succ {n : ℕ} (hn : 1 ≤ n) :
    cClassical3 1 1 2 (n + 1) = 2 * cClassical3 1 1 2 n := by
  classical
  let A := catalanAvoidClassical3 1 1 2 (n + 1)
  have hsplit :=
    Finset.card_filter_add_card_filter_not (s := A) (p := fun w ↦ w.getLast? = some 1)
  have h1 : (A.filter (fun w ↦ w.getLast? = some 1)).card = cClassical3 1 1 2 n := by
    rw [cClassical3_eq_card]
    refine (Finset.card_bij (fun u _ ↦ u ++ [1]) ?_ ?_ ?_).symm
    · intro u hu; obtain ⟨hl, hc, ha⟩ := mem_catalanAvoidClassical3_iff.mp hu
      have hne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hl1 := hc.1.1 _ (List.getLast_mem hne)
      exact Finset.mem_filter.mpr ⟨mem_catalanAvoidClassical3_iff.mpr ⟨by simp [hl],
        (isCatalanWord_concat_iff hne 1).mpr ⟨hc, by omega, by omega⟩,
        (avoidsClassical3_112_append_one hc.1.1).mpr ha⟩, by simp⟩
    · exact fun _ _ _ _ h ↦ List.append_cancel_right h
    · intro w hw; obtain ⟨hwA, hlast⟩ := Finset.mem_filter.mp hw
      obtain ⟨hlen, hcat, hav⟩ := mem_catalanAvoidClassical3_iff.mp hwA
      have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hl : w.getLast hw_ne = 1 := by
        have := List.getLast?_eq_some_getLast hw_ne; rw [hlast] at this
        exact (Option.some_inj.mp this).symm
      exact ⟨w.dropLast, mem_catalanAvoidClassical3_iff.mpr ⟨by simp [hlen],
        isCatalanWord_dropLast hcat, avoidsClassical3_dropLast hav⟩,
        by simpa [hl] using List.dropLast_append_getLast hw_ne⟩
  have h2 : (A.filter (fun w ↦ ¬ w.getLast? = some 1)).card = cClassical3 1 1 2 n := by
    rw [cClassical3_eq_card]
    refine (Finset.card_bij (fun u _ ↦ 1 :: u.map (· + 1)) ?_ ?_ ?_).symm
    · intro u hu; obtain ⟨hl, hc, ha⟩ := mem_catalanAvoidClassical3_iff.mp hu
      have hne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hl1 := hc.1.1 _ (List.getLast_mem hne)
      have hne_last : (1 :: u.map (· + 1)).getLast? ≠ some 1 := by
        have hm_ne : u.map (· + 1) ≠ [] := by simp [hne]
        rw [List.getLast?_cons_of_ne_nil hm_ne, List.getLast?_eq_some_getLast hm_ne,
          List.getLast_map]
        simp only [ne_eq, Option.some.injEq]; omega
      exact Finset.mem_filter.mpr ⟨mem_catalanAvoidClassical3_iff.mpr ⟨by simp [hl],
        isCatalanWord_cons_one_map_add_one hc,
        (avoidsClassical3_112_cons_one_map_add_one hc.1.1).mpr ha⟩, hne_last⟩
    · exact fun _ _ _ _ h ↦
        List.map_injective_iff.mpr (fun _ _ hab ↦ by omega) (List.cons.inj h).2
    · intro w hw; obtain ⟨hwA, hlast⟩ := Finset.mem_filter.mp hw
      obtain ⟨hlen, hcat, hav⟩ := mem_catalanAvoidClassical3_iff.mp hwA
      have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
      have htail2 := avoids112_tail_ge2 hlen hcat hav hlast
      have hsub := isCatalanWord_tail_map_sub_one hcat (by omega) htail2
      have heq := cons_one_map_sub_one_eq hcat hw_ne htail2
      exact ⟨w.tail.map (· - 1), mem_catalanAvoidClassical3_iff.mpr ⟨by simp [hlen], hsub,
        (avoidsClassical3_112_cons_one_map_add_one hsub.1.1).mp (by rwa [heq])⟩, heq⟩
  rw [cClassical3_eq_card]
  change A.card = 2 * cClassical3 1 1 2 n
  rw [← hsplit, h1, h2, two_mul]

/-- Explicit count `c_n(1-1-2) = 2 ^ (n - 1)` for `1 ≤ n`. -/
theorem cClassical3_112_eq {n : ℕ} (hn : 1 ≤ n) :
    cClassical3 1 1 2 n = 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => rw [cClassical3_eq_card, catalanAvoidClassical3_one]; simp
  | succ k ih =>
    rw [cClassical3_112_succ (by omega), ih (by omega)]; simp [Nat.pow_succ, Nat.mul_comm]

private lemma avoidsClassical3_121_cons_one {u : List ℕ} (hu : IsCatalanWord u) :
    AvoidsClassical3 1 2 1 (1 :: u) ↔ AvoidsClassical3 1 2 1 u := by
  constructor
  · exact avoidsClassical3_tail
  · intro h ⟨i, j, k, hij, hjk, hk, hiso⟩
    rcases i with _ | i'
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk' : k' < u.length := by simpa using hk
      have hj' : j' < u.length := by omega
      have hik_eq := hiso.eq_first_third.mpr rfl
      have hposk := hu.1.1 _ (List.getElem_mem hk')
      have hij_lt : 1 < u[j']'hj' := by simpa using hiso.1.mpr (by omega)
      have hu0 : u[0]'(by omega) = 1 := by
        simpa [List.head_eq_getElem] using hu.2 (List.ne_nil_of_length_pos (by omega))
      have hj0 : 0 < j' := by
        by_contra hz
        have h0 : j' = 0 := by omega
        subst h0
        omega
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hik_eq
      exact h ⟨0, j', k', hj0, by omega, hk', by rw [isTripleOrderIso_iff]; omega⟩
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact h ⟨i', j', k', by omega, by omega, by simpa using hk, by simpa using hiso⟩

private lemma avoidsClassical3_121_cons_one_map_add_one {u : List ℕ} (hu : IsCatalanWord u) :
    AvoidsClassical3 1 2 1 (1 :: u.map (· + 1)) ↔ AvoidsClassical3 1 2 1 u := by
  constructor
  · intro h; exact avoidsClassical3_map_add_one.mp (avoidsClassical3_tail h)
  · intro h ⟨i, j, k, hij, hjk, hk, hiso⟩
    rcases i with _ | i'
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk' : k' < u.length := by simp only [List.length_cons, List.length_map] at hk; omega
      have hik_eq := hiso.eq_first_third.mpr rfl
      have hposk := hu.1.1 _ (List.getElem_mem hk')
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_map] at hik_eq
      omega
    · have htail := avoidsClassical3_map_add_one.mpr h
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact htail ⟨i', j', k', by omega, by omega, by simpa using hk, by simpa using hiso⟩

/-- Explicit count `c_n(1-2-1) = 2 ^ (n - 1)` for `1 ≤ n`. -/
theorem cClassical3_121_eq {n : ℕ} (hn : 1 ≤ n) :
    cClassical3 1 2 1 n = 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => rw [cClassical3_eq_card, catalanAvoidClassical3_one]; simp
  | succ k ih =>
    have hs := card_catalanWords_filter_split (n := k) (Q := AvoidsClassical3 1 2 1)
      fun u _ hc ↦ avoidsClassical3_121_cons_one hc
    have ht2 : ((catalanWords (k + 1)).filter
        (fun u ↦ AvoidsClassical3 1 2 1 (1 :: u.map (· + 1)))).card =
        cClassical3 1 2 1 (k + 1) := by
      rw [cClassical3_eq_card, catalanAvoidClassical3_eq_filter]
      congr 1; exact Finset.filter_congr fun _ hu ↦
        avoidsClassical3_121_cons_one_map_add_one (mem_catalanWords_iff.mp hu).2
    have ht3 : ∀ m ∈ Finset.Icc 2 (k + 1),
        (((catalanWords (m - 1)) ×ˢ (catalanWords (k + 2 - m))).filter
          (fun p ↦ AvoidsClassical3 1 2 1 ((1 :: p.1.map (· + 1)) ++ p.2))).card = 0 := by
      intro m hm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨u, v⟩ huv hav
      obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
      dsimp only at hu hv
      obtain ⟨hul, huc⟩ := mem_catalanWords_iff.mp hu
      obtain ⟨hvl, hvc⟩ := mem_catalanWords_iff.mp hv
      rw [Finset.mem_Icc] at hm
      have hu0 : u[0]'(by omega) = 1 := by
        simpa [List.head_eq_getElem] using huc.2 (List.ne_nil_of_length_pos (by omega))
      have hv0 : v[0]'(by omega) = 1 := by
        simpa [List.head_eq_getElem] using hvc.2 (List.ne_nil_of_length_pos (by omega))
      have hplen : (1 :: u.map (· + 1)).length = m := by simp [hul]; omega
      have hwlen : ((1 :: u.map (· + 1)) ++ v).length = k + 2 := by
        rw [List.length_append, hplen, hvl]; omega
      have hw0 : ((1 :: u.map (· + 1)) ++ v)[0]'(by omega) = 1 := rfl
      have hw1 : ((1 :: u.map (· + 1)) ++ v)[1]'(by omega) = 2 := by
        rw [List.getElem_append_left (by omega : 1 < (1 :: u.map (· + 1)).length)]; simp [hu0]
      have hwm : ((1 :: u.map (· + 1)) ++ v)[m]'(by omega) = 1 := by
        rw [List.getElem_append_right (by omega : (1 :: u.map (· + 1)).length ≤ m)]
        simp [hplen, hv0]
      dsimp only at hav
      exact hav ⟨0, 1, m, by omega, by omega, by omega, by rw [isTripleOrderIso_iff]; omega⟩
    have hc1 : ((catalanWords (k + 1)).filter (AvoidsClassical3 1 2 1)).card =
        cClassical3 1 2 1 (k + 1) := by
      rw [cClassical3_eq_card, catalanAvoidClassical3_eq_filter]
    have hc : cClassical3 1 2 1 (k + 2) = 2 * cClassical3 1 2 1 (k + 1) := by
      rw [cClassical3_eq_card (1) (2) (1) (k + 2), catalanAvoidClassical3_eq_filter]
      rw [hs, ht2, hc1, Finset.sum_eq_zero ht3, add_zero, ← two_mul]
    rw [hc, ih (by omega)]; simp [Nat.pow_succ, Nat.mul_comm]

private lemma avoidsClassical3_123_iff_le_two {w : List ℕ} (hw : IsCatalanWord w) :
    AvoidsClassical3 1 2 3 w ↔ ∀ x ∈ w, x ≤ 2 := by
  constructor
  · intro hav x hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    by_contra hgt; have hk2 : 2 < w[k] := by omega
    obtain ⟨j, hjk, hjeq⟩ := exists_lt_eq_of_isCatalanWord hw hk (by omega) hk2
    have hw0 : w[0] = 1 := by
      simpa [List.head_eq_getElem] using hw.2 (List.ne_nil_of_length_pos (by omega))
    have hj0 : 0 < j := by
      by_contra hjz
      have hj0' : j = 0 := by omega
      subst hj0'
      omega
    exact hav ⟨0, j, k, hj0, hjk, hk, by rw [isTripleOrderIso_iff]; omega⟩
  · intro hle ⟨i, j, k, hij, hjk, hk, hiso⟩
    have hij_lt : w[i] < w[j] := hiso.1.mpr (by omega)
    have hjk_lt : w[j] < w[k] := hiso.2.2.2.2.1.mpr (by omega)
    have hi1 : 1 ≤ w[i] := hw.1.1 _ (List.getElem_mem (by omega))
    have hk2 : w[k] ≤ 2 := hle _ (List.getElem_mem hk); omega

/-- Explicit count `c_n(1-2-3) = 2 ^ (n - 1)` for `1 ≤ n`. -/
theorem cClassical3_123_eq {n : ℕ} (hn : 1 ≤ n) :
    cClassical3 1 2 3 n = 2 ^ (n - 1) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let e : {w : List ℕ // w ∈ catalanAvoidClassical3 1 2 3 (k + 1)} ≃ (Fin k → Bool) :=
    { toFun := fun ⟨w, hw⟩ i ↦
        have hlen := (mem_catalanAvoidClassical3_iff.mp hw).1
        decide (w[i.1 + 1]'(by omega) = 2)
      invFun := fun f ↦
        let w := 1 :: List.ofFn (fun i : Fin k ↦ if f i then 2 else 1)
        have hcat : IsCatalanWord w := by
          refine ⟨⟨fun x hx ↦ ?_, fun i hi ↦ ?_⟩, fun _ ↦ rfl⟩
          · rcases List.mem_cons.mp hx with rfl | hx'
            · omega
            · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx'; cases f j <;> simp
          · have hwle : ∀ j, (hj : j < w.length) → 1 ≤ w[j]'hj ∧ w[j]'hj ≤ 2 := fun j hj ↦ by
              cases j with
              | zero => simp [w]
              | succ j' =>
                simp only [w, List.getElem_cons_succ, List.getElem_ofFn]
                cases f ⟨j', by simp [w] at hj; omega⟩ <;> simp
            have h1 := hwle i (by omega); have h2 := hwle (i + 1) hi; omega
        have hav : AvoidsClassical3 1 2 3 w :=
          (avoidsClassical3_123_iff_le_two hcat).mpr fun x hx ↦ by
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx'; cases f j <;> simp
        ⟨w, mem_catalanAvoidClassical3_iff.mpr ⟨by simp [w], hcat, hav⟩⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        obtain ⟨hlen, hcat, hav⟩ := mem_catalanAvoidClassical3_iff.mp hw
        have hle := (avoidsClassical3_123_iff_le_two hcat).mp hav
        have hw0 : w[0]'(by omega) = 1 := by
          simpa [List.head_eq_getElem] using hcat.2 (List.ne_nil_of_length_pos (by omega))
        ext1; refine List.ext_getElem (by simp [hlen]) fun j hj1 hj2 ↦ ?_
        cases j with
        | zero => exact hw0.symm
        | succ j' =>
          have h1 := hcat.1.1 _ (List.getElem_mem (by omega : j' + 1 < w.length))
          have h2 := hle _ (List.getElem_mem (by omega : j' + 1 < w.length))
          simp only [List.getElem_cons_succ, List.getElem_ofFn]
          by_cases h2w : w[j' + 1]'(by omega) = 2
          · simp [h2w]
          · have h1w : w[j' + 1]'(by omega) = 1 := by omega
            simpa [h2w] using h1w.symm
      right_inv := fun f ↦ by
        ext i; simp only [List.getElem_cons_succ, List.getElem_ofFn]
        cases f i <;> simp }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
  rw [cClassical3_eq_card]
  exact hc

private lemma avoidsClassical3_122_iff_distinct_ge_two {w : List ℕ} (hw : IsCatalanWord w) :
    AvoidsClassical3 1 2 2 w ↔
      ∀ i j : ℕ, (hij : i < j) → (hj : j < w.length) →
        2 ≤ w[i]'(Nat.lt_trans hij hj) → w[i]'(Nat.lt_trans hij hj) ≠ w[j]'hj := by
  constructor
  · intro hav i j hij hj hi2 heq
    have hw0 : w[0] = 1 := by
      simpa [List.head_eq_getElem] using hw.2 (List.ne_nil_of_length_pos (by omega))
    have hi0 : 0 < i := by
      by_contra hiz
      have hi0' : i = 0 := by omega
      subst hi0'
      omega
    exact hav ⟨0, i, j, hi0, hij, hj, by rw [isTripleOrderIso_iff]; omega⟩
  · intro hdist ⟨i, j, k, hij, hjk, hk, hiso⟩
    have hij_lt : w[i] < w[j] := hiso.1.mpr (by omega)
    have hjk_eq : w[j] = w[k] := hiso.eq_second_third.mpr rfl
    have hi1 : 1 ≤ w[i] := hw.1.1 _ (List.getElem_mem (by omega))
    exact hdist j k hjk hk (by omega) hjk_eq

private lemma avoidsClassical3_122_cons_one {u : List ℕ} (hu : IsCatalanWord u) :
    AvoidsClassical3 1 2 2 (1 :: u) ↔ AvoidsClassical3 1 2 2 u := by
  rw [avoidsClassical3_122_iff_distinct_ge_two (isCatalanWord_cons_one hu),
    avoidsClassical3_122_iff_distinct_ge_two hu]
  constructor
  · intro h i j hij hj hi2
    exact h (i + 1) (j + 1) (by omega) (by simpa using hj) (by simpa using hi2)
  · intro h i j hij hj hi2; rcases i with _ | i'
    · simp at hi2
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      exact h i' j' (by omega) (by simpa using hj) (by simpa using hi2)

private lemma avoidsClassical3_122_cons_one_map_add_one {u : List ℕ} (hu : IsCatalanWord u) :
    AvoidsClassical3 1 2 2 (1 :: u.map (· + 1)) ↔
      ∀ i j : ℕ, (hij : i < j) → (hj : j < u.length) →
        u[i]'(Nat.lt_trans hij hj) ≠ u[j]'hj := by
  rw [avoidsClassical3_122_iff_distinct_ge_two (isCatalanWord_cons_one_map_add_one hu)]
  constructor
  · intro h i j hij hj heq
    have hpos := hu.1.1 _ (List.getElem_mem (Nat.lt_trans hij hj))
    exact h (i + 1) (j + 1) (by omega) (by simp [hj]) (by simp; omega) (by simp [heq])
  · intro h i j hij hj hi2 heq
    rcases i with _ | i'
    · simp at hi2
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [List.length_cons, List.length_map, Nat.add_lt_add_iff_right] at hj
      simp only [List.getElem_cons_succ, List.getElem_map] at heq
      exact h i' j' (by omega) hj (by omega)

private lemma range_add_one_mem_catalanWords (m : ℕ) :
    (List.range m).map (· + 1) ∈ catalanWords m := by
  refine mem_catalanWords_iff.mpr ⟨by simp, ⟨⟨fun x hx ↦ ?_, fun i hi ↦ ?_⟩, fun hne ↦ ?_⟩⟩
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; omega
  · simp
  · cases m with | zero => simp at hne | succ m' => simp [List.range_succ_eq_map]

private lemma eq_range_add_one_of_pairwise_ne {u : List ℕ} (hu : IsCatalanWord u)
    (hdist : ∀ i j : ℕ, (hij : i < j) → (hj : j < u.length) →
      u[i]'(Nat.lt_trans hij hj) ≠ u[j]'hj) :
    u = (List.range u.length).map (· + 1) := by
  have hval :
      ∀ t : ℕ, (ht : t < u.length) → ∀ k, (hk : k ≤ t) → u[k]'(by omega) = k + 1 := by
    intro t; induction t with
    | zero =>
      intro ht k hk; have hk0 : k = 0 := by omega
      subst hk0; simpa [List.head_eq_getElem] using hu.2 (List.ne_nil_of_length_pos (by omega))
    | succ t ih =>
      intro ht k hk
      have iht := ih (by omega)
      rcases Nat.lt_or_eq_of_le hk with hk' | rfl
      · exact iht k (Nat.le_of_lt_succ hk')
      · have hpos := hu.1.1 _ (List.getElem_mem ht)
        have hstep := hu.1.2 t ht
        have hut := iht t le_rfl
        by_contra hne
        have hle : u[t + 1]'ht ≤ t + 1 := by omega
        have hr_eq := iht (u[t + 1]'ht - 1) (by omega)
        exact hdist (u[t + 1]'ht - 1) (t + 1) (by omega) ht (by omega)
  refine List.ext_getElem (by simp) fun k hk _ ↦ ?_
  rw [List.getElem_map, List.getElem_range]; exact hval k hk k le_rfl

/-- Explicit count `c_n(1-2-2) = Nat.choose n 2 + 1` for `1 ≤ n`. -/
theorem cClassical3_122_eq {n : ℕ} (hn : 1 ≤ n) :
    cClassical3 1 2 2 n = Nat.choose n 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => rw [cClassical3_eq_card, catalanAvoidClassical3_one]; simp
  | succ k ih =>
    have hs := card_catalanWords_filter_split (n := k) (Q := AvoidsClassical3 1 2 2)
      fun u _ hc ↦ avoidsClassical3_122_cons_one hc
    have ht2_set : ((catalanWords (k + 1)).filter
        (fun u ↦ AvoidsClassical3 1 2 2 (1 :: u.map (· + 1)))) =
        {(List.range (k + 1)).map (· + 1)} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hav⟩; obtain ⟨hul, huc⟩ := mem_catalanWords_iff.mp hu
        rw [← hul]; exact eq_range_add_one_of_pairwise_ne huc
          ((avoidsClassical3_122_cons_one_map_add_one huc).mp hav)
      · rintro rfl; refine ⟨range_add_one_mem_catalanWords (k + 1), ?_⟩
        exact (avoidsClassical3_122_cons_one_map_add_one
          (mem_catalanWords_iff.mp (range_add_one_mem_catalanWords (k + 1))).2).mpr
          fun i j hij hj ↦ by simp only [List.getElem_map, List.getElem_range]; omega
    have ht3 : ∀ m ∈ Finset.Icc 2 (k + 1),
        (((catalanWords (m - 1)) ×ˢ (catalanWords (k + 2 - m))).filter
          (fun p ↦ AvoidsClassical3 1 2 2 ((1 :: p.1.map (· + 1)) ++ p.2))).card = 1 := by
      intro m hm; rw [Finset.mem_Icc] at hm
      have hset : ((catalanWords (m - 1)) ×ˢ (catalanWords (k + 2 - m))).filter
            (fun p ↦ AvoidsClassical3 1 2 2 ((1 :: p.1.map (· + 1)) ++ p.2)) =
          {((List.range (m - 1)).map (· + 1), List.replicate (k + 2 - m) 1)} := by
        ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hu, hv⟩, hav⟩
          obtain ⟨hul, huc⟩ := mem_catalanWords_iff.mp hu
          obtain ⟨hvl, hvc⟩ := mem_catalanWords_iff.mp hv
          have hu_av : AvoidsClassical3 1 2 2 (1 :: u.map (· + 1)) := by
            intro ⟨a, b, c, hab, hbc, hc, hiso⟩
            have hc' : c < ((1 :: u.map (· + 1)) ++ v).length := by
              rw [List.length_append]; omega
            refine hav ⟨a, b, c, hab, hbc, hc', ?_⟩
            rw [List.getElem_append_left (Nat.lt_trans (Nat.lt_trans hab hbc) hc),
              List.getElem_append_left (Nat.lt_trans hbc hc), List.getElem_append_left hc]
            exact hiso
          have hu_eq : u = (List.range (m - 1)).map (· + 1) := by
            rw [← hul]; exact eq_range_add_one_of_pairwise_ne huc
              ((avoidsClassical3_122_cons_one_map_add_one huc).mp hu_av)
          have hle1 : ∀ x ∈ v, x ≤ 1 := fun x hx ↦ by
            by_contra hgt; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
            have hv0 : v[0]'(by omega) = 1 := by
              simpa [List.head_eq_getElem] using hvc.2 (List.ne_nil_of_length_pos (by omega))
            obtain ⟨r, hr, hvr⟩ : ∃ r, ∃ (hr : r < v.length), v[r]'hr = 2 := by
              by_cases h2 : v[j]'hj = 2
              · exact ⟨j, hj, h2⟩
              · obtain ⟨r, hrl, hwr⟩ :=
                  exists_lt_eq_of_isCatalanWord hvc hj (by omega) (by omega : 2 < v[j]'hj)
                exact ⟨r, Nat.lt_trans hrl hj, hwr⟩
            have hr0 : 0 < r := by
              by_contra hz
              have h0 : r = 0 := by omega
              simp [h0] at hvr; omega
            have hu0 : u[0]'(by omega) = 1 := by
              simpa [List.head_eq_getElem] using huc.2 (List.ne_nil_of_length_pos (by omega))
            have hplen : (1 :: u.map (· + 1)).length = m := by simp [hul]; omega
            have hwlen : ((1 :: u.map (· + 1)) ++ v).length = k + 2 := by
              rw [List.length_append, hplen, hvl]; omega
            have hw0 : ((1 :: u.map (· + 1)) ++ v)[0]'(by omega) = 1 := rfl
            have hw1 : ((1 :: u.map (· + 1)) ++ v)[1]'(by omega) = 2 := by
              rw [List.getElem_append_left (by omega : 1 < (1 :: u.map (· + 1)).length)]
              simp [hu0]
            have hwmr : ((1 :: u.map (· + 1)) ++ v)[m + r]'(by omega) = 2 := by
              rw [List.getElem_append_right (by omega : (1 :: u.map (· + 1)).length ≤ m + r)]
              simp [hplen, hvr]
            exact hav ⟨0, 1, m + r, by omega, by omega, by omega,
              by rw [isTripleOrderIso_iff]; omega⟩
          have hv_eq : v = List.replicate (k + 2 - m) 1 := by
            rw [← hvl]; exact List.ext_getElem (by simp) fun i hi _ ↦ by
              have := hvc.1.1 _ (List.getElem_mem hi); have := hle1 _ (List.getElem_mem hi)
              simp [List.getElem_replicate]; omega
          exact ⟨hu_eq, hv_eq⟩
        · rintro ⟨rfl, rfl⟩
          refine ⟨⟨range_add_one_mem_catalanWords (m - 1), ?_⟩,
            fun ⟨a, b, c, hab, hbc, hc, hiso⟩ ↦ ?_⟩
          · refine mem_catalanWords_iff.mpr
              ⟨List.length_replicate, ⟨⟨fun x hx ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩⟩
            · simp only [List.mem_replicate] at hx; omega
            · simp only [List.length_replicate] at hi; simp [List.getElem_replicate]
            · intro hne
              obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k + 2 - m ≠ 0)
              simp [hd]
          · have hplen :
                (1 :: ((List.range (m - 1)).map (· + 1)).map (· + 1)).length = m := by
              simp; omega
            have hw_get :
                ∀ i, (hi : i < (1 :: ((List.range (m - 1)).map (· + 1)).map (· + 1) ++
                    List.replicate (k + 2 - m) 1).length) →
                  (1 :: ((List.range (m - 1)).map (· + 1)).map (· + 1) ++
                    List.replicate (k + 2 - m) 1)[i]'hi = if i < m then i + 1 else 1 := by
              intro i hi; split_ifs with him
              · rw [List.getElem_append_left (by omega)]
                cases i with | zero => simp | succ i' => simp
              · rw [List.getElem_append_right (by omega)]; simp
            have hbc_eq := hiso.eq_second_third.mpr rfl
            have hab_lt := hiso.1.mpr (by omega)
            rw [hw_get b (Nat.lt_trans hbc hc), hw_get c hc] at hbc_eq
            rw [hw_get a (Nat.lt_trans (Nat.lt_trans hab hbc) hc),
              hw_get b (Nat.lt_trans hbc hc)] at hab_lt
            split_ifs at hbc_eq hab_lt <;> omega
      rw [hset, Finset.card_singleton]
    have hc1 : ((catalanWords (k + 1)).filter (AvoidsClassical3 1 2 2)).card =
        cClassical3 1 2 2 (k + 1) := by
      rw [cClassical3_eq_card, catalanAvoidClassical3_eq_filter]
    have hc : cClassical3 1 2 2 (k + 2) = cClassical3 1 2 2 (k + 1) + (k + 1) := by
      rw [cClassical3_eq_card 1 2 2 (k + 2), catalanAvoidClassical3_eq_filter]
      rw [hs, ht2_set, Finset.card_singleton, Finset.sum_congr rfl ht3, Finset.sum_const,
        Nat.card_Icc, smul_eq_mul, mul_one, hc1]
      omega
    rw [hc, ih (by omega), Nat.choose_succ_succ (k + 1) 1, Nat.choose_one_right]; ring

/-! ### Public vincular counting formulas for `1-12`, `1-21`, `1-23`, `12-1`, `12-3`, `12-2` -/

/-- For `1 ≤ n`, the number of Catalan words of length `n` avoiding `1-12` is `2 ^ (n - 1)`. -/
theorem c12_112_eq {n : ℕ} (hn : 1 ≤ n) : c12 1 1 2 n = 2 ^ (n - 1) := by
  rw [c12_112_eq_cClassical3, cClassical3_112_eq hn]

/-- For `1 ≤ n`, the number of Catalan words of length `n` avoiding `1-21` is `2 ^ (n - 1)`. -/
theorem c12_121_eq {n : ℕ} (hn : 1 ≤ n) : c12 1 2 1 n = 2 ^ (n - 1) := by
  rw [c12_121_eq_cClassical3, cClassical3_121_eq hn]

/-- For `1 ≤ n`, the number of Catalan words of length `n` avoiding `1-23` is `2 ^ (n - 1)`. -/
theorem c12_123_eq {n : ℕ} (hn : 1 ≤ n) : c12 1 2 3 n = 2 ^ (n - 1) := by
  rw [c12_123_eq_cClassical3, cClassical3_123_eq hn]

/-- For `1 ≤ n`, the number of Catalan words of length `n` avoiding `12-1` is `2 ^ (n - 1)`. -/
theorem c21_121_eq {n : ℕ} (hn : 1 ≤ n) : c21 1 2 1 n = 2 ^ (n - 1) := by
  rw [c21_121_eq_cClassical3, cClassical3_121_eq hn]

/-- For `1 ≤ n`, the number of Catalan words of length `n` avoiding `12-3` is `2 ^ (n - 1)`. -/
theorem c21_123_eq {n : ℕ} (hn : 1 ≤ n) : c21 1 2 3 n = 2 ^ (n - 1) := by
  rw [c21_123_eq_cClassical3, cClassical3_123_eq hn]

/-- For `1 ≤ n`, the number of Catalan words of length `n` avoiding `12-2` is
`Nat.choose n 2 + 1`. -/
theorem c21_122_eq {n : ℕ} (hn : 1 ≤ n) : c21 1 2 2 n = Nat.choose n 2 + 1 := by
  rw [c21_122_eq_cClassical3, cClassical3_122_eq hn]

end Papers.arxiv_2405_12435
