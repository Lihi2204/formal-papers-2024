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

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2405_12435.SeriesEval

import Mathlib.Analysis.Normed.Group.InfiniteSum
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Recurrence and Formal Series for Catalan Words Avoiding `3-21`

This module formalizes the combinatorial refinement array, recurrences, and formal power series
kernel iteration for the `3-21` case in Section 2.2 of Toufik Mansour and Mark Shattuck,
*"Avoidance of vincular patterns by Catalan words"* (`arXiv:2405.12435v2`), proved under standard
Lean axioms:

- **Refinement array and recurrences** (`catalanAvoid12_321_cell`, `v321`, `c12_321_eq_sum_v321`,
  `v321_rec_lt`, `v321_rec_diag`).
- **Formal generating series and kernel iteration in `ℚ⟦X⟧`** (`v321Series`, `v321DiagSeries`,
  `hasSum_weighted_v321DiagSeries`, `v321Denom`, `th321Term`,
  `hasSum_catalanAvoid12Series_321_sub`, `catalanAvoid12Series_321_eq_tsum`).

## Source correspondence

- `main.tex`, Section 2.2 (lines 269–334): Lemma 2.6
  (`\label{3-21lem1}`, `\eqref{2-211rec1}`, `\eqref{2-211rec2}`) and the formal `ℚ⟦X⟧`
  generating series identity for Theorem 2.7 (`\label{th3-21}`, `\eqref{th3-21e1m}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_12435

open Finset
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Combinatorial array `v_n(m, a)` and recurrence -/

/-- Subset of `3-21`-avoiding Catalan words of length `n` with maximum letter `m` and last letter
`a`. -/
def catalanAvoid12_321_cell (n m a : ℕ) : Finset (List ℕ) :=
  (catalanAvoid12 3 2 1 n).filter fun w ↦ maxLetter w = m ∧ w.getLast? = some a

theorem catalanAvoid12_321_cell_def (n m a : ℕ) : catalanAvoid12_321_cell n m a =
    (catalanAvoid12 3 2 1 n).filter fun w ↦ maxLetter w = m ∧ w.getLast? = some a := by
  unfold catalanAvoid12_321_cell; rfl

@[simp, grind =] theorem mem_catalanAvoid12_321_cell_iff {n m a : ℕ} {w : List ℕ} :
    w ∈ catalanAvoid12_321_cell n m a ↔ w.length = n ∧ IsCatalanWord w ∧
      AvoidsVincular12 3 2 1 w ∧ maxLetter w = m ∧ w.getLast? = some a := by
  simp [catalanAvoid12_321_cell_def, and_assoc]

/-- Number of `3-21`-avoiding Catalan words of length `n` with maximum letter `m` and last letter
`a`. -/
def v321 (n m a : ℕ) : ℕ := (catalanAvoid12_321_cell n m a).card

theorem v321_def (n m a : ℕ) : v321 n m a = (catalanAvoid12_321_cell n m a).card := by
  unfold v321; rfl

private lemma avoidsVincular12_321_iff {w : List ℕ} :
    AvoidsVincular12 3 2 1 w ↔ ∀ (i j : ℕ) (hij : i < j) (hj : j + 1 < w.length),
      w[j]'(Nat.lt_of_succ_lt hj) < w[i]'(Nat.lt_trans hij (Nat.lt_of_succ_lt hj)) →
        w[j]'(Nat.lt_of_succ_lt hj) ≤ w[j + 1]'hj := by
  have hiso : ∀ {x y z : ℕ}, IsTripleOrderIso x y z 3 2 1 ↔ y < x ∧ z < y := fun {x y z} ↦
    ⟨fun ⟨_, _, _, _, _, _⟩ ↦ by omega,
      by rintro ⟨_, _⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega⟩
  exact ⟨fun hav i j hij hj hlt ↦ by
      by_contra hgt; push Not at hgt; exact hav ⟨i, j, hij, hj, hiso.mpr ⟨hlt, hgt⟩⟩,
    fun hall ⟨i, j, hij, hj, h⟩ ↦
      Nat.not_le_of_gt (hiso.mp h).2 (hall i j hij hj (hiso.mp h).1)⟩

private lemma avoidsVincular12_321_concat_iff {u : List ℕ} (hu : u ≠ []) (a : ℕ) :
    AvoidsVincular12 3 2 1 (u ++ [a]) ↔
      AvoidsVincular12 3 2 1 u ∧ (a < u.getLast hu → ∀ x ∈ u.dropLast, x ≤ u.getLast hu) := by
  have hlen := List.length_pos_iff.mpr hu; have hgl := List.getLast_eq_getElem hu
  have hlast_a : (u ++ [a])[u.length]'(by simp) = a := by simp
  rw [avoidsVincular12_321_iff, avoidsVincular12_321_iff]; constructor
  · intro h; refine ⟨fun i j hij hj hlt ↦ ?_, fun ha_lt x hx ↦ ?_⟩
    · have := h i j hij (by simp; omega)
        (by rwa [List.getElem_append_left (by omega), List.getElem_append_left (by omega)])
      rwa [List.getElem_append_left (by omega), List.getElem_append_left hj] at this
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi_lt : i < u.length - 1 := by simpa [List.length_dropLast] using hi
      by_contra hgt; push Not at hgt; rw [List.getElem_dropLast hi] at hgt
      have hle := h i (u.length - 1) hi_lt (by simp; omega) (by
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), ← hgl]
        exact hgt)
      simp only [show u.length - 1 + 1 = u.length by omega] at hle
      rw [List.getElem_append_left (by omega), ← hgl, hlast_a] at hle; omega
  · rintro ⟨hu_av, hlast⟩ i j hij hj hlt
    simp only [List.length_append, List.length_singleton] at hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjlt | hjeq
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hlt
      rw [List.getElem_append_left (by omega), List.getElem_append_left hjlt]
      exact hu_av i j hij hjlt hlt
    · obtain rfl : j = u.length - 1 := by omega
      simp only [show u.length - 1 + 1 = u.length by omega]
      rw [List.getElem_append_left (by omega), ← hgl, hlast_a]
      rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), ← hgl] at hlt
      by_contra hgt; push Not at hgt; have hi_dl : i < u.dropLast.length := by simp; omega
      exact Nat.not_le_of_gt hlt (hlast hgt _
        (by rw [← List.getElem_dropLast hi_dl]; exact List.getElem_mem hi_dl))

private lemma cell321_bounds {n m a : ℕ} {w : List ℕ} (hw : w ∈ catalanAvoid12_321_cell n m a) :
    1 ≤ n ∧ 1 ≤ a ∧ a ≤ m ∧ m ≤ n := by
  obtain ⟨hlen, hcat, _, hmax, hlast⟩ := mem_catalanAvoid12_321_cell_iff.mp hw
  have hne : w ≠ [] := by rintro rfl; simp at hlast
  have ha_mem : a ∈ w :=
    Option.some.inj (List.getLast?_eq_some_getLast hne ▸ hlast) ▸ List.getLast_mem hne
  have := List.length_pos_iff.mpr hne; have := maxLetter_le_length_of_isCatalanWord hcat
  exact ⟨by omega, (mem_Icc_of_isCatalanWord hcat ha_mem).1,
    hmax ▸ le_maxLetter_of_mem ha_mem, by omega⟩

/-- Support condition: `v_n(m, a) = 0` outside `1 ≤ n ∧ 1 ≤ a ∧ a ≤ m ∧ m ≤ n`. -/
theorem v321_eq_zero_of_outside {n m a : ℕ} (h : ¬ (1 ≤ n ∧ 1 ≤ a ∧ a ≤ m ∧ m ≤ n)) :
    v321 n m a = 0 := by
  rw [v321_def, card_eq_zero, eq_empty_iff_forall_notMem]; exact fun _ hw ↦ h (cell321_bounds hw)

@[simp] theorem v321_zero_left (m a : ℕ) : v321 0 m a = 0 := v321_eq_zero_of_outside (by omega)
@[simp] theorem v321_zero_mid (n a : ℕ) : v321 n 0 a = 0 := v321_eq_zero_of_outside (by omega)
@[simp] theorem v321_zero_right (n m : ℕ) : v321 n m 0 = 0 := v321_eq_zero_of_outside (by omega)
theorem v321_eq_zero_of_gt {n m a : ℕ} (h : m < a) : v321 n m a = 0 :=
  v321_eq_zero_of_outside (by omega)
theorem v321_eq_zero_of_length_lt {n m a : ℕ} (h : n < m) : v321 n m a = 0 :=
  v321_eq_zero_of_outside (by omega)

/-- Partition of `c_n(3-21)` by largest letter `m` and final letter `a`. -/
theorem c12_321_eq_sum_v321 {n : ℕ} (hn : 1 ≤ n) :
    c12 3 2 1 n = ∑ m ∈ Icc 1 n, ∑ a ∈ Icc 1 m, v321 n m a := by
  change (catalanAvoid12 3 2 1 n).card = _
  rw [card_eq_sum_card_fiberwise (f := maxLetter) (t := Icc 1 n) fun w hw ↦ by
    obtain ⟨hlen, hcat, _⟩ := mem_catalanAvoid12_iff.mp (mem_coe.mp hw)
    have hne : w ≠ [] := by rintro rfl; simp at hlen; omega
    exact mem_Icc.mpr ⟨one_le_maxLetter_of_isCatalanWord hcat hne,
      hlen ▸ maxLetter_le_length_of_isCatalanWord hcat⟩]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [card_eq_sum_card_fiberwise (f := fun w ↦ w.getLast?.getD 0) (t := Icc 1 m) fun w hw ↦ by
    rw [mem_coe, mem_filter, mem_catalanAvoid12_iff] at hw; obtain ⟨⟨hlen, hcat, _⟩, hmax⟩ := hw
    have hne : w ≠ [] := by rintro rfl; simp at hlen; omega
    dsimp only; rw [mem_coe, List.getLast?_eq_some_getLast hne, Option.getD_some]
    exact mem_Icc.mpr ⟨(mem_Icc_of_isCatalanWord hcat (List.getLast_mem hne)).1,
      hmax ▸ le_maxLetter_of_mem (List.getLast_mem hne)⟩]
  refine sum_congr rfl fun a _ ↦ ?_; rw [v321_def, catalanAvoid12_321_cell_def]; congr 1; ext w
  simp only [mem_filter, mem_catalanAvoid12_iff]; constructor
  · rintro ⟨⟨⟨hlen, hcat, hav⟩, hmax⟩, hlastD⟩
    have hne : w ≠ [] := by rintro rfl; simp at hlen; omega
    rw [List.getLast?_eq_some_getLast hne, Option.getD_some] at hlastD
    exact ⟨⟨hlen, hcat, hav⟩, hmax, hlastD ▸ List.getLast?_eq_some_getLast hne⟩
  · rintro ⟨⟨hlen, hcat, hav⟩, hmax, hlast⟩; simp [hlen, hcat, hav, hmax, hlast]

/-- Initial condition `v_n(1, 1) = 1` for all `n ≥ 1`. -/
theorem v321_one_one {n : ℕ} (hn : 1 ≤ n) : v321 n 1 1 = 1 := by
  rw [v321_def]; suffices catalanAvoid12_321_cell n 1 1 = {List.replicate n 1} by
    rw [this, card_singleton]
  ext w; rw [mem_catalanAvoid12_321_cell_iff, mem_singleton]; constructor
  · rintro ⟨hlen, hcat, _, hmax, _⟩; refine List.eq_replicate_iff.mpr ⟨hlen, fun x hx ↦ ?_⟩
    have := (mem_Icc_of_isCatalanWord hcat hx).1; have := hmax ▸ le_maxLetter_of_mem hx; omega
  · rintro rfl; have hne : List.replicate n 1 ≠ [] := by simp; omega
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · rw [isCatalanWord_def, isStepWord_def]
      exact ⟨⟨fun x hx ↦ by rw [List.eq_of_mem_replicate hx], fun _ _ ↦ by simp⟩,
        fun _ ↦ by cases n <;> simp_all⟩
    · rw [avoidsVincular12_321_iff]; intro _ _ _ _ _; simp
    · exact le_antisymm (maxLetter_le_iff.mpr fun x hx ↦ by rw [List.eq_of_mem_replicate hx])
        (le_maxLetter_of_mem (List.mem_replicate.mpr ⟨by omega, rfl⟩))
    · rw [List.getLast?_eq_some_getLast hne, Option.some.injEq]
      exact List.eq_of_mem_replicate (List.getLast_mem hne)

private lemma length_two_catalan_iff {w : List ℕ} :
    w.length = 2 ∧ IsCatalanWord w ↔ w = [1, 1] ∨ w = [1, 2] := by
  constructor
  · rintro ⟨hlen, hcat⟩; rcases w with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
    rw [isCatalanWord_cons_iff] at hcat; obtain ⟨rfl, hstep⟩ := hcat
    rw [isStepWord_cons_cons, isStepWord_singleton] at hstep
    rcases (show y = 1 ∨ y = 2 by omega) with rfl | rfl <;> simp
  · rintro (rfl | rfl) <;>
      simp [isCatalanWord_cons_iff, isStepWord_cons_cons, isStepWord_singleton]

/-- Initial condition `v_2(2, 1) = 0`. -/
@[simp] theorem v321_two_two_one : v321 2 2 1 = 0 := by
  rw [v321_def, card_eq_zero, eq_empty_iff_forall_notMem]; intro w hw
  obtain ⟨hlen, hcat, _, hmax, hlast⟩ := mem_catalanAvoid12_321_cell_iff.mp hw
  rcases length_two_catalan_iff.mp ⟨hlen, hcat⟩ with rfl | rfl <;> simp at hmax hlast

/-- Initial condition `v_2(2, 2) = 1`. -/
@[simp] theorem v321_two_two_two : v321 2 2 2 = 1 := by
  rw [v321_def]; suffices catalanAvoid12_321_cell 2 2 2 = {[1, 2]} by rw [this, card_singleton]
  ext w; rw [mem_catalanAvoid12_321_cell_iff, mem_singleton]; constructor
  · rintro ⟨hlen, hcat, _, hmax, _⟩
    rcases length_two_catalan_iff.mp ⟨hlen, hcat⟩ with rfl | rfl <;> simp_all
  · rintro rfl
    refine ⟨by simp, (length_two_catalan_iff.mpr (Or.inr rfl)).2, ?_, by simp, by simp⟩
    rw [avoidsVincular12_321_iff]; intro _ _ _ hj _; simp at hj; omega

private lemma card_filter_321_snoc_eq {n m' m a b : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a)
    (hab : a ≤ b + 1) (hb : a < b → b = m') (hm_eq : max m' a = m) :
    ((catalanAvoid12_321_cell n m a).filter
        fun w ↦ maxLetter w.dropLast = m' ∧ w.dropLast.getLast? = some b).card =
      v321 (n - 1) m' b := by
  rw [v321_def]
  refine (card_bij (fun u _ ↦ u ++ [a]) ?_ (fun _ _ _ _ h ↦ List.append_inj_left' h rfl) ?_).symm
  · intro u hu; obtain ⟨hul, huc, hua, hum, hulast⟩ := mem_catalanAvoid12_321_cell_iff.mp hu
    have hu_ne : u ≠ [] := fun h ↦ by simp [h] at hulast
    have := Option.some.inj (List.getLast?_eq_some_getLast hu_ne ▸ hulast)
    refine mem_filter.mpr ⟨mem_catalanAvoid12_321_cell_iff.mpr ⟨by simp [hul]; omega,
      (isCatalanWord_concat_iff hu_ne a).mpr ⟨huc, ha1, by omega⟩,
      (avoidsVincular12_321_concat_iff hu_ne a).mpr ⟨hua, fun hlt x hx ↦ ?_⟩,
      by rw [maxLetter_append, maxLetter_singleton, hum, hm_eq], by simp⟩, by simp [hum, hulast]⟩
    have := hum ▸ le_maxLetter_of_mem (List.mem_of_mem_dropLast hx); have := hb (by omega); omega
  · intro w hw; obtain ⟨hw_cell, hmax_dl, hlast_dl⟩ := mem_filter.mp hw
    obtain ⟨hlen, hcat, hav, _, hlast⟩ := mem_catalanAvoid12_321_cell_iff.mp hw_cell
    have hw_ne : w ≠ [] := by rintro rfl; simp at hlast
    have hsplit : w.dropLast ++ [a] = w := Option.some.inj
      (List.getLast?_eq_some_getLast hw_ne ▸ hlast) ▸ List.dropLast_append_getLast hw_ne
    have hu_ne : w.dropLast ≠ [] := fun h ↦ by simp [h] at hlast_dl
    rw [← hsplit] at hcat hav
    exact ⟨w.dropLast, mem_catalanAvoid12_321_cell_iff.mpr ⟨by simp [hlen],
      (isCatalanWord_concat_iff hu_ne a).mp hcat |>.1,
      (avoidsVincular12_321_concat_iff hu_ne a).mp hav |>.1, hmax_dl, hlast_dl⟩, hsplit⟩

private lemma cell321_dropLast {n m a : ℕ} {w : List ℕ} (hn : 2 ≤ n)
    (hw : w ∈ catalanAvoid12_321_cell n m a) :
    ∃ hne : w.dropLast ≠ [], IsCatalanWord w.dropLast ∧
      a ≤ w.dropLast.getLast hne + 1 ∧
      (a < w.dropLast.getLast hne → ∀ x ∈ w.dropLast.dropLast, x ≤ w.dropLast.getLast hne) ∧
      max (maxLetter w.dropLast) a = m := by
  obtain ⟨hlen, hcat, hav, hmax, hlast⟩ := mem_catalanAvoid12_321_cell_iff.mp hw
  have hw_ne : w ≠ [] := by rintro rfl; simp at hlast
  have hsplit : w.dropLast ++ [a] = w := Option.some.inj
    (List.getLast?_eq_some_getLast hw_ne ▸ hlast) ▸ List.dropLast_append_getLast hw_ne
  have hu_ne : w.dropLast ≠ [] := fun h ↦ by
    have := congr_arg List.length h; simp [hlen] at this; omega
  rw [← hsplit] at hcat hav hmax
  obtain ⟨huc, _, hast⟩ := (isCatalanWord_concat_iff hu_ne a).mp hcat
  exact ⟨hu_ne, huc, hast, ((avoidsVincular12_321_concat_iff hu_ne a).mp hav).2,
    by simpa [maxLetter_append, maxLetter_singleton] using hmax⟩

private lemma card_union3_321 {S : Finset (List ℕ)} {m₁ m₂ m₃ b₁ b₂ b₃ : ℕ}
    (h12 : m₁ ≠ m₂ ∨ b₁ ≠ b₂) (h13 : m₁ ≠ m₃ ∨ b₁ ≠ b₃) (h23 : m₂ ≠ m₃ ∨ b₂ ≠ b₃)
    (hpart : S =
      (S.filter fun w ↦ maxLetter w.dropLast = m₁ ∧ w.dropLast.getLast? = some b₁) ∪
      (S.filter fun w ↦ maxLetter w.dropLast = m₂ ∧ w.dropLast.getLast? = some b₂) ∪
      (S.filter fun w ↦ maxLetter w.dropLast = m₃ ∧ w.dropLast.getLast? = some b₃)) :
    S.card =
      (S.filter fun w ↦ maxLetter w.dropLast = m₁ ∧ w.dropLast.getLast? = some b₁).card +
      (S.filter fun w ↦ maxLetter w.dropLast = m₂ ∧ w.dropLast.getLast? = some b₂).card +
      (S.filter fun w ↦ maxLetter w.dropLast = m₃ ∧ w.dropLast.getLast? = some b₃).card := by
  have hd : ∀ {x₁ x₂ y₁ y₂ : ℕ}, x₁ ≠ x₂ ∨ y₁ ≠ y₂ →
      Disjoint (S.filter fun w ↦ maxLetter w.dropLast = x₁ ∧ w.dropLast.getLast? = some y₁)
        (S.filter fun w ↦ maxLetter w.dropLast = x₂ ∧ w.dropLast.getLast? = some y₂) :=
    fun hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [mem_filter] at h1 h2
      exact hne.elim (fun h ↦ h (h1.2.1.symm.trans h2.2.1))
        (fun h ↦ h (Option.some.inj (h1.2.2.symm.trans h2.2.2)))
  conv_lhs => rw [hpart]
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd h13, hd h23⟩),
    card_union_of_disjoint (hd h12)]

/-- Sub-diagonal recurrence: for `n ≥ 3`, `2 ≤ m`, and `1 ≤ a ≤ m - 1`,
`v_n(m, a) = v_{n-1}(m, a - 1) + v_{n-1}(m, a) + v_{n-1}(m, m)`. -/
theorem v321_rec_lt {n m a : ℕ} (hn : 3 ≤ n) (hm2 : 2 ≤ m) (ha1 : 1 ≤ a) (ham : a ≤ m - 1) :
    v321 n m a = v321 (n - 1) m (a - 1) + v321 (n - 1) m a + v321 (n - 1) m m := by
  set S := catalanAvoid12_321_cell n m a
  let F : ℕ → Finset (List ℕ) := fun b ↦
    S.filter fun w ↦ maxLetter w.dropLast = m ∧ w.dropLast.getLast? = some b
  have hpart : S = F (a - 1) ∪ F a ∪ F m := by
    ext w; simp only [F, mem_union, mem_filter]
    refine ⟨fun hw ↦ ?_, by rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw⟩
    obtain ⟨hu_ne, _, ha_step, hdrop, hmax⟩ := cell321_dropLast (by omega) hw
    set u := w.dropLast; set l := u.getLast hu_ne
    change a ≤ l + 1 at ha_step; change max (maxLetter u) a = m at hmax
    have hu_max : maxLetter u = m := by omega
    have hl_le : l ≤ m := hu_max ▸ le_maxLetter_of_mem (List.getLast_mem hu_ne)
    have hl_opt : u.getLast? = some l := List.getLast?_eq_some_getLast hu_ne
    rcases le_or_gt l a with _ | hal
    · rcases (show l = a - 1 ∨ l = a by omega) with hl1 | hl2
      · exact Or.inl (Or.inl ⟨hw, hu_max, hl1 ▸ hl_opt⟩)
      · exact Or.inl (Or.inr ⟨hw, hu_max, hl2 ▸ hl_opt⟩)
    · rcases lt_or_eq_of_le hl_le with hlm | hlm_eq
      · exfalso; have hm_mem : m ∈ u := hu_max ▸ maxLetter_mem hu_ne
        rw [← List.dropLast_append_getLast hu_ne, List.mem_append, List.mem_singleton] at hm_mem
        exact hm_mem.elim (fun h ↦ Nat.not_le_of_gt hlm (hdrop hal m h)) (fun _ ↦ by omega)
      · exact Or.inr ⟨hw, hu_max, hlm_eq ▸ hl_opt⟩
  have hc1 : (F (a - 1)).card = v321 (n - 1) m (a - 1) := by
    rcases eq_or_lt_of_le ha1 with rfl | _
    · rw [Nat.sub_self, v321_zero_right, card_eq_zero, eq_empty_iff_forall_notMem]
      rintro w hw; obtain ⟨hwS, _, hdl0⟩ := mem_filter.mp hw
      obtain ⟨hu_ne, hu_cat, _, _, _⟩ := cell321_dropLast (by omega) hwS
      have := Option.some.inj (List.getLast?_eq_some_getLast hu_ne ▸ hdl0)
      have := (mem_Icc_of_isCatalanWord hu_cat (List.getLast_mem hu_ne)).1; omega
    · exact card_filter_321_snoc_eq (by omega) ha1 (by omega) (by omega)
        (Nat.max_eq_left (by omega))
  rw [v321_def, card_union3_321 (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) hpart,
    hc1, card_filter_321_snoc_eq (by omega) ha1 (by omega) (by omega) (Nat.max_eq_left (by omega)),
    card_filter_321_snoc_eq (by omega) ha1 (by omega) (fun _ ↦ rfl) (Nat.max_eq_left (by omega))]

/-- Diagonal recurrence: for `n ≥ 3` and `2 ≤ m`,
`v_n(m, m) = v_{n-1}(m - 1, m - 1) + v_{n-1}(m, m - 1) + v_{n-1}(m, m)`. -/
theorem v321_rec_diag {n m : ℕ} (hn : 3 ≤ n) (hm2 : 2 ≤ m) :
    v321 n m m = v321 (n - 1) (m - 1) (m - 1) + v321 (n - 1) m (m - 1) + v321 (n - 1) m m := by
  set S := catalanAvoid12_321_cell n m m
  let F : ℕ → ℕ → Finset (List ℕ) := fun m' b ↦
    S.filter fun w ↦ maxLetter w.dropLast = m' ∧ w.dropLast.getLast? = some b
  have hpart : S = F (m - 1) (m - 1) ∪ F m (m - 1) ∪ F m m := by
    ext w; simp only [F, mem_union, mem_filter]
    refine ⟨fun hw ↦ ?_, by rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw⟩
    obtain ⟨hu_ne, _, ha_step, _, hmax⟩ := cell321_dropLast (by omega) hw
    set u := w.dropLast; set l := u.getLast hu_ne
    change m ≤ l + 1 at ha_step; change max (maxLetter u) m = m at hmax
    have := le_maxLetter_of_mem (List.getLast_mem hu_ne)
    have hl_opt : u.getLast? = some l := List.getLast?_eq_some_getLast hu_ne
    rcases (show (maxLetter u = m - 1 ∧ l = m - 1) ∨ (maxLetter u = m ∧ l = m - 1) ∨
        (maxLetter u = m ∧ l = m) by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Or.inl ⟨hw, h1, h2 ▸ hl_opt⟩)
    · exact Or.inl (Or.inr ⟨hw, h1, h2 ▸ hl_opt⟩)
    · exact Or.inr ⟨hw, h1, h2 ▸ hl_opt⟩
  rw [v321_def, card_union3_321 (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega)) hpart,
    card_filter_321_snoc_eq (by omega) (by omega) (by omega) (fun _ ↦ by omega)
      (Nat.max_eq_right (by omega)),
    card_filter_321_snoc_eq (by omega) (by omega) (by omega) (fun _ ↦ by omega)
      (Nat.max_eq_right (le_refl m)),
    card_filter_321_snoc_eq (by omega) (by omega) (by omega) (fun _ ↦ by omega)
      (Nat.max_eq_right (le_refl m))]

/-! ### Formal power series `v321Series` and `v321DiagSeries` in `ℚ⟦X⟧` -/

private noncomputable abbrev Xq : ℚ⟦X⟧ := PowerSeries.X

/-- Formal generating series `∑_{n ≥ 0} v_n(m, a) X^n ∈ ℚ⟦X⟧`. -/
def v321Series (m a : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n ↦ (v321 n m a : ℚ)
theorem v321Series_def (m a : ℕ) :
    v321Series m a = PowerSeries.mk fun n ↦ (v321 n m a : ℚ) := by unfold v321Series; rfl
@[simp] theorem coeff_v321Series (n m a : ℕ) :
    PowerSeries.coeff n (v321Series m a) = (v321 n m a : ℚ) := by simp [v321Series_def]
@[simp] theorem constantCoeff_v321Series (m a : ℕ) :
    PowerSeries.constantCoeff (v321Series m a) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_v321Series, v321_zero_left, Nat.cast_zero]
@[simp] theorem v321Series_zero_right (m : ℕ) : v321Series m 0 = 0 := by ext n; simp

/-- Diagonal formal generating series `∑_{n ≥ 0} v_n(m, m) X^n ∈ ℚ⟦X⟧`. -/
def v321DiagSeries (m : ℕ) : ℚ⟦X⟧ := v321Series m m
theorem v321DiagSeries_def (m : ℕ) : v321DiagSeries m = v321Series m m := by
  unfold v321DiagSeries; rfl
@[simp] theorem coeff_v321DiagSeries (n m : ℕ) :
    PowerSeries.coeff n (v321DiagSeries m) = (v321 n m m : ℚ) := by
  rw [v321DiagSeries_def, coeff_v321Series]
@[simp] theorem constantCoeff_v321DiagSeries (m : ℕ) :
    PowerSeries.constantCoeff (v321DiagSeries m) = 0 := by
  rw [v321DiagSeries_def, constantCoeff_v321Series]
theorem coeff_v321Series_of_lt {n m a : ℕ} (h : n < m) :
    PowerSeries.coeff n (v321Series m a) = 0 := by
  rw [coeff_v321Series, v321_eq_zero_of_length_lt h, Nat.cast_zero]
theorem coeff_v321DiagSeries_of_lt {n m : ℕ} (h : n < m) :
    PowerSeries.coeff n (v321DiagSeries m) = 0 := by
  rw [v321DiagSeries_def, coeff_v321Series_of_lt h]

private lemma isUnit_one_sub_X : IsUnit (1 - Xq) :=
  (PowerSeries.isUnit_iff_constantCoeff).mpr (by simp)
private lemma isUnit_one_sub_two_X : IsUnit (1 - 2 * Xq) :=
  (PowerSeries.isUnit_iff_constantCoeff).mpr (by simp)
private lemma coeff_one_sub_X_mul_succ (n : ℕ) (F : ℚ⟦X⟧) :
    PowerSeries.coeff (n + 1) ((1 - Xq) * F) =
      PowerSeries.coeff (n + 1) F - PowerSeries.coeff n F := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]

private lemma one_sub_X_mul_eq_of_rec3 {F G H : ℚ⟦X⟧}
    (h0 : PowerSeries.constantCoeff F = 0)
    (h1 : PowerSeries.coeff 1 F = 0 ∧
      PowerSeries.constantCoeff G = 0 ∧ PowerSeries.constantCoeff H = 0)
    (h2 : PowerSeries.coeff 2 F - PowerSeries.coeff 1 F =
      PowerSeries.coeff 1 G + PowerSeries.coeff 1 H)
    (h3 : ∀ n : ℕ, PowerSeries.coeff (n + 3) F =
      PowerSeries.coeff (n + 2) G + PowerSeries.coeff (n + 2) H + PowerSeries.coeff (n + 2) F) :
    (1 - Xq) * F = Xq * G + Xq * H := by
  ext n; rcases n with _ | _ | _ | n3
  · simp [h0]
  · simp [coeff_one_sub_X_mul_succ, h0, h1]
  · rw [coeff_one_sub_X_mul_succ, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul]; exact h2
  · rw [coeff_one_sub_X_mul_succ, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul]; linarith [h3 n3]

/-- Base diagonal series `v321DiagSeries 1 = X / (1 - X)` in `ℚ⟦X⟧`. -/
theorem v321DiagSeries_one_eq :
    v321DiagSeries 1 = PowerSeries.X * Ring.inverse (1 - PowerSeries.X) := by
  have hmul : (1 - Xq) * v321DiagSeries 1 = Xq := by
    ext n; rcases n with _ | _ | j
    · simp
    · rw [coeff_one_sub_X_mul_succ]; simp [v321_one_one (le_refl 1)]
    · rw [coeff_one_sub_X_mul_succ]
      simp [v321_one_one (by omega : 1 ≤ j + 2), v321_one_one (by omega : 1 ≤ j + 1),
        PowerSeries.coeff_X]
  rw [show v321DiagSeries 1 = Ring.inverse (1 - Xq) * ((1 - Xq) * v321DiagSeries 1) by
    rw [← mul_assoc, Ring.inverse_mul_cancel _ isUnit_one_sub_X, one_mul], hmul, mul_comm]

/-- Sub-diagonal series recurrence for `m ≥ 2` and `1 ≤ a ≤ m - 1`. -/
theorem one_sub_X_mul_v321Series_eq {m a : ℕ} (hm : 2 ≤ m) (ha1 : 1 ≤ a) (ham : a ≤ m - 1) :
    (1 - PowerSeries.X) * v321Series m a =
      PowerSeries.X * v321Series m (a - 1) + PowerSeries.X * v321DiagSeries m := by
  refine one_sub_X_mul_eq_of_rec3 (by simp)
    (by simp [v321_eq_zero_of_length_lt (by omega : 1 < m)]) ?_ (fun n ↦ ?_)
  · rcases eq_or_lt_of_le hm with rfl | hm3
    · obtain rfl : a = 1 := by omega
      simp [v321_eq_zero_of_length_lt (by omega : 1 < 2)]
    · simp [v321_eq_zero_of_length_lt hm3, v321_eq_zero_of_length_lt (by omega : 1 < m)]
  · have h := v321_rec_lt (n := n + 3) (by omega) hm ha1 ham
    rw [show n + 3 - 1 = n + 2 by omega] at h
    simp only [coeff_v321Series, coeff_v321DiagSeries, h]; push_cast; ring

/-- Diagonal series recurrence for `m ≥ 2`. -/
theorem one_sub_X_mul_v321DiagSeries_eq {m : ℕ} (hm : 2 ≤ m) :
    (1 - PowerSeries.X) * v321DiagSeries m =
      PowerSeries.X * v321DiagSeries (m - 1) + PowerSeries.X * v321Series m (m - 1) := by
  refine one_sub_X_mul_eq_of_rec3 (by simp)
    (by simp [v321_eq_zero_of_length_lt (by omega : 1 < m)]) ?_ (fun n ↦ ?_)
  · rcases eq_or_lt_of_le hm with rfl | hm3
    · simp [v321_one_one (le_refl 1), v321_eq_zero_of_length_lt (by omega : 1 < 2)]
    · simp [v321_eq_zero_of_length_lt hm3, v321_eq_zero_of_length_lt (by omega : 1 < m - 1),
        v321_eq_zero_of_length_lt (by omega : 1 < m)]
  · simp only [coeff_v321DiagSeries, coeff_v321Series]
    exact_mod_cast v321_rec_diag (n := n + 3) (m := m) (by omega) hm

/-- Closed polynomial relation expressing `v321Series m a` in terms of `v321DiagSeries m`
for `m ≥ 2` and `1 ≤ a ≤ m - 1`. -/
theorem v321Series_closed_rel {m a : ℕ} (hm : 2 ≤ m) (ha1 : 1 ≤ a) (ham : a ≤ m - 1) :
    (1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) ^ a * v321Series m a =
      PowerSeries.X * ((1 - PowerSeries.X) ^ a - PowerSeries.X ^ a) * v321DiagSeries m := by
  induction a with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero =>
      have h1 := one_sub_X_mul_v321Series_eq hm (le_refl 1) ham
      rw [Nat.sub_self, v321Series_zero_right, mul_zero, zero_add] at h1
      rw [show (1 - 2 * Xq) * (1 - Xq) ^ 1 * v321Series m 1 =
        (1 - 2 * Xq) * ((1 - Xq) * v321Series m 1) by ring, h1]; ring
    | succ c =>
      have hb := one_sub_X_mul_v321Series_eq hm (by omega : 1 ≤ c + 2) ham
      have ihc := ih (by omega) (by omega); rw [show c + 2 - 1 = c + 1 by omega] at hb
      rw [show (1 - 2 * Xq) * (1 - Xq) ^ (c + 2) * v321Series m (c + 2) =
          (1 - 2 * Xq) * (1 - Xq) ^ (c + 1) * ((1 - Xq) * v321Series m (c + 2)) by ring, hb]
      linear_combination Xq * ihc

/-- Diagonal two-term recurrence in `ℚ⟦X⟧` for `m ≥ 2`. -/
theorem v321DiagSeries_rec_rel {m : ℕ} (hm : 2 ≤ m) :
    ((1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ (m - 1) +
        PowerSeries.X ^ (m + 1)) * v321DiagSeries m =
      PowerSeries.X * (1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) ^ (m - 1) *
        v321DiagSeries (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hd := one_sub_X_mul_v321DiagSeries_eq (m := k + 2) (by omega)
  have hc := v321Series_closed_rel (m := k + 2) (a := k + 1) (by omega) (by omega) (by omega)
  rw [show k + 2 - 1 = k + 1 by omega] at hd ⊢
  rw [show ((1 - 3 * Xq + Xq ^ 2) * (1 - Xq) ^ (k + 1) + Xq ^ (k + 2 + 1)) *
      v321DiagSeries (k + 2) = (1 - 2 * Xq) * (1 - Xq) ^ (k + 1) *
      ((1 - Xq) * v321DiagSeries (k + 2)) -
      Xq ^ 2 * ((1 - Xq) ^ (k + 1) - Xq ^ (k + 1)) * v321DiagSeries (k + 2) by ring, hd]
  linear_combination Xq * hc

private lemma sum_Icc_pred_add_last {R : Type*} [AddCommMonoid R] (F : ℕ → R) (hF0 : F 0 = 0) :
    ∀ L : ℕ, ∑ a ∈ Icc 1 (L + 1), F (a - 1) + F (L + 1) = ∑ a ∈ Icc 1 (L + 1), F a
  | 0 => by simp [hF0]
  | L' + 1 => by
    rw [show L' + 1 + 1 = (L' + 1) + 1 from rfl, sum_Icc_succ_top (by omega : 1 ≤ L' + 1 + 1),
      sum_Icc_succ_top (by omega : 1 ≤ L' + 1 + 1), Nat.add_sub_cancel,
      ← sum_Icc_pred_add_last F hF0 L']

private lemma sum_Icc_one_eq_range {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∀ N : ℕ, ∑ m ∈ Icc 1 N, f m = ∑ m ∈ range N, f (m + 1)
  | 0 => by simp
  | N + 1 => by rw [sum_Icc_succ_top (by omega), sum_range_succ, sum_Icc_one_eq_range f N]

/-- Row-sum identity in `ℚ⟦X⟧` for `m ≥ 2`. -/
theorem one_sub_two_X_mul_sum_v321Series {m : ℕ} (hm : 2 ≤ m) :
    (1 - 2 * PowerSeries.X) * (∑ a ∈ Icc 1 m, v321Series m a) =
      -PowerSeries.X * v321DiagSeries m + PowerSeries.X * v321DiagSeries (m - 1) +
        ((m - 1 : ℕ) : ℚ⟦X⟧) * PowerSeries.X * v321DiagSeries m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hsplit : ∑ a ∈ Icc 1 (k + 2), v321Series (k + 2) a =
      (∑ a ∈ Icc 1 (k + 1), v321Series (k + 2) a) + v321DiagSeries (k + 2) := by
    rw [show k + 2 = (k + 1) + 1 by omega, sum_Icc_succ_top (by omega), v321DiagSeries_def]
  have hsum_sub : (1 - Xq) * (∑ a ∈ Icc 1 (k + 1), v321Series (k + 2) a) =
      Xq * (∑ a ∈ Icc 1 (k + 1), v321Series (k + 2) (a - 1)) +
        ((k + 1 : ℕ) : ℚ⟦X⟧) * Xq * v321DiagSeries (k + 2) := by
    rw [mul_sum, sum_congr rfl fun a ha ↦ one_sub_X_mul_v321Series_eq (by omega)
        (mem_Icc.mp ha).1 (by have := (mem_Icc.mp ha).2; omega),
      sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc]
    simp only [show k + 1 + 1 - 1 = k + 1 by omega, nsmul_eq_mul]; ring
  have hshift := sum_Icc_pred_add_last (v321Series (k + 2)) (v321Series_zero_right (k + 2)) k
  have hd := one_sub_X_mul_v321DiagSeries_eq (m := k + 2) (by omega)
  rw [show k + 2 - 1 = k + 1 by omega] at hd ⊢
  rw [show (1 - 2 * Xq) * (∑ a ∈ Icc 1 (k + 2), v321Series (k + 2) a) =
    (1 - Xq) * (∑ a ∈ Icc 1 (k + 1), v321Series (k + 2) a) + (1 - Xq) * v321DiagSeries (k + 2) -
      Xq * ((∑ a ∈ Icc 1 (k + 1), v321Series (k + 2) a) + v321DiagSeries (k + 2)) by
    rw [hsplit]; ring, hsum_sub, hd]
  linear_combination Xq * hshift

private lemma natCast_X_mul_v321Diag (m : ℕ) : (m : ℚ⟦X⟧) * Xq * v321DiagSeries (m + 1) =
    PowerSeries.C (m : ℚ) * (Xq * v321DiagSeries (m + 1)) := by rw [map_natCast]; ring

private lemma coeff_X_mul_v321Diag_of_le {n m : ℕ} (h : n ≤ m + 1) :
    PowerSeries.coeff n (Xq * v321DiagSeries (m + 1)) = 0 := by
  cases n with
  | zero => simp
  | succ k => rw [PowerSeries.coeff_succ_X_mul, coeff_v321DiagSeries_of_lt (by omega)]

/-- Telescoping weighted diagonal sum in `ℚ⟦X⟧`:
`∑_{m ≥ 0} m X v321DiagSeries (m + 1) = (1 - 2X) catalanAvoid12Series ℚ 3 2 1 - X`. -/
theorem hasSum_weighted_v321DiagSeries :
    HasSum (fun m : ℕ ↦ (m : ℚ⟦X⟧) * PowerSeries.X * v321DiagSeries (m + 1))
      ((1 - 2 * PowerSeries.X) * catalanAvoid12Series ℚ 3 2 1 - PowerSeries.X) := by
  have hpart : ∀ N : ℕ, (1 - 2 * Xq) * (∑ m ∈ range (N + 1), ∑ a ∈ Icc 1 (m + 1),
      v321Series (m + 1) a) = Xq - Xq * v321DiagSeries (N + 1) +
        ∑ m ∈ range (N + 1), (m : ℚ⟦X⟧) * Xq * v321DiagSeries (m + 1) := fun N ↦ by
    induction N with
    | zero =>
      simp only [range_one, sum_singleton, zero_add, Icc_self, Nat.cast_zero, zero_mul, add_zero,
        ← v321DiagSeries_def]
      have h1 : (1 - Xq) * v321DiagSeries 1 = Xq := by
        rw [v321DiagSeries_one_eq, mul_left_comm, Ring.mul_inverse_cancel _ isUnit_one_sub_X,
          mul_one]
      linear_combination h1
    | succ N ih =>
      have hrow := one_sub_two_X_mul_sum_v321Series (m := N + 2) (by omega)
      rw [show N + 2 - 1 = N + 1 by omega] at hrow
      rw [sum_range_succ (n := N + 1), mul_add, ih, hrow, sum_range_succ (n := N + 1)]
      push_cast; ring
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hfin : ∀ m ∉ range (n + 1),
      PowerSeries.coeff n ((m : ℚ⟦X⟧) * Xq * v321DiagSeries (m + 1)) = 0 := fun m hm ↦ by
    rw [mem_range, not_lt] at hm
    rw [natCast_X_mul_v321Diag, PowerSeries.coeff_C_mul,
      coeff_X_mul_v321Diag_of_le (by omega), mul_zero]
  have hp := congr_arg (PowerSeries.coeff n) (hpart n); rw [map_add, map_sub, map_sum] at hp
  have hlhs : PowerSeries.coeff n ((1 - 2 * Xq) *
        ∑ m ∈ range (n + 1), ∑ a ∈ Icc 1 (m + 1), v321Series (m + 1) a) =
      PowerSeries.coeff n ((1 - 2 * Xq) * catalanAvoid12Series ℚ 3 2 1) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]; refine sum_congr rfl fun p hp_mem ↦ ?_
    congr 1; have hj : p.2 ≤ n := by have := mem_antidiagonal.mp hp_mem; omega
    rcases eq_zero_or_pos p.2 with h0 | _
    · rw [h0]; simp
    · obtain ⟨j', hj'⟩ : ∃ j', p.2 = j' + 1 := ⟨p.2 - 1, by omega⟩
      rw [hj', coeff_catalanAvoid12Series_succ, c12_321_eq_sum_v321 (by omega), Nat.cast_sum]
      simp only [map_sum, coeff_v321Series, Nat.cast_sum, sum_Icc_one_eq_range]
      refine (sum_subset (range_mono (by omega : j' + 1 ≤ n + 1)) fun m _ hm ↦
        sum_eq_zero fun a _ ↦ ?_).symm
      rw [mem_range, not_lt] at hm
      simp [v321_eq_zero_of_length_lt (by omega : j' + 1 < m + 1)]
  rw [hlhs, coeff_X_mul_v321Diag_of_le (by omega), sub_zero] at hp
  rw [← (by rw [map_sub]; linarith : ∑ m ∈ range (n + 1), PowerSeries.coeff n ((m : ℚ⟦X⟧) * Xq *
    v321DiagSeries (m + 1)) = PowerSeries.coeff n ((1 - 2 * Xq) * catalanAvoid12Series ℚ 3 2 1 -
      Xq))]
  exact hasSum_sum_of_ne_finset_zero hfin

/-! ### Formal kernel iteration and generating series formula in `ℚ⟦X⟧` -/

/-- Denominator factor `E_j(X) = (1 - 3X + X^2)(1 - X)^{j-1} - (1 - 2X) X^j` in `ℚ⟦X⟧`. -/
noncomputable def v321Denom (j : ℕ) : ℚ⟦X⟧ :=
  (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ (j - 1) -
    (1 - 2 * PowerSeries.X) * PowerSeries.X ^ j
theorem v321Denom_def (j : ℕ) : v321Denom j =
    (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) * (1 - PowerSeries.X) ^ (j - 1) -
      (1 - 2 * PowerSeries.X) * PowerSeries.X ^ j := by
  unfold v321Denom; rfl
@[simp] theorem constantCoeff_v321Denom {j : ℕ} (hj : 1 ≤ j) :
    PowerSeries.constantCoeff (v321Denom j) = 1 := by
  cases j with | zero => omega | succ _ => simp [v321Denom_def]
theorem isUnit_v321Denom {j : ℕ} (hj : 1 ≤ j) : IsUnit (v321Denom j) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_v321Denom hj]; exact isUnit_one
theorem isUnit_prod_v321Denom (i : ℕ) : IsUnit (∏ j ∈ Icc 1 i, v321Denom j) := by
  induction i with | zero => simp | succ k ih =>
    rw [prod_Icc_succ_top (by omega)]; exact ih.mul (isUnit_v321Denom (by omega))

/-- The `i`-th series term in the generating function expansion of `c_n(3-21)` in `ℚ⟦X⟧`. -/
noncomputable def th321Term (i : ℕ) : ℚ⟦X⟧ :=
  (-1 : ℚ⟦X⟧) ^ i * PowerSeries.X ^ (2 * i) * (1 - PowerSeries.X) ^ (Nat.choose i 2) *
    (1 - 2 * PowerSeries.X) * (∑ j ∈ Icc 1 i, PowerSeries.X ^ j * Ring.inverse (v321Denom j)) *
    Ring.inverse (∏ j ∈ Icc 1 i, v321Denom j)
theorem th321Term_def (i : ℕ) : th321Term i =
    (-1 : ℚ⟦X⟧) ^ i * PowerSeries.X ^ (2 * i) * (1 - PowerSeries.X) ^ (Nat.choose i 2) *
      (1 - 2 * PowerSeries.X) * (∑ j ∈ Icc 1 i, PowerSeries.X ^ j * Ring.inverse (v321Denom j)) *
      Ring.inverse (∏ j ∈ Icc 1 i, v321Denom j) := by
  unfold th321Term; rfl

private lemma coeff_mul_v321DiagSeries_of_lt {n m : ℕ} (A : ℚ⟦X⟧) (h : n < m) :
    PowerSeries.coeff n (A * v321DiagSeries m) = 0 := by
  rw [PowerSeries.coeff_mul]; exact sum_eq_zero fun p hp ↦ by
    rw [coeff_v321DiagSeries_of_lt (by have := mem_antidiagonal.mp hp; omega), mul_zero]

private noncomputable abbrev rSeries : ℚ⟦X⟧ := Xq * Ring.inverse (1 - Xq)
private noncomputable def psiW (w : ℕ → ℚ) (k : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun n ↦
  ∑ m ∈ Icc 1 n, w m * PowerSeries.coeff n (rSeries ^ (k * (m - 1)) * v321DiagSeries m)
private noncomputable def psiWFin (w : ℕ → ℚ) (k M : ℕ) : ℚ⟦X⟧ :=
  ∑ m ∈ Icc 1 M, PowerSeries.C (w m) * (rSeries ^ (k * (m - 1)) * v321DiagSeries m)
private noncomputable abbrev psi0 (k : ℕ) : ℚ⟦X⟧ := psiW (fun _ ↦ 1) k
private noncomputable abbrev psi1 (k : ℕ) : ℚ⟦X⟧ := psiW (fun m ↦ ((m - 1 : ℕ) : ℚ)) k

private lemma psiWFin_succ (w : ℕ → ℚ) (j L : ℕ) : psiWFin w j (L + 1) = psiWFin w j L +
    PowerSeries.C (w (L + 1)) * (rSeries ^ (j * L) * v321DiagSeries (L + 1)) := by
  simpa [psiWFin] using sum_Icc_succ_top (by omega : 1 ≤ L + 1)
    (fun m ↦ PowerSeries.C (w m) * (rSeries ^ (j * (m - 1)) * v321DiagSeries m))

private lemma coeff_mul_psiW_eq (w : ℕ → ℚ) {k n : ℕ} (A : ℚ⟦X⟧) (M : ℕ) (hnM : n ≤ M) :
    PowerSeries.coeff n (A * psiW w k) = PowerSeries.coeff n (A * psiWFin w k M) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine sum_congr rfl fun p hp ↦ congr_arg _ ?_
  have hpM : p.2 ≤ M := by have := mem_antidiagonal.mp hp; omega
  simp only [psiW, psiWFin, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul]
  refine sum_subset (Icc_subset_Icc_right hpM) fun m hm hnot ↦ ?_
  rw [mem_Icc] at hm hnot; rw [coeff_mul_v321DiagSeries_of_lt _ (by omega), mul_zero]

private lemma r_mul_one_sub_X_pow (d : ℕ) : rSeries ^ d * (1 - Xq) ^ d = Xq ^ d := by
  rw [← mul_pow, mul_assoc, Ring.inverse_mul_cancel _ isUnit_one_sub_X, mul_one]

private lemma term_step_321 {k m : ℕ} (hm : 1 ≤ m) :
    (1 - 3 * Xq + Xq ^ 2) * (rSeries ^ (k * m) * v321DiagSeries (m + 1)) =
      Xq * (1 - 2 * Xq) * rSeries ^ k * (rSeries ^ (k * (m - 1)) * v321DiagSeries m) -
      Xq ^ 2 * (rSeries ^ ((k + 1) * m) * v321DiagSeries (m + 1)) := by
  set q := Ring.inverse (1 - Xq)
  have hqm : (1 - Xq) ^ m * q ^ m = 1 := by
    rw [← mul_pow, Ring.mul_inverse_cancel _ isUnit_one_sub_X, one_pow]
  have hkm : rSeries ^ (k * m) = rSeries ^ k * rSeries ^ (k * (m - 1)) := by
    rw [← pow_add]; congr 1; cases m with | zero => omega | succ d => simp; ring
  have hpow : Xq ^ (m + 2) * q ^ m = Xq ^ 2 * rSeries ^ m := by
    rw [pow_add Xq m 2, mul_right_comm, mul_pow]; ring
  have hkm1 : rSeries ^ m * rSeries ^ (k * m) = rSeries ^ ((k + 1) * m) := by
    rw [← pow_add]; congr 1; ring
  have hrec := congr_arg (rSeries ^ (k * m) * q ^ m * ·)
    (v321DiagSeries_rec_rel (m := m + 1) (by omega))
  simp only [Nat.add_sub_cancel] at hrec
  linear_combination hrec -
    (1 - 3 * Xq + Xq ^ 2) * rSeries ^ (k * m) * v321DiagSeries (m + 1) * hqm -
    rSeries ^ (k * m) * v321DiagSeries (m + 1) * hpow -
    Xq ^ 2 * v321DiagSeries (m + 1) * hkm1 +
    Xq * (1 - 2 * Xq) * rSeries ^ (k * m) * v321DiagSeries m * hqm +
    Xq * (1 - 2 * Xq) * v321DiagSeries m * hkm

private lemma psiW_kernel_step {w : ℕ → ℚ} {c : ℚ}
    (hw_succ : ∀ m : ℕ, 1 ≤ m → w (m + 1) = w m + c) (k : ℕ) :
    v321Denom (k + 1) * psiW w k = PowerSeries.C (w 1) * Xq * (1 - 2 * Xq) * (1 - Xq) ^ k +
      PowerSeries.C c * (1 - 2 * Xq) * Xq ^ (k + 1) * psi0 k -
      Xq ^ 2 * (1 - Xq) ^ k * psiW w (k + 1) := by
  let w0 : ℕ → ℚ := fun _ ↦ 1
  have hrk : (1 - Xq) ^ k * (Xq * (1 - 2 * Xq) * rSeries ^ k) = (1 - 2 * Xq) * Xq ^ (k + 1) := by
    rw [show (1 - Xq) ^ k * (Xq * (1 - 2 * Xq) * rSeries ^ k) =
      (1 - 2 * Xq) * Xq * (rSeries ^ k * (1 - Xq) ^ k) by ring,
      r_mul_one_sub_X_pow k, pow_succ]; ring
  have hsum : ∀ M : ℕ, (1 - 3 * Xq + Xq ^ 2) * psiWFin w k (M + 1) =
      PowerSeries.C (w 1) * Xq * (1 - 2 * Xq) +
        Xq * (1 - 2 * Xq) * rSeries ^ k * (psiWFin w k M + PowerSeries.C c * psiWFin w0 k M) -
        Xq ^ 2 * psiWFin w (k + 1) (M + 1) := fun M ↦ by
    induction M with
    | zero =>
      simp only [psiWFin, zero_add, Icc_self, sum_singleton, Nat.sub_self, mul_zero, pow_zero,
        one_mul, show Icc 1 0 = ∅ from rfl, sum_empty, add_zero]
      have h1 : (1 - Xq) * v321DiagSeries 1 = Xq := by
        rw [v321DiagSeries_one_eq, mul_left_comm, Ring.mul_inverse_cancel _ isUnit_one_sub_X,
          mul_one]
      linear_combination PowerSeries.C (w 1) * (1 - 2 * Xq) * h1
    | succ M' ih =>
      have hcast : PowerSeries.C (w (M' + 2)) =
          PowerSeries.C (w (M' + 1)) + PowerSeries.C c * PowerSeries.C (w0 (M' + 1)) := by
        simp [w0, hw_succ (M' + 1) (by omega), map_add]
      rw [psiWFin_succ w k (M' + 1), mul_add, ih, psiWFin_succ w k M', psiWFin_succ w0 k M',
        psiWFin_succ w (k + 1) (M' + 1), mul_left_comm (1 - 3 * Xq + Xq ^ 2),
        term_step_321 (m := M' + 1) (k := k) (by omega), Nat.add_sub_cancel, hcast]; ring
  ext n
  have hfin : (1 - 3 * Xq + Xq ^ 2) * (1 - Xq) ^ k * psiWFin w k (n + 1) -
        (1 - 2 * Xq) * Xq ^ (k + 1) * psiWFin w k n =
      PowerSeries.C (w 1) * Xq * (1 - 2 * Xq) * (1 - Xq) ^ k +
      PowerSeries.C c * (1 - 2 * Xq) * Xq ^ (k + 1) * psiWFin w0 k n -
      Xq ^ 2 * (1 - Xq) ^ k * psiWFin w (k + 1) (n + 1) := by
    linear_combination (1 - Xq) ^ k * hsum n +
      (psiWFin w k n + PowerSeries.C c * psiWFin w0 k n) * hrk
  have hn := congr_arg (PowerSeries.coeff n) hfin
  simp only [map_sub, map_add] at hn
  rw [← coeff_mul_psiW_eq w _ (n + 1) (by omega), ← coeff_mul_psiW_eq w _ n (le_refl n),
    ← coeff_mul_psiW_eq w0 _ n (le_refl n), ← coeff_mul_psiW_eq w _ (n + 1) (by omega)] at hn
  rw [v321Denom_def, Nat.add_sub_cancel, sub_mul]
  simpa only [psi0, map_sub, map_add, mul_assoc] using hn

private lemma psi0_kernel_eq (k : ℕ) : v321Denom (k + 1) * psi0 k =
    Xq * (1 - 2 * Xq) * (1 - Xq) ^ k - Xq ^ 2 * (1 - Xq) ^ k * psi0 (k + 1) := by
  simpa using psiW_kernel_step (w := fun _ ↦ 1) (c := 0) (fun _ _ ↦ by ring) k

private lemma psi1_kernel_eq (k : ℕ) : v321Denom (k + 1) * psi1 k =
    (1 - 2 * Xq) * Xq ^ (k + 1) * psi0 k - Xq ^ 2 * (1 - Xq) ^ k * psi1 (k + 1) := by
  simpa using psiW_kernel_step (w := fun m ↦ ((m - 1 : ℕ) : ℚ)) (c := 1) (fun m hm ↦ by
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩; simp [Nat.cast_add]) k

private lemma X_mul_psi1_zero :
    Xq * psi1 0 = (1 - 2 * Xq) * catalanAvoid12Series ℚ 3 2 1 - Xq := by
  ext n; refine (?_ : HasSum _ (PowerSeries.coeff n (Xq * psi1 0))).unique
    ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℚ).mp hasSum_weighted_v321DiagSeries n)
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    exact hasSum_sum_of_ne_finset_zero (s := ∅) fun m _ ↦ by
      rw [map_mul, constantCoeff_v321DiagSeries, mul_zero]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [psi1, psiW, zero_mul, pow_zero, one_mul, PowerSeries.coeff_mk,
      sum_Icc_one_eq_range, Nat.add_sub_cancel]
    have hshift :
        ∑ m ∈ range k, PowerSeries.coeff (k + 1) ((m : ℚ⟦X⟧) * Xq * v321DiagSeries (m + 1)) =
        ∑ m ∈ range k, ((m : ℕ) : ℚ) * PowerSeries.coeff k (v321DiagSeries (m + 1)) :=
      sum_congr rfl fun m _ ↦ by
        rw [natCast_X_mul_v321Diag, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    rw [← hshift]; refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
    rw [mem_range, not_lt] at hm
    rw [natCast_X_mul_v321Diag, PowerSeries.coeff_C_mul, coeff_X_mul_v321Diag_of_le (by omega),
      mul_zero]

private lemma coeff_X_pow_mul_of_lt {d n : ℕ} (F : ℚ⟦X⟧) (h : n < d) :
    PowerSeries.coeff n (Xq ^ d * F) = 0 := by
  rw [PowerSeries.coeff_mul]; exact sum_eq_zero fun p hp ↦ by
    simp [PowerSeries.coeff_X_pow, show p.1 ≠ d by have := mem_antidiagonal.mp hp; omega]

/-- Formal `HasSum` decomposition of `catalanAvoid12Series ℚ 3 2 1 - X / (1 - 2X)` in `ℚ⟦X⟧`. -/
theorem hasSum_catalanAvoid12Series_321_sub :
    HasSum (fun i : ℕ ↦ -th321Term (i + 1))
      (catalanAvoid12Series ℚ 3 2 1 - PowerSeries.X * Ring.inverse (1 - 2 * PowerSeries.X)) := by
  let S : ℕ → ℚ⟦X⟧ := fun k ↦ ∑ j ∈ Icc 1 k, Xq ^ j * Ring.inverse (v321Denom j)
  let M : ℕ → ℚ⟦X⟧ := fun k ↦ (1 - 2 * Xq) * S k
  let K : ℕ → ℚ⟦X⟧ := fun k ↦ (-1 : ℚ⟦X⟧) ^ k * Xq ^ (2 * k + 1) * (1 - Xq) ^ (Nat.choose k 2) *
    Ring.inverse (1 - 2 * Xq) * Ring.inverse (∏ j ∈ Icc 1 k, v321Denom j)
  have h2X := Ring.inverse_mul_cancel _ isUnit_one_sub_two_X
  have hstep : ∀ k : ℕ, K k * (psi1 k + M k * psi0 k) =
      -th321Term (k + 1) + K (k + 1) * (psi1 (k + 1) + M (k + 1) * psi0 (k + 1)) := fun k ↦ by
    have huD := isUnit_v321Denom (j := k + 1) (by omega)
    set d := Ring.inverse (v321Denom (k + 1))
    have hinv_prod : Ring.inverse (∏ j ∈ Icc 1 (k + 1), v321Denom j) =
        Ring.inverse (∏ j ∈ Icc 1 k, v321Denom j) * d := by
      rw [prod_Icc_succ_top (by omega), Ring.mul_inverse_rev]; ring
    have hM_succ : M (k + 1) = M k + (1 - 2 * Xq) * Xq ^ (k + 1) * d := by
      simp only [M, S]; rw [sum_Icc_succ_top (by omega)]; ring
    have hp0 : psi0 k = d *
        (Xq * (1 - 2 * Xq) * (1 - Xq) ^ k - Xq ^ 2 * (1 - Xq) ^ k * psi0 (k + 1)) := by
      rw [← psi0_kernel_eq k, ← mul_assoc, Ring.inverse_mul_cancel _ huD, one_mul]
    have hp1 : psi1 k = d *
        ((1 - 2 * Xq) * Xq ^ (k + 1) * psi0 k - Xq ^ 2 * (1 - Xq) ^ k * psi1 (k + 1)) := by
      rw [← psi1_kernel_eq k, ← mul_assoc, Ring.inverse_mul_cancel _ huD, one_mul]
    have hcomb : psi1 k + M k * psi0 k = M (k + 1) * d * Xq * (1 - 2 * Xq) * (1 - Xq) ^ k -
        d * Xq ^ 2 * (1 - Xq) ^ k * (psi1 (k + 1) + M (k + 1) * psi0 (k + 1)) := by
      rw [show psi1 k + M k * psi0 k = M (k + 1) * psi0 k -
        d * Xq ^ 2 * (1 - Xq) ^ k * psi1 (k + 1) by rw [hp1, hM_succ]; ring, hp0]; ring
    have hch : (1 - Xq) ^ Nat.choose k 2 * (1 - Xq) ^ k = (1 - Xq) ^ Nat.choose (k + 1) 2 := by
      rw [← pow_add, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hterm1 : K k * (M (k + 1) * d * Xq * (1 - 2 * Xq) * (1 - Xq) ^ k) =
        -th321Term (k + 1) := by
      rw [show K k * (M (k + 1) * d * Xq * (1 - 2 * Xq) * (1 - Xq) ^ k) = (-1 : ℚ⟦X⟧) ^ k *
          (Xq ^ (2 * k + 1) * Xq) * ((1 - Xq) ^ Nat.choose k 2 * (1 - Xq) ^ k) *
          (Ring.inverse (1 - 2 * Xq) * (1 - 2 * Xq)) * (1 - 2 * Xq) * S (k + 1) *
          (Ring.inverse (∏ j ∈ Icc 1 k, v321Denom j) * d) by simp only [K, M]; ring,
        ← pow_succ, hch, h2X, ← hinv_prod, th321Term_def, pow_succ]; simp only [S]; ring
    have hterm2 : K k * (d * Xq ^ 2 * (1 - Xq) ^ k) = -K (k + 1) := by
      rw [show K k * (d * Xq ^ 2 * (1 - Xq) ^ k) = (-1 : ℚ⟦X⟧) ^ k *
          (Xq ^ (2 * k + 1) * Xq ^ 2) * ((1 - Xq) ^ Nat.choose k 2 * (1 - Xq) ^ k) *
          Ring.inverse (1 - 2 * Xq) * (Ring.inverse (∏ j ∈ Icc 1 k, v321Denom j) * d)
          by simp only [K]; ring, ← pow_add, hch, ← hinv_prod]; simp only [K, pow_succ]; ring
    rw [hcomb]
    linear_combination hterm1 - (psi1 (k + 1) + M (k + 1) * psi0 (k + 1)) * hterm2
  have htel : ∀ N : ℕ, catalanAvoid12Series ℚ 3 2 1 - Xq * Ring.inverse (1 - 2 * Xq) =
      (∑ i ∈ range N, -th321Term (i + 1)) + K N * (psi1 N + M N * psi0 N) := fun N ↦ by
    induction N with
    | zero =>
      simp only [range_zero, sum_empty, zero_add, M, K, S,
        Icc_eq_empty_of_lt (by norm_num : 1 > 0), sum_empty, prod_empty, mul_zero, zero_mul,
        add_zero, pow_zero, one_mul, Ring.inverse_one, mul_one,
        show Nat.choose 0 2 = 0 by simp, pow_one]
      linear_combination -Ring.inverse (1 - 2 * Xq) * X_mul_psi1_zero +
        catalanAvoid12Series ℚ 3 2 1 * h2X.symm
    | succ N ih => rw [ih, hstep N, sum_range_succ]; ring
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  have hf0 : ∀ i ∉ range n, PowerSeries.coeff n (-th321Term (i + 1)) = 0 := fun i hi ↦ by
    rw [mem_range, not_lt] at hi; rw [map_neg, th321Term_def]
    rw [mul_assoc ((-1 : ℚ⟦X⟧) ^ (i + 1)), mul_comm ((-1 : ℚ⟦X⟧) ^ (i + 1)), mul_assoc,
      mul_assoc, mul_assoc, mul_assoc, coeff_X_pow_mul_of_lt _ (by omega), neg_zero]
  have hsum_eq : ∑ i ∈ range n, PowerSeries.coeff n (-th321Term (i + 1)) =
      PowerSeries.coeff n (catalanAvoid12Series ℚ 3 2 1 - Xq * Ring.inverse (1 - 2 * Xq)) := by
    have ht := congr_arg (PowerSeries.coeff n) (htel n); rw [map_add, map_sum] at ht
    have hK0 : PowerSeries.coeff n (K n * (psi1 n + M n * psi0 n)) = 0 := by
      rw [show K n * (psi1 n + M n * psi0 n) = Xq ^ (2 * n + 1) *
          ((-1 : ℚ⟦X⟧) ^ n * (1 - Xq) ^ Nat.choose n 2 * Ring.inverse (1 - 2 * Xq) *
            Ring.inverse (∏ j ∈ Icc 1 n, v321Denom j) * (psi1 n + M n * psi0 n)) by
          simp only [K]; ring, coeff_X_pow_mul_of_lt _ (by omega)]
    rw [hK0, add_zero] at ht; exact ht.symm
  rw [← hsum_eq]; exact hasSum_sum_of_ne_finset_zero hf0

/-- Formal `tsum` generating-function identity for `3-21`-avoiding Catalan words in `ℚ⟦X⟧`. -/
theorem catalanAvoid12Series_321_eq_tsum :
    catalanAvoid12Series ℚ 3 2 1 =
      PowerSeries.X * Ring.inverse (1 - 2 * PowerSeries.X) - ∑' i : ℕ, th321Term (i + 1) := by
  have h := hasSum_catalanAvoid12Series_321_sub.tsum_eq; rw [tsum_neg] at h
  exact eq_sub_of_add_eq (by linear_combination -h)

end Papers.arxiv_2405_12435
