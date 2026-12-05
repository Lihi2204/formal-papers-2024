module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrison, Marijn J. H. Heule,
   Bernardo Subercaseaux, "PackIt! Gamified Rectangle Packing", arXiv:2403.12195 (v1),
   https://arxiv.org/abs/2403.12195v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12195.ComplexityNP

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gadget Geometry and Backward Direction of the Reduction (`arXiv:2403.12195v1`)

Establishes the column-width forcing geometry, empty-cell count, and backward direction
(`4-Restricted-3-Partition` → `SolitairePackIt!`) of Section 6 (`complexity.tex:209-271`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `gadgetRect` and `eq_gadgetRect_of_disjoint`: every rectangle disjoint from the initially filled
  cells of `packItGadgetGrid xs` lies inside a single middle column `3 * g + 1` above row `T`.
- `emptyCells_card_eq`: exact empty-cell count `tri (xs.foldl max 0) + (xs.foldl max 0 / 2 - 1)`
  across `E`, `S(1)`, and the `D`/`S` gadget columns (`complexity.tex:314-335`).
- `packItReduction_of_mem_fourRestricted`: every yes-instance of
  `fourRestrictedThreePartitionLanguage` maps to a yes-instance of `solitairePackItLanguage`
  (`complexity.tex:253-271`, backward direction of Lemma 1).

## Source correspondence

- `complexity.tex` (lines 209--271, 314--335): gadget geometry,
  empty-cell accounting, and backward direction of Lemma 1 (`lemma:reduction`).

## Formalization Notes

1. `complexity.tex` (line 232, `arXiv:2403.12195v1`): omits the $3$ columns of the single $S(1)$
   gadget in the display equation for $T'$, giving $T' = n + 3 \cdot (\max(\mathcal{A}) / 2 - 1)$
   instead of $n + 3 \cdot (\max(\mathcal{A}) / 2)$; the strict padding bound $T' < T + n$
   holds identically (`packItGadget_bounds`).
-/

public section

namespace Papers.arxiv_2403_12195

open Combinatorics.Grid Computability

/-! ### Section 1: Gadget Geometry, Width-1 Forcing, and Empty-Cell Count -/

/-- A vertical `h × 1` rectangle placed at row `y` in the middle column `3 * g + 1` of the `g`-th
gadget (`0`-indexed). -/
@[expose] def gadgetRect (g y h : ℕ) (hh : 1 ≤ h) : GenIntRect 2 :=
  mkGridRect y (3 * g + 1) h 1 hh le_rfl

/-- Unfolding equation for `gadgetRect`. -/
lemma gadgetRect_def (g y h : ℕ) (hh : 1 ≤ h) :
    gadgetRect g y h hh = mkGridRect y (3 * g + 1) h 1 hh le_rfl := rfl

@[simp, grind =] lemma card_toFinset_gadgetRect (g y h : ℕ) (hh : 1 ≤ h) :
    (gadgetRect g y h hh).toFinset.card = h := by
  rw [gadgetRect_def, card_toFinset_mkGridRect, mul_one]

/-- Pointwise membership characterization for `(gadgetRect g y h hh).toFinset`. -/
lemma mem_toFinset_gadgetRect {g y h : ℕ} (hh : 1 ≤ h) {p : Fin 2 → ℤ} :
    p ∈ (gadgetRect g y h hh).toFinset ↔
      (y : ℤ) ≤ p 0 ∧ p 0 < (y + h : ℕ) ∧ p 1 = (3 * g + 1 : ℕ) := by
  rw [gadgetRect_def, GenIntRect.mem_toFinset, Fin.forall_fin_two]
  simp only [mkGridRect_lower_zero, mkGridRect_lower_one, mkGridRect_upper_zero,
    mkGridRect_upper_one]; omega

private lemma foldl_max_le_and_mem (L : List ℕ) (acc : ℕ) :
    acc ≤ L.foldl max acc ∧ ∀ b ∈ L, b ≤ L.foldl max acc := by
  induction L generalizing acc with
  | nil => exact ⟨le_rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | cons x L ih =>
    obtain ⟨h1, h2⟩ := ih (max acc x)
    exact ⟨le_trans (le_max_left _ _) h1, fun b hb ↦ (List.mem_cons.mp hb).elim
      (fun h ↦ by subst h; exact le_trans (le_max_right _ _) h1) (h2 b)⟩

/-- For any `4-Restricted-3-Partition` instance `xs`, the maximum element is divisible by `4` and
at least `12`. -/
lemma max_dvd_four {xs : List ℕ} (h4 : RestrictedThreePartition.IsFourRestricted xs) :
    4 ∣ xs.foldl max 0 ∧ 12 ≤ xs.foldl max 0 := by
  have hb := packItGadget_bounds h4
  have hwf := h4.1
  have hn3 := RestrictedThreePartition.three_le_length_of_isWellFormed hwf
  have hle := (foldl_max_le_and_mem xs 0).2
  have hpt (i : ℕ) (hi : i < 3) : 0 < xs[i]'(by omega) ∧ 4 ∣ xs[i]'(by omega) ∧
      xs[i]'(by omega) ≤ xs.foldl max 0 :=
    have hm := List.getElem_mem (show i < xs.length by omega)
    ⟨RestrictedThreePartition.pos_of_mem_of_isWellFormed hwf hm, h4.2 _ hm, hle _ hm⟩
  have h0 := hpt 0 (by omega); have h1 := hpt 1 (by omega); have h2 := hpt 2 (by omega)
  have h01 : xs[0] ≠ xs[1] := mt (List.Nodup.getElem_inj_iff hwf.2.2.1).mp (by decide)
  have h12 : xs[1] ≠ xs[2] := mt (List.Nodup.getElem_inj_iff hwf.2.2.1).mp (by decide)
  have h02 : xs[0] ≠ xs[2] := mt (List.Nodup.getElem_inj_iff hwf.2.2.1).mp (by decide)
  exact ⟨h4.2 _ hb.2.1, by omega⟩

/-- Existence of an element exceeding `m` in `xs` is equivalent to `m < xs.foldl max 0`. -/
lemma exists_gt_iff_lt_max {xs : List ℕ}
    (h4 : RestrictedThreePartition.IsFourRestricted xs) (m : ℕ) :
    (∃ a ∈ xs, m < a) ↔ m < xs.foldl max 0 := by
  have hb := packItGadget_bounds h4
  have hle := (foldl_max_le_and_mem xs 0).2
  exact ⟨fun ⟨a, ha, hma⟩ ↦ lt_of_lt_of_le hma (hle a ha), fun hm ↦ ⟨_, hb.2.1, hm⟩⟩

/-- Exact characterization of initially empty (`false`) cells in `gadgetCellBool`. -/
lemma gadgetCellBool_false_iff {xs : List ℕ}
    (h4 : RestrictedThreePartition.IsFourRestricted xs) {r c : ℕ} :
    gadgetCellBool xs (RestrictedThreePartition.targetSum xs) xs.length r c = false ↔
      r < RestrictedThreePartition.targetSum xs ∧ c % 3 = 1 ∧
      (c / 3 < xs.length / 3 ∨
       (c / 3 = xs.length / 3 ∧ r = 0) ∨
       (xs.length / 3 < c / 3 ∧
         let m := 2 * (c / 3 - xs.length / 3 - 1) + 3
         m < xs.foldl max 0 ∧
         ((m - 1 ∈ xs ∧ r < m + 1) ∨ (m - 1 ∉ xs ∧ r < 2 * m + 1 ∧ r ≠ m)))) := by
  rw [gadgetCellBool_def]
  have hex : ∀ m, (∃ a ∈ xs, m < a) ↔ m < xs.foldl max 0 := exists_gt_iff_lt_max h4
  by_cases hr : RestrictedThreePartition.targetSum xs ≤ r
  · simp [hr, show ¬r < RestrictedThreePartition.targetSum xs by omega]
  · simp only [hr, ↓reduceIte, show r < RestrictedThreePartition.targetSum xs by omega, true_and]
    by_cases hc : c % 3 ≠ 1
    · simp [hc]
    · have hc1 : c % 3 = 1 := by omega
      simp only [hc1, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
      by_cases hg1 : c / 3 < xs.length / 3
      · simp [hg1]
      · by_cases hg2 : c / 3 = xs.length / 3
        · simp [hg2]
        · have hgt : xs.length / 3 < c / 3 := by omega
          simp only [hg1, hg2, hgt, ↓reduceIte, false_or, true_and]
          by_cases hm : 2 * (c / 3 - xs.length / 3 - 1) + 3 < xs.foldl max 0
          · have hex_t : ∃ a ∈ xs, 2 * (c / 3 - xs.length / 3 - 1) + 3 < a := (hex _).mpr hm
            rw [ite_eq_right (not_not.mpr hex_t)]
            simp only [hm, true_and]
            by_cases hmem : 2 * (c / 3 - xs.length / 3 - 1) + 3 - 1 ∈ xs
            · simp only [hmem, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false,
                false_or, decide_eq_false_iff_not, not_le]
            · simp only [hmem, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or,
                decide_eq_false_iff_not, not_or, not_le]
              tauto
          · have hnex : ¬∃ a ∈ xs, 2 * (c / 3 - xs.length / 3 - 1) + 3 < a := by
              rwa [hex]
            simp [hm, hnex]

/-- Every rectangle disjoint from the initially filled cells of `packItGadgetGrid xs` lies inside a
single middle column `3 * g + 1` and strictly above row `T`, hence has width `1` (`sideCard 1 = 1`)
and takes the form `gadgetRect g y h hh`. -/
lemma eq_gadgetRect_of_disjoint {xs : List ℕ}
    (h4 : RestrictedThreePartition.IsFourRestricted xs) {R : GenIntRect 2}
    (hfit : rectFits (packItGridDim xs) (packItGridDim xs) R)
    (hdisj : Disjoint R.toFinset (matrixUsedCells (packItGadgetGrid xs))) :
    ∃ g y h : ℕ, ∃ hh : 1 ≤ h,
      R = gadgetRect g y h hh ∧ y + h ≤ RestrictedThreePartition.targetSum xs := by
  have hfb := rectFits_iff_bounds.mp hfit
  have hle0 := R.le 0; have hle1 := R.le 1
  lift R.lower 0 to ℕ using hfb.1 with y hy
  lift R.lower 1 to ℕ using hfb.2.2.1 with c₀ hc₀
  lift R.upper 0 to ℕ using le_trans hfb.1 hle0 with y₁ hy₁
  lift R.upper 1 to ℕ using le_trans hfb.2.2.1 hle1 with c₁ hc₁
  have hempty : ∀ r c : ℕ, y ≤ r → r ≤ y₁ → c₀ ≤ c → c ≤ c₁ →
      gadgetCellBool xs (RestrictedThreePartition.targetSum xs) xs.length r c = false := by
    intro r c hr0 hr1 hc_lo hc_hi
    have hrN : r < packItGridDim xs := by omega
    have hcN : c < packItGridDim xs := by omega
    have hpR : (![(r : ℤ), (c : ℤ)] : Fin 2 → ℤ) ∈ R.toFinset := by
      rw [GenIntRect.mem_toFinset, Fin.forall_fin_two]
      simp [← hy, ← hy₁, ← hc₀, ← hc₁]; omega
    by_contra htrue
    have hgt : packItGadgetGrid xs ⟨r, hrN⟩ ⟨c, hcN⟩ = true := by
      rw [packItGadgetGrid_apply]; exact Bool.eq_true_of_not_eq_false htrue
    exact Finset.disjoint_left.mp hdisj hpR
      ((mem_matrixUsedCells_iff (packItGadgetGrid xs) ⟨r, hrN⟩ ⟨c, hcN⟩).mpr hgt)
  have hc0_mod : c₀ % 3 = 1 :=
    (gadgetCellBool_false_iff h4).mp (hempty y c₀ le_rfl (by omega) le_rfl (by omega)) |>.2.1
  have hc_eq : c₁ = c₀ := by
    by_contra hne
    have hc1_le : c₀ + 1 ≤ c₁ := by omega
    have hc1_mod := (gadgetCellBool_false_iff h4).mp
      (hempty y (c₀ + 1) le_rfl (by omega) (by omega) hc1_le) |>.2.1
    omega
  subst hc_eq
  have hy1_lt : y₁ < RestrictedThreePartition.targetSum xs :=
    (gadgetCellBool_false_iff h4).mp (hempty y₁ c₁ (by omega) le_rfl le_rfl le_rfl) |>.1
  refine ⟨c₁ / 3, y, y₁ - y + 1, by omega, ?_, by omega⟩
  ext i <;> fin_cases i <;>
    simp [gadgetRect_def, mkGridRect_lower_zero, mkGridRect_lower_one,
      mkGridRect_upper_zero, mkGridRect_upper_one] <;> omega

/-- Exact empty-cell count in `packItGadgetGrid xs` (`complexity.tex:314-335`): the total number of
initially empty cells equals `tri (xs.foldl max 0) + (xs.foldl max 0 / 2 - 1)`. -/
lemma emptyCells_card_eq {xs : List ℕ}
    (h4 : RestrictedThreePartition.IsFourRestricted xs) :
    (packItGridDim xs) * (packItGridDim xs) -
      (matrixUsedCells (packItGadgetGrid xs)).card =
      tri (xs.foldl max 0) + (xs.foldl max 0 / 2 - 1) := by
  let N := packItGridDim xs; let T := RestrictedThreePartition.targetSum xs
  let n := xs.length; let k0 := n / 3; let M := xs.foldl max 0
  have hb := packItGadget_bounds h4
  obtain ⟨hdvdM, hM12⟩ := max_dvd_four h4
  have hwf := h4.1
  have hpart : (Finset.univ : Finset (Fin N × Fin N)).card =
      ((Finset.univ : Finset (Fin N × Fin N)).filter
        fun p ↦ packItGadgetGrid xs p.1 p.2 = true).card +
      ((Finset.univ : Finset (Fin N × Fin N)).filter
        fun p ↦ packItGadgetGrid xs p.1 p.2 = false).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp_all)]
    congr 1; ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    cases packItGadgetGrid xs p.1 p.2 <;> simp
  have hused_card : (matrixUsedCells (packItGadgetGrid xs)).card =
      ((Finset.univ : Finset (Fin N × Fin N)).filter
        fun p ↦ packItGadgetGrid xs p.1 p.2 = true).card := by
    rw [matrixUsedCells_def, Finset.card_image_of_injective]
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_inj, Fin.val_inj] at h0 h1
    exact Prod.ext h0 h1
  have huniv : (Finset.univ : Finset (Fin N × Fin N)).card = N * N := by simp
  suffices hemp : ((Finset.univ : Finset (Fin N × Fin N)).filter
      fun p ↦ packItGadgetGrid xs p.1 p.2 = false).card = tri M + (M / 2 - 1) by
    rw [huniv, ← hused_card, hemp] at hpart
    dsimp only [N, M] at hpart; omega
  let colCount (g : ℕ) : ℕ :=
    if g < k0 then T
    else if g = k0 then 1
    else if g < k0 + M / 2 then
      let m := 2 * (g - k0 - 1) + 3
      if m - 1 ∈ xs then m + 1 else 2 * m
    else 0
  have hbij_col : ((Finset.univ : Finset (Fin N × Fin N)).filter
      fun p ↦ packItGadgetGrid xs p.1 p.2 = false).card =
      ∑ g ∈ Finset.range (k0 + M / 2), colCount g := by
    have hcol_bound : 3 * (k0 + M / 2) < N := hb.2.2.2.2.2
    rw [show ((Finset.univ : Finset (Fin N × Fin N)).filter
          fun p ↦ packItGadgetGrid xs p.1 p.2 = false).card =
        ∑ g ∈ Finset.range (k0 + M / 2),
          ((Finset.univ : Finset (Fin T)).filter
            fun r ↦ gadgetCellBool xs T n r.1 (3 * g + 1) = false).card from ?_]
    · refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hg_lt := Finset.mem_range.mp hg
      have hdiv : (3 * g + 1) / 3 = g := by omega
      have hmod : (3 * g + 1) % 3 = 1 := by omega
      by_cases hgk : g < k0
      · have hall : ((Finset.univ : Finset (Fin T)).filter
            fun r ↦ gadgetCellBool xs T n r.1 (3 * g + 1) = false) = Finset.univ := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          dsimp only [T, n]
          rw [gadgetCellBool_false_iff h4]
          exact ⟨r.2, hmod, Or.inl (hdiv.symm ▸ hgk)⟩
        rw [hall, Finset.card_fin]; simp [colCount, hgk]
      · by_cases hge : g = k0
        · subst hge
          have h0_lt : 0 < T := by have := hb.2.2.2.1; omega
          have h1s : ((Finset.univ : Finset (Fin T)).filter
              fun r ↦ gadgetCellBool xs T n r.1 (3 * k0 + 1) = false) = {⟨0, h0_lt⟩} := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            dsimp only [T, n]
            rw [gadgetCellBool_false_iff h4]
            have hrT : r.1 < RestrictedThreePartition.targetSum xs := r.2
            simp only [hrT, hmod, hdiv, true_and]
            omega
          rw [h1s, Finset.card_singleton]; simp [colCount]
        · have hgt : k0 < g := by omega
          let m := 2 * (g - k0 - 1) + 3
          have hm_lt_M : m < M := by rcases hdvdM with ⟨q, hq⟩; dsimp [m, M] at *; omega
          have h2m1_lt_T : 2 * m + 1 < T := hb.2.2.2.2.1 m hm_lt_M
          by_cases hmem : m - 1 ∈ xs
          · have hsub : ((Finset.univ : Finset (Fin T)).filter
                fun r ↦ gadgetCellBool xs T n r.1 (3 * g + 1) = false) =
                (Finset.range (m + 1)).attach.image
                  fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) (by omega)⟩ := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Fin.ext_iff, Subtype.exists]
              dsimp only [T, n]
              rw [gadgetCellBool_false_iff h4]
              have hrT : r.1 < RestrictedThreePartition.targetSum xs := r.2
              simp only [hrT, hmod, hdiv, show ¬g < xs.length / 3 from hgk,
                show g ≠ xs.length / 3 from hge, show xs.length / 3 < g from hgt,
                true_and, false_or]
              simp only [show 2 * (g - xs.length / 3 - 1) + 3 = m from rfl,
                show xs.foldl max 0 = M from rfl, hm_lt_M, hmem, not_true_eq_false, false_and,
                or_false, true_and, false_or]
              exact ⟨fun hr ↦ ⟨r.1, Finset.mem_range.mpr hr, rfl⟩,
                fun ⟨a, ha, har⟩ ↦ har ▸ Finset.mem_range.mp ha⟩
            rw [hsub, Finset.card_image_of_injective _ fun x y h ↦
              Subtype.ext (Fin.mk.inj h), Finset.card_attach, Finset.card_range]
            dsimp only [colCount]; simp only [hgk, hge, hg_lt, ↓reduceIte]
            rw [ite_eq_left hmem]
          · have hsub : ((Finset.univ : Finset (Fin T)).filter
                fun r ↦ gadgetCellBool xs T n r.1 (3 * g + 1) = false) =
                ((Finset.range (2 * m + 1)).erase m).attach.image fun x ↦
                  ⟨x.1, lt_trans (Finset.mem_range.mp (Finset.mem_of_mem_erase x.2)) h2m1_lt_T⟩
                := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Fin.ext_iff, Subtype.exists]
              dsimp only [T, n]
              rw [gadgetCellBool_false_iff h4]
              have hrT : r.1 < RestrictedThreePartition.targetSum xs := r.2
              simp only [hrT, hmod, hdiv, show ¬g < xs.length / 3 from hgk,
                show g ≠ xs.length / 3 from hge, show xs.length / 3 < g from hgt,
                true_and, false_or]
              simp only [show 2 * (g - xs.length / 3 - 1) + 3 = m from rfl,
                show xs.foldl max 0 = M from rfl, hm_lt_M, hmem, false_and, not_false_eq_true,
                true_and, false_or]
              exact ⟨fun ⟨hr, hne⟩ ↦ ⟨r.1, Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr hr⟩,
                rfl⟩, fun ⟨a, ha, har⟩ ↦ ⟨har ▸ Finset.mem_range.mp (Finset.mem_of_mem_erase ha),
                  har ▸ (Finset.mem_erase.mp ha).1⟩⟩
            rw [hsub, Finset.card_image_of_injective _ fun x y h ↦
              Subtype.ext (Fin.mk.inj h), Finset.card_attach,
              Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
            dsimp only [colCount]; simp only [hgk, hge, hg_lt, ↓reduceIte]
            rw [ite_eq_right hmem]; omega
    · rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun p hp ↦ ⟨p.2.1 / 3, ⟨p.1.1, (gadgetCellBool_false_iff h4).mp (by
          simpa [packItGadgetGrid_apply] using (Finset.mem_filter.mp hp).2) |>.1⟩⟩)
        (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun ⟨g, r⟩ hmem ↦ ?_)
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and]
        have hp' : gadgetCellBool xs T n p.1.1 p.2.1 = false := by
          simpa [packItGadgetGrid_apply] using (Finset.mem_filter.mp hp).2
        have hpf := (gadgetCellBool_false_iff h4).mp hp'
        refine ⟨?_, ?_⟩
        · rcases hpf.2.2 with h1 | ⟨h1, _⟩ | ⟨h1, hm_lt, _⟩
          · omega
          · omega
          · rcases hdvdM with ⟨q, hq⟩; dsimp [k0, M] at *; omega
        · have hc1 := hpf.2.1
          rwa [show 3 * (p.2.1 / 3) + 1 = p.2.1 by omega]
      · have hg_eq : p₁.2.1 / 3 = p₂.2.1 / 3 := congrArg Sigma.fst heq
        have hr_eq : p₁.1.1 = p₂.1.1 := by simpa using congrArg (fun x : Σ _ : ℕ, Fin T ↦ x.2.1) heq
        have hc1 := ((gadgetCellBool_false_iff h4).mp (by
          simpa [packItGadgetGrid_apply] using (Finset.mem_filter.mp hp₁).2)).2.1
        have hc2 := ((gadgetCellBool_false_iff h4).mp (by
          simpa [packItGadgetGrid_apply] using (Finset.mem_filter.mp hp₂).2)).2.1
        exact Prod.ext (Fin.ext hr_eq) (Fin.ext (by omega))
      · obtain ⟨hg_mem, hr_f⟩ := Finset.mem_sigma.mp hmem
        have hg_lt := Finset.mem_range.mp hg_mem
        have hr_f' : gadgetCellBool xs T n r.1 (3 * g + 1) = false :=
          (Finset.mem_filter.mp hr_f).2
        refine ⟨(⟨r.1, by have := r.2; dsimp [N, T, n]; rw [packItGridDim_def]; omega⟩,
          ⟨3 * g + 1, by dsimp [k0, n, M, N] at hg_lt hcol_bound ⊢; omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [packItGadgetGrid_apply] using hr_f'⟩,
          ?_⟩
        refine Sigma.ext (by dsimp only; omega) (heq_of_eq (Fin.ext rfl))
  rw [hbij_col, show k0 + M / 2 = k0 + (1 + (M / 2 - 1)) by rcases hdvdM with ⟨q, hq⟩; omega,
    ← add_assoc, Finset.sum_range_add, Finset.sum_range_add]
  have hsum_E : ∑ g ∈ Finset.range k0, colCount g = xs.sum := by
    rw [Finset.sum_congr rfl fun g hg ↦ show colCount g = T by
        simp [colCount, Finset.mem_range.mp hg],
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact RestrictedThreePartition.groups_mul_targetSum_eq hwf
  have hsum_S1 : ∑ x ∈ Finset.range 1, colCount (k0 + x) = 1 := by
    simp [colCount]
  have hsum_DS : ∑ j ∈ Finset.range (M / 2 - 1), colCount (k0 + 1 + j) =
      (∑ j ∈ Finset.range (M / 2 - 1), (4 * j + 6)) -
      ∑ j ∈ Finset.range (M / 2 - 1),
        if 2 * j + 2 ∈ xs then 2 * j + 2 else 0 := by
    have hpt : ∀ j ∈ Finset.range (M / 2 - 1),
        colCount (k0 + 1 + j) + (if 2 * j + 2 ∈ xs then 2 * j + 2 else 0) = 4 * j + 6 := by
      intro j hj; have hj_lt := Finset.mem_range.mp hj
      dsimp only [colCount]
      simp only [show ¬(k0 + 1 + j < k0) by omega, show k0 + 1 + j ≠ k0 by omega,
        show k0 + 1 + j < k0 + M / 2 by omega, ↓reduceIte,
        show 2 * (k0 + 1 + j - k0 - 1) + 3 = 2 * j + 3 by omega,
        show 2 * j + 3 - 1 = 2 * j + 2 by omega]
      split_ifs <;> omega
    have hadd := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib] at hadd; omega
  have hxs_sub_even : xs.toFinset.erase M =
      Finset.image (fun j ↦ 2 * j + 2)
        ((Finset.range (M / 2 - 1)).filter (fun j ↦ 2 * j + 2 ∈ xs)) := by
    ext a; simp only [Finset.mem_erase, List.mem_toFinset, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨hne, ha⟩
      have hdvd_a := h4.2 a ha
      have ha_pos := RestrictedThreePartition.pos_of_mem_of_isWellFormed hwf ha
      have ha_lt_M : a < M := by
        by_contra hge; exact hne (le_antisymm (by
          by_contra hgt
          exact (lt_irrefl M) ((exists_gt_iff_lt_max h4 M).mp ⟨a, ha, by omega⟩))
          (by omega))
      rcases hdvd_a with ⟨q, rfl⟩; rcases hdvdM with ⟨qM, hqM⟩
      dsimp only [M] at ha_lt_M ⊢
      have hq_eq : 2 * (2 * q - 1) + 2 = 4 * q := by omega
      refine ⟨2 * q - 1, ⟨⟨by omega, hq_eq.symm ▸ ha⟩, hq_eq⟩⟩
    · rintro ⟨j, ⟨hj_lt, ha⟩, rfl⟩
      exact ⟨by omega, ha⟩
  have hsum_xs_filter : (∑ j ∈ Finset.range (M / 2 - 1),
      if 2 * j + 2 ∈ xs then 2 * j + 2 else 0) = xs.sum - M := by
    rw [← Finset.sum_filter]
    have hinj : Function.Injective (fun j : ℕ ↦ 2 * j + 2) := fun x y h ↦ by dsimp at h; omega
    calc ∑ j ∈ (Finset.range (M / 2 - 1)).filter (fun j ↦ 2 * j + 2 ∈ xs), (2 * j + 2)
        = (Finset.image (fun j ↦ 2 * j + 2)
            ((Finset.range (M / 2 - 1)).filter (fun j ↦ 2 * j + 2 ∈ xs))).sum id :=
          (Finset.sum_image (f := id) (fun x _ y _ h ↦ hinj h)).symm
      _ = (xs.toFinset.erase M).sum id := by rw [← hxs_sub_even]
      _ = xs.toFinset.sum id - M := by
          have her : (xs.toFinset.erase M).sum id + M = xs.toFinset.sum id :=
            Finset.sum_erase_add xs.toFinset id (List.mem_toFinset.mpr hb.2.1)
          omega
      _ = xs.sum - M := by rw [List.sum_toFinset _ hwf.2.2.1, List.map_id]
  have harith_sum : ∀ K : ℕ, ∑ j ∈ Finset.range K, (4 * j + 6) = 2 * K * K + 4 * K := by
    intro K; induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih]; ring
  have hle_ds : (∑ j ∈ Finset.range (M / 2 - 1),
      if 2 * j + 2 ∈ xs then 2 * j + 2 else 0) ≤
      ∑ j ∈ Finset.range (M / 2 - 1), (4 * j + 6) :=
    Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
  rw [hsum_E, hsum_S1, hsum_DS, hsum_xs_filter, harith_sum]
  rw [hsum_xs_filter, harith_sum] at hle_ds
  have hM_le_sum : M ≤ xs.sum := List.le_sum_of_mem hb.2.1
  have htri_M : 2 * tri M = M * (M + 1) := two_mul_tri M
  rcases hdvdM with ⟨q, hq⟩
  dsimp only [M] at hle_ds hM_le_sum htri_M ⊢
  have hq3 : 3 ≤ q := by omega
  have hsub_M : M / 2 - 1 = 2 * q - 1 := by dsimp only [M]; omega
  rw [hsub_M] at hle_ds ⊢
  zify [hle_ds, hM_le_sum, show 1 ≤ 2 * q by omega] at hle_ds ⊢
  nlinarith

/-! ### Section 2: Backward Direction (`4-Restricted-3-Partition` → `SolitairePackIt!`) -/

/-- Backward direction of **Lemma 1** (`complexity.tex:253-271`, `lemma:reduction`): if `xs` is a
yes-instance of `fourRestrictedThreePartitionLanguage`, then `packItReduction xs` belongs to
`solitairePackItLanguage`. -/
theorem packItReduction_of_mem_fourRestricted {xs : List ℕ}
    (hmem : xs ∈ fourRestrictedThreePartitionLanguage) :
    packItReduction xs ∈ solitairePackItLanguage := by
  rw [mem_fourRestrictedThreePartitionLanguage_iff] at hmem
  obtain ⟨h4, hpart⟩ := hmem
  rw [packItReduction_of_isFourRestricted h4, mem_solitairePackItLanguage_iff]
  refine ⟨le_rfl, ?_⟩
  dsimp only
  let N := packItGridDim xs; let T := RestrictedThreePartition.targetSum xs
  let n := xs.length; let k0 := n / 3; let M := xs.foldl max 0
  have hwf := h4.1
  have hb := packItGadget_bounds h4
  obtain ⟨hdvdM, hM12⟩ := max_dvd_four h4
  obtain ⟨S, hdisjS, hcsS, hcovS⟩ := hpart
  classical
  choose gBucket hgBucket using fun a : {x // x ∈ xs} ↦ (hcovS a.1).mp a.2
  let bucketIdx (a : ℕ) : ℕ := if ha : a ∈ xs then (gBucket ⟨a, ha⟩).1 else 0
  have hbucketIdx_lt : ∀ a (ha : a ∈ xs), bucketIdx a < k0 := by
    intro a ha; dsimp only [bucketIdx]; simp only [ha, ↓reduceDIte]; exact (gBucket ⟨a, ha⟩).2
  have hbucket_mem : ∀ a (ha : a ∈ xs),
      a ∈ S ⟨bucketIdx a, hbucketIdx_lt a ha⟩ := by
    intro a ha; dsimp only [bucketIdx]; simp only [ha, ↓reduceDIte]
    exact hgBucket ⟨a, ha⟩
  let eOffset (g t : ℕ) : ℕ :=
    if hg : g < k0 then ((S ⟨g, hg⟩).filter (· < t)).sum id else 0
  let moveFor (i : Fin M) : GenIntRect 2 :=
    let t := i.1 + 1
    if t = 1 then gadgetRect k0 0 1 le_rfl
    else if t % 2 = 1 then
      let j := (t - 3) / 2
      if t - 1 ∈ xs then gadgetRect (k0 + 1 + j) 0 (t + 1) (by omega)
      else gadgetRect (k0 + 1 + j) (t + 1) t (by omega)
    else if t ∈ xs then
      gadgetRect (bucketIdx t) (eOffset (bucketIdx t) t) t (by omega)
    else
      let j := (t - 2) / 2
      gadgetRect (k0 + 1 + j) 0 (t + 1) (by omega)
  let moves := List.ofFn moveFor
  have hlen : moves.length = M := List.length_ofFn
  have heOffset_bound : ∀ a (ha : a ∈ xs),
      eOffset (bucketIdx a) a + a ≤ T := by
    intro a ha
    have hg_lt : bucketIdx a < k0 := hbucketIdx_lt a ha
    have haS : a ∈ S ⟨bucketIdx a, hg_lt⟩ := hbucket_mem a ha
    have hnot : a ∉ (S ⟨bucketIdx a, hg_lt⟩).filter (· < a) := by simp
    have hsub : insert a ((S ⟨bucketIdx a, hg_lt⟩).filter (· < a)) ⊆ S ⟨bucketIdx a, hg_lt⟩ := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact haS
      · exact (Finset.mem_filter.mp hx').1
    calc eOffset (bucketIdx a) a + a
        = a + ((S ⟨bucketIdx a, hg_lt⟩).filter (· < a)).sum id := by
          dsimp [eOffset]; simp [hg_lt, add_comm]
      _ = (insert a ((S ⟨bucketIdx a, hg_lt⟩).filter (· < a))).sum id :=
          (Finset.sum_insert (f := id) hnot).symm
      _ ≤ (S ⟨bucketIdx a, hg_lt⟩).sum id :=
          Finset.sum_le_sum_of_subset hsub
      _ = T := (hcsS _).2
  have hmove_props : ∀ i : Fin M,
      let R := moveFor i; let t := i.1 + 1
      rectFits N N R ∧ (R.toFinset.card = t ∨ R.toFinset.card = t + 1) ∧
      Disjoint R.toFinset (matrixUsedCells (packItGadgetGrid xs)) := by
    intro i
    have hiM := i.2
    have hfit_gadget : ∀ g y h (hh : 1 ≤ h), g < k0 + M / 2 → y + h ≤ T →
        (∀ r, y ≤ r → r < y + h → gadgetCellBool xs T n r (3 * g + 1) = false) →
        rectFits N N (gadgetRect g y h hh) ∧
        Disjoint (gadgetRect g y h hh).toFinset (matrixUsedCells (packItGadgetGrid xs)) := by
      intro g y h hh hg hyh hempty
      have hcol : 3 * (k0 + M / 2) < N := hb.2.2.2.2.2
      have hfit' : rectFits N N (gadgetRect g y h hh) := by
        rw [gadgetRect_def, rectFits_mkGridRect_iff]
        exact ⟨by dsimp [N, T, n]; rw [packItGridDim_def]; omega, by omega⟩
      refine ⟨hfit', Finset.disjoint_left.mpr fun p hpR hpU ↦ ?_⟩
      obtain ⟨⟨r, c⟩, hflt, hp_eq⟩ := Finset.mem_image.mp hpU
      subst hp_eq
      rw [mem_toFinset_gadgetRect] at hpR
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hpR
      have hc_eq : c.1 = 3 * g + 1 := by omega
      have hgt : gadgetCellBool xs T n r.1 (3 * g + 1) = true := by
        have := (Finset.mem_filter.mp hflt).2
        rwa [packItGadgetGrid_apply, hc_eq] at this
      have hgf := hempty r.1 (by omega) (by omega)
      simp [hgf] at hgt
    dsimp only [moveFor]
    by_cases ht1 : i.1 + 1 = 1
    · rw [ite_eq_left ht1]
      have ⟨hf, hd⟩ := hfit_gadget k0 0 1 le_rfl (by rcases hdvdM with ⟨q, hq⟩; omega)
        (by have := hb.2.2.2.1; omega) fun r hr0 hr1 ↦ by
          have hr_eq : r = 0 := by omega
          subst hr_eq; rw [gadgetCellBool_false_iff h4]
          exact ⟨by have := hb.2.2.2.1; omega, by omega, Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
      exact ⟨hf, Or.inl (by simp; omega), hd⟩
    · rw [ite_eq_right ht1]
      by_cases hodd : (i.1 + 1) % 2 = 1
      · rw [ite_eq_left hodd]
        let j := (i.1 + 1 - 3) / 2
        have ht_eq : i.1 + 1 = 2 * j + 3 := by dsimp [j]; omega
        have hj_lt : j < M / 2 - 1 := by rcases hdvdM with ⟨q, hq⟩; omega
        have h2t1_lt : 2 * (i.1 + 1) + 1 < T := hb.2.2.2.2.1 (i.1 + 1) (by omega)
        by_cases hmem : i.1 + 1 - 1 ∈ xs
        · rw [ite_eq_left hmem]
          have ⟨hf, hd⟩ := hfit_gadget (k0 + 1 + j) 0 (i.1 + 1 + 1) (by omega) (by omega)
            (by omega) fun r _ hr1 ↦ by
              rw [gadgetCellBool_false_iff h4]
              refine ⟨by omega, by omega, Or.inr (Or.inr ⟨by omega, ?_⟩)⟩
              rw [show 2 * ((3 * (k0 + 1 + j) + 1) / 3 - k0 - 1) + 3 = i.1 + 1 by omega]
              exact ⟨by omega, Or.inl ⟨hmem, by omega⟩⟩
          exact ⟨hf, Or.inr (by simp), hd⟩
        · rw [ite_eq_right hmem]
          have ⟨hf, hd⟩ := hfit_gadget (k0 + 1 + j) (i.1 + 1 + 1) (i.1 + 1) (by omega) (by omega)
            (by omega) fun r hr0 hr1 ↦ by
              rw [gadgetCellBool_false_iff h4]
              refine ⟨by omega, by omega, Or.inr (Or.inr ⟨by omega, ?_⟩)⟩
              rw [show 2 * ((3 * (k0 + 1 + j) + 1) / 3 - k0 - 1) + 3 = i.1 + 1 by omega]
              exact ⟨by omega, Or.inr ⟨hmem, by omega, by omega⟩⟩
          exact ⟨hf, Or.inl (by simp), hd⟩
      · rw [ite_eq_right hodd]
        by_cases hmem : i.1 + 1 ∈ xs
        · rw [ite_eq_left hmem]
          have hg_lt : bucketIdx (i.1 + 1) < k0 := hbucketIdx_lt (i.1 + 1) hmem
          have ⟨hf, hd⟩ := hfit_gadget (bucketIdx (i.1 + 1))
            (eOffset (bucketIdx (i.1 + 1)) (i.1 + 1)) (i.1 + 1) (by omega) (by omega)
            (heOffset_bound _ hmem) fun r _ hr1 ↦ by
              rw [gadgetCellBool_false_iff h4]
              exact ⟨lt_of_lt_of_le hr1 (heOffset_bound _ hmem), by omega, Or.inl (by omega)⟩
          exact ⟨hf, Or.inl (by simp), hd⟩
        · rw [ite_eq_right hmem]
          let j := (i.1 + 1 - 2) / 2
          have ht_eq : i.1 + 1 = 2 * j + 2 := by dsimp [j]; omega
          have hj_lt : j < M / 2 - 1 := by
            rcases hdvdM with ⟨q, hq⟩
            have hne_M : i.1 + 1 ≠ M := by
              intro heq; dsimp [M] at heq; exact hmem (heq ▸ hb.2.1)
            omega
          have h2m1_lt : 2 * (2 * j + 3) + 1 < T := hb.2.2.2.2.1 (2 * j + 3) (by
            rcases hdvdM with ⟨q, hq⟩; omega)
          have ⟨hf, hd⟩ := hfit_gadget (k0 + 1 + j) 0 (i.1 + 1 + 1) (by omega) (by omega)
            (by omega) fun r _ hr1 ↦ by
              rw [gadgetCellBool_false_iff h4]
              refine ⟨by omega, by omega, Or.inr (Or.inr ⟨by omega, ?_⟩)⟩
              rw [show 2 * ((3 * (k0 + 1 + j) + 1) / 3 - k0 - 1) + 3 = i.1 + 1 + 1 by omega]
              exact ⟨by rcases hdvdM with ⟨q, hq⟩; omega,
                Or.inr ⟨by simpa using hmem, by omega, by omega⟩⟩
          exact ⟨hf, Or.inr (by simp), hd⟩
  have hpair_disj : ∀ a b : Fin M, a.1 < b.1 →
      Disjoint (moveFor a).toFinset (moveFor b).toFinset := by
    intro a b hab
    have hdisj_rect : ∀ g₁ y₁ h₁ hh₁ g₂ y₂ h₂ hh₂,
        (g₁ ≠ g₂ ∨ y₁ + h₁ ≤ y₂ ∨ y₂ + h₂ ≤ y₁) →
        Disjoint (gadgetRect g₁ y₁ h₁ hh₁).toFinset (gadgetRect g₂ y₂ h₂ hh₂).toFinset := by
      intro g₁ y₁ h₁ hh₁ g₂ y₂ h₂ hh₂ hcond
      refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
      rw [mem_toFinset_gadgetRect] at hp1 hp2; omega
    have colOf (i : Fin M) : ∃ g y h hh, moveFor i = gadgetRect g y h hh ∧
        ((i.1 + 1 = 1 ∧ g = k0) ∨
         (i.1 + 1 > 1 ∧ (i.1 + 1) % 2 = 1 ∧ g = k0 + 1 + (i.1 + 1 - 3) / 2 ∧
           ((i.1 ∈ xs ∧ y = 0 ∧ h = i.1 + 2) ∨ (i.1 ∉ xs ∧ y = i.1 + 2 ∧ h = i.1 + 1))) ∨
         ((i.1 + 1) % 2 = 0 ∧ i.1 + 1 ∈ xs ∧ g = bucketIdx (i.1 + 1) ∧ g < k0 ∧
           y = eOffset g (i.1 + 1) ∧ h = i.1 + 1) ∨
         ((i.1 + 1) % 2 = 0 ∧ i.1 + 1 ∉ xs ∧ g = k0 + 1 + (i.1 + 1 - 2) / 2 ∧
           y = 0 ∧ h = i.1 + 2)) := by
      dsimp only [moveFor]
      by_cases ht1 : i.1 + 1 = 1
      · rw [ite_eq_left ht1]; exact ⟨k0, 0, 1, le_rfl, rfl, Or.inl ⟨ht1, rfl⟩⟩
      · rw [ite_eq_right ht1]
        by_cases hodd : (i.1 + 1) % 2 = 1
        · rw [ite_eq_left hodd]
          by_cases hm : i.1 + 1 - 1 ∈ xs
          · rw [ite_eq_left hm]
            exact ⟨_, 0, i.1 + 1 + 1, _, rfl, Or.inr (Or.inl ⟨by omega, hodd, rfl,
              Or.inl ⟨by simpa using hm, rfl, by omega⟩⟩)⟩
          · rw [ite_eq_right hm]
            exact ⟨_, i.1 + 1 + 1, i.1 + 1, _, rfl, Or.inr (Or.inl ⟨by omega, hodd, rfl,
              Or.inr ⟨by simpa using hm, by omega, rfl⟩⟩)⟩
        · rw [ite_eq_right hodd]
          by_cases hm : i.1 + 1 ∈ xs
          · rw [ite_eq_left hm]
            have hg_lt : bucketIdx (i.1 + 1) < k0 := hbucketIdx_lt (i.1 + 1) hm
            exact ⟨_, _, _, _, rfl,
              Or.inr (Or.inr (Or.inl ⟨by omega, hm, rfl, hg_lt, rfl, rfl⟩))⟩
          · rw [ite_eq_right hm]
            exact ⟨_, 0, i.1 + 1 + 1, _, rfl,
              Or.inr (Or.inr (Or.inr ⟨by omega, hm, rfl, rfl, by omega⟩))⟩
    obtain ⟨g₁, y₁, h₁, hh₁, heq₁, hc₁⟩ := colOf a
    obtain ⟨g₂, y₂, h₂, hh₂, heq₂, hc₂⟩ := colOf b
    rw [heq₁, heq₂]; apply hdisj_rect
    rcases hc₁ with ⟨ha1, rfl⟩ | ⟨ha_gt, ha_odd, rfl, ha_sub⟩ |
        ⟨ha_ev, ha_mem, rfl, hg1_lt, rfl, rfl⟩ | ⟨ha_ev, ha_nmem, rfl, rfl, rfl⟩ <;>
      rcases hc₂ with ⟨hb1, rfl⟩ | ⟨hb_gt, hb_odd, rfl, hb_sub⟩ |
        ⟨hb_ev, hb_mem, rfl, hg2_lt, rfl, rfl⟩ | ⟨hb_ev, hb_nmem, rfl, rfl, rfl⟩
    all_goals try (left; omega)
    · by_cases hgb : bucketIdx (a.1 + 1) = bucketIdx (b.1 + 1)
      · right; left; rw [← hgb]
        dsimp only [eOffset]; simp only [hg1_lt, ↓reduceDIte]
        have haS : a.1 + 1 ∈ S ⟨bucketIdx (a.1 + 1), hg1_lt⟩ := hbucket_mem (a.1 + 1) ha_mem
        have ha_in_b : a.1 + 1 ∈ (S ⟨bucketIdx (a.1 + 1), hg1_lt⟩).filter (· < b.1 + 1) :=
          Finset.mem_filter.mpr ⟨haS, by omega⟩
        have hnot_a : a.1 + 1 ∉ (S ⟨bucketIdx (a.1 + 1), hg1_lt⟩).filter (· < a.1 + 1) := by simp
        have hsub : insert (a.1 + 1) ((S ⟨bucketIdx (a.1 + 1), hg1_lt⟩).filter (· < a.1 + 1)) ⊆
            (S ⟨bucketIdx (a.1 + 1), hg1_lt⟩).filter (· < b.1 + 1) := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ha_in_b
          · obtain ⟨hxS, hxa⟩ := Finset.mem_filter.mp hx'
            exact Finset.mem_filter.mpr ⟨hxS, by omega⟩
        calc ((S ⟨bucketIdx (a.1 + 1), hg1_lt⟩).filter (· < a.1 + 1)).sum id + (a.1 + 1)
            = (insert (a.1 + 1)
                ((S ⟨bucketIdx (a.1 + 1), hg1_lt⟩).filter (· < a.1 + 1))).sum id := by
              rw [Finset.sum_insert (f := id) hnot_a, id_eq, add_comm]
          _ ≤ ((S ⟨bucketIdx (a.1 + 1), hg1_lt⟩).filter (· < b.1 + 1)).sum id :=
              Finset.sum_le_sum_of_subset hsub
      · left; exact hgb
    · by_cases hba : b.1 = a.1 + 1
      · rcases hb_sub with ⟨hb_in, _, _⟩ | ⟨_, rfl, rfl⟩
        · exact absurd (hba ▸ hb_in) ha_nmem
        · right; left; omega
      · left; omega
  have hval : IsValidSequenceFrom N N (packItGadgetGrid xs) 1 moves := by
    intro i hi
    have hiM : i < M := by rwa [hlen] at hi
    have hmp := hmove_props ⟨i, hiM⟩
    have hget : moves[i]'hi = moveFor ⟨i, hiM⟩ := by simp [moves]
    rw [hget]
    refine ⟨by omega, hmp.1, by simpa [add_comm] using hmp.2.1,
      Finset.disjoint_left.mpr fun p hpR hpU ↦ ?_⟩
    rcases (mem_usedAfter_iff _ _ _).mp hpU with hpG | ⟨S', hSm, hpS⟩
    · exact Finset.disjoint_left.mp hmp.2.2 hpR hpG
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hSm
      have hj_lt : j < i := by rw [List.length_take] at hj; omega
      have hget_j : (moves.take i)[j]'hj = moveFor ⟨j, lt_trans hj_lt hiM⟩ := by
        rw [List.getElem_take]; simp [moves]
      rw [hget_j] at hpS
      exact Finset.disjoint_left.mp (hpair_disj ⟨j, lt_trans hj_lt hiM⟩ ⟨i, hiM⟩ hj_lt) hpS hpR
  refine ⟨moves, hval, Finset.eq_of_subset_of_card_le
    (usedAfter_subset_gridBoxFinset _ _ fun R hR ↦ by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR; exact (hval i hi).2.1) ?_⟩
  rw [card_usedAfter_of_valid hval, card_gridBoxFinset]
  have harea_sum : (∑ i : Fin moves.length, (moves[i.1]).toFinset.card) =
      tri M + (M / 2 - 1) := by
    let e : Fin moves.length ≃ Fin M := Fin.castOrderIso hlen |>.toEquiv
    rw [← Equiv.sum_comp e.symm]
    have hcard_move : ∀ i : Fin M, (moveFor i).toFinset.card =
        (i.1 + 1) + (if (i.1 + 1) % 2 = 0 ∧ i.1 + 1 ∉ xs then 1
          else if i.1 + 1 > 1 ∧ (i.1 + 1) % 2 = 1 ∧ i.1 ∈ xs then 1 else 0) := by
      intro i; dsimp only [moveFor]
      by_cases ht1 : i.1 + 1 = 1
      · simp [ht1]
      · rw [ite_eq_right ht1]
        by_cases hodd : (i.1 + 1) % 2 = 1
        · rw [ite_eq_left hodd]
          simp only [show i.1 + 1 - 1 = i.1 by omega, show i.1 + 1 > 1 by omega, true_and,
            hodd, show (1 : ℕ) ≠ 0 by decide, false_and, ↓reduceIte]
          by_cases hm : i.1 ∈ xs <;> simp [hm]
        · rw [ite_eq_right hodd]
          have hev : (i.1 + 1) % 2 = 0 := by omega
          simp only [hev, true_and, show (0 : ℕ) ≠ 1 by decide, and_false, false_and, ↓reduceIte]
          by_cases hm : i.1 + 1 ∈ xs <;> simp [hm]
    have hget_e : ∀ i ∈ Finset.univ,
        (moves[(e.symm i).1]).toFinset.card = (moveFor i).toFinset.card := by
      intro i _; simp [e, moves]
    have hcard_e : ∀ i ∈ Finset.univ, (moveFor i).toFinset.card =
        (i.1 + 1) + (if (i.1 + 1) % 2 = 0 ∧ i.1 + 1 ∉ xs then 1
          else if i.1 + 1 > 1 ∧ (i.1 + 1) % 2 = 1 ∧ i.1 ∈ xs then 1 else 0) :=
      fun i _ ↦ hcard_move i
    have htri_part : (∑ i : Fin M, (i.1 + 1)) = tri M := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1), tri_eq_sum_range]
    have hexp_part : (∑ i : Fin M, (if (i.1 + 1) % 2 = 0 ∧ i.1 + 1 ∉ xs then 1
          else if i.1 + 1 > 1 ∧ (i.1 + 1) % 2 = 1 ∧ i.1 ∈ xs then 1 else 0)) =
        M / 2 - 1 := by
      rcases hdvdM with ⟨q, hq⟩
      rw [Fin.sum_univ_eq_sum_range (fun x ↦ if (x + 1) % 2 = 0 ∧ x + 1 ∉ xs then 1
        else if x + 1 > 1 ∧ (x + 1) % 2 = 1 ∧ x ∈ xs then 1 else 0)]
      have hsplit : M = 1 + 2 * (M / 2 - 1) + 1 := by omega
      rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
      have hfirst : ∑ x ∈ Finset.range 1,
          (if (x + 1) % 2 = 0 ∧ x + 1 ∉ xs then 1
           else if x + 1 > 1 ∧ (x + 1) % 2 = 1 ∧ x ∈ xs then 1 else 0) = 0 := by simp
      have hlast : ∑ x ∈ Finset.range 1,
          (if (1 + 2 * (M / 2 - 1) + x + 1) % 2 = 0 ∧
              1 + 2 * (M / 2 - 1) + x + 1 ∉ xs then 1
           else if 1 + 2 * (M / 2 - 1) + x + 1 > 1 ∧
              (1 + 2 * (M / 2 - 1) + x + 1) % 2 = 1 ∧
              1 + 2 * (M / 2 - 1) + x ∈ xs then 1 else 0) = 0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hM_in : 1 + 2 * (M / 2 - 1) + 0 + 1 ∈ xs := by
          rw [show 1 + 2 * (M / 2 - 1) + 0 + 1 = M by omega]; exact hb.2.1
        simp [hM_in, show (1 + 2 * (M / 2 - 1) + 0 + 1) % 2 = 0 by omega]
      have hpairs : ∀ K : ℕ,
          (∑ i ∈ Finset.range (2 * K),
            (if (1 + i + 1) % 2 = 0 ∧ 1 + i + 1 ∉ xs then 1
             else if 1 + i + 1 > 1 ∧ (1 + i + 1) % 2 = 1 ∧ 1 + i ∈ xs then 1 else 0)) = K := by
        intro K; induction K with
        | zero => simp
        | succ K ih =>
          rw [show 2 * (K + 1) = 2 * K + 2 by ring, Finset.sum_range_add, ih,
            Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          have h0 : (1 + (2 * K + 0) + 1) % 2 = 0 := by omega
          have h1 : (1 + (2 * K + 1) + 1) % 2 ≠ 0 := by omega
          have h1' : (1 + (2 * K + 1) + 1) % 2 = 1 := by omega
          have hgt : 1 + (2 * K + 1) + 1 > 1 := by omega
          by_cases hmem : 2 * K + 2 ∈ xs
          · have hm0 : 1 + (2 * K + 0) + 1 ∈ xs := by convert hmem using 1; omega
            have hm1 : 1 + (2 * K + 1) ∈ xs := by convert hmem using 1; omega
            rw [ite_eq_right (fun h ↦ h.2 hm0), ite_eq_right (fun h ↦ absurd h.1 (by omega)),
              ite_eq_right (fun h ↦ h1 h.1), ite_eq_left ⟨hgt, h1', hm1⟩]
          · have hm0 : 1 + (2 * K + 0) + 1 ∉ xs := by intro h; apply hmem; convert h using 1; omega
            have hm1 : 1 + (2 * K + 1) ∉ xs := by intro h; apply hmem; convert h using 1; omega
            rw [ite_eq_left ⟨h0, hm0⟩, ite_eq_right (fun h ↦ h1 h.1),
              ite_eq_right (fun h ↦ hm1 h.2.2)]
      rw [hfirst, hpairs (M / 2 - 1), hlast]; omega
    rw [Finset.sum_congr rfl hget_e, Finset.sum_congr rfl hcard_e, Finset.sum_add_distrib,
      htri_part, hexp_part]
  rw [harea_sum]
  have hemp := emptyCells_card_eq h4
  dsimp only [N, M] at hemp ⊢
  omega

end Papers.arxiv_2403_12195
