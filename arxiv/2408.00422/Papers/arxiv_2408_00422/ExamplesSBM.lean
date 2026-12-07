module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v2),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2408_00422.ExamplesConstant

import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Ginzburg--Landau Minimizers for $2 \times 2$ Stochastic Block Models (SBMs)

This module formalizes Section 7.2 ("$2 \times 2$ stochastic block models (SBMs)") of
Zhang--Scott--Du--Porter (*Ginzburg--Landau Functionals in the Large-Graph Limit*,
`arXiv:2408.00422v2`), analyzing the general $2 \times 2$ SBM kernel, the complete bipartite
graphon, and the complete community-structure graphon.

## Main declarations

- **2 × 2 SBM kernels, adjacency matrices, and `Graphon` bridges**:
  `Papers.arxiv_2408_00422.sbmGraphon`, `Papers.arxiv_2408_00422.sbmGraphon_symm`,
  `Papers.arxiv_2408_00422.measurable_uncurry_sbmGraphon`,
  `Papers.arxiv_2408_00422.sbmGraphonGraphon`, `Papers.arxiv_2408_00422.bipartiteGraphon`,
  `Papers.arxiv_2408_00422.communityGraphon`, `Papers.arxiv_2408_00422.bipartiteAdj`,
  `Papers.arxiv_2408_00422.communityAdj`.
- **Complete bipartite graphon**: `Papers.arxiv_2408_00422.bipartiteGraphGL_eq`,
  `Papers.arxiv_2408_00422.bipartiteGraphGL_nonneg`,
  `Papers.arxiv_2408_00422.bipartiteGraphGL_eq_zero_iff`,
  `Papers.arxiv_2408_00422.bipartite_unconstrained_isMinOn_iff`,
  `Papers.arxiv_2408_00422.bipartiteRescaledEnergy`,
  `Papers.arxiv_2408_00422.isMinOn_bipartiteGraphGL_iff_bipartiteRescaledEnergy`,
  `Papers.arxiv_2408_00422.bipartite_eulerLagrange`,
  `Papers.arxiv_2408_00422.bipartite_zeroMean_minimizer_structure`,
  `Papers.arxiv_2408_00422.bipartiteYM`, `Papers.arxiv_2408_00422.graphonGL_bipartiteYM_eq`.
- **Complete community-structure graphon**: `Papers.arxiv_2408_00422.communityGraphGL_eq`,
  `Papers.arxiv_2408_00422.communityGraphGL_equal_eq`,
  `Papers.arxiv_2408_00422.communityGraphGL_nonneg`,
  `Papers.arxiv_2408_00422.communityGraphGL_eq_zero_iff`,
  `Papers.arxiv_2408_00422.community_unconstrained_isMinOn_iff`,
  `Papers.arxiv_2408_00422.community_zeroMean_equal_isMinOn_iff`,
  `Papers.arxiv_2408_00422.communityYM`, `Papers.arxiv_2408_00422.communityGraphonGL_eq_zero`,
  `Papers.arxiv_2408_00422.communityPaperEn`, `Papers.arxiv_2408_00422.communityPaperG1`,
  `Papers.arxiv_2408_00422.communityPaperG1_min_lt`,
  `Papers.arxiv_2408_00422.communityPaperEn_min_lt`.

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v2`), Section 7.2, Figure 3,
Equations `\label{eq: sbm}`--`\label{eq: g_1}`, Proposition `\label{seven-two}`, and Proposition
`\label{prop: community structure minimizers}`.

## Formalization Notes

1. In `\label{eq: bipartite graph}`, the fourth branch repeats `i ∈ S, j ∈ S^c` instead of
   `i ∈ S^c, j ∈ S^c`.
2. In `\label{above}`--`\label{eq: bipartite el}`, summing only over `(i ∈ S, j ∈ S^c)` drops
   the symmetric `(S^c, S)` block (a factor of `2` in Dirichlet energy) and omits `1 / n` /
   `c_S c_{S^c}` consistency factors in `E_n`. Without the zero-mean constraint,
   `bipartite_unconstrained_isMinOn_iff` shows `u ≡ ±1` are the unique global minimizers
   (energy `0`). Under zero mean, Proposition `\label{seven-two}` omits the `S` vs. `S^c`
   asymmetry and the limiting Young measure swaps `a` and `1 - a` between `(0, a)` and `[a, 1)`.
3. In Section 7.2.2, when `|S| = |S^c|`, the
   zero-mean binary configuration (`+1` on `S`, `-1` on `S^c` and its negation) already attains
   `graphGL = 0` for all `ε > 0` (`community_zeroMean_equal_isMinOn_iff`), rather than
   `±1 / √(1 - ε / 2)`. Moreover, in the paper's `E_n` and `g_1`,
   `communityPaperG1_min_lt` and `communityPaperEn_min_lt` show that `γ = ±c_S` is not optimal.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2408_00422

section SBMKernels

/-- The `2 × 2` piecewise-constant SBM kernel on `unitOpenInterval = (0, 1)`,
partitioned into `(0, a)` and `[a, 1)` (extended by `0` outside `(0, 1)^2`). -/
noncomputable def sbmGraphon (a w₁₁ w₁₂ w₂₁ w₂₂ x y : ℝ) : ℝ :=
  if (0 < x ∧ x < 1) ∧ (0 < y ∧ y < 1) then
    if x < a then if y < a then w₁₁ else w₁₂
    else if y < a then w₂₁ else w₂₂
  else 0

/-- Definitional unfolding of `sbmGraphon`. -/
theorem sbmGraphon_def (a w₁₁ w₁₂ w₂₁ w₂₂ x y : ℝ) :
    sbmGraphon a w₁₁ w₁₂ w₂₁ w₂₂ x y =
      if (0 < x ∧ x < 1) ∧ (0 < y ∧ y < 1) then
        if x < a then if y < a then w₁₁ else w₁₂
        else if y < a then w₂₁ else w₂₂
      else 0 := rfl

/-- On `(0, a) × (0, a)` (with `a ≤ 1`), `sbmGraphon` equals `w₁₁`. -/
theorem sbmGraphon_apply_Ioo_Ioo {a : ℝ} (ha : a ≤ 1) (w₁₁ w₁₂ w₂₁ w₂₂ : ℝ) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) a) (hy : y ∈ Set.Ioo (0 : ℝ) a) :
    sbmGraphon a w₁₁ w₁₂ w₂₁ w₂₂ x y = w₁₁ := by
  rw [sbmGraphon_def]; simp [hx.1, hx.2, hx.2.trans_le ha, hy.1, hy.2, hy.2.trans_le ha]

/-- On `(0, a) × [a, 1)`, `sbmGraphon` equals `w₁₂`. -/
theorem sbmGraphon_apply_Ioo_Ico (a w₁₁ w₁₂ w₂₁ w₂₂ : ℝ) {x y : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) a) (hy : y ∈ Set.Ico a 1) :
    sbmGraphon a w₁₁ w₁₂ w₂₁ w₂₂ x y = w₁₂ := by
  rw [sbmGraphon_def]; simp [hx.1, hx.2, hx.2.trans_le (hy.1.trans hy.2.le),
    (hx.1.trans hx.2).trans_le hy.1, hy.2, hy.1.not_gt]

/-- On `[a, 1) × (0, a)`, `sbmGraphon` equals `w₂₁`. -/
theorem sbmGraphon_apply_Ico_Ioo (a w₁₁ w₁₂ w₂₁ w₂₂ : ℝ) {x y : ℝ}
    (hx : x ∈ Set.Ico a 1) (hy : y ∈ Set.Ioo (0 : ℝ) a) :
    sbmGraphon a w₁₁ w₁₂ w₂₁ w₂₂ x y = w₂₁ := by
  rw [sbmGraphon_def]; simp [(hy.1.trans hy.2).trans_le hx.1, hx.2, hx.1.not_gt, hy.1,
    hy.2.trans_le (hx.1.trans hx.2.le), hy.2]

/-- On `[a, 1) × [a, 1)` (with `0 < a`), `sbmGraphon` equals `w₂₂`. -/
theorem sbmGraphon_apply_Ico_Ico {a : ℝ} (ha : 0 < a) (w₁₁ w₁₂ w₂₁ w₂₂ : ℝ) {x y : ℝ}
    (hx : x ∈ Set.Ico a 1) (hy : y ∈ Set.Ico a 1) :
    sbmGraphon a w₁₁ w₁₂ w₂₁ w₂₂ x y = w₂₂ := by
  rw [sbmGraphon_def]; simp [ha.trans_le hx.1, hx.2, hx.1.not_gt, ha.trans_le hy.1, hy.2,
    hy.1.not_gt]

/-- When `w₁₂ = w₂₁`, `sbmGraphon` is symmetric. -/
theorem sbmGraphon_symm (a w₁₁ w₁₂ w₂₁ w₂₂ : ℝ) (hw : w₁₂ = w₂₁) (x y : ℝ) :
    sbmGraphon a w₁₁ w₁₂ w₂₁ w₂₂ x y = sbmGraphon a w₁₁ w₁₂ w₂₁ w₂₂ y x := by
  rw [sbmGraphon_def, sbmGraphon_def]; split_ifs <;> simp_all

/-- Joint Borel measurability of `sbmGraphon`. -/
theorem measurable_uncurry_sbmGraphon (a w₁₁ w₁₂ w₂₁ w₂₂ : ℝ) :
    Measurable (Function.uncurry (sbmGraphon a w₁₁ w₁₂ w₂₁ w₂₂)) := by
  unfold Function.uncurry sbmGraphon
  exact Measurable.ite
    ((measurable_fst measurableSet_Ioo).inter (measurable_snd measurableSet_Ioo))
    (Measurable.ite (measurable_fst measurableSet_Iio)
      (Measurable.ite (measurable_snd measurableSet_Iio) measurable_const measurable_const)
      (Measurable.ite (measurable_snd measurableSet_Iio) measurable_const measurable_const))
    measurable_const

/-- Pointwise `[0, 1]` bounds for `sbmGraphon` when `wᵢⱼ ∈ [0, 1]`. -/
theorem sbmGraphon_mem_Icc (a w₁₁ w₁₂ w₂₁ w₂₂ : ℝ)
    (hw₁₁ : w₁₁ ∈ Set.Icc (0 : ℝ) 1) (hw₁₂ : w₁₂ ∈ Set.Icc (0 : ℝ) 1)
    (hw₂₁ : w₂₁ ∈ Set.Icc (0 : ℝ) 1) (hw₂₂ : w₂₂ ∈ Set.Icc (0 : ℝ) 1) (x y : ℝ) :
    sbmGraphon a w₁₁ w₁₂ w₂₁ w₂₂ x y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [sbmGraphon_def]
  split_ifs <;> [exact hw₁₁; exact hw₁₂; exact hw₂₁; exact hw₂₂; exact ⟨le_rfl, zero_le_one⟩]

/-- Package a symmetric `[0, 1]`-valued `2 × 2` SBM kernel as a canonical
`TauCeti.DenseGraphLimits.Graphon ℝ unitMeasure`. -/
noncomputable def sbmGraphonGraphon (a w₁₁ w₁₂ w₂₁ w₂₂ : ℝ) (hw_symm : w₁₂ = w₂₁)
    (hw₁₁ : w₁₁ ∈ Set.Icc (0 : ℝ) 1) (hw₁₂ : w₁₂ ∈ Set.Icc (0 : ℝ) 1)
    (hw₂₁ : w₂₁ ∈ Set.Icc (0 : ℝ) 1) (hw₂₂ : w₂₂ ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.DenseGraphLimits.Graphon ℝ unitMeasure :=
  graphonOfFunction (sbmGraphon a w₁₁ w₁₂ w₂₁ w₂₂)
    (sbmGraphon_symm a w₁₁ w₁₂ w₂₁ w₂₂ hw_symm)
    (measurable_uncurry_sbmGraphon a w₁₁ w₁₂ w₂₁ w₂₂)
    (sbmGraphon_mem_Icc a w₁₁ w₁₂ w₂₁ w₂₂ hw₁₁ hw₁₂ hw₂₁ hw₂₂)

/-- Pointwise evaluation of `sbmGraphonGraphon`. -/
@[simp]
theorem sbmGraphonGraphon_apply (a w₁₁ w₁₂ w₂₁ w₂₂ : ℝ) (hw_symm : w₁₂ = w₂₁)
    (hw₁₁ : w₁₁ ∈ Set.Icc (0 : ℝ) 1) (hw₁₂ : w₁₂ ∈ Set.Icc (0 : ℝ) 1)
    (hw₂₁ : w₂₁ ∈ Set.Icc (0 : ℝ) 1) (hw₂₂ : w₂₂ ∈ Set.Icc (0 : ℝ) 1) (x y : ℝ) :
    sbmGraphonGraphon a w₁₁ w₁₂ w₂₁ w₂₂ hw_symm hw₁₁ hw₁₂ hw₂₁ hw₂₂ x y =
      sbmGraphon a w₁₁ w₁₂ w₂₁ w₂₂ x y := rfl

/-- The complete bipartite graphon: `sbmGraphon a 0 1 1 0`. -/
noncomputable def bipartiteGraphon (a x y : ℝ) : ℝ := sbmGraphon a 0 1 1 0 x y

/-- Definitional unfolding of `bipartiteGraphon`. -/
theorem bipartiteGraphon_def (a x y : ℝ) :
    bipartiteGraphon a x y = sbmGraphon a 0 1 1 0 x y := rfl

/-- Canonical `Graphon` packaging of `bipartiteGraphon a`. -/
noncomputable def bipartiteGraphonGraphon (a : ℝ) :
    TauCeti.DenseGraphLimits.Graphon ℝ unitMeasure :=
  sbmGraphonGraphon a 0 1 1 0 rfl ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩

/-- Pointwise evaluation of `bipartiteGraphonGraphon`. -/
@[simp]
theorem bipartiteGraphonGraphon_apply (a x y : ℝ) :
    bipartiteGraphonGraphon a x y = bipartiteGraphon a x y := rfl

/-- The complete community-structure graphon:
`sbmGraphon a 1 0 0 1`. -/
noncomputable def communityGraphon (a x y : ℝ) : ℝ := sbmGraphon a 1 0 0 1 x y

/-- Definitional unfolding of `communityGraphon`. -/
theorem communityGraphon_def (a x y : ℝ) :
    communityGraphon a x y = sbmGraphon a 1 0 0 1 x y := rfl

/-- Canonical `Graphon` packaging of `communityGraphon a`. -/
noncomputable def communityGraphonGraphon (a : ℝ) :
    TauCeti.DenseGraphLimits.Graphon ℝ unitMeasure :=
  sbmGraphonGraphon a 1 0 0 1 rfl ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩

/-- Pointwise evaluation of `communityGraphonGraphon`. -/
@[simp]
theorem communityGraphonGraphon_apply (a x y : ℝ) :
    communityGraphonGraphon a x y = communityGraphon a x y := rfl

/-- Adjacency matrix of the complete bipartite graph (`\label{eq: bipartite graph}`, correcting
the fourth branch typo in the source) on partition `{S, Sᶜ}` of `Fin n`. -/
def bipartiteAdj {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) : ℝ :=
  if (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) then 1 else 0

/-- Definitional unfolding of `bipartiteAdj`. -/
theorem bipartiteAdj_def {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    bipartiteAdj S i j = if (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) then 1 else 0 := rfl

/-- Symmetry of `bipartiteAdj`. -/
theorem bipartiteAdj_symm {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    bipartiteAdj S i j = bipartiteAdj S j i := by
  rw [bipartiteAdj_def, bipartiteAdj_def]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- Membership in `[0, 1]` for `bipartiteAdj`. -/
theorem bipartiteAdj_mem_Icc {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    bipartiteAdj S i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [bipartiteAdj_def]; split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨le_rfl, zero_le_one⟩]

/-- Adjacency matrix of the complete community-structure graph
on partition `{S, Sᶜ}` of `Fin n`. -/
def communityAdj {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) : ℝ :=
  if (i ∈ S ∧ j ∈ S) ∨ (i ∉ S ∧ j ∉ S) then 1 else 0

/-- Definitional unfolding of `communityAdj`. -/
theorem communityAdj_def {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    communityAdj S i j = if (i ∈ S ∧ j ∈ S) ∨ (i ∉ S ∧ j ∉ S) then 1 else 0 := rfl

/-- Symmetry of `communityAdj`. -/
theorem communityAdj_symm {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    communityAdj S i j = communityAdj S j i := by
  rw [communityAdj_def, communityAdj_def]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- Membership in `[0, 1]` for `communityAdj`. -/
theorem communityAdj_mem_Icc {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) :
    communityAdj S i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [communityAdj_def]; split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨le_rfl, zero_le_one⟩]

end SBMKernels

section SharedHelpers

private lemma graphGL_nonneg_of_nonneg {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {ε : ℝ} (hε : 0 ≤ ε) (u : Fin n → ℝ) : 0 ≤ graphGL n A ε u := by
  rw [graphGL_def, graphDirichlet_def]
  exact add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hA _ _) (sq_nonneg _)))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ doubleWell_nonneg _))

private lemma graphGL_eq_zero_of_nonneg {n : ℕ} {A : Fin n → Fin n → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {ε : ℝ} (hε : 0 < ε) {u : Fin n → ℝ}
    (h0 : graphGL n A ε u = 0) :
    (∀ i j : Fin n, A i j * (u i - u j) ^ 2 = 0) ∧ (∀ k : Fin n, doubleWell (u k) = 0) := by
  by_cases hn : n = 0
  · subst hn; exact ⟨fun i _ ↦ Fin.elim0 i, fun k ↦ Fin.elim0 k⟩
  rw [graphGL_def, graphDirichlet_def] at h0
  have h1 : 0 ≤ (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, A i j * (u i - u j) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hA _ _) (sq_nonneg _))
  have h2 : 0 ≤ (1 / (ε * (n : ℝ))) * ∑ i : Fin n, doubleWell (u i) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ doubleWell_nonneg _)
  have hd : ∑ i : Fin n, ∑ j : Fin n, A i j * (u i - u j) ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : (1 / (n : ℝ) ^ 2) * _ = 0)).resolve_left (by positivity)
  have hw : ∑ i : Fin n, doubleWell (u i) = 0 :=
    (mul_eq_zero.mp (by linarith : (1 / (ε * (n : ℝ))) * _ = 0)).resolve_left (by positivity)
  refine ⟨fun i j ↦ ?_, fun k ↦ ?_⟩
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_nonneg (hA i b) (sq_nonneg _)).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
        mul_nonneg (hA a b) (sq_nonneg _)).mp hd i (Finset.mem_univ i)) j (Finset.mem_univ j)
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ doubleWell_nonneg (u m)).mp
      hw k (Finset.mem_univ k)

private lemma sum_doubleWell_split {n : ℕ} (S : Finset (Fin n)) (u : Fin n → ℝ) :
    ∑ i : Fin n, doubleWell (u i) =
      (∑ i ∈ S, u i ^ 4 - 2 * ∑ i ∈ S, u i ^ 2 + (S.card : ℝ)) +
        (∑ j ∈ Sᶜ, u j ^ 4 - 2 * ∑ j ∈ Sᶜ, u j ^ 2 + (Sᶜ.card : ℝ)) := by
  have ht : ∀ i : Fin n, doubleWell (u i) = u i ^ 4 - 2 * u i ^ 2 + 1 := fun i ↦ by
    rw [doubleWell_def]; ring
  rw [← Finset.sum_add_sum_compl S]
  simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]; ring

private lemma sum_sq_sub_shift {n : ℕ} (T : Finset (Fin n)) (u : Fin n → ℝ) (c : ℝ) :
    ∑ i ∈ T, (u i ^ 2 - c) ^ 2 =
      ∑ i ∈ T, u i ^ 4 - 2 * c * ∑ i ∈ T, u i ^ 2 + (T.card : ℝ) * c ^ 2 := by
  have ht : ∀ i : Fin n, (u i ^ 2 - c) ^ 2 = u i ^ 4 - 2 * c * u i ^ 2 + c ^ 2 := fun _ ↦ by ring
  simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]

private lemma linear_term_zero_of_poly4_nonneg {a b c d : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4) : a = 0 := by
  by_contra ha
  let K : ℝ := |a| + |b| + |c| + |d| + 1; let t : ℝ := -(a / (2 * K))
  have hK : 0 < K := by positivity
  have ht_abs : |t| ≤ 1 := by
    have ha_le : |a| ≤ 2 * K := by
      dsimp only [K]; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d]
    rw [abs_neg, abs_div, abs_of_pos (mul_pos two_pos hK), div_le_one (by positivity)]; exact ha_le
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht_abs]
  have ht3 : c * t ^ 3 ≤ |c| * t ^ 2 := (le_abs_self _).trans <| by
    rw [abs_mul, abs_pow, show |t| ^ 3 = t ^ 2 * |t| by rw [← sq_abs]; ring, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) ht_abs
  have ht4 : d * t ^ 4 ≤ |d| * t ^ 2 := (le_abs_self _).trans <| by
    rw [abs_mul, abs_pow, show |t| ^ 4 = t ^ 2 * t ^ 2 by rw [← sq_abs]; ring, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) ht2
  have hquad : a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4 ≤ a * t + K * t ^ 2 := by
    have hKge : b + |c| + |d| ≤ K := by dsimp only [K]; linarith [abs_nonneg a, le_abs_self b]
    nlinarith [sq_nonneg t]
  have hval : a * t + K * t ^ 2 = -(a ^ 2 / (4 * K)) := by dsimp only [t]; field_simp [hK.ne']; ring
  linarith [h t, div_pos (sq_pos_of_ne_zero ha) (by positivity : 0 < 4 * K)]

private lemma cubic_root_alternatives_of_bound {R : ℝ} (hR : 20 ≤ R) {τ : ℝ}
    (hτ : |τ| ≤ 3 / (2 * R)) {x : ℝ} (hx : x ^ 3 - x = τ) :
    (|x - 1| ≤ 2 / R ∧ 9 / 10 ≤ x) ∨ (|x + 1| ≤ 2 / R ∧ x ≤ -9 / 10) ∨
      (|x| ≤ 2 / R ∧ |x| ≤ 1 / 10 ∧ 9 / 10 < (x ^ 2 - 1) ^ 2) := by
  have h2_le : 2 / R ≤ 1 / 10 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hstep : ∀ u d : ℝ, 0 < d → 3 / 4 ≤ d → |u * d| = |τ| → |u| ≤ 2 / R :=
    fun u d hd h34 heq ↦ by
      have hud : |u| * d = |τ| := by rw [← abs_of_pos hd, ← abs_mul, heq]
      have hmul : |u| * (3 / 4) ≤ |u| * d := mul_le_mul_of_nonneg_left h34 (abs_nonneg u)
      linarith [show (2 / R) * (3 / 4) = 3 / (2 * R) by ring]
  by_cases hhi : 1 / 2 < x
  · have hbd := hstep (x - 1) (x * (x + 1)) (by nlinarith) (by nlinarith)
      (by rw [show (x - 1) * (x * (x + 1)) = τ by linarith])
    exact Or.inl ⟨hbd, by linarith [(abs_le.mp (hbd.trans h2_le)).1]⟩
  · by_cases hlo : x < -1 / 2
    · have hbd := hstep (x + 1) (x * (x - 1)) (by nlinarith) (by nlinarith)
        (by rw [show (x + 1) * (x * (x - 1)) = τ by linarith])
      exact Or.inr (Or.inl ⟨hbd, by linarith [(abs_le.mp (hbd.trans h2_le)).2]⟩)
    · push Not at hhi hlo
      have hbd := hstep x (1 - x ^ 2) (by nlinarith [sq_nonneg x]) (by nlinarith [sq_nonneg x])
        (by rw [show x * (1 - x ^ 2) = -τ by linarith, abs_neg])
      have hx10 : |x| ≤ 1 / 10 := hbd.trans h2_le
      have hx2 : x ^ 2 ≤ 1 / 100 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      exact Or.inr (Or.inr ⟨hbd, hx10, by nlinarith⟩)

private lemma cubic_root_unique_region {τ x y : ℝ} (hx : x ^ 3 - x = τ) (hy : y ^ 3 - y = τ)
    (hreg : (9 / 10 ≤ x ∧ 9 / 10 ≤ y) ∨ (x ≤ -9 / 10 ∧ y ≤ -9 / 10) ∨
      (|x| ≤ 1 / 10 ∧ |y| ≤ 1 / 10)) : x = y := by
  rcases mul_eq_zero.mp (by linarith : (x - y) * (x ^ 2 + x * y + y ^ 2 - 1) = 0) with h0 | h1
  · exact sub_eq_zero.mp h0
  · exfalso; rcases hreg with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩ | ⟨hx3, hy3⟩
    · nlinarith
    · nlinarith
    · nlinarith [abs_le.mp hx3, abs_le.mp hy3, sq_nonneg (x - y)]

private lemma isProbabilityMeasure_two_dirac {w₁ w₂ s₁ s₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₁ + w₂ = 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂) :=
  ⟨by simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one, ← ENNReal.ofReal_add hw₁ hw₂, hsum, ENNReal.ofReal_one]⟩

private lemma two_dirac_pair_compl_eq_zero (w₁ w₂ s₁ s₂ : ℝ) :
    (ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂)
        ({s₁, s₂} : Set ℝ)ᶜ = 0 := by
  have hm : MeasurableSet ({s₁, s₂} : Set ℝ) := (measurableSet_singleton s₂).insert s₁
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hm.compl, Measure.dirac_apply' _ hm.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (by simp)),
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (by simp))]; simp

private lemma integral_two_dirac {w₁ w₂ s₁ s₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (g : ℝ → ℝ) :
    ∫ t, g t ∂(ENNReal.ofReal w₁ • Measure.dirac s₁ + ENNReal.ofReal w₂ • Measure.dirac s₂) =
      w₁ * g s₁ + w₂ * g s₂ := by
  have h1 : Integrable g (ENNReal.ofReal w₁ • Measure.dirac s₁) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have h2 : Integrable g (ENNReal.ofReal w₂ • Measure.dirac s₂) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]

private lemma integral_prod_half_pm_diff_sq (c₁ c₂ : ℝ) :
    ∫ q : ℝ × ℝ, (q.1 - q.2) ^ 2 ∂((ENNReal.ofReal (1 / 2) • Measure.dirac c₁ +
        ENNReal.ofReal (1 / 2) • Measure.dirac (-c₁)).prod
      (ENNReal.ofReal (1 / 2) • Measure.dirac c₂ +
        ENNReal.ofReal (1 / 2) • Measure.dirac (-c₂))) = c₁ ^ 2 + c₂ ^ 2 := by
  let μ₁ := ENNReal.ofReal (1 / 2) • Measure.dirac c₁ + ENNReal.ofReal (1 / 2) • Measure.dirac (-c₁)
  let μ₂ := ENNReal.ofReal (1 / 2) • Measure.dirac c₂ + ENNReal.ofReal (1 / 2) • Measure.dirac (-c₂)
  have hp1 : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_two_dirac (by norm_num) (by norm_num) (by norm_num)
  have hp2 : IsProbabilityMeasure μ₂ :=
    isProbabilityMeasure_two_dirac (by norm_num) (by norm_num) (by norm_num)
  have hae_p : ∀ᵐ q : ℝ × ℝ ∂(μ₁.prod μ₂), q ∈ ({c₁, -c₁} : Set ℝ) ×ˢ ({c₂, -c₂} : Set ℝ) :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₂)).ae
      (ae_iff.mpr (two_dirac_pair_compl_eq_zero _ _ _ _))).and
      ((Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₂)).ae
        (ae_iff.mpr (two_dirac_pair_compl_eq_zero _ _ _ _)))
  have hint : Integrable (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2) (μ₁.prod μ₂) := by
    refine Integrable.of_bound (by fun_prop : Continuous fun q : ℝ × ℝ ↦
        (q.1 - q.2) ^ 2).aestronglyMeasurable (max ((c₁ - c₂) ^ 2) ((c₁ + c₂) ^ 2))
        (hae_p.mono fun ⟨x, y⟩ hq ↦ ?_)
    simp only [Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases hq with ⟨hx | hx, hy | hy⟩ <;> rw [hx, hy]
    · exact le_max_left _ _
    · rw [sub_neg_eq_add]; exact le_max_right _ _
    · rw [show (-c₁ - c₂) ^ 2 = (c₁ + c₂) ^ 2 by ring]; exact le_max_right _ _
    · rw [show (-c₁ - -c₂) ^ 2 = (c₁ - c₂) ^ 2 by ring]; exact le_max_left _ _
  rw [integral_prod _ hint, integral_congr_ae (.of_forall fun x ↦
    integral_two_dirac (by norm_num) (by norm_num) (fun y ↦ (x - y) ^ 2)),
    integral_two_dirac (by norm_num) (by norm_num) _]; ring

end SharedHelpers

section CompleteBipartite

/-- Exact algebraic reduction for `graphGL` on the complete bipartite graph (`\label{above}` and
`\label{eq: equivalent min problem bipartite}` repaired for both off-diagonal `(S, Sᶜ)` and
`(Sᶜ, S)` blocks): for `0 < n` and `ε ≠ 0`, `graphGL n (bipartiteAdj S) ε u` decomposes into
shifted double wells on `S` and `Sᶜ` with `c_S^2 = 1 - ε(1 - a)` and `c_{Sᶜ}^2 = 1 - ε a`,
minus `(4 / n^2) * (∑_{i ∈ S} u i) * (∑_{j ∈ Sᶜ} u j)`, plus `(4 - ε) * a * (1 - a)`. -/
theorem bipartiteGraphGL_eq {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) {ε : ℝ} (hε : ε ≠ 0)
    (u : Fin n → ℝ) :
    let a : ℝ := (S.card : ℝ) / (n : ℝ)
    let cSsq : ℝ := 1 - ε * (1 - a)
    let cScsq : ℝ := 1 - ε * a
    graphGL n (bipartiteAdj S) ε u =
      (1 / (ε * (n : ℝ))) * ∑ i ∈ S, (u i ^ 2 - cSsq) ^ 2 +
        (1 / (ε * (n : ℝ))) * ∑ j ∈ Sᶜ, (u j ^ 2 - cScsq) ^ 2 -
        (4 / (n : ℝ) ^ 2) * (∑ i ∈ S, u i) * (∑ j ∈ Sᶜ, u j) +
        (4 - ε) * a * (1 - a) := by
  intro a cSsq cScsq; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hcard : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by
    exact_mod_cast (by simp : S.card + Sᶜ.card = n)
  have hdir : ∑ i : Fin n, ∑ j : Fin n, bipartiteAdj S i j * (u i - u j) ^ 2 =
      2 * (Sᶜ.card : ℝ) * ∑ i ∈ S, u i ^ 2 + 2 * (S.card : ℝ) * ∑ j ∈ Sᶜ, u j ^ 2 -
        4 * (∑ i ∈ S, u i) * (∑ j ∈ Sᶜ, u j) := by
    have hS_row : ∀ i ∈ S, ∑ j : Fin n, bipartiteAdj S i j * (u i - u j) ^ 2 =
        ∑ j ∈ Sᶜ, (u i - u j) ^ 2 := fun i hi ↦ by
      rw [← Finset.sum_add_sum_compl S,
        Finset.sum_eq_zero fun j hj ↦ by simp [bipartiteAdj_def, hi, hj], zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [bipartiteAdj_def, hi, Finset.mem_compl.mp hj]
    have hSc_row : ∀ i ∈ Sᶜ, ∑ j : Fin n, bipartiteAdj S i j * (u i - u j) ^ 2 =
        ∑ j ∈ S, (u i - u j) ^ 2 := fun i hi ↦ by
      have hi' : i ∉ S := Finset.mem_compl.mp hi
      have h0 : ∑ j ∈ Sᶜ, bipartiteAdj S i j * (u i - u j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [bipartiteAdj_def, hi', Finset.mem_compl.mp hj]
      rw [← Finset.sum_add_sum_compl S, h0, add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [bipartiteAdj_def, hi', hj]
    have hswap : ∑ i ∈ Sᶜ, ∑ j ∈ S, (u i - u j) ^ 2 = ∑ i ∈ S, ∑ j ∈ Sᶜ, (u i - u j) ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hexp : ∑ i ∈ S, ∑ j ∈ Sᶜ, (u i - u j) ^ 2 =
        (Sᶜ.card : ℝ) * ∑ i ∈ S, u i ^ 2 + (S.card : ℝ) * ∑ j ∈ Sᶜ, u j ^ 2 -
          2 * (∑ i ∈ S, u i) * (∑ j ∈ Sᶜ, u j) := by
      have ht : ∀ i j : Fin n, (u i - u j) ^ 2 = u i ^ 2 + u j ^ 2 - 2 * (u i * u j) :=
        fun _ _ ↦ by ring
      simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [← Finset.sum_add_sum_compl S, Finset.sum_congr rfl hS_row, Finset.sum_congr rfl hSc_row,
      hswap, hexp]; ring
  rw [graphGL_def, graphDirichlet_def, hdir, sum_doubleWell_split S u, sum_sq_sub_shift S u cSsq,
    sum_sq_sub_shift Sᶜ u cScsq]
  dsimp only [a, cSsq, cScsq]; rw [show (Sᶜ.card : ℝ) = (n : ℝ) - (S.card : ℝ) by linarith]
  field_simp [hn_ne, hε]; ring

/-- Nonnegativity of `graphGL n (bipartiteAdj S) ε u` for `0 ≤ ε`. -/
theorem bipartiteGraphGL_nonneg {n : ℕ} (S : Finset (Fin n)) {ε : ℝ} (hε : 0 ≤ ε)
    (u : Fin n → ℝ) : 0 ≤ graphGL n (bipartiteAdj S) ε u :=
  graphGL_nonneg_of_nonneg (fun i j ↦ (bipartiteAdj_mem_Icc S i j).1) hε u

/-- Zero-energy characterization for `graphGL n (bipartiteAdj S) ε`: when `S` and `Sᶜ` are
nonempty and `0 < ε`, `graphGL n (bipartiteAdj S) ε u = 0` iff `u` is identically `1` or `-1`. -/
theorem bipartiteGraphGL_eq_zero_iff {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) :
    graphGL n (bipartiteAdj S) ε u = 0 ↔ (∀ i, u i = 1) ∨ (∀ i, u i = -1) := by
  obtain ⟨i₀, hi₀⟩ := hS; obtain ⟨j₀, hj₀⟩ := hSc; have hj₀' : j₀ ∉ S := Finset.mem_compl.mp hj₀
  constructor
  · intro h0
    obtain ⟨hterm0, hdw0⟩ := graphGL_eq_zero_of_nonneg (fun i j ↦ (bipartiteAdj_mem_Icc S i j).1)
      hε h0
    have hedge : ∀ a b : Fin n, bipartiteAdj S a b = 1 → u a = u b := fun a b hab ↦ by
      have hsq := hterm0 a b; rwa [hab, one_mul, sq_eq_zero_iff, sub_eq_zero] at hsq
    have hconst : ∀ i : Fin n, u i = u j₀ := fun i ↦ by
      by_cases hi : i ∈ S
      · exact hedge i j₀ (by simp [bipartiteAdj_def, hi, hj₀'])
      · exact (hedge i₀ i (by simp [bipartiteAdj_def, hi₀, hi])).symm.trans
          (hedge i₀ j₀ (by simp [bipartiteAdj_def, hi₀, hj₀']))
    rcases doubleWell_eq_zero_iff.mp (hdw0 j₀) with hj1 | hj1 <;>
      [exact Or.inl fun i ↦ (hconst i).trans hj1; exact Or.inr fun i ↦ (hconst i).trans hj1]
  · rintro (h | h) <;> (rw [graphGL_def, graphDirichlet_def]; simp [h, doubleWell_one])

/-- Unconstrained global minimizers of the complete bipartite graph GL functional: whenever `S` and
`Sᶜ` are nonempty and `0 < ε`, the global minimizers on `Set.univ` are uniquely the constant
functions `u ≡ 1` and `u ≡ -1`. -/
theorem bipartite_unconstrained_isMinOn_iff {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) :
    IsMinOn (graphGL n (bipartiteAdj S) ε) Set.univ u ↔
      (∀ i, u i = 1) ∨ (∀ i, u i = -1) := by
  rw [IsMinOn, IsMinFilter, Filter.eventually_principal, ← bipartiteGraphGL_eq_zero_iff hS hSc hε]
  constructor
  · intro hmin; have h1 : graphGL n (bipartiteAdj S) ε (fun _ ↦ 1) = 0 :=
      (bipartiteGraphGL_eq_zero_iff hS hSc hε _).mpr (Or.inl fun _ ↦ rfl)
    exact le_antisymm (h1 ▸ hmin _ (Set.mem_univ _)) (bipartiteGraphGL_nonneg S hε.le u)
  · intro h0 w _; rw [h0]; exact bipartiteGraphGL_nonneg S hε.le w

/-- The rescaled bipartite energy `E_n^{bip}(v)` in variables `v_i = u_i / √(1 - ε(1 - a))` on `S`
and `v_j = u_j / √(1 - ε a)` on `Sᶜ` under the zero-mean constraint (`\label{eq: euivalent
bipartite fnl}` repaired). -/
noncomputable def bipartiteRescaledEnergy {n : ℕ} (S : Finset (Fin n)) (ε : ℝ)
    (v : Fin n → ℝ) : ℝ :=
  let a : ℝ := (S.card : ℝ) / (n : ℝ)
  let cS : ℝ := Real.sqrt (1 - ε * (1 - a))
  let cSc : ℝ := Real.sqrt (1 - ε * a)
  cS ^ 4 * ∑ i ∈ S, (v i ^ 2 - 1) ^ 2 +
    cSc ^ 4 * ∑ j ∈ Sᶜ, (v j ^ 2 - 1) ^ 2 +
    (4 * ε / (n : ℝ)) * (cS * ∑ i ∈ S, v i) ^ 2

/-- Definitional unfolding of `bipartiteRescaledEnergy`. -/
theorem bipartiteRescaledEnergy_def {n : ℕ} (S : Finset (Fin n)) (ε : ℝ) (v : Fin n → ℝ) :
    bipartiteRescaledEnergy S ε v =
      Real.sqrt (1 - ε * (1 - (S.card : ℝ) / (n : ℝ))) ^ 4 * ∑ i ∈ S, (v i ^ 2 - 1) ^ 2 +
        Real.sqrt (1 - ε * ((S.card : ℝ) / (n : ℝ))) ^ 4 * ∑ j ∈ Sᶜ, (v j ^ 2 - 1) ^ 2 +
        (4 * ε / (n : ℝ)) *
          (Real.sqrt (1 - ε * (1 - (S.card : ℝ) / (n : ℝ))) * ∑ i ∈ S, v i) ^ 2 := rfl

/-- Exact affine relation between `graphGL n (bipartiteAdj S) ε u` and
`bipartiteRescaledEnergy S ε v` under the zero-mean constraint `(1 / n) ∑ i, u i = 0`. -/
theorem bipartiteGraphGL_rescaled_zeroMean_eq {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) {ε : ℝ}
    (hε : ε ≠ 0) (hεS : ε * (1 - (S.card : ℝ) / (n : ℝ)) ≤ 1)
    (hεSc : ε * ((S.card : ℝ) / (n : ℝ)) ≤ 1) {u v : Fin n → ℝ}
    (huS : ∀ i ∈ S, u i = Real.sqrt (1 - ε * (1 - (S.card : ℝ) / (n : ℝ))) * v i)
    (huSc : ∀ j ∈ Sᶜ, u j = Real.sqrt (1 - ε * ((S.card : ℝ) / (n : ℝ))) * v j)
    (hmean : (1 / (n : ℝ)) * ∑ i : Fin n, u i = 0) :
    let a : ℝ := (S.card : ℝ) / (n : ℝ)
    graphGL n (bipartiteAdj S) ε u =
      (1 / (ε * (n : ℝ))) * bipartiteRescaledEnergy S ε v + (4 - ε) * a * (1 - a) := by
  intro a
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let cS : ℝ := Real.sqrt (1 - ε * (1 - a))
  let cSc : ℝ := Real.sqrt (1 - ε * a)
  have hcS2 : cS ^ 2 = 1 - ε * (1 - a) := Real.sq_sqrt (by linarith)
  have hcSc2 : cSc ^ 2 = 1 - ε * a := Real.sq_sqrt (by linarith)
  have hsum_u0 : ∑ i : Fin n, u i = 0 := (mul_eq_zero.mp hmean).resolve_left (one_div_ne_zero hn_ne)
  have hsum_S : ∑ i ∈ S, u i = cS * ∑ i ∈ S, v i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ huS i hi
  have hsum_Sc : ∑ j ∈ Sᶜ, u j = -(cS * ∑ i ∈ S, v i) := by
    linarith [Finset.sum_add_sum_compl S u]
  have hshS : ∑ i ∈ S, (u i ^ 2 - (1 - ε * (1 - a))) ^ 2 = cS ^ 4 * ∑ i ∈ S, (v i ^ 2 - 1) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [huS i hi, show cS ^ 4 = (cS ^ 2) ^ 2 by ring, mul_pow, hcS2]; ring
  have hshSc : ∑ j ∈ Sᶜ, (u j ^ 2 - (1 - ε * a)) ^ 2 =
      cSc ^ 4 * ∑ j ∈ Sᶜ, (v j ^ 2 - 1) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [huSc j hj, show cSc ^ 4 = (cSc ^ 2) ^ 2 by ring, mul_pow, hcSc2]; ring
  rw [bipartiteGraphGL_eq hn S hε u, bipartiteRescaledEnergy_def]
  dsimp only [a, cS, cSc] at hshS hshSc hsum_S hsum_Sc
  rw [hshS, hshSc, hsum_S, hsum_Sc]; dsimp only [a]; field_simp [hn_ne, hε]; ring

/-- Equivalence of zero-mean constrained minimization between `graphGL n (bipartiteAdj S) ε` and
`bipartiteRescaledEnergy S ε`. -/
theorem isMinOn_bipartiteGraphGL_iff_bipartiteRescaledEnergy {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n)) {ε : ℝ} (hε : 0 < ε)
    (hεS : ε * (1 - (S.card : ℝ) / (n : ℝ)) < 1)
    (hεSc : ε * ((S.card : ℝ) / (n : ℝ)) < 1) {u₀ : Fin n → ℝ}
    (hu₀ : (1 / (n : ℝ)) * ∑ i : Fin n, u₀ i = 0) :
    let a : ℝ := (S.card : ℝ) / (n : ℝ)
    let cS : ℝ := Real.sqrt (1 - ε * (1 - a))
    let cSc : ℝ := Real.sqrt (1 - ε * a)
    IsMinOn (graphGL n (bipartiteAdj S) ε) {u | (1 / (n : ℝ)) * ∑ i : Fin n, u i = 0} u₀ ↔
      IsMinOn (bipartiteRescaledEnergy S ε)
        {w | cS * ∑ i ∈ S, w i + cSc * ∑ j ∈ Sᶜ, w j = 0}
        (fun i ↦ if i ∈ S then u₀ i / cS else u₀ i / cSc) := by
  intro a cS cSc
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcS_pos : 0 < cS := Real.sqrt_pos.mpr (by linarith)
  have hcSc_pos : 0 < cSc := Real.sqrt_pos.mpr (by linarith)
  have hcoef : 0 < 1 / (ε * (n : ℝ)) := by positivity
  let v₀ : Fin n → ℝ := fun i ↦ if i ∈ S then u₀ i / cS else u₀ i / cSc
  have hu₀S : ∀ i ∈ S, u₀ i = cS * v₀ i := fun i hi ↦ by
    simp [v₀, hi, mul_div_cancel₀ _ hcS_pos.ne']
  have hu₀Sc : ∀ j ∈ Sᶜ, u₀ j = cSc * v₀ j := fun j hj ↦ by
    simp [v₀, Finset.mem_compl.mp hj, mul_div_cancel₀ _ hcSc_pos.ne']
  have hmean_iff : ∀ w : Fin n → ℝ,
      (1 / (n : ℝ)) * ∑ i : Fin n, (if i ∈ S then cS * w i else cSc * w i) = 0 ↔
        cS * ∑ i ∈ S, w i + cSc * ∑ j ∈ Sᶜ, w j = 0 := fun w ↦ by
    rw [← Finset.sum_add_sum_compl S,
      show ∑ i ∈ S, (if i ∈ S then cS * w i else cSc * w i) = cS * ∑ i ∈ S, w i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by simp [hi],
      show ∑ j ∈ Sᶜ, (if j ∈ S then cS * w j else cSc * w j) = cSc * ∑ j ∈ Sᶜ, w j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.mem_compl.mp hj],
      mul_eq_zero]
    simp [hn_pos.ne']
  rw [IsMinOn, IsMinFilter, Filter.eventually_principal,
    IsMinOn, IsMinFilter, Filter.eventually_principal]
  constructor
  · intro hmin w hw
    let u : Fin n → ℝ := fun i ↦ if i ∈ S then cS * w i else cSc * w i
    have hu_mean : (1 / (n : ℝ)) * ∑ i : Fin n, u i = 0 := (hmean_iff w).mpr hw
    have hle := hmin u hu_mean
    rw [bipartiteGraphGL_rescaled_zeroMean_eq hn S hε.ne' hεS.le hεSc.le hu₀S hu₀Sc hu₀,
      bipartiteGraphGL_rescaled_zeroMean_eq (v := w) hn S hε.ne' hεS.le hεSc.le
        (fun i hi ↦ by dsimp only [u, cS, a]; simp [hi])
        (fun j hj ↦ by dsimp only [u, cSc, a]; simp [Finset.mem_compl.mp hj]) hu_mean] at hle
    exact (mul_le_mul_iff_right₀ hcoef).mp (by linarith)
  · intro hmin u hu
    let w : Fin n → ℝ := fun i ↦ if i ∈ S then u i / cS else u i / cSc
    have hwS : ∀ i ∈ S, u i = cS * w i := fun i hi ↦ by simp [w, hi, mul_div_cancel₀ _ hcS_pos.ne']
    have hwSc : ∀ j ∈ Sᶜ, u j = cSc * w j := fun j hj ↦ by
      simp [w, Finset.mem_compl.mp hj, mul_div_cancel₀ _ hcSc_pos.ne']
    have hw_mean : cS * ∑ i ∈ S, w i + cSc * ∑ j ∈ Sᶜ, w j = 0 := (hmean_iff w).mp (by
      rwa [show (fun i ↦ if i ∈ S then cS * w i else cSc * w i) = u by
        ext i; split_ifs with hi <;>
          [exact (hwS i hi).symm; exact (hwSc i (Finset.mem_compl.mpr hi)).symm]])
    have hle := hmin w hw_mean
    rw [bipartiteGraphGL_rescaled_zeroMean_eq hn S hε.ne' hεS.le hεSc.le hu₀S hu₀Sc hu₀,
      bipartiteGraphGL_rescaled_zeroMean_eq hn S hε.ne' hεS.le hεSc.le hwS hwSc hu]
    linarith [mul_le_mul_of_nonneg_left hle hcoef.le]

private lemma pair_swap_within_el {n : ℕ} (T : Finset (Fin n)) (c : ℝ) (hc : c ≠ 0)
    (v : Fin n → ℝ) {i₁ i₂ : Fin n} (hi₁ : i₁ ∈ T) (hi₂ : i₂ ∈ T) (hne : i₁ ≠ i₂)
    (hstep : ∀ t : ℝ,
      let w : Fin n → ℝ := fun k ↦ if k = i₁ then v i₁ + t else if k = i₂ then v i₂ - t else v k
      (∑ k ∈ T, w k = ∑ k ∈ T, v k) →
        c ^ 4 * ∑ k ∈ T, (v k ^ 2 - 1) ^ 2 ≤ c ^ 4 * ∑ k ∈ T, (w k ^ 2 - 1) ^ 2) :
    v i₁ ^ 3 - v i₁ = v i₂ ^ 3 - v i₂ := by
  let A : ℝ := 4 * c ^ 4 * ((v i₁ ^ 3 - v i₁) - (v i₂ ^ 3 - v i₂))
  let B : ℝ := c ^ 4 * (6 * v i₁ ^ 2 - 2 + (6 * v i₂ ^ 2 - 2))
  let C : ℝ := c ^ 4 * (4 * v i₁ - 4 * v i₂); let D : ℝ := 2 * c ^ 4
  have hpoly : ∀ t : ℝ, 0 ≤ A * t + B * t ^ 2 + C * t ^ 3 + D * t ^ 4 := fun t ↦ by
    let w : Fin n → ℝ := fun k ↦ if k = i₁ then v i₁ + t else if k = i₂ then v i₂ - t else v k
    have hsplit : ∀ f : Fin n → ℝ,
        (∀ k, w k = v k → f k = 0) → ∑ k ∈ T, f k = f i₁ + f i₂ := fun f hf0 ↦ by
      rw [← Finset.sum_subset (s₁ := ({i₁, i₂} : Finset (Fin n)))
        (Finset.insert_subset_iff.mpr ⟨hi₁, Finset.singleton_subset_iff.mpr hi₂⟩) (fun k _ hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          exact hf0 k (by simp [w, hk.1, hk.2])), Finset.sum_pair hne]
    have hsum : ∑ k ∈ T, w k = ∑ k ∈ T, v k := by
      have h0 : ∑ k ∈ T, (w k - v k) = 0 := by
        rw [hsplit (fun k ↦ w k - v k) (fun k hk ↦ by rw [hk, sub_self])]; simp [w, hne.symm]
      rw [Finset.sum_sub_distrib] at h0; linarith
    have hdiff : ∑ k ∈ T, (w k ^ 2 - 1) ^ 2 - ∑ k ∈ T, (v k ^ 2 - 1) ^ 2 =
        4 * ((v i₁ ^ 3 - v i₁) - (v i₂ ^ 3 - v i₂)) * t +
        (6 * v i₁ ^ 2 - 2 + (6 * v i₂ ^ 2 - 2)) * t ^ 2 +
        (4 * v i₁ - 4 * v i₂) * t ^ 3 + 2 * t ^ 4 := by
      rw [← Finset.sum_sub_distrib, hsplit (fun k ↦ (w k ^ 2 - 1) ^ 2 - (v k ^ 2 - 1) ^ 2)
        (fun k hk ↦ by rw [hk, sub_self])]
      simp [w, hne.symm]; ring
    have hle := hstep t hsum
    have hmul : c ^ 4 * ∑ k ∈ T, (w k ^ 2 - 1) ^ 2 - c ^ 4 * ∑ k ∈ T, (v k ^ 2 - 1) ^ 2 =
        A * t + B * t ^ 2 + C * t ^ 3 + D * t ^ 4 := by
      rw [← mul_sub, hdiff]; dsimp only [A, B, C, D]; ring
    linarith
  have hA0 : A = 0 := linear_term_zero_of_poly4_nonneg hpoly; dsimp only [A] at hA0
  linarith [(mul_eq_zero.mp hA0).resolve_left (by positivity : 4 * c ^ 4 ≠ 0)]

/-- Coupled discrete Euler--Lagrange equations for zero-mean minimizers of `bipartiteRescaledEnergy`
(`\label{eq: bipartite el}` repaired): on `S` and `Sᶜ`, `v_i^3 - v_i` is constant (`τ_S` and
`τ_{Sᶜ}`), and `4 c_S^3 τ_S - 4 c_{Sᶜ}^3 τ_{Sᶜ} + (8 ε / n) (c_S ∑_{i ∈ S} v_i) = 0`. -/
theorem bipartite_eulerLagrange {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) {ε : ℝ}
    (hεS : ε * (1 - (S.card : ℝ) / (n : ℝ)) < 1)
    (hεSc : ε * ((S.card : ℝ) / (n : ℝ)) < 1) {v : Fin n → ℝ}
    (hv_min :
      let a : ℝ := (S.card : ℝ) / (n : ℝ)
      let cS : ℝ := Real.sqrt (1 - ε * (1 - a))
      let cSc : ℝ := Real.sqrt (1 - ε * a)
      IsMinOn (bipartiteRescaledEnergy S ε)
        {w | cS * ∑ i ∈ S, w i + cSc * ∑ j ∈ Sᶜ, w j = 0} v)
    (hv_mean :
      let a : ℝ := (S.card : ℝ) / (n : ℝ)
      let cS : ℝ := Real.sqrt (1 - ε * (1 - a))
      let cSc : ℝ := Real.sqrt (1 - ε * a)
      cS * ∑ i ∈ S, v i + cSc * ∑ j ∈ Sᶜ, v j = 0) :
    let a : ℝ := (S.card : ℝ) / (n : ℝ)
    let cS : ℝ := Real.sqrt (1 - ε * (1 - a))
    let cSc : ℝ := Real.sqrt (1 - ε * a)
    ∃ τS τSc : ℝ,
      (∀ i ∈ S, v i ^ 3 - v i = τS) ∧
      (∀ j ∈ Sᶜ, v j ^ 3 - v j = τSc) ∧
      4 * cS ^ 3 * τS - 4 * cSc ^ 3 * τSc + (8 * ε / (n : ℝ)) * (cS * ∑ i ∈ S, v i) = 0 := by
  intro a cS cSc; have hcS_pos : 0 < cS := Real.sqrt_pos.mpr (by linarith)
  have hcSc_pos : 0 < cSc := Real.sqrt_pos.mpr (by linarith)
  have hcS_r : Real.sqrt (1 - ε * (1 - (S.card : ℝ) / (n : ℝ))) = cS := rfl
  have hcSc_r : Real.sqrt (1 - ε * ((S.card : ℝ) / (n : ℝ))) = cSc := rfl
  rw [IsMinOn, IsMinFilter, Filter.eventually_principal] at hv_min
  obtain ⟨i₀, hi₀⟩ := hS; obtain ⟨j₀, hj₀⟩ := hSc
  have hS_eq : ∀ i ∈ S, v i ^ 3 - v i = v i₀ ^ 3 - v i₀ := fun i hi ↦ by
    by_cases hne : i = i₀; · rw [hne]
    refine pair_swap_within_el S cS hcS_pos.ne' v hi hi₀ hne fun t hsumS ↦ ?_
    let w : Fin n → ℝ := fun k ↦ if k = i then v i + t else if k = i₀ then v i₀ - t else v k
    have hwSc : ∀ j ∈ Sᶜ, w j = v j := fun j hj ↦ by
      have hj' := Finset.mem_compl.mp hj
      have h1 : j ≠ i := fun h ↦ hj' (h ▸ hi); have h2 : j ≠ i₀ := fun h ↦ hj' (h ▸ hi₀)
      simp [w, h1, h2]
    have hsumS' : ∑ k ∈ S, w k = ∑ k ∈ S, v k := hsumS
    have hle := hv_min w (by
      change cS * ∑ k ∈ S, w k + cSc * ∑ j ∈ Sᶜ, w j = 0
      rw [hsumS', Finset.sum_congr rfl hwSc]; exact hv_mean)
    have hSc_w : ∑ j ∈ Sᶜ, (w j ^ 2 - 1) ^ 2 = ∑ j ∈ Sᶜ, (v j ^ 2 - 1) ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hwSc j hj]
    rw [bipartiteRescaledEnergy_def, bipartiteRescaledEnergy_def, hcS_r, hcSc_r, hsumS',
      hSc_w] at hle; linarith
  have hSc_eq : ∀ j ∈ Sᶜ, v j ^ 3 - v j = v j₀ ^ 3 - v j₀ := fun j hj ↦ by
    by_cases hne : j = j₀; · rw [hne]
    refine pair_swap_within_el Sᶜ cSc hcSc_pos.ne' v hj hj₀ hne fun t hsumSc ↦ ?_
    let w : Fin n → ℝ := fun k ↦ if k = j then v j + t else if k = j₀ then v j₀ - t else v k
    have hj' := Finset.mem_compl.mp hj; have hj₀' := Finset.mem_compl.mp hj₀
    have hwS : ∀ i ∈ S, w i = v i := fun i hi ↦ by
      have h1 : i ≠ j := fun h ↦ hj' (h ▸ hi); have h2 : i ≠ j₀ := fun h ↦ hj₀' (h ▸ hi)
      simp [w, h1, h2]
    have hsumSc' : ∑ k ∈ Sᶜ, w k = ∑ k ∈ Sᶜ, v k := hsumSc
    have hle := hv_min w (by
      change cS * ∑ i ∈ S, w i + cSc * ∑ k ∈ Sᶜ, w k = 0
      rw [Finset.sum_congr rfl hwS, hsumSc']; exact hv_mean)
    have hS_w : ∑ i ∈ S, (w i ^ 2 - 1) ^ 2 = ∑ i ∈ S, (v i ^ 2 - 1) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hwS i hi]
    have hwS_sum : ∑ i ∈ S, w i = ∑ i ∈ S, v i := Finset.sum_congr rfl hwS
    rw [bipartiteRescaledEnergy_def, bipartiteRescaledEnergy_def, hcS_r, hcSc_r, hwS_sum,
      hS_w] at hle; linarith
  refine ⟨v i₀ ^ 3 - v i₀, v j₀ ^ 3 - v j₀, hS_eq, hSc_eq, ?_⟩
  have hne0 : i₀ ≠ j₀ := fun h ↦ (Finset.mem_compl.mp hj₀) (h ▸ hi₀)
  let α : ℝ := cS * ∑ i ∈ S, v i
  let A : ℝ := cS * cSc * (4 * cS ^ 3 * (v i₀ ^ 3 - v i₀) - 4 * cSc ^ 3 * (v j₀ ^ 3 - v j₀) +
    (8 * ε / (n : ℝ)) * α)
  let B : ℝ := cS ^ 4 * cSc ^ 2 * (6 * v i₀ ^ 2 - 2) + cSc ^ 4 * cS ^ 2 * (6 * v j₀ ^ 2 - 2) +
    (4 * ε / (n : ℝ)) * cS ^ 2 * cSc ^ 2
  let C : ℝ := 4 * cS ^ 4 * cSc ^ 3 * v i₀ - 4 * cSc ^ 4 * cS ^ 3 * v j₀
  let D : ℝ := cS ^ 4 * cSc ^ 4 + cSc ^ 4 * cS ^ 4
  have hpoly : ∀ t : ℝ, 0 ≤ A * t + B * t ^ 2 + C * t ^ 3 + D * t ^ 4 := fun t ↦ by
    let w : Fin n → ℝ :=
      fun k ↦ if k = i₀ then v i₀ + cSc * t else if k = j₀ then v j₀ - cS * t else v k
    have hsumS : ∑ i ∈ S, w i = ∑ i ∈ S, v i + cSc * t := by
      have hs : ∑ i ∈ S, (w i - v i) = cSc * t := (Finset.sum_eq_single_of_mem i₀ hi₀
        fun i hi hne ↦ by simp [w, hne, show i ≠ j₀ from fun h ↦
          (Finset.mem_compl.mp hj₀) (h ▸ hi)]).trans (by simp [w])
      rw [Finset.sum_sub_distrib] at hs; linarith
    have hsumSc : ∑ j ∈ Sᶜ, w j = ∑ j ∈ Sᶜ, v j - cS * t := by
      have hs : ∑ j ∈ Sᶜ, (w j - v j) = -(cS * t) := (Finset.sum_eq_single_of_mem j₀ hj₀
        fun j hj hne ↦ by simp [w, hne, show j ≠ i₀ from fun h ↦
          (Finset.mem_compl.mp hj) (h ▸ hi₀)]).trans (by simp [w, hne0.symm])
      rw [Finset.sum_sub_distrib] at hs; linarith
    have hwellS : ∑ i ∈ S, (w i ^ 2 - 1) ^ 2 - ∑ i ∈ S, (v i ^ 2 - 1) ^ 2 =
        ((v i₀ + cSc * t) ^ 2 - 1) ^ 2 - (v i₀ ^ 2 - 1) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i₀ hi₀]
      · simp [w]
      · intro i hi hne; simp [w, hne, show i ≠ j₀ from fun h ↦ (Finset.mem_compl.mp hj₀) (h ▸ hi)]
    have hwellSc : ∑ j ∈ Sᶜ, (w j ^ 2 - 1) ^ 2 - ∑ j ∈ Sᶜ, (v j ^ 2 - 1) ^ 2 =
        ((v j₀ - cS * t) ^ 2 - 1) ^ 2 - (v j₀ ^ 2 - 1) ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem j₀ hj₀]
      · simp [w, hne0.symm]
      · intro j hj hne; simp [w, hne, show j ≠ i₀ from fun h ↦ (Finset.mem_compl.mp hj) (h ▸ hi₀)]
    have hle := hv_min w (by
      change cS * ∑ i ∈ S, w i + cSc * ∑ j ∈ Sᶜ, w j = 0; rw [hsumS, hsumSc]; linarith [hv_mean])
    rw [bipartiteRescaledEnergy_def, bipartiteRescaledEnergy_def, hcS_r, hcSc_r] at hle
    have hdiff_id : A * t + B * t ^ 2 + C * t ^ 3 + D * t ^ 4 =
        cS ^ 4 * (∑ i ∈ S, (w i ^ 2 - 1) ^ 2 - ∑ i ∈ S, (v i ^ 2 - 1) ^ 2) +
        cSc ^ 4 * (∑ j ∈ Sᶜ, (w j ^ 2 - 1) ^ 2 - ∑ j ∈ Sᶜ, (v j ^ 2 - 1) ^ 2) +
        (4 * ε / (n : ℝ)) * ((cS * ∑ i ∈ S, w i) ^ 2 - (cS * ∑ i ∈ S, v i) ^ 2) := by
      rw [hwellS, hwellSc, hsumS]; dsimp only [A, B, C, D, α]; ring
    linarith
  have hA0 : A = 0 := linear_term_zero_of_poly4_nonneg hpoly; dsimp only [A, α] at hA0
  exact (mul_eq_zero.mp hA0).resolve_left (mul_ne_zero hcS_pos.ne' hcSc_pos.ne')

private lemma exists_zeroSum_pm1_zero_on_finset {n : ℕ} (T : Finset (Fin n)) :
    ∃ w : Fin n → ℝ, (∑ i ∈ T, w i = 0) ∧ (∑ i ∈ T, (w i ^ 2 - 1) ^ 2 ≤ 1) := by
  classical
  let k : ℕ := T.card / 2
  let g : ℕ → ℝ := fun m ↦ if m < k then 1 else if m < k + k then -1 else 0
  let w : Fin n → ℝ := fun i ↦ if h : i ∈ T then g (T.equivFin ⟨i, h⟩).val else 0
  have hsum_eq : ∀ f : ℝ → ℝ, ∑ i ∈ T, f (w i) = ∑ m ∈ Finset.range T.card, f (g m) := fun f ↦ by
    rw [← Finset.sum_coe_sort T (fun i ↦ f (w i)),
      Fintype.sum_equiv T.equivFin (fun x : T ↦ f (w x.1)) (fun m : Fin T.card ↦ f (g m.val))
        (fun x ↦ by simp [w, x.2])]
    exact Fin.sum_univ_eq_sum_range (fun m ↦ f (g m)) T.card
  have h1 : ∑ m ∈ Finset.range k, g m = (k : ℝ) := by
    rw [show ∑ m ∈ Finset.range k, g m = ∑ _m ∈ Finset.range k, (1 : ℝ) from
      Finset.sum_congr rfl fun m hm ↦ by simp [g, Finset.mem_range.mp hm]]; simp
  have h2 : ∑ m ∈ Finset.range k, g (k + m) = -(k : ℝ) := by
    rw [show ∑ m ∈ Finset.range k, g (k + m) = ∑ _m ∈ Finset.range k, (-1 : ℝ) from
      Finset.sum_congr rfl fun m hm ↦ by
        have hm' := Finset.mem_range.mp hm; simp [g, (by omega : k + m < k + k)]]; simp
  have hw1 : ∑ m ∈ Finset.range (k + k), (g m ^ 2 - 1) ^ 2 = 0 := Finset.sum_eq_zero fun m hm ↦ by
    have := Finset.mem_range.mp hm; dsimp only [g]; split_ifs <;> norm_num
  have hdiv : T.card = k + k ∨ T.card = k + k + 1 := by dsimp only [k]; omega
  refine ⟨w, ?_, ?_⟩
  · rw [hsum_eq (fun x ↦ x)]; rcases hdiv with hc | hc <;> rw [hc]
    · rw [Finset.sum_range_add, h1, h2, add_neg_cancel]
    · rw [Finset.sum_range_succ, Finset.sum_range_add, h1, h2]; simp [g]
  · rw [hsum_eq (fun x ↦ (x ^ 2 - 1) ^ 2)]; rcases hdiv with hc | hc <;> rw [hc]
    · rw [hw1]; exact zero_le_one
    · rw [Finset.sum_range_succ, hw1]; simp [g]

private lemma abs_tau_le_of_sum_sq_le {n : ℕ} {T : Finset (Fin n)} (hT : T.Nonempty)
    {v : Fin n → ℝ} {τ L : ℝ} (hL : 3600 ≤ L) (hcard : L ≤ (T.card : ℝ))
    (hsum : ∑ i ∈ T, (v i ^ 2 - 1) ^ 2 ≤ 8) (hτ : ∀ i ∈ T, v i ^ 3 - v i = τ) :
    let R : ℝ := Real.sqrt L / 3
    20 ≤ R ∧ |τ| ≤ 3 / (2 * R) := by
  intro R; have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hsqrt_ge : 60 ≤ Real.sqrt L := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 60)]; exact Real.sqrt_le_sqrt (by linarith)
  have hR_ge : 20 ≤ R := by dsimp only [R]; linarith
  obtain ⟨j, hjT, hj_le⟩ : ∃ j ∈ T, (v j ^ 2 - 1) ^ 2 ≤ 8 / (T.card : ℝ) := by
    by_contra! hgt
    have := Finset.sum_lt_sum (fun i hi ↦ (hgt i hi).le) ⟨_, hT.choose_spec, hgt _ hT.choose_spec⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ 8 hT_pos.ne'] at this; linarith
  have hj_L : (v j ^ 2 - 1) ^ 2 ≤ 8 / L :=
    hj_le.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) hcard)
  have hj_abs : |v j ^ 2 - 1| ≤ 1 / R := by
    have hs8 : Real.sqrt 8 ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [← Real.sqrt_sq_eq_abs]; refine (Real.sqrt_le_sqrt hj_L).trans ?_
    rw [Real.sqrt_div (by norm_num)]
    exact (div_le_div_of_nonneg_right hs8 (Real.sqrt_nonneg L)).trans_eq
      (by dsimp only [R]; rw [one_div_div])
  have hvj_abs : |v j| ≤ 3 / 2 := by
    have h1 : 1 / R ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hR_ge
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_le_sqrt (by linarith [(abs_le.mp hj_abs).2])
  refine ⟨hR_ge, ?_⟩
  rw [← hτ j hjT, show v j ^ 3 - v j = (v j ^ 2 - 1) * v j by ring, abs_mul]
  exact (mul_le_mul hj_abs hvj_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma classify_block_values {n : ℕ} {T : Finset (Fin n)} {v : Fin n → ℝ} {τ R : ℝ}
    (hR : 20 ≤ R) (hτ_bd : |τ| ≤ 3 / (2 * R)) (hτ : ∀ i ∈ T, v i ^ 3 - v i = τ) :
    ∃ zP zN zM : ℝ,
      |zP - 1| ≤ 2 / R ∧ |zN + 1| ≤ 2 / R ∧ |zM| ≤ 2 / R ∧ |zM| ≤ 1 / 10 ∧
      (∀ i ∈ T, v i = zP ∨ v i = zN ∨ v i = zM) ∧
      (∀ i ∈ T, v i = zM → 9 / 10 < (v i ^ 2 - 1) ^ 2) := by
  classical
  have hclass : ∀ i ∈ T, (|v i - 1| ≤ 2 / R ∧ 9 / 10 ≤ v i) ∨
      (|v i + 1| ≤ 2 / R ∧ v i ≤ -9 / 10) ∨
      (|v i| ≤ 2 / R ∧ |v i| ≤ 1 / 10 ∧ 9 / 10 < (v i ^ 2 - 1) ^ 2) := fun i hi ↦
    cubic_root_alternatives_of_bound hR hτ_bd (hτ i hi)
  have hzP : ∃ zP : ℝ, |zP - 1| ≤ 2 / R ∧ ∀ i ∈ T, 9 / 10 ≤ v i → v i = zP := by
    by_cases h : ∃ i ∈ T, 9 / 10 ≤ v i
    · obtain ⟨i₀, hi₀, hv₀⟩ := h
      rcases hclass i₀ hi₀ with hP | hN | hM <;> [exact ⟨v i₀, hP.1, fun j hj hj' ↦
          cubic_root_unique_region (hτ j hj) (hτ i₀ hi₀) (Or.inl ⟨hj', hv₀⟩)⟩;
        linarith [hN.2]; linarith [(abs_le.mp hM.2.1).2]]
    · exact ⟨1, by rw [sub_self, abs_zero]; positivity, fun i hi hge ↦ absurd ⟨i, hi, hge⟩ h⟩
  have hzN : ∃ zN : ℝ, |zN + 1| ≤ 2 / R ∧ ∀ i ∈ T, v i ≤ -9 / 10 → v i = zN := by
    by_cases h : ∃ i ∈ T, v i ≤ -9 / 10
    · obtain ⟨i₀, hi₀, hv₀⟩ := h
      rcases hclass i₀ hi₀ with hP | hN | hM <;> [linarith [hP.2]; exact ⟨v i₀, hN.1,
          fun j hj hj' ↦ cubic_root_unique_region (hτ j hj) (hτ i₀ hi₀)
            (Or.inr (Or.inl ⟨hj', hv₀⟩))⟩; linarith [(abs_le.mp hM.2.1).1]]
    · exact ⟨-1, by rw [neg_add_cancel, abs_zero]; positivity, fun i hi hle ↦ absurd ⟨i, hi, hle⟩ h⟩
  have hzM : ∃ zM : ℝ, |zM| ≤ 2 / R ∧ |zM| ≤ 1 / 10 ∧ ∀ i ∈ T, |v i| ≤ 1 / 10 → v i = zM := by
    by_cases h : ∃ i ∈ T, |v i| ≤ 1 / 10
    · obtain ⟨i₀, hi₀, hv₀⟩ := h
      rcases hclass i₀ hi₀ with hP | hN | hM <;> [linarith [(abs_le.mp hv₀).2, hP.2];
        linarith [(abs_le.mp hv₀).1, hN.2]; exact ⟨v i₀, hM.1, hM.2.1, fun j hj hj' ↦
          cubic_root_unique_region (hτ j hj) (hτ i₀ hi₀) (Or.inr (Or.inr ⟨hj', hv₀⟩))⟩]
    · exact ⟨0, by rw [abs_zero]; positivity, by norm_num, fun i hi hle ↦ absurd ⟨i, hi, hle⟩ h⟩
  obtain ⟨zP, hzP_bd, hzP_eq⟩ := hzP; obtain ⟨zN, hzN_bd, hzN_eq⟩ := hzN
  obtain ⟨zM, hzM_bd, hzM_10, hzM_eq⟩ := hzM
  refine ⟨zP, zN, zM, hzP_bd, hzN_bd, hzM_bd, hzM_10, fun i hi ↦ ?_, fun i _ hvi ↦ ?_⟩
  · rcases hclass i hi with hP | hN | hM <;> [exact Or.inl (hzP_eq i hi hP.2);
      exact Or.inr (Or.inl (hzN_eq i hi hN.2)); exact Or.inr (Or.inr (hzM_eq i hi hM.2.1))]
  · rw [hvi]; have hsq : zM ^ 2 ≤ 1 / 100 := by rw [← sq_abs]; nlinarith [abs_nonneg zM]
    nlinarith

private lemma filter_mid_card_mul_le {n : ℕ} (T : Finset (Fin n)) (u v : Fin n → ℝ)
    (c zM m : ℝ) (hc : 0 < c) (hmc : m ≤ c ^ 4)
    (huv : ∀ i ∈ T, u i = c * v i) (hmid : ∀ i ∈ T, v i = zM → 9 / 10 < (v i ^ 2 - 1) ^ 2) :
    ((T.filter fun i ↦ u i = c * zM).card : ℝ) * ((9 / 10) * m) ≤
      c ^ 4 * ∑ i ∈ T, (v i ^ 2 - 1) ^ 2 := by
  classical
  let M : Finset (Fin n) := T.filter fun i ↦ u i = c * zM
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset (fun i : Fin n ↦ u i = c * zM) T) (fun i _ _ ↦ sq_nonneg (v i ^ 2 - 1))
  have hterm : (M.card : ℝ) * (9 / 10) ≤ ∑ i ∈ M, (v i ^ 2 - 1) ^ 2 := by
    have hpt : ∀ i ∈ M, (9 / 10 : ℝ) ≤ (v i ^ 2 - 1) ^ 2 := fun i hi ↦ by
      obtain ⟨hiT, hui⟩ := Finset.mem_filter.mp hi
      exact (hmid i hiT (mul_left_cancel₀ hc.ne' ((huv i hiT).symm.trans hui))).le
    have hs := Finset.sum_le_sum hpt; rwa [Finset.sum_const, nsmul_eq_mul] at hs
  calc (M.card : ℝ) * ((9 / 10) * m) = m * ((M.card : ℝ) * (9 / 10)) := by ring
    _ ≤ c ^ 4 * ∑ i ∈ M, (v i ^ 2 - 1) ^ 2 := mul_le_mul hmc hterm (by positivity) (by positivity)
    _ ≤ c ^ 4 * ∑ i ∈ T, (v i ^ 2 - 1) ^ 2 := mul_le_mul_of_nonneg_left hsub (by positivity)

/-- **Proposition (`\label{seven-two}` repaired)**: for `0 < ε ≤ 1 / 2`,
`0 < a_min ≤ S.card / n ≤ 1 - a_min`, and `3600 / a_min ≤ n`, any zero-mean minimizer `u` of
`graphGL n (bipartiteAdj S) ε` takes at most three values on `S` (`z_{S,+}, z_{S,-}` within
`O(1 / √n)` of `±√(1 - ε(1 - a))`, plus `z_{S,mid}` near `0`) and at most three values on `Sᶜ`
(`z_{Sᶜ,+}, z_{Sᶜ,-}` within `O(1 / √n)` of `±√(1 - ε a)`, plus `z_{Sᶜ,mid}` near `0`), with at
most `5` near-zero nodes in total across `S` and `Sᶜ`. -/
theorem bipartite_zeroMean_minimizer_structure {n : ℕ} {S : Finset (Fin n)} {ε a_min : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (ha_min : 0 < a_min)
    (ha_lo : a_min ≤ (S.card : ℝ) / (n : ℝ))
    (ha_hi : (S.card : ℝ) / (n : ℝ) ≤ 1 - a_min)
    (hn : 3600 / a_min ≤ (n : ℝ)) {u : Fin n → ℝ}
    (hu_min : IsMinOn (graphGL n (bipartiteAdj S) ε)
      {w | (1 / (n : ℝ)) * ∑ i : Fin n, w i = 0} u)
    (hu_mean : (1 / (n : ℝ)) * ∑ i : Fin n, u i = 0) :
    let a : ℝ := (S.card : ℝ) / (n : ℝ)
    let cS : ℝ := Real.sqrt (1 - ε * (1 - a))
    let cSc : ℝ := Real.sqrt (1 - ε * a)
    ∃ zSPos zSNeg zSMid zScPos zScNeg zScMid : ℝ,
      |zSPos - cS| ≤ (6 * cS) / Real.sqrt (a_min * (n : ℝ)) ∧
      |zSNeg + cS| ≤ (6 * cS) / Real.sqrt (a_min * (n : ℝ)) ∧
      |zSMid| ≤ (6 * cS) / Real.sqrt (a_min * (n : ℝ)) ∧
      |zScPos - cSc| ≤ (6 * cSc) / Real.sqrt (a_min * (n : ℝ)) ∧
      |zScNeg + cSc| ≤ (6 * cSc) / Real.sqrt (a_min * (n : ℝ)) ∧
      |zScMid| ≤ (6 * cSc) / Real.sqrt (a_min * (n : ℝ)) ∧
      (∀ i ∈ S, u i = zSPos ∨ u i = zSNeg ∨ u i = zSMid) ∧
      (∀ j ∈ Sᶜ, u j = zScPos ∨ u j = zScNeg ∨ u j = zScMid) ∧
      (S.filter fun i ↦ u i = zSMid).card + (Sᶜ.filter fun j ↦ u j = zScMid).card ≤ 5 := by
  classical
  intro a cS cSc
  have hL : 3600 ≤ a_min * (n : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ ha_min).mp hn
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; norm_num at hL
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hS_ge : a_min * (n : ℝ) ≤ (S.card : ℝ) := (le_div_iff₀ hnr_pos).mp ha_lo
  have hSc_ge : a_min * (n : ℝ) ≤ (Sᶜ.card : ℝ) := by
    have hcard : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by
      exact_mod_cast (by simp : S.card + Sᶜ.card = n)
    nlinarith [(div_le_iff₀ hnr_pos).mp ha_hi]
  have hS_ne : S.Nonempty := Finset.card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by linarith))
  have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp ((Nat.cast_pos (α := ℝ)).mp (by linarith))
  have hεS : ε * (1 - a) < 1 := (by nlinarith); have hεSc : ε * a < 1 := by nlinarith
  have hcS2 : cS ^ 2 = 1 - ε * (1 - a) := Real.sq_sqrt (by linarith)
  have hcSc2 : cSc ^ 2 = 1 - ε * a := Real.sq_sqrt (by linarith)
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have ha1 : a ≤ 1 := by change (S.card : ℝ) / (n : ℝ) ≤ 1; linarith
  have hcS_bd : 1 / 2 ≤ cS ^ 2 ∧ cS ^ 2 ≤ 1 := by rw [hcS2]; constructor <;> nlinarith
  have hcSc_bd : 1 / 2 ≤ cSc ^ 2 ∧ cSc ^ 2 ≤ 1 := by rw [hcSc2]; constructor <;> nlinarith
  have hcS4 : 1 / 4 ≤ cS ^ 4 ∧ cS ^ 4 ≤ 1 := by
    rw [show cS ^ 4 = (cS ^ 2) ^ 2 by ring]
    exact ⟨by nlinarith [hcS_bd.1], by nlinarith [hcS_bd.1, hcS_bd.2]⟩
  have hcSc4 : 1 / 4 ≤ cSc ^ 4 ∧ cSc ^ 4 ≤ 1 := by
    rw [show cSc ^ 4 = (cSc ^ 2) ^ 2 by ring]
    exact ⟨by nlinarith [hcSc_bd.1], by nlinarith [hcSc_bd.1, hcSc_bd.2]⟩
  have hcS_pos : 0 < cS := Real.sqrt_pos.mpr (by linarith)
  have hcSc_pos : 0 < cSc := Real.sqrt_pos.mpr (by linarith)
  have hcS_r : Real.sqrt (1 - ε * (1 - (S.card : ℝ) / (n : ℝ))) = cS := rfl
  have hcSc_r : Real.sqrt (1 - ε * ((S.card : ℝ) / (n : ℝ))) = cSc := rfl
  let v : Fin n → ℝ := fun i ↦ if i ∈ S then u i / cS else u i / cSc
  have hv_min : IsMinOn (bipartiteRescaledEnergy S ε)
      {w | cS * ∑ i ∈ S, w i + cSc * ∑ j ∈ Sᶜ, w j = 0} v :=
    (isMinOn_bipartiteGraphGL_iff_bipartiteRescaledEnergy hn_pos S hε₀ hεS hεSc hu_mean).mp hu_min
  have huvS : ∀ i ∈ S, u i = cS * v i := fun i hi ↦ by simp [v, hi, mul_div_cancel₀ _ hcS_pos.ne']
  have huvSc : ∀ j ∈ Sᶜ, u j = cSc * v j := fun j hj ↦ by
    simp [v, Finset.mem_compl.mp hj, mul_div_cancel₀ _ hcSc_pos.ne']
  have hv_mean : cS * ∑ i ∈ S, v i + cSc * ∑ j ∈ Sᶜ, v j = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl fun i hi ↦ (huvS i hi).symm,
      Finset.sum_congr rfl fun j hj ↦ (huvSc j hj).symm, Finset.sum_add_sum_compl S u]
    rw [one_div] at hu_mean; field_simp [hnr_pos.ne'] at hu_mean; linarith
  obtain ⟨wS, hwS_sum, hwS_well⟩ := exists_zeroSum_pm1_zero_on_finset S
  obtain ⟨wSc, hwSc_sum, hwSc_well⟩ := exists_zeroSum_pm1_zero_on_finset Sᶜ
  let vtilde : Fin n → ℝ := fun i ↦ if i ∈ S then wS i else wSc i
  have hvt_S : ∑ i ∈ S, vtilde i = 0 :=
    (Finset.sum_congr rfl fun i hi ↦ by simp [vtilde, hi]).trans hwS_sum
  have hvt_Sc : ∑ j ∈ Sᶜ, vtilde j = 0 :=
    (Finset.sum_congr rfl fun j hj ↦ by simp [vtilde, Finset.mem_compl.mp hj]).trans hwSc_sum
  have hv_E2 : cS ^ 4 * ∑ i ∈ S, (v i ^ 2 - 1) ^ 2 + cSc ^ 4 * ∑ j ∈ Sᶜ, (v j ^ 2 - 1) ^ 2 ≤
      cS ^ 4 + cSc ^ 4 := by
    rw [IsMinOn, IsMinFilter, Filter.eventually_principal] at hv_min
    have hvt_le := hv_min vtilde (by
      change cS * ∑ i ∈ S, vtilde i + cSc * ∑ j ∈ Sᶜ, vtilde j = 0; rw [hvt_S, hvt_Sc]; ring)
    rw [bipartiteRescaledEnergy_def, bipartiteRescaledEnergy_def, hcS_r, hcSc_r, hvt_S, mul_zero,
      zero_pow two_ne_zero, mul_zero, add_zero] at hvt_le
    have hw1 : ∑ i ∈ S, (vtilde i ^ 2 - 1) ^ 2 ≤ 1 :=
      (Finset.sum_congr rfl fun i hi ↦ by simp [vtilde, hi]).trans_le hwS_well
    have hw2 : ∑ j ∈ Sᶜ, (vtilde j ^ 2 - 1) ^ 2 ≤ 1 :=
      (Finset.sum_congr rfl fun j hj ↦ by simp [vtilde, Finset.mem_compl.mp hj]).trans_le hwSc_well
    linarith [(mul_le_of_le_one_right (by positivity) hw1 : cS ^ 4 * _ ≤ cS ^ 4),
      (mul_le_of_le_one_right (by positivity) hw2 : cSc ^ 4 * _ ≤ cSc ^ 4),
      show 0 ≤ (4 * ε / (n : ℝ)) * (cS * ∑ i ∈ S, v i) ^ 2 by positivity]
  have hsum_S_le : ∑ i ∈ S, (v i ^ 2 - 1) ^ 2 ≤ 8 := by
    have hnn2 : 0 ≤ cSc ^ 4 * ∑ j ∈ Sᶜ, (v j ^ 2 - 1) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hq1 : (1 / 4) * ∑ i ∈ S, (v i ^ 2 - 1) ^ 2 ≤ cS ^ 4 * ∑ i ∈ S, (v i ^ 2 - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hcS4.1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [hcS4.2, hcSc4.2]
  have hsum_Sc_le : ∑ j ∈ Sᶜ, (v j ^ 2 - 1) ^ 2 ≤ 8 := by
    have hnn1 : 0 ≤ cS ^ 4 * ∑ i ∈ S, (v i ^ 2 - 1) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hq2 : (1 / 4) * ∑ j ∈ Sᶜ, (v j ^ 2 - 1) ^ 2 ≤ cSc ^ 4 * ∑ j ∈ Sᶜ, (v j ^ 2 - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hcSc4.1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [hcS4.2, hcSc4.2]
  obtain ⟨τS, τSc, hτS, hτSc, _⟩ := bipartite_eulerLagrange hS_ne hSc_ne hεS hεSc hv_min hv_mean
  obtain ⟨hR, hτS_bd⟩ := abs_tau_le_of_sum_sq_le hS_ne hL hS_ge hsum_S_le hτS
  obtain ⟨_, hτSc_bd⟩ := abs_tau_le_of_sum_sq_le hSc_ne hL hSc_ge hsum_Sc_le hτSc
  obtain ⟨zSP, zSN, zSM, hzSP_bd, hzSN_bd, hzSM_bd, _, hS_cls, hS_mid⟩ :=
    classify_block_values hR hτS_bd hτS
  obtain ⟨zScP, zScN, zScM, hzScP_bd, hzScN_bd, hzScM_bd, _, hSc_cls, hSc_mid⟩ :=
    classify_block_values hR hτSc_bd hτSc
  have hsc : ∀ {c d : ℝ}, 0 < c → |d| ≤ 2 / (Real.sqrt (a_min * (n : ℝ)) / 3) →
      |c * d| ≤ (6 * c) / Real.sqrt (a_min * (n : ℝ)) := fun hc hd ↦ by
    rw [abs_mul, abs_of_pos hc]; exact (mul_le_mul_of_nonneg_left hd hc.le).trans_eq (by ring)
  refine ⟨cS * zSP, cS * zSN, cS * zSM, cSc * zScP, cSc * zScN, cSc * zScM,
    ?_, ?_, hsc hcS_pos hzSM_bd, ?_, ?_, hsc hcSc_pos hzScM_bd, ?_, ?_, ?_⟩
  · rw [show cS * zSP - cS = cS * (zSP - 1) by ring]; exact hsc hcS_pos hzSP_bd
  · rw [show cS * zSN + cS = cS * (zSN + 1) by ring]; exact hsc hcS_pos hzSN_bd
  · rw [show cSc * zScP - cSc = cSc * (zScP - 1) by ring]; exact hsc hcSc_pos hzScP_bd
  · rw [show cSc * zScN + cSc = cSc * (zScN + 1) by ring]; exact hsc hcSc_pos hzScN_bd
  · intro i hi; rw [huvS i hi]; rcases hS_cls i hi with h | h | h <;> simp [h]
  · intro j hj; rw [huvSc j hj]; rcases hSc_cls j hj with h | h | h <;> simp [h]
  · let m : ℝ := min (cS ^ 4) (cSc ^ 4)
    have hm_pos : 0 < m := lt_min (by linarith [hcS4.1]) (by linarith [hcSc4.1])
    have hsum_bd : cS ^ 4 + cSc ^ 4 ≤ 5 * m := by
      dsimp only [m]; rcases le_total (cS ^ 4) (cSc ^ 4) with h | h <;>
        [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith [hcS4.1, hcS4.2, hcSc4.1, hcSc4.2]
    have hMS := filter_mid_card_mul_le S u v cS zSM m hcS_pos (min_le_left _ _) huvS hS_mid
    have hMSc := filter_mid_card_mul_le Sᶜ u v cSc zScM m hcSc_pos (min_le_right _ _) huvSc hSc_mid
    have hcard_r : (((S.filter fun i ↦ u i = cS * zSM).card +
        (Sᶜ.filter fun j ↦ u j = cSc * zScM).card : ℕ) : ℝ) * (9 / 10) ≤ 5 := by
      refine le_of_mul_le_mul_right ?_ hm_pos; push_cast; linarith
    have hlt6 : (((S.filter fun i ↦ u i = cS * zSM).card +
        (Sᶜ.filter fun j ↦ u j = cSc * zScM).card : ℕ) : ℝ) < 6 := by linarith
    convert Nat.le_of_lt_succ (Nat.cast_lt.mp hlt6)

/-- Limiting bipartite Young measure (`\label{seven-two}` repaired): on `(0, a)` it assigns equal
weight `1 / 2` to `±√(1 - ε(1 - a))`, and on `[a, 1)` it assigns equal weight `1 / 2` to
`±√(1 - ε a)`. -/
noncomputable def bipartiteYM (a ε : ℝ) (x : ℝ) : Measure ℝ :=
  let cS := Real.sqrt (1 - ε * (1 - a))
  let cSc := Real.sqrt (1 - ε * a)
  if x < a then
    ENNReal.ofReal (1 / 2) • Measure.dirac cS + ENNReal.ofReal (1 / 2) • Measure.dirac (-cS)
  else
    ENNReal.ofReal (1 / 2) • Measure.dirac cSc + ENNReal.ofReal (1 / 2) • Measure.dirac (-cSc)

/-- Definitional unfolding of `bipartiteYM`. -/
theorem bipartiteYM_def (a ε x : ℝ) :
    bipartiteYM a ε x =
      if x < a then
        ENNReal.ofReal (1 / 2) • Measure.dirac (Real.sqrt (1 - ε * (1 - a))) +
          ENNReal.ofReal (1 / 2) • Measure.dirac (-Real.sqrt (1 - ε * (1 - a)))
      else
        ENNReal.ofReal (1 / 2) • Measure.dirac (Real.sqrt (1 - ε * a)) +
          ENNReal.ofReal (1 / 2) • Measure.dirac (-Real.sqrt (1 - ε * a)) := rfl

/-- `bipartiteYM a ε` is a Young measure. -/
theorem isYoungMeasure_bipartiteYM (a ε : ℝ) : IsYoungMeasure (bipartiteYM a ε) := by
  refine ⟨fun x ↦ ?_, fun s _ ↦ ?_⟩
  · rw [bipartiteYM_def]
    split_ifs <;> exact isProbabilityMeasure_two_dirac (by norm_num) (by norm_num) (by norm_num)
  · simp_rw [bipartiteYM_def, apply_ite (fun μ : Measure ℝ ↦ μ s)]
    exact Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- Spatial mean of `bipartiteYM a ε`: zero everywhere, hence global mean `0`. -/
theorem bipartiteYM_mean (a ε : ℝ) : ∫ x, ∫ t, t ∂(bipartiteYM a ε x) ∂unitMeasure = 0 := by
  have hpt : ∀ x, ∫ t, t ∂(bipartiteYM a ε x) = 0 := fun x ↦ by
    rw [bipartiteYM_def]
    split_ifs <;> · rw [integral_two_dirac (by norm_num) (by norm_num) (fun t ↦ t)]; ring
  simp_rw [hpt, integral_zero]

/-- Exact continuum GL energy of `bipartiteYM a ε` on `bipartiteGraphon a`:
`graphonGL (bipartiteGraphon a) ε (bipartiteYM a ε) = (4 - ε) * a * (1 - a)`. -/
theorem graphonGL_bipartiteYM_eq {a ε : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hε : 0 < ε)
    (hεS : ε * (1 - a) ≤ 1) (hεSc : ε * a ≤ 1) :
    graphonGL (bipartiteGraphon a) ε (bipartiteYM a ε) = (4 - ε) * a * (1 - a) := by
  let cS : ℝ := Real.sqrt (1 - ε * (1 - a)); let cSc : ℝ := Real.sqrt (1 - ε * a)
  have hcS2 : cS ^ 2 = 1 - ε * (1 - a) := Real.sq_sqrt (by linarith)
  have hcSc2 : cSc ^ 2 = 1 - ε * a := Real.sq_sqrt (by linarith)
  let S_cont : Set ℝ := Set.Ioo (0 : ℝ) a; let Sc_cont : Set ℝ := unitOpenInterval \ S_cont
  have hS_meas : MeasurableSet S_cont := measurableSet_Ioo
  have hSc_meas : MeasurableSet Sc_cont := measurableSet_unitOpenInterval.diff hS_meas
  have hm_S : unitMeasure.real S_cont = a := by
    rw [measureReal_def, unitMeasure_def, Measure.restrict_apply hS_meas,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right ha.2), Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal ha.1]
  have hm_Sc : unitMeasure.real Sc_cont = 1 - a := by
    have hsu : Sc_cont ∪ S_cont = unitOpenInterval :=
      Set.sdiff_union_of_subset (Set.Ioo_subset_Ioo_right ha.2)
    have hu := measureReal_union (μ := unitMeasure)
      (disjoint_sdiff_self_left : Disjoint Sc_cont S_cont) hS_meas
    rw [hsu, measureReal_def, unitMeasure_unitOpenInterval, ENNReal.toReal_one, hm_S] at hu
    linarith
  have hdir_integrand : ∀ p : ℝ × ℝ,
      bipartiteGraphon a p.1 p.2 *
          (∫ q, (q.1 - q.2) ^ 2 ∂((bipartiteYM a ε p.1).prod (bipartiteYM a ε p.2))) =
        (2 - ε) * ((S_cont ×ˢ Sc_cont).indicator (fun _ ↦ (1 : ℝ)) p +
          (Sc_cont ×ˢ S_cont).indicator (fun _ ↦ (1 : ℝ)) p) := fun p ↦ by
    rw [bipartiteGraphon_def, sbmGraphon_def, bipartiteYM_def, bipartiteYM_def]
    by_cases hp : (0 < p.1 ∧ p.1 < 1) ∧ (0 < p.2 ∧ p.2 < 1)
    · by_cases h1 : p.1 < a <;> by_cases h2 : p.2 < a
      · simp [hp, h1, h2, S_cont, Sc_cont, mem_unitOpenInterval]
      · have hm1 : p ∈ S_cont ×ˢ Sc_cont :=
          ⟨⟨hp.1.1, h1⟩, ⟨mem_unitOpenInterval.mpr hp.2, fun h ↦ h2 h.2⟩⟩
        have hm2 : p ∉ Sc_cont ×ˢ S_cont := fun h ↦ h2 h.2.2
        simp only [eq_true hp, h1, h2, ite_true, ite_false, one_mul, Set.indicator_of_mem hm1,
          Set.indicator_of_notMem hm2, add_zero, mul_one]
        rw [integral_prod_half_pm_diff_sq]; linarith
      · have hm1 : p ∉ S_cont ×ˢ Sc_cont := fun h ↦ h1 h.1.2
        have hm2 : p ∈ Sc_cont ×ˢ S_cont :=
          ⟨⟨mem_unitOpenInterval.mpr hp.1, fun h ↦ h1 h.2⟩, ⟨hp.2.1, h2⟩⟩
        simp only [eq_true hp, h1, h2, ite_true, ite_false, one_mul, Set.indicator_of_notMem hm1,
          Set.indicator_of_mem hm2, zero_add, mul_one]
        rw [integral_prod_half_pm_diff_sq]; linarith
      · simp [hp, h1, h2, S_cont, Sc_cont, mem_unitOpenInterval]
    · have hnot : ∀ A B : Set ℝ, A ⊆ unitOpenInterval → B ⊆ unitOpenInterval →
          p ∉ A ×ˢ B := fun _ _ hA hB ⟨h1, h2⟩ ↦
        hp ⟨mem_unitOpenInterval.mp (hA h1), mem_unitOpenInterval.mp (hB h2)⟩
      simp [hp, hnot S_cont Sc_cont (Set.Ioo_subset_Ioo_right ha.2) Set.sdiff_subset,
        hnot Sc_cont S_cont Set.sdiff_subset (Set.Ioo_subset_Ioo_right ha.2)]
  have hint_prod : ∀ {A B : Set ℝ}, MeasurableSet A → MeasurableSet B →
      Integrable ((A ×ˢ B).indicator (fun _ ↦ (1 : ℝ))) unitProdMeasure := fun hA hB ↦
    (integrable_indicator_iff (hA.prod hB)).mpr
      (integrableOn_const (hs := measure_ne_top unitProdMeasure _))
  have hdir_val : graphonDirichlet (bipartiteGraphon a) (bipartiteYM a ε) =
      2 * (2 - ε) * a * (1 - a) := by
    rw [graphonDirichlet_def, graphonFunctional_def]; simp_rw [hdir_integrand]
    rw [integral_const_mul, integral_add (hint_prod hS_meas hSc_meas) (hint_prod hSc_meas hS_meas),
      integral_indicator (hS_meas.prod hSc_meas), integral_indicator (hSc_meas.prod hS_meas),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      unitProdMeasure_def, MeasureTheory.measureReal_prod_prod, MeasureTheory.measureReal_prod_prod,
      hm_S, hm_Sc]; ring
  have hdw_ae : (fun x ↦ youngPairing (bipartiteYM a ε x) doubleWell) =ᵐ[unitMeasure]
      fun x ↦ (ε * (1 - a)) ^ 2 * S_cont.indicator (fun _ ↦ (1 : ℝ)) x +
        (ε * a) ^ 2 * Sc_cont.indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [ae_mem_unitOpenInterval] with x hx
    rw [youngPairing_apply, bipartiteYM_def]
    by_cases hxa : x < a
    · have hm1 : x ∈ S_cont := ⟨hx.1, hxa⟩; have hm2 : x ∉ Sc_cont := fun h ↦ h.2 hm1
      simp only [hxa, ite_true, Set.indicator_of_mem (s := S_cont) hm1,
        Set.indicator_of_notMem (s := Sc_cont) hm2, mul_one, mul_zero, add_zero]
      rw [integral_two_dirac (by norm_num) (by norm_num) doubleWell, doubleWell_neg,
        doubleWell_def, hcS2]; ring
    · have hm1 : x ∉ S_cont := fun h ↦ hxa h.2; have hm2 : x ∈ Sc_cont := ⟨hx, hm1⟩
      simp only [hxa, ite_false, Set.indicator_of_notMem (s := S_cont) hm1,
        Set.indicator_of_mem (s := Sc_cont) hm2, mul_zero, mul_one, zero_add]
      rw [integral_two_dirac (by norm_num) (by norm_num) doubleWell, doubleWell_neg,
        doubleWell_def, hcSc2]; ring
  have hint_s : ∀ {A : Set ℝ}, MeasurableSet A → ∀ c : ℝ,
      Integrable (fun x ↦ c * A.indicator (fun _ ↦ (1 : ℝ)) x) unitMeasure := fun hA _ ↦
    ((integrable_indicator_iff hA).mpr
      (integrableOn_const (hs := measure_ne_top unitMeasure _))).const_mul _
  have hdw_val : graphonDoubleWell doubleWell (bipartiteYM a ε) = ε ^ 2 * a * (1 - a) := by
    rw [graphonDoubleWell_def, integral_congr_ae hdw_ae,
      integral_add (hint_s hS_meas _) (hint_s hSc_meas _), integral_const_mul, integral_const_mul,
      integral_indicator hS_meas, integral_indicator hSc_meas, setIntegral_const,
      setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hm_S, hm_Sc]; ring
  rw [graphonGL_def, hdir_val, hdw_val, one_div,
    show ε ^ 2 * a * (1 - a) = ε * (ε * a * (1 - a)) by ring,
    ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]; ring

end CompleteBipartite

section CommunityStructure

private lemma sum_sq_sub_over_finset {n : ℕ} (T : Finset (Fin n)) (u : Fin n → ℝ) :
    ∑ i ∈ T, ∑ j ∈ T, (u i - u j) ^ 2 =
      2 * (T.card : ℝ) * ∑ i ∈ T, u i ^ 2 - 2 * (∑ i ∈ T, u i) ^ 2 := by
  have ht : ∀ i j : Fin n, (u i - u j) ^ 2 = u i ^ 2 + u j ^ 2 - 2 * (u i * u j) :=
    fun _ _ ↦ by ring
  simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]; ring

/-- Exact algebraic reduction for `graphGL` on the complete community-structure graph
(`\label{eq: equivalent community fnl}` repaired): for `0 < n` and `ε ≠ 0`,
`graphGL n (communityAdj S) ε u` decomposes into shifted double wells on `S` and `Sᶜ` with
`c_S^2 = 1 - ε a` and `c_{Sᶜ}^2 = 1 - ε(1 - a)`, minus
`(2 / n^2) * (∑_{i ∈ S} u i)^2 + (2 / n^2) * (∑_{j ∈ Sᶜ} u j)^2`, plus a constant. -/
theorem communityGraphGL_eq {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) {ε : ℝ} (hε : ε ≠ 0)
    (u : Fin n → ℝ) :
    let a : ℝ := (S.card : ℝ) / (n : ℝ)
    let cSsq : ℝ := 1 - ε * a
    let cScsq : ℝ := 1 - ε * (1 - a)
    graphGL n (communityAdj S) ε u =
      (1 / (ε * (n : ℝ))) * ∑ i ∈ S, (u i ^ 2 - cSsq) ^ 2 +
        (1 / (ε * (n : ℝ))) * ∑ j ∈ Sᶜ, (u j ^ 2 - cScsq) ^ 2 -
        (2 / (n : ℝ) ^ 2) * (∑ i ∈ S, u i) ^ 2 -
        (2 / (n : ℝ) ^ 2) * (∑ j ∈ Sᶜ, u j) ^ 2 +
        (2 * a ^ 2 + 2 * (1 - a) ^ 2 - ε * (a ^ 3 + (1 - a) ^ 3)) := by
  intro a cSsq cScsq; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hdir : ∑ i : Fin n, ∑ j : Fin n, communityAdj S i j * (u i - u j) ^ 2 =
      2 * (S.card : ℝ) * ∑ i ∈ S, u i ^ 2 - 2 * (∑ i ∈ S, u i) ^ 2 +
        (2 * (Sᶜ.card : ℝ) * ∑ j ∈ Sᶜ, u j ^ 2 - 2 * (∑ j ∈ Sᶜ, u j) ^ 2) := by
    have hS_row : ∀ i ∈ S, ∑ j : Fin n, communityAdj S i j * (u i - u j) ^ 2 =
        ∑ j ∈ S, (u i - u j) ^ 2 := fun i hi ↦ by
      have h0 : ∑ j ∈ Sᶜ, communityAdj S i j * (u i - u j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [communityAdj_def, hi, Finset.mem_compl.mp hj]
      rw [← Finset.sum_add_sum_compl S, h0, add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [communityAdj_def, hi, hj]
    have hSc_row : ∀ i ∈ Sᶜ, ∑ j : Fin n, communityAdj S i j * (u i - u j) ^ 2 =
        ∑ j ∈ Sᶜ, (u i - u j) ^ 2 := fun i hi ↦ by
      have hi' : i ∉ S := Finset.mem_compl.mp hi
      have h0 : ∑ j ∈ S, communityAdj S i j * (u i - u j) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [communityAdj_def, hi', hj]
      rw [← Finset.sum_add_sum_compl S, h0, zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [communityAdj_def, hi', Finset.mem_compl.mp hj]
    rw [← Finset.sum_add_sum_compl S, Finset.sum_congr rfl hS_row, Finset.sum_congr rfl hSc_row,
      sum_sq_sub_over_finset S u, sum_sq_sub_over_finset Sᶜ u]
  rw [graphGL_def, graphDirichlet_def, hdir, sum_doubleWell_split S u, sum_sq_sub_shift S u cSsq,
    sum_sq_sub_shift Sᶜ u cScsq]
  have hcard : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by
    exact_mod_cast (by simp : S.card + Sᶜ.card = n)
  dsimp only [a, cSsq, cScsq]; rw [show (Sᶜ.card : ℝ) = (n : ℝ) - (S.card : ℝ) by linarith]
  field_simp [hn_ne, hε]; ring

/-- Equal-communities specialization (`|S| = |Sᶜ|`, `a = 1 / 2`) of `communityGraphGL_eq`. -/
theorem communityGraphGL_equal_eq {n : ℕ} (hn : 0 < n) {S : Finset (Fin n)}
    (hcard : S.card = Sᶜ.card) {ε : ℝ} (hε : ε ≠ 0) (u : Fin n → ℝ) :
    graphGL n (communityAdj S) ε u =
      (1 / (ε * (n : ℝ))) * ∑ i : Fin n, (u i ^ 2 - (1 - ε / 2)) ^ 2 -
        (2 / (n : ℝ) ^ 2) * (∑ i ∈ S, u i) ^ 2 -
        (2 / (n : ℝ) ^ 2) * (∑ j ∈ Sᶜ, u j) ^ 2 + (1 - ε / 4) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ha : (S.card : ℝ) / (n : ℝ) = 1 / 2 := by
    have hsum : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by
      exact_mod_cast (by simp : S.card + Sᶜ.card = n)
    have hS_eq : (S.card : ℝ) = (Sᶜ.card : ℝ) := by exact_mod_cast hcard
    field_simp [hn_ne]; linarith
  rw [communityGraphGL_eq hn S hε u, ha, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring,
    show 1 - ε * (1 / 2 : ℝ) = 1 - ε / 2 by ring, ← mul_add,
    Finset.sum_add_sum_compl S (fun i ↦ (u i ^ 2 - (1 - ε / 2)) ^ 2)]; ring

/-- Nonnegativity of `graphGL n (communityAdj S) ε u` for `0 ≤ ε`. -/
theorem communityGraphGL_nonneg {n : ℕ} (S : Finset (Fin n)) {ε : ℝ} (hε : 0 ≤ ε)
    (u : Fin n → ℝ) : 0 ≤ graphGL n (communityAdj S) ε u :=
  graphGL_nonneg_of_nonneg (fun i j ↦ (communityAdj_mem_Icc S i j).1) hε u

/-- Zero-energy characterization for `graphGL n (communityAdj S) ε`: when `S` and `Sᶜ` are
nonempty and `0 < ε`, `graphGL n (communityAdj S) ε u = 0` iff `u` is constant in `{-1, 1}` on `S`
and independently constant in `{-1, 1}` on `Sᶜ`. -/
theorem communityGraphGL_eq_zero_iff {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) :
    graphGL n (communityAdj S) ε u = 0 ↔
      (∃ s₁ ∈ ({-1, 1} : Set ℝ), ∀ i ∈ S, u i = s₁) ∧
        (∃ s₂ ∈ ({-1, 1} : Set ℝ), ∀ j ∉ S, u j = s₂) := by
  obtain ⟨i₀, hi₀⟩ := hS; obtain ⟨j₀, hj₀⟩ := hSc; have hj₀' : j₀ ∉ S := Finset.mem_compl.mp hj₀
  constructor
  · intro h0
    obtain ⟨hterm0, hdw0⟩ := graphGL_eq_zero_of_nonneg (fun i j ↦ (communityAdj_mem_Icc S i j).1)
      hε h0
    have hbin : ∀ k : Fin n, u k ∈ ({-1, 1} : Set ℝ) := fun k ↦ by
      rcases doubleWell_eq_zero_iff.mp (hdw0 k) with h1 | h1 <;> simp [h1]
    have hedge : ∀ a b : Fin n, communityAdj S a b = 1 → u a = u b := fun a b hab ↦ by
      have hsq := hterm0 a b; rwa [hab, one_mul, sq_eq_zero_iff, sub_eq_zero] at hsq
    refine ⟨⟨u i₀, hbin i₀, fun i hi ↦ hedge i i₀ (by simp [communityAdj_def, hi, hi₀])⟩,
      ⟨u j₀, hbin j₀, fun j hj ↦ hedge j j₀ (by simp [communityAdj_def, hj, hj₀'])⟩⟩
  · rintro ⟨⟨s₁, hs₁, hS_eq⟩, ⟨s₂, hs₂, hSc_eq⟩⟩
    rw [graphGL_def, graphDirichlet_def]
    have hdir0 : ∑ i : Fin n, ∑ j : Fin n, communityAdj S i j * (u i - u j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [communityAdj_def]; split_ifs with h
        · rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
            [rw [hS_eq i hi, hS_eq j hj]; rw [hSc_eq i hi, hSc_eq j hj]] <;> ring
        · ring
    have hdw0 : ∑ i : Fin n, doubleWell (u i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      rw [doubleWell_eq_zero_iff]; by_cases hi : i ∈ S
      · rw [hS_eq i hi]; rcases hs₁ with rfl | rfl <;> simp
      · rw [hSc_eq i hi]; rcases hs₂ with rfl | rfl <;> simp
    rw [hdir0, hdw0, mul_zero, mul_zero, add_zero]

/-- Unconstrained global minimizers of the complete community-structure graph GL functional:
whenever `S` and `Sᶜ` are nonempty and `0 < ε`, the global minimizers on `Set.univ` are all
functions taking a constant value in `{-1, 1}` on `S` and an independent constant value in
`{-1, 1}` on `Sᶜ`. -/
theorem community_unconstrained_isMinOn_iff {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) :
    IsMinOn (graphGL n (communityAdj S) ε) Set.univ u ↔
      (∃ s₁ ∈ ({-1, 1} : Set ℝ), ∀ i ∈ S, u i = s₁) ∧
        (∃ s₂ ∈ ({-1, 1} : Set ℝ), ∀ j ∉ S, u j = s₂) := by
  rw [IsMinOn, IsMinFilter, Filter.eventually_principal, ← communityGraphGL_eq_zero_iff hS hSc hε]
  constructor
  · intro hmin; have h1 : graphGL n (communityAdj S) ε (fun _ ↦ 1) = 0 :=
      (communityGraphGL_eq_zero_iff hS hSc hε _).mpr
        ⟨⟨1, by simp, fun _ _ ↦ rfl⟩, ⟨1, by simp, fun _ _ ↦ rfl⟩⟩
    exact le_antisymm (h1 ▸ hmin _ (Set.mem_univ _)) (communityGraphGL_nonneg S hε.le u)
  · intro h0 w _; rw [h0]; exact communityGraphGL_nonneg S hε.le w

/-- Exact characterization of zero-mean minimizers of `graphGL n (communityAdj S) ε` for equal
communities `|S| = |Sᶜ|` (`\label{prop: community structure minimizers}` repaired): for every
`ε > 0`, the unique zero-mean constrained minimizers are `+1` on `S`, `-1` on `Sᶜ` and `-1` on `S`,
`+1` on `Sᶜ` (both attaining `graphGL = 0`). -/
theorem community_zeroMean_equal_isMinOn_iff {n : ℕ} {S : Finset (Fin n)}
    (hcard : S.card = Sᶜ.card) (hS : 0 < S.card) {ε : ℝ} (hε : 0 < ε) (u : Fin n → ℝ) :
    ((1 / (n : ℝ)) * ∑ i : Fin n, u i = 0 ∧
      IsMinOn (graphGL n (communityAdj S) ε) {w | (1 / (n : ℝ)) * ∑ i : Fin n, w i = 0} u) ↔
      ((∀ i ∈ S, u i = 1) ∧ (∀ j ∉ S, u j = -1)) ∨
        ((∀ i ∈ S, u i = -1) ∧ (∀ j ∉ S, u j = 1)) := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp hS
  have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (hcard ▸ hS)
  have hmean_pair : ∀ (v : Fin n → ℝ) (a b : ℝ), (∀ i ∈ S, v i = a) → (∀ j ∉ S, v j = b) →
      (1 / (n : ℝ)) * ∑ i : Fin n, v i = (1 / (n : ℝ)) * ((S.card : ℝ) * (a + b)) :=
    fun v a b hSa hScb ↦ by
      rw [← Finset.sum_add_sum_compl S v, Finset.sum_congr rfl hSa,
        Finset.sum_congr rfl fun j hj ↦ hScb j (Finset.mem_compl.mp hj),
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]; ring
  let uPos : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else -1
  have huPos_mean : (1 / (n : ℝ)) * ∑ i : Fin n, uPos i = 0 := by
    rw [hmean_pair uPos 1 (-1) (fun i hi ↦ by simp [uPos, hi]) (fun j hj ↦ by simp [uPos, hj])]
    ring
  have huPos_zero : graphGL n (communityAdj S) ε uPos = 0 :=
    (communityGraphGL_eq_zero_iff hS_ne hSc_ne hε uPos).mpr
      ⟨⟨1, by simp, fun i hi ↦ by simp [uPos, hi]⟩, ⟨-1, by simp, fun j hj ↦ by simp [uPos, hj]⟩⟩
  constructor
  · rintro ⟨hu_mean, hu_min⟩; rw [IsMinOn, IsMinFilter, Filter.eventually_principal] at hu_min
    have hu0 := le_antisymm (huPos_zero ▸ hu_min uPos huPos_mean)
      (communityGraphGL_nonneg S hε.le u)
    obtain ⟨⟨s₁, hs₁, hS_eq⟩, ⟨s₂, hs₂, hSc_eq⟩⟩ :=
      (communityGraphGL_eq_zero_iff hS_ne hSc_ne hε u).mp hu0
    have hs12 : s₁ + s₂ = 0 := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos hS_ne.choose).ne'
      have hS_ne0 : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.ne'
      rw [hmean_pair u s₁ s₂ hS_eq hSc_eq, mul_eq_zero, mul_eq_zero] at hu_mean
      exact (hu_mean.resolve_left (one_div_ne_zero hn_ne)).resolve_left hS_ne0
    rcases hs₁ with rfl | rfl <;>
      [rw [show s₂ = 1 by linarith] at hSc_eq; rw [show s₂ = -1 by linarith] at hSc_eq] <;>
      [exact Or.inr ⟨hS_eq, hSc_eq⟩; exact Or.inl ⟨hS_eq, hSc_eq⟩]
  · intro h
    refine ⟨by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [hmean_pair u 1 (-1) h1 h2];
        rw [hmean_pair u (-1) 1 h1 h2]] <;> ring,
      fun w _ ↦ ?_⟩
    have h0 : graphGL n (communityAdj S) ε u = 0 :=
      (communityGraphGL_eq_zero_iff hS_ne hSc_ne hε u).mpr (by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨⟨1, by simp, h1⟩, ⟨-1, by simp, h2⟩⟩
        · exact ⟨⟨-1, by simp, h1⟩, ⟨1, by simp, h2⟩⟩)
    exact h0 ▸ communityGraphGL_nonneg S hε.le w

/-- Any equal-community binary configuration (`±1` on `S`, `∓1` on `Sᶜ`) attains `graphGL = 0` for
all `ε : ℝ`. -/
theorem community_zeroMean_equal_min_eq_zero {n : ℕ} (S : Finset (Fin n)) (ε : ℝ) {u : Fin n → ℝ}
    (hu : ((∀ i ∈ S, u i = 1) ∧ (∀ j ∉ S, u j = -1)) ∨
      ((∀ i ∈ S, u i = -1) ∧ (∀ j ∉ S, u j = 1))) :
    graphGL n (communityAdj S) ε u = 0 := by
  rw [graphGL_def, graphDirichlet_def]
  have hdir0 : ∑ i : Fin n, ∑ j : Fin n, communityAdj S i j * (u i - u j) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [communityAdj_def]; split_ifs with h
      · rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rcases h with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;>
          [rw [h1 i hi, h1 j hj]; rw [h2 i hi, h2 j hj]] <;> ring)
      · ring
  have hdw0 : ∑ i : Fin n, doubleWell (u i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [doubleWell_eq_zero_iff]; by_cases hi : i ∈ S
    · rcases hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl (h1 i hi); exact Or.inr (h1 i hi)]
    · rcases hu with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr (h2 i hi); exact Or.inl (h2 i hi)]
  rw [hdir0, hdw0, mul_zero, mul_zero, add_zero]

/-- Underlying function of `communityYM a`: `+1` for `x < a` and `-1` for `a ≤ x`. -/
noncomputable def communityYMFn (a x : ℝ) : ℝ := if x < a then 1 else -1

/-- Continuum community-structure Dirac Young measure: `δ_1` on `(0, a)` and `δ_{-1}` on
`[a, 1)`. -/
noncomputable def communityYM (a x : ℝ) : Measure ℝ := Measure.dirac (communityYMFn a x)

/-- Definitional unfolding of `communityYM`. -/
theorem communityYM_def (a x : ℝ) :
    communityYM a x = Measure.dirac (if x < a then (1 : ℝ) else -1) := rfl

/-- `communityYM a` is a binary Young measure. -/
theorem isBinaryYoungMeasure_communityYM (a : ℝ) : IsBinaryYoungMeasure (communityYM a) := by
  refine ⟨isYoungMeasure_dirac (Measurable.ite measurableSet_Iio measurable_const measurable_const),
    .of_forall fun x ↦ ?_⟩
  dsimp only [communityYM]; rw [Measure.dirac_apply' _ (MeasurableSet.compl (by measurability))]
  refine Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ?_) _
  dsimp only [communityYMFn]; split_ifs <;> simp

/-- Spatial mean of `communityYM a` for `a ∈ [0, 1]`: `2 * a - 1` (vanishing when `a = 1 / 2`). -/
theorem communityYM_mean {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, ∫ t, t ∂(communityYM a x) ∂unitMeasure = 2 * a - 1 := by
  simp_rw [show ∀ x, ∫ t, t ∂(communityYM a x) = communityYMFn a x from
    fun x ↦ by simp [communityYM]]
  have hsplit : communityYMFn a = fun x ↦ (Set.Iio a).indicator (fun _ ↦ (2 : ℝ)) x - 1 := by
    ext x; dsimp only [communityYMFn]; by_cases hx : x < a <;> simp [hx]; norm_num
  have hint_ind : Integrable ((Set.Iio a).indicator (fun _ ↦ (2 : ℝ))) unitMeasure :=
    (integrable_indicator_iff measurableSet_Iio).mpr
      (integrableOn_const (hs := measure_ne_top unitMeasure _))
  have hm_a : unitMeasure.real (Set.Iio a) = a := by
    rw [measureReal_def, unitMeasure_def, Measure.restrict_apply measurableSet_Iio,
      Set.Iio_inter_Ioo, min_eq_left ha.2, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha.1]
  rw [hsplit, integral_sub hint_ind (integrable_const (1 : ℝ)),
    integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, integral_const,
    smul_eq_mul, probReal_univ, one_mul, hm_a]; ring

/-- Continuum zero-energy theorem: `graphonGL (communityGraphon a) ε (communityYM a) = 0` for
every `a, ε : ℝ`. -/
theorem communityGraphonGL_eq_zero (a ε : ℝ) :
    graphonGL (communityGraphon a) ε (communityYM a) = 0 := by
  have hdir : graphonDirichlet (communityGraphon a) (communityYM a) = 0 := by
    rw [graphonDirichlet_def,
      show communityYM a = fun x ↦ Measure.dirac (communityYMFn a x) from rfl,
      graphonFunctional_dirac]
    simp_rw [show ∀ p : ℝ × ℝ, communityGraphon a p.1 p.2 *
        (communityYMFn a p.1 - communityYMFn a p.2) ^ 2 = 0 from fun p ↦ by
      rw [communityGraphon_def, sbmGraphon_def]; dsimp only [communityYMFn]
      by_cases hp1 : p.1 < a <;> by_cases hp2 : p.2 < a <;> simp [hp1, hp2], integral_zero]
  have hdw : graphonDoubleWell doubleWell (communityYM a) = 0 := by
    rw [graphonDoubleWell_def,
      show communityYM a = fun x ↦ Measure.dirac (communityYMFn a x) from rfl]
    simp_rw [show ∀ x : ℝ, youngPairing (Measure.dirac (communityYMFn a x)) doubleWell = 0 from
      fun x ↦ by
        rw [youngPairing_apply, integral_dirac]; dsimp only [communityYMFn]
        split_ifs <;> [exact doubleWell_one; exact doubleWell_neg_one], integral_zero]
  rw [graphonGL_def, hdir, hdw, mul_zero, add_zero]

/-- The paper's rescaled equal-communities energy `E_n`. -/
noncomputable def communityPaperEn {n : ℕ} (S : Finset (Fin n)) (ε : ℝ) (v : Fin n → ℝ) : ℝ :=
  let cS : ℝ := Real.sqrt (1 - ε / 2)
  (2 * cS ^ 4 / ε) * ∑ i : Fin n, (v i ^ 2 - 1) ^ 2 -
    (4 / (n : ℝ)) * cS ^ 2 * (cS * ∑ i ∈ S, v i) ^ 2

/-- Definitional unfolding of `communityPaperEn`. -/
theorem communityPaperEn_def {n : ℕ} (S : Finset (Fin n)) (ε : ℝ) (v : Fin n → ℝ) :
    communityPaperEn S ε v =
      (2 * Real.sqrt (1 - ε / 2) ^ 4 / ε) * ∑ i : Fin n, (v i ^ 2 - 1) ^ 2 -
        (4 / (n : ℝ)) * Real.sqrt (1 - ε / 2) ^ 2 *
          (Real.sqrt (1 - ε / 2) * ∑ i ∈ S, v i) ^ 2 := rfl

/-- The paper's 1D quadratic objective `g_1(γ')` for Case 1 (`|γ / c_S| > 1`)
in the proof of `\label{prop: community structure minimizers}`. -/
noncomputable def communityPaperG1 (n k : ℕ) (ε γ' : ℝ) : ℝ :=
  let cS : ℝ := Real.sqrt (1 - ε / 2)
  ((n : ℝ) * cS ^ 4 / ε) * (γ' / cS ^ 2 - 1) ^ 2 - (4 / (n : ℝ)) * cS ^ 2 * γ' * (k : ℝ) ^ 2

/-- Definitional unfolding of `communityPaperG1`. -/
theorem communityPaperG1_def (n k : ℕ) (ε γ' : ℝ) :
    communityPaperG1 n k ε γ' =
      ((n : ℝ) * Real.sqrt (1 - ε / 2) ^ 4 / ε) * (γ' / Real.sqrt (1 - ε / 2) ^ 2 - 1) ^ 2 -
        (4 / (n : ℝ)) * Real.sqrt (1 - ε / 2) ^ 2 * γ' * (k : ℝ) ^ 2 := rfl

/-- In the paper's `g_1`, the Case 1 critical value `γ' = c_S^2 (1 + ε / 2)`
attains a strictly smaller value than Case 2's `γ' = c_S^2` whenever `0 < n`, `2 * k = n`, and
`0 < ε < 2`. -/
theorem communityPaperG1_min_lt {n k : ℕ} (hn : 0 < n) (hk : 2 * k = n)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₂ : ε < 2) :
    let cSsq : ℝ := 1 - ε / 2
    communityPaperG1 n k ε (cSsq * (1 + ε / 2)) < communityPaperG1 n k ε cSsq := by
  intro cSsq; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcSsq_pos : 0 < cSsq := by dsimp only [cSsq]; linarith
  have hcS2 : Real.sqrt (1 - ε / 2) ^ 2 = cSsq := Real.sq_sqrt hcSsq_pos.le
  have hcS4 : Real.sqrt (1 - ε / 2) ^ 4 = cSsq ^ 2 := by
    rw [show Real.sqrt (1 - ε / 2) ^ 4 = (Real.sqrt (1 - ε / 2) ^ 2) ^ 2 by ring, hcS2]
  have hk_r : (k : ℝ) = (n : ℝ) / 2 := by rw [← hk]; push_cast; ring
  rw [communityPaperG1_def, communityPaperG1_def, hcS2, hcS4, hk_r]
  have hdiff : ((n : ℝ) * cSsq ^ 2 / ε) * (cSsq / cSsq - 1) ^ 2 -
      (4 / (n : ℝ)) * cSsq * cSsq * ((n : ℝ) / 2) ^ 2 -
      (((n : ℝ) * cSsq ^ 2 / ε) * (cSsq * (1 + ε / 2) / cSsq - 1) ^ 2 -
        (4 / (n : ℝ)) * cSsq * (cSsq * (1 + ε / 2)) * ((n : ℝ) / 2) ^ 2) =
      (n : ℝ) * cSsq ^ 2 * (ε / 4) := by field_simp [hn_pos.ne', hcSsq_pos.ne', hε₀.ne']; ring
  linarith [show 0 < (n : ℝ) * cSsq ^ 2 * (ε / 4) by positivity]

/-- Even in the paper's `communityPaperEn`, the oversaturated step profile `±√(1 + ε / 4)` gives
a strictly smaller value than the Case 2 candidate `±1` (`γ = ±c_S`) whenever `|S| = |Sᶜ|`,
`0 < S.card`, and `0 < ε < 2`. -/
theorem communityPaperEn_min_lt {n : ℕ} {S : Finset (Fin n)} (hcard : S.card = Sᶜ.card)
    (hS : 0 < S.card) {ε : ℝ} (hε₀ : 0 < ε) (hε₂ : ε < 2) :
    let vPeak : Fin n → ℝ :=
      fun i ↦ if i ∈ S then Real.sqrt (1 + ε / 4) else -Real.sqrt (1 + ε / 4)
    let vTilde : Fin n → ℝ := fun i ↦ if i ∈ S then 1 else -1
    communityPaperEn S ε vPeak < communityPaperEn S ε vTilde := by
  intro vPeak vTilde; have hsum_card : S.card + Sᶜ.card = n := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_r : (S.card : ℝ) = (n : ℝ) / 2 :=
    eq_div_of_mul_eq two_ne_zero (by exact_mod_cast (by omega : S.card * 2 = n))
  let cSsq : ℝ := 1 - ε / 2; have hcSsq_pos : 0 < cSsq := by dsimp only [cSsq]; linarith
  have hcS2 : Real.sqrt (1 - ε / 2) ^ 2 = cSsq := Real.sq_sqrt (by linarith)
  have hcS4 : Real.sqrt (1 - ε / 2) ^ 4 = cSsq ^ 2 := by
    rw [show Real.sqrt (1 - ε / 2) ^ 4 = (Real.sqrt (1 - ε / 2) ^ 2) ^ 2 by ring, hcS2]
  have hp2 : Real.sqrt (1 + ε / 4) ^ 2 = 1 + ε / 4 := Real.sq_sqrt (by linarith)
  have hwell0 : ∑ i : Fin n, (vTilde i ^ 2 - 1) ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by dsimp only [vTilde]; split_ifs <;> norm_num
  have hsumS0 : ∑ i ∈ S, vTilde i = (n : ℝ) / 2 := by
    rw [show ∑ i ∈ S, vTilde i = ∑ _i ∈ S, (1 : ℝ) from
      Finset.sum_congr rfl fun i hi ↦ by simp [vTilde, hi], Finset.sum_const, nsmul_eq_mul,
      mul_one, hS_r]
  have hwell : ∑ i : Fin n, (vPeak i ^ 2 - 1) ^ 2 = (n : ℝ) * (ε / 4) ^ 2 := by
    have hpt : ∀ i : Fin n, (vPeak i ^ 2 - 1) ^ 2 = (ε / 4) ^ 2 := fun i ↦ by
      dsimp only [vPeak]; split_ifs <;> [rw [hp2]; rw [neg_sq, hp2]] <;> ring
    simp [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsumS1 : ∑ i ∈ S, vPeak i = ((n : ℝ) / 2) * Real.sqrt (1 + ε / 4) := by
    rw [show ∑ i ∈ S, vPeak i = ∑ _i ∈ S, Real.sqrt (1 + ε / 4) from
      Finset.sum_congr rfl fun i hi ↦ by simp [vPeak, hi], Finset.sum_const, nsmul_eq_mul, hS_r]
  rw [communityPaperEn_def, communityPaperEn_def, hcS2, hcS4, hwell0, hsumS0, hwell, hsumS1,
    show (Real.sqrt (1 - ε / 2) * ((n : ℝ) / 2)) ^ 2 = cSsq * ((n : ℝ) / 2) ^ 2 by
      rw [mul_pow, hcS2],
    show (Real.sqrt (1 - ε / 2) * ((n : ℝ) / 2 * Real.sqrt (1 + ε / 4))) ^ 2 =
      cSsq * ((n : ℝ) / 2) ^ 2 * (1 + ε / 4) by rw [mul_pow, mul_pow, hcS2, hp2]; ring]
  have hdiff : (2 * cSsq ^ 2 / ε) * 0 - (4 / (n : ℝ)) * cSsq * (cSsq * ((n : ℝ) / 2) ^ 2) -
      ((2 * cSsq ^ 2 / ε) * ((n : ℝ) * (ε / 4) ^ 2) -
        (4 / (n : ℝ)) * cSsq * (cSsq * ((n : ℝ) / 2) ^ 2 * (1 + ε / 4))) =
      (n : ℝ) * cSsq ^ 2 * (ε / 8) := by field_simp [hn_pos.ne', hε₀.ne']; ring
  linarith [show 0 < (n : ℝ) * cSsq ^ 2 * (ε / 8) by positivity]

end CommunityStructure

end Papers.arxiv_2408_00422
