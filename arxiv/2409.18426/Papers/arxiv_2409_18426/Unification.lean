module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngsik Hwang, Dong-Young Lim, "Dual Cone
   Gradient Descent for Training Physics-Informed Neural Networks", arXiv:2409.18426 (v1),
   https://arxiv.org/abs/2409.18426. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.SteepestDescent
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2409_18426.DualCone

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Unification of Multi-Task Learning Algorithms within DCGD

This module formalizes under standard Lean axioms the unification of three multi-task learning
(MTL) gradient-manipulation algorithms — Multiple Gradient Descent Algorithm (MGDA), Projecting
Conflicting Gradients (PCGrad), and Nash-MTL — within the Dual Cone Gradient Descent (DCGD)
framework over complete real inner product spaces.

## Main declarations

- **MGDA**: `mgdaGrad`, `mgdaGrad_comm`, `mgdaGrad_mem_convexHull`, `exists_simplex_mgdaGrad`,
  `norm_mgdaGrad_le_of_mem_convexHull`, `norm_mgdaGrad_le_of_convex`, `mgdaGrad_eq_iff`,
  `mgdaGrad_unique_of_min_norm`, `mgdaGrad_unique_of_convex`, `inner_mgdaGrad_le_left`,
  `inner_mgdaGrad_le_right`, `mgdaGrad_mem_dualCone`,
  `exists_pos_simplex_mgdaGrad_of_conflicting`, `inner_mgdaGrad_eq_of_conflicting`,
  `exists_not_areConflicting_inner_mgdaGrad_ne`.
- **PCGrad**: `pcGradDir`, `pcGradDir_comm`, `pcGradDir_of_conflicting`,
  `pcGradDir_of_conflicting_eq_perpProj`, `pcGradDir_of_nonneg_inner`,
  `pcGradDir_mem_subConeG_of_conflicting`, `pcGradDir_mem_dualCone`,
  `pcGradDir_eq_dcgdAvgDir_of_notMem_dualCone`, `pcGradDir_eq_dcgdAvgDir_of_nonneg_inner`,
  `exists_areConflicting_not_collinear_pcGradDir_dcgdAvgDir`.
- **Nash-MTL**: `gramMatrix`, `IsNashMTLWeights`, `isNashMTLWeights_symm`,
  `isNashMTLWeights_iff_matrix`, `isNashMTLWeights_ratio`, `isNashMTLWeights_iff_explicit`,
  `existsUnique_isNashMTLWeights`, `exists_isNashMTLWeights_iff`, `nashMTLGrad`,
  `nashMTLGrad_comm`, `nashMTLGrad_eq_of_isNashMTLWeights`, `nashMTLGrad_eq_smul_dcgdBisector`,
  `dcgdCenterDir_eq_smul_dcgdBisector`, `nashMTLGrad_eq_explicit_smul_dcgdCenterDir`,
  `nashMTLGrad_eq_smul_dcgdCenterDir`, `nashMTLGrad_mem_dualCone`.
- **Euclidean witnesses**: `unification_conflicting_witness`,
  `unification_conflicting_inside_dualCone_witness`.

## Source correspondence

Anchored to `main_neurips.tex` (arXiv:2409.18426v1), Appendix B:

- Item 1 (MGDA): `mgdaGrad`, `mgdaGrad_mem_convexHull`, `norm_mgdaGrad_le_of_convex`,
  `inner_mgdaGrad_eq_of_conflicting`, `mgdaGrad_mem_dualCone`, and sharpness under non-conflict
  `exists_not_areConflicting_inner_mgdaGrad_ne`.
- Item 2 (PCGrad): `pcGradDir`, `pcGradDir_mem_dualCone`,
  `pcGradDir_eq_dcgdAvgDir_of_notMem_dualCone`, `pcGradDir_eq_dcgdAvgDir_of_nonneg_inner`, and the
  counterexample `exists_areConflicting_not_collinear_pcGradDir_dcgdAvgDir` when
  `gR + gB ∈ dualCone (gradRayCone gR gB)`.
- Item 3 (Nash-MTL): `gramMatrix`,
  `IsNashMTLWeights`, `isNashMTLWeights_iff_matrix`, `isNashMTLWeights_ratio`,
  `isNashMTLWeights_iff_explicit`, `existsUnique_isNashMTLWeights`, `exists_isNashMTLWeights_iff`,
  `nashMTLGrad`, `nashMTLGrad_eq_of_isNashMTLWeights`, `dcgdCenterDir_eq_smul_dcgdBisector`,
  `nashMTLGrad_eq_explicit_smul_dcgdCenterDir`, `nashMTLGrad_mem_dualCone`.

## Formalization Notes

- In `main_neurips.tex` (`\label{app:uni}`, Appendix B, Item 2),
  the text states that PCGrad uses the same update direction as DCGD (Average) whenever
  `\langle \nabla \mathcal{L}_r(\theta_t), \nabla \mathcal{L}_b(\theta_t) \rangle < 0`. When
  `\langle g_R, g_B \rangle < 0` and simultaneously `g_R + g_B \in \mathrm{K}_t^*` (which occurs
  inside the cone regime of `\label{thm:dual_cone_region}`), DCGD (Average) takes `g_R + g_B`
  whereas PCGrad takes `\frac{1}{2}(g_{B \| g_R^\perp} + g_{R \| g_B^\perp})`, and these two
  vectors need not be scalar multiples of one another
  (`exists_areConflicting_not_collinear_pcGradDir_dcgdAvgDir`). Adding the outside-dual-cone
  condition `g_R + g_B \notin \mathrm{K}_t^*` makes the two directions coincide exactly
  (`pcGradDir_eq_dcgdAvgDir_of_notMem_dualCone`).
-/

@[expose] public section

namespace Papers.arxiv_2409_18426

open scoped RealInnerProductSpace Matrix

/-! ### 1. Multiple Gradient Descent Algorithm (MGDA) -/

section Mgda

private lemma range_fin_two {E : Type*} (gR gB : E) : Set.range ![gR, gB] = {gR, gB} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The MGDA update vector `mgdaGrad gR gB`, defined as the minimum-norm element of the convex
hull of `{gR, gB}` (equivalently `-Multiobjective.steepestDescentDir ![gR, gB]`). -/
noncomputable def mgdaGrad (gR gB : E) : E :=
  -Multiobjective.steepestDescentDir ![gR, gB]

/-- Definitional equality for `mgdaGrad`. -/
theorem mgdaGrad_def (gR gB : E) :
    mgdaGrad gR gB = -Multiobjective.steepestDescentDir ![gR, gB] := rfl

/-- Evaluation formula for `mgdaGrad`. -/
@[simp, grind =]
theorem mgdaGrad_apply (gR gB : E) :
    mgdaGrad gR gB = -Multiobjective.steepestDescentDir ![gR, gB] := rfl

/-- Symmetry of `mgdaGrad` in its two gradient arguments. -/
theorem mgdaGrad_comm (gR gB : E) : mgdaGrad gR gB = mgdaGrad gB gR := by
  rw [mgdaGrad_def, mgdaGrad_def]
  congr 1
  rw [Multiobjective.steepestDescentDir_eq_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · have hmem := Multiobjective.neg_steepestDescentDir_mem_convexHull ![gB, gR]
    rwa [range_fin_two, Set.pair_comm, ← range_fin_two] at hmem
  · fin_cases i
    · exact Multiobjective.inner_le_neg_norm_sq_steepestDescentDir ![gB, gR] 1
    · exact Multiobjective.inner_le_neg_norm_sq_steepestDescentDir ![gB, gR] 0

/-- `mgdaGrad gR gB` belongs to `convexHull ℝ {gR, gB}`. -/
theorem mgdaGrad_mem_convexHull (gR gB : E) :
    mgdaGrad gR gB ∈ convexHull ℝ {gR, gB} := by
  rw [mgdaGrad_def, ← range_fin_two]
  exact Multiobjective.neg_steepestDescentDir_mem_convexHull ![gR, gB]

/-- `mgdaGrad gR gB` admits a nonnegative convex-combination representation in terms of `gR` and
`gB`. -/
theorem exists_simplex_mgdaGrad (gR gB : E) :
    ∃ α₁ α₂ : ℝ, 0 ≤ α₁ ∧ 0 ≤ α₂ ∧ α₁ + α₂ = 1 ∧
      mgdaGrad gR gB = α₁ • gR + α₂ • gB := by
  obtain ⟨α, hα₀, hα₁, hdir, -⟩ :=
    Multiobjective.exists_simplex_steepestDescentDir ![gR, gB]
  refine ⟨α 0, α 1, hα₀ 0, hα₀ 1, ?_, ?_⟩
  · simpa [Fin.sum_univ_two] using hα₁
  · rw [mgdaGrad_def, hdir, neg_neg, Fin.sum_univ_two]
    rfl

/-- `mgdaGrad gR gB` has minimal norm among all elements of `convexHull ℝ {gR, gB}`. -/
theorem norm_mgdaGrad_le_of_mem_convexHull {gR gB u : E}
    (hu : u ∈ convexHull ℝ {gR, gB}) :
    ‖mgdaGrad gR gB‖ ≤ ‖u‖ := by
  rw [mgdaGrad_def, norm_neg]
  rw [← range_fin_two] at hu
  exact Multiobjective.norm_steepestDescentDir_le ![gR, gB] hu

/-- `mgdaGrad gR gB` has minimal norm among all convex combinations `α₁ • gR + α₂ • gB`. -/
theorem norm_mgdaGrad_le_of_convex (gR gB : E) {α₁ α₂ : ℝ}
    (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) :
    ‖mgdaGrad gR gB‖ ≤ ‖α₁ • gR + α₂ • gB‖ := by
  apply norm_mgdaGrad_le_of_mem_convexHull
  rw [← range_fin_two, Multiobjective.mem_convexHull_range_iff_simplex]
  refine ⟨![α₁, α₂], fun i ↦ by fin_cases i <;> assumption, ?_, ?_⟩
  · simpa [Fin.sum_univ_two] using hsum
  · simp [Fin.sum_univ_two]

/-- Variational characterization of `mgdaGrad gR gB = u`. -/
theorem mgdaGrad_eq_iff {gR gB u : E} :
    mgdaGrad gR gB = u ↔
      u ∈ convexHull ℝ {gR, gB} ∧ ‖u‖ ^ 2 ≤ ⟪u, gR⟫ ∧ ‖u‖ ^ 2 ≤ ⟪u, gB⟫ := by
  rw [mgdaGrad_def, neg_eq_iff_eq_neg, Multiobjective.steepestDescentDir_eq_iff,
    ← range_fin_two, neg_neg, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, inner_neg_right, norm_neg,
    neg_le_neg_iff, real_inner_comm]

/-- Uniqueness of the minimum-norm element of `convexHull ℝ {gR, gB}` as `mgdaGrad gR gB`. -/
theorem mgdaGrad_unique_of_min_norm {gR gB u : E}
    (hu : u ∈ convexHull ℝ {gR, gB})
    (hmin : ∀ v ∈ convexHull ℝ {gR, gB}, ‖u‖ ≤ ‖v‖) :
    u = mgdaGrad gR gB := by
  have h1 : ‖mgdaGrad gR gB‖ ≤ ‖u‖ := norm_mgdaGrad_le_of_mem_convexHull hu
  have h2 : ‖u‖ ≤ ‖mgdaGrad gR gB‖ := hmin _ (mgdaGrad_mem_convexHull gR gB)
  have hnorm_eq : ‖u‖ = ‖mgdaGrad gR gB‖ := le_antisymm h2 h1
  have hvar : ⟪u, Multiobjective.steepestDescentDir ![gR, gB]⟫ ≤
      -‖Multiobjective.steepestDescentDir ![gR, gB]‖ ^ 2 := by
    rw [← range_fin_two] at hu
    exact Multiobjective.inner_le_neg_norm_sq_of_mem_convexHull ![gR, gB] hu
  rw [show Multiobjective.steepestDescentDir ![gR, gB] = -mgdaGrad gR gB by
      rw [mgdaGrad_def, neg_neg],
    inner_neg_right, norm_neg, neg_le_neg_iff] at hvar
  have hsq : ‖u - mgdaGrad gR gB‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hnorm_eq]
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))

/-- Uniqueness of the minimum-norm convex combination of `gR` and `gB`. -/
theorem mgdaGrad_unique_of_convex {gR gB u : E} {α₁ α₂ : ℝ}
    (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (hu : u = α₁ • gR + α₂ • gB)
    (hmin : ∀ β₁ β₂ : ℝ, 0 ≤ β₁ → 0 ≤ β₂ → β₁ + β₂ = 1 →
      ‖u‖ ≤ ‖β₁ • gR + β₂ • gB‖) :
    u = mgdaGrad gR gB := by
  refine mgdaGrad_unique_of_min_norm ?_ fun v hv ↦ ?_
  · rw [← range_fin_two, Multiobjective.mem_convexHull_range_iff_simplex]
    refine ⟨![α₁, α₂], fun i ↦ by fin_cases i <;> assumption, ?_, ?_⟩
    · simpa [Fin.sum_univ_two] using hsum
    · simpa [Fin.sum_univ_two] using hu
  · rw [← range_fin_two, Multiobjective.mem_convexHull_range_iff_simplex] at hv
    obtain ⟨β, hβ₀, hβ₁, rfl⟩ := hv
    have hsumβ : β 0 + β 1 = 1 := by simpa [Fin.sum_univ_two] using hβ₁
    have hvβ : ∑ i : Fin 2, β i • ![gR, gB] i = β 0 • gR + β 1 • gB := by
      simp [Fin.sum_univ_two]
    rw [hvβ]
    exact hmin (β 0) (β 1) (hβ₀ 0) (hβ₀ 1) hsumβ

/-- Common-alignment inner-product inequality for `mgdaGrad gR gB` with `gR`. -/
theorem inner_mgdaGrad_le_left (gR gB : E) :
    ‖mgdaGrad gR gB‖ ^ 2 ≤ ⟪mgdaGrad gR gB, gR⟫ := by
  have h := Multiobjective.inner_le_neg_norm_sq_steepestDescentDir ![gR, gB] 0
  rw [Matrix.cons_val_zero,
    show Multiobjective.steepestDescentDir ![gR, gB] = -mgdaGrad gR gB by
      rw [mgdaGrad_def, neg_neg],
    inner_neg_right, norm_neg, real_inner_comm] at h
  linarith

/-- Common-alignment inner-product inequality for `mgdaGrad gR gB` with `gB`. -/
theorem inner_mgdaGrad_le_right (gR gB : E) :
    ‖mgdaGrad gR gB‖ ^ 2 ≤ ⟪mgdaGrad gR gB, gB⟫ := by
  rw [mgdaGrad_comm]
  exact inner_mgdaGrad_le_left gB gR

/-- When `gR` and `gB` conflict (`⟪gR, gB⟫ < 0`), both simplex weights of `mgdaGrad gR gB` are
strictly positive. -/
theorem exists_pos_simplex_mgdaGrad_of_conflicting {gR gB : E}
    (hconf : AreConflicting gR gB) :
    ∃ α₁ α₂ : ℝ, 0 < α₁ ∧ 0 < α₂ ∧ α₁ + α₂ = 1 ∧
      mgdaGrad gR gB = α₁ • gR + α₂ • gB := by
  obtain ⟨α₁, α₂, h₁, h₂, hsum, heq⟩ := exists_simplex_mgdaGrad gR gB
  have hconf' : ⟪gR, gB⟫ < 0 := areConflicting_iff.mp hconf
  have hpos₁ : 0 < α₁ := by
    refine lt_of_le_of_ne h₁ (fun h0 ↦ ?_)
    have hα₂ : α₂ = 1 := by linarith
    have hmgda : mgdaGrad gR gB = gB := by
      rw [heq, ← h0, hα₂, zero_smul, one_smul, zero_add]
    have hle := inner_mgdaGrad_le_left gR gB
    rw [hmgda, real_inner_comm] at hle
    linarith [sq_nonneg ‖gB‖]
  have hpos₂ : 0 < α₂ := by
    refine lt_of_le_of_ne h₂ (fun h0 ↦ ?_)
    have hα₁ : α₁ = 1 := by linarith
    have hmgda : mgdaGrad gR gB = gR := by
      rw [heq, hα₁, ← h0, one_smul, zero_smul, add_zero]
    have hle := inner_mgdaGrad_le_right gR gB
    rw [hmgda] at hle
    linarith [sq_nonneg ‖gR‖]
  exact ⟨α₁, α₂, hpos₁, hpos₂, hsum, heq⟩

/-- Under gradient conflict (`AreConflicting gR gB`), `mgdaGrad gR gB` has equal nonnegative inner
product with itself, with `gR`, and with `gB`. -/
theorem inner_mgdaGrad_eq_of_conflicting {gR gB : E} (hconf : AreConflicting gR gB) :
    ⟪mgdaGrad gR gB, mgdaGrad gR gB⟫ = ⟪mgdaGrad gR gB, gR⟫ ∧
    ⟪mgdaGrad gR gB, mgdaGrad gR gB⟫ = ⟪mgdaGrad gR gB, gB⟫ ∧
    0 ≤ ⟪mgdaGrad gR gB, mgdaGrad gR gB⟫ := by
  obtain ⟨α₁, α₂, h₁, h₂, hsum, heq⟩ := exists_pos_simplex_mgdaGrad_of_conflicting hconf
  set g := mgdaGrad gR gB
  have hnorm : ⟪g, g⟫ = ‖g‖ ^ 2 := real_inner_self_eq_norm_sq g
  have hleR : ‖g‖ ^ 2 ≤ ⟪g, gR⟫ := inner_mgdaGrad_le_left gR gB
  have hleB : ‖g‖ ^ 2 ≤ ⟪g, gB⟫ := inner_mgdaGrad_le_right gR gB
  have hcomb : ‖g‖ ^ 2 = α₁ * ⟪g, gR⟫ + α₂ * ⟪g, gB⟫ := by
    calc
      ‖g‖ ^ 2 = ⟪g, g⟫ := hnorm.symm
      _ = ⟪g, α₁ • gR + α₂ • gB⟫ := by conv_lhs => rhs; rw [heq]
      _ = α₁ * ⟪g, gR⟫ + α₂ * ⟪g, gB⟫ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have ht1 : α₁ * (⟪g, gR⟫ - ‖g‖ ^ 2) = 0 := by
    have hdiff : α₁ * (⟪g, gR⟫ - ‖g‖ ^ 2) + α₂ * (⟪g, gB⟫ - ‖g‖ ^ 2) = 0 := by
      nlinarith
    nlinarith [mul_nonneg h₁.le (sub_nonneg.mpr hleR), mul_nonneg h₂.le (sub_nonneg.mpr hleB)]
  have ht2 : α₂ * (⟪g, gB⟫ - ‖g‖ ^ 2) = 0 := by
    have hdiff : α₁ * (⟪g, gR⟫ - ‖g‖ ^ 2) + α₂ * (⟪g, gB⟫ - ‖g‖ ^ 2) = 0 := by
      nlinarith
    linarith
  have eqR : ‖g‖ ^ 2 = ⟪g, gR⟫ := by
    rcases mul_eq_zero.mp ht1 with h0 | h0
    · linarith
    · linarith
  have eqB : ‖g‖ ^ 2 = ⟪g, gB⟫ := by
    rcases mul_eq_zero.mp ht2 with h0 | h0
    · linarith
    · linarith
  exact ⟨hnorm.trans eqR, hnorm.trans eqB, hnorm.symm ▸ sq_nonneg _⟩

end Mgda

section MgdaSharpness

/-- Sharpness witness showing that the conflict hypothesis `AreConflicting gR gB` in
`inner_mgdaGrad_eq_of_conflicting` cannot be omitted on any nontrivial real inner product space. -/
theorem exists_not_areConflicting_inner_mgdaGrad_ne (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ gR gB : E, ¬ AreConflicting gR gB ∧
      ⟪mgdaGrad gR gB, mgdaGrad gR gB⟫ ≠ ⟪mgdaGrad gR gB, gB⟫ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨v, (2 : ℝ) • v, ?_, ?_⟩
  · rw [areConflicting_iff, not_lt, real_inner_smul_right, real_inner_self_eq_norm_sq]
    positivity
  · have hmgda : mgdaGrad v ((2 : ℝ) • v) = v := by
      rw [mgdaGrad_eq_iff]
      refine ⟨subset_convexHull ℝ {v, (2 : ℝ) • v} (by simp), ?_, ?_⟩
      · rw [real_inner_self_eq_norm_sq]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        nlinarith [sq_nonneg ‖v‖]
    rw [hmgda, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    linarith

end MgdaSharpness

section MgdaDualCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Unconditional dual cone membership of `mgdaGrad gR gB`. -/
theorem mgdaGrad_mem_dualCone (gR gB : E) :
    mgdaGrad gR gB ∈ dualCone (gradRayCone gR gB) := by
  rw [mem_dualCone_gradRayCone_iff]
  exact ⟨le_trans (sq_nonneg _) (inner_mgdaGrad_le_left gR gB),
    le_trans (sq_nonneg _) (inner_mgdaGrad_le_right gR gB)⟩

end MgdaDualCone

/-! ### 2. Projecting Conflicting Gradients (PCGrad) -/

section PcGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The PCGrad update vector: when `⟪gR, gB⟫ < 0`, averages the projections of `gR + gB` onto
`(ℝ ∙ gR)ᗮ` and `(ℝ ∙ gB)ᗮ` (equivalently `(1 / 2) • (perpProj gR gB + perpProj gB gR)`);
otherwise returns `gR + gB`. -/
noncomputable def pcGradDir (gR gB : E) : E :=
  if ⟪gR, gB⟫ < 0 then
    (1 / 2 : ℝ) • (perpProj gR (gR + gB) + perpProj gB (gR + gB))
  else gR + gB

/-- Definitional equality for `pcGradDir`. -/
theorem pcGradDir_def (gR gB : E) :
    pcGradDir gR gB =
      if ⟪gR, gB⟫ < 0 then
        (1 / 2 : ℝ) • (perpProj gR (gR + gB) + perpProj gB (gR + gB))
      else gR + gB := rfl

/-- Evaluation formula for `pcGradDir`. -/
@[simp, grind =]
theorem pcGradDir_apply (gR gB : E) :
    pcGradDir gR gB =
      if ⟪gR, gB⟫ < 0 then
        (1 / 2 : ℝ) • (perpProj gR (gR + gB) + perpProj gB (gR + gB))
      else gR + gB := rfl

/-- Symmetry of `pcGradDir` in its two gradient arguments. -/
theorem pcGradDir_comm (gR gB : E) : pcGradDir gR gB = pcGradDir gB gR := by
  simp only [pcGradDir_def, real_inner_comm gR gB, add_comm gR gB]
  split_ifs
  · rw [add_comm (perpProj gR (gB + gR)) (perpProj gB (gB + gR))]
  · rfl

/-- Under `AreConflicting gR gB`, `pcGradDir gR gB` equals the average of `perpProj gR (gR + gB)`
and `perpProj gB (gR + gB)`. -/
theorem pcGradDir_of_conflicting {gR gB : E} (h : AreConflicting gR gB) :
    pcGradDir gR gB = (1 / 2 : ℝ) • (perpProj gR (gR + gB) + perpProj gB (gR + gB)) := by
  rw [pcGradDir_def]
  split_ifs with hc
  · rfl
  · exact absurd (areConflicting_iff.mp h) hc

/-- Under `AreConflicting gR gB`, `pcGradDir gR gB` equals `(1 / 2) • (perpProj gR gB +
perpProj gB gR)`. -/
theorem pcGradDir_of_conflicting_eq_perpProj {gR gB : E} (h : AreConflicting gR gB) :
    pcGradDir gR gB = (1 / 2 : ℝ) • (perpProj gR gB + perpProj gB gR) := by
  rw [pcGradDir_of_conflicting h, perpProj_add_left, perpProj_add_right]

/-- When `0 ≤ ⟪gR, gB⟫`, `pcGradDir gR gB` reduces to `gR + gB`. -/
theorem pcGradDir_of_nonneg_inner {gR gB : E} (h : 0 ≤ ⟪gR, gB⟫) :
    pcGradDir gR gB = gR + gB := by
  rw [pcGradDir_def]
  split_ifs with hc
  · exact absurd h (not_le_of_gt hc)
  · rfl

/-- Under `AreConflicting gR gB`, `pcGradDir gR gB` belongs to `subConeG gR gB`. -/
theorem pcGradDir_mem_subConeG_of_conflicting {gR gB : E} (h : AreConflicting gR gB) :
    pcGradDir gR gB ∈ subConeG gR gB := by
  rw [pcGradDir_of_conflicting h]
  exact smul_mem_subConeG (by norm_num)
    (add_mem_subConeG (perpProj_left_mem_subConeG gR gB) (perpProj_right_mem_subConeG gR gB))

end PcGrad

section PcGradDualCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Unconditional dual cone membership of `pcGradDir gR gB`. -/
theorem pcGradDir_mem_dualCone (gR gB : E) :
    pcGradDir gR gB ∈ dualCone (gradRayCone gR gB) := by
  by_cases hc : ⟪gR, gB⟫ < 0
  · exact subConeG_subset_dualCone gR gB
      (pcGradDir_mem_subConeG_of_conflicting (areConflicting_iff.mpr hc))
  · rw [pcGradDir_of_nonneg_inner (le_of_not_gt hc), add_mem_dualCone_gradRayCone_iff,
      real_inner_comm]
    exact Or.inl (le_of_not_gt hc)

/-- When `gR + gB` lies outside `dualCone (gradRayCone gR gB)`, `pcGradDir gR gB` equals
`dcgdAvgDir gR gB`. -/
theorem pcGradDir_eq_dcgdAvgDir_of_notMem_dualCone {gR gB : E}
    (hnot : gR + gB ∉ dualCone (gradRayCone gR gB)) :
    pcGradDir gR gB = dcgdAvgDir gR gB := by
  have hneg : ⟪gR, gB⟫ < 0 := by
    by_contra hge
    rw [not_lt] at hge
    apply hnot
    rw [add_mem_dualCone_gradRayCone_iff, real_inner_comm]
    exact Or.inl hge
  rw [pcGradDir_of_conflicting (areConflicting_iff.mpr hneg),
    dcgdAvgDir_of_notMem_dualCone hnot]

/-- When `0 ≤ ⟪gR, gB⟫`, `pcGradDir gR gB` equals `dcgdAvgDir gR gB` (both equal `gR + gB`). -/
theorem pcGradDir_eq_dcgdAvgDir_of_nonneg_inner {gR gB : E} (h : 0 ≤ ⟪gR, gB⟫) :
    pcGradDir gR gB = dcgdAvgDir gR gB := by
  have hmem : gR + gB ∈ dualCone (gradRayCone gR gB) := by
    rw [add_mem_dualCone_gradRayCone_iff, real_inner_comm]
    exact Or.inl h
  rw [pcGradDir_of_nonneg_inner h, dcgdAvgDir_of_mem_dualCone hmem]

end PcGradDualCone

section PcGradCounterexample

private lemma exists_orthonormal_pair (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ e₀ e₁ : E, ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫ = 0 := by
  have hpos : 0 < Module.finrank ℝ E := by omega
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let e₀ : E := ‖u‖⁻¹ • u
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀_norm]; norm_num)
  have hspan_ne_top : Submodule.span ℝ {e₀} ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ (Submodule.span ℝ {e₀}) = 1 :=
      finrank_span_singleton he₀_ne
    have h2 : Module.finrank ℝ (⊤ : Submodule ℝ E) = Module.finrank ℝ E :=
      finrank_top ℝ E
    rw [htop, h2] at h1
    omega
  obtain ⟨w, hw⟩ : ∃ w : E, w ∉ Submodule.span ℝ {e₀} := by
    by_contra hnone
    push Not at hnone
    exact hspan_ne_top (eq_top_iff.mpr fun x _ ↦ hnone x)
  let w₁ : E := perpProj e₀ w
  have hw₁_ne : w₁ ≠ 0 := by
    intro h0
    apply hw
    have hw_eq : w = (⟪w, e₀⟫ / ‖e₀‖ ^ 2) • e₀ := by
      have hsub := perpProj_eq_sub e₀ w
      change w₁ = w - (⟪w, e₀⟫ / ‖e₀‖ ^ 2) • e₀ at hsub
      rw [h0] at hsub
      exact sub_eq_zero.mp hsub.symm
    rw [hw_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e₀))
  have hw₁_orth : ⟪w₁, e₀⟫ = 0 := inner_perpProj_self e₀ w
  let e₁ : E := ‖w₁‖⁻¹ • w₁
  refine ⟨e₀, e₁, he₀_norm, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w₁)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₁_ne)]
  · rw [real_inner_comm, real_inner_smul_left, hw₁_orth, mul_zero]

/-- On every complete real inner product space of dimension at least `2`, there exist conflicting
gradients `gR, gB` with `gR + gB ∈ dualCone (gradRayCone gR gB)` for which `pcGradDir gR gB` and
`dcgdAvgDir gR gB` are not scalar multiples of one another (and in particular are unequal). -/
theorem exists_areConflicting_not_collinear_pcGradDir_dcgdAvgDir (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ gR gB : E, AreConflicting gR gB ∧
      gR + gB ∈ dualCone (gradRayCone gR gB) ∧
      (∀ c : ℝ, pcGradDir gR gB ≠ c • dcgdAvgDir gR gB) ∧
      pcGradDir gR gB ≠ dcgdAvgDir gR gB := by
  obtain ⟨e₀, e₁, he₀, he₁, h01⟩ := exists_orthonormal_pair E hdim
  have he₀_sq : ⟪e₀, e₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have he₁_sq : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h10 : ⟪e₁, e₀⟫ = 0 := by rw [real_inner_comm, h01]
  let gR : E := e₀
  let gB : E := (-1 / 2 : ℝ) • e₀ + e₁
  have hinner_RB : ⟪gR, gB⟫ = -1 / 2 := by
    simp only [gR, gB, inner_add_right, real_inner_smul_right, he₀_sq, h01]
    norm_num
  have hconf : AreConflicting gR gB := by
    rw [areConflicting_iff, hinner_RB]
    norm_num
  have hadd_eq : gR + gB = (1 / 2 : ℝ) • e₀ + e₁ := by
    simp only [gR, gB]
    rw [← add_assoc]
    congr 1
    calc
      e₀ + (-1 / 2 : ℝ) • e₀ = (1 : ℝ) • e₀ + (-1 / 2 : ℝ) • e₀ := by rw [one_smul]
      _ = (1 + (-1 / 2 : ℝ)) • e₀ := (add_smul _ _ _).symm
      _ = (1 / 2 : ℝ) • e₀ := by norm_num
  have hmem : gR + gB ∈ dualCone (gradRayCone gR gB) := by
    rw [mem_dualCone_gradRayCone_iff, hadd_eq]
    constructor
    · simp only [gR, inner_add_left, real_inner_smul_left, he₀_sq, h10]
      norm_num
    · simp only [gB, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, he₀_sq, h01, h10, he₁_sq]
      norm_num
  have havg : dcgdAvgDir gR gB = (1 / 2 : ℝ) • e₀ + e₁ := by
    rw [dcgdAvgDir_of_mem_dualCone hmem, hadd_eq]
  have hnR_sq : ‖gR‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, he₀_sq]
  have hnB_sq : ‖gB‖ ^ 2 = 5 / 4 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [gB, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, he₀_sq, h01, h10, he₁_sq]
    norm_num
  have hpR : perpProj gR (gR + gB) = e₁ := by
    rw [perpProj_add_left, perpProj_eq_sub, real_inner_comm, hinner_RB, hnR_sq]
    simp only [gR, gB, div_one]
    abel
  have hpB : perpProj gB (gR + gB) = (4 / 5 : ℝ) • e₀ + (2 / 5 : ℝ) • e₁ := by
    rw [perpProj_add_right, perpProj_eq_sub, hinner_RB, hnB_sq]
    simp only [gR, gB]
    have hcoeff : (-1 / 2 : ℝ) / (5 / 4 : ℝ) = -2 / 5 := by norm_num
    rw [hcoeff, smul_add, smul_smul, sub_eq_add_neg, neg_add, ← neg_smul, ← neg_smul,
      ← add_assoc]
    congr 1
    · calc
        e₀ + (-((-2 / 5 : ℝ) * (-1 / 2 : ℝ))) • e₀
            = (1 : ℝ) • e₀ + (-((-2 / 5 : ℝ) * (-1 / 2 : ℝ))) • e₀ := by rw [one_smul]
        _ = (1 + -((-2 / 5 : ℝ) * (-1 / 2 : ℝ))) • e₀ := (add_smul _ _ _).symm
        _ = (4 / 5 : ℝ) • e₀ := by norm_num
    · congr 1
      norm_num
  have hpc : pcGradDir gR gB = (2 / 5 : ℝ) • e₀ + (7 / 10 : ℝ) • e₁ := by
    rw [pcGradDir_of_conflicting hconf, hpR, hpB, smul_add, smul_add, smul_smul, smul_smul]
    calc
      (1 / 2 : ℝ) • e₁ + ((1 / 2 * (4 / 5 : ℝ)) • e₀ + (1 / 2 * (2 / 5 : ℝ)) • e₁)
          = (1 / 2 * (4 / 5 : ℝ)) • e₀ +
              ((1 / 2 : ℝ) • e₁ + (1 / 2 * (2 / 5 : ℝ)) • e₁) := by abel
      _ = (2 / 5 : ℝ) • e₀ + (7 / 10 : ℝ) • e₁ := by
        congr 1
        · congr 1; norm_num
        · rw [← add_smul]; congr 1; norm_num
  have hnot_col : ∀ c : ℝ, pcGradDir gR gB ≠ c • dcgdAvgDir gR gB := by
    intro c hc
    have h0 := congrArg (fun v ↦ ⟪v, e₀⟫) hc
    have h1 := congrArg (fun v ↦ ⟪v, e₁⟫) hc
    rw [hpc, havg] at h0 h1
    simp only [inner_add_left, real_inner_smul_left, he₀_sq, h10, h01, he₁_sq, mul_one,
      mul_zero, add_zero, zero_add, smul_add, smul_smul] at h0 h1
    linarith
  exact ⟨gR, gB, hconf, hmem, hnot_col, fun h ↦ hnot_col 1 (by simpa only [one_smul] using h)⟩

end PcGradCounterexample

/-! ### 3. Nash-MTL -/

section NashMTL

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two-by-two Gram matrix `Gᵀ G` associated with gradient pair `(gR, gB)`. -/
noncomputable def gramMatrix (gR gB : E) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![⟪gR, gR⟫, ⟪gR, gB⟫], ![⟪gR, gB⟫, ⟪gB, gB⟫]]

/-- Definitional equality for `gramMatrix`. -/
theorem gramMatrix_def (gR gB : E) :
    gramMatrix gR gB = ![![⟪gR, gR⟫, ⟪gR, gB⟫], ![⟪gR, gB⟫, ⟪gB, gB⟫]] := rfl

/-- Entrywise evaluation formula for `gramMatrix`. -/
@[simp, grind =]
theorem gramMatrix_apply (gR gB : E) (i j : Fin 2) :
    gramMatrix gR gB i j = ![![⟪gR, gR⟫, ⟪gR, gB⟫], ![⟪gR, gB⟫, ⟪gB, gB⟫]] i j := rfl

/-- Positive Nash-MTL bargaining weights `(v₁, v₂)` solving `Gᵀ G v = v⁻¹` for `(gR, gB)`. -/
def IsNashMTLWeights (gR gB : E) (v₁ v₂ : ℝ) : Prop :=
  0 < v₁ ∧ 0 < v₂ ∧
    ‖gR‖ ^ 2 * v₁ ^ 2 + ⟪gR, gB⟫ * v₁ * v₂ = 1 ∧
    ‖gB‖ ^ 2 * v₂ ^ 2 + ⟪gR, gB⟫ * v₁ * v₂ = 1

/-- Definitional equality for `IsNashMTLWeights`. -/
theorem isNashMTLWeights_def (gR gB : E) (v₁ v₂ : ℝ) :
    IsNashMTLWeights gR gB v₁ v₂ =
      (0 < v₁ ∧ 0 < v₂ ∧
        ‖gR‖ ^ 2 * v₁ ^ 2 + ⟪gR, gB⟫ * v₁ * v₂ = 1 ∧
        ‖gB‖ ^ 2 * v₂ ^ 2 + ⟪gR, gB⟫ * v₁ * v₂ = 1) := rfl

/-- Logical characterization of `IsNashMTLWeights`. -/
@[simp, grind =]
theorem isNashMTLWeights_iff (gR gB : E) (v₁ v₂ : ℝ) :
    IsNashMTLWeights gR gB v₁ v₂ ↔
      0 < v₁ ∧ 0 < v₂ ∧
        ‖gR‖ ^ 2 * v₁ ^ 2 + ⟪gR, gB⟫ * v₁ * v₂ = 1 ∧
        ‖gB‖ ^ 2 * v₂ ^ 2 + ⟪gR, gB⟫ * v₁ * v₂ = 1 := Iff.rfl

/-- Symmetry of `IsNashMTLWeights` under swapping gradients and weights. -/
theorem isNashMTLWeights_symm {gR gB : E} {v₁ v₂ : ℝ} :
    IsNashMTLWeights gR gB v₁ v₂ ↔ IsNashMTLWeights gB gR v₂ v₁ := by
  simp only [isNashMTLWeights_iff, real_inner_comm gR gB]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h2, h1, by linarith, by linarith⟩

/-- Matrix-equation characterization of `IsNashMTLWeights`: positive `(v₁, v₂)` solve
`IsNashMTLWeights gR gB v₁ v₂` if and only if `(gramMatrix gR gB) *ᵥ ![v₁, v₂] = ![v₁⁻¹, v₂⁻¹]`. -/
theorem isNashMTLWeights_iff_matrix (gR gB : E) (v₁ v₂ : ℝ) :
    IsNashMTLWeights gR gB v₁ v₂ ↔
      0 < v₁ ∧ 0 < v₂ ∧
        (gramMatrix gR gB) *ᵥ ![v₁, v₂] = ![v₁⁻¹, v₂⁻¹] := by
  rw [isNashMTLWeights_iff]
  constructor
  · rintro ⟨hv₁, hv₂, h1, h2⟩
    refine ⟨hv₁, hv₂, ?_⟩
    ext i
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    fin_cases i
    · simp only [gramMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        real_inner_self_eq_norm_sq]
      calc
        ‖gR‖ ^ 2 * v₁ + ⟪gR, gB⟫ * v₂
            = (‖gR‖ ^ 2 * v₁ ^ 2 + ⟪gR, gB⟫ * v₁ * v₂) * v₁⁻¹ := by
          field_simp [hv₁.ne']
        _ = v₁⁻¹ := by rw [h1, one_mul]
    · simp only [gramMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        real_inner_self_eq_norm_sq]
      calc
        ⟪gR, gB⟫ * v₁ + ‖gB‖ ^ 2 * v₂
            = (‖gB‖ ^ 2 * v₂ ^ 2 + ⟪gR, gB⟫ * v₁ * v₂) * v₂⁻¹ := by
          field_simp [hv₂.ne']
          ring
        _ = v₂⁻¹ := by rw [h2, one_mul]
  · rintro ⟨hv₁, hv₂, hmat⟩
    refine ⟨hv₁, hv₂, ?_, ?_⟩
    · have h0 := congrFun hmat 0
      rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] at h0
      simp only [gramMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        real_inner_self_eq_norm_sq] at h0
      calc
        ‖gR‖ ^ 2 * v₁ ^ 2 + ⟪gR, gB⟫ * v₁ * v₂
            = (‖gR‖ ^ 2 * v₁ + ⟪gR, gB⟫ * v₂) * v₁ := by ring
        _ = v₁⁻¹ * v₁ := by rw [h0]
        _ = 1 := inv_mul_cancel₀ hv₁.ne'
    · have h1 := congrFun hmat 1
      rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two] at h1
      simp only [gramMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        real_inner_self_eq_norm_sq] at h1
      calc
        ‖gB‖ ^ 2 * v₂ ^ 2 + ⟪gR, gB⟫ * v₁ * v₂
            = (⟪gR, gB⟫ * v₁ + ‖gB‖ ^ 2 * v₂) * v₂ := by ring
        _ = v₂⁻¹ * v₂ := by rw [h1]
        _ = 1 := inv_mul_cancel₀ hv₂.ne'

private lemma one_add_cos_angle_pos_of_ne_pi {gR gB : E}
    (hpi : InnerProductGeometry.angle gR gB ≠ Real.pi) :
    0 < 1 + Real.cos (InnerProductGeometry.angle gR gB) := by
  have hge : -1 ≤ Real.cos (InnerProductGeometry.angle gR gB) :=
    Real.neg_one_le_cos _
  have hne : Real.cos (InnerProductGeometry.angle gR gB) ≠ -1 :=
    mt InnerProductGeometry.cos_eq_neg_one_iff_angle_eq_pi.mp hpi
  have hlt : -1 < Real.cos (InnerProductGeometry.angle gR gB) :=
    lt_of_le_of_ne hge hne.symm
  linarith

/-- Any positive Nash-MTL weight pair `(v₁, v₂)` for nonzero gradients `gR, gB` satisfies
`v₂ = (‖gR‖ / ‖gB‖) * v₁`. -/
theorem isNashMTLWeights_ratio {gR gB : E} {v₁ v₂ : ℝ}
    (hgR : gR ≠ 0) (hgB : gB ≠ 0) (hw : IsNashMTLWeights gR gB v₁ v₂) :
    v₂ = (‖gR‖ / ‖gB‖) * v₁ := by
  obtain ⟨hv₁, hv₂, h1, h2⟩ := (isNashMTLWeights_iff gR gB v₁ v₂).mp hw
  have hnR : 0 < ‖gR‖ := norm_pos_iff.mpr hgR
  have hnB : 0 < ‖gB‖ := norm_pos_iff.mpr hgB
  have hsq : (‖gR‖ * v₁) ^ 2 = (‖gB‖ * v₂) ^ 2 := by nlinarith
  have heq : ‖gR‖ * v₁ = ‖gB‖ * v₂ :=
    (sq_eq_sq₀ (mul_pos hnR hv₁).le (mul_pos hnB hv₂).le).mp hsq
  field_simp [hnB.ne']
  linarith

/-- Existence of positive Nash-MTL weights forces both gradients to be nonzero and their angle to
differ from `π`. -/
theorem ne_zero_and_angle_ne_pi_of_isNashMTLWeights {gR gB : E} {v₁ v₂ : ℝ}
    (hw : IsNashMTLWeights gR gB v₁ v₂) :
    gR ≠ 0 ∧ gB ≠ 0 ∧ InnerProductGeometry.angle gR gB ≠ Real.pi := by
  obtain ⟨hv₁, hv₂, h1, h2⟩ := (isNashMTLWeights_iff gR gB v₁ v₂).mp hw
  have hgR : gR ≠ 0 := by
    rintro rfl
    simp at h1
  have hgB : gB ≠ 0 := by
    rintro rfl
    simp at h2
  have hpi : InnerProductGeometry.angle gR gB ≠ Real.pi := by
    intro hpi
    have hinner := InnerProductGeometry.inner_eq_neg_mul_norm_of_angle_eq_pi hpi
    have hratio := isNashMTLWeights_ratio hgR hgB hw
    have hnB : ‖gB‖ ≠ 0 := norm_ne_zero_iff.mpr hgB
    have hmul : ‖gB‖ * v₂ = ‖gR‖ * v₁ := by
      rw [hratio]
      field_simp [hnB]
    have hzero : ‖gR‖ ^ 2 * v₁ ^ 2 + ⟪gR, gB⟫ * v₁ * v₂ = 0 := by
      rw [hinner]
      calc
        ‖gR‖ ^ 2 * v₁ ^ 2 + -(‖gR‖ * ‖gB‖) * v₁ * v₂
            = (‖gR‖ * v₁) ^ 2 - (‖gR‖ * v₁) * (‖gB‖ * v₂) := by ring
        _ = (‖gR‖ * v₁) ^ 2 - (‖gR‖ * v₁) * (‖gR‖ * v₁) := by rw [hmul]
        _ = 0 := by ring
    linarith
  exact ⟨hgR, hgB, hpi⟩

/-- Closed-form characterization of `IsNashMTLWeights gR gB v₁ v₂` when `gR ≠ 0`, `gB ≠ 0`, and
`angle gR gB ≠ π`. -/
theorem isNashMTLWeights_iff_explicit {gR gB : E}
    (hgR : gR ≠ 0) (hgB : gB ≠ 0) (hpi : InnerProductGeometry.angle gR gB ≠ Real.pi)
    (v₁ v₂ : ℝ) :
    IsNashMTLWeights gR gB v₁ v₂ ↔
      v₁ = Real.sqrt (1 / (1 + Real.cos (InnerProductGeometry.angle gR gB))) * ‖gR‖⁻¹ ∧
      v₂ = Real.sqrt (1 / (1 + Real.cos (InnerProductGeometry.angle gR gB))) * ‖gB‖⁻¹ := by
  set φ := InnerProductGeometry.angle gR gB
  set s := Real.sqrt (1 / (1 + Real.cos φ))
  have h1cos : 0 < 1 + Real.cos φ := one_add_cos_angle_pos_of_ne_pi hpi
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 1 / (1 + Real.cos φ) := Real.sq_sqrt (by positivity)
  have hs_id : (1 + Real.cos φ) * s ^ 2 = 1 := by
    rw [hs_sq]
    field_simp [h1cos.ne']
  have hnR : 0 < ‖gR‖ := norm_pos_iff.mpr hgR
  have hnB : 0 < ‖gB‖ := norm_pos_iff.mpr hgB
  have hcos : ⟪gR, gB⟫ = Real.cos φ * (‖gR‖ * ‖gB‖) :=
    (InnerProductGeometry.cos_angle_mul_norm_mul_norm gR gB).symm
  constructor
  · intro hw
    obtain ⟨hv₁, -, h1, -⟩ := (isNashMTLWeights_iff gR gB v₁ v₂).mp hw
    have hratio := isNashMTLWeights_ratio hgR hgB hw
    have hmul : ‖gB‖ * v₂ = ‖gR‖ * v₁ := by
      rw [hratio]
      field_simp [hnB.ne']
    have hquad : (1 + Real.cos φ) * (‖gR‖ * v₁) ^ 2 = 1 := by
      calc
        (1 + Real.cos φ) * (‖gR‖ * v₁) ^ 2
            = (‖gR‖ * v₁) ^ 2 + Real.cos φ * (‖gR‖ * v₁) * (‖gR‖ * v₁) := by ring
        _ = (‖gR‖ * v₁) ^ 2 + Real.cos φ * (‖gR‖ * v₁) * (‖gB‖ * v₂) := by rw [hmul]
        _ = ‖gR‖ ^ 2 * v₁ ^ 2 + (Real.cos φ * (‖gR‖ * ‖gB‖)) * v₁ * v₂ := by ring
        _ = ‖gR‖ ^ 2 * v₁ ^ 2 + ⟪gR, gB⟫ * v₁ * v₂ := by rw [← hcos]
        _ = 1 := h1
    have hsq_eq : (‖gR‖ * v₁) ^ 2 = s ^ 2 :=
      mul_left_cancel₀ h1cos.ne' (hquad.trans hs_id.symm)
    have hRv₁ : ‖gR‖ * v₁ = s :=
      (sq_eq_sq₀ (mul_pos hnR hv₁).le hs_pos.le).mp hsq_eq
    refine ⟨?_, ?_⟩
    · field_simp [hnR.ne']
      linarith
    · field_simp [hnB.ne']
      linarith
  · rintro ⟨rfl, rfl⟩
    have hv₁_pos : 0 < s * ‖gR‖⁻¹ := mul_pos hs_pos (inv_pos.mpr hnR)
    have hv₂_pos : 0 < s * ‖gB‖⁻¹ := mul_pos hs_pos (inv_pos.mpr hnB)
    have hRv₁ : ‖gR‖ * (s * ‖gR‖⁻¹) = s := by field_simp [hnR.ne']
    have hBv₂ : ‖gB‖ * (s * ‖gB‖⁻¹) = s := by field_simp [hnB.ne']
    refine (isNashMTLWeights_iff gR gB _ _).mpr ⟨hv₁_pos, hv₂_pos, ?_, ?_⟩
    · calc
        ‖gR‖ ^ 2 * (s * ‖gR‖⁻¹) ^ 2 + ⟪gR, gB⟫ * (s * ‖gR‖⁻¹) * (s * ‖gB‖⁻¹)
            = (‖gR‖ * (s * ‖gR‖⁻¹)) ^ 2 +
                Real.cos φ * (‖gR‖ * (s * ‖gR‖⁻¹)) * (‖gB‖ * (s * ‖gB‖⁻¹)) := by
              rw [hcos]; ring
        _ = s ^ 2 + Real.cos φ * s * s := by rw [hRv₁, hBv₂]
        _ = (1 + Real.cos φ) * s ^ 2 := by ring
        _ = 1 := hs_id
    · calc
        ‖gB‖ ^ 2 * (s * ‖gB‖⁻¹) ^ 2 + ⟪gR, gB⟫ * (s * ‖gR‖⁻¹) * (s * ‖gB‖⁻¹)
            = (‖gB‖ * (s * ‖gB‖⁻¹)) ^ 2 +
                Real.cos φ * (‖gR‖ * (s * ‖gR‖⁻¹)) * (‖gB‖ * (s * ‖gB‖⁻¹)) := by
              rw [hcos]; ring
        _ = s ^ 2 + Real.cos φ * s * s := by rw [hRv₁, hBv₂]
        _ = (1 + Real.cos φ) * s ^ 2 := by ring
        _ = 1 := hs_id

/-- Existence and uniqueness of positive Nash-MTL weights whenever `gR ≠ 0`, `gB ≠ 0`, and
`angle gR gB ≠ π`. -/
theorem existsUnique_isNashMTLWeights {gR gB : E}
    (hgR : gR ≠ 0) (hgB : gB ≠ 0) (hpi : InnerProductGeometry.angle gR gB ≠ Real.pi) :
    ∃! p : ℝ × ℝ, IsNashMTLWeights gR gB p.1 p.2 := by
  set φ := InnerProductGeometry.angle gR gB
  set s := Real.sqrt (1 / (1 + Real.cos φ))
  refine ⟨(s * ‖gR‖⁻¹, s * ‖gB‖⁻¹), ?_, ?_⟩
  · exact (isNashMTLWeights_iff_explicit hgR hgB hpi _ _).mpr ⟨rfl, rfl⟩
  · rintro ⟨v₁, v₂⟩ hw
    obtain ⟨h1, h2⟩ := (isNashMTLWeights_iff_explicit hgR hgB hpi v₁ v₂).mp hw
    exact Prod.ext h1 h2

/-- Exact existence criterion for positive Nash-MTL weights: a solution exists if and only if
both gradients are nonzero and their angle is not `π`. -/
theorem exists_isNashMTLWeights_iff (gR gB : E) :
    (∃ v₁ v₂ : ℝ, IsNashMTLWeights gR gB v₁ v₂) ↔
      gR ≠ 0 ∧ gB ≠ 0 ∧ InnerProductGeometry.angle gR gB ≠ Real.pi := by
  constructor
  · rintro ⟨v₁, v₂, hw⟩
    exact ne_zero_and_angle_ne_pi_of_isNashMTLWeights hw
  · rintro ⟨hgR, hgB, hpi⟩
    obtain ⟨⟨v₁, v₂⟩, hw, -⟩ := existsUnique_isNashMTLWeights hgR hgB hpi
    exact ⟨v₁, v₂, hw⟩

/-- The Nash-MTL update vector `nashMTLGrad gR gB`, defined in closed form along the angle
bisector `dcgdBisector gR gB`. -/
noncomputable def nashMTLGrad (gR gB : E) : E :=
  Real.sqrt (1 / (1 + Real.cos (InnerProductGeometry.angle gR gB))) • dcgdBisector gR gB

/-- Definitional equality for `nashMTLGrad`. -/
theorem nashMTLGrad_def (gR gB : E) :
    nashMTLGrad gR gB =
      Real.sqrt (1 / (1 + Real.cos (InnerProductGeometry.angle gR gB))) •
        dcgdBisector gR gB := rfl

/-- Evaluation formula for `nashMTLGrad`. -/
@[simp, grind =]
theorem nashMTLGrad_apply (gR gB : E) :
    nashMTLGrad gR gB =
      Real.sqrt (1 / (1 + Real.cos (InnerProductGeometry.angle gR gB))) •
        dcgdBisector gR gB := rfl

/-- Symmetry of `nashMTLGrad` in its two gradient arguments. -/
theorem nashMTLGrad_comm (gR gB : E) : nashMTLGrad gR gB = nashMTLGrad gB gR := by
  rw [nashMTLGrad_def, nashMTLGrad_def, InnerProductGeometry.angle_comm, dcgdBisector_comm]

/-- For any positive Nash-MTL weight pair `(v₁, v₂)`, the weighted sum `v₁ • gR + v₂ • gB`
coincides with `nashMTLGrad gR gB`. -/
theorem nashMTLGrad_eq_of_isNashMTLWeights {gR gB : E} {v₁ v₂ : ℝ}
    (hw : IsNashMTLWeights gR gB v₁ v₂) :
    v₁ • gR + v₂ • gB = nashMTLGrad gR gB := by
  obtain ⟨hgR, hgB, hpi⟩ := ne_zero_and_angle_ne_pi_of_isNashMTLWeights hw
  obtain ⟨hv₁, hv₂⟩ := (isNashMTLWeights_iff_explicit hgR hgB hpi v₁ v₂).mp hw
  rw [hv₁, hv₂, nashMTLGrad_def, dcgdBisector_def, smul_add, smul_smul, smul_smul, add_comm]

/-- Expression of `nashMTLGrad gR gB` as a scalar multiple of `dcgdBisector gR gB`. -/
theorem nashMTLGrad_eq_smul_dcgdBisector (gR gB : E) :
    nashMTLGrad gR gB =
      Real.sqrt (1 / (1 + Real.cos (InnerProductGeometry.angle gR gB))) •
        dcgdBisector gR gB := rfl

/-- For nonzero gradients `gR, gB`, `dcgdCenterDir gR gB` equals `((‖gR‖ + ‖gB‖) / 2) •
dcgdBisector gR gB`. -/
theorem dcgdCenterDir_eq_smul_dcgdBisector {gR gB : E} (hgR : gR ≠ 0) (hgB : gB ≠ 0) :
    dcgdCenterDir gR gB = ((‖gR‖ + ‖gB‖) / 2) • dcgdBisector gR gB := by
  set φ := InnerProductGeometry.angle gR gB
  have hnR : ‖gR‖ ≠ 0 := norm_ne_zero_iff.mpr hgR
  have hnB : ‖gB‖ ≠ 0 := norm_ne_zero_iff.mpr hgB
  have hcos : ⟪gR, gB⟫ = Real.cos φ * (‖gR‖ * ‖gB‖) :=
    (InnerProductGeometry.cos_angle_mul_norm_mul_norm gR gB).symm
  have hcos' : ⟪gB, gR⟫ = Real.cos φ * (‖gR‖ * ‖gB‖) := by rw [real_inner_comm, hcos]
  have huR : ‖‖gR‖⁻¹ • gR‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg gR)), inv_mul_cancel₀ hnR]
  have huB : ‖‖gB‖⁻¹ • gB‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg gB)), inv_mul_cancel₀ hnB]
  have hu_inner : ⟪‖gB‖⁻¹ • gB, ‖gR‖⁻¹ • gR⟫ = Real.cos φ := by
    rw [real_inner_smul_left, real_inner_smul_right, hcos']
    field_simp [hnR, hnB]
  have hbis_sq : ‖dcgdBisector gR gB‖ ^ 2 = 2 * (1 + Real.cos φ) := by
    rw [dcgdBisector_def, norm_add_sq_real, huR, huB, hu_inner]
    ring
  have hbis_inner : ⟪dcgdBisector gR gB, gR + gB⟫ = (‖gR‖ + ‖gB‖) * (1 + Real.cos φ) := by
    rw [dcgdBisector_def, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hcos, hcos']
    field_simp [hnR, hnB]
    ring
  by_cases hpi : φ = Real.pi
  · have hcos_pi : Real.cos φ = -1 := by rw [hpi, Real.cos_pi]
    have hbis_zero : dcgdBisector gR gB = 0 := by
      have hsq0 : ‖dcgdBisector gR gB‖ ^ 2 = 0 := by rw [hbis_sq, hcos_pi]; ring
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    rw [dcgdCenterDir_def, hbis_zero, smul_zero, smul_zero]
  · have h1cos : 0 < 1 + Real.cos φ := one_add_cos_angle_pos_of_ne_pi hpi
    rw [dcgdCenterDir_def, hbis_inner, hbis_sq]
    congr 1
    field_simp [h1cos.ne']

/-- Explicit proportionality relating `nashMTLGrad gR gB` and `dcgdCenterDir gR gB`
for nonzero gradients `gR` and `gB`. -/
theorem nashMTLGrad_eq_explicit_smul_dcgdCenterDir {gR gB : E}
    (hgR : gR ≠ 0) (hgB : gB ≠ 0) :
    nashMTLGrad gR gB =
      (2 * Real.sqrt (1 / (1 + Real.cos (InnerProductGeometry.angle gR gB))) /
        (‖gR‖ + ‖gB‖)) • dcgdCenterDir gR gB := by
  have hnR : 0 < ‖gR‖ := norm_pos_iff.mpr hgR
  have hnB : 0 < ‖gB‖ := norm_pos_iff.mpr hgB
  have hsum_pos : 0 < ‖gR‖ + ‖gB‖ := add_pos hnR hnB
  rw [nashMTLGrad_def, dcgdCenterDir_eq_smul_dcgdBisector hgR hgB, smul_smul]
  congr 1
  field_simp [hsum_pos.ne']

/-- Whenever `gR ≠ 0`, `gB ≠ 0`, and `angle gR gB ≠ π`, `nashMTLGrad gR gB` is a positive
scalar multiple of `dcgdCenterDir gR gB`. -/
theorem nashMTLGrad_eq_smul_dcgdCenterDir {gR gB : E}
    (hgR : gR ≠ 0) (hgB : gB ≠ 0) (hpi : InnerProductGeometry.angle gR gB ≠ Real.pi) :
    ∃ c : ℝ, 0 < c ∧ nashMTLGrad gR gB = c • dcgdCenterDir gR gB := by
  have h1cos : 0 < 1 + Real.cos (InnerProductGeometry.angle gR gB) :=
    one_add_cos_angle_pos_of_ne_pi hpi
  have hs_pos : 0 < Real.sqrt (1 / (1 + Real.cos (InnerProductGeometry.angle gR gB))) :=
    Real.sqrt_pos.mpr (by positivity)
  have hsum_pos : 0 < ‖gR‖ + ‖gB‖ :=
    add_pos (norm_pos_iff.mpr hgR) (norm_pos_iff.mpr hgB)
  exact ⟨2 * Real.sqrt (1 / (1 + Real.cos (InnerProductGeometry.angle gR gB))) / (‖gR‖ + ‖gB‖),
    by positivity, nashMTLGrad_eq_explicit_smul_dcgdCenterDir hgR hgB⟩

end NashMTL

section NashMTLDualCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Unconditional dual cone membership of `nashMTLGrad gR gB`. -/
theorem nashMTLGrad_mem_dualCone (gR gB : E) :
    nashMTLGrad gR gB ∈ dualCone (gradRayCone gR gB) := by
  rw [nashMTLGrad_def]
  exact (dualCone (gradRayCone gR gB)).smul_mem (dcgdBisector_mem_dualCone gR gB)
    (Real.sqrt_nonneg _)

/-- For any solution `(v₁, v₂)` of `IsNashMTLWeights gR gB v₁ v₂`, the update vector
`v₁ • gR + v₂ • gB` belongs to `dualCone (gradRayCone gR gB)`. -/
theorem isNashMTLWeights_mem_dualCone {gR gB : E} {v₁ v₂ : ℝ}
    (hw : IsNashMTLWeights gR gB v₁ v₂) :
    v₁ • gR + v₂ • gB ∈ dualCone (gradRayCone gR gB) := by
  rw [nashMTLGrad_eq_of_isNashMTLWeights hw]
  exact nashMTLGrad_mem_dualCone gR gB

end NashMTLDualCone

/-! ### 4. Concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity witnesses -/

section Witnesses

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, mul_comm]

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]
  ring

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` realizing conflicting gradients
`gR = (50, 0)` and `gB = (-24, 7)` with `gR + gB ∉ dualCone (gradRayCone gR gB)`: all of
`mgdaGrad`, `pcGradDir` (`= dcgdAvgDir`), `nashMTLGrad`, and `dcgdCenterDir` are evaluated in
exact rational coordinates and belong to `dualCone (gradRayCone gR gB)`. -/
theorem unification_conflicting_witness :
    let gR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(50 : ℝ), 0]
    let gB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-24 : ℝ), 7]
    AreConflicting gR gB ∧
      gR + gB ∉ dualCone (gradRayCone gR gB) ∧
      mgdaGrad gR gB = WithLp.toLp 2 ![98 / 221, 1036 / 221] ∧
      pcGradDir gR gB = WithLp.toLp 2 ![49 / 25, 511 / 50] ∧
      pcGradDir gR gB = dcgdAvgDir gR gB ∧
      IsNashMTLWeights gR gB (1 / 10) (1 / 5) ∧
      nashMTLGrad gR gB = WithLp.toLp 2 ![1 / 5, 7 / 5] ∧
      dcgdCenterDir gR gB = WithLp.toLp 2 ![3 / 2, 21 / 2] ∧
      nashMTLGrad gR gB = (2 / 15 : ℝ) • dcgdCenterDir gR gB ∧
      mgdaGrad gR gB ∈ dualCone (gradRayCone gR gB) ∧
      pcGradDir gR gB ∈ dualCone (gradRayCone gR gB) ∧
      nashMTLGrad gR gB ∈ dualCone (gradRayCone gR gB) ∧
      dcgdCenterDir gR gB ∈ dualCone (gradRayCone gR gB) := by
  intro gR gB
  have hinner : ⟪gR, gB⟫ = -1200 := by
    rw [inner_fin2]; simp [gR, gB]; norm_num
  have hnR_sq : ‖gR‖ ^ 2 = 2500 := by
    rw [norm_sq_fin2]; simp [gR]; norm_num
  have hnB_sq : ‖gB‖ ^ 2 = 625 := by
    rw [norm_sq_fin2]; simp [gB]; norm_num
  have hnR : ‖gR‖ = 50 := by nlinarith [norm_nonneg gR]
  have hnB : ‖gB‖ = 25 := by nlinarith [norm_nonneg gB]
  have hconf : AreConflicting gR gB := by
    rw [areConflicting_iff, hinner]; norm_num
  have hnot_dual : gR + gB ∉ dualCone (gradRayCone gR gB) := by
    rw [mem_dualCone_gradRayCone_iff]
    rintro ⟨-, h2⟩
    have hcalc : ⟪gR + gB, gB⟫ = -575 := by
      rw [inner_fin2]; simp [gR, gB]; norm_num
    linarith
  let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![98 / 221, 1036 / 221]
  have hmgda : mgdaGrad gR gB = m := by
    rw [mgdaGrad_eq_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← range_fin_two, Multiobjective.mem_convexHull_range_iff_simplex]
      refine ⟨![73 / 221, 148 / 221], fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
      · rw [Fin.sum_univ_two]; norm_num
      · ext k
        rw [Fin.sum_univ_two]
        fin_cases k <;> simp [gR, gB, m] <;> norm_num
    · rw [norm_sq_fin2, inner_fin2]
      simp [gR, m]; norm_num
    · rw [norm_sq_fin2, inner_fin2]
      simp [gB, m]; norm_num
  have hinner' : ⟪gB, gR⟫ = -1200 := by rw [real_inner_comm, hinner]
  have hpc : pcGradDir gR gB = WithLp.toLp 2 ![49 / 25, 511 / 50] := by
    rw [pcGradDir_of_conflicting hconf, perpProj_add_left, perpProj_add_right,
      perpProj_eq_sub, perpProj_eq_sub]
    simp only [hinner, hinner', hnR_sq, hnB_sq]
    ext k
    fin_cases k <;> simp [gR, gB] <;> norm_num
  have hnash_w : IsNashMTLWeights gR gB (1 / 10) (1 / 5) := by
    rw [isNashMTLWeights_iff, hnR_sq, hnB_sq, hinner]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hnash : nashMTLGrad gR gB = WithLp.toLp 2 ![1 / 5, 7 / 5] := by
    rw [← nashMTLGrad_eq_of_isNashMTLWeights hnash_w]
    ext k
    fin_cases k <;> simp [gR, gB] <;> norm_num
  have hcenter : dcgdCenterDir gR gB = WithLp.toLp 2 ![3 / 2, 21 / 2] := by
    have hgR0 : gR ≠ 0 := norm_ne_zero_iff.mp (by rw [hnR]; norm_num)
    have hgB0 : gB ≠ 0 := norm_ne_zero_iff.mp (by rw [hnB]; norm_num)
    rw [dcgdCenterDir_eq_smul_dcgdBisector hgR0 hgB0, dcgdBisector_def, hnR, hnB]
    ext k
    fin_cases k <;> simp [gR, gB] <;> norm_num
  have hprop : nashMTLGrad gR gB = (2 / 15 : ℝ) • dcgdCenterDir gR gB := by
    rw [hnash, hcenter]
    ext k
    fin_cases k <;> simp <;> norm_num
  exact ⟨hconf, hnot_dual, hmgda, hpc, pcGradDir_eq_dcgdAvgDir_of_notMem_dualCone hnot_dual,
    hnash_w, hnash, hcenter, hprop, mgdaGrad_mem_dualCone gR gB, pcGradDir_mem_dualCone gR gB,
    nashMTLGrad_mem_dualCone gR gB, dcgdCenterDir_mem_dualCone gR gB⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` realizing conflicting gradients
`gR = (26, 0)` and `gB = (-24, 7)` inside the dual cone (`gR + gB ∈ dualCone (gradRayCone gR gB)`),
where `dcgdAvgDir gR gB = gR + gB` differs in direction from `pcGradDir gR gB`, while all
unification directions still lie in `dualCone (gradRayCone gR gB)`. -/
theorem unification_conflicting_inside_dualCone_witness :
    let gR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(26 : ℝ), 0]
    let gB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-24 : ℝ), 7]
    AreConflicting gR gB ∧
      gR + gB ∈ dualCone (gradRayCone gR gB) ∧
      dcgdAvgDir gR gB = WithLp.toLp 2 ![2, 7] ∧
      pcGradDir gR gB = WithLp.toLp 2 ![637 / 625, 8743 / 1250] ∧
      (∀ c : ℝ, pcGradDir gR gB ≠ c • dcgdAvgDir gR gB) ∧
      IsNashMTLWeights gR gB (5 / 26) (1 / 5) ∧
      nashMTLGrad gR gB = WithLp.toLp 2 ![1 / 5, 7 / 5] ∧
      dcgdCenterDir gR gB = WithLp.toLp 2 ![51 / 50, 357 / 50] ∧
      mgdaGrad gR gB ∈ dualCone (gradRayCone gR gB) ∧
      pcGradDir gR gB ∈ dualCone (gradRayCone gR gB) ∧
      nashMTLGrad gR gB ∈ dualCone (gradRayCone gR gB) ∧
      dcgdCenterDir gR gB ∈ dualCone (gradRayCone gR gB) := by
  intro gR gB
  have hinner : ⟪gR, gB⟫ = -624 := by
    rw [inner_fin2]; simp [gR, gB]; norm_num
  have hnR_sq : ‖gR‖ ^ 2 = 676 := by
    rw [norm_sq_fin2]; simp [gR]; norm_num
  have hnB_sq : ‖gB‖ ^ 2 = 625 := by
    rw [norm_sq_fin2]; simp [gB]; norm_num
  have hnR : ‖gR‖ = 26 := by nlinarith [norm_nonneg gR]
  have hnB : ‖gB‖ = 25 := by nlinarith [norm_nonneg gB]
  have hconf : AreConflicting gR gB := by
    rw [areConflicting_iff, hinner]; norm_num
  have hmem : gR + gB ∈ dualCone (gradRayCone gR gB) := by
    rw [mem_dualCone_gradRayCone_iff]
    constructor
    · rw [inner_fin2]; simp [gR, gB]; norm_num
    · rw [inner_fin2]; simp [gR, gB]; norm_num
  have havg : dcgdAvgDir gR gB = WithLp.toLp 2 ![2, 7] := by
    rw [dcgdAvgDir_of_mem_dualCone hmem]
    ext k
    fin_cases k <;> simp [gR, gB]
    norm_num
  have hinner' : ⟪gB, gR⟫ = -624 := by rw [real_inner_comm, hinner]
  have hpc : pcGradDir gR gB = WithLp.toLp 2 ![637 / 625, 8743 / 1250] := by
    rw [pcGradDir_of_conflicting hconf, perpProj_add_left, perpProj_add_right,
      perpProj_eq_sub, perpProj_eq_sub]
    simp only [hinner, hinner', hnR_sq, hnB_sq]
    ext k
    fin_cases k <;> simp [gR, gB] <;> norm_num
  have hnot_col : ∀ c : ℝ, pcGradDir gR gB ≠ c • dcgdAvgDir gR gB := by
    intro c hc
    rw [hpc, havg] at hc
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
    simp at h0 h1
    linarith
  have hnash_w : IsNashMTLWeights gR gB (5 / 26) (1 / 5) := by
    rw [isNashMTLWeights_iff, hnR_sq, hnB_sq, hinner]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hnash : nashMTLGrad gR gB = WithLp.toLp 2 ![1 / 5, 7 / 5] := by
    rw [← nashMTLGrad_eq_of_isNashMTLWeights hnash_w]
    ext k
    fin_cases k <;> simp [gR, gB] <;> norm_num
  have hcenter : dcgdCenterDir gR gB = WithLp.toLp 2 ![51 / 50, 357 / 50] := by
    have hgR0 : gR ≠ 0 := norm_ne_zero_iff.mp (by rw [hnR]; norm_num)
    have hgB0 : gB ≠ 0 := norm_ne_zero_iff.mp (by rw [hnB]; norm_num)
    rw [dcgdCenterDir_eq_smul_dcgdBisector hgR0 hgB0, dcgdBisector_def, hnR, hnB]
    ext k
    fin_cases k <;> simp [gR, gB] <;> norm_num
  exact ⟨hconf, hmem, havg, hpc, hnot_col, hnash_w, hnash, hcenter,
    mgdaGrad_mem_dualCone gR gB, pcGradDir_mem_dualCone gR gB,
    nashMTLGrad_mem_dualCone gR gB, dcgdCenterDir_mem_dualCone gR gB⟩

end Witnesses

end Papers.arxiv_2409_18426
