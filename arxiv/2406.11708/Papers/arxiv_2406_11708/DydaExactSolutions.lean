module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Kenji Kawaguchi, Zhongqiang
   Zhang, George Em Karniadakis, "Tackling the Curse of Dimensionality in Fractional and
   Tempered Fractional PDEs with Physics-Informed Neural Networks", arXiv:2406.11708,
   https://arxiv.org/abs/2406.11708, DOI: https://doi.org/10.1016/j.cma.2024.117448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_11708.PdeAndBenchmarks

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2406_11708.DydaOneDim
import Papers.arxiv_2406_11708.SphereMoments
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Dyda (2012) Unit-Ball Analytical Solutions and Full-Ball Fractional Laplacians

This module formalizes the Dyda (2012) unit-ball basis functions, the anisotropic exact fractional
Poisson solution (Eq. (29)), linearity of the fractional Laplacian, and exact closed-form
evaluations across the entire open unit ball `Metric.ball 0 1` (as well as the origin corollaries)
for all four rows of Table 1 and Eq. (29) from Zheyuan Hu, Kenji Kawaguchi, Zhongqiang Zhang, and
George Em Karniadakis, *Tackling the Curse of Dimensionality in Fractional and Tempered Fractional
PDEs with Physics-Informed Neural Networks* (`arXiv:2406.11708v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_11708.dydaRadial₀`, `Papers.arxiv_2406_11708.dydaRadial₀_def`,
  `Papers.arxiv_2406_11708.dydaRadial₁`, `Papers.arxiv_2406_11708.dydaLinear₀`,
  `Papers.arxiv_2406_11708.dydaLinear₁`, `Papers.arxiv_2406_11708.dydaAnisotropicExact`:
  Dyda (2012) unit-ball basis functions (Table 1, rows 1–4) and anisotropic exact solution
  (Eq. (29), line 423).
* `Papers.arxiv_2406_11708.fracLaplacian_dydaRadial₀`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaRadial₁`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaLinear₀`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaLinear₁`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaAnisotropicExact`:
  exact unit-ball evaluations of Table 1 (rows 1–4) and Eq. (29) for every
  `x ∈ Metric.ball 0 1` and `0 < α < 2`.
* `Papers.arxiv_2406_11708.fracLaplacian_dydaRadial₀_zero`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaRadial₀_zero_pos`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaRadial₀_zero_ne_neg`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaRadial₁_zero`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaRadial₁_zero_ne_neg`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaLinear₀_zero`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaLinear₁_zero`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaLinear₀_ne_neg`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaLinear₁_ne_neg`,
  `Papers.arxiv_2406_11708.fracLaplacian_dydaAnisotropicExact_zero`:
  origin corollaries and Table 1 sign-discrepancy witnesses (for rows 1–4) against Eq. (13).

## Source correspondence

`0_main_tfPINN.tex` (`arXiv:2406.11708v1`):
* Section 5.1, Eq. (29) and Table 1 (lines 421–437): `dydaRadial₀`,
  `dydaRadial₁`, `dydaLinear₀`, `dydaLinear₁`, `dydaAnisotropicExact`,
  `fracLaplacian_dydaRadial₀`, `fracLaplacian_dydaRadial₁`, `fracLaplacian_dydaLinear₀`,
  `fracLaplacian_dydaLinear₁`, and `fracLaplacian_dydaAnisotropicExact`.

## Formalization Notes

* Table 1 (lines 428–434 of `0_main_tfPINN.tex`, `arXiv:2406.11708v1`)
  lists negative right-hand sides `-2^α Γ(...)` under the column heading `(-Δ)^{α/2} u(x)` (the
  convention of Dyda (2012) for `Δ^{α/2} u = -(-Δ)^{α/2} u`), opposite in sign to the positive
  hypersingular operator `(-Δ)^{α/2} u` defined in Eq. (13) (line 276). Across the unit ball,
  `fracLaplacian_dydaRadial₀`–`fracLaplacian_dydaLinear₁` prove the exact Eq. (13) values, while
  `fracLaplacian_dydaRadial₀_zero_ne_neg`, `fracLaplacian_dydaRadial₁_zero_ne_neg`,
  `fracLaplacian_dydaLinear₀_ne_neg`, and `fracLaplacian_dydaLinear₁_ne_neg` witness the sign
  discrepancy against Table 1 rows 1–4.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_11708

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology

section DydaExactSolutions

/-! ### 1. Basis Functions, Regularity, and Boundedness -/

/-- First radial Dyda basis function `(1 - ‖x‖²)_+^{α / 2}` (Table 1, row 1). -/
def dydaRadial₀ {F : Type*} [NormedAddCommGroup F] (α : ℝ) (x : F) : ℝ :=
  (unitBallHardFactor x) ^ (α / 2)

/-- Definitional expansion of `dydaRadial₀`. -/
theorem dydaRadial₀_def {F : Type*} [NormedAddCommGroup F] (α : ℝ) (x : F) :
    dydaRadial₀ α x = (unitBallHardFactor x) ^ (α / 2) := by
  unfold dydaRadial₀; rfl

/-- Second radial Dyda basis function `(1 - ‖x‖²)_+^{1 + α / 2}` (Table 1, row 2). -/
def dydaRadial₁ {F : Type*} [NormedAddCommGroup F] (α : ℝ) (x : F) : ℝ :=
  (unitBallHardFactor x) ^ (1 + α / 2)

/-- Definitional expansion of `dydaRadial₁`. -/
theorem dydaRadial₁_def {F : Type*} [NormedAddCommGroup F] (α : ℝ) (x : F) :
    dydaRadial₁ α x = (unitBallHardFactor x) ^ (1 + α / 2) := by
  unfold dydaRadial₁; rfl

/-- First directional Dyda basis function `(1 - ‖x‖²)_+^{α / 2} x_i` (Table 1, row 3). -/
def dydaLinear₀ {d : ℕ} (α : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dydaRadial₀ α x * x i

/-- Definitional expansion of `dydaLinear₀`. -/
theorem dydaLinear₀_def {d : ℕ} (α : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    dydaLinear₀ α i x = dydaRadial₀ α x * x i := by
  unfold dydaLinear₀; rfl

/-- Second directional Dyda basis function `(1 - ‖x‖²)_+^{1 + α / 2} x_i` (Table 1, row 4). -/
def dydaLinear₁ {d : ℕ} (α : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dydaRadial₁ α x * x i

/-- Definitional expansion of `dydaLinear₁`. -/
theorem dydaLinear₁_def {d : ℕ} (α : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    dydaLinear₁ α i x = dydaRadial₁ α x * x i := by
  unfold dydaLinear₁; rfl

/-- Anisotropic exact fractional Poisson solution (Eq. (29), line 423):
`u_exact(x) = (1 - ‖x‖²)_+^{α / 2} (c₁₀ + ∑ c₁ᵢ xᵢ) + (1 - ‖x‖²)_+^{1 + α / 2} (c₂₀ + ∑ c₂ᵢ xᵢ)`. -/
def dydaAnisotropicExact {d : ℕ} (α c₁₀ : ℝ) (c₁ : Fin d → ℝ) (c₂₀ : ℝ) (c₂ : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dydaRadial₀ α x * (c₁₀ + ∑ i : Fin d, c₁ i * x i) +
    dydaRadial₁ α x * (c₂₀ + ∑ i : Fin d, c₂ i * x i)

/-- Definitional expansion of `dydaAnisotropicExact`. -/
theorem dydaAnisotropicExact_def {d : ℕ} (α c₁₀ : ℝ) (c₁ : Fin d → ℝ) (c₂₀ : ℝ) (c₂ : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dydaAnisotropicExact α c₁₀ c₁ c₂₀ c₂ x =
      dydaRadial₀ α x * (c₁₀ + ∑ i : Fin d, c₁ i * x i) +
        dydaRadial₁ α x * (c₂₀ + ∑ i : Fin d, c₂ i * x i) := by
  unfold dydaAnisotropicExact; rfl

private lemma inner_single_one_eq {d : ℕ} (i : Fin d) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪EuclideanSpace.single i (1 : ℝ), y⟫ = y i := by
  simpa using EuclideanSpace.inner_single_left i (1 : ℝ) y

private lemma norm_single_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp [PiLp.norm_single]

private lemma single_one_apply_self {d : ℕ} (i : Fin d) :
    (EuclideanSpace.single i (1 : ℝ)) i = 1 := by
  rw [← inner_single_one_eq i, real_inner_self_eq_norm_sq, norm_single_one i, one_pow]

private lemma contDiffOn_dydaRadial₀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (dydaRadial₀ (F := E) α) (Metric.ball 0 1) :=
  contDiffOn_unitBallHardFactor.rpow_const_of_ne fun _ hx ↦
    (unitBallHardFactor_pos_of_mem_ball hx).ne'

private lemma continuous_dydaRadial₀ {F : Type*} [NormedAddCommGroup F] {α : ℝ} (hα0 : 0 < α) :
    Continuous (dydaRadial₀ (F := F) α) :=
  continuous_unitBallHardFactor.rpow_const fun _ ↦ Or.inr (by linarith)

private lemma dydaRadial₀_mem_Icc {F : Type*} [NormedAddCommGroup F] {α : ℝ} (hα0 : 0 < α) (x : F) :
    dydaRadial₀ α x ∈ Icc (0 : ℝ) 1 := by
  have h := unitBallHardFactor_mem_Icc x
  rw [dydaRadial₀_def]
  exact ⟨Real.rpow_nonneg h.1 _, Real.rpow_le_one h.1 h.2 (by linarith)⟩

private lemma isBounded_range_dydaRadial₀ {F : Type*} [NormedAddCommGroup F] {α : ℝ}
    (hα0 : 0 < α) : Bornology.IsBounded (Set.range (dydaRadial₀ (F := F) α)) :=
  Metric.isBounded_of_bddAbove_of_bddBelow
    ⟨1, by rintro _ ⟨x, rfl⟩; exact (dydaRadial₀_mem_Icc hα0 x).2⟩
    ⟨0, by rintro _ ⟨x, rfl⟩; exact (dydaRadial₀_mem_Icc hα0 x).1⟩

private lemma contDiffOn_dydaRadial₁ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {α : ℝ} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (dydaRadial₁ (F := E) α) (Metric.ball 0 1) :=
  contDiffOn_unitBallHardFactor.rpow_const_of_ne fun _ hx ↦
    (unitBallHardFactor_pos_of_mem_ball hx).ne'

private lemma continuous_dydaRadial₁ {F : Type*} [NormedAddCommGroup F] {α : ℝ} (hα0 : 0 < α) :
    Continuous (dydaRadial₁ (F := F) α) :=
  continuous_unitBallHardFactor.rpow_const fun _ ↦ Or.inr (by linarith)

private lemma dydaRadial₁_mem_Icc {F : Type*} [NormedAddCommGroup F] {α : ℝ} (hα0 : 0 < α) (x : F) :
    dydaRadial₁ α x ∈ Icc (0 : ℝ) 1 := by
  have h := unitBallHardFactor_mem_Icc x
  rw [dydaRadial₁_def]
  exact ⟨Real.rpow_nonneg h.1 _, Real.rpow_le_one h.1 h.2 (by linarith)⟩

private lemma isBounded_range_dydaRadial₁ {F : Type*} [NormedAddCommGroup F] {α : ℝ}
    (hα0 : 0 < α) : Bornology.IsBounded (Set.range (dydaRadial₁ (F := F) α)) :=
  Metric.isBounded_of_bddAbove_of_bddBelow
    ⟨1, by rintro _ ⟨x, rfl⟩; exact (dydaRadial₁_mem_Icc hα0 x).2⟩
    ⟨0, by rintro _ ⟨x, rfl⟩; exact (dydaRadial₁_mem_Icc hα0 x).1⟩

private lemma contDiffOn_coord {d : ℕ} (i : Fin d) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) (Metric.ball 0 1) := by
  have h : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) =
      fun x ↦ ⟪EuclideanSpace.single i (1 : ℝ), x⟫ := by
    ext x; exact (inner_single_one_eq i x).symm
  rw [h]
  exact (ContDiff.inner (𝕜 := ℝ) contDiff_const contDiff_id).contDiffOn

private lemma contDiffOn_dydaLinear₀ {d : ℕ} {α : ℝ} (i : Fin d) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (dydaLinear₀ α i) (Metric.ball 0 1) := by
  have h : dydaLinear₀ α i = fun x ↦ dydaRadial₀ α x * x i := by
    ext x; exact dydaLinear₀_def α i x
  rw [h]
  exact contDiffOn_dydaRadial₀.mul (contDiffOn_coord i)

private lemma continuous_dydaLinear₀ {d : ℕ} {α : ℝ} (hα0 : 0 < α) (i : Fin d) :
    Continuous (dydaLinear₀ α i) := by
  have h : dydaLinear₀ α i = fun x ↦ dydaRadial₀ α x * x i := by
    ext x; exact dydaLinear₀_def α i x
  rw [h]
  exact (continuous_dydaRadial₀ hα0).mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)

private lemma dydaLinear₀_abs_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : |dydaLinear₀ α i x| ≤ 1 := by
  rw [dydaLinear₀_def, abs_mul]
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
  · have hrad := dydaRadial₀_mem_Icc hα0 x
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hxi : |x i| ≤ 1 := (PiLp.norm_apply_le x i).trans hx_lt.le
    rw [abs_of_nonneg hrad.1]
    exact (mul_le_mul hrad.2 hxi (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  · have hrad0 : dydaRadial₀ α x = 0 := by
      rw [dydaRadial₀_def, unitBallHardFactor_eq_zero_of_notMem_ball hx,
        Real.zero_rpow (by linarith)]
    simp [hrad0]

private lemma isBounded_range_dydaLinear₀ {d : ℕ} {α : ℝ} (hα0 : 0 < α) (i : Fin d) :
    Bornology.IsBounded (Set.range (dydaLinear₀ α i)) :=
  Metric.isBounded_of_bddAbove_of_bddBelow
    ⟨1, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (dydaLinear₀_abs_le_one hα0 i x)).2⟩
    ⟨-1, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (dydaLinear₀_abs_le_one hα0 i x)).1⟩

private lemma contDiffOn_dydaLinear₁ {d : ℕ} {α : ℝ} (i : Fin d) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (dydaLinear₁ α i) (Metric.ball 0 1) := by
  have h : dydaLinear₁ α i = fun x ↦ dydaRadial₁ α x * x i := by
    ext x; exact dydaLinear₁_def α i x
  rw [h]
  exact contDiffOn_dydaRadial₁.mul (contDiffOn_coord i)

private lemma continuous_dydaLinear₁ {d : ℕ} {α : ℝ} (hα0 : 0 < α) (i : Fin d) :
    Continuous (dydaLinear₁ α i) := by
  have h : dydaLinear₁ α i = fun x ↦ dydaRadial₁ α x * x i := by
    ext x; exact dydaLinear₁_def α i x
  rw [h]
  exact (continuous_dydaRadial₁ hα0).mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)

private lemma dydaLinear₁_abs_le_one {d : ℕ} {α : ℝ} (hα0 : 0 < α) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : |dydaLinear₁ α i x| ≤ 1 := by
  rw [dydaLinear₁_def, abs_mul]
  by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
  · have hrad := dydaRadial₁_mem_Icc hα0 x
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hxi : |x i| ≤ 1 := (PiLp.norm_apply_le x i).trans hx_lt.le
    rw [abs_of_nonneg hrad.1]
    exact (mul_le_mul hrad.2 hxi (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  · have hrad0 : dydaRadial₁ α x = 0 := by
      rw [dydaRadial₁_def, unitBallHardFactor_eq_zero_of_notMem_ball hx,
        Real.zero_rpow (by linarith)]
    simp [hrad0]

private lemma isBounded_range_dydaLinear₁ {d : ℕ} {α : ℝ} (hα0 : 0 < α) (i : Fin d) :
    Bornology.IsBounded (Set.range (dydaLinear₁ α i)) :=
  Metric.isBounded_of_bddAbove_of_bddBelow
    ⟨1, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (dydaLinear₁_abs_le_one hα0 i x)).2⟩
    ⟨-1, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (dydaLinear₁_abs_le_one hα0 i x)).1⟩

/-! ### 2. Linearity of `fracLaplacian` -/

/-- Scalar homogeneity of `fracLaplacian α`. -/
theorem fracLaplacian_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α c : ℝ) (u : E → ℝ) (x : E) :
    fracLaplacian α (fun y ↦ c * u y) x = c * fracLaplacian α u x := by
  rw [fracLaplacian_def, fracLaplacian_def, temperedSingularIntegral_def,
    temperedSingularIntegral_def]
  have hcongr : (fun h : E ↦ secondDiff (fun y ↦ c * u y) x h /
        (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) =
      fun h : E ↦ c * (secondDiff u x h /
        (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) := by
    ext h; simp [secondDiff_def]; ring
  rw [hcongr, integral_const_mul]; ring

/-- Additivity of `fracLaplacian α` for locally `C^2`, measurable, globally bounded functions. -/
theorem fracLaplacian_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} {u v : E → ℝ} {x : E}
    (hu_diff : ContDiffAt ℝ 2 u x) (hu_meas : AEStronglyMeasurable u volume)
    (hu_bdd : Bornology.IsBounded (Set.range u))
    (hv_diff : ContDiffAt ℝ 2 v x) (hv_meas : AEStronglyMeasurable v volume)
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hα0 : 0 < α) (hα2 : α < 2) :
    fracLaplacian α (fun y ↦ u y + v y) x =
      fracLaplacian α u x + fracLaplacian α v x := by
  have hiu := integrable_secondDiff_tempered (x := x) (lam := 0) (α := α)
    hu_diff hu_meas hu_bdd hα0 hα2 le_rfl
  have hiv := integrable_secondDiff_tempered (x := x) (lam := 0) (α := α)
    hv_diff hv_meas hv_bdd hα0 hα2 le_rfl
  rw [fracLaplacian_def, fracLaplacian_def, fracLaplacian_def,
    temperedSingularIntegral_def, temperedSingularIntegral_def, temperedSingularIntegral_def]
  have hcongr : (fun h : E ↦ secondDiff (fun y ↦ u y + v y) x h /
        (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α))) =
      fun h : E ↦
        secondDiff u x h / (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)) +
        secondDiff v x h / (Real.exp (0 * ‖h‖) * ‖h‖ ^ ((Module.finrank ℝ E : ℝ) + α)) := by
    ext h; simp [secondDiff_def]; ring
  rw [hcongr, integral_add hiu hiv]; ring

private lemma isBounded_range_const_mul {E : Type*} {c : ℝ} {u : E → ℝ}
    (hu : Bornology.IsBounded (Set.range u)) :
    Bornology.IsBounded (Set.range fun y ↦ c * u y) := by
  rcases isBounded_iff_forall_norm_le.mp hu with ⟨M, hM⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨|c| * max M 0, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((Real.norm_eq_abs _ ▸ hM (u y) ⟨y, rfl⟩).trans (le_max_left M 0)) (abs_nonneg c)

private lemma isBounded_range_add {E : Type*} {u v : E → ℝ}
    (hu : Bornology.IsBounded (Set.range u)) (hv : Bornology.IsBounded (Set.range v)) :
    Bornology.IsBounded (Set.range fun y ↦ u y + v y) := by
  rcases isBounded_iff_forall_norm_le.mp hu with ⟨Mu, hMu⟩
  rcases isBounded_iff_forall_norm_le.mp hv with ⟨Mv, hMv⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨Mu + Mv, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact (norm_add_le (u y) (v y)).trans
    (add_le_add (hMu (u y) ⟨y, rfl⟩) (hMv (v y) ⟨y, rfl⟩))

private lemma finset_sum_regularity {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] {x : E} (s : Finset ι) (f : ι → E → ℝ)
    (hf_diff : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x)
    (hf_meas : ∀ i ∈ s, AEStronglyMeasurable (f i) volume)
    (hf_bdd : ∀ i ∈ s, Bornology.IsBounded (Set.range (f i))) :
    ContDiffAt ℝ 2 (fun y ↦ ∑ i ∈ s, f i y) x ∧
      AEStronglyMeasurable (fun y ↦ ∑ i ∈ s, f i y) volume ∧
      Bornology.IsBounded (Set.range (fun y ↦ ∑ i ∈ s, f i y)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨contDiffAt_const, aestronglyMeasurable_const, ?_⟩
    simp [Bornology.isBounded_singleton]
  | insert a s ha ih =>
    have ha_diff := hf_diff a (Finset.mem_insert_self a s)
    have ha_meas := hf_meas a (Finset.mem_insert_self a s)
    have ha_bdd := hf_bdd a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi ↦ hf_diff i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf_meas i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf_bdd i (Finset.mem_insert_of_mem hi))
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) =
        fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hsum]
    exact ⟨ha_diff.add ih'.1, ha_meas.add ih'.2.1, isBounded_range_add ha_bdd ih'.2.2⟩

private lemma fracLaplacian_finset_sum {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {x : E} (s : Finset ι) (f : ι → E → ℝ)
    (hf_diff : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x)
    (hf_meas : ∀ i ∈ s, AEStronglyMeasurable (f i) volume)
    (hf_bdd : ∀ i ∈ s, Bornology.IsBounded (Set.range (f i))) :
    fracLaplacian α (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, fracLaplacian α (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_diff := hf_diff a (Finset.mem_insert_self a s)
    have ha_meas := hf_meas a (Finset.mem_insert_self a s)
    have ha_bdd := hf_bdd a (Finset.mem_insert_self a s)
    have hs_reg := finset_sum_regularity s f
      (fun i hi ↦ hf_diff i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf_meas i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf_bdd i (Finset.mem_insert_of_mem hi))
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) =
        fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hsum, fracLaplacian_add ha_diff ha_meas ha_bdd hs_reg.1 hs_reg.2.1 hs_reg.2.2 hα0 hα2,
      Finset.sum_insert ha,
      ih (fun i hi ↦ hf_diff i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_meas i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf_bdd i (Finset.mem_insert_of_mem hi))]

/-! ### 3. Polar-Sphere and 1D Rescaling Helpers -/

private lemma toSphere_real_univ_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    (volume : Measure E).toSphere.real Set.univ =
      2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  have hpos : 0 ≤ 2 * Real.pi ^ ((Module.finrank ℝ E : ℝ) / 2) /
      Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
    have hd : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
    positivity
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, ENNReal.toReal_ofReal hpos]

private lemma temperedSingularIntegral_zero_eq_uniformSphere_Ioi {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {α : ℝ} {u : E → ℝ} {x : E}
    (hα0 : 0 < α) (hα2 : α < 2) (hu_diff : ContDiffAt ℝ 2 u x)
    (hu_meas : AEStronglyMeasurable u volume) (hu_bdd : Bornology.IsBounded (Set.range u)) :
    temperedSingularIntegral 0 α u x =
      (1 / 2 : ℝ) * (volume : Measure E).toSphere.real Set.univ *
        ∫ ξ : Metric.sphere (0 : E) 1,
          (∫ r in Ioi (0 : ℝ), secondDiff u x (r • (ξ : E)) * r ^ (-(1 + α)))
          ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [temperedSingularIntegral_eq_toSphere_Ioi hα0 hα2 le_rfl hu_diff hu_meas hu_bdd]
  have htoSphere : (volume : Measure E).toSphere =
      ((volume : Measure E).toSphere Set.univ) • TauCeti.Probability.uniformSphereMeasure E := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_smul,
      ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
        (measure_ne_top _ _),
      one_smul]
  have hcongr : ∀ ξ : Metric.sphere (0 : E) 1,
      (∫ r in Ioi (0 : ℝ),
        (secondDiff u x (r • (ξ : E)) / r ^ 2) * Real.exp (-0 * r) * r ^ (1 - α)) =
      ∫ r in Ioi (0 : ℝ), secondDiff u x (r • (ξ : E)) * r ^ (-(1 + α)) := by
    intro ξ
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [neg_zero, zero_mul, Real.exp_zero, mul_one,
      ← Real.rpow_natCast r 2, Nat.cast_ofNat]
    have hpow : r ^ (1 - α) / r ^ (2 : ℝ) = r ^ (-(1 + α)) := by
      rw [← Real.rpow_sub hr]; congr 1; ring
    rw [div_mul_eq_mul_div, mul_div_assoc, hpow]
  simp_rw [hcongr]
  conv_lhs => rw [htoSphere, integral_smul_measure, smul_eq_mul]
  dsimp only [Measure.real]; ring

private lemma fracLaplacianConst_mul_half_toSphere_mul_gammaProd {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    fracLaplacianConst (Module.finrank ℝ E) α *
      ((1 / 2 : ℝ) * (volume : Measure E).toSphere.real Set.univ) *
      (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)) =
      (2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
        Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  set d := Module.finrank ℝ E
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hpi : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hΓd : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hΓ1 : Real.Gamma (1 - α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓα : Real.Gamma (α / 2 + 1) = (α / 2) * Real.Gamma (α / 2) :=
    Real.Gamma_add_one (by linarith : α / 2 ≠ 0)
  have hpow : (2 : ℝ) ^ α = 2 * (2 : ℝ) ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring]
    rw [Real.rpow_add two_pos, Real.rpow_one]
  set Gda := Real.Gamma (((d : ℝ) + α) / 2)
  have hGda : Gda = Real.Gamma ((α + (d : ℝ)) / 2) := by dsimp [Gda]; ring_nf
  rw [fracLaplacianConst_eq_fractionalKernelConst d hα0 hα2,
    MeasureTheory.fractionalKernelConst_def, toSphere_real_univ_eq]
  calc (α * (2 : ℝ) ^ (α - 1) * Gda / (Real.pi ^ ((d : ℝ) / 2) * Real.Gamma (1 - α / 2))) *
        (1 / 2 * (2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2))) *
        (Real.Gamma (α / 2) * Real.Gamma (1 - α / 2))
      = (2 * (2 : ℝ) ^ (α - 1)) * ((α / 2) * Real.Gamma (α / 2)) * Gda /
          Real.Gamma ((d : ℝ) / 2) *
          ((Real.pi ^ ((d : ℝ) / 2) / Real.pi ^ ((d : ℝ) / 2)) *
            (Real.Gamma (1 - α / 2) / Real.Gamma (1 - α / 2))) := by ring
    _ = (2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) * Real.Gamma ((α + (d : ℝ)) / 2) /
          Real.Gamma ((d : ℝ) / 2) := by
        rw [div_self hpi, div_self hΓ1, ← hpow, ← hΓα, hGda]; ring

private lemma integral_Ioi_mul_rpow_rescale {R α : ℝ} (hR : 0 < R) (F : ℝ → ℝ) :
    ∫ r in Ioi (0 : ℝ), F r * r ^ (-(1 + α)) =
      R ^ (-α) * ∫ s in Ioi (0 : ℝ), F (R * s) * s ^ (-(1 + α)) := by
  have himg : (fun s : ℝ ↦ R * s) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext r; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨s, hs, hEq⟩ ↦ hEq ▸ mul_pos hR hs,
      fun hr ↦ ⟨r / R, div_pos hr hR, mul_div_cancel₀ r hR.ne'⟩⟩
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun s : ℝ ↦ R * s) R (Ioi (0 : ℝ)) s :=
    fun s _ ↦ by simpa using ((hasDerivAt_id s).const_mul R).hasDerivWithinAt
  have hinj : InjOn (fun s : ℝ ↦ R * s) (Ioi (0 : ℝ)) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hR.ne' h
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun r : ℝ ↦ F r * r ^ (-(1 + α)))
  rw [himg] at hcov
  rw [hcov, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [abs_of_pos hR, smul_eq_mul, Real.mul_rpow hR.le hs.le]
  have hRpow : R * R ^ (-(1 + α)) = R ^ (-α) := by
    nth_rw 1 [← Real.rpow_one R]
    rw [← Real.rpow_add hR]; congr 1; ring
  calc R * (F (R * s) * (R ^ (-(1 + α)) * s ^ (-(1 + α))))
      = (R * R ^ (-(1 + α))) * (F (R * s) * s ^ (-(1 + α))) := by ring
    _ = R ^ (-α) * (F (R * s) * s ^ (-(1 + α))) := by rw [hRpow]

private lemma ray_scale_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ∈ Metric.ball (0 : E) 1) (ξ : Metric.sphere (0 : E) 1) :
    let a := ⟪x, (ξ : E)⟫
    let R := Real.sqrt (1 - ‖x‖ ^ 2 + a ^ 2)
    let t₀ := a / R
    0 < R ∧ R ^ 2 = 1 - ‖x‖ ^ 2 + a ^ 2 ∧ t₀ ∈ Ioo (-1 : ℝ) 1 ∧
      ∀ (α u : ℝ),
        dydaRadial₀ α (x + (R * u) • (ξ : E)) = R ^ α * dyda1D₀ α (t₀ + u) ∧
        dydaRadial₁ α (x + (R * u) • (ξ : E)) = R ^ (2 + α) * dyda1D₂ α (t₀ + u) := by
  intro a R t₀
  have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hR2_pos : 0 < 1 - ‖x‖ ^ 2 + a ^ 2 := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  have hRsq : R ^ 2 = 1 - ‖x‖ ^ 2 + a ^ 2 := Real.sq_sqrt hR2_pos.le
  have ht₀ : t₀ ∈ Ioo (-1 : ℝ) 1 := by
    have haR : a ^ 2 < R ^ 2 := by linarith
    have habs : |a| < R := by
      rw [← abs_of_pos hR_pos]
      exact sq_lt_sq.mp haR
    have hba := abs_lt.mp habs
    exact ⟨(lt_div_iff₀ hR_pos).mpr (by linarith), (div_lt_one hR_pos).mpr hba.2⟩
  refine ⟨hR_pos, hRsq, ht₀, fun α u ↦ ?_⟩
  have hquad : 1 - ‖x + (R * u) • (ξ : E)‖ ^ 2 = R ^ 2 * (1 - (t₀ + u) ^ 2) := by
    have hnorm : ‖x + (R * u) • (ξ : E)‖ ^ 2 = ‖x‖ ^ 2 + 2 * (R * u) * a + (R * u) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere ξ, mul_one,
        sq_abs, real_inner_smul_right]
      dsimp only [a]; ring
    have hRt : R * (t₀ + u) = a + R * u := by
      dsimp only [t₀]; rw [mul_add, mul_div_cancel₀ a hR_pos.ne']
    calc 1 - ‖x + (R * u) • (ξ : E)‖ ^ 2
        = (1 - ‖x‖ ^ 2 + a ^ 2) - (a + R * u) ^ 2 := by rw [hnorm]; ring
      _ = R ^ 2 - (R * (t₀ + u)) ^ 2 := by rw [hRsq, hRt]
      _ = R ^ 2 * (1 - (t₀ + u) ^ 2) := by ring
  have hfac : unitBallHardFactor (x + (R * u) • (ξ : E)) =
      R ^ 2 * max 0 (1 - (t₀ + u) ^ 2) := by
    rw [unitBallHardFactor_def, hquad, ← mul_zero (R ^ 2), ← mul_max_of_nonneg _ _ (sq_nonneg R),
      mul_zero]
  constructor
  · rw [dydaRadial₀_def, hfac, dyda1D₀_def, Real.mul_rpow (sq_nonneg R) (le_max_left _ _),
      ← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le, Nat.cast_two,
      show (2 : ℝ) * (α / 2) = α by ring]
  · rw [dydaRadial₁_def, hfac, dyda1D₂_def, Real.mul_rpow (sq_nonneg R) (le_max_left _ _),
      ← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le, Nat.cast_two,
      show (2 : ℝ) * (1 + α / 2) = 2 + α by ring]

private lemma integrable_poly_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : Metric.sphere (0 : E) 1 → ℝ} (hf : Continuous f) (C : ℝ)
    (hC : ∀ ξ : Metric.sphere (0 : E) 1, |f ξ| ≤ C) :
    Integrable f (TauCeti.Probability.uniformSphereMeasure E) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ξ ↦ by
    rw [Real.norm_eq_abs]; exact hC ξ)

/-! ### 4. Full Unit-Ball Evaluations (Table 1 Rows 1–4 & Eq. (29)) -/

/-- **Table 1 (row 1) exact unit-ball evaluation**: for any nontrivial
finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E`, `0 < α < 2`,
and every `x ∈ Metric.ball (0 : E) 1`,
`(-Δ)^{α / 2}((1 - ‖x‖²)_+^{α / 2})(x) = 2^α Γ(α / 2 + 1) Γ((α + d) / 2) / Γ(d / 2)`. -/
theorem fracLaplacian_dydaRadial₀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {x : E} (hx : x ∈ Metric.ball (0 : E) 1) :
    fracLaplacian α (dydaRadial₀ (F := E) α) x =
      (2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
        Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  have hu_diff : ContDiffAt ℝ 2 (dydaRadial₀ (F := E) α) x :=
    contDiffOn_dydaRadial₀.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hu_meas : AEStronglyMeasurable (dydaRadial₀ (F := E) α) volume :=
    (continuous_dydaRadial₀ hα0).aestronglyMeasurable
  have hu_bdd := isBounded_range_dydaRadial₀ (F := E) hα0
  have hray : ∀ ξ : Metric.sphere (0 : E) 1,
      (∫ r in Ioi (0 : ℝ),
        secondDiff (dydaRadial₀ (F := E) α) x (r • (ξ : E)) * r ^ (-(1 + α))) =
        Real.Gamma (α / 2) * Real.Gamma (1 - α / 2) := by
    intro ξ
    set a := ⟪x, (ξ : E)⟫
    set R := Real.sqrt (1 - ‖x‖ ^ 2 + a ^ 2)
    set t₀ := a / R
    rcases ray_scale_props hx ξ with ⟨hR_pos, _, ht₀, hval⟩
    rw [integral_Ioi_mul_rpow_rescale hR_pos]
    have hcongr : ∫ s in Ioi (0 : ℝ),
          secondDiff (dydaRadial₀ (F := E) α) x ((R * s) • (ξ : E)) * s ^ (-(1 + α)) =
        R ^ α * ∫ s in Ioi (0 : ℝ), secondDiff (dyda1D₀ α) t₀ s * s ^ (-(1 + α)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      have h0 := (hval α 0).1; simp only [mul_zero, zero_smul, add_zero] at h0
      have hp := (hval α s).1
      have hm := (hval α (-s)).1
      have hneg : x - (R * s) • (ξ : E) = x + (R * (-s)) • (ξ : E) := by
        rw [mul_neg, neg_smul, sub_eq_add_neg]
      rw [secondDiff_def, secondDiff_def, hneg, h0, hp, hm, ← sub_eq_add_neg t₀ s]
      ring
    rw [hcongr, integral_Ioi_secondDiff_dyda1D₀ hα0 hα2 ht₀, ← mul_assoc,
      ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [fracLaplacian_def,
    temperedSingularIntegral_zero_eq_uniformSphere_Ioi hα0 hα2 hu_diff hu_meas hu_bdd]
  simp_rw [hray, integral_const, smul_eq_mul, Measure.real,
    measure_univ (μ := TauCeti.Probability.uniformSphereMeasure E), ENNReal.toReal_one, one_mul]
  rw [← mul_assoc]
  exact fracLaplacianConst_mul_half_toSphere_mul_gammaProd hα0 hα2

/-- **Table 1 (row 2) exact unit-ball evaluation**: for any nontrivial
finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E`, `0 < α < 2`,
and every `x ∈ Metric.ball (0 : E) 1`,
`(-Δ)^{α / 2}((1 - ‖x‖²)_+^{1 + α / 2})(x) =
  2^α Γ(α / 2 + 2) Γ((α + d) / 2) / Γ(d / 2) * (1 - (1 + α / d) * ‖x‖²)`. -/
theorem fracLaplacian_dydaRadial₁ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) {x : E} (hx : x ∈ Metric.ball (0 : E) 1) :
    fracLaplacian α (dydaRadial₁ (F := E) α) x =
      (2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
        Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) *
        (1 - (1 + α / (Module.finrank ℝ E : ℝ)) * ‖x‖ ^ 2) := by
  set d := Module.finrank ℝ E
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hu_diff : ContDiffAt ℝ 2 (dydaRadial₁ (F := E) α) x :=
    contDiffOn_dydaRadial₁.contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hu_meas : AEStronglyMeasurable (dydaRadial₁ (F := E) α) volume :=
    (continuous_dydaRadial₁ hα0).aestronglyMeasurable
  have hu_bdd := isBounded_range_dydaRadial₁ (F := E) hα0
  set G₀ := Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)
  have hray : ∀ ξ : Metric.sphere (0 : E) 1,
      (∫ r in Ioi (0 : ℝ),
        secondDiff (dydaRadial₁ (F := E) α) x (r • (ξ : E)) * r ^ (-(1 + α))) =
        ((1 + α / 2) * G₀) * (1 - ‖x‖ ^ 2 - α * ⟪x, (ξ : E)⟫ ^ 2) := by
    intro ξ
    set a := ⟪x, (ξ : E)⟫
    set R := Real.sqrt (1 - ‖x‖ ^ 2 + a ^ 2)
    set t₀ := a / R
    rcases ray_scale_props hx ξ with ⟨hR_pos, hRsq, ht₀, hval⟩
    rw [integral_Ioi_mul_rpow_rescale hR_pos]
    have hcongr : ∫ s in Ioi (0 : ℝ),
          secondDiff (dydaRadial₁ (F := E) α) x ((R * s) • (ξ : E)) * s ^ (-(1 + α)) =
        R ^ (2 + α) * ∫ s in Ioi (0 : ℝ), secondDiff (dyda1D₂ α) t₀ s * s ^ (-(1 + α)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      have h0 := (hval α 0).2; simp only [mul_zero, zero_smul, add_zero] at h0
      have hp := (hval α s).2
      have hm := (hval α (-s)).2
      have hneg : x - (R * s) • (ξ : E) = x + (R * (-s)) • (ξ : E) := by
        rw [mul_neg, neg_smul, sub_eq_add_neg]
      rw [secondDiff_def, secondDiff_def, hneg, h0, hp, hm, ← sub_eq_add_neg t₀ s]
      ring
    rw [hcongr, integral_Ioi_secondDiff_dyda1D₂ hα0 hα2 ht₀, ← mul_assoc,
      ← Real.rpow_add hR_pos, show -α + (2 + α) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hRt : R ^ 2 * t₀ ^ 2 = a ^ 2 := by
      dsimp only [t₀]; rw [div_pow, mul_div_cancel₀ _ (sq_pos_of_pos hR_pos).ne']
    calc R ^ 2 * ((1 + α / 2) * (1 - (1 + α) * t₀ ^ 2) * G₀)
        = (1 + α / 2) * G₀ * (R ^ 2 - (1 + α) * (R ^ 2 * t₀ ^ 2)) := by ring
      _ = ((1 + α / 2) * G₀) * (1 - ‖x‖ ^ 2 - α * a ^ 2) := by rw [hRt, hRsq]; ring
  have hint_sq : Integrable (fun ξ : Metric.sphere (0 : E) 1 ↦ ⟪x, (ξ : E)⟫ ^ 2)
      (TauCeti.Probability.uniformSphereMeasure E) :=
    integrable_poly_uniformSphereMeasure
      ((continuous_const.inner continuous_subtype_val).pow 2) (‖x‖ ^ 2) fun ξ ↦ by
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        simpa [norm_eq_of_mem_sphere ξ] using abs_real_inner_le_norm x (ξ : E)
  have hint_sph :
      ∫ ξ : Metric.sphere (0 : E) 1, (1 - ‖x‖ ^ 2 - α * ⟪x, (ξ : E)⟫ ^ 2)
          ∂TauCeti.Probability.uniformSphereMeasure E =
        1 - (1 + α / (d : ℝ)) * ‖x‖ ^ 2 := by
    rw [integral_sub (integrable_const (1 - ‖x‖ ^ 2)) (hint_sq.const_mul α),
      integral_const_mul, integral_const, smul_eq_mul, Measure.real,
      measure_univ (μ := TauCeti.Probability.uniformSphereMeasure E), ENNReal.toReal_one, one_mul,
      integral_inner_sq_uniformSphereMeasure]
    dsimp only [d]; field_simp [hd.ne']; ring
  rw [fracLaplacian_def,
    temperedSingularIntegral_zero_eq_uniformSphere_Ioi hα0 hα2 hu_diff hu_meas hu_bdd]
  simp_rw [hray, integral_const_mul, hint_sph]
  have hΓα2 : Real.Gamma (α / 2 + 2) = (α / 2 + 1) * Real.Gamma (α / 2 + 1) := by
    rw [show α / 2 + 2 = (α / 2 + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hpref := fracLaplacianConst_mul_half_toSphere_mul_gammaProd (E := E) hα0 hα2
  calc fracLaplacianConst d α *
        ((1 / 2 : ℝ) * (volume : Measure E).toSphere.real Set.univ *
          ((1 + α / 2) * G₀ * (1 - (1 + α / (d : ℝ)) * ‖x‖ ^ 2)))
      = (fracLaplacianConst d α *
          ((1 / 2 : ℝ) * (volume : Measure E).toSphere.real Set.univ) * G₀) *
          (α / 2 + 1) * (1 - (1 + α / (d : ℝ)) * ‖x‖ ^ 2) := by ring
    _ = ((2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
          Real.Gamma ((α + (d : ℝ)) / 2) / Real.Gamma ((d : ℝ) / 2)) *
          (α / 2 + 1) * (1 - (1 + α / (d : ℝ)) * ‖x‖ ^ 2) := by rw [hpref]
    _ = (2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
          Real.Gamma ((α + (d : ℝ)) / 2) / Real.Gamma ((d : ℝ) / 2) *
          (1 - (1 + α / (d : ℝ)) * ‖x‖ ^ 2) := by rw [hΓα2]; ring

/-- **Table 1 (row 3) exact unit-ball evaluation**: for every positive
dimension `d ≥ 1` (`[NeZero d]`), `0 < α < 2`, coordinate `i : Fin d`, and
`x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1`,
`(-Δ)^{α / 2}((1 - ‖x‖²)_+^{α / 2} x_i)(x) =`
`2^α Γ(α / 2 + 1) Γ((α + d) / 2 + 1) / Γ(d / 2 + 1) * x_i`. -/
theorem fracLaplacian_dydaLinear₀ {d : ℕ} [NeZero d] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    fracLaplacian α (dydaLinear₀ α i) x =
      (2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
        Real.Gamma ((α + (d : ℝ)) / 2 + 1) / Real.Gamma ((d : ℝ) / 2 + 1) * x i := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hu_diff : ContDiffAt ℝ 2 (dydaLinear₀ α i) x :=
    (contDiffOn_dydaLinear₀ i).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hu_meas : AEStronglyMeasurable (dydaLinear₀ α i) volume :=
    (continuous_dydaLinear₀ hα0 i).aestronglyMeasurable
  have hu_bdd := isBounded_range_dydaLinear₀ hα0 i
  set eᵢ := EuclideanSpace.single i (1 : ℝ)
  set G₀ := Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)
  have hray : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫ r in Ioi (0 : ℝ),
        secondDiff (dydaLinear₀ α i) x (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (-(1 + α))) =
        G₀ * (x i + α * (⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ *
          ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫)) := by
    intro ξ
    set a := ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫
    set b := ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫
    set R := Real.sqrt (1 - ‖x‖ ^ 2 + a ^ 2)
    set t₀ := a / R
    set p := x i - a * b
    set q := R * b
    rcases ray_scale_props hx ξ with ⟨hR_pos, _, ht₀, hval⟩
    have hR_ne : R ≠ 0 := hR_pos.ne'
    have hxi_b : (ξ : EuclideanSpace ℝ (Fin d)) i = b := (inner_single_one_eq i _).symm
    have hpt : p + q * t₀ = x i := by
      dsimp only [p, q, t₀]; field_simp [hR_ne]; ring
    have hlin : ∀ u : ℝ,
        dydaLinear₀ α i (x + (R * u) • (ξ : EuclideanSpace ℝ (Fin d))) =
          R ^ α * (p * dyda1D₀ α (t₀ + u) + q * dyda1D₁ α (t₀ + u)) := by
      intro u
      have hcoord : (x + (R * u) • (ξ : EuclideanSpace ℝ (Fin d))) i = p + q * (t₀ + u) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hxi_b]
        calc x i + R * u * b = (p + q * t₀) + q * u := by rw [hpt]; dsimp only [q]; ring
          _ = p + q * (t₀ + u) := by ring
      rw [dydaLinear₀_def, (hval α u).1, hcoord, dyda1D₁_def]; ring
    have hsd : ∀ s : ℝ,
        secondDiff (dydaLinear₀ α i) x ((R * s) • (ξ : EuclideanSpace ℝ (Fin d))) =
          R ^ α * (p * secondDiff (dyda1D₀ α) t₀ s + q * secondDiff (dyda1D₁ α) t₀ s) := by
      intro s
      have h0 := hlin 0; simp only [mul_zero, zero_smul, add_zero] at h0
      have hp := hlin s
      have hm := hlin (-s)
      have hneg : x - (R * s) • (ξ : EuclideanSpace ℝ (Fin d)) =
          x + (R * (-s)) • (ξ : EuclideanSpace ℝ (Fin d)) := by
        rw [mul_neg, neg_smul, sub_eq_add_neg]
      rw [secondDiff_def, secondDiff_def, secondDiff_def, hneg, h0, hp, hm,
        ← sub_eq_add_neg t₀ s]
      ring
    have hi0 : IntegrableOn (fun s : ℝ ↦ secondDiff (dyda1D₀ α) t₀ s * s ^ (-(1 + α))) (Ioi 0) :=
      integrableOn_secondDiff_Ioi_real (contDiffAt_dyda1D₀ ht₀)
        (continuous_dyda1D₀ hα0).aestronglyMeasurable (isBounded_range_dyda1D₀ hα0) hα0 hα2
    have hi1 : IntegrableOn (fun s : ℝ ↦ secondDiff (dyda1D₁ α) t₀ s * s ^ (-(1 + α))) (Ioi 0) :=
      integrableOn_secondDiff_Ioi_real (contDiffAt_dyda1D₁ ht₀)
        (continuous_dyda1D₁ hα0).aestronglyMeasurable (isBounded_range_dyda1D₁ hα0) hα0 hα2
    rw [integral_Ioi_mul_rpow_rescale hR_pos]
    have hcongr : ∫ s in Ioi (0 : ℝ),
          secondDiff (dydaLinear₀ α i) x ((R * s) • (ξ : EuclideanSpace ℝ (Fin d))) *
            s ^ (-(1 + α)) =
        R ^ α * (p * (∫ s in Ioi (0 : ℝ), secondDiff (dyda1D₀ α) t₀ s * s ^ (-(1 + α))) +
          q * (∫ s in Ioi (0 : ℝ), secondDiff (dyda1D₁ α) t₀ s * s ^ (-(1 + α)))) := by
      rw [← integral_const_mul p, ← integral_const_mul q,
        ← integral_add (hi0.const_mul p) (hi1.const_mul q), ← integral_const_mul (R ^ α)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [hsd s]; ring
    rw [hcongr, integral_Ioi_secondDiff_dyda1D₀ hα0 hα2 ht₀,
      integral_Ioi_secondDiff_dyda1D₁ hα0 hα2 ht₀, ← mul_assoc, ← Real.rpow_add hR_pos,
      neg_add_cancel, Real.rpow_zero, one_mul]
    have hqt : q * ((α + 1) * t₀) = (α + 1) * (a * b) := by
      dsimp only [q, t₀]; field_simp [hR_ne]
    calc p * G₀ + q * ((α + 1) * t₀ * G₀)
        = (p + q * ((α + 1) * t₀)) * G₀ := by ring
      _ = G₀ * (x i + α * (a * b)) := by rw [hqt]; dsimp only [p]; ring
  have heᵢ_norm : ‖eᵢ‖ = 1 := norm_single_one i
  have hint_prod : Integrable
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ * ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    integrable_poly_uniformSphereMeasure
      ((continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val))
      (‖x‖ * 1) fun ξ ↦ by
        rw [abs_mul]
        have h1 : |⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫| ≤ ‖x‖ := by
          simpa [norm_eq_of_mem_sphere ξ] using abs_real_inner_le_norm x (ξ : _)
        have h2 : |⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫| ≤ 1 := by
          simpa [norm_eq_of_mem_sphere ξ, heᵢ_norm] using abs_real_inner_le_norm eᵢ (ξ : _)
        exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have hint_sph :
      ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (x i + α * (⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ *
            ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
        ((α + (d : ℝ)) / (d : ℝ)) * x i := by
    rw [integral_add (integrable_const (x i)) (hint_prod.const_mul α),
      integral_const_mul, integral_const, smul_eq_mul, Measure.real,
      measure_univ (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
      ENNReal.toReal_one, one_mul, integral_inner_mul_inner_uniformSphereMeasure, hfin,
      real_inner_comm eᵢ x]
    dsimp only [eᵢ]
    rw [inner_single_one_eq]
    field_simp [hd.ne']; ring
  rw [fracLaplacian_def,
    temperedSingularIntegral_zero_eq_uniformSphere_Ioi hα0 hα2 hu_diff hu_meas hu_bdd]
  simp_rw [hray, integral_const_mul, hint_sph]
  have hpref := fracLaplacianConst_mul_half_toSphere_mul_gammaProd
    (E := EuclideanSpace ℝ (Fin d)) hα0 hα2
  rw [hfin] at hpref ⊢
  have hΓαd : Real.Gamma ((α + (d : ℝ)) / 2 + 1) =
      ((α + (d : ℝ)) / 2) * Real.Gamma ((α + (d : ℝ)) / 2) :=
    Real.Gamma_add_one (by linarith)
  have hΓd1 : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by linarith)
  have hΓd1_ne : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓd_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  calc fracLaplacianConst d α *
        ((1 / 2 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ *
          (G₀ * (((α + (d : ℝ)) / (d : ℝ)) * x i)))
      = (fracLaplacianConst d α *
          ((1 / 2 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ) *
          G₀) * (((α + (d : ℝ)) / (d : ℝ)) * x i) := by ring
    _ = ((2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
          Real.Gamma ((α + (d : ℝ)) / 2) / Real.Gamma ((d : ℝ) / 2)) *
          (((α + (d : ℝ)) / (d : ℝ)) * x i) := by rw [hpref]
    _ = (2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
          Real.Gamma ((α + (d : ℝ)) / 2 + 1) / Real.Gamma ((d : ℝ) / 2 + 1) * x i := by
        rw [hΓαd, hΓd1]
        field_simp [hd.ne', hΓd_ne, hΓd1_ne]

/-- **Table 1 (row 4) exact unit-ball evaluation**: for every positive
dimension `d ≥ 1` (`[NeZero d]`), `0 < α < 2`, coordinate `i : Fin d`, and
`x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1`,
`(-Δ)^{α / 2}((1 - ‖x‖²)_+^{1 + α / 2} x_i)(x) =
  2^α Γ(α / 2 + 2) Γ((α + d) / 2 + 1) / Γ(d / 2 + 1) * (1 - (1 + α / (d + 2)) * ‖x‖²) * x_i`. -/
theorem fracLaplacian_dydaLinear₁ {d : ℕ} [NeZero d] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (i : Fin d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    fracLaplacian α (dydaLinear₁ α i) x =
      (2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
        Real.Gamma ((α + (d : ℝ)) / 2 + 1) / Real.Gamma ((d : ℝ) / 2 + 1) *
        (1 - (1 + α / ((d : ℝ) + 2)) * ‖x‖ ^ 2) * x i := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hu_diff : ContDiffAt ℝ 2 (dydaLinear₁ α i) x :=
    (contDiffOn_dydaLinear₁ i).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
  have hu_meas : AEStronglyMeasurable (dydaLinear₁ α i) volume :=
    (continuous_dydaLinear₁ hα0 i).aestronglyMeasurable
  have hu_bdd := isBounded_range_dydaLinear₁ hα0 i
  set eᵢ := EuclideanSpace.single i (1 : ℝ)
  set G₀ := Real.Gamma (α / 2) * Real.Gamma (1 - α / 2)
  have hray : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫ r in Ioi (0 : ℝ),
        secondDiff (dydaLinear₁ α i) x (r • (ξ : EuclideanSpace ℝ (Fin d))) * r ^ (-(1 + α))) =
        ((1 + α / 2) * G₀) *
          (x i * (1 - ‖x‖ ^ 2) - α * x i * ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 2 +
            α * (1 - ‖x‖ ^ 2) * (⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ *
              ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫) +
            (α * (2 - α) / 3) * (⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 3 *
              ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫)) := by
    intro ξ
    set a := ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫
    set b := ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫
    set R := Real.sqrt (1 - ‖x‖ ^ 2 + a ^ 2)
    set t₀ := a / R
    set p := x i - a * b
    set q := R * b
    rcases ray_scale_props hx ξ with ⟨hR_pos, hRsq, ht₀, hval⟩
    have hR_ne : R ≠ 0 := hR_pos.ne'
    have hxi_b : (ξ : EuclideanSpace ℝ (Fin d)) i = b := (inner_single_one_eq i _).symm
    have hpt : p + q * t₀ = x i := by
      dsimp only [p, q, t₀]; field_simp [hR_ne]; ring
    have hlin : ∀ u : ℝ,
        dydaLinear₁ α i (x + (R * u) • (ξ : EuclideanSpace ℝ (Fin d))) =
          R ^ (2 + α) * (p * dyda1D₂ α (t₀ + u) + q * dyda1D₃ α (t₀ + u)) := by
      intro u
      have hcoord : (x + (R * u) • (ξ : EuclideanSpace ℝ (Fin d))) i = p + q * (t₀ + u) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hxi_b]
        calc x i + R * u * b = (p + q * t₀) + q * u := by rw [hpt]; dsimp only [q]; ring
          _ = p + q * (t₀ + u) := by ring
      rw [dydaLinear₁_def, (hval α u).2, hcoord, dyda1D₃_def]; ring
    have hsd : ∀ s : ℝ,
        secondDiff (dydaLinear₁ α i) x ((R * s) • (ξ : EuclideanSpace ℝ (Fin d))) =
          R ^ (2 + α) * (p * secondDiff (dyda1D₂ α) t₀ s + q * secondDiff (dyda1D₃ α) t₀ s) := by
      intro s
      have h0 := hlin 0; simp only [mul_zero, zero_smul, add_zero] at h0
      have hp := hlin s
      have hm := hlin (-s)
      have hneg : x - (R * s) • (ξ : EuclideanSpace ℝ (Fin d)) =
          x + (R * (-s)) • (ξ : EuclideanSpace ℝ (Fin d)) := by
        rw [mul_neg, neg_smul, sub_eq_add_neg]
      rw [secondDiff_def, secondDiff_def, secondDiff_def, hneg, h0, hp, hm,
        ← sub_eq_add_neg t₀ s]
      ring
    have hi2 : IntegrableOn (fun s : ℝ ↦ secondDiff (dyda1D₂ α) t₀ s * s ^ (-(1 + α))) (Ioi 0) :=
      integrableOn_secondDiff_Ioi_real (contDiffAt_dyda1D₂ ht₀)
        (continuous_dyda1D₂ hα0).aestronglyMeasurable (isBounded_range_dyda1D₂ hα0) hα0 hα2
    have hi3 : IntegrableOn (fun s : ℝ ↦ secondDiff (dyda1D₃ α) t₀ s * s ^ (-(1 + α))) (Ioi 0) :=
      integrableOn_secondDiff_Ioi_real (contDiffAt_dyda1D₃ ht₀)
        (continuous_dyda1D₃ hα0).aestronglyMeasurable (isBounded_range_dyda1D₃ hα0) hα0 hα2
    rw [integral_Ioi_mul_rpow_rescale hR_pos]
    have hcongr : ∫ s in Ioi (0 : ℝ),
          secondDiff (dydaLinear₁ α i) x ((R * s) • (ξ : EuclideanSpace ℝ (Fin d))) *
            s ^ (-(1 + α)) =
        R ^ (2 + α) * (p * (∫ s in Ioi (0 : ℝ), secondDiff (dyda1D₂ α) t₀ s * s ^ (-(1 + α))) +
          q * (∫ s in Ioi (0 : ℝ), secondDiff (dyda1D₃ α) t₀ s * s ^ (-(1 + α)))) := by
      rw [← integral_const_mul p, ← integral_const_mul q,
        ← integral_add (hi2.const_mul p) (hi3.const_mul q), ← integral_const_mul (R ^ (2 + α))]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [hsd s]; ring
    rw [hcongr, integral_Ioi_secondDiff_dyda1D₂ hα0 hα2 ht₀,
      integral_Ioi_secondDiff_dyda1D₃ hα0 hα2 ht₀, ← mul_assoc, ← Real.rpow_add hR_pos,
      show -α + (2 + α) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hRt : R ^ 2 * t₀ ^ 2 = a ^ 2 := by
      dsimp only [t₀]; field_simp [hR_ne]
    have hqRt : R ^ 2 * (q * t₀) = R ^ 2 * (a * b) := by
      dsimp only [q, t₀]; field_simp [hR_ne]
    have hqRt3 : R ^ 2 * (q * t₀ ^ 3) = a ^ 3 * b := by
      dsimp only [q, t₀]; field_simp [hR_ne]
    calc R ^ 2 * (p * ((1 + α / 2) * (1 - (1 + α) * t₀ ^ 2) * G₀) +
          q * ((α + 1) * (1 + α / 2) * t₀ * (1 - (1 + α / 3) * t₀ ^ 2) * G₀))
        = (1 + α / 2) * G₀ *
            (p * (R ^ 2 - (1 + α) * (R ^ 2 * t₀ ^ 2)) +
              (α + 1) * (R ^ 2 * (q * t₀)) - (α + 1) * (1 + α / 3) * (R ^ 2 * (q * t₀ ^ 3))) := by
            ring
      _ = (1 + α / 2) * G₀ *
            (p * (1 - ‖x‖ ^ 2 - α * a ^ 2) +
              (α + 1) * (1 - ‖x‖ ^ 2 + a ^ 2) * (a * b) -
              (α + 1) * (1 + α / 3) * (a ^ 3 * b)) := by
            rw [hRt, hqRt, hqRt3, hRsq]; ring
      _ = ((1 + α / 2) * G₀) *
            (x i * (1 - ‖x‖ ^ 2) - α * x i * a ^ 2 + α * (1 - ‖x‖ ^ 2) * (a * b) +
              α * (2 - α) / 3 * (a ^ 3 * b)) := by
            dsimp only [p]; ring
  have heᵢ_norm : ‖eᵢ‖ = 1 := norm_single_one i
  have hint_a2 : Integrable
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 2)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    integrable_poly_uniformSphereMeasure
      ((continuous_const.inner continuous_subtype_val).pow 2) (‖x‖ ^ 2) fun ξ ↦ by
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        simpa [norm_eq_of_mem_sphere ξ] using abs_real_inner_le_norm x (ξ : _)
  have hint_ab : Integrable
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ * ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    integrable_poly_uniformSphereMeasure
      ((continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val))
      (‖x‖ * 1) fun ξ ↦ by
        rw [abs_mul]
        have h1 : |⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫| ≤ ‖x‖ := by
          simpa [norm_eq_of_mem_sphere ξ] using abs_real_inner_le_norm x (ξ : _)
        have h2 : |⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫| ≤ 1 := by
          simpa [norm_eq_of_mem_sphere ξ, heᵢ_norm] using abs_real_inner_le_norm eᵢ (ξ : _)
        exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have hint_a3b : Integrable
      (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 3 * ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
    integrable_poly_uniformSphereMeasure
      (((continuous_const.inner continuous_subtype_val).pow 3).mul
        (continuous_const.inner continuous_subtype_val))
      (‖x‖ ^ 3 * 1) fun ξ ↦ by
        rw [abs_mul, abs_pow]
        have h1 : |⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫| ^ 3 ≤ ‖x‖ ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _)
            (by simpa [norm_eq_of_mem_sphere ξ] using abs_real_inner_le_norm x (ξ : _)) 3
        have h2 : |⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫| ≤ 1 := by
          simpa [norm_eq_of_mem_sphere ξ, heᵢ_norm] using abs_real_inner_le_norm eᵢ (ξ : _)
        exact mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg (norm_nonneg _) 3)
  have hint_sph :
      ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (x i * (1 - ‖x‖ ^ 2) - α * x i * ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 2 +
            α * (1 - ‖x‖ ^ 2) * (⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ *
              ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫) +
            (α * (2 - α) / 3) * (⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 3 *
              ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
        ((α + (d : ℝ)) / (d : ℝ)) * (1 - (1 + α / ((d : ℝ) + 2)) * ‖x‖ ^ 2) * x i := by
    have hsub0 : Integrable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          x i * (1 - ‖x‖ ^ 2) - α * x i * ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 2)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      (integrable_const (x i * (1 - ‖x‖ ^ 2))).sub (hint_a2.const_mul (α * x i))
    have hadd1 : Integrable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          x i * (1 - ‖x‖ ^ 2) - α * x i * ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 2 +
            α * (1 - ‖x‖ ^ 2) * (⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ *
              ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
      hsub0.add (hint_ab.const_mul (α * (1 - ‖x‖ ^ 2)))
    have hsplit1 :
        ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (x i * (1 - ‖x‖ ^ 2) - α * x i * ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 2 +
              α * (1 - ‖x‖ ^ 2) * (⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ *
                ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫) +
              (α * (2 - α) / 3) * (⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 3 *
                ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫))
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
          (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (x i * (1 - ‖x‖ ^ 2) - α * x i * ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 2 +
              α * (1 - ‖x‖ ^ 2) * (⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ *
                ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫))
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) +
          ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (α * (2 - α) / 3) * (⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 3 *
              ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
      integral_add hadd1 (hint_a3b.const_mul (α * (2 - α) / 3))
    have hsplit2 :
        ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (x i * (1 - ‖x‖ ^ 2) - α * x i * ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 2 +
              α * (1 - ‖x‖ ^ 2) * (⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ *
                ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫))
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
          (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (x i * (1 - ‖x‖ ^ 2) - α * x i * ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 2)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) +
          ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            α * (1 - ‖x‖ ^ 2) * (⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ *
              ⟪eᵢ, (ξ : EuclideanSpace ℝ (Fin d))⟫)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
      integral_add hsub0 (hint_ab.const_mul (α * (1 - ‖x‖ ^ 2)))
    have hsplit3 :
        ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (x i * (1 - ‖x‖ ^ 2) - α * x i * ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 2)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
          (∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, x i * (1 - ‖x‖ ^ 2)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) -
          ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
            (α * x i) * ⟪x, (ξ : EuclideanSpace ℝ (Fin d))⟫ ^ 2
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
      simpa only [mul_assoc] using
        integral_sub (integrable_const (x i * (1 - ‖x‖ ^ 2))) (hint_a2.const_mul (α * x i))
    rw [hsplit1, hsplit2, hsplit3, integral_const]
    simp_rw [integral_const_mul]
    rw [smul_eq_mul, Measure.real,
      measure_univ (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))),
      ENNReal.toReal_one, one_mul,
      integral_inner_sq_uniformSphereMeasure,
      integral_inner_mul_inner_uniformSphereMeasure,
      integral_inner_cube_mul_inner_uniformSphereMeasure,
      hfin, real_inner_comm eᵢ x]
    dsimp only [eᵢ]
    rw [inner_single_one_eq]
    field_simp [hd.ne', hd2.ne']; ring
  rw [fracLaplacian_def,
    temperedSingularIntegral_zero_eq_uniformSphere_Ioi hα0 hα2 hu_diff hu_meas hu_bdd]
  simp_rw [hray, integral_const_mul, hint_sph]
  have hpref := fracLaplacianConst_mul_half_toSphere_mul_gammaProd
    (E := EuclideanSpace ℝ (Fin d)) hα0 hα2
  rw [hfin] at hpref ⊢
  have hΓα2 : Real.Gamma (α / 2 + 2) = (α / 2 + 1) * Real.Gamma (α / 2 + 1) := by
    rw [show α / 2 + 2 = (α / 2 + 1) + 1 by ring, Real.Gamma_add_one (by linarith)]
  have hΓαd : Real.Gamma ((α + (d : ℝ)) / 2 + 1) =
      ((α + (d : ℝ)) / 2) * Real.Gamma ((α + (d : ℝ)) / 2) :=
    Real.Gamma_add_one (by linarith)
  have hΓd1 : Real.Gamma ((d : ℝ) / 2 + 1) = ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) :=
    Real.Gamma_add_one (by linarith)
  have hΓd1_ne : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓd_ne : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  calc fracLaplacianConst d α *
        ((1 / 2 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ *
          ((1 + α / 2) * G₀ *
            ((α + (d : ℝ)) / (d : ℝ) * (1 - (1 + α / ((d : ℝ) + 2)) * ‖x‖ ^ 2) * x i)))
      = (fracLaplacianConst d α *
          ((1 / 2 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real Set.univ) *
          G₀) * (α / 2 + 1) * ((α + (d : ℝ)) / (d : ℝ)) *
          (1 - (1 + α / ((d : ℝ) + 2)) * ‖x‖ ^ 2) * x i := by ring
    _ = ((2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
          Real.Gamma ((α + (d : ℝ)) / 2) / Real.Gamma ((d : ℝ) / 2)) *
          (α / 2 + 1) * ((α + (d : ℝ)) / (d : ℝ)) *
          (1 - (1 + α / ((d : ℝ) + 2)) * ‖x‖ ^ 2) * x i := by rw [hpref]
    _ = (2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
          Real.Gamma ((α + (d : ℝ)) / 2 + 1) / Real.Gamma ((d : ℝ) / 2 + 1) *
          (1 - (1 + α / ((d : ℝ) + 2)) * ‖x‖ ^ 2) * x i := by
        rw [hΓα2, hΓαd, hΓd1]
        field_simp [hd.ne', hΓd_ne, hΓd1_ne]

/-- **Eq. (29) (line 423) exact unit-ball evaluation**: for every positive
dimension `d ≥ 1` (`[NeZero d]`), `0 < α < 2`, coefficients `c₁₀, c₂₀ : ℝ`, `c₁, c₂ : Fin d → ℝ`,
and every `x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1`,
`(-Δ)^{α / 2} u_exact(x)` equals the explicit linear combination of the four Table 1 rows. -/
theorem fracLaplacian_dydaAnisotropicExact {d : ℕ} [NeZero d] {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (c₁₀ : ℝ) (c₁ : Fin d → ℝ) (c₂₀ : ℝ) (c₂ : Fin d → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    fracLaplacian α (dydaAnisotropicExact α c₁₀ c₁ c₂₀ c₂) x =
      c₁₀ * ((2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
        Real.Gamma ((α + (d : ℝ)) / 2) / Real.Gamma ((d : ℝ) / 2)) +
      (∑ i : Fin d, c₁ i * ((2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
        Real.Gamma ((α + (d : ℝ)) / 2 + 1) / Real.Gamma ((d : ℝ) / 2 + 1) * x i)) +
      c₂₀ * ((2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
        Real.Gamma ((α + (d : ℝ)) / 2) / Real.Gamma ((d : ℝ) / 2) *
        (1 - (1 + α / (d : ℝ)) * ‖x‖ ^ 2)) +
      (∑ i : Fin d, c₂ i * ((2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
        Real.Gamma ((α + (d : ℝ)) / 2 + 1) / Real.Gamma ((d : ℝ) / 2 + 1) *
        (1 - (1 + α / ((d : ℝ) + 2)) * ‖x‖ ^ 2) * x i)) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hdecomp : dydaAnisotropicExact α c₁₀ c₁ c₂₀ c₂ =
      fun y ↦ ((fun z ↦ c₁₀ * dydaRadial₀ α z) y +
          (∑ i : Fin d, c₁ i * dydaLinear₀ α i y)) +
        ((fun z ↦ c₂₀ * dydaRadial₁ α z) y +
          (∑ i : Fin d, c₂ i * dydaLinear₁ α i y)) := by
    ext y
    simp only [dydaAnisotropicExact, dydaLinear₀, dydaLinear₁, mul_add, Finset.mul_sum]
    simp_rw [mul_left_comm (dydaRadial₀ α y), mul_left_comm (dydaRadial₁ α y)]
    ring
  have hmem : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∈ 𝓝 x :=
    Metric.isOpen_ball.mem_nhds hx
  have hr0_diff : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ c₁₀ * dydaRadial₀ α y) x :=
    (contDiffOn_dydaRadial₀.contDiffAt hmem).const_smul c₁₀
  have hr0_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ c₁₀ * dydaRadial₀ α y) volume :=
    ((continuous_dydaRadial₀ hα0).const_smul c₁₀).aestronglyMeasurable
  have hr0_bdd := isBounded_range_const_mul (c := c₁₀)
    (isBounded_range_dydaRadial₀ (F := EuclideanSpace ℝ (Fin d)) hα0)
  have hr1_diff : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ c₂₀ * dydaRadial₁ α y) x :=
    (contDiffOn_dydaRadial₁.contDiffAt hmem).const_smul c₂₀
  have hr1_meas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ c₂₀ * dydaRadial₁ α y) volume :=
    ((continuous_dydaRadial₁ hα0).const_smul c₂₀).aestronglyMeasurable
  have hr1_bdd := isBounded_range_const_mul (c := c₂₀)
    (isBounded_range_dydaRadial₁ (F := EuclideanSpace ℝ (Fin d)) hα0)
  have hs1 := finset_sum_regularity (x := x) Finset.univ
    (fun i y ↦ c₁ i * dydaLinear₀ α i y)
    (fun i _ ↦ ((contDiffOn_dydaLinear₀ i).contDiffAt hmem).const_smul (c₁ i))
    (fun i _ ↦ ((continuous_dydaLinear₀ hα0 i).const_smul (c₁ i)).aestronglyMeasurable)
    (fun i _ ↦ isBounded_range_const_mul (isBounded_range_dydaLinear₀ hα0 i))
  have hs2 := finset_sum_regularity (x := x) Finset.univ
    (fun i y ↦ c₂ i * dydaLinear₁ α i y)
    (fun i _ ↦ ((contDiffOn_dydaLinear₁ i).contDiffAt hmem).const_smul (c₂ i))
    (fun i _ ↦ ((continuous_dydaLinear₁ hα0 i).const_smul (c₂ i)).aestronglyMeasurable)
    (fun i _ ↦ isBounded_range_const_mul (isBounded_range_dydaLinear₁ hα0 i))
  rw [hdecomp,
    fracLaplacian_add (hr0_diff.add hs1.1) (hr0_meas.add hs1.2.1)
      (isBounded_range_add hr0_bdd hs1.2.2)
      (hr1_diff.add hs2.1) (hr1_meas.add hs2.2.1)
      (isBounded_range_add hr1_bdd hs2.2.2) hα0 hα2,
    fracLaplacian_add hr0_diff hr0_meas hr0_bdd hs1.1 hs1.2.1 hs1.2.2 hα0 hα2,
    fracLaplacian_add hr1_diff hr1_meas hr1_bdd hs2.1 hs2.2.1 hs2.2.2 hα0 hα2,
    fracLaplacian_const_mul, fracLaplacian_const_mul,
    fracLaplacian_dydaRadial₀ hα0 hα2 hx, fracLaplacian_dydaRadial₁ hα0 hα2 hx, hfin,
    fracLaplacian_finset_sum hα0 hα2 Finset.univ (fun i y ↦ c₁ i * dydaLinear₀ α i y)
      (fun i _ ↦ ((contDiffOn_dydaLinear₀ i).contDiffAt hmem).const_smul (c₁ i))
      (fun i _ ↦ ((continuous_dydaLinear₀ hα0 i).const_smul (c₁ i)).aestronglyMeasurable)
      (fun i _ ↦ isBounded_range_const_mul (isBounded_range_dydaLinear₀ hα0 i)),
    fracLaplacian_finset_sum hα0 hα2 Finset.univ (fun i y ↦ c₂ i * dydaLinear₁ α i y)
      (fun i _ ↦ ((contDiffOn_dydaLinear₁ i).contDiffAt hmem).const_smul (c₂ i))
      (fun i _ ↦ ((continuous_dydaLinear₁ hα0 i).const_smul (c₂ i)).aestronglyMeasurable)
      (fun i _ ↦ isBounded_range_const_mul (isBounded_range_dydaLinear₁ hα0 i))]
  have hsum1 :
      (∑ i : Fin d, fracLaplacian α (fun y ↦ c₁ i * dydaLinear₀ α i y) x) =
        ∑ i : Fin d, c₁ i * ((2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
          Real.Gamma ((α + (d : ℝ)) / 2 + 1) / Real.Gamma ((d : ℝ) / 2 + 1) * x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fracLaplacian_const_mul, fracLaplacian_dydaLinear₀ hα0 hα2 i hx]
  have hsum2 :
      (∑ i : Fin d, fracLaplacian α (fun y ↦ c₂ i * dydaLinear₁ α i y) x) =
        ∑ i : Fin d, c₂ i * ((2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
          Real.Gamma ((α + (d : ℝ)) / 2 + 1) / Real.Gamma ((d : ℝ) / 2 + 1) *
          (1 - (1 + α / ((d : ℝ) + 2)) * ‖x‖ ^ 2) * x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fracLaplacian_const_mul, fracLaplacian_dydaLinear₁ hα0 hα2 i hx]
  rw [hsum1, hsum2]; ring

/-! ### 5. Origin Corollaries and Table 1 Sign-Discrepancy Witnesses -/

/-- **Table 1 (row 1) exact origin evaluation**: for any nontrivial
finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E` and
`0 < α < 2`,
`(-Δ)^{α / 2}((1 - ‖x‖²)_+^{α / 2})(0) = 2^α Γ(α / 2 + 1) Γ((α + d) / 2) / Γ(d / 2)`. -/
theorem fracLaplacian_dydaRadial₀_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    fracLaplacian α (dydaRadial₀ (F := E) α) 0 =
      (2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
        Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) :=
  fracLaplacian_dydaRadial₀ hα0 hα2 (Metric.mem_ball_self zero_lt_one)

/-- Strict positivity of `(-Δ)^{α / 2}((1 - ‖x‖²)_+^{α / 2})(0)` for `[Nontrivial E]` and
`0 < α < 2`. -/
theorem fracLaplacian_dydaRadial₀_zero_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    0 < fracLaplacian α (dydaRadial₀ (F := E) α) 0 := by
  rw [fracLaplacian_dydaRadial₀_zero hα0 hα2]
  have hd : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h1 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < Real.Gamma (α / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Sign discrepancy in Table 1 (row 1, line 430): under the positive-definite
convention of Eq. (13), `fracLaplacian α (dydaRadial₀ α) 0 > 0`, whereas Table 1 row 1 writes
`-2^α Γ(α / 2 + 1) Γ((α + d) / 2) Γ(d / 2)^{-1} < 0`. -/
theorem fracLaplacian_dydaRadial₀_zero_ne_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    fracLaplacian α (dydaRadial₀ (F := E) α) 0 ≠
      -((2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
        Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) := by
  have hpos := fracLaplacian_dydaRadial₀_zero_pos (E := E) hα0 hα2
  rw [fracLaplacian_dydaRadial₀_zero hα0 hα2] at hpos ⊢
  linarith

private lemma fracLaplacian_eq_zero_of_odd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : ℝ) {u : E → ℝ} (hu0 : u 0 = 0) (hu_odd : ∀ h : E, u (-h) = -u h) :
    fracLaplacian α u 0 = 0 := by
  rw [fracLaplacian_def, temperedSingularIntegral_def]
  have hsd : ∀ h : E, secondDiff u 0 h = 0 := fun h ↦ by
    rw [secondDiff_def, zero_sub, zero_add, hu0, hu_odd]; ring
  simp [hsd]

/-- **Table 1 (row 3) exact origin evaluation**: for every coordinate
`i : Fin d`, `(-Δ)^{α / 2}((1 - ‖x‖²)_+^{α / 2} x_i)(0) = 0`. -/
theorem fracLaplacian_dydaLinear₀_zero {d : ℕ} (α : ℝ) (i : Fin d) :
    fracLaplacian α (dydaLinear₀ α i) 0 = 0 :=
  fracLaplacian_eq_zero_of_odd α (by simp [dydaLinear₀])
    (fun h ↦ by simp [dydaLinear₀, dydaRadial₀, unitBallHardFactor_def, mul_neg])

/-- **Table 1 (row 4) exact origin evaluation**: for every coordinate
`i : Fin d`, `(-Δ)^{α / 2}((1 - ‖x‖²)_+^{1 + α / 2} x_i)(0) = 0`. -/
theorem fracLaplacian_dydaLinear₁_zero {d : ℕ} (α : ℝ) (i : Fin d) :
    fracLaplacian α (dydaLinear₁ α i) 0 = 0 :=
  fracLaplacian_eq_zero_of_odd α (by simp [dydaLinear₁])
    (fun h ↦ by simp [dydaLinear₁, dydaRadial₁, unitBallHardFactor_def, mul_neg])

/-- **Table 1 (row 2) exact origin evaluation**: for any nontrivial
finite-dimensional real inner product space `E` of dimension `d = Module.finrank ℝ E` and
`0 < α < 2`,
`(-Δ)^{α / 2}((1 - ‖x‖²)_+^{1 + α / 2})(0) = 2^α Γ(α / 2 + 2) Γ((α + d) / 2) / Γ(d / 2)`. -/
theorem fracLaplacian_dydaRadial₁_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    fracLaplacian α (dydaRadial₁ (F := E) α) 0 =
      (2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
        Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by
  simpa using fracLaplacian_dydaRadial₁ (E := E) hα0 hα2 (Metric.mem_ball_self zero_lt_one)

/-- Sign discrepancy in Table 1 (row 2, line 431) at `x = 0`: under Eq. (13),
`fracLaplacian α (dydaRadial₁ α) 0 > 0`, whereas Table 1 row 2 writes its negation. -/
theorem fracLaplacian_dydaRadial₁_zero_ne_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    fracLaplacian α (dydaRadial₁ (F := E) α) 0 ≠
      -((2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
        Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) /
          Real.Gamma ((Module.finrank ℝ E : ℝ) / 2)) := by
  have hd : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h1 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < Real.Gamma (α / 2 + 2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  rw [fracLaplacian_dydaRadial₁_zero hα0 hα2]
  have hpos : 0 < (2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
      Real.Gamma ((α + (Module.finrank ℝ E : ℝ)) / 2) /
        Real.Gamma ((Module.finrank ℝ E : ℝ) / 2) := by positivity
  linarith

/-- Sign discrepancy in Table 1 (row 3, line 432) off the origin: at the
interior point `x = (1 / 2) • e_i ∈ Metric.ball 0 1`, `fracLaplacian α (dydaLinear₀ α i) x > 0`,
whereas Table 1 row 3 writes its negation. -/
theorem fracLaplacian_dydaLinear₀_ne_neg {d : ℕ} [NeZero d] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (i : Fin d) :
    let x : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • EuclideanSpace.single i 1
    fracLaplacian α (dydaLinear₀ α i) x ≠
      -((2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
        Real.Gamma ((α + (d : ℝ)) / 2 + 1) / Real.Gamma ((d : ℝ) / 2 + 1) * x i) := by
  intro x
  have hnorm : ‖x‖ = 1 / 2 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_single_one i, mul_one]
  have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_ball_zero_iff, hnorm]; norm_num
  have hxi : x i = 1 / 2 := by
    dsimp only [x]; rw [PiLp.smul_apply, smul_eq_mul, single_one_apply_self i, mul_one]
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have h1 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < Real.Gamma (α / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma ((α + (d : ℝ)) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [fracLaplacian_dydaLinear₀ hα0 hα2 i hx, hxi]
  have hpos : 0 < (2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
      Real.Gamma ((α + (d : ℝ)) / 2 + 1) / Real.Gamma ((d : ℝ) / 2 + 1) * (1 / 2 : ℝ) := by
    positivity
  linarith

/-- Sign discrepancy in Table 1 (row 4, line 433) off the origin: at the
interior point `x = (1 / 2) • e_i ∈ Metric.ball 0 1`, `fracLaplacian α (dydaLinear₁ α i) x > 0`,
whereas Table 1 row 4 writes its negation. -/
theorem fracLaplacian_dydaLinear₁_ne_neg {d : ℕ} [NeZero d] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (i : Fin d) :
    let x : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • EuclideanSpace.single i 1
    fracLaplacian α (dydaLinear₁ α i) x ≠
      -((2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
        Real.Gamma ((α + (d : ℝ)) / 2 + 1) / Real.Gamma ((d : ℝ) / 2 + 1) *
        (1 - (1 + α / ((d : ℝ) + 2)) * ‖x‖ ^ 2) * x i) := by
  intro x
  have hnorm : ‖x‖ = 1 / 2 := by
    dsimp only [x]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_single_one i, mul_one]
  have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_ball_zero_iff, hnorm]; norm_num
  have hxi : x i = 1 / 2 := by
    dsimp only [x]; rw [PiLp.smul_apply, smul_eq_mul, single_one_apply_self i, mul_one]
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hfac_pos : 0 < 1 - (1 + α / ((d : ℝ) + 2)) * ‖x‖ ^ 2 := by
    rw [hnorm]
    have hdiv : α / ((d : ℝ) + 2) < 2 / 3 :=
      div_lt_div₀ hα2 (by linarith) (by linarith) (by linarith)
    nlinarith
  have h1 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos _
  have h2 : 0 < Real.Gamma (α / 2 + 2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.Gamma ((α + (d : ℝ)) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [fracLaplacian_dydaLinear₁ hα0 hα2 i hx, hxi]
  have hpos : 0 < (2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
      Real.Gamma ((α + (d : ℝ)) / 2 + 1) / Real.Gamma ((d : ℝ) / 2 + 1) *
      (1 - (1 + α / ((d : ℝ) + 2)) * ‖x‖ ^ 2) * (1 / 2 : ℝ) := by
    positivity
  linarith

/-- **Eq. (29) (line 423) exact origin evaluation**: for every positive
dimension `d ≥ 1` (`[NeZero d]`) and `0 < α < 2`,
`(-Δ)^{α / 2} u_exact(0) =
  c₁₀ * 2^α Γ(α / 2 + 1) Γ((α + d) / 2) / Γ(d / 2) +
  c₂₀ * 2^α Γ(α / 2 + 2) Γ((α + d) / 2) / Γ(d / 2)`. -/
theorem fracLaplacian_dydaAnisotropicExact_zero {d : ℕ} [NeZero d]
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (c₁₀ : ℝ) (c₁ : Fin d → ℝ) (c₂₀ : ℝ) (c₂ : Fin d → ℝ) :
    fracLaplacian α (dydaAnisotropicExact α c₁₀ c₁ c₂₀ c₂) 0 =
      c₁₀ * ((2 : ℝ) ^ α * Real.Gamma (α / 2 + 1) *
        Real.Gamma ((α + (d : ℝ)) / 2) / Real.Gamma ((d : ℝ) / 2)) +
      c₂₀ * ((2 : ℝ) ^ α * Real.Gamma (α / 2 + 2) *
        Real.Gamma ((α + (d : ℝ)) / 2) / Real.Gamma ((d : ℝ) / 2)) := by
  simpa using fracLaplacian_dydaAnisotropicExact hα0 hα2 c₁₀ c₁ c₂₀ c₂
    (Metric.mem_ball_self zero_lt_one)

end DydaExactSolutions

end Papers.arxiv_2406_11708
