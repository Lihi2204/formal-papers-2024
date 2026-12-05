/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Getachew K. Befekadu, "On improving
   generalization in a class of learning problems with the method of small parameters for
   weakly-controlled optimal gradient systems", arXiv:2412.08772,
   https://arxiv.org/abs/2412.08772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08772.Convergence
public import Papers.arxiv_2412_08772.Perturbation
public import Papers.arxiv_2412_08772.Problem
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Convex.FiniteMean

import PaperLib.Analysis.ODE.Caratheodory
import Papers.arxiv_2412_08772.RegularPerturbationSensitivity
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Nonlinear Polynomial Regression and Saturated Water Benchmark (`arXiv:2412.08772`, Section 3)

Formalizes Section 3 and Appendix B Table 3 of Getachew K. Befekadu, *"On improving
generalization in a class of learning problems with the method of small parameters for
weakly-controlled optimal gradient systems"* (`arXiv:2412.08772`):

* The 28-row thermophysical dataset for saturated liquid water from Appendix B Table 3
  (`waterSaturationTable`) and its 22-row liquid-phase subset (`waterLiquidDataset`, `m₀ = 22`)
  used for the regression models of density `ρ`, specific heat `cₚ`, and thermal conductivity `k`.
* Second-order polynomial hypothesis `polyHyp θ T = θ₁ + θ₂ T + θ₃ T²` (`p = 3`), squared error
  loss `sqErrorLoss`, residual error `residualError`, Bessel-corrected sample variance
  `sampleVariance` (using `TauCeti.finiteMean ℝ`), and sample standard deviation `sampleStdDev`.
* Independent Gaussian output perturbation model `IsGaussianNoisePerturbation` matching Section 1(a)
  and Section 3 (`εᵢ ~ N(0, σ²)` for distortion levels `1%` and `5%` of the sample variance), plus
  explicit existence via `MeasureTheory.Measure.pi` and `ProbabilityTheory.gaussianReal`
  (`exists_gaussianNoisePerturbation`).
* Smoothness, convexity, and positive-semidefinite Hessian matrices for the polynomial empirical
  loss, global bounded unperturbed gradient-flow trajectory `exists_polyUnperturbedState` via
  `ODE.isCaratheodoryLipschitzOn_linear`, and an active 3D witness
  `waterDensity_perturbation_witness` instantiating `proposition1_constructive_expansion`,
  `proposition2_convergence_rate_le`, and `decomposedApproxParam_suboptimality`.

## Main declarations

* `Papers.arxiv_2412_08772.WaterTableRow`,
  `Papers.arxiv_2412_08772.waterSaturationTable`,
  `Papers.arxiv_2412_08772.waterLiquidDataset`,
  `Papers.arxiv_2412_08772.waterDensityDataset`,
  `Papers.arxiv_2412_08772.waterSpecificHeatDataset`,
  `Papers.arxiv_2412_08772.waterThermalCondDataset`: Appendix B Table 3 data and Section 3
  `(Tᵢ, yᵢ)` datasets.
* `Papers.arxiv_2412_08772.polyHyp`, `Papers.arxiv_2412_08772.polyHyp_def`,
  `Papers.arxiv_2412_08772.polyHyp_apply`, `Papers.arxiv_2412_08772.sqErrorLoss`,
  `Papers.arxiv_2412_08772.sqErrorLoss_def`, `Papers.arxiv_2412_08772.sqErrorLoss_apply`,
  `Papers.arxiv_2412_08772.residualError`, `Papers.arxiv_2412_08772.sampleVariance`,
  `Papers.arxiv_2412_08772.sampleStdDev`: polynomial model and descriptive statistics.
* `Papers.arxiv_2412_08772.IsGaussianNoisePerturbation`,
  `Papers.arxiv_2412_08772.exists_gaussianNoisePerturbation`: independent Gaussian noise
  perturbation model and product-measure existence.
* `Papers.arxiv_2412_08772.contDiff_polyEmpiricalLoss`,
  `Papers.arxiv_2412_08772.convexOn_polyEmpiricalLoss`,
  `Papers.arxiv_2412_08772.posSemidef_hessianMatrix_polyEmpiricalLoss`,
  `Papers.arxiv_2412_08772.exists_polyUnperturbedState`,
  `Papers.arxiv_2412_08772.waterDensity_perturbation_witness`: convexity, global unperturbed
  gradient flow existence, and active 3D perturbation witness on the saturated-water density data.

## Source correspondence

* Main compiled TeX source in `arXiv:2412.08772` (`\label{S3}`, Appendix B `\label{Tb3}`,
  `arXiv:2412.08772`): all declarations in `Papers.arxiv_2412_08772`.

## Formalization Notes

* Section 3 states `273.15 K ≤ T ≤ 373.15 K` for `m₀ = 22`, whereas Row 2 of Table 3 has
  `T = 273 K` (verified in `waterLiquidDataset_temp_range`). Also states `m₀ = 22` is partitioned
  into `m₁ = 18` and `m₂ = 6` (`18 + 6 = 24 > 22`, allowed with overlapping bootstrap subsets).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_08772

section WaterDatasetAndStats

/-- A row from Appendix B Table 3 ("Thermophysical properties of saturated water (Liquid)").
`betaMul1e6` is `none` on rows 24–28 (`450 K`–`647.3 K`), where the table entry is blank. -/
structure WaterTableRow where
  /-- Temperature `T` in Kelvin `[K]`. -/
  tempK : ℝ
  /-- Saturated liquid water density `ρ` in `kg/m³`. -/
  density : ℝ
  /-- Saturated liquid specific heat `cₚ` in `kJ/(kg·K)`. -/
  specificHeat : ℝ
  /-- Dynamic viscosity scaled by `10⁶` (`μ · 10⁶` in `N·s/m²`). -/
  viscosityMul1e6 : ℝ
  /-- Thermal conductivity `k` in `W/(m·K)`. -/
  thermalCond : ℝ
  /-- Thermal expansion coefficient scaled by `10⁶` (`β · 10⁶` in `K⁻¹`), or `none` when blank. -/
  betaMul1e6 : Option ℝ

/-- Complete 28-row thermophysical table for saturated liquid water from Appendix B Table 3. -/
@[expose] def waterSaturationTable : Fin 28 → WaterTableRow :=
  ![ ⟨273.15, 1000, 4.217, 1750, 0.569, some (-68.05)⟩
   , ⟨273,    1000, 4.211, 1652, 0.574, some (-32.74)⟩
   , ⟨280,    1000, 4.198, 1422, 0.582, some 46.04⟩
   , ⟨285,    1000, 4.189, 1225, 0.590, some 114.1⟩
   , ⟨290,     999, 4.184, 1080, 0.598, some 174.0⟩
   , ⟨295,     998, 4.181,  959, 0.606, some 227.5⟩
   , ⟨300,     997, 4.179,  855, 0.613, some 276.1⟩
   , ⟨305,     995, 4.178,  769, 0.620, some 320.6⟩
   , ⟨310,     993, 4.178,  695, 0.628, some 361.9⟩
   , ⟨315,     991, 4.179,  631, 0.634, some 400.4⟩
   , ⟨320,     989, 4.180,  577, 0.640, some 436.7⟩
   , ⟨325,     987, 4.182,  528, 0.645, some 471.2⟩
   , ⟨330,     984, 4.184,  489, 0.650, some 504.0⟩
   , ⟨335,     982, 4.186,  453, 0.656, some 535.5⟩
   , ⟨340,     979, 4.188,  420, 0.660, some 566.0⟩
   , ⟨345,     977, 4.191,  389, 0.664, some 595.4⟩
   , ⟨350,     974, 4.195,  365, 0.668, some 624.2⟩
   , ⟨355,     971, 4.199,  343, 0.671, some 652.3⟩
   , ⟨360,     967, 4.203,  324, 0.674, some 679.9⟩
   , ⟨365,     963, 4.209,  306, 0.677, some 707.1⟩
   , ⟨370,     961, 4.214,  289, 0.679, some 728.7⟩
   , ⟨373.15,  958, 4.217,  279, 0.680, some 750.1⟩
   , ⟨400,     937, 4.256,  217, 0.688, some 896⟩
   , ⟨450,     890, 4.40,   152, 0.678, none⟩
   , ⟨500,     831, 4.66,   118, 0.642, none⟩
   , ⟨550,     756, 5.24,    97, 0.580, none⟩
   , ⟨600,     649, 7.00,    81, 0.497, none⟩
   , ⟨647.3,   315, 0,       45, 0.238, none⟩ ]

/-- First `m₀ = 22` rows of Table 3 used in Section 3 (temperatures `273 K` through `373.15 K`). -/
@[expose] def waterLiquidDataset : Fin 22 → WaterTableRow :=
  fun i ↦ waterSaturationTable ⟨i.1, Nat.lt_trans i.2 (by decide)⟩

/-- Exact temperature range of the 22-row dataset `waterLiquidDataset` (noting Row 2 has
`273 K`). -/
theorem waterLiquidDataset_temp_range (i : Fin 22) :
    273 ≤ (waterLiquidDataset i).tempK ∧ (waterLiquidDataset i).tempK ≤ 373.15 := by
  fin_cases i <;> simp [waterLiquidDataset, waterSaturationTable] <;> norm_num

/-- `(Tᵢ, ρᵢ)` regression dataset (`m₀ = 22`) for saturated water density. -/
@[expose] def waterDensityDataset : Fin 22 → ℝ × ℝ :=
  fun i ↦ ((waterLiquidDataset i).tempK, (waterLiquidDataset i).density)

/-- `(Tᵢ, cₚ,ᵢ)` regression dataset (`m₀ = 22`) for saturated water specific heat. -/
@[expose] def waterSpecificHeatDataset : Fin 22 → ℝ × ℝ :=
  fun i ↦ ((waterLiquidDataset i).tempK, (waterLiquidDataset i).specificHeat)

/-- `(Tᵢ, kᵢ)` regression dataset (`m₀ = 22`) for saturated water thermal conductivity. -/
@[expose] def waterThermalCondDataset : Fin 22 → ℝ × ℝ :=
  fun i ↦ ((waterLiquidDataset i).tempK, (waterLiquidDataset i).thermalCond)

/-- Second-order polynomial hypothesis `h_θ(T) = θ₁ + θ₂ T + θ₃ T²` on
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def polyHyp (θ : EuclideanSpace ℝ (Fin 3)) (T : ℝ) : ℝ :=
  θ.ofLp 0 + θ.ofLp 1 * T + θ.ofLp 2 * T ^ 2

/-- Definitional unfolding of `polyHyp`. -/
theorem polyHyp_def (θ : EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    polyHyp θ T = θ.ofLp 0 + θ.ofLp 1 * T + θ.ofLp 2 * T ^ 2 := rfl

/-- Evaluation formula for `polyHyp`. -/
@[simp, grind =]
theorem polyHyp_apply (θ : EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    polyHyp θ T = θ.ofLp 0 + θ.ofLp 1 * T + θ.ofLp 2 * T ^ 2 := rfl

/-- Squared error point loss `ℓ(ŷ, y) = (ŷ - y)²`. -/
@[expose] def sqErrorLoss (yHat y : ℝ) : ℝ := (yHat - y) ^ 2

/-- Definitional unfolding of `sqErrorLoss`. -/
theorem sqErrorLoss_def (yHat y : ℝ) : sqErrorLoss yHat y = (yHat - y) ^ 2 := rfl

/-- Evaluation formula for `sqErrorLoss`. -/
@[simp, grind =]
theorem sqErrorLoss_apply (yHat y : ℝ) : sqErrorLoss yHat y = (yHat - y) ^ 2 := rfl

/-- Residual error `εᵢʳᵉˢ = yᵢ - h_θ(Tᵢ)` for dataset `Z`. -/
@[expose] def residualError {p m : ℕ} (h : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (Z : Fin m → ℝ × ℝ) (θ : EuclideanSpace ℝ (Fin p)) (i : Fin m) : ℝ :=
  (Z i).2 - h θ (Z i).1

/-- Definitional unfolding of `residualError`. -/
theorem residualError_def {p m : ℕ} (h : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (Z : Fin m → ℝ × ℝ) (θ : EuclideanSpace ℝ (Fin p)) (i : Fin m) :
    residualError h Z θ i = (Z i).2 - h θ (Z i).1 := rfl

/-- Evaluation formula for `residualError`. -/
@[simp, grind =]
theorem residualError_apply {p m : ℕ} (h : EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (Z : Fin m → ℝ × ℝ) (θ : EuclideanSpace ℝ (Fin p)) (i : Fin m) :
    residualError h Z θ i = (Z i).2 - h θ (Z i).1 := rfl

/-- Bessel-corrected sample variance `s² = ((m - 1)⁻¹) ∑_{i=1}^m (zᵢ - z̄)²` using
`TauCeti.finiteMean ℝ` (totalized to `0` when `m ≤ 1`). -/
@[expose] noncomputable def sampleVariance {m : ℕ} (z : Fin m → ℝ) : ℝ :=
  if m ≤ 1 then 0 else ((m : ℝ) - 1)⁻¹ * ∑ i : Fin m, (z i - TauCeti.finiteMean ℝ z) ^ 2

/-- Definitional unfolding of `sampleVariance`. -/
theorem sampleVariance_def {m : ℕ} (z : Fin m → ℝ) :
    sampleVariance z =
      if m ≤ 1 then 0 else ((m : ℝ) - 1)⁻¹ * ∑ i : Fin m, (z i - TauCeti.finiteMean ℝ z) ^ 2 :=
  rfl

/-- Sample variance is always nonnegative. -/
theorem sampleVariance_nonneg {m : ℕ} (z : Fin m → ℝ) : 0 ≤ sampleVariance z := by
  rw [sampleVariance_def]
  split_ifs with hm
  · exact le_rfl
  · have hm1 : (1 : ℝ) < (m : ℝ) := by
      exact_mod_cast Nat.lt_of_not_ge hm
    exact mul_nonneg (inv_nonneg.mpr (by linarith))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Positive lower bound on `sampleVariance` whenever two entries differ and `1 < m`. -/
theorem sampleVariance_pos_of_ne {m : ℕ} (z : Fin m → ℝ) {i j : Fin m} (hij : z i ≠ z j) :
    0 < sampleVariance z := by
  have hm_gt : 1 < m := by
    by_contra hle
    have : m ≤ 1 := Nat.le_of_not_lt hle
    have hij_eq : i = j := by
      ext; omega
    exact hij (hij_eq ▸ rfl)
  rw [sampleVariance_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hm_gt))]
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm_gt
    linarith
  refine mul_pos (inv_pos.mpr hm1) ?_
  have hterm : 0 < (z i - TauCeti.finiteMean ℝ z) ^ 2 + (z j - TauCeti.finiteMean ℝ z) ^ 2 := by
    by_cases hi : z i = TauCeti.finiteMean ℝ z
    · have hj : z j - TauCeti.finiteMean ℝ z ≠ 0 := by intro h; exact hij (by linarith)
      linarith [sq_nonneg (z i - TauCeti.finiteMean ℝ z), sq_pos_of_ne_zero hj]
    · have hi' : z i - TauCeti.finiteMean ℝ z ≠ 0 := sub_ne_zero.mpr hi
      linarith [sq_pos_of_ne_zero hi', sq_nonneg (z j - TauCeti.finiteMean ℝ z)]
  have hne : i ≠ j := fun h ↦ hij (h ▸ rfl)
  have hsum_ge : (z i - TauCeti.finiteMean ℝ z) ^ 2 + (z j - TauCeti.finiteMean ℝ z) ^ 2 ≤
      ∑ k : Fin m, (z k - TauCeti.finiteMean ℝ z) ^ 2 := by
    have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ ↦ sq_nonneg (z k - TauCeti.finiteMean ℝ z))
    rwa [Finset.sum_pair hne] at hle
  linarith

/-- Sample standard deviation `s = √(sampleVariance z)`. -/
@[expose] noncomputable def sampleStdDev {m : ℕ} (z : Fin m → ℝ) : ℝ :=
  Real.sqrt (sampleVariance z)

/-- Sample variance of `waterDensityDataset` outputs (`m₀ = 22`) is strictly positive. -/
theorem waterDensity_sampleVariance_pos :
    0 < sampleVariance (fun i ↦ (waterDensityDataset i).2) :=
  sampleVariance_pos_of_ne (fun i ↦ (waterDensityDataset i).2) (i := 0) (j := 21) (by
    simp [waterDensityDataset, waterLiquidDataset, waterSaturationTable])

/-- 1% and 5% noise variance distortion levels from Section 3 (`0.01 * s²` and `0.05 * s²`). -/
@[expose] noncomputable def distortionVariance (level : ℝ) {m : ℕ} (y : Fin m → ℝ) : NNReal :=
  ⟨max (level * sampleVariance y) 0, le_max_right _ _⟩

end WaterDatasetAndStats

section GaussianNoisePerturbation

/-- Independent additive Gaussian noise model from Section 1(a) and Section 3:
for a probability space `(Ω, P)`, noise variables `noise : Fin m₁ → Ω → ℝ` are independent and each
distributed as `N(0, v)` (`gaussianReal 0 v`), generating noisy targets
`Z1Tilde ω i = ((Z1 i).1, (Z1 i).2 + noise i ω)` with `Var[Z1Tilde · i] = v`. -/
@[expose] def IsGaussianNoisePerturbation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m₁ : ℕ} (Z1 : Fin m₁ → ℝ × ℝ) (v : ℝ≥0)
    (noise : Fin m₁ → Ω → ℝ) (Z1Tilde : Ω → Fin m₁ → ℝ × ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    iIndepFun noise P ∧
    (∀ i : Fin m₁, HasLaw (noise i) (gaussianReal 0 v) P) ∧
    (∀ ω : Ω, ∀ i : Fin m₁, Z1Tilde ω i = ((Z1 i).1, (Z1 i).2 + noise i ω)) ∧
    (∀ i : Fin m₁, ∫ ω, (Z1Tilde ω i).2 ∂P = (Z1 i).2 ∧ Var[fun ω ↦ (Z1Tilde ω i).2; P] = v)

/-- Definitional unfolding of `IsGaussianNoisePerturbation`. -/
theorem isGaussianNoisePerturbation_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m₁ : ℕ} (Z1 : Fin m₁ → ℝ × ℝ) (v : ℝ≥0)
    (noise : Fin m₁ → Ω → ℝ) (Z1Tilde : Ω → Fin m₁ → ℝ × ℝ) :
    IsGaussianNoisePerturbation P Z1 v noise Z1Tilde =
      (IsProbabilityMeasure P ∧
        iIndepFun noise P ∧
        (∀ i : Fin m₁, HasLaw (noise i) (gaussianReal 0 v) P) ∧
        (∀ ω : Ω, ∀ i : Fin m₁, Z1Tilde ω i = ((Z1 i).1, (Z1 i).2 + noise i ω)) ∧
        (∀ i : Fin m₁,
          ∫ ω, (Z1Tilde ω i).2 ∂P = (Z1 i).2 ∧ Var[fun ω ↦ (Z1Tilde ω i).2; P] = v)) := rfl

/-- Characterization of `IsGaussianNoisePerturbation`. -/
@[simp, grind =]
theorem isGaussianNoisePerturbation_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m₁ : ℕ} (Z1 : Fin m₁ → ℝ × ℝ) (v : ℝ≥0)
    (noise : Fin m₁ → Ω → ℝ) (Z1Tilde : Ω → Fin m₁ → ℝ × ℝ) :
    IsGaussianNoisePerturbation P Z1 v noise Z1Tilde ↔
      IsProbabilityMeasure P ∧
        iIndepFun noise P ∧
        (∀ i : Fin m₁, HasLaw (noise i) (gaussianReal 0 v) P) ∧
        (∀ ω : Ω, ∀ i : Fin m₁, Z1Tilde ω i = ((Z1 i).1, (Z1 i).2 + noise i ω)) ∧
        (∀ i : Fin m₁,
          ∫ ω, (Z1Tilde ω i).2 ∂P = (Z1 i).2 ∧ Var[fun ω ↦ (Z1Tilde ω i).2; P] = v) := Iff.rfl

/-- Canonical product-space existence of an i.i.d. Gaussian output perturbation with prescribed
variance `v` (such as `distortionVariance 0.01 y` or `distortionVariance 0.05 y`). -/
theorem exists_gaussianNoisePerturbation {m₁ : ℕ} (Z1 : Fin m₁ → ℝ × ℝ) (v : ℝ≥0) :
    let P : Measure (Fin m₁ → ℝ) := Measure.pi (fun _ ↦ gaussianReal 0 v)
    let noise : Fin m₁ → (Fin m₁ → ℝ) → ℝ := fun i ω ↦ ω i
    let Z1Tilde : (Fin m₁ → ℝ) → Fin m₁ → ℝ × ℝ := fun ω i ↦ ((Z1 i).1, (Z1 i).2 + noise i ω)
    IsGaussianNoisePerturbation P Z1 v noise Z1Tilde := by
  intro P noise Z1Tilde
  have hind : iIndepFun noise P :=
    iIndepFun_pi (μ := fun _ : Fin m₁ ↦ gaussianReal 0 v) (X := fun _ ↦ id)
      fun _ ↦ aemeasurable_id
  have hlaw_noise : ∀ i : Fin m₁, HasLaw (noise i) (gaussianReal 0 v) P := fun i ↦
    (measurePreserving_eval (fun _ : Fin m₁ ↦ gaussianReal 0 v) i).hasLaw
  have hmom : ∀ i : Fin m₁,
      ∫ ω, (Z1Tilde ω i).2 ∂P = (Z1 i).2 ∧ Var[fun ω ↦ (Z1Tilde ω i).2; P] = v := fun i ↦ by
    have hlaw_y : HasLaw (fun ω ↦ (Z1Tilde ω i).2) (gaussianReal (Z1 i).2 v) P := by
      have h1 := gaussianReal_const_add (hlaw_noise i) (Z1 i).2
      simpa only [zero_add] using h1
    have hint : ∫ ω, (Z1Tilde ω i).2 ∂P = (Z1 i).2 := by
      rw [hlaw_y.integral_eq, integral_id_gaussianReal]
    have hvar : Var[fun ω ↦ (Z1Tilde ω i).2; P] = v := by
      rw [hlaw_y.variance_eq, variance_id_gaussianReal]
    exact ⟨hint, hvar⟩
  exact ⟨inferInstance, hind, hlaw_noise, fun _ _ ↦ rfl, hmom⟩

end GaussianNoisePerturbation

section PolynomialRegressionSystem

/-- Inner-product representation `polyHyp θ T = ⟪φ(T), θ⟫` with feature map `(1, T, T²)`. -/
@[expose] noncomputable def polyFeature (T : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, T, T ^ 2]

theorem polyHyp_eq_inner (θ : EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    polyHyp θ T = inner ℝ (polyFeature T) θ := by
  rw [polyHyp_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  change θ.ofLp 0 + θ.ofLp 1 * T + θ.ofLp 2 * T ^ 2 =
    θ.ofLp 0 * (1 : ℝ) + θ.ofLp 1 * T + θ.ofLp 2 * T ^ 2
  ring

theorem contDiff_polyHyp (T : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (fun θ ↦ polyHyp θ T) := by
  have heq : (fun θ ↦ polyHyp θ T) = fun θ ↦ inner ℝ (polyFeature T) θ := by
    ext θ; exact polyHyp_eq_inner θ T
  rw [heq]
  exact (innerSL ℝ (polyFeature T)).contDiff

theorem contDiff_sqErrorLoss (y : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun yHat ↦ sqErrorLoss yHat y) := by
  have heq : (fun yHat ↦ sqErrorLoss yHat y) = fun yHat ↦ (yHat - y) ^ 2 := rfl
  rw [heq]
  exact (contDiff_id.sub contDiff_const).pow 2

/-- For any finite dataset `Z : Fin m → ℝ × ℝ`, the polynomial regression empirical loss
`empiricalLoss polyHyp sqErrorLoss Z` is $C^\infty$ (in particular $C^n$ for all `n`). -/
theorem contDiff_polyEmpiricalLoss {m : ℕ} (Z : Fin m → ℝ × ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (empiricalLoss polyHyp sqErrorLoss Z) :=
  contDiff_empiricalLoss polyHyp sqErrorLoss Z
    (fun i ↦ contDiff_polyHyp (Z i).1 n)
    (fun i ↦ contDiff_sqErrorLoss (Z i).2 n)

/-- Convexity of the polynomial squared-error empirical loss on `EuclideanSpace ℝ (Fin 3)`. -/
theorem convexOn_polyEmpiricalLoss {m : ℕ} (Z : Fin m → ℝ × ℝ) :
    ConvexOn ℝ univ (empiricalLoss polyHyp sqErrorLoss Z) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [empiricalLoss_apply, sqErrorLoss_apply, smul_eq_mul]
  have hterm : ∀ i : Fin m,
      (polyHyp (a • θ₁ + b • θ₂) (Z i).1 - (Z i).2) ^ 2 ≤
        a * (polyHyp θ₁ (Z i).1 - (Z i).2) ^ 2 + b * (polyHyp θ₂ (Z i).1 - (Z i).2) ^ 2 :=
    fun i ↦ by
      have haff : polyHyp (a • θ₁ + b • θ₂) (Z i).1 =
          a * polyHyp θ₁ (Z i).1 + b * polyHyp θ₂ (Z i).1 := by
        simp only [polyHyp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [haff]
      have hlin : a * polyHyp θ₁ (Z i).1 + b * polyHyp θ₂ (Z i).1 - (Z i).2 =
          a * (polyHyp θ₁ (Z i).1 - (Z i).2) + b * (polyHyp θ₂ (Z i).1 - (Z i).2) := by
        calc a * polyHyp θ₁ (Z i).1 + b * polyHyp θ₂ (Z i).1 - (Z i).2
            = a * polyHyp θ₁ (Z i).1 + b * polyHyp θ₂ (Z i).1 - (a + b) * (Z i).2 := by
                rw [hab, one_mul]
          _ = a * (polyHyp θ₁ (Z i).1 - (Z i).2) + b * (polyHyp θ₂ (Z i).1 - (Z i).2) := by ring
      rw [hlin]
      have hsq : a * (polyHyp θ₁ (Z i).1 - (Z i).2) ^ 2 +
          b * (polyHyp θ₂ (Z i).1 - (Z i).2) ^ 2 -
          (a * (polyHyp θ₁ (Z i).1 - (Z i).2) + b * (polyHyp θ₂ (Z i).1 - (Z i).2)) ^ 2 =
          a * b * ((polyHyp θ₁ (Z i).1 - (Z i).2) - (polyHyp θ₂ (Z i).1 - (Z i).2)) ^ 2 := by
        calc a * (polyHyp θ₁ (Z i).1 - (Z i).2) ^ 2 +
              b * (polyHyp θ₂ (Z i).1 - (Z i).2) ^ 2 -
              (a * (polyHyp θ₁ (Z i).1 - (Z i).2) + b * (polyHyp θ₂ (Z i).1 - (Z i).2)) ^ 2
            = a * (1 - a) * (polyHyp θ₁ (Z i).1 - (Z i).2) ^ 2 +
              b * (1 - b) * (polyHyp θ₂ (Z i).1 - (Z i).2) ^ 2 -
              2 * a * b * (polyHyp θ₁ (Z i).1 - (Z i).2) * (polyHyp θ₂ (Z i).1 - (Z i).2) := by
                ring
          _ = a * b * ((polyHyp θ₁ (Z i).1 - (Z i).2) - (polyHyp θ₂ (Z i).1 - (Z i).2)) ^ 2 := by
                have ha' : 1 - a = b := by linarith
                have hb' : 1 - b = a := by linarith
                rw [ha', hb']; ring
      have hnn : 0 ≤ a * b *
          ((polyHyp θ₁ (Z i).1 - (Z i).2) - (polyHyp θ₂ (Z i).1 - (Z i).2)) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hm_nn : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hsum hm_nn
  linarith

/-- Positive semidefiniteness of the Hessian matrix `∇² J₀(θ, Z)` for polynomial regression. -/
theorem posSemidef_hessianMatrix_polyEmpiricalLoss {m : ℕ} (Z : Fin m → ℝ × ℝ)
    (θ : EuclideanSpace ℝ (Fin 3)) :
    (hessianMatrix (empiricalLoss polyHyp sqErrorLoss Z) θ).PosSemidef :=
  posSemidef_hessianMatrix_of_convexOn (contDiff_polyEmpiricalLoss Z 2)
    (convexOn_polyEmpiricalLoss Z) θ

private lemma hasGradientAt_polyEmpiricalLoss {m : ℕ} (Z : Fin m → ℝ × ℝ)
    (θ : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (empiricalLoss polyHyp sqErrorLoss Z)
      ((m : ℝ)⁻¹ • ∑ i : Fin m,
        (2 * (inner ℝ (polyFeature (Z i).1) θ - (Z i).2)) • polyFeature (Z i).1) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let f : Fin m → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun i ϑ ↦ (inner ℝ (polyFeature (Z i).1) ϑ - (Z i).2) ^ 2
  have hdf : ∀ i : Fin m, HasFDerivAt (f i)
      ((2 * (inner ℝ (polyFeature (Z i).1) θ - (Z i).2)) •
        innerSL ℝ (polyFeature (Z i).1)) θ := fun i ↦ by
    have hlin : HasFDerivAt (fun ϑ : EuclideanSpace ℝ (Fin 3) ↦
        inner ℝ (polyFeature (Z i).1) ϑ - (Z i).2) (innerSL ℝ (polyFeature (Z i).1)) θ := by
      simpa using ((innerSL ℝ (polyFeature (Z i).1)).hasFDerivAt).fun_sub
        (hasFDerivAt_const (Z i).2 θ)
    convert (hlin.pow 2 : HasFDerivAt _ _ θ) using 1
    ext v; simp [innerSL_apply_apply]
  have hsum : HasFDerivAt (fun ϑ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, f i ϑ)
      ((m : ℝ)⁻¹ • ∑ i : Fin m,
        (2 * (inner ℝ (polyFeature (Z i).1) θ - (Z i).2)) •
          innerSL ℝ (polyFeature (Z i).1)) θ :=
    (HasFDerivAt.fun_sum fun i _ ↦ hdf i).const_mul (m : ℝ)⁻¹
  have heq : (fun ϑ ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, f i ϑ) = empiricalLoss polyHyp sqErrorLoss Z := by
    ext ϑ
    simp only [empiricalLoss_apply, sqErrorLoss_apply, f, polyHyp_eq_inner]
  rw [heq] at hsum
  convert hsum using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, sum_apply, smul_apply,
    innerSL_apply_apply, inner_smul_left, conj_trivial, smul_eq_mul, Finset.mul_sum]
  rw [sum_inner]
  simp only [inner_smul_left, conj_trivial, Finset.mul_sum]

/-- Affine-linear operator representation `-∇ J₀(θ, Z) = A θ + b` of the negative gradient
for polynomial squared-error regression. -/
@[expose] noncomputable def polyNegGradLin {m : ℕ} (Z : Fin m → ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  -((2 * (m : ℝ)⁻¹) • ∑ i : Fin m,
    (innerSL ℝ (polyFeature (Z i).1)).smulRight (polyFeature (Z i).1))

/-- Constant shift vector `b` in the affine-linear representation `-∇ J₀(θ, Z) = A θ + b`. -/
@[expose] noncomputable def polyNegGradShift {m : ℕ} (Z : Fin m → ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (2 * (m : ℝ)⁻¹) • ∑ i : Fin m, (Z i).2 • polyFeature (Z i).1

theorem neg_gradient_polyEmpiricalLoss_eq_affine {m : ℕ} (Z : Fin m → ℝ × ℝ)
    (θ : EuclideanSpace ℝ (Fin 3)) :
    -gradient (empiricalLoss polyHyp sqErrorLoss Z) θ =
      polyNegGradLin Z θ + polyNegGradShift Z := by
  rw [(hasGradientAt_polyEmpiricalLoss Z θ).gradient]
  dsimp only [polyNegGradLin, polyNegGradShift]
  simp only [neg_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [← neg_smul]
  rw [← add_smul]
  congr 1; ring

/-- Global existence of a strictly bounded unperturbed gradient-flow trajectory `θ⁰` on `[0, T]`
for polynomial squared-error regression starting at any `θ₀`. -/
theorem exists_polyUnperturbedState {m : ℕ} (Z : Fin m → ℝ × ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin 3)) {T : ℝ} (hT : 0 ≤ T) :
    ∃ (θ0 : ℝ → EuclideanSpace ℝ (Fin 3)) (R₀ R : ℝ),
      0 < R₀ ∧ R₀ < R ∧
      IsUnperturbedState polyHyp sqErrorLoss Z θ₀ T θ0 ∧
      ∀ t ∈ Icc 0 T, ‖θ0 t‖ < R₀ := by
  let A : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun _ ↦ polyNegGradLin Z
  let g : ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ polyNegGradShift Z
  have hA_int : IntegrableOn (fun t : ℝ ↦ ‖A t‖) (Icc 0 T) volume :=
    integrableOn_const (C := ‖polyNegGradLin Z‖) (hs := measure_Icc_lt_top.ne)
  have hg_int : IntegrableOn g (Icc 0 T) volume :=
    integrableOn_const (C := polyNegGradShift Z) (hs := measure_Icc_lt_top.ne)
  have hcar := ODE.isCaratheodoryLipschitzOn_linear (A := A) (g := g) hT
    aestronglyMeasurable_const hA_int hg_int
  let θ0 : ℝ → EuclideanSpace ℝ (Fin 3) := hcar.forwardSol θ₀
  have hθ0_cont : ContinuousOn θ0 (Icc 0 T) := hcar.continuousOn_forwardSol θ₀
  have hθ0_sol : IsUnperturbedState polyHyp sqErrorLoss Z θ₀ T θ0 := by
    refine ⟨hθ0_cont, fun t ht ↦ ?_⟩
    have hf := hcar.forwardSol_eq_add_intervalIntegral θ₀ t ht
    dsimp only [θ0]
    rw [hf]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    exact (neg_gradient_polyEmpiricalLoss_eq_affine Z (θ0 s)).symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ0_cont
  let R₀ : ℝ := max M 0 + 1
  exact ⟨θ0, R₀, R₀ + 1, by positivity, by linarith, hθ0_sol, fun t ht ↦ by
    have h1 : ‖θ0 t‖ ≤ max M 0 := (hM t ht).trans (le_max_left _ _)
    linarith⟩

/-- Active 3-dimensional saturated-water density witness (`p = 3`, `m₁ = 18`, `m₂ = 6`)
instantiating `proposition1_constructive_expansion`, `proposition2_convergence_rate_le`,
`decomposedApproxParam_suboptimality`, and the positive-variance Gaussian perturbation law
`exists_gaussianNoisePerturbation` on bootstrap subsets `waterDensityDataset ∘ idx1` and
`waterDensityDataset ∘ idx2` from Section 3 and Table 3. -/
theorem waterDensity_perturbation_witness
    (idx1 : Fin 18 → Fin 22) (idx2 : Fin 6 → Fin 22)
    (level : ℝ) (hlevel : 0 < level)
    (T : ℝ) (hT : 0 ≤ T) (θ₀ : EuclideanSpace ℝ (Fin 3)) :
    let Z1 : Fin 18 → ℝ × ℝ := waterDensityDataset ∘ idx1
    let Z2 : Fin 6 → ℝ × ℝ := waterDensityDataset ∘ idx2
    let v : ℝ≥0 := distortionVariance level (fun i ↦ (waterDensityDataset i).2)
    let P : Measure (Fin 18 → ℝ) := Measure.pi (fun _ ↦ gaussianReal 0 v)
    let noise : Fin 18 → (Fin 18 → ℝ) → ℝ := fun i ω ↦ ω i
    let Z1Tilde : (Fin 18 → ℝ) → Fin 18 → ℝ × ℝ := fun ω i ↦ ((Z1 i).1, (Z1 i).2 + noise i ω)
    (0 : ℝ) < (v : ℝ) ∧
    IsGaussianNoisePerturbation P Z1 v noise Z1Tilde ∧
    ∀ ω : Fin 18 → ℝ,
      ∃ (θ0 : ℝ → EuclideanSpace ℝ (Fin 3)) (R₀ R : ℝ),
        0 < R₀ ∧ R₀ < R ∧
        ∃ (hθ0 : IsUnperturbedState polyHyp sqErrorLoss Z1 θ₀ T θ0),
        (∀ t ∈ Icc 0 T, ‖θ0 t‖ < R₀) ∧
        let hJ1 := contDiff_polyEmpiricalLoss Z1 3
        let hJ1_2 := hJ1.of_le (by norm_num)
        let hJ1t := contDiff_polyEmpiricalLoss (Z1Tilde ω) 2
        let Φ := empiricalLoss polyHyp sqErrorLoss Z2
        ∃ (ε₀ C_p1 C_p2 C_alg : ℝ), 0 < ε₀ ∧ 0 ≤ C_p1 ∧ 0 ≤ C_p2 ∧ 0 ≤ C_alg ∧
          (∀ ε ∈ Icc 0 ε₀,
            let θ_alg := decomposedApproxParam polyHyp sqErrorLoss Z1 (Z1Tilde ω) Φ
              (Icc (-1 : ℝ) 1) ⟨0, by norm_num⟩ isCompact_Icc T hT hJ1_2 hJ1t θ0 hθ0.1 ε
            |sInf (Dynamics.perturbedTerminalCostSet
              (fun ϑ ↦ -gradient (empiricalLoss polyHyp sqErrorLoss Z1) ϑ)
              (gradSqField polyHyp sqErrorLoss (Z1Tilde ω)) Φ (Icc (-1 : ℝ) 1) R T θ₀ ε) -
              Φ θ_alg| ≤ C_alg * ε ^ 2) := by
  classical
  intro Z1 Z2 v P noise Z1Tilde
  have hv_pos : (0 : ℝ) < (v : ℝ) := by
    have hmul : 0 < level * sampleVariance (fun i ↦ (waterDensityDataset i).2) :=
      mul_pos hlevel waterDensity_sampleVariance_pos
    change 0 < max (level * sampleVariance (fun i ↦ (waterDensityDataset i).2)) 0
    exact lt_max_of_lt_left hmul
  refine ⟨hv_pos, exists_gaussianNoisePerturbation Z1 v, fun ω ↦ ?_⟩
  obtain ⟨θ0, R₀, R, hR₀, hR, hθ0, hθ0_bd⟩ := exists_polyUnperturbedState Z1 θ₀ hT
  have hUne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hU : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
  have hJ1 : ContDiff ℝ 3 (empiricalLoss polyHyp sqErrorLoss Z1) := contDiff_polyEmpiricalLoss Z1 3
  have hJ1t : ContDiff ℝ 2 (empiricalLoss polyHyp sqErrorLoss (Z1Tilde ω)) :=
    contDiff_polyEmpiricalLoss (Z1Tilde ω) 2
  have hΦ : ContDiff ℝ 2 (empiricalLoss polyHyp sqErrorLoss Z2) := contDiff_polyEmpiricalLoss Z2 2
  obtain ⟨_, _, ε₁, C₁, _, _, hε₁, hC1, _, _, _⟩ := proposition1_constructive_expansion
    polyHyp sqErrorLoss Z1 (Z1Tilde ω) (empiricalLoss polyHyp sqErrorLoss Z2) (Icc (-1 : ℝ) 1)
    T R₀ R θ₀ hR₀ hR hT hUne hU hJ1 hJ1t hΦ θ0 hθ0 hθ0_bd
  obtain ⟨ε₂, C_p2, hε₂, hCp2, _⟩ := proposition2_convergence_rate_le
    polyHyp sqErrorLoss Z1 (Z1Tilde ω) (empiricalLoss polyHyp sqErrorLoss Z2) (Icc (-1 : ℝ) 1)
    T R₀ R θ₀ hR₀ hR hT hUne hU hJ1 hJ1t hΦ θ0 hθ0 hθ0_bd
  obtain ⟨ε₃, C_alg, hε₃, hCalg, halg⟩ := decomposedApproxParam_suboptimality
    polyHyp sqErrorLoss Z1 (Z1Tilde ω) (empiricalLoss polyHyp sqErrorLoss Z2) (Icc (-1 : ℝ) 1)
    T R₀ R θ₀ hR₀ hR hT hUne hU hJ1 hJ1t hΦ θ0 hθ0 hθ0_bd
  refine ⟨θ0, R₀, R, hR₀, hR, hθ0, hθ0_bd, min ε₁ (min ε₂ ε₃), C₁, C_p2, C_alg,
    lt_min hε₁ (lt_min hε₂ hε₃), hC1, hCp2, hCalg, fun ε hε ↦ ?_⟩
  exact (halg ε ⟨hε.1, hε.2.trans (min_le_right _ _ |>.trans (min_le_right _ _))⟩).1

end PolynomialRegressionSystem

end Papers.arxiv_2412_08772
