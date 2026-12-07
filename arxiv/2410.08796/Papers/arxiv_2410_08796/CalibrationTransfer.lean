module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Hegde, Mohamed Adil, Jon Cockayne,
   "Calibrated Computation-Aware Gaussian Processes", arXiv:2410.08796 (v2),
   https://arxiv.org/abs/2410.08796v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Papers.arxiv_2410_08796.GpModel
public import TauCeti.Probability.Moments.Covariance

import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Strong Calibration Transfer for Computation-Aware Gaussian Processes

This module formalizes strong-calibration transfer for computation-aware Gaussian processes
(CAGPs), subspace Woodbury variance cancellation, unconditional first- and second-moment
calibration, and the affine cross-covariance corollary from `arXiv:2410.08796v2`, proved under
standard Lean axioms.

For any measurable probabilistic linear solver (PLS) learning procedure `b ↦ v̂(b)` acting on
`b = y - m₀(X)` (`thm_itergp_calib` and `thm_itergp_calib_posDef_of_isStrictlyPosDef`), both the
cross-covariance identity and strong calibration of `(cagpMean, cagpCov)` hold unconditionally
without any joint-Gaussianity hypothesis because the GP posterior residual `f(X') - gpPostMean y`
is Gaussian and independent of `y`. When generalized from data-only PLS learning procedures to
arbitrary random vectors `vBar : Ω → EuclideanSpace ℝ ι`, strong calibration holds under either
residual independence (`thm_itergp_calib_of_indepResidual`) or joint Gaussianity of
`(f(X'), y, vBar)` (`thm_itergp_calib_of_jointGaussian`, `supplement.tex:203`).

## Main declarations
* `Papers.arxiv_2410_08796.crossCovMatrix`, `SatisfiesCrossCovCond`: coordinate cross-covariance
  matrix and solver cross-covariance condition `Cov(f(X'), v̄) = K(X', X) G⁻¹ Cov(y, v̄)`.
* `Papers.arxiv_2410_08796.posDef_woodbury_subspace`, `posDef_woodbury_subspaceCapacitance`,
  `woodbury_subspace_inv`, `woodbury_subspace_mul_rangeProj`, `woodbury_cagpCov_range_identity`,
  `woodbury_cagpCov_term1_eq`, `woodbury_cagpCov_terms_eq_inv`: subspace Woodbury identities for
  `cagpCov`.
* `Papers.arxiv_2410_08796.crossCovMatrix_gpResidual_plsError_eq_zero_iff`,
  `crossCovMatrix_gpResidual_plsError_eq_zero`, `cagp_first_second_moment_calibrated_of_crossCov`:
  residual uncorrelatedness and moment calibration for arbitrary square-integrable `v̄`.
* `Papers.arxiv_2410_08796.stronglyCalibrated_marginal_of_indepError`,
  `stronglyCalibrated_marginal_of_indepResidual`, `stronglyCalibrated_marginal_of_reparam`:
  Schur-downdate strong-calibration transfer under residual independence.
* `Papers.arxiv_2410_08796.thm_itergp_calib`, `thm_itergp_calib_posDef_of_isStrictlyPosDef`,
  `thm_itergp_calib_of_measurable_map`, `thm_itergp_calib_of_indepResidual`,
  `thm_itergp_calib_of_jointGaussian`, `thm_itergp_calib_posDef_of_jointGaussian`, `corr_cross`,
  `isStronglyCalibrated_cagp_bpls`: strong calibration transfer to CAGP, affine solver corollary,
  and Bayesian PLS specialization.

## Source correspondence
* `\label{def:calib}`, `\label{cond:cross}` (`main.tex:250, 318-319`):
  `ProbabilityTheory.IsStronglyCalibrated`, deterministic `D`, and `SatisfiesCrossCovCond`.
* `\label{eq:range_simpl}`, `\label{eq:already_have_identity}`
  (`supplement.tex:197, 260, 283`): `woodbury_cagpCov_range_identity`,
  `woodbury_cagpCov_term1_eq`, `woodbury_cagpCov_terms_eq_inv`.
* `\label{thm:itergp_calib}` (`main.tex:314-322`, `supplement.tex:148-322`):
  `thm_itergp_calib`, `thm_itergp_calib_posDef_of_isStrictlyPosDef`,
  `thm_itergp_calib_of_measurable_map`, `thm_itergp_calib_of_indepResidual`,
  `thm_itergp_calib_of_jointGaussian`, `thm_itergp_calib_posDef_of_jointGaussian`,
  `crossCovMatrix_gpResidual_plsError_eq_zero`, `cagp_first_second_moment_calibrated_of_crossCov`.
* `\label{corr:cross}` (`main.tex:329-332`, `supplement.tex:326-342`): `corr_cross` and
  `isStronglyCalibrated_cagp_bpls`.

## Formalization Notes
* Display typos in the proof of `\label{thm:itergp_calib}` (`arXiv:2410.08796v2`):
  `supplement.tex:234-235` writes `- 2 Cov(...)` for `+ 2 Cov(...)`, and `supplement.tex:305`
  writes `G⁻¹ k(X', X)` for `k(X', X) G⁻¹` (both terms cancel identically).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2410_08796

/-! ### 1. Cross-Covariance Matrix and Solver Cross-Covariance Condition -/

section CrossCovariance
variable {Ω α β γ : Type*} [MeasurableSpace Ω]

private lemma memLp_eval_of_memLp [Fintype α] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ α}
    {p : ℝ≥0∞} (hX : MemLp X p P) (i : α) : MemLp (fun ω ↦ X ω i) p P := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    hX.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
private lemma memLp_toEuclideanLin [Fintype α] [DecidableEq α] [Fintype γ] {P : Measure Ω}
    (M : Matrix γ α ℝ) {X : Ω → EuclideanSpace ℝ α} (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ M.toEuclideanLin (X ω)) 2 P :=
  (LinearMap.toContinuousLinearMap M.toEuclideanLin).comp_memLp' hX
private lemma integral_toEuclideanLin [Fintype α] [DecidableEq α] [Fintype γ] {P : Measure Ω}
    [IsFiniteMeasure P] (M : Matrix γ α ℝ) {X : Ω → EuclideanSpace ℝ α} (hX : MemLp X 2 P) :
    ∫ ω, M.toEuclideanLin (X ω) ∂P = M.toEuclideanLin (∫ ω, X ω ∂P) :=
  (LinearMap.toContinuousLinearMap M.toEuclideanLin).integral_comp_comm (hX.integrable one_le_two)

/-- Coordinatewise cross-covariance matrix `Cov(X, Y)_{i, j} = cov[X_i, Y_j; P]`. -/
@[expose] def crossCovMatrix (P : Measure Ω) (X : Ω → EuclideanSpace ℝ α)
    (Y : Ω → EuclideanSpace ℝ β) : Matrix α β ℝ :=
  Matrix.of fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P]
/-- Unfolding equation for `crossCovMatrix`. -/
theorem crossCovMatrix_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ α)
    (Y : Ω → EuclideanSpace ℝ β) :
    crossCovMatrix P X Y = Matrix.of fun i j ↦ cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P] := rfl
/-- Entrywise evaluation of `crossCovMatrix`. -/
@[simp] theorem crossCovMatrix_apply (P : Measure Ω) (X : Ω → EuclideanSpace ℝ α)
    (Y : Ω → EuclideanSpace ℝ β) (i : α) (j : β) :
    crossCovMatrix P X Y i j = cov[fun ω ↦ X ω i, fun ω ↦ Y ω j; P] := rfl
/-- Transposing `crossCovMatrix P X Y` swaps the random vector arguments. -/
theorem transpose_crossCovMatrix (P : Measure Ω) (X : Ω → EuclideanSpace ℝ α)
    (Y : Ω → EuclideanSpace ℝ β) : (crossCovMatrix P X Y)ᵀ = crossCovMatrix P Y X := by
  ext j i; simp [covariance_comm]

/-- Self-cross-covariance agrees with `TauCeti.covMatrix` of the pushforward law. -/
theorem crossCovMatrix_self_eq_covMatrix {P : Measure Ω} {X : Ω → EuclideanSpace ℝ α}
    (hX : AEMeasurable X P) : crossCovMatrix P X X = TauCeti.covMatrix (P.map X) := by
  ext i j; rw [crossCovMatrix_apply, TauCeti.covMatrix_apply]
  exact (covariance_map_fun
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ α ↦ z i).aestronglyMeasurable
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ α ↦ z j).aestronglyMeasurable hX).symm
private lemma crossCovMatrix_self_of_hasLaw [Fintype α] [DecidableEq α] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ α} {m : EuclideanSpace ℝ α} {S : Matrix α α ℝ}
    (hX : HasLaw X (multivariateGaussian m S) P) (hS : S.PosSemidef) :
    crossCovMatrix P X X = S := by
  rw [crossCovMatrix_self_eq_covMatrix hX.aemeasurable, hX.map_eq,
    TauCeti.Probability.covMatrix_multivariateGaussian m hS]

/-- Left additivity of `crossCovMatrix` under `MemLp _ 2`. -/
theorem crossCovMatrix_add_left [Fintype α] [Fintype β] {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ X₂ : Ω → EuclideanSpace ℝ α} {Y : Ω → EuclideanSpace ℝ β}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY : MemLp Y 2 P) :
    crossCovMatrix P (fun ω ↦ X₁ ω + X₂ ω) Y = crossCovMatrix P X₁ Y + crossCovMatrix P X₂ Y := by
  ext i j; simp only [crossCovMatrix_apply, Matrix.add_apply, PiLp.add_apply]
  exact covariance_add_left (memLp_eval_of_memLp hX₁ i) (memLp_eval_of_memLp hX₂ i)
    (memLp_eval_of_memLp hY j)
/-- Right additivity of `crossCovMatrix` under `MemLp _ 2`. -/
theorem crossCovMatrix_add_right [Fintype α] [Fintype β] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ α} {Y₁ Y₂ : Ω → EuclideanSpace ℝ β}
    (hX : MemLp X 2 P) (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P) :
    crossCovMatrix P X (fun ω ↦ Y₁ ω + Y₂ ω) = crossCovMatrix P X Y₁ + crossCovMatrix P X Y₂ := by
  rw [← Matrix.transpose_inj, transpose_crossCovMatrix, Matrix.transpose_add,
    transpose_crossCovMatrix, transpose_crossCovMatrix, crossCovMatrix_add_left hY₁ hY₂ hX]
/-- Left subtraction linearity of `crossCovMatrix` under `MemLp _ 2`. -/
theorem crossCovMatrix_sub_left [Fintype α] [Fintype β] {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ X₂ : Ω → EuclideanSpace ℝ α} {Y : Ω → EuclideanSpace ℝ β}
    (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P) (hY : MemLp Y 2 P) :
    crossCovMatrix P (fun ω ↦ X₁ ω - X₂ ω) Y = crossCovMatrix P X₁ Y - crossCovMatrix P X₂ Y := by
  ext i j
  simpa only [crossCovMatrix_apply, Matrix.sub_apply, PiLp.sub_apply] using
    covariance_fun_sub_left (memLp_eval_of_memLp hX₁ i) (memLp_eval_of_memLp hX₂ i)
      (memLp_eval_of_memLp hY j)
/-- Right subtraction linearity of `crossCovMatrix` under `MemLp _ 2`. -/
theorem crossCovMatrix_sub_right [Fintype α] [Fintype β] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → EuclideanSpace ℝ α} {Y₁ Y₂ : Ω → EuclideanSpace ℝ β}
    (hX : MemLp X 2 P) (hY₁ : MemLp Y₁ 2 P) (hY₂ : MemLp Y₂ 2 P) :
    crossCovMatrix P X (fun ω ↦ Y₁ ω - Y₂ ω) = crossCovMatrix P X Y₁ - crossCovMatrix P X Y₂ := by
  rw [← Matrix.transpose_inj, transpose_crossCovMatrix, Matrix.transpose_sub,
    transpose_crossCovMatrix, transpose_crossCovMatrix, crossCovMatrix_sub_left hY₁ hY₂ hX]
/-- Cross-covariance with a deterministic constant on the left vanishes. -/
theorem crossCovMatrix_const_left (P : Measure Ω) [IsProbabilityMeasure P]
    (c : EuclideanSpace ℝ α) (Y : Ω → EuclideanSpace ℝ β) :
    crossCovMatrix P (fun _ ↦ c) Y = 0 := by ext i j; simp [covariance_const_left]
/-- Cross-covariance with a deterministic constant on the right vanishes. -/
theorem crossCovMatrix_const_right (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ α) (c : EuclideanSpace ℝ β) :
    crossCovMatrix P X (fun _ ↦ c) = 0 := by ext i j; simp [covariance_const_right]

/-- Left matrix-multiplication equivariance of `crossCovMatrix` under `MemLp _ 2`. -/
theorem crossCovMatrix_toEuclideanLin_left [Fintype α] [DecidableEq α] [Fintype β]
    {P : Measure Ω} [IsFiniteMeasure P] (M : Matrix γ α ℝ)
    {X : Ω → EuclideanSpace ℝ α} {Y : Ω → EuclideanSpace ℝ β}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    crossCovMatrix P (fun ω ↦ M.toEuclideanLin (X ω)) Y = M * crossCovMatrix P X Y := by
  ext k j
  have hsum : (fun ω ↦ (M.toEuclideanLin (X ω)) k) = fun ω ↦ ∑ i : α, M k i * X ω i := rfl
  rw [crossCovMatrix_apply, hsum,
    covariance_fun_sum_left (fun i ↦ (memLp_eval_of_memLp hX i).const_mul (M k i))
      (memLp_eval_of_memLp hY j), Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [covariance_const_mul_left, crossCovMatrix_apply]
/-- Right matrix-multiplication equivariance of `crossCovMatrix` under `MemLp _ 2`. -/
theorem crossCovMatrix_toEuclideanLin_right [Fintype α] [Fintype β] [DecidableEq β]
    {P : Measure Ω} [IsFiniteMeasure P] (M : Matrix γ β ℝ)
    {X : Ω → EuclideanSpace ℝ α} {Y : Ω → EuclideanSpace ℝ β}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    crossCovMatrix P X (fun ω ↦ M.toEuclideanLin (Y ω)) = crossCovMatrix P X Y * Mᵀ := by
  rw [← Matrix.transpose_inj, transpose_crossCovMatrix,
    crossCovMatrix_toEuclideanLin_left M hY hX, Matrix.transpose_mul, Matrix.transpose_transpose,
    transpose_crossCovMatrix]

private lemma crossCovMatrix_self_toEuclideanLin [Fintype α] [DecidableEq α] [Finite γ]
    {P : Measure Ω} [IsFiniteMeasure P] (M : Matrix γ α ℝ)
    {X : Ω → EuclideanSpace ℝ α} (hX : MemLp X 2 P) :
    crossCovMatrix P (fun ω ↦ M.toEuclideanLin (X ω)) (fun ω ↦ M.toEuclideanLin (X ω)) =
      M * crossCovMatrix P X X * Mᵀ := by
  have _ : Fintype γ := Fintype.ofFinite γ
  rw [crossCovMatrix_toEuclideanLin_left M hX (memLp_toEuclideanLin M hX),
    crossCovMatrix_toEuclideanLin_right M hX hX, ← Matrix.mul_assoc]
private lemma crossCovMatrix_affine_right [Fintype α] [Fintype β] [DecidableEq β] [Finite γ]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : Matrix γ β ℝ) (c : EuclideanSpace ℝ γ)
    {X : Ω → EuclideanSpace ℝ α} {Y : Ω → EuclideanSpace ℝ β}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    crossCovMatrix P X (fun ω ↦ M.toEuclideanLin (Y ω) + c) = crossCovMatrix P X Y * Mᵀ := by
  have _ : Fintype γ := Fintype.ofFinite γ
  rw [crossCovMatrix_add_right hX (memLp_toEuclideanLin M hY) (memLp_const c),
    crossCovMatrix_const_right, add_zero, crossCovMatrix_toEuclideanLin_right M hX hY]
private lemma crossCovMatrix_self_add_of_eq_zero [Fintype α] {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ X₂ : Ω → EuclideanSpace ℝ α} (hX₁ : MemLp X₁ 2 P) (hX₂ : MemLp X₂ 2 P)
    (h0 : crossCovMatrix P X₁ X₂ = 0) :
    crossCovMatrix P (fun ω ↦ X₁ ω + X₂ ω) (fun ω ↦ X₁ ω + X₂ ω) =
      crossCovMatrix P X₁ X₁ + crossCovMatrix P X₂ X₂ := by
  have hsum : MemLp (fun ω ↦ X₁ ω + X₂ ω) 2 P := hX₁.add hX₂
  have h0' : crossCovMatrix P X₂ X₁ = 0 := by
    rw [← Matrix.transpose_inj, transpose_crossCovMatrix, h0, Matrix.transpose_zero]
  rw [crossCovMatrix_add_left hX₁ hX₂ hsum, crossCovMatrix_add_right hX₁ hX₁ hX₂,
    crossCovMatrix_add_right hX₂ hX₁ hX₂, h0, h0', add_zero, zero_add]

/-- Independent square-integrable Euclidean random vectors have zero cross-covariance matrix. -/
theorem crossCovMatrix_eq_zero_of_indepFun [Fintype α] [Fintype β] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ α} {Y : Ω → EuclideanSpace ℝ β}
    (hXY : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) : crossCovMatrix P X Y = 0 := by
  ext i j
  exact (hXY.comp (by fun_prop : Measurable fun z : EuclideanSpace ℝ α ↦ z i)
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ β ↦ z j)).covariance_eq_zero
    (memLp_eval_of_memLp hX i) (memLp_eval_of_memLp hY j)

/-- Cross-covariance condition `Cov(f(X'), v̄) = K(X', X) G⁻¹ Cov(y, v̄)`. -/
@[expose] def SatisfiesCrossCovCond {𝒟 ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (f : 𝒟 → Ω → ℝ) (k : 𝒟 → 𝒟 → ℝ) (X' : κ → 𝒟) (X : ι → 𝒟) (σ : ℝ)
    (y vBar : Ω → EuclideanSpace ℝ ι) : Prop :=
  crossCovMatrix P (fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω) vBar =
    gramMatrix k X' X * (gramian k X σ)⁻¹ * crossCovMatrix P y vBar
/-- Unfolding equation for `SatisfiesCrossCovCond`. -/
theorem satisfiesCrossCovCond_def {𝒟 ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure Ω) (f : 𝒟 → Ω → ℝ) (k : 𝒟 → 𝒟 → ℝ) (X' : κ → 𝒟) (X : ι → 𝒟) (σ : ℝ)
    (y vBar : Ω → EuclideanSpace ℝ ι) :
    SatisfiesCrossCovCond P f k X' X σ y vBar =
      (crossCovMatrix P (fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω) vBar =
        gramMatrix k X' X * (gramian k X σ)⁻¹ * crossCovMatrix P y vBar) := rfl
/-- Equivalence characterization of `SatisfiesCrossCovCond`. -/
@[simp] theorem satisfiesCrossCovCond_iff {𝒟 ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {k : 𝒟 → 𝒟 → ℝ} {X' : κ → 𝒟} {X : ι → 𝒟} {σ : ℝ}
    {y vBar : Ω → EuclideanSpace ℝ ι} :
    SatisfiesCrossCovCond P f k X' X σ y vBar ↔
      crossCovMatrix P (fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω) vBar =
        gramMatrix k X' X * (gramian k X σ)⁻¹ * crossCovMatrix P y vBar := Iff.rfl
end CrossCovariance

/-! ### 2. Subspace Woodbury Variance-Cancellation Identities -/

section WoodburyIdentities

/-- Positive definiteness of the subspace-updated covariance `CBar + A * R * CmR * Rᵀ * Aᵀ`. -/
theorem posDef_woodbury_subspace {m d r : Type*} [Finite m] [Fintype d] [Fintype r]
    {CBar : Matrix m m ℝ} (hCBar : CBar.PosDef) (A : Matrix m d ℝ) (R : Matrix d r ℝ)
    {CmR : Matrix r r ℝ} (hCmR : CmR.PosDef) :
    (CBar + A * R * CmR * Rᵀ * Aᵀ).PosDef := by
  classical
  let _ := Fintype.ofFinite m
  convert hCBar.posDef_add_mul_inv_mul_transpose hCmR.inv (A * R) using 2
  rw [Matrix.nonsing_inv_nonsing_inv CmR ((Matrix.isUnit_iff_isUnit_det CmR).mp hCmR.isUnit),
    Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Positive definiteness of the subspace capacitance matrix
`CmR⁻¹ + Rᵀ * Aᵀ * CBar⁻¹ * A * R`. -/
theorem posDef_woodbury_subspaceCapacitance {m d r : Type*} [Fintype m] [DecidableEq m]
    [Fintype d] [Fintype r] [DecidableEq r]
    {CBar : Matrix m m ℝ} (hCBar : CBar.PosDef) (A : Matrix m d ℝ) (R : Matrix d r ℝ)
    {CmR : Matrix r r ℝ} (hCmR : CmR.PosDef) :
    (CmR⁻¹ + Rᵀ * Aᵀ * CBar⁻¹ * A * R).PosDef := by
  have hrew : CmR⁻¹ + Rᵀ * Aᵀ * CBar⁻¹ * A * R = CmR⁻¹ + (A * R)ᵀ * CBar⁻¹ * (A * R) := by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [hrew]; exact hCBar.posDef_woodburyCapacitance hCmR.inv (A * R)

/-- **Symmetric subspace Woodbury inverse identity**: for positive-definite `CBar` and `CmR`,
`(CBar + A * R * CmR * Rᵀ * Aᵀ)⁻¹ = CBar⁻¹ - CBar⁻¹ * A * R * S⁻¹ * Rᵀ * Aᵀ * CBar⁻¹` where
`S = CmR⁻¹ + Rᵀ * Aᵀ * CBar⁻¹ * A * R`. -/
theorem woodbury_subspace_inv {m d r : Type*} [Fintype m] [DecidableEq m]
    [Fintype d] [Fintype r] [DecidableEq r]
    {CBar : Matrix m m ℝ} (hCBar : CBar.PosDef) (A : Matrix m d ℝ) (R : Matrix d r ℝ)
    {CmR : Matrix r r ℝ} (hCmR : CmR.PosDef) :
    (CBar + A * R * CmR * Rᵀ * Aᵀ)⁻¹ =
      CBar⁻¹ - CBar⁻¹ * A * R * (CmR⁻¹ + Rᵀ * Aᵀ * CBar⁻¹ * A * R)⁻¹ * Rᵀ * Aᵀ * CBar⁻¹ := by
  have hrew : CBar + A * R * CmR * Rᵀ * Aᵀ = CBar + (A * R) * (CmR⁻¹)⁻¹ * (A * R)ᵀ := by
    rw [Matrix.nonsing_inv_nonsing_inv CmR ((Matrix.isUnit_iff_isUnit_det CmR).mp hCmR.isUnit),
      Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hrew, hCBar.woodbury_inv hCmR.inv (A * R), Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- **Subspace Woodbury range-projection identity**:
`(CBar + A * R * CmR * Rᵀ * Aᵀ)⁻¹ * A * (R * Rᵀ) = CBar⁻¹ * A * R * S⁻¹ * CmR⁻¹ * Rᵀ`. -/
theorem woodbury_subspace_mul_rangeProj {m d r : Type*} [Fintype m] [DecidableEq m]
    [Fintype d] [Fintype r] [DecidableEq r]
    {CBar : Matrix m m ℝ} (hCBar : CBar.PosDef) (A : Matrix m d ℝ) (R : Matrix d r ℝ)
    {CmR : Matrix r r ℝ} (hCmR : CmR.PosDef) :
    (CBar + A * R * CmR * Rᵀ * Aᵀ)⁻¹ * A * (R * Rᵀ) =
      CBar⁻¹ * A * R * (CmR⁻¹ + Rᵀ * Aᵀ * CBar⁻¹ * A * R)⁻¹ * CmR⁻¹ * Rᵀ := by
  set S : Matrix r r ℝ := CmR⁻¹ + Rᵀ * Aᵀ * CBar⁻¹ * A * R
  have hS_det : IsUnit S.det :=
    (Matrix.isUnit_iff_isUnit_det S).mp
      (posDef_woodbury_subspaceCapacitance hCBar A R hCmR).isUnit
  have hsub : S - Rᵀ * Aᵀ * CBar⁻¹ * A * R = CmR⁻¹ := by dsimp [S]; rw [add_sub_cancel_right]
  calc (CBar + A * R * CmR * Rᵀ * Aᵀ)⁻¹ * A * (R * Rᵀ)
      = (CBar⁻¹ - CBar⁻¹ * A * R * S⁻¹ * Rᵀ * Aᵀ * CBar⁻¹) * A * (R * Rᵀ) := by
          rw [woodbury_subspace_inv hCBar A R hCmR]
    _ = CBar⁻¹ * A * R * (1 - S⁻¹ * (Rᵀ * Aᵀ * CBar⁻¹ * A * R)) * Rᵀ := by
          rw [Matrix.sub_mul, Matrix.sub_mul]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = CBar⁻¹ * A * R * (S⁻¹ * S - S⁻¹ * (Rᵀ * Aᵀ * CBar⁻¹ * A * R)) * Rᵀ := by
          rw [Matrix.nonsing_inv_mul S hS_det]
    _ = CBar⁻¹ * A * R * (S⁻¹ * (S - Rᵀ * Aᵀ * CBar⁻¹ * A * R)) * Rᵀ := by rw [← Matrix.mul_sub]
    _ = CBar⁻¹ * A * R * S⁻¹ * CmR⁻¹ * Rᵀ := by rw [hsub]; simp only [Matrix.mul_assoc]

private lemma cfcSqrt_conj_self_and_inv {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * S * (CFC.sqrt S)⁻¹ = 1 ∧ CFC.sqrt S * S⁻¹ * CFC.sqrt S = 1 := by
  set C := CFC.sqrt S
  have hunit : IsUnit C.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hS.isStrictlyPositive.isUnit_cfcSqrt S)
  have hsq : C * C = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have h1 : C⁻¹ * S * C⁻¹ = 1 := by
    rw [← hsq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul C hunit, Matrix.one_mul,
      Matrix.mul_nonsing_inv C hunit]
  have hinv : S⁻¹ = C⁻¹ * C⁻¹ := Matrix.inv_eq_left_inv (by
    rw [← hsq, Matrix.mul_assoc C⁻¹, ← Matrix.mul_assoc C⁻¹ C C,
      Matrix.nonsing_inv_mul C hunit, Matrix.one_mul, Matrix.nonsing_inv_mul C hunit])
  refine ⟨h1, ?_⟩
  rw [hinv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hunit, Matrix.one_mul,
    Matrix.nonsing_inv_mul C hunit]
private lemma cagpCov_eq_gpPostCov_add_range {𝒟 ι κ r q : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q] {k : 𝒟 → 𝒟 → ℝ} {X : ι → 𝒟}
    {X' : κ → 𝒟} {σ : ℝ} {D : Matrix ι ι ℝ} (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    {R : Matrix ι r ℝ} {N : Matrix ι q ℝ} (hRNB : ((gramian k X σ)⁻¹ - D).IsRangeNullBasis R N) :
    cagpCov k X' X D = gpPostCov k X X' σ +
      gramMatrix k X' X * R * (Rᵀ * ((gramian k X σ)⁻¹ - D) * R) * Rᵀ * (gramMatrix k X' X)ᵀ := by
  conv_lhs =>
    rw [cagpCov_eq_gpPostCov_add k X X' σ D,
      ← hRNB.range_mul_transpose_self hCm.isHermitian.isSymm]
  simp only [Matrix.mul_assoc]
variable {𝒟 ι κ r q : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Subspace Woodbury range-projection identity
`cagpCov⁻¹ * K(X', X) * (R * Rᵀ) = gpPostCov⁻¹ * K(X', X) * R * S⁻¹ * CmR⁻¹ * Rᵀ`. -/
theorem woodbury_cagpCov_range_identity [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
    {k : 𝒟 → 𝒟 → ℝ} {X : ι → 𝒟} {X' : κ → 𝒟} {σ : ℝ} {D : Matrix ι ι ℝ}
    (hCBar : (gpPostCov k X X' σ).PosDef) (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    {R : Matrix ι r ℝ} {N : Matrix ι q ℝ} (hRNB : ((gramian k X σ)⁻¹ - D).IsRangeNullBasis R N) :
    let CmR := Rᵀ * ((gramian k X σ)⁻¹ - D) * R; let A := gramMatrix k X' X
    (cagpCov k X' X D)⁻¹ * A * (R * Rᵀ) = (gpPostCov k X X' σ)⁻¹ * A * R *
      (CmR⁻¹ + Rᵀ * Aᵀ * (gpPostCov k X X' σ)⁻¹ * A * R)⁻¹ * CmR⁻¹ * Rᵀ := by
  intro CmR A; rw [cagpCov_eq_gpPostCov_add_range hCm hRNB]
  exact woodbury_subspace_mul_rangeProj hCBar A R (hRNB.posDef_range hCm)

/-- Subspace Woodbury expansion of `cagpCov⁻¹ * gpPostCov * cagpCov⁻¹` along any orthonormal
range–nullspace basis `(R, N)` of `G⁻¹ - D`. -/
theorem woodbury_cagpCov_term1_eq [Fintype r] [DecidableEq r] [Fintype q] [DecidableEq q]
    {k : 𝒟 → 𝒟 → ℝ} {X : ι → 𝒟} {X' : κ → 𝒟} {σ : ℝ} {D : Matrix ι ι ℝ}
    (hCBar : (gpPostCov k X X' σ).PosDef) (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    {R : Matrix ι r ℝ} {N : Matrix ι q ℝ} (hRNB : ((gramian k X σ)⁻¹ - D).IsRangeNullBasis R N) :
    let CmR := Rᵀ * ((gramian k X σ)⁻¹ - D) * R; let A := gramMatrix k X' X
    let S := CmR⁻¹ + Rᵀ * Aᵀ * (gpPostCov k X X' σ)⁻¹ * A * R
    (cagpCov k X' X D)⁻¹ * gpPostCov k X X' σ * (cagpCov k X' X D)⁻¹ = (cagpCov k X' X D)⁻¹ -
      (gpPostCov k X X' σ)⁻¹ * A * R * S⁻¹ * CmR⁻¹ * S⁻¹ * Rᵀ * Aᵀ * (gpPostCov k X X' σ)⁻¹ := by
  intro CmR A S
  set CBar := gpPostCov k X X' σ; set KR : Matrix κ r ℝ := A * R
  set Q : Matrix κ κ ℝ := CBar⁻¹ * KR * S⁻¹ * KRᵀ * CBar⁻¹
  have hCmR : CmR.PosDef := hRNB.posDef_range hCm
  have hCBar_det : IsUnit CBar.det := (Matrix.isUnit_iff_isUnit_det _).mp hCBar.isUnit
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_woodbury_subspaceCapacitance hCBar A R hCmR).isUnit
  have hinv : (cagpCov k X' X D)⁻¹ = CBar⁻¹ - Q := by
    rw [cagpCov_eq_gpPostCov_add_range hCm hRNB, woodbury_subspace_inv hCBar A R hCmR]
    dsimp only [Q, S, KR, CBar]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  have hKRC : KRᵀ * CBar⁻¹ * KR = S - CmR⁻¹ := by
    dsimp only [S, KR, CBar]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]; abel
  have hquad : Q * CBar * Q = Q - CBar⁻¹ * KR * S⁻¹ * CmR⁻¹ * S⁻¹ * KRᵀ * CBar⁻¹ := by
    have hc1 : Q * CBar = CBar⁻¹ * KR * S⁻¹ * KRᵀ := by
      dsimp only [Q]
      rw [Matrix.mul_assoc _ CBar⁻¹ CBar, Matrix.nonsing_inv_mul _ hCBar_det, Matrix.mul_one]
    have hmid : Q * CBar * Q = CBar⁻¹ * KR * (S⁻¹ * (S - CmR⁻¹) * S⁻¹) * KRᵀ * CBar⁻¹ := by
      rw [← hKRC, hc1]; dsimp only [Q]; simp only [Matrix.mul_assoc]
    rw [hmid, Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
    dsimp only [Q]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hQC : Q * CBar * CBar⁻¹ = Q := by
    rw [Matrix.mul_assoc Q CBar CBar⁻¹, Matrix.mul_nonsing_inv _ hCBar_det, Matrix.mul_one]
  rw [hinv, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.nonsing_inv_mul _ hCBar_det, Matrix.one_mul, Matrix.one_mul, hQC, hquad]
  dsimp only [KR]; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]; abel

/-- Sum of the GP-residual variance term `(1)` and PLS-error variance term `(2)` equals
`cagpCov⁻¹`, and conjugating by `CFC.sqrt cagpCov` or `(CFC.sqrt cagpCov)⁻¹` yields `1`. -/
theorem woodbury_cagpCov_terms_eq_inv {k : 𝒟 → 𝒟 → ℝ} {X : ι → 𝒟} {X' : κ → 𝒟}
    {σ : ℝ} {D : Matrix ι ι ℝ} (hCBar : (gpPostCov k X X' σ).PosDef)
    (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef) :
    let Ctilde := cagpCov k X' X D; let CBar := gpPostCov k X X' σ
    let A := gramMatrix k X' X; let Cm := (gramian k X σ)⁻¹ - D
    (Ctilde⁻¹ * CBar * Ctilde⁻¹ + Ctilde⁻¹ * (A * Cm * Aᵀ) * Ctilde⁻¹ = Ctilde⁻¹) ∧
      (CFC.sqrt Ctilde *
          (Ctilde⁻¹ * CBar * Ctilde⁻¹ + Ctilde⁻¹ * (A * Cm * Aᵀ) * Ctilde⁻¹) *
          CFC.sqrt Ctilde = 1) ∧
      ((CFC.sqrt Ctilde)⁻¹ * CBar * (CFC.sqrt Ctilde)⁻¹ +
          (CFC.sqrt Ctilde)⁻¹ * (A * Cm * Aᵀ) * (CFC.sqrt Ctilde)⁻¹ = 1) := by
  intro Ctilde CBar A Cm
  have hCtilde : Ctilde.PosDef := posDef_cagpCov hCBar hCm
  have hdet : IsUnit Ctilde.det := (Matrix.isUnit_iff_isUnit_det _).mp hCtilde.isUnit
  have hsum_cov : CBar + A * Cm * Aᵀ = Ctilde := (cagpCov_eq_gpPostCov_add k X X' σ D).symm
  have h1 : Ctilde⁻¹ * CBar * Ctilde⁻¹ + Ctilde⁻¹ * (A * Cm * Aᵀ) * Ctilde⁻¹ = Ctilde⁻¹ := by
    rw [← Matrix.add_mul, ← Matrix.mul_add, hsum_cov, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mul]
  have hsqrt := cfcSqrt_conj_self_and_inv hCtilde
  refine ⟨h1, by rw [h1]; exact hsqrt.2, ?_⟩
  rw [← Matrix.add_mul, ← Matrix.mul_add, hsum_cov]; exact hsqrt.1

end WoodburyIdentities

/-! ### 3. Residual Cross-Covariance Vanishing and Moment Calibration -/

section MomentAndCalibrationTransfer

/-- Schur-downdate strong-calibration transfer under independence between the regression residual
`fTest - (mTest + K_cross * G⁻¹ * (y - mObs))` and the latent calibration error
`vBar - G⁻¹ * (y - mObs)`. -/
theorem stronglyCalibrated_marginal_of_indepError
    {Ω m d : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]
    {P : Measure Ω}
    {fTest : Ω → EuclideanSpace ℝ m} {y vBar : Ω → EuclideanSpace ℝ d}
    {G : Matrix d d ℝ} {K_test : Matrix m m ℝ} {K_cross : Matrix m d ℝ}
    {mTest : EuclideanSpace ℝ m} {mObs : EuclideanSpace ℝ d} {D : Matrix d d ℝ}
    (hCBar : (K_test - K_cross * G⁻¹ * K_crossᵀ).PosSemidef)
    (hCm : (G⁻¹ - D).PosSemidef)
    (hr : HasLaw
      (fun ω ↦ fTest ω - (mTest + K_cross.toEuclideanLin (G⁻¹.toEuclideanLin (y ω - mObs))))
      (multivariateGaussian 0 (K_test - K_cross * G⁻¹ * K_crossᵀ)) P)
    (hindep : IndepFun
      (fun ω ↦ fTest ω - (mTest + K_cross.toEuclideanLin (G⁻¹.toEuclideanLin (y ω - mObs))))
      (fun ω ↦ vBar ω - G⁻¹.toEuclideanLin (y ω - mObs)) P)
    (hcal : IsStronglyCalibrated P (fun ω ↦ G⁻¹.toEuclideanLin (y ω - mObs)) vBar (G⁻¹ - D)) :
    IsStronglyCalibrated P fTest (fun ω ↦ mTest + K_cross.toEuclideanLin (vBar ω))
      (K_test - K_cross * D * K_crossᵀ) := by
  have _ : IsProbabilityMeasure P := hr.isProbabilityMeasure
  set uStarY : Ω → EuclideanSpace ℝ d := fun ω ↦ G⁻¹.toEuclideanLin (y ω - mObs)
  set CBar : Matrix m m ℝ := K_test - K_cross * G⁻¹ * K_crossᵀ
  set Cm : Matrix d d ℝ := G⁻¹ - D
  have hδ : HasLaw (fun ω ↦ vBar ω - uStarY ω) (multivariateGaussian 0 Cm) P :=
    (isStronglyCalibrated_iff_sub_hasLaw hCm).mp hcal
  have hKδ :
      HasLaw (fun ω ↦ (-K_cross).toEuclideanLin (vBar ω - uStarY ω))
        (multivariateGaussian 0 (K_cross * Cm * K_crossᵀ)) P := by
    have haff :
        HasLaw (fun x : EuclideanSpace ℝ d ↦ (-K_cross).toEuclideanLin x + 0)
          (multivariateGaussian ((-K_cross).toEuclideanLin 0 + 0)
            ((-K_cross) * Cm * (-K_cross)ᵀ))
          (multivariateGaussian 0 Cm) :=
      ⟨by fun_prop, TauCeti.Probability.map_affine_multivariateGaussian 0 hCm (-K_cross) 0⟩
    have hcov : (-K_cross) * Cm * (-K_cross)ᵀ = K_cross * Cm * K_crossᵀ := by
      simp only [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [hcov, add_zero, map_zero] at haff
    simpa only [add_zero] using haff.fun_comp hδ
  have hindK : IndepFun
      (fun ω ↦ fTest ω - (mTest + K_cross.toEuclideanLin (uStarY ω)))
      (fun ω ↦ (-K_cross).toEuclideanLin (vBar ω - uStarY ω)) P :=
    hindep.comp measurable_id (by fun_prop)
  have hKCm_psd : (K_cross * Cm * K_crossᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hCm.mul_mul_conjTranspose_same K_cross
  have hsum := hindK.hasLaw_add_multivariateGaussian_zero hr hKδ hCBar hKCm_psd
  have hcov_eq : CBar + K_cross * Cm * K_crossᵀ = K_test - K_cross * D * K_crossᵀ := by
    simp only [CBar, Cm, Matrix.mul_sub, Matrix.sub_mul]; abel
  have htot_psd : (K_test - K_cross * D * K_crossᵀ).PosSemidef :=
    hcov_eq ▸ hCBar.add hKCm_psd
  rw [hcov_eq] at hsum
  have hsub_eq :
      (fun ω ↦ fTest ω - (mTest + K_cross.toEuclideanLin (vBar ω))) =
      ((fun ω ↦ fTest ω - (mTest + K_cross.toEuclideanLin (uStarY ω))) +
        fun ω ↦ (-K_cross).toEuclideanLin (vBar ω - uStarY ω)) := by
    ext ω; simp only [Pi.add_apply, map_neg, map_sub, LinearMap.neg_apply]; abel_nf
  have hlaw_sub := hsum.congr (Filter.Eventually.of_forall (congrFun hsub_eq))
  exact (isStronglyCalibrated_symm htot_psd).mpr
    ((isStronglyCalibrated_iff_sub_hasLaw htot_psd).mpr hlaw_sub)

/-- Schur-downdate strong-calibration transfer when `(y, vBar)` is independent of the Gaussian
regression residual `fTest - (mTest + K_cross * G⁻¹ * (y - mObs))`. -/
theorem stronglyCalibrated_marginal_of_indepResidual
    {Ω m d : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]
    {P : Measure Ω}
    {fTest : Ω → EuclideanSpace ℝ m} {y vBar : Ω → EuclideanSpace ℝ d}
    {G : Matrix d d ℝ} {K_test : Matrix m m ℝ} {K_cross : Matrix m d ℝ}
    {mTest : EuclideanSpace ℝ m} {mObs : EuclideanSpace ℝ d} {D : Matrix d d ℝ}
    (hCBar : (K_test - K_cross * G⁻¹ * K_crossᵀ).PosSemidef)
    (hCm : (G⁻¹ - D).PosSemidef)
    (hr : HasLaw
      (fun ω ↦ fTest ω - (mTest + K_cross.toEuclideanLin (G⁻¹.toEuclideanLin (y ω - mObs))))
      (multivariateGaussian 0 (K_test - K_cross * G⁻¹ * K_crossᵀ)) P)
    (hindep : IndepFun
      (fun ω ↦ fTest ω - (mTest + K_cross.toEuclideanLin (G⁻¹.toEuclideanLin (y ω - mObs))))
      (fun ω ↦ (y ω, vBar ω)) P)
    (hcal : IsStronglyCalibrated P (fun ω ↦ G⁻¹.toEuclideanLin (y ω - mObs)) vBar (G⁻¹ - D)) :
    IsStronglyCalibrated P fTest (fun ω ↦ mTest + K_cross.toEuclideanLin (vBar ω))
      (K_test - K_cross * D * K_crossᵀ) :=
  stronglyCalibrated_marginal_of_indepError hCBar hCm hr
    (hindep.comp measurable_id (by
      fun_prop : Measurable fun p : EuclideanSpace ℝ d × EuclideanSpace ℝ d ↦
        p.2 - G⁻¹.toEuclideanLin (p.1 - mObs)))
    hcal

/-- Schur-downdate strong-calibration transfer for measurable observation-dependent maps
`vBar : EuclideanSpace ℝ d → EuclideanSpace ℝ d`. -/
theorem stronglyCalibrated_marginal_of_reparam
    {Ω m d : Type*} [MeasurableSpace Ω] [Fintype m] [DecidableEq m] [Fintype d] [DecidableEq d]
    {P : Measure Ω}
    {fTest : Ω → EuclideanSpace ℝ m} {y : Ω → EuclideanSpace ℝ d}
    {G : Matrix d d ℝ} {K_test : Matrix m m ℝ} {K_cross : Matrix m d ℝ}
    {mTest : EuclideanSpace ℝ m} {mObs : EuclideanSpace ℝ d} {D : Matrix d d ℝ}
    {vBar : EuclideanSpace ℝ d → EuclideanSpace ℝ d} (hvBar : Measurable vBar)
    (hCBar : (K_test - K_cross * G⁻¹ * K_crossᵀ).PosSemidef)
    (hCm : (G⁻¹ - D).PosSemidef)
    (hr : HasLaw
      (fun ω ↦ fTest ω - (mTest + K_cross.toEuclideanLin (G⁻¹.toEuclideanLin (y ω - mObs))))
      (multivariateGaussian 0 (K_test - K_cross * G⁻¹ * K_crossᵀ)) P)
    (hindep : IndepFun
      (fun ω ↦ fTest ω - (mTest + K_cross.toEuclideanLin (G⁻¹.toEuclideanLin (y ω - mObs)))) y P)
    (hcal : IsStronglyCalibrated P
      (fun ω ↦ G⁻¹.toEuclideanLin (y ω - mObs)) (fun ω ↦ vBar (y ω)) (G⁻¹ - D)) :
    IsStronglyCalibrated P fTest (fun ω ↦ mTest + K_cross.toEuclideanLin (vBar (y ω)))
      (K_test - K_cross * D * K_crossᵀ) :=
  stronglyCalibrated_marginal_of_indepResidual hCBar hCm hr
    (hindep.comp measurable_id (measurable_id.prodMk hvBar)) hcal

private lemma gpPostMean_eq_affine {𝒟 ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (k : 𝒟 → 𝒟 → ℝ) (m₀ : 𝒟 → ℝ) (X : ι → 𝒟) (X' : κ → 𝒟) (σ : ℝ) (y : EuclideanSpace ℝ ι) :
    gpPostMean k m₀ X X' σ y =
      (vecOn m₀ X' - (gramMatrix k X' X * (gramian k X σ)⁻¹).toEuclideanLin (vecOn m₀ X)) +
        (gramMatrix k X' X * (gramian k X σ)⁻¹).toEuclideanLin y := by
  have hmul := DFunLike.congr_fun
    (Matrix.toLpLin_mul 2 2 2 (gramMatrix k X' X) (gramian k X σ)⁻¹) (y - vecOn m₀ X)
  rw [gpPostMean_def, vStar_def, ← LinearMap.comp_apply, ← hmul, map_sub]; abel

private lemma hasGaussianLaw_affine {Ω E F : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} {X : Ω → E} (hX : HasGaussianLaw X P) (L : E →L[ℝ] F) (c : F) :
    HasGaussianLaw (fun ω ↦ L (X ω) + c) P := by
  have hLX : HasGaussianLaw (fun ω ↦ L (X ω)) P := hX.map_fun L
  have _ : IsGaussian (P.map (fun ω ↦ L (X ω))) := hLX.isGaussian_map
  have hmeas : Measurable (fun y : F ↦ y + c) := by fun_prop
  refine ⟨hmeas.comp_aemeasurable hLX.aemeasurable, ?_⟩
  have hcomp : (fun ω ↦ L (X ω) + c) = (fun y : F ↦ y + c) ∘ (fun ω ↦ L (X ω)) := rfl
  rw [hcomp, ← hmeas.aemeasurable.map_map_of_aemeasurable hLX.aemeasurable]; infer_instance

private lemma indepFun_of_hasGaussianLaw_crossCovMatrix_eq_zero {Ω α β : Type*}
    [MeasurableSpace Ω] [Finite α] [Finite β] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ α} {Y : Ω → EuclideanSpace ℝ β}
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (hcov : crossCovMatrix P X Y = 0) :
    IndepFun X Y P := by
  have _ : Fintype α := Fintype.ofFinite α; have _ : Fintype β := Fintype.ofFinite β
  have hpi : HasGaussianLaw (fun ω ↦ (fun i ↦ X ω i, fun j ↦ Y ω j)) P :=
    hXY.map_equiv_fun (.prodCongr (PiLp.continuousLinearEquiv 2 ℝ (fun _ : α ↦ ℝ))
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : β ↦ ℝ)))
  have hind_pi : IndepFun (fun ω i ↦ X ω i) (fun ω j ↦ Y ω j) P :=
    hpi.indepFun_of_covariance_eval fun i j ↦ by
      simpa only [crossCovMatrix_apply, Matrix.zero_apply] using congrFun (congrFun hcov i) j
  simpa only [Function.comp_def, WithLp.toLp_ofLp] using
    hind_pi.comp (by fun_prop : Measurable (WithLp.toLp 2 : (α → ℝ) → EuclideanSpace ℝ α))
      (by fun_prop : Measurable (WithLp.toLp 2 : (β → ℝ) → EuclideanSpace ℝ β))

private lemma indepFun_fX_of_joint {𝒟 ι κ Ω : Type*} [Finite ι] [Finite κ] [MeasurableSpace Ω]
    {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {X' : κ → 𝒟} {X : ι → 𝒟} {ζ : Ω → EuclideanSpace ℝ ι}
    (hindep : IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) ζ P) :
    IndepFun (fun ω ↦ WithLp.toLp 2 fun i ↦ f (X i) ω) ζ P := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have _ : Fintype κ := Fintype.ofFinite κ
  exact hindep.comp
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ (κ ⊕ ι) ↦ WithLp.toLp 2 fun i ↦ z (.inr i))
    measurable_id

private lemma memLp_gpPostMean_sub {𝒟 ι κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [MeasurableSpace Ω] {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {m₀ : 𝒟 → ℝ} {k : 𝒟 → 𝒟 → ℝ}
    {X' : κ → 𝒟} {X : ι → 𝒟} {ζ : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hGP : IsMeanCovGaussianProcess f m₀ k P)
    (hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) ζ P)
    (hσ : σ ≠ 0) :
    MemLp (fun ω ↦ gpPostMean k m₀ X X' σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω) -
      WithLp.toLp 2 fun j ↦ f (X' j) ω) 2 P := by
  classical
  have hres := (gpResidual_hasLaw_and_indep hGP hζ hindep hσ).1.hasGaussianLaw.memLp_two.neg
  have hneg : -(fun ω ↦ (WithLp.toLp 2 fun j ↦ f (X' j) ω) -
      gpPostMean k m₀ X X' σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω)) =
    fun ω ↦ gpPostMean k m₀ X X' σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω) -
      WithLp.toLp 2 fun j ↦ f (X' j) ω := by ext ω j; simp [neg_sub]
  exact hneg ▸ hres

section FiniteKappa

variable {𝒟 ι κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Finite κ] [MeasurableSpace Ω]
  {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {m₀ : 𝒟 → ℝ} {k : 𝒟 → 𝒟 → ℝ}
  {X' : κ → 𝒟} {X : ι → 𝒟} {ζ vBar : Ω → EuclideanSpace ℝ ι} {σ : ℝ} {D : Matrix ι ι ℝ}
  (hGP : IsMeanCovGaussianProcess f m₀ k P)
  (hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
  (hindep : IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) ζ P)

include hGP hζ hindep

private lemma hasGaussianLaw_fX'_y :
    HasGaussianLaw (fun ω ↦ (WithLp.toLp 2 fun j ↦ f (X' j) ω,
      (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω)) P := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (hasLaw_fX'_y hGP hζ hindep).hasGaussianLaw.map_equiv_fun EuclideanSpace.sumEquivProd

private lemma crossCovMatrix_fX'_y_and_yy :
    let y := fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω
    let fX' := fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω
    crossCovMatrix P fX' y = gramMatrix k X' X ∧ crossCovMatrix P y y = gramian k X σ := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  intro y fX'
  have _ : IsProbabilityMeasure P := hζ.isProbabilityMeasure
  set fX : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 fun i ↦ f (X i) ω
  have hfX'_mem : MemLp fX' 2 P := (hGP.hasLaw_toLp X').hasGaussianLaw.memLp_two
  have hfX_mem : MemLp fX 2 P := (hGP.hasLaw_toLp X).hasGaussianLaw.memLp_two
  have hζ_mem : MemLp ζ 2 P := hζ.hasGaussianLaw.memLp_two
  have hind_fX' : IndepFun fX' ζ P := hindep.comp
    (by fun_prop : Measurable fun z : EuclideanSpace ℝ (κ ⊕ ι) ↦ WithLp.toLp 2 fun j ↦ z (.inl j))
    measurable_id
  have hind_fX : IndepFun fX ζ P := indepFun_fX_of_joint hindep
  have hcov_f_fX : crossCovMatrix P fX' fX = gramMatrix k X' X :=
    Matrix.ext fun j i ↦ hGP.covariance_eq (X' j) (X i)
  have hcov_fX_fX : crossCovMatrix P fX fX = gramMatrix k X X :=
    Matrix.ext fun i₁ i₂ ↦ hGP.covariance_eq (X i₁) (X i₂)
  refine ⟨?_, ?_⟩
  · rw [crossCovMatrix_add_right hfX'_mem hfX_mem hζ_mem, hcov_f_fX,
      crossCovMatrix_eq_zero_of_indepFun hind_fX' hfX'_mem hζ_mem, add_zero]
  · rw [crossCovMatrix_self_add_of_eq_zero hfX_mem hζ_mem
        (crossCovMatrix_eq_zero_of_indepFun hind_fX hfX_mem hζ_mem), hcov_fX_fX,
      crossCovMatrix_self_of_hasLaw hζ (Matrix.PosSemidef.one.smul (sq_nonneg σ))]
    rfl

variable (hσ : σ ≠ 0)
include hσ

private lemma memLp_vBar_of_isStronglyCalibrated
    (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    (hPLS : IsStronglyCalibrated P
      (fun ω ↦ vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
      vBar ((gramian k X σ)⁻¹ - D)) : MemLp vBar 2 P := by
  set v := fun ω ↦ vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω)
  have hδ := ((isStronglyCalibrated_iff_sub_hasLaw hCm).mp hPLS).hasGaussianLaw.memLp_two
  have hv := (corr_cagp_req_prior hGP hζ (indepFun_fX_of_joint hindep) hσ).hasGaussianLaw.memLp_two
  have hsum : ((fun ω ↦ vBar ω - v ω) + v) = vBar := by ext ω i; simp
  exact hsum ▸ hδ.add hv

/-- Under the GP observation model and `MemLp vBar 2 P`, `SatisfiesCrossCovCond` is equivalent
to vanishing cross-covariance between `gpPostMean y - f(X')` and `v̄ - v⋆(y)`. -/
theorem crossCovMatrix_gpResidual_plsError_eq_zero_iff (hvBar : MemLp vBar 2 P) :
    let y := fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω
    let fX' := fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω
    SatisfiesCrossCovCond P f k X' X σ y vBar ↔
      crossCovMatrix P (fun ω ↦ gpPostMean k m₀ X X' σ (y ω) - fX' ω)
        (fun ω ↦ vBar ω - vStar k X m₀ σ (y ω)) = 0 := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  intro y fX'
  set v := fun ω ↦ vStar k X m₀ σ (y ω); set mBar := fun ω ↦ gpPostMean k m₀ X X' σ (y ω)
  have hres := gpResidual_hasLaw_and_indep hGP hζ hindep hσ
  have _ : IsProbabilityMeasure P := hres.1.isProbabilityMeasure
  have hG_fy := hasGaussianLaw_fX'_y hGP hζ hindep
  have hv_mem : MemLp v 2 P :=
    (corr_cagp_req_prior hGP hζ (indepFun_fX_of_joint hindep) hσ).hasGaussianLaw.memLp_two
  have he₁_mem : MemLp (fun ω ↦ mBar ω - fX' ω) 2 P := memLp_gpPostMean_sub hGP hζ hindep hσ
  have hind_e₁_v : IndepFun (fun ω ↦ mBar ω - fX' ω) v P := by
    have hneg : (fun ω ↦ mBar ω - fX' ω) =
        (fun x : EuclideanSpace ℝ κ ↦ -x) ∘ (fun ω ↦ fX' ω - mBar ω) := by ext ω j; simp [neg_sub]
    rw [hneg]; exact hres.2.2.1.comp measurable_neg measurable_id
  let B : Matrix κ ι ℝ := gramMatrix k X' X * (gramian k X σ)⁻¹
  let c : EuclideanSpace ℝ κ := vecOn m₀ X' - B.toEuclideanLin (vecOn m₀ X)
  have hmBar_eq : mBar = fun ω ↦ c + B.toEuclideanLin (y ω) := funext fun ω ↦
    gpPostMean_eq_affine k m₀ X X' σ (y ω)
  have hBy_mem : MemLp (fun ω ↦ B.toEuclideanLin (y ω)) 2 P :=
    memLp_toEuclideanLin B hG_fy.snd.memLp_two
  rw [satisfiesCrossCovCond_iff, crossCovMatrix_sub_right he₁_mem hvBar hv_mem,
    crossCovMatrix_eq_zero_of_indepFun hind_e₁_v he₁_mem hv_mem, sub_zero,
    crossCovMatrix_sub_left (hmBar_eq ▸ (memLp_const c).add hBy_mem) hG_fy.fst.memLp_two hvBar,
    hmBar_eq, crossCovMatrix_add_left (memLp_const c) hBy_mem hvBar, crossCovMatrix_const_left,
    zero_add, crossCovMatrix_toEuclideanLin_left B hG_fy.snd.memLp_two hvBar, sub_eq_zero,
    eq_comm]

/-- Under `SatisfiesCrossCovCond` and `MemLp vBar 2 P`, `gpPostMean y - f(X')` and `v̄ - v⋆(y)`
have zero cross-covariance matrix. -/
theorem crossCovMatrix_gpResidual_plsError_eq_zero (hvBar : MemLp vBar 2 P)
    (hCross : SatisfiesCrossCovCond P f k X' X σ
      (fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω) vBar) :
    crossCovMatrix P
      (fun ω ↦ gpPostMean k m₀ X X' σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω) -
        WithLp.toLp 2 fun j ↦ f (X' j) ω)
      (fun ω ↦ vBar ω - vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω)) = 0 :=
  (crossCovMatrix_gpResidual_plsError_eq_zero_iff hGP hζ hindep hσ hvBar).mp hCross

/-- Independence between `f(X') - gpPostMean y` and `(y, v̄)` implies `SatisfiesCrossCovCond`
for any square-integrable `v̄`. -/
theorem satisfiesCrossCovCond_of_indepResidual (hvBar : MemLp vBar 2 P)
    (hindRes : IndepFun (fun ω ↦ (WithLp.toLp 2 fun j ↦ f (X' j) ω) -
        gpPostMean k m₀ X X' σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
      (fun ω ↦ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω, vBar ω)) P) :
    SatisfiesCrossCovCond P f k X' X σ
      (fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω) vBar := by
  classical
  have _ : Fintype κ := Fintype.ofFinite κ
  set y := fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω
  set fX' := fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω
  have h1 : (fun ω ↦ gpPostMean k m₀ X X' σ (y ω) - fX' ω) =
      (fun x : EuclideanSpace ℝ κ ↦ -x) ∘ (fun ω ↦ fX' ω - gpPostMean k m₀ X X' σ (y ω)) := by
    ext ω j; simp [neg_sub]
  have h2 : (fun ω ↦ vBar ω - vStar k X m₀ σ (y ω)) =
      (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.2 - vStar k X m₀ σ p.1) ∘
        (fun ω ↦ (y ω, vBar ω)) := rfl
  have hindErr : IndepFun (fun ω ↦ gpPostMean k m₀ X X' σ (y ω) - fX' ω)
      (fun ω ↦ vBar ω - vStar k X m₀ σ (y ω)) P := by
    rw [h1, h2]; exact hindRes.comp measurable_neg (by simp only [vStar_def]; fun_prop)
  have hδ_mem :=
    hvBar.sub (corr_cagp_req_prior hGP hζ (indepFun_fX_of_joint hindep) hσ).hasGaussianLaw.memLp_two
  exact (crossCovMatrix_gpResidual_plsError_eq_zero_iff hGP hζ hindep hσ hvBar).mpr
    (crossCovMatrix_eq_zero_of_indepFun hindErr (memLp_gpPostMean_sub hGP hζ hindep hσ) hδ_mem)

end FiniteKappa

section FintypeKappa

variable {𝒟 ι κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace Ω]
  {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {m₀ : 𝒟 → ℝ} {k : 𝒟 → 𝒟 → ℝ}
  {X' : κ → 𝒟} {X : ι → 𝒟} {ζ vBar : Ω → EuclideanSpace ℝ ι} {σ : ℝ} {D : Matrix ι ι ℝ}
  (hGP : IsMeanCovGaussianProcess f m₀ k P)
  (hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
  (hindep : IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) ζ P)
  (hσ : σ ≠ 0)

include hGP hζ hindep hσ

/-- **First- and second-moment calibration of CAGP without joint Gaussianity**: if `v̄` is
strongly calibrated for `v⋆(y)` with covariance `G⁻¹ - D` (`(G⁻¹ - D).PosSemidef`) and satisfies
`SatisfiesCrossCovCond`, then `cagpMean v̄ - f(X')` has zero expectation and covariance matrix
`cagpCov k X' X D`, and under `(gpPostCov k X X' σ).PosDef` the standardized error has zero
expectation and identity covariance `1`. -/
theorem cagp_first_second_moment_calibrated_of_crossCov
    (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    (hPLS : IsStronglyCalibrated P
      (fun ω ↦ vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
      vBar ((gramian k X σ)⁻¹ - D))
    (hCross : SatisfiesCrossCovCond P f k X' X σ
      (fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω) vBar) :
    let fX' := fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω
    let err := fun ω ↦ cagpMean k m₀ X' X (vBar ω) - fX' ω
    let z := fun ω ↦ (CFC.sqrt (cagpCov k X' X D))⁻¹.toEuclideanLin (err ω)
    (∫ ω, err ω ∂P = 0) ∧ TauCeti.covMatrix (P.map err) = cagpCov k X' X D ∧
      ((gpPostCov k X X' σ).PosDef → (∫ ω, z ω ∂P = 0) ∧ TauCeti.covMatrix (P.map z) = 1) := by
  intro fX' err z
  set y := fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω
  set A : Matrix κ ι ℝ := gramMatrix k X' X; set CBar : Matrix κ κ ℝ := gpPostCov k X X' σ
  set Cm : Matrix ι ι ℝ := (gramian k X σ)⁻¹ - D
  set e₁ := fun ω ↦ gpPostMean k m₀ X X' σ (y ω) - fX' ω
  set δ := fun ω ↦ vBar ω - vStar k X m₀ σ (y ω); set e₂ := fun ω ↦ A.toEuclideanLin (δ ω)
  have hCBar_psd : CBar.PosSemidef := posSemidef_gpPostCov hGP.isCovarianceKernel X X' hσ
  have he₁_law : HasLaw e₁ (multivariateGaussian 0 CBar) P :=
    (isStronglyCalibrated_iff_sub_hasLaw hCBar_psd).mp
      (gpResidual_hasLaw_and_indep hGP hζ hindep hσ).2.2.2
  have _ : IsProbabilityMeasure P := he₁_law.isProbabilityMeasure
  have hδ_law : HasLaw δ (multivariateGaussian 0 Cm) P :=
    (isStronglyCalibrated_iff_sub_hasLaw hCm).mp hPLS
  have herr_eq : err = fun ω ↦ e₁ ω + e₂ ω := by
    ext ω : 1; dsimp only [err, e₁, e₂, δ, cagpMean_def, gpPostMean_def, A]; rw [map_sub]; abel
  have he₁_mem : MemLp e₁ 2 P := he₁_law.hasGaussianLaw.memLp_two
  have hδ_mem : MemLp δ 2 P := hδ_law.hasGaussianLaw.memLp_two
  have he₂_mem : MemLp e₂ 2 P := memLp_toEuclideanLin A hδ_mem
  have herr_mem : MemLp err 2 P := herr_eq ▸ he₁_mem.add he₂_mem
  have herr_aemeas : AEMeasurable err P := herr_mem.aestronglyMeasurable.aemeasurable
  have hint_err : ∫ ω, err ω ∂P = 0 := by
    rw [herr_eq, integral_add (he₁_mem.integrable one_le_two) (he₂_mem.integrable one_le_two),
      TauCeti.Probability.integral_of_hasLaw_multivariateGaussian he₁_law,
      integral_toEuclideanLin A hδ_mem,
      TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hδ_law, map_zero, add_zero]
  have hcross12 : crossCovMatrix P e₁ e₂ = 0 := by
    rw [crossCovMatrix_toEuclideanLin_right A he₁_mem hδ_mem,
      crossCovMatrix_gpResidual_plsError_eq_zero hGP hζ hindep hσ
        (memLp_vBar_of_isStronglyCalibrated hGP hζ hindep hσ hCm hPLS) hCross, Matrix.zero_mul]
  have hcov_err : TauCeti.covMatrix (P.map err) = cagpCov k X' X D := by
    rw [← crossCovMatrix_self_eq_covMatrix herr_aemeas, herr_eq,
      crossCovMatrix_self_add_of_eq_zero he₁_mem he₂_mem hcross12,
      crossCovMatrix_self_of_hasLaw he₁_law hCBar_psd,
      crossCovMatrix_self_toEuclideanLin A hδ_mem, crossCovMatrix_self_of_hasLaw hδ_law hCm,
      cagpCov_eq_gpPostCov_add k X X' σ D]
  refine ⟨hint_err, hcov_err, fun hCBar_pd ↦ ?_⟩
  set W : Matrix κ κ ℝ := (CFC.sqrt (cagpCov k X' X D))⁻¹
  have hint_z : ∫ ω, z ω ∂P = 0 := by
    rw [integral_toEuclideanLin W herr_mem, hint_err, map_zero]
  have hW_symm : Wᵀ = W := by
    have hsymm : (CFC.sqrt (cagpCov k X' X D))ᵀ = CFC.sqrt (cagpCov k X' X D) := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (cagpCov k X' X D))).isHermitian.eq
    dsimp only [W]; rw [Matrix.transpose_nonsing_inv, hsymm]
  refine ⟨hint_z, ?_⟩
  rw [← crossCovMatrix_self_eq_covMatrix
      (memLp_toEuclideanLin W herr_mem).aestronglyMeasurable.aemeasurable,
    crossCovMatrix_self_toEuclideanLin W herr_mem, crossCovMatrix_self_eq_covMatrix herr_aemeas,
    hcov_err, hW_symm]
  exact (cfcSqrt_conj_self_and_inv (posDef_cagpCov hCBar_pd hCm)).1

/-! ### 4. Strong-Calibration Transfer and Affine Cross-Covariance Corollaries -/

/-- **Strong-calibration transfer under regression-residual independence**: if `(y, v̄)` is
independent of `f(X') - gpPostMean y` and `v̄` is strongly calibrated for `v⋆(y)` with covariance
`G⁻¹ - D` (`(G⁻¹ - D).PosSemidef`), then `SatisfiesCrossCovCond` and strong calibration of CAGP
both hold without requiring joint Gaussianity of `(f(X'), y, v̄)`. -/
theorem thm_itergp_calib_of_indepResidual (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    (hPLS : IsStronglyCalibrated P
      (fun ω ↦ vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
      vBar ((gramian k X σ)⁻¹ - D))
    (hindRes : IndepFun (fun ω ↦ (WithLp.toLp 2 fun j ↦ f (X' j) ω) -
        gpPostMean k m₀ X X' σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
      (fun ω ↦ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω, vBar ω)) P) :
    SatisfiesCrossCovCond P f k X' X σ
        (fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω) vBar ∧
      IsStronglyCalibrated P (fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω)
        (fun ω ↦ cagpMean k m₀ X' X (vBar ω)) (cagpCov k X' X D) := by
  have hvBar_mem := memLp_vBar_of_isStronglyCalibrated hGP hζ hindep hσ hCm hPLS
  exact ⟨satisfiesCrossCovCond_of_indepResidual hGP hζ hindep hσ hvBar_mem hindRes,
    stronglyCalibrated_marginal_of_indepResidual
      (posSemidef_gpPostCov hGP.isCovarianceKernel X X' hσ) hCm
      (gpResidual_hasLaw_and_indep hGP hζ hindep hσ).1 hindRes hPLS⟩

/-- **Strong-calibration transfer for measurable observation-based solvers**: when `v̄ = v̂(y)`
for a measurable map `v̂` strongly calibrated for `v⋆(y)` with covariance `G⁻¹ - D`
(`(G⁻¹ - D).PosSemidef`), both `SatisfiesCrossCovCond` and strong calibration of CAGP hold. -/
theorem thm_itergp_calib_of_measurable_map
    {vHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hvHat : Measurable vHat)
    (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    (hPLS : IsStronglyCalibrated P
      (fun ω ↦ vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
      (fun ω ↦ vHat ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω)) ((gramian k X σ)⁻¹ - D)) :
    SatisfiesCrossCovCond P f k X' X σ (fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω)
        (fun ω ↦ vHat ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω)) ∧
      IsStronglyCalibrated P (fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω)
        (fun ω ↦ cagpMean k m₀ X' X (vHat ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω)))
        (cagpCov k X' X D) :=
  thm_itergp_calib_of_indepResidual hGP hζ hindep hσ hCm hPLS
    ((gpResidual_hasLaw_and_indep hGP hζ hindep hσ).2.1.comp measurable_id
      (measurable_id.prodMk hvHat))

/-- **Strong calibration of CAGP for PLS learning procedures**: if `b ↦ v̂(b)` is any measurable
PLS learning procedure on `b = y - m₀(X)` strongly calibrated for the inverse prior
`v⋆(y) = G⁻¹ (y - m₀(X))` with deterministic precision downdate `D` (`(G⁻¹ - D).PosSemidef`), then
`SatisfiesCrossCovCond` holds automatically and `(cagpMean, cagpCov)` is strongly calibrated for
`f(X')`. -/
theorem thm_itergp_calib
    {vHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hvHat : Measurable vHat)
    (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    (hPLS : IsStronglyCalibrated P
      (fun ω ↦ vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
      (fun ω ↦ vHat ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω - vecOn m₀ X))
      ((gramian k X σ)⁻¹ - D)) :
    SatisfiesCrossCovCond P f k X' X σ (fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω)
        (fun ω ↦ vHat ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω - vecOn m₀ X)) ∧
      IsStronglyCalibrated P (fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω)
        (fun ω ↦ cagpMean k m₀ X' X
          (vHat ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω - vecOn m₀ X)))
        (cagpCov k X' X D) := by
  have hvHat' : Measurable (fun yVal : EuclideanSpace ℝ ι ↦ vHat (yVal - vecOn m₀ X)) :=
    hvHat.comp (by fun_prop)
  exact thm_itergp_calib_of_measurable_map hGP hζ hindep hσ hvHat' hCm hPLS

/-- **Full-rank strong calibration of CAGP for strictly positive-definite kernels**: when `k` is
strictly positive definite (`Matrix.IsStrictlyPosDef k`) and `X'` is injective, for any measurable
PLS learning procedure `b ↦ v̂(b)` strongly calibrated for `v⋆(y)` with covariance `G⁻¹ - D`
(`(G⁻¹ - D).PosSemidef`), `cagpCov k X' X D` is strictly positive definite, CAGP is strongly
calibrated, and `(CFC.sqrt cagpCov)⁻¹ (cagpMean - f(X'))` has law `multivariateGaussian 0 1`. -/
theorem thm_itergp_calib_posDef_of_isStrictlyPosDef (hk_strict : Matrix.IsStrictlyPosDef k)
    (hX' : Function.Injective X')
    {vHat : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hvHat : Measurable vHat)
    (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    (hPLS : IsStronglyCalibrated P
      (fun ω ↦ vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
      (fun ω ↦ vHat ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω - vecOn m₀ X))
      ((gramian k X σ)⁻¹ - D)) :
    SatisfiesCrossCovCond P f k X' X σ (fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω)
        (fun ω ↦ vHat ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω - vecOn m₀ X)) ∧
      (cagpCov k X' X D).PosDef ∧
      IsStronglyCalibrated P (fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω)
        (fun ω ↦ cagpMean k m₀ X' X
          (vHat ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω - vecOn m₀ X)))
        (cagpCov k X' X D) ∧
      HasLaw (fun ω ↦ (CFC.sqrt (cagpCov k X' X D))⁻¹.toEuclideanLin
          (cagpMean k m₀ X' X
            (vHat ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω - vecOn m₀ X)) -
            WithLp.toLp 2 fun j ↦ f (X' j) ω))
        (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) P := by
  obtain ⟨hCross, hCal⟩ := thm_itergp_calib hGP hζ hindep hσ hvHat hCm hPLS
  have hcagp : (cagpCov k X' X D).PosDef :=
    posDef_cagpCov (posDef_gpPostCov_of_isStrictlyPosDef hk_strict X hX' hσ) hCm
  exact ⟨hCross, hcagp, hCal, (isStronglyCalibrated_iff_invSqrt_sub_hasLaw_one hcagp).mp hCal⟩

/-- **Strong-calibration transfer under joint Gaussianity**: if `(f(X'), y, v̄)` is jointly
Gaussian, `v̄` is strongly calibrated for `v⋆(y)` with covariance `G⁻¹ - D`
(`(G⁻¹ - D).PosSemidef`), and `SatisfiesCrossCovCond` holds, then `(cagpMean v̄, cagpCov D)` is
strongly calibrated for `f(X')`. -/
theorem thm_itergp_calib_of_jointGaussian (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    (hPLS : IsStronglyCalibrated P
      (fun ω ↦ vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
      vBar ((gramian k X σ)⁻¹ - D))
    (hGauss : HasGaussianLaw (fun ω ↦ (WithLp.toLp 2 fun j ↦ f (X' j) ω,
      (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω, vBar ω)) P)
    (hCross : SatisfiesCrossCovCond P f k X' X σ
      (fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω) vBar) :
    IsStronglyCalibrated P (fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω)
      (fun ω ↦ cagpMean k m₀ X' X (vBar ω)) (cagpCov k X' X D) := by
  set y := fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω
  set fX' := fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω
  set eps := fun ω ↦ fX' ω - gpPostMean k m₀ X X' σ (y ω)
  set δ := fun ω ↦ vBar ω - vStar k X m₀ σ (y ω)
  let B : Matrix κ ι ℝ := gramMatrix k X' X * (gramian k X σ)⁻¹
  let Eκ := EuclideanSpace ℝ κ; let Eι := EuclideanSpace ℝ ι
  let p₂ : Eκ × Eι × Eι →L[ℝ] Eι :=
    (ContinuousLinearMap.fst ℝ Eι Eι).comp (ContinuousLinearMap.snd ℝ Eκ (Eι × Eι))
  let L₁ : Eκ × Eι × Eι →L[ℝ] Eκ := ContinuousLinearMap.fst ℝ Eκ (Eι × Eι) -
    (LinearMap.toContinuousLinearMap B.toEuclideanLin).comp p₂
  let L₂ : Eκ × Eι × Eι →L[ℝ] Eι :=
    (ContinuousLinearMap.snd ℝ Eι Eι).comp (ContinuousLinearMap.snd ℝ Eκ (Eι × Eι)) -
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (gramian k X σ)⁻¹).comp p₂
  let c := (B.toEuclideanLin (vecOn m₀ X) - vecOn m₀ X',
    (gramian k X σ)⁻¹.toEuclideanLin (vecOn m₀ X))
  have hG_pair : HasGaussianLaw (fun ω ↦ (eps ω, δ ω)) P := by
    refine (hasGaussianLaw_affine hGauss (L₁.prod L₂) c).congr
      (Filter.Eventually.of_forall fun ω ↦ Prod.ext ?_ ?_)
    · change (fX' ω - B.toEuclideanLin (y ω)) + (B.toEuclideanLin (vecOn m₀ X) - vecOn m₀ X') =
        fX' ω - gpPostMean k m₀ X X' σ (y ω)
      rw [gpPostMean_eq_affine]; dsimp only [B]; abel
    · change (vBar ω - (gramian k X σ)⁻¹.toEuclideanLin (y ω)) +
          (gramian k X σ)⁻¹.toEuclideanLin (vecOn m₀ X) =
        vBar ω - (gramian k X σ)⁻¹.toEuclideanLin (y ω - vecOn m₀ X)
      rw [map_sub]; abel
  have hcov_neg :=
    crossCovMatrix_gpResidual_plsError_eq_zero hGP hζ hindep hσ hGauss.snd.snd.memLp_two hCross
  have hcov_eps : crossCovMatrix P eps δ = 0 := by
    ext j i; have hentry := congrFun (congrFun hcov_neg j) i
    simp only [crossCovMatrix_apply, Matrix.zero_apply] at hentry ⊢
    have hneg : (fun ω ↦ eps ω j) = fun ω ↦ -((gpPostMean k m₀ X X' σ (y ω) - fX' ω) j) := by
      ext ω; simp [eps]
    rw [hneg, covariance_fun_neg_left, hentry, neg_zero]
  exact stronglyCalibrated_marginal_of_indepError
    (posSemidef_gpPostCov hGP.isCovarianceKernel X X' hσ) hCm
    (gpResidual_hasLaw_and_indep hGP hζ hindep hσ).1
    (indepFun_of_hasGaussianLaw_crossCovMatrix_eq_zero hG_pair hcov_eps) hPLS

/-- **Full-rank strong-calibration transfer under joint Gaussianity**: companion to
`thm_itergp_calib_of_jointGaussian` for general random vectors `v̄` when `k` is strictly positive
definite and `X'` is injective. -/
theorem thm_itergp_calib_posDef_of_jointGaussian (hk_strict : Matrix.IsStrictlyPosDef k)
    (hX' : Function.Injective X') (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    (hPLS : IsStronglyCalibrated P
      (fun ω ↦ vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
      vBar ((gramian k X σ)⁻¹ - D))
    (hGauss : HasGaussianLaw (fun ω ↦ (WithLp.toLp 2 fun j ↦ f (X' j) ω,
      (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω, vBar ω)) P)
    (hCross : SatisfiesCrossCovCond P f k X' X σ
      (fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω) vBar) :
    (cagpCov k X' X D).PosDef ∧ HasLaw (fun ω ↦ (CFC.sqrt (cagpCov k X' X D))⁻¹.toEuclideanLin
        (cagpMean k m₀ X' X (vBar ω) - WithLp.toLp 2 fun j ↦ f (X' j) ω))
      (multivariateGaussian 0 (1 : Matrix κ κ ℝ)) P := by
  have hcagp : (cagpCov k X' X D).PosDef :=
    posDef_cagpCov (posDef_gpPostCov_of_isStrictlyPosDef hk_strict X hX' hσ) hCm
  exact ⟨hcagp, (isStronglyCalibrated_iff_invSqrt_sub_hasLaw_one hcagp).mp
    (thm_itergp_calib_of_jointGaussian hGP hζ hindep hσ hCm hPLS hGauss hCross)⟩

/-- **Affine cross-covariance corollary**: if `v̄ = M y + g` is strongly calibrated for `v⋆(y)`
with covariance `G⁻¹ - D` (`(G⁻¹ - D).PosSemidef`), then `Cov(f(X'), v̄) = K(X', X) Mᵀ`,
`Cov(y, v̄) = G Mᵀ`, `SatisfiesCrossCovCond` and joint Gaussianity of `(f(X'), y, v̄)` hold, and
CAGP is strongly calibrated for `f(X')`. -/
theorem corr_cross (M : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι)
    (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    (hPLS : IsStronglyCalibrated P
      (fun ω ↦ vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
      (fun ω ↦ M.toEuclideanLin ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω) + g)
      ((gramian k X σ)⁻¹ - D)) :
    let y := fun ω ↦ (WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω
    let fX' := fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω
    let vBar := fun ω ↦ M.toEuclideanLin (y ω) + g
    crossCovMatrix P fX' vBar = gramMatrix k X' X * Mᵀ ∧
      crossCovMatrix P y vBar = gramian k X σ * Mᵀ ∧
      SatisfiesCrossCovCond P f k X' X σ y vBar ∧
      HasGaussianLaw (fun ω ↦ (fX' ω, y ω, vBar ω)) P ∧
      IsStronglyCalibrated P fX' (fun ω ↦ cagpMean k m₀ X' X (vBar ω)) (cagpCov k X' X D) := by
  intro y fX' vBar
  have hdet : IsUnit (gramian k X σ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_gramian hGP.isCovarianceKernel X hσ).isUnit
  have hG_fy := hasGaussianLaw_fX'_y hGP hζ hindep
  have _ : IsProbabilityMeasure P := hG_fy.isProbabilityMeasure
  have hident := crossCovMatrix_fX'_y_and_yy hGP hζ hindep
  have hc1 : crossCovMatrix P fX' vBar = gramMatrix k X' X * Mᵀ := by
    rw [crossCovMatrix_affine_right M g hG_fy.fst.memLp_two hG_fy.snd.memLp_two, hident.1]
  have hc2 : crossCovMatrix P y vBar = gramian k X σ * Mᵀ := by
    rw [crossCovMatrix_affine_right M g hG_fy.snd.memLp_two hG_fy.snd.memLp_two, hident.2]
  have hCross : SatisfiesCrossCovCond P f k X' X σ y vBar := by
    rw [satisfiesCrossCovCond_iff, hc1, hc2,
      ← Matrix.mul_assoc (gramMatrix k X' X * (gramian k X σ)⁻¹),
      Matrix.mul_assoc (gramMatrix k X' X), Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  let p₁ := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι)
  let p₂ := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι)
  let L := p₁.prod (p₂.prod ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).comp p₂))
  have hGauss : HasGaussianLaw (fun ω ↦ (fX' ω, y ω, vBar ω)) P := by
    refine (hasGaussianLaw_affine hG_fy L (0, (0, g))).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [L, p₁, p₂, vBar, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp, Function.comp_apply,
      Matrix.toEuclideanCLM_apply, Prod.mk_add_mk, add_zero]; rfl
  exact ⟨hc1, hc2, hCross, hGauss,
    thm_itergp_calib_of_jointGaussian hGP hζ hindep hσ hCm hPLS hGauss hCross⟩

end FintypeKappa

/-- **Strong calibration of Bayesian PLS CAGP**: for any `S : Matrix ι r ℝ` with linearly
independent columns (`Function.Injective S.mulVec`), Bayesian PLS CAGP under the inverse prior is
strongly calibrated for `f(X')` with covariance
`cagpCov k X' X (bplsDowndate (gramian k X σ) S)`. -/
theorem isStronglyCalibrated_cagp_bpls
    {𝒟 ι κ r Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype r] [DecidableEq r] [MeasurableSpace Ω]
    {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {m₀ : 𝒟 → ℝ} {k : 𝒟 → 𝒟 → ℝ}
    {X' : κ → 𝒟} {X : ι → 𝒟} {ζ : Ω → EuclideanSpace ℝ ι} {σ : ℝ}
    (hGP : IsMeanCovGaussianProcess f m₀ k P)
    (hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) ζ P)
    (hσ : σ ≠ 0) {S : Matrix ι r ℝ} (hS : Function.Injective S.mulVec) :
    IsStronglyCalibrated P (fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω)
      (fun ω ↦ cagpMean k m₀ X' X (bplsMean (gramian k X σ) S
        ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω - vecOn m₀ X)))
      (cagpCov k X' X (bplsDowndate (gramian k X σ) S)) := by
  let D : Matrix ι ι ℝ := bplsDowndate (gramian k X σ) S
  obtain ⟨hCm, hPLS⟩ := isStronglyCalibrated_bpls
    (posDef_gramian hGP.isCovarianceKernel X hσ) hS
    (corr_cagp_req_prior hGP hζ (indepFun_fX_of_joint hindep) hσ)
  rw [bplsCov_def] at hCm hPLS
  have hbpls_aff : ∀ ω, bplsMean (gramian k X σ) S
        ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω - vecOn m₀ X) =
      D.toEuclideanLin ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω) +
        (-(D.toEuclideanLin (vecOn m₀ X))) := fun ω ↦ by
    ext i; simp [bplsMean_def, D, sub_eq_add_neg]
  simp_rw [hbpls_aff, ← vStar_def] at hPLS; simp_rw [hbpls_aff]
  exact (corr_cross hGP hζ hindep hσ D (-(D.toEuclideanLin (vecOn m₀ X))) hCm hPLS).2.2.2.2

end MomentAndCalibrationTransfer

end Papers.arxiv_2410_08796
