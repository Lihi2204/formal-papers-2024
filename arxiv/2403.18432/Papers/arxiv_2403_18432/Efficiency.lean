module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torsten Reuter, Rainer Schwabe, "Poisson
   Regression in one Covariate on Massive Data", arXiv:2403.18432,
   https://arxiv.org/abs/2403.18432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18432.Model

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scale-Location Equivariance and $D$-Efficiency in Univariate Poisson Regression

This module formalizes scale-location equivariance of locally $D$-optimal subsampling designs
(Theorem 3.2) and the $D$-efficiency analysis of uniform random subsampling and heuristic tail
subsampling designs (Section 4) for univariate Poisson regression.

## Main declarations

* `Papers.«arxiv-2403.18432».affineDensity`, `Papers.«arxiv-2403.18432».affineParam`,
  `Papers.«arxiv-2403.18432».affineTransformMatrix`: affine pushforward density
  $z \mapsto |a|^{-1} f((z - b)/a)$, transformed parameter
  $(\beta_0 - \beta_1 b / a, \beta_1 / a)^\top$, and regression transformation matrix $\mathbf{Q}$.
* `Papers.«arxiv-2403.18432».designInfoMatrix_affine`,
  `Papers.«arxiv-2403.18432».det_designInfoMatrix_affine`,
  `Papers.«arxiv-2403.18432».isLocallyDOptimalSubsampling_affine`: congruence identity
  $\mathbf{M}(\zeta, \tilde{\boldsymbol{\beta}}) = \mathbf{Q} \mathbf{M}(\xi, \boldsymbol{\beta})
  \mathbf{Q}^\top$ and Theorem 3.2 (`\label{theorem:equivariant}`).
* `Papers.«arxiv-2403.18432».dEfficiency`, `Papers.«arxiv-2403.18432».dEfficiency_eq_stdDet`,
  `Papers.«arxiv-2403.18432».dEfficiency_le_one`, `Papers.«arxiv-2403.18432».dEfficiency_affine`:
  $D$-efficiency $\mathrm{eff}_{D,\alpha}(\xi, \boldsymbol{\beta})$, intercept independence,
  optimality upper bound, and scale-location invariance.
* `Papers.«arxiv-2403.18432».uniformSubsampling`,
  `Papers.«arxiv-2403.18432».dEfficiency_uniformSubsampling_ge`: uniform random subsampling
  $\xi_\alpha$ with density $\alpha f_X$ and lower bound
  $\mathrm{eff}_{D,\alpha}(\xi_\alpha, \boldsymbol{\beta}) \ge \alpha$.
* `Papers.«arxiv-2403.18432».oneSidedDesign`, `Papers.«arxiv-2403.18432».twoSidedDesign`,
  `Papers.«arxiv-2403.18432».isSubsamplingDesign_oneSidedDesign`,
  `Papers.«arxiv-2403.18432».isSubsamplingDesign_twoSidedDesign`: one-sided tail design $\xi_{os}$
  and two-sided IBOSS-style tail design $\xi_{ts}$.

## Source correspondence

From `ManuskriptPoisson.tex`:

- Section 3 (`\label{theorem:equivariant}`, lines 356–365) & Appendix A (lines 905–930):
  `affineDensity`, `affineParam`, `affineTransformMatrix`, `regVec_affine`,
  `designInfoMatrix_affine`, `det_designInfoMatrix_affine`,
  `isLocallyDOptimalSubsampling_affine`.
- Section 4 (`\label{sec:efficiency}`, lines 684–722): `dEfficiency`, `dEfficiency_eq_stdDet`,
  `dEfficiency_le_one`, `dEfficiency_self`, `dEfficiency_affine`, `uniformSubsampling`,
  `isSubsamplingDesign_uniformSubsampling`, `designInfoMatrix_uniformSubsampling`,
  `det_designInfoMatrix_uniformSubsampling`, `dEfficiency_uniformSubsampling_ge`,
  `oneSidedDesign`, `twoSidedDesign`, `isSubsamplingDesign_oneSidedDesign`,
  `isSubsamplingDesign_twoSidedDesign`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace Papers.arxiv_2403_18432

/-- Local `ESeminormedAddMonoid` instance on $2 \times 2$ real matrices for Bochner integration. -/
local instance instESeminormedAddMonoidMatrixFin2Eff :
    ESeminormedAddMonoid (Matrix (Fin 2) (Fin 2) ℝ) :=
  SeminormedAddGroup.toESeminormedAddMonoid

/-- Local `ContinuousENorm` instance on $2 \times 2$ real matrices for Bochner integration. -/
local instance instContinuousENormMatrixFin2Eff :
    ContinuousENorm (Matrix (Fin 2) (Fin 2) ℝ) :=
  SeminormedAddGroup.toESeminormedAddMonoid.toContinuousENorm

/-! ### 1. Scale-Location Transformations of Densities, Parameters, and Regression Vectors -/

/-- The pushforward Lebesgue density $z \mapsto |a|^{-1} f((z - b) / a)$ under the affine
location-scale transformation $x \mapsto a x + b$. -/
def affineDensity (a b : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun z ↦ |a|⁻¹ * f ((z - b) / a)

theorem affineDensity_def (a b : ℝ) (f : ℝ → ℝ) :
    affineDensity a b f = fun z ↦ |a|⁻¹ * f ((z - b) / a) := by
  funext z
  rw [affineDensity]

@[simp, grind =]
theorem affineDensity_apply (a b : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    affineDensity a b f z = |a|⁻¹ * f ((z - b) / a) := by
  rw [affineDensity_def]

theorem affineDensity_inv {a : ℝ} (b : ℝ) (ha : a ≠ 0) (f : ℝ → ℝ) :
    affineDensity a⁻¹ (-b / a) (affineDensity a b f) = f := by
  ext x
  simp only [affineDensity_apply, abs_inv, inv_inv]
  have harg : ((x - -b / a) / a⁻¹ - b) / a = x := by
    field_simp [ha]
    ring
  rw [harg, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr ha), one_mul]

/-- The simultaneously transformed parameter vector
$\tilde{\boldsymbol{\beta}} = (\mathbf{Q}^\top)^{-1}\boldsymbol{\beta} =
(\beta_0 - \beta_1 b / a, \beta_1 / a)^\top$. -/
def affineParam (a b : ℝ) (β : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![β 0 - β 1 * b / a, β 1 / a]

theorem affineParam_def (a b : ℝ) (β : Fin 2 → ℝ) :
    affineParam a b β = ![β 0 - β 1 * b / a, β 1 / a] := by
  rw [affineParam]

@[simp, grind =]
theorem affineParam_zero (a b : ℝ) (β : Fin 2 → ℝ) :
    affineParam a b β 0 = β 0 - β 1 * b / a := by
  rw [affineParam_def]; rfl

@[simp, grind =]
theorem affineParam_one (a b : ℝ) (β : Fin 2 → ℝ) :
    affineParam a b β 1 = β 1 / a := by
  rw [affineParam_def]; rfl

theorem affineParam_inv {a : ℝ} (b : ℝ) (ha : a ≠ 0) (β : Fin 2 → ℝ) :
    affineParam a⁻¹ (-b / a) (affineParam a b β) = β := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, affineParam_zero, affineParam_one]
    field_simp [ha]
    ring
  · simp only [Fin.mk_one, Fin.isValue, affineParam_one]
    field_simp [ha]

/-- The $2 \times 2$ regression transformation matrix
$\mathbf{Q} = \begin{pmatrix} 1 & 0 \\ b & a \end{pmatrix}$ satisfying
$\mathbf{f}(a x + b) = \mathbf{Q}\mathbf{f}(x)$. -/
def affineTransformMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![b, a]]

theorem affineTransformMatrix_def (a b : ℝ) :
    affineTransformMatrix a b = Matrix.of ![![1, 0], ![b, a]] := by
  rw [affineTransformMatrix]

@[simp, grind =]
theorem affineTransformMatrix_apply_00 (a b : ℝ) :
    affineTransformMatrix a b 0 0 = 1 := by
  rw [affineTransformMatrix_def]; rfl

@[simp, grind =]
theorem affineTransformMatrix_apply_01 (a b : ℝ) :
    affineTransformMatrix a b 0 1 = 0 := by
  rw [affineTransformMatrix_def]; rfl

@[simp, grind =]
theorem affineTransformMatrix_apply_10 (a b : ℝ) :
    affineTransformMatrix a b 1 0 = b := by
  rw [affineTransformMatrix_def]; rfl

@[simp, grind =]
theorem affineTransformMatrix_apply_11 (a b : ℝ) :
    affineTransformMatrix a b 1 1 = a := by
  rw [affineTransformMatrix_def]; rfl

theorem det_affineTransformMatrix (a b : ℝ) :
    (affineTransformMatrix a b).det = a := by
  rw [Matrix.det_fin_two, affineTransformMatrix_apply_00, affineTransformMatrix_apply_01,
    affineTransformMatrix_apply_10, affineTransformMatrix_apply_11]
  ring

theorem regVec_affine (a b x : ℝ) :
    regVec (a * x + b) = affineTransformMatrix a b *ᵥ regVec x := by
  ext i
  fin_cases i
  · simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, regVec_zero, regVec_one,
      affineTransformMatrix_apply_00, affineTransformMatrix_apply_01]
  · simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, regVec_zero, regVec_one,
      affineTransformMatrix_apply_10, affineTransformMatrix_apply_11]
    ring

private theorem integral_affineDensity_comp {a : ℝ} (b : ℝ) (ha : a ≠ 0) (g : ℝ → ℝ) :
    ∫ z : ℝ, |a|⁻¹ * g ((z - b) / a) = ∫ x : ℝ, g x := by
  calc ∫ z : ℝ, |a|⁻¹ * g ((z - b) / a)
      = |a|⁻¹ * ∫ z : ℝ, g ((z - b) / a) := integral_const_mul _ _
    _ = |a|⁻¹ * ∫ y : ℝ, g (y / a) := by
        congr 1
        exact integral_sub_right_eq_self (fun y : ℝ ↦ g (y / a)) b
    _ = |a|⁻¹ * (|a| * ∫ x : ℝ, g x) := by
        rw [Measure.integral_comp_div g a, smul_eq_mul]
    _ = (|a|⁻¹ * |a|) * ∫ x : ℝ, g x := by ring
    _ = ∫ x : ℝ, g x := by
        rw [inv_mul_cancel₀ (abs_ne_zero.mpr ha), one_mul]

theorem isCovariateDensity_affineDensity {a : ℝ} (b : ℝ) (ha : a ≠ 0)
    {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X) :
    IsCovariateDensity (affineDensity a b f_X) := by
  rw [isCovariateDensity_def]
  refine ⟨?_, fun z ↦ mul_nonneg (inv_nonneg.mpr (abs_nonneg a)) (hf.nonneg _), ?_⟩
  · rw [affineDensity_def]
    exact measurable_const.mul
      (hf.measurable.comp ((measurable_id.sub measurable_const).div_const a))
  · calc ∫ z : ℝ, affineDensity a b f_X z
        = ∫ z : ℝ, |a|⁻¹ * f_X ((z - b) / a) := by simp only [affineDensity_apply]
      _ = ∫ x : ℝ, f_X x := integral_affineDensity_comp b ha f_X
      _ = 1 := hf.integral_eq_one

theorem hasFiniteTiltMoment_affineDensity {a : ℝ} (b : ℝ) (ha : a ≠ 0)
    {f_X : ℝ → ℝ} {β : Fin 2 → ℝ} (hf : IsCovariateDensity f_X)
    (hm : HasFiniteTiltMoment f_X (β 1)) :
    HasFiniteTiltMoment (affineDensity a b f_X) (affineParam a b β 1) := by
  rw [hasFiniteTiltMoment_def]
  let c : ℝ := |a|⁻¹ * Real.exp (β 1 * b / a)
  let g : ℝ → ℝ := fun x : ℝ ↦
    c * (a ^ 2 * (x ^ 2 * Real.exp (β 1 * x) * f_X x) +
      (2 * a * b) * (x ^ 1 * Real.exp (β 1 * x) * f_X x) +
      b ^ 2 * (x ^ 0 * Real.exp (β 1 * x) * f_X x))
  have hg_int : Integrable g := by
    have h2 := (hm.integrable_pow_mul hf (by decide : 2 ≤ 2)).const_mul (a ^ 2)
    have h1 := (hm.integrable_pow_mul hf (by decide : 1 ≤ 2)).const_mul (2 * a * b)
    have h0 := (hm.integrable_pow_mul hf (by decide : 0 ≤ 2)).const_mul (b ^ 2)
    exact ((h2.add h1).add h0).const_mul c
  have hcomp : Integrable (fun z : ℝ ↦ g ((z - b) / a)) :=
    ((measurePreserving_sub_right volume b).integrable_comp_emb
      (MeasurableEquiv.subRight b).measurableEmbedding).mpr (hg_int.comp_div ha)
  have heq :
      (fun z : ℝ ↦ z ^ 2 * Real.exp (affineParam a b β 1 * z) * affineDensity a b f_X z) =
        fun z : ℝ ↦ g ((z - b) / a) := by
    ext z
    simp only [affineParam_one, affineDensity_apply]
    dsimp [g, c]
    have hz : z = a * ((z - b) / a) + b := by
      field_simp [ha]
      ring
    have hexp_arg : (β 1 / a) * z = β 1 * ((z - b) / a) + β 1 * b / a := by
      field_simp [ha]
      ring
    rw [hexp_arg, Real.exp_add]
    conv_lhs => lhs; lhs; rw [hz]
    ring
  rw [heq]
  exact hcomp

theorem isSubsamplingDesign_affineDensity {a : ℝ} (b : ℝ) (ha : a ≠ 0)
    {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ} (hξ : IsSubsamplingDesign f_X α f_ξ) :
    IsSubsamplingDesign (affineDensity a b f_X) α (affineDensity a b f_ξ) := by
  rw [isSubsamplingDesign_def]
  refine ⟨?_, fun z ↦ mul_nonneg (inv_nonneg.mpr (abs_nonneg a)) (hξ.nonneg _), fun z ↦ ?_, ?_⟩
  · rw [affineDensity_def]
    exact measurable_const.mul
      (hξ.measurable.comp ((measurable_id.sub measurable_const).div_const a))
  · simp only [affineDensity_apply]
    exact mul_le_mul_of_nonneg_left (hξ.le_density _) (inv_nonneg.mpr (abs_nonneg a))
  · calc ∫ z : ℝ, affineDensity a b f_ξ z
        = ∫ z : ℝ, |a|⁻¹ * f_ξ ((z - b) / a) := by simp only [affineDensity_apply]
      _ = ∫ x : ℝ, f_ξ x := integral_affineDensity_comp b ha f_ξ
      _ = α := hξ.integral_eq

theorem covariateCdf_affineDensity_of_pos {a : ℝ} (b : ℝ) (ha : 0 < a)
    {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X) (x : ℝ) :
    covariateCdf (affineDensity a b f_X) (a * x + b) = covariateCdf f_X x := by
  have hf_aff := isCovariateDensity_affineDensity b ha.ne' hf
  rw [hf_aff.covariateCdf_eq_setIntegral, hf.covariateCdf_eq_setIntegral,
    ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  have hind :
      (Iic (a * x + b)).indicator (affineDensity a b f_X) =
        fun z : ℝ ↦ |a|⁻¹ * (Iic x).indicator f_X ((z - b) / a) := by
    ext z
    by_cases hz : z ≤ a * x + b
    · have hz' : (z - b) / a ≤ x := (div_le_iff₀ ha).mpr (by linarith)
      simp [hz, hz', affineDensity_apply]
    · have hz' : ¬ ((z - b) / a ≤ x) := fun h ↦ hz (by linarith [(div_le_iff₀ ha).mp h])
      simp [hz, hz']
  rw [hind, integral_affineDensity_comp b ha.ne']

theorem covariateQuantile_affineDensity_of_pos {a : ℝ} (b : ℝ) (ha : 0 < a)
    {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    covariateQuantile (affineDensity a b f_X) t = a * covariateQuantile f_X t + b := by
  have hf_aff := isCovariateDensity_affineDensity b ha.ne' hf
  have hprob := hf.isProbabilityMeasure
  have hprob_aff := hf_aff.isProbabilityMeasure
  have hle : ∀ z : ℝ,
      covariateQuantile (affineDensity a b f_X) t ≤ z ↔ a * covariateQuantile f_X t + b ≤ z := by
    intro z
    rw [covariateQuantile_def, Measure.quantile_le_iff _ ht.1 ht.2, ← covariateCdf_def]
    have hz : z = a * ((z - b) / a) + b := by
      field_simp [ha.ne']
      ring
    conv_lhs => rhs; rw [hz]
    rw [covariateCdf_affineDensity_of_pos b ha hf, covariateCdf_def,
      ← Measure.quantile_le_iff _ ht.1 ht.2, ← covariateQuantile_def, le_div_iff₀ ha]
    constructor <;> intro h <;> linarith
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

/-! ### 2. Scale-Location Equivariance of Fisher Information and Local $D$-Optimality -/

theorem elemInfo_affine (a b : ℝ) (ha : a ≠ 0) (β : Fin 2 → ℝ) (z : ℝ) :
    elemInfo (affineParam a b β) z =
      affineTransformMatrix a b * elemInfo β ((z - b) / a) * (affineTransformMatrix a b)ᵀ := by
  have hlin :
      affineParam a b β 0 + affineParam a b β 1 * z = β 0 + β 1 * ((z - b) / a) := by
    simp only [affineParam_zero, affineParam_one]
    field_simp [ha]
    ring
  have hz : z = a * ((z - b) / a) + b := by
    field_simp [ha]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, elemInfo_apply, hlin,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      affineTransformMatrix_apply_00, affineTransformMatrix_apply_01,
      affineTransformMatrix_apply_10, affineTransformMatrix_apply_11,
      regVec_zero, regVec_one] <;>
    rw [hz] <;>
    field_simp [ha] <;>
    ring

/-- Congruence identity $\mathbf{M}(\zeta, \tilde{\boldsymbol{\beta}}) =
\mathbf{Q}\mathbf{M}(\xi, \boldsymbol{\beta})\mathbf{Q}^\top$ for the transformed design
$\zeta$ under $z = a x + b$ (Appendix A, line 922). -/
theorem designInfoMatrix_affine {a : ℝ} (b : ℝ) (ha : a ≠ 0)
    {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) :
    designInfoMatrix (affineDensity a b f_ξ) (affineParam a b β) =
      affineTransformMatrix a b * designInfoMatrix f_ξ β * (affineTransformMatrix a b)ᵀ := by
  have hζ := isSubsamplingDesign_affineDensity b ha hξ
  ext i j
  have hcomp :
      (fun z : ℝ ↦ (affineDensity a b f_ξ z • elemInfo (affineParam a b β) z) i j) =
        fun z : ℝ ↦ |a|⁻¹ *
          ((affineTransformMatrix a b * (f_ξ ((z - b) / a) • elemInfo β ((z - b) / a)) *
            (affineTransformMatrix a b)ᵀ) i j) := by
    ext z
    simp only [affineDensity_apply, elemInfo_affine a b ha β z, Matrix.smul_apply,
      Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul, mul_assoc]
  rw [designInfoMatrix_eq_integral hζ.measurable hζ.nonneg,
    designInfoMatrix_eq_integral hξ.measurable hξ.nonneg]
  have hint_lhs :
      Integrable (fun z : ℝ ↦ affineDensity a b f_ξ z • elemInfo (affineParam a b β) z) := by
    have hf_aff := isCovariateDensity_affineDensity b ha hf
    have hm_aff := hasFiniteTiltMoment_affineDensity b ha hf hm
    refine integrable_matrix_of_entries' fun p q ↦ ?_
    fin_cases p <;> fin_cases q <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · have h :
          (fun z : ℝ ↦ (affineDensity a b f_ξ z • elemInfo (affineParam a b β) z) 0 0) =
            fun z ↦ Real.exp (affineParam a b β 0) *
              (z ^ 0 * Real.exp (affineParam a b β 1 * z) * affineDensity a b f_ξ z) := by
        ext z; simp [Real.exp_add]; ring
      rw [h]
      exact (hζ.integrable_pow_mul hf_aff hm_aff (by decide)).const_mul _
    · have h :
          (fun z : ℝ ↦ (affineDensity a b f_ξ z • elemInfo (affineParam a b β) z) 0 1) =
            fun z ↦ Real.exp (affineParam a b β 0) *
              (z ^ 1 * Real.exp (affineParam a b β 1 * z) * affineDensity a b f_ξ z) := by
        ext z; simp [Real.exp_add]; ring
      rw [h]
      exact (hζ.integrable_pow_mul hf_aff hm_aff (by decide)).const_mul _
    · have h :
          (fun z : ℝ ↦ (affineDensity a b f_ξ z • elemInfo (affineParam a b β) z) 1 0) =
            fun z ↦ Real.exp (affineParam a b β 0) *
              (z ^ 1 * Real.exp (affineParam a b β 1 * z) * affineDensity a b f_ξ z) := by
        ext z; simp [Real.exp_add]; ring
      rw [h]
      exact (hζ.integrable_pow_mul hf_aff hm_aff (by decide)).const_mul _
    · have h :
          (fun z : ℝ ↦ (affineDensity a b f_ξ z • elemInfo (affineParam a b β) z) 1 1) =
            fun z ↦ Real.exp (affineParam a b β 0) *
              (z ^ 2 * Real.exp (affineParam a b β 1 * z) * affineDensity a b f_ξ z) := by
        ext z; simp [Real.exp_add]; ring
      rw [h]
      exact (hζ.integrable_pow_mul hf_aff hm_aff (by decide)).const_mul _
  let L : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ (affineTransformMatrix a b * M * (affineTransformMatrix a b)ᵀ) i j
      map_add' := fun M N ↦ by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
      map_smul' := fun r M ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply] }
  let E : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hint_rhs : Integrable (fun x : ℝ ↦ f_ξ x • elemInfo β x) := by
    refine integrable_matrix_of_entries' fun p q ↦ ?_
    fin_cases p <;> fin_cases q <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · have h : (fun x : ℝ ↦ (f_ξ x • elemInfo β x) 0 0) =
          fun x ↦ Real.exp (β 0) * (x ^ 0 * Real.exp (β 1 * x) * f_ξ x) := by
        ext x; simp [Real.exp_add]; ring
      rw [h]; exact (hξ.integrable_pow_mul hf hm (by decide)).const_mul _
    · have h : (fun x : ℝ ↦ (f_ξ x • elemInfo β x) 0 1) =
          fun x ↦ Real.exp (β 0) * (x ^ 1 * Real.exp (β 1 * x) * f_ξ x) := by
        ext x; simp [Real.exp_add]; ring
      rw [h]; exact (hξ.integrable_pow_mul hf hm (by decide)).const_mul _
    · have h : (fun x : ℝ ↦ (f_ξ x • elemInfo β x) 1 0) =
          fun x ↦ Real.exp (β 0) * (x ^ 1 * Real.exp (β 1 * x) * f_ξ x) := by
        ext x; simp [Real.exp_add]; ring
      rw [h]; exact (hξ.integrable_pow_mul hf hm (by decide)).const_mul _
    · have h : (fun x : ℝ ↦ (f_ξ x • elemInfo β x) 1 1) =
          fun x ↦ Real.exp (β 0) * (x ^ 2 * Real.exp (β 1 * x) * f_ξ x) := by
        ext x; simp [Real.exp_add]; ring
      rw [h]; exact (hξ.integrable_pow_mul hf hm (by decide)).const_mul _
  have hE :
      (∫ z : ℝ, affineDensity a b f_ξ z • elemInfo (affineParam a b β) z) i j =
        ∫ z : ℝ, (affineDensity a b f_ξ z • elemInfo (affineParam a b β) z) i j :=
    (E.toContinuousLinearMap.integral_comp_comm hint_lhs).symm
  have hL :
      (affineTransformMatrix a b * (∫ x : ℝ, f_ξ x • elemInfo β x) *
        (affineTransformMatrix a b)ᵀ) i j =
        ∫ x : ℝ, (affineTransformMatrix a b * (f_ξ x • elemInfo β x) *
          (affineTransformMatrix a b)ᵀ) i j :=
    (L.toContinuousLinearMap.integral_comp_comm hint_rhs).symm
  rw [hE, hL, hcomp]
  exact integral_affineDensity_comp b ha
    (fun x : ℝ ↦ (affineTransformMatrix a b * (f_ξ x • elemInfo β x) *
      (affineTransformMatrix a b)ᵀ) i j)
where
  integrable_matrix_of_entries' {g : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
      (hg : ∀ p q : Fin 2, Integrable (fun x : ℝ ↦ g x p q)) : Integrable g := by
    let B (p : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun r s ↦ if r = p.1 ∧ s = p.2 then 1 else 0
    have heq : g = fun x : ℝ ↦ ∑ p : Fin 2 × Fin 2, g x p.1 p.2 • B p := by
      ext x r s
      rw [Matrix.sum_apply, Finset.sum_eq_single (r, s)]
      · simp [B]
      · intro p _ hp
        have hne : ¬ (r = p.1 ∧ s = p.2) := by
          rintro ⟨rfl, rfl⟩
          exact hp rfl
        simp [B, hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [heq]
    have hterm (p : Fin 2 × Fin 2) : Integrable (fun x : ℝ ↦ g x p.1 p.2 • B p) :=
      (hg p.1 p.2).smul_const (B p)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    exact ((hterm (0, 0)).add (hterm (0, 1))).add ((hterm (1, 0)).add (hterm (1, 1)))

theorem det_designInfoMatrix_affine {a : ℝ} (b : ℝ) (ha : a ≠ 0)
    {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) :
    (designInfoMatrix (affineDensity a b f_ξ) (affineParam a b β)).det =
      a ^ 2 * (designInfoMatrix f_ξ β).det := by
  rw [designInfoMatrix_affine b ha β hf hm hξ, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_affineTransformMatrix]
  ring

private theorem isLocallyDOptimalSubsampling_affine_mp {a : ℝ} (b : ℝ) (ha : a ≠ 0)
    {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα : 0 < α) {f_ξ_star : ℝ → ℝ}
    (hopt : IsLocallyDOptimalSubsampling f_X α β f_ξ_star) :
    IsLocallyDOptimalSubsampling (affineDensity a b f_X) α (affineParam a b β)
      (affineDensity a b f_ξ_star) := by
  rw [isLocallyDOptimalSubsampling_def] at hopt ⊢
  refine ⟨isSubsamplingDesign_affineDensity b ha hopt.1, fun f_ζ hζ ↦ ?_⟩
  let f_ξ : ℝ → ℝ := affineDensity a⁻¹ (-b / a) f_ζ
  have hξ : IsSubsamplingDesign f_X α f_ξ := by
    have h := isSubsamplingDesign_affineDensity (-b / a) (inv_ne_zero ha) hζ
    rwa [affineDensity_inv b ha f_X] at h
  have hf_ζ_eq : affineDensity a b f_ξ = f_ζ := by
    have h := affineDensity_inv (-b / a) (inv_ne_zero ha) f_ζ
    have h1 : (a⁻¹)⁻¹ = a := inv_inv a
    have h2 : -(-b / a) / a⁻¹ = b := by
      field_simp [ha]
    rwa [h1, h2] at h
  have hdet_ξ_pos : 0 < (designInfoMatrix f_ξ β).det := by
    rw [det_designInfoMatrix β hf hm hξ]
    exact mul_pos (Real.exp_pos _) (stdDet_pos hf hm hξ hα)
  have hdet_star_pos : 0 < (designInfoMatrix f_ξ_star β).det := by
    rw [det_designInfoMatrix β hf hm hopt.1]
    exact mul_pos (Real.exp_pos _) (stdDet_pos hf hm hopt.1 hα)
  have ha2_ne : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [← hf_ζ_eq, det_designInfoMatrix_affine b ha β hf hm hξ,
    det_designInfoMatrix_affine b ha β hf hm hopt.1,
    Real.log_mul ha2_ne hdet_ξ_pos.ne', Real.log_mul ha2_ne hdet_star_pos.ne',
    add_le_add_iff_left]
  exact hopt.2 f_ξ hξ

/-- Theorem 3.2 (`\label{theorem:equivariant}`): $\xi^*$ is a locally $D$-optimal subsampling
design at parameter $\boldsymbol{\beta}$ for covariate density $f_X$ if and only if the
scale-location transformed design $\zeta^*$ with density
$z \mapsto |a|^{-1} f_{\xi^*}((z - b) / a)$ is locally $D$-optimal at
$\tilde{\boldsymbol{\beta}} = (\beta_0 - \beta_1 b / a, \beta_1 / a)^\top$ for covariate
density $z \mapsto |a|^{-1} f_X((z - b) / a)$. -/
theorem isLocallyDOptimalSubsampling_affine {a : ℝ} (b : ℝ) (ha : a ≠ 0)
    {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα : 0 < α) (f_ξ_star : ℝ → ℝ) :
    IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
      IsLocallyDOptimalSubsampling (affineDensity a b f_X) α (affineParam a b β)
        (affineDensity a b f_ξ_star) := by
  refine ⟨isLocallyDOptimalSubsampling_affine_mp b ha β hf hm hα, fun hopt ↦ ?_⟩
  have hf_aff := isCovariateDensity_affineDensity b ha hf
  have hm_aff := hasFiniteTiltMoment_affineDensity b ha hf hm
  have hback :=
    isLocallyDOptimalSubsampling_affine_mp (-b / a) (inv_ne_zero ha)
      (affineParam a b β) hf_aff hm_aff hα hopt
  rwa [affineDensity_inv b ha f_X, affineParam_inv b ha β,
    affineDensity_inv b ha f_ξ_star] at hback

/-- Slope-parameterized form of Theorem 3.2 (`\label{theorem:equivariant}`). -/
theorem isLocallyDOptimalAtSlope_affine {a : ℝ} (b : ℝ) (ha : a ≠ 0)
    {f_X : ℝ → ℝ} {α β₁ : ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hα : 0 < α) (f_ξ_star : ℝ → ℝ) :
    IsLocallyDOptimalAtSlope f_X α β₁ f_ξ_star ↔
      IsLocallyDOptimalAtSlope (affineDensity a b f_X) α (β₁ / a)
        (affineDensity a b f_ξ_star) := by
  let β : Fin 2 → ℝ := ![0, β₁]
  have hβ1 : β 1 = β₁ := rfl
  have hβ1' : affineParam a b β 1 = β₁ / a := rfl
  rw [← hβ1', ← hβ1, ← isLocallyDOptimalSubsampling_iff_atSlope β hf hm hα,
    ← isLocallyDOptimalSubsampling_iff_atSlope (affineParam a b β)
      (isCovariateDensity_affineDensity b ha hf)
      (hasFiniteTiltMoment_affineDensity b ha hf hm) hα]
  exact isLocallyDOptimalSubsampling_affine b ha β hf hm hα f_ξ_star

/-! ### 3. $D$-Efficiency and Scale-Location Invariance -/

/-- The $D$-efficiency $\mathrm{eff}_{D,\alpha}(\xi, \boldsymbol{\beta}) =
\left(\frac{\det \mathbf{M}(\xi, \boldsymbol{\beta})}
{\det \mathbf{M}(\xi^*(\boldsymbol{\beta}), \boldsymbol{\beta})}\right)^{1/2}$ of a design
$\xi$ relative to a reference design $\xi^*$ (Section 4, eq. `\label{eq:efficiency}`). -/
def dEfficiency (f_ξ f_ξ_star : ℝ → ℝ) (β : Fin 2 → ℝ) : ℝ :=
  Real.sqrt ((designInfoMatrix f_ξ β).det / (designInfoMatrix f_ξ_star β).det)

theorem dEfficiency_def (f_ξ f_ξ_star : ℝ → ℝ) (β : Fin 2 → ℝ) :
    dEfficiency f_ξ f_ξ_star β =
      Real.sqrt ((designInfoMatrix f_ξ β).det / (designInfoMatrix f_ξ_star β).det) := by
  rw [dEfficiency]

/-- The $D$-efficiency depends only on the slope $\beta_1$ and is independent of the intercept
$\beta_0$ (Section 4, line 695). -/
theorem dEfficiency_eq_stdDet {f_X : ℝ → ℝ} {α α_star : ℝ} {f_ξ f_ξ_star : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hξ_star : IsSubsamplingDesign f_X α_star f_ξ_star) :
    dEfficiency f_ξ f_ξ_star β = Real.sqrt (stdDet f_ξ (β 1) / stdDet f_ξ_star (β 1)) := by
  rw [dEfficiency_def, det_designInfoMatrix β hf hm hξ, det_designInfoMatrix β hf hm hξ_star,
    mul_div_mul_left _ _ (Real.exp_ne_zero _)]

theorem dEfficiency_pos {f_X : ℝ → ℝ} {α α_star : ℝ} {f_ξ f_ξ_star : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hξ_star : IsSubsamplingDesign f_X α_star f_ξ_star)
    (hα : 0 < α) (hα_star : 0 < α_star) :
    0 < dEfficiency f_ξ f_ξ_star β := by
  rw [dEfficiency_eq_stdDet β hf hm hξ hξ_star]
  exact Real.sqrt_pos.mpr
    (div_pos (stdDet_pos hf hm hξ hα) (stdDet_pos hf hm hξ_star hα_star))

theorem dEfficiency_le_one {f_X : ℝ → ℝ} {α : ℝ} {f_ξ f_ξ_star : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hopt : IsLocallyDOptimalSubsampling f_X α β f_ξ_star)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) :
    dEfficiency f_ξ f_ξ_star β ≤ 1 := by
  rw [isLocallyDOptimalSubsampling_def] at hopt
  have hd1 : 0 < (designInfoMatrix f_ξ β).det := by
    rw [det_designInfoMatrix β hf hm hξ]
    exact mul_pos (Real.exp_pos _) (stdDet_pos hf hm hξ hα)
  have hd2 : 0 < (designInfoMatrix f_ξ_star β).det := by
    rw [det_designInfoMatrix β hf hm hopt.1]
    exact mul_pos (Real.exp_pos _) (stdDet_pos hf hm hopt.1 hα)
  have hle : (designInfoMatrix f_ξ β).det ≤ (designInfoMatrix f_ξ_star β).det :=
    (Real.log_le_log_iff hd1 hd2).mp (hopt.2 f_ξ hξ)
  rw [dEfficiency_def, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt ((div_le_one hd2).mpr hle)

theorem dEfficiency_self {f_X : ℝ → ℝ} {α : ℝ} {f_ξ_star : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ_star : IsSubsamplingDesign f_X α f_ξ_star) (hα : 0 < α) :
    dEfficiency f_ξ_star f_ξ_star β = 1 := by
  have hd : (designInfoMatrix f_ξ_star β).det ≠ 0 := by
    rw [det_designInfoMatrix β hf hm hξ_star]
    exact mul_ne_zero (Real.exp_ne_zero _) (stdDet_pos hf hm hξ_star hα).ne'
  rw [dEfficiency_def, div_self hd, Real.sqrt_one]

/-- Scale-location invariance of $D$-efficiency under simultaneous transformation of the
covariate density, designs, and parameter vector. -/
theorem dEfficiency_affine {a : ℝ} (b : ℝ) (ha : a ≠ 0)
    {f_X : ℝ → ℝ} {α α_star : ℝ} {f_ξ f_ξ_star : ℝ → ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hξ_star : IsSubsamplingDesign f_X α_star f_ξ_star) :
    dEfficiency (affineDensity a b f_ξ) (affineDensity a b f_ξ_star) (affineParam a b β) =
      dEfficiency f_ξ f_ξ_star β := by
  rw [dEfficiency_def, dEfficiency_def,
    det_designInfoMatrix_affine b ha β hf hm hξ,
    det_designInfoMatrix_affine b ha β hf hm hξ_star,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

/-! ### 4. Uniform Random Subsampling and Lower Efficiency Bound -/

/-- Uniform random subsampling design $\xi_\alpha$ of proportion $\alpha$ with density
$f_{\xi_\alpha}(x) = \alpha f_X(x)$ (Section 4, line 698). -/
def uniformSubsampling (α : ℝ) (f_X : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ α * f_X x

theorem uniformSubsampling_def (α : ℝ) (f_X : ℝ → ℝ) :
    uniformSubsampling α f_X = fun x ↦ α * f_X x := by
  funext x
  rw [uniformSubsampling]

@[simp, grind =]
theorem uniformSubsampling_apply (α : ℝ) (f_X : ℝ → ℝ) (x : ℝ) :
    uniformSubsampling α f_X x = α * f_X x := by
  rw [uniformSubsampling_def]

theorem uniformSubsampling_one (f_X : ℝ → ℝ) :
    uniformSubsampling 1 f_X = f_X := by
  ext x
  simp [uniformSubsampling_apply]

theorem isSubsamplingDesign_uniformSubsampling {f_X : ℝ → ℝ} {α : ℝ}
    (hf : IsCovariateDensity f_X) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsSubsamplingDesign f_X α (uniformSubsampling α f_X) := by
  rw [isSubsamplingDesign_def]
  refine ⟨?_, fun x ↦ mul_nonneg hα0 (hf.nonneg x), fun x ↦ ?_, ?_⟩
  · rw [uniformSubsampling_def]
    exact measurable_const.mul hf.measurable
  · rw [uniformSubsampling_apply]
    nlinarith [hf.nonneg x]
  · calc ∫ x : ℝ, uniformSubsampling α f_X x
        = ∫ x : ℝ, α * f_X x := by simp only [uniformSubsampling_apply]
      _ = α * ∫ x : ℝ, f_X x := integral_const_mul α f_X
      _ = α := by rw [hf.integral_eq_one, mul_one]

theorem isSubsamplingDesign_self {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X) :
    IsSubsamplingDesign f_X 1 f_X := by
  have h := isSubsamplingDesign_uniformSubsampling hf zero_le_one le_rfl
  rwa [uniformSubsampling_one] at h

/-- Information matrix identity $\mathbf{M}(\xi_\alpha, \boldsymbol{\beta}) =
\alpha \mathbf{M}(\xi_1, \boldsymbol{\beta})$ for uniform random subsampling (line 700). -/
theorem designInfoMatrix_uniformSubsampling {f_X : ℝ → ℝ} {α : ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hα0 : 0 ≤ α) :
    designInfoMatrix (uniformSubsampling α f_X) β = α • designInfoMatrix f_X β := by
  have hunif_meas : Measurable (uniformSubsampling α f_X) := by
    rw [uniformSubsampling_def]
    exact measurable_const.mul hf.measurable
  have hunif_nn : ∀ x : ℝ, 0 ≤ uniformSubsampling α f_X x := fun x ↦
    mul_nonneg hα0 (hf.nonneg x)
  rw [designInfoMatrix_eq_integral hunif_meas hunif_nn,
    designInfoMatrix_eq_integral hf.measurable hf.nonneg]
  have heq :
      (fun x : ℝ ↦ uniformSubsampling α f_X x • elemInfo β x) =
        fun x : ℝ ↦ α • (f_X x • elemInfo β x) := by
    ext x
    rw [uniformSubsampling_apply, mul_smul]
  rw [heq, integral_smul]

theorem det_designInfoMatrix_uniformSubsampling {f_X : ℝ → ℝ} {α : ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hα0 : 0 ≤ α) :
    (designInfoMatrix (uniformSubsampling α f_X) β).det =
      α ^ 2 * (designInfoMatrix f_X β).det := by
  rw [designInfoMatrix_uniformSubsampling β hf hα0, Matrix.det_smul, Fintype.card_fin]

/-- Information dominance of the full sample over any continuous subsampling design:
$d(\xi, \beta_1) \le d(\xi_1, \beta_1)$ whenever $0 \le f_\xi \le f_X$. -/
theorem stdDet_le_of_isSubsamplingDesign {f_X : ℝ → ℝ} {α β₁ : ℝ} {f_ξ : ℝ → ℝ}
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X β₁)
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) :
    stdDet f_ξ β₁ ≤ stdDet f_X β₁ := by
  have hfull : IsSubsamplingDesign f_X 1 f_X := isSubsamplingDesign_self hf
  set M₀ := designMoment f_X β₁ 0
  set M₁ := designMoment f_X β₁ 1
  set M₂ := designMoment f_X β₁ 2
  set m₀ := designMoment f_ξ β₁ 0
  set m₁ := designMoment f_ξ β₁ 1
  set m₂ := designMoment f_ξ β₁ 2
  have hM₀ : 0 < M₀ := designMoment_zero_pos hf hm hfull zero_lt_one
  have hm₀ : 0 < m₀ := designMoment_zero_pos hf hm hξ hα
  have hm₀_le_M₀ : m₀ ≤ M₀ := by
    dsimp [m₀, M₀]
    rw [designMoment_def, designMoment_def]
    refine integral_mono (hξ.integrable_pow_mul hf hm (by decide : 0 ≤ 2))
      (hfull.integrable_pow_mul hf hm (by decide : 0 ≤ 2)) fun x ↦ ?_
    exact mul_le_mul_of_nonneg_left (hξ.le_density x)
      (mul_nonneg (pow_nonneg (norm_nonneg x) 0) (Real.exp_nonneg _))
  set t := M₁ / M₀
  let g_ξ : ℝ → ℝ := fun x ↦ (x - t) ^ 2 * Real.exp (β₁ * x) * f_ξ x
  let g_X : ℝ → ℝ := fun x ↦ (x - t) ^ 2 * Real.exp (β₁ * x) * f_X x
  have hi₀_ξ := hξ.integrable_pow_mul hf hm (by decide : 0 ≤ 2)
  have hi₁_ξ := hξ.integrable_pow_mul hf hm (by decide : 1 ≤ 2)
  have hi₂_ξ := hξ.integrable_pow_mul hf hm (by decide : 2 ≤ 2)
  have hi₀_X := hfull.integrable_pow_mul hf hm (by decide : 0 ≤ 2)
  have hi₁_X := hfull.integrable_pow_mul hf hm (by decide : 1 ≤ 2)
  have hi₂_X := hfull.integrable_pow_mul hf hm (by decide : 2 ≤ 2)
  have hg_ξ_eq : g_ξ = fun x : ℝ ↦
      (x ^ 2 * Real.exp (β₁ * x) * f_ξ x -
        (2 * t) * (x ^ 1 * Real.exp (β₁ * x) * f_ξ x)) +
        t ^ 2 * (x ^ 0 * Real.exp (β₁ * x) * f_ξ x) := by
    ext x; dsimp [g_ξ]; ring
  have hg_X_eq : g_X = fun x : ℝ ↦
      (x ^ 2 * Real.exp (β₁ * x) * f_X x -
        (2 * t) * (x ^ 1 * Real.exp (β₁ * x) * f_X x)) +
        t ^ 2 * (x ^ 0 * Real.exp (β₁ * x) * f_X x) := by
    ext x; dsimp [g_X]; ring
  have hsub_ξ : Integrable (fun x : ℝ ↦
      x ^ 2 * Real.exp (β₁ * x) * f_ξ x - (2 * t) * (x ^ 1 * Real.exp (β₁ * x) * f_ξ x)) :=
    hi₂_ξ.sub (hi₁_ξ.const_mul (2 * t))
  have hsub_X : Integrable (fun x : ℝ ↦
      x ^ 2 * Real.exp (β₁ * x) * f_X x - (2 * t) * (x ^ 1 * Real.exp (β₁ * x) * f_X x)) :=
    hi₂_X.sub (hi₁_X.const_mul (2 * t))
  have hint_ξ : Integrable g_ξ := by
    rw [hg_ξ_eq]
    exact hsub_ξ.add (hi₀_ξ.const_mul (t ^ 2))
  have hint_X : Integrable g_X := by
    rw [hg_X_eq]
    exact hsub_X.add (hi₀_X.const_mul (t ^ 2))
  have hmono : ∫ x : ℝ, g_ξ x ≤ ∫ x : ℝ, g_X x := by
    refine integral_mono hint_ξ hint_X fun x ↦ ?_
    dsimp [g_ξ, g_X]
    exact mul_le_mul_of_nonneg_left (hξ.le_density x)
      (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
  have hval_ξ : ∫ x : ℝ, g_ξ x = m₂ - 2 * t * m₁ + t ^ 2 * m₀ := by
    rw [hg_ξ_eq, integral_add hsub_ξ (hi₀_ξ.const_mul (t ^ 2)),
      integral_sub hi₂_ξ (hi₁_ξ.const_mul (2 * t)), integral_const_mul, integral_const_mul,
      ← designMoment_def, ← designMoment_def, ← designMoment_def]
  have hval_X : ∫ x : ℝ, g_X x = stdDet f_X β₁ / M₀ := by
    rw [hg_X_eq, integral_add hsub_X (hi₀_X.const_mul (t ^ 2)),
      integral_sub hi₂_X (hi₁_X.const_mul (2 * t)), integral_const_mul, integral_const_mul,
      ← designMoment_def, ← designMoment_def, ← designMoment_def, stdDet_def]
    dsimp [t, M₀, M₁, M₂]
    have hM₀_ne : designMoment f_X β₁ 0 ≠ 0 := hM₀.ne'
    field_simp [hM₀_ne]
    ring
  have hid_ξ : stdDet f_ξ β₁ ≤ m₀ * (m₂ - 2 * t * m₁ + t ^ 2 * m₀) := by
    have heq : m₀ * (m₂ - 2 * t * m₁ + t ^ 2 * m₀) =
        stdDet f_ξ β₁ + (m₁ - t * m₀) ^ 2 := by
      rw [stdDet_def]
      dsimp [m₀, m₁, m₂]
      ring
    linarith [sq_nonneg (m₁ - t * m₀)]
  have hbound1 : m₀ * (m₂ - 2 * t * m₁ + t ^ 2 * m₀) ≤ m₀ * (stdDet f_X β₁ / M₀) := by
    rw [← hval_ξ, ← hval_X]
    exact mul_le_mul_of_nonneg_left hmono hm₀.le
  have hstd_X_nn : 0 ≤ stdDet f_X β₁ := (stdDet_pos hf hm hfull zero_lt_one).le
  have hbound2 : m₀ * (stdDet f_X β₁ / M₀) ≤ M₀ * (stdDet f_X β₁ / M₀) :=
    mul_le_mul_of_nonneg_right hm₀_le_M₀ (div_nonneg hstd_X_nn hM₀.le)
  have hbound3 : M₀ * (stdDet f_X β₁ / M₀) = stdDet f_X β₁ :=
    mul_div_cancel₀ _ hM₀.ne'
  linarith

theorem det_designInfoMatrix_le_full {f_X : ℝ → ℝ} {α : ℝ} {f_ξ : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hξ : IsSubsamplingDesign f_X α f_ξ) (hα : 0 < α) :
    (designInfoMatrix f_ξ β).det ≤ (designInfoMatrix f_X β).det := by
  have hfull : IsSubsamplingDesign f_X 1 f_X := isSubsamplingDesign_self hf
  rw [det_designInfoMatrix β hf hm hξ, det_designInfoMatrix β hf hm hfull]
  exact mul_le_mul_of_nonneg_left (stdDet_le_of_isSubsamplingDesign hf hm hξ hα)
    (Real.exp_nonneg _)

/-- Lower efficiency bound for uniform random subsampling (Section 4, line 713):
$\mathrm{eff}_{D,\alpha}(\xi_\alpha, \boldsymbol{\beta}) \ge \alpha$ for all
$\alpha \in (0, 1]$. -/
theorem dEfficiency_uniformSubsampling_ge {f_X : ℝ → ℝ} {α : ℝ} {f_ξ_star : ℝ → ℝ}
    (β : Fin 2 → ℝ) (hα0 : 0 < α) (hf : IsCovariateDensity f_X)
    (hm : HasFiniteTiltMoment f_X (β 1))
    (hopt : IsLocallyDOptimalSubsampling f_X α β f_ξ_star) :
    α ≤ dEfficiency (uniformSubsampling α f_X) f_ξ_star β := by
  rw [isLocallyDOptimalSubsampling_def] at hopt
  have hd_star : 0 < (designInfoMatrix f_ξ_star β).det := by
    rw [det_designInfoMatrix β hf hm hopt.1]
    exact mul_pos (Real.exp_pos _) (stdDet_pos hf hm hopt.1 hα0)
  have hd_le : (designInfoMatrix f_ξ_star β).det ≤ (designInfoMatrix f_X β).det :=
    det_designInfoMatrix_le_full β hf hm hopt.1 hα0
  have hsq_le :
      α ^ 2 ≤ (designInfoMatrix (uniformSubsampling α f_X) β).det /
        (designInfoMatrix f_ξ_star β).det := by
    rw [det_designInfoMatrix_uniformSubsampling β hf hα0.le, le_div_iff₀ hd_star]
    exact mul_le_mul_of_nonneg_left hd_le (sq_nonneg α)
  calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα0.le).symm
    _ ≤ dEfficiency (uniformSubsampling α f_X) f_ξ_star β := by
        rw [dEfficiency_def]
        exact Real.sqrt_le_sqrt hsq_le

theorem affineDensity_uniformSubsampling (a b α : ℝ) (f_X : ℝ → ℝ) :
    affineDensity a b (uniformSubsampling α f_X) =
      uniformSubsampling α (affineDensity a b f_X) := by
  ext z
  simp only [affineDensity_apply, uniformSubsampling_apply]
  ring

theorem dEfficiency_uniformSubsampling_affine {a : ℝ} (b : ℝ) (ha : a ≠ 0)
    {f_X : ℝ → ℝ} {α : ℝ} {f_ξ_star : ℝ → ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hξ_star : IsSubsamplingDesign f_X α f_ξ_star) :
    dEfficiency (uniformSubsampling α (affineDensity a b f_X))
      (affineDensity a b f_ξ_star) (affineParam a b β) =
      dEfficiency (uniformSubsampling α f_X) f_ξ_star β := by
  rw [← affineDensity_uniformSubsampling a b α f_X]
  exact dEfficiency_affine b ha β hf hm
    (isSubsamplingDesign_uniformSubsampling hf hα0 hα1) hξ_star

/-! ### 5. Heuristic Tail Subsampling Designs ($\xi_{os}$ and $\xi_{ts}$) -/

/-- One-sided left-tail subsampling design $\xi_{os}$ with density
$f_{\xi_{os}}(x) = f_X(x) \mathbf{1}_{(-\infty, q_\alpha]}(x)$ (Section 4, line 719). -/
def oneSidedDesign (f_X : ℝ → ℝ) (α : ℝ) : ℝ → ℝ :=
  indicatorDesign f_X (Iic (covariateQuantile f_X α))

theorem oneSidedDesign_def (f_X : ℝ → ℝ) (α : ℝ) :
    oneSidedDesign f_X α = indicatorDesign f_X (Iic (covariateQuantile f_X α)) := by
  rw [oneSidedDesign]

@[simp, grind =]
theorem oneSidedDesign_apply (f_X : ℝ → ℝ) (α x : ℝ) :
    oneSidedDesign f_X α x = (Iic (covariateQuantile f_X α)).indicator f_X x := by
  rw [oneSidedDesign_def, indicatorDesign_apply]

/-- Two-sided tail subsampling design $\xi_{ts}$ in the style of IBOSS with density
$f_{\xi_{ts}}(x) = f_X(x) \mathbf{1}_{(-\infty, q_{\alpha/2}] \cup [q_{1 - \alpha/2}, \infty)}(x)$
(Section 4, line 721). -/
def twoSidedDesign (f_X : ℝ → ℝ) (α : ℝ) : ℝ → ℝ :=
  indicatorDesign f_X
    (Iic (covariateQuantile f_X (α / 2)) ∪ Ici (covariateQuantile f_X (1 - α / 2)))

theorem twoSidedDesign_def (f_X : ℝ → ℝ) (α : ℝ) :
    twoSidedDesign f_X α =
      indicatorDesign f_X
        (Iic (covariateQuantile f_X (α / 2)) ∪ Ici (covariateQuantile f_X (1 - α / 2))) := by
  rw [twoSidedDesign]

@[simp, grind =]
theorem twoSidedDesign_apply (f_X : ℝ → ℝ) (α x : ℝ) :
    twoSidedDesign f_X α x =
      (Iic (covariateQuantile f_X (α / 2)) ∪
        Ici (covariateQuantile f_X (1 - α / 2))).indicator f_X x := by
  rw [twoSidedDesign_def, indicatorDesign_apply]

theorem covariateQuantile_half_lt_one_sub_half {f_X : ℝ → ℝ} {α : ℝ}
    (hf : IsCovariateDensity f_X) (hα : α ∈ Ioo (0 : ℝ) 1) :
    covariateQuantile f_X (α / 2) < covariateQuantile f_X (1 - α / 2) := by
  have h1 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have h2 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  by_contra! hle
  have hcdf_le :
      covariateCdf f_X (covariateQuantile f_X (1 - α / 2)) ≤
        covariateCdf f_X (covariateQuantile f_X (α / 2)) := by
    rw [covariateCdf_def, covariateCdf_def]
    exact ProbabilityTheory.monotone_cdf (designOfDensity f_X) hle
  rw [hf.covariateCdf_covariateQuantile h2, hf.covariateCdf_covariateQuantile h1] at hcdf_le
  linarith [hα.2]

theorem isSubsamplingDesign_oneSidedDesign {f_X : ℝ → ℝ} {α : ℝ}
    (hf : IsCovariateDensity f_X) (hα : α ∈ Ioo (0 : ℝ) 1) :
    IsSubsamplingDesign f_X α (oneSidedDesign f_X α) := by
  rw [oneSidedDesign_def]
  refine isSubsamplingDesign_indicator hf measurableSet_Iic ?_
  rw [← hf.covariateCdf_eq_setIntegral, hf.covariateCdf_covariateQuantile hα]

theorem isSubsamplingDesign_twoSidedDesign {f_X : ℝ → ℝ} {α : ℝ}
    (hf : IsCovariateDensity f_X) (hα : α ∈ Ioo (0 : ℝ) 1) :
    IsSubsamplingDesign f_X α (twoSidedDesign f_X α) := by
  rw [twoSidedDesign_def]
  set q₁ := covariateQuantile f_X (α / 2)
  set q₂ := covariateQuantile f_X (1 - α / 2)
  have h1 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have h2 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hq : q₁ < q₂ := covariateQuantile_half_lt_one_sub_half hf hα
  have hdisj : Disjoint (Iic q₁) (Ici q₂) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_lt_of_ge (le_trans hx2 hx1) hq
  refine isSubsamplingDesign_indicator hf (measurableSet_Iic.union measurableSet_Ici) ?_
  rw [setIntegral_union hdisj measurableSet_Ici hf.integrable.integrableOn
    hf.integrable.integrableOn]
  have hint1 : ∫ x in Iic q₁, f_X x = α / 2 := by
    rw [← hf.covariateCdf_eq_setIntegral, hf.covariateCdf_covariateQuantile h1]
  have hint2 : ∫ x in Ici q₂, f_X x = α / 2 := by
    have hae : Ioi q₂ =ᵐ[volume] Ici q₂ := Ioi_ae_eq_Ici
    rw [← setIntegral_congr_set hae]
    have h_eq : ∫ x in Ioi q₂, f_X x = (designOfDensity f_X).real (Ioi q₂) := by
      rw [measureReal_def, designOfDensity_def, withDensity_apply _ measurableSet_Ioi,
        ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn (ae_of_all _ hf.nonneg),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ ↦ hf.nonneg x)]
    rw [h_eq, hf.covariateLaw_real_Ioi_covariateQuantile h2]
    ring
  rw [hint1, hint2]
  ring

theorem affineDensity_oneSidedDesign_of_pos {a : ℝ} (b : ℝ) (ha : 0 < a)
    {f_X : ℝ → ℝ} {α : ℝ} (hf : IsCovariateDensity f_X) (hα : α ∈ Ioo (0 : ℝ) 1) :
    affineDensity a b (oneSidedDesign f_X α) =
      oneSidedDesign (affineDensity a b f_X) α := by
  ext z
  simp only [affineDensity_apply, oneSidedDesign_apply]
  rw [covariateQuantile_affineDensity_of_pos b ha hf hα]
  by_cases hz : z ≤ a * covariateQuantile f_X α + b
  · have hz' : (z - b) / a ≤ covariateQuantile f_X α := (div_le_iff₀ ha).mpr (by linarith)
    simp [hz, hz']
  · have hz' : ¬ ((z - b) / a ≤ covariateQuantile f_X α) := fun h ↦
      hz (by linarith [(div_le_iff₀ ha).mp h])
    simp [hz, hz']

theorem affineDensity_twoSidedDesign_of_pos {a : ℝ} (b : ℝ) (ha : 0 < a)
    {f_X : ℝ → ℝ} {α : ℝ} (hf : IsCovariateDensity f_X) (hα : α ∈ Ioo (0 : ℝ) 1) :
    affineDensity a b (twoSidedDesign f_X α) =
      twoSidedDesign (affineDensity a b f_X) α := by
  have h1 : α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have h2 : 1 - α / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  ext z
  simp only [affineDensity_apply, twoSidedDesign_apply]
  rw [covariateQuantile_affineDensity_of_pos b ha hf h1,
    covariateQuantile_affineDensity_of_pos b ha hf h2]
  by_cases hz :
      z ≤ a * covariateQuantile f_X (α / 2) + b ∨
        a * covariateQuantile f_X (1 - α / 2) + b ≤ z
  · have hz' :
        (z - b) / a ≤ covariateQuantile f_X (α / 2) ∨
          covariateQuantile f_X (1 - α / 2) ≤ (z - b) / a := by
      rcases hz with h | h
      · exact Or.inl ((div_le_iff₀ ha).mpr (by linarith))
      · exact Or.inr ((le_div_iff₀ ha).mpr (by linarith))
    simp [hz, hz']
  · have hz' :
        ¬ ((z - b) / a ≤ covariateQuantile f_X (α / 2) ∨
          covariateQuantile f_X (1 - α / 2) ≤ (z - b) / a) := by
      rintro (h | h)
      · exact hz (Or.inl (by linarith [(div_le_iff₀ ha).mp h]))
      · exact hz (Or.inr (by linarith [(le_div_iff₀ ha).mp h]))
    simp [hz, hz']

theorem dEfficiency_oneSidedDesign_affine_of_pos {a : ℝ} (b : ℝ) (ha : 0 < a)
    {f_X : ℝ → ℝ} {α : ℝ} {f_ξ_star : ℝ → ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα : α ∈ Ioo (0 : ℝ) 1) (hξ_star : IsSubsamplingDesign f_X α f_ξ_star) :
    dEfficiency (oneSidedDesign (affineDensity a b f_X) α)
      (affineDensity a b f_ξ_star) (affineParam a b β) =
      dEfficiency (oneSidedDesign f_X α) f_ξ_star β := by
  rw [← affineDensity_oneSidedDesign_of_pos b ha hf hα]
  exact dEfficiency_affine b ha.ne' β hf hm
    (isSubsamplingDesign_oneSidedDesign hf hα) hξ_star

theorem dEfficiency_twoSidedDesign_affine_of_pos {a : ℝ} (b : ℝ) (ha : 0 < a)
    {f_X : ℝ → ℝ} {α : ℝ} {f_ξ_star : ℝ → ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα : α ∈ Ioo (0 : ℝ) 1) (hξ_star : IsSubsamplingDesign f_X α f_ξ_star) :
    dEfficiency (twoSidedDesign (affineDensity a b f_X) α)
      (affineDensity a b f_ξ_star) (affineParam a b β) =
      dEfficiency (twoSidedDesign f_X α) f_ξ_star β := by
  rw [← affineDensity_twoSidedDesign_of_pos b ha hf hα]
  exact dEfficiency_affine b ha.ne' β hf hm
    (isSubsamplingDesign_twoSidedDesign hf hα) hξ_star

end Papers.arxiv_2403_18432
