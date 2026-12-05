module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Rebecca Morrison and Estelle Basor, "Exact mean and covariance formulas after diagonal
   transformations of a multivariate normal", arXiv:2407.00240 (v1),
   https://arxiv.org/abs/2407.00240v1. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_00240.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Section 2: General Mean and Covariance Integral Formulas

This module formalizes Section 2 of *Exact mean and covariance formulas after diagonal
transformations of a multivariate normal*:

1. **Marginal transformed mean** `ν_i`: integral representation against `exp(-x^2 / (2 σ_{ii}))`
   and `HasGaussianIntegrability` transport under `multivariateGaussian 0 S`.
2. **Bivariate transformed covariance** `τ_{ij}` (`(\ref{tau.int})`): joint integrability from
   Condition (1) alone whenever `d = σ_{ii} σ_{jj} - σ_{ij}^2 > 0`, and equality with the exact
   double Gaussian-kernel integral `c ∫∫ f_i(x) f_j(w) exp(...) dx dw - ν_i ν_j`.
3. **Diagonal variance formula** `τ_{ii}` (`(\ref{tau.ii})`) and the heat-kernel limiting
   argument (`σ_{ij} = σ_{ii}`, `σ_{jj} → σ_{ii}^+`).
4. **Odd/even cancellation and parity split**: vanishing of odd-even covariance terms and the
   decomposition `τ_{ij} = τ_{ij}(f_{io}, f_{jo}) + τ_{ij}(f_{ie}, f_{je})`.

## Main declarations

* `transformedMean_eq_integral_gaussian`, `integrable_eval_comp_multivariateGaussian`:
  Section 2 marginal mean `ν_i` and integrability under Condition (1).
* `integrable_bivariate_mul_gaussian_of_hasGaussianIntegrability`,
  `transformedCovPair_eq_integral`, `transformedCovPair_eq_iterated_integral`,
  `HasLaw.cov_comp_eq_integral`: Section 2 off-diagonal formula `(\ref{tau.int})`.
* `transformedCovPair_self_eq_integral`, `tendsto_bivariateGaussian_integral_heat_kernel`:
  Section 2 variance formula `(\ref{tau.ii})` and its heat-kernel limit.
* `transformedMean_eq_zero_of_odd`, `transformedCovPair_eq_zero_of_odd_even`,
  `transformedCovPair_oddPart_add_evenPart`, `transformedCovPair_eq_integral_parity_split`:
  Section 2 odd/even cancellation and parity split.

## Source correspondence (`paper.tex`)

* Section 2 (Condition (1), `ν_i`, Eq. `(\ref{tau.int})`, Eq. `(\ref{tau.ii})`, heat-kernel
  limit, odd/even split): all main declarations above.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2407_00240

/-! ### 1. Marginal Mean Formula `ν_i` -/

/-- Under `v > 0`, `transformedMean v f` equals `(√(2πv))⁻¹ ∫ f(x) exp(-x^2 / (2v)) dx`. -/
theorem transformedMean_eq_integral_gaussian {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) :
    transformedMean v f =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * ∫ x : ℝ, f x * Real.exp (-(x ^ 2) / (2 * v)) := by
  have hv_ne : v.toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr hv
  rw [transformedMean_def, integral_gaussianReal_eq_integral_smul hv_ne, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, gaussianPDFReal, sub_zero, Real.coe_toNNReal v hv.le]
  ring

theorem HasGaussianIntegrability.aestronglyMeasurable_gaussianReal {f : ℝ → ℝ}
    (hf : HasGaussianIntegrability f) {v : ℝ≥0} (hv : v ≠ 0) :
    AEStronglyMeasurable f (gaussianReal 0 v) :=
  hf.aestronglyMeasurable.mono_ac (gaussianReal_absolutelyContinuous 0 hv)

theorem integrable_eval_comp_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) (hi : 0 < S i i)
    {f : ℝ → ℝ} (hf : HasGaussianIntegrability f) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ f (x i)) (multivariateGaussian 0 S) := by
  have hv_ne : (S i i).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr hi
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ ι)) hS (i := i)
  have h0 : (0 : EuclideanSpace ℝ ι) i = 0 := rfl
  rw [h0] at hmp
  exact hmp.integrable_comp_of_integrable (hf.integrable_gaussianReal hv_ne)

/-- Expectation of `f (x i)` under `multivariateGaussian 0 S` equals `ν_i`. -/
theorem integral_eval_comp_multivariateGaussian_eq_integral_gaussian {ι : Type*}
    [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι)
    (hi : 0 < S i i) {f : ℝ → ℝ} (hf : HasGaussianIntegrability f) :
    ∫ x : EuclideanSpace ℝ ι, f (x i) ∂(multivariateGaussian 0 S) =
      (Real.sqrt (2 * Real.pi * S i i))⁻¹ *
        ∫ x : ℝ, f x * Real.exp (-(x ^ 2) / (2 * S i i)) := by
  have hv_ne : (S i i).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    exact not_le.mpr hi
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ ι)) hS (i := i)
  have h0 : (0 : EuclideanSpace ℝ ι) i = 0 := rfl
  rw [h0] at hmp
  have hmap := integral_map hmp.measurable.aemeasurable
    (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable_gaussianReal hv_ne)
  rw [hmp.map_eq] at hmap
  simpa only [Function.comp_def, transformedMean_def] using
    hmap.symm.trans (transformedMean_eq_integral_gaussian hi f)

/-! ### 2. Bivariate Gaussian Kernel Formula `(\ref{tau.int})` -/

private lemma quadratic_form_lower_bound {σii σjj σij : ℝ} (hii : 0 < σii) (hjj : 0 < σjj)
    (hdet : 0 < σii * σjj - σij ^ 2) (x w : ℝ) :
    (4 * σii)⁻¹ * x ^ 2 + (4 * σjj)⁻¹ * w ^ 2 ≤
      (σjj * x ^ 2 - 2 * σij * x * w + σii * w ^ 2) / (2 * (σii * σjj - σij ^ 2)) := by
  set d : ℝ := σii * σjj - σij ^ 2
  set A : ℝ := (σii * σjj + σij ^ 2) / (2 * σii)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hid : (σjj - d / (2 * σii)) * x ^ 2 - 2 * σij * x * w + (σii - d / (2 * σjj)) * w ^ 2 =
      A * (x - (σij / A) * w) ^ 2 + (d ^ 2 / (4 * σii * σjj * A)) * w ^ 2 := by
    dsimp only [A, d]
    field_simp [hii.ne', hjj.ne']
    ring
  have hnonneg : 0 ≤ (σjj - d / (2 * σii)) * x ^ 2 - 2 * σij * x * w +
      (σii - d / (2 * σjj)) * w ^ 2 := by
    rw [hid]
    exact add_nonneg (mul_nonneg hA.le (sq_nonneg _))
      (mul_nonneg (by positivity) (sq_nonneg _))
  have hstep : d / (2 * σii) * x ^ 2 + d / (2 * σjj) * w ^ 2 ≤
      σjj * x ^ 2 - 2 * σij * x * w + σii * w ^ 2 := by linarith
  have hdiv : (d / (2 * σii) * x ^ 2 + d / (2 * σjj) * w ^ 2) / (2 * d) ≤
      (σjj * x ^ 2 - 2 * σij * x * w + σii * w ^ 2) / (2 * d) :=
    div_le_div_of_nonneg_right hstep (by linarith)
  have hsimp : (d / (2 * σii) * x ^ 2 + d / (2 * σjj) * w ^ 2) / (2 * d) =
      (4 * σii)⁻¹ * x ^ 2 + (4 * σjj)⁻¹ * w ^ 2 := by
    field_simp [hdet.ne', hii.ne', hjj.ne']
    ring
  linarith [hsimp]

private lemma pos_diag_of_pos_det {ι : Type*}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι} (hdet : 0 < S i i * S j j - S i j ^ 2) :
    0 < S i i ∧ 0 < S j j := by
  have hii_nn : 0 ≤ S i i := hS.diag_nonneg
  have hjj_nn : 0 ≤ S j j := hS.diag_nonneg
  have hmul : 0 < S i i * S j j := lt_of_le_of_lt (sq_nonneg _) (by linarith)
  constructor
  · by_contra hle
    have hii0 : S i i = 0 := le_antisymm (not_lt.mp hle) hii_nn
    rw [hii0, zero_mul] at hmul
    exact lt_irrefl 0 hmul
  · by_contra hle
    have hjj0 : S j j = 0 := le_antisymm (not_lt.mp hle) hjj_nn
    rw [hjj0, mul_zero] at hmul
    exact lt_irrefl 0 hmul

private lemma bivariateCovMatrix_det {v₁ v₂ c : ℝ} :
    (bivariateCovMatrix v₁ v₂ c).det = v₁ * v₂ - c ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [bivariateCovMatrix_zero_zero, bivariateCovMatrix_zero_one,
    bivariateCovMatrix_one_zero, bivariateCovMatrix_one_one]
  ring

private lemma bivariateCovMatrix_inv {v₁ v₂ c : ℝ} (hdet : v₁ * v₂ - c ^ 2 ≠ 0) :
    (bivariateCovMatrix v₁ v₂ c)⁻¹ =
      (v₁ * v₂ - c ^ 2)⁻¹ • bivariateCovMatrix v₂ v₁ (-c) := by
  apply Matrix.inv_eq_left_inv
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, bivariateCovMatrix_zero_zero,
      bivariateCovMatrix_zero_one, bivariateCovMatrix_one_zero, bivariateCovMatrix_one_one]
  · field_simp [hdet]; ring
  · field_simp [hdet]; ring
  · field_simp [hdet]; ring
  · field_simp [hdet]; ring

private lemma submatrix_finTwo_eq_bivariateCovMatrix {ι : Type*}
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    S.submatrix ![i, j] ![i, j] = bivariateCovMatrix (S i i) (S j j) (S i j) := by
  have hsymm : S j i = S i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian i) j
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [hsymm, bivariateCovMatrix_zero_zero, bivariateCovMatrix_zero_one,
      bivariateCovMatrix_one_zero, bivariateCovMatrix_one_one]

private def prodFinTwoMeasEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma prodFinTwoMeasEquiv_apply (p : ℝ × ℝ) (k : Fin 2) :
    prodFinTwoMeasEquiv p k = if k = 0 then p.1 else p.2 := by
  fin_cases k <;> rfl

private lemma prodFinTwoMeasEquiv_symm_apply (y : EuclideanSpace ℝ (Fin 2)) :
    prodFinTwoMeasEquiv.symm y = (y 0, y 1) := rfl

private lemma measurePreserving_prodFinTwoMeasEquiv :
    MeasurePreserving prodFinTwoMeasEquiv
      ((volume : Measure ℝ).prod (volume : Measure ℝ))
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) (volume : Measure (Fin 2 → ℝ)) :=
    (volume_preserving_finTwoArrow ℝ).symm
  exact (PiLp.volume_preserving_toLp (Fin 2)).comp h1

private lemma multivariateGaussianPDFReal_bivariateCovMatrix {σii σjj σij : ℝ}
    (hdet : 0 < σii * σjj - σij ^ 2) (p : ℝ × ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 (bivariateCovMatrix σii σjj σij)
        (prodFinTwoMeasEquiv p) =
      (Real.sqrt (σii * σjj - σij ^ 2) * (2 * Real.pi))⁻¹ *
        Real.exp (-(σjj * p.1 ^ 2) / (2 * (σii * σjj - σij ^ 2))) *
        Real.exp (σij * p.1 * p.2 / (σii * σjj - σij ^ 2)) *
        Real.exp (-(σii * p.2 ^ 2) / (2 * (σii * σjj - σij ^ 2))) := by
  set d : ℝ := σii * σjj - σij ^ 2
  set S₂ : Matrix (Fin 2) (Fin 2) ℝ := bivariateCovMatrix σii σjj σij
  have hpi : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hd : S₂.det ^ (-(1 : ℝ) / 2) = (Real.sqrt d)⁻¹ := by
    rw [bivariateCovMatrix_det]
    change d ^ (-(1 : ℝ) / 2) = (Real.sqrt d)⁻¹
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet.le]
    congr 1
    ring
  have hinner :
      ⟪prodFinTwoMeasEquiv p, S₂⁻¹.toEuclideanLin (prodFinTwoMeasEquiv p)⟫ =
        (σjj * p.1 ^ 2 - 2 * σij * p.1 * p.2 + σii * p.2 ^ 2) / d := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, bivariateCovMatrix_inv hdet.ne']
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, prodFinTwoMeasEquiv_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      Matrix.smul_apply, smul_eq_mul, bivariateCovMatrix_zero_zero, bivariateCovMatrix_zero_one,
      bivariateCovMatrix_one_zero, bivariateCovMatrix_one_one]
    dsimp only [d]
    field_simp [hdet.ne']
    ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero, hpi, hd, hinner]
  have hexp_rhs :
      (Real.sqrt d * (2 * Real.pi))⁻¹ *
          Real.exp (-(σjj * p.1 ^ 2) / (2 * d)) *
          Real.exp (σij * p.1 * p.2 / d) *
          Real.exp (-(σii * p.2 ^ 2) / (2 * d)) =
        (2 * Real.pi)⁻¹ * (Real.sqrt d)⁻¹ *
          Real.exp (-((σjj * p.1 ^ 2 - 2 * σij * p.1 * p.2 + σii * p.2 ^ 2) / d) / 2) := by
    rw [mul_inv, mul_comm (Real.sqrt d)⁻¹, mul_assoc ((2 * Real.pi)⁻¹ * _),
      mul_assoc ((2 * Real.pi)⁻¹ * _), ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp [hdet.ne']
    ring
  exact hexp_rhs.symm

private lemma integrable_bivariateGaussian_kernel_prod {σii σjj σij : ℝ} (hii : 0 < σii)
    (hjj : 0 < σjj) (hdet : 0 < σii * σjj - σij ^ 2)
    {f g : ℝ → ℝ} (hf : HasGaussianIntegrability f) (hg : HasGaussianIntegrability g) :
    Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2 *
      TauCeti.Probability.multivariateGaussianPDFReal 0 (bivariateCovMatrix σii σjj σij)
        (prodFinTwoMeasEquiv p)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  let d : ℝ := σii * σjj - σij ^ 2
  let c : ℝ := (Real.sqrt d * (2 * Real.pi))⁻¹
  have hc_nn : 0 ≤ c := by positivity
  have h1 := hf.integrable_abs_exp_neg_mul_sq (show (0 : ℝ) < (4 * σii)⁻¹ by positivity)
  have h2 := hg.integrable_abs_exp_neg_mul_sq (show (0 : ℝ) < (4 * σjj)⁻¹ by positivity)
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      c * ((|f p.1| * Real.exp (-(4 * σii)⁻¹ * p.1 ^ 2)) *
        (|g p.2| * Real.exp (-(4 * σjj)⁻¹ * p.2 ^ 2))))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (h1.mul_prod h2).const_mul c
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1 * g p.2 *
      TauCeti.Probability.multivariateGaussianPDFReal 0 (bivariateCovMatrix σii σjj σij)
        (prodFinTwoMeasEquiv p)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hf_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hg_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hpdf_m : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 (bivariateCovMatrix σii σjj σij)
          (prodFinTwoMeasEquiv p)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      ((TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 _).comp
        prodFinTwoMeasEquiv.measurable).aestronglyMeasurable
    exact (hf_m.mul hg_m).mul hpdf_m
  refine hdom.mono' hmeas (.of_forall fun p ↦ ?_)
  have hpdf_eq := multivariateGaussianPDFReal_bivariateCovMatrix hdet p
  change |f p.1 * g p.2 * TauCeti.Probability.multivariateGaussianPDFReal 0
      (bivariateCovMatrix σii σjj σij) (prodFinTwoMeasEquiv p)| ≤ _
  rw [hpdf_eq]
  change |f p.1 * g p.2 * (c * Real.exp (-(σjj * p.1 ^ 2) / (2 * d)) *
      Real.exp (σij * p.1 * p.2 / d) * Real.exp (-(σii * p.2 ^ 2) / (2 * d)))| ≤ _
  have hkernel :
      c * Real.exp (-(σjj * p.1 ^ 2) / (2 * d)) * Real.exp (σij * p.1 * p.2 / d) *
          Real.exp (-(σii * p.2 ^ 2) / (2 * d)) =
        c * Real.exp (-((σjj * p.1 ^ 2 - 2 * σij * p.1 * p.2 + σii * p.2 ^ 2) / (2 * d))) := by
    rw [mul_assoc c, mul_assoc c, ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp [hdet.ne']
    ring
  rw [hkernel, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc_nn, abs_of_pos (Real.exp_pos _)]
  have hle_exp :
      Real.exp (-((σjj * p.1 ^ 2 - 2 * σij * p.1 * p.2 + σii * p.2 ^ 2) / (2 * d))) ≤
        Real.exp (-(4 * σii)⁻¹ * p.1 ^ 2) * Real.exp (-(4 * σjj)⁻¹ * p.2 ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      have hq := quadratic_form_lower_bound hii hjj hdet p.1 p.2
      change (4 * σii)⁻¹ * p.1 ^ 2 + (4 * σjj)⁻¹ * p.2 ^ 2 ≤
        (σjj * p.1 ^ 2 - 2 * σij * p.1 * p.2 + σii * p.2 ^ 2) / (2 * d) at hq
      linarith)
  have hmul_le : (|f p.1| * |g p.2|) * (c *
      Real.exp (-((σjj * p.1 ^ 2 - 2 * σij * p.1 * p.2 + σii * p.2 ^ 2) / (2 * d)))) ≤
      (|f p.1| * |g p.2|) * (c *
        (Real.exp (-(4 * σii)⁻¹ * p.1 ^ 2) * Real.exp (-(4 * σjj)⁻¹ * p.2 ^ 2))) := by
    gcongr
  refine hmul_le.trans_eq ?_
  ring

private lemma map_pairFinTwo_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map
        (fun x ↦ WithLp.toLp 2 fun k : Fin 2 ↦ x (![i, j] k)) =
      multivariateGaussian 0 (bivariateCovMatrix (S i i) (S j j) (S i j)) := by
  have h := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) hS ![i, j]
  have h0 : (WithLp.toLp 2 fun k : Fin 2 ↦ (0 : EuclideanSpace ℝ ι) (![i, j] k)) =
      (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext k; rfl
  rwa [h0, submatrix_finTwo_eq_bivariateCovMatrix hS i j] at h

/-- Under `S.PosSemidef`, `0 < S i i * S j j - S i j ^ 2`, and Condition (1)
(`HasGaussianIntegrability`) for `f` and `g`, the product `x ↦ f (x i) * g (x j)` is integrable
under `multivariateGaussian 0 S`. -/
theorem integrable_bivariate_mul_gaussian_of_hasGaussianIntegrability
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {i j : ι} (hdet : 0 < S i i * S j j - S i j ^ 2)
    {f g : ℝ → ℝ} (hf : HasGaussianIntegrability f) (hg : HasGaussianIntegrability g) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ f (x i) * g (x j)) (multivariateGaussian 0 S) := by
  obtain ⟨hii, hjj⟩ := pos_diag_of_pos_det hS hdet
  set S₂ : Matrix (Fin 2) (Fin 2) ℝ := bivariateCovMatrix (S i i) (S j j) (S i j)
  have hS₂ : S₂.PosDef := posDef_bivariateCovMatrix hii hjj hdet
  have hvol := integrable_bivariateGaussian_kernel_prod hii hjj hdet hf hg
  have hmp_e := measurePreserving_prodFinTwoMeasEquiv
  have he_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (f (prodFinTwoMeasEquiv.symm y).1 * g (prodFinTwoMeasEquiv.symm y).2) *
        TauCeti.Probability.multivariateGaussianPDFReal 0 S₂ y)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hmp_e.integrable_comp_emb prodFinTwoMeasEquiv.measurableEmbedding]
    refine hvol.congr (.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_def]
    rw [prodFinTwoMeasEquiv.symm_apply_apply]
  have hdens_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      f (prodFinTwoMeasEquiv.symm y).1 * g (prodFinTwoMeasEquiv.symm y).2)
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).withDensity
        (TauCeti.Probability.multivariateGaussianPDF 0 S₂)) :=
    (integrable_withDensity_iff_integrable_smul'
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₂)
      (.of_forall fun y ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S₂ y)).mpr
      (by simpa only [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul,
        mul_comm (TauCeti.Probability.multivariateGaussianPDFReal 0 S₂ _)] using he_int)
  rw [← TauCeti.Probability.multivariateGaussian_eq_withDensity hS₂ 0] at hdens_int
  let π₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 fun k : Fin 2 ↦ x (![i, j] k)
  have hmap_π₂ : (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map π₂ =
      multivariateGaussian 0 S₂ := map_pairFinTwo_multivariateGaussian hS i j
  have hπ₂_meas : Measurable π₂ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun k ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (![i, j] k)).continuous.measurable)
  have hint_comp := (integrable_map_measure (μ := multivariateGaussian 0 S)
    (by rw [hmap_π₂]; exact hdens_int.aestronglyMeasurable) hπ₂_meas.aemeasurable).mp
    (by rwa [hmap_π₂])
  refine hint_comp.congr (.of_forall fun x ↦ ?_)
  dsimp only [Function.comp_def, π₂]
  rw [prodFinTwoMeasEquiv_symm_apply]
  simp

private lemma integral_bivariate_mul_gaussian_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι} (hdet : 0 < S i i * S j j - S i j ^ 2)
    (F : ℝ × ℝ → ℝ) (hF_meas : AEStronglyMeasurable F ((volume : Measure ℝ).prod volume)) :
    ∫ x : EuclideanSpace ℝ ι, F (x i, x j) ∂(multivariateGaussian 0 S) =
      ∫ p : ℝ × ℝ, F p *
        TauCeti.Probability.multivariateGaussianPDFReal 0
          (bivariateCovMatrix (S i i) (S j j) (S i j))
          (prodFinTwoMeasEquiv p) ∂((volume : Measure ℝ).prod volume) := by
  obtain ⟨hii, hjj⟩ := pos_diag_of_pos_det hS hdet
  set S₂ : Matrix (Fin 2) (Fin 2) ℝ := bivariateCovMatrix (S i i) (S j j) (S i j)
  have hS₂ : S₂.PosDef := posDef_bivariateCovMatrix hii hjj hdet
  have hmp_e := measurePreserving_prodFinTwoMeasEquiv
  let π₂ : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 fun k : Fin 2 ↦ x (![i, j] k)
  have hmap_π₂ : (multivariateGaussian (0 : EuclideanSpace ℝ ι) S).map π₂ =
      multivariateGaussian 0 S₂ := map_pairFinTwo_multivariateGaussian hS i j
  have hπ₂_meas : Measurable π₂ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun k ↦
        (EuclideanSpace.proj (𝕜 := ℝ) (![i, j] k)).continuous.measurable)
  have he_aesm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      F (prodFinTwoMeasEquiv.symm y)) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    hF_meas.comp_quasiMeasurePreserving hmp_e.symm.quasiMeasurePreserving
  have hdens_aesm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      F (prodFinTwoMeasEquiv.symm y)) (multivariateGaussian 0 S₂) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS₂ 0]
    exact he_aesm.mono_ac (withDensity_absolutelyContinuous _ _)
  have hstep1 : ∫ x : EuclideanSpace ℝ ι, F (x i, x j) ∂(multivariateGaussian 0 S) =
      ∫ y : EuclideanSpace ℝ (Fin 2), F (prodFinTwoMeasEquiv.symm y)
        ∂(multivariateGaussian 0 S₂) := by
    rw [← hmap_π₂, integral_map hπ₂_meas.aemeasurable (hmap_π₂ ▸ hdens_aesm)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [π₂]
    rw [prodFinTwoMeasEquiv_symm_apply]
    simp
  have hstep2 : ∫ y : EuclideanSpace ℝ (Fin 2), F (prodFinTwoMeasEquiv.symm y)
        ∂(multivariateGaussian 0 S₂) =
      ∫ y : EuclideanSpace ℝ (Fin 2),
        F (prodFinTwoMeasEquiv.symm y) * TauCeti.Probability.multivariateGaussianPDFReal 0 S₂ y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS₂ 0,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S₂)
        (.of_forall fun y ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S₂ y)]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]
  have hstep3 : ∫ y : EuclideanSpace ℝ (Fin 2),
        F (prodFinTwoMeasEquiv.symm y) * TauCeti.Probability.multivariateGaussianPDFReal 0 S₂ y
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      ∫ p : ℝ × ℝ, F p *
          TauCeti.Probability.multivariateGaussianPDFReal 0 S₂ (prodFinTwoMeasEquiv p)
        ∂((volume : Measure ℝ).prod volume) := by
    rw [← hmp_e.integral_comp' (f := prodFinTwoMeasEquiv) (g := fun y ↦
      F (prodFinTwoMeasEquiv.symm y) * TauCeti.Probability.multivariateGaussianPDFReal 0 S₂ y)]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [prodFinTwoMeasEquiv.symm_apply_apply]
  exact hstep1.trans (hstep2.trans hstep3)

/-- Section 2 bivariate integral formula `(\ref{tau.int})` for `τ_{ij}`:
`τ_{ij} = c ∫∫ f_i(x) f_j(w) e^{-σ_{jj} x^2/(2d)} e^{σ_{ij} x w/d} e^{-σ_{ii} w^2/(2d)} dx dw`
`- ν_i ν_j` under `S.PosSemidef`, `d = σ_{ii} σ_{jj} - σ_{ij}^2 > 0`, and Condition (1) alone. -/
theorem transformedCovPair_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hdet : 0 < S i i * S j j - S i j ^ 2)
    {f g : ℝ → ℝ} (hf : HasGaussianIntegrability f) (hg : HasGaussianIntegrability g) :
    transformedCovPair S i j f g =
      (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹ *
        (∫ p : ℝ × ℝ, f p.1 * g p.2 *
          Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
          Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
          Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))) -
        transformedMean (S i i) f * transformedMean (S j j) g := by
  obtain ⟨hii, hjj⟩ := pos_diag_of_pos_det hS hdet
  have hfi := integrable_eval_comp_multivariateGaussian hS i hii hf
  have hgj := integrable_eval_comp_multivariateGaussian hS j hjj hg
  have hmul := integrable_bivariate_mul_gaussian_of_hasGaussianIntegrability hS hdet hf hg
  rw [transformedCovPair_def, covariance_eq_sub_of_integrable hfi hgj hmul]
  have hmean_i : ∫ x : EuclideanSpace ℝ ι, f (x i) ∂(multivariateGaussian 0 S) =
      transformedMean (S i i) f := by
    rw [integral_eval_comp_multivariateGaussian_eq_integral_gaussian hS i hii hf,
      ← transformedMean_eq_integral_gaussian hii f]
  have hmean_j : ∫ x : EuclideanSpace ℝ ι, g (x j) ∂(multivariateGaussian 0 S) =
      transformedMean (S j j) g := by
    rw [integral_eval_comp_multivariateGaussian_eq_integral_gaussian hS j hjj hg,
      ← transformedMean_eq_integral_gaussian hjj g]
  have hF_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
      ((volume : Measure ℝ).prod volume) :=
    (hf.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hprod := integral_bivariate_mul_gaussian_eq_prod hS hdet (fun p : ℝ × ℝ ↦ f p.1 * g p.2)
    hF_meas
  rw [hmean_i, hmean_j, hprod, Measure.volume_eq_prod ℝ ℝ]
  have hkernel : ∫ p : ℝ × ℝ, (f p.1 * g p.2) *
        TauCeti.Probability.multivariateGaussianPDFReal 0
          (bivariateCovMatrix (S i i) (S j j) (S i j)) (prodFinTwoMeasEquiv p)
        ∂((volume : Measure ℝ).prod volume) =
      (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹ *
        ∫ p : ℝ × ℝ, f p.1 * g p.2 *
          Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
          Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
          Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))
        ∂((volume : Measure ℝ).prod volume) := by
    rw [← integral_const_mul (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only
    rw [multivariateGaussianPDFReal_bivariateCovMatrix hdet p]
    ring
  rw [hkernel]

/-- Iterated integral form of `(\ref{tau.int})` matching `∫ x, ∫ w, ... dw dx - ν_i ν_j`. -/
theorem transformedCovPair_eq_iterated_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hdet : 0 < S i i * S j j - S i j ^ 2)
    {f g : ℝ → ℝ} (hf : HasGaussianIntegrability f) (hg : HasGaussianIntegrability g) :
    transformedCovPair S i j f g =
      (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹ *
        (∫ x : ℝ, ∫ w : ℝ, f x * g w *
          Real.exp (-(S j j * x ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
          Real.exp (S i j * x * w / (S i i * S j j - S i j ^ 2)) *
          Real.exp (-(S i i * w ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))) -
        transformedMean (S i i) f * transformedMean (S j j) g := by
  obtain ⟨hii, hjj⟩ := pos_diag_of_pos_det hS hdet
  have hk := integrable_bivariateGaussian_kernel_prod hii hjj hdet hf hg
  have hc_ne : (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹ ≠ 0 := by positivity
  have hint_no_c : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2 *
      Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
      Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
      Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    refine (hk.const_mul (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))).congr
      (.of_forall fun p ↦ ?_)
    dsimp only
    rw [multivariateGaussianPDFReal_bivariateCovMatrix hdet p]
    field_simp [hc_ne]
  rw [transformedCovPair_eq_integral hS hdet hf hg, Measure.volume_eq_prod ℝ ℝ,
    integral_prod _ hint_no_c]

/-- `HasLaw` version of `(\ref{tau.int})` for any random vector `X ~ N(0, S)`. -/
theorem HasLaw.cov_comp_eq_integral {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) {i j : ι}
    (hdet : 0 < S i i * S j j - S i j ^ 2)
    {f g : ℝ → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf : HasGaussianIntegrability f) (hg : HasGaussianIntegrability g) :
    cov[fun ω ↦ f (X ω i), fun ω ↦ g (X ω j); P] =
      (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹ *
        (∫ p : ℝ × ℝ, f p.1 * g p.2 *
          Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
          Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
          Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))) -
        transformedMean (S i i) f * transformedMean (S j j) g := by
  rw [HasLaw.cov_comp_eq_transformedCovPair hX i j hf_meas hg_meas]
  exact transformedCovPair_eq_integral hS hdet hf hg

/-! ### 3. Diagonal Variance Formula `(\ref{tau.ii})` and Heat-Kernel Limit -/

/-- Section 2 diagonal variance formula `(\ref{tau.ii})`:
`τ_{ii} = (2π σ_{ii})^{-1/2} ∫ f_i(x)^2 exp(-x^2 / (2 σ_{ii})) dx - ν_i^2`. -/
theorem transformedCovPair_self_eq_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) (hi : 0 < S i i)
    {f : ℝ → ℝ} (hf : HasGaussianIntegrability f)
    (hf2 : Integrable (fun x : ℝ ↦ f x ^ 2) (gaussianReal 0 (S i i).toNNReal)) :
    transformedCovPair S i i f f =
      (Real.sqrt (2 * Real.pi * S i i))⁻¹ *
        (∫ x : ℝ, f x ^ 2 * Real.exp (-(x ^ 2) / (2 * S i i))) -
        transformedMean (S i i) f ^ 2 := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ ι)) hS (i := i)
  have h0 : (0 : EuclideanSpace ℝ ι) i = 0 := rfl
  rw [h0] at hmp
  have hfi := integrable_eval_comp_multivariateGaussian hS i hi hf
  have hsq : Integrable (fun x : EuclideanSpace ℝ ι ↦ f (x i) * f (x i))
      (multivariateGaussian 0 S) := by
    simpa only [Function.comp_def, ← sq] using hmp.integrable_comp_of_integrable hf2
  rw [transformedCovPair_def, covariance_eq_sub_of_integrable hfi hfi hsq]
  have hmean : ∫ x : EuclideanSpace ℝ ι, f (x i) ∂(multivariateGaussian 0 S) =
      transformedMean (S i i) f := by
    rw [integral_eval_comp_multivariateGaussian_eq_integral_gaussian hS i hi hf,
      ← transformedMean_eq_integral_gaussian hi f]
  have hmap_sq : ∫ x : EuclideanSpace ℝ ι, f (x i) * f (x i) ∂(multivariateGaussian 0 S) =
      transformedMean (S i i) (fun x ↦ f x ^ 2) := by
    have hmap := integral_map hmp.measurable.aemeasurable
      (by rw [hmp.map_eq]; exact hf2.aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    simpa only [Function.comp_def, ← sq, transformedMean_def] using hmap.symm
  rw [hmean, hmap_sq, transformedMean_eq_integral_gaussian hi (fun x ↦ f x ^ 2), sq]

private lemma integrable_exp_abs_mul_exp_neg_sq {f : ℝ → ℝ} (hf_cont : Continuous f)
    {C M a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hbd : ∀ x : ℝ, |f x| ≤ C * Real.exp (M * |x|)) :
    Integrable (fun x : ℝ ↦ |f x| * Real.exp (-a * x ^ 2)) volume := by
  have ha1 := (_root_.integrable_exp_neg_mul_sq ha).comp_sub_right (M / (2 * a))
  have ha2 := (_root_.integrable_exp_neg_mul_sq ha).comp_sub_right (-M / (2 * a))
  have hb1 : Integrable (fun x : ℝ ↦ Real.exp (M * x) * Real.exp (-a * x ^ 2)) volume := by
    refine (ha1.const_mul (Real.exp (M ^ 2 / (4 * a)))).congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp [ha.ne']; ring
  have hb2 : Integrable (fun x : ℝ ↦ Real.exp (-M * x) * Real.exp (-a * x ^ 2)) volume := by
    refine (ha2.const_mul (Real.exp ((-M) ^ 2 / (4 * a)))).congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; field_simp [ha.ne']; ring
  have hdom : Integrable (fun x : ℝ ↦ C * (Real.exp (M * x) * Real.exp (-a * x ^ 2) +
      Real.exp (-M * x) * Real.exp (-a * x ^ 2))) volume := (hb1.add hb2).const_mul C
  refine hdom.mono' (hf_cont.abs.aestronglyMeasurable.mul (by fun_prop)) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
  have hle : Real.exp (M * |x|) ≤ Real.exp (M * x) + Real.exp (-M * x) := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-M * x)]
    · rw [abs_of_neg hx, mul_neg, ← neg_mul]; linarith [Real.exp_pos (M * x)]
  calc |f x| * Real.exp (-a * x ^ 2)
      ≤ (C * Real.exp (M * |x|)) * Real.exp (-a * x ^ 2) := by gcongr; exact hbd x
    _ ≤ (C * (Real.exp (M * x) + Real.exp (-M * x))) * Real.exp (-a * x ^ 2) := by gcongr
    _ = C * (Real.exp (M * x) * Real.exp (-a * x ^ 2) +
          Real.exp (-M * x) * Real.exp (-a * x ^ 2)) := by ring

private lemma integrable_exp_abs_mul_gaussianReal_density {c v : ℝ} (hv : 0 < v) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x|) * Real.exp (-(x ^ 2) / (2 * v))) volume := by
  have hv_ne : v.toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr hv
  have hmgf : Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) (gaussianReal 0 v.toNNReal) :=
    integrable_exp_mul_abs (integrable_exp_mul_gaussianReal c)
      (integrable_exp_mul_gaussianReal (-c))
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv_ne] at hmgf
  refine (hmgf.const_mul (Real.sqrt (2 * Real.pi * v))).congr (.of_forall fun x ↦ ?_)
  simp only [smul_eq_mul, gaussianPDFReal, sub_zero, Real.coe_toNNReal v hv.le]
  have hs : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hs]

/-- Heat-kernel limiting argument (Section 2, line 272): setting `σ_{ij} = σ` and
`σ_{jj} = σ + ε` with `ε → 0⁺`, completing the square in the bivariate Gaussian kernel reduces the
double integral to a 1D Gaussian heat kernel and converges to the diagonal integral in
`(\ref{tau.ii})`. -/
theorem tendsto_bivariateGaussian_integral_heat_kernel {σ : ℝ} (hσ : 0 < σ)
    {f : ℝ → ℝ} (hf_cont : Continuous f)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hbd : ∀ x : ℝ, |f x| ≤ C * Real.exp (M * |x|)) :
    Tendsto (fun ε : ℝ ↦
      (Real.sqrt (σ * ε) * (2 * Real.pi))⁻¹ *
        ∫ p : ℝ × ℝ, f p.1 * f p.2 *
          Real.exp (-((σ + ε) * p.1 ^ 2) / (2 * (σ * ε))) *
          Real.exp (σ * p.1 * p.2 / (σ * ε)) *
          Real.exp (-(σ * p.2 ^ 2) / (2 * (σ * ε))))
      (𝓝[>] 0)
      (𝓝 ((Real.sqrt (2 * Real.pi * σ))⁻¹ *
        ∫ x : ℝ, f x ^ 2 * Real.exp (-(x ^ 2) / (2 * σ)))) := by
  let g : ℝ → ℝ × ℝ → ℝ := fun ε q ↦
    (Real.sqrt (2 * Real.pi * σ))⁻¹ *
      (f q.1 * f (q.1 + Real.sqrt ε * q.2) * Real.exp (-(q.1 ^ 2) / (2 * σ))) *
      gaussianPDFReal 0 1 q.2
  have hrewrite : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Real.sqrt (σ * ε) * (2 * Real.pi))⁻¹ *
        ∫ p : ℝ × ℝ, f p.1 * f p.2 *
          Real.exp (-((σ + ε) * p.1 ^ 2) / (2 * (σ * ε))) *
          Real.exp (σ * p.1 * p.2 / (σ * ε)) *
          Real.exp (-(σ * p.2 ^ 2) / (2 * (σ * ε))) =
        ∫ q : ℝ × ℝ, g ε q := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    have hsq_ε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
    have hconst : (Real.sqrt (σ * ε) * (2 * Real.pi))⁻¹ =
        (Real.sqrt (2 * Real.pi * σ))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt ε)⁻¹ := by
      have h1 : Real.sqrt (σ * ε) = Real.sqrt σ * Real.sqrt ε := Real.sqrt_mul hσ.le ε
      have h2 : Real.sqrt (2 * Real.pi * σ) = Real.sqrt (2 * Real.pi) * Real.sqrt σ :=
        Real.sqrt_mul Real.two_pi_pos.le σ
      have h3 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt Real.two_pi_pos.le
      rw [h1, h2]
      field_simp [hsq_ε.ne', (Real.sqrt_pos.mpr hσ).ne', (Real.sqrt_pos.mpr Real.two_pi_pos).ne']
      linarith
    have hlin_int : ∀ x : ℝ,
        ∫ w : ℝ, f x * f w * Real.exp (-((σ + ε) * x ^ 2) / (2 * (σ * ε))) *
            Real.exp (σ * x * w / (σ * ε)) * Real.exp (-(σ * w ^ 2) / (2 * (σ * ε))) =
          Real.sqrt ε * Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2) / (2 * σ)) *
            ∫ z : ℝ, f x * f (x + Real.sqrt ε * z) * gaussianPDFReal 0 1 z := fun x ↦ by
      have hsub := Measure.integral_comp_mul_left (fun w : ℝ ↦
        f x * f (x + w) * Real.exp (-(x ^ 2) / (2 * σ)) *
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2 / (2 * ε)))) (Real.sqrt ε)
      have heq_sub : ∫ z : ℝ, f x * f (x + Real.sqrt ε * z) * Real.exp (-(x ^ 2) / (2 * σ)) *
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((Real.sqrt ε * z) ^ 2 / (2 * ε))) =
          ∫ z : ℝ, f x * f (x + Real.sqrt ε * z) * Real.exp (-(x ^ 2) / (2 * σ)) *
            gaussianPDFReal 0 1 z := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_pow, Real.sq_sqrt hε_pos.le]
        have heq_exp : -((ε * z ^ 2) / (2 * ε)) = -(z ^ 2 / 2) := by
          field_simp [hε_pos.ne']
        rw [heq_exp]
        ring
      have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (fun w : ℝ ↦
        f x * f w * Real.exp (-((σ + ε) * x ^ 2) / (2 * (σ * ε))) *
          Real.exp (σ * x * w / (σ * ε)) * Real.exp (-(σ * w ^ 2) / (2 * (σ * ε)))) x
      have hsimp : (fun w : ℝ ↦
          f x * f (w + x) * Real.exp (-((σ + ε) * x ^ 2) / (2 * (σ * ε))) *
            Real.exp (σ * x * (w + x) / (σ * ε)) *
            Real.exp (-(σ * (w + x) ^ 2) / (2 * (σ * ε)))) =
          fun w : ℝ ↦
            Real.sqrt (2 * Real.pi) * (f x * f (x + w) * Real.exp (-(x ^ 2) / (2 * σ)) *
              (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2 / (2 * ε)))) := by
        ext w
        have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
        have hexp_arg : -((σ + ε) * x ^ 2) / (2 * (σ * ε)) + σ * x * (w + x) / (σ * ε) +
            -(σ * (w + x) ^ 2) / (2 * (σ * ε)) = -(x ^ 2) / (2 * σ) + -(w ^ 2 / (2 * ε)) := by
          field_simp [hσ.ne', hε_pos.ne']
          ring
        have hexp_lhs :
            Real.exp (-((σ + ε) * x ^ 2) / (2 * (σ * ε))) *
                Real.exp (σ * x * (w + x) / (σ * ε)) *
                Real.exp (-(σ * (w + x) ^ 2) / (2 * (σ * ε))) =
              Real.exp (-(x ^ 2) / (2 * σ)) * Real.exp (-(w ^ 2 / (2 * ε))) := by
          rw [← Real.exp_add, ← Real.exp_add, hexp_arg, Real.exp_add]
        have hreassoc : f x * f (w + x) *
              Real.exp (-((σ + ε) * x ^ 2) / (2 * (σ * ε))) *
              Real.exp (σ * x * (w + x) / (σ * ε)) *
              Real.exp (-(σ * (w + x) ^ 2) / (2 * (σ * ε))) =
            f x * f (w + x) * (Real.exp (-((σ + ε) * x ^ 2) / (2 * (σ * ε))) *
              Real.exp (σ * x * (w + x) / (σ * ε)) *
              Real.exp (-(σ * (w + x) ^ 2) / (2 * (σ * ε)))) := by ring
        rw [hreassoc, hexp_lhs, add_comm w x]
        field_simp [hsqrt_ne]
      rw [← hshift, hsimp, integral_const_mul]
      rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hsq_ε), heq_sub] at hsub
      have hsub' : ∫ z : ℝ, f x * f (x + Real.sqrt ε * z) * Real.exp (-(x ^ 2) / (2 * σ)) *
            gaussianPDFReal 0 1 z =
          (Real.sqrt ε)⁻¹ * ∫ w : ℝ, f x * f (x + w) * Real.exp (-(x ^ 2) / (2 * σ)) *
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2 / (2 * ε))) := hsub
      have hpull : (fun z : ℝ ↦ f x * f (x + Real.sqrt ε * z) * Real.exp (-(x ^ 2) / (2 * σ)) *
            gaussianPDFReal 0 1 z) =
          fun z : ℝ ↦ Real.exp (-(x ^ 2) / (2 * σ)) *
            (f x * f (x + Real.sqrt ε * z) * gaussianPDFReal 0 1 z) := by
        ext z; ring
      calc Real.sqrt (2 * Real.pi) *
            ∫ w : ℝ, f x * f (x + w) * Real.exp (-(x ^ 2) / (2 * σ)) *
              (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2 / (2 * ε)))
          = Real.sqrt (2 * Real.pi) * (Real.sqrt ε *
              ∫ z : ℝ, f x * f (x + Real.sqrt ε * z) * Real.exp (-(x ^ 2) / (2 * σ)) *
                gaussianPDFReal 0 1 z) := by
              rw [hsub', ← mul_assoc (Real.sqrt ε), mul_inv_cancel₀ hsq_ε.ne', one_mul]
        _ = Real.sqrt (2 * Real.pi) * (Real.sqrt ε * (Real.exp (-(x ^ 2) / (2 * σ)) *
              ∫ z : ℝ, f x * f (x + Real.sqrt ε * z) * gaussianPDFReal 0 1 z)) := by
              rw [hpull, integral_const_mul]
        _ = Real.sqrt ε * Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2) / (2 * σ)) *
              ∫ z : ℝ, f x * f (x + Real.sqrt ε * z) * gaussianPDFReal 0 1 z := by ring
    have hg_int : Integrable (g ε) ((volume : Measure ℝ).prod volume) := by
      have hx_dom : Integrable (fun x : ℝ ↦
          (Real.sqrt (2 * Real.pi * σ))⁻¹ * (C ^ 2 * Real.exp (2 * M * |x|) *
            Real.exp (-(x ^ 2) / (2 * σ)))) volume :=
        (((integrable_exp_abs_mul_gaussianReal_density hσ).const_mul (C ^ 2)).const_mul
          (Real.sqrt (2 * Real.pi * σ))⁻¹).congr (.of_forall fun x ↦ by ring)
      have hz_dom : Integrable (fun z : ℝ ↦ Real.exp (M * Real.sqrt ε * |z|) *
          gaussianPDFReal 0 1 z) volume := by
        have hmgf : Integrable (fun z : ℝ ↦ Real.exp ((M * Real.sqrt ε) * |z|))
            (gaussianReal 0 1) :=
          integrable_exp_mul_abs (integrable_exp_mul_gaussianReal _)
            (integrable_exp_mul_gaussianReal _)
        rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
          one_ne_zero] at hmgf
        refine hmgf.congr (.of_forall fun z ↦ ?_)
        simp only [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 z)]
      refine (hx_dom.mul_prod hz_dom).mono' (by
        have hc_meas : Continuous (g ε) := by
          dsimp only [g]
          have hpdf : Continuous (gaussianPDFReal 0 1) := by
            rw [gaussianPDFReal_def]; fun_prop
          exact (continuous_const.mul ((hf_cont.comp continuous_fst).mul
            (hf_cont.comp (continuous_fst.add (continuous_const.mul continuous_snd))) |>.mul
            (Real.continuous_exp.comp ((continuous_fst.pow 2).neg.div_const _)))).mul
            (hpdf.comp continuous_snd)
        exact hc_meas.aestronglyMeasurable) (.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs]
      dsimp only [g]
      have hpdf_nn : 0 ≤ gaussianPDFReal 0 1 q.2 := gaussianPDFReal_nonneg 0 1 q.2
      have htri : |q.1 + Real.sqrt ε * q.2| ≤ |q.1| + Real.sqrt ε * |q.2| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hsq_ε.le])
      have hfb1 := hbd q.1
      have hfb2 := (hbd (q.1 + Real.sqrt ε * q.2)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hM)) hC)
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi * σ))⁻¹),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg hpdf_nn]
      calc (Real.sqrt (2 * Real.pi * σ))⁻¹ *
            ((|f q.1| * |f (q.1 + Real.sqrt ε * q.2)|) * Real.exp (-(q.1 ^ 2) / (2 * σ))) *
            gaussianPDFReal 0 1 q.2
          ≤ (Real.sqrt (2 * Real.pi * σ))⁻¹ *
              ((C * Real.exp (M * |q.1|) *
                (C * Real.exp (M * (|q.1| + Real.sqrt ε * |q.2|)))) *
                Real.exp (-(q.1 ^ 2) / (2 * σ))) * gaussianPDFReal 0 1 q.2 := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul hfb1 hfb2 (abs_nonneg _) (by positivity)) (Real.exp_pos _).le)
              (by positivity)) hpdf_nn
        _ = (Real.sqrt (2 * Real.pi * σ))⁻¹ *
              (C ^ 2 * Real.exp (2 * M * |q.1|) * Real.exp (-(q.1 ^ 2) / (2 * σ))) *
              (Real.exp (M * Real.sqrt ε * |q.2|) * gaussianPDFReal 0 1 q.2) := by
            have hexp2 : Real.exp (M * |q.1|) * Real.exp (M * (|q.1| + Real.sqrt ε * |q.2|)) =
                Real.exp (2 * M * |q.1|) * Real.exp (M * Real.sqrt ε * |q.2|) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc (Real.sqrt (2 * Real.pi * σ))⁻¹ *
                  (C * Real.exp (M * |q.1|) *
                    (C * Real.exp (M * (|q.1| + Real.sqrt ε * |q.2|))) *
                    Real.exp (-(q.1 ^ 2) / (2 * σ))) * gaussianPDFReal 0 1 q.2
                = (Real.sqrt (2 * Real.pi * σ))⁻¹ *
                    (C ^ 2 * (Real.exp (M * |q.1|) *
                      Real.exp (M * (|q.1| + Real.sqrt ε * |q.2|))) *
                      Real.exp (-(q.1 ^ 2) / (2 * σ))) * gaussianPDFReal 0 1 q.2 := by ring
              _ = _ := by rw [hexp2]; ring
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ f p.1 * f p.2 *
        Real.exp (-((σ + ε) * p.1 ^ 2) / (2 * (σ * ε))) *
        Real.exp (σ * p.1 * p.2 / (σ * ε)) *
        Real.exp (-(σ * p.2 ^ 2) / (2 * (σ * ε))))
        ((volume : Measure ℝ).prod volume) := by
      have hdet_eps : 0 < σ * (σ + ε) - σ ^ 2 := by nlinarith
      have hjj_eps : 0 < σ + ε := by linarith
      have hexp1 := integrable_exp_abs_mul_exp_neg_sq hf_cont hC
        (show (0 : ℝ) < (4 * σ)⁻¹ by positivity) hbd
      have hexp2 := integrable_exp_abs_mul_exp_neg_sq hf_cont hC
        (show (0 : ℝ) < (4 * (σ + ε))⁻¹ by positivity) hbd
      refine (hexp1.mul_prod hexp2).mono' ((hf_cont.comp continuous_fst).mul
        (hf_cont.comp continuous_snd) |>.mul (by fun_prop) |>.mul (by fun_prop) |>.mul
        (by fun_prop)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      have hq := quadratic_form_lower_bound hσ hjj_eps hdet_eps p.1 p.2
      have hdeq : σ * (σ + ε) - σ ^ 2 = σ * ε := by ring
      rw [hdeq] at hq
      have hexp_eq :
          Real.exp (-((σ + ε) * p.1 ^ 2) / (2 * (σ * ε))) *
              Real.exp (σ * p.1 * p.2 / (σ * ε)) *
              Real.exp (-(σ * p.2 ^ 2) / (2 * (σ * ε))) =
            Real.exp (-(((σ + ε) * p.1 ^ 2 - 2 * σ * p.1 * p.2 + σ * p.2 ^ 2) /
              (2 * (σ * ε)))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; field_simp [hσ.ne', hε_pos.ne']; ring
      have hsplit : Real.exp (-((4 * σ)⁻¹ * p.1 ^ 2 + (4 * (σ + ε))⁻¹ * p.2 ^ 2)) =
          Real.exp (-(4 * σ)⁻¹ * p.1 ^ 2) * Real.exp (-(4 * (σ + ε))⁻¹ * p.2 ^ 2) := by
        rw [neg_add, Real.exp_add, neg_mul, neg_mul]
      calc |f p.1| * |f p.2| * Real.exp (-((σ + ε) * p.1 ^ 2) / (2 * (σ * ε))) *
            Real.exp (σ * p.1 * p.2 / (σ * ε)) * Real.exp (-(σ * p.2 ^ 2) / (2 * (σ * ε)))
          = (|f p.1| * |f p.2|) * (Real.exp (-((σ + ε) * p.1 ^ 2) / (2 * (σ * ε))) *
              Real.exp (σ * p.1 * p.2 / (σ * ε)) *
              Real.exp (-(σ * p.2 ^ 2) / (2 * (σ * ε)))) := by ring
        _ ≤ (|f p.1| * |f p.2|) *
              (Real.exp (-(4 * σ)⁻¹ * p.1 ^ 2) * Real.exp (-(4 * (σ + ε))⁻¹ * p.2 ^ 2)) := by
            rw [hexp_eq, ← hsplit]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hq)) (by positivity)
        _ = (|f p.1| * Real.exp (-(4 * σ)⁻¹ * p.1 ^ 2)) *
              (|f p.2| * Real.exp (-(4 * (σ + ε))⁻¹ * p.2 ^ 2)) := by ring
    rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hprod_int, integral_prod _ hg_int]
    simp_rw [hlin_int]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hpull : (fun z : ℝ ↦ g ε (x, z)) = fun z : ℝ ↦
        (Real.sqrt (2 * Real.pi * σ))⁻¹ * Real.exp (-(x ^ 2) / (2 * σ)) *
          (f x * f (x + Real.sqrt ε * z) * gaussianPDFReal 0 1 z) := by
      ext z; dsimp only [g]; ring
    dsimp only
    rw [hpull, integral_const_mul, hconst]
    have hsqrt_pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
    have hsqrt_ε : Real.sqrt ε ≠ 0 := hsq_ε.ne'
    field_simp [hsqrt_pi, hsqrt_ε]
  let bound : ℝ × ℝ → ℝ := fun q ↦
    (Real.sqrt (2 * Real.pi * σ))⁻¹ *
      (C ^ 2 * Real.exp (2 * M * |q.1|) * Real.exp (-(q.1 ^ 2) / (2 * σ))) *
      (Real.exp (M * |q.2|) * gaussianPDFReal 0 1 q.2)
  have hbound_int : Integrable bound ((volume : Measure ℝ).prod volume) := by
    have h1 : Integrable (fun x : ℝ ↦
        (Real.sqrt (2 * Real.pi * σ))⁻¹ *
          (C ^ 2 * Real.exp (2 * M * |x|) * Real.exp (-(x ^ 2) / (2 * σ)))) volume :=
      (((integrable_exp_abs_mul_gaussianReal_density hσ).const_mul (C ^ 2)).const_mul
        (Real.sqrt (2 * Real.pi * σ))⁻¹).congr (.of_forall fun x ↦ by ring)
    have h2 : Integrable (fun z : ℝ ↦ Real.exp (M * |z|) * gaussianPDFReal 0 1 z) volume := by
      have hmgf : Integrable (fun z : ℝ ↦ Real.exp (M * |z|)) (gaussianReal 0 1) :=
        integrable_exp_mul_abs (integrable_exp_mul_gaussianReal M)
          (integrable_exp_mul_gaussianReal (-M))
      rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero] at hmgf
      refine hmgf.congr (.of_forall fun z ↦ ?_)
      simp only [smul_eq_mul, mul_comm (gaussianPDFReal 0 1 z)]
    exact h1.mul_prod h2
  have htend_dom : Tendsto (fun ε : ℝ ↦ ∫ q : ℝ × ℝ, g ε q) (𝓝[>] 0)
      (𝓝 (∫ q : ℝ × ℝ,
        (Real.sqrt (2 * Real.pi * σ))⁻¹ * (f q.1 ^ 2 * Real.exp (-(q.1 ^ 2) / (2 * σ))) *
          gaussianPDFReal 0 1 q.2)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hpdf : Continuous (gaussianPDFReal 0 1) := by rw [gaussianPDFReal_def]; fun_prop
      exact ((continuous_const.mul ((hf_cont.comp continuous_fst).mul
        (hf_cont.comp (continuous_fst.add (continuous_const.mul continuous_snd))) |>.mul
        (Real.continuous_exp.comp ((continuous_fst.pow 2).neg.div_const _)))).mul
        (hpdf.comp continuous_snd)).aestronglyMeasurable
    · have hIoc : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT (by positivity)
      filter_upwards [hIoc] with ε hε
      filter_upwards with q
      have hsq_le : Real.sqrt ε ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hε.2
      have hsq_nn : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
      have htri : |q.1 + Real.sqrt ε * q.2| ≤ |q.1| + |q.2| :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_nonneg hsq_nn]; nlinarith [abs_nonneg q.2])
      rw [Real.norm_eq_abs]
      dsimp only [g, bound]
      have hpdf_nn : 0 ≤ gaussianPDFReal 0 1 q.2 := gaussianPDFReal_nonneg 0 1 q.2
      rw [abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi * σ))⁻¹),
        abs_of_pos (Real.exp_pos _), abs_of_nonneg hpdf_nn]
      have hfb1 := hbd q.1
      have hfb2 := (hbd (q.1 + Real.sqrt ε * q.2)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hM)) hC)
      calc (Real.sqrt (2 * Real.pi * σ))⁻¹ *
            (|f q.1| * |f (q.1 + Real.sqrt ε * q.2)| * Real.exp (-(q.1 ^ 2) / (2 * σ))) *
            gaussianPDFReal 0 1 q.2
          ≤ (Real.sqrt (2 * Real.pi * σ))⁻¹ *
              ((C * Real.exp (M * |q.1|) * (C * Real.exp (M * (|q.1| + |q.2|)))) *
                Real.exp (-(q.1 ^ 2) / (2 * σ))) * gaussianPDFReal 0 1 q.2 := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul hfb1 hfb2 (abs_nonneg _) (by positivity)) (Real.exp_pos _).le)
              (by positivity)) hpdf_nn
        _ = (Real.sqrt (2 * Real.pi * σ))⁻¹ *
              (C ^ 2 * Real.exp (2 * M * |q.1|) * Real.exp (-(q.1 ^ 2) / (2 * σ))) *
              (Real.exp (M * |q.2|) * gaussianPDFReal 0 1 q.2) := by
            have hexp2 : Real.exp (M * |q.1|) * Real.exp (M * (|q.1| + |q.2|)) =
                Real.exp (2 * M * |q.1|) * Real.exp (M * |q.2|) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            calc (Real.sqrt (2 * Real.pi * σ))⁻¹ *
                  (C * Real.exp (M * |q.1|) * (C * Real.exp (M * (|q.1| + |q.2|))) *
                    Real.exp (-(q.1 ^ 2) / (2 * σ))) * gaussianPDFReal 0 1 q.2
                = (Real.sqrt (2 * Real.pi * σ))⁻¹ *
                    (C ^ 2 * (Real.exp (M * |q.1|) * Real.exp (M * (|q.1| + |q.2|))) *
                      Real.exp (-(q.1 ^ 2) / (2 * σ))) * gaussianPDFReal 0 1 q.2 := by ring
              _ = _ := by rw [hexp2]; ring
    · filter_upwards with q
      have hsqrt_lim : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)
      have harg_lim : Tendsto (fun ε : ℝ ↦ q.1 + Real.sqrt ε * q.2) (𝓝[>] 0) (𝓝 q.1) := by
        simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hsqrt_lim.mul_const q.2)
      have hpt := (((hf_cont.tendsto q.1).comp harg_lim).const_mul (f q.1)).mul_const
        (Real.exp (-(q.1 ^ 2) / (2 * σ)))
      have hfull := (hpt.const_mul (Real.sqrt (2 * Real.pi * σ))⁻¹).mul_const
        (gaussianPDFReal 0 1 q.2)
      simpa only [g, Function.comp_def, ← sq] using hfull
  have hlim_eq : (∫ q : ℝ × ℝ,
      (Real.sqrt (2 * Real.pi * σ))⁻¹ * (f q.1 ^ 2 * Real.exp (-(q.1 ^ 2) / (2 * σ))) *
        gaussianPDFReal 0 1 q.2) =
      (Real.sqrt (2 * Real.pi * σ))⁻¹ * ∫ x : ℝ, f x ^ 2 * Real.exp (-(x ^ 2) / (2 * σ)) := by
    have hpdf_int : ∫ z : ℝ, gaussianPDFReal 0 1 z = 1 := by
      have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
        (f := fun _ : ℝ ↦ (1 : ℝ)) one_ne_zero
      simpa only [integral_const, probReal_univ, smul_eq_mul, mul_one] using h.symm
    rw [Measure.volume_eq_prod ℝ ℝ,
      integral_prod_mul (μ := volume) (ν := volume)
        (fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * σ))⁻¹ * (f x ^ 2 * Real.exp (-(x ^ 2) / (2 * σ))))
        (fun z : ℝ ↦ gaussianPDFReal 0 1 z),
      hpdf_int, mul_one, integral_const_mul]
  rw [hlim_eq] at htend_dom
  exact htend_dom.congr' (hrewrite.mono fun _ h ↦ h.symm)

/-! ### 4. Odd/Even Cancellation and Parity Split -/

/-- Any odd function has zero transformed mean under `gaussianReal 0 v`. -/
theorem transformedMean_eq_zero_of_odd (v : ℝ) {f : ℝ → ℝ} (hf_odd : ∀ x : ℝ, f (-x) = -f x) :
    transformedMean v f = 0 := by
  rw [transformedMean_def]
  have hodd : Function.Odd f := hf_odd
  simpa only [id_eq, integral_id_gaussianReal, sub_zero] using
    IsGaussian.integral_comp_sub_eq_zero_of_odd (gaussianReal 0 v.toNNReal) hodd

/-- If `f` is odd and `g` is even, then `cov[f(X_i), g(X_j)] = 0` under `multivariateGaussian 0 S`
(for any `S`, including `i = j` or singular `S`). -/
theorem transformedCovPair_eq_zero_of_odd_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) {f g : ℝ → ℝ}
    (hf_odd : ∀ x : ℝ, f (-x) = -f x) (hg_even : ∀ x : ℝ, g (-x) = g x) :
    transformedCovPair S i j f g = 0 := by
  rw [transformedCovPair_def]
  change ∫ x : EuclideanSpace ℝ ι,
      (f (x i) - ∫ t : EuclideanSpace ℝ ι, f (t i) ∂(multivariateGaussian 0 S)) *
        (g (x j) - ∫ t : EuclideanSpace ℝ ι, g (t j) ∂(multivariateGaussian 0 S))
      ∂(multivariateGaussian 0 S) = 0
  have hf_mean : ∫ t : EuclideanSpace ℝ ι, f (t i) ∂(multivariateGaussian 0 S) = 0 := by
    have hodd : Function.Odd (fun t : EuclideanSpace ℝ ι ↦ f (t i)) := fun t ↦ hf_odd (t i)
    simpa only [id_eq, integral_id_multivariateGaussian, sub_zero] using
      IsGaussian.integral_comp_sub_eq_zero_of_odd (multivariateGaussian 0 S) hodd
  rw [hf_mean]
  set mg : ℝ := ∫ t : EuclideanSpace ℝ ι, g (t j) ∂(multivariateGaussian 0 S)
  have hodd : Function.Odd (fun x : EuclideanSpace ℝ ι ↦ (f (x i) - 0) * (g (x j) - mg)) :=
    fun x ↦ by
      dsimp only
      simp_rw [PiLp.neg_apply]
      rw [hf_odd (x i), hg_even (x j)]
      ring
  simpa only [id_eq, integral_id_multivariateGaussian, sub_zero] using
    IsGaussian.integral_comp_sub_eq_zero_of_odd (multivariateGaussian 0 S) hodd

/-- Symmetric version: if `f` is even and `g` is odd, `transformedCovPair S i j f g = 0`. -/
theorem transformedCovPair_eq_zero_of_even_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) {f g : ℝ → ℝ}
    (hf_even : ∀ x : ℝ, f (-x) = f x) (hg_odd : ∀ x : ℝ, g (-x) = -g x) :
    transformedCovPair S i j f g = 0 := by
  rw [transformedCovPair_def, covariance_comm, ← transformedCovPair_def]
  exact transformedCovPair_eq_zero_of_odd_even S j i hg_odd hf_even

theorem HasGaussianIntegrability.oddPart {f : ℝ → ℝ} (hf : HasGaussianIntegrability f) :
    HasGaussianIntegrability (oddPart f) := fun a ha ↦ by
  refine (((hf a ha).sub (hf.comp_neg a ha)).const_mul (1 / 2)).congr (.of_forall fun x ↦ ?_)
  simp only [oddPart_def, Pi.sub_apply]
  ring

theorem HasGaussianIntegrability.evenPart {f : ℝ → ℝ} (hf : HasGaussianIntegrability f) :
    HasGaussianIntegrability (evenPart f) := fun a ha ↦ by
  refine (((hf a ha).add (hf.comp_neg a ha)).const_mul (1 / 2)).congr (.of_forall fun x ↦ ?_)
  simp only [evenPart_def, Pi.add_apply]
  ring

private lemma transformedCovPair_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) (f g : ℝ → ℝ) :
    transformedCovPair S i j f g = transformedCovPair S j i g f := by
  rw [transformedCovPair_def, covariance_comm, transformedCovPair_def]

/-- Left additivity of `transformedCovPair` under `L¹` marginal and cross-product integrability
(Section 6, Glossary item 4). -/
theorem transformedCovPair_add_left_of_integrable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) {f₁ f₂ g : ℝ → ℝ}
    (hf₁ : Integrable (fun x : EuclideanSpace ℝ ι ↦ f₁ (x i)) (multivariateGaussian 0 S))
    (hf₂ : Integrable (fun x : EuclideanSpace ℝ ι ↦ f₂ (x i)) (multivariateGaussian 0 S))
    (hg : Integrable (fun x : EuclideanSpace ℝ ι ↦ g (x j)) (multivariateGaussian 0 S))
    (hm₁ : Integrable (fun x : EuclideanSpace ℝ ι ↦ f₁ (x i) * g (x j)) (multivariateGaussian 0 S))
    (hm₂ : Integrable (fun x : EuclideanSpace ℝ ι ↦ f₂ (x i) * g (x j))
      (multivariateGaussian 0 S)) :
    transformedCovPair S i j (f₁ + f₂) g =
      transformedCovPair S i j f₁ g + transformedCovPair S i j f₂ g := by
  have hf12 : Integrable (fun x : EuclideanSpace ℝ ι ↦ (f₁ + f₂) (x i))
      (multivariateGaussian 0 S) := hf₁.add hf₂
  have hm12 : Integrable (fun x : EuclideanSpace ℝ ι ↦ (f₁ + f₂) (x i) * g (x j))
      (multivariateGaussian 0 S) :=
    (hm₁.add hm₂).congr (.of_forall fun x ↦ by simp only [Pi.add_apply, add_mul])
  rw [transformedCovPair_def, transformedCovPair_def, transformedCovPair_def,
    covariance_eq_sub_of_integrable hf12 hg hm12,
    covariance_eq_sub_of_integrable hf₁ hg hm₁,
    covariance_eq_sub_of_integrable hf₂ hg hm₂]
  have heq_m : (fun x : EuclideanSpace ℝ ι ↦ (f₁ + f₂) (x i) * g (x j)) =
      fun x ↦ f₁ (x i) * g (x j) + f₂ (x i) * g (x j) := by
    ext x; simp only [Pi.add_apply, add_mul]
  have heq_f : (fun x : EuclideanSpace ℝ ι ↦ (f₁ + f₂) (x i)) =
      fun x ↦ f₁ (x i) + f₂ (x i) := by
    ext x; simp only [Pi.add_apply]
  rw [heq_m, integral_add hm₁ hm₂, heq_f, integral_add hf₁ hf₂]
  ring

/-- Right additivity of `transformedCovPair` under `L¹` marginal and cross-product integrability
(Section 6, Glossary item 5). -/
theorem transformedCovPair_add_right_of_integrable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) {f g₁ g₂ : ℝ → ℝ}
    (hf : Integrable (fun x : EuclideanSpace ℝ ι ↦ f (x i)) (multivariateGaussian 0 S))
    (hg₁ : Integrable (fun x : EuclideanSpace ℝ ι ↦ g₁ (x j)) (multivariateGaussian 0 S))
    (hg₂ : Integrable (fun x : EuclideanSpace ℝ ι ↦ g₂ (x j)) (multivariateGaussian 0 S))
    (hm₁ : Integrable (fun x : EuclideanSpace ℝ ι ↦ f (x i) * g₁ (x j)) (multivariateGaussian 0 S))
    (hm₂ : Integrable (fun x : EuclideanSpace ℝ ι ↦ f (x i) * g₂ (x j))
      (multivariateGaussian 0 S)) :
    transformedCovPair S i j f (g₁ + g₂) =
      transformedCovPair S i j f g₁ + transformedCovPair S i j f g₂ := by
  rw [transformedCovPair_comm S i j f (g₁ + g₂),
    transformedCovPair_add_left_of_integrable S j i hg₁ hg₂ hf
      (hm₁.congr (.of_forall fun x ↦ mul_comm _ _))
      (hm₂.congr (.of_forall fun x ↦ mul_comm _ _)),
    transformedCovPair_comm S j i g₁ f, transformedCovPair_comm S j i g₂ f]

/-- Scalar homogeneity of `transformedCovPair` (Section 6, Glossary item 6), holding
unconditionally for all `c₁, c₂ : ℝ` and arbitrary `f, g : ℝ → ℝ`. -/
theorem transformedCovPair_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) (c₁ c₂ : ℝ) (f g : ℝ → ℝ) :
    transformedCovPair S i j (fun x ↦ c₁ * f x) (fun x ↦ c₂ * g x) =
      c₁ * c₂ * transformedCovPair S i j f g := by
  rw [transformedCovPair_def, transformedCovPair_def,
    covariance_const_mul_left, covariance_const_mul_right, mul_assoc]

/-- Under Condition (1) (`HasGaussianIntegrability`) and `0 < S i i * S j j - S i j ^ 2`,
the covariance splits cleanly into its odd-odd and even-even parts:
`τ_{ij}(f, g) = τ_{ij}(f_o, g_o) + τ_{ij}(f_e, g_e)`. -/
theorem transformedCovPair_oddPart_add_evenPart {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hdet : 0 < S i i * S j j - S i j ^ 2)
    {f g : ℝ → ℝ} (hf : HasGaussianIntegrability f) (hg : HasGaussianIntegrability g) :
    transformedCovPair S i j f g =
      transformedCovPair S i j (oddPart f) (oddPart g) +
        transformedCovPair S i j (evenPart f) (evenPart g) := by
  have hfo := hf.oddPart
  have hfe := hf.evenPart
  have hgo := hg.oddPart
  have hge := hg.evenPart
  obtain ⟨hii, hjj⟩ := pos_diag_of_pos_det hS hdet
  have hf_eq : f = oddPart f + evenPart f := (oddPart_add_evenPart_eq f).symm
  have hg_eq : g = oddPart g + evenPart g := (oddPart_add_evenPart_eq g).symm
  have hint_fo := integrable_eval_comp_multivariateGaussian hS i hii hfo
  have hint_fe := integrable_eval_comp_multivariateGaussian hS i hii hfe
  have hint_go := integrable_eval_comp_multivariateGaussian hS j hjj hgo
  have hint_ge := integrable_eval_comp_multivariateGaussian hS j hjj hge
  have hint_g := integrable_eval_comp_multivariateGaussian hS j hjj hg
  have hm_oo := integrable_bivariate_mul_gaussian_of_hasGaussianIntegrability hS hdet hfo hgo
  have hm_oe := integrable_bivariate_mul_gaussian_of_hasGaussianIntegrability hS hdet hfo hge
  have hm_eo := integrable_bivariate_mul_gaussian_of_hasGaussianIntegrability hS hdet hfe hgo
  have hm_ee := integrable_bivariate_mul_gaussian_of_hasGaussianIntegrability hS hdet hfe hge
  have hm_fo_g : Integrable (fun x : EuclideanSpace ℝ ι ↦ oddPart f (x i) * g (x j))
      (multivariateGaussian 0 S) := by
    refine (hm_oo.add hm_oe).congr (.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [← mul_add, oddPart_add_evenPart]
  have hm_fe_g : Integrable (fun x : EuclideanSpace ℝ ι ↦ evenPart f (x i) * g (x j))
      (multivariateGaussian 0 S) := by
    refine (hm_eo.add hm_ee).congr (.of_forall fun x ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [← mul_add, oddPart_add_evenPart]
  calc transformedCovPair S i j f g
      = transformedCovPair S i j (oddPart f + evenPart f) g := by rw [← hf_eq]
    _ = transformedCovPair S i j (oddPart f) g + transformedCovPair S i j (evenPart f) g :=
        transformedCovPair_add_left_of_integrable S i j hint_fo hint_fe hint_g hm_fo_g hm_fe_g
    _ = transformedCovPair S i j (oddPart f) (oddPart g + evenPart g) +
          transformedCovPair S i j (evenPart f) (oddPart g + evenPart g) := by rw [← hg_eq]
    _ = (transformedCovPair S i j (oddPart f) (oddPart g) +
            transformedCovPair S i j (oddPart f) (evenPart g)) +
          (transformedCovPair S i j (evenPart f) (oddPart g) +
            transformedCovPair S i j (evenPart f) (evenPart g)) := by
        rw [transformedCovPair_add_right_of_integrable S i j hint_fo hint_go hint_ge hm_oo hm_oe,
          transformedCovPair_add_right_of_integrable S i j hint_fe hint_go hint_ge hm_eo hm_ee]
    _ = transformedCovPair S i j (oddPart f) (oddPart g) +
          transformedCovPair S i j (evenPart f) (evenPart g) := by
        rw [transformedCovPair_eq_zero_of_odd_even S i j (oddPart_neg f) (evenPart_neg g),
          transformedCovPair_eq_zero_of_even_odd S i j (evenPart_neg f) (oddPart_neg g),
          add_zero, zero_add]

/-- Section 2 Equation (279) integral parity split:
`τ_{ij} = c ∫∫ (f_{io}(x) f_{jo}(w) + f_{ie}(x) f_{je}(w)) K(x, w) dx dw - ν_i ν_j`. -/
theorem transformedCovPair_eq_integral_parity_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hdet : 0 < S i i * S j j - S i j ^ 2)
    {f g : ℝ → ℝ} (hf : HasGaussianIntegrability f) (hg : HasGaussianIntegrability g) :
    transformedCovPair S i j f g =
      (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹ *
        (∫ p : ℝ × ℝ, (oddPart f p.1 * oddPart g p.2 + evenPart f p.1 * evenPart g p.2) *
          Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
          Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
          Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))) -
        transformedMean (S i i) f * transformedMean (S j j) g := by
  obtain ⟨hii, hjj⟩ := pos_diag_of_pos_det hS hdet
  have hfo := hf.oddPart
  have hfe := hf.evenPart
  have hgo := hg.oddPart
  have hge := hg.evenPart
  have hoo := transformedCovPair_eq_integral hS hdet hfo hgo
  have hee := transformedCovPair_eq_integral hS hdet hfe hge
  have hsplit := transformedCovPair_oddPart_add_evenPart hS hdet hf hg
  have hmo : transformedMean (S i i) (oddPart f) = 0 :=
    transformedMean_eq_zero_of_odd (S i i) (oddPart_neg f)
  have hme_f : transformedMean (S i i) f = transformedMean (S i i) (evenPart f) := by
    have hfo_i := hfo.integrable_gaussianReal (by
      rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr hii)
    have hfe_i := hfe.integrable_gaussianReal (by
      rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr hii)
    have hsum_f : (∫ x : ℝ, f x ∂(gaussianReal 0 (S i i).toNNReal)) =
        (∫ x : ℝ, oddPart f x ∂(gaussianReal 0 (S i i).toNNReal)) +
          ∫ x : ℝ, evenPart f x ∂(gaussianReal 0 (S i i).toNNReal) := by
      rw [← integral_add hfo_i hfe_i]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [oddPart_add_evenPart]
    rw [transformedMean_def, hsum_f, ← transformedMean_def, hmo, zero_add, transformedMean_def]
  have hme_g : transformedMean (S j j) g = transformedMean (S j j) (evenPart g) := by
    have hgo_i := hgo.integrable_gaussianReal (by
      rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr hjj)
    have hge_i := hge.integrable_gaussianReal (by
      rw [ne_eq, Real.toNNReal_eq_zero]; exact not_le.mpr hjj)
    have hsum_g : (∫ x : ℝ, g x ∂(gaussianReal 0 (S j j).toNNReal)) =
        (∫ x : ℝ, oddPart g x ∂(gaussianReal 0 (S j j).toNNReal)) +
          ∫ x : ℝ, evenPart g x ∂(gaussianReal 0 (S j j).toNNReal) := by
      rw [← integral_add hgo_i hge_i]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [oddPart_add_evenPart]
    rw [transformedMean_def, hsum_g, ← transformedMean_def,
      transformedMean_eq_zero_of_odd (S j j) (oddPart_neg g), zero_add, transformedMean_def]
  have hc_ne : (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹ ≠ 0 := by positivity
  have hmoo : Integrable (fun p : ℝ × ℝ ↦ oddPart f p.1 * oddPart g p.2 *
      Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
      Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
      Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))))
      (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    have hk := integrable_bivariateGaussian_kernel_prod hii hjj hdet hfo hgo
    refine (hk.const_mul (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))).congr
      (.of_forall fun p ↦ ?_)
    dsimp only
    rw [multivariateGaussianPDFReal_bivariateCovMatrix hdet p]
    field_simp [hc_ne]
  have hmee : Integrable (fun p : ℝ × ℝ ↦ evenPart f p.1 * evenPart g p.2 *
      Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
      Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
      Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))))
      (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    have hk := integrable_bivariateGaussian_kernel_prod hii hjj hdet hfe hge
    refine (hk.const_mul (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))).congr
      (.of_forall fun p ↦ ?_)
    dsimp only
    rw [multivariateGaussianPDFReal_bivariateCovMatrix hdet p]
    field_simp [hc_ne]
  have hsum : (fun p : ℝ × ℝ ↦ (oddPart f p.1 * oddPart g p.2 + evenPart f p.1 * evenPart g p.2) *
      Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
      Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
      Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))) =
      fun p ↦ (oddPart f p.1 * oddPart g p.2 *
        Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
        Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
        Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))) +
        (evenPart f p.1 * evenPart g p.2 *
        Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
        Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
        Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))) := by
    ext p; ring
  have hI_add : (∫ p : ℝ × ℝ, (oddPart f p.1 * oddPart g p.2 + evenPart f p.1 * evenPart g p.2) *
        Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
        Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
        Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))) =
      (∫ p : ℝ × ℝ, oddPart f p.1 * oddPart g p.2 *
        Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
        Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
        Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))) +
      (∫ p : ℝ × ℝ, evenPart f p.1 * evenPart g p.2 *
        Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
        Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
        Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))) := by
    rw [hsum, integral_add hmoo hmee]
  have hoo' : transformedCovPair S i j (oddPart f) (oddPart g) =
      (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹ *
        ∫ p : ℝ × ℝ, oddPart f p.1 * oddPart g p.2 *
          Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
          Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
          Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) := by
    simpa only [hmo, zero_mul, sub_zero] using hoo
  have hee' : transformedCovPair S i j (evenPart f) (evenPart g) =
      (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹ *
        (∫ p : ℝ × ℝ, evenPart f p.1 * evenPart g p.2 *
          Real.exp (-(S j j * p.1 ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
          Real.exp (S i j * p.1 * p.2 / (S i i * S j j - S i j ^ 2)) *
          Real.exp (-(S i i * p.2 ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))) -
        transformedMean (S i i) f * transformedMean (S j j) g := by
    simpa only [← hme_f, ← hme_g] using hee
  rw [hsplit, hoo', hee', hI_add]
  ring

end Papers.arxiv_2407_00240
