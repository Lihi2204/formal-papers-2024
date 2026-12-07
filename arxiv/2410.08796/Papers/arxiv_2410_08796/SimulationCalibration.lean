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

public import Papers.arxiv_2410_08796.GpModel

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Quantile

/-!
# Simulation-Based Calibration Diagnostics and Non-Gaussian Sharpness Witness

This module formalizes the directional simulation-based calibration (SBC) diagnostic for Gaussian
learning procedures (`arXiv:2410.08796v2`) together with a non-Gaussian sharpness witness showing
why arbitrary random approximations `vBar : Ω → EuclideanSpace ℝ ι` (not measurable in `y`)
require residual independence or joint Gaussianity even when marginally calibrated and satisfying
the cross-covariance identity. All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_08796.sbcZScore`, `sbcStat`, `sbcAlgorithm`: projected standardization
  z-score, standard normal CDF statistic, and multi-simulation diagnostic map.
* `Papers.arxiv_2410_08796.hasLaw_sbcZScore_of_isStronglyCalibrated`,
  `hasLaw_sbcStat_of_isStronglyCalibrated`, `isUniform_sbcStat_of_isStronglyCalibrated`,
  `isUniform_sbcStat_of_posDef`, `isUniform_sbcStat_cagp_of_isStronglyCalibrated`,
  `isUniform_sbcStat_cagp_of_isStrictlyPosDef`: necessity of `Uniform([0, 1])` SBC marginals.
* `Papers.arxiv_2410_08796.exists_sbcStat_isUniform_basis_not_isStronglyCalibrated_fin_two`:
  non-sufficiency of coordinatewise / finite-direction SBC tests for strong calibration.
* `Papers.arxiv_2410_08796.exists_counterexample_thm_itergp_calib_without_jointGaussian`:
  sharpness witness for general random vectors `vBar : Ω → EuclideanSpace ℝ ι` reading the
  unobserved noiseless GP residual rather than acting as a data-only PLS learning procedure.

## Source correspondence

* `supplement.tex` (`arXiv:2410.08796v2`, lines 391–417): `sbcZScore`, `sbcStat`,
  `sbcAlgorithm`, necessity theorems,
  and `exists_sbcStat_isUniform_basis_not_isStronglyCalibrated_fin_two`.
* `supplement.tex` (`arXiv:2410.08796v2`,
  line 203): `exists_counterexample_thm_itergp_calib_without_jointGaussian`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2410_08796

/-! ### 1. Simulation-Based Calibration Diagnostic and Necessity -/

section SbcDiagnostic

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- Directional standardization z-score `⟪w, uBar - uStar⟫_ℝ / √⟪w, SigmaBar w⟫_ℝ`. -/
@[expose] def sbcZScore (w uBar uStar : EuclideanSpace ℝ p) (SigmaBar : Matrix p p ℝ) : ℝ :=
  ⟪w, uBar - uStar⟫_ℝ / √(⟪w, SigmaBar.toEuclideanLin w⟫_ℝ)

/-- Unfolding equation for `sbcZScore`. -/
theorem sbcZScore_def (w uBar uStar : EuclideanSpace ℝ p) (SigmaBar : Matrix p p ℝ) :
    sbcZScore w uBar uStar SigmaBar =
      ⟪w, uBar - uStar⟫_ℝ / √(⟪w, SigmaBar.toEuclideanLin w⟫_ℝ) := rfl

/-- Swapping `uBar` and `uStar` negates `sbcZScore`. -/
theorem sbcZScore_swap (w uBar uStar : EuclideanSpace ℝ p) (SigmaBar : Matrix p p ℝ) :
    sbcZScore w uStar uBar SigmaBar = -sbcZScore w uBar uStar SigmaBar := by
  rw [sbcZScore_def, sbcZScore_def, ← neg_sub uBar uStar, inner_neg_right, neg_div]

/-- Negating the test direction `w` negates `sbcZScore`. -/
@[simp] theorem sbcZScore_neg_left (w uBar uStar : EuclideanSpace ℝ p) (SigmaBar : Matrix p p ℝ) :
    sbcZScore (-w) uBar uStar SigmaBar = -sbcZScore w uBar uStar SigmaBar := by
  rw [sbcZScore_def, sbcZScore_def, inner_neg_left, map_neg, inner_neg_left, inner_neg_right,
    neg_neg, neg_div]

/-- Simulation-based calibration scalar test statistic `Φ(sbcZScore w uBar uStar SigmaBar)`. -/
@[expose] def sbcStat (w uBar uStar : EuclideanSpace ℝ p) (SigmaBar : Matrix p p ℝ) : ℝ :=
  cdf (gaussianReal 0 1) (sbcZScore w uBar uStar SigmaBar)

/-- Unfolding equation for `sbcStat`. -/
theorem sbcStat_def (w uBar uStar : EuclideanSpace ℝ p) (SigmaBar : Matrix p p ℝ) :
    sbcStat w uBar uStar SigmaBar = cdf (gaussianReal 0 1) (sbcZScore w uBar uStar SigmaBar) :=
  rfl

/-- Every SBC test statistic value lies strictly inside `(0, 1)`. -/
theorem sbcStat_mem_Ioo (w uBar uStar : EuclideanSpace ℝ p) (SigmaBar : Matrix p p ℝ) :
    sbcStat w uBar uStar SigmaBar ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _,
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _⟩

/-- Every SBC test statistic value lies in `[0, 1]`. -/
theorem sbcStat_mem_Icc (w uBar uStar : EuclideanSpace ℝ p) (SigmaBar : Matrix p p ℝ) :
    sbcStat w uBar uStar SigmaBar ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (sbcStat_mem_Ioo w uBar uStar SigmaBar)

/-- Swapping `uBar` and `uStar` reflects `sbcStat` across `1 / 2` via `t ↦ 1 - t`. -/
theorem sbcStat_swap (w uBar uStar : EuclideanSpace ℝ p) (SigmaBar : Matrix p p ℝ) :
    sbcStat w uStar uBar SigmaBar = 1 - sbcStat w uBar uStar SigmaBar := by
  rw [sbcStat_def, sbcZScore_swap, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, sbcStat_def]

/-- Multi-simulation SBC diagnostic map `i ↦ sbcStat w (uBar i) (uStar i) (SigmaBar i)`. -/
@[expose] def sbcAlgorithm {N : Type*} (w : EuclideanSpace ℝ p)
    (uStar uBar : N → EuclideanSpace ℝ p) (SigmaBar : N → Matrix p p ℝ) : N → ℝ :=
  fun i ↦ sbcStat w (uBar i) (uStar i) (SigmaBar i)

/-- Unfolding equation for `sbcAlgorithm`. -/
theorem sbcAlgorithm_def {N : Type*} (w : EuclideanSpace ℝ p)
    (uStar uBar : N → EuclideanSpace ℝ p) (SigmaBar : N → Matrix p p ℝ) :
    sbcAlgorithm w uStar uBar SigmaBar = fun i ↦ sbcStat w (uBar i) (uStar i) (SigmaBar i) := rfl

/-- Coordinatewise evaluation of `sbcAlgorithm`. -/
@[simp] theorem sbcAlgorithm_apply {N : Type*} (w : EuclideanSpace ℝ p)
    (uStar uBar : N → EuclideanSpace ℝ p) (SigmaBar : N → Matrix p p ℝ) (i : N) :
    sbcAlgorithm w uStar uBar SigmaBar i = sbcStat w (uBar i) (uStar i) (SigmaBar i) := rfl

section Necessity

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Necessity of standard normal z-scores under strong calibration.** -/
theorem hasLaw_sbcZScore_of_isStronglyCalibrated
    {P : Measure Ω} {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ}
    (hcal : IsStronglyCalibrated P uStar uBar SigmaBar) (hSigma : SigmaBar.PosSemidef)
    (w : EuclideanSpace ℝ p) (hw : 0 < ⟪w, SigmaBar.toEuclideanLin w⟫_ℝ) :
    HasLaw (fun ω ↦ sbcZScore w (uBar ω) (uStar ω) SigmaBar) (gaussianReal 0 1) P :=
  hasLaw_inner_sub_of_isStronglyCalibrated hcal hSigma w hw

/-- **Necessity of `Uniform([0, 1])` SBC law under strong calibration (`HasLaw` form).** -/
theorem hasLaw_sbcStat_of_isStronglyCalibrated
    {P : Measure Ω} {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ}
    (hcal : IsStronglyCalibrated P uStar uBar SigmaBar) (hSigma : SigmaBar.PosSemidef)
    (w : EuclideanSpace ℝ p) (hw : 0 < ⟪w, SigmaBar.toEuclideanLin w⟫_ℝ) :
    HasLaw (fun ω ↦ sbcStat w (uBar ω) (uStar ω) SigmaBar)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) P :=
  hasLaw_cdf_inner_sub_of_isStronglyCalibrated hcal hSigma w hw

/-- **Necessity of `Uniform([0, 1])` SBC statistic under strong calibration (`IsUniform`).** -/
theorem isUniform_sbcStat_of_isStronglyCalibrated
    {P : Measure Ω} {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ}
    (hcal : IsStronglyCalibrated P uStar uBar SigmaBar) (hSigma : SigmaBar.PosSemidef)
    (w : EuclideanSpace ℝ p) (hw : 0 < ⟪w, SigmaBar.toEuclideanLin w⟫_ℝ) :
    MeasureTheory.pdf.IsUniform
      (fun ω ↦ sbcStat w (uBar ω) (uStar ω) SigmaBar) (Set.Icc (0 : ℝ) 1) P :=
  isUniform_cdf_inner_sub_of_isStronglyCalibrated hcal hSigma w hw

private lemma inner_toEuclideanLin_pos_of_posDef {SigmaBar : Matrix p p ℝ}
    (hSigma : SigmaBar.PosDef) {w : EuclideanSpace ℝ p} (hw : w ≠ 0) :
    0 < ⟪w, SigmaBar.toEuclideanLin w⟫_ℝ := by
  have hw_ofLp : w.ofLp ≠ 0 := fun h0 ↦ hw ((WithLp.ofLp_injective 2) h0)
  have hdot : ⟪w, SigmaBar.toEuclideanLin w⟫_ℝ = star w.ofLp ⬝ᵥ (SigmaBar *ᵥ w.ofLp) := by
    rw [PiLp.inner_apply, star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.toLpLin_apply, mul_comm]
  exact hdot ▸ hSigma.dotProduct_mulVec_pos hw_ofLp

/-- Every nonzero direction `w ≠ 0` has positive variance and yields a `Uniform([0, 1])` SBC
statistic when `SigmaBar` is positive definite and `(uBar, SigmaBar)` is strongly calibrated. -/
theorem isUniform_sbcStat_of_posDef
    {P : Measure Ω} {uStar uBar : Ω → EuclideanSpace ℝ p} {SigmaBar : Matrix p p ℝ}
    (hcal : IsStronglyCalibrated P uStar uBar SigmaBar) (hSigma : SigmaBar.PosDef)
    {w : EuclideanSpace ℝ p} (hw : w ≠ 0) :
    0 < ⟪w, SigmaBar.toEuclideanLin w⟫_ℝ ∧
      MeasureTheory.pdf.IsUniform
        (fun ω ↦ sbcStat w (uBar ω) (uStar ω) SigmaBar) (Set.Icc (0 : ℝ) 1) P :=
  let hpos := inner_toEuclideanLin_pos_of_posDef hSigma hw
  ⟨hpos, isUniform_sbcStat_of_isStronglyCalibrated hcal hSigma.posSemidef w hpos⟩

end Necessity
end SbcDiagnostic

section CagpSbc

variable {𝒟 ι κ Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [MeasurableSpace Ω]

/-- **CAGP simulation-based calibration necessity** along directions of positive variance. -/
theorem isUniform_sbcStat_cagp_of_isStronglyCalibrated
    {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {m₀ : 𝒟 → ℝ} {k : 𝒟 → 𝒟 → ℝ}
    {X' : κ → 𝒟} {X : ι → 𝒟} {σ : ℝ} {vBar : Ω → EuclideanSpace ℝ ι} {D : Matrix ι ι ℝ}
    (hk : IsCovarianceKernel k) (hσ : σ ≠ 0) (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    (hcal : IsStronglyCalibrated P (fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω)
      (fun ω ↦ cagpMean k m₀ X' X (vBar ω)) (cagpCov k X' X D))
    (w : EuclideanSpace ℝ κ) (hw : 0 < ⟪w, (cagpCov k X' X D).toEuclideanLin w⟫_ℝ) :
    MeasureTheory.pdf.IsUniform
      (fun ω ↦ sbcStat w (cagpMean k m₀ X' X (vBar ω))
        (WithLp.toLp 2 fun j ↦ f (X' j) ω) (cagpCov k X' X D)) (Set.Icc (0 : ℝ) 1) P :=
  isUniform_sbcStat_of_isStronglyCalibrated hcal (posSemidef_cagpCov hk X X' hσ hCm) w hw

/-- Every nonzero direction `w ≠ 0` yields a `Uniform([0, 1])` CAGP SBC statistic under strong
calibration when `k` is strictly positive definite and `X'` is injective. -/
theorem isUniform_sbcStat_cagp_of_isStrictlyPosDef
    {P : Measure Ω} {f : 𝒟 → Ω → ℝ} {m₀ : 𝒟 → ℝ} {k : 𝒟 → 𝒟 → ℝ}
    {X' : κ → 𝒟} {X : ι → 𝒟} {σ : ℝ} {vBar : Ω → EuclideanSpace ℝ ι} {D : Matrix ι ι ℝ}
    (hk : Matrix.IsStrictlyPosDef k)
    (hX' : Function.Injective X') (hσ : σ ≠ 0) (hCm : ((gramian k X σ)⁻¹ - D).PosSemidef)
    (hcal : IsStronglyCalibrated P (fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω)
      (fun ω ↦ cagpMean k m₀ X' X (vBar ω)) (cagpCov k X' X D))
    {w : EuclideanSpace ℝ κ} (hw : w ≠ 0) :
    0 < ⟪w, (cagpCov k X' X D).toEuclideanLin w⟫_ℝ ∧
      MeasureTheory.pdf.IsUniform
        (fun ω ↦ sbcStat w (cagpMean k m₀ X' X (vBar ω))
          (WithLp.toLp 2 fun j ↦ f (X' j) ω) (cagpCov k X' X D)) (Set.Icc (0 : ℝ) 1) P :=
  isUniform_sbcStat_of_posDef hcal
    (posDef_cagpCov (posDef_gpPostCov_of_isStrictlyPosDef hk X hX' hσ) hCm) hw

end CagpSbc

/-! ### 2. Non-Sufficiency of Simulation-Based Calibration -/

section SbcNonSufficiency

/-- **Non-sufficiency of finite-direction SBC for strong calibration.** Along every standard basis
vector `e_i` (`i : Fin 2`) the directional variance is positive, `sbcZScore` has law
`gaussianReal 0 1`, and `sbcStat` is `Uniform([0, 1])`, yet `(uBar, SigmaBar)` fails
`IsStronglyCalibrated`. -/
theorem exists_sbcStat_isUniform_basis_not_isStronglyCalibrated_fin_two :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (uStar uBar : Ω → EuclideanSpace ℝ (Fin 2)) (SigmaBar : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure P ∧ SigmaBar.PosDef ∧
      (∀ i : Fin 2,
        0 < ⟪EuclideanSpace.single i (1 : ℝ),
            SigmaBar.toEuclideanLin (EuclideanSpace.single i (1 : ℝ))⟫_ℝ ∧
          HasLaw
            (fun ω ↦ sbcZScore (EuclideanSpace.single i (1 : ℝ)) (uBar ω) (uStar ω) SigmaBar)
            (gaussianReal 0 1) P ∧
          MeasureTheory.pdf.IsUniform
            (fun ω ↦ sbcStat (EuclideanSpace.single i (1 : ℝ)) (uBar ω) (uStar ω) SigmaBar)
            (Set.Icc (0 : ℝ) 1) P) ∧
      ¬ IsStronglyCalibrated P uStar uBar SigmaBar := by
  let P : Measure ℝ := gaussianReal 0 1
  let uStar : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let uBar : ℝ → EuclideanSpace ℝ (Fin 2) := fun z ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ z
  let SigmaBar : Matrix (Fin 2) (Fin 2) ℝ := 1
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  have _ : NullSingletonClass P := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  refine ⟨ℝ, inferInstance, P, uStar, uBar, SigmaBar, inferInstance, Matrix.PosDef.one, ?_, ?_⟩
  · intro i
    have hvar : ⟪e i, SigmaBar.toEuclideanLin (e i)⟫_ℝ = 1 := by simp [e, SigmaBar]
    have hz_eq : (fun z : ℝ ↦ sbcZScore (e i) (uBar z) (uStar z) SigmaBar) = id := by
      ext z; rw [sbcZScore_def, hvar, Real.sqrt_one, div_one]
      simp [e, uBar, uStar, EuclideanSpace.inner_single_left]
    have hz_law : HasLaw (fun z : ℝ ↦ sbcZScore (e i) (uBar z) (uStar z) SigmaBar) P P :=
      hz_eq.symm ▸ HasLaw.id
    have hunif : MeasureTheory.pdf.IsUniform
        (fun z : ℝ ↦ sbcStat (e i) (uBar z) (uStar z) SigmaBar) (Set.Icc (0 : ℝ) 1) P := by
      rw [MeasureTheory.pdf.IsUniform, ProbabilityTheory.cond, Real.volume_Icc, sub_zero,
        ENNReal.ofReal_one, inv_one, one_smul]
      exact (⟨(cdf P).mono.measurable.aemeasurable, Measure.cdf_map_eq_volume_restrict P⟩ :
        HasLaw (cdf P) (volume.restrict (Set.Icc (0 : ℝ) 1)) P).fun_comp hz_law
    exact ⟨by linarith, hz_law, hunif⟩
  · intro hcal
    let w : EuclideanSpace ℝ (Fin 2) := e 0 - e 1
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have h00 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0; simp [w, e] at h00
    have hz := hasLaw_sbcZScore_of_isStronglyCalibrated hcal Matrix.PosSemidef.one w
      (inner_toEuclideanLin_pos_of_posDef Matrix.PosDef.one hw_ne)
    have hz_zero : (fun z : ℝ ↦ sbcZScore w (uBar z) (uStar z) SigmaBar) = fun _ ↦ 0 := by
      ext z; rw [sbcZScore_def]
      simp [w, e, uBar, uStar, inner_sub_left, EuclideanSpace.inner_single_left]
    have hmap := (hz_zero ▸ hz).map_eq
    rw [Measure.map_const, measure_univ, one_smul] at hmap
    have hsing := congrArg (fun μ : Measure ℝ ↦ μ {0}) hmap; simp at hsing

end SbcNonSufficiency

/-! ### 3. Counterexample to Literal Calibration Transfer Without Joint Gaussianity -/

section CalibrationTransferCounterexample

private abbrev μHalf : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
private lemma half_nnreal_ne_zero : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num

private lemma map_neg_gaussianReal_zero (v : ℝ≥0) :
    (gaussianReal 0 v).map Neg.neg = gaussianReal 0 v := by
  have hfun : (Neg.neg : ℝ → ℝ) = fun x ↦ 0 + (-1 : ℝ) * x := by ext x; ring
  rw [hfun, TauCeti.Probability.gaussianReal_map_const_add_const_mul]; simp

private lemma integral_gaussianReal_zero_of_odd {v : ℝ≥0} {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (gaussianReal 0 v)) (hodd : ∀ x, g (-x) = -g x) :
    ∫ x, g x ∂gaussianReal 0 v = 0 := by
  have hmap : ∫ x, g x ∂gaussianReal 0 v = ∫ x, g (-x) ∂gaussianReal 0 v := by
    conv_lhs => rw [← map_neg_gaussianReal_zero v]
    rw [integral_map measurable_neg.aemeasurable]; rwa [map_neg_gaussianReal_zero]
  simp_rw [hodd] at hmap; rw [integral_neg] at hmap; linarith

private lemma integral_eq_zero_of_hasLaw_muHalf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X μHalf P) : ∫ ω, X ω ∂P = 0 :=
  (hX.integral_comp (f := id) measurable_id.aestronglyMeasurable).trans
    (integral_gaussianReal_zero_of_odd measurable_id.aestronglyMeasurable fun _ ↦ rfl)

private def qHalf : ℝ := μHalf.quantile (3 / 4)
private lemma cdf_muHalf_zero : cdf μHalf 0 = 1 / 2 :=
  TauCeti.Probability.cdf_gaussianReal_self 0 half_nnreal_ne_zero
private lemma cdf_muHalf_qHalf : cdf μHalf qHalf = 3 / 4 := by
  have _ : NullSingletonClass μHalf :=
    nullSingletonClass_gaussianReal (μ := 0) half_nnreal_ne_zero
  exact MeasureTheory.Measure.cdf_quantile_of_noAtoms μHalf (by norm_num) (by norm_num)
private lemma qHalf_pos : 0 < qHalf :=
  (TauCeti.Probability.strictMono_cdf_gaussianReal 0 half_nnreal_ne_zero).lt_iff_lt.mp
    (by rw [cdf_muHalf_zero, cdf_muHalf_qHalf]; norm_num)
private lemma cdf_muHalf_neg_qHalf : cdf μHalf (-qHalf) = 1 / 4 := by
  have h1 := TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 half_nnreal_ne_zero qHalf
  have h2 := TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 half_nnreal_ne_zero (-qHalf)
  rw [sub_zero] at h1 h2
  rw [neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, ← h1, cdf_muHalf_qHalf] at h2
  linarith
private lemma muHalf_real_eq_cdf_sub {l r : ℝ} {s : Set ℝ} (hlr : l ≤ r)
    (hs₁ : Set.Ioo l r ⊆ s) (hs₂ : s ⊆ Set.Icc l r) :
    μHalf.real s = cdf μHalf r - cdf μHalf l := by
  linarith [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 half_nnreal_ne_zero
    hlr hs₁ hs₂, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 half_nnreal_ne_zero r,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 half_nnreal_ne_zero l]
private lemma muHalf_real_Icc_qHalf : μHalf.real (Set.Icc (-qHalf) qHalf) = 1 / 2 := by
  rw [muHalf_real_eq_cdf_sub (by linarith [qHalf_pos]) Set.Ioo_subset_Icc_self Subset.rfl,
    cdf_muHalf_qHalf, cdf_muHalf_neg_qHalf]; norm_num
private lemma muHalf_real_compl_Icc_qHalf : μHalf.real (Set.Icc (-qHalf) qHalf)ᶜ = 1 / 2 := by
  rw [measureReal_compl measurableSet_Icc, probReal_univ, muHalf_real_Icc_qHalf]; norm_num
private def sbcCounterSign (e : ℝ) : ℝ := if |e| ≤ qHalf then -1 else 1
private lemma sbcCounterSign_neg (e : ℝ) : sbcCounterSign (-e) = sbcCounterSign e := by
  simp [sbcCounterSign]
private lemma measurable_sbcCounterSign : Measurable sbcCounterSign :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const measurable_const

private lemma hasLaw_sbcCounterSign_mul_abs :
    HasLaw (fun p : ℝ × ℝ ↦ sbcCounterSign p.1 * |p.2|) μHalf (μHalf.prod μHalf) := by
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ sbcCounterSign p.1 * |p.2|) :=
    (measurable_sbcCounterSign.comp measurable_fst).mul
      (continuous_abs.measurable.comp measurable_snd)
  refine ⟨hmeas.aemeasurable, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hmeas hA, Measure.prod_apply (hA.preimage hmeas)]
  set B : Set ℝ := Set.Icc (-qHalf) qHalf
  have hB : MeasurableSet B := measurableSet_Icc
  rw [← lintegral_add_compl _ hB]
  have h_on_B : ∫⁻ e in B, μHalf (Prod.mk e ⁻¹' ((fun p : ℝ × ℝ ↦ sbcCounterSign p.1 * |p.2|) ⁻¹'
      A)) ∂μHalf = μHalf {w : ℝ | -|w| ∈ A} * μHalf B := by
    rw [setLIntegral_congr_fun hB fun e he ↦ ?_, setLIntegral_const]
    congr 1; ext w; simp [sbcCounterSign, abs_le.mpr he]
  have h_on_Bc : ∫⁻ e in Bᶜ, μHalf (Prod.mk e ⁻¹' ((fun p : ℝ × ℝ ↦
      sbcCounterSign p.1 * |p.2|) ⁻¹' A)) ∂μHalf = μHalf {w : ℝ | |w| ∈ A} * μHalf Bᶜ := by
    rw [setLIntegral_congr_fun hB.compl fun e he ↦ ?_, setLIntegral_const]
    have habs : ¬ |e| ≤ qHalf := fun hle ↦ he (abs_le.mp hle)
    congr 1; ext w; simp [sbcCounterSign, habs]
  have hμB : μHalf B = ENNReal.ofReal (1 / 2) := by
    rw [← muHalf_real_Icc_qHalf, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top μHalf B)]
  have hμBc : μHalf Bᶜ = ENNReal.ofReal (1 / 2) := by
    rw [← muHalf_real_compl_Icc_qHalf, Measure.real_def,
      ENNReal.ofReal_toReal (measure_ne_top μHalf Bᶜ)]
  have hsum_w : μHalf {w : ℝ | -|w| ∈ A} + μHalf {w : ℝ | |w| ∈ A} = 2 * μHalf A := by
    have hA_neg : MeasurableSet {w : ℝ | -|w| ∈ A} :=
      hA.preimage (measurable_neg.comp continuous_abs.measurable)
    have hA_abs : MeasurableSet {w : ℝ | |w| ∈ A} := hA.preimage continuous_abs.measurable
    have hA_m : MeasurableSet {w : ℝ | -w ∈ A} := hA.preimage measurable_neg
    rw [← lintegral_indicator_one hA_neg, ← lintegral_indicator_one hA_abs,
      ← lintegral_add_left (measurable_one.indicator hA_neg)]
    have hpt : (fun w : ℝ ↦ ({w : ℝ | -|w| ∈ A} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) w +
        ({w : ℝ | |w| ∈ A} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) w) =
        fun w : ℝ ↦ ({w : ℝ | -w ∈ A} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) w +
          A.indicator (1 : ℝ → ℝ≥0∞) w := by
      ext w; by_cases hw : 0 ≤ w
      · by_cases hm : w ∈ A <;> by_cases hnm : -w ∈ A <;> simp [abs_of_nonneg hw, hm, hnm]
      · push Not at hw
        by_cases hm : w ∈ A <;> by_cases hnm : -w ∈ A <;> simp [abs_of_neg hw, hm, hnm, add_comm]
    rw [hpt, lintegral_add_left (measurable_one.indicator hA_m), lintegral_indicator_one hA_m,
      lintegral_indicator_one hA]
    have hneg_A : μHalf {w : ℝ | -w ∈ A} = μHalf A := by
      have hm := congrArg (fun ν : Measure ℝ ↦ ν A) (map_neg_gaussianReal_zero (1 / 2 : ℝ≥0))
      rwa [Measure.map_apply measurable_neg hA] at hm
    rw [hneg_A, two_mul]
  rw [h_on_B, h_on_Bc, hμB, hμBc, ← add_mul, hsum_w, mul_comm (2 : ℝ≥0∞), mul_assoc]
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h2, mul_one]

private lemma cov_sbcCounterSign_mul_abs_eq_zero :
    cov[Prod.fst, fun p : ℝ × ℝ ↦ sbcCounterSign p.1 * |p.2|; μHalf.prod μHalf] = 0 := by
  set ν : Measure (ℝ × ℝ) := μHalf.prod μHalf
  set g : ℝ × ℝ → ℝ := fun p ↦ sbcCounterSign p.1 * |p.2|
  have hg_meas : Measurable g :=
    (measurable_sbcCounterSign.comp measurable_fst).mul
      (continuous_abs.measurable.comp measurable_snd)
  have hmean_fst : ∫ p : ℝ × ℝ, p.1 ∂ν = 0 :=
    integral_eq_zero_of_hasLaw_muHalf ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hmean_g : ∫ p : ℝ × ℝ, g p ∂ν = 0 :=
    integral_eq_zero_of_hasLaw_muHalf hasLaw_sbcCounterSign_mul_abs
  rw [covariance, hmean_fst, hmean_g]; simp only [sub_zero]
  let T : ℝ × ℝ → ℝ × ℝ := Prod.map Neg.neg id
  have hT_meas : Measurable T := measurable_neg.prodMap measurable_id
  have hνT : ν.map T = ν := by
    dsimp [ν, T]; rw [← Measure.map_prod_map _ _ measurable_neg measurable_id,
      map_neg_gaussianReal_zero, Measure.map_id]
  have hinv : ∫ p, p.1 * g p ∂ν = ∫ p, (T p).1 * g (T p) ∂ν := by
    conv_lhs => rw [← hνT]
    rw [integral_map hT_meas.aemeasurable]; rw [hνT]
    exact (measurable_fst.mul hg_meas).aestronglyMeasurable
  have hodd_T : ∀ p : ℝ × ℝ, (T p).1 * g (T p) = -(p.1 * g p) := fun p ↦ by
    dsimp [T, g]; rw [sbcCounterSign_neg]; ring
  simp_rw [hodd_T] at hinv; rw [integral_neg] at hinv; linarith

private lemma not_hasLaw_neg_add_sbcCounterSign_mul_abs :
    ¬ HasLaw (fun p : ℝ × ℝ ↦ -p.1 + sbcCounterSign p.1 * |p.2|)
      (gaussianReal 0 1) (μHalf.prod μHalf) := by
  intro hz
  set ν : Measure (ℝ × ℝ) := μHalf.prod μHalf
  set Z : ℝ × ℝ → ℝ := fun p ↦ -p.1 + sbcCounterSign p.1 * |p.2|
  have hZ_meas : Measurable Z := (measurable_neg.comp measurable_fst).add
    ((measurable_sbcCounterSign.comp measurable_fst).mul
      (continuous_abs.measurable.comp measurable_snd))
  have hprob_eq : ν.real {p : ℝ × ℝ | Z p ≤ 0} = 1 / 2 := by
    change ν.real (Z ⁻¹' Set.Iic 0) = 1 / 2
    rw [Measure.real_def, ← Measure.map_apply hZ_meas measurableSet_Iic, hz.map_eq,
      ← Measure.real_def, ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  let R₁ : Set (ℝ × ℝ) := Set.Ioc 0 qHalf ×ˢ Set.univ
  let R₂ : Set (ℝ × ℝ) := Set.Ioc (-qHalf) 0 ×ˢ (Set.Icc (-qHalf) qHalf)ᶜ
  let R₃ : Set (ℝ × ℝ) := Set.Ioi qHalf ×ˢ Set.Icc (-qHalf) qHalf
  let R₄ : Set (ℝ × ℝ) := Set.Ioi (qHalf + 1) ×ˢ Set.Ioc qHalf (qHalf + 1)
  have hprod_real : ∀ {S₁ S₂ : Set ℝ}, ν.real (S₁ ×ˢ S₂) = μHalf.real S₁ * μHalf.real S₂ :=
    fun {S₁ S₂} ↦ by rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def]
  have hR₁_val : ν.real R₁ = 1 / 4 := by
    rw [hprod_real, muHalf_real_eq_cdf_sub qHalf_pos.le Set.Ioo_subset_Ioc_self
      Set.Ioc_subset_Icc_self, cdf_muHalf_qHalf, cdf_muHalf_zero, probReal_univ]; norm_num
  have hR₂_val : ν.real R₂ = 1 / 8 := by
    rw [hprod_real, muHalf_real_eq_cdf_sub (by linarith [qHalf_pos]) Set.Ioo_subset_Ioc_self
      Set.Ioc_subset_Icc_self, cdf_muHalf_zero, cdf_muHalf_neg_qHalf,
      muHalf_real_compl_Icc_qHalf]; norm_num
  have hR₃_val : ν.real R₃ = 1 / 8 := by
    have hIoi : μHalf.real (Set.Ioi qHalf) = 1 / 4 := by
      rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
        cdf_muHalf_qHalf]; norm_num
    rw [hprod_real, hIoi, muHalf_real_Icc_qHalf]; norm_num
  have hR₄_pos : 0 < ν.real R₄ := by
    rw [hprod_real]
    refine mul_pos
      (TauCeti.Probability.measureReal_gaussianReal_pos 0 half_nnreal_ne_zero
        (l := ((qHalf + 1 : ℝ) : EReal)) (r := ((qHalf + 2 : ℝ) : EReal))
        (EReal.coe_lt_coe_iff.mpr (by linarith)) fun x hx ↦ EReal.coe_lt_coe_iff.mp hx.1)
      (TauCeti.Probability.measureReal_gaussianReal_pos 0 half_nnreal_ne_zero
        (l := (qHalf : EReal)) (r := ((qHalf + 1 : ℝ) : EReal))
        (EReal.coe_lt_coe_iff.mpr (by linarith)) fun x hx ↦
          ⟨EReal.coe_lt_coe_iff.mp hx.1, (EReal.coe_lt_coe_iff.mp hx.2).le⟩)
  have hR₂_meas : MeasurableSet R₂ := measurableSet_Ioc.prod measurableSet_Icc.compl
  have hR₃_meas : MeasurableSet R₃ := measurableSet_Ioi.prod measurableSet_Icc
  have hR₄_meas : MeasurableSet R₄ := measurableSet_Ioi.prod measurableSet_Ioc
  have hd₁₂ : Disjoint R₁ R₂ := Set.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
    linarith [hp₁.1.1, hp₂.1.2]
  have hd₃₄ : Disjoint R₃ R₄ := Set.disjoint_left.mpr fun _ hp₃ hp₄ ↦ by
    linarith [hp₃.2.2, hp₄.2.1]
  have hd₁₂_₃₄ : Disjoint (R₁ ∪ R₂) (R₃ ∪ R₄) := Set.disjoint_left.mpr fun p hp₁₂ hp₃₄ ↦ by
    have hle : p.1 ≤ qHalf := hp₁₂.elim (fun h ↦ h.1.2) fun h ↦ by linarith [h.1.2, qHalf_pos]
    have hgt : qHalf < p.1 := hp₃₄.elim (fun h ↦ Set.mem_Ioi.mp h.1) fun h ↦ by
      linarith [Set.mem_Ioi.mp h.1]
    linarith
  have hunion_sub : (R₁ ∪ R₂) ∪ (R₃ ∪ R₄) ⊆ {p : ℝ × ℝ | Z p ≤ 0} := by
    intro p hp; have hq : 0 < qHalf := qHalf_pos
    rcases hp with (hp₁ | hp₂) | (hp₃ | hp₄)
    · have habs : |p.1| ≤ qHalf := (abs_of_pos hp₁.1.1).symm ▸ hp₁.1.2
      simp only [Set.mem_ofPred_eq, Z, sbcCounterSign, habs, ↓reduceIte]
      linarith [hp₁.1.1, abs_nonneg p.2]
    · have habs : |p.1| ≤ qHalf := by rw [abs_of_nonpos hp₂.1.2]; linarith [hp₂.1.1]
      have hw : qHalf < |p.2| := lt_of_not_ge fun hle ↦ hp₂.2 (abs_le.mp hle)
      simp only [Set.mem_ofPred_eq, Z, sbcCounterSign, habs, ↓reduceIte]; linarith [hp₂.1.1]
    · have hp₃_gt : qHalf < p.1 := Set.mem_Ioi.mp hp₃.1
      have habs : ¬ |p.1| ≤ qHalf := by rw [abs_of_pos (hq.trans hp₃_gt)]; linarith
      simp only [Set.mem_ofPred_eq, Z, sbcCounterSign, habs, ↓reduceIte]
      linarith [abs_le.mpr hp₃.2]
    · have hp₄_gt : qHalf + 1 < p.1 := Set.mem_Ioi.mp hp₄.1
      have habs : ¬ |p.1| ≤ qHalf := by rw [abs_of_pos (by linarith : 0 < p.1)]; linarith
      have hw : |p.2| ≤ qHalf + 1 := (abs_of_pos (hq.trans hp₄.2.1)).symm ▸ hp₄.2.2
      simp only [Set.mem_ofPred_eq, Z, sbcCounterSign, habs, ↓reduceIte]; linarith
  have hunion_val : ν.real ((R₁ ∪ R₂) ∪ (R₃ ∪ R₄)) = 1 / 2 + ν.real R₄ := by
    rw [measureReal_union hd₁₂_₃₄ (hR₃_meas.union hR₄_meas),
      measureReal_union hd₁₂ hR₂_meas, measureReal_union hd₃₄ hR₄_meas,
      hR₁_val, hR₂_val, hR₃_val]; ring
  linarith [measureReal_mono (μ := ν) hunion_sub]

private lemma indepFun_left_prod_of_indepFun_pair
    {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXY : IndepFun X Y P) (hXYZ : IndepFun (fun ω ↦ (X ω, Y ω)) Z P) :
    IndepFun X Z P ∧ IndepFun (fun ω ↦ (X ω, Z ω)) Y P := by
  have _ : IsProbabilityMeasure (P.map X) :=
    (hasLaw_map hX.aemeasurable).isProbabilityMeasure_iff.mp ‹_›
  have _ : IsProbabilityMeasure (P.map Y) :=
    (hasLaw_map hY.aemeasurable).isProbabilityMeasure_iff.mp ‹_›
  have _ : IsProbabilityMeasure (P.map Z) :=
    (hasLaw_map hZ.aemeasurable).isProbabilityMeasure_iff.mp ‹_›
  have hmap_XY : P.map (fun ω ↦ (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
  have hmap_XYZ : P.map (fun ω ↦ ((X ω, Y ω), Z ω)) =
      ((P.map X).prod (P.map Y)).prod (P.map Z) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hZ.aemeasurable).mp
      hXYZ, hmap_XY]
  have hmap_XZY : P.map (fun ω ↦ ((X ω, Z ω), Y ω)) =
      ((P.map X).prod (P.map Z)).prod (P.map Y) := by
    symm; refine Measure.prod_eq fun s t hs ht ↦ ?_
    rw [Measure.map_apply ((hX.prodMk hZ).prodMk hY) (hs.prod ht)]
    let E : Set ((α × β) × γ) := {p | (p.1.1, p.2) ∈ s ∧ p.1.2 ∈ t}
    have hE : MeasurableSet E :=
      (hs.preimage (measurable_fst.comp measurable_fst |>.prodMk measurable_snd)).inter
        (ht.preimage (measurable_snd.comp measurable_fst))
    change P ((fun ω ↦ ((X ω, Y ω), Z ω)) ⁻¹' E) = _
    rw [← Measure.map_apply ((hX.prodMk hY).prodMk hZ) hE, hmap_XYZ, Measure.prod_apply hE]
    have hslice : ∀ xy : α × β, (P.map Z) (Prod.mk xy ⁻¹' E) =
        (P.map Z) (Prod.mk xy.1 ⁻¹' s) * t.indicator (1 : β → ℝ≥0∞) xy.2 := fun xy ↦ by
      by_cases hyt : xy.2 ∈ t
      · rw [show Prod.mk xy ⁻¹' E = Prod.mk xy.1 ⁻¹' s by ext z; simp [E, hyt],
          Set.indicator_of_mem hyt, Pi.one_apply, mul_one]
      · rw [show Prod.mk xy ⁻¹' E = ∅ by ext z; simp [E, hyt], measure_empty,
          Set.indicator_of_notMem hyt, mul_zero]
    simp_rw [hslice]
    rw [lintegral_prod_mul (measurable_measure_prodMk_left hs).aemeasurable
      (measurable_one.indicator ht).aemeasurable, ← Measure.prod_apply hs,
      lintegral_indicator_one ht]
  have hmap_XZ : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).prod (P.map Z) := by
    have hfst : P.map (fun ω ↦ (X ω, Z ω)) = (P.map (fun ω ↦ ((X ω, Z ω), Y ω))).fst := by
      rw [Measure.fst, Measure.map_map measurable_fst ((hX.prodMk hZ).prodMk hY)]; rfl
    rw [hfst, hmap_XZY, Measure.fst_prod]
  refine ⟨(indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).mpr hmap_XZ, ?_⟩
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hZ).aemeasurable hY.aemeasurable,
    hmap_XZY, hmap_XZ]

private lemma measurable_toLp_pi {α ι : Type*} [MeasurableSpace α]
    {g : ι → α → ℝ} (hg : ∀ i, Measurable (g i)) :
    Measurable (fun a ↦ WithLp.toLp 2 fun i ↦ g i a) :=
  (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.comp (measurable_pi_iff.mpr hg)

private lemma hasLaw_coord_zero_fin_one_muHalf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {eps : Ω → EuclideanSpace ℝ (Fin 1)}
    (heps_law : HasLaw eps
      (multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P) :
    HasLaw (fun ω ↦ eps ω 0) μHalf P := by
  have hpsd : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  have hinner : HasLaw (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ⟪EuclideanSpace.single 0 (1 : ℝ), x⟫_ℝ) μHalf
      (multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) := by
    refine ⟨by fun_prop, ?_⟩
    rw [TauCeti.Probability.map_inner_multivariateGaussian 0 _ hpsd]
    simp only [inner_zero_right, EuclideanSpace.inner_single_left, map_smul, Matrix.toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_apply, PiLp.smul_apply, smul_eq_mul, map_one, one_mul]
    congr 1; ext; norm_num
  exact (hinner.fun_comp heps_law).congr (Filter.Eventually.of_forall fun _ ↦ by
    simp [EuclideanSpace.inner_single_left])

private lemma hasLaw_toLp_fin_one_muHalf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {η₀ : Ω → ℝ} (hη₀_law : HasLaw η₀ μHalf P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ η₀ ω)
      (multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P := by
  let e1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 fun _ ↦ x
  have he1 : Measurable e1 := measurable_toLp_pi fun _ ↦ measurable_id
  have hc := (hasLaw_coord_zero_fin_one_muHalf (HasLaw.id (μ :=
    multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))))).map_eq
  have hp0 : Measurable (fun ω : EuclideanSpace ℝ (Fin 1) ↦ (id ω).ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).measurable
  have hmap : μHalf.map e1 =
      multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    rw [← hc, Measure.map_map he1 hp0]
    convert Measure.map_id; ext u i; simp [e1, Subsingleton.elim i 0]
  exact (⟨he1.aemeasurable, hmap⟩ : HasLaw e1 _ μHalf).fun_comp hη₀_law

private lemma counterexample_cov_fin_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f₀ W : Ω → ℝ} {y v eps η : Ω → EuclideanSpace ℝ (Fin 1)}
    (hv0 : ∀ ω, v ω 0 = (1 / 2 : ℝ) * y ω 0) (hf0 : ∀ ω, f₀ ω = eps ω 0 + v ω 0)
    (hη0 : ∀ ω, η ω 0 = sbcCounterSign (eps ω 0) * |W ω|)
    (hv_mem : MemLp v 2 P) (heps_mem : MemLp eps 2 P) (hη_mem : MemLp η 2 P)
    (hind_y_η : IndepFun y η P) (hind_eps_y : IndepFun eps y P)
    (hepsW : HasLaw (fun ω ↦ (eps ω 0, W ω)) (μHalf.prod μHalf) P) :
    cov[f₀, fun ω ↦ (v ω + η ω) 0; P] =
      (1 / 2 : ℝ) * cov[fun ω ↦ y ω 0, fun ω ↦ (v ω + η ω) 0; P] := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hv0_eq : (fun ω ↦ v ω 0) = fun ω ↦ (1 / 2 : ℝ) * y ω 0 := funext hv0
  have hy0_eq : (fun ω ↦ y ω 0) = fun ω ↦ (2 : ℝ) * v ω 0 := by ext ω; linarith [hv0 ω]
  have hv0_mem : MemLp (fun ω ↦ v ω 0) 2 P := proj0.comp_memLp' hv_mem
  have hy0_mem : MemLp (fun ω ↦ y ω 0) 2 P := hy0_eq ▸ hv0_mem.const_mul 2
  have heps0_mem : MemLp (fun ω ↦ eps ω 0) 2 P := proj0.comp_memLp' heps_mem
  have hη0_mem : MemLp (fun ω ↦ η ω 0) 2 P := proj0.comp_memLp' hη_mem
  have hcov_y_η : cov[fun ω ↦ y ω 0, fun ω ↦ η ω 0; P] = 0 :=
    (hind_y_η.comp proj0.measurable proj0.measurable).covariance_eq_zero hy0_mem hη0_mem
  have hcov_eps_y : cov[fun ω ↦ eps ω 0, fun ω ↦ y ω 0; P] = 0 :=
    (hind_eps_y.comp proj0.measurable proj0.measurable).covariance_eq_zero heps0_mem hy0_mem
  have hcov_eps_v : cov[fun ω ↦ eps ω 0, fun ω ↦ v ω 0; P] = 0 := by
    rw [hv0_eq, covariance_const_mul_right, hcov_eps_y, mul_zero]
  have hcov_v_η : cov[fun ω ↦ v ω 0, fun ω ↦ η ω 0; P] = 0 := by
    rw [hv0_eq, covariance_const_mul_left, hcov_y_η, mul_zero]
  have hcov_eps_η : cov[fun ω ↦ eps ω 0, fun ω ↦ η ω 0; P] = 0 := by
    have hcomp := hepsW.covariance_fun_comp
      (f := Prod.fst) (g := fun p : ℝ × ℝ ↦ sbcCounterSign p.1 * |p.2|)
      measurable_fst.aemeasurable ((measurable_sbcCounterSign.comp measurable_fst).mul
        (continuous_abs.measurable.comp measurable_snd)).aemeasurable
    simpa only [Function.comp_def, ← hη0, cov_sbcCounterSign_mul_abs_eq_zero] using hcomp
  have hvBar0 : (fun ω ↦ (v ω + η ω) 0) = (fun ω ↦ v ω 0) + fun ω ↦ η ω 0 := rfl
  have hf0_eq : f₀ = (fun ω ↦ eps ω 0) + fun ω ↦ v ω 0 := funext hf0
  rw [hf0_eq, hvBar0, covariance_add_left heps0_mem hv0_mem (hv0_mem.add hη0_mem),
    covariance_add_right heps0_mem hv0_mem hη0_mem, covariance_add_right hv0_mem hv0_mem hη0_mem,
    covariance_add_right hy0_mem hv0_mem hη0_mem, hcov_eps_v, hcov_eps_η, hcov_v_η, hcov_y_η,
    add_zero, add_zero, zero_add, add_zero]
  nth_rw 1 [hv0_eq]; rw [covariance_const_mul_left]

private lemma not_isStronglyCalibrated_fin_one_of_sbcCounterSign
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {uStar uBar : Ω → EuclideanSpace ℝ (Fin 1)} {E W : Ω → ℝ}
    (hEW : HasLaw (fun ω ↦ (E ω, W ω)) (μHalf.prod μHalf) P)
    (hEW_meas : Measurable (fun ω ↦ (E ω, W ω)))
    (hdiff : ∀ ω, uBar ω 0 - uStar ω 0 = -E ω + sbcCounterSign (E ω) * |W ω|) :
    ¬ IsStronglyCalibrated P uStar uBar (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  intro hcal
  let w₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hz := hasLaw_sbcZScore_of_isStronglyCalibrated hcal Matrix.PosSemidef.one w₀ (by simp [w₀])
  have hz_eq : (fun ω ↦ sbcZScore w₀ (uBar ω) (uStar ω) 1) =
      (fun p : ℝ × ℝ ↦ -p.1 + sbcCounterSign p.1 * |p.2|) ∘ fun ω ↦ (E ω, W ω) := by
    ext ω
    have hvar : ⟪w₀, (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin w₀⟫_ℝ = 1 := by simp [w₀]
    rw [sbcZScore_def, hvar, Real.sqrt_one, div_one]
    simp [w₀, EuclideanSpace.inner_single_left, hdiff ω]
  rw [hz_eq] at hz
  have hmeas : Measurable (fun p : ℝ × ℝ ↦ -p.1 + sbcCounterSign p.1 * |p.2|) :=
    (measurable_neg.comp measurable_fst).add ((measurable_sbcCounterSign.comp measurable_fst).mul
      (continuous_abs.measurable.comp measurable_snd))
  exact not_hasLaw_neg_add_sbcCounterSign_mul_abs
    ⟨hmeas.aemeasurable, by rw [← hEW.map_eq, Measure.map_map hmeas hEW_meas]; exact hz.map_eq⟩

/-- **Sharpness of residual independence / joint Gaussianity for non-data-only random vectors.**
While every measurable PLS learning procedure `b ↦ v̂(b)` acting on `b = y - m₀(X)` yields a
strongly calibrated CAGP posterior unconditionally, if `vBar : Ω → EuclideanSpace ℝ ι` is an
arbitrary random vector allowed to depend directly on the unobserved noiseless GP residual
`f(X) - gpPostMean y`, then marginal strong calibration of `(vBar, G⁻¹ - D)` for
`v = G⁻¹ (y - m₀(X))` together with `Cov(f(X'), vBar) = K(X', X) G⁻¹ Cov(y, vBar)` does not imply
`IsStronglyCalibrated` for `(cagpMean, cagpCov)` without residual independence or joint
Gaussianity. -/
theorem exists_counterexample_thm_itergp_calib_without_jointGaussian :
    ∃ (𝒟 ι κ Ω : Type) (_ : Infinite 𝒟) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι)
      (_ : Fintype κ) (_ : DecidableEq κ) (_ : Nonempty κ) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (f : 𝒟 → Ω → ℝ) (m₀ : 𝒟 → ℝ) (k : 𝒟 → 𝒟 → ℝ)
      (X : ι → 𝒟) (X' : κ → 𝒟) (ζ : Ω → EuclideanSpace ℝ ι) (σ : ℝ)
      (vBar : Ω → EuclideanSpace ℝ ι) (D : Matrix ι ι ℝ),
      IsProbabilityMeasure P ∧ IsMeanCovGaussianProcess f m₀ k P ∧ Matrix.IsStrictlyPosDef k ∧
      Function.Injective X ∧ Function.Injective X' ∧ 0 < σ ∧
      HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P ∧
      IndepFun (fun ω ↦ WithLp.toLp 2 fun s : κ ⊕ ι ↦ f (Sum.elim X' X s) ω) ζ P ∧
      MemLp vBar 2 P ∧ ((gramian k X σ)⁻¹ - D).PosDef ∧
      IsStronglyCalibrated P
        (fun ω ↦ vStar k X m₀ σ ((WithLp.toLp 2 fun i ↦ f (X i) ω) + ζ ω))
        vBar ((gramian k X σ)⁻¹ - D) ∧
      Matrix.of (fun j l ↦ cov[fun ω ↦ f (X' j) ω, fun ω ↦ vBar ω l; P]) =
        gramMatrix k X' X * (gramian k X σ)⁻¹ *
          Matrix.of (fun i r ↦
            cov[fun ω ↦ ((WithLp.toLp 2 fun a ↦ f (X a) ω) + ζ ω) i, fun ω ↦ vBar ω r; P]) ∧
      (cagpCov k X' X D).PosDef ∧
      ¬ IsStronglyCalibrated P (fun ω ↦ WithLp.toLp 2 fun j ↦ f (X' j) ω)
        (fun ω ↦ cagpMean k m₀ X' X (vBar ω)) (cagpCov k X' X D) := by
  let k : ℕ → ℕ → ℝ := (1 : Matrix ℕ ℕ ℝ)
  let m₀ : ℕ → ℝ := 0; let X : Fin 1 → ℕ := Fin.val; let σ : ℝ := 1
  let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hk_strict : Matrix.IsStrictlyPosDef k := Matrix.isStrictlyPosDef_one
  have hk : IsCovarianceKernel k :=
    fun I ↦ (hk_strict.posDef_submatrix Subtype.val_injective).posSemidef
  let μ_f : Measure (ℕ → ℝ) := gaussianProcessLaw 0 k hk
  let μ_ζ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let Ω : Type := ((ℕ → ℝ) × EuclideanSpace ℝ (Fin 1)) × ℝ
  let P : Measure Ω := (μ_f.prod μ_ζ).prod μHalf
  let f : ℕ → Ω → ℝ := fun t ω ↦ ω.1.1 t; let ζ : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ ω.1.2
  let fX : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ WithLp.toLp 2 fun i ↦ f (X i) ω
  let y : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ fX ω + ζ ω
  let v : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ vStar k X m₀ σ (y ω)
  let eps : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ fX ω - gpPostMean k m₀ X X σ (y ω)
  let η₀ : Ω → ℝ := fun ω ↦ sbcCounterSign (eps ω 0) * |ω.2|
  let η : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ WithLp.toLp 2 fun _ ↦ η₀ ω
  let vBar : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ v ω + η ω
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have h_fst : HasLaw (Prod.fst : Ω → (ℕ → ℝ) × EuclideanSpace ℝ (Fin 1)) (μ_f.prod μ_ζ) P :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have h_W : HasLaw (Prod.snd : Ω → ℝ) μHalf P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hf_proj : HasLaw (fun ω : Ω ↦ ω.1.1) μ_f P :=
    (⟨measurable_fst.aemeasurable, Measure.fst_prod⟩ :
      HasLaw (Prod.fst : (ℕ → ℝ) × EuclideanSpace ℝ (Fin 1) → (ℕ → ℝ)) μ_f _).fun_comp h_fst
  have hζ_law1 : HasLaw ζ μ_ζ P :=
    (⟨measurable_snd.aemeasurable, Measure.snd_prod⟩ :
      HasLaw (Prod.snd : (ℕ → ℝ) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        μ_ζ _).fun_comp h_fst
  have hGP : IsMeanCovGaussianProcess f m₀ k P :=
    ⟨⟨fun I ↦ ((hasLaw_restrict_gaussianProcessLaw 0 k hk I).fun_comp hf_proj).hasGaussianLaw⟩,
      fun t ↦ (hf_proj.integral_comp (f := fun g : ℕ → ℝ ↦ g t)
        (measurable_pi_apply t).aestronglyMeasurable).trans
        (integral_eval_gaussianProcessLaw 0 k hk t),
      fun s t ↦ (hf_proj.covariance_fun_comp (f := fun g : ℕ → ℝ ↦ g s) (g := fun g : ℕ → ℝ ↦ g t)
        (measurable_pi_apply s).aemeasurable (measurable_pi_apply t).aemeasurable).trans
        (covariance_eval_gaussianProcessLaw 0 k hk s t)⟩
  have hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P := by
    simpa [σ, μ_ζ] using hζ_law1
  have hindep_fζ : IndepFun (fun ω ↦ WithLp.toLp 2 fun s : Fin 1 ⊕ Fin 1 ↦
      f (Sum.elim X X s) ω) ζ P :=
    ((indepFun_iff_hasLaw_prodMk_prod hf_proj hζ_law1).mpr h_fst).comp
      (measurable_toLp_pi fun s ↦ measurable_pi_apply (Sum.elim X X s)) measurable_id
  have hindep_X : IndepFun fX ζ P :=
    ((indepFun_iff_hasLaw_prodMk_prod hf_proj hζ_law1).mpr h_fst).comp
      (measurable_toLp_pi fun i ↦ measurable_pi_apply (X i)) measurable_id
  have hKXX : gramMatrix k X X = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; rfl
  have hG : gramian k X σ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0, gramian_apply, hKXX]; norm_num [σ]
  have hGinv : (gramian k X σ)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hG]; refine Matrix.inv_eq_left_inv ?_; ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  have hPostCov : gpPostCov k X X σ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [gpPostCov_eq_sub hk, hKXX, hGinv]; ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp; norm_num
  have hCm_eq : (gramian k X σ)⁻¹ - D = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [D, hGinv]
  have hCm_posDef : ((gramian k X σ)⁻¹ - D).PosDef :=
    hCm_eq ▸ Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  have hCagp_eq : cagpCov k X X D = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [cagpCov_def, D, hKXX]
  have hvec0 : vecOn m₀ X = 0 := by ext i; rfl
  have hres := gpResidual_hasLaw_and_indep hGP hζ hindep_fζ (by norm_num : σ ≠ 0)
  have heps_law : HasLaw eps (multivariateGaussian 0
      ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) P := hPostCov ▸ hres.1
  let g_ey : (ℕ → ℝ) × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := fun q ↦
    let yq := (WithLp.toLp 2 fun i ↦ q.1 (X i)) + q.2
    ((WithLp.toLp 2 fun j ↦ q.1 (X j)) - gpPostMean k m₀ X X σ yq, yq)
  have hg_meas : Measurable g_ey := by
    have hfq : Measurable (fun q : (ℕ → ℝ) × EuclideanSpace ℝ (Fin 1) ↦
        WithLp.toLp 2 fun i ↦ q.1 (X i)) :=
      measurable_toLp_pi fun i ↦ (measurable_pi_apply (X i)).comp measurable_fst
    have hyq := hfq.add (measurable_snd : Measurable Prod.snd)
    dsimp only [g_ey, gpPostMean_def, vStar_def]
    exact (hfq.sub (measurable_const.add
      ((gramMatrix k X X).toEuclideanLin.toContinuousLinearMap.measurable.comp
        ((gramian k X σ)⁻¹.toEuclideanLin.toContinuousLinearMap.measurable.comp
          (hyq.sub measurable_const))))).prodMk hyq
  have heps_meas : Measurable eps := (measurable_fst.comp hg_meas).comp measurable_fst
  obtain ⟨hind_eps_W, hind_epsW_y⟩ := indepFun_left_prod_of_indepFun_pair
    heps_meas ((measurable_snd.comp hg_meas).comp measurable_fst) measurable_snd hres.2.1
    (((indepFun_iff_hasLaw_prodMk_prod h_fst h_W).mpr HasLaw.id).comp hg_meas measurable_id)
  have heps0_W_law : HasLaw (fun ω ↦ (eps ω 0, ω.2)) (μHalf.prod μHalf) P :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_coord_zero_fin_one_muHalf heps_law) h_W).mp
      (hind_eps_W.comp proj0.measurable measurable_id)
  have hη_law : HasLaw η (multivariateGaussian 0 ((gramian k X σ)⁻¹ - D)) P :=
    hCm_eq ▸ hasLaw_toLp_fin_one_muHalf (hasLaw_sbcCounterSign_mul_abs.fun_comp heps0_W_law)
  have hv_law : HasLaw v (multivariateGaussian 0 (gramian k X σ)⁻¹) P :=
    corr_cagp_req_prior hGP hζ hindep_X (by norm_num : σ ≠ 0)
  have hind_y_η : IndepFun y η P :=
    hind_epsW_y.symm.comp measurable_id (measurable_toLp_pi fun _ ↦
      (measurable_sbcCounterSign.comp (proj0.measurable.comp measurable_fst)).mul
        (continuous_abs.measurable.comp measurable_snd))
  have hgp_eq_v : ∀ ω, gpPostMean k m₀ X X σ (y ω) = v ω := fun ω ↦ by
    rw [gpPostMean_def, hvec0, zero_add, hKXX, Matrix.toLpLin_one, LinearMap.id_apply]
  have hv0_eq : ∀ ω, v ω 0 = (1 / 2 : ℝ) * y ω 0 := fun ω ↦ by
    dsimp only [v]; rw [vStar_def, hvec0, sub_zero, hGinv, map_smul, Matrix.toLpLin_one,
      LinearMap.smul_apply, LinearMap.id_apply, PiLp.smul_apply, smul_eq_mul]
  have hf0_eq : ∀ ω, f (X 0) ω = eps ω 0 + v ω 0 := fun ω ↦ by
    linarith [show eps ω 0 = f (X 0) ω - v ω 0 by simp [eps, fX, hgp_eq_v ω]]
  have hcross : Matrix.of (fun j l ↦ cov[fun ω ↦ f (X j) ω, fun ω ↦ vBar ω l; P]) =
      gramMatrix k X X * (gramian k X σ)⁻¹ *
        Matrix.of (fun i r ↦ cov[fun ω ↦ y ω i, fun ω ↦ vBar ω r; P]) := by
    ext j l; rw [Subsingleton.elim j 0, Subsingleton.elim l 0, hKXX, hGinv]
    simp only [Matrix.of_apply, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    exact counterexample_cov_fin_one hv0_eq hf0_eq (fun _ ↦ rfl)
      hv_law.hasGaussianLaw.memLp_two heps_law.hasGaussianLaw.memLp_two
      hη_law.hasGaussianLaw.memLp_two hind_y_η hres.2.1 heps0_W_law
  have hnot_cal : ¬ IsStronglyCalibrated P fX
      (fun ω ↦ cagpMean k m₀ X X (vBar ω)) (cagpCov k X X D) := by
    rw [hCagp_eq]; refine not_isStronglyCalibrated_fin_one_of_sbcCounterSign heps0_W_law
      ((proj0.measurable.comp heps_meas).prodMk measurable_snd) fun ω ↦ ?_
    have hc0 : cagpMean k m₀ X X (vBar ω) 0 = v ω 0 + η₀ ω := by
      rw [cagpMean_def, hvec0, zero_add, hKXX, Matrix.toLpLin_one, LinearMap.id_apply,
        PiLp.add_apply, WithLp.ofLp_toLp]
    linarith [show eps ω 0 = fX ω 0 - v ω 0 by simp [eps, hgp_eq_v ω], hc0]
  exact ⟨ℕ, Fin 1, Fin 1, Ω, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, P, f, m₀, k, X, X, ζ, σ,
    vBar, D, inferInstance, hGP, hk_strict, Fin.val_injective, Fin.val_injective, zero_lt_one,
    hζ, hindep_fζ, hv_law.hasGaussianLaw.memLp_two.add hη_law.hasGaussianLaw.memLp_two,
    hCm_posDef, (isStronglyCalibrated_iff_sub_hasLaw hCm_posDef.posSemidef).mpr
      (hη_law.congr (Filter.Eventually.of_forall fun ω ↦ by simp [vBar, v, y, fX])),
    hcross, hCagp_eq ▸ Matrix.PosDef.one, hnot_cal⟩
end CalibrationTransferCounterexample
end Papers.arxiv_2410_08796
