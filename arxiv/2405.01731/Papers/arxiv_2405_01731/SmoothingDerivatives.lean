/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Reifenstein, Timothee Leleu, Yoshihisa
   Yamamoto, "Dynamic Anisotropic Smoothing for Noisy Derivative-Free Optimization",
   arXiv:2405.01731 (v1), https://arxiv.org/abs/2405.01731. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.GaussianSmoothing
public import Papers.arxiv_2405_01731.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Sign.Defs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Analytical Smoothing Derivatives, Scale Symmetry, and Benchmark Properties

Formalizes the analytical smoothing calculus and structural properties from Reifenstein, Leleu,
and Yamamoto (`arXiv:2405.01731v1`) under standard Lean axioms: DIS gradients and sampling forms
(Section 2.1), symmetric vs. skewed quadratic bias (Appendix B.2), DAS change-of-variables,
general-kernel IBP, Gaussian formulas, and unbiased noisy estimators (Section 2.2, Appendix A.1),
linear scale symmetry (Appendix A.2), and `clampWindow` / `modifiedRosenbrock` bounds
(Section 3.2, Appendix B.1).
-/

namespace Papers.arxiv_2405_01731

open Filter MeasureTheory NonsmoothOptimization ProbabilityTheory Optimization Set
open scoped Matrix Gradient Topology InnerProductSpace ENNReal

public section

/-! ### 1. Dynamic Isotropic Smoothing (DIS) Derivatives and Sampling Expectations -/
section DISDerivatives
variable {ι : Type*} [Fintype ι]

private lemma integral_stdGaussian_comp_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : ℝ} (hw : w ≠ 0) (Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E)
    (x : EuclideanSpace ℝ ι) : ∫ v, Φ v (x + w • v) ∂stdGaussian (EuclideanSpace ℝ ι) =
      |w|⁻¹ ^ Fintype.card ι •
        ∫ u, stdGaussianDensity (EuclideanSpace ℝ ι) (w⁻¹ • (u - x)) • Φ (w⁻¹ • (u - x)) u := by
  rw [integral_stdGaussian_eq_volume_integral]
  let Ψ : EuclideanSpace ℝ ι → E := fun z ↦
    stdGaussianDensity (EuclideanSpace ℝ ι) (w⁻¹ • z) • Φ (w⁻¹ • z) (x + z)
  rw [show (fun v ↦ stdGaussianDensity (EuclideanSpace ℝ ι) v • Φ v (x + w • v)) =
      fun v ↦ Ψ (w • v) from funext fun v ↦
      by simp [Ψ, inv_smul_smul₀ hw], (volume : Measure (EuclideanSpace ℝ ι)).integral_comp_smul
    Ψ w, finrank_euclideanSpace, abs_inv, abs_pow, inv_pow]
  congr 1; simpa only [Ψ, add_sub_cancel_left] using integral_add_left_eq_self (μ := volume)
    (fun u ↦ stdGaussianDensity (EuclideanSpace ℝ ι) (w⁻¹ • (u - x)) • Φ (w⁻¹ • (u - x)) u) x

/-- Integral-density representation of isotropic Gaussian smoothing (`eq:smoothedf`). -/
theorem isotropicSmooth_eq_integral_stdGaussianDensity {w : ℝ} (hw : w ≠ 0)
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : isotropicSmooth f w x =
      |w|⁻¹ ^ Fintype.card ι *
        ∫ u, stdGaussianDensity (EuclideanSpace ℝ ι) (w⁻¹ • (u - x)) * f u := by
  simpa [isotropicSmooth_apply] using gaussianSmooth_eq_integral_stdGaussianDensity hw f x

/-- Standard Gaussian expectation form of the DIS spatial gradient `h_x(w, x)`. -/
theorem isotropicSmoothGradX_eq_integral_stdGaussian {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) {w : ℝ} (hw : w ≠ 0)
    (x : EuclideanSpace ℝ ι) : isotropicSmoothGradX f w x =
      w⁻¹ • ∫ v, f (x + w • v) • v ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rw [isotropicSmoothGradX_apply,
    show (fun y ↦ isotropicSmooth f w y) = PaperLib.Optimization.gaussianSmooth w f from
      funext fun y ↦ isotropicSmooth_apply f w y, gradient_gaussianSmooth hf_meas hf_growth hw x]

/-- Density integral form of `h_x(w, x)` with the corrected sign `u - x`. -/
theorem isotropicSmoothGradX_eq_integral_density {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) {w : ℝ} (hw : w ≠ 0)
    (x : EuclideanSpace ℝ ι) : isotropicSmoothGradX f w x = (|w|⁻¹ ^ Fintype.card ι *
      (w ^ 2)⁻¹) • ∫ u, (stdGaussianDensity (EuclideanSpace ℝ ι) (w⁻¹ • (u - x)) * f u) •
        (u - x) := by
  rw [isotropicSmoothGradX_eq_integral_stdGaussian hf_meas hf_growth hw x,
    integral_stdGaussian_comp_affine hw (fun v u ↦ f u • v) x, smul_smul, show ∫ u,
      stdGaussianDensity (EuclideanSpace ℝ ι) (w⁻¹ • (u - x)) • (f u • (w⁻¹ • (u - x))) =
      w⁻¹ • ∫ u, (stdGaussianDensity (EuclideanSpace ℝ ι) (w⁻¹ • (u - x)) * f u) •
        (u - x) from by
      rw [← integral_smul]; exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
        simp only [smul_smul]; congr 1; ring), smul_smul]
  congr 1; rw [sq, mul_inv]; ring

/-- Sampling expectation identity for the DIS spatial gradient `h_x(w, x)`. -/
theorem isotropicSmoothGradX_eq_integral_map {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) {w : ℝ} (hw : w ≠ 0)
    (x : EuclideanSpace ℝ ι) : ∫ u, (f u / w ^ 2) • (u - x)
      ∂((stdGaussian (EuclideanSpace ℝ ι)).map (fun v ↦ x + w • v)) =
      isotropicSmoothGradX f w x := by
  rw [integral_map (f := fun u : EuclideanSpace ℝ ι ↦ (f u / w ^ 2) • (u - x))
      (Continuous.measurable (by fun_prop)).aemeasurable
      ((hf_meas.div_const (w ^ 2)).smul (measurable_id.sub measurable_const)).aestronglyMeasurable,
    isotropicSmoothGradX_eq_integral_stdGaussian hf_meas hf_growth hw x, ← integral_smul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
    simp only [add_sub_cancel_left, smul_smul]; congr 1; field_simp)

/-- Standard Gaussian expectation form of the DIS scale derivative `h_w(w, x)`. -/
theorem isotropicSmoothDerivW_eq_integral_stdGaussian {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) {w : ℝ} (hw : w ≠ 0)
    (x : EuclideanSpace ℝ ι) : isotropicSmoothDerivW f w x = w⁻¹ * ∫ v,
      (‖v‖ ^ 2 - (Fintype.card ι : ℝ)) * f (x + w • v) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  simpa [isotropicSmoothDerivW_apply, isotropicSmooth_apply] using
    deriv_gaussianSmooth_scale_stein hf_meas hf_growth hw x

/-- Density integral form of the DIS scale derivative `h_w(w, x)`. -/
theorem isotropicSmoothDerivW_eq_integral_density {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) {w : ℝ} (hw : w ≠ 0)
    (x : EuclideanSpace ℝ ι) : isotropicSmoothDerivW f w x = |w|⁻¹ ^ Fintype.card ι * ∫ u,
      (‖u - x‖ ^ 2 / w ^ 3 - (Fintype.card ι : ℝ) / w) *
        stdGaussianDensity (EuclideanSpace ℝ ι) (w⁻¹ • (u - x)) * f u := by
  rw [isotropicSmoothDerivW_eq_integral_stdGaussian hf_meas hf_growth hw x,
    integral_stdGaussian_comp_affine hw (fun v u ↦ (‖v‖ ^ 2 - (Fintype.card ι : ℝ)) * f u) x,
    smul_eq_mul, ← mul_assoc, mul_comm w⁻¹, mul_assoc, ← integral_const_mul]
  congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
    simp only [smul_eq_mul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp)

/-- Sampling expectation identity for the DIS scale derivative `h_w(w, x)`. -/
theorem isotropicSmoothDerivW_eq_integral_map {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) {w : ℝ} (hw : w ≠ 0)
    (x : EuclideanSpace ℝ ι) : ∫ u, (‖u - x‖ ^ 2 / w ^ 3 - (Fintype.card ι : ℝ) / w) * f u
      ∂((stdGaussian (EuclideanSpace ℝ ι)).map (fun v ↦ x + w • v)) =
      isotropicSmoothDerivW f w x := by
  rw [integral_map (f := fun u : EuclideanSpace ℝ ι ↦
      (‖u - x‖ ^ 2 / w ^ 3 - (Fintype.card ι : ℝ) / w) * f u)
      (Continuous.measurable (by fun_prop)).aemeasurable (((((measurable_id.sub
    measurable_const).norm.pow_const 2).div_const (w ^ 3)).sub
    measurable_const).mul hf_meas).aestronglyMeasurable,
    isotropicSmoothDerivW_eq_integral_stdGaussian hf_meas hf_growth hw x, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp)

end DISDerivatives

/-! ### 2. DIS Window-Size Tradeoff and Skewed-Quadratic Bias (Appendix B.2) -/
section SkewedQuadraticBias

private lemma sign_mul_sq_eq_mul_abs (t : ℝ) : (SignType.sign t : ℝ) * t ^ 2 = t * |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp [sign_neg ht, abs_of_neg ht, sq]
  · simp
  · simp [sign_pos ht, abs_of_pos ht, sq]
private lemma euclideanSpace_norm_sq_eq_sum {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    ‖x‖ ^ 2 = ∑ i : Fin D, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
private lemma symmetricQuadFitness_eq_norm_sq {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    symmetricQuadFitness x = 1 + (-(D : ℝ)⁻¹) * ‖x‖ ^ 2 := by
  rw [symmetricQuadFitness_apply, euclideanSpace_norm_sq_eq_sum]; ring

/-- Exact isotropic smoothing of `symmetricQuadFitness`: shifts by `-w²`. -/
theorem isotropicSmooth_symmetricQuadFitness {D : ℕ} (hD : D ≠ 0) (w : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    isotropicSmooth (symmetricQuadFitness (D := D)) w x = symmetricQuadFitness x - w ^ 2 := by
  rw [isotropicSmooth_apply, (show symmetricQuadFitness (D := D) = fun y ↦ 1 + (-(D : ℝ)⁻¹) *
      ‖y‖ ^ 2 from funext symmetricQuadFitness_eq_norm_sq), gaussianSmooth_add_of_growth w
    (f := fun _ ↦ (1 : ℝ)) (g := fun y ↦ (-(D : ℝ)⁻¹) * ‖y‖ ^ 2) measurable_const
    (measurable_const.mul (continuous_norm.pow 2).measurable) (.const 1)
    ((HasSubquadraticExpGrowth.pow_norm 2).smul (-(D : ℝ)⁻¹)) x,
    PaperLib.Optimization.gaussianSmooth_const, PaperLib.Optimization.gaussianSmooth_const_mul,
    gaussianSmooth_norm_sq, Fintype.card_fin]
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD; dsimp only; field_simp; ring

/-- At every window `w`, `0` remains the unique global maximizer of smoothed symmetric fitness. -/
theorem isotropicSmooth_symmetricQuadFitness_le {D : ℕ} (hD : D ≠ 0) (w : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : isotropicSmooth (symmetricQuadFitness (D := D)) w x ≤
      isotropicSmooth (symmetricQuadFitness (D := D)) w 0 ∧
      (isotropicSmooth (symmetricQuadFitness (D := D)) w x =
        isotropicSmooth (symmetricQuadFitness (D := D)) w 0 ↔ x = 0) := by
  rw [isotropicSmooth_symmetricQuadFitness hD w x, isotropicSmooth_symmetricQuadFitness hD w 0,
    symmetricQuadFitness_eq_norm_sq x, symmetricQuadFitness_eq_norm_sq 0, norm_zero]
  have : (0 : ℝ) < (D : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD))
  exact ⟨by nlinarith [sq_nonneg ‖x‖],
    ⟨fun h ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith)), fun h ↦ by simp [h]⟩⟩

/-- For `|α| < 1` and `D ≠ 0`, `0` is the unique global maximizer of `skewedQuadFitness α`. -/
theorem skewedQuadFitness_le_zero {D : ℕ} (hD : D ≠ 0) {α : ℝ} (hα : |α| < 1)
    (x : EuclideanSpace ℝ (Fin D)) : skewedQuadFitness (D := D) α x ≤
      skewedQuadFitness (D := D) α 0 ∧ (skewedQuadFitness (D := D) α x =
        skewedQuadFitness (D := D) α 0 ↔ x = 0) := by
  have hcoeff : ∀ t : ℝ, 0 < 1 + α * (SignType.sign t : ℝ) := fun t ↦ by
    cases SignType.sign t <;> simp <;> linarith [(abs_lt.mp hα).1, (abs_lt.mp hα).2]
  have hterm : ∀ i, 0 ≤ (1 + α * (SignType.sign (x i) : ℝ)) * (x i) ^ 2 :=
    fun i ↦ mul_nonneg (hcoeff (x i)).le (sq_nonneg _)
  have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have : (0 : ℝ) < (D : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD))
  rw [show skewedQuadFitness (D := D) α 0 = 1 by simp, skewedQuadFitness_apply]
  refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun h ↦ by simp [h]⟩⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm i).mp (by nlinarith)
  ext i; exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left
    (hcoeff (x i)).ne')

private lemma continuous_skewedQuadFitness {D : ℕ} (α : ℝ) :
    Continuous (skewedQuadFitness (D := D) α) := by
  rw [show skewedQuadFitness (D := D) α = fun x ↦
      1 - (D : ℝ)⁻¹ * ∑ i : Fin D, ((x i) ^ 2 + α * (x i * |x i|)) from by
    ext x; simp only [skewedQuadFitness_apply]; congr 2; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [add_mul, one_mul, mul_assoc, sign_mul_sq_eq_mul_abs]]
  fun_prop
private lemma hasSubquadraticExpGrowth_skewedQuadFitness {D : ℕ} (α : ℝ) :
    HasSubquadraticExpGrowth (skewedQuadFitness (D := D) α) := by
  obtain ⟨C, hC, hdomC⟩ := (hasSubquadraticExpGrowth_iff _).mp ((HasSubquadraticExpGrowth.const
    (ι := Fin D) 1).add ((HasSubquadraticExpGrowth.pow_norm 2).smul (1 + |α|)))
  have hD1 : (D : ℝ)⁻¹ ≤ 1 := by
    rcases D with _ | d
    · simp
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos d)
  refine (hasSubquadraticExpGrowth_iff _).mpr ⟨C, hC, fun x ↦
    le_trans ?_ ((le_abs_self _).trans (hdomC x))⟩
  have hsum : |∑ i : Fin D, (1 + α * (SignType.sign (x i) : ℝ)) * (x i) ^ 2| ≤
      (1 + |α|) * ‖x‖ ^ 2 := by
    rw [euclideanSpace_norm_sq_eq_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hs : |(SignType.sign (x i) : ℝ)| ≤ 1 := by cases SignType.sign (x i) <;> simp
    rw [abs_mul, abs_of_nonneg (sq_nonneg (x i))]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
      (by rw [abs_one, abs_mul]; nlinarith [abs_nonneg α])) (sq_nonneg _)
  rw [skewedQuadFitness_apply]; refine (abs_sub (1 : ℝ) _).trans (by
    rw [abs_one, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) D))]
    linarith [mul_le_mul hD1 hsum (abs_nonneg _) zero_le_one])
private lemma integral_odd_stdGaussian {D : ℕ} {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hodd : ∀ v, g (-v) = -g v) : ∫ v, g v ∂stdGaussian (EuclideanSpace ℝ (Fin D)) = 0 := by
  have heq : ∫ v, g (-v) ∂stdGaussian (EuclideanSpace ℝ (Fin D)) = ∫ v, g v ∂stdGaussian _ := by
    rw [integral_stdGaussian_eq_volume_integral, integral_stdGaussian_eq_volume_integral]
    simpa [stdGaussianDensity_neg, smul_eq_mul] using integral_neg_eq_self
      (fun v : EuclideanSpace ℝ (Fin D) ↦ stdGaussianDensity (EuclideanSpace ℝ (Fin D)) v * g v)
      volume
  simp only [hodd, integral_neg] at heq; linarith
private lemma integral_stdGaussian_eq_pi {D : ℕ} {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hg : Continuous g) : ∫ v : EuclideanSpace ℝ (Fin D), g v ∂stdGaussian _ =
      ∫ x : Fin D → ℝ, g (WithLp.toLp 2 x) ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) := by
  rw [← map_pi_eq_stdGaussian, integral_map (PiLp.continuous_toLp 2
    (fun _ : Fin D ↦ ℝ)).measurable.aemeasurable hg.measurable.aestronglyMeasurable]
private lemma integral_coord_abs_cube_stdGaussian {D : ℕ} (i : Fin D) :
    ∫ v : EuclideanSpace ℝ (Fin D), |v i| ^ 3 ∂stdGaussian (EuclideanSpace ℝ (Fin D)) =
      2 * Real.sqrt (2 / Real.pi) := by
  have hmp := measurePreserving_eval (fun _ : Fin D ↦ gaussianReal 0 1) i
  have hmom := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 1 3
  simp only [sub_zero, NNReal.coe_one, mul_one] at hmom
  have h1d : ∫ x : Fin D → ℝ, |x i| ^ 3 ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) =
      ∫ t : ℝ, |t| ^ 3 ∂gaussianReal 0 1 := by
    symm; conv_lhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable]
  rw [integral_stdGaussian_eq_pi (by fun_prop)]
  change ∫ x : Fin D → ℝ, |x i| ^ 3 ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) = _
  rw [h1d, hmom, show (((3 : ℕ) : ℝ) + 1) / 2 = ((1 : ℕ) + 1 : ℝ) by norm_num,
    Real.Gamma_nat_eq_factorial, Nat.factorial_one, Nat.cast_one, mul_one,
    show (((3 : ℕ) : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add zero_lt_two,
    Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_two, mul_div_assoc]
private lemma integral_coord_mul_abs_mul_coord_ne_stdGaussian {D : ℕ} {i j : Fin D} (hij : j ≠ i) :
    ∫ v : EuclideanSpace ℝ (Fin D), (v j * |v j|) * v i ∂stdGaussian (EuclideanSpace ℝ (Fin D)) =
      0 := by
  have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin D ↦ gaussianReal 0 1) hij
  have h2d : ∫ x : Fin D → ℝ, (x j * |x j|) * x i ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1)
      = ∫ p : ℝ × ℝ, (p.1 * |p.1|) * p.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    conv_rhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (Continuous.measurable (by fun_prop)).aestronglyMeasurable]
  rw [integral_stdGaussian_eq_pi (by fun_prop)]
  change ∫ x : Fin D → ℝ, (x j * |x j|) * x i ∂(Measure.pi fun _ : Fin D ↦ gaussianReal 0 1) = 0
  rw [h2d, integral_prod_mul (fun s : ℝ ↦ s * |s|) (fun t : ℝ ↦ t), integral_id_gaussianReal,
    mul_zero]
private lemma integrable_of_abs_le_norm_pow_three {D : ℕ} {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hg_cont : Continuous g) (hg_bd : ∀ v, |g v| ≤ ‖v‖ ^ 3) :
    Integrable g (stdGaussian (EuclideanSpace ℝ (Fin D))) :=
  ((HasSubquadraticExpGrowth.pow_norm (ι := Fin D) 3).integrable_stdGaussian
    (continuous_norm.pow 3).aestronglyMeasurable).mono' hg_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg v) 3)] using hg_bd v)

/-- Exact DIS spatial gradient at `0` for `skewedQuadFitness α` (`w > 0`). -/
theorem isotropicSmoothGradX_skewedQuadFitness_zero {D : ℕ} (hD : D ≠ 0) (α : ℝ)
    {w : ℝ} (hw : 0 < w) (i : Fin D) :
    isotropicSmoothGradX (skewedQuadFitness (D := D) α) w 0 i =
      -(2 * α * w * Real.sqrt (2 / Real.pi) / (D : ℝ)) := by
  have hsub : HasSubquadraticExpGrowth (fun v : EuclideanSpace ℝ (Fin D) ↦
      skewedQuadFitness α (0 + w • v)) := by
    convert (hasSubquadraticExpGrowth_skewedQuadFitness α).comp_affine
      (w • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin D))) 0 using 2 with v; simp [add_comm]
  have hint_vec := hsub.integrable_smul_id_stdGaussian
    ((continuous_skewedQuadFitness α).comp (by fun_prop)).aestronglyMeasurable
  rw [isotropicSmoothGradX_eq_integral_stdGaussian (continuous_skewedQuadFitness α).measurable
    (hasSubquadraticExpGrowth_skewedQuadFitness α) hw.ne' 0]
  change w⁻¹ * (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ v, skewedQuadFitness α (0 + w • v) • v
    ∂stdGaussian _) = _
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint_vec]
  have hcoord : (fun v : EuclideanSpace ℝ (Fin D) ↦ (EuclideanSpace.proj (𝕜 := ℝ) i)
      (skewedQuadFitness α (0 + w • v) • v)) = fun v ↦ v i - (D : ℝ)⁻¹ * ∑ j : Fin D,
        (w ^ 2 * (v j ^ 2 * v i) + (α * w ^ 2) * ((v j * |v j|) * v i)) := by
    ext v; simp only [ContinuousLinearMap.map_smul, PiLp.proj_apply, zero_add, smul_eq_mul,
      skewedQuadFitness_apply, PiLp.smul_apply, sub_mul, one_mul, mul_assoc, Finset.sum_mul]
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [add_mul, one_mul, mul_assoc α, ← mul_assoc (SignType.sign (w * v j) : ℝ),
        sign_mul_sq_eq_mul_abs, abs_mul, abs_of_pos hw]; ring
  have h3 : ∀ j : Fin D, ∀ v : EuclideanSpace ℝ (Fin D), |v j| ^ 2 * |v i| ≤ ‖v‖ ^ 3 :=
    fun j v ↦ (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j) 2)
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
      (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hint_a : ∀ j, Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ v j ^ 2 * v i)
      (stdGaussian _) := fun j ↦ integrable_of_abs_le_norm_pow_three (by fun_prop) fun v ↦ by
    simpa [abs_mul, abs_pow] using h3 j v
  have hint_b : ∀ j, Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ (v j * |v j|) * v i)
      (stdGaussian _) := fun j ↦ integrable_of_abs_le_norm_pow_three (by fun_prop) fun v ↦ by
    simpa [abs_mul, abs_abs, ← sq] using h3 j v
  have hint_term : ∀ j, Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ w ^ 2 * (v j ^ 2 * v i) +
      (α * w ^ 2) * ((v j * |v j|) * v i)) (stdGaussian _) :=
    fun j ↦ ((hint_a j).const_mul _).add ((hint_b j).const_mul _)
  have hint_id : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ v i) (stdGaussian _) := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp
      (ProbabilityTheory.IsGaussian.integrable_id (μ := stdGaussian _))
  rw [hcoord, integral_sub hint_id
      ((integrable_finsetSum Finset.univ fun j _ ↦ hint_term j).const_mul _),
    integral_odd_stdGaussian (fun v ↦ by simp), zero_sub, integral_const_mul,
    integral_finsetSum Finset.univ fun j _ ↦ hint_term j, Finset.sum_eq_single i (fun j _ hji ↦ by
      rw [integral_add ((hint_a j).const_mul _) ((hint_b j).const_mul _), integral_const_mul,
        integral_const_mul, integral_odd_stdGaussian (fun v ↦ by simp),
        integral_coord_mul_abs_mul_coord_ne_stdGaussian hji]; ring) (by simp),
    integral_add ((hint_a i).const_mul _) ((hint_b i).const_mul _), integral_const_mul,
    integral_const_mul, integral_odd_stdGaussian (fun v ↦ by simp), mul_zero, zero_add,
    show (fun v : EuclideanSpace ℝ (Fin D) ↦ (v i * |v i|) * v i) = fun v ↦ |v i| ^ 3 by
      ext v; rw [mul_right_comm, ← sq, ← sq_abs, ← pow_succ],
    integral_coord_abs_cube_stdGaussian i]
  have hD' : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD; field_simp

/-- For `D ≠ 0`, `α > 0`, and `w > 0`, the DIS spatial gradient of `skewedQuadFitness α` at `0`
is strictly negative in every coordinate and hence nonzero. -/
theorem isotropicSmoothGradX_skewedQuadFitness_zero_ne_zero {D : ℕ} (hD : D ≠ 0)
    {α w : ℝ} (hα : 0 < α) (hw : 0 < w) :
    (∀ i : Fin D, isotropicSmoothGradX (skewedQuadFitness (D := D) α) w 0 i < 0) ∧
      isotropicSmoothGradX (skewedQuadFitness (D := D) α) w 0 ≠ 0 := by
  have hneg : ∀ i : Fin D,
      isotropicSmoothGradX (skewedQuadFitness (D := D) α) w 0 i < 0 := fun i ↦ by
    rw [isotropicSmoothGradX_skewedQuadFitness_zero hD α hw i]
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
    have hsq : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (div_pos zero_lt_two Real.pi_pos)
    exact neg_lt_zero.mpr (div_pos (by positivity) hDpos)
  exact ⟨hneg, fun h0 ↦ (hneg ⟨0, Nat.pos_of_ne_zero hD⟩).ne (by rw [h0]; rfl)⟩

/-- Strict smoothing bias for `skewedQuadFitness α` (`Appendix B.2`): at any fixed `w > 0`,
some point achieves strictly higher smoothed fitness than the true maximizer `0`. -/
theorem exists_isotropicSmooth_skewedQuadFitness_gt_zero {D : ℕ} (hD : D ≠ 0)
    {α w : ℝ} (hα : 0 < α) (hw : 0 < w) : ∃ x : EuclideanSpace ℝ (Fin D),
      isotropicSmooth (skewedQuadFitness (D := D) α) w 0 <
        isotropicSmooth (skewedQuadFitness (D := D) α) w x := by
  let g := isotropicSmoothGradX (skewedQuadFitness (D := D) α) w 0
  have hg_ne : g ≠ 0 := (isotropicSmoothGradX_skewedQuadFitness_zero_ne_zero hD hα hw).2
  have hg_eq : g = w⁻¹ • ∫ v, skewedQuadFitness (D := D) α (0 + w • v) • v
      ∂stdGaussian (EuclideanSpace ℝ (Fin D)) :=
    isotropicSmoothGradX_eq_integral_stdGaussian (continuous_skewedQuadFitness α).measurable
      (hasSubquadraticExpGrowth_skewedQuadFitness α) hw.ne' 0
  have h1 : HasGradientAt (isotropicSmooth (skewedQuadFitness (D := D) α) w) g 0 := by
    rw [show isotropicSmooth (skewedQuadFitness (D := D) α) w =
        PaperLib.Optimization.gaussianSmooth w (skewedQuadFitness (D := D) α) from
      funext fun y ↦ isotropicSmooth_apply _ _ _, hg_eq]
    exact hasGradientAt_gaussianSmooth (continuous_skewedQuadFitness α).measurable
      (hasSubquadraticExpGrowth_skewedQuadFitness α) hw.ne' 0
  have hline : HasDerivAt (fun t : ℝ ↦ isotropicSmooth (skewedQuadFitness (D := D) α) w (t • g))
      (‖g‖ ^ 2) 0 :=
    ((hasGradientAt_iff_hasFDerivAt.mp h1).comp_hasDerivAt_of_eq 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const g) (by simp)).congr_deriv
      (by rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq])
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (isotropicSmooth (skewedQuadFitness (D := D) α) w
      (t • g) - isotropicSmooth (skewedQuadFitness (D := D) α) w 0) := by
    simpa only [zero_add, zero_smul] using ((hasDerivAt_iff_tendsto_slope_zero.mp hline).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).eventually
      (lt_mem_nhds (sq_pos_of_pos (norm_pos_iff.mpr hg_ne)))
  obtain ⟨t, ht_s, ht_p⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨t • g, ?_⟩
  rw [smul_eq_mul] at ht_s
  have hpos : 0 < isotropicSmooth (skewedQuadFitness (D := D) α) w (t • g) -
      isotropicSmooth (skewedQuadFitness (D := D) α) w 0 :=
    pos_of_mul_pos_right ht_s (inv_nonneg.mpr ht_p.le)
  linarith

end SkewedQuadraticBias

/-! ### 3. Dynamic Anisotropic Smoothing (DAS) Derivatives and Unbiased Estimators -/
section DASDerivatives
variable {ι : Type*} [Fintype ι]

private lemma measurable_comp_toEuclideanCLM_add [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Measurable f) (L : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    Measurable fun v ↦ f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) :=
  hf.comp (((Matrix.toEuclideanCLM (𝕜 := ℝ) L).continuous.measurable).add measurable_const)
private lemma integral_comp_toEuclideanCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : L.det ≠ 0) (g : EuclideanSpace ℝ ι → E) :
    ∫ v : EuclideanSpace ℝ ι, g (Matrix.toEuclideanCLM (𝕜 := ℝ) L v) =
      |L.det|⁻¹ • ∫ w : EuclideanSpace ℝ ι, g w := by
  let e := L.toEuclideanCLE hL
  have hmap : Measure.map e (volume : Measure (EuclideanSpace ℝ ι)) = ENNReal.ofReal
      |(LinearMap.det (e : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))⁻¹| • volume := by
    simpa using Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := volume)
      (f := (e : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι))
      (by rw [Matrix.det_toEuclideanCLE]; exact hL)
  have hint_map : ∫ w, g w ∂Measure.map e volume = ∫ v, g (e v) := by
    simpa [ContinuousLinearEquiv.coe_toHomeomorph] using
      e.toHomeomorph.measurableEmbedding.integral_map (μ := volume) g
  rw [show (fun v ↦ g (Matrix.toEuclideanCLM (𝕜 := ℝ) L v)) = fun v ↦ g (e v) from funext fun v ↦
      by simp [e, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply],
    ← hint_map, hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    Matrix.det_toEuclideanCLE, abs_inv]

/-- Change of variables `u = L v + x` for general-kernel anisotropic smoothing (`L.det ≠ 0`). -/
theorem kernelSmooth_eq_integral_det_inv [DecidableEq ι] (κ f : EuclideanSpace ℝ ι → ℝ)
    {L : Matrix ι ι ℝ} (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι) :
    kernelSmooth κ f L x =
      |L.det|⁻¹ * ∫ u, κ (Matrix.toEuclideanCLM (𝕜 := ℝ) L⁻¹ (u - x)) * f u := by
  rw [kernelSmooth_apply, (show (fun v : EuclideanSpace ℝ ι ↦ κ v * f (Matrix.toEuclideanCLM
      (𝕜 := ℝ) L v + x)) = fun v ↦ κ (Matrix.toEuclideanCLM (𝕜 := ℝ) L⁻¹ (Matrix.toEuclideanCLM
      (𝕜 := ℝ) L v)) * f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) from funext fun v ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.mpr hL),
        map_one, one_apply_eq_self]), integral_comp_toEuclideanCLE hL (fun w ↦
      κ (Matrix.toEuclideanCLM (𝕜 := ℝ) L⁻¹ w) * f (w + x)), smul_eq_mul]
  congr 1; simpa [add_sub_cancel_right] using integral_add_right_eq_self (μ := volume)
    (fun u ↦ κ (Matrix.toEuclideanCLM (𝕜 := ℝ) L⁻¹ (u - x)) * f u) x

/-- Change of variables `u = L v + x` for Gaussian anisotropic smoothing (`L.det ≠ 0`). -/
theorem anisotropicSmooth_eq_integral_det_inv [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ)
    {L : Matrix ι ι ℝ} (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι) :
    anisotropicSmooth f L x = |L.det|⁻¹ *
      ∫ u, stdGaussianDensity (EuclideanSpace ℝ ι)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) L⁻¹ (u - x)) * f u := by
  rw [anisotropicSmooth_def]; exact kernelSmooth_eq_integral_det_inv _ f hL x

private lemma exp_neg_quad_dom_bound {f : EuclideanSpace ℝ ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ z, |f z| ≤ C * Real.exp (C * ‖z‖)) {a K A : ℝ} (ha : 0 < a)
    (u w : EuclideanSpace ℝ ι) (hw : -a * ‖w‖ ^ 2 ≤ -(4 * a / 9) * ‖u‖ ^ 2 + A) :
    Real.exp (K * ‖u‖) * Real.exp (-a * ‖w‖ ^ 2) * |f u| ≤
      C * Real.exp (A + 9 * (K + C) ^ 2 / (8 * a)) * Real.exp (-(2 * a / 9) * ‖u‖ ^ 2) := by
  have hsq : 0 ≤ (2 * a / 9) * (‖u‖ - 9 * (K + C) / (4 * a)) ^ 2 := by positivity
  have hid : (2 * a / 9) * (‖u‖ - 9 * (K + C) / (4 * a)) ^ 2 =
      (2 * a / 9) * ‖u‖ ^ 2 - (K + C) * ‖u‖ + 9 * (K + C) ^ 2 / (8 * a) := by field_simp; ring
  refine (mul_le_mul_of_nonneg_left (hfC u) (by positivity)).trans ?_
  rw [mul_left_comm, ← Real.exp_add, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC
private lemma integrable_exp_neg_quad_volume {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : EuclideanSpace ℝ ι ↦ Real.exp (-c * ‖u‖ ^ 2)) volume := by
  have hsg : Integrable (fun _ : EuclideanSpace ℝ ι ↦ (1 : ℝ)) (stdGaussian _) := integrable_const 1
  rw [stdGaussian_eq_withDensity_stdGaussianDensity] at hsg
  have h1 : Integrable (stdGaussianDensity (EuclideanSpace ℝ ι)) volume :=
    ((integrable_withDensity_iff
      (measurable_stdGaussianDensity (EuclideanSpace ℝ ι)).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hsg).congr
      (Filter.Eventually.of_forall fun v ↦ by
        simp only [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg _ v), one_mul])
  rw [show (fun u : EuclideanSpace ℝ ι ↦ Real.exp (-c * ‖u‖ ^ 2)) = fun u ↦ (2 * Real.pi) ^
      ((Fintype.card ι : ℝ) / 2) *
      stdGaussianDensity (EuclideanSpace ℝ ι) (Real.sqrt (2 * c) • u) from funext fun u ↦ by
    simp only [stdGaussianDensity_apply, finrank_euclideanSpace, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, Real.sq_sqrt (show 0 ≤ 2 * c by positivity)]
    rw [← mul_assoc, ← Real.rpow_add (by positivity), show (Fintype.card ι : ℝ) / 2 +
      -(Fintype.card ι : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]; congr 1; ring]
  exact (h1.comp_smul (Real.sqrt_pos.mpr (by positivity) : 0 < Real.sqrt (2 * c)).ne').const_mul _
private lemma integrable_exp_neg_quad_mul_f {g f : EuclideanSpace ℝ ι → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hf_meas : Measurable f) {P K a Cf : ℝ}
    (hP : 0 ≤ P) (ha : 0 < a) (hCf : 0 ≤ Cf) (hf_bd : ∀ z, |f z| ≤ Cf * Real.exp (Cf * ‖z‖))
    (hg_bd : ∀ u, |g u| ≤ P * Real.exp (K * ‖u‖) * Real.exp (-a * ‖u‖ ^ 2)) :
    Integrable (fun u ↦ g u * f u) volume := by
  refine ((integrable_exp_neg_quad_volume (c := 2 * a / 9) (by positivity)).const_mul
    (P * Cf * Real.exp (9 * (K + Cf) ^ 2 / (8 * a)))).mono'
    (hg_meas.mul hf_meas.aestronglyMeasurable) (Filter.Eventually.of_forall fun u ↦ ?_)
  have h1 := exp_neg_quad_dom_bound hCf hf_bd ha (K := K) (A := 0) u u
    (by nlinarith [sq_nonneg ‖u‖])
  rw [zero_add] at h1; rw [Real.norm_eq_abs, abs_mul]
  exact ((mul_le_mul_of_nonneg_right (hg_bd u) (abs_nonneg _)).trans_eq (by ring)).trans
    ((mul_le_mul_of_nonneg_left h1 hP).trans_eq (by ring))
private lemma continuous_grad_of_contDiff_one {κ : EuclideanSpace ℝ ι → ℝ} (hκ : ContDiff ℝ 1 κ) :
    Continuous (∇ κ) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.comp
    (hκ.continuous_fderiv one_ne_zero)
private lemma stdGaussianDensity_gaussian_tail : ∃ C > 0, ∃ a > 0, ∀ v : EuclideanSpace ℝ ι,
    |stdGaussianDensity (EuclideanSpace ℝ ι) v| ≤ C * Real.exp (-a * ‖v‖ ^ 2) ∧
      ‖∇ (stdGaussianDensity (EuclideanSpace ℝ ι)) v‖ ≤ C * Real.exp (-a * ‖v‖ ^ 2) := by
  refine ⟨(2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2), Real.rpow_pos_of_pos (by positivity) _,
    1 / 4, by norm_num, fun v ↦ ⟨?_, ?_⟩⟩
  · rw [abs_of_nonneg (stdGaussianDensity_nonneg _ v), stdGaussianDensity_apply,
      finrank_euclideanSpace]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v‖]))
      (Real.rpow_nonneg (by positivity) _)
  · have hlin : ‖v‖ * Real.exp (-‖v‖ ^ 2 / 2) ≤ Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right ((by nlinarith [sq_nonneg (‖v‖ / 2 - 1)] :
        ‖v‖ ≤ ‖v‖ ^ 2 / 4 + 1).trans (Real.add_one_le_exp (‖v‖ ^ 2 / 4)))
        (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
    rw [gradient_stdGaussianDensity, norm_smul, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg (stdGaussianDensity_nonneg _ v), stdGaussianDensity_apply,
      finrank_euclideanSpace, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using hlin)
      (Real.rpow_nonneg (by positivity) _)
private lemma hasGradientAt_kernelSmooth_x_unit [DecidableEq ι] {κ f : EuclideanSpace ℝ ι → ℝ}
    (hκ_cd : ContDiff ℝ 1 κ) (hκ_tail : ∃ C > 0, ∃ a > 0, ∀ v,
      |κ v| ≤ C * Real.exp (-a * ‖v‖ ^ 2) ∧ ‖∇ κ v‖ ≤ C * Real.exp (-a * ‖v‖ ^ 2))
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) :
    HasGradientAt (fun y ↦ kernelSmooth κ f 1 y) (-(∫ v, f v • ∇ κ v)) 0 := by
  rcases hκ_tail with ⟨Cκ, hCκ, a, ha, hκ_bd⟩
  rw [hasSubquadraticExpGrowth_iff] at hf_growth; rcases hf_growth with ⟨Cf, hCf, hf_bd⟩
  let F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ := fun y u ↦ κ (u - y) * f u
  let gVec : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun y u ↦ (-f u) • ∇ κ (u - y)
  let toD := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
  let F' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → StrongDual ℝ (EuclideanSpace ℝ ι) :=
    fun y u ↦ toD (gVec y u)
  let M : ℝ := Cκ * Cf * Real.exp (a + 9 * Cf ^ 2 / (8 * a))
  let bound : EuclideanSpace ℝ ι → ℝ := fun u ↦ M * Real.exp (-(2 * a / 9) * ‖u‖ ^ 2)
  have hdom : ∀ u, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ ι) 1, ‖F' y u‖ ≤ bound u :=
      fun u y hy ↦ by
    have hy1 : ‖y‖ ≤ 1 := (by simpa [Metric.mem_ball] using hy : ‖y‖ < 1).le
    have hu_le : ‖u‖ ≤ ‖u - y‖ + 1 := by
      linarith [show ‖u‖ ≤ ‖u - y‖ + ‖y‖ by simpa using norm_add_le (u - y) y]
    have hu2 : ‖u‖ ^ 2 ≤ (‖u - y‖ + 1) ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) hu_le
    have hpoly : (4 : ℝ) * (‖u - y‖ + 1) ^ 2 ≤ 9 * ‖u - y‖ ^ 2 + 9 := by
      nlinarith [sq_nonneg (2 * ‖u - y‖ - 2), sq_nonneg ‖u - y‖]
    have h1 := exp_neg_quad_dom_bound hCf hf_bd ha (K := 0) (A := a) u (u - y)
      (by nlinarith [ha, hu2, hpoly])
    simp only [zero_mul, Real.exp_zero, one_mul, zero_add] at h1
    have hF'_norm : ‖F' y u‖ = |f u| * ‖∇ κ (u - y)‖ := by
      dsimp only [F', gVec, toD]
      rw [LinearIsometryEquiv.norm_map, norm_smul, norm_neg, Real.norm_eq_abs]
    rw [hF'_norm]
    exact ((mul_le_mul_of_nonneg_left (hκ_bd (u - y)).2 (abs_nonneg _)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left h1 hCκ.le).trans_eq (by simp [bound, M, mul_assoc]))
  have hF'_meas : AEStronglyMeasurable (F' 0) volume := by
    rw [show F' 0 = fun u ↦ (-f u) • toD (∇ κ (u - 0)) by ext u w; simp [F', gVec, toD]]
    exact hf_meas.neg.aestronglyMeasurable.smul (toD.continuous.comp
      ((continuous_grad_of_contDiff_one hκ_cd).comp (continuous_sub_right 0))).aestronglyMeasurable
  have hF0_int : Integrable (F 0) volume := by
    simpa [F] using integrable_exp_neg_quad_mul_f (K := 0) hκ_cd.continuous.aestronglyMeasurable
      hf_meas hCκ.le ha hCf hf_bd (fun u ↦ by simpa using (hκ_bd u).1)
  have hIntDeriv := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds (0 : EuclideanSpace ℝ ι) zero_lt_one) (Filter.Eventually.of_forall
      fun y ↦ ((hκ_cd.continuous.comp (continuous_id.sub continuous_const)).measurable.mul
        hf_meas).aestronglyMeasurable) hF0_int hF'_meas (Filter.Eventually.of_forall hdom)
    ((integrable_exp_neg_quad_volume (by positivity)).const_mul M)
    (Filter.Eventually.of_forall fun u y _ ↦ (((hasGradientAt_iff_hasFDerivAt.mp
      ((hκ_cd.contDiffAt.differentiableAt one_ne_zero).hasGradientAt (x := u - y))).comp y
      ((hasFDerivAt_id y).const_sub u)).mul_const (f u)).congr_fderiv
      (by ext w; simp [F', gVec, toD]))
  have hgVec_int : Integrable (gVec 0) volume := (toD.symm.toContinuousLinearMap.integrable_comp
    (((integrable_exp_neg_quad_volume (by positivity)).const_mul M).mono' hF'_meas
      (Filter.Eventually.of_forall fun u ↦ hdom u 0 (Metric.mem_ball_self zero_lt_one)))).congr
    (Filter.Eventually.of_forall fun u ↦ by simp [F', toD])
  rw [hasGradientAt_iff_hasFDerivAt, show (fun y ↦ kernelSmooth κ f 1 y) = fun y ↦ ∫ u, F y u from
    funext fun y ↦ by rw [kernelSmooth_eq_integral_det_inv κ f
      (by simp : (1 : Matrix ι ι ℝ).det ≠ 0) y]; simp [F]]
  refine hIntDeriv.congr_fderiv ?_
  change ∫ u, toD.toContinuousLinearMap (gVec 0 u) = toD.toContinuousLinearMap (-(∫ v, f v • ∇ κ v))
  rw [toD.toContinuousLinearMap.integral_comp_comm hgVec_int]; congr 1; rw [← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [gVec])

/-- General-kernel spatial gradient identity (`eq: partial_x`) for `C¹` kernels with Gaussian tail
decay and measurable `f` of sub-quadratic exponential growth. -/
theorem hasGradientAt_kernelSmooth_x [DecidableEq ι] {κ f : EuclideanSpace ℝ ι → ℝ}
    (hκ_cd : ContDiff ℝ 1 κ) (hκ_tail : ∃ C > 0, ∃ a > 0, ∀ v,
      |κ v| ≤ C * Real.exp (-a * ‖v‖ ^ 2) ∧ ‖∇ κ v‖ ≤ C * Real.exp (-a * ‖v‖ ^ 2))
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f)
    {L : Matrix ι ι ℝ} (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ kernelSmooth κ f L y)
      (-Matrix.toEuclideanCLM (𝕜 := ℝ) L⁻¹ᵀ
        (∫ v, f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) • ∇ κ v)) x := by
  let toE := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  let g : EuclideanSpace ℝ ι → ℝ := fun w ↦ f (toE L w + x)
  have hunit := hasGradientAt_kernelSmooth_x_unit hκ_cd hκ_tail
    (measurable_comp_toEuclideanCLM_add hf_meas L x) (hf_growth.comp_affine (toE L) x)
  let aff : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun y ↦ toE L⁻¹ (y - x)
  have haff_deriv : HasFDerivAt aff (toE L⁻¹) x := by
    have h1 := (toE L⁻¹).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    rwa [ContinuousLinearMap.comp_id] at h1
  rw [hasGradientAt_iff_hasFDerivAt, (show (fun y ↦ kernelSmooth κ f L y) =
      (fun z ↦ kernelSmooth κ g 1 z) ∘ aff from funext fun y ↦ by
    simp only [Function.comp_apply, kernelSmooth_apply, g, aff, map_one, one_apply_eq_self]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
      dsimp only [toE]; rw [map_add,
        Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hL]; congr 2; abel))]
  refine (((show aff x = 0 by simp [aff]).symm ▸ (hasGradientAt_iff_hasFDerivAt.mp hunit)).comp x
      haff_deriv).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_neg_left, inner_neg_left]
  have hadj := ContinuousLinearMap.adjoint_inner_left (toE L⁻¹) w (∫ v, g v • ∇ κ v)
  dsimp only [toE] at hadj
  rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  exact congrArg Neg.neg hadj.symm

/-- General-kernel spatial gradient formula (`eq: partial_x`). -/
theorem anisotropicSmoothGradX_eq_ibp [DecidableEq ι] {κ f : EuclideanSpace ℝ ι → ℝ}
    (hκ_cd : ContDiff ℝ 1 κ) (hκ_tail : ∃ C > 0, ∃ a > 0, ∀ v,
      |κ v| ≤ C * Real.exp (-a * ‖v‖ ^ 2) ∧ ‖∇ κ v‖ ≤ C * Real.exp (-a * ‖v‖ ^ 2))
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f)
    {L : Matrix ι ι ℝ} (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι) :
    anisotropicSmoothGradX κ f L x =
      -Matrix.toEuclideanCLM (𝕜 := ℝ) L⁻¹ᵀ
        (∫ v, f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) • ∇ κ v) := by
  rw [anisotropicSmoothGradX_apply]
  exact (hasGradientAt_kernelSmooth_x hκ_cd hκ_tail hf_meas hf_growth hL x).gradient

private lemma sum_mul_single_eq {M₀ : Matrix ι ι ℝ} [DecidableEq ι] (i j : ι) :
    ∑ r : ι, ∑ s : ι, M₀ r s * Matrix.single i j (1 : ℝ) r s = M₀ i j := by
  rw [Finset.sum_eq_single i (fun r _ hri ↦ Finset.sum_eq_zero fun s _ ↦ by
      simp [Matrix.single, hri.symm]) (by simp), Finset.sum_eq_single j (fun s _ hsj ↦ by
      simp [Matrix.single, hsj.symm]) (by simp)]
  simp

section MatrixFDerivHelpers
open scoped Matrix.Norms.Operator

private lemma hasFDerivAt_matrix_inv [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.det ≠ 0) :
    HasFDerivAt (fun B : Matrix ι ι ℝ ↦ B⁻¹)
      (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) A⁻¹ A⁻¹)) A := by
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hA)
  let u : (Matrix ι ι ℝ)ˣ := hu.unit
  have heq : (fun B : Matrix ι ι ℝ ↦ B⁻¹) = Ring.inverse := funext fun B ↦ by
    by_cases hB : IsUnit B
    · rcases hB with ⟨v, rfl⟩; rw [Ring.inverse_unit]
      exact Matrix.inv_eq_right_inv (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    · rw [Ring.inverse_non_unit _ hB]; simp [Matrix.inv_def, show B.det = 0 from
        by_contra fun h ↦ hB ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr h))]
  have hinv : (↑u⁻¹ : Matrix ι ι ℝ) = A⁻¹ := (Matrix.inv_eq_right_inv
    (by rw [← hu.unit_spec, ← Units.val_mul, mul_inv_cancel, Units.val_one])).symm
  have hd := hasFDerivAt_ringInverse (𝕜 := ℝ) u; rw [hu.unit_spec, hinv] at hd; rwa [heq]
private lemma hasFDerivAt_comp_matrix_mul_left {F : Matrix ι ι ℝ → ℝ}
    {F' F'' : Matrix ι ι ℝ →L[ℝ] ℝ} (M L : Matrix ι ι ℝ) (hF : HasFDerivAt F F' (M * L))
    (hF'' : ∀ H, F'' H = F' (M * H)) : HasFDerivAt (fun N : Matrix ι ι ℝ ↦ F (M * N)) F'' L := by
  classical
  let : TopologicalSpace (Matrix ι ι ℝ) := (Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι)
    (α := ℝ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  exact (hF.comp L (⟨LinearMap.mul ℝ (Matrix ι ι ℝ) M, continuous_const.matrix_mul
    continuous_id⟩ : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ).hasFDerivAt).congr_fderiv
    (by ext H; exact (hF'' H).symm)
private lemma fderiv_comp_matrix_mul_left {F : Matrix ι ι ℝ → ℝ} (M L H : Matrix ι ι ℝ)
    (hF : DifferentiableAt ℝ F (M * L)) :
    fderiv ℝ (fun N ↦ F (M * N)) L H = fderiv ℝ F (M * L) (M * H) := by
  classical
  let : TopologicalSpace (Matrix ι ι ℝ) := (Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι)
    (α := ℝ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let φ : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    ⟨LinearMap.mul ℝ (Matrix ι ι ℝ) M, continuous_const.matrix_mul continuous_id⟩
  have h1 : HasFDerivAt (F ∘ φ) ((fderiv ℝ F (M * L)).comp φ) L :=
    hF.hasFDerivAt.comp L φ.hasFDerivAt
  change fderiv ℝ (F ∘ φ) L H = _; rw [h1.fderiv]; rfl
private lemma hasDerivAt_matrix_mul_left (M : Matrix ι ι ℝ) {L : ℝ → Matrix ι ι ℝ}
    {L' : Matrix ι ι ℝ} {t : ℝ} (hL : HasDerivAt L L' t) :
    HasDerivAt (fun s ↦ M * L s) (M * L') t := by
  classical
  let : TopologicalSpace (Matrix ι ι ℝ) := (Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι)
    (α := ℝ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  exact (⟨LinearMap.mul ℝ (Matrix ι ι ℝ) M, continuous_const.matrix_mul continuous_id⟩ :
    Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ).hasFDerivAt.comp_hasDerivAt t hL
private lemma hasFDerivAt_kernelSmooth_L_unit [DecidableEq ι] {κ f : EuclideanSpace ℝ ι → ℝ}
    (hκ_cd : ContDiff ℝ 1 κ) (hκ_tail : ∃ C > 0, ∃ a > 0, ∀ v,
      |κ v| ≤ C * Real.exp (-a * ‖v‖ ^ 2) ∧ ‖∇ κ v‖ ≤ C * Real.exp (-a * ‖v‖ ^ 2))
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) :
    HasFDerivAt (fun A : Matrix ι ι ℝ ↦ kernelSmooth κ f A 0)
      ({ toFun := fun H ↦ -∑ i : ι, ∑ j : ι,
           H i j * ∫ v, (∇ κ v i * v j + (if i = j then (1 : ℝ) else 0) * κ v) * f v
         map_add' := fun _ _ ↦ by simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib,
           neg_add]
         map_smul' := fun _ _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
           Finset.mul_sum, mul_neg, mul_assoc]
         cont := by fun_prop } : Matrix ι ι ℝ →L[ℝ] ℝ) 1 := by
  let : TopologicalSpace (Matrix ι ι ℝ) := (Matrix.linftyOpNormedAddCommGroup (m := ι) (n := ι)
    (α := ℝ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  rcases hκ_tail with ⟨Cκ, hCκ, a, ha, hκ_bd⟩
  rw [hasSubquadraticExpGrowth_iff] at hf_growth; rcases hf_growth with ⟨Cf, hCf, hf_bd⟩
  let toE := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  let toD := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
  let ev (u : EuclideanSpace ℝ ι) : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ]
      EuclideanSpace ℝ ι := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) u
  let trCLM : Matrix ι ι ℝ →L[ℝ] ℝ := ⟨Matrix.traceLinearMap ι ℝ ℝ, continuous_id.matrix_trace⟩
  let detCLM : Matrix ι ι ℝ → Matrix ι ι ℝ →L[ℝ] ℝ :=
    fun A ↦ (-A.det⁻¹) • trCLM.comp (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) A⁻¹)
  let toEuclCLM : Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    ⟨toE.toAlgEquiv.toLinearMap, Matrix.continuous_toEuclideanCLM⟩
  let invCLM : Matrix ι ι ℝ → Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    fun A ↦ toEuclCLM.comp (-(ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ) A⁻¹ A⁻¹))
  have hinv_contAt : ContinuousAt (fun A : Matrix ι ι ℝ ↦ A⁻¹) 1 :=
    (hasFDerivAt_matrix_inv (by simp : (1 : Matrix ι ι ℝ).det ≠ 0)).continuousAt
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.nhds_basis_ball.mem_iff.mp (((((
    Matrix.differentiable_det.continuous.continuousAt.eventually (lt_mem_nhds
      (by rw [Matrix.det_one]; norm_num : (1 / 2 : ℝ) < (1 : Matrix ι ι ℝ).det))).and
    (Matrix.continuous_toEuclideanCLM.norm.continuousAt.eventually (gt_mem_nhds
      (show ‖toE (1 : Matrix ι ι ℝ)‖ < 3 / 2 by
        rw [map_one]; exact lt_of_le_of_lt ContinuousLinearMap.norm_id_le (by norm_num))))).and
    (((Matrix.differentiable_det.continuous.continuousAt.inv₀ (by simp)).neg.smul
      (continuousAt_const.clm_comp ((ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ)
        ).continuous.continuousAt.comp hinv_contAt))).norm.eventually
        (gt_mem_nhds (lt_add_one ‖detCLM 1‖)))).and ((continuousAt_const.clm_comp
    ((((ContinuousLinearMap.mulLeftRight ℝ (Matrix ι ι ℝ)).continuous.continuousAt.comp
      hinv_contAt).clm_apply hinv_contAt).neg)).norm.eventually
        (gt_mem_nhds (lt_add_one ‖invCLM 1‖)))))
  let C₁ : ℝ := ‖detCLM 1‖ + 1; let C₂ : ℝ := ‖invCLM 1‖ + 1
  let F : Matrix ι ι ℝ → EuclideanSpace ℝ ι → ℝ := fun A u ↦ (A.det)⁻¹ * κ (toE A⁻¹ u) * f u
  let F' : Matrix ι ι ℝ → EuclideanSpace ℝ ι → (Matrix ι ι ℝ →L[ℝ] ℝ) := fun A u ↦
    (f u * κ (toE A⁻¹ u)) • detCLM A +
      (f u * (A.det)⁻¹) • ((toD (∇ κ (toE A⁻¹ u))).comp ((ev u).comp (invCLM A)))
  let M : ℝ := (C₁ + 2 * C₂) * Cκ * Cf * Real.exp (9 * (1 + Cf) ^ 2 / (8 * a))
  let bound : EuclideanSpace ℝ ι → ℝ := fun u ↦ M * Real.exp (-(2 * a / 9) * ‖u‖ ^ 2)
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_quad_volume (by positivity)).const_mul M
  have hF_deriv : ∀ u, ∀ A ∈ Metric.ball (1 : Matrix ι ι ℝ) r,
      HasFDerivAt (fun B ↦ F B u) (F' A u) A := fun u A hA ↦ by
    have hdet_ne : A.det ≠ 0 := (lt_trans (by norm_num) (hr_ball hA).1.1.1).ne'
    have hd_det : HasFDerivAt (fun B : Matrix ι ι ℝ ↦ (B.det)⁻¹) (detCLM A) A :=
      ((hasFDerivAt_inv hdet_ne).comp A (Matrix.hasFDerivAt_det
        (isUnit_iff_ne_zero.mpr hdet_ne))).congr_fderiv (ContinuousLinearMap.ext fun H ↦ by
          simp only [detCLM, trCLM, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.toSpanSingleton_apply, smul_apply, smul_eq_mul]
          change A.det * (A⁻¹ * H).trace * -(A.det ^ 2)⁻¹ = (-A.det⁻¹) * (A⁻¹ * H).trace
          field_simp [hdet_ne])
    have hd_inv_u : HasFDerivAt (fun B : Matrix ι ι ℝ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) B⁻¹ u)
        ((ev u).comp (invCLM A)) A := ((ev u).hasFDerivAt.comp A (toEuclCLM.hasFDerivAt.comp A
          (hasFDerivAt_matrix_inv hdet_ne))).congr_fderiv (by ext; rfl)
    exact ((hd_det.mul ((hasGradientAt_iff_hasFDerivAt.mp (hκ_cd.contDiffAt.differentiableAt
      one_ne_zero).hasGradientAt).comp A hd_inv_u)).mul_const (f u)).congr_fderiv (by
        ext H; simp only [F', toE, toD, Function.comp_apply, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, smul_eq_mul]; ring)
  have hdom : ∀ u, ∀ A ∈ Metric.ball (1 : Matrix ι ι ℝ) r, ‖F' A u‖ ≤ bound u := fun u A hA ↦ by
    obtain ⟨⟨⟨hdet_lo, hopA⟩, hC1⟩, hC2⟩ := hr_ball hA
    have hdet_pos : 0 < A.det := lt_trans (by norm_num) hdet_lo
    have hdet_inv : |(A.det)⁻¹| ≤ 2 := by
      rw [abs_of_pos (inv_pos.mpr hdet_pos), inv_le_comm₀ hdet_pos zero_lt_two]; linarith
    let w := toE A⁻¹ u
    have hw_sq : -a * ‖w‖ ^ 2 ≤ -(4 * a / 9) * ‖u‖ ^ 2 + 0 := by
      have hu_le : ‖u‖ ≤ (3 / 2 : ℝ) * ‖w‖ := by
        rw [← Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet_pos.ne' u]
        exact (ContinuousLinearMap.le_opNorm _ w).trans
          (mul_le_mul_of_nonneg_right hopA.le (norm_nonneg w))
      nlinarith [sq_le_sq' (by linarith [norm_nonneg u, norm_nonneg w]) hu_le]
    have hterm1 : ‖(f u * κ w) • detCLM A‖ ≤ C₁ * Cκ * Real.exp (-a * ‖w‖ ^ 2) * |f u| := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]; exact (mul_le_mul (mul_le_mul_of_nonneg_left
        (hκ_bd w).1 (abs_nonneg _)) hC1.le (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hcomp_le : ‖(toD (∇ κ w)).comp ((ev u).comp (invCLM A))‖ ≤ ‖∇ κ w‖ * (‖u‖ * C₂) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        rw [LinearIsometryEquiv.norm_map]; exact mul_le_mul_of_nonneg_left
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
            (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun T ↦ by
              simpa [ev, mul_comm] using T.le_opNorm u)
            hC2.le (norm_nonneg _) (norm_nonneg u))) (norm_nonneg _))
    have hterm2 : ‖(f u * (A.det)⁻¹) • ((toD (∇ κ w)).comp ((ev u).comp (invCLM A)))‖ ≤
        2 * C₂ * Cκ * ‖u‖ * Real.exp (-a * ‖w‖ ^ 2) * |f u| := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]; exact (mul_le_mul (mul_le_mul_of_nonneg_left
        hdet_inv (abs_nonneg _)) (hcomp_le.trans (mul_le_mul_of_nonneg_right (hκ_bd w).2
          (by positivity))) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hsum_le : ‖F' A u‖ ≤ (C₁ + 2 * C₂) * Cκ *
        (Real.exp (1 * ‖u‖) * Real.exp (-a * ‖w‖ ^ 2) * |f u|) := by
      have h12 := (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      have ha1 := mul_le_mul_of_nonneg_left (Real.one_le_exp (norm_nonneg u))
        (by positivity : 0 ≤ C₁ * Cκ * Real.exp (-a * ‖w‖ ^ 2) * |f u|)
      have ha2 := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ‖u‖] :
        ‖u‖ ≤ Real.exp ‖u‖) (by positivity : 0 ≤ 2 * C₂ * Cκ * Real.exp (-a * ‖w‖ ^ 2) * |f u|)
      rw [one_mul]; linarith
    exact hsum_le.trans ((mul_le_mul_of_nonneg_left (exp_neg_quad_dom_bound hCf hf_bd ha (K := 1)
      (A := 0) u w hw_sq) (by positivity)).trans_eq (by simp [bound, M, mul_assoc]))
  have hF'1_meas : AEStronglyMeasurable (F' 1) volume := by
    have hG_cont : Continuous (fun u ↦ κ u • detCLM 1 +
        (toD (∇ κ u)).comp ((ev u).comp (invCLM 1))) := (hκ_cd.continuous.smul
      continuous_const).add ((toD.continuous.comp (continuous_grad_of_contDiff_one hκ_cd)).clm_comp
        ((ContinuousLinearMap.flip (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι →L[ℝ]
          EuclideanSpace ℝ ι))).continuous.clm_comp continuous_const))
    rw [show F' 1 = fun u ↦ f u • (κ u • detCLM 1 + (toD (∇ κ u)).comp ((ev u).comp (invCLM 1)))
      by ext u H; simp [F', toE, inv_one, Matrix.det_one, smul_add, smul_smul, mul_comm]]
    exact hf_meas.aestronglyMeasurable.smul hG_cont.aestronglyMeasurable
  have hF1_int : Integrable (F 1) volume := by
    simpa [F, toE] using integrable_exp_neg_quad_mul_f (K := 0)
      hκ_cd.continuous.aestronglyMeasurable hf_meas hCκ.le ha hCf hf_bd
      (fun u ↦ by simpa using (hκ_bd u).1)
  have hIntDeriv := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds (1 : Matrix ι ι ℝ) hr_pos) (Filter.Eventually.of_forall fun A ↦
      (((hκ_cd.continuous.comp (toE A⁻¹).continuous).measurable.const_mul _).mul
        hf_meas).aestronglyMeasurable) hF1_int hF'1_meas (Filter.Eventually.of_forall hdom)
    hbound_int (Filter.Eventually.of_forall hF_deriv)
  have heq_loc : (fun A : Matrix ι ι ℝ ↦ kernelSmooth κ f A 0) =ᶠ[𝓝 1] fun A ↦ ∫ u, F A u :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 1 hr_pos) fun A hA ↦ by
      have hp : 0 < A.det := lt_trans (by norm_num) (hr_ball hA).1.1.1; dsimp only
      rw [kernelSmooth_eq_integral_det_inv κ f hp.ne' 0, abs_of_pos hp, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [F, toE, mul_assoc])
  have hF'1_int : Integrable (F' 1) volume := hbound_int.mono' hF'1_meas
    (Filter.Eventually.of_forall fun u ↦ hdom u 1 (Metric.mem_ball_self hr_pos))
  have hpoint : ∀ H u, (ContinuousLinearMap.apply ℝ ℝ H) (F' 1 u) = -∑ i : ι, ∑ j : ι,
      H i j * ((∇ κ u i * u j + (if i = j then (1 : ℝ) else 0) * κ u) * f u) := fun H u ↦ by
    have htr : H.trace = ∑ i : ι, ∑ j : ι, H i j * (if i = j then (1 : ℝ) else 0) := by
      simp [Matrix.trace, Matrix.diag]
    have hinner : ⟪∇ κ u, toE H u⟫_ℝ = ∑ i : ι, ∑ j : ι, H i j * (∇ κ u i * u j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, toE, Matrix.toEuclideanCLM_apply_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h_tr1 : trCLM (ContinuousLinearMap.mul ℝ (Matrix ι ι ℝ) 1 H) = H.trace :=
      congrArg Matrix.trace (one_mul H)
    have h_toEucl : (toEuclCLM (-H)) u = -(toE H u) := by change (toE (-H)) u = _; simp [toE]
    simp only [F', detCLM, invCLM, inv_one, Matrix.det_one, one_mul, mul_one, map_one,
      ContinuousLinearMap.apply_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.mulLeftRight_apply, toD, ev,
      InnerProductSpace.toDual_apply_apply, smul_eq_mul, h_tr1, h_toEucl, inner_neg_right,
      one_apply_eq_self, htr, hinner, neg_one_mul, mul_neg]
    rw [← neg_add]; congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_ij : ∀ i j : ι, Integrable (fun u : EuclideanSpace ℝ ι ↦
      (∇ κ u i * u j + (if i = j then (1 : ℝ) else 0) * κ u) * f u) volume := fun i j ↦
    (((ContinuousLinearMap.apply ℝ ℝ (Matrix.single i j (1 : ℝ))).integrable_comp
      hF'1_int).neg).congr (Filter.Eventually.of_forall fun u ↦ by
        dsimp only [Pi.neg_apply]; rw [hpoint (Matrix.single i j (1 : ℝ)) u, neg_neg]
        simpa only [Matrix.of_apply, mul_comm (Matrix.single i j (1 : ℝ) _ _)] using
          sum_mul_single_eq (M₀ := Matrix.of fun r s ↦
            (∇ κ u r * u s + (if r = s then (1 : ℝ) else 0) * κ u) * f u) i j)
  refine (hIntDeriv.congr_of_eventuallyEq heq_loc).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  have hi : ∀ i j, Integrable (fun u ↦ H i j * ((∇ κ u i * u j +
      (if i = j then (1 : ℝ) else 0) * κ u) * f u)) volume := fun i j ↦ (hint_ij i j).const_mul _
  change (ContinuousLinearMap.apply ℝ ℝ H) (∫ u, F' 1 u) = _
  rw [← (ContinuousLinearMap.apply ℝ ℝ H).integral_comp_comm hF'1_int, show (fun u ↦
      (ContinuousLinearMap.apply ℝ ℝ H) (F' 1 u)) = fun u ↦ -∑ i : ι, ∑ j : ι, H i j *
      ((∇ κ u i * u j + (if i = j then (1 : ℝ) else 0) * κ u) * f u) from funext (hpoint H),
    integral_neg, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦
    hi i j).trans (Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _))

end MatrixFDerivHelpers

/-- Fréchet derivative of `M ↦ kernelSmooth κ f M x` at invertible `L`
(`supplimentary_material.tex:16`). -/
theorem hasFDerivAt_kernelSmooth_L [DecidableEq ι] {κ f : EuclideanSpace ℝ ι → ℝ}
    (hκ_cd : ContDiff ℝ 1 κ) (hκ_tail : ∃ C > 0, ∃ a > 0, ∀ v, |κ v| ≤ C * Real.exp (-a *
      ‖v‖ ^ 2) ∧ ‖∇ κ v‖ ≤ C * Real.exp (-a * ‖v‖ ^ 2)) (hf_meas : Measurable f)
    (hf_growth : HasSubquadraticExpGrowth f) {L : Matrix ι ι ℝ} (hL : L.det ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun M : Matrix ι ι ℝ ↦ kernelSmooth κ f M x)
      ({ toFun := fun H ↦ ∑ i : ι, ∑ j : ι,
           (L⁻¹ᵀ * Matrix.of fun k l ↦
             -∫ v, (∇ κ v k * v l + (if k = l then (1 : ℝ) else 0) * κ v) *
               f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x)) i j * H i j
         map_add' := fun _ _ ↦ by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
         map_smul' := fun _ _ ↦ by
           simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
           exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
         cont := by fun_prop } : Matrix ι ι ℝ →L[ℝ] ℝ) L := by
  let toE := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)
  let g : EuclideanSpace ℝ ι → ℝ := fun w ↦ f (toE L w + x)
  have hunit := hasFDerivAt_kernelSmooth_L_unit hκ_cd hκ_tail
    (measurable_comp_toEuclideanCLM_add hf_meas L x) (hf_growth.comp_affine (toE L) x)
  have hinvL : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.mpr hL)
  have hre : ∀ M v, toE L (toE (L⁻¹ * M) v) = toE M v := fun M v ↦ by
    dsimp only [toE]; rw [map_mul, mul_apply_eq_comp,
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hL]
  rw [show (fun M : Matrix ι ι ℝ ↦ kernelSmooth κ f M x) = fun M ↦ kernelSmooth κ g (L⁻¹ * M) 0
    from funext fun M ↦ by
      simp only [kernelSmooth_apply, g, add_zero]
      exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by dsimp only; rw [hre M v])]
  refine hasFDerivAt_comp_matrix_mul_left L⁻¹ L (hinvL.symm ▸ hunit) fun H ↦ ?_
  dsimp only; let I : ι → ι → ℝ :=
    fun k l ↦ ∫ v, (∇ κ v k * v l + (if k = l then (1 : ℝ) else 0) * κ v) * g v
  change ∑ i, ∑ j, (L⁻¹ᵀ * Matrix.of fun k l ↦ -I k l) i j * H i j =
    -∑ k, ∑ j, (L⁻¹ * H) k j * I k j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, mul_neg,
    neg_mul, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (Finset.sum_comm.trans ((Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_comm).trans (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring))))

omit [Fintype ι] in
private lemma matrixGrad_eq_of_hasFDerivAt [DecidableEq ι] {F : Matrix ι ι ℝ → ℝ}
    {M₀ L : Matrix ι ι ℝ} {D : Matrix ι ι ℝ →L[ℝ] ℝ} (hd : HasFDerivAt F D L)
    (hD : ∀ i j, D (Matrix.single i j (1 : ℝ)) = M₀ i j) : matrixGrad F L = M₀ := by
  ext i j; rw [matrixGrad_apply, hd.fderiv, hD]

/-- General-kernel matrix gradient identity (`eq: partial_L` / `supplimentary_material.tex:16`):
`∂_L h_κ(L, x) = (L⁻¹)ᵀ M` with `M_{kj} = -∫ ((∇ κ v)_k v_j + δ_{kj} κ(v)) f(L v + x) dv`. -/
theorem anisotropicSmoothGradL_eq_ibp [DecidableEq ι] {κ f : EuclideanSpace ℝ ι → ℝ}
    (hκ_cd : ContDiff ℝ 1 κ) (hκ_tail : ∃ C > 0, ∃ a > 0, ∀ v, |κ v| ≤ C * Real.exp (-a *
      ‖v‖ ^ 2) ∧ ‖∇ κ v‖ ≤ C * Real.exp (-a * ‖v‖ ^ 2)) (hf_meas : Measurable f)
    (hf_growth : HasSubquadraticExpGrowth f) {L : Matrix ι ι ℝ} (hL : L.det ≠ 0)
    (x : EuclideanSpace ℝ ι) :
    anisotropicSmoothGradL κ f L x = L⁻¹ᵀ * Matrix.of fun k j ↦
      -∫ v, (∇ κ v k * v j + (if k = j then (1 : ℝ) else 0) * κ v) *
        f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) := by
  rw [anisotropicSmoothGradL_apply]; exact matrixGrad_eq_of_hasFDerivAt
    (hasFDerivAt_kernelSmooth_L hκ_cd hκ_tail hf_meas hf_growth hL x) sum_mul_single_eq

/-- Gaussian specialization of `hasGradientAt_kernelSmooth_x` (`main.tex:267`). -/
theorem hasGradientAt_anisotropicSmooth_x [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) {L : Matrix ι ι ℝ}
    (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y ↦ anisotropicSmooth f L y) (Matrix.toEuclideanCLM (𝕜 := ℝ) L⁻¹ᵀ
      (∫ v, f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) • v
        ∂stdGaussian (EuclideanSpace ℝ ι))) x := by
  have h := hasGradientAt_kernelSmooth_x (contDiff_stdGaussianDensity.of_le
    (WithTop.coe_le_coe.mpr le_top)) stdGaussianDensity_gaussian_tail hf_meas hf_growth hL x
  simp only [anisotropicSmooth_def] at h ⊢; convert h using 1
  rw [integral_stdGaussian_eq_volume_integral, ← map_neg, ← integral_neg]
  exact congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
    simp [gradient_stdGaussianDensity, smul_smul, mul_comm]))

/-- Gaussian DAS spatial gradient formula (`main.tex:267`). -/
theorem anisotropicSmoothGradX_eq_gaussian [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) {L : Matrix ι ι ℝ}
    (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι) :
    anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ ι)) f L x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) L⁻¹ᵀ
        (∫ v, f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) • v
          ∂stdGaussian (EuclideanSpace ℝ ι)) := by
  rw [anisotropicSmoothGradX_apply]; simpa only [anisotropicSmooth_def] using
    (hasGradientAt_anisotropicSmooth_x hf_meas hf_growth hL x).gradient

/-- Fréchet derivative of `M ↦ anisotropicSmooth f M x` at invertible `L` (`main.tex:264`). -/
theorem hasFDerivAt_anisotropicSmooth_L [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) {L : Matrix ι ι ℝ}
    (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun M : Matrix ι ι ℝ ↦ anisotropicSmooth f M x)
      ({ toFun := fun H ↦ ∑ i : ι, ∑ j : ι,
           (L⁻¹ᵀ * Matrix.of fun k l ↦
             ∫ v, (v k * v l - if k = l then (1 : ℝ) else 0) *
               f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x)
               ∂stdGaussian (EuclideanSpace ℝ ι)) i j * H i j
         map_add' := fun _ _ ↦ by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
         map_smul' := fun _ _ ↦ by
           simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
           exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
         cont := by fun_prop } : Matrix ι ι ℝ →L[ℝ] ℝ) L := by
  have h := hasFDerivAt_kernelSmooth_L (contDiff_stdGaussianDensity.of_le
    (WithTop.coe_le_coe.mpr le_top)) stdGaussianDensity_gaussian_tail hf_meas hf_growth hL x
  simp only [anisotropicSmooth_def]
  have hmat : (Matrix.of fun k l : ι ↦ -∫ v,
        (∇ (stdGaussianDensity (EuclideanSpace ℝ ι)) v k * v l +
        (if k = l then (1 : ℝ) else 0) * stdGaussianDensity (EuclideanSpace ℝ ι) v) *
        f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x)) = Matrix.of fun k l : ι ↦ ∫ v,
        (v k * v l - if k = l then (1 : ℝ) else 0) * f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
    ext k l; simp only [Matrix.of_apply, integral_stdGaussian_eq_volume_integral, smul_eq_mul,
      ← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
      simp only [gradient_stdGaussianDensity, PiLp.smul_apply, smul_eq_mul]; ring)
  exact h.congr_fderiv (ContinuousLinearMap.ext fun H ↦
    congrArg (fun M ↦ ∑ i : ι, ∑ j : ι, (L⁻¹ᵀ * M) i j * H i j) hmat)

/-- Differentiability of `M ↦ anisotropicSmooth f M x` at invertible `L` (`main.tex:264`). -/
theorem differentiableAt_anisotropicSmooth_L [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) {L : Matrix ι ι ℝ}
    (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι) :
    DifferentiableAt ℝ (fun M : Matrix ι ι ℝ ↦ anisotropicSmooth f M x) L :=
  (hasFDerivAt_anisotropicSmooth_L hf_meas hf_growth hL x).differentiableAt

/-- Gaussian DAS matrix gradient formula (`main.tex:264`):
`∂_L h(L, x) = (L⁻¹)ᵀ ∫ (v vᵀ - I) f(L v + x) dN(0, I)`. -/
theorem anisotropicSmoothGradL_eq_gaussian [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf_meas : Measurable f) (hf_growth : HasSubquadraticExpGrowth f) {L : Matrix ι ι ℝ}
    (hL : L.det ≠ 0) (x : EuclideanSpace ℝ ι) :
    anisotropicSmoothGradL (stdGaussianDensity (EuclideanSpace ℝ ι)) f L x =
      L⁻¹ᵀ * Matrix.of fun i j ↦
        ∫ v, (v i * v j - if i = j then (1 : ℝ) else 0) *
          f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  have h := hasFDerivAt_anisotropicSmooth_L hf_meas hf_growth hL x
  rw [anisotropicSmoothGradL_apply]
  simpa only [anisotropicSmooth_def] using matrixGrad_eq_of_hasFDerivAt h sum_mul_single_eq

/-- Unbiasedness of the corrected DAS matrix gradient Monte Carlo estimator (`eq: est_L`,
corrected to `(v vᵀ - I) f̂(L v + x, ζ)`). -/
theorem anisotropicSmoothGradL_eq_estimator [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : EuclideanSpace ℝ ι → ℝ}
    {noise : Ω → EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_growth : HasSubquadraticExpGrowth f) {L : Matrix ι ι ℝ} (hL : L.det ≠ 0)
    (x : EuclideanSpace ℝ ι) (hnoise_zero : ∀ y, ∫ ζ, noise ζ y ∂P = 0)
    (hnoise_int : ∀ i j : ι, Integrable (fun p : EuclideanSpace ℝ ι × Ω ↦ (p.1 i * p.1 j -
      if i = j then (1 : ℝ) else 0) * noise p.2 (Matrix.toEuclideanCLM (𝕜 := ℝ) L p.1 + x))
      ((stdGaussian (EuclideanSpace ℝ ι)).prod P)) :
    L⁻¹ᵀ * Matrix.of (fun i j ↦ ∫ p : EuclideanSpace ℝ ι × Ω, (p.1 i * p.1 j -
        if i = j then (1 : ℝ) else 0) * noisyEval f noise (Matrix.toEuclideanCLM (𝕜 := ℝ) L
        p.1 + x) p.2 ∂((stdGaussian (EuclideanSpace ℝ ι)).prod P)) =
      anisotropicSmoothGradL (stdGaussianDensity (EuclideanSpace ℝ ι)) f L x := by
  rw [anisotropicSmoothGradL_eq_gaussian hf_meas hf_growth hL x]; congr 1; ext i j
  simp only [Matrix.of_apply, noisyEval_apply, mul_add]
  have hm : AEStronglyMeasurable (fun v ↦ f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x)) volume :=
    (measurable_comp_toEuclideanCLM_add hf_meas L x).aestronglyMeasurable
  have hg := hf_growth.comp_affine (Matrix.toEuclideanCLM (𝕜 := ℝ) L) x
  have hv_int : Integrable (fun v : EuclideanSpace ℝ ι ↦ (v i * v j -
      if i = j then (1 : ℝ) else 0) * f (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    convert (hg.integrable_coord_mul_coord_stdGaussian hm i j).sub
      ((hg.integrable_stdGaussian hm).const_mul (if i = j then (1 : ℝ) else 0)) using 2 with v
    simp [sub_mul, ite_mul]
  rw [integral_add (hv_int.comp_fst P) (hnoise_int i j), integral_prod _ (hnoise_int i j),
    integral_prod _ (hv_int.comp_fst P), (show ∫ v, ∫ ζ, (v i * v j - if i = j then (1 : ℝ)
      else 0) * noise ζ (Matrix.toEuclideanCLM (𝕜 := ℝ) L v + x) ∂P ∂stdGaussian _ = 0 by
      simp [integral_const_mul, hnoise_zero]), add_zero]; simp [integral_const]

/-- Unbiasedness of the DAS spatial gradient Monte Carlo estimator (`eq: est_x`). -/
theorem anisotropicSmoothGradX_eq_estimator [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : EuclideanSpace ℝ ι → ℝ}
    {noise : Ω → EuclideanSpace ℝ ι → ℝ} (hf_meas : Measurable f)
    (hf_growth : HasSubquadraticExpGrowth f) {L : Matrix ι ι ℝ} (hL : L.det ≠ 0)
    (x : EuclideanSpace ℝ ι) (hnoise_zero : ∀ y, ∫ ζ, noise ζ y ∂P = 0)
    (hnoise_int : Integrable (fun p : EuclideanSpace ℝ ι × Ω ↦ noise p.2
      (Matrix.toEuclideanCLM (𝕜 := ℝ) L p.1 + x) • p.1)
      ((stdGaussian (EuclideanSpace ℝ ι)).prod P)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) L⁻¹ᵀ (∫ p : EuclideanSpace ℝ ι × Ω, noisyEval f noise
      (Matrix.toEuclideanCLM (𝕜 := ℝ) L p.1 + x) p.2 • p.1 ∂((stdGaussian
      (EuclideanSpace ℝ ι)).prod P)) =
      anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ ι)) f L x := by
  rw [anisotropicSmoothGradX_eq_gaussian hf_meas hf_growth hL x]; congr 1
  have hv_int := (hf_growth.comp_affine (Matrix.toEuclideanCLM (𝕜 := ℝ) L)
    x).integrable_smul_id_stdGaussian
      (measurable_comp_toEuclideanCLM_add hf_meas L x).aestronglyMeasurable
  simp only [noisyEval_apply, add_smul]
  rw [integral_add (hv_int.comp_fst P) hnoise_int, integral_prod _ hnoise_int,
    integral_prod _ (hv_int.comp_fst P), (show ∫ v, ∫ ζ, noise ζ (Matrix.toEuclideanCLM (𝕜 := ℝ)
      L v + x) • v ∂P ∂stdGaussian _ = 0 by simp [integral_smul_const, hnoise_zero]), add_zero]
  simp [integral_const]

end DASDerivatives

/-! ### 4. Scale Symmetry of the DAS Dynamics (Appendix A.2) -/
section ScaleSymmetry
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear-reparameterization equivariance `h_{f ∘ M}(L, x) = h_f(M L, M x)`. -/
theorem kernelSmooth_comp_linear (κ f : EuclideanSpace ℝ ι → ℝ) (M L : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    kernelSmooth κ (fun y ↦ f (Matrix.toEuclideanCLM (𝕜 := ℝ) M y)) L x =
      kernelSmooth κ f (M * L) (Matrix.toEuclideanCLM (𝕜 := ℝ) M x) := by
  simp only [kernelSmooth_apply]; exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
    dsimp only; rw [(Matrix.toEuclideanCLM (𝕜 := ℝ) M).map_add, map_mul, mul_apply_eq_comp])

/-- Matrix-gradient chain rule under `f_M(y) = f(M y)` (`supplimentary_material.tex:32-36`). -/
theorem anisotropicSmoothGradL_comp_linear (κ f : EuclideanSpace ℝ ι → ℝ) (M L : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (hdiff : DifferentiableAt ℝ (fun N : Matrix ι ι ℝ ↦ kernelSmooth κ f
      N (Matrix.toEuclideanCLM (𝕜 := ℝ) M x)) (M * L)) :
    anisotropicSmoothGradL κ (fun y ↦ f (Matrix.toEuclideanCLM (𝕜 := ℝ) M y)) L x =
      Mᵀ * anisotropicSmoothGradL κ f (M * L) (Matrix.toEuclideanCLM (𝕜 := ℝ) M x) := by
  have hfn : (fun N ↦ kernelSmooth κ (fun y ↦ f (Matrix.toEuclideanCLM (𝕜 := ℝ) M y)) N x) =
      fun N ↦ kernelSmooth κ f (M * N) (Matrix.toEuclideanCLM (𝕜 := ℝ) M x) :=
    funext fun N ↦ kernelSmooth_comp_linear κ f M N x
  have hmul : ∀ i j : ι,
      M * Matrix.single i j (1 : ℝ) = ∑ k : ι, M k i • Matrix.single k j (1 : ℝ) := fun i j ↦ by
    ext r s; rw [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_eq_single i (fun k _ hki ↦ by
      simp [Matrix.single, hki.symm]) (by simp), Finset.sum_eq_single r (fun k _ hkr ↦ by
      simp [Matrix.single, hkr]) (by simp)]
    by_cases hs : s = j <;> simp [Matrix.single, hs]
  ext i j; rw [anisotropicSmoothGradL_apply, matrixGrad_apply, hfn,
    fderiv_comp_matrix_mul_left M L (Matrix.single i j (1 : ℝ)) hdiff, hmul i j, map_sum]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, anisotropicSmoothGradL_apply,
    matrixGrad_apply, map_smul, smul_eq_mul]

/-- Spatial-gradient chain rule under `f_M(y) = f(M y)` (`supplimentary_material.tex:32-36`). -/
theorem anisotropicSmoothGradX_comp_linear (κ f : EuclideanSpace ℝ ι → ℝ) (M L : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (hdiff : DifferentiableAt ℝ (fun y ↦ kernelSmooth κ f (M * L) y)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M x)) :
    anisotropicSmoothGradX κ (fun y ↦ f (Matrix.toEuclideanCLM (𝕜 := ℝ) M y)) L x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) Mᵀ
        (anisotropicSmoothGradX κ f (M * L) (Matrix.toEuclideanCLM (𝕜 := ℝ) M x)) := by
  rw [anisotropicSmoothGradX_apply]; refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, (show (fun y ↦ kernelSmooth κ (fun z ↦
      f (Matrix.toEuclideanCLM (𝕜 := ℝ) M z)) L y) = (fun y ↦ kernelSmooth κ f (M * L) y) ∘
      Matrix.toEuclideanCLM (𝕜 := ℝ) M from funext fun y ↦ kernelSmooth_comp_linear κ f M L y)]
  refine ((hasGradientAt_iff_hasFDerivAt.mp (anisotropicSmoothGradX_apply κ f (M * L)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M x) ▸ hdiff.hasGradientAt)).comp x
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    have hadj := ContinuousLinearMap.adjoint_inner_left (Matrix.toEuclideanCLM (𝕜 := ℝ) M) w
      (anisotropicSmoothGradX κ f (M * L) (Matrix.toEuclideanCLM (𝕜 := ℝ) M x))
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
    exact hadj.symm)

/-- Equivariance of `dasDriftL` under linear reparameterization
(`supplimentary_material.tex:32-36`). -/
theorem dasDriftL_comp_linear (κ f : EuclideanSpace ℝ ι → ℝ) (αL lam : ℝ) (M L : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (hdiff : DifferentiableAt ℝ (fun N : Matrix ι ι ℝ ↦ kernelSmooth κ f
      N (Matrix.toEuclideanCLM (𝕜 := ℝ) M x)) (M * L)) :
    M * dasDriftL κ (fun y ↦ f (Matrix.toEuclideanCLM (𝕜 := ℝ) M y)) αL lam L x =
      dasDriftL κ f αL lam (M * L) (Matrix.toEuclideanCLM (𝕜 := ℝ) M x) := by
  rw [dasDriftL_apply, dasDriftL_apply, anisotropicSmoothGradL_comp_linear κ f M L x hdiff]
  simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Equivariance of `dasDriftX` under linear reparameterization
(`supplimentary_material.tex:32-36`). -/
theorem dasDriftX_comp_linear (κ f : EuclideanSpace ℝ ι → ℝ) (αx : ℝ) (M L : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (hdiff : DifferentiableAt ℝ (fun y ↦ kernelSmooth κ f (M * L) y)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M x)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M (dasDriftX κ (fun y ↦ f (Matrix.toEuclideanCLM (𝕜 := ℝ) M y))
      αx L x) = dasDriftX κ f αx (M * L) (Matrix.toEuclideanCLM (𝕜 := ℝ) M x) := by
  rw [dasDriftX_apply, dasDriftX_apply, anisotropicSmoothGradX_comp_linear κ f M L x hdiff,
    map_smul]; congr 1
  simp only [← mul_apply_eq_comp, ← map_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Exact scale symmetry of the noiseless DAS ODE (`eq: ODE` / `eq: SDE` with zero noise):
`(L_M, x_M)` is a DAS trajectory for `f ∘ M` iff `(M L_M, M x_M)` is one for `f`. -/
theorem isDASTrajectory_comp_linear (κ f : EuclideanSpace ℝ ι → ℝ) (αL αx lam : ℝ)
    {M : Matrix ι ι ℝ} (hM : M.det ≠ 0) (L_M : ℝ → Matrix ι ι ℝ)
    (x_M : ℝ → EuclideanSpace ℝ ι) (S : Set ℝ) (hdiffL : ∀ t ∈ S, DifferentiableAt ℝ
      (fun N : Matrix ι ι ℝ ↦ kernelSmooth κ f N (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x_M t)))
      (M * L_M t)) (hdiffX : ∀ t ∈ S, DifferentiableAt ℝ
      (fun y ↦ kernelSmooth κ f (M * L_M t) y) (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x_M t))) :
    IsDASTrajectory κ (fun y ↦ f (Matrix.toEuclideanCLM (𝕜 := ℝ) M y)) αL αx lam L_M x_M S ↔
      IsDASTrajectory κ f αL αx lam (fun t ↦ M * L_M t)
        (fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M (x_M t)) S := by
  have hMinvM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  have htoMinvM : ∀ y : EuclideanSpace ℝ ι, Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M y) = y := fun y ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, hMinvM, map_one, one_apply_eq_self]
  rw [isDASTrajectory_def, isDASTrajectory_def]; refine ⟨fun h t ht ↦ ⟨?_, ?_⟩, fun h t ht ↦ ?_⟩
  · exact (dasDriftL_comp_linear κ f αL lam M (L_M t) (x_M t) (hdiffL t ht)) ▸
      hasDerivAt_matrix_mul_left M (h t ht).1
  · exact (dasDriftX_comp_linear κ f αx M (L_M t) (x_M t) (hdiffX t ht)) ▸
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M).hasFDerivAt.comp_hasDerivAt t (h t ht).2
  · have h1 := hasDerivAt_matrix_mul_left M⁻¹ (h t ht).1
    rw [← dasDriftL_comp_linear κ f αL lam M (L_M t) (x_M t) (hdiffL t ht)] at h1
    have h2 := (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹).hasFDerivAt.comp_hasDerivAt t (h t ht).2
    rw [← dasDriftX_comp_linear κ f αx M (L_M t) (x_M t) (hdiffX t ht), Function.comp_def,
      (show (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M (x_M s))) = x_M from funext fun s ↦ htoMinvM _),
      htoMinvM] at h2
    exact ⟨by simpa [← Matrix.mul_assoc, hMinvM] using h1, h2⟩

end ScaleSymmetry

/-! ### 5. Window Frobenius Norm Clamping and Modified Rosenbrock Properties -/
section WindowClampAndRosenbrock

private lemma trace_mul_transpose_eq_sum_sq {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) :
    (L * Lᵀ).trace = ∑ i : ι, ∑ j : ι, (L i j) ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- The window Frobenius norm `windowNorm L` is always nonnegative. -/
theorem windowNorm_nonneg {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) : 0 ≤ windowNorm L := by
  rw [windowNorm_apply]; exact Real.sqrt_nonneg _

/-- `windowNorm L > 0` if and only if `L ≠ 0`. -/
theorem windowNorm_pos_iff {ι : Type*} [Fintype ι] (L : Matrix ι ι ℝ) :
    0 < windowNorm L ↔ L ≠ 0 := by
  rw [windowNorm_apply, Real.sqrt_pos, trace_mul_transpose_eq_sum_sq]
  have hnn : ∀ i, 0 ≤ ∑ j, (L i j) ^ 2 := fun i ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  refine ⟨fun hp h0 ↦ by subst h0; simp at hp, fun hne ↦ lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ ↦ hnn i) (Ne.symm fun hz ↦ hne (Matrix.ext fun i j ↦ ?_))⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp hz i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (L i k)).mp hi j (Finset.mem_univ j))

/-- Positive homogeneity of the window Frobenius norm: `windowNorm (c • L) = |c| * windowNorm L`. -/
theorem windowNorm_smul {ι : Type*} [Fintype ι] (c : ℝ) (L : Matrix ι ι ℝ) :
    windowNorm (c • L) = |c| * windowNorm L := by
  rw [windowNorm_apply, windowNorm_apply, trace_mul_transpose_eq_sum_sq,
    trace_mul_transpose_eq_sum_sq, show ∑ i : ι, ∑ j : ι, ((c • L) i j) ^ 2 = c ^ 2 * ∑ i : ι,
      ∑ j : ι, (L i j) ^ 2 by simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum],
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Exact norm-clamping bounds for `clampWindow` (`eq: clamp`, `supplimentary_material.tex:322`). -/
theorem windowNorm_clampWindow_bounds {ι : Type*} [Fintype ι] [Nonempty ι] {wMin wMax : ℝ}
    (hMin : 0 ≤ wMin) (hMinMax : wMin ≤ wMax) {L : Matrix ι ι ℝ} (hL : L ≠ 0) :
    wMin ≤ windowNorm (clampWindow wMin wMax L) / Real.sqrt (Fintype.card ι : ℝ) ∧
      windowNorm (clampWindow wMin wMax L) / Real.sqrt (Fintype.card ι : ℝ) ≤ wMax := by
  have hd : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hL_pos : 0 < windowNorm L := (windowNorm_pos_iff L).mpr hL
  have hscale : ∀ c, 0 ≤ c → windowNorm ((c * Real.sqrt (Fintype.card ι : ℝ) / windowNorm L) •
      L) / Real.sqrt (Fintype.card ι : ℝ) = c := fun c hc ↦ by
    rw [windowNorm_smul, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hL_pos.ne',
      mul_div_cancel_right₀ _ hd.ne']
  rw [clampWindow_apply]; dsimp only; split_ifs with hhi hlo
  · rw [hscale wMax (hMin.trans hMinMax)]; exact ⟨hMinMax, le_rfl⟩
  · rw [hscale wMin hMin]; exact ⟨le_rfl, hMinMax⟩
  · exact ⟨not_lt.mp hlo, not_lt.mp hhi⟩

/-- The `D`-dimensional Rosenbrock function is everywhere nonnegative. -/
theorem rosenbrock_nonneg {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) : 0 ≤ rosenbrock x := by
  rw [rosenbrock_apply]; exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (by positivity) (sq_nonneg _)

/-- The `D`-dimensional Rosenbrock function vanishes at `(1, …, 1)`. -/
theorem rosenbrock_one (D : ℕ) : rosenbrock (WithLp.toLp 2 (fun _ : Fin D ↦ (1 : ℝ))) = 0 := by
  simp [rosenbrock_apply]

/-- For `2 ≤ D`, `(1, …, 1)` is the unique zero (global minimizer) of `rosenbrock`. -/
theorem rosenbrock_eq_zero_iff {D : ℕ} (hD : 2 ≤ D) (x : EuclideanSpace ℝ (Fin D)) :
    rosenbrock x = 0 ↔ x = WithLp.toLp 2 (fun _ : Fin D ↦ (1 : ℝ)) := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact rosenbrock_one D⟩
  rw [rosenbrock_apply] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)).mp h0
  ext k; by_cases hk : k.1 < D - 1
  · have hi := hall ⟨k.1, hk⟩ (Finset.mem_univ _)
    have hsq : (1 - x k) ^ 2 = 0 := by nlinarith [sq_nonneg (x ⟨k.1 + 1, by omega⟩ - x k ^ 2)]
    linarith [sq_eq_zero_iff.mp hsq]
  · have hi := hall ⟨D - 2, by omega⟩ (Finset.mem_univ _)
    have h1 : (1 - x ⟨D - 2, by omega⟩) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x ⟨D - 2 + 1, by omega⟩ - x ⟨D - 2, by omega⟩ ^ 2)]
    have hxp : x ⟨D - 2, by omega⟩ = 1 := by linarith [sq_eq_zero_iff.mp h1]
    have h2 : (x ⟨D - 2 + 1, by omega⟩ - x ⟨D - 2, by omega⟩ ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - x ⟨D - 2, by omega⟩)]
    have hxl := sq_eq_zero_iff.mp h2; rw [hxp] at hxl
    rw [show k = ⟨D - 2 + 1, by omega⟩ from Fin.ext (by dsimp; omega)]; linarith

/-- The modified Rosenbrock fitness (`eq: mod_rosen`) is strictly positive everywhere. -/
theorem modifiedRosenbrock_pos {D : ℕ} (β : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    0 < modifiedRosenbrock β x := by rw [modifiedRosenbrock_apply]; exact Real.exp_pos _

/-- For `0 ≤ β`, the modified Rosenbrock fitness is bounded above by `1`. -/
theorem modifiedRosenbrock_le_one {D : ℕ} {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin D)) :
    modifiedRosenbrock β x ≤ 1 := by
  rw [modifiedRosenbrock_apply]; exact Real.exp_le_one_iff.mpr (by nlinarith [rosenbrock_nonneg x])

/-- The modified Rosenbrock fitness attains `1` at `(1, …, 1)`. -/
theorem modifiedRosenbrock_one (D : ℕ) (β : ℝ) :
    modifiedRosenbrock β (WithLp.toLp 2 (fun _ : Fin D ↦ (1 : ℝ))) = 1 := by
  rw [modifiedRosenbrock_apply, rosenbrock_one, mul_zero, Real.exp_zero]

/-- For `0 < β` and `2 ≤ D`, `(1, …, 1)` is the unique global maximizer of
`modifiedRosenbrock β`, attaining `1`. -/
theorem modifiedRosenbrock_eq_one_iff {D : ℕ} (hD : 2 ≤ D) {β : ℝ} (hβ : 0 < β)
    (x : EuclideanSpace ℝ (Fin D)) :
    modifiedRosenbrock β x = 1 ↔ x = WithLp.toLp 2 (fun _ : Fin D ↦ (1 : ℝ)) := by
  rw [modifiedRosenbrock_apply, Real.exp_eq_one_iff, neg_mul, neg_eq_zero, mul_eq_zero,
    or_iff_right hβ.ne', rosenbrock_eq_zero_iff hD]

end WindowClampAndRosenbrock
end
end Papers.arxiv_2405_01731
