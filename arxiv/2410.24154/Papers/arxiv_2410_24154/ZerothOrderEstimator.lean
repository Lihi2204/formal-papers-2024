/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Hassaan Hashmi,
   Dionysis Kalogerias, "Data-Driven Learning of Two-Stage Beamformers in Passive IRS-Assisted
   Systems with Inexact Oracles", arXiv:2410.24154 (v1), https://arxiv.org/abs/2410.24154.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_24154.ProblemSetup

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Zeroth-Order Channel Approximation, Stein Identity, and Sample-Gradient Variance & Bias

Formalizes Section II.D (`\eqref{eqn: ZO gradient approximation}`,
`\eqref{eqn: ZO gradient of the compositional function}`), Section III.A
(`\eqref{eqn: ZO gradient sample of the compositional function}`), and Lemma 3 of Pougkakiotis,
Hashmi, and Kalogerias
(`arXiv:2410.24154v1`):

1. **Zeroth-order estimators**: `zoChannelJac`, `zoChannelJacRe`, `zoChannelJacIm`, `zoCompGrad`,
   and `sampleCompGrad` (`D_μ(θ, ω', U; W)`).
2. **Gaussian norm moments**: `integral_norm_stdGaussian_le` (`𝔼[‖U‖] ≤ √S`) and
   `integral_norm_pow_four_stdGaussian` (`𝔼[‖U‖^4] = S^2 + 2 S`).
3. **Stein IBP & pointwise bounds**: `integral_coord_mul_eq_integral_fderiv_stdGaussian`,
   `zoChannelJacRe_eq_integral_channelJacRe`, `zoChannelJacIm_eq_integral_channelJacIm`,
   `integral_sampleCompGrad_eq_zoCompGrad`, `norm_zoCompGrad_sub_compGrad_le`, and
   `integral_norm_sq_sampleCompGrad_le`.
4. **Sample-gradient second-moment, expectation, and bias bounds (Lemma 3)**:
   `lemma_bound_sampleGrad`, `lemma_bound_sampleGrad_sq`, `lemma_sampleGrad_expectation_eq`,
   `lemma_bound_sampleGrad_bias`, `lemma_bound_sampleGrad_bias_mul`, and
   `lemma_bound_sampleGrad_sample_bias`.

## Main declarations

- `zoChannelJac`, `zoChannelJacRe`, `zoChannelJacIm`, `zoCompGrad`, `sampleCompGrad`
- `integral_norm_stdGaussian_le`, `integral_norm_pow_four_stdGaussian`
- `zoChannelJacRe_eq_integral_channelJacRe`, `zoChannelJacIm_eq_integral_channelJacIm`,
  `integral_sampleCompGrad_eq_zoCompGrad`, `norm_zoCompGrad_sub_compGrad_le`
- `lemma_bound_sampleGrad`, `lemma_bound_sampleGrad_sq`, `lemma_sampleGrad_expectation_eq`,
  `lemma_bound_sampleGrad_bias`, `lemma_bound_sampleGrad_bias_mul`,
  `lemma_bound_sampleGrad_sample_bias`

## Source correspondence

- `iZoSGA_TWC.tex:247-264` (`\eqref{eqn: ZO gradient approximation}`,
  `\eqref{eqn: ZO gradient of the compositional function}`): `zoChannelJac`, `zoChannelJacRe`,
  `zoChannelJacIm`, `zoCompGrad`, `zoChannelJacRe_eq_integral_channelJacRe`,
  `zoChannelJacIm_eq_integral_channelJacIm`.
- `iZoSGA_TWC.tex:279-286` (`\eqref{eqn: ZO gradient sample of the compositional function}`):
  `sampleCompGrad`, `integral_sampleCompGrad_eq_zoCompGrad`.
- `iZoSGA_TWC.tex:325-344` (`\label{lemma: bound on sample gradient variance}`,
  `\eqref{eqn: bound on the expected gradient}`, Lemma 3): `lemma_bound_sampleGrad`,
  `lemma_bound_sampleGrad_sq`, `lemma_sampleGrad_expectation_eq`,
  `lemma_bound_sampleGrad_bias`, `lemma_bound_sampleGrad_bias_mul`,
  `lemma_bound_sampleGrad_sample_bias`.

## Formalization Notes

Because `θ ± μ • U` ranges over all of `ℝ^S` under unbounded Gaussian perturbations
`U ~ N(0, I_S)`, restricting the channel Lipschitz conditions `(A3)` literally to compact `Θ`
(`LiteralTwoStageAssumptions`) allows arbitrary growth outside `Θ` and violates both the
second-moment bound and the smoothing-bias bound of Lemma 3 (`erratum3_counterexample` in
`DomainCounterexamples.lean`; see `README.md#formalization-notes` §3). Both hold under global
channel Lipschitz regularity in `TwoStageAssumptions` (with `0 < μ` guarding `(2 * μ)⁻¹` at
`μ = 0`).
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_24154

/-! ### 1. Zeroth-Order Gradient Approximations and Two-Point Sample Estimator -/

section Definitions

variable {S M_U : ℕ} {Ω : Type*}

/-- Gaussian-smoothed zeroth-order complex channel Jacobian approximation at `(θ, ω')` with
smoothing radius `μ`. -/
noncomputable def zoChannelJac (μ : ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) : Matrix (Fin S) (Fin M_U) ℂ :=
  Matrix.of fun i k ↦ ((2 * μ)⁻¹ : ℝ) •
    ∫ U : ParamSpace S, (U i) • (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k)
      ∂(stdGaussian (ParamSpace S))

/-- Unfolding identity for `zoChannelJac`. -/
theorem zoChannelJac_def (μ : ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) :
    zoChannelJac μ H θ ω' = Matrix.of fun i k ↦ ((2 * μ)⁻¹ : ℝ) •
      ∫ U : ParamSpace S, (U i) • (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k)
        ∂(stdGaussian (ParamSpace S)) := by rw [zoChannelJac]

/-- Entry evaluation formula for `zoChannelJac`. -/
@[simp]
theorem zoChannelJac_apply (μ : ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) (i : Fin S) (k : Fin M_U) :
    zoChannelJac μ H θ ω' i k = (((2 * μ)⁻¹ : ℝ) : ℂ) *
      ∫ U : ParamSpace S, (U i : ℂ) * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k)
        ∂(stdGaussian (ParamSpace S)) := by
  rw [zoChannelJac]; simp [Complex.real_smul]

/-- Real part `∇_θ H_μ^R(θ, ω') = Re(∇_θ H_μ(θ, ω'))` of the zeroth-order channel Jacobian. -/
noncomputable def zoChannelJacRe (μ : ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) : Matrix (Fin S) (Fin M_U) ℝ :=
  Matrix.of fun i k ↦ (zoChannelJac μ H θ ω' i k).re

/-- Unfolding identity for `zoChannelJacRe`. -/
theorem zoChannelJacRe_def (μ : ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) :
    zoChannelJacRe μ H θ ω' = Matrix.of fun i k ↦ (zoChannelJac μ H θ ω' i k).re := by
  rw [zoChannelJacRe]

/-- Relationship between `zoChannelJacRe` and the real part of `zoChannelJac`. -/
theorem zoChannelJacRe_eq_re (μ : ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) (i : Fin S) (k : Fin M_U) :
    zoChannelJacRe μ H θ ω' i k = (zoChannelJac μ H θ ω' i k).re := by rw [zoChannelJacRe]; rfl

/-- Entry evaluation formula for `zoChannelJacRe`. -/
@[simp]
theorem zoChannelJacRe_apply (μ : ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) (i : Fin S) (k : Fin M_U) :
    zoChannelJacRe μ H θ ω' i k = (2 * μ)⁻¹ *
      (∫ U : ParamSpace S, (U i : ℂ) * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k)
        ∂(stdGaussian (ParamSpace S))).re := by
  rw [zoChannelJacRe_eq_re, zoChannelJac_apply]; simp

/-- Imaginary part `∇_θ H_μ^I(θ, ω') = Im(∇_θ H_μ(θ, ω'))`. -/
noncomputable def zoChannelJacIm (μ : ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) : Matrix (Fin S) (Fin M_U) ℝ :=
  Matrix.of fun i k ↦ (zoChannelJac μ H θ ω' i k).im

/-- Unfolding identity for `zoChannelJacIm`. -/
theorem zoChannelJacIm_def (μ : ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) :
    zoChannelJacIm μ H θ ω' = Matrix.of fun i k ↦ (zoChannelJac μ H θ ω' i k).im := by
  rw [zoChannelJacIm]

/-- Relationship between `zoChannelJacIm` and the imaginary part of `zoChannelJac`. -/
theorem zoChannelJacIm_eq_im (μ : ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) (i : Fin S) (k : Fin M_U) :
    zoChannelJacIm μ H θ ω' i k = (zoChannelJac μ H θ ω' i k).im := by rw [zoChannelJacIm]; rfl

/-- Entry evaluation formula for `zoChannelJacIm`. -/
@[simp]
theorem zoChannelJacIm_apply (μ : ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (θ : ParamSpace S) (ω' : Ω) (i : Fin S) (k : Fin M_U) :
    zoChannelJacIm μ H θ ω' i k = (2 * μ)⁻¹ *
      (∫ U : ParamSpace S, (U i : ℂ) * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k)
        ∂(stdGaussian (ParamSpace S))).im := by
  rw [zoChannelJacIm_eq_im, zoChannelJac_apply]; simp

/-- Gaussian-smoothed zeroth-order compositional gradient `∇_θ^μ F(W, H(θ, ω'))` combining
`zoChannelJacRe` and `zoChannelJacIm` with `wirtingerCograd F W (H θ ω')`. -/
noncomputable def zoCompGrad (μ : ℝ) (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U) (W : SignalSpace M_U) (θ : ParamSpace S)
    (ω' : Ω) : ParamSpace S :=
  let c := wirtingerCograd F W (H θ ω')
  WithLp.toLp 2 <| (2 : ℝ) • ((zoChannelJacRe μ H θ ω').mulVec (reVec c).ofLp +
    (zoChannelJacIm μ H θ ω').mulVec (reVec (I • c)).ofLp)

/-- Unfolding identity for `zoCompGrad`. -/
theorem zoCompGrad_def (μ : ℝ) (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U) (W : SignalSpace M_U) (θ : ParamSpace S)
    (ω' : Ω) :
    zoCompGrad μ F H W θ ω' =
      let c := wirtingerCograd F W (H θ ω')
      WithLp.toLp 2 <| (2 : ℝ) • ((zoChannelJacRe μ H θ ω').mulVec (reVec c).ofLp +
        (zoChannelJacIm μ H θ ω').mulVec (reVec (I • c)).ofLp) := by rw [zoCompGrad]

/-- Coordinate formula for `zoCompGrad`. -/
@[simp]
theorem zoCompGrad_apply (μ : ℝ) (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U) (W : SignalSpace M_U) (θ : ParamSpace S)
    (ω' : Ω) (i : Fin S) :
    zoCompGrad μ F H W θ ω' i =
      2 * (∑ k : Fin M_U, zoChannelJacRe μ H θ ω' i k * (wirtingerCograd F W (H θ ω') k).re +
        ∑ k : Fin M_U, zoChannelJacIm μ H θ ω' i k *
          (I * wirtingerCograd F W (H θ ω') k).re) := by
  rw [zoCompGrad]; simp [Matrix.mulVec, dotProduct]

/-- Two-point sample compositional gradient estimator `D_μ(θ, ω', U; W)` evaluated along a
perturbation vector `U : ParamSpace S`. -/
noncomputable def sampleCompGrad (μ : ℝ) (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U) (W : SignalSpace M_U) (θ : ParamSpace S)
    (ω' : Ω) (U : ParamSpace S) : ParamSpace S :=
  let c := wirtingerCograd F W (H θ ω')
  let Δ := H (θ + μ • U) ω' - H (θ - μ • U) ω'
  let ΔR : Matrix (Fin S) (Fin M_U) ℝ := (1 / μ) • Matrix.of fun i k ↦ (Δ k).re * U i
  let ΔI : Matrix (Fin S) (Fin M_U) ℝ := (1 / μ) • Matrix.of fun i k ↦ (Δ k).im * U i
  WithLp.toLp 2 <| ΔR.mulVec (reVec c).ofLp + ΔI.mulVec (reVec (I • c)).ofLp

/-- Unfolding identity for `sampleCompGrad`. -/
theorem sampleCompGrad_def (μ : ℝ) (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U) (W : SignalSpace M_U) (θ : ParamSpace S)
    (ω' : Ω) (U : ParamSpace S) :
    sampleCompGrad μ F H W θ ω' U =
      let c := wirtingerCograd F W (H θ ω')
      let Δ := H (θ + μ • U) ω' - H (θ - μ • U) ω'
      let ΔR : Matrix (Fin S) (Fin M_U) ℝ := (1 / μ) • Matrix.of fun i k ↦ (Δ k).re * U i
      let ΔI : Matrix (Fin S) (Fin M_U) ℝ := (1 / μ) • Matrix.of fun i k ↦ (Δ k).im * U i
      WithLp.toLp 2 <| ΔR.mulVec (reVec c).ofLp + ΔI.mulVec (reVec (I • c)).ofLp := by
  rw [sampleCompGrad]

/-- Coordinate formula for `sampleCompGrad`. -/
@[simp]
theorem sampleCompGrad_apply (μ : ℝ) (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U) (W : SignalSpace M_U) (θ : ParamSpace S)
    (ω' : Ω) (U : ParamSpace S) (i : Fin S) :
    sampleCompGrad μ F H W θ ω' U i = (1 / μ) * U i *
      (∑ k : Fin M_U, (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k).re *
          (wirtingerCograd F W (H θ ω') k).re +
        ∑ k : Fin M_U, (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k).im *
          (I * wirtingerCograd F W (H θ ω') k).re) := by
  rw [sampleCompGrad]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, PiLp.sub_apply, Complex.sub_re, Complex.sub_im, reVec_apply, PiLp.smul_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

end Definitions

/-! ### 2. Standard Gaussian Norm Moments via Chi Laws -/

section GaussianMoments

private lemma hasLaw_norm_stdGaussian (S : ℕ) :
    HasLaw (fun U : ParamSpace S ↦ ‖U‖) (TauCeti.Probability.chiMeasure (S : ℝ) 1)
      (stdGaussian (ParamSpace S)) := by
  simpa using (⟨aemeasurable_id, Measure.map_id⟩ :
    HasLaw (id : ParamSpace S → ParamSpace S) (stdGaussian (ParamSpace S))
      (stdGaussian (ParamSpace S))).norm_stdGaussian

/-- Every natural power of the Euclidean norm is integrable under `stdGaussian (ParamSpace S)`. -/
theorem integrable_norm_pow_stdGaussian (S n : ℕ) :
    Integrable (fun U : ParamSpace S ↦ ‖U‖ ^ n) (stdGaussian (ParamSpace S)) := by
  have hchi := TauCeti.Probability.integrable_pow_chiMeasure (S : ℝ) 1 n
  rw [← (hasLaw_norm_stdGaussian S).map_eq] at hchi
  exact (integrable_map_measure (continuous_id.pow n).aestronglyMeasurable
    continuous_norm.aemeasurable).1 hchi

/-- First norm moment bound for a standard Gaussian vector: `𝔼[‖U‖] ≤ √S`. -/
theorem integral_norm_stdGaussian_le (S : ℕ) :
    ∫ U : ParamSpace S, ‖U‖ ∂(stdGaussian (ParamSpace S)) ≤ √(S : ℝ) := by
  rw [(hasLaw_norm_stdGaussian S).integral_eq]
  simpa using TauCeti.Probability.integral_id_chiMeasure_le (k := (S : ℝ)) (s := 1) zero_le_one

/-- Fourth norm moment identity for a standard Gaussian vector: `𝔼[‖U‖^4] = S^2 + 2 S`. -/
theorem integral_norm_pow_four_stdGaussian (S : ℕ) :
    ∫ U : ParamSpace S, ‖U‖ ^ 4 ∂(stdGaussian (ParamSpace S)) = (S : ℝ) ^ 2 + 2 * (S : ℝ) := by
  have hint : ∫ x : ℝ, x ^ 4 ∂(TauCeti.Probability.chiMeasure (S : ℝ) 1) =
      ∫ U : ParamSpace S, ‖U‖ ^ 4 ∂(stdGaussian (ParamSpace S)) := by
    rw [← (hasLaw_norm_stdGaussian S).map_eq]
    exact integral_map continuous_norm.aemeasurable (continuous_id.pow 4).aestronglyMeasurable
  rw [← hint]
  cases S with
  | zero =>
      rw [Nat.cast_zero, TauCeti.Probability.integral_pow_chiMeasure_zero one_pos 4]; norm_num
  | succ m =>
      have hS : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [TauCeti.Probability.integral_pow_chiMeasure hS one_pos 4]
      have hhalf : (((m + 1 : ℕ) : ℝ) + (4 : ℕ)) / 2 = (((m + 1 : ℕ) : ℝ) / 2 + 1) + 1 := by
        push_cast; ring
      have hgam1 : Real.Gamma ((((m + 1 : ℕ) : ℝ) + (4 : ℕ)) / 2) =
          ((((m + 1 : ℕ) : ℝ) / 2 + 1) * (((m + 1 : ℕ) : ℝ) / 2)) *
            Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) := by
        rw [hhalf, Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]; ring
      have hgam_ne : Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by positivity)).ne'
      rw [one_pow, one_mul, show (2 : ℝ) ^ (((4 : ℕ) : ℝ) / 2) = 4 by norm_num, hgam1]
      field_simp [hgam_ne]; ring

end GaussianMoments

/-! ### 3. Stein Integration by Parts on `stdGaussian` -/

section SteinIBP

private lemma piSplitAt_symm_apply_eq {S : ℕ} (i : Fin S)
    (p : ℝ × ({j : Fin S // j ≠ i} → ℝ)) (j : Fin S) :
    (Equiv.piSplitAt i (fun _ : Fin S ↦ ℝ)).symm p j =
      if hj : j = i then p.1 else p.2 ⟨j, hj⟩ := by
  have h : (Equiv.piSplitAt i (fun _ : Fin S ↦ ℝ)).symm p =
      fun k ↦ if hk : k = i then p.1 else p.2 ⟨k, hk⟩ := by
    rw [(Equiv.piSplitAt i (fun _ : Fin S ↦ ℝ)).symm_apply_eq]
    ext1 <;> [simp [Equiv.piSplitAt]; (ext ⟨k, hk⟩; simp [Equiv.piSplitAt, hk])]
  exact congrFun h j

private def piSplitMeasEquiv {S : ℕ} (i : Fin S) :
    (Fin S → ℝ) ≃ᵐ ℝ × ({j : Fin S // j ≠ i} → ℝ) where
  toEquiv := Equiv.piSplitAt i (fun _ : Fin S ↦ ℝ)
  measurable_toFun :=
    (TauCeti.measurePreserving_piSplitAt (fun _ : Fin S ↦ gaussianReal 0 1) i).measurable
  measurable_invFun := by
    refine measurable_pi_iff.2 fun j ↦ ?_
    by_cases hj : j = i
    · have : (fun p : ℝ × ({j : Fin S // j ≠ i} → ℝ) ↦
          (Equiv.piSplitAt i (fun _ : Fin S ↦ ℝ)).symm p j) = fun p ↦ p.1 := by
        ext p; rw [piSplitAt_symm_apply_eq]; exact dite_eq_left hj
      rw [this]; exact measurable_fst
    · have : (fun p : ℝ × ({j : Fin S // j ≠ i} → ℝ) ↦
          (Equiv.piSplitAt i (fun _ : Fin S ↦ ℝ)).symm p j) = fun p ↦ p.2 ⟨j, hj⟩ := by
        ext p; rw [piSplitAt_symm_apply_eq]; exact dite_eq_right hj
      rw [this]; exact (measurable_pi_apply (⟨j, hj⟩ : {j : Fin S // j ≠ i})).comp measurable_snd

private lemma toLp_piSplitMeasEquiv_symm {S : ℕ} (i : Fin S) (t : ℝ)
    (v : {j : Fin S // j ≠ i} → ℝ) :
    (WithLp.toLp 2 ((piSplitMeasEquiv i).symm (t, v)) : ParamSpace S) =
      (WithLp.toLp 2 ((piSplitMeasEquiv i).symm (0, v)) : ParamSpace S) +
        t • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  change (Equiv.piSplitAt i (fun _ : Fin S ↦ ℝ)).symm (t, v) j =
    (Equiv.piSplitAt i (fun _ : Fin S ↦ ℝ)).symm (0, v) j +
      (t • EuclideanSpace.single i (1 : ℝ)) j
  rw [piSplitAt_symm_apply_eq, piSplitAt_symm_apply_eq]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  by_cases hj : j = i <;> simp [hj]

private lemma tendsto_ray_slope_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : E → F) (x v : E) (hh : DifferentiableAt ℝ h x) :
    Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) • (h (x + ((n : ℝ) + 1)⁻¹ • v) - h x))
      atTop (nhds (fderiv ℝ h x v)) := by
  have hfd : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hh.hasFDerivAt
  have haff : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hseq : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhdsWithin 0 {0}ᶜ) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Filter.Eventually.of_forall fun n ↦ by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero]; positivity⟩
  refine ((hfd.comp_hasDerivAt 0 haff).tendsto_slope_zero.comp hseq).congr fun n ↦ ?_
  simp only [Function.comp_apply, zero_smul, add_zero, zero_add, inv_inv]

private lemma measurable_fderiv_apply {S : ℕ} {h : ParamSpace S → ℝ}
    (hh : Differentiable ℝ h) (v : ParamSpace S) :
    Measurable (fun x : ParamSpace S ↦ fderiv ℝ h x v) :=
  measurable_of_tendsto_metrizable
    (f := fun (n : ℕ) (x : ParamSpace S) ↦
      ((n : ℝ) + 1) • (h (x + (((n : ℝ) + 1)⁻¹ • v)) - h x))
    (fun n ↦ (Continuous.const_smul
      ((hh.continuous.comp (continuous_id.add continuous_const)).sub hh.continuous)
      ((n : ℝ) + 1)).measurable)
    (tendsto_pi_nhds.2 fun x ↦ tendsto_ray_slope_fderiv h x v (hh x))

private lemma norm_fderiv_le_of_lipschitzWith {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : E → F} {K : ℝ≥0} (hh : Differentiable ℝ h) (hlip : LipschitzWith K h) (x : E) :
    ‖fderiv ℝ h x‖ ≤ (K : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v ↦ ?_
  refine le_of_tendsto (tendsto_ray_slope_fderiv h x v (hh x)).norm
    (Eventually.of_forall fun n ↦ ?_)
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [norm_smul, Real.norm_of_nonneg hp.le]
  calc ((n : ℝ) + 1) * ‖h (x + ((n : ℝ) + 1)⁻¹ • v) - h x‖
      ≤ ((n : ℝ) + 1) * ((K : ℝ) * ‖(x + ((n : ℝ) + 1)⁻¹ • v) - x‖) := by
        gcongr; simpa [dist_eq_norm] using hlip.dist_le_mul (x + ((n : ℝ) + 1)⁻¹ • v) x
    _ = ((n : ℝ) + 1) * ((K : ℝ) * (((n : ℝ) + 1)⁻¹ * ‖v‖)) := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le)]
    _ = (K : ℝ) * ‖v‖ := by field_simp [hp.ne']

private lemma integrable_coord_mul_of_lipschitz {S : ℕ} {h : ParamSpace S → ℝ} {K : ℝ≥0}
    (hh_diff : Differentiable ℝ h) (hh_lip : LipschitzWith K h) (i : Fin S) :
    Integrable (fun U : ParamSpace S ↦ U i * h U) (stdGaussian (ParamSpace S)) := by
  refine (((integrable_norm_pow_stdGaussian S 1).const_mul |h 0|).add
    ((integrable_norm_pow_stdGaussian S 2).const_mul (K : ℝ))).mono'
    ((PiLp.continuous_apply 2 _ i).mul hh_diff.continuous).aestronglyMeasurable
    (ae_of_all _ fun U ↦ ?_)
  have hUi : |U i| ≤ ‖U‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le U i
  have hhU : |h U| ≤ |h 0| + (K : ℝ) * ‖U‖ := by
    have hd : |h U - h 0| ≤ (K : ℝ) * ‖U‖ := by simpa [dist_eq_norm] using hh_lip.dist_le_mul U 0
    linarith [abs_sub_abs_le_abs_sub (h U) (h 0)]
  rw [Real.norm_eq_abs, abs_mul]
  calc |U i| * |h U| ≤ ‖U‖ * (|h 0| + (K : ℝ) * ‖U‖) :=
        mul_le_mul hUi hhU (abs_nonneg _) (norm_nonneg _)
    _ = |h 0| * ‖U‖ ^ 1 + (K : ℝ) * ‖U‖ ^ 2 := by ring

private lemma integrable_fderiv_apply_of_lipschitz {S : ℕ} {h : ParamSpace S → ℝ} {K : ℝ≥0}
    (hh_diff : Differentiable ℝ h) (hh_lip : LipschitzWith K h) (i : Fin S) :
    Integrable (fun U : ParamSpace S ↦ fderiv ℝ h U (EuclideanSpace.single i 1))
      (stdGaussian (ParamSpace S)) := by
  refine (integrable_const (K : ℝ)).mono'
    (measurable_fderiv_apply hh_diff (EuclideanSpace.single i (1 : ℝ))).aestronglyMeasurable
    (ae_of_all _ fun U ↦ ?_)
  calc ‖fderiv ℝ h U (EuclideanSpace.single i 1)‖
      ≤ ‖fderiv ℝ h U‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (fderiv ℝ h U).le_opNorm _
    _ = ‖fderiv ℝ h U‖ := by rw [EuclideanSpace.orthonormal_single.norm_eq_one i, mul_one]
    _ ≤ (K : ℝ) := norm_fderiv_le_of_lipschitzWith hh_diff hh_lip U

/-- **Stein's integration by parts on `stdGaussian (ParamSpace S)`**: for any globally
differentiable Lipschitz function `h : ParamSpace S → ℝ`, `𝔼[U_i h(U)] = 𝔼[∂_i h(U)]`. -/
theorem integral_coord_mul_eq_integral_fderiv_stdGaussian
    {S : ℕ} {h : ParamSpace S → ℝ} {K : ℝ≥0}
    (hh_diff : Differentiable ℝ h) (hh_lip : LipschitzWith K h) (i : Fin S) :
    ∫ U : ParamSpace S, U i * h U ∂(stdGaussian (ParamSpace S)) =
      ∫ U : ParamSpace S, fderiv ℝ h U (EuclideanSpace.single i 1)
        ∂(stdGaussian (ParamSpace S)) := by
  let ν : Measure (Fin S → ℝ) := Measure.pi (fun _ : Fin S ↦ gaussianReal 0 1)
  let ν' : Measure ({j : Fin S // j ≠ i} → ℝ) :=
    Measure.pi (fun _ : {j : Fin S // j ≠ i} ↦ gaussianReal 0 1)
  have htoLp_cont : Continuous (WithLp.toLp 2 : (Fin S → ℝ) → ParamSpace S) :=
    PiLp.continuous_toLp 2 (fun _ : Fin S ↦ ℝ)
  have hmap : ν.map (WithLp.toLp 2 : (Fin S → ℝ) → ParamSpace S) =
      stdGaussian (ParamSpace S) := ProbabilityTheory.map_pi_eq_stdGaussian
  have hmp : MeasurePreserving (piSplitMeasEquiv i) ν ((gaussianReal 0 1).prod ν') :=
    TauCeti.measurePreserving_piSplitAt (fun _ : Fin S ↦ gaussianReal 0 1) i
  have hm1 : AEStronglyMeasurable (fun U : ParamSpace S ↦ U i * h U)
      (stdGaussian (ParamSpace S)) :=
    ((PiLp.continuous_apply 2 _ i).mul hh_diff.continuous).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable
      (fun U : ParamSpace S ↦ fderiv ℝ h U (EuclideanSpace.single i 1))
      (stdGaussian (ParamSpace S)) :=
    (measurable_fderiv_apply hh_diff (EuclideanSpace.single i (1 : ℝ))).aestronglyMeasurable
  have h1_int := integrable_coord_mul_of_lipschitz hh_diff hh_lip i
  have h2_int := integrable_fderiv_apply_of_lipschitz hh_diff hh_lip i
  rw [← hmap] at h1_int h2_int hm1 hm2
  rw [← hmap, integral_map (f := fun U : ParamSpace S ↦ U i * h U) htoLp_cont.aemeasurable hm1,
    integral_map (f := fun U : ParamSpace S ↦ fderiv ℝ h U (EuclideanSpace.single i 1))
      htoLp_cont.aemeasurable hm2]
  have h1_pi := (integrable_map_measure hm1 htoLp_cont.aemeasurable).1 h1_int
  have h2_pi := (integrable_map_measure hm2 htoLp_cont.aemeasurable).1 h2_int
  have hmp_symm := hmp.symm (piSplitMeasEquiv i)
  have h1_prod : Integrable (fun p : ℝ × ({j : Fin S // j ≠ i} → ℝ) ↦
      p.1 * h (WithLp.toLp 2 ((piSplitMeasEquiv i).symm p))) ((gaussianReal 0 1).prod ν') := by
    refine (hmp_symm.integrable_comp_of_integrable h1_pi).congr (ae_of_all _ fun p ↦ ?_)
    have hi : (Equiv.piSplitAt i (fun _ : Fin S ↦ ℝ)).symm p i = p.1 := by
      rw [piSplitAt_symm_apply_eq]; exact dite_eq_left rfl
    exact congrArg (· * _) hi
  have h2_prod : Integrable (fun p : ℝ × ({j : Fin S // j ≠ i} → ℝ) ↦
      fderiv ℝ h (WithLp.toLp 2 ((piSplitMeasEquiv i).symm p)) (EuclideanSpace.single i 1))
      ((gaussianReal 0 1).prod ν') := hmp_symm.integrable_comp_of_integrable h2_pi
  have hlhs : (∫ u : Fin S → ℝ, u i * h (WithLp.toLp 2 u) ∂ν) =
      ∫ p : ℝ × ({j : Fin S // j ≠ i} → ℝ),
        p.1 * h (WithLp.toLp 2 ((piSplitMeasEquiv i).symm p)) ∂((gaussianReal 0 1).prod ν') := by
    rw [← hmp.integral_comp'
      (g := fun p ↦ p.1 * h (WithLp.toLp 2 ((piSplitMeasEquiv i).symm p)))]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; have hfst : (piSplitMeasEquiv i u).1 = u i := rfl
      rw [hfst, (piSplitMeasEquiv i).symm_apply_apply u])
  have hrhs : (∫ u : Fin S → ℝ, fderiv ℝ h (WithLp.toLp 2 u) (EuclideanSpace.single i 1) ∂ν) =
      ∫ p : ℝ × ({j : Fin S // j ≠ i} → ℝ),
        fderiv ℝ h (WithLp.toLp 2 ((piSplitMeasEquiv i).symm p)) (EuclideanSpace.single i 1)
          ∂((gaussianReal 0 1).prod ν') := by
    rw [← hmp.integral_comp' (g := fun p ↦
      fderiv ℝ h (WithLp.toLp 2 ((piSplitMeasEquiv i).symm p)) (EuclideanSpace.single i 1))]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only; rw [(piSplitMeasEquiv i).symm_apply_apply u])
  rw [hlhs, hrhs, integral_prod_symm _ h1_prod, integral_prod_symm _ h2_prod]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  let base : ParamSpace S := WithLp.toLp 2 ((piSplitMeasEquiv i).symm (0, v))
  let φ : ℝ → ℝ := fun t ↦ h (base + t • EuclideanSpace.single i (1 : ℝ))
  have hφ_eq : ∀ t : ℝ, φ t = h (WithLp.toLp 2 ((piSplitMeasEquiv i).symm (t, v))) := fun t ↦ by
    dsimp only [φ, base]; rw [← toLp_piSplitMeasEquiv_symm]
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hh_diff _).comp t
    ((differentiableAt_const base).add ((differentiableAt_id).smul_const _))
  have hφ_deriv : ∀ t : ℝ, deriv φ t = fderiv ℝ h
      (WithLp.toLp 2 ((piSplitMeasEquiv i).symm (t, v))) (EuclideanSpace.single i (1 : ℝ)) :=
    fun t ↦ by
      have haff : HasDerivAt (fun s : ℝ ↦ base + s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) t := by
        simpa using ((hasDerivAt_id t).smul_const _).const_add base
      have hd : HasDerivAt φ (fderiv ℝ h (base + t • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ))) t :=
        (hh_diff (base + t • EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t haff
      rw [hd.deriv]; dsimp only [base]; rw [← toLp_piSplitMeasEquiv_symm]
  have htφ_int : Integrable (fun t : ℝ ↦ t * φ t) (gaussianReal 0 1) := by
    have hsq : Integrable (fun t : ℝ ↦ t ^ 2) (gaussianReal 0 1) := by
      simpa [id_eq] using (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
    refine (((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul |φ 0|).add
      (hsq.const_mul (K : ℝ))).mono'
      (continuous_id.mul hφ_diff.continuous).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    have hφt : |φ t| ≤ |φ 0| + (K : ℝ) * |t| := by
      have hd : |φ t - φ 0| ≤ (K : ℝ) * |t| := by
        have hl := hh_lip.dist_le_mul (base + t • EuclideanSpace.single i (1 : ℝ)) base
        simpa [φ, dist_eq_norm, norm_smul, Real.norm_eq_abs,
          EuclideanSpace.orthonormal_single.norm_eq_one i] using hl
      linarith [abs_sub_abs_le_abs_sub (φ t) (φ 0)]
    rw [Real.norm_eq_abs, abs_mul]
    calc |t| * |φ t| ≤ |t| * (|φ 0| + (K : ℝ) * |t|) :=
          mul_le_mul_of_nonneg_left hφt (abs_nonneg t)
      _ = |φ 0| * |t| + (K : ℝ) * t ^ 2 := by rw [← sq_abs t]; ring
  have hdφ_int : Integrable (deriv φ) (gaussianReal 0 1) := by
    refine (integrable_const (K : ℝ)).mono' (measurable_deriv φ).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [hφ_deriv t]
    calc ‖fderiv ℝ h (WithLp.toLp 2 ((piSplitMeasEquiv i).symm (t, v)))
            (EuclideanSpace.single i 1)‖
        ≤ ‖fderiv ℝ h _‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (fderiv ℝ h _).le_opNorm _
      _ = ‖fderiv ℝ h _‖ := by rw [EuclideanSpace.orthonormal_single.norm_eq_one i, mul_one]
      _ ≤ (K : ℝ) := norm_fderiv_le_of_lipschitzWith hh_diff hh_lip _
  simpa only [← hφ_eq, ← hφ_deriv] using
    TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal φ hφ_diff htφ_int hdφ_int

end SteinIBP

/-! ### 4. Expectation Identity, Bias Bound, and Second-Moment Bound -/

section PointwiseBounds

variable {S M_U : ℕ} {Ω : Type*}

private noncomputable def cogradProj {M_U : ℕ} (c : SignalSpace M_U) :
    SignalSpace M_U →L[ℝ] ℝ :=
  (2 : ℝ) • ∑ k : Fin M_U,
    ((c k).re • (Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ)) +
      (I * c k).re • (Complex.imCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ)))

private lemma cogradProj_apply {M_U : ℕ} (c z : SignalSpace M_U) :
    cogradProj c z =
      2 * (∑ k : Fin M_U, (z k).re * (c k).re + ∑ k : Fin M_U, (z k).im * (I * c k).re) := by
  simp only [cogradProj, smul_apply, FunLike.coe_sum, Finset.sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Finset.sum_add_distrib]
  change 2 * (∑ x : Fin M_U, (c x).re * (z x).re + ∑ x : Fin M_U, (I * c x).re * (z x).im) =
    2 * (∑ k : Fin M_U, (z k).re * (c k).re + ∑ k : Fin M_U, (z k).im * (I * c k).re)
  exact congrArg (2 * ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
    (Finset.sum_congr rfl fun k _ ↦ by ring))

private lemma norm_cogradProj_le {M_U : ℕ} (c : SignalSpace M_U) : ‖cogradProj c‖ ≤ 2 * ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  rw [cogradProj_apply, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
  have h1 : |∑ k : Fin M_U, (z k).re * (c k).re| ≤ ‖reVec z‖ * ‖reVec c‖ := by
    have hin : ⟪reVec z, reVec c⟫_ℝ = ∑ k, (z k).re * (c k).re := by
      simp [PiLp.inner_apply, mul_comm]
    simpa [hin] using abs_real_inner_le_norm (reVec z) (reVec c)
  have h2 : |∑ k : Fin M_U, (z k).im * (I * c k).re| ≤ ‖imVec z‖ * ‖imVec c‖ := by
    have him : ‖reVec (I • c)‖ = ‖imVec c‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simp [EuclideanSpace.norm_sq_eq])
    have hin : ⟪imVec z, reVec (I • c)⟫_ℝ = ∑ k, (z k).im * (I * c k).re := by
      simp [PiLp.inner_apply, mul_comm]
    simpa [hin, him] using abs_real_inner_le_norm (imVec z) (reVec (I • c))
  have hsq : (‖reVec z‖ * ‖reVec c‖ + ‖imVec z‖ * ‖imVec c‖) ^ 2 ≤ (‖c‖ * ‖z‖) ^ 2 := by
    have hA := norm_sq_eq_norm_reVec_sq_add_norm_imVec_sq z
    have hB := norm_sq_eq_norm_reVec_sq_add_norm_imVec_sq c
    nlinarith [sq_nonneg (‖reVec z‖ * ‖imVec c‖ - ‖imVec z‖ * ‖reVec c‖)]
  have hcomb : ‖reVec z‖ * ‖reVec c‖ + ‖imVec z‖ * ‖imVec c‖ ≤ ‖c‖ * ‖z‖ := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖reVec z‖ * ‖reVec c‖ + ‖imVec z‖ * ‖imVec c‖),
      ← Real.sqrt_sq (by positivity : 0 ≤ ‖c‖ * ‖z‖)]
    exact Real.sqrt_le_sqrt hsq
  calc 2 * |∑ k : Fin M_U, (z k).re * (c k).re + ∑ k : Fin M_U, (z k).im * (I * c k).re|
      ≤ 2 * (|∑ k : Fin M_U, (z k).re * (c k).re| +
          |∑ k : Fin M_U, (z k).im * (I * c k).re|) := by gcongr; exact abs_add_le _ _
    _ ≤ 2 * (‖reVec z‖ * ‖reVec c‖ + ‖imVec z‖ * ‖imVec c‖) := by gcongr
    _ ≤ 2 * (‖c‖ * ‖z‖) := by gcongr
    _ = 2 * ‖c‖ * ‖z‖ := by ring

/-- Vector scaling form of `sampleCompGrad`: `D_μ(θ, ω', U; W)` is a scalar multiple of `U`. -/
theorem sampleCompGrad_eq_smul (μ : ℝ) (F : SignalSpace M_U → SignalSpace M_U → ℝ)
    (H : ParamSpace S → Ω → SignalSpace M_U) (W : SignalSpace M_U) (θ : ParamSpace S)
    (ω' : Ω) (U : ParamSpace S) :
    sampleCompGrad μ F H W θ ω' U =
      ((1 / μ) *
        (∑ k : Fin M_U, (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k).re *
            (wirtingerCograd F W (H θ ω') k).re +
          ∑ k : Fin M_U, (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k).im *
            (I * wirtingerCograd F W (H θ ω') k).re)) • U := by
  ext i; rw [sampleCompGrad_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma sampleCompGrad_eq_cogradProj_smul (μ : ℝ)
    (F : SignalSpace M_U → SignalSpace M_U → ℝ) (H : ParamSpace S → Ω → SignalSpace M_U)
    (W : SignalSpace M_U) (θ : ParamSpace S) (ω' : Ω) (U : ParamSpace S) :
    sampleCompGrad μ F H W θ ω' U =
      ((2 * μ)⁻¹ * cogradProj (wirtingerCograd F W (H θ ω'))
        (H (θ + μ • U) ω' - H (θ - μ • U) ω')) • U := by
  ext i; rw [sampleCompGrad_apply, PiLp.smul_apply, smul_eq_mul, cogradProj_apply]
  simp only [PiLp.sub_apply, Complex.sub_re, Complex.sub_im]
  by_cases hμ : μ = 0 <;> [subst hμ; field_simp [hμ]]; simp

private lemma continuous_H_shift_diff {S M_U : ℕ} {Ω : Type*} (μ : ℝ)
    {H : ParamSpace S → Ω → SignalSpace M_U} (θ : ParamSpace S) {ω' : Ω}
    {L_H0 : ℝ} (hH_lip0 : LipschitzWith (Real.toNNReal L_H0) (fun θ' ↦ H θ' ω')) :
    Continuous (fun U : ParamSpace S ↦ H (θ + μ • U) ω' - H (θ - μ • U) ω') :=
  (hH_lip0.continuous.comp (continuous_const.add (continuous_id.const_smul μ))).sub
    (hH_lip0.continuous.comp (continuous_const.sub (continuous_id.const_smul μ)))

private lemma norm_H_diff_le {S M_U : ℕ} {Ω : Type*} (μ : ℝ)
    {H : ParamSpace S → Ω → SignalSpace M_U} (θ : ParamSpace S) {ω' : Ω}
    {L_H0 : ℝ} (hH_lip0 : LipschitzWith (Real.toNNReal L_H0) (fun θ' ↦ H θ' ω'))
    (U : ParamSpace S) :
    ‖H (θ + μ • U) ω' - H (θ - μ • U) ω'‖ ≤ 2 * |μ| * (Real.toNNReal L_H0 : ℝ) * ‖U‖ := by
  have h2 : ‖H (θ + μ • U) ω' - H (θ - μ • U) ω'‖ ≤
      (Real.toNNReal L_H0 : ℝ) * ‖(θ + μ • U) - (θ - μ • U)‖ := by
    simpa [dist_eq_norm] using hH_lip0.dist_le_mul (θ + μ • U) (θ - μ • U)
  have h3 : (θ + μ • U) - (θ - μ • U) = (2 * μ) • U := by ext j; simp; ring
  rw [h3, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos] at h2
  exact h2.trans_eq (by ring)

private lemma integrable_coord_diff_stdGaussian {S M_U : ℕ} {Ω : Type*} (μ : ℝ)
    {H : ParamSpace S → Ω → SignalSpace M_U} (θ : ParamSpace S) {ω' : Ω}
    {L_H0 : ℝ} (hH_lip0 : LipschitzWith (Real.toNNReal L_H0) (fun θ' ↦ H θ' ω'))
    (i : Fin S) (k : Fin M_U) :
    Integrable (fun U : ParamSpace S ↦ (U i : ℂ) * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k))
      (stdGaussian (ParamSpace S)) := by
  have hcont : Continuous (fun U : ParamSpace S ↦
      (U i : ℂ) * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k)) :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)).mul
      ((PiLp.continuous_apply 2 _ k).comp (continuous_H_shift_diff μ θ hH_lip0))
  refine ((integrable_norm_pow_stdGaussian S 2).const_mul
      (2 * |μ| * (Real.toNNReal L_H0 : ℝ))).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun U ↦ ?_)
  have hUi : |U i| ≤ ‖U‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le U i
  have hΔk := (PiLp.norm_apply_le (H (θ + μ • U) ω' - H (θ - μ • U) ω') k).trans
    (norm_H_diff_le μ θ hH_lip0 U)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |U i| * ‖H (θ + μ • U) ω' k - H (θ - μ • U) ω' k‖
      ≤ ‖U‖ * (2 * |μ| * (Real.toNNReal L_H0 : ℝ) * ‖U‖) :=
        mul_le_mul hUi hΔk (norm_nonneg _) (norm_nonneg _)
    _ = 2 * |μ| * (Real.toNNReal L_H0 : ℝ) * ‖U‖ ^ 2 := by ring

private lemma norm_sampleCompGrad_le_raw {S M_U : ℕ} {Ω : Type*} (μ : ℝ)
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {H : ParamSpace S → Ω → SignalSpace M_U}
    {W : SignalSpace M_U} (θ : ParamSpace S) {ω' : Ω}
    {L_H0 : ℝ} (hH_lip0 : LipschitzWith (Real.toNNReal L_H0) (fun θ' ↦ H θ' ω'))
    (U : ParamSpace S) :
    ‖sampleCompGrad μ F H W θ ω' U‖ ≤
      2 * ‖wirtingerCograd F W (H θ ω')‖ * (Real.toNNReal L_H0 : ℝ) * ‖U‖ ^ 2 := by
  let c := wirtingerCograd F W (H θ ω')
  rw [sampleCompGrad_eq_cogradProj_smul, norm_smul, Real.norm_eq_abs, abs_mul]
  have hc : |cogradProj c (H (θ + μ • U) ω' - H (θ - μ • U) ω')| ≤
      2 * ‖c‖ * ‖H (θ + μ • U) ω' - H (θ - μ • U) ω'‖ :=
    ((cogradProj c).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_cogradProj_le c) (norm_nonneg _))
  by_cases hμ : μ = 0
  · subst hμ; simp only [mul_zero, inv_zero, abs_zero, zero_mul]; positivity
  · have hμinv : |(2 * μ)⁻¹| * (2 * |μ|) = 1 := by
      rw [abs_inv, abs_mul, abs_of_pos two_pos]; field_simp [abs_ne_zero.2 hμ]
    have hΔ := norm_H_diff_le μ θ hH_lip0 U
    calc |(2 * μ)⁻¹| * |cogradProj c (H (θ + μ • U) ω' - H (θ - μ • U) ω')| * ‖U‖
        ≤ |(2 * μ)⁻¹| * (2 * ‖c‖ * (2 * |μ| * (Real.toNNReal L_H0 : ℝ) * ‖U‖)) * ‖U‖ := by
          gcongr; exact hc.trans (mul_le_mul_of_nonneg_left hΔ (by positivity))
      _ = (|(2 * μ)⁻¹| * (2 * |μ|)) * (2 * ‖c‖ * (Real.toNNReal L_H0 : ℝ) * ‖U‖ ^ 2) := by ring
      _ = 2 * ‖c‖ * (Real.toNNReal L_H0 : ℝ) * ‖U‖ ^ 2 := by rw [hμinv, one_mul]

private lemma integrable_sampleCompGrad_stdGaussian {S M_U : ℕ} {Ω : Type*} (μ : ℝ)
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {H : ParamSpace S → Ω → SignalSpace M_U}
    {W : SignalSpace M_U} (θ : ParamSpace S) {ω' : Ω}
    {L_H0 : ℝ} (hH_lip0 : LipschitzWith (Real.toNNReal L_H0) (fun θ' ↦ H θ' ω')) :
    Integrable (fun U : ParamSpace S ↦ sampleCompGrad μ F H W θ ω' U)
      (stdGaussian (ParamSpace S)) := by
  have hcont : Continuous (fun U : ParamSpace S ↦ sampleCompGrad μ F H W θ ω' U) := by
    simp_rw [sampleCompGrad_eq_cogradProj_smul]
    exact (continuous_const.mul ((cogradProj _).continuous.comp
      (continuous_H_shift_diff μ θ hH_lip0))).smul continuous_id
  exact ((integrable_norm_pow_stdGaussian S 2).const_mul _).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun U ↦ norm_sampleCompGrad_le_raw μ θ hH_lip0 U)

/-- Exact identity between the expectation of the sample estimator `D_μ(θ, ω', U; W)` over `U`
and the zeroth-order compositional gradient `∇_θ^μ F(W, H(θ, ω'))`. -/
theorem integral_sampleCompGrad_eq_zoCompGrad
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {H : ParamSpace S → Ω → SignalSpace M_U}
    {W : SignalSpace M_U} {θ : ParamSpace S} {ω' : Ω}
    {L_H0 : ℝ} (hH_lip0 : LipschitzWith (Real.toNNReal L_H0) (fun θ' ↦ H θ' ω')) (μ : ℝ) :
    ∫ U : ParamSpace S, sampleCompGrad μ F H W θ ω' U ∂(stdGaussian (ParamSpace S)) =
      zoCompGrad μ F H W θ ω' := by
  ext i
  have hproj : (∫ U : ParamSpace S, sampleCompGrad μ F H W θ ω' U
        ∂(stdGaussian (ParamSpace S))) i =
      ∫ U : ParamSpace S, sampleCompGrad μ F H W θ ω' U i ∂(stdGaussian (ParamSpace S)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (integrable_sampleCompGrad_stdGaussian μ θ hH_lip0)).symm
  rw [hproj, zoCompGrad_apply]
  simp_rw [sampleCompGrad_apply]
  have hint_proj : ∀ (φ : ℂ →L[ℝ] ℝ) (k : Fin M_U), Integrable
      (fun U : ParamSpace S ↦ U i * φ (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k))
      (stdGaussian (ParamSpace S)) := fun φ k ↦
    (φ.integrable_comp (integrable_coord_diff_stdGaussian μ θ hH_lip0 i k)).congr
      (ae_of_all _ fun U ↦ by dsimp only; rw [← Complex.real_smul, map_smul, smul_eq_mul])
  have hint_re : ∀ k, Integrable (fun U : ParamSpace S ↦
      U i * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k).re) (stdGaussian (ParamSpace S)) :=
    fun k ↦ hint_proj Complex.reCLM k
  have hint_im : ∀ k, Integrable (fun U : ParamSpace S ↦
      U i * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k).im) (stdGaussian (ParamSpace S)) :=
    fun k ↦ hint_proj Complex.imCLM k
  have heq : (fun U : ParamSpace S ↦ (1 / μ) * U i *
        (∑ k : Fin M_U, (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k).re *
            (wirtingerCograd F W (H θ ω') k).re +
          ∑ k : Fin M_U, (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k).im *
            (I * wirtingerCograd F W (H θ ω') k).re)) =
      fun U ↦ (1 / μ) *
        (∑ k : Fin M_U, (wirtingerCograd F W (H θ ω') k).re *
            (U i * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k).re) +
          ∑ k : Fin M_U, (I * wirtingerCograd F W (H θ ω') k).re *
            (U i * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k).im)) := by
    ext U; simp_rw [mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by ring)
      (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [heq, integral_const_mul, integral_add
    (integrable_finsetSum _ fun k _ ↦ (hint_re k).const_mul _)
    (integrable_finsetSum _ fun k _ ↦ (hint_im k).const_mul _),
    integral_finsetSum _ fun k _ ↦ (hint_re k).const_mul _,
    integral_finsetSum _ fun k _ ↦ (hint_im k).const_mul _]
  simp_rw [integral_const_mul]
  have hcomm : ∀ (φ : ℂ →L[ℝ] ℝ) (k : Fin M_U),
      (∫ U : ParamSpace S, U i * φ (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k)
        ∂(stdGaussian (ParamSpace S))) =
      φ (∫ U : ParamSpace S, (U i : ℂ) * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k)
        ∂(stdGaussian (ParamSpace S))) := fun φ k ↦ by
    rw [← φ.integral_comp_comm (integrable_coord_diff_stdGaussian μ θ hH_lip0 i k)]
    exact integral_congr_ae (ae_of_all _ fun U ↦ by
      dsimp only; rw [← Complex.real_smul, map_smul, smul_eq_mul])
  have hre : ∀ k, (∫ U : ParamSpace S, U i * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k).re
      ∂(stdGaussian (ParamSpace S))) = (∫ U : ParamSpace S,
        (U i : ℂ) * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k) ∂(stdGaussian (ParamSpace S))).re :=
    fun k ↦ hcomm Complex.reCLM k
  have him : ∀ k, (∫ U : ParamSpace S, U i * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k).im
      ∂(stdGaussian (ParamSpace S))) = (∫ U : ParamSpace S,
        (U i : ℂ) * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k) ∂(stdGaussian (ParamSpace S))).im :=
    fun k ↦ hcomm Complex.imCLM k
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
  simp_rw [hre, him, zoChannelJacRe_apply, zoChannelJacIm_apply]
  by_cases hμ : μ = 0
  · subst hμ; simp
  · exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by field_simp [hμ])
      (Finset.sum_congr rfl fun k _ ↦ by field_simp [hμ])

private lemma stein_diff_integral_coord {S : ℕ} {g : ParamSpace S → ℝ} {K : ℝ≥0}
    (hg_diff : Differentiable ℝ g) (hg_lip : LipschitzWith K g)
    (θ : ParamSpace S) {μ : ℝ} (hμ : μ ≠ 0) (i : Fin S) :
    (2 * μ)⁻¹ * ∫ U : ParamSpace S, U i * (g (θ + μ • U) - g (θ - μ • U))
        ∂(stdGaussian (ParamSpace S)) =
      (1 / 2 : ℝ) * ∫ U : ParamSpace S,
        (fderiv ℝ g (θ + μ • U) (EuclideanSpace.single i 1) +
          fderiv ℝ g (θ - μ • U) (EuclideanSpace.single i 1))
        ∂(stdGaussian (ParamSpace S)) := by
  let h₁ : ParamSpace S → ℝ := fun U ↦ g (θ + μ • U)
  let h₂ : ParamSpace S → ℝ := fun U ↦ g (θ - μ • U)
  have h1_diff : Differentiable ℝ h₁ := fun U ↦
    (hg_diff _).comp U (differentiableAt_const θ |>.add (differentiableAt_id.const_smul μ))
  have h2_diff : Differentiable ℝ h₂ := fun U ↦
    (hg_diff _).comp U (differentiableAt_const θ |>.sub (differentiableAt_id.const_smul μ))
  let K' : ℝ≥0 := Real.toNNReal |μ| * K
  have h1_lip : LipschitzWith K' h₁ := LipschitzWith.of_dist_le_mul fun U V ↦ by
    calc dist (h₁ U) (h₁ V) ≤ (K : ℝ) * dist (θ + μ • U) (θ + μ • V) := hg_lip.dist_le_mul _ _
      _ = (K' : ℝ) * dist U V := by
          simp only [K', dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
            Real.norm_eq_abs, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg _)]; ring
  have h2_lip : LipschitzWith K' h₂ := LipschitzWith.of_dist_le_mul fun U V ↦ by
    calc dist (h₂ U) (h₂ V) ≤ (K : ℝ) * dist (θ - μ • U) (θ - μ • V) := hg_lip.dist_le_mul _ _
      _ = (K' : ℝ) * dist U V := by
          simp only [K', dist_eq_norm, sub_sub_sub_cancel_left, ← smul_sub, norm_smul,
            Real.norm_eq_abs, NNReal.coe_mul, Real.coe_toNNReal _ (abs_nonneg _), norm_sub_rev]
          ring
  have hsub : (fun U : ParamSpace S ↦ U i * (g (θ + μ • U) - g (θ - μ • U))) =
      fun U ↦ U i * h₁ U - U i * h₂ U := by ext U; simp [h₁, h₂, mul_sub]
  rw [hsub, integral_sub (integrable_coord_mul_of_lipschitz h1_diff h1_lip i)
      (integrable_coord_mul_of_lipschitz h2_diff h2_lip i),
    integral_coord_mul_eq_integral_fderiv_stdGaussian h1_diff h1_lip i,
    integral_coord_mul_eq_integral_fderiv_stdGaussian h2_diff h2_lip i]
  have hdf1 : ∀ U : ParamSpace S, fderiv ℝ h₁ U (EuclideanSpace.single i 1) =
      μ * fderiv ℝ g (θ + μ • U) (EuclideanSpace.single i 1) := fun U ↦ by
    have hc1 : HasFDerivAt h₁
        ((fderiv ℝ g (θ + μ • U)).comp (μ • ContinuousLinearMap.id ℝ (ParamSpace S))) U :=
      (hg_diff _).hasFDerivAt.comp U ((hasFDerivAt_id U).const_smul μ |>.const_add θ)
    rw [hc1.fderiv, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul]
  have hdf2 : ∀ U : ParamSpace S, fderiv ℝ h₂ U (EuclideanSpace.single i 1) =
      -(μ * fderiv ℝ g (θ - μ • U) (EuclideanSpace.single i 1)) := fun U ↦ by
    have haff : HasFDerivAt (fun x : ParamSpace S ↦ θ - μ • x)
        (-(μ • ContinuousLinearMap.id ℝ (ParamSpace S))) U := by
      simpa [sub_eq_add_neg, neg_smul] using ((hasFDerivAt_id U).const_smul μ).neg.const_add θ
    have hc2 : HasFDerivAt h₂
        ((fderiv ℝ g (θ - μ • U)).comp (-(μ • ContinuousLinearMap.id ℝ (ParamSpace S)))) U :=
      (hg_diff (θ - μ • U)).hasFDerivAt.comp U haff
    rw [hc2.fderiv, ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_neg, map_smul, smul_eq_mul]
  have hcomb : (fun U : ParamSpace S ↦
        fderiv ℝ h₁ U (EuclideanSpace.single i 1) - fderiv ℝ h₂ U (EuclideanSpace.single i 1)) =
      fun U ↦ μ * (fderiv ℝ g (θ + μ • U) (EuclideanSpace.single i 1) +
        fderiv ℝ g (θ - μ • U) (EuclideanSpace.single i 1)) := funext fun U ↦ by
    rw [hdf1, hdf2]; ring
  rw [← integral_sub (integrable_fderiv_apply_of_lipschitz h1_diff h1_lip i)
      (integrable_fderiv_apply_of_lipschitz h2_diff h2_lip i), hcomb, integral_const_mul]
  field_simp [hμ]

private lemma zoChannelJac_proj_eq {S M_U : ℕ} {Ω : Type*}
    {H : ParamSpace S → Ω → SignalSpace M_U} {θ : ParamSpace S} {ω' : Ω}
    {L_H0 : ℝ} (hH_diff : Differentiable ℝ (fun θ' ↦ H θ' ω'))
    (hH_lip0 : LipschitzWith (Real.toNNReal L_H0) (fun θ' ↦ H θ' ω'))
    {μ : ℝ} (hμ : μ ≠ 0) (i : Fin S) (k : Fin M_U) (φ : ℂ →L[ℝ] ℝ)
    (hφ_bd : ∀ z : ℂ, |φ z| ≤ ‖z‖) :
    (2 * μ)⁻¹ * φ (∫ U : ParamSpace S, (U i : ℂ) * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k)
        ∂(stdGaussian (ParamSpace S))) =
      (1 / 2 : ℝ) * ∫ U : ParamSpace S,
        (φ (fderiv ℝ (fun θ' ↦ H θ' ω') (θ + μ • U) (EuclideanSpace.single i 1) k) +
          φ (fderiv ℝ (fun θ' ↦ H θ' ω') (θ - μ • U) (EuclideanSpace.single i 1) k))
        ∂(stdGaussian (ParamSpace S)) := by
  have hcomm : φ (∫ U : ParamSpace S, (U i : ℂ) * (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k)
        ∂(stdGaussian (ParamSpace S))) =
      ∫ U : ParamSpace S, U i * φ (H (θ + μ • U) ω' k - H (θ - μ • U) ω' k)
        ∂(stdGaussian (ParamSpace S)) := by
    rw [← φ.integral_comp_comm (integrable_coord_diff_stdGaussian μ θ hH_lip0 i k)]
    exact integral_congr_ae (ae_of_all _ fun U ↦ by
      dsimp only; rw [← Complex.real_smul, map_smul, smul_eq_mul])
  rw [hcomm]
  let g : ParamSpace S → ℝ := fun x ↦ φ (H x ω' k)
  have hg_diff : Differentiable ℝ g := fun x ↦
    φ.differentiableAt.comp x
      (((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).differentiableAt.comp x (hH_diff x))
  have hg_lip : LipschitzWith (Real.toNNReal L_H0) g := LipschitzWith.of_dist_le_mul fun x y ↦ by
    calc dist (g x) (g y) = |φ ((H x ω' - H y ω') k)| := by simp [g, Real.dist_eq, ← map_sub]
      _ ≤ ‖(H x ω' - H y ω') k‖ := hφ_bd _
      _ ≤ ‖H x ω' - H y ω'‖ := PiLp.norm_apply_le _ k
      _ ≤ (Real.toNNReal L_H0 : ℝ) * ‖x - y‖ := by
          simpa [dist_eq_norm] using hH_lip0.dist_le_mul x y
  have hderiv : ∀ x : ParamSpace S, fderiv ℝ g x (EuclideanSpace.single i 1) =
      φ (fderiv ℝ (fun θ' ↦ H θ' ω') x (EuclideanSpace.single i 1) k) := fun x ↦ by
    have hcg : HasFDerivAt g (φ.comp (((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).comp
        (fderiv ℝ (fun θ' ↦ H θ' ω') x))) x :=
      φ.hasFDerivAt.comp x
        (((EuclideanSpace.proj (𝕜 := ℂ) k).restrictScalars ℝ).hasFDerivAt.comp x
          (hH_diff x).hasFDerivAt)
    rw [hcg.fderiv]; rfl
  simpa only [g, map_sub, hderiv] using stein_diff_integral_coord hg_diff hg_lip θ hμ i

/-- Stein integration by parts representation of `zoChannelJacRe`. -/
theorem zoChannelJacRe_eq_integral_channelJacRe
    {H : ParamSpace S → Ω → SignalSpace M_U} {θ : ParamSpace S} {ω' : Ω}
    {L_H0 : ℝ} (hH_diff : Differentiable ℝ (fun θ' ↦ H θ' ω'))
    (hH_lip0 : LipschitzWith (Real.toNNReal L_H0) (fun θ' ↦ H θ' ω'))
    {μ : ℝ} (hμ : μ ≠ 0) (i : Fin S) (k : Fin M_U) :
    zoChannelJacRe μ H θ ω' i k =
      (1 / 2 : ℝ) * ∫ U : ParamSpace S,
        (channelJacRe H (θ + μ • U) ω' i k + channelJacRe H (θ - μ • U) ω' i k)
        ∂(stdGaussian (ParamSpace S)) := by
  rw [zoChannelJacRe_apply]
  simpa [Complex.reCLM_apply, channelJacRe_apply] using
    zoChannelJac_proj_eq hH_diff hH_lip0 hμ i k Complex.reCLM Complex.abs_re_le_norm

/-- Stein integration by parts representation of `zoChannelJacIm`. -/
theorem zoChannelJacIm_eq_integral_channelJacIm
    {H : ParamSpace S → Ω → SignalSpace M_U} {θ : ParamSpace S} {ω' : Ω}
    {L_H0 : ℝ} (hH_diff : Differentiable ℝ (fun θ' ↦ H θ' ω'))
    (hH_lip0 : LipschitzWith (Real.toNNReal L_H0) (fun θ' ↦ H θ' ω'))
    {μ : ℝ} (hμ : μ ≠ 0) (i : Fin S) (k : Fin M_U) :
    zoChannelJacIm μ H θ ω' i k =
      (1 / 2 : ℝ) * ∫ U : ParamSpace S,
        (channelJacIm H (θ + μ • U) ω' i k + channelJacIm H (θ - μ • U) ω' i k)
        ∂(stdGaussian (ParamSpace S)) := by
  rw [zoChannelJacIm_apply]
  simpa [Complex.imCLM_apply, channelJacIm_apply] using
    zoChannelJac_proj_eq hH_diff hH_lip0 hμ i k Complex.imCLM Complex.abs_im_le_norm

/-- Pointwise smoothing bias bound for the zeroth-order compositional gradient:
`‖∇_θ^μ F(W, H(θ, ω')) - compGrad F H W θ ω'‖ ≤ 2 μ B_F L_{H,1} √S`. -/
theorem norm_zoCompGrad_sub_compGrad_le
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {H : ParamSpace S → Ω → SignalSpace M_U}
    {W : SignalSpace M_U} {θ : ParamSpace S} {ω' : Ω} {L_H0 L_H1 B_F μ : ℝ}
    (hμ : 0 < μ) (hH_diff : Differentiable ℝ (fun θ' ↦ H θ' ω'))
    (hH_lip0 : LipschitzWith (Real.toNNReal L_H0) (fun θ' ↦ H θ' ω'))
    (hH_lip1 : LipschitzWith (Real.toNNReal L_H1) (fderiv ℝ (fun θ' ↦ H θ' ω')))
    (hL1 : 0 ≤ L_H1) (hB_F : ‖wirtingerCograd F W (H θ ω')‖ ≤ B_F) :
    ‖zoCompGrad μ F H W θ ω' - compGrad F H W θ ω'‖ ≤ 2 * μ * B_F * L_H1 * √(S : ℝ) := by
  let c := wirtingerCograd F W (H θ ω')
  let ℓ : SignalSpace M_U →L[ℝ] ℝ := cogradProj c
  let ψ : ParamSpace S → ℝ := fun x ↦ ℓ (H x ω')
  let toDualSymm := (InnerProductSpace.toDual ℝ (ParamSpace S)).symm
  let g : ParamSpace S → ParamSpace S := fun x ↦
    toDualSymm (ℓ.comp (fderiv ℝ (fun θ' ↦ H θ' ω') x))
  have hψ_diff : Differentiable ℝ ψ := fun x ↦ ℓ.differentiableAt.comp x (hH_diff x)
  have hfderiv_ψ : ∀ x : ParamSpace S, fderiv ℝ ψ x = ℓ.comp (fderiv ℝ (fun θ' ↦ H θ' ω') x) :=
    fun x ↦ (ℓ.hasFDerivAt.comp x (hH_diff x).hasFDerivAt).fderiv
  have hg_lip : ∀ x y : ParamSpace S, ‖g x - g y‖ ≤ 2 * B_F * L_H1 * ‖x - y‖ := fun x y ↦ by
    rw [← map_sub, LinearIsometryEquiv.norm_map, ← ContinuousLinearMap.comp_sub]
    calc ‖ℓ.comp (fderiv ℝ (fun θ' ↦ H θ' ω') x - fderiv ℝ (fun θ' ↦ H θ' ω') y)‖
        ≤ ‖ℓ‖ * ‖fderiv ℝ (fun θ' ↦ H θ' ω') x - fderiv ℝ (fun θ' ↦ H θ' ω') y‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * B_F) * ((Real.toNNReal L_H1 : ℝ) * ‖x - y‖) :=
          mul_le_mul ((norm_cogradProj_le c).trans (by gcongr))
            (by simpa [dist_eq_norm] using hH_lip1.dist_le_mul x y)
            (norm_nonneg _) (by have := (norm_nonneg c).trans hB_F; positivity)
      _ = 2 * B_F * L_H1 * ‖x - y‖ := by rw [Real.coe_toNNReal _ hL1]; ring
  have hg_cont : Continuous g := toDualSymm.continuous.comp
    (Continuous.clm_comp (continuous_const (y := ℓ)) hH_lip1.continuous)
  let errFun : ParamSpace S → ParamSpace S := fun U ↦
    (1 / 2 : ℝ) • ((g (θ + μ • U) - g θ) + (g (θ - μ • U) - g θ))
  have herr_cont : Continuous errFun :=
    (((hg_cont.comp (continuous_const.add (continuous_id.const_smul μ))).sub continuous_const).add
      ((hg_cont.comp (continuous_const.sub (continuous_id.const_smul μ))).sub
        continuous_const)).const_smul (1 / 2 : ℝ)
  have herr_norm : ∀ U : ParamSpace S, ‖errFun U‖ ≤ 2 * μ * B_F * L_H1 * ‖U‖ := fun U ↦ by
    have h1 := hg_lip (θ + μ • U) θ; have h2 := hg_lip (θ - μ • U) θ
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ.le] at h1
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hμ.le] at h2
    calc ‖errFun U‖ = (1 / 2 : ℝ) * ‖(g (θ + μ • U) - g θ) + (g (θ - μ • U) - g θ)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (‖g (θ + μ • U) - g θ‖ + ‖g (θ - μ • U) - g θ‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (2 * B_F * L_H1 * (μ * ‖U‖) + 2 * B_F * L_H1 * (μ * ‖U‖)) := by gcongr
      _ = 2 * μ * B_F * L_H1 * ‖U‖ := by ring
  have herr_int : Integrable errFun (stdGaussian (ParamSpace S)) :=
    ((integrable_norm_pow_stdGaussian S 1).const_mul (2 * μ * B_F * L_H1)).mono'
      herr_cont.aestronglyMeasurable (ae_of_all _ fun U ↦ by simpa [pow_one] using herr_norm U)
  have hvec_eq : zoCompGrad μ F H W θ ω' - compGrad F H W θ ω' =
      ∫ U : ParamSpace S, errFun U ∂(stdGaussian (ParamSpace S)) := by
    ext i
    have hproj : (∫ U : ParamSpace S, errFun U ∂(stdGaussian (ParamSpace S))) i =
        ∫ U : ParamSpace S, errFun U i ∂(stdGaussian (ParamSpace S)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm herr_int).symm
    rw [PiLp.sub_apply, hproj]
    have hg_coord : ∀ x : ParamSpace S, g x i = fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
      fun x ↦ by
        have hinner : ⟪g x, EuclideanSpace.single i (1 : ℝ)⟫ =
            fderiv ℝ ψ x (EuclideanSpace.single i (1 : ℝ)) := by simp [g, toDualSymm, hfderiv_ψ x]
        rw [← hinner, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    have hcomp_eq : compGrad F H W θ ω' i = g θ i := by
      rw [compGrad_apply, hg_coord θ, hfderiv_ψ θ, ContinuousLinearMap.comp_apply,
        cogradProj_apply]
      simp [c, channelJacRe_apply, channelJacIm_apply]
    have hψ_lip : LipschitzWith (Real.toNNReal (2 * ‖c‖) * Real.toNNReal L_H0) ψ :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        calc dist (ψ x) (ψ y) = ‖ℓ (H x ω' - H y ω')‖ := by simp [ψ, Real.dist_eq, map_sub]
          _ ≤ ‖ℓ‖ * ‖H x ω' - H y ω'‖ := ℓ.le_opNorm _
          _ ≤ (2 * ‖c‖) * ((Real.toNNReal L_H0 : ℝ) * ‖x - y‖) := mul_le_mul
              (norm_cogradProj_le c) (by simpa [dist_eq_norm] using hH_lip0.dist_le_mul x y)
              (norm_nonneg _) (by positivity)
          _ = ((Real.toNNReal (2 * ‖c‖) * Real.toNNReal L_H0 : ℝ≥0) : ℝ) * dist x y := by
              rw [NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg zero_le_two (norm_nonneg c)),
                dist_eq_norm]; ring
    have hzo_eq : zoCompGrad μ F H W θ ω' i =
        (1 / 2 : ℝ) * ∫ U : ParamSpace S, (g (θ + μ • U) i + g (θ - μ • U) i)
          ∂(stdGaussian (ParamSpace S)) := by
      have hproj2 : (∫ U : ParamSpace S, sampleCompGrad μ F H W θ ω' U
            ∂(stdGaussian (ParamSpace S))) i =
          ∫ U : ParamSpace S, sampleCompGrad μ F H W θ ω' U i ∂(stdGaussian (ParamSpace S)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
          (integrable_sampleCompGrad_stdGaussian μ θ hH_lip0)).symm
      rw [← integral_sampleCompGrad_eq_zoCompGrad hH_lip0 μ, hproj2]
      have hsc : (fun U : ParamSpace S ↦ sampleCompGrad μ F H W θ ω' U i) =
          fun U ↦ (2 * μ)⁻¹ * (U i * (ψ (θ + μ • U) - ψ (θ - μ • U))) := funext fun U ↦ by
        rw [sampleCompGrad_eq_cogradProj_smul, PiLp.smul_apply, smul_eq_mul]
        simp only [ψ, ℓ, c, map_sub]; ring
      rw [hsc, integral_const_mul, stein_diff_integral_coord hψ_diff hψ_lip θ hμ.ne' i]
      simp_rw [← hg_coord]
    have hg_int : Integrable (fun U : ParamSpace S ↦ g (θ + μ • U) i + g (θ - μ • U) i)
        (stdGaussian (ParamSpace S)) := by
      have hcoord : Integrable (fun U : ParamSpace S ↦
          (1 / 2 : ℝ) * ((g (θ + μ • U) i - g θ i) + (g (θ - μ • U) i - g θ i)))
          (stdGaussian (ParamSpace S)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp herr_int).congr
          (ae_of_all _ fun U ↦ by
            simp [errFun, smul_eq_mul, PiLp.add_apply, PiLp.sub_apply]; ring)
      exact ((hcoord.const_mul 2).add (integrable_const (2 * g θ i))).congr
        (ae_of_all _ fun U ↦ by simp only [Pi.add_apply]; ring)
    rw [hzo_eq, hcomp_eq]
    have hsub_eq : (1 / 2 : ℝ) * ∫ U : ParamSpace S, (g (θ + μ • U) i + g (θ - μ • U) i)
          ∂(stdGaussian (ParamSpace S)) - g θ i =
        (1 / 2 : ℝ) * (∫ U : ParamSpace S, (g (θ + μ • U) i + g (θ - μ • U) i)
            ∂(stdGaussian (ParamSpace S)) -
          ∫ _ : ParamSpace S, 2 * g θ i ∂(stdGaussian (ParamSpace S))) := by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]; ring
    rw [hsub_eq, ← integral_sub hg_int (integrable_const _), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun U ↦ by simp [errFun, smul_eq_mul]; ring)
  rw [hvec_eq]
  have hB0 : 0 ≤ B_F := (norm_nonneg c).trans hB_F
  calc ‖∫ U : ParamSpace S, errFun U ∂(stdGaussian (ParamSpace S))‖
      ≤ ∫ U : ParamSpace S, ‖errFun U‖ ∂(stdGaussian (ParamSpace S)) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ U : ParamSpace S, (2 * μ * B_F * L_H1) * ‖U‖ ∂(stdGaussian (ParamSpace S)) :=
        integral_mono herr_int.norm ((integrable_norm_pow_stdGaussian S 1).const_mul
          (2 * μ * B_F * L_H1) |>.congr (ae_of_all _ fun U ↦ by simp [pow_one]))
          fun U ↦ by simpa [mul_assoc] using herr_norm U
    _ = (2 * μ * B_F * L_H1) * ∫ U : ParamSpace S, ‖U‖ ∂(stdGaussian (ParamSpace S)) :=
        integral_const_mul _ _
    _ ≤ (2 * μ * B_F * L_H1) * √(S : ℝ) := by gcongr; exact integral_norm_stdGaussian_le S
    _ = 2 * μ * B_F * L_H1 * √(S : ℝ) := by ring

/-- Pointwise bias bound for the `U`-expectation of the sample gradient `D_μ(θ, ω', U; W)`. -/
theorem norm_integral_U_sampleCompGrad_sub_compGrad_le
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {H : ParamSpace S → Ω → SignalSpace M_U}
    {W : SignalSpace M_U} {θ : ParamSpace S} {ω' : Ω} {L_H0 L_H1 B_F μ : ℝ}
    (hμ : 0 < μ) (hH_diff : Differentiable ℝ (fun θ' ↦ H θ' ω'))
    (hH_lip0 : LipschitzWith (Real.toNNReal L_H0) (fun θ' ↦ H θ' ω'))
    (hH_lip1 : LipschitzWith (Real.toNNReal L_H1) (fderiv ℝ (fun θ' ↦ H θ' ω')))
    (hL1 : 0 ≤ L_H1) (hB_F : ‖wirtingerCograd F W (H θ ω')‖ ≤ B_F) :
    ‖(∫ U : ParamSpace S, sampleCompGrad μ F H W θ ω' U ∂(stdGaussian (ParamSpace S))) -
        compGrad F H W θ ω'‖ ≤ 2 * μ * B_F * L_H1 * √(S : ℝ) := by
  rw [integral_sampleCompGrad_eq_zoCompGrad hH_lip0 μ]
  exact norm_zoCompGrad_sub_compGrad_le hμ hH_diff hH_lip0 hH_lip1 hL1 hB_F

/-- Pointwise quadratic bound for the two-point sample estimator:
`‖D_μ(θ, ω', U; W)‖^2 ≤ 4 B_F^2 L_{H,0}^2 ‖U‖^4`. -/
theorem norm_sq_sampleCompGrad_le
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {H : ParamSpace S → Ω → SignalSpace M_U}
    {W : SignalSpace M_U} {θ : ParamSpace S} {ω' : Ω} {U : ParamSpace S}
    {L_H0 B_F μ : ℝ}
    (hH_lip0 : LipschitzWith (Real.toNNReal L_H0) (fun θ' ↦ H θ' ω'))
    (hL0 : 0 ≤ L_H0) (hB_F : ‖wirtingerCograd F W (H θ ω')‖ ≤ B_F) :
    ‖sampleCompGrad μ F H W θ ω' U‖ ^ 2 ≤ 4 * B_F ^ 2 * L_H0 ^ 2 * ‖U‖ ^ 4 := by
  have hB0 : 0 ≤ B_F := (norm_nonneg _).trans hB_F
  have hnorm_le : ‖sampleCompGrad μ F H W θ ω' U‖ ≤ 2 * B_F * L_H0 * ‖U‖ ^ 2 := by
    have hraw := norm_sampleCompGrad_le_raw (F := F) (W := W) μ θ hH_lip0 U
    rw [Real.coe_toNNReal _ hL0] at hraw; exact hraw.trans (by gcongr)
  calc ‖sampleCompGrad μ F H W θ ω' U‖ ^ 2 ≤ (2 * B_F * L_H0 * ‖U‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = 4 * B_F ^ 2 * L_H0 ^ 2 * ‖U‖ ^ 4 := by ring

/-- Pointwise second-moment bound over `U ~ stdGaussian (ParamSpace S)`:
`𝔼_U[‖D_μ(θ, ω', U; W)‖^2] ≤ 4 B_F^2 L_{H,0}^2 (S^2 + 2 S)`. -/
theorem integral_norm_sq_sampleCompGrad_le
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} {H : ParamSpace S → Ω → SignalSpace M_U}
    {W : SignalSpace M_U} {θ : ParamSpace S} {ω' : Ω}
    {L_H0 B_F μ : ℝ}
    (hH_lip0 : LipschitzWith (Real.toNNReal L_H0) (fun θ' ↦ H θ' ω'))
    (hL0 : 0 ≤ L_H0) (hB_F : ‖wirtingerCograd F W (H θ ω')‖ ≤ B_F) :
    ∫ U : ParamSpace S, ‖sampleCompGrad μ F H W θ ω' U‖ ^ 2 ∂(stdGaussian (ParamSpace S)) ≤
      4 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ)) := by
  have hcont : Continuous (fun U : ParamSpace S ↦ ‖sampleCompGrad μ F H W θ ω' U‖ ^ 2) := by
    simp_rw [sampleCompGrad_eq_cogradProj_smul]
    exact ((continuous_const.mul ((cogradProj _).continuous.comp
      (continuous_H_shift_diff μ θ hH_lip0))).smul continuous_id).norm.pow 2
  have hint : Integrable (fun U : ParamSpace S ↦ ‖sampleCompGrad μ F H W θ ω' U‖ ^ 2)
      (stdGaussian (ParamSpace S)) :=
    ((integrable_norm_pow_stdGaussian S 4).const_mul (4 * B_F ^ 2 * L_H0 ^ 2)).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun U ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact norm_sq_sampleCompGrad_le hH_lip0 hL0 hB_F)
  calc ∫ U : ParamSpace S, ‖sampleCompGrad μ F H W θ ω' U‖ ^ 2 ∂(stdGaussian (ParamSpace S))
      ≤ ∫ U : ParamSpace S, (4 * B_F ^ 2 * L_H0 ^ 2) * ‖U‖ ^ 4 ∂(stdGaussian (ParamSpace S)) :=
        integral_mono hint ((integrable_norm_pow_stdGaussian S 4).const_mul _) fun U ↦
          norm_sq_sampleCompGrad_le hH_lip0 hL0 hB_F
    _ = (4 * B_F ^ 2 * L_H0 ^ 2) * ∫ U : ParamSpace S, ‖U‖ ^ 4 ∂(stdGaussian (ParamSpace S)) :=
        integral_const_mul _ _
    _ = 4 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ)) := by
        rw [integral_norm_pow_four_stdGaussian]

end PointwiseBounds

/-! ### 5. Sample-Gradient Variance, Unbiasedness, and Smoothing Bias -/

section Lemma3

variable {S M_U : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

private lemma continuous_wirtingerCograd {M_U : ℕ}
    {F : SignalSpace M_U → SignalSpace M_U → ℝ} (hF : ContDiff ℝ 2 (Function.uncurry F)) :
    Continuous (fun p : SignalSpace M_U × SignalSpace M_U ↦ wirtingerCograd F p.1 p.2) := by
  have hf_cont := hF.continuous_fderiv (by decide)
  have hf_diff : ∀ W z, DifferentiableAt ℝ (Function.uncurry F) (W, z) :=
    fun W z ↦ hF.differentiable (by decide) (W, z)
  have hcoord : ∀ k : Fin M_U, Continuous (fun p : SignalSpace M_U × SignalSpace M_U ↦
      wirtingerCograd F p.1 p.2 k) := fun k ↦ by
    have heq : (fun p : SignalSpace M_U × SignalSpace M_U ↦ wirtingerCograd F p.1 p.2 k) =
        fun p ↦ (2⁻¹ : ℂ) *
          (((fderiv ℝ (Function.uncurry F) p (0, EuclideanSpace.single k (1 : ℂ)) : ℝ) : ℂ) -
            I * ((fderiv ℝ (Function.uncurry F) p
              (0, EuclideanSpace.single k (I : ℂ)) : ℝ) : ℂ)) := funext fun p ↦ by
      rw [wirtingerCograd_apply, TauCeti.wirtingerDeriv_apply]
      have hpair : ∀ v : SignalSpace M_U, fderiv ℝ (fun w ↦ (F p.1 w : ℂ)) p.2 v =
          ((fderiv ℝ (Function.uncurry F) p (0, v) : ℝ) : ℂ) := fun v ↦ by
        have hcomp : HasFDerivAt (fun w : SignalSpace M_U ↦ (F p.1 w : ℂ))
            (Complex.ofRealCLM.comp ((fderiv ℝ (Function.uncurry F) p).comp
              (ContinuousLinearMap.inr ℝ (SignalSpace M_U) (SignalSpace M_U)))) p.2 :=
          Complex.ofRealCLM.hasFDerivAt.comp p.2
            ((hf_diff p.1 p.2).hasFDerivAt.comp p.2
              ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)))
        rw [hcomp.fderiv]; rfl
      have hsingle : (I : ℂ) • EuclideanSpace.single k (1 : ℂ) =
          EuclideanSpace.single k (I : ℂ) := by ext j; simp [PiLp.single_apply]
      rw [hpair, hsingle, hpair, smul_eq_mul, smul_eq_mul]
    rw [heq]
    refine continuous_const.mul ((Complex.continuous_ofReal.comp
      ((ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single k (1 : ℂ))).continuous.comp
        hf_cont)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((ContinuousLinearMap.apply ℝ ℝ (0, EuclideanSpace.single k (I : ℂ))).continuous.comp
          hf_cont))))
  exact (PiLp.continuous_toLp 2 (fun _ : Fin M_U ↦ ℂ)).comp (continuous_pi hcoord)

private lemma paramSpace_eq_sum_single {α : Type*} {S : ℕ} (v : α → ParamSpace S) :
    v = fun a ↦ ∑ i : Fin S, v a i • EuclideanSpace.single i (1 : ℝ) := funext fun a ↦ by
  ext j
  have hsum_j : ∀ (s : Finset (Fin S)) (f : Fin S → ParamSpace S),
      (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := fun s f ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih => simp [Finset.sum_insert hx, ih]
  rw [hsum_j Finset.univ]; simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [hij.symm])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp

private lemma aestronglyMeasurable_cograd_sum {α : Type*} [MeasurableSpace α] {μ_m : Measure α}
    {M_U : ℕ} {v c : α → SignalSpace M_U}
    (hv : AEStronglyMeasurable v μ_m) (hc : AEStronglyMeasurable c μ_m) :
    AEStronglyMeasurable (fun a ↦
      ∑ k : Fin M_U, (v a k).re * (c a k).re + ∑ k : Fin M_U, (v a k).im * (I * c a k).re)
      μ_m :=
  (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
    (Complex.continuous_re.comp_aestronglyMeasurable
      ((PiLp.continuous_apply 2 _ k).comp_aestronglyMeasurable hv)).mul
      (Complex.continuous_re.comp_aestronglyMeasurable
        ((PiLp.continuous_apply 2 _ k).comp_aestronglyMeasurable hc))).add
    (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      (Complex.continuous_im.comp_aestronglyMeasurable
        ((PiLp.continuous_apply 2 _ k).comp_aestronglyMeasurable hv)).mul
        (Complex.continuous_re.comp_aestronglyMeasurable ((continuous_const.mul
          (PiLp.continuous_apply 2 _ k)).comp_aestronglyMeasurable hc)))

section SharedAssumptions

variable {F : SignalSpace M_U → SignalSpace M_U → ℝ} {W_set : Set (SignalSpace M_U)}
  {Θ U : Set (ParamSpace S)} {H : ParamSpace S → Ω → SignalSpace M_U}
  {P : Measure Ξ} {ω : Ξ → Ω} {B_H L_H0 L_H1 : ℝ} {ρtilde : Ω → ℝ}

private lemma aestronglyMeasurable_H_shift_prod
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    (θ : ParamSpace S) (c : ℝ) :
    AEStronglyMeasurable (fun p : Ξ × ParamSpace S ↦ H (θ + c • p.2) (ω p.1))
      (P.prod (stdGaussian (ParamSpace S))) := by
  refine AEStronglyMeasurable.apply_of_forall_of_continuousAt
    (u := Prod.snd) measurable_snd.aestronglyMeasurable
    (g := fun (p : Ξ × ParamSpace S) (V : ParamSpace S) ↦ H (θ + c • V) (ω p.1))
    (fun V ↦ (((hA.hH_meas (θ + c • V)).comp hA.hω_meas).comp
      measurable_fst).aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst (μ := P)
      (ν := stdGaussian (ParamSpace S)) |>.ae hA.hH_lip0] with p hp
  exact (hp.continuous.comp (continuous_const.add (continuous_id.const_smul c))).continuousAt

private lemma aestronglyMeasurable_sampleCompGrad_prod
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (θ : ParamSpace S) (μ : ℝ) :
    AEStronglyMeasurable
      (fun p : Ξ × ParamSpace S ↦ sampleCompGrad μ F H (W_sel p.1) θ (ω p.1) p.2)
      (P.prod (stdGaussian (ParamSpace S))) := by
  let Q := P.prod (stdGaussian (ParamSpace S))
  have h1 := aestronglyMeasurable_H_shift_prod hA θ μ
  have h2 : AEStronglyMeasurable (fun p : Ξ × ParamSpace S ↦ H (θ - μ • p.2) (ω p.1)) Q := by
    simpa [sub_eq_add_neg, neg_smul] using aestronglyMeasurable_H_shift_prod hA θ (-μ)
  have hc_meas : AEStronglyMeasurable
      (fun p : Ξ × ParamSpace S ↦ wirtingerCograd F (W_sel p.1) (H θ (ω p.1))) Q :=
    (continuous_wirtingerCograd hA.hF_contDiff).comp_aestronglyMeasurable
      ((hW_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        ((((hA.hH_meas θ).comp hA.hω_meas).comp measurable_fst).aestronglyMeasurable))
  have hcoord : ∀ i : Fin S, AEStronglyMeasurable
      (fun p : Ξ × ParamSpace S ↦ sampleCompGrad μ F H (W_sel p.1) θ (ω p.1) p.2 i) Q :=
    fun i ↦ by
      simp_rw [sampleCompGrad_apply]
      have hU : AEStronglyMeasurable (fun p : Ξ × ParamSpace S ↦ p.2 i) Q :=
        ((PiLp.continuous_apply 2 _ i).measurable.comp measurable_snd).aestronglyMeasurable
      exact (hU.const_mul (1 / μ)).mul (aestronglyMeasurable_cograd_sum (h1.sub h2) hc_meas)
  rw [paramSpace_eq_sum_single (fun p : Ξ × ParamSpace S ↦
    sampleCompGrad μ F H (W_sel p.1) θ (ω p.1) p.2)]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hcoord i).smul_const _

private lemma integrable_sampleCompGrad_prod [IsProbabilityMeasure P]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {θ : ParamSpace S} (hθ : θ ∈ Θ)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) {B_F : ℝ}
    (hB_F : ∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F)
    (μ : ℝ) :
    Integrable (fun p : Ξ × ParamSpace S ↦ sampleCompGrad μ F H (W_sel p.1) θ (ω p.1) p.2)
      (P.prod (stdGaussian (ParamSpace S))) := by
  obtain ⟨ξ₀, hξ₀⟩ := (hB_F.and hW_mem).exists
  have hB0 : 0 ≤ B_F := (norm_nonneg _).trans (hξ₀.1 θ (hA.hΘ_subset hθ) (W_sel ξ₀) hξ₀.2)
  have hL0 : 0 ≤ L_H0 := hA.hL_H0_nonneg
  have hdom_snd : Integrable (fun p : Ξ × ParamSpace S ↦ (2 * B_F * L_H0) * ‖p.2‖ ^ 2)
      (P.prod (stdGaussian (ParamSpace S))) :=
    (measurePreserving_snd (μ := P)
      (ν := stdGaussian (ParamSpace S))).integrable_comp_of_integrable
      ((integrable_norm_pow_stdGaussian S 2).const_mul (2 * B_F * L_H0))
  refine hdom_snd.mono' (aestronglyMeasurable_sampleCompGrad_prod hA hW_meas θ μ) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst (μ := P)
      (ν := stdGaussian (ParamSpace S)) |>.ae (hA.hH_lip0.and (hW_mem.and hB_F))] with
    p ⟨hlip, hWp, hBp⟩
  have hraw := norm_sampleCompGrad_le_raw (F := F) (W := W_sel p.1) μ θ hlip p.2
  rw [Real.coe_toNNReal _ hL0] at hraw
  have hBc := hBp θ (hA.hΘ_subset hθ) (W_sel p.1) hWp
  exact hraw.trans (by gcongr)

/-- Second-moment upper bound for the two-point zeroth-order compositional gradient estimator
over `P.prod (stdGaussian (ParamSpace S))`:
`𝔼_{(ξ, U)}[‖D_μ(θ, ω(ξ), U; W(ξ))‖^2] ≤ 4 B_F^2 L_{H,0}^2 (S^2 + 2 S)`. -/
theorem lemma_bound_sampleGrad_sq [IsProbabilityMeasure P]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {θ : ParamSpace S} (hθ : θ ∈ Θ)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) {B_F : ℝ}
    (hB_F : ∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F)
    (μ : ℝ) :
    ∫ p : Ξ × ParamSpace S, ‖sampleCompGrad μ F H (W_sel p.1) θ (ω p.1) p.2‖ ^ 2
        ∂(P.prod (stdGaussian (ParamSpace S))) ≤
      4 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ)) := by
  have hdom_snd : Integrable (fun p : Ξ × ParamSpace S ↦ (4 * B_F ^ 2 * L_H0 ^ 2) * ‖p.2‖ ^ 4)
      (P.prod (stdGaussian (ParamSpace S))) :=
    (measurePreserving_snd (μ := P)
      (ν := stdGaussian (ParamSpace S))).integrable_comp_of_integrable
      ((integrable_norm_pow_stdGaussian S 4).const_mul (4 * B_F ^ 2 * L_H0 ^ 2))
  have hae : ∀ᵐ p ∂(P.prod (stdGaussian (ParamSpace S))),
      ‖sampleCompGrad μ F H (W_sel p.1) θ (ω p.1) p.2‖ ^ 2 ≤
        (4 * B_F ^ 2 * L_H0 ^ 2) * ‖p.2‖ ^ 4 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst (μ := P)
        (ν := stdGaussian (ParamSpace S)) |>.ae (hA.hH_lip0.and (hW_mem.and hB_F))] with
      p ⟨hlip, hWp, hBp⟩
    exact norm_sq_sampleCompGrad_le hlip hA.hL_H0_nonneg
      (hBp θ (hA.hΘ_subset hθ) (W_sel p.1) hWp)
  have hint_sq : Integrable
      (fun p : Ξ × ParamSpace S ↦ ‖sampleCompGrad μ F H (W_sel p.1) θ (ω p.1) p.2‖ ^ 2)
      (P.prod (stdGaussian (ParamSpace S))) :=
    hdom_snd.mono' ((aestronglyMeasurable_sampleCompGrad_prod hA hW_meas θ μ).norm.pow 2)
      (hae.mono fun p hp ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  refine (integral_mono_ae hint_sq hdom_snd hae).trans_eq ?_
  rw [integral_prod _ hdom_snd]
  simp_rw [integral_const_mul, integral_norm_pow_four_stdGaussian]; simp

/-- Fubini expectation identity over independent `(ξ, U) ~ P ⊗ N(0, I_S)` under
`TwoStageAssumptions`:
`𝔼_{(ξ, U)}[D_μ(θ, ω(ξ), U; W(ξ))] = 𝔼_ξ[∇_θ^μ F(W(ξ), H(θ, ω(ξ)))]`. -/
theorem lemma_sampleGrad_expectation_eq [IsProbabilityMeasure P]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {θ : ParamSpace S} (hθ : θ ∈ Θ)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) (μ : ℝ) :
    ∫ p : Ξ × ParamSpace S, sampleCompGrad μ F H (W_sel p.1) θ (ω p.1) p.2
        ∂(P.prod (stdGaussian (ParamSpace S))) =
      ∫ ξ : Ξ, zoCompGrad μ F H (W_sel ξ) θ (ω ξ) ∂P := by
  obtain ⟨B_F, _, hB_F⟩ := exists_bound_wirtingerCograd hA
  rw [integral_prod _ (integrable_sampleCompGrad_prod hA hθ hW_meas hW_mem hB_F μ)]
  refine integral_congr_ae ?_
  filter_upwards [hA.hH_lip0] with ξ hlip
  exact integral_sampleCompGrad_eq_zoCompGrad hlip μ

private lemma integrable_compGrad_P [IsProbabilityMeasure P]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {θ : ParamSpace S} (hθ : θ ∈ Θ)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) {B_F : ℝ}
    (hB_F : ∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F) :
    Integrable (fun ξ : Ξ ↦ compGrad F H (W_sel ξ) θ (ω ξ)) P := by
  have hfderiv_meas : ∀ v : ParamSpace S,
      AEStronglyMeasurable (fun ξ : Ξ ↦ fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ v) P := fun v ↦ by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) (ξ : Ξ) ↦
        ((n : ℝ) + 1) • (H (θ + ((n : ℝ) + 1)⁻¹ • v) (ω ξ) - H θ (ω ξ)))
      (fun n ↦ ((((hA.hH_meas _).comp hA.hω_meas).sub
        ((hA.hH_meas θ).comp hA.hω_meas)).const_smul ((n : ℝ) + 1)).aestronglyMeasurable) ?_
    filter_upwards [hA.hH_contDiff] with ξ hcd
    exact tendsto_ray_slope_fderiv (fun θ' ↦ H θ' (ω ξ)) θ v (hcd.differentiable (by decide) θ)
  have hc_meas : AEStronglyMeasurable (fun ξ : Ξ ↦ wirtingerCograd F (W_sel ξ) (H θ (ω ξ))) P :=
    (continuous_wirtingerCograd hA.hF_contDiff).comp_aestronglyMeasurable
      (hW_meas.prodMk (((hA.hH_meas θ).comp hA.hω_meas).aestronglyMeasurable))
  have hcomp_meas : AEStronglyMeasurable (fun ξ : Ξ ↦ compGrad F H (W_sel ξ) θ (ω ξ)) P := by
    rw [paramSpace_eq_sum_single (fun ξ : Ξ ↦ compGrad F H (W_sel ξ) θ (ω ξ))]
    refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    simp_rw [compGrad_apply, channelJacRe_apply, channelJacIm_apply]
    exact ((aestronglyMeasurable_cograd_sum (hfderiv_meas (EuclideanSpace.single i 1))
      hc_meas).const_mul 2).smul_const _
  refine (integrable_const (2 * B_F * L_H0)).mono' hcomp_meas ?_
  filter_upwards [hA.hH_contDiff, hA.hH_lip0, hW_mem, hB_F] with ξ hcd hlip hWξ hBξ
  have hB0 : 0 ≤ B_F := (norm_nonneg _).trans (hBξ θ (hA.hΘ_subset hθ) (W_sel ξ) hWξ)
  have hbd_fderiv : ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ‖ ≤ L_H0 :=
    (norm_fderiv_le_of_lipschitzWith (hcd.differentiable (by decide)) hlip θ).trans
      (by rw [Real.coe_toNNReal _ hA.hL_H0_nonneg])
  let L : ParamSpace S →L[ℝ] ℝ :=
    (cogradProj (wirtingerCograd F (W_sel ξ) (H θ (ω ξ)))).comp (fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ)
  have hcomp_eq : compGrad F H (W_sel ξ) θ (ω ξ) =
      (InnerProductSpace.toDual ℝ (ParamSpace S)).symm L := by
    ext i
    have hinner : ⟪(InnerProductSpace.toDual ℝ (ParamSpace S)).symm L,
        EuclideanSpace.single i (1 : ℝ)⟫ = L (EuclideanSpace.single i (1 : ℝ)) := by simp
    rw [compGrad_apply]
    have hL : L (EuclideanSpace.single i (1 : ℝ)) =
        2 * (∑ k : Fin M_U, channelJacRe H θ (ω ξ) i k *
            (wirtingerCograd F (W_sel ξ) (H θ (ω ξ)) k).re +
          ∑ k : Fin M_U, channelJacIm H θ (ω ξ) i k *
            (I * wirtingerCograd F (W_sel ξ) (H θ (ω ξ)) k).re) := by
      simp [L, cogradProj_apply, channelJacRe_apply, channelJacIm_apply]
    rw [← hL, ← hinner, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rw [hcomp_eq, LinearIsometryEquiv.norm_map]
  calc ‖L‖ ≤ ‖cogradProj (wirtingerCograd F (W_sel ξ) (H θ (ω ξ)))‖ *
        ‖fderiv ℝ (fun θ' ↦ H θ' (ω ξ)) θ‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (2 * B_F) * L_H0 := mul_le_mul ((norm_cogradProj_le _).trans
        (mul_le_mul_of_nonneg_left (hBξ θ (hA.hΘ_subset hθ) (W_sel ξ) hWξ) zero_le_two))
        hbd_fderiv (norm_nonneg _) (mul_nonneg zero_le_two hB0)
    _ = 2 * B_F * L_H0 := by ring

/-- Sharp `√S` zeroth-order smoothing bias bound for `μ > 0`:
`‖𝔼[∇_θ^μ F(W(ξ), H(θ, ω(ξ)))] - 𝔼[∇_θ F(W(ξ), H(θ, ω(ξ)))]‖ ≤ 2 μ B_F L_{H,1} √S`. -/
theorem lemma_bound_sampleGrad_bias [IsProbabilityMeasure P]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {θ : ParamSpace S} (hθ : θ ∈ Θ)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) {B_F : ℝ}
    (hB_F : ∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F)
    {μ : ℝ} (hμ : 0 < μ) :
    ‖(∫ ξ : Ξ, zoCompGrad μ F H (W_sel ξ) θ (ω ξ) ∂P) -
        ∫ ξ : Ξ, compGrad F H (W_sel ξ) θ (ω ξ) ∂P‖ ≤ 2 * μ * B_F * L_H1 * √(S : ℝ) := by
  have hint_zo : Integrable (fun ξ : Ξ ↦ zoCompGrad μ F H (W_sel ξ) θ (ω ξ)) P :=
    (integrable_sampleCompGrad_prod hA hθ hW_meas hW_mem hB_F μ).integral_prod_left.congr
      (hA.hH_lip0.mono fun ξ hlip ↦
        integral_sampleCompGrad_eq_zoCompGrad (F := F) (W := W_sel ξ) (θ := θ) hlip μ)
  have hint_ex := integrable_compGrad_P hA hθ hW_meas hW_mem hB_F
  rw [← integral_sub hint_zo hint_ex]
  calc ‖∫ ξ : Ξ, (zoCompGrad μ F H (W_sel ξ) θ (ω ξ) - compGrad F H (W_sel ξ) θ (ω ξ)) ∂P‖
      ≤ ∫ ξ : Ξ, ‖zoCompGrad μ F H (W_sel ξ) θ (ω ξ) - compGrad F H (W_sel ξ) θ (ω ξ)‖ ∂P :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ξ, (2 * μ * B_F * L_H1 * √(S : ℝ)) ∂P := by
        refine integral_mono_ae (hint_zo.sub hint_ex).norm (integrable_const _) ?_
        filter_upwards [hA.hH_contDiff, hA.hH_lip0, hA.hH_lip1, hW_mem, hB_F] with
          ξ hcd hlip0 hlip1 hWξ hBξ
        exact norm_zoCompGrad_sub_compGrad_le hμ (hcd.differentiable (by decide)) hlip0 hlip1
          hA.hL_H1_nonneg (hBξ θ (hA.hΘ_subset hθ) (W_sel ξ) hWξ)
    _ = 2 * μ * B_F * L_H1 * √(S : ℝ) := by simp

/-- Zeroth-order smoothing bias bound with an arbitrary positive integer factor `[NeZero M]`:
`‖𝔼[∇_θ^μ F] - 𝔼[∇_θ F]‖ ≤ 2 μ B_F L_{H,1} √(M S)`. -/
theorem lemma_bound_sampleGrad_bias_mul [IsProbabilityMeasure P] {M : ℕ} [NeZero M]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {θ : ParamSpace S} (hθ : θ ∈ Θ)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) {B_F : ℝ}
    (hB_F : ∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F)
    {μ : ℝ} (hμ : 0 < μ) :
    ‖(∫ ξ : Ξ, zoCompGrad μ F H (W_sel ξ) θ (ω ξ) ∂P) -
        ∫ ξ : Ξ, compGrad F H (W_sel ξ) θ (ω ξ) ∂P‖ ≤
      2 * μ * B_F * L_H1 * √((M : ℝ) * (S : ℝ)) := by
  obtain ⟨ξ₀, hξ₀⟩ := (hB_F.and hW_mem).exists
  have hB0 : 0 ≤ B_F := (norm_nonneg _).trans (hξ₀.1 θ (hA.hΘ_subset hθ) (W_sel ξ₀) hξ₀.2)
  have hM : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hle : (S : ℝ) ≤ (M : ℝ) * (S : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg S) hM
  refine (lemma_bound_sampleGrad_bias hA hθ hW_meas hW_mem hB_F hμ).trans ?_
  gcongr
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hμ.le) hB0) hA.hL_H1_nonneg

/-- Smoothing bias bound stated directly on the two-point sample expectation:
`‖𝔼_{(ξ, U)}[D_μ(θ, ω(ξ), U; W(ξ))] - 𝔼_ξ[∇_θ F(W(ξ), H(θ, ω(ξ)))]‖ ≤ 2 μ B_F L_{H,1} √S`. -/
theorem lemma_bound_sampleGrad_sample_bias [IsProbabilityMeasure P]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde)
    {θ : ParamSpace S} (hθ : θ ∈ Θ)
    {W_sel : Ξ → SignalSpace M_U} (hW_meas : AEStronglyMeasurable W_sel P)
    (hW_mem : ∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) {B_F : ℝ}
    (hB_F : ∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F)
    {μ : ℝ} (hμ : 0 < μ) :
    ‖(∫ p : Ξ × ParamSpace S, sampleCompGrad μ F H (W_sel p.1) θ (ω p.1) p.2
          ∂(P.prod (stdGaussian (ParamSpace S)))) -
        ∫ ξ : Ξ, compGrad F H (W_sel ξ) θ (ω ξ) ∂P‖ ≤ 2 * μ * B_F * L_H1 * √(S : ℝ) := by
  rw [lemma_sampleGrad_expectation_eq hA hθ hW_meas hW_mem μ]
  exact lemma_bound_sampleGrad_bias hA hθ hW_meas hW_mem hB_F hμ

/-- Self-contained sample-gradient second-moment, expectation, and smoothing-bias theorem under
`TwoStageAssumptions` and `[IsProbabilityMeasure P]` alone: derives a uniform Wirtinger
cogradient bound `B_F > 0` internally and establishes the second-moment bound, Fubini expectation
identity, and both `√S` and `√(M S)` smoothing-bias bounds for every `θ ∈ Θ` and every `P`-a.e.
`W_set`-valued measurable selection `W_sel`. -/
theorem lemma_bound_sampleGrad [IsProbabilityMeasure P]
    (hA : TwoStageAssumptions F W_set Θ U H P ω B_H L_H0 L_H1 ρtilde) :
    ∃ B_F : ℝ, 0 < B_F ∧
      (∀ᵐ ξ ∂P, ∀ θ' ∈ U, ∀ W ∈ W_set, ‖wirtingerCograd F W (H θ' (ω ξ))‖ ≤ B_F) ∧
      ∀ θ ∈ Θ, ∀ (W_sel : Ξ → SignalSpace M_U),
        AEStronglyMeasurable W_sel P → (∀ᵐ ξ ∂P, W_sel ξ ∈ W_set) →
          (∀ μ : ℝ,
            ∫ p : Ξ × ParamSpace S, ‖sampleCompGrad μ F H (W_sel p.1) θ (ω p.1) p.2‖ ^ 2
                ∂(P.prod (stdGaussian (ParamSpace S))) ≤
              4 * B_F ^ 2 * L_H0 ^ 2 * ((S : ℝ) ^ 2 + 2 * (S : ℝ))) ∧
          (∀ μ : ℝ,
            ∫ p : Ξ × ParamSpace S, sampleCompGrad μ F H (W_sel p.1) θ (ω p.1) p.2
                ∂(P.prod (stdGaussian (ParamSpace S))) =
              ∫ ξ : Ξ, zoCompGrad μ F H (W_sel ξ) θ (ω ξ) ∂P) ∧
          (∀ {μ : ℝ}, 0 < μ →
            ‖(∫ ξ : Ξ, zoCompGrad μ F H (W_sel ξ) θ (ω ξ) ∂P) -
                ∫ ξ : Ξ, compGrad F H (W_sel ξ) θ (ω ξ) ∂P‖ ≤
              2 * μ * B_F * L_H1 * √(S : ℝ)) ∧
          (∀ (M : ℕ) [NeZero M] {μ : ℝ}, 0 < μ →
            ‖(∫ ξ : Ξ, zoCompGrad μ F H (W_sel ξ) θ (ω ξ) ∂P) -
                ∫ ξ : Ξ, compGrad F H (W_sel ξ) θ (ω ξ) ∂P‖ ≤
              2 * μ * B_F * L_H1 * √((M : ℝ) * (S : ℝ))) := by
  obtain ⟨B_F, hBF_pos, hB_F⟩ := exists_bound_wirtingerCograd hA
  refine ⟨B_F, hBF_pos, hB_F, fun θ hθ W_sel hW_meas hW_mem ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun μ ↦ lemma_bound_sampleGrad_sq hA hθ hW_meas hW_mem hB_F μ
  · exact fun μ ↦ lemma_sampleGrad_expectation_eq hA hθ hW_meas hW_mem μ
  · exact fun hμ ↦ lemma_bound_sampleGrad_bias hA hθ hW_meas hW_mem hB_F hμ
  · exact fun M _ _ hμ ↦ lemma_bound_sampleGrad_bias_mul (M := M) hA hθ hW_meas hW_mem hB_F hμ

end SharedAssumptions

end Lemma3

end Papers.arxiv_2410_24154
