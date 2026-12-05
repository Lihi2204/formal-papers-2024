module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, Jeffrey S. Rosenthal, "Upper
   and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo",
   arXiv:2411.17084, https://arxiv.org/abs/2411.17084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2411_17084.Potential
public import Papers.arxiv_2411_17084.Preliminaries
public import Papers.arxiv_2411_17084.RWMKernel

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Adaptive Random-Walk Metropolis: Gaussian Moment and Taylor Drift Helpers

This module provides Gaussian exponential-moment, tail-decay, compact-ball drift, and local
second-order Taylor estimates for `stdGaussian` and `rwmKernel` supporting the simultaneous
Lyapunov drift lemma (Section 6, Lemma 13) of Austin Brown and Jeffrey S. Rosenthal, *Upper and
lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo*
(`arXiv:2411.17084`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_17084.integrable_exp_mul_potential_rwmKernel`: global exponential
  integrability of `W^α(z) = exp(α U(z))` under `rwmKernel U hU (γ, x)` for all `α : ℝ`.
* `Papers.arxiv_2411_17084.compact_ball_rwm_drift_bound`: uniform upper bound on
  `(P_γ W^α)(x) - W^α(x)` on compact balls `‖x‖ ≤ r_cut`, uniformly in `γ`.
* `Papers.arxiv_2411_17084.exp_mul_potential_taylor_bound`: uniform local quadratic Taylor
  bound for `exp(α (U(x + γ^{1/2} ξ) - U(x))) - 1 - α ⟪∇ U(x), γ^{1/2} ξ⟫` on `C_x`.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`, Section 6 (lines 1167–1282).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Gradient InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2411_17084

/-! ### 1. Gaussian Moment, Exponential Tail, and Conical Ball Lower Bounds -/

section GaussianHelpers

theorem integrable_exp_quarter_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Real.exp ((1 / 4 : ℝ) * ‖ξ‖ ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  let dens : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ ↦ (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)
  have hdens_nn : ∀ ξ, 0 ≤ dens ξ := fun _ ↦ by positivity
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity (fun ξ ↦ ENNReal.ofReal (dens ξ)) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    congr 1
    ext ξ
    simp [dens]
  let n_dens : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun ξ ↦ (dens ξ).toNNReal
  have hn_meas : Measurable n_dens := continuous_real_toNNReal.measurable.comp (by fun_prop)
  have hstd' : stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity (fun ξ ↦ (n_dens ξ : ℝ≥0∞)) := by
    rw [hstd]
    rfl
  rw [hstd', integrable_withDensity_iff_integrable_smul (μ := volume) hn_meas]
  have h_prod_int : Integrable
      (fun x : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(1 / 4 : ℝ) * (x i) ^ 2)) volume :=
    Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have h_eucl : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(1 / 4 : ℝ) * ‖ξ‖ ^ 2)) volume := by
    have h_emb := (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      (g := fun ξ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(1 / 4 : ℝ) * ‖ξ‖ ^ 2))
    refine h_emb.mp ?_
    refine h_prod_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply, MeasurableEquiv.coe_toLp]
    rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, neg_mul]
  refine (h_eucl.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))).congr
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have hn_eq : ((n_dens ξ : ℝ≥0) : ℝ) = dens ξ := Real.coe_toNNReal _ (hdens_nn ξ)
  simp only [NNReal.smul_def, smul_eq_mul, hn_eq, dens]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem integrable_exp_mul_norm_stdGaussian (d : ℕ) (c : ℝ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Real.exp (c * ‖ξ‖))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hq := (integrable_exp_quarter_norm_sq_stdGaussian d).const_mul (Real.exp (c ^ 2))
  refine hq.mono (by fun_prop) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity),
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  nlinarith [sq_nonneg (‖ξ‖ / 2 - c)]

theorem integrable_norm_sq_stdGaussian (d : ℕ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ‖ξ‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hq := (integrable_exp_quarter_norm_sq_stdGaussian d).const_mul 4
  refine hq.mono (by fun_prop) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)]
  have h1 : (1 / 4 : ℝ) * ‖ξ‖ ^ 2 + 1 ≤ Real.exp ((1 / 4 : ℝ) * ‖ξ‖ ^ 2) :=
    Real.add_one_le_exp _
  linarith

theorem setIntegral_exp_mul_norm_tail_le (d : ℕ) {R₀ c nx : ℝ}
    (hnx : 1 ≤ nx) :
    ∫ ξ in {ξ : EuclideanSpace ℝ (Fin d) | R₀ * Real.log nx < ‖ξ‖ ^ 2},
        Real.exp (c * ‖ξ‖) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
      Real.exp (2 * c ^ 2) *
        (∫ ξ : EuclideanSpace ℝ (Fin d), Real.exp ((1 / 4 : ℝ) * ‖ξ‖ ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) *
        nx ^ (-(R₀ / 8)) := by
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let S : Set (EuclideanSpace ℝ (Fin d)) := {ξ | R₀ * Real.log nx < ‖ξ‖ ^ 2}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have h_pt : ∀ ξ ∈ S, Real.exp (c * ‖ξ‖) ≤
      Real.exp (2 * c ^ 2) * nx ^ (-(R₀ / 8)) * Real.exp ((1 / 4 : ℝ) * ‖ξ‖ ^ 2) := by
    intro ξ hξ
    have hlog_lt : R₀ * Real.log nx < ‖ξ‖ ^ 2 := hξ
    have hnx_pos : 0 < nx := lt_of_lt_of_le zero_lt_one hnx
    have hpow : nx ^ (-(R₀ / 8)) = Real.exp (-(R₀ / 8) * Real.log nx) := by
      rw [Real.rpow_def_of_pos hnx_pos, mul_comm]
    rw [hpow, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_nonneg (‖ξ‖ - 4 * c)]
  have hint_maj : IntegrableOn
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (2 * c ^ 2) * nx ^ (-(R₀ / 8)) * Real.exp ((1 / 4 : ℝ) * ‖ξ‖ ^ 2)) S μ :=
    ((integrable_exp_quarter_norm_sq_stdGaussian d).const_mul _).integrableOn
  calc
    ∫ ξ in S, Real.exp (c * ‖ξ‖) ∂μ
      ≤ ∫ ξ in S, Real.exp (2 * c ^ 2) * nx ^ (-(R₀ / 8)) *
          Real.exp ((1 / 4 : ℝ) * ‖ξ‖ ^ 2) ∂μ := by
          refine setIntegral_mono_on (integrable_exp_mul_norm_stdGaussian d c).integrableOn
            hint_maj hS_meas h_pt
    _ = Real.exp (2 * c ^ 2) * nx ^ (-(R₀ / 8)) *
          ∫ ξ in S, Real.exp ((1 / 4 : ℝ) * ‖ξ‖ ^ 2) ∂μ := integral_const_mul _ _
    _ ≤ Real.exp (2 * c ^ 2) * nx ^ (-(R₀ / 8)) *
          ∫ ξ : EuclideanSpace ℝ (Fin d), Real.exp ((1 / 4 : ℝ) * ‖ξ‖ ^ 2) ∂μ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral (μ := μ) (s := S)
              (integrable_exp_quarter_norm_sq_stdGaussian d)
              (ae_of_all _ fun _ ↦ (Real.exp_pos _).le))
            (by positivity)
    _ = Real.exp (2 * c ^ 2) *
          (∫ ξ : EuclideanSpace ℝ (Fin d), Real.exp ((1 / 4 : ℝ) * ‖ξ‖ ^ 2) ∂μ) *
          nx ^ (-(R₀ / 8)) := by ring

theorem stdGaussian_ball_pos (d : ℕ) :
    let b_ball : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2) *
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))).toReal
    0 < b_ball ∧
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        b_ball ≤ (stdGaussian (EuclideanSpace ℝ (Fin d))).real
          (Metric.closedBall ((3 / 2 : ℝ) • v) (1 / 8)) := by
  intro b_ball
  have hvol_pos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 8)) :=
    Metric.measure_closedBall_pos volume 0 (by norm_num)
  have hvol_lt_top : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 8)) < ⊤ :=
    MeasureTheory.measure_closedBall_lt_top
  have hvol_real_pos : 0 <
      (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))).toReal :=
    ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
  refine ⟨by positivity, fun v hv ↦ ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall ((3 / 2 : ℝ) • v) (1 / 8)
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_vol : volume B = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 8)) := by
    rw [Measure.addHaar_closedBall_center volume ((3 / 2 : ℝ) • v) (1 / 8),
      Measure.addHaar_closedBall_center volume 0 (1 / 8)]
  have h_dens_lb : ∀ ξ ∈ B,
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2)) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
          Real.exp (-‖ξ‖ ^ 2 / 2)) := by
    intro ξ hξ
    rw [Metric.mem_closedBall, dist_eq_norm] at hξ
    have hnorm_le : ‖ξ‖ ≤ 2 := by
      calc
        ‖ξ‖ = ‖(ξ - (3 / 2 : ℝ) • v) + (3 / 2 : ℝ) • v‖ := by abel_nf
        _ ≤ ‖ξ - (3 / 2 : ℝ) • v‖ + ‖(3 / 2 : ℝ) • v‖ := norm_add_le _ _
        _ ≤ 1 / 8 + (3 / 2 : ℝ) * ‖v‖ := by
            gcongr; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        _ = 13 / 8 := by rw [hv]; norm_num
        _ ≤ 2 := by norm_num
    have hsq_le : ‖ξ‖ ^ 2 ≤ 4 := by
      calc
        ‖ξ‖ ^ 2 ≤ 2 ^ 2 := sq_le_sq' (by linarith [norm_nonneg ξ]) hnorm_le
        _ = 4 := by norm_num
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Fintype.card_fin]
    gcongr
    linarith
  have hmeas_enn : (stdGaussian (EuclideanSpace ℝ (Fin d))) B ≥
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2)) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 8)) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity, withDensity_apply _ hB_meas, ← hB_vol]
    calc
      ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2)) * volume B
        = ∫⁻ _ξ in B, ENNReal.ofReal ((2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-2))
            ∂volume := by
            rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ξ in B, ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
            Real.exp (-‖ξ‖ ^ 2 / 2)) ∂volume :=
            setLIntegral_mono' hB_meas h_dens_lb
  have htr := ENNReal.toReal_mono (measure_ne_top _ _) hmeas_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htr
  exact htr

theorem stdGaussian_inner_linear_eq_zero {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) (γ_sqrt : Matrix (Fin d) (Fin d) ℝ) :
    ∫ ξ : EuclideanSpace ℝ (Fin d),
        ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) γ_sqrt ξ⟫_ℝ
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (innerSL ℝ v).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) γ_sqrt)
  have hid_int : Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hq := (integrable_norm_sq_stdGaussian d).add (integrable_const (1 : ℝ))
    refine hq.mono (by fun_prop) (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) zero_le_one), id_eq]
    nlinarith [sq_nonneg (‖ξ‖ - 1)]
  have hmean0 : ∫ ξ : EuclideanSpace ℝ (Fin d), ξ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 0 :=
    integral_id_stdGaussian
  have h := L.integral_comp_comm hid_int
  simpa [L, hmean0] using h

end GaussianHelpers

/-! ### 2. Global Exponential Integrability and Compact-Ball Drift Bound -/

section ExponentialIntegrability

private lemma rwmKernel_le_multivariateGaussian_add_dirac {d : ℕ} {lamMin lamMax : ℝ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : Measurable U)
    (γ : CovParam d lamMin lamMax) (x : EuclideanSpace ℝ (Fin d)) :
    rwmKernel U hU (γ, x) ≤ multivariateGaussian x γ.1 + Measure.dirac x := by
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  rw [rwmKernel_apply U hU γ x hA, add_apply, Measure.dirac_apply' _ hA]
  have h1 :
      ∫⁻ y, A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y) ∂multivariateGaussian x γ.1 ≤
        (multivariateGaussian x γ.1) A := by
    calc
      ∫⁻ y, A.indicator 1 y * ENNReal.ofReal (rwmAcceptProb U x y) ∂multivariateGaussian x γ.1
        ≤ ∫⁻ y, A.indicator 1 y * 1 ∂multivariateGaussian x γ.1 := by
            refine lintegral_mono fun y ↦ ?_
            gcongr
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (rwmAcceptProb_le_one U x y)
      _ = (multivariateGaussian x γ.1) A := by
            simp only [mul_one]
            rw [lintegral_indicator hA]
            simp
  have h2 :
      A.indicator 1 x *
          ∫⁻ y, ENNReal.ofReal (1 - rwmAcceptProb U x y) ∂multivariateGaussian x γ.1 ≤
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
    calc
      A.indicator 1 x *
          ∫⁻ y, ENNReal.ofReal (1 - rwmAcceptProb U x y) ∂multivariateGaussian x γ.1
        ≤ A.indicator 1 x * ∫⁻ _y, (1 : ℝ≥0∞) ∂multivariateGaussian x γ.1 := by
            gcongr with y
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (sub_le_self _ (rwmAcceptProb_nonneg U x y))
      _ = A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
            by_cases hx : x ∈ A <;> simp [hx, measure_univ]
  exact add_le_add h1 h2

/-- Global integrability of `W^α(z) = exp(α U(z))` under `rwmKernel U hU (γ, x)` for any
Lipschitz potential `U` and any `α : ℝ`. -/
theorem integrable_exp_mul_potential_rwmKernel {d : ℕ} {lamMin lamMax : ℝ}
    (hmin : 0 < lamMin) (U : EuclideanSpace ℝ (Fin d) → ℝ)
    {L : ℝ≥0} (hL : LipschitzWith L U) (α : ℝ)
    (γ : CovParam d lamMin lamMax) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ Real.exp (α * U z))
      (rwmKernel U hL.continuous.measurable (γ, x)) := by
  have hmeasU : Measurable U := hL.continuous.measurable
  refine Integrable.mono_measure ?_ (rwmKernel_le_multivariateGaussian_add_dirac U hmeasU γ x)
  have hmeas_exp_f : Measurable fun z ↦ Real.exp (α * U z) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hmeasU)
  refine Integrable.add_measure ?_ (integrable_dirac (a := x) eNorm_lt_top)
  change Integrable (fun z ↦ Real.exp (α * U z))
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
      (fun ξ ↦ x + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ))
  rw [integrable_map_measure hmeas_exp_f.aestronglyMeasurable (by fun_prop)]
  have hmaj : Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦
        Real.exp (α * U x) * Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖))
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_exp_mul_norm_stdGaussian d (|α| * (L : ℝ) * Real.sqrt lamMax)).const_mul _
  refine hmaj.mono (hmeas_exp_f.comp (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  let h : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ
  have hdiff : |U (x + h) - U x| ≤ (L : ℝ) * ‖h‖ := by
    have hd := hL.dist_le_mul (x + h) x
    simpa [Real.dist_eq, dist_eq_norm] using hd
  have hnorm_h : ‖h‖ ≤ Real.sqrt lamMax * ‖ξ‖ := (γ.norm_sqrt_clm_bounds hmin ξ).2
  have hbound : α * (U (x + h) - U x) ≤ |α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖ := by
    calc
      α * (U (x + h) - U x) ≤ |α * (U (x + h) - U x)| := le_abs_self _
      _ = |α| * |U (x + h) - U x| := abs_mul _ _
      _ ≤ |α| * ((L : ℝ) * ‖h‖) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      _ ≤ |α| * ((L : ℝ) * (Real.sqrt lamMax * ‖ξ‖)) := by gcongr
      _ = |α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖ := by ring
  linarith

/-- Uniform compact-ball drift bound for `W^α(x) = exp(α U(x))` under `rwmKernel`. -/
theorem compact_ball_rwm_drift_bound {d : ℕ} {lamMin lamMax m : ℝ}
    (hmin : 0 < lamMin) {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsSubexponentialPotential U m)
    (α : ℝ) (r_cut : ℝ) :
    ∃ L_ball : ℝ, 0 < L_ball ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) (γ : CovParam d lamMin lamMax),
        ‖x‖ ≤ r_cut →
        (∫ z, Real.exp (α * U z) ∂rwmKernel U hU.contDiff.continuous.measurable (γ, x)) -
            Real.exp (α * U x) ≤ L_ball := by
  obtain ⟨L, hL⟩ := hU.lipschitzWith
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (max r_cut 1)
  have hB_comp : IsCompact B := isCompact_closedBall 0 (max r_cut 1)
  have hB_ne : B.Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_trans zero_le_one (le_max_right _ _))⟩
  have hW_cont : Continuous fun x ↦ Real.exp (α * U x) :=
    Real.continuous_exp.comp (continuous_const.mul hU.contDiff.continuous)
  obtain ⟨x_max, _, hx_max⟩ := hB_comp.exists_isMaxOn hB_ne hW_cont.continuousOn
  let M_W : ℝ := Real.exp (α * U x_max)
  let I_maj : ℝ := ∫ ξ : EuclideanSpace ℝ (Fin d),
    Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖) ∂stdGaussian (EuclideanSpace ℝ (Fin d))
  have hI_nn : 0 ≤ I_maj := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨M_W * (I_maj + 1) + 1, by positivity, fun x γ hx ↦ ?_⟩
  have hxB : x ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.trans (le_max_left _ _)
  have hWx_le : Real.exp (α * U x) ≤ M_W := hx_max hxB
  have hint_rwm := integrable_exp_mul_potential_rwmKernel hmin U hL α γ x
  have hmeas_W : Measurable fun z ↦ Real.exp (α * U z) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul hU.contDiff.continuous.measurable)
  rw [integral_rwmKernel_eq_add_stdGaussian U hU.contDiff.continuous.measurable γ x hint_rwm
    hmeas_W, add_sub_cancel_left]
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ
    (Real.exp (α * U (x + h)) - Real.exp (α * U x)) * rwmAcceptProb U x (x + h)
  have hφ_meas : Measurable φ := by
    have hcont_h : Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦
        x + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ :=
      continuous_const.add (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1)).continuous
    have hU_m := hU.contDiff.continuous.measurable
    have hW_m : Measurable fun ξ ↦ Real.exp (α * U (x + Matrix.toEuclideanCLM (𝕜 := ℝ)
        (CFC.sqrt γ.1) ξ)) := hmeas_W.comp hcont_h.measurable
    have ha_m : Measurable fun ξ ↦ rwmAcceptProb U x (x + Matrix.toEuclideanCLM (𝕜 := ℝ)
        (CFC.sqrt γ.1) ξ) :=
      (Real.continuous_exp.measurable.comp (measurable_const.sub
        (hU_m.comp hcont_h.measurable))).min measurable_const
    exact (hW_m.sub measurable_const).mul ha_m
  have h_pt : ∀ ξ : EuclideanSpace ℝ (Fin d),
      φ ξ ≤ M_W * Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖) := fun ξ ↦ by
    dsimp only [φ]
    let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ
    have hdiff : |U (x + h) - U x| ≤ (L : ℝ) * ‖h‖ := by
      have hd := hL.dist_le_mul (x + h) x
      simpa [Real.dist_eq, dist_eq_norm] using hd
    have hnorm_h : ‖h‖ ≤ Real.sqrt lamMax * ‖ξ‖ := (γ.norm_sqrt_clm_bounds hmin ξ).2
    have hexp_le : Real.exp (α * U (x + h)) ≤
        Real.exp (α * U x) * Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hb : α * (U (x + h) - U x) ≤ |α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖ := by
        calc
          α * (U (x + h) - U x) ≤ |α * (U (x + h) - U x)| := le_abs_self _
          _ = |α| * |U (x + h) - U x| := abs_mul _ _
          _ ≤ |α| * ((L : ℝ) * ‖h‖) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
          _ ≤ |α| * ((L : ℝ) * (Real.sqrt lamMax * ‖ξ‖)) := by gcongr
          _ = |α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖ := by ring
      linarith
    have hsub_le : Real.exp (α * U (x + h)) - Real.exp (α * U x) ≤
        M_W * Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖) := by
      have h1 : Real.exp (α * U (x + h)) - Real.exp (α * U x) ≤ Real.exp (α * U (x + h)) := by
        linarith [Real.exp_pos (α * U x)]
      exact h1.trans (hexp_le.trans (mul_le_mul_of_nonneg_right hWx_le (Real.exp_pos _).le))
    have hacc := rwmAcceptProb_nonneg U x (x + h)
    have hacc1 := rwmAcceptProb_le_one U x (x + h)
    by_cases hpos : 0 ≤ Real.exp (α * U (x + h)) - Real.exp (α * U x)
    · calc
        (Real.exp (α * U (x + h)) - Real.exp (α * U x)) * rwmAcceptProb U x (x + h)
          ≤ (Real.exp (α * U (x + h)) - Real.exp (α * U x)) * 1 :=
              mul_le_mul_of_nonneg_left hacc1 hpos
        _ ≤ M_W * Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖) := by linarith
    · push Not at hpos
      have hneg : (Real.exp (α * U (x + h)) - Real.exp (α * U x)) * rwmAcceptProb U x (x + h) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hpos.le hacc
      exact hneg.trans (by positivity)
  have hint_φ : Integrable φ (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have h1 := (integrable_exp_mul_norm_stdGaussian d (|α| * (L : ℝ) * Real.sqrt lamMax)).const_mul
      (Real.exp (α * U x) + Real.exp (α * U x))
    refine h1.mono hφ_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [φ]
    let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ
    have hdiff : |U (x + h) - U x| ≤ (L : ℝ) * ‖h‖ := by
      have hd := hL.dist_le_mul (x + h) x
      simpa [Real.dist_eq, dist_eq_norm] using hd
    have hnorm_h : ‖h‖ ≤ Real.sqrt lamMax * ‖ξ‖ := (γ.norm_sqrt_clm_bounds hmin ξ).2
    have hexp_le : Real.exp (α * U (x + h)) ≤
        Real.exp (α * U x) * Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hb : α * (U (x + h) - U x) ≤ |α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖ := by
        calc
          α * (U (x + h) - U x) ≤ |α * (U (x + h) - U x)| := le_abs_self _
          _ = |α| * |U (x + h) - U x| := abs_mul _ _
          _ ≤ |α| * ((L : ℝ) * ‖h‖) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
          _ ≤ |α| * ((L : ℝ) * (Real.sqrt lamMax * ‖ξ‖)) := by gcongr
          _ = |α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖ := by ring
      linarith
    have h1_le : 1 ≤ Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖) :=
      Real.one_le_exp (by positivity)
    have hsub_abs : |Real.exp (α * U (x + h)) - Real.exp (α * U x)| ≤
        (Real.exp (α * U x) + Real.exp (α * U x)) *
          Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖) := by
      rw [abs_sub_le_iff]
      constructor
      · have h2 : Real.exp (α * U x) ≤ Real.exp (α * U x) *
            Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖) :=
          le_mul_of_one_le_right (Real.exp_pos _).le h1_le
        linarith [Real.exp_pos (α * U x)]
      · have hpos1 : 0 ≤ Real.exp (α * U (x + h)) := (Real.exp_pos _).le
        have h2 : Real.exp (α * U x) ≤ Real.exp (α * U x) *
            Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖) :=
          le_mul_of_one_le_right (Real.exp_pos _).le h1_le
        linarith [Real.exp_pos (α * U x)]
    calc
      ‖(Real.exp (α * U (x + h)) - Real.exp (α * U x)) * rwmAcceptProb U x (x + h)‖
        = |Real.exp (α * U (x + h)) - Real.exp (α * U x)| * |rwmAcceptProb U x (x + h)| := by
            rw [Real.norm_eq_abs, abs_mul]
      _ ≤ |Real.exp (α * U (x + h)) - Real.exp (α * U x)| * 1 := by
            gcongr
            rw [abs_le]
            exact ⟨by linarith [rwmAcceptProb_nonneg U x (x + h)], rwmAcceptProb_le_one U x (x + h)⟩
      _ ≤ ‖(Real.exp (α * U x) + Real.exp (α * U x)) *
            Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖)‖ := by
            rw [mul_one, Real.norm_of_nonneg (by positivity)]
            exact hsub_abs
  calc
    ∫ ξ, φ ξ ∂stdGaussian (EuclideanSpace ℝ (Fin d))
      ≤ ∫ ξ, M_W * Real.exp (|α| * (L : ℝ) * Real.sqrt lamMax * ‖ξ‖)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
          integral_mono hint_φ
            ((integrable_exp_mul_norm_stdGaussian d _).const_mul M_W) h_pt
    _ = M_W * I_maj := integral_const_mul _ _
    _ ≤ M_W * (I_maj + 1) + 1 := by nlinarith [Real.exp_pos (α * U x_max)]

end ExponentialIntegrability

/-! ### 3. Local Segment and Second-Order Taylor Bounds -/

section TaylorAndSegment

private lemma log_le_rpow_div_self {y p : ℝ} (hy : 0 < y) (hp : 0 < p) :
    Real.log y ≤ y ^ p / p := by
  have h1 : p * Real.log y = Real.log (y ^ p) := (Real.log_rpow hy p).symm
  have h2 : Real.log (y ^ p) ≤ y ^ p - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy p)
  rw [le_div_iff₀ hp, mul_comm]
  linarith

theorem norm_segment_ge_half {d : ℕ} {lamMin lamMax : ℝ} (hmin : 0 < lamMin)
    (hle : lamMin ≤ lamMax) {R₀ : ℝ} (hR₀ : 0 < R₀)
    {x ξ : EuclideanSpace ℝ (Fin d)} (γ : CovParam d lamMin lamMax)
    (hx : max 4 (16 * lamMax * R₀) ≤ ‖x‖) (hξ : ‖ξ‖ ^ 2 ≤ R₀ * Real.log ‖x‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖x‖ / 2 ≤ ‖x + t • Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ‖ := by
  have hmax_pos : 0 < lamMax := lt_of_lt_of_le hmin hle
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
  have hx_sq : 16 * lamMax * R₀ * ‖x‖ ≤ ‖x‖ ^ 2 := by
    have h1 : 16 * lamMax * R₀ ≤ ‖x‖ := (le_max_right _ _).trans hx
    nlinarith
  have hlog : Real.log ‖x‖ ≤ ‖x‖ := by
    simpa using log_le_rpow_div_self hx_pos one_pos
  have hξ_sq_bd : 16 * lamMax * ‖ξ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    calc
      16 * lamMax * ‖ξ‖ ^ 2 ≤ 16 * lamMax * (R₀ * Real.log ‖x‖) := by gcongr
      _ ≤ 16 * lamMax * (R₀ * ‖x‖) := by gcongr
      _ = 16 * lamMax * R₀ * ‖x‖ := by ring
      _ ≤ ‖x‖ ^ 2 := hx_sq
  let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ
  have hh_sq : ‖h‖ ^ 2 ≤ (‖x‖ / 4) ^ 2 := by
    have hh : ‖h‖ ≤ Real.sqrt lamMax * ‖ξ‖ := (γ.norm_sqrt_clm_bounds hmin ξ).2
    calc
      ‖h‖ ^ 2 ≤ (Real.sqrt lamMax * ‖ξ‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg h]) hh
      _ = lamMax * ‖ξ‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hmax_pos.le]
      _ ≤ ‖x‖ ^ 2 / 16 := by linarith
      _ = (‖x‖ / 4) ^ 2 := by ring
  have hh_le : ‖h‖ ≤ ‖x‖ / 4 := by
    have h1 := Real.sqrt_le_sqrt hh_sq
    rwa [Real.sqrt_sq (norm_nonneg h), Real.sqrt_sq (by linarith)] at h1
  have hth_le : ‖t • h‖ ≤ ‖x‖ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    calc
      t * ‖h‖ ≤ 1 * (‖x‖ / 4) := mul_le_mul ht.2 hh_le (norm_nonneg h) zero_le_one
      _ = ‖x‖ / 4 := one_mul _
      _ ≤ ‖x‖ / 2 := by linarith
  calc
    ‖x‖ / 2 = ‖x‖ - ‖x‖ / 2 := by ring
    _ ≤ ‖x‖ - ‖t • h‖ := by linarith
    _ = ‖x‖ - ‖-(t • h)‖ := by rw [norm_neg]
    _ ≤ ‖x - (-(t • h))‖ := norm_sub_norm_le x (-(t • h))
    _ = ‖x + t • h‖ := by rw [sub_neg_eq_add]

theorem exists_r_taylor_threshold (m R₀ D₂ lamMax α : ℝ)
    (hm : m ∈ Ioo (0 : ℝ) 1) (hR₀ : 0 < R₀) (hD₂ : 0 < D₂) (hmax : 0 < lamMax) (hα : 0 < α) :
    ∃ r_tay : ℝ, 1 ≤ r_tay ∧
      ∀ s : ℝ, r_tay ≤ s →
        α * D₂ * (s / 2) ^ (m - 1) * Real.sqrt lamMax * Real.sqrt (R₀ * Real.log s) ≤ 1 := by
  let p : ℝ := (1 - m) / 2
  have hp : 0 < p := by dsimp only [p]; linarith [hm.2]
  let C : ℝ := α * D₂ * (2 : ℝ) ^ (1 - m) * Real.sqrt lamMax * Real.sqrt (R₀ / (1 - m))
  have hC_nn : 0 ≤ C := by positivity
  let r_tay : ℝ := max 2 (C ^ (1 / p))
  refine ⟨r_tay, le_trans (by norm_num) (le_max_left _ _), fun s hs ↦ ?_⟩
  have hs2 : 2 ≤ s := (le_max_left _ _).trans hs
  have hs_pos : 0 < s := by linarith
  have h1m : 0 < 1 - m := by linarith [hm.2]
  have hlog : Real.log s ≤ s ^ (1 - m) / (1 - m) := log_le_rpow_div_self hs_pos h1m
  have hsqrt_log : Real.sqrt (R₀ * Real.log s) ≤ Real.sqrt (R₀ / (1 - m)) * s ^ p := by
    have h1 : R₀ * Real.log s ≤ (R₀ / (1 - m)) * s ^ (1 - m) := by
      calc
        R₀ * Real.log s ≤ R₀ * (s ^ (1 - m) / (1 - m)) := by gcongr
        _ = (R₀ / (1 - m)) * s ^ (1 - m) := by ring
    calc
      Real.sqrt (R₀ * Real.log s)
        ≤ Real.sqrt ((R₀ / (1 - m)) * s ^ (1 - m)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (R₀ / (1 - m)) * Real.sqrt (s ^ (1 - m)) :=
          Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (R₀ / (1 - m)) * s ^ p := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs_pos.le]
          congr 1
          ring
  have hs2_pow : (s / 2) ^ (m - 1) = (2 : ℝ) ^ (1 - m) * s ^ (-(1 - m)) := by
    rw [div_eq_mul_inv, Real.mul_rpow hs_pos.le (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show -(m - 1) = 1 - m by ring, show m - 1 = -(1 - m) by ring]
    ring
  have hprod_pow : s ^ (-(1 - m)) * s ^ p = s ^ (-p) := by
    rw [← Real.rpow_add hs_pos]
    congr 1
    dsimp only [p]
    ring
  have hC_le : C ≤ s ^ p := by
    have hr : C ^ (1 / p) ≤ s := (le_max_right _ _).trans hs
    by_cases hC0 : C = 0
    · rw [hC0]; positivity
    · have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC0)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hC_pos.le _) hr hp.le
      rwa [← Real.rpow_mul hC_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
  have hsp_le : C * s ^ (-p) ≤ 1 := by
    calc
      C * s ^ (-p)
        ≤ s ^ p * s ^ (-p) := mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hs_pos.le _)
      _ = s ^ (p + -p) := (Real.rpow_add hs_pos p (-p)).symm
      _ = 1 := by simp
  calc
    α * D₂ * (s / 2) ^ (m - 1) * Real.sqrt lamMax * Real.sqrt (R₀ * Real.log s)
      ≤ α * D₂ * ((2 : ℝ) ^ (1 - m) * s ^ (-(1 - m))) * Real.sqrt lamMax *
          (Real.sqrt (R₀ / (1 - m)) * s ^ p) := by
          gcongr
          rw [← hs2_pow]
    _ = C * (s ^ (-(1 - m)) * s ^ p) := by dsimp only [C]; ring
    _ = C * s ^ (-p) := by rw [hprod_pow]
    _ ≤ 1 := hsp_le

theorem potential_diff_le_along_segment {d : ℕ} {lamMin lamMax m : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsSubexponentialPotential U m)
    {d₁ D₁ d₂ D₂ d₃ D₃ r R R₀ : ℝ} (hR₀ : 0 < R₀)
    (hb : ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      (d₁ * ‖x‖ ^ m ≤ U x ∧ U x ≤ D₁ * ‖x‖ ^ m) ∧
      (d₂ * ‖x‖ ^ (m - 1) ≤ ‖∇ U x‖ ∧ ‖∇ U x‖ ≤ D₂ * ‖x‖ ^ (m - 1) ∧
        r ≤ ⟪‖∇ U x‖⁻¹ • ∇ U x, ‖x‖⁻¹ • x⟫_ℝ) ∧
      (d₃ * ‖x‖ ^ (m - 2) ≤ potentialHessianFrobNorm U x ∧
        potentialHessianFrobNorm U x ≤ D₃ * ‖x‖ ^ (m - 2)))
    {x ξ : EuclideanSpace ℝ (Fin d)} (γ : CovParam d lamMin lamMax)
    (hx_half : 2 * R ≤ ‖x‖) (hx_seg : max 4 (16 * lamMax * R₀) ≤ ‖x‖)
    (hξ : ‖ξ‖ ^ 2 ≤ R₀ * Real.log ‖x‖) :
    let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ
    |U (x + h) - U x| ≤ D₂ * (‖x‖ / 2) ^ (m - 1) * ‖h‖ ∧
      |U (x + h) - U x - ⟪∇ U x, h⟫_ℝ| ≤ (1 / 2) * D₃ * (‖x‖ / 2) ^ (m - 2) * ‖h‖ ^ 2 := by
  intro h
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ‖x‖ / 2 ≤ ‖x + t • h‖ := fun t ht ↦
    norm_segment_ge_half hmin hle hR₀ γ hx_seg hξ ht
  have hseg_ge_R : ∀ t ∈ Icc (0 : ℝ) 1, R ≤ ‖x + t • h‖ := fun t ht ↦ by
    linarith [hseg t ht]
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx_seg)
  have hderiv_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖∇ U (x + t • h)‖ ≤ D₂ * (‖x‖ / 2) ^ (m - 1) := by
    intro t ht
    have h1 := (hb (x + t • h) (hseg_ge_R t ht)).2.1.2.1
    have hm1 : m - 1 ≤ 0 := by linarith [hU.m_mem.2]
    have hpow := Real.rpow_le_rpow_of_nonpos (by linarith) (hseg t ht) hm1
    have hD₂ : 0 ≤ D₂ := by
      have hnn : 0 ≤ ‖∇ U (x + t • h)‖ := norm_nonneg _
      have hp : 0 < ‖x + t • h‖ ^ (m - 1) := Real.rpow_pos_of_pos (by linarith [hseg t ht]) _
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hpow hD₂)
  have hhess_le : ∀ t ∈ Icc (0 : ℝ) 1,
      potentialHessianFrobNorm U (x + t • h) ≤ D₃ * (‖x‖ / 2) ^ (m - 2) := by
    intro t ht
    have h1 := (hb (x + t • h) (hseg_ge_R t ht)).2.2.2
    have hm2 : m - 2 ≤ 0 := by linarith [hU.m_mem.2]
    have hpow := Real.rpow_le_rpow_of_nonpos (by linarith) (hseg t ht) hm2
    have hD₃ : 0 ≤ D₃ := by
      have hnn : 0 ≤ potentialHessianFrobNorm U (x + t • h) :=
        potentialHessianFrobNorm_nonneg U (x + t • h)
      have hp : 0 < ‖x + t • h‖ ^ (m - 2) := Real.rpow_pos_of_pos (by linarith [hseg t ht]) _
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left hpow hD₃)
  refine ⟨?_, ?_⟩
  · have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ U (x + s • h))
        (⟪∇ U (x + t • h), h⟫_ℝ) t := fun t ↦ by
      have h1 : HasFDerivAt U (fderiv ℝ U (x + t • h)) (x + t • h) :=
        (hU.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ ↦ x + s • h) h t :=
        (((hasDerivAt_id t).smul_const h).const_add x).congr_deriv (one_smul ℝ h)
      refine (h1.comp_hasDerivAt t h2).congr_deriv ?_
      rw [inner_gradient_left]
    have hftc : U (x + h) - U x = ∫ t in (0 : ℝ)..1, ⟪∇ U (x + t • h), h⟫_ℝ := by
      have hcont_g : Continuous (fun t : ℝ ↦ ⟪∇ U (x + t • h), h⟫_ℝ) := by
        have hgrad_cont : Continuous (∇ U) := by
          have h1 : ContDiff ℝ 1 U := hU.contDiff.of_le (by simp)
          exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous).comp
            (h1.continuous_fderiv (by simp))
        exact (hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
          continuous_const
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hline t)
        (hcont_g.intervalIntegrable 0 1)
      simpa using this.symm
    rw [hftc]
    have h_abs_int : |∫ t in (0 : ℝ)..1, ⟪∇ U (x + t • h), h⟫_ℝ| ≤
        ∫ t in (0 : ℝ)..1, |⟪∇ U (x + t • h), h⟫_ℝ| :=
      intervalIntegral.abs_integral_le_integral_abs zero_le_one
    have h_pt : ∀ t ∈ Icc (0 : ℝ) 1,
        |⟪∇ U (x + t • h), h⟫_ℝ| ≤ D₂ * (‖x‖ / 2) ^ (m - 1) * ‖h‖ := fun t ht ↦ by
      calc
        |⟪∇ U (x + t • h), h⟫_ℝ| ≤ ‖∇ U (x + t • h)‖ * ‖h‖ := abs_real_inner_le_norm _ _
        _ ≤ (D₂ * (‖x‖ / 2) ^ (m - 1)) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (hderiv_le t ht) (norm_nonneg h)
    have hcont_abs : Continuous (fun t : ℝ ↦ |⟪∇ U (x + t • h), h⟫_ℝ|) := by
      have hgrad_cont : Continuous (∇ U) := by
        have h1 : ContDiff ℝ 1 U := hU.contDiff.of_le (by simp)
        exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous).comp
          (h1.continuous_fderiv (by simp))
      exact ((hgrad_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).inner
        continuous_const).abs
    have h_mono := intervalIntegral.integral_mono_on zero_le_one
      (hcont_abs.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume)) h_pt
    exact (h_abs_int.trans h_mono).trans_eq (by simp)
  · simpa only [mul_assoc] using taylor_potential_sub_linear_le hU.contDiff hhess_le

theorem exp_mul_potential_taylor_bound {d : ℕ} {lamMin lamMax m : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsSubexponentialPotential U m)
    {d₁ D₁ d₂ D₂ d₃ D₃ r R R₀ α : ℝ} (hR₀ : 0 < R₀) (hα : 0 < α)
    (hb : ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      (d₁ * ‖x‖ ^ m ≤ U x ∧ U x ≤ D₁ * ‖x‖ ^ m) ∧
      (d₂ * ‖x‖ ^ (m - 1) ≤ ‖∇ U x‖ ∧ ‖∇ U x‖ ≤ D₂ * ‖x‖ ^ (m - 1) ∧
        r ≤ ⟪‖∇ U x‖⁻¹ • ∇ U x, ‖x‖⁻¹ • x⟫_ℝ) ∧
      (d₃ * ‖x‖ ^ (m - 2) ≤ potentialHessianFrobNorm U x ∧
        potentialHessianFrobNorm U x ≤ D₃ * ‖x‖ ^ (m - 2)))
    {x ξ : EuclideanSpace ℝ (Fin d)} (γ : CovParam d lamMin lamMax)
    (hx_half : 2 * R ≤ ‖x‖) (hx_seg : max 4 (16 * lamMax * R₀) ≤ ‖x‖)
    (hx_alpha : 2 * α ^ (-(1 / m)) ≤ ‖x‖)
    (hx_u1 : α * D₂ * (‖x‖ / 2) ^ (m - 1) * Real.sqrt lamMax * Real.sqrt (R₀ * Real.log ‖x‖) ≤ 1)
    (hξ : ‖ξ‖ ^ 2 ≤ R₀ * Real.log ‖x‖) :
    let h := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt γ.1) ξ
    |Real.exp (α * (U (x + h) - U x)) - 1 - α * ⟪∇ U x, h⟫_ℝ| ≤
      (2 ^ (2 * (1 - m)) * lamMax * D₂ ^ 2 + (1 / 2) * 2 ^ (2 * (1 - m)) * lamMax * D₃) *
        α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 := by
  intro h
  have hmax_pos : 0 < lamMax := lt_of_lt_of_le hmin hle
  have hx4 : 4 ≤ ‖x‖ := (le_max_left _ _).trans hx_seg
  have h_diff := potential_diff_le_along_segment hmin hle hU hR₀ hb γ hx_half hx_seg hξ
  have hh_le : ‖h‖ ≤ Real.sqrt lamMax * ‖ξ‖ := (γ.norm_sqrt_clm_bounds hmin ξ).2
  have hξ_le : ‖ξ‖ ≤ Real.sqrt (R₀ * Real.log ‖x‖) := by
    rw [← Real.sqrt_sq (norm_nonneg ξ)]
    exact Real.sqrt_le_sqrt hξ
  have hD₂_nn : 0 ≤ D₂ := by
    have := (hb x (by linarith)).2.1.2.1
    have hnn : 0 ≤ ‖∇ U x‖ := norm_nonneg _
    have hp : 0 < ‖x‖ ^ (m - 1) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  have hu_bd : |α * (U (x + h) - U x)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hα]
    calc
      α * |U (x + h) - U x| ≤ α * (D₂ * (‖x‖ / 2) ^ (m - 1) * ‖h‖) :=
          mul_le_mul_of_nonneg_left h_diff.1 hα.le
      _ ≤ α * (D₂ * (‖x‖ / 2) ^ (m - 1) * (Real.sqrt lamMax * ‖ξ‖)) := by gcongr
      _ ≤ α * (D₂ * (‖x‖ / 2) ^ (m - 1) * (Real.sqrt lamMax * Real.sqrt (R₀ * Real.log ‖x‖))) := by
          gcongr
      _ = α * D₂ * (‖x‖ / 2) ^ (m - 1) * Real.sqrt lamMax * Real.sqrt (R₀ * Real.log ‖x‖) := by ring
      _ ≤ 1 := hx_u1
  have h_exp_tay := Real.abs_exp_sub_one_sub_id_le hu_bd
  have hpow_half : (‖x‖ / 2) ^ (2 * (m - 1)) = 2 ^ (2 * (1 - m)) * ‖x‖ ^ (2 * (m - 1)) := by
    rw [div_eq_mul_inv, Real.mul_rpow (by linarith) (by norm_num), Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(2 * (m - 1)) = 2 * (1 - m) by ring]
    ring
  have hh_sq : ‖h‖ ^ 2 ≤ lamMax * ‖ξ‖ ^ 2 := by
    calc
      ‖h‖ ^ 2 ≤ (Real.sqrt lamMax * ‖ξ‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg h]) hh_le
      _ = lamMax * ‖ξ‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hmax_pos.le]
  have h1_term : (α * (U (x + h) - U x)) ^ 2 ≤
      2 ^ (2 * (1 - m)) * lamMax * D₂ ^ 2 * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 := by
    have hsq_rhs_nn : 0 ≤ D₂ * (‖x‖ / 2) ^ (m - 1) * ‖h‖ := by positivity
    have hsq : |U (x + h) - U x| ^ 2 ≤ (D₂ * (‖x‖ / 2) ^ (m - 1) * ‖h‖) ^ 2 :=
      sq_le_sq' (by linarith [abs_nonneg (U (x + h) - U x), hsq_rhs_nn]) h_diff.1
    rw [sq_abs] at hsq
    calc
      (α * (U (x + h) - U x)) ^ 2 = α ^ 2 * (U (x + h) - U x) ^ 2 := by ring
      _ ≤ α ^ 2 * (D₂ * (‖x‖ / 2) ^ (m - 1) * ‖h‖) ^ 2 := by gcongr
      _ = α ^ 2 * D₂ ^ 2 * ((‖x‖ / 2) ^ (m - 1)) ^ 2 * ‖h‖ ^ 2 := by ring
      _ = α ^ 2 * D₂ ^ 2 * (‖x‖ / 2) ^ (2 * (m - 1)) * ‖h‖ ^ 2 := by
          congr 2; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring
      _ ≤ α ^ 2 * D₂ ^ 2 * (2 ^ (2 * (1 - m)) * ‖x‖ ^ (2 * (m - 1))) * (lamMax * ‖ξ‖ ^ 2) := by
          rw [hpow_half]; gcongr
      _ = 2 ^ (2 * (1 - m)) * lamMax * D₂ ^ 2 * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 := by ring
  have hα_m : (‖x‖ / 2) ^ (m - 2) ≤ α * (‖x‖ / 2) ^ (2 * (m - 1)) := by
    have h_le : (‖x‖ / 2) ^ (-m) ≤ α := by
      have h1 : α ^ (-(1 / m)) ≤ ‖x‖ / 2 := by linarith
      have hm_pos : 0 < m := hU.m_mem.1
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hα.le _) h1 hm_pos.le
      rw [← Real.rpow_mul hα.le, neg_mul, one_div_mul_cancel hm_pos.ne'] at h2
      have h3 := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hα (-1)) h2
        (by norm_num : (-1 : ℝ) ≤ 0)
      rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul hα.le] at h3
      simpa using h3
    calc
      (‖x‖ / 2) ^ (m - 2) = (‖x‖ / 2) ^ (-m) * (‖x‖ / 2) ^ (2 * (m - 1)) := by
          rw [← Real.rpow_add (by linarith)]; congr 1; ring
      _ ≤ α * (‖x‖ / 2) ^ (2 * (m - 1)) := by gcongr
  have hD₃_nn : 0 ≤ D₃ := by
    have := (hb x (by linarith)).2.2.2
    have hnn : 0 ≤ potentialHessianFrobNorm U x := potentialHessianFrobNorm_nonneg U x
    have hp : 0 < ‖x‖ ^ (m - 2) := Real.rpow_pos_of_pos (by linarith) _
    nlinarith
  have h2_term : |α * (U (x + h) - U x) - α * ⟪∇ U x, h⟫_ℝ| ≤
      (1 / 2) * 2 ^ (2 * (1 - m)) * lamMax * D₃ * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 := by
    rw [show α * (U (x + h) - U x) - α * ⟪∇ U x, h⟫_ℝ = α * (U (x + h) - U x - ⟪∇ U x, h⟫_ℝ)
      by ring, abs_mul, abs_of_pos hα]
    calc
      α * |U (x + h) - U x - ⟪∇ U x, h⟫_ℝ|
        ≤ α * ((1 / 2) * D₃ * (‖x‖ / 2) ^ (m - 2) * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h_diff.2 hα.le
      _ ≤ α * ((1 / 2) * D₃ * (α * (‖x‖ / 2) ^ (2 * (m - 1))) * (lamMax * ‖ξ‖ ^ 2)) := by
            gcongr
      _ = (1 / 2) * 2 ^ (2 * (1 - m)) * lamMax * D₃ * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 := by
            rw [hpow_half]; ring
  calc
    |Real.exp (α * (U (x + h) - U x)) - 1 - α * ⟪∇ U x, h⟫_ℝ|
      ≤ |Real.exp (α * (U (x + h) - U x)) - 1 - α * (U (x + h) - U x)| +
          |α * (U (x + h) - U x) - α * ⟪∇ U x, h⟫_ℝ| := by
          have := abs_add_le (Real.exp (α * (U (x + h) - U x)) - 1 - α * (U (x + h) - U x))
            (α * (U (x + h) - U x) - α * ⟪∇ U x, h⟫_ℝ)
          simpa [sub_add_sub_cancel] using this
    _ ≤ (α * (U (x + h) - U x)) ^ 2 + |α * (U (x + h) - U x) - α * ⟪∇ U x, h⟫_ℝ| :=
          add_le_add h_exp_tay le_rfl
    _ ≤ (2 ^ (2 * (1 - m)) * lamMax * D₂ ^ 2 * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2) +
          ((1 / 2) * 2 ^ (2 * (1 - m)) * lamMax * D₃ * α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2) :=
          add_le_add h1_term h2_term
    _ = (2 ^ (2 * (1 - m)) * lamMax * D₂ ^ 2 + (1 / 2) * 2 ^ (2 * (1 - m)) * lamMax * D₃) *
          α ^ 2 * ‖x‖ ^ (2 * (m - 1)) * ‖ξ‖ ^ 2 := by ring

end TaylorAndSegment

end Papers.arxiv_2411_17084
