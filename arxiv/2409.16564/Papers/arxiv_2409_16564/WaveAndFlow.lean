module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Wang, Alexandre H Thiery, "Normalizing
   flow regularization for photoacoustic tomography", arXiv:2409.16564,
   https://arxiv.org/abs/2409.16564, DOI: https://doi.org/10.1088/1361-6420/ad7d30. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16564.WaveAndMapDefs
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Topology.Algebra.Module.Determinant

/-!
# PAT Wave Model, Bayesian MAP Equivalence, and Normalizing Flows

Formalizes the photoacoustic tomography (PAT) forward wave model, Bayesian MAP objective
equivalences, and general normalizing flow change-of-variables and MLE objectives from Chao Wang
and Alexandre H. Thiery's *Normalizing flow regularization for photoacoustic tomography*
(`arXiv:2409.16564`, compiled source `glow_3rd_clean.tex`).

## Main declarations

* **PAT wave model and Bayesian MAP (`sec:PAT.IP`, `eq:wave`, line 291, `eq.post`, `eq.MAP`)**:
  `Papers.arxiv_2409_16564.kirchhoffPressure_zero`,
  `Papers.arxiv_2409_16564.deriv_kirchhoffPressure_zero`,
  `Papers.arxiv_2409_16564.kirchhoffPressure_waveEq`,
  `Papers.arxiv_2409_16564.deriv_mul_sphericalMean_eq_kirchhoffPressure`,
  `Papers.arxiv_2409_16564.deriv_mul_speed_mul_sphericalMean_eq`,
  `Papers.arxiv_2409_16564.kirchhoffPressure_eq_surface`,
  `Papers.arxiv_2409_16564.kirchhoffPressure_eq_zero_before_arrival`,
  `Papers.arxiv_2409_16564.kirchhoffPressure_eq_zero_after_departure`,
  `Papers.arxiv_2409_16564.posteriorUnnormDensity_nonneg`,
  `Papers.arxiv_2409_16564.posteriorUnnormDensity_pos`,
  `Papers.arxiv_2409_16564.integral_posteriorDensity_eq_one`,
  `Papers.arxiv_2409_16564.posteriorDensity_eq_bayes_gaussian`,
  `Papers.arxiv_2409_16564.weightedDataMisfit_smul_one`,
  `Papers.arxiv_2409_16564.isMinOn_weightedMapObj_smul_one_iff`,
  `Papers.arxiv_2409_16564.isMaxOn_posteriorDensity_smul_one_iff`.
* **Normalizing flows (`sec:NF`, `eq.pi.theta`, `eq.chain.rule`, `eq.fitting.flow`,
  `eq:objective`)**:
  `Papers.arxiv_2409_16564.NormalizingFlow.abs_det_fderiv_genMap_mul_normMap`,
  `Papers.arxiv_2409_16564.NormalizingFlow.pushforwardDensity_nonneg`,
  `Papers.arxiv_2409_16564.NormalizingFlow.pushforwardDensity_pos`,
  `Papers.arxiv_2409_16564.NormalizingFlow.integral_smul_pushforwardDensity`,
  `Papers.arxiv_2409_16564.NormalizingFlow.map_genMap_withDensity`,
  `Papers.arxiv_2409_16564.NormalizingFlow.map_normMap_withDensity`,
  `Papers.arxiv_2409_16564.NormalizingFlow.map_genMap_stdGaussian`,
  `Papers.arxiv_2409_16564.NormalizingFlow.map_normMap_pushforward_stdGaussian`,
  `Papers.arxiv_2409_16564.composeLogDetSum`,
  `Papers.arxiv_2409_16564.NormalizingFlow.logDet_composeList`,
  `Papers.arxiv_2409_16564.NormalizingFlow.abs_det_fderiv_composeList`,
  `Papers.arxiv_2409_16564.NormalizingFlow.neg_log_pushforwardDensity_stdGaussian`,
  `Papers.arxiv_2409_16564.NormalizingFlow.isMinOn_negLogLik_iff_isMinOn_gaussianNegLogLik`,
  `Papers.arxiv_2409_16564.NormalizingFlow.posteriorNormConst_pos_stdGaussian`,
  `Papers.arxiv_2409_16564.NormalizingFlow.isProbabilityMeasure_posteriorMeasure_stdGaussian`,
  `Papers.arxiv_2409_16564.NormalizingFlow.isMaxOn_posteriorDensity_stdGaussian_iff`,
  `Papers.arxiv_2409_16564.NormalizingFlow.continuous_logDet`,
  `Papers.arxiv_2409_16564.NormalizingFlow.continuous_regularizer`,
  `Papers.arxiv_2409_16564.NormalizingFlow.fderiv_scaleShift`,
  `Papers.arxiv_2409_16564.NormalizingFlow.logDet_scaleShift`,
  `Papers.arxiv_2409_16564.NormalizingFlow.regularizer_scaleShift`.

## Source correspondence

* `sec:PAT.IP`, `eq:wave`, line 291, `eq:IP`, `eq.post`, `eq.MAP`, line 656: PAT Kirchhoff wave
  equation, finite propagation speed, surface integral, Gaussian Bayes posterior normalization, and
  isotropic MAP equivalence.
* `sec:NF`, `eq.pi.theta`, `eq.chain.rule`, `eq.fitting.flow`, `eq:objective`: pushforward and
  normalizing measure identities, expectation change of variables, composite log-determinant chain
  rule, Gaussian MLE, unconditional NFR posterior MAP equivalence, and scaling example.

## Formalization notes

Line 291 of `glow_3rd_clean.tex` states
`p(r, t) = ∂_t { c_0 t (A p_0)(r, c_0 t) }`, which produces `c_0 * kirchhoffPressure p₀ c₀ r t`
rather than `kirchhoffPressure p₀ c₀ r t`; both the corrected identity
`deriv (fun s ↦ s * sphericalMean p₀ (c₀ * s) r) t = kirchhoffPressure p₀ c₀ r t` and the
factor-`c₀` identity are proved below (see `Papers/arxiv_2409_16564/README.md`).
-/

public section

namespace Papers.arxiv_2409_16564

open Filter InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Real Topology

/-! ### 1. Photoacoustic Wave Model and Bayesian MAP Objectives -/

section PATWaveModel

/-- Initial pressure condition `p(r, 0) = p₀(r)` for `C^1` initial pressure `p₀`. -/
theorem kirchhoffPressure_zero {p₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp₀ : ContDiff ℝ 1 p₀) (c₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffPressure p₀ c₀ r 0 = p₀ r := by
  rw [kirchhoffPressure_def, mul_zero]
  exact TauCeti.kirchhoffWaveOp_self hp₀ 0 0 r

/-- Initial velocity condition `∂_t p(r, 0) = 0` for `C^2` initial pressure `p₀`. -/
theorem deriv_kirchhoffPressure_zero {p₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp₀ : ContDiff ℝ 2 p₀) (c₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    deriv (fun t ↦ kirchhoffPressure p₀ c₀ r t) 0 = 0 := by
  set u : ℝ → ℝ := fun τ ↦ TauCeti.kirchhoffWaveOp p₀ 0 0 τ r
  have hu : ContDiff ℝ 1 u :=
    (TauCeti.contDiff_kirchhoffWaveOp (k := 1) hp₀ contDiff_const 0).comp
      (contDiff_id.prodMk contDiff_const)
  have hud : HasDerivAt u (deriv u 0) (c₀ * 0) := by
    simpa only [mul_zero] using (hu.differentiable one_ne_zero 0).hasDerivAt
  have h0 : deriv u 0 = 0 := TauCeti.deriv_kirchhoffWaveOp_self hp₀ contDiff_const 0 r
  have hfun : (fun t ↦ kirchhoffPressure p₀ c₀ r t) = fun t ↦ u (c₀ * t) :=
    funext fun t ↦ kirchhoffPressure_def p₀ c₀ r t
  have hlin : HasDerivAt (fun t : ℝ ↦ c₀ * t) c₀ 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul c₀
  have hcomp : HasDerivAt (fun t ↦ u (c₀ * t)) (deriv u 0 * c₀) 0 := hud.comp 0 hlin
  rw [hfun, hcomp.deriv, h0, zero_mul]

/-- Constant-speed 3D acoustic wave PDE `∂_t^2 p(r, t) - c₀^2 Δ_r p(r, t) = 0` for `C^3` initial
pressure `p₀`. -/
theorem kirchhoffPressure_waveEq {p₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp₀ : ContDiff ℝ 3 p₀) (c₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (deriv (fun s ↦ kirchhoffPressure p₀ c₀ r s)) t -
      c₀ ^ 2 * Δ (fun x ↦ kirchhoffPressure p₀ c₀ x t) r = 0 := by
  set u : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun τ x ↦ TauCeti.kirchhoffWaveOp p₀ 0 0 τ x
  set ur : ℝ → ℝ := fun τ ↦ u τ r
  have hu2 : ContDiff ℝ 2 (fun p : ℝ × EuclideanSpace ℝ (Fin 3) ↦ u p.1 p.2) :=
    TauCeti.contDiff_kirchhoffWaveOp (k := 2) hp₀ contDiff_const 0
  have hur2 : ContDiff ℝ 2 ur := hu2.comp (contDiff_id.prodMk contDiff_const)
  have hur1 : Differentiable ℝ ur := hur2.differentiable (by norm_num)
  have hdur1 : Differentiable ℝ (deriv ur) := hur2.deriv'.differentiable one_ne_zero
  have hd1 : (fun s ↦ deriv (fun s' ↦ kirchhoffPressure p₀ c₀ r s') s) =
      fun s ↦ c₀ * deriv ur (c₀ * s) := funext fun s ↦ by
    have hfun : (fun s' ↦ kirchhoffPressure p₀ c₀ r s') = fun s' ↦ ur (c₀ * s') :=
      funext fun s' ↦ kirchhoffPressure_def p₀ c₀ r s'
    have hlin : HasDerivAt (fun s' : ℝ ↦ c₀ * s') c₀ s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul c₀
    have hcomp : HasDerivAt (fun s' ↦ ur (c₀ * s')) (deriv ur (c₀ * s) * c₀) s :=
      (hur1 (c₀ * s)).hasDerivAt.comp s hlin
    rw [hfun, hcomp.deriv, mul_comm]
  have hd2 : HasDerivAt (fun s ↦ c₀ * deriv ur (c₀ * s))
      (c₀ ^ 2 * deriv (deriv ur) (c₀ * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ c₀ * s) c₀ t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul c₀
    have hcomp : HasDerivAt (fun s ↦ deriv ur (c₀ * s)) (deriv (deriv ur) (c₀ * t) * c₀) t :=
      (hdur1 (c₀ * t)).hasDerivAt.comp t hlin
    simpa only [sq, mul_assoc, mul_comm] using hcomp.const_mul c₀
  have hx : (fun x ↦ kirchhoffPressure p₀ c₀ x t) = fun x ↦ u (c₀ * t) x :=
    funext fun x ↦ kirchhoffPressure_def p₀ c₀ x t
  have hwave := TauCeti.kirchhoffWaveOp_waveEq (by simp) hp₀ (g := 0) contDiff_const 0 (c₀ * t) r
  rw [show (deriv fun s ↦ kirchhoffPressure p₀ c₀ r s) =
      fun s ↦ c₀ * deriv ur (c₀ * s) from hd1, hd2.deriv, hx]
  calc
    c₀ ^ 2 * deriv (deriv ur) (c₀ * t) - c₀ ^ 2 * Δ (fun x ↦ u (c₀ * t) x) r
        = c₀ ^ 2 * (deriv (deriv ur) (c₀ * t) - Δ (fun x ↦ u (c₀ * t) x) r) := by ring
    _ = c₀ ^ 2 * (deriv (deriv fun s ↦ TauCeti.kirchhoffWaveOp p₀ 0 0 s r) (c₀ * t) -
          Δ (fun y ↦ TauCeti.kirchhoffWaveOp p₀ 0 0 (c₀ * t) y) r) := rfl
    _ = c₀ ^ 2 * 0 := by rw [hwave]
    _ = 0 := mul_zero _

private lemma hasDerivAt_mul_sphericalMean_scaled {p₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp₀ : ContDiff ℝ 1 p₀) (c₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ s * TauCeti.sphericalMean p₀ (c₀ * s) r)
      (kirchhoffPressure p₀ c₀ r t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c₀ * s) c₀ t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c₀
  have hM : HasDerivAt (fun s ↦ TauCeti.sphericalMean p₀ (c₀ * s) r)
      (TauCeti.radialDerivSphericalMean p₀ (c₀ * t) r * c₀) t :=
    (TauCeti.hasDerivAt_sphericalMean hp₀ (c₀ * t) r).comp t hlin
  refine ((hasDerivAt_id' t).mul hM).congr_deriv ?_
  rw [kirchhoffPressure_def, TauCeti.kirchhoffWaveOp_eq_expanded hp₀,
    TauCeti.kirchhoffWaveOpExpanded_def, sub_zero, TauCeti.sphericalMean_zero, smul_zero,
    add_zero, smul_eq_mul]
  ring

/-- Kirchhoff spherical-mean time-derivative identity:
`∂_t { t * (A p₀)(r, c₀ t) } = kirchhoffPressure p₀ c₀ r t` for `C^1` initial pressure `p₀`. -/
theorem deriv_mul_sphericalMean_eq_kirchhoffPressure {p₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp₀ : ContDiff ℝ 1 p₀) (c₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun s ↦ s * TauCeti.sphericalMean p₀ (c₀ * s) r) t =
      kirchhoffPressure p₀ c₀ r t :=
  (hasDerivAt_mul_sphericalMean_scaled hp₀ c₀ r t).deriv

/-- Speed-scaled spherical-mean time-derivative identity for `C^1` initial pressure `p₀`:
`∂_t { (c₀ * t) * (A p₀)(r, c₀ t) } = c₀ * kirchhoffPressure p₀ c₀ r t`. -/
theorem deriv_mul_speed_mul_sphericalMean_eq {p₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp₀ : ContDiff ℝ 1 p₀) (c₀ : ℝ) (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    deriv (fun s ↦ (c₀ * s) * TauCeti.sphericalMean p₀ (c₀ * s) r) t =
      c₀ * kirchhoffPressure p₀ c₀ r t := by
  have hfun : (fun s ↦ (c₀ * s) * TauCeti.sphericalMean p₀ (c₀ * s) r) =
      fun s ↦ c₀ * (s * TauCeti.sphericalMean p₀ (c₀ * s) r) :=
    funext fun s ↦ mul_assoc c₀ s _
  rw [hfun]
  exact ((hasDerivAt_mul_sphericalMean_scaled hp₀ c₀ r t).const_mul c₀).deriv

/-- Outward-normal Hausdorff surface integral representation of `kirchhoffPressure` when
`0 < c₀ * t` and `ContDiff ℝ 1 p₀`. -/
theorem kirchhoffPressure_eq_surface {p₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp₀ : ContDiff ℝ 1 p₀) {c₀ t : ℝ} (hct : 0 < c₀ * t)
    (r : EuclideanSpace ℝ (Fin 3)) :
    kirchhoffPressure p₀ c₀ r t = TauCeti.kirchhoffWaveOpSurface p₀ 0 0 (c₀ * t) r := by
  rw [kirchhoffPressure_def]
  exact TauCeti.kirchhoffWaveOp_eq_surface (by simp) hp₀ continuous_const hct r

/-- Finite speed of propagation before the acoustic arrival time `T₀ = (‖r - x₀‖ - R) / c₀`:
if `p₀` is `C¹` and supported in `closedBall x₀ R`, `0 < c₀`, `0 ≤ t`, and
`t < (‖r - x₀‖ - R) / c₀`, then `kirchhoffPressure p₀ c₀ r t = 0`. -/
theorem kirchhoffPressure_eq_zero_before_arrival {p₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp₀ : ContDiff ℝ 1 p₀) {x₀ r : EuclideanSpace ℝ (Fin 3)} {R c₀ t : ℝ}
    (hsupp : Function.support p₀ ⊆ closedBall x₀ R) (hc₀ : 0 < c₀) (ht₀ : 0 ≤ t)
    (ht : t < (‖r - x₀‖ - R) / c₀) :
    kirchhoffPressure p₀ c₀ r t = 0 := by
  rw [kirchhoffPressure_def]
  refine TauCeti.kirchhoffWaveOp_eq_zero_of_abs_sub_lt hp₀ hsupp (by simp) ?_
  rw [sub_zero, abs_of_nonneg (mul_nonneg hc₀.le ht₀), mul_comm]
  exact (lt_div_iff₀ hc₀).mp ht

/-- Strong Huygens vanishing after the acoustic wave front passes `closedBall x₀ R`:
if `p₀` is `C¹` and supported in `closedBall x₀ R`, `0 < c₀`, `0 ≤ ‖r - x₀‖ + R`, and
`(‖r - x₀‖ + R) / c₀ < t`, then `kirchhoffPressure p₀ c₀ r t = 0`. -/
theorem kirchhoffPressure_eq_zero_after_departure {p₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp₀ : ContDiff ℝ 1 p₀) {x₀ r : EuclideanSpace ℝ (Fin 3)} {R c₀ t : ℝ}
    (hsupp : Function.support p₀ ⊆ closedBall x₀ R) (hc₀ : 0 < c₀)
    (hR : 0 ≤ ‖r - x₀‖ + R) (ht : (‖r - x₀‖ + R) / c₀ < t) :
    kirchhoffPressure p₀ c₀ r t = 0 := by
  rw [kirchhoffPressure_def]
  refine TauCeti.kirchhoffWaveOp_eq_zero_of_lt_abs_sub hp₀ hsupp (by simp) ?_
  have ht₀ : 0 < t := (div_nonneg hR hc₀.le).trans_lt ht
  rw [sub_zero, abs_of_pos (mul_pos hc₀ ht₀), mul_comm]
  exact (div_lt_iff₀ hc₀).mp ht

end PATWaveModel

section BayesianPosterior

/-- Nonnegativity of `posteriorUnnormDensity` wherever the prior density is nonnegative. -/
theorem posteriorUnnormDensity_nonneg {Dx Dy : ℕ} (Γ : Matrix (Fin Dy) (Fin Dy) ℝ)
    (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    {piPrior : EuclideanSpace ℝ (Fin Dx) → ℝ} (y : EuclideanSpace ℝ (Fin Dy))
    {x : EuclideanSpace ℝ (Fin Dx)} (hpi : 0 ≤ piPrior x) :
    0 ≤ posteriorUnnormDensity Γ F piPrior y x := by
  rw [posteriorUnnormDensity_def]
  exact mul_nonneg hpi (Real.exp_nonneg _)

/-- Strict positivity of `posteriorUnnormDensity` wherever the prior density is strictly
positive. -/
theorem posteriorUnnormDensity_pos {Dx Dy : ℕ} (Γ : Matrix (Fin Dy) (Fin Dy) ℝ)
    (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    {piPrior : EuclideanSpace ℝ (Fin Dx) → ℝ} (y : EuclideanSpace ℝ (Fin Dy))
    {x : EuclideanSpace ℝ (Fin Dx)} (hpi : 0 < piPrior x) :
    0 < posteriorUnnormDensity Γ F piPrior y x := by
  rw [posteriorUnnormDensity_def]
  exact mul_pos hpi (Real.exp_pos _)

/-- Nonnegativity of `posteriorDensity` when `0 ≤ piPrior x` and `0 ≤ posteriorNormConst`. -/
theorem posteriorDensity_nonneg {Dx Dy : ℕ} {Γ : Matrix (Fin Dy) (Fin Dy) ℝ}
    {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy)}
    {piPrior : EuclideanSpace ℝ (Fin Dx) → ℝ} {y : EuclideanSpace ℝ (Fin Dy)}
    {x : EuclideanSpace ℝ (Fin Dx)}
    (hpi : 0 ≤ piPrior x) (hZ : 0 ≤ posteriorNormConst Γ F piPrior y) :
    0 ≤ posteriorDensity Γ F piPrior y x := by
  rw [posteriorDensity_def]
  exact mul_nonneg (inv_nonneg.mpr hZ) (posteriorUnnormDensity_nonneg Γ F y hpi)

/-- Strict positivity of `posteriorDensity` when `0 < piPrior x` and `0 < posteriorNormConst`. -/
theorem posteriorDensity_pos {Dx Dy : ℕ} {Γ : Matrix (Fin Dy) (Fin Dy) ℝ}
    {F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy)}
    {piPrior : EuclideanSpace ℝ (Fin Dx) → ℝ} {y : EuclideanSpace ℝ (Fin Dy)}
    {x : EuclideanSpace ℝ (Fin Dx)}
    (hpi : 0 < piPrior x) (hZ : 0 < posteriorNormConst Γ F piPrior y) :
    0 < posteriorDensity Γ F piPrior y x := by
  rw [posteriorDensity_def]
  exact mul_pos (inv_pos.mpr hZ) (posteriorUnnormDensity_pos Γ F y hpi)

/-- Normalization of `posteriorDensity`: `∫ x, posteriorDensity Γ F piPrior y x = 1` whenever
the normalization constant `posteriorNormConst Γ F piPrior y` is nonzero. -/
theorem integral_posteriorDensity_eq_one {Dx Dy : ℕ} (Γ : Matrix (Fin Dy) (Fin Dy) ℝ)
    (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (piPrior : EuclideanSpace ℝ (Fin Dx) → ℝ) (y : EuclideanSpace ℝ (Fin Dy))
    (hZ : posteriorNormConst Γ F piPrior y ≠ 0) :
    ∫ x, posteriorDensity Γ F piPrior y x = 1 := by
  simp_rw [posteriorDensity_apply]
  rw [integral_const_mul, ← posteriorNormConst_def, inv_mul_cancel₀ hZ]

/-- Exact Bayes' rule bridge from the additive Gaussian observation model `y = F x + η` with
`η ~ N(0, Γ)` (`Γ.PosDef`): normalizing `piPrior x * multivariateGaussianPDFReal 0 Γ (y - F x)` by
its marginal evidence integral recovers `posteriorDensity Γ F piPrior y x`. -/
theorem posteriorDensity_eq_bayes_gaussian {Dx Dy : ℕ} {Γ : Matrix (Fin Dy) (Fin Dy) ℝ}
    (hΓ : Γ.PosDef) (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (piPrior : EuclideanSpace ℝ (Fin Dx) → ℝ) (y : EuclideanSpace ℝ (Fin Dy))
    (x : EuclideanSpace ℝ (Fin Dx)) :
    (∫ x', piPrior x' * Probability.multivariateGaussianPDFReal 0 Γ (y - F x'))⁻¹ *
        (piPrior x * Probability.multivariateGaussianPDFReal 0 Γ (y - F x)) =
      posteriorDensity Γ F piPrior y x := by
  set c : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin Dy) : ℝ) / 2) * Γ.det ^ (-(1 : ℝ) / 2)
  have hc : c ≠ 0 := by
    have hdet : 0 < Γ.det := hΓ.det_pos
    dsimp only [c]
    positivity
  have hpoint : ∀ z, piPrior z * Probability.multivariateGaussianPDFReal 0 Γ (y - F z) =
      c * posteriorUnnormDensity Γ F piPrior y z := fun z ↦ by
    rw [Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [sub_zero, posteriorUnnormDensity_def, weightedDataMisfit_def]
    have hexp : -⟪y - F z, Γ⁻¹.toEuclideanLin (y - F z)⟫_ℝ / 2 =
        -((1 / 2 : ℝ) * ⟪y - F z, Γ⁻¹.toEuclideanLin (y - F z)⟫_ℝ) := by ring
    rw [hexp]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul, ← posteriorNormConst_def, posteriorDensity_def, mul_inv_rev,
    mul_assoc, inv_mul_cancel_left₀ hc]

/-- When `piPrior` is nonnegative and `0 < posteriorNormConst Γ F piPrior y`, the posterior
measure `posteriorMeasure Γ F piPrior y` is a probability measure. -/
theorem isProbabilityMeasure_posteriorMeasure {Dx Dy : ℕ} (Γ : Matrix (Fin Dy) (Fin Dy) ℝ)
    (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    {piPrior : EuclideanSpace ℝ (Fin Dx) → ℝ} (hpi : ∀ x, 0 ≤ piPrior x)
    (y : EuclideanSpace ℝ (Fin Dy)) (hZ : 0 < posteriorNormConst Γ F piPrior y) :
    IsProbabilityMeasure (posteriorMeasure Γ F piPrior y) := by
  refine ⟨?_⟩
  have hint_unnorm : Integrable (posteriorUnnormDensity Γ F piPrior y) := by
    by_contra hnot
    rw [posteriorNormConst_def, integral_undef hnot] at hZ
    exact lt_irrefl 0 hZ
  have hint : Integrable (posteriorDensity Γ F piPrior y) := by
    rw [show posteriorDensity Γ F piPrior y = fun x ↦
        (posteriorNormConst Γ F piPrior y)⁻¹ * posteriorUnnormDensity Γ F piPrior y x from
      funext (posteriorDensity_apply Γ F piPrior y)]
    exact hint_unnorm.const_mul _
  rw [posteriorMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun x ↦ posteriorDensity_nonneg (hpi x) hZ.le),
    integral_posteriorDensity_eq_one Γ F piPrior y hZ.ne', ENNReal.ofReal_one]

/-- Isotropic noise covariance `Γ = λ • I` reduces `weightedDataMisfit` to
`lam⁻¹ * ((1 / 2) * ‖y - F x‖ ^ 2)`. -/
theorem weightedDataMisfit_smul_one {Dx Dy : ℕ} (lam : ℝ)
    (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (y : EuclideanSpace ℝ (Fin Dy)) (x : EuclideanSpace ℝ (Fin Dx)) :
    weightedDataMisfit (lam • 1) F y x = lam⁻¹ * ((1 / 2 : ℝ) * ‖y - F x‖ ^ 2) := by
  have hinv : (lam • (1 : Matrix (Fin Dy) (Fin Dy) ℝ))⁻¹ = lam⁻¹ • 1 := by
    by_cases hlam : lam = 0
    · subst hlam
      simp
    · refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hlam, one_smul]
  rw [weightedDataMisfit_def, hinv, Matrix.toLpLin_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, WithLp.toLp_smul, WithLp.toLp_ofLp, inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

/-- Isotropic covariance scaling identity relating `weightedMapObj (lam • 1)` and
`tikhonovMapObj` for `lam ≠ 0`. -/
theorem weightedMapObj_smul_one {Dx Dy : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (R : EuclideanSpace ℝ (Fin Dx) → ℝ)
    (y : EuclideanSpace ℝ (Fin Dy)) (x : EuclideanSpace ℝ (Fin Dx)) :
    weightedMapObj (lam • 1) F R y x = lam⁻¹ * tikhonovMapObj F R lam y x := by
  rw [weightedMapObj_def, tikhonovMapObj_def, weightedDataMisfit_smul_one]
  field_simp [hlam]

/-- Equivalence of global minimizers between `weightedMapObj (lam • 1)` and `tikhonovMapObj`
for isotropic noise variance `0 < lam`. -/
theorem isMinOn_weightedMapObj_smul_one_iff {Dx Dy : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (piPrior : EuclideanSpace ℝ (Fin Dx) → ℝ) (y : EuclideanSpace ℝ (Fin Dy))
    (x : EuclideanSpace ℝ (Fin Dx)) :
    IsMinOn (weightedMapObj (lam • 1) F (fun z ↦ -Real.log (piPrior z)) y) Set.univ x ↔
      IsMinOn (tikhonovMapObj F (fun z ↦ -Real.log (piPrior z)) lam y) Set.univ x := by
  have hinv : 0 < lam⁻¹ := inv_pos.mpr hlam
  simp only [isMinOn_univ_iff, weightedMapObj_smul_one hlam.ne']
  constructor <;> intro h z
  · exact (mul_le_mul_iff_of_pos_left hinv).mp (h z)
  · exact mul_le_mul_of_nonneg_left (h z) hinv.le

/-- Equivalence between maximizing `posteriorDensity` and minimizing `weightedMapObj` when the
prior density and normalization constant are strictly positive everywhere. -/
theorem isMaxOn_posteriorDensity_iff_isMinOn_weightedMapObj {Dx Dy : ℕ}
    (Γ : Matrix (Fin Dy) (Fin Dy) ℝ)
    (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    {piPrior : EuclideanSpace ℝ (Fin Dx) → ℝ} (hpi : ∀ z, 0 < piPrior z)
    (y : EuclideanSpace ℝ (Fin Dy)) (hZ : 0 < posteriorNormConst Γ F piPrior y)
    (x : EuclideanSpace ℝ (Fin Dx)) :
    IsMaxOn (posteriorDensity Γ F piPrior y) Set.univ x ↔
      IsMinOn (weightedMapObj Γ F (fun z ↦ -Real.log (piPrior z)) y) Set.univ x := by
  have hform : ∀ z, posteriorDensity Γ F piPrior y z =
      (posteriorNormConst Γ F piPrior y)⁻¹ *
        Real.exp (-weightedMapObj Γ F (fun w ↦ -Real.log (piPrior w)) y z) := fun z ↦ by
    rw [posteriorDensity_def, posteriorUnnormDensity_def, weightedMapObj_def, neg_add, neg_neg,
      Real.exp_add, Real.exp_log (hpi z)]
    ring
  have hZinv : 0 < (posteriorNormConst Γ F piPrior y)⁻¹ := inv_pos.mpr hZ
  simp only [isMaxOn_univ_iff, isMinOn_univ_iff, hform]
  constructor <;> intro h z
  · have hz := (mul_le_mul_iff_of_pos_left hZinv).mp (h z)
    rwa [Real.exp_le_exp, neg_le_neg_iff] at hz
  · have hz := h z
    rw [← neg_le_neg_iff, ← Real.exp_le_exp] at hz
    exact mul_le_mul_of_nonneg_left hz hZinv.le

/-- Equivalence between maximizing the isotropic Gaussian posterior density and minimizing the
Tikhonov MAP objective. -/
theorem isMaxOn_posteriorDensity_smul_one_iff {Dx Dy : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    {piPrior : EuclideanSpace ℝ (Fin Dx) → ℝ} (hpi : ∀ z, 0 < piPrior z)
    (y : EuclideanSpace ℝ (Fin Dy)) (hZ : 0 < posteriorNormConst (lam • 1) F piPrior y)
    (x : EuclideanSpace ℝ (Fin Dx)) :
    IsMaxOn (posteriorDensity (lam • 1) F piPrior y) Set.univ x ↔
      IsMinOn (tikhonovMapObj F (fun z ↦ -Real.log (piPrior z)) lam y) Set.univ x :=
  (isMaxOn_posteriorDensity_iff_isMinOn_weightedMapObj (lam • 1) F hpi y hZ x).trans
    (isMinOn_weightedMapObj_smul_one_iff hlam F piPrior y x)

end BayesianPosterior

/-! ### 2. Normalizing Flows and Gaussian Negative Log-Likelihood -/

section NormalizingFlows

namespace NormalizingFlow

/-- The Jacobian determinants of `N.normMap` and `N.genMap` at corresponding points multiply to
`1`. -/
theorem det_fderiv_normMap_mul_genMap {Dx : ℕ} (N : NormalizingFlow Dx)
    (x : EuclideanSpace ℝ (Fin Dx)) :
    (fderiv ℝ N.normMap x).det * (fderiv ℝ N.genMap (N.normMap x)).det = 1 := by
  have hgen : (⇑N.genMap : EuclideanSpace ℝ (Fin Dx) → EuclideanSpace ℝ (Fin Dx)) =
      ⇑N.normMap.symm := funext N.genMap_apply
  have hcomp := N.normMap.fderiv_symm_comp_fderiv le_rfl x
  rw [← hgen] at hcomp
  have hdet := congrArg ContinuousLinearMap.det hcomp
  rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, ContinuousLinearMap.det_id] at hdet
  rwa [mul_comm] at hdet

/-- The Jacobian determinants of `N.genMap` and `N.normMap` at corresponding points multiply to
`1`. -/
theorem det_fderiv_genMap_mul_normMap {Dx : ℕ} (N : NormalizingFlow Dx)
    (z : EuclideanSpace ℝ (Fin Dx)) :
    (fderiv ℝ N.genMap z).det * (fderiv ℝ N.normMap (N.genMap z)).det = 1 := by
  have h := N.det_fderiv_normMap_mul_genMap (N.genMap z)
  rw [N.normMap_genMap z, mul_comm] at h
  exact h

/-- The Jacobian determinant of `N.normMap` is nonzero everywhere. -/
theorem det_fderiv_normMap_ne_zero {Dx : ℕ} (N : NormalizingFlow Dx)
    (x : EuclideanSpace ℝ (Fin Dx)) :
    (fderiv ℝ N.normMap x).det ≠ 0 :=
  left_ne_zero_of_mul_eq_one (N.det_fderiv_normMap_mul_genMap x)

/-- The Jacobian determinant of `N.genMap` is nonzero everywhere. -/
theorem det_fderiv_genMap_ne_zero {Dx : ℕ} (N : NormalizingFlow Dx)
    (z : EuclideanSpace ℝ (Fin Dx)) :
    (fderiv ℝ N.genMap z).det ≠ 0 :=
  left_ne_zero_of_mul_eq_one (N.det_fderiv_genMap_mul_normMap z)

/-- The absolute Jacobian determinants of `N.genMap` at `z` and `N.normMap` at `N.genMap z`
multiply to `1`. -/
theorem abs_det_fderiv_genMap_mul_normMap {Dx : ℕ} (N : NormalizingFlow Dx)
    (z : EuclideanSpace ℝ (Fin Dx)) :
    |(fderiv ℝ N.genMap z).det| * |(fderiv ℝ N.normMap (N.genMap z)).det| = 1 := by
  rw [← abs_mul, N.det_fderiv_genMap_mul_normMap z, abs_one]

/-- Nonnegativity of `N.pushforwardDensity piB x` when `0 ≤ piB (N.normMap x)`. -/
theorem pushforwardDensity_nonneg {Dx : ℕ} (N : NormalizingFlow Dx)
    {piB : EuclideanSpace ℝ (Fin Dx) → ℝ} {x : EuclideanSpace ℝ (Fin Dx)}
    (hpi : 0 ≤ piB (N.normMap x)) :
    0 ≤ N.pushforwardDensity piB x := by
  rw [pushforwardDensity_def]
  exact mul_nonneg hpi (abs_nonneg _)

/-- Strict positivity of `N.pushforwardDensity piB x` when `0 < piB (N.normMap x)`. -/
theorem pushforwardDensity_pos {Dx : ℕ} (N : NormalizingFlow Dx)
    {piB : EuclideanSpace ℝ (Fin Dx) → ℝ} {x : EuclideanSpace ℝ (Fin Dx)}
    (hpi : 0 < piB (N.normMap x)) :
    0 < N.pushforwardDensity piB x := by
  rw [pushforwardDensity_def]
  exact mul_pos hpi (abs_pos.mpr (N.det_fderiv_normMap_ne_zero x))

/-- Change-of-variables expectation identity:
`∫ x, φ x • N.pushforwardDensity piB x ∂volume = ∫ z, φ (N.genMap z) • piB z ∂volume`. -/
theorem integral_smul_pushforwardDensity {Dx : ℕ} (N : NormalizingFlow Dx)
    (piB φ : EuclideanSpace ℝ (Fin Dx) → ℝ) :
    ∫ x, (φ x) • (N.pushforwardDensity piB x) ∂volume =
      ∫ z, (φ (N.genMap z)) • piB z ∂volume := by
  have hgen : (⇑N.genMap : EuclideanSpace ℝ (Fin Dx) → EuclideanSpace ℝ (Fin Dx)) =
      ⇑N.normMap.symm := funext N.genMap_apply
  have hsurj : Function.Surjective (N.genMap : EuclideanSpace ℝ (Fin Dx) → _) := by
    rw [hgen]
    exact N.normMap.symm.surjective
  have hinj : Function.Injective (N.genMap : EuclideanSpace ℝ (Fin Dx) → _) := by
    rw [hgen]
    exact N.normMap.symm.injective
  have hdiff : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin Dx))),
      HasFDerivWithinAt N.genMap (fderiv ℝ N.genMap z) Set.univ z := fun z _ ↦ by
    have hd : DifferentiableAt ℝ (⇑N.genMap) z := by
      rw [hgen]
      exact N.normMap.symm.differentiable le_rfl z
    exact hd.hasFDerivAt.hasFDerivWithinAt
  have him : N.genMap '' Set.univ = Set.univ := by
    rw [Set.image_univ, hsurj.range_eq]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (volume)
    MeasurableSet.univ hdiff hinj.injOn (fun x ↦ (φ x) • (N.pushforwardDensity piB x))
  rw [him, Measure.restrict_univ] at hcov
  rw [hcov]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [pushforwardDensity_def, N.normMap_genMap z]
  simp only [smul_eq_mul]
  calc
    |(fderiv ℝ N.genMap z).det| *
        (φ (N.genMap z) * (piB z * |(fderiv ℝ N.normMap (N.genMap z)).det|))
        = (|(fderiv ℝ N.genMap z).det| * |(fderiv ℝ N.normMap (N.genMap z)).det|) *
            (φ (N.genMap z) * piB z) := by ring
    _ = 1 * (φ (N.genMap z) * piB z) := by rw [N.abs_det_fderiv_genMap_mul_normMap z]
    _ = φ (N.genMap z) * piB z := one_mul _

/-- Total integral of a pushforward density equals the total integral of the base density. -/
theorem integral_pushforwardDensity_eq {Dx : ℕ} (N : NormalizingFlow Dx)
    (piB : EuclideanSpace ℝ (Fin Dx) → ℝ) :
    ∫ x, N.pushforwardDensity piB x ∂volume = ∫ z, piB z ∂volume := by
  simpa only [smul_eq_mul, one_mul] using N.integral_smul_pushforwardDensity piB (fun _ ↦ 1)

/-- Generative pushforward measure identity (`sec:NF`, `eq.pi.theta`): pushing Lebesgue measure
weighted by base density `piB` forward through `N.genMap` yields Lebesgue measure weighted by
`N.pushforwardDensity piB`. -/
theorem map_genMap_withDensity {Dx : ℕ} (N : NormalizingFlow Dx)
    (piB : EuclideanSpace ℝ (Fin Dx) → ℝ) :
    (volume.withDensity fun z ↦ ENNReal.ofReal (piB z)).map N.genMap =
      volume.withDensity fun x ↦ ENNReal.ofReal (N.pushforwardDensity piB x) := by
  have hmeas : Measurable (⇑N.genMap) := N.genMap.continuous.measurable
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hs.preimage hmeas), withDensity_apply _ hs]
  have hpre : N.genMap ⁻¹' s = N.normMap '' s := by
    ext z
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hz
      exact ⟨N.genMap z, hz, N.normMap_genMap z⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [N.genMap_normMap x]
  have hdiff : ∀ x ∈ s, HasFDerivWithinAt N.normMap (fderiv ℝ N.normMap x) s x := fun x _ ↦
    (N.normMap.differentiable le_rfl x).hasFDerivAt.hasFDerivWithinAt
  rw [hpre, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hdiff
    N.normMap.injective.injOn (fun z ↦ ENNReal.ofReal (piB z))]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, ← pushforwardDensity_def]

/-- Normalizing pushforward measure identity (`sec:NF`): `N.normMap` maps the pushforward
distribution `volume.withDensity (ENNReal.ofReal ∘ N.pushforwardDensity piB)` back to the base
distribution `volume.withDensity (ENNReal.ofReal ∘ piB)`. -/
theorem map_normMap_withDensity {Dx : ℕ} (N : NormalizingFlow Dx)
    (piB : EuclideanSpace ℝ (Fin Dx) → ℝ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (N.pushforwardDensity piB x)).map N.normMap =
      volume.withDensity fun z ↦ ENNReal.ofReal (piB z) := by
  have hm1 : Measurable (⇑N.normMap) := N.normMap.continuous.measurable
  have hm2 : Measurable (⇑N.genMap) := N.genMap.continuous.measurable
  rw [← N.map_genMap_withDensity piB, Measure.map_map hm1 hm2,
    show (⇑N.normMap ∘ ⇑N.genMap : EuclideanSpace ℝ (Fin Dx) → _) = id from
      funext N.normMap_genMap,
    Measure.map_id]

end NormalizingFlow

/-- The standard isotropic Gaussian density integrates to `1` on `EuclideanSpace ℝ (Fin Dx)`. -/
theorem integral_stdGaussianDensity_eq_one (Dx : ℕ) :
    ∫ z, stdGaussianDensity Dx z ∂volume = 1 := by
  have hmeas : stdGaussian (EuclideanSpace ℝ (Fin Dx)) =
      volume.withDensity fun z ↦ ENNReal.ofReal (stdGaussianDensity Dx z) := by
    convert TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin Dx) using 1
    refine withDensity_congr_ae (.of_forall fun z ↦ congrArg ENNReal.ofReal ?_)
    rw [stdGaussianDensity_def, Fintype.card_fin]
  have huniv : (∫⁻ z, ENNReal.ofReal (stdGaussianDensity Dx z) ∂volume) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hmeas]
    exact measure_univ
  have hnonneg : ∀ z, 0 ≤ stdGaussianDensity Dx z := fun z ↦ by
    rw [stdGaussianDensity_def]
    positivity
  have hint : Integrable (stdGaussianDensity Dx) volume := by
    have hm : Measurable (stdGaussianDensity Dx) := by
      have heq : stdGaussianDensity Dx = fun z ↦
          (2 * Real.pi) ^ (-(Dx : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2) :=
        funext (stdGaussianDensity_def Dx)
      rw [heq]
      fun_prop
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : (fun z ↦ ‖stdGaussianDensity Dx z‖ₑ) =
        fun z ↦ ENNReal.ofReal (stdGaussianDensity Dx z) := funext fun z ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg z)]
    rw [hen, huniv]
    exact ENNReal.one_lt_top
  have hofReal : ENNReal.ofReal (∫ z, stdGaussianDensity Dx z ∂volume) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg), huniv, ENNReal.ofReal_one]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnonneg) zero_le_one).mp hofReal

/-- Any normalizing flow pushes the standard Gaussian density forward to a density integrating to
`1`. -/
theorem NormalizingFlow.integral_pushforwardDensity_stdGaussian_eq_one {Dx : ℕ}
    (N : NormalizingFlow Dx) :
    ∫ x, N.pushforwardDensity (stdGaussianDensity Dx) x ∂volume = 1 :=
  (N.integral_pushforwardDensity_eq (stdGaussianDensity Dx)).trans
    (integral_stdGaussianDensity_eq_one Dx)

/-- Pushing `stdGaussian (EuclideanSpace ℝ (Fin Dx))` forward through `N.genMap` yields Lebesgue
measure weighted by `N.pushforwardDensity (stdGaussianDensity Dx)`. -/
theorem NormalizingFlow.map_genMap_stdGaussian {Dx : ℕ} (N : NormalizingFlow Dx) :
    (stdGaussian (EuclideanSpace ℝ (Fin Dx))).map N.genMap =
      volume.withDensity fun x ↦
        ENNReal.ofReal (N.pushforwardDensity (stdGaussianDensity Dx) x) := by
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin Dx)) =
      volume.withDensity fun z ↦ ENNReal.ofReal (stdGaussianDensity Dx z) := by
    convert TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin Dx) using 1
    refine withDensity_congr_ae (.of_forall fun z ↦ congrArg ENNReal.ofReal ?_)
    rw [stdGaussianDensity_def, Fintype.card_fin]
  rw [hstd, N.map_genMap_withDensity]

/-- Applying `N.normMap` to the Gaussian-base flow prior measure recovers `stdGaussian`. -/
theorem NormalizingFlow.map_normMap_pushforward_stdGaussian {Dx : ℕ} (N : NormalizingFlow Dx) :
    (volume.withDensity fun x ↦
        ENNReal.ofReal (N.pushforwardDensity (stdGaussianDensity Dx) x)).map N.normMap =
      stdGaussian (EuclideanSpace ℝ (Fin Dx)) := by
  have hm1 : Measurable (⇑N.normMap) := N.normMap.continuous.measurable
  have hm2 : Measurable (⇑N.genMap) := N.genMap.continuous.measurable
  rw [← N.map_genMap_stdGaussian, Measure.map_map hm1 hm2,
    show (⇑N.normMap ∘ ⇑N.genMap : EuclideanSpace ℝ (Fin Dx) → _) = id from
      funext N.normMap_genMap,
    Measure.map_id]

/-- Recursive sum of layer log-determinants along a list of normalizing flows `[N₁, ..., N_K]`
evaluated at intermediate latent states `x₁ = x`, `x_{k+1} = N_k(x_k)`. -/
noncomputable def composeLogDetSum {Dx : ℕ} :
    List (NormalizingFlow Dx) → EuclideanSpace ℝ (Fin Dx) → ℝ
  | [], _ => 0
  | N :: Ns, x => N.logDet x + composeLogDetSum Ns (N.normMap x)

@[simp, grind =]
theorem composeLogDetSum_nil {Dx : ℕ} (x : EuclideanSpace ℝ (Fin Dx)) :
    composeLogDetSum ([] : List (NormalizingFlow Dx)) x = 0 := by rfl

@[simp, grind =]
theorem composeLogDetSum_cons {Dx : ℕ} (N : NormalizingFlow Dx) (Ns : List (NormalizingFlow Dx))
    (x : EuclideanSpace ℝ (Fin Dx)) :
    composeLogDetSum (N :: Ns) x = N.logDet x + composeLogDetSum Ns (N.normMap x) := by rfl

namespace NormalizingFlow

/-- The identity normalizing flow has vanishing log-determinant. -/
@[simp, grind =]
theorem logDet_refl {Dx : ℕ} (x : EuclideanSpace ℝ (Fin Dx)) :
    (refl Dx).logDet x = 0 := by
  have hfun : (⇑(refl Dx).normMap : EuclideanSpace ℝ (Fin Dx) → _) = fun y ↦ y :=
    funext refl_apply
  rw [logDet_def, hfun, fderiv_fun_id, ContinuousLinearMap.det_id, abs_one, Real.log_one]

/-- Chain rule for the log-determinant of a two-step flow composition `N₂ ∘ N₁`. -/
theorem logDet_comp {Dx : ℕ} (N₂ N₁ : NormalizingFlow Dx) (x : EuclideanSpace ℝ (Fin Dx)) :
    (N₂.comp N₁).logDet x = N₁.logDet x + N₂.logDet (N₁.normMap x) := by
  have hfun : (⇑(N₂.comp N₁).normMap : EuclideanSpace ℝ (Fin Dx) → _) =
      ⇑N₂.normMap ∘ ⇑N₁.normMap := funext (comp_apply N₂ N₁)
  have hfd : fderiv ℝ (N₂.comp N₁).normMap x =
      (fderiv ℝ N₂.normMap (N₁.normMap x)).comp (fderiv ℝ N₁.normMap x) := by
    rw [hfun]
    exact fderiv_comp x (N₂.normMap.differentiable le_rfl (N₁.normMap x))
      (N₁.normMap.differentiable le_rfl x)
  have hdet1 : |(fderiv ℝ N₁.normMap x).det| ≠ 0 :=
    abs_ne_zero.mpr (N₁.det_fderiv_normMap_ne_zero x)
  have hdet2 : |(fderiv ℝ N₂.normMap (N₁.normMap x)).det| ≠ 0 :=
    abs_ne_zero.mpr (N₂.det_fderiv_normMap_ne_zero (N₁.normMap x))
  rw [logDet_def, hfd, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, abs_mul,
    Real.log_mul hdet2 hdet1, add_comm, logDet_def, logDet_def]

/-- Chain rule for `NormalizingFlow.composeList`:
`(composeList Ns).logDet x = composeLogDetSum Ns x`. -/
theorem logDet_composeList {Dx : ℕ} (Ns : List (NormalizingFlow Dx))
    (x : EuclideanSpace ℝ (Fin Dx)) :
    (composeList Ns).logDet x = composeLogDetSum Ns x := by
  induction Ns generalizing x with
  | nil => rw [composeList_nil, composeLogDetSum_nil, logDet_refl]
  | cons N Ns ih =>
    rw [composeList_cons, composeLogDetSum_cons, logDet_comp, ih]

/-- Absolute Jacobian determinant of a composite normalizing flow as the exponential of
`composeLogDetSum`. -/
theorem abs_det_fderiv_composeList {Dx : ℕ} (Ns : List (NormalizingFlow Dx))
    (x : EuclideanSpace ℝ (Fin Dx)) :
    |(fderiv ℝ (composeList Ns).normMap x).det| = Real.exp (composeLogDetSum Ns x) := by
  have hpos : 0 < |(fderiv ℝ (composeList Ns).normMap x).det| :=
    abs_pos.mpr ((composeList Ns).det_fderiv_normMap_ne_zero x)
  rw [← logDet_composeList, logDet_def, Real.exp_log hpos]

/-- Relationship between the negative log pushforward Gaussian density and `N.regularizer`:
`-log (N.pushforwardDensity (stdGaussianDensity Dx) x) = N.regularizer x + Dx / 2 * log (2π)`. -/
theorem neg_log_pushforwardDensity_stdGaussian {Dx : ℕ} (N : NormalizingFlow Dx)
    (x : EuclideanSpace ℝ (Fin Dx)) :
    -Real.log (N.pushforwardDensity (stdGaussianDensity Dx) x) =
      N.regularizer x + (Dx : ℝ) / 2 * Real.log (2 * Real.pi) := by
  have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ (-(Dx : ℝ) / 2) := by positivity
  have hexp_pos : 0 < Real.exp (-‖N.normMap x‖ ^ 2 / 2) := Real.exp_pos _
  have hdet_pos : 0 < |(fderiv ℝ N.normMap x).det| := abs_pos.mpr (N.det_fderiv_normMap_ne_zero x)
  rw [pushforwardDensity_def, stdGaussianDensity_def,
    Real.log_mul (mul_pos hpi_pos hexp_pos).ne' hdet_pos.ne',
    Real.log_mul hpi_pos.ne' hexp_pos.ne', Real.log_rpow (by positivity), Real.log_exp,
    ← logDet_def, regularizer_def]
  ring

/-- Dataset sum equivalence relating empirical negative log-likelihood to `N.gaussianNegLogLik`.
-/
theorem sum_neg_log_pushforwardDensity_stdGaussian {Dx : ℕ} (N : NormalizingFlow Dx)
    (dataset : Finset (EuclideanSpace ℝ (Fin Dx))) :
    (∑ x ∈ dataset, -Real.log (N.pushforwardDensity (stdGaussianDensity Dx) x)) =
      N.gaussianNegLogLik dataset +
        (dataset.card : ℝ) * ((Dx : ℝ) / 2 * Real.log (2 * Real.pi)) := by
  simp_rw [N.neg_log_pushforwardDensity_stdGaussian, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, gaussianNegLogLik_def]

/-- Equivalence of maximum-likelihood minimizers over `Θ` between empirical negative
log-likelihood and `gaussianNegLogLik`. -/
theorem isMinOn_negLogLik_iff_isMinOn_gaussianNegLogLik {Dx : ℕ}
    (dataset : Finset (EuclideanSpace ℝ (Fin Dx))) (Θ : Set (NormalizingFlow Dx))
    (N : NormalizingFlow Dx) :
    IsMinOn (fun M : NormalizingFlow Dx ↦
        ∑ x ∈ dataset, -Real.log (M.pushforwardDensity (stdGaussianDensity Dx) x)) Θ N ↔
      IsMinOn (fun M : NormalizingFlow Dx ↦ M.gaussianNegLogLik dataset) Θ N := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  constructor <;> intro h M hM
  · have hle := h M hM
    rw [sum_neg_log_pushforwardDensity_stdGaussian,
      sum_neg_log_pushforwardDensity_stdGaussian] at hle
    linarith
  · rw [sum_neg_log_pushforwardDensity_stdGaussian,
      sum_neg_log_pushforwardDensity_stdGaussian]
    linarith [h M hM]

/-- Equivalence of MAP minimizers between the negative log pushforward density prior and
`N.regularizer`. -/
theorem isMinOn_tikhonovMapObj_neg_log_pushforward_iff {Dx Dy : ℕ}
    (N : NormalizingFlow Dx)
    (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    (lam : ℝ) (y : EuclideanSpace ℝ (Fin Dy))
    (S : Set (EuclideanSpace ℝ (Fin Dx))) (x : EuclideanSpace ℝ (Fin Dx)) :
    IsMinOn (tikhonovMapObj F
        (fun z ↦ -Real.log (N.pushforwardDensity (stdGaussianDensity Dx) z)) lam y) S x ↔
      IsMinOn (tikhonovMapObj F N.regularizer lam y) S x := by
  have hobj : ∀ z, tikhonovMapObj F
      (fun w ↦ -Real.log (N.pushforwardDensity (stdGaussianDensity Dx) w)) lam y z =
      tikhonovMapObj F N.regularizer lam y z +
        lam * ((Dx : ℝ) / 2 * Real.log (2 * Real.pi)) := fun z ↦ by
    simp only [tikhonovMapObj_def, neg_log_pushforwardDensity_stdGaussian]
    ring
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, hobj]
  constructor <;> intro h z hz
  · linarith [h z hz]
  · linarith [h z hz]

/-- Regularizer formula for a composite normalizing flow `composeList Ns`. -/
theorem regularizer_composeList {Dx : ℕ} (Ns : List (NormalizingFlow Dx))
    (x : EuclideanSpace ℝ (Fin Dx)) :
    (composeList Ns).regularizer x =
      (1 / 2 : ℝ) * ‖(composeList Ns).normMap x‖ ^ 2 - composeLogDetSum Ns x := by
  rw [regularizer_def, logDet_composeList]

/-- Negative log pushforward density of `composeList Ns` against the standard Gaussian base. -/
theorem neg_log_pushforwardDensity_composeList {Dx : ℕ} (Ns : List (NormalizingFlow Dx))
    (x : EuclideanSpace ℝ (Fin Dx)) :
    -Real.log ((composeList Ns).pushforwardDensity (stdGaussianDensity Dx) x) =
      (1 / 2 : ℝ) * ‖(composeList Ns).normMap x‖ ^ 2 - composeLogDetSum Ns x +
        (Dx : ℝ) / 2 * Real.log (2 * Real.pi) := by
  rw [neg_log_pushforwardDensity_stdGaussian, regularizer_composeList]

/-- Continuity of the log-absolute Jacobian determinant `N.logDet` of any `C¹` normalizing flow
`N`. -/
theorem continuous_logDet {Dx : ℕ} (N : NormalizingFlow Dx) : Continuous N.logDet := by
  have hfun : N.logDet = fun x ↦ Real.log |(fderiv ℝ N.normMap x).det| :=
    funext N.logDet_def
  rw [hfun]
  have hfd : Continuous (fderiv ℝ ⇑N.normMap) := N.normMap.contDiff.continuous_fderiv one_ne_zero
  exact Continuous.log (continuous_abs.comp (ContinuousLinearMap.continuous_det.comp hfd))
    fun x ↦ abs_ne_zero.mpr (N.det_fderiv_normMap_ne_zero x)

/-- Continuity of the normalizing-flow regularizer `N.regularizer` of any `C¹` normalizing flow
`N`. -/
theorem continuous_regularizer {Dx : ℕ} (N : NormalizingFlow Dx) : Continuous N.regularizer := by
  have hfun : N.regularizer = fun x ↦ (1 / 2 : ℝ) * ‖N.normMap x‖ ^ 2 - N.logDet x :=
    funext N.regularizer_def
  rw [hfun]
  exact (continuous_const.mul (N.normMap.continuous.norm.pow 2)).sub N.continuous_logDet

/-- Continuity of `N.pushforwardDensity (stdGaussianDensity Dx)`. -/
theorem continuous_pushforwardDensity_stdGaussian {Dx : ℕ} (N : NormalizingFlow Dx) :
    Continuous (N.pushforwardDensity (stdGaussianDensity Dx)) := by
  have hfun : N.pushforwardDensity (stdGaussianDensity Dx) = fun x ↦
      Real.exp (-(N.regularizer x + (Dx : ℝ) / 2 * Real.log (2 * Real.pi))) := funext fun x ↦ by
    have hpos : 0 < N.pushforwardDensity (stdGaussianDensity Dx) x := by
      refine N.pushforwardDensity_pos ?_
      rw [stdGaussianDensity_def]
      positivity
    rw [← N.neg_log_pushforwardDensity_stdGaussian x, neg_neg, Real.exp_log hpos]
  rw [hfun]
  exact Real.continuous_exp.comp (N.continuous_regularizer.add continuous_const).neg

/-- Unconditional positivity of `posteriorNormConst (lam • 1) F` under a standard-Gaussian
normalizing-flow prior (`0 < lam`). -/
theorem posteriorNormConst_pos_stdGaussian {Dx Dy : ℕ} (N : NormalizingFlow Dx)
    (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin Dy)) :
    0 < posteriorNormConst (lam • 1) F (N.pushforwardDensity (stdGaussianDensity Dx)) y := by
  let piPrior := N.pushforwardDensity (stdGaussianDensity Dx)
  have hpi_pos : ∀ x, 0 < piPrior x := fun x ↦ by
    refine N.pushforwardDensity_pos ?_
    rw [stdGaussianDensity_def]
    positivity
  have hint_pi : Integrable piPrior volume := by
    by_contra hnot
    have h1 := N.integral_pushforwardDensity_stdGaussian_eq_one
    rw [integral_undef hnot] at h1
    exact zero_ne_one h1
  let u := posteriorUnnormDensity (lam • 1) F piPrior y
  have hu_pos : ∀ x, 0 < u x := fun x ↦ posteriorUnnormDensity_pos (lam • 1) F y (hpi_pos x)
  have hu_le : ∀ x, ‖u x‖ ≤ piPrior x := fun x ↦ by
    rw [Real.norm_of_nonneg (hu_pos x).le]
    dsimp only [u]
    rw [posteriorUnnormDensity_def]
    have hmis : 0 ≤ weightedDataMisfit (lam • 1) F y x := by
      rw [weightedDataMisfit_smul_one]
      positivity
    have hexp : Real.exp (-weightedDataMisfit (lam • 1) F y x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr hmis)
    exact (mul_le_mul_of_nonneg_left hexp (hpi_pos x).le).trans_eq (mul_one _)
  have hu_cont : Continuous u := by
    have hfun : u = fun x ↦
        piPrior x * Real.exp (-(lam⁻¹ * ((1 / 2 : ℝ) * ‖y - F x‖ ^ 2))) := funext fun x ↦ by
      dsimp only [u]
      rw [posteriorUnnormDensity_def, weightedDataMisfit_smul_one]
    rw [hfun]
    exact N.continuous_pushforwardDensity_stdGaussian.mul
      (Real.continuous_exp.comp
        (continuous_const.mul
          (continuous_const.mul (((continuous_const.sub F.continuous).norm).pow 2))).neg)
  have hint_u : Integrable u volume :=
    hint_pi.mono' hu_cont.aestronglyMeasurable (ae_of_all _ hu_le)
  rw [posteriorNormConst_def,
    integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ (hu_pos x).le) hint_u]
  have hsupp : Function.support u = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Function.mem_support.mpr (hu_pos x).ne'
  rw [hsupp]
  by_contra h0
  rw [not_lt, nonpos_iff_eq_zero, Measure.measure_univ_eq_zero] at h0
  have h1 := N.integral_pushforwardDensity_stdGaussian_eq_one
  rw [h0, integral_zero_measure] at h1
  exact zero_ne_one h1

/-- Unconditional `IsProbabilityMeasure` for the isotropic PAT Bayesian posterior under a
normalizing-flow prior (`0 < lam`). -/
theorem isProbabilityMeasure_posteriorMeasure_stdGaussian {Dx Dy : ℕ} (N : NormalizingFlow Dx)
    (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin Dy)) :
    IsProbabilityMeasure
      (posteriorMeasure (lam • 1) F (N.pushforwardDensity (stdGaussianDensity Dx)) y) :=
  isProbabilityMeasure_posteriorMeasure (lam • 1) F
    (fun x ↦ N.pushforwardDensity_nonneg (by rw [stdGaussianDensity_def]; positivity))
    y (N.posteriorNormConst_pos_stdGaussian F hlam y)

/-- Unconditional equivalence (`eq:objective`, `glow_3rd_clean.tex:400-405`) between maximizing the
isotropic Bayesian posterior density under a normalizing-flow prior and minimizing the NFR loss
`tikhonovMapObj F N.regularizer lam y` (`0 < lam`). -/
theorem isMaxOn_posteriorDensity_stdGaussian_iff {Dx Dy : ℕ} (N : NormalizingFlow Dx)
    (F : EuclideanSpace ℝ (Fin Dx) →L[ℝ] EuclideanSpace ℝ (Fin Dy))
    {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin Dy))
    (x : EuclideanSpace ℝ (Fin Dx)) :
    IsMaxOn (posteriorDensity (lam • 1) F (N.pushforwardDensity (stdGaussianDensity Dx)) y)
        Set.univ x ↔
      IsMinOn (tikhonovMapObj F N.regularizer lam y) Set.univ x :=
  (isMaxOn_posteriorDensity_smul_one_iff hlam F
    (fun _ ↦ N.pushforwardDensity_pos (by rw [stdGaussianDensity_def]; positivity)) y
    (N.posteriorNormConst_pos_stdGaussian F hlam y) x).trans
    (N.isMinOn_tikhonovMapObj_neg_log_pushforward_iff F lam y Set.univ x)

/-- Exact Fréchet derivative of `NormalizingFlow.scaleShift hc b`. -/
theorem fderiv_scaleShift {Dx : ℕ} {c : ℝ} (hc : c ≠ 0) (b x : EuclideanSpace ℝ (Fin Dx)) :
    fderiv ℝ (scaleShift hc b).normMap x =
      c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin Dx)) := by
  have hfun : (⇑(scaleShift hc b).normMap : EuclideanSpace ℝ (Fin Dx) → _) =
      fun y ↦ c • y + b := funext (scaleShift_apply hc b)
  have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin Dx) ↦ c • y + b)
      (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin Dx))) x :=
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin Dx))).hasFDerivAt.const_smul c).add_const b
  rw [hfun, hfd.fderiv]

/-- Exact Jacobian determinant `c ^ Dx` of `NormalizingFlow.scaleShift hc b`. -/
theorem det_fderiv_scaleShift {Dx : ℕ} {c : ℝ} (hc : c ≠ 0)
    (b x : EuclideanSpace ℝ (Fin Dx)) :
    (fderiv ℝ (scaleShift hc b).normMap x).det = c ^ Dx := by
  rw [fderiv_scaleShift hc b x, ContinuousLinearMap.det_smul, ContinuousLinearMap.det_id,
    finrank_euclideanSpace_fin, mul_one]

/-- Exact log-determinant `(Dx : ℝ) * Real.log |c|` of `NormalizingFlow.scaleShift hc b`. -/
theorem logDet_scaleShift {Dx : ℕ} {c : ℝ} (hc : c ≠ 0) (b x : EuclideanSpace ℝ (Fin Dx)) :
    (scaleShift hc b).logDet x = (Dx : ℝ) * Real.log |c| := by
  rw [logDet_def, det_fderiv_scaleShift hc b x, abs_pow, Real.log_pow]

/-- Exact regularizer formula for `NormalizingFlow.scaleShift hc b`. -/
theorem regularizer_scaleShift {Dx : ℕ} {c : ℝ} (hc : c ≠ 0)
    (b x : EuclideanSpace ℝ (Fin Dx)) :
    (scaleShift hc b).regularizer x =
      (1 / 2 : ℝ) * ‖c • x + b‖ ^ 2 - (Dx : ℝ) * Real.log |c| := by
  rw [regularizer_def, scaleShift_apply, logDet_scaleShift hc b x]

end NormalizingFlow

end NormalizingFlows

end Papers.arxiv_2409_16564
