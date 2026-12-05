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

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2411_17084.LowerBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Adaptive Unadjusted Langevin Algorithm on Heavy-Tailed Student-$t$ Targets

This module formalizes the multivariate Student-$t$ adaptive unadjusted Langevin algorithm (ULA)
application from Austin Brown and Jeffrey S. Rosenthal, *Upper and lower bounds on the subgeometric
convergence of adaptive Markov chain Monte Carlo* (`arXiv:2411.17084`), in Lean with standard
axioms.

For dimension $d \ge 1$ and degrees of freedom $v > 0$, we construct the exact multivariate
Student-$t$ target distribution $\pi$ on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), prove that its
Lebesgue density integrates to $1$, define the adaptive unadjusted Langevin transition kernel family
on $(0, 1) \times \mathbb{R}^d$, establish the simultaneous polynomial Lyapunov growth bound for
$W(x) = (1 + \|x\|^2)^{(v + d) / 2}$ uniformly across all step sizes $\gamma \in (0, 1)$ and states
$x \in \mathbb{R}^d$, prove the polynomial target tail lower bound
$\pi(W \ge r) \ge C r^{-v/(v+d)}$, and deduce the resulting polynomial lower bounds in bounded
Wasserstein and total variation distances uniformly over all adaptation plans.

## Main declarations

* `Papers.arxiv_2411_17084.studentTPotential`, `Papers.arxiv_2411_17084.studentTPotentialGrad`,
  `Papers.arxiv_2411_17084.hasFDerivAt_studentTPotential`, and
  `Papers.arxiv_2411_17084.fderiv_studentTPotential_apply`: Student-$t$ potential
  $U(x) = \frac{v + d}{2} \log(1 + \|x\|^2 / v)$, its gradient
  $\nabla U(x) = \frac{v + d}{v + \|x\|^2} x$, and Fréchet differentiability on $\mathbb{R}^d$.
* `Papers.arxiv_2411_17084.studentTDensity`, `Papers.arxiv_2411_17084.studentTMeasure`, and
  `Papers.arxiv_2411_17084.isProbabilityMeasure_studentTMeasure`: exact Student-$t$ Lebesgue
  density and target probability measure on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2411_17084.ulaDriftMean`, `Papers.arxiv_2411_17084.ulaKernel`,
  `Papers.arxiv_2411_17084.isMarkovKernel_ulaKernel`, and
  `Papers.arxiv_2411_17084.ulaKernel_apply_eq_map_stdGaussian`: adaptive ULA Gaussian kernel
  family $X_{t+1} = X_t - \Gamma_{t+1} \nabla U(X_t) + \sqrt{2 \Gamma_{t+1}} Z_{t+1}$ on
  $(0, 1) \times \mathbb{R}^d$.
* `Papers.arxiv_2411_17084.studentTLyapunov`,
  `Papers.arxiv_2411_17084.lipschitzWith_log_studentTLyapunov`, and
  `Papers.arxiv_2411_17084.ula_lyapunov_drift_le`: polynomial Lyapunov function
  $W(x) = (1 + \|x\|^2)^{(v + d) / 2}$, log-Lipschitz regularity, and uniform polynomial growth
  bound across $(0, 1) \times \mathbb{R}^d$.
* `Papers.arxiv_2411_17084.studentTMeasure_tail_ge`,
  `Papers.arxiv_2411_17084.example_adaptive_ula_lower_bound_of_init`,
  `Papers.arxiv_2411_17084.example_adaptive_ula_lower_bound`, and
  `Papers.arxiv_2411_17084.example_adaptive_ula_tv_lower_bound`: target tail lower bound and
  polynomial lower bounds in `boundedWassersteinDist` and `probTVDist` over all adaptation plans.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`, Section 3, Example 5
  (`\label{section:ula}`, lines 387–443):
  * Lines 390–396: `studentTPotential`, `studentTPotentialGrad`, `studentTDensity`,
    `studentTMeasure`, `isProbabilityMeasure_studentTMeasure`.
  * Lines 397–403: `ulaDriftMean`, `ulaKernel`, `isMarkovKernel_ulaKernel`,
    `ulaKernel_apply_eq_map_stdGaussian`.
  * Lines 405–431: `studentTLyapunov`, `lipschitzWith_log_studentTLyapunov`,
    `ula_lyapunov_drift_le`, `subgeomRateInv_studentTLyapunov`.
  * Lines 432–443: `studentTMeasure_tail_ge`, `example_adaptive_ula_lower_bound_of_init`,
    `example_adaptive_ula_lower_bound`, `example_adaptive_ula_tv_lower_bound`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped ENNReal NNReal Topology InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2411_17084

/-! ### 1. Multivariate Student-$t$ Potential, Gradient, Density, and Target Measure -/

section StudentTTarget

/-- **Multivariate Student-$t$ potential** on $\mathbb{R}^d$ with $v$ degrees of freedom:
$$U(x) = \frac{v + d}{2} \log\left(1 + \frac{\|x\|^2}{v}\right).$$ -/
def studentTPotential (d : ℕ) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((v + d) / 2) * Real.log (1 + ‖x‖ ^ 2 / v)

/-- Unfolding formula for `studentTPotential`. -/
theorem studentTPotential_def (d : ℕ) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    studentTPotential d v x = ((v + d) / 2) * Real.log (1 + ‖x‖ ^ 2 / v) :=
  rfl

@[simp, grind =]
theorem studentTPotential_zero (d : ℕ) (v : ℝ) :
    studentTPotential d v 0 = 0 := by
  simp [studentTPotential]

/-- **Gradient of the multivariate Student-$t$ potential**:
$$\nabla U(x) = \frac{v + d}{v + \|x\|^2} x.$$ -/
def studentTPotentialGrad (d : ℕ) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ((v + d) / (v + ‖x‖ ^ 2)) • x

/-- Unfolding formula for `studentTPotentialGrad`. -/
theorem studentTPotentialGrad_def (d : ℕ) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    studentTPotentialGrad d v x = ((v + d) / (v + ‖x‖ ^ 2)) • x :=
  rfl

@[simp, grind =]
theorem studentTPotentialGrad_zero (d : ℕ) (v : ℝ) :
    studentTPotentialGrad d v 0 = 0 := by
  simp [studentTPotentialGrad]

/-- **Fréchet derivative of `studentTPotential`**: for $v > 0$, `studentTPotential d v` has Fréchet
derivative `innerSL ℝ (studentTPotentialGrad d v x)` at every $x \in \mathbb{R}^d$. -/
theorem hasFDerivAt_studentTPotential {d : ℕ} {v : ℝ} (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (studentTPotential d v) (innerSL ℝ (studentTPotentialGrad d v x)) x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hinner_arg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ 2 / v)
      (v⁻¹ • (2 • innerSL ℝ x)) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ 2 / v) =
        fun y ↦ 1 + v⁻¹ • ‖y‖ ^ 2 := funext fun y ↦ by simp [smul_eq_mul, div_eq_inv_mul]
    rw [heq]
    exact (hnorm.const_smul v⁻¹).const_add 1
  have harg_pos : 0 < 1 + ‖x‖ ^ 2 / v := by positivity
  have hlog : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log (1 + ‖y‖ ^ 2 / v))
      ((1 + ‖x‖ ^ 2 / v)⁻¹ • (v⁻¹ • (2 • innerSL ℝ x))) x :=
    HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_log harg_pos.ne') hinner_arg
  have hpot : HasFDerivAt (studentTPotential d v)
      (((v + d) / 2) • ((1 + ‖x‖ ^ 2 / v)⁻¹ • (v⁻¹ • (2 • innerSL ℝ x)))) x :=
    hlog.const_mul ((v + d) / 2)
  refine hpot.congr_fderiv ?_
  ext y
  have hvx_pos : 0 < v + ‖x‖ ^ 2 := by positivity
  simp only [FunLike.coe_smul, Pi.smul_apply, Pi.mul_apply, Pi.ofNat_apply, innerSL_apply_apply,
    studentTPotentialGrad_def, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  have h1 : 1 + ‖x‖ ^ 2 / v = (v + ‖x‖ ^ 2) / v := by field_simp [hv.ne']
  rw [h1]
  field_simp [hv.ne', hvx_pos.ne']

/-- Directional Fréchet derivative identity
`fderiv ℝ (studentTPotential d v) x y = ⟪studentTPotentialGrad d v x, y⟫_ℝ` for $v > 0$. -/
@[simp]
theorem fderiv_studentTPotential_apply {d : ℕ} {v : ℝ} (hv : 0 < v)
    (x y : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (studentTPotential d v) x y = ⟪studentTPotentialGrad d v x, y⟫_ℝ := by
  rw [(hasFDerivAt_studentTPotential hv x).fderiv, innerSL_apply_apply]

/-- **Multivariate Student-$t$ Lebesgue density** on $\mathbb{R}^d$:
$$D_\pi(x) = \frac{\Gamma((v + d) / 2)}{\Gamma(v / 2) (v \pi)^{d / 2}} \exp(-U(x)).$$ -/
def studentTDensity (d : ℕ) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Real.Gamma ((v + d) / 2) / (Real.Gamma (v / 2) * (v * Real.pi) ^ ((d : ℝ) / 2))) *
    Real.exp (-studentTPotential d v x)

/-- Unfolding formula for `studentTDensity`. -/
theorem studentTDensity_def (d : ℕ) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    studentTDensity d v x =
      (Real.Gamma ((v + d) / 2) / (Real.Gamma (v / 2) * (v * Real.pi) ^ ((d : ℝ) / 2))) *
        Real.exp (-studentTPotential d v x) :=
  rfl

/-- Strict positivity of `studentTDensity d v x` for $v > 0$. -/
theorem studentTDensity_pos {d : ℕ} {v : ℝ} (hv : 0 < v) (x : EuclideanSpace ℝ (Fin d)) :
    0 < studentTDensity d v x := by
  rw [studentTDensity_def]
  have hnum : 0 < Real.Gamma ((v + d) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hden1 : 0 < Real.Gamma (v / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hden2 : 0 < (v * Real.pi) ^ ((d : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos hv Real.pi_pos) _
  positivity

/-- Nonnegativity of `studentTDensity d v x` for $v > 0$. -/
theorem studentTDensity_nonneg {d : ℕ} {v : ℝ} (hv : 0 < v) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ studentTDensity d v x :=
  (studentTDensity_pos hv x).le

/-- Algebraic identity $\exp(-U(x)) = (1 + \|x\|^2 / v)^{-(v + d) / 2}$ for $v > 0$. -/
theorem exp_neg_studentTPotential_eq_rpow {d : ℕ} {v : ℝ} (hv : 0 < v)
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-studentTPotential d v x) = (1 + ‖x‖ ^ 2 / v) ^ (-((v + d) / 2)) := by
  have hr : 0 < 1 + ‖x‖ ^ 2 / v := by positivity
  rw [Real.rpow_def_of_pos hr, studentTPotential_def]
  ring_nf

/-- **Multivariate Student-$t$ target measure** on `EuclideanSpace ℝ (Fin d)` with Lebesgue density
`studentTDensity d v`. -/
def studentTMeasure (d : ℕ) (v : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (studentTDensity d v x))

/-- Unfolding formula for `studentTMeasure`. -/
theorem studentTMeasure_def (d : ℕ) (v : ℝ) :
    studentTMeasure d v = volume.withDensity (fun x ↦ ENNReal.ofReal (studentTDensity d v x)) :=
  rfl

private lemma integral_exp_neg_mul_norm_sq_euclideanSpace (d : ℕ) (b : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-b * ‖x‖ ^ 2) = (Real.sqrt (Real.pi / b)) ^ d := by
  let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_toLp (Fin d)
  rw [← hmp.integral_comp e.measurableEmbedding]
  have hfun : (fun y : Fin d → ℝ ↦ Real.exp (-b * ‖e y‖ ^ 2)) =
      fun y ↦ ∏ i : Fin d, Real.exp (-b * (y i) ^ 2) := by
    ext y
    have hsq : ‖e y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := by
      simpa [e, Real.norm_eq_abs, sq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ ↦ ℝ) (e y))
    rw [hsq, Finset.mul_sum, Real.exp_sum]
  rw [hfun, integral_fin_nat_prod_volume_eq_prod (fun _ u ↦ Real.exp (-b * u ^ 2)),
    Finset.prod_const, Finset.card_fin, integral_gaussian b]

private lemma lintegral_ofReal_exp_neg_mul_norm_sq_euclideanSpace (d : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ 2)) =
      ENNReal.ofReal ((Real.sqrt (Real.pi / b)) ^ d) := by
  have hint_eq := integral_exp_neg_mul_norm_sq_euclideanSpace d b
  have hrhs_pos : 0 < (Real.sqrt (Real.pi / b)) ^ d :=
    pow_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)) d
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖x‖ ^ 2)) volume := by
    by_contra hni
    rw [integral_undef hni] at hint_eq
    exact hrhs_pos.ne hint_eq
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x ↦ (Real.exp_pos _).le)).symm.trans (congrArg ENNReal.ofReal hint_eq)

/-- **Exact normalization of the multivariate Student-$t$ density**: for every dimension $d \in
\mathbb{N}$ and degrees of freedom $v > 0$, `studentTMeasure d v` is a probability measure on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_studentTMeasure (d : ℕ) {v : ℝ} (hv : 0 < v) :
    IsProbabilityMeasure (studentTMeasure d v) := by
  refine ⟨?_⟩
  rw [studentTMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  let a : ℝ := (v + d) / 2
  have ha : 0 < a := by positivity
  have hv2 : 0 < v / 2 := by positivity
  have hvpi : 0 < v * Real.pi := mul_pos hv Real.pi_pos
  let r : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2 / v
  have hr_pos : ∀ x, 0 < r x := fun x ↦ by dsimp [r]; positivity
  have hlaplace : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (Real.Gamma a * Real.exp (-studentTPotential d v x)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r x * t))) := by
    intro x
    have hboch := Real.integral_rpow_mul_exp_neg_mul_Ioi ha (hr_pos x)
    have hpow : (1 / r x) ^ a * Real.Gamma a =
        Real.Gamma a * Real.exp (-studentTPotential d v x) := by
      rw [exp_neg_studentTPotential_eq_rpow hv x, one_div,
        Real.inv_rpow (hr_pos x).le, ← Real.rpow_neg (hr_pos x).le, mul_comm]
    rw [hpow] at hboch
    have hrhs_pos : 0 < Real.Gamma a * Real.exp (-studentTPotential d v x) :=
      mul_pos (Real.Gamma_pos_of_pos ha) (Real.exp_pos _)
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r x * t))) (Ioi 0) := by
      by_contra hni
      have hni' : ¬ Integrable (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r x * t)))
          (volume.restrict (Ioi 0)) := hni
      rw [integral_undef hni'] at hboch
      exact hrhs_pos.ne hboch
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r x * t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le
    rw [← hboch, ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hmeas_joint : AEMeasurable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) ↦
        ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r x * t))))
      (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hm_r : Measurable r :=
      measurable_const.add ((continuous_norm.pow 2).measurable.div_const v)
    have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ENNReal.ofReal (p.2 ^ (a - 1) * Real.exp (-(r p.1 * p.2)))) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_snd.pow_const (a - 1)).mul
          (Real.measurable_exp.comp (((hm_r.comp measurable_fst).mul measurable_snd).neg)))
    exact hm.aemeasurable
  have hcore : ∫⁻ x : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (Real.Gamma a * Real.exp (-studentTPotential d v x)) =
      ENNReal.ofReal ((v * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (v / 2)) := by
    simp_rw [hlaplace]
    rw [lintegral_lintegral_swap hmeas_joint]
    have hinner : ∀ t : ℝ, t ∈ Ioi (0 : ℝ) →
        (∫⁻ x : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r x * t)))) =
        ENNReal.ofReal ((v * Real.pi) ^ ((d : ℝ) / 2) * (Real.exp (-t) * t ^ (v / 2 - 1))) := by
      intro t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have hbt : 0 < t / v := div_pos ht_pos hv
      have hsplit : ∀ x : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (t ^ (a - 1) * Real.exp (-(r x * t))) =
            ENNReal.ofReal (t ^ (a - 1) * Real.exp (-t)) *
              ENNReal.ofReal (Real.exp (-(t / v) * ‖x‖ ^ 2)) := by
        intro x
        have hexp : -(r x * t) = -t + (-(t / v) * ‖x‖ ^ 2) := by
          dsimp [r]; ring
        rw [hexp, Real.exp_add, ← mul_assoc,
          ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)]
      simp_rw [hsplit]
      have hm_gauss : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (Real.exp (-(t / v) * ‖x‖ ^ 2))) := by fun_prop
      rw [lintegral_const_mul _ hm_gauss,
        lintegral_ofReal_exp_neg_mul_norm_sq_euclideanSpace d hbt,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le)]
      congr 1
      have hdiv_eq : Real.pi / (t / v) = (v * Real.pi) / t := by
        field_simp [hv.ne', ht_pos.ne']
      have hgauss_pow : (Real.sqrt (Real.pi / (t / v))) ^ d =
          (v * Real.pi) ^ ((d : ℝ) / 2) * t ^ (-((d : ℝ) / 2)) := by
        rw [hdiv_eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ d,
          ← Real.rpow_mul (div_nonneg hvpi.le ht_pos.le),
          show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring,
          Real.div_rpow hvpi.le ht_pos.le, div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
      have ht_comb : t ^ (a - 1) * t ^ (-((d : ℝ) / 2)) = t ^ (v / 2 - 1) := by
        rw [← Real.rpow_add ht_pos]
        congr 1
        dsimp [a]
        ring
      calc t ^ (a - 1) * Real.exp (-t) * (Real.sqrt (Real.pi / (t / v))) ^ d
          = (v * Real.pi) ^ ((d : ℝ) / 2) *
              (Real.exp (-t) * (t ^ (a - 1) * t ^ (-((d : ℝ) / 2)))) := by
            rw [hgauss_pow]; ring
        _ = (v * Real.pi) ^ ((d : ℝ) / 2) * (Real.exp (-t) * t ^ (v / 2 - 1)) := by
            rw [ht_comb]
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ hinner t ht)]
    have hgamma_int := Real.GammaIntegral_convergent hv2
    have hgamma_eq := Real.Gamma_eq_integral hv2
    have hint_mul : IntegrableOn
        (fun t : ℝ ↦ (v * Real.pi) ^ ((d : ℝ) / 2) * (Real.exp (-t) * t ^ (v / 2 - 1)))
        (Ioi 0) := hgamma_int.const_mul _
    have hnn_mul : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
        fun t : ℝ ↦ (v * Real.pi) ^ ((d : ℝ) / 2) * (Real.exp (-t) * t ^ (v / 2 - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg hvpi.le _)
        (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (mem_Ioi.mp ht).le _))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_mul hnn_mul]
    congr 1
    change ∫ t in Ioi (0 : ℝ),
        (v * Real.pi) ^ ((d : ℝ) / 2) * (Real.exp (-t) * t ^ (v / 2 - 1)) = _
    rw [integral_const_mul, ← hgamma_eq]
  have hdens_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (studentTDensity d v x) =
        ENNReal.ofReal (1 / (Real.Gamma (v / 2) * (v * Real.pi) ^ ((d : ℝ) / 2))) *
          ENNReal.ofReal (Real.Gamma a * Real.exp (-studentTPotential d v x)) := by
    intro x
    have hc_nn : 0 ≤ 1 / (Real.Gamma (v / 2) * (v * Real.pi) ^ ((d : ℝ) / 2)) :=
      div_nonneg zero_le_one
        (mul_nonneg (Real.Gamma_pos_of_pos hv2).le (Real.rpow_pos_of_pos hvpi _).le)
    rw [← ENNReal.ofReal_mul hc_nn]
    congr 1
    rw [studentTDensity_def]
    dsimp [a]
    ring
  simp_rw [hdens_eq]
  have hm_pot : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (Real.Gamma a * Real.exp (-studentTPotential d v x))) := by
    have hm_u : Measurable (studentTPotential d v) := by
      unfold studentTPotential
      exact measurable_const.mul (Real.measurable_log.comp
        (measurable_const.add ((continuous_norm.pow 2).measurable.div_const v)))
    exact ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Real.measurable_exp.comp hm_u.neg))
  rw [lintegral_const_mul _ hm_pot, hcore,
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one
      (mul_nonneg (Real.Gamma_pos_of_pos hv2).le (Real.rpow_pos_of_pos hvpi _).le))]
  have hcancel : 1 / (Real.Gamma (v / 2) * (v * Real.pi) ^ ((d : ℝ) / 2)) *
      ((v * Real.pi) ^ ((d : ℝ) / 2) * Real.Gamma (v / 2)) = 1 := by
    have h1 : Real.Gamma (v / 2) ≠ 0 := (Real.Gamma_pos_of_pos hv2).ne'
    have h2 : (v * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hvpi _).ne'
    field_simp [h1, h2]
  rw [hcancel, ENNReal.ofReal_one]

end StudentTTarget

/-! ### 2. Adaptive Unadjusted Langevin Kernel on $(0, 1) \times \mathbb{R}^d$ -/

section ULAKernel

/-- **One-step ULA drift mean** $m_\gamma(x) = x - \gamma \nabla U(x)$ on $\mathbb{R}^d$. -/
def ulaDriftMean (d : ℕ) (v γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x - γ • studentTPotentialGrad d v x

/-- Unfolding formula for `ulaDriftMean`. -/
theorem ulaDriftMean_def (d : ℕ) (v γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ulaDriftMean d v γ x = x - γ • studentTPotentialGrad d v x :=
  rfl

@[simp, grind =]
theorem ulaDriftMean_zero_right (d : ℕ) (v γ : ℝ) :
    ulaDriftMean d v γ 0 = 0 := by
  simp [ulaDriftMean]

/-- Scalar-multiple representation
`ulaDriftMean d v γ x = (1 - γ * (v + d) / (v + ‖x‖ ^ 2)) • x`. -/
theorem ulaDriftMean_eq_smul (d : ℕ) (v γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ulaDriftMean d v γ x = (1 - γ * (v + d) / (v + ‖x‖ ^ 2)) • x := by
  rw [ulaDriftMean_def, studentTPotentialGrad_def, smul_smul, sub_smul, one_smul, mul_div_assoc]

/-- Joint measurability of `(γ, x) ↦ ulaDriftMean d v γ x`. -/
theorem measurable_ulaDriftMean (d : ℕ) (v : ℝ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ulaDriftMean d v p.1 p.2) := by
  have hsc : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      1 - p.1 * (v + d) / (v + ‖p.2‖ ^ 2)) :=
    measurable_const.sub ((measurable_fst.mul measurable_const).div
      (measurable_const.add ((continuous_norm.pow 2).measurable.comp measurable_snd)))
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ulaDriftMean d v p.1 p.2) =
      fun p ↦ (1 - p.1 * (v + d) / (v + ‖p.2‖ ^ 2)) • p.2 :=
    funext fun p ↦ ulaDriftMean_eq_smul d v p.1 p.2
  rw [heq]
  exact hsc.smul measurable_snd

/-- **Adaptive unadjusted Langevin transition kernel** on
`Ioo (0 : ℝ) 1 × EuclideanSpace ℝ (Fin d)`: given step size $\gamma \in (0, 1)$ and current state
$x \in \mathbb{R}^d$, transitions to $\mathcal{N}(x - \gamma \nabla U(x), 2 \gamma I_d)$. -/
def ulaKernel (d : ℕ) (v : ℝ) :
    Kernel (Ioo (0 : ℝ) 1 × EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) where
  toFun p := ProbabilityTheory.multivariateGaussian (ulaDriftMean d v p.1.1 p.2)
    ((2 * p.1.1) • (1 : Matrix (Fin d) (Fin d) ℝ))
  measurable' := by
    have hm_mean : Measurable (fun p : Ioo (0 : ℝ) 1 × EuclideanSpace ℝ (Fin d) ↦
        ulaDriftMean d v p.1.1 p.2) :=
      (measurable_ulaDriftMean d v).comp ((measurable_subtype_coe.comp measurable_fst).prodMk
        measurable_snd)
    have hm_cov : Measurable (fun p : Ioo (0 : ℝ) 1 × EuclideanSpace ℝ (Fin d) ↦
        (2 * p.1.1) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      ((measurable_const.mul (measurable_subtype_coe.comp measurable_fst))).smul measurable_const
    exact ProbabilityTheory.measurable_multivariateGaussian.comp (hm_mean.prodMk hm_cov)

/-- Unfolding formula for `ulaKernel` on a pair `p : Ioo (0 : ℝ) 1 × EuclideanSpace ℝ (Fin d)`. -/
theorem ulaKernel_def (d : ℕ) (v : ℝ) (p : Ioo (0 : ℝ) 1 × EuclideanSpace ℝ (Fin d)) :
    ulaKernel d v p =
      ProbabilityTheory.multivariateGaussian (ulaDriftMean d v p.1.1 p.2)
        ((2 * p.1.1) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  rfl

/-- Simp evaluation formula for `ulaKernel` on `(γ, x)`. -/
@[simp, grind =]
theorem ulaKernel_apply (d : ℕ) (v : ℝ) (γ : Ioo (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :
    ulaKernel d v (γ, x) =
      ProbabilityTheory.multivariateGaussian (ulaDriftMean d v γ.1 x)
        ((2 * γ.1) • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  rfl

/-- `ulaKernel d v` is a Markov kernel for all $d \in \mathbb{N}$ and $v \in \mathbb{R}$. -/
instance isMarkovKernel_ulaKernel (d : ℕ) (v : ℝ) : IsMarkovKernel (ulaKernel d v) :=
  ⟨fun p ↦ by
    rw [show ulaKernel d v p = ProbabilityTheory.multivariateGaussian
      (ulaDriftMean d v p.1.1 p.2) ((2 * p.1.1) • (1 : Matrix (Fin d) (Fin d) ℝ)) from rfl,
      ProbabilityTheory.multivariateGaussian]
    infer_instance⟩

private lemma cfc_sqrt_smul_one_matrix (d : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (c • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      Real.sqrt c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hb_nonneg : 0 ≤ Real.sqrt c • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    smul_nonneg (Real.sqrt_nonneg c) zero_le_one
  refine CFC.sqrt_unique ?_ hb_nonneg
  rw [smul_mul_smul_comm, mul_one, Real.mul_self_sqrt hc]

/-- Isotropic `multivariateGaussian` pushforward identity: for $c \ge 0$,
`multivariateGaussian μ (c • 1)` coincides with the affine pushforward of `stdGaussian` under
`z ↦ μ + √c • z`. -/
theorem multivariateGaussian_smul_one_eq_map_stdGaussian (d : ℕ)
    (μ : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 ≤ c) :
    ProbabilityTheory.multivariateGaussian μ (c • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ μ + Real.sqrt c • z) := by
  rw [ProbabilityTheory.multivariateGaussian, cfc_sqrt_smul_one_matrix d hc]
  congr 1
  ext z i
  simp [map_smul]

/-- **Stochastic recursion representation of `ulaKernel`**: for every $\gamma \in (0, 1)$ and
$x \in \mathbb{R}^d$, `ulaKernel d v (γ, x)` is the law of
$x - \gamma \nabla U(x) + \sqrt{2 \gamma} Z$ for $Z \sim \mathcal{N}(0, I_d)$. -/
theorem ulaKernel_apply_eq_map_stdGaussian (d : ℕ) (v : ℝ) (γ : Ioo (0 : ℝ) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ulaKernel d v (γ, x) =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ ulaDriftMean d v γ.1 x + Real.sqrt (2 * γ.1) • z) := by
  rw [ulaKernel_apply,
    multivariateGaussian_smul_one_eq_map_stdGaussian d _ (mul_nonneg zero_le_two γ.2.1.le)]

end ULAKernel

/-! ### 3. Polynomial Lyapunov Function, Log-Lipschitz Regularity, and Uniform Growth Bound -/

section LyapunovDrift

/-- **Student-$t$ polynomial Lyapunov function**
$$W(x) = (1 + \|x\|^2)^{(v + d) / 2}.$$ -/
def studentTLyapunov (d : ℕ) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ ((v + d) / 2)

/-- Unfolding formula for `studentTLyapunov`. -/
theorem studentTLyapunov_def (d : ℕ) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    studentTLyapunov d v x = (1 + ‖x‖ ^ 2) ^ ((v + d) / 2) :=
  rfl

@[simp, grind =]
theorem studentTLyapunov_zero (d : ℕ) (v : ℝ) :
    studentTLyapunov d v 0 = 1 := by
  simp [studentTLyapunov]

/-- Lower bound `1 ≤ studentTLyapunov d v x` whenever $v + d \ge 0$ (in particular for $v \ge 0$).
-/
theorem one_le_studentTLyapunov {d : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (x : EuclideanSpace ℝ (Fin d)) :
    1 ≤ studentTLyapunov d v x := by
  rw [studentTLyapunov_def]
  exact Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)

/-- Measurability of `studentTLyapunov d v`. -/
theorem measurable_studentTLyapunov (d : ℕ) (v : ℝ) :
    Measurable (studentTLyapunov d v) := by
  unfold studentTLyapunov
  exact (measurable_const.add (continuous_norm.pow 2).measurable).pow_const _

private lemma hasDerivAt_log_one_add_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + s ^ 2)) ((1 + t ^ 2)⁻¹ * (2 * t)) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
  exact (Real.hasDerivAt_log hpos.ne').comp t hd1

private lemma lipschitzWith_one_log_one_add_sq :
    LipschitzWith 1 (fun t : ℝ ↦ Real.log (1 + t ^ 2)) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (hasDerivAt_log_one_add_sq t).differentiableAt) fun t ↦ ?_
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [← NNReal.coe_le_coe, coe_nnNorm, (hasDerivAt_log_one_add_sq t).deriv, Real.norm_eq_abs,
    abs_mul, abs_of_pos (inv_pos.mpr hpos), abs_mul, abs_of_pos two_pos, NNReal.coe_one,
    inv_mul_le_iff₀ hpos, mul_one]
  nlinarith [sq_nonneg (1 - |t|), sq_abs t]

/-- **Log-Lipschitz regularity of `studentTLyapunov`**: for $v \ge 0$, `x ↦ log (W x)` is globally
Lipschitz on `EuclideanSpace ℝ (Fin d)` with constant `(v + d) / 2`. -/
theorem lipschitzWith_log_studentTLyapunov_explicit {d : ℕ} {v : ℝ} (hv : 0 ≤ v) :
    LipschitzWith ⟨(v + d) / 2, by positivity⟩
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log (studentTLyapunov d v x)) := by
  let c : ℝ := (v + d) / 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hx : Real.log (studentTLyapunov d v x) = c * Real.log (1 + ‖x‖ ^ 2) := by
    rw [studentTLyapunov_def, Real.log_rpow (by positivity), mul_comm]
  have hy : Real.log (studentTLyapunov d v y) = c * Real.log (1 + ‖y‖ ^ 2) := by
    rw [studentTLyapunov_def, Real.log_rpow (by positivity), mul_comm]
  have h1 := lipschitzWith_one_log_one_add_sq.dist_le_mul ‖x‖ ‖y‖
  have h2 : dist ‖x‖ ‖y‖ ≤ dist x y := by
    simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le x y
  rw [hx, hy, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc, ← Real.dist_eq]
  change c * dist (Real.log (1 + ‖x‖ ^ 2)) (Real.log (1 + ‖y‖ ^ 2)) ≤ c * dist x y
  calc c * dist (Real.log (1 + ‖x‖ ^ 2)) (Real.log (1 + ‖y‖ ^ 2))
      ≤ c * (1 * dist ‖x‖ ‖y‖) := mul_le_mul_of_nonneg_left h1 hc
    _ ≤ c * dist x y := by linarith [mul_le_mul_of_nonneg_left h2 hc]

/-- Existential log-Lipschitz witness for `studentTLyapunov` matching
`theorem_weak_lb_with_target_tails` and `boundedWassersteinDist_sInf_ge_of_target_tails`. -/
theorem lipschitzWith_log_studentTLyapunov {d : ℕ} {v : ℝ} (hv : 0 ≤ v) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.log (studentTLyapunov d v x)) :=
  ⟨⟨(v + d) / 2, by positivity⟩, lipschitzWith_log_studentTLyapunov_explicit hv⟩

private lemma add_rpow_le_two_rpow_mul_add {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ q
        ≤ (2 * b) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hq
      _ = 2 ^ q * b ^ q := Real.mul_rpow zero_le_two hb
      _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
          gcongr
          exact le_add_of_nonneg_left (Real.rpow_nonneg ha q)
  · calc (a + b) ^ q
        ≤ (2 * a) ^ q := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hq
      _ = 2 ^ q * a ^ q := Real.mul_rpow zero_le_two ha
      _ ≤ 2 ^ q * (a ^ q + b ^ q) := by
          gcongr
          exact le_add_of_nonneg_right (Real.rpow_nonneg hb q)

private lemma one_add_norm_add_sq_le {E : Type*} [SeminormedAddCommGroup E] (m h : E) :
    1 + ‖m + h‖ ^ 2 ≤ 2 * (1 + ‖m‖ ^ 2) + 2 * ‖h‖ ^ 2 := by
  have htri : ‖m + h‖ ≤ ‖m‖ + ‖h‖ := norm_add_le m h
  have hsq : ‖m + h‖ ^ 2 ≤ (‖m‖ + ‖h‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖m‖ - ‖h‖)]

private lemma one_add_norm_add_smul_sq_rpow_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m h : E) {t q : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hq : 0 ≤ q) :
    (1 + ‖m + t • h‖ ^ 2) ^ q ≤ 4 ^ q * ((1 + ‖m‖ ^ 2) ^ q + ‖h‖ ^ (2 * q)) := by
  have ht_norm : ‖t • h‖ ≤ ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg h) ht.2
  have ht_sq : ‖t • h‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht_norm 2
  have hbase : 1 + ‖m + t • h‖ ^ 2 ≤ 2 * (1 + ‖m‖ ^ 2) + 2 * ‖h‖ ^ 2 :=
    (one_add_norm_add_sq_le m (t • h)).trans (by linarith)
  have hm_nn : 0 ≤ 1 + ‖m‖ ^ 2 := by positivity
  calc (1 + ‖m + t • h‖ ^ 2) ^ q
      ≤ (2 * (1 + ‖m‖ ^ 2) + 2 * ‖h‖ ^ 2) ^ q :=
        Real.rpow_le_rpow (by positivity) hbase hq
    _ ≤ 2 ^ q * ((2 * (1 + ‖m‖ ^ 2)) ^ q + (2 * ‖h‖ ^ 2) ^ q) :=
        add_rpow_le_two_rpow_mul_add (by positivity) (by positivity) hq
    _ = 4 ^ q * ((1 + ‖m‖ ^ 2) ^ q + ‖h‖ ^ (2 * q)) := by
        rw [Real.mul_rpow zero_le_two hm_nn, Real.mul_rpow zero_le_two (sq_nonneg ‖h‖),
          ← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_mul (norm_nonneg h), Nat.cast_ofNat]
        have h24 : (2 : ℝ) ^ q * 2 ^ q = 4 ^ q := by
          rw [← Real.mul_rpow zero_le_two zero_le_two]
          norm_num
        calc (2 : ℝ) ^ q * (2 ^ q * (1 + ‖m‖ ^ 2) ^ q + 2 ^ q * ‖h‖ ^ (2 * q))
            = (2 ^ q * 2 ^ q) * ((1 + ‖m‖ ^ 2) ^ q + ‖h‖ ^ (2 * q)) := by ring
          _ = 4 ^ q * ((1 + ‖m‖ ^ 2) ^ q + ‖h‖ ^ (2 * q)) := by rw [h24]

private lemma second_order_rpow_one_add_norm_sq_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m h : E) {p : ℝ} (hp : 1 < p) :
    (1 + ‖m + h‖ ^ 2) ^ p ≤
      (1 + ‖m‖ ^ 2) ^ p +
        2 * p * (1 + ‖m‖ ^ 2) ^ (p - 1) * ⟪m, h⟫_ℝ +
        2 * p * (2 * p - 1) * 4 ^ (p - 1) *
          ((1 + ‖m‖ ^ 2) ^ (p - 1) * ‖h‖ ^ 2 + ‖h‖ ^ (2 * p)) := by
  let u : ℝ → ℝ := fun t ↦ 1 + ‖m + t • h‖ ^ 2
  have hu_pos : ∀ t : ℝ, 0 < u t := fun t ↦ by dsimp [u]; positivity
  let g : ℝ → ℝ := fun t ↦ (u t) ^ p
  let g' : ℝ → ℝ := fun t ↦ 2 * p * (u t) ^ (p - 1) * ⟪m + t • h, h⟫_ℝ
  let g'' : ℝ → ℝ := fun t ↦
    2 * p * ((p - 1) * (u t) ^ (p - 2) * (2 * ⟪m + t • h, h⟫_ℝ) * ⟪m + t • h, h⟫_ℝ +
      (u t) ^ (p - 1) * ‖h‖ ^ 2)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ m + s • h) h t := fun t ↦
    (((hasDerivAt_id t).smul_const h).const_add m).congr_deriv (one_smul ℝ h)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (2 * ⟪m + t • h, h⟫_ℝ) t := fun t ↦
    (hline t).norm_sq.const_add 1
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hd := (Real.hasDerivAt_rpow_const (p := p) (Or.inl (hu_pos t).ne')).comp t (hu_deriv t)
    exact hd.congr_deriv (by dsimp [g']; ring)
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (g'' t) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ (u s) ^ (p - 1))
        ((p - 1) * (u t) ^ (p - 2) * (2 * ⟪m + t • h, h⟫_ℝ)) t := by
      have hd := (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl (hu_pos t).ne')).comp t
        (hu_deriv t)
      have hexp : p - 1 - 1 = p - 2 := by ring
      exact hd.congr_deriv (by rw [hexp])
    have hd2 : HasDerivAt (fun s : ℝ ↦ ⟪m + s • h, h⟫_ℝ) (‖h‖ ^ 2) t := by
      have hd := (hline t).inner ℝ (hasDerivAt_const t h)
      exact hd.congr_deriv (by simp)
    have hmul := (hd1.mul hd2).const_mul (2 * p)
    have heq_g' : g' = fun y ↦ 2 * p * ((u y) ^ (p - 1) * ⟪m + y • h, h⟫_ℝ) :=
      funext fun y ↦ by dsimp [g']; ring
    rw [heq_g']
    exact hmul.congr_deriv rfl
  obtain ⟨t₁, ht₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hg_deriv t)
  obtain ⟨t₂, ht₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g' g'' ht₁.1
    (fun t _ ↦ (hg'_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hg'_deriv t)
  have ht₂_Icc : t₂ ∈ Icc (0 : ℝ) 1 := ⟨ht₂.1.le, (ht₂.2.trans ht₁.2).le⟩
  let B : ℝ := 2 * p * (2 * p - 1) * 4 ^ (p - 1) *
    ((1 + ‖m‖ ^ 2) ^ (p - 1) * ‖h‖ ^ 2 + ‖h‖ ^ (2 * p))
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    have hp1 : 0 < 2 * p - 1 := by linarith
    positivity
  have hg''_le : g'' t₂ ≤ B := by
    have hcs : ⟪m + t₂ • h, h⟫_ℝ ^ 2 ≤ u t₂ * ‖h‖ ^ 2 := by
      have habs := abs_real_inner_le_norm (m + t₂ • h) h
      have hsq : ⟪m + t₂ • h, h⟫_ℝ ^ 2 ≤ (‖m + t₂ • h‖ * ‖h‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hle_u : ‖m + t₂ • h‖ ^ 2 ≤ u t₂ := by dsimp [u]; linarith
      calc ⟪m + t₂ • h, h⟫_ℝ ^ 2
          ≤ ‖m + t₂ • h‖ ^ 2 * ‖h‖ ^ 2 := by linarith [hsq]
        _ ≤ u t₂ * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right hle_u (sq_nonneg ‖h‖)
    have hu_comb : (u t₂) ^ (p - 2) * u t₂ = (u t₂) ^ (p - 1) := by
      have hexp : p - 1 = (p - 2) + 1 := by ring
      rw [hexp, Real.rpow_add_one (hu_pos t₂).ne']
    have hstep1 : g'' t₂ ≤ 2 * p * (2 * p - 1) * (u t₂) ^ (p - 1) * ‖h‖ ^ 2 := by
      dsimp [g'']
      have hcoeff_nn : 0 ≤ 4 * p * (p - 1) * (u t₂) ^ (p - 2) := by
        have : 0 ≤ p - 1 := by linarith
        have : 0 ≤ (u t₂) ^ (p - 2) := Real.rpow_nonneg (hu_pos t₂).le _
        positivity
      have hmul_cs := mul_le_mul_of_nonneg_left hcs hcoeff_nn
      calc 2 * p * ((p - 1) * (u t₂) ^ (p - 2) * (2 * ⟪m + t₂ • h, h⟫_ℝ) * ⟪m + t₂ • h, h⟫_ℝ +
              (u t₂) ^ (p - 1) * ‖h‖ ^ 2)
          = 4 * p * (p - 1) * (u t₂) ^ (p - 2) * ⟪m + t₂ • h, h⟫_ℝ ^ 2 +
              2 * p * (u t₂) ^ (p - 1) * ‖h‖ ^ 2 := by ring
        _ ≤ 4 * p * (p - 1) * (u t₂) ^ (p - 2) * (u t₂ * ‖h‖ ^ 2) +
              2 * p * (u t₂) ^ (p - 1) * ‖h‖ ^ 2 := by linarith
        _ = 4 * p * (p - 1) * ((u t₂) ^ (p - 2) * u t₂) * ‖h‖ ^ 2 +
              2 * p * (u t₂) ^ (p - 1) * ‖h‖ ^ 2 := by ring
        _ = 2 * p * (2 * p - 1) * (u t₂) ^ (p - 1) * ‖h‖ ^ 2 := by rw [hu_comb]; ring
    have hu_rpow := one_add_norm_add_smul_sq_rpow_le m h ht₂_Icc (by linarith : 0 ≤ p - 1)
    have hh_comb : ‖h‖ ^ (2 * (p - 1)) * ‖h‖ ^ 2 = ‖h‖ ^ (2 * p) := by
      rcases eq_or_lt_of_le (norm_nonneg h) with h0 | hpos
      · rw [← h0, sq, mul_zero, mul_zero, Real.zero_rpow (by positivity)]
      · rw [← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_add hpos, Nat.cast_ofNat]
        congr 1; ring
    have hp_factor_nn : 0 ≤ 2 * p * (2 * p - 1) := by
      have : 0 ≤ 2 * p - 1 := by linarith
      positivity
    calc g'' t₂
        ≤ 2 * p * (2 * p - 1) * (u t₂) ^ (p - 1) * ‖h‖ ^ 2 := hstep1
      _ ≤ 2 * p * (2 * p - 1) *
            (4 ^ (p - 1) * ((1 + ‖m‖ ^ 2) ^ (p - 1) + ‖h‖ ^ (2 * (p - 1)))) * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu_rpow hp_factor_nn) (sq_nonneg ‖h‖)
      _ = 2 * p * (2 * p - 1) * 4 ^ (p - 1) *
            ((1 + ‖m‖ ^ 2) ^ (p - 1) * ‖h‖ ^ 2 + ‖h‖ ^ (2 * (p - 1)) * ‖h‖ ^ 2) := by ring
      _ = B := by rw [hh_comb]
  have hg1_sub : g 1 - g 0 = g' t₁ := by rw [hslope₁]; ring
  have hg'1_sub : g' t₁ - g' 0 = t₁ * g'' t₂ := by
    rw [hslope₂, sub_zero, mul_div_cancel₀ _ ht₁.1.ne']
  have ht₁_mul_le : t₁ * g'' t₂ ≤ B :=
    (mul_le_mul_of_nonneg_left hg''_le ht₁.1.le).trans
      ((mul_le_mul_of_nonneg_right ht₁.2.le hB_nonneg).trans_eq (one_mul B))
  have hg0 : g 0 = (1 + ‖m‖ ^ 2) ^ p := by simp [g, u]
  have hg1 : g 1 = (1 + ‖m + h‖ ^ 2) ^ p := by simp [g, u]
  have hg'0 : g' 0 = 2 * p * (1 + ‖m‖ ^ 2) ^ (p - 1) * ⟪m, h⟫_ℝ := by simp [g', u]
  linarith

private lemma integrable_norm_rpow_stdGaussian (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ r)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · rw [← memLp_one_iff_integrable, memLp_iff,
      eLpNorm_norm_rpow (fun z ↦ z) aestronglyMeasurable_id hr_pos]
    exact ENNReal.rpow_lt_top_of_nonneg hr_pos.le
      (ProbabilityTheory.IsGaussian.memLp_id _ _ (by simp)).eLpNorm_lt_top.ne

private lemma stdGaussian_shifted_rpow_expectation_le (d : ℕ)
    (m : EuclideanSpace ℝ (Fin d)) {σ p : ℝ}
    (hσ_nn : 0 ≤ σ) (hσ_le : σ ≤ Real.sqrt 2) (hp : 1 < p) :
    let μZ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
    let K_p := 2 * p * (2 * p - 1) * 4 ^ (p - 1)
    Integrable (fun z ↦ (1 + ‖m + σ • z‖ ^ 2) ^ p) μZ ∧
      ∫ z, (1 + ‖m + σ • z‖ ^ 2) ^ p ∂μZ ≤
        (1 + ‖m‖ ^ 2) ^ p +
          K_p * (2 * (∫ z, ‖z‖ ^ 2 ∂μZ) * (1 + ‖m‖ ^ 2) ^ (p - 1) +
            2 ^ p * (∫ z, ‖z‖ ^ (2 * p) ∂μZ)) := by
  intro μZ K_p
  have hp_pos : 0 < p := lt_trans zero_lt_one hp
  have hKp_pos : 0 < K_p := by
    dsimp [K_p]
    have : 0 < 2 * p - 1 := by linarith
    positivity
  have hint_z2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) μZ := by
    simpa [Real.rpow_two] using integrable_norm_rpow_stdGaussian d (zero_le_two : (0 : ℝ) ≤ 2)
  have hint_z2p : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ (2 * p)) μZ :=
    integrable_norm_rpow_stdGaussian d (by positivity : 0 ≤ 2 * p)
  have hsz_sq : ∀ z : EuclideanSpace ℝ (Fin d), ‖σ • z‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := fun z ↦ by
    have hnorm_le : ‖σ • z‖ ≤ Real.sqrt 2 * ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hσ_nn]
      exact mul_le_mul_of_nonneg_right hσ_le (norm_nonneg z)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rwa [mul_pow, Real.sq_sqrt zero_le_two] at hsq
  have hsz_2p : ∀ z : EuclideanSpace ℝ (Fin d), ‖σ • z‖ ^ (2 * p) ≤ 2 ^ p * ‖z‖ ^ (2 * p) :=
    fun z ↦ by
      have hnorm_le : ‖σ • z‖ ≤ Real.sqrt 2 * ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hσ_nn]
        exact mul_le_mul_of_nonneg_right hσ_le (norm_nonneg z)
      have hrpow_le := Real.rpow_le_rpow (norm_nonneg _) hnorm_le (by positivity : 0 ≤ 2 * p)
      rwa [Real.mul_rpow (Real.sqrt_nonneg 2) (norm_nonneg z),
        Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two,
        show (1 / 2 : ℝ) * (2 * p) = p by ring] at hrpow_le
  have hf_aff_meas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ m + σ • z) := by fun_prop
  have hint_comp :
      Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖m + σ • z‖ ^ 2) ^ p) μZ := by
    have hm_comp : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖m + σ • z‖ ^ 2) ^ p) :=
      (measurable_const.add ((continuous_norm.pow 2).measurable.comp hf_aff_meas)).pow_const p
    have hdom : Integrable
        (fun z : EuclideanSpace ℝ (Fin d) ↦
          4 ^ p * (1 + ‖m‖ ^ 2) ^ p + (4 ^ p * 2 ^ p) * ‖z‖ ^ (2 * p)) μZ :=
      (integrable_const _).add (hint_z2p.const_mul _)
    refine integrable_of_le_of_le hm_comp.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by positivity)
      (ae_of_all _ fun z ↦ ?_) (integrable_const 0) hdom
    have hub := one_add_norm_add_smul_sq_rpow_le m (σ • z) ⟨zero_le_one, le_rfl⟩ hp_pos.le
    rw [one_smul] at hub
    have hmul_le := mul_le_mul_of_nonneg_left (hsz_2p z)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) p)
    linarith
  refine ⟨hint_comp, ?_⟩
  have hint_inner : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪m, z⟫_ℝ) μZ :=
    (innerSL ℝ m).integrable_comp ProbabilityTheory.IsGaussian.integrable_id
  have hint_zero : ∫ z : EuclideanSpace ℝ (Fin d), ⟪m, z⟫_ℝ ∂μZ = 0 :=
    ProbabilityTheory.integral_strongDual_stdGaussian (innerSL ℝ m)
  let lin_term : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ (2 * p * (1 + ‖m‖ ^ 2) ^ (p - 1) * σ) * ⟪m, z⟫_ℝ
  let quad_term : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ (K_p * 2 * (1 + ‖m‖ ^ 2) ^ (p - 1)) * ‖z‖ ^ 2 + (K_p * 2 ^ p) * ‖z‖ ^ (2 * p)
  have hpoint : ∀ z : EuclideanSpace ℝ (Fin d),
      (1 + ‖m + σ • z‖ ^ 2) ^ p ≤ ((1 + ‖m‖ ^ 2) ^ p + lin_term z) + quad_term z := by
    intro z
    have h2nd := second_order_rpow_one_add_norm_sq_bound m (σ • z) hp
    have hlin_eq : 2 * p * (1 + ‖m‖ ^ 2) ^ (p - 1) * ⟪m, σ • z⟫_ℝ = lin_term z := by
      dsimp [lin_term]
      rw [real_inner_smul_right]
      ring
    have h1 : (1 + ‖m‖ ^ 2) ^ (p - 1) * ‖σ • z‖ ^ 2 ≤
        2 * (1 + ‖m‖ ^ 2) ^ (p - 1) * ‖z‖ ^ 2 := by
      have hm_nn : 0 ≤ (1 + ‖m‖ ^ 2) ^ (p - 1) := Real.rpow_nonneg (by positivity) _
      calc (1 + ‖m‖ ^ 2) ^ (p - 1) * ‖σ • z‖ ^ 2
          ≤ (1 + ‖m‖ ^ 2) ^ (p - 1) * (2 * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left (hsz_sq z) hm_nn
        _ = 2 * (1 + ‖m‖ ^ 2) ^ (p - 1) * ‖z‖ ^ 2 := by ring
    have hquad_le : K_p * ((1 + ‖m‖ ^ 2) ^ (p - 1) * ‖σ • z‖ ^ 2 + ‖σ • z‖ ^ (2 * p)) ≤
        quad_term z := by
      have hsum_le : (1 + ‖m‖ ^ 2) ^ (p - 1) * ‖σ • z‖ ^ 2 + ‖σ • z‖ ^ (2 * p) ≤
          2 * (1 + ‖m‖ ^ 2) ^ (p - 1) * ‖z‖ ^ 2 + 2 ^ p * ‖z‖ ^ (2 * p) :=
        add_le_add h1 (hsz_2p z)
      calc K_p * ((1 + ‖m‖ ^ 2) ^ (p - 1) * ‖σ • z‖ ^ 2 + ‖σ • z‖ ^ (2 * p))
          ≤ K_p * (2 * (1 + ‖m‖ ^ 2) ^ (p - 1) * ‖z‖ ^ 2 + 2 ^ p * ‖z‖ ^ (2 * p)) :=
            mul_le_mul_of_nonneg_left hsum_le hKp_pos.le
        _ = quad_term z := by dsimp [quad_term]; ring
    change (1 + ‖m + σ • z‖ ^ 2) ^ p ≤
      (1 + ‖m‖ ^ 2) ^ p + 2 * p * (1 + ‖m‖ ^ 2) ^ (p - 1) * ⟪m, σ • z⟫_ℝ +
        K_p * ((1 + ‖m‖ ^ 2) ^ (p - 1) * ‖σ • z‖ ^ 2 + ‖σ • z‖ ^ (2 * p)) at h2nd
    linarith
  have hint_lin : Integrable lin_term μZ := hint_inner.const_mul _
  have hint_c_lin : Integrable (fun z ↦ (1 + ‖m‖ ^ 2) ^ p + lin_term z) μZ :=
    (integrable_const _).add hint_lin
  have hint_quad : Integrable quad_term μZ :=
    (hint_z2.const_mul _).add (hint_z2p.const_mul _)
  have hint_rhs : Integrable (fun z ↦ ((1 + ‖m‖ ^ 2) ^ p + lin_term z) + quad_term z) μZ :=
    hint_c_lin.add hint_quad
  refine (integral_mono hint_comp hint_rhs hpoint).trans_eq ?_
  rw [integral_add hint_c_lin hint_quad, integral_add (integrable_const _) hint_lin,
    integral_const, probReal_univ, one_smul]
  have hlin_int : ∫ z, lin_term z ∂μZ = 0 := by
    dsimp [lin_term]
    rw [integral_const_mul, hint_zero, mul_zero]
  have hquad_int : ∫ z, quad_term z ∂μZ =
      (K_p * 2 * (1 + ‖m‖ ^ 2) ^ (p - 1)) * (∫ z, ‖z‖ ^ 2 ∂μZ) +
        (K_p * 2 ^ p) * (∫ z, ‖z‖ ^ (2 * p) ∂μZ) := by
    dsimp [quad_term]
    rw [integral_add (hint_z2.const_mul _) (hint_z2p.const_mul _),
      integral_const_mul, integral_const_mul]
  rw [hlin_int, hquad_int]
  ring

/-- **Simultaneous polynomial Lyapunov growth bound for adaptive ULA**: for $d \ge 1$, $v > 0$,
and $\alpha > 2 / (v + d)$, there exists $C_\alpha > 0$ such that for **every** step size
$\gamma \in (0, 1)$ and state $x \in \mathbb{R}^d$, $W(y)^\alpha$ is integrable under
`ulaKernel d v (γ, x)` and
$$\int_{\mathbb{R}^d} W(y)^\alpha \,\mathcal{P}_\gamma(x, dy) - W(x)^\alpha
  \le C_\alpha (W(x)^\alpha)^{1 - \frac{2}{\alpha (v + d)}}.$$ -/
theorem ula_lyapunov_drift_le {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 0 < v)
    {α : ℝ} (hα : 2 / (v + d) < α) :
    ∃ C_α > 0, ∀ (γ : Ioo (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)),
      Integrable (fun y ↦ studentTLyapunov d v y ^ α) (ulaKernel d v (γ, x)) ∧
        ∫ y, studentTLyapunov d v y ^ α ∂ulaKernel d v (γ, x) - studentTLyapunov d v x ^ α ≤
          C_α * (studentTLyapunov d v x ^ α) ^ (1 - 2 / (α * (v + d))) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hvd_pos : 0 < v + d := add_pos hv hd_pos
  have hα_pos : 0 < α := lt_trans (div_pos two_pos hvd_pos) hα
  let p : ℝ := α * (v + d) / 2
  have hp_gt_one : 1 < p := by
    dsimp [p]
    linarith [(div_lt_iff₀ hvd_pos).mp hα]
  have hp_pos : 0 < p := lt_trans zero_lt_one hp_gt_one
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt_one
  have hrpow_W : ∀ y : EuclideanSpace ℝ (Fin d),
      studentTLyapunov d v y ^ α = (1 + ‖y‖ ^ 2) ^ p := fun y ↦ by
    rw [studentTLyapunov_def, ← Real.rpow_mul (by positivity)]
    congr 1; dsimp [p]; ring
  have hrpow_rhs : ∀ x : EuclideanSpace ℝ (Fin d),
      (studentTLyapunov d v x ^ α) ^ (1 - 2 / (α * (v + d))) = (1 + ‖x‖ ^ 2) ^ (p - 1) :=
    fun x ↦ by
      rw [hrpow_W x, ← Real.rpow_mul (by positivity)]
      congr 1
      have hne : α * (v + d) ≠ 0 := mul_ne_zero hα_pos.ne' hvd_pos.ne'
      dsimp [p]
      field_simp [hne]
  let μZ : Measure (EuclideanSpace ℝ (Fin d)) :=
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let M₂ : ℝ := ∫ z, ‖z‖ ^ 2 ∂μZ
  let M₂p : ℝ := ∫ z, ‖z‖ ^ (2 * p) ∂μZ
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun z ↦ sq_nonneg ‖z‖
  have hM₂p_nn : 0 ≤ M₂p := integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg z) _
  let K_p : ℝ := 2 * p * (2 * p - 1) * 4 ^ (p - 1)
  have hKp_pos : 0 < K_p := by
    dsimp [K_p]
    have : 0 < 2 * p - 1 := by linarith
    positivity
  let M₀ : ℝ := 1 + (1 + (v + d) / v) ^ 2 * d
  have hM₀_pos : 0 < M₀ := by positivity
  let C₁ : ℝ := K_p * (2 * M₂ + 2 ^ p * M₂p)
  let C₂ : ℝ := M₀ ^ p + K_p * (2 * M₂ * M₀ ^ (p - 1) + 2 ^ p * M₂p)
  let C_α : ℝ := max 1 (max C₁ C₂)
  have hCα_pos : 0 < C_α := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_α, hCα_pos, fun γ x ↦ ?_⟩
  let m : EuclideanSpace ℝ (Fin d) := ulaDriftMean d v γ.1 x
  let σ : ℝ := Real.sqrt (2 * γ.1)
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_le : σ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by linarith [γ.2.2])
  obtain ⟨hint_comp, hexp_le⟩ :=
    stdGaussian_shifted_rpow_expectation_le d m hσ_nn hσ_le hp_gt_one
  let f_aff : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ m + σ • z
  have hf_aff_meas : Measurable f_aff := by dsimp [f_aff]; fun_prop
  have hWα_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ studentTLyapunov d v y ^ α) :=
    (measurable_studentTLyapunov d v).pow_const α
  have hint_ker : Integrable (fun y ↦ studentTLyapunov d v y ^ α) (ulaKernel d v (γ, x)) := by
    rw [ulaKernel_apply_eq_map_stdGaussian,
      integrable_map_measure hWα_meas.aestronglyMeasurable hf_aff_meas.aemeasurable]
    exact hint_comp.congr (ae_of_all _ fun z ↦ (hrpow_W (f_aff z)).symm)
  refine ⟨hint_ker, ?_⟩
  have hint_eq : ∫ y, studentTLyapunov d v y ^ α ∂ulaKernel d v (γ, x) =
      ∫ z, (1 + ‖m + σ • z‖ ^ 2) ^ p ∂μZ := by
    rw [ulaKernel_apply_eq_map_stdGaussian,
      integral_map hf_aff_meas.aemeasurable hWα_meas.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun z ↦ hrpow_W (f_aff z))
  rw [hint_eq, hrpow_rhs x, hrpow_W x]
  have hone_le_xp1 : 1 ≤ (1 + ‖x‖ ^ 2) ^ (p - 1) :=
    Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) hp1_pos.le
  have hxp1_nn : 0 ≤ (1 + ‖x‖ ^ 2) ^ (p - 1) := le_trans zero_le_one hone_le_xp1
  rcases le_or_gt (d : ℝ) (‖x‖ ^ 2) with hlarge | hsmall
  · have hvx_pos : 0 < v + ‖x‖ ^ 2 := by positivity
    let s : ℝ := 1 - γ.1 * (v + d) / (v + ‖x‖ ^ 2)
    have hratio_pos : 0 < γ.1 * (v + d) / (v + ‖x‖ ^ 2) :=
      div_pos (mul_pos γ.2.1 hvd_pos) hvx_pos
    have hratio_lt : γ.1 * (v + d) / (v + ‖x‖ ^ 2) < 1 := by
      rw [div_lt_one hvx_pos]
      calc γ.1 * (v + d)
          < 1 * (v + d) := mul_lt_mul_of_pos_right γ.2.2 hvd_pos
        _ ≤ v + ‖x‖ ^ 2 := by linarith
    have hs_pos : 0 < s := sub_pos.mpr hratio_lt
    have hs_lt : s < 1 := sub_lt_self 1 hratio_pos
    have hm_norm_le : ‖m‖ ≤ ‖x‖ := by
      change ‖ulaDriftMean d v γ.1 x‖ ≤ ‖x‖
      rw [ulaDriftMean_eq_smul, norm_smul, Real.norm_of_nonneg hs_pos.le]
      exact mul_le_of_le_one_left (norm_nonneg x) hs_lt.le
    have hm_sq_le : 1 + ‖m‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg m) hm_norm_le 2]
    have hmp_le : (1 + ‖m‖ ^ 2) ^ p ≤ (1 + ‖x‖ ^ 2) ^ p :=
      Real.rpow_le_rpow (by positivity) hm_sq_le hp_pos.le
    have hmp1_le : (1 + ‖m‖ ^ 2) ^ (p - 1) ≤ (1 + ‖x‖ ^ 2) ^ (p - 1) :=
      Real.rpow_le_rpow (by positivity) hm_sq_le hp1_pos.le
    have hC1_le : C₁ ≤ C_α := (le_max_left C₁ C₂).trans (le_max_right 1 _)
    have hinner_le : 2 * M₂ * (1 + ‖m‖ ^ 2) ^ (p - 1) + 2 ^ p * M₂p ≤
        2 * M₂ * (1 + ‖x‖ ^ 2) ^ (p - 1) + 2 ^ p * M₂p * (1 + ‖x‖ ^ 2) ^ (p - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hmp1_le (by positivity))
        (le_mul_of_one_le_right (by positivity) hone_le_xp1)
    calc ∫ z, (1 + ‖m + σ • z‖ ^ 2) ^ p ∂μZ - (1 + ‖x‖ ^ 2) ^ p
        ≤ K_p * (2 * M₂ * (1 + ‖m‖ ^ 2) ^ (p - 1) + 2 ^ p * M₂p) := by linarith
      _ ≤ K_p * (2 * M₂ * (1 + ‖x‖ ^ 2) ^ (p - 1) + 2 ^ p * M₂p * (1 + ‖x‖ ^ 2) ^ (p - 1)) :=
          mul_le_mul_of_nonneg_left hinner_le hKp_pos.le
      _ = C₁ * (1 + ‖x‖ ^ 2) ^ (p - 1) := by dsimp [C₁]; ring
      _ ≤ C_α * (1 + ‖x‖ ^ 2) ^ (p - 1) := mul_le_mul_of_nonneg_right hC1_le hxp1_nn
  · have hvx_ge_v : v ≤ v + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]
    have hvx_pos : 0 < v + ‖x‖ ^ 2 := by positivity
    let s : ℝ := 1 - γ.1 * (v + d) / (v + ‖x‖ ^ 2)
    have hfrac_le : γ.1 * (v + d) / (v + ‖x‖ ^ 2) ≤ (v + d) / v := by
      calc γ.1 * (v + d) / (v + ‖x‖ ^ 2)
          ≤ (v + d) / (v + ‖x‖ ^ 2) := by
            gcongr
            exact mul_le_of_le_one_left hvd_pos.le γ.2.2.le
        _ ≤ (v + d) / v := div_le_div_of_nonneg_left hvd_pos.le hv hvx_ge_v
    have hfrac_nn : 0 ≤ γ.1 * (v + d) / (v + ‖x‖ ^ 2) :=
      div_nonneg (mul_nonneg γ.2.1.le hvd_pos.le) hvx_pos.le
    have hs_abs : |s| ≤ 1 + (v + d) / v := by
      dsimp [s]
      exact abs_le.mpr ⟨by linarith, by linarith [div_pos hvd_pos hv]⟩
    have hm_sq_le_M0 : 1 + ‖m‖ ^ 2 ≤ M₀ := by
      have hm_eq : ‖m‖ ^ 2 = s ^ 2 * ‖x‖ ^ 2 := by
        change ‖ulaDriftMean d v γ.1 x‖ ^ 2 = _
        rw [ulaDriftMean_eq_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hs_sq : s ^ 2 ≤ (1 + (v + d) / v) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
      have hprod_le : s ^ 2 * ‖x‖ ^ 2 ≤ (1 + (v + d) / v) ^ 2 * d :=
        mul_le_mul hs_sq hsmall.le (sq_nonneg _) (sq_nonneg _)
      dsimp [M₀]
      linarith
    have hmp_le : (1 + ‖m‖ ^ 2) ^ p ≤ M₀ ^ p :=
      Real.rpow_le_rpow (by positivity) hm_sq_le_M0 hp_pos.le
    have hmp1_le : (1 + ‖m‖ ^ 2) ^ (p - 1) ≤ M₀ ^ (p - 1) :=
      Real.rpow_le_rpow (by positivity) hm_sq_le_M0 hp1_pos.le
    have hxp_nn : 0 ≤ (1 + ‖x‖ ^ 2) ^ p := Real.rpow_nonneg (by positivity) p
    have hC2_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity
    have hC2_le : C₂ ≤ C_α := (le_max_right C₁ C₂).trans (le_max_right 1 _)
    have hinner_le : 2 * M₂ * (1 + ‖m‖ ^ 2) ^ (p - 1) + 2 ^ p * M₂p ≤
        2 * M₂ * M₀ ^ (p - 1) + 2 ^ p * M₂p :=
      add_le_add_left (mul_le_mul_of_nonneg_left hmp1_le (by positivity)) _
    have hsum_le_C2 : (1 + ‖m‖ ^ 2) ^ p +
        K_p * (2 * M₂ * (1 + ‖m‖ ^ 2) ^ (p - 1) + 2 ^ p * M₂p) ≤ C₂ :=
      add_le_add hmp_le (mul_le_mul_of_nonneg_left hinner_le hKp_pos.le)
    calc ∫ z, (1 + ‖m + σ • z‖ ^ 2) ^ p ∂μZ - (1 + ‖x‖ ^ 2) ^ p
        ≤ ∫ z, (1 + ‖m + σ • z‖ ^ 2) ^ p ∂μZ := sub_le_self _ hxp_nn
      _ ≤ (1 + ‖m‖ ^ 2) ^ p + K_p * (2 * M₂ * (1 + ‖m‖ ^ 2) ^ (p - 1) + 2 ^ p * M₂p) := hexp_le
      _ ≤ C₂ := hsum_le_C2
      _ ≤ C₂ * (1 + ‖x‖ ^ 2) ^ (p - 1) := le_mul_of_one_le_right hC2_nn hone_le_xp1
      _ ≤ C_α * (1 + ‖x‖ ^ 2) ^ (p - 1) := mul_le_mul_of_nonneg_right hC2_le hxp1_nn

/-- Closed-form rate inverse $H_{W(x_0)^\alpha, \phi}^{-1}(t)$ for the Student-$t$ ULA polynomial
growth function $\phi(w) = C_\alpha w^{1 - 2 / (\alpha (v + d))}$:
$$H_{W(x_0)^\alpha, \phi}^{-1}(t)
  = \left(\frac{2}{\alpha (v + d)} C_\alpha t + 1 + \|x_0\|^2\right)^{\alpha (v + d) / 2}.$$ -/
theorem subgeomRateInv_studentTLyapunov {d : ℕ} {v C_α α t : ℝ}
    (hv : 0 < v) (hC : 0 < C_α) (hα : 2 / (v + d) < α) (ht : 0 ≤ t)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    subgeomRateInv (studentTLyapunov d v x₀ ^ α)
        (fun w : ℝ ↦ C_α * w ^ (1 - 2 / (α * (v + d)))) t =
      ((2 / (α * (v + d))) * C_α * t + (1 + ‖x₀‖ ^ 2)) ^ (α * (v + d) / 2) := by
  have hvd_pos : 0 < v + d := by positivity
  have hα_pos : 0 < α := lt_trans (div_pos two_pos hvd_pos) hα
  have hmul_gt : 2 < α * (v + d) := (div_lt_iff₀ hvd_pos).mp hα
  let β : ℝ := 1 - 2 / (α * (v + d))
  have hdiv_pos : 0 < 2 / (α * (v + d)) := by positivity
  have hdiv_lt : 2 / (α * (v + d)) < 1 := (div_lt_one (by positivity)).mpr hmul_gt
  have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hdiv_lt, sub_lt_self 1 hdiv_pos⟩
  have hw₀_pos : 0 < studentTLyapunov d v x₀ ^ α :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (one_le_studentTLyapunov hv.le x₀)) α
  rw [subgeomRateInv_const_mul_rpow hw₀_pos hC hβ ht]
  have h1mβ : 1 - β = 2 / (α * (v + d)) := by dsimp [β]; ring
  have hinv_1mβ : 1 / (1 - β) = α * (v + d) / 2 := by rw [h1mβ, one_div_div]
  have hw₀_rpow : (studentTLyapunov d v x₀ ^ α) ^ (1 - β) = 1 + ‖x₀‖ ^ 2 := by
    have hx_pos : 0 < 1 + ‖x₀‖ ^ 2 := by positivity
    rw [h1mβ, studentTLyapunov_def, ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hx_pos.le]
    have hexp : (v + d) / 2 * α * (2 / (α * (v + d))) = 1 := by
      field_simp [hα_pos.ne', hvd_pos.ne']
    rw [hexp, Real.rpow_one]
  rw [hw₀_rpow, hinv_1mβ, h1mβ]

/-- Specialization of `subgeomRateInv_studentTLyapunov` at the origin $x_0 = 0$:
$$H_{W(0)^\alpha, \phi}^{-1}(t)
  = \left(\frac{2}{\alpha (v + d)} C_\alpha t + 1\right)^{\alpha (v + d) / 2}.$$ -/
theorem subgeomRateInv_studentTLyapunov_zero {d : ℕ} {v C_α α t : ℝ}
    (hv : 0 < v) (hC : 0 < C_α) (hα : 2 / (v + d) < α) (ht : 0 ≤ t) :
    subgeomRateInv (studentTLyapunov d v 0 ^ α)
        (fun w : ℝ ↦ C_α * w ^ (1 - 2 / (α * (v + d)))) t =
      ((2 / (α * (v + d))) * C_α * t + 1) ^ (α * (v + d) / 2) := by
  simpa using subgeomRateInv_studentTLyapunov hv hC hα ht 0

end LyapunovDrift

/-! ### 4. Student-$t$ Tail Lower Bound and Polynomial Adaptive ULA Lower Bounds -/

section TailAndLowerBounds

/-- **Polynomial tail lower bound for the multivariate Student-$t$ target**: for $d \ge 1$ and
$v > 0$, there exists $C \in (0, 1]$ such that for every $r \ge 1$,
$$\pi(\{x \in \mathbb{R}^d : W(x) \ge r\}) \ge C r^{-v / (v + d)}.$$ -/
theorem studentTMeasure_tail_ge {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 0 < v) :
    ∃ C ∈ Ioc (0 : ℝ) 1, ∀ r ≥ 1,
      C * r ^ (-v / (v + d)) ≤
        (studentTMeasure d v).real {x | r ≤ studentTLyapunov d v x} := by
  have : IsProbabilityMeasure (studentTMeasure d v) :=
    isProbabilityMeasure_studentTMeasure d hv
  have hvd_pos : 0 < v + d := by positivity
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, by omega⟩
  let Z : ℝ := Real.Gamma ((v + d) / 2) /
    (Real.Gamma (v / 2) * (v * Real.pi) ^ ((d : ℝ) / 2))
  have hZ_pos : 0 < Z :=
    div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (Real.Gamma_pos_of_pos (by positivity))
        (Real.rpow_pos_of_pos (mul_pos hv Real.pi_pos) _))
  let K_v : ℝ := 1 + 16 / v
  have hKv_pos : 0 < K_v := by positivity
  let c_dens : ℝ := Z * K_v ^ (-((v + d) / 2))
  have hc_dens_pos : 0 < c_dens := mul_pos hZ_pos (Real.rpow_pos_of_pos hKv_pos _)
  have hball_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hball_lt_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    measure_ball_lt_top
  let v_ball : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hv_ball_pos : 0 < v_ball :=
    ENNReal.toReal_pos hball_pos.ne' hball_lt_top.ne
  let C₀ : ℝ := c_dens * v_ball
  have hC₀_pos : 0 < C₀ := mul_pos hc_dens_pos hv_ball_pos
  have hraw : ∀ r ≥ (1 : ℝ),
      C₀ * r ^ (-(v / (v + d))) ≤
        (studentTMeasure d v).real {x | r ≤ studentTLyapunov d v x} := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    let R : ℝ := r ^ (1 / (v + d))
    have hR_ge : 1 ≤ R := Real.one_le_rpow hr (by positivity)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
    have hR_pow_r : R ^ (v + d) = r := by
      change (r ^ (1 / (v + d))) ^ (v + d) = r
      rw [← Real.rpow_mul hr_pos.le, one_div_mul_cancel hvd_pos.ne', Real.rpow_one]
    let c₀ : EuclideanSpace ℝ (Fin d) := (3 * R) • e₀
    have hc₀_norm : ‖c₀‖ = 3 * R := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by positivity)]
    let B_r : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball c₀ R
    have hBr_sub : B_r ⊆ {x | r ≤ studentTLyapunov d v x} := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have htri : ‖c₀‖ - ‖x - c₀‖ ≤ ‖x‖ := by
        have h1 : ‖c₀‖ ≤ ‖c₀ - x‖ + ‖x‖ := by simpa using norm_add_le (c₀ - x) x
        rw [norm_sub_rev] at h1
        linarith
      have hx_norm_ge : 2 * R ≤ ‖x‖ := by linarith
      have hx_sq_ge : R ^ 2 ≤ 1 + ‖x‖ ^ 2 := by
        have : (2 * R) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx_norm_ge 2
        nlinarith [sq_nonneg R]
      have hW_ge : R ^ (v + d) ≤ studentTLyapunov d v x := by
        rw [studentTLyapunov_def]
        have hrpow := Real.rpow_le_rpow (sq_nonneg R) hx_sq_ge (by positivity : 0 ≤ (v + d) / 2)
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le, Nat.cast_ofNat,
          show (2 : ℝ) * ((v + d) / 2) = v + d by ring] at hrpow
        exact hrpow
      change r ≤ studentTLyapunov d v x
      rwa [hR_pow_r] at hW_ge
    have hdens_lb : ∀ x ∈ B_r, c_dens * R ^ (-(v + d)) ≤ studentTDensity d v x := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hx_norm_le : ‖x‖ ≤ 4 * R := by
        have h1 : ‖x‖ ≤ ‖x - c₀‖ + ‖c₀‖ := by simpa using norm_add_le (x - c₀) c₀
        linarith
      have hx_sq_le : ‖x‖ ^ 2 ≤ 16 * R ^ 2 := by
        linarith [pow_le_pow_left₀ (norm_nonneg x) hx_norm_le 2]
      have harg_le : 1 + ‖x‖ ^ 2 / v ≤ K_v * R ^ 2 := by
        have h1 : 1 ≤ R ^ 2 := by nlinarith
        have h2 : ‖x‖ ^ 2 / v ≤ (16 / v) * R ^ 2 := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hx_sq_le hv.le
        dsimp [K_v]
        linarith
      have hexp_ge : K_v ^ (-((v + d) / 2)) * R ^ (-(v + d)) ≤
          Real.exp (-studentTPotential d v x) := by
        rw [exp_neg_studentTPotential_eq_rpow hv x]
        have hrpow_ge := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖x‖ ^ 2 / v)
          harg_le (by linarith : -((v + d) / 2) ≤ 0)
        rw [Real.mul_rpow hKv_pos.le (sq_nonneg R), ← Real.rpow_natCast R 2,
          ← Real.rpow_mul hR_pos.le, Nat.cast_ofNat,
          show (2 : ℝ) * -((v + d) / 2) = -(v + d) by ring] at hrpow_ge
        exact hrpow_ge
      rw [studentTDensity_def]
      calc c_dens * R ^ (-(v + d))
          = Z * (K_v ^ (-((v + d) / 2)) * R ^ (-(v + d))) := by dsimp [c_dens]; ring
        _ ≤ Z * Real.exp (-studentTPotential d v x) :=
            mul_le_mul_of_nonneg_left hexp_ge hZ_pos.le
    have hvol_Br : volume B_r =
        ENNReal.ofReal (R ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
      simpa [B_r, finrank_euclideanSpace_fin] using
        MeasureTheory.Measure.addHaar_ball_of_pos volume c₀ hR_pos
    have hmeas_Br : ENNReal.ofReal (C₀ * r ^ (-(v / (v + d)))) ≤ (studentTMeasure d v) B_r := by
      rw [studentTMeasure_def, withDensity_apply _ Metric.isOpen_ball.measurableSet]
      have hconst_le : ∫⁻ _x in B_r, ENNReal.ofReal (c_dens * R ^ (-(v + d))) ≤
          ∫⁻ x in B_r, ENNReal.ofReal (studentTDensity d v x) :=
        setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx ↦
          ENNReal.ofReal_le_ofReal (hdens_lb x hx)
      rw [setLIntegral_const, hvol_Br, ← ofReal_measureReal] at hconst_le
      have hprod_eq : ENNReal.ofReal (c_dens * R ^ (-(v + d))) *
          (ENNReal.ofReal (R ^ d) * ENNReal.ofReal v_ball) =
          ENNReal.ofReal (C₀ * r ^ (-(v / (v + d)))) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hR_pos.le d),
          ← ENNReal.ofReal_mul (mul_nonneg hc_dens_pos.le (Real.rpow_nonneg hR_pos.le _))]
        congr 1
        have hR_comb : R ^ (-(v + d)) * R ^ d = r ^ (-(v / (v + d))) := by
          rw [← Real.rpow_natCast R d, ← Real.rpow_add hR_pos,
            show -(v + d) + (d : ℝ) = -v by ring]
          change (r ^ (1 / (v + d))) ^ (-v) = r ^ (-(v / (v + d)))
          rw [← Real.rpow_mul hr_pos.le]
          congr 1; ring
        calc c_dens * R ^ (-(v + d)) * (R ^ d * v_ball)
            = (c_dens * v_ball) * (R ^ (-(v + d)) * R ^ d) := by ring
          _ = C₀ * r ^ (-(v / (v + d))) := by rw [hR_comb]
      rwa [hprod_eq] at hconst_le
    have hreal_Br : C₀ * r ^ (-(v / (v + d))) ≤ (studentTMeasure d v).real B_r := by
      have htr := ENNReal.toReal_mono (measure_ne_top (studentTMeasure d v) B_r) hmeas_Br
      rwa [ENNReal.toReal_ofReal (mul_nonneg hC₀_pos.le (Real.rpow_nonneg hr_pos.le _)),
        ← measureReal_def] at htr
    exact hreal_Br.trans (measureReal_mono hBr_sub)
  obtain ⟨C, hC, hC_tail⟩ := exists_tail_lb_of_ge_threshold (studentTMeasure d v)
    le_rfl hC₀_pos (div_pos hv hvd_pos) hraw
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  simpa [neg_div] using hC_tail r hr

private lemma subgeomRateInv_studentTLyapunov_rpow
    {d : ℕ} {v C_α α t : ℝ} (hv : 0 < v) (hC : 0 < C_α)
    (hκα : v / (v + d) < α) (h2α : 2 / (v + d) < α) (ht : 0 ≤ t)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (subgeomRateInv (studentTLyapunov d v x₀ ^ α)
        (fun w : ℝ ↦ C_α * w ^ (1 - 2 / (α * (v + d)))) t) ^
        ((v / (v + d)) / (α - v / (v + d))) =
      ((2 / (α * (v + d))) * C_α * t + (1 + ‖x₀‖ ^ 2)) ^
        ((v / (α - v / (v + d))) * (α / 2)) := by
  have hvd_pos : 0 < v + d := by positivity
  have hα_pos : 0 < α := lt_trans (div_pos hv hvd_pos) hκα
  have hbase_pos : 0 < (2 / (α * (v + d))) * C_α * t + (1 + ‖x₀‖ ^ 2) := by positivity
  rw [subgeomRateInv_studentTLyapunov hv hC h2α ht x₀, ← Real.rpow_mul hbase_pos.le]
  congr 1
  have hdiff_ne : α - v / (v + d) ≠ 0 := (sub_pos.mpr hκα).ne'
  field_simp [hvd_pos.ne', hdiff_ne]

/-- **Polynomial bounded-Wasserstein lower bound for adaptive ULA from any initial state**: for
$d \ge 1$, $v > 0$, and $\alpha > \max(v / (v + d), 2 / (v + d))$, there exist $C_\alpha > 0$ and
$M > 0$ such that for every initial step size $\gamma_0 \in (0, 1)$, initial state
$x_0 \in \mathbb{R}^d$, and iteration $t \in \mathbb{N}$,
$$\inf_{Q} \mathcal{W}_{\|\cdot\| \wedge 1}(\mathcal{A}_Q^{(t)}(\gamma_0, x_0, \cdot), \pi)
  \ge \frac{M}{\left(\frac{2}{\alpha (v + d)} C_\alpha t + 1 + \|x_0\|^2\right)^{\frac{v}{\alpha -
    v / (v + d)} \frac{\alpha}{2}}}.$$ -/
theorem example_adaptive_ula_lower_bound_of_init
    {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 0 < v)
    {α : ℝ} (hα : max (v / (v + d)) (2 / (v + d)) < α) :
    ∃ C_α > 0, ∃ M > 0,
      ∀ (γ₀ : Ioo (0 : ℝ) 1) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ),
        M / ((2 / (α * (v + d))) * C_α * t + (1 + ‖x₀‖ ^ 2)) ^
            ((v / (α - v / (v + d))) * (α / 2)) ≤
          sInf ((fun Q : AdaptationPlan (Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin d)) ↦
            boundedWassersteinDist
              (adaptiveMarginal (ulaKernel d v) Q γ₀ x₀ t)
              (studentTMeasure d v)) '' univ) := by
  have : IsProbabilityMeasure (studentTMeasure d v) :=
    isProbabilityMeasure_studentTMeasure d hv
  have hvd_pos : 0 < v + d := by positivity
  let κ : ℝ := v / (v + d)
  have hκ_pos : 0 < κ := div_pos hv hvd_pos
  have hκα : κ < α := lt_of_le_of_lt (le_max_left _ _) hα
  have h2α : 2 / (v + d) < α := lt_of_le_of_lt (le_max_right _ _) hα
  obtain ⟨C_α, hCα_pos, hdrift⟩ := ula_lyapunov_drift_le hd hv h2α
  obtain ⟨C, hC_mem, htail_raw⟩ := studentTMeasure_tail_ge hd hv
  have htail : ∀ r ≥ 1, C * r ^ (-κ) ≤
      (studentTMeasure d v).real {x | r ≤ studentTLyapunov d v x} := by
    intro r hr
    simpa [κ, neg_div] using htail_raw r hr
  let β : ℝ := 1 - 2 / (α * (v + d))
  have hmul_gt : 2 < α * (v + d) := (div_lt_iff₀ hvd_pos).mp h2α
  have hβ : β ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr hmul_gt), sub_lt_self 1 (by positivity)⟩
  let φ : ℝ → ℝ := fun w ↦ C_α * w ^ β
  have hφ_conc : ConcaveOn ℝ (Ioi 0) φ := concaveOn_Ioi_const_mul_rpow hCα_pos hβ
  have hφ_pos : ∀ w > 0, 0 < φ w := fun w hw ↦ mul_pos hCα_pos (Real.rpow_pos_of_pos hw β)
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨δ, hδ, hplan⟩ := weak_coupling_tail_lb_with_target_tails
    (ulaKernel d v) (studentTMeasure d v)
    (one_le_studentTLyapunov hv.le) (lipschitzWith_log_studentTLyapunov hv.le)
    hC_mem hκ_pos hκα htail hφ_conc hφ_pos hdrift hhalf
  let M : ℝ := δ * (1 - 1 / 2) * lowerBoundConst C κ α
  have hM_pos : 0 < M :=
    mul_pos (mul_pos hδ.1 (by norm_num)) (lowerBoundConst_pos hC_mem.1 hκ_pos hκα)
  refine ⟨C_α, hCα_pos, M, hM_pos, fun γ₀ x₀ t ↦ ?_⟩
  refine le_csInf ⟨_, ⟨constAdaptationPlan γ₀, mem_univ _, rfl⟩⟩ ?_
  rintro _ ⟨Q, -, rfl⟩
  have hbw := boundedWassersteinDist_ge_mul_sInf_tail
    (adaptiveMarginal (ulaKernel d v) Q γ₀ x₀ t) (studentTMeasure d v) hδ.1.le hδ.2.le
  have htail_lb := mul_le_mul_of_nonneg_left (hplan γ₀ x₀ t Q) hδ.1.le
  have hden_eq := subgeomRateInv_studentTLyapunov_rpow hv hCα_pos hκα h2α (Nat.cast_nonneg t) x₀
  have hmul : M / ((2 / (α * (v + d))) * C_α * t + (1 + ‖x₀‖ ^ 2)) ^
        ((v / (α - v / (v + d))) * (α / 2)) =
      δ * ((1 - 1 / 2) * lowerBoundConst C κ α /
        (subgeomRateInv (studentTLyapunov d v x₀ ^ α) φ t) ^ (κ / (α - κ))) := by
    rw [← hden_eq]
    dsimp [M, κ, φ, β]
    ring
  rw [hmul]
  exact htail_lb.trans hbw

/-- **Polynomial bounded-Wasserstein lower bound for adaptive ULA initialized at $0$**: for
$d \ge 1$, $v > 0$, and $\alpha > \max(v / (v + d), 2 / (v + d))$, there exist $C_\alpha > 0$ and
$M > 0$ such that for every $\gamma_0 \in (0, 1)$ and $t \in \mathbb{N}$,
$$\inf_{Q} \mathcal{W}_{\|\cdot\| \wedge 1}(\mathcal{A}_Q^{(t)}(\gamma_0, 0, \cdot), \pi)
  \ge \frac{M}{\left(\frac{2}{\alpha (v + d)} C_\alpha t + 1\right)^{\frac{v}{\alpha -
    v / (v + d)} \frac{\alpha}{2}}}.$$ -/
theorem example_adaptive_ula_lower_bound
    {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 0 < v)
    {α : ℝ} (hα : max (v / (v + d)) (2 / (v + d)) < α) :
    ∃ C_α > 0, ∃ M > 0,
      ∀ (γ₀ : Ioo (0 : ℝ) 1) (t : ℕ),
        M / ((2 / (α * (v + d))) * C_α * t + 1) ^
            ((v / (α - v / (v + d))) * (α / 2)) ≤
          sInf ((fun Q : AdaptationPlan (Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin d)) ↦
            boundedWassersteinDist
              (adaptiveMarginal (ulaKernel d v) Q γ₀ 0 t)
              (studentTMeasure d v)) '' univ) := by
  obtain ⟨C_α, hCα_pos, M, hM_pos, hgen⟩ := example_adaptive_ula_lower_bound_of_init hd hv hα
  refine ⟨C_α, hCα_pos, M, hM_pos, fun γ₀ t ↦ ?_⟩
  simpa using hgen γ₀ 0 t

/-- **Explicit total-variation polynomial lower bound for adaptive ULA**: for $d \ge 1$, $v > 0$,
and $\alpha > \max(v / (v + d), 2 / (v + d))$, there exist $C_\alpha > 0$ and $C \in (0, 1]$ such
that for every $\gamma_0 \in (0, 1)$, $x_0 \in \mathbb{R}^d$, and $t \in \mathbb{N}$, the infimal
total variation distance over all adaptation plans is at least
`lowerBoundConst C (v / (v + d)) α / ((2 / (α * (v + d))) * C_α * t + (1 + ‖x₀‖ ^ 2)) ^
  ((v / (α - v / (v + d))) * (α / 2))`. -/
theorem example_adaptive_ula_tv_lower_bound
    {d : ℕ} (hd : 1 ≤ d) {v : ℝ} (hv : 0 < v)
    {α : ℝ} (hα : max (v / (v + d)) (2 / (v + d)) < α) :
    ∃ C_α > 0, ∃ C ∈ Ioc (0 : ℝ) 1,
      ∀ (γ₀ : Ioo (0 : ℝ) 1) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ),
        lowerBoundConst C (v / (v + d)) α /
            ((2 / (α * (v + d))) * C_α * t + (1 + ‖x₀‖ ^ 2)) ^
              ((v / (α - v / (v + d))) * (α / 2)) ≤
          sInf ((fun Q : AdaptationPlan (Ioo (0 : ℝ) 1) (EuclideanSpace ℝ (Fin d)) ↦
            probTVDist
              (adaptiveMarginal (ulaKernel d v) Q γ₀ x₀ t)
              (studentTMeasure d v)) '' univ) := by
  have : IsProbabilityMeasure (studentTMeasure d v) :=
    isProbabilityMeasure_studentTMeasure d hv
  have hvd_pos : 0 < v + d := by positivity
  let κ : ℝ := v / (v + d)
  have hκ_pos : 0 < κ := div_pos hv hvd_pos
  have hκα : κ < α := lt_of_le_of_lt (le_max_left _ _) hα
  have h2α : 2 / (v + d) < α := lt_of_le_of_lt (le_max_right _ _) hα
  obtain ⟨C_α, hCα_pos, hdrift⟩ := ula_lyapunov_drift_le hd hv h2α
  obtain ⟨C, hC_mem, htail_raw⟩ := studentTMeasure_tail_ge hd hv
  have htail : ∀ r ≥ 1, C * r ^ (-κ) ≤
      (studentTMeasure d v).real {x | r ≤ studentTLyapunov d v x} := by
    intro r hr
    simpa [κ, neg_div] using htail_raw r hr
  let β : ℝ := 1 - 2 / (α * (v + d))
  have hmul_gt : 2 < α * (v + d) := (div_lt_iff₀ hvd_pos).mp h2α
  have hβ : β ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr hmul_gt), sub_lt_self 1 (by positivity)⟩
  let φ : ℝ → ℝ := fun w ↦ C_α * w ^ β
  have hφ_conc : ConcaveOn ℝ (Ioi 0) φ := concaveOn_Ioi_const_mul_rpow hCα_pos hβ
  have hφ_pos : ∀ w > 0, 0 < φ w := fun w hw ↦ mul_pos hCα_pos (Real.rpow_pos_of_pos hw β)
  refine ⟨C_α, hCα_pos, C, hC_mem, fun γ₀ x₀ t ↦ ?_⟩
  have htv := theorem_lb_with_target_tails (ulaKernel d v) (studentTMeasure d v)
    (measurable_studentTLyapunov d v) (one_le_studentTLyapunov hv.le)
    hC_mem hκ_pos hκα htail hφ_conc hφ_pos hdrift γ₀ x₀ t
  have hden_eq := subgeomRateInv_studentTLyapunov_rpow hv hCα_pos hκα h2α (Nat.cast_nonneg t) x₀
  rwa [show (subgeomRateInv (studentTLyapunov d v x₀ ^ α) φ t) ^ (κ / (α - κ)) =
    ((2 / (α * (v + d))) * C_α * t + (1 + ‖x₀‖ ^ 2)) ^
      ((v / (α - v / (v + d))) * (α / 2)) from hden_eq] at htv

end TailAndLowerBounds

end Papers.arxiv_2411_17084
