module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phuc Hau Luu, Hanlin Yu, Bernardo
   Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami,
   "Non-geodesically-convex optimization in the Wasserstein space", arXiv:2406.00502v1,
   https://arxiv.org/abs/2406.00502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00502.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Isometry
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic

/-!
# Sampling Models: Gaussian Mixtures, Relaxed vMF Potentials, and 2D Joint DC Witness

This module formalizes the difference-of-convex (DC) target potentials for sampling on
$\mathcal{P}_2(\mathbb{R}^d)$ studied in `arXiv:2406.00502v1` — isotropic Gaussian mixtures and
distance-to-set relaxed von Mises–Fisher (vMF) distributions — together with an intended-domain 2D
joint non-vacuity witness on $\mathcal{P}_2(\mathbb{R}^2)$ simultaneously satisfying all standing
structural, smoothness, measurable-selector, Wasserstein Łojasiewicz, and semi Forward-Backward
Euler hypotheses.

## Main declarations

* `Papers.«arxiv-2406.00502».gaussianMixtureNegLog`, `Papers.«arxiv-2406.00502».gmFirstDC`,
  `Papers.«arxiv-2406.00502».gmSecondDC`, `Papers.«arxiv-2406.00502».gaussianMixtureNegLog_eq_sub`,
  `Papers.«arxiv-2406.00502».hasUniformlyBoundedHessian_gmSecondDC`: isotropic Gaussian mixture DC
  decomposition, convexity, quadratic growth, and uniform Hessian operator-norm bound.
* `Papers.«arxiv-2406.00502».distSqToSet`, `Papers.«arxiv-2406.00502».distSetSecondDC`,
  `Papers.«arxiv-2406.00502».distSqToSet_eq_sub_distSetSecondDC`: universal DC decomposition of
  squared Euclidean distance to a nonempty subset.
* `Papers.«arxiv-2406.00502».vmfPotential`, `Papers.«arxiv-2406.00502».vmfFirstDC`,
  `Papers.«arxiv-2406.00502».vmfSecondDC`, `Papers.«arxiv-2406.00502».vmfPotential_eq_sub`,
  `Papers.«arxiv-2406.00502».smul_mem_convexSubdiff_vmfSecondDC`,
  `Papers.«arxiv-2406.00502».not_contDiff_one_vmfSecondDC`: relaxed von Mises–Fisher DC
  splitting, sphere-projection subgradient formula, and non-$C^1$ singularity at the origin.
* `Papers.«arxiv-2406.00502».exists_joint_dc_optimization_witness`: concrete non-degenerate 2D DC
  optimization problem and non-constant semi Forward-Backward Euler trajectory on `WSpace 2`
  jointly verifying `MainProblemAssumptions`, `ContDiff ℝ 1`, `HasUniformlyBoundedHessian`,
  `IsMeasurableSelector`, `SatisfiesWassersteinLojasiewicz`, precompactness, and regularizer
  boundedness.

## Source correspondence

* `arXiv:2406.00502v1` (`plain.tex`, Section 3, Section 4, and Appendix C): `\label{assum_main}`,
  `\label{assump:measurable}`, `\label{assmption:HHessian}`, `\label{assump:lojaciewicz}`,
  `\label{appx:numillustration}`, `\label{eq:distosetprior}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_00502

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Gradient InnerProductSpace

/-! ### Section 1: Isotropic Gaussian mixture DC decomposition -/

/-- Negative log-unnormalized density $F(x) := -\log\left(\sum_{i=1}^K \pi_i
\exp\left(-\|x - c_i\|^2 / \sigma^2\right)\right)$ of an isotropic Gaussian mixture. -/
noncomputable def gaussianMixtureNegLog {d K : ℕ} (π : Fin K → ℝ) (c : Fin K → EucSpace d)
    (σ : ℝ) (x : EucSpace d) : ℝ :=
  -Real.log (∑ i, π i * Real.exp (-‖x - c i‖ ^ 2 / σ ^ 2))

theorem gaussianMixtureNegLog_def {d K : ℕ} (π : Fin K → ℝ) (c : Fin K → EucSpace d) (σ : ℝ) :
    gaussianMixtureNegLog π c σ =
      fun x ↦ -Real.log (∑ i, π i * Real.exp (-‖x - c i‖ ^ 2 / σ ^ 2)) := by rfl

@[simp]
theorem gaussianMixtureNegLog_apply {d K : ℕ} (π : Fin K → ℝ) (c : Fin K → EucSpace d) (σ : ℝ)
    (x : EucSpace d) :
    gaussianMixtureNegLog π c σ x =
      -Real.log (∑ i, π i * Real.exp (-‖x - c i‖ ^ 2 / σ ^ 2)) := by rfl

/-- First convex component $G(x) := \|x\|^2 / \sigma^2$ of the Gaussian mixture DC decomposition. -/
noncomputable def gmFirstDC {d : ℕ} (σ : ℝ) (x : EucSpace d) : ℝ := ‖x‖ ^ 2 / σ ^ 2

theorem gmFirstDC_def {d : ℕ} (σ : ℝ) : gmFirstDC (d := d) σ = fun x ↦ ‖x‖ ^ 2 / σ ^ 2 := by rfl

@[simp]
theorem gmFirstDC_apply {d : ℕ} (σ : ℝ) (x : EucSpace d) : gmFirstDC σ x = ‖x‖ ^ 2 / σ ^ 2 := by
  rfl

/-- Second convex log-sum-exp component $H(x) := \log\left(\sum_{i=1}^K \pi_i
\exp\left(-(\|c_i\|^2 - 2\langle x, c_i\rangle) / \sigma^2\right)\right)$. -/
noncomputable def gmSecondDC {d K : ℕ} (π : Fin K → ℝ) (c : Fin K → EucSpace d) (σ : ℝ)
    (x : EucSpace d) : ℝ :=
  Real.log (∑ i, π i * Real.exp (-(‖c i‖ ^ 2 - 2 * ⟪x, c i⟫_ℝ) / σ ^ 2))

theorem gmSecondDC_def {d K : ℕ} (π : Fin K → ℝ) (c : Fin K → EucSpace d) (σ : ℝ) :
    gmSecondDC π c σ =
      fun x ↦ Real.log (∑ i, π i * Real.exp (-(‖c i‖ ^ 2 - 2 * ⟪x, c i⟫_ℝ) / σ ^ 2)) := by rfl

@[simp]
theorem gmSecondDC_apply {d K : ℕ} (π : Fin K → ℝ) (c : Fin K → EucSpace d) (σ : ℝ)
    (x : EucSpace d) :
    gmSecondDC π c σ x =
      Real.log (∑ i, π i * Real.exp (-(‖c i‖ ^ 2 - 2 * ⟪x, c i⟫_ℝ) / σ ^ 2)) := by rfl

private lemma gmWeight_sum_pos {d K : ℕ} (hK : 0 < K) {π : Fin K → ℝ} (hπ : ∀ i, 0 < π i)
    (c : Fin K → EucSpace d) (σ : ℝ) (x : EucSpace d) :
    0 < ∑ i, π i * Real.exp (-(‖c i‖ ^ 2 - 2 * ⟪x, c i⟫_ℝ) / σ ^ 2) :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hπ i) (Real.exp_pos _)) ⟨⟨0, hK⟩, Finset.mem_univ _⟩

/-- Exact DC identity $F(x) = G(x) - H(x)$ for the Gaussian mixture negative log-density. -/
theorem gaussianMixtureNegLog_eq_sub {d K : ℕ} (hK : 0 < K) {π : Fin K → ℝ}
    (hπ : ∀ i, 0 < π i) (c : Fin K → EucSpace d) (σ : ℝ) (x : EucSpace d) :
    gaussianMixtureNegLog π c σ x = gmFirstDC σ x - gmSecondDC π c σ x := by
  have hS := gmWeight_sum_pos hK hπ c σ x
  have hterm (i : Fin K) : π i * Real.exp (-‖x - c i‖ ^ 2 / σ ^ 2) =
      Real.exp (-‖x‖ ^ 2 / σ ^ 2) * (π i * Real.exp (-(‖c i‖ ^ 2 - 2 * ⟪x, c i⟫_ℝ) / σ ^ 2)) := by
    rw [show -‖x - c i‖ ^ 2 / σ ^ 2 =
        -‖x‖ ^ 2 / σ ^ 2 + -(‖c i‖ ^ 2 - 2 * ⟪x, c i⟫_ℝ) / σ ^ 2 by
      rw [norm_sub_sq_real]; ring, Real.exp_add]
    ring
  rw [gaussianMixtureNegLog_apply, gmFirstDC_apply, gmSecondDC_apply]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Real.log_mul (Real.exp_ne_zero _) hS.ne', Real.log_exp]; ring

private lemma convexOn_norm_sq {d : ℕ} : ConvexOn ℝ Set.univ (fun x : EucSpace d ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    subst hb_eq; ring
  simp only [smul_eq_mul]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)]

/-- Convexity of the quadratic component `gmFirstDC σ` on $\mathbb{R}^d$. -/
theorem convexOn_gmFirstDC {d : ℕ} (σ : ℝ) : ConvexOn ℝ Set.univ (gmFirstDC (d := d) σ) := by
  simpa [gmFirstDC_def, div_eq_inv_mul, smul_eq_mul] using
    (convexOn_norm_sq (d := d)).smul (inv_nonneg.2 (sq_nonneg σ))

/-- Quadratic growth of `gmFirstDC σ` for $\sigma > 0$. -/
theorem hasQuadraticGrowth_gmFirstDC {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    HasQuadraticGrowth (gmFirstDC (d := d) σ) := by
  rw [hasQuadraticGrowth_iff]
  refine ⟨(σ ^ 2)⁻¹, by positivity, fun x ↦ ?_⟩
  rw [gmFirstDC_apply, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)), div_eq_inv_mul]
  nlinarith [inv_nonneg.2 (sq_nonneg σ), sq_nonneg ‖x‖]

/-- Convexity of the log-sum-exp component `gmSecondDC π c σ` on $\mathbb{R}^d$ via Hölder's
inequality on `Fin K`. -/
theorem convexOn_gmSecondDC {d K : ℕ} (hK : 0 < K) {π : Fin K → ℝ} (hπ : ∀ i, 0 < π i)
    (c : Fin K → EucSpace d) (σ : ℝ) : ConvexOn ℝ Set.univ (gmSecondDC π c σ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · obtain rfl : b = 1 := by linarith
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · obtain rfl : a = 1 := by linarith
    simp
  set u : Fin K → EucSpace d → ℝ :=
    fun i z ↦ Real.log (π i) - (‖c i‖ ^ 2 - 2 * ⟪z, c i⟫_ℝ) / σ ^ 2
  have hexp_u (i : Fin K) (z : EucSpace d) :
      π i * Real.exp (-(‖c i‖ ^ 2 - 2 * ⟪z, c i⟫_ℝ) / σ ^ 2) = Real.exp (u i z) := by
    simp only [u, sub_eq_add_neg, ← neg_div, Real.exp_add, Real.exp_log (hπ i)]
  have haff (i : Fin K) : u i (a • x + b • y) = a * u i x + b * u i y := by
    simp only [u, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    linear_combination -(Real.log (π i) - ‖c i‖ ^ 2 / σ ^ 2) * hab
  have hpq : Real.HolderConjugate (1 / a) (1 / b) :=
    Real.holderConjugate_iff.2 ⟨one_lt_one_div ha_pos (by linarith), by simp [hab]⟩
  have hholder := Real.inner_le_Lp_mul_Lq Finset.univ
    (fun i ↦ Real.exp (a * u i x)) (fun i ↦ Real.exp (b * u i y)) hpq
  have hlhs : ∑ i, Real.exp (a * u i x) * Real.exp (b * u i y) =
      ∑ i, Real.exp (u i (a • x + b • y)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← Real.exp_add, ← haff i]
  have hrhs1 : ∑ i, |Real.exp (a * u i x)| ^ (1 / a) = ∑ i, Real.exp (u i x) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1; field_simp [ha_pos.ne']
  have hrhs2 : ∑ i, |Real.exp (b * u i y)| ^ (1 / b) = ∑ i, Real.exp (u i y) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul]; congr 1; field_simp [hb_pos.ne']
  simp only [one_div_one_div] at hholder
  rw [hlhs, hrhs1, hrhs2] at hholder
  have hpos (z : EucSpace d) : 0 < ∑ i, Real.exp (u i z) := by
    simp_rw [← hexp_u]; exact gmWeight_sum_pos hK hπ c σ z
  have hlog := Real.log_le_log (hpos (a • x + b • y)) hholder
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpos x) a).ne' (Real.rpow_pos_of_pos (hpos y) b).ne',
    Real.log_rpow (hpos x), Real.log_rpow (hpos y)] at hlog
  simpa only [gmSecondDC_apply, hexp_u, smul_eq_mul] using hlog

/-- Quadratic growth of `gmSecondDC π c σ` for $\sigma > 0$. -/
theorem hasQuadraticGrowth_gmSecondDC {d K : ℕ} (hK : 0 < K) {π : Fin K → ℝ}
    (hπ : ∀ i, 0 < π i) (c : Fin K → EucSpace d) {σ : ℝ} (hσ : 0 < σ) :
    HasQuadraticGrowth (gmSecondDC π c σ) := by
  rw [hasQuadraticGrowth_iff]
  set C := Real.log K +
    ∑ i : Fin K, (|Real.log (π i)| + ‖c i‖ ^ 2 / σ ^ 2 + 2 * ‖c i‖ / σ ^ 2) + 1
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK)
  have hsum_nn : 0 ≤ ∑ i : Fin K, (|Real.log (π i)| + ‖c i‖ ^ 2 / σ ^ 2 + 2 * ‖c i‖ / σ ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C, by positivity, fun x ↦ ?_⟩
  set u : Fin K → ℝ := fun i ↦ Real.log (π i) - (‖c i‖ ^ 2 - 2 * ⟪x, c i⟫_ℝ) / σ ^ 2
  have hexp_u (i : Fin K) :
      π i * Real.exp (-(‖c i‖ ^ 2 - 2 * ⟪x, c i⟫_ℝ) / σ ^ 2) = Real.exp (u i) := by
    simp only [u, sub_eq_add_neg, ← neg_div, Real.exp_add, Real.exp_log (hπ i)]
  set U := ∑ j : Fin K, |u j|
  have hui_le (i : Fin K) : |u i| ≤ U :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j)) (Finset.mem_univ i)
  have hlower : -(Real.log K + U) ≤ gmSecondDC π c σ x := by
    let i₀ : Fin K := ⟨0, hK⟩
    have hlog := Real.log_le_log (Real.exp_pos (u i₀))
      (Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (u j)).le) (Finset.mem_univ i₀))
    rw [Real.log_exp] at hlog
    simp only [gmSecondDC_apply, hexp_u]
    linarith [neg_abs_le (u i₀), hui_le i₀, hlogK]
  have hupper : gmSecondDC π c σ x ≤ Real.log K + U := by
    have hsum_pos : 0 < ∑ i, Real.exp (u i) := by
      simp_rw [← hexp_u]; exact gmWeight_sum_pos hK hπ c σ x
    have hsum_le : ∑ i : Fin K, Real.exp (u i) ≤ K * Real.exp U :=
      (Finset.sum_le_sum fun i _ ↦
        Real.exp_le_exp.2 ((le_abs_self (u i)).trans (hui_le i))).trans_eq (by simp)
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
    have hlog := Real.log_le_log hsum_pos hsum_le
    rw [Real.log_mul hK_pos.ne' (Real.exp_ne_zero U), Real.log_exp] at hlog
    simpa only [gmSecondDC_apply, hexp_u] using hlog
  have hU_le : U ≤ (∑ i : Fin K,
      (|Real.log (π i)| + ‖c i‖ ^ 2 / σ ^ 2 + 2 * ‖c i‖ / σ ^ 2)) * (‖x‖ ^ 2 + 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hx1 : ‖x‖ ≤ ‖x‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
    have hcs : |2 * ⟪x, c i⟫_ℝ / σ ^ 2| ≤ (2 * ‖c i‖ / σ ^ 2) * ‖x‖ := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hσ), abs_mul, abs_of_pos zero_lt_two]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (abs_real_inner_le_norm x (c i)) zero_le_two) (sq_nonneg σ)).trans_eq (by ring)
    have h1 := abs_add_le (Real.log (π i) + -(‖c i‖ ^ 2 / σ ^ 2)) (2 * ⟪x, c i⟫_ℝ / σ ^ 2)
    rw [show Real.log (π i) + -(‖c i‖ ^ 2 / σ ^ 2) + 2 * ⟪x, c i⟫_ℝ / σ ^ 2 = u i by
      simp [u]; ring] at h1
    have h2 : |Real.log (π i) + -(‖c i‖ ^ 2 / σ ^ 2)| ≤ |Real.log (π i)| + ‖c i‖ ^ 2 / σ ^ 2 :=
      (abs_add_le _ _).trans_eq (by
        rw [abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg ‖c i‖) (sq_nonneg σ))])
    nlinarith [abs_nonneg (Real.log (π i)), div_nonneg (sq_nonneg ‖c i‖) (sq_nonneg σ),
      sq_nonneg ‖x‖, mul_le_mul_of_nonneg_left hx1 (by positivity : 0 ≤ 2 * ‖c i‖ / σ ^ 2)]
  nlinarith [abs_le.2 ⟨hlower, hupper⟩, sq_nonneg ‖x‖, hlogK]

/-- Twice continuous differentiability and explicit uniform Hessian operator-norm bound
$\|D(\nabla H)(x)\| \le \frac{8}{\sigma^4}\sum_{i=1}^K \|c_i\|^2$ for `gmSecondDC π c σ`. -/
theorem hasUniformlyBoundedHessian_gmSecondDC {d K : ℕ} (hK : 0 < K) {π : Fin K → ℝ}
    (hπ : ∀ i, 0 < π i) (c : Fin K → EucSpace d) {σ : ℝ} (hσ : 0 < σ) :
    HasUniformlyBoundedHessian (gmSecondDC π c σ) ((8 / σ ^ 4) * ∑ i, ‖c i‖ ^ 2) := by
  rw [hasUniformlyBoundedHessian_iff]
  set a : Fin K → EucSpace d → ℝ := fun i x ↦ -(‖c i‖ ^ 2 - 2 * ⟪x, c i⟫_ℝ) / σ ^ 2
  set w : Fin K → EucSpace d → ℝ := fun i x ↦ π i * Real.exp (a i x)
  set S : EucSpace d → ℝ := fun x ↦ ∑ i, w i x
  set M : EucSpace d → EucSpace d := fun x ↦ ∑ i, w i x • c i
  have ha_cd (i : Fin K) : ContDiff ℝ 2 (a i) := by
    have heq : a i = fun x ↦ -(‖c i‖ ^ 2 - 2 * toDual ℝ (EucSpace d) (c i) x) / σ ^ 2 := by
      ext x; simp [a, toDual_apply_apply, real_inner_comm]
    rw [heq]
    exact ((contDiff_const.sub (((toDual ℝ (EucSpace d) (c i)).contDiff).const_smul
      (2 : ℝ))).neg).div_const (σ ^ 2)
  have hS_cd : ContDiff ℝ 2 S :=
    ContDiff.sum fun i _ ↦ contDiff_const.mul (Real.contDiff_exp.comp (ha_cd i))
  have hS_pos (x : EucSpace d) : 0 < S x := gmWeight_sum_pos hK hπ c σ x
  have ha_fd (i : Fin K) (x : EucSpace d) :
      HasFDerivAt (a i) ((2 / σ ^ 2) • toDual ℝ (EucSpace d) (c i)) x :=
    ((((toDual ℝ (EucSpace d) (c i)).hasFDerivAt (x := x)).const_smul (2 / σ ^ 2)).const_add
      (-(‖c i‖ ^ 2 / σ ^ 2))).congr_of_eventuallyEq (.of_forall fun z ↦ by
        simp only [a, Pi.smul_apply, toDual_apply_apply, real_inner_comm, smul_eq_mul]; ring)
  have hw_fd (i : Fin K) (x : EucSpace d) :
      HasFDerivAt (w i) ((w i x * (2 / σ ^ 2)) • toDual ℝ (EucSpace d) (c i)) x := by
    convert ((ha_fd i x).exp).const_mul (π i) using 1
    ext v; simp only [w, smul_apply, smul_eq_mul]; ring
  have hS_fd (x : EucSpace d) :
      HasFDerivAt S (∑ i, (w i x * (2 / σ ^ 2)) • toDual ℝ (EucSpace d) (c i)) x := by
    have heq : S = ∑ i : Fin K, w i := by ext y; simp [S]
    exact heq ▸ HasFDerivAt.sum fun i _ ↦ hw_fd i x
  have hgrad_eq : gradient (gmSecondDC π c σ) = fun x ↦ (2 / σ ^ 2) • ((S x)⁻¹ • M x) := by
    ext x : 1
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlog : HasFDerivAt (gmSecondDC π c σ)
        ((S x)⁻¹ • ∑ i, (w i x * (2 / σ ^ 2)) • toDual ℝ (EucSpace d) (c i)) x :=
      (hS_fd x).log (hS_pos x).ne'
    convert hlog using 1
    simp only [M, map_smul, map_sum, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring
  refine ⟨hS_cd.log fun x ↦ (hS_pos x).ne', by positivity, fun x ↦ ?_⟩
  set dS := ∑ j, (w j x * (2 / σ ^ 2)) • toDual ℝ (EucSpace d) (c j)
  set dM := ∑ i, ((w i x * (2 / σ ^ 2)) • toDual ℝ (EucSpace d) (c i)).smulRight (c i)
  have hM_fd : HasFDerivAt M dM x := by
    have heq : M = ∑ i : Fin K, fun y ↦ w i y • c i := by ext y; simp [M]
    exact heq ▸ HasFDerivAt.sum fun i _ ↦ (hw_fd i x).smul_const (c i)
  have hSinv_fd : HasFDerivAt (fun y ↦ (S y)⁻¹) ((-(S x ^ 2)⁻¹) • dS) x :=
    (hasDerivAt_inv (hS_pos x).ne').comp_hasFDerivAt x (hS_fd x)
  have hgrad_fd : HasFDerivAt (gradient (gmSecondDC π c σ))
      ((2 / σ ^ 2) • ((S x)⁻¹ • dM + ((-(S x ^ 2)⁻¹) • dS).smulRight (M x))) x := by
    rw [hgrad_eq]; exact (hSinv_fd.smul hM_fd).const_smul (2 / σ ^ 2)
  rw [hgrad_fd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set B := ∑ k : Fin K, ‖c k‖ ^ 2
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw_nn (i : Fin K) : 0 ≤ w i x := mul_nonneg (hπ i).le (Real.exp_pos _).le
  have hci_sq_le (i : Fin K) : ‖c i‖ ^ 2 ≤ B :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖c k‖) (Finset.mem_univ i)
  have hci_le (i : Fin K) : ‖c i‖ ≤ Real.sqrt B := Real.le_sqrt_of_sq_le (hci_sq_le i)
  have hsum_c : ∑ i, w i x * ‖c i‖ ≤ S x * Real.sqrt B :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hci_le i) (hw_nn i)).trans_eq
      (Finset.sum_mul _ _ _).symm
  have hdM_le : ‖(S x)⁻¹ • dM v‖ ≤ (2 / σ ^ 2) * B * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hS_pos x))]
    have hdv : ‖dM v‖ ≤ (2 / σ ^ 2) * (S x * B) * ‖v‖ := by
      have hdM_eq : dM v = ∑ i, (w i x * (2 / σ ^ 2) * ⟪c i, v⟫_ℝ) • c i := by
        simp [dM, ContinuousLinearMap.smulRight_apply, toDual_apply_apply, smul_eq_mul]
      have h1 : ‖dM v‖ ≤ ∑ i, w i x * (2 / σ ^ 2) * (‖c i‖ * ‖v‖) * ‖c i‖ := by
        rw [hdM_eq]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        have hw2_nn : 0 ≤ w i x * (2 / σ ^ 2) := mul_nonneg (hw_nn i) (by positivity)
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hw2_nn]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (c i) v) hw2_nn) (norm_nonneg (c i))
      have hsum_eq : ∑ i, w i x * (2 / σ ^ 2) * (‖c i‖ * ‖v‖) * ‖c i‖ =
          (2 / σ ^ 2) * (∑ i, w i x * ‖c i‖ ^ 2) * ‖v‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hs : ∑ i, w i x * ‖c i‖ ^ 2 ≤ S x * B :=
        (Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hci_sq_le i) (hw_nn i)).trans_eq (Finset.sum_mul _ _ _).symm
      exact h1.trans (hsum_eq ▸ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by positivity)) (norm_nonneg v))
    exact (mul_le_mul_of_nonneg_left hdv (inv_nonneg.2 (hS_pos x).le)).trans_eq
      (by field_simp [(hS_pos x).ne'])
  have hdS_M_le : ‖((-(S x ^ 2)⁻¹) • dS).smulRight (M x) v‖ ≤ (2 / σ ^ 2) * B * ‖v‖ := by
    have hdS_abs : |dS v| ≤ (2 / σ ^ 2) * (S x * Real.sqrt B) * ‖v‖ := by
      have hdS_eq : dS v = ∑ j, w j x * (2 / σ ^ 2) * ⟪c j, v⟫_ℝ := by
        simp [dS, toDual_apply_apply, smul_eq_mul]
      have h1 : |dS v| ≤ ∑ j, w j x * (2 / σ ^ 2) * (‖c j‖ * ‖v‖) := by
        rw [hdS_eq]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        have hw2_nn : 0 ≤ w j x * (2 / σ ^ 2) := mul_nonneg (hw_nn j) (by positivity)
        rw [abs_mul, abs_of_nonneg hw2_nn]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (c j) v) hw2_nn
      have hsum_eq : ∑ j, w j x * (2 / σ ^ 2) * (‖c j‖ * ‖v‖) =
          (2 / σ ^ 2) * (∑ j, w j x * ‖c j‖) * ‖v‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact h1.trans (hsum_eq ▸ mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_c (by positivity)) (norm_nonneg v))
    have hM_norm : ‖M x‖ ≤ S x * Real.sqrt B :=
      (norm_sum_le _ _).trans <| (le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_nn i)])).trans hsum_c
    have hSB_nn : 0 ≤ (S x ^ 2)⁻¹ * ((2 / σ ^ 2) * (S x * Real.sqrt B) * ‖v‖) :=
      mul_nonneg (inv_nonneg.2 (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (hS_pos x).le (Real.sqrt_nonneg B))) (norm_nonneg v))
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (inv_pos.2 (sq_pos_of_pos (hS_pos x)))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hdS_abs (by positivity)) hM_norm
      (norm_nonneg _) hSB_nn).trans_eq (by
        field_simp [(hS_pos x).ne']; rw [Real.sq_sqrt hB_nn]; ring)
  simp only [smul_apply, add_apply, norm_smul,
    Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_two (sq_pos_of_pos hσ))]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hdM_le hdS_M_le))
    (by positivity)).trans_eq (by ring)

/-! ### Section 2: Distance-to-set and relaxed von Mises–Fisher DC decompositions -/

/-- Squared Euclidean distance $\mathrm{dist}(\theta, \Theta)^2$ to
$\Theta \subseteq \mathbb{R}^d$. -/
noncomputable def distSqToSet {d : ℕ} (Θ : Set (EucSpace d)) (θ : EucSpace d) : ℝ :=
  Metric.infDist θ Θ ^ 2

theorem distSqToSet_def {d : ℕ} (Θ : Set (EucSpace d)) :
    distSqToSet Θ = fun θ ↦ Metric.infDist θ Θ ^ 2 := by rfl

@[simp]
theorem distSqToSet_apply {d : ℕ} (Θ : Set (EucSpace d)) (θ : EucSpace d) :
    distSqToSet Θ θ = Metric.infDist θ Θ ^ 2 := by rfl

/-- Second convex component $\sup_{x \in \Theta} (-\|x\|^2 + 2\langle x, \theta\rangle)$ of the
squared distance-to-set DC decomposition. -/
noncomputable def distSetSecondDC {d : ℕ} (Θ : Set (EucSpace d)) (θ : EucSpace d) : ℝ :=
  sSup ((fun x : EucSpace d ↦ -‖x‖ ^ 2 + 2 * ⟪x, θ⟫_ℝ) '' Θ)

theorem distSetSecondDC_def {d : ℕ} (Θ : Set (EucSpace d)) :
    distSetSecondDC Θ = fun θ ↦ sSup ((fun x : EucSpace d ↦ -‖x‖ ^ 2 + 2 * ⟪x, θ⟫_ℝ) '' Θ) := by
  rfl

@[simp]
theorem distSetSecondDC_apply {d : ℕ} (Θ : Set (EucSpace d)) (θ : EucSpace d) :
    distSetSecondDC Θ θ = sSup ((fun x : EucSpace d ↦ -‖x‖ ^ 2 + 2 * ⟪x, θ⟫_ℝ) '' Θ) := by rfl

private lemma bddAbove_distSet_image {d : ℕ} (Θ : Set (EucSpace d)) (θ : EucSpace d) :
    BddAbove ((fun x : EucSpace d ↦ -‖x‖ ^ 2 + 2 * ⟪x, θ⟫_ℝ) '' Θ) := by
  refine ⟨‖θ‖ ^ 2, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  have hsq : 0 ≤ ‖θ - x‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, real_inner_comm] at hsq; linarith

/-- Universal DC decomposition $\mathrm{dist}(\theta, \Theta)^2 = \|\theta\|^2 -
\sup_{x \in \Theta} (-\|x\|^2 + 2\langle x, \theta\rangle)$ for any nonempty $\Theta$. -/
theorem distSqToSet_eq_sub_distSetSecondDC {d : ℕ} {Θ : Set (EucSpace d)} (hΘ : Θ.Nonempty)
    (θ : EucSpace d) : distSqToSet Θ θ = ‖θ‖ ^ 2 - distSetSecondDC Θ θ := by
  rw [distSqToSet_apply, distSetSecondDC_apply]
  set S := sSup ((fun x : EucSpace d ↦ -‖x‖ ^ 2 + 2 * ⟪x, θ⟫_ℝ) '' Θ)
  have hle1 : S ≤ ‖θ‖ ^ 2 - Metric.infDist θ Θ ^ 2 := by
    refine csSup_le (hΘ.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hdist : Metric.infDist θ Θ ≤ ‖θ - x‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hx
    have hsq := pow_le_pow_left₀ Metric.infDist_nonneg hdist 2
    rw [norm_sub_sq_real, real_inner_comm] at hsq; linarith
  have hle2 : ‖θ‖ ^ 2 - S ≤ Metric.infDist θ Θ ^ 2 := by
    rcases le_or_gt (‖θ‖ ^ 2 - S) 0 with hneg | hpos
    · exact hneg.trans (sq_nonneg _)
    · have hinf : Real.sqrt (‖θ‖ ^ 2 - S) ≤ Metric.infDist θ Θ :=
        (Metric.le_infDist hΘ).2 fun x hx ↦ by
          rw [dist_eq_norm]
          have hx_le := le_csSup (bddAbove_distSet_image Θ θ) ⟨x, hx, rfl⟩
          exact Real.sqrt_le_iff.2 ⟨norm_nonneg _,
            by rw [norm_sub_sq_real, real_inner_comm]; linarith⟩
      simpa [Real.sq_sqrt hpos.le] using pow_le_pow_left₀ (Real.sqrt_nonneg _) hinf 2
  linarith

/-- Convexity of `distSetSecondDC Θ` on $\mathbb{R}^d$ for any nonempty set $\Theta$. -/
theorem convexOn_distSetSecondDC {d : ℕ} {Θ : Set (EucSpace d)} (hΘ : Θ.Nonempty) :
    ConvexOn ℝ Set.univ (distSetSecondDC Θ) := by
  refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b ha hb hab ↦ csSup_le (hΘ.image _) ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only [smul_eq_mul]
  have haff : -‖x‖ ^ 2 + 2 * ⟪x, a • θ₁ + b • θ₂⟫_ℝ =
      a * (-‖x‖ ^ 2 + 2 * ⟪x, θ₁⟫_ℝ) + b * (-‖x‖ ^ 2 + 2 * ⟪x, θ₂⟫_ℝ) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    linear_combination ‖x‖ ^ 2 * hab
  rw [haff]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_csSup (bddAbove_distSet_image Θ θ₁) ⟨x, hx, rfl⟩)
    ha) (mul_le_mul_of_nonneg_left (le_csSup (bddAbove_distSet_image Θ θ₂) ⟨x, hx, rfl⟩) hb)

/-- Quadratic growth of `distSetSecondDC Θ` on $\mathbb{R}^d$ for any nonempty set $\Theta$. -/
theorem hasQuadraticGrowth_distSetSecondDC {d : ℕ} {Θ : Set (EucSpace d)} (hΘ : Θ.Nonempty) :
    HasQuadraticGrowth (distSetSecondDC Θ) := by
  rw [hasQuadraticGrowth_iff]
  obtain ⟨x₀, hx₀⟩ := hΘ
  refine ⟨‖x₀‖ ^ 2 + 2 * ‖x₀‖ + 1, by positivity, fun θ ↦ ?_⟩
  have hne : Θ.Nonempty := ⟨x₀, hx₀⟩
  have hup : distSetSecondDC Θ θ ≤ ‖θ‖ ^ 2 := csSup_le (hne.image _) (by
    rintro _ ⟨x, _, rfl⟩
    have hsq := sq_nonneg ‖θ - x‖; rw [norm_sub_sq_real, real_inner_comm] at hsq; linarith)
  have hmem : -‖x₀‖ ^ 2 + 2 * ⟪x₀, θ⟫_ℝ ≤ distSetSecondDC Θ θ :=
    le_csSup (bddAbove_distSet_image Θ θ) ⟨x₀, hx₀, rfl⟩
  exact abs_le.2 ⟨by
    nlinarith [(abs_le.1 (abs_real_inner_le_norm x₀ θ)).1, sq_nonneg (‖θ‖ - 1), norm_nonneg θ,
      norm_nonneg x₀, sq_nonneg ‖x₀‖, sq_nonneg ‖θ‖],
    by nlinarith [norm_nonneg x₀, sq_nonneg ‖x₀‖, sq_nonneg ‖θ‖]⟩

/-- Relaxed von Mises–Fisher negative log-density potential
$F(\theta) := \frac{\kappa}{2}\|\theta - m\|^2 + \frac{\rho}{2}\,\mathrm{dist}(\theta, S)^2$. -/
noncomputable def vmfPotential {d : ℕ} (κ ρ : ℝ) (m : EucSpace d) (θ : EucSpace d) : ℝ :=
  κ * ‖θ - m‖ ^ 2 / 2 + (ρ / 2) * distSqToSet (Metric.sphere 0 1) θ

theorem vmfPotential_def {d : ℕ} (κ ρ : ℝ) (m : EucSpace d) :
    vmfPotential κ ρ m =
      fun θ ↦ κ * ‖θ - m‖ ^ 2 / 2 + (ρ / 2) * distSqToSet (Metric.sphere 0 1) θ := by rfl

@[simp]
theorem vmfPotential_apply {d : ℕ} (κ ρ : ℝ) (m : EucSpace d) (θ : EucSpace d) :
    vmfPotential κ ρ m θ =
      κ * ‖θ - m‖ ^ 2 / 2 + (ρ / 2) * distSqToSet (Metric.sphere 0 1) θ := by rfl

/-- First convex component $G(\theta) := \frac{\kappa}{2}\|\theta - m\|^2 +
\frac{\rho}{2}\|\theta\|^2$ of the relaxed von Mises–Fisher DC decomposition. -/
noncomputable def vmfFirstDC {d : ℕ} (κ ρ : ℝ) (m : EucSpace d) (θ : EucSpace d) : ℝ :=
  κ * ‖θ - m‖ ^ 2 / 2 + (ρ / 2) * ‖θ‖ ^ 2

theorem vmfFirstDC_def {d : ℕ} (κ ρ : ℝ) (m : EucSpace d) :
    vmfFirstDC κ ρ m = fun θ ↦ κ * ‖θ - m‖ ^ 2 / 2 + (ρ / 2) * ‖θ‖ ^ 2 := by rfl

@[simp]
theorem vmfFirstDC_apply {d : ℕ} (κ ρ : ℝ) (m : EucSpace d) (θ : EucSpace d) :
    vmfFirstDC κ ρ m θ = κ * ‖θ - m‖ ^ 2 / 2 + (ρ / 2) * ‖θ‖ ^ 2 := by rfl

/-- Second convex component $H(\theta) := \frac{\rho}{2}\sup_{x \in \mathbb{S}^{d-1}}
(-\|x\|^2 + 2\langle x, \theta\rangle)$ of the relaxed von Mises–Fisher DC decomposition. -/
noncomputable def vmfSecondDC {d : ℕ} (ρ : ℝ) (θ : EucSpace d) : ℝ :=
  (ρ / 2) * distSetSecondDC (Metric.sphere (0 : EucSpace d) 1) θ

theorem vmfSecondDC_def {d : ℕ} (ρ : ℝ) :
    vmfSecondDC (d := d) ρ =
      fun θ ↦ (ρ / 2) * distSetSecondDC (Metric.sphere (0 : EucSpace d) 1) θ := by rfl

@[simp]
theorem vmfSecondDC_apply {d : ℕ} (ρ : ℝ) (θ : EucSpace d) :
    vmfSecondDC ρ θ = (ρ / 2) * distSetSecondDC (Metric.sphere (0 : EucSpace d) 1) θ := by rfl

private lemma unitSphere_nonempty {d : ℕ} (hd : 0 < d) :
    (Metric.sphere (0 : EucSpace d) 1).Nonempty :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩

/-- Exact DC decomposition $F(\theta) = G(\theta) - H(\theta)$ of `vmfPotential` for $d > 0$. -/
theorem vmfPotential_eq_sub {d : ℕ} (hd : 0 < d) (κ ρ : ℝ) (m θ : EucSpace d) :
    vmfPotential κ ρ m θ = vmfFirstDC κ ρ m θ - vmfSecondDC ρ θ := by
  rw [vmfPotential_apply, vmfFirstDC_apply, vmfSecondDC_apply,
    distSqToSet_eq_sub_distSetSecondDC (unitSphere_nonempty hd) θ]; ring

/-- Convexity of `vmfFirstDC κ ρ m` on $\mathbb{R}^d$ for $\kappa > 0$ and $\rho > 0$. -/
theorem convexOn_vmfFirstDC {d : ℕ} {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (m : EucSpace d) :
    ConvexOn ℝ Set.univ (vmfFirstDC κ ρ m) := by
  have hshift : ConvexOn ℝ Set.univ (fun θ : EucSpace d ↦ ‖θ - m‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have heq : a • x + b • y - m = a • (x - m) + b • (y - m) := by
      have hb_eq : b = 1 - a := by linarith
      subst hb_eq; simp only [smul_sub, sub_smul, one_smul]; abel
    simpa [heq] using
      (convexOn_norm_sq (d := d)).2 (mem_univ (x - m)) (mem_univ (y - m)) ha hb hab
  convert (hshift.smul (c := κ / 2) (by positivity)).add
    ((convexOn_norm_sq (d := d)).smul (c := ρ / 2) (by positivity)) using 1
  ext θ; simp only [vmfFirstDC_apply, Pi.add_apply, smul_eq_mul]; ring

/-- Quadratic growth of `vmfFirstDC κ ρ m` on $\mathbb{R}^d$ for $\kappa > 0$ and $\rho > 0$. -/
theorem hasQuadraticGrowth_vmfFirstDC {d : ℕ} {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (m : EucSpace d) : HasQuadraticGrowth (vmfFirstDC κ ρ m) := by
  rw [hasQuadraticGrowth_iff]
  refine ⟨κ * (‖m‖ ^ 2 + 1) + ρ, by positivity, fun θ ↦ ?_⟩
  have hsub : ‖θ - m‖ ^ 2 ≤ 2 * ‖θ‖ ^ 2 + 2 * ‖m‖ ^ 2 := by
    have := norm_sub_le θ m
    nlinarith [norm_nonneg (θ - m), sq_nonneg (‖θ‖ - ‖m‖)]
  have hκ_sub := mul_le_mul_of_nonneg_left hsub hκ.le
  rw [abs_of_nonneg (by rw [vmfFirstDC_apply]; positivity), vmfFirstDC_apply]
  linarith [mul_nonneg hκ.le (mul_nonneg (sq_nonneg ‖m‖) (sq_nonneg ‖θ‖)),
    mul_nonneg hρ.le (sq_nonneg ‖θ‖), mul_nonneg hκ.le (sq_nonneg ‖m‖),
    mul_nonneg hκ.le (sq_nonneg ‖θ‖)]

/-- Convexity of `vmfSecondDC ρ` on $\mathbb{R}^d$ for $d > 0$ and $\rho > 0$. -/
theorem convexOn_vmfSecondDC {d : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    ConvexOn ℝ Set.univ (vmfSecondDC (d := d) ρ) :=
  (convexOn_distSetSecondDC (unitSphere_nonempty hd)).smul (by positivity)

/-- Quadratic growth of `vmfSecondDC ρ` on $\mathbb{R}^d$ for $d > 0$ and $\rho > 0$. -/
theorem hasQuadraticGrowth_vmfSecondDC {d : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    HasQuadraticGrowth (vmfSecondDC (d := d) ρ) := by
  rw [hasQuadraticGrowth_iff]
  obtain ⟨a, ha, hqg⟩ := hasQuadraticGrowth_iff.1
    (hasQuadraticGrowth_distSetSecondDC (unitSphere_nonempty hd))
  refine ⟨(ρ / 2) * a, by positivity, fun θ ↦ ?_⟩
  rw [vmfSecondDC_apply, abs_mul, abs_of_pos (by positivity)]
  nlinarith [hqg θ, sq_nonneg ‖θ‖]

/-- Euclidean subgradient formula $\rho\,p \in \partial H(\theta)$ for `vmfSecondDC ρ` at any
nearest point $p \in \mathbb{S}^{d-1}$ realizing $\|\theta - p\| =
\mathrm{dist}(\theta, \mathbb{S}^{d-1})$. -/
theorem smul_mem_convexSubdiff_vmfSecondDC {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {θ p : EucSpace d}
    (hp : p ∈ Metric.sphere (0 : EucSpace d) 1)
    (hp_min : ‖θ - p‖ = Metric.infDist θ (Metric.sphere 0 1)) :
    ρ • p ∈ convexSubdiff (vmfSecondDC ρ) θ := by
  rw [mem_convexSubdiff_iff]
  intro η
  have h1 := distSqToSet_eq_sub_distSetSecondDC ⟨p, hp⟩ θ
  rw [distSqToSet_apply, ← hp_min, norm_sub_sq_real, real_inner_comm] at h1
  have hη_ge : -‖p‖ ^ 2 + 2 * ⟪p, η⟫_ℝ ≤ distSetSecondDC (Metric.sphere 0 1) η :=
    le_csSup (bddAbove_distSet_image _ η) ⟨p, hp, rfl⟩
  rw [vmfSecondDC_apply, vmfSecondDC_apply, inner_smul_left, RCLike.conj_to_real,
    inner_sub_right p η θ]
  nlinarith

/-- Non-continuous-differentiability of `vmfSecondDC ρ` on $\mathbb{R}^d$ for $d > 0$ and
$\rho > 0$, witnessed at $\theta = 0$ via antipodal sphere projections. -/
theorem not_contDiff_one_vmfSecondDC {d : ℕ} (hd : 0 < d) {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ ContDiff ℝ 1 (vmfSecondDC (d := d) ρ) := by
  intro hcd
  have hdiff : DifferentiableAt ℝ (vmfSecondDC (d := d) ρ) 0 := (hcd.differentiable one_ne_zero) 0
  let e : EucSpace d := EuclideanSpace.single ⟨0, hd⟩ 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he_mem : e ∈ Metric.sphere (0 : EucSpace d) 1 := by simp [he_norm]
  have hne_mem : -e ∈ Metric.sphere (0 : EucSpace d) 1 := by simp [he_norm]
  have hinf0 : Metric.infDist (0 : EucSpace d) (Metric.sphere 0 1) = 1 :=
    le_antisymm
      (by simpa [dist_zero_left, he_norm] using
        Metric.infDist_le_dist_of_mem (x := (0 : EucSpace d)) he_mem)
      ((Metric.le_infDist ⟨e, he_mem⟩).2 fun y hy ↦ by
        simpa [Metric.mem_sphere, dist_zero_right, dist_zero_left] using hy.ge)
  have hsub1 := mem_convexSubdiff_iff.1
    (smul_mem_convexSubdiff_vmfSecondDC hρ he_mem (by rw [zero_sub, norm_neg, he_norm, hinf0]))
  have hsub2 := mem_convexSubdiff_iff.1
    (smul_mem_convexSubdiff_vmfSecondDC hρ hne_mem
      (by rw [sub_neg_eq_add, zero_add, he_norm, hinf0]))
  have hline : HasDerivAt (fun s : ℝ ↦ vmfSecondDC ρ (s • e))
      (fderiv ℝ (vmfSecondDC ρ) 0 e) 0 := by
    have he_line : HasDerivAt (fun s : ℝ ↦ s • e) e 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const e).congr_deriv (one_smul ℝ e)
    exact ((by simpa only [zero_smul] using hdiff.hasFDerivAt) :
      HasFDerivAt (vmfSecondDC ρ) _ ((0 : ℝ) • e)).comp_hasDerivAt (0 : ℝ) he_line
  have hge : ρ ≤ fderiv ℝ (vmfSecondDC ρ) 0 e := by
    refine ge_of_tendsto hline.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h := hsub1 (t • e)
    rw [sub_zero, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one] at h
    simp only [zero_add, zero_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht]; linarith
  have hneg_line : HasDerivAt (fun t : ℝ ↦ vmfSecondDC ρ ((-t) • e))
      (-(fderiv ℝ (vmfSecondDC ρ) 0 e)) 0 := by
    have hne_line : HasDerivAt (fun t : ℝ ↦ (-t) • e) (-e) 0 :=
      ((hasDerivAt_neg (0 : ℝ)).smul_const e).congr_deriv (neg_one_smul ℝ e)
    exact (((by simpa only [neg_zero, zero_smul] using hdiff.hasFDerivAt) :
      HasFDerivAt (vmfSecondDC ρ) _ ((-(0 : ℝ)) • e)).comp_hasDerivAt (0 : ℝ)
      hne_line).congr_deriv (map_neg _ e)
  have hge_neg : ρ ≤ -(fderiv ℝ (vmfSecondDC ρ) 0 e) := by
    refine ge_of_tendsto hneg_line.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h := hsub2 ((-t) • e)
    rw [sub_zero, neg_smul, inner_smul_left, inner_neg_left, inner_neg_right, neg_neg,
      inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he_norm, one_pow,
      mul_one] at h
    simp only [zero_add, neg_zero, zero_smul, neg_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht]
    linarith
  linarith

/-! ### Section 3: Joint intended-domain 2D DC witness on `WSpace 2` -/

section JointWitness2D

private noncomputable def unitSquare2D : Set (EucSpace 2) :=
  (WithLp.toLp 2) '' Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2))

private lemma isCompact_unitSquare2D : IsCompact unitSquare2D :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private lemma measurableSet_unitSquare2D : MeasurableSet unitSquare2D :=
  isCompact_unitSquare2D.isClosed.measurableSet

private lemma preimage_neg_unitSquare2D :
    (Neg.neg : EucSpace 2 → EucSpace 2) ⁻¹' unitSquare2D = unitSquare2D := by
  ext x
  simp only [Set.mem_preimage, unitSquare2D, Set.mem_image, Set.mem_pi, Set.mem_univ,
    forall_true_left, Set.mem_Icc]
  constructor
  · rintro ⟨y, hy, hyx⟩
    refine ⟨fun i ↦ -y i, fun i ↦ ⟨by linarith [(hy i).2], by linarith [(hy i).1]⟩, ?_⟩
    have h : -x = WithLp.toLp 2 y := hyx.symm
    change WithLp.toLp 2 (-y) = x
    simpa using congrArg Neg.neg h.symm
  · rintro ⟨y, hy, rfl⟩
    exact ⟨fun i ↦ -y i, fun i ↦ ⟨by linarith [(hy i).2], by linarith [(hy i).1]⟩, rfl⟩

private lemma volume_unitSquare2D : (volume : Measure (EucSpace 2)) unitSquare2D = 1 := by
  have hpre : (WithLp.toLp 2) ⁻¹' unitSquare2D =
      Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    ext y
    simp only [Set.mem_preimage, unitSquare2D, Set.mem_image]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ by
      have h : z = y := congrArg WithLp.ofLp hzy
      rwa [← h], fun hy ↦ ⟨y, hy, rfl⟩⟩
  rw [← (PiLp.volume_preserving_toLp (ι := Fin 2)).map_eq,
    Measure.map_apply (PiLp.continuous_toLp 2 _).measurable measurableSet_unitSquare2D,
    hpre, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc]
  norm_num

private noncomputable def uniformSquareProb : ProbabilityMeasure (EucSpace 2) :=
  ⟨(volume : Measure (EucSpace 2)).restrict unitSquare2D,
    ⟨by rw [Measure.restrict_apply_univ, volume_unitSquare2D]⟩⟩

private noncomputable def uniformSquareWSpace : WSpace 2 :=
  TauCeti.WassersteinSpace.mk uniformSquareProb
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded
      (ν := (uniformSquareProb : Measure (EucSpace 2))) (0 : EucSpace 2)
      isCompact_unitSquare2D.isBounded (ae_restrict_mem measurableSet_unitSquare2D))

private lemma wMeasure_uniformSquareWSpace :
    wMeasure uniformSquareWSpace = (volume : Measure (EucSpace 2)).restrict unitSquare2D := by
  unfold uniformSquareWSpace; rw [wMeasure_mk]; rfl

private lemma map_neg_wMeasure_uniformSquareWSpace :
    (wMeasure uniformSquareWSpace).map Neg.neg = wMeasure uniformSquareWSpace := by
  rw [wMeasure_uniformSquareWSpace]
  ext s hs
  rw [Measure.map_apply measurable_neg hs,
    Measure.restrict_apply (measurable_neg hs), Measure.restrict_apply hs]
  have hset : Neg.neg ⁻¹' s ∩ unitSquare2D = Neg.neg ⁻¹' (s ∩ unitSquare2D) := by
    rw [Set.preimage_inter, preimage_neg_unitSquare2D]
  rw [hset]
  exact (Measure.measurePreserving_neg (volume : Measure (EucSpace 2))).measure_preimage
    (hs.inter measurableSet_unitSquare2D).nullMeasurableSet

private lemma mean_uniformSquareWSpace :
    ∫ x : EucSpace 2, x ∂(wMeasure uniformSquareWSpace) = 0 := by
  set M : EucSpace 2 := ∫ x : EucSpace 2, x ∂(wMeasure uniformSquareWSpace)
  have hneg : M = -M := by
    calc M = ∫ y : EucSpace 2, y ∂((wMeasure uniformSquareWSpace).map Neg.neg) := by
          rw [map_neg_wMeasure_uniformSquareWSpace]
      _ = ∫ x : EucSpace 2, -x ∂(wMeasure uniformSquareWSpace) :=
          integral_map (f := fun y : EucSpace 2 ↦ y) measurable_neg.aemeasurable
            aestronglyMeasurable_id
      _ = -M := integral_neg _
  calc M = (1 / 2 : ℝ) • (M + M) := by rw [← two_smul ℝ M, smul_smul]; norm_num
    _ = (1 / 2 : ℝ) • (M + -M) := by nth_rw 2 [hneg]
    _ = 0 := by simp

private noncomputable def shiftUniform2D (m : EucSpace 2) : WSpace 2 :=
  pushforwardWSpace uniformSquareWSpace (fun x ↦ x + m)
    (by fun_prop : Measurable fun x : EucSpace 2 ↦ x + m).aemeasurable
    ((memLp_id_wMeasure uniformSquareWSpace).add (memLp_const m))

private lemma wMeasure_shiftUniform2D (m : EucSpace 2) :
    wMeasure (shiftUniform2D m) = (wMeasure uniformSquareWSpace).map (fun x ↦ x + m) :=
  wMeasure_pushforwardWSpace _ _ _ _

private lemma isAbsCont_shiftUniform2D (m : EucSpace 2) : IsAbsCont (shiftUniform2D m) := by
  rw [isAbsCont_iff, wMeasure_shiftUniform2D, wMeasure_uniformSquareWSpace]
  refine Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_
  have hm : Measurable fun x : EucSpace 2 ↦ x + m := by fun_prop
  rw [Measure.map_apply hm hs]
  have hle : ((volume : Measure (EucSpace 2)).restrict unitSquare2D) ((fun x ↦ x + m) ⁻¹' s) ≤
      (volume : Measure (EucSpace 2)) ((fun x ↦ x + m) ⁻¹' s) :=
    Measure.restrict_le_self _
  have htr : (volume : Measure (EucSpace 2)) ((fun x ↦ x + m) ⁻¹' s) =
      (volume : Measure (EucSpace 2)) s :=
    (measurePreserving_add_right (volume : Measure (EucSpace 2)) m).measure_preimage
      hs.nullMeasurableSet
  exact nonpos_iff_eq_zero.1 (hle.trans_eq (htr.trans hvol))

private noncomputable def meanWSpace2D (μ : WSpace 2) : EucSpace 2 :=
  ∫ x, x ∂(wMeasure μ)

private lemma meanWSpace2D_shiftUniform2D (m : EucSpace 2) :
    meanWSpace2D (shiftUniform2D m) = m := by
  have hm : Measurable fun x : EucSpace 2 ↦ x + m := by fun_prop
  rw [meanWSpace2D, wMeasure_shiftUniform2D,
    integral_map (f := fun y : EucSpace 2 ↦ y) hm.aemeasurable aestronglyMeasurable_id,
    integral_add (f := fun x : EucSpace 2 ↦ x)
      ((memLp_id_wMeasure uniformSquareWSpace).integrable one_le_two) (integrable_const m),
    mean_uniformSquareWSpace, integral_const, probReal_univ, one_smul, zero_add]

private lemma integral_inner_wMeasure_eq (μ : WSpace 2) (v : EucSpace 2) :
    ∫ x, ⟪x, v⟫_ℝ ∂(wMeasure μ) = ⟪meanWSpace2D μ, v⟫_ℝ := by
  have heq : (fun x : EucSpace 2 ↦ ⟪x, v⟫_ℝ) = fun x ↦ toDual ℝ (EucSpace 2) v x := by
    ext x; simp [toDual_apply_apply, real_inner_comm]
  have hint : Integrable (fun x : EucSpace 2 ↦ x) (wMeasure μ) :=
    (memLp_id_wMeasure μ).integrable one_le_two
  rw [heq, (toDual ℝ (EucSpace 2) v).integral_comp_comm hint, toDual_apply_apply, real_inner_comm]
  rfl

private lemma integral_shift_coupling_eq (μ : WSpace 2) (m : EucSpace 2)
    {γ : Measure (EucSpace 2 × EucSpace 2)}
    (hγ : TauCeti.IsCoupling γ (wMeasure μ) (wMeasure uniformSquareWSpace)) :
    ∫ w, ‖w.1 - w.2‖ ^ 2 ∂(γ.map (Prod.map id (fun y ↦ y + m))) =
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ + ‖m - meanWSpace2D μ‖ ^ 2 - ‖meanWSpace2D μ‖ ^ 2 := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hm_add : Measurable fun y : EucSpace 2 ↦ y + m := by fun_prop
  have hm_map : Measurable (Prod.map (id : EucSpace 2 → EucSpace 2) (fun y : EucSpace 2 ↦ y + m)) :=
    measurable_id.prodMap hm_add
  rw [integral_map hm_map.aemeasurable (by fun_prop)]
  have hL2_1 : MemLp (fun z : EucSpace 2 × EucSpace 2 ↦ z.1) 2 γ :=
    (memLp_id_wMeasure μ).comp_measurePreserving hγ.measurePreserving_fst
  have hL2_2 : MemLp (fun z : EucSpace 2 × EucSpace 2 ↦ z.2) 2 γ :=
    (memLp_id_wMeasure uniformSquareWSpace).comp_measurePreserving hγ.measurePreserving_snd
  have hint_sq : Integrable (fun z : EucSpace 2 × EucSpace 2 ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm (hL2_1.sub hL2_2).aestronglyMeasurable).1 (hL2_1.sub hL2_2)
  have hint_in1 : Integrable (fun x : EucSpace 2 ↦ ⟪x, m⟫_ℝ) (wMeasure μ) := by
    have h := (toDual ℝ (EucSpace 2) m).integrable_comp (φ := fun x ↦ x)
      ((memLp_id_wMeasure μ).integrable one_le_two)
    simpa only [toDual_apply_apply, real_inner_comm] using h
  have hint_in2 : Integrable (fun y : EucSpace 2 ↦ ⟪y, m⟫_ℝ) (wMeasure uniformSquareWSpace) := by
    have h := (toDual ℝ (EucSpace 2) m).integrable_comp (φ := fun y ↦ y)
      ((memLp_id_wMeasure uniformSquareWSpace).integrable one_le_two)
    simpa only [toDual_apply_apply, real_inner_comm] using h
  have hint_1 : Integrable (fun z : EucSpace 2 × EucSpace 2 ↦ -2 * ⟪z.1, m⟫_ℝ) γ :=
    (hγ.integrable_comp_fst hint_in1).const_mul (-2)
  have hint_2 : Integrable (fun z : EucSpace 2 × EucSpace 2 ↦ 2 * ⟪z.2, m⟫_ℝ) γ :=
    (hγ.integrable_comp_snd hint_in2).const_mul 2
  have hpt (z : EucSpace 2 × EucSpace 2) :
      ‖(Prod.map id (fun y ↦ y + m) z).1 - (Prod.map id (fun y ↦ y + m) z).2‖ ^ 2 =
        ((‖z.1 - z.2‖ ^ 2 + -2 * ⟪z.1, m⟫_ℝ) + 2 * ⟪z.2, m⟫_ℝ) + ‖m‖ ^ 2 := by
    rw [Prod.map_fst, Prod.map_snd, id_eq, show z.1 - (z.2 + m) = (z.1 - z.2) - m by abel,
      norm_sub_sq_real, inner_sub_left]
    ring
  simp_rw [hpt]
  have hs1 : Integrable (fun z : EucSpace 2 × EucSpace 2 ↦ ‖z.1 - z.2‖ ^ 2 + -2 * ⟪z.1, m⟫_ℝ) γ :=
    hint_sq.add hint_1
  have hs2 : Integrable (fun z : EucSpace 2 × EucSpace 2 ↦
      (‖z.1 - z.2‖ ^ 2 + -2 * ⟪z.1, m⟫_ℝ) + 2 * ⟪z.2, m⟫_ℝ) γ :=
    hs1.add hint_2
  rw [integral_add hs2 (integrable_const (‖m‖ ^ 2)), integral_add hs1 hint_2,
    integral_add hint_sq hint_1, integral_const_mul, integral_const_mul,
    hγ.integral_comp_fst (f := fun x : EucSpace 2 ↦ ⟪x, m⟫_ℝ) (by fun_prop),
    hγ.integral_comp_snd (f := fun y : EucSpace 2 ↦ ⟪y, m⟫_ℝ) (by fun_prop),
    integral_inner_wMeasure_eq μ m, integral_inner_wMeasure_eq uniformSquareWSpace m,
    show meanWSpace2D uniformSquareWSpace = 0 from mean_uniformSquareWSpace,
    inner_zero_left, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  have hnorm_diff : ‖m - meanWSpace2D μ‖ ^ 2 - ‖meanWSpace2D μ‖ ^ 2 =
      ‖m‖ ^ 2 - 2 * ⟪meanWSpace2D μ, m⟫_ℝ := by
    rw [norm_sub_sq_real, real_inner_comm]; ring
  linarith

private lemma dist_sq_shiftUniform2D (μ : WSpace 2) (m : EucSpace 2) :
    dist μ (shiftUniform2D m) ^ 2 =
      dist μ uniformSquareWSpace ^ 2 + ‖m - meanWSpace2D μ‖ ^ 2 - ‖meanWSpace2D μ‖ ^ 2 := by
  have hm_add : Measurable fun y : EucSpace 2 ↦ y + m := by fun_prop
  have hm_sub : Measurable fun y : EucSpace 2 ↦ y + -m := by fun_prop
  apply le_antisymm
  · obtain ⟨γ₀, hγ₀⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow (wMeasure μ)
      (wMeasure uniformSquareWSpace) 2
    have hγm : TauCeti.IsCoupling (γ₀.map (Prod.map id (fun y ↦ y + m)))
        (wMeasure μ) (wMeasure (shiftUniform2D m)) := by
      have h := hγ₀.toIsCoupling.map measurable_id hm_add
      rwa [Measure.map_id, ← wMeasure_shiftUniform2D] at h
    have hle := TauCeti.WassersteinSpace.dist_sq_le_integral
      (by simpa only [wMeasure_def] using hγm)
    rw [integral_shift_coupling_eq μ m hγ₀.toIsCoupling,
      ← TauCeti.WassersteinSpace.dist_sq_eq_integral
        (by simpa only [wMeasure_def] using hγ₀)] at hle
    exact hle
  · obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow (wMeasure μ)
      (wMeasure (shiftUniform2D m)) 2
    set γ := π.map (Prod.map id (fun y ↦ y + -m))
    have hγ : TauCeti.IsCoupling γ (wMeasure μ) (wMeasure uniformSquareWSpace) := by
      have h := hπ.toIsCoupling.map measurable_id hm_sub
      rw [Measure.map_id, wMeasure_shiftUniform2D, Measure.map_map hm_sub hm_add] at h
      have hid : (fun y : EucSpace 2 ↦ y + -m) ∘ (fun x ↦ x + m) = id := by ext x; simp
      rwa [hid, Measure.map_id] at h
    have hπ_eq : π = γ.map (Prod.map id (fun y ↦ y + m)) := by
      rw [Measure.map_map (measurable_id.prodMap hm_add) (measurable_id.prodMap hm_sub)]
      have hid : Prod.map (id : EucSpace 2 → EucSpace 2) (fun y : EucSpace 2 ↦ y + m) ∘
          Prod.map id (fun y ↦ y + -m) = id := by ext ⟨x, y⟩ <;> simp
      rw [hid, Measure.map_id]
    have heq := TauCeti.WassersteinSpace.dist_sq_eq_integral
      (by simpa only [wMeasure_def] using hπ)
    rw [hπ_eq, integral_shift_coupling_eq μ m hγ] at heq
    have hge := TauCeti.WassersteinSpace.dist_sq_le_integral
      (by simpa only [wMeasure_def] using hγ)
    linarith

private lemma dist_shiftUniform2D (m₁ m₂ : EucSpace 2) :
    dist (shiftUniform2D m₁) (shiftUniform2D m₂) = ‖m₁ - m₂‖ := by
  have h0 := dist_sq_shiftUniform2D (shiftUniform2D m₁) m₁
  rw [dist_self, meanWSpace2D_shiftUniform2D, sub_self, norm_zero] at h0
  have h1 := dist_sq_shiftUniform2D (shiftUniform2D m₁) m₂
  rw [meanWSpace2D_shiftUniform2D, norm_sub_rev m₂ m₁] at h1
  have hsq : dist (shiftUniform2D m₁) (shiftUniform2D m₂) ^ 2 = ‖m₁ - m₂‖ ^ 2 := by linarith
  have hsqrt := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (norm_nonneg _)] at hsqrt

private lemma isometry_shiftUniform2D : Isometry shiftUniform2D :=
  Isometry.of_dist_eq fun m₁ m₂ ↦ by rw [dist_shiftUniform2D, dist_eq_norm]

private lemma isClosed_range_shiftUniform2D : IsClosed (Set.range shiftUniform2D) :=
  isometry_shiftUniform2D.isClosedEmbedding.isClosed_range

private lemma optimalTransportMap_shiftUniform2D_ae_eq {ν : WSpace 2} (hν : IsAbsCont ν)
    (m : EucSpace 2) :
    optimalTransportMap ν (shiftUniform2D m) =ᵐ[wMeasure ν]
      fun x ↦ optimalTransportMap ν uniformSquareWSpace x + m := by
  set T₀ := optimalTransportMap ν uniformSquareWSpace
  set Tm : EucSpace 2 → EucSpace 2 := fun x ↦ T₀ x + m
  have hm_add : Measurable fun y : EucSpace 2 ↦ y + m := by fun_prop
  have hT₀_meas : Measurable T₀ := measurable_optimalTransportMap ν uniformSquareWSpace
  have hTm_meas : Measurable Tm := hT₀_meas.add_const m
  have hTm_law : ProbabilityTheory.HasLaw Tm (wMeasure (shiftUniform2D m)) (wMeasure ν) :=
    ⟨hTm_meas.aemeasurable, by
      rw [wMeasure_shiftUniform2D, ← hν.map_optimalTransportMap uniformSquareWSpace,
        Measure.map_map hm_add hT₀_meas]
      rfl⟩
  have hgp_coup : TauCeti.IsCoupling (TauCeti.graphPlan Tm (wMeasure ν))
      (wMeasure ν) (wMeasure (shiftUniform2D m)) :=
    TauCeti.isCoupling_graphPlan hTm_law
  have hL2_id := memLp_id_wMeasure ν
  have hL2_T₀ := hν.memLp_optimalTransportMap uniformSquareWSpace
  have hcost : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(TauCeti.graphPlan Tm (wMeasure ν)) =
      dist ν (shiftUniform2D m) ^ 2 := by
    rw [TauCeti.integral_graphPlan hTm_meas.aemeasurable (by fun_prop)]
    have hpt (x : EucSpace 2) : ‖x - Tm x‖ ^ 2 =
        (‖x - T₀ x‖ ^ 2 + -2 * ⟪x - T₀ x, m⟫_ℝ) + ‖m‖ ^ 2 := by
      dsimp only [Tm]
      rw [show x - (T₀ x + m) = (x - T₀ x) - m by abel, norm_sub_sq_real]; ring
    simp_rw [hpt]
    have hint_diff_sq : Integrable (fun x ↦ ‖x - T₀ x‖ ^ 2) (wMeasure ν) :=
      (memLp_two_iff_integrable_sq_norm (hL2_id.sub hL2_T₀).aestronglyMeasurable).1
        (hL2_id.sub hL2_T₀)
    have hint_diff : Integrable (fun x ↦ x - T₀ x) (wMeasure ν) :=
      (hL2_id.sub hL2_T₀).integrable one_le_two
    have hint_inner : Integrable (fun x ↦ -2 * ⟪x - T₀ x, m⟫_ℝ) (wMeasure ν) := by
      have h := (toDual ℝ (EucSpace 2) m).integrable_comp hint_diff
      have h' : Integrable (fun x ↦ ⟪x - T₀ x, m⟫_ℝ) (wMeasure ν) := by
        simpa only [toDual_apply_apply, real_inner_comm] using h
      exact h'.const_mul (-2)
    have hs1 : Integrable (fun x ↦ ‖x - T₀ x‖ ^ 2 + -2 * ⟪x - T₀ x, m⟫_ℝ) (wMeasure ν) :=
      hint_diff_sq.add hint_inner
    rw [integral_add hs1 (integrable_const (‖m‖ ^ 2)), integral_add hint_diff_sq hint_inner,
      integral_const_mul, integral_const, probReal_univ, one_smul,
      ← hν.dist_sq_eq_integral_optimalTransportMap uniformSquareWSpace,
      dist_sq_shiftUniform2D]
    have hmean_T₀ : ∫ x, T₀ x ∂(wMeasure ν) = 0 := by
      have hmap := integral_map (f := fun y : EucSpace 2 ↦ y) hT₀_meas.aemeasurable
        aestronglyMeasurable_id (μ := wMeasure ν)
      rw [hν.map_optimalTransportMap uniformSquareWSpace, mean_uniformSquareWSpace] at hmap
      exact hmap.symm
    have hinner_int : ∫ x, ⟪x - T₀ x, m⟫_ℝ ∂(wMeasure ν) = ⟪meanWSpace2D ν, m⟫_ℝ := by
      have heq : (fun x : EucSpace 2 ↦ ⟪x - T₀ x, m⟫_ℝ) =
          fun x ↦ toDual ℝ (EucSpace 2) m (x - T₀ x) := by
        ext x; simp [toDual_apply_apply, real_inner_comm]
      have hint_x : Integrable (fun x : EucSpace 2 ↦ x) (wMeasure ν) :=
        hL2_id.integrable one_le_two
      rw [heq, (toDual ℝ (EucSpace 2) m).integral_comp_comm hint_diff,
        integral_sub hint_x (hL2_T₀.integrable one_le_two),
        hmean_T₀, sub_zero, toDual_apply_apply, real_inner_comm]
      rfl
    rw [hinner_int]
    have hnorm_id : ‖m - meanWSpace2D ν‖ ^ 2 - ‖meanWSpace2D ν‖ ^ 2 =
        ‖m‖ ^ 2 - 2 * ⟪meanWSpace2D ν, m⟫_ℝ := by
      rw [norm_sub_sq_real, real_inner_comm]; ring
    linarith
  have hopt : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ))
      (TauCeti.graphPlan Tm (wMeasure ν)) (wMeasure ν) (wMeasure (shiftUniform2D m)) := by
    simpa only [wMeasure_def] using
      TauCeti.WassersteinSpace.isOptimalCoupling_of_integral_le_dist_sq
        (by simpa only [wMeasure_def] using hgp_coup) hcost.le
  have hgp_eq := (hν.isOptimalCoupling_iff_eq_graphPlan (shiftUniform2D m)).1 hopt
  set T₁ := optimalTransportMap ν (shiftUniform2D m)
  have hT₁_meas : Measurable T₁ := measurable_optimalTransportMap ν (shiftUniform2D m)
  have hL2_Tm : MemLp Tm 2 (wMeasure ν) := hL2_T₀.add (memLp_const m)
  have hL2_T₁ : MemLp T₁ 2 (wMeasure ν) := hν.memLp_optimalTransportMap (shiftUniform2D m)
  have hint_diff : Integrable (fun x ↦ ‖T₁ x - Tm x‖ ^ 2) (wMeasure ν) :=
    (memLp_two_iff_integrable_sq_norm (hL2_T₁.sub hL2_Tm).aestronglyMeasurable).1
      (hL2_T₁.sub hL2_Tm)
  have hmeas_g : Measurable fun z : EucSpace 2 × EucSpace 2 ↦ ‖T₁ z.1 - z.2‖ ^ 2 := by fun_prop
  have hint_zero : ∫ x, ‖T₁ x - Tm x‖ ^ 2 ∂(wMeasure ν) = 0 := by
    calc ∫ x, ‖T₁ x - Tm x‖ ^ 2 ∂(wMeasure ν)
        = ∫ z, ‖T₁ z.1 - z.2‖ ^ 2 ∂(TauCeti.graphPlan Tm (wMeasure ν)) :=
          (TauCeti.integral_graphPlan hTm_meas.aemeasurable hmeas_g.aestronglyMeasurable).symm
      _ = ∫ z, ‖T₁ z.1 - z.2‖ ^ 2 ∂(TauCeti.graphPlan T₁ (wMeasure ν)) := by rw [hgp_eq]
      _ = ∫ x, ‖T₁ x - T₁ x‖ ^ 2 ∂(wMeasure ν) :=
          TauCeti.integral_graphPlan hT₁_meas.aemeasurable hmeas_g.aestronglyMeasurable
      _ = 0 := by simp
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    hint_diff).1 hint_zero
  filter_upwards [hae_zero] with x hx
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hx))

private noncomputable def shiftIndicatorReg (μ : WSpace 2) : EReal :=
  @dite _ (μ ∈ Set.range shiftUniform2D) (Classical.dec _) (fun _ ↦ 0) (fun _ ↦ ⊤)

private lemma shiftIndicatorReg_of_mem {μ : WSpace 2} (hμ : μ ∈ Set.range shiftUniform2D) :
    shiftIndicatorReg μ = 0 := by
  unfold shiftIndicatorReg
  split_ifs
  rfl

private lemma shiftIndicatorReg_of_notMem {μ : WSpace 2} (hμ : μ ∉ Set.range shiftUniform2D) :
    shiftIndicatorReg μ = ⊤ := by
  unfold shiftIndicatorReg
  split_ifs
  rfl

private lemma shiftIndicatorReg_shiftUniform2D (m : EucSpace 2) :
    shiftIndicatorReg (shiftUniform2D m) = 0 :=
  shiftIndicatorReg_of_mem ⟨m, rfl⟩

private lemma shiftIndicatorReg_ne_bot (μ : WSpace 2) : shiftIndicatorReg μ ≠ ⊥ := by
  by_cases h : μ ∈ Set.range shiftUniform2D
  · simp [shiftIndicatorReg_of_mem h]
  · simp [shiftIndicatorReg_of_notMem h]

private lemma isProperFunctional_shiftIndicatorReg : IsProperFunctional shiftIndicatorReg := by
  rw [isProperFunctional_iff]
  exact ⟨shiftIndicatorReg_ne_bot, ⟨shiftUniform2D 0, by
    rw [mem_effDom_iff, shiftIndicatorReg_shiftUniform2D]; exact EReal.coe_lt_top 0⟩⟩

private lemma effDom_shiftIndicatorReg :
    effDom shiftIndicatorReg = Set.range shiftUniform2D := by
  ext μ
  by_cases h : μ ∈ Set.range shiftUniform2D
  · simp [mem_effDom_iff, shiftIndicatorReg_of_mem h, h]
  · simp [mem_effDom_iff, shiftIndicatorReg_of_notMem h, h]

private lemma lowerSemicontinuous_shiftIndicatorReg :
    LowerSemicontinuous shiftIndicatorReg := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · have huniv : shiftIndicatorReg ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by
      ext μ; simp
    rw [huniv]
    exact isClosed_univ
  · rcases le_or_gt (0 : EReal) y with hy0 | hy0
    · have hrange : shiftIndicatorReg ⁻¹' Set.Iic y = Set.range shiftUniform2D := by
        ext μ
        by_cases hμ : μ ∈ Set.range shiftUniform2D
        · simp [shiftIndicatorReg_of_mem hμ, hμ, hy0]
        · simp [shiftIndicatorReg_of_notMem hμ, hμ, hy_top]
      rw [hrange]
      exact isClosed_range_shiftUniform2D
    · have hempty : shiftIndicatorReg ⁻¹' Set.Iic y = ∅ := by
        ext μ
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        by_cases hμ : μ ∈ Set.range shiftUniform2D
        · rwa [shiftIndicatorReg_of_mem hμ]
        · rw [shiftIndicatorReg_of_notMem hμ]
          exact hy0.trans_le le_top
      rw [hempty]
      exact isClosed_empty

private lemma isConvexAlongGeneralizedGeodesics_shiftIndicatorReg :
    IsConvexAlongGeneralizedGeodesics shiftIndicatorReg := by
  rw [isConvexAlongGeneralizedGeodesics_def]
  intro μ π ν hν t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hpush : pushforwardWSpace ν
        (fun x ↦ (0 : ℝ) • optimalTransportMap ν μ x + (1 - 0) • optimalTransportMap ν π x)
        (measurable_smul_optimalTransportMap_add ν μ π 0).aemeasurable
        (hν.memLp_smul_optimalTransportMap_add μ π 0) = π := by
      apply wMeasure_injective
      simp [wMeasure_pushforwardWSpace, hν.map_optimalTransportMap π]
    rw [hpush]
    simp
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · have hpush : pushforwardWSpace ν
        (fun x ↦ (1 : ℝ) • optimalTransportMap ν μ x + (1 - 1) • optimalTransportMap ν π x)
        (measurable_smul_optimalTransportMap_add ν μ π 1).aemeasurable
        (hν.memLp_smul_optimalTransportMap_add μ π 1) = μ := by
      apply wMeasure_injective
      simp [wMeasure_pushforwardWSpace, hν.map_optimalTransportMap μ]
    rw [hpush]
    simp
  by_cases hμ : μ ∈ Set.range shiftUniform2D
  · by_cases hπ : π ∈ Set.range shiftUniform2D
    · obtain ⟨m₁, rfl⟩ := hμ
      obtain ⟨m₂, rfl⟩ := hπ
      rw [shiftIndicatorReg_shiftUniform2D, shiftIndicatorReg_shiftUniform2D, mul_zero, mul_zero,
        add_zero]
      have hm_comb : Measurable fun x : EucSpace 2 ↦ x + (t • m₁ + (1 - t) • m₂) := by fun_prop
      have hpush : pushforwardWSpace ν
          (fun x ↦ t • optimalTransportMap ν (shiftUniform2D m₁) x +
            (1 - t) • optimalTransportMap ν (shiftUniform2D m₂) x)
          (measurable_smul_optimalTransportMap_add ν _ _ t).aemeasurable
          (hν.memLp_smul_optimalTransportMap_add _ _ t) =
          shiftUniform2D (t • m₁ + (1 - t) • m₂) := by
        apply wMeasure_injective
        rw [wMeasure_pushforwardWSpace, wMeasure_shiftUniform2D,
          ← hν.map_optimalTransportMap uniformSquareWSpace,
          Measure.map_map hm_comb (measurable_optimalTransportMap ν uniformSquareWSpace)]
        refine Measure.map_congr ?_
        filter_upwards [optimalTransportMap_shiftUniform2D_ae_eq hν m₁,
          optimalTransportMap_shiftUniform2D_ae_eq hν m₂] with x hx₁ hx₂
        simp only [Function.comp_apply, hx₁, hx₂]
        module
      rw [hpush, shiftIndicatorReg_shiftUniform2D]
    · rw [shiftIndicatorReg_of_mem hμ, shiftIndicatorReg_of_notMem hπ, mul_zero, zero_add,
        EReal.coe_mul_top_of_pos (sub_pos.2 ht1)]
      exact le_top
  · rw [shiftIndicatorReg_of_notMem hμ, EReal.coe_mul_top_of_pos ht0]
    have hnb : ((1 - t : ℝ) : EReal) * shiftIndicatorReg π ≠ ⊥ := by
      by_cases hπ : π ∈ Set.range shiftUniform2D
      · simp [shiftIndicatorReg_of_mem hπ]
      · rw [shiftIndicatorReg_of_notMem hπ, EReal.coe_mul_top_of_pos (sub_pos.2 ht1)]
        simp
    rw [EReal.top_add_of_ne_bot hnb]
    exact le_top

private noncomputable def witnessVec2D : EucSpace 2 :=
  EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1

private lemma norm_sq_witnessVec2D : ‖witnessVec2D‖ ^ 2 = 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [witnessVec2D]
  norm_num

private lemma witnessVec2D_ne_zero : witnessVec2D ≠ 0 := by
  intro h
  have hsq := norm_sq_witnessVec2D
  rw [h, norm_zero] at hsq
  norm_num at hsq

private noncomputable def witnessG (x : EucSpace 2) : ℝ := ‖x‖ ^ 2 / 2

private noncomputable def witnessH (x : EucSpace 2) : ℝ := ⟪witnessVec2D, x⟫_ℝ

private lemma convexOn_witnessG : ConvexOn ℝ Set.univ witnessG := by
  have heq : witnessG = fun x : EucSpace 2 ↦ (2⁻¹ : ℝ) • ‖x‖ ^ 2 := by
    ext x; simp only [witnessG, smul_eq_mul]; ring
  rw [heq]
  exact (convexOn_norm_sq (d := 2)).smul (by positivity)

private lemma hasQuadraticGrowth_witnessG : HasQuadraticGrowth witnessG := by
  rw [hasQuadraticGrowth_iff]
  refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
  rw [witnessG, abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ‖x‖]

private lemma witnessH_eq_toDual : witnessH = toDual ℝ (EucSpace 2) witnessVec2D := by
  ext x
  simp [witnessH, toDual_apply_apply]

private lemma convexOn_witnessH : ConvexOn ℝ Set.univ witnessH := by
  rw [witnessH_eq_toDual]
  exact (toDual ℝ (EucSpace 2) witnessVec2D).toLinearMap.convexOn convex_univ

private lemma hasQuadraticGrowth_witnessH : HasQuadraticGrowth witnessH := by
  rw [hasQuadraticGrowth_iff]
  refine ⟨‖witnessVec2D‖ + 1, by positivity, fun x ↦ ?_⟩
  have hcs := abs_real_inner_le_norm witnessVec2D x
  rw [witnessH]
  nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg witnessVec2D, norm_nonneg x, sq_nonneg ‖x‖]

private lemma gradient_witnessH : gradient witnessH = fun _ ↦ witnessVec2D := by
  ext x : 1
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, witnessH_eq_toDual]
  exact (toDual ℝ (EucSpace 2) witnessVec2D).hasFDerivAt

private lemma contDiff_one_witnessH : ContDiff ℝ 1 witnessH := by
  rw [witnessH_eq_toDual]
  exact (toDual ℝ (EucSpace 2) witnessVec2D).contDiff

private lemma hasUniformlyBoundedHessian_witnessH : HasUniformlyBoundedHessian witnessH 1 := by
  rw [hasUniformlyBoundedHessian_iff]
  refine ⟨by rw [witnessH_eq_toDual]; exact (toDual ℝ (EucSpace 2) witnessVec2D).contDiff,
    zero_le_one, fun x ↦ ?_⟩
  rw [gradient_witnessH, fderiv_const_apply, norm_zero]
  exact zero_le_one

private lemma isMeasurableSelector_witnessH :
    IsMeasurableSelector witnessH (gradient witnessH) := by
  rw [isMeasurableSelector_iff, isSubgradSelector_iff, gradient_witnessH]
  refine ⟨fun x ↦ mem_convexSubdiff_iff.2 fun y ↦ ?_, measurable_const⟩
  simp only [witnessH, inner_sub_right]
  linarith

private lemma potentialFunctional_witnessG_shiftUniform2D (m : EucSpace 2) :
    potentialFunctional witnessG (shiftUniform2D m) =
      ((∫ x, witnessG x ∂(wMeasure uniformSquareWSpace) + ‖m‖ ^ 2 / 2 : ℝ) : EReal) := by
  have hcont : Continuous witnessG := (continuous_norm.pow 2).div_const 2
  have hm_add : Measurable fun x : EucSpace 2 ↦ x + m := by fun_prop
  rw [potentialFunctional_of_integrable
    (hasQuadraticGrowth_witnessG.integrable _ hcont.aestronglyMeasurable),
    wMeasure_shiftUniform2D,
    integral_map hm_add.aemeasurable hcont.aestronglyMeasurable]
  congr 1
  have hpt (x : EucSpace 2) : witnessG (x + m) =
      (witnessG x + ⟪x, m⟫_ℝ) + ‖m‖ ^ 2 / 2 := by
    simp only [witnessG]
    rw [norm_add_sq_real]
    ring
  simp_rw [hpt]
  have hintG : Integrable witnessG (wMeasure uniformSquareWSpace) :=
    hasQuadraticGrowth_witnessG.integrable _ hcont.aestronglyMeasurable
  have hint_in : Integrable (fun x : EucSpace 2 ↦ ⟪x, m⟫_ℝ) (wMeasure uniformSquareWSpace) := by
    have h := (toDual ℝ (EucSpace 2) m).integrable_comp (φ := fun x ↦ x)
      ((memLp_id_wMeasure uniformSquareWSpace).integrable one_le_two)
    simpa only [toDual_apply_apply, real_inner_comm] using h
  have hs1 : Integrable (fun x ↦ witnessG x + ⟪x, m⟫_ℝ) (wMeasure uniformSquareWSpace) :=
    hintG.add hint_in
  rw [integral_add hs1 (integrable_const (‖m‖ ^ 2 / 2)), integral_add hintG hint_in,
    integral_inner_wMeasure_eq uniformSquareWSpace m, meanWSpace2D, mean_uniformSquareWSpace,
    inner_zero_left, add_zero, integral_const, probReal_univ, one_smul]

private noncomputable def witnessPhiStar : ℝ :=
  ∫ x, witnessG x ∂(wMeasure uniformSquareWSpace) - 1

private lemma dcObjective_witness_shiftUniform2D (m : EucSpace 2) :
    dcObjective witnessG witnessH shiftIndicatorReg (shiftUniform2D m) =
      ((witnessPhiStar + ‖m - witnessVec2D‖ ^ 2 / 2 : ℝ) : EReal) := by
  have hcontG : Continuous witnessG := (continuous_norm.pow 2).div_const 2
  have hcontH : Continuous witnessH := contDiff_one_witnessH.continuous
  have hintG :=
    hasQuadraticGrowth_witnessG.integrable (shiftUniform2D m) hcontG.aestronglyMeasurable
  have hintH :=
    hasQuadraticGrowth_witnessH.integrable (shiftUniform2D m) hcontH.aestronglyMeasurable
  have hintGH : Integrable (fun x ↦ witnessG x - witnessH x) (wMeasure (shiftUniform2D m)) :=
    hintG.sub hintH
  rw [dcObjective_def, potentialFunctional_of_integrable hintGH,
    integral_sub hintG hintH, shiftIndicatorReg_shiftUniform2D, add_zero]
  have hG := potentialFunctional_witnessG_shiftUniform2D m
  rw [potentialFunctional_of_integrable hintG, EReal.coe_eq_coe_iff] at hG
  have hH : ∫ y, witnessH y ∂(wMeasure (shiftUniform2D m)) = ⟪witnessVec2D, m⟫_ℝ := by
    have heq : witnessH = fun y ↦ ⟪y, witnessVec2D⟫_ℝ := funext fun y ↦ real_inner_comm _ _
    rw [heq, integral_inner_wMeasure_eq, meanWSpace2D_shiftUniform2D, real_inner_comm]
  rw [hG, hH, EReal.coe_eq_coe_iff, witnessPhiStar]
  have hnorm : ‖m - witnessVec2D‖ ^ 2 = ‖m‖ ^ 2 - 2 * ⟪witnessVec2D, m⟫_ℝ + 2 := by
    rw [norm_sub_sq_real, norm_sq_witnessVec2D, real_inner_comm]
  linarith

private lemma dcObjective_witness_of_notMem {μ : WSpace 2}
    (hμ : μ ∉ Set.range shiftUniform2D) :
    dcObjective witnessG witnessH shiftIndicatorReg μ = ⊤ := by
  have hcontG : Continuous witnessG := (continuous_norm.pow 2).div_const 2
  have hcontH : Continuous witnessH := contDiff_one_witnessH.continuous
  have hintG := hasQuadraticGrowth_witnessG.integrable μ hcontG.aestronglyMeasurable
  have hintH := hasQuadraticGrowth_witnessH.integrable μ hcontH.aestronglyMeasurable
  have hintGH : Integrable (fun x ↦ witnessG x - witnessH x) (wMeasure μ) := hintG.sub hintH
  rw [dcObjective_def, potentialFunctional_of_integrable hintGH,
    shiftIndicatorReg_of_notMem hμ, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

private lemma witnessPhiStar_le_dcObjective (μ : WSpace 2) :
    (witnessPhiStar : EReal) ≤ dcObjective witnessG witnessH shiftIndicatorReg μ := by
  by_cases hμ : μ ∈ Set.range shiftUniform2D
  · obtain ⟨m, rfl⟩ := hμ
    rw [dcObjective_witness_shiftUniform2D, EReal.coe_le_coe_iff]
    linarith [sq_nonneg ‖m - witnessVec2D‖]
  · rw [dcObjective_witness_of_notMem hμ]
    exact le_top

private lemma shiftUniform2D_mem_jko {η : ℝ} (hη : 0 < η) (ν : WSpace 2) :
    shiftUniform2D ((1 / (1 + η)) • meanWSpace2D ν) ∈
      jko (fun σ ↦ potentialFunctional witnessG σ + shiftIndicatorReg σ) η ν := by
  rw [mem_jko_iff_forall_le hη]
  intro σ
  set m_opt := (1 / (1 + η)) • meanWSpace2D ν
  by_cases hσ : σ ∈ Set.range shiftUniform2D
  · obtain ⟨m, rfl⟩ := hσ
    rw [potentialFunctional_witnessG_shiftUniform2D m_opt,
      potentialFunctional_witnessG_shiftUniform2D m,
      shiftIndicatorReg_shiftUniform2D, shiftIndicatorReg_shiftUniform2D, add_zero, add_zero,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      dist_sq_shiftUniform2D ν m_opt, dist_sq_shiftUniform2D ν m]
    set u := meanWSpace2D ν
    set δ := m - m_opt
    have h1η_pos : 0 < 1 + η := by linarith
    have hu_eq : (1 + η) • m_opt = u := by
      simp only [m_opt, smul_smul]
      rw [mul_one_div_cancel h1η_pos.ne', one_smul]
    have hm_eq : m = m_opt + δ := by simp [δ]
    have hmu_eq : m - u = (-η) • m_opt + δ := by
      rw [hm_eq, ← hu_eq]
      module
    have hmopt_u : m_opt - u = (-η) • m_opt := by
      rw [← hu_eq]
      module
    have hsq1 : ‖m‖ ^ 2 - ‖m_opt‖ ^ 2 = 2 * ⟪m_opt, δ⟫_ℝ + ‖δ‖ ^ 2 := by
      rw [hm_eq, norm_add_sq_real]
      ring
    have hsq2 : ‖m - u‖ ^ 2 - ‖m_opt - u‖ ^ 2 = -2 * η * ⟪m_opt, δ⟫_ℝ + ‖δ‖ ^ 2 := by
      rw [hmu_eq, hmopt_u, norm_add_sq_real, inner_smul_left, RCLike.conj_to_real]
      ring
    have hcomb : η * (‖m‖ ^ 2 - ‖m_opt‖ ^ 2) + (‖m - u‖ ^ 2 - ‖m_opt - u‖ ^ 2) =
        (1 + η) * ‖δ‖ ^ 2 := by
      rw [hsq1, hsq2]
      ring
    have hnn : 0 ≤ η * (‖m‖ ^ 2 - ‖m_opt‖ ^ 2) + (‖m - u‖ ^ 2 - ‖m_opt - u‖ ^ 2) := by
      rw [hcomb]
      positivity
    have hdiv := div_nonneg hnn (mul_nonneg zero_le_two hη.le)
    have hgoal_eq : (∫ x, witnessG x ∂(wMeasure uniformSquareWSpace) + ‖m‖ ^ 2 / 2 +
        (dist ν uniformSquareWSpace ^ 2 + ‖m - u‖ ^ 2 - ‖u‖ ^ 2) / (2 * η)) -
        (∫ x, witnessG x ∂(wMeasure uniformSquareWSpace) + ‖m_opt‖ ^ 2 / 2 +
        (dist ν uniformSquareWSpace ^ 2 + ‖m_opt - u‖ ^ 2 - ‖u‖ ^ 2) / (2 * η)) =
        (η * (‖m‖ ^ 2 - ‖m_opt‖ ^ 2) + (‖m - u‖ ^ 2 - ‖m_opt - u‖ ^ 2)) / (2 * η) := by
      field_simp [hη.ne']
      ring
    linarith
  · have hcontG : Continuous witnessG := (continuous_norm.pow 2).div_const 2
    rw [potentialFunctional_of_integrable
      (hasQuadraticGrowth_witnessG.integrable σ hcontG.aestronglyMeasurable),
      shiftIndicatorReg_of_notMem hσ, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top

private lemma mainProblemAssumptions_witness :
    MainProblemAssumptions witnessG witnessH shiftIndicatorReg 1 where
  bddBelow_objective := ⟨witnessPhiStar, witnessPhiStar_le_dcObjective⟩
  convex_G := convexOn_witnessG
  convex_H := convexOn_witnessH
  quadGrowth_G := hasQuadraticGrowth_witnessG
  quadGrowth_H := hasQuadraticGrowth_witnessH
  proper_reg := isProperFunctional_shiftIndicatorReg
  lsc_reg := lowerSemicontinuous_shiftIndicatorReg
  genGeoConvex_reg := isConvexAlongGeneralizedGeodesics_shiftIndicatorReg
  dom_subset_absCont := by
    rw [effDom_shiftIndicatorReg]
    rintro _ ⟨m, rfl⟩
    exact isAbsCont_shiftUniform2D m
  eta0_pos := zero_lt_one
  jko_nonempty := fun _ hη μ ↦ ⟨_, shiftUniform2D_mem_jko hη.1 μ⟩

private lemma norm_sub_le_of_mem_frechetSubdiff_witness (m : EucSpace 2)
    {ξ : Lp (EucSpace 2) 2 (wMeasure (shiftUniform2D m))}
    (hξ : ξ ∈ frechetSubdiff (dcObjective witnessG witnessH shiftIndicatorReg)
      (shiftUniform2D m)) :
    ‖m - witnessVec2D‖ ≤ ‖ξ‖ := by
  by_cases hmb : m = witnessVec2D
  · subst hmb
    simp [norm_nonneg ξ]
  set u := witnessVec2D - m
  have hu_norm : ‖u‖ = ‖m - witnessVec2D‖ := norm_sub_rev witnessVec2D m
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hmb))
  rw [← hu_norm]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hmem := ((isAbsCont_shiftUniform2D m).mem_frechetSubdiff_iff.1 hξ).2.2 (ε / 2)
    (half_pos hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hmem
  set s := min (1 / 2 : ℝ) (min (δ / (2 * ‖u‖)) (ε / (1 + ‖u‖)))
  have hs_pos : 0 < s := by
    refine lt_min (by norm_num) (lt_min ?_ ?_) <;> positivity
  have hs_ball : dist (shiftUniform2D (m + s • u)) (shiftUniform2D m) < δ := by
    rw [dist_shiftUniform2D]
    have hdiff : m + s • u - m = s • u := by abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
    have hs_le : s ≤ δ / (2 * ‖u‖) := (min_le_right _ _).trans (min_le_left _ _)
    calc s * ‖u‖ ≤ (δ / (2 * ‖u‖)) * ‖u‖ := mul_le_mul_of_nonneg_right hs_le hu_pos.le
      _ = δ / 2 := by field_simp [hu_pos.ne']
      _ < δ := half_lt_self hδ
  have hstep := hball hs_ball
  have hdist_eq : dist (shiftUniform2D m) (shiftUniform2D (m + s • u)) = s * ‖u‖ := by
    rw [dist_comm, dist_shiftUniform2D]
    have hdiff : m + s • u - m = s • u := by abel
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
  have hT_ae : optimalTransportMap (shiftUniform2D m) (shiftUniform2D (m + s • u))
      =ᵐ[wMeasure (shiftUniform2D m)] fun x ↦ x + s • u := by
    filter_upwards [(isAbsCont_shiftUniform2D m).optimalTransportMap_self_ae_eq_id,
      optimalTransportMap_shiftUniform2D_ae_eq (isAbsCont_shiftUniform2D m) m,
      optimalTransportMap_shiftUniform2D_ae_eq (isAbsCont_shiftUniform2D m) (m + s • u)]
      with x hx_id hxm hxms
    simp only [id_eq] at hx_id
    rw [hxms, ← add_assoc, ← hxm, hx_id]
  set cu : Lp (EucSpace 2) 2 (wMeasure (shiftUniform2D m)) := (memLp_const u).toLp (fun _ ↦ u)
  have hcu_norm : ‖cu‖ = ‖u‖ := by
    rw [Lp.norm_toLp, eLpNorm_const' u two_ne_zero ENNReal.ofNat_ne_top, measure_univ,
      ENNReal.one_rpow, mul_one, eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm]
  have hint_pair :
      ∫ x, ⟪ξ x, optimalTransportMap (shiftUniform2D m) (shiftUniform2D (m + s • u)) x - x⟫_ℝ
        ∂(wMeasure (shiftUniform2D m)) = s * ⟪ξ, cu⟫_ℝ := by
    have hae : (fun x ↦
        ⟪ξ x, optimalTransportMap (shiftUniform2D m) (shiftUniform2D (m + s • u)) x - x⟫_ℝ)
        =ᵐ[wMeasure (shiftUniform2D m)] fun x ↦ s * ⟪ξ x, cu x⟫_ℝ := by
      filter_upwards [hT_ae, (memLp_const u).coeFn_toLp] with x hx hcu
      rw [hx, add_sub_cancel_left, hcu, inner_smul_right]
    rw [integral_congr_ae hae, integral_const_mul, L2.inner_def]
  rw [dcObjective_witness_shiftUniform2D m, dcObjective_witness_shiftUniform2D (m + s • u),
    hint_pair, hdist_eq, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
  have hms_sub : m + s • u - witnessVec2D = -(1 - s) • u := by
    simp only [u]
    module
  have hms_norm : ‖m + s • u - witnessVec2D‖ ^ 2 = (1 - s) ^ 2 * ‖u‖ ^ 2 := by
    rw [hms_sub, norm_smul, Real.norm_eq_abs, abs_neg, mul_pow, sq_abs]
  rw [← hu_norm, hms_norm] at hstep
  have hdiv_s : ⟪ξ, cu⟫_ℝ - (ε / 2) * ‖u‖ ≤ -(1 - s / 2) * ‖u‖ ^ 2 := by
    have hmul : s * (⟪ξ, cu⟫_ℝ - (ε / 2) * ‖u‖) ≤ s * (-(1 - s / 2) * ‖u‖ ^ 2) := by linarith
    exact le_of_mul_le_mul_left hmul hs_pos
  have hcs : -‖ξ‖ * ‖u‖ ≤ ⟪ξ, cu⟫_ℝ := by
    have h := (abs_le.1 (abs_real_inner_le_norm ξ cu)).1
    rw [hcu_norm] at h
    linarith
  have hdiv_u : (1 - s / 2) * ‖u‖ ≤ ‖ξ‖ + ε / 2 := by
    have hmul : ‖u‖ * ((1 - s / 2) * ‖u‖) ≤ ‖u‖ * (‖ξ‖ + ε / 2) := by nlinarith
    exact le_of_mul_le_mul_left hmul hu_pos
  have hs_eps : s * ‖u‖ ≤ ε := by
    have hs_le : s ≤ ε / (1 + ‖u‖) := (min_le_right _ _).trans (min_le_right _ _)
    have h1u : 0 < 1 + ‖u‖ := by positivity
    calc s * ‖u‖ ≤ (ε / (1 + ‖u‖)) * (1 + ‖u‖) :=
          mul_le_mul hs_le (by linarith) hu_pos.le (by positivity)
      _ = ε := div_mul_cancel₀ ε h1u.ne'
  linarith

private lemma satisfiesWassersteinLojasiewicz_witness :
    SatisfiesWassersteinLojasiewicz (dcObjective witnessG witnessH shiftIndicatorReg)
      witnessPhiStar ⊤ 1 (1 / 2) := by
  rw [satisfiesWassersteinLojasiewicz_iff]
  refine ⟨⟨?_, ?_⟩, EReal.coe_lt_top 0, ⟨by norm_num, by norm_num⟩, zero_lt_one, fun μ hgap ↦ ?_⟩
  · rintro _ ⟨μ, rfl⟩
    exact witnessPhiStar_le_dcObjective μ
  · intro z hz
    have hb := hz ⟨shiftUniform2D witnessVec2D, rfl⟩
    rw [dcObjective_witness_shiftUniform2D, sub_self, norm_zero] at hb
    simpa using hb
  · by_cases hμ : μ ∈ Set.range shiftUniform2D
    · obtain ⟨m, rfl⟩ := hμ
      rw [frechetSubdiffEDistZero_def]
      refine le_iInf₂ fun ξ hξ ↦ ?_
      have hξ_norm := norm_sub_le_of_mem_frechetSubdiff_witness m hξ
      rw [dcObjective_witness_shiftUniform2D, EReal.toReal_coe, one_mul,
        zeroZeroPow_of_theta_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsub : witnessPhiStar + ‖m - witnessVec2D‖ ^ 2 / 2 - witnessPhiStar =
          ‖m - witnessVec2D‖ ^ 2 / 2 := by ring
      rw [hsub, ← Real.sqrt_eq_rpow]
      have hle_norm : Real.sqrt (‖m - witnessVec2D‖ ^ 2 / 2) ≤ ‖m - witnessVec2D‖ := by
        refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
        nlinarith [sq_nonneg ‖m - witnessVec2D‖]
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      exact ENNReal.ofReal_le_ofReal (hle_norm.trans hξ_norm)
    · rw [dcObjective_witness_of_notMem hμ] at hgap
      rw [frechetSubdiffEDistZero_eq_top_iff.2]
      · exact le_top
      · ext ξ
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hξ
        exact (mem_frechetSubdiff_iff.1 hξ).2.1 (dcObjective_witness_of_notMem hμ)

private noncomputable def witnessMeanSeq (n : ℕ) : EucSpace 2 :=
  (1 - (2 / 3 : ℝ) ^ n) • witnessVec2D

private lemma witnessMeanSeq_zero : witnessMeanSeq 0 = 0 := by
  simp [witnessMeanSeq]

private lemma witnessMeanSeq_succ (n : ℕ) :
    witnessMeanSeq (n + 1) =
      (1 / (1 + (1 / 2 : ℝ))) • (witnessMeanSeq n + (1 / 2 : ℝ) • witnessVec2D) := by
  simp only [witnessMeanSeq, ← add_smul, smul_smul]
  congr 1
  ring

/-- Concrete intended-domain 2D non-vacuity witness on `WSpace 2` ($d = 2$): the shifted uniform
laws on $[-1/2, 1/2]^2 \subseteq \mathbb{R}^2$ under $G(x) = \frac{1}{2}\|x\|^2$,
$H(x) = \langle (1, 1), x \rangle$, and the generalized-geodesically convex indicator regularizer
jointly satisfy `MainProblemAssumptions`, $C^1$ and uniformly bounded Hessian smoothness,
Borel-measurable subgradient selection, the global Wasserstein Łojasiewicz inequality with
exponent $\theta = 1/2$, and produce a strictly moving, precompact semi Forward-Backward Euler
sequence on $\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^2)$. -/
theorem exists_joint_dc_optimization_witness :
    ∃ (G H : EucSpace 2 → ℝ) (ℋ : WSpace 2 → EReal) (φ_star : ℝ)
      (μ ν : ℕ → WSpace 2),
      MainProblemAssumptions G H ℋ 1 ∧
      ContDiff ℝ 1 H ∧
      HasUniformlyBoundedHessian H 1 ∧
      IsMeasurableSelector H (gradient H) ∧
      SatisfiesWassersteinLojasiewicz (dcObjective G H ℋ) φ_star ⊤ 1 (1 / 2) ∧
      IsAbsCont (μ 0) ∧
      dcObjective G H ℋ (μ 0) - (φ_star : EReal) < ⊤ ∧
      IsSemiFBEulerSeq G H ℋ (gradient H) (1 / 2) μ ν ∧
      μ 0 ≠ μ 1 ∧
      IsCompact (closure (Set.range μ)) ∧
      ⨆ n, ℋ (ν n) < ⊤ := by
  let μ : ℕ → WSpace 2 := fun n ↦ shiftUniform2D (witnessMeanSeq n)
  let ν : ℕ → WSpace 2 :=
    fun n ↦ shiftUniform2D (witnessMeanSeq n + (1 / 2 : ℝ) • witnessVec2D)
  refine ⟨witnessG, witnessH, shiftIndicatorReg, witnessPhiStar, μ, ν,
    mainProblemAssumptions_witness, contDiff_one_witnessH, hasUniformlyBoundedHessian_witnessH,
    isMeasurableSelector_witnessH, satisfiesWassersteinLojasiewicz_witness,
    isAbsCont_shiftUniform2D (witnessMeanSeq 0), ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [μ]
    rw [dcObjective_witness_shiftUniform2D, ← EReal.coe_sub]
    exact EReal.coe_lt_top _
  · rw [isSemiFBEulerSeq_iff]
    refine ⟨(isMeasurableSelector_iff.1 isMeasurableSelector_witnessH).1, fun n ↦ ?_, fun n ↦ ?_⟩
    · dsimp only [μ, ν]
      have hm1 : Measurable fun x : EucSpace 2 ↦ x + (1 / 2 : ℝ) • witnessVec2D := by fun_prop
      have hm2 : Measurable fun x : EucSpace 2 ↦ x + witnessMeanSeq n := by fun_prop
      rw [gradient_witnessH, wMeasure_shiftUniform2D, wMeasure_shiftUniform2D,
        Measure.map_map hm1 hm2]
      congr 1
      ext x
      simp [add_assoc]
    · have h := shiftUniform2D_mem_jko (η := 1 / 2) (by norm_num) (ν n)
      dsimp only [μ, ν] at h ⊢
      rwa [meanWSpace2D_shiftUniform2D, ← witnessMeanSeq_succ] at h
  · intro h01
    have hm : meanWSpace2D (μ 0) = meanWSpace2D (μ 1) := congrArg meanWSpace2D h01
    dsimp only [μ] at hm
    rw [meanWSpace2D_shiftUniform2D, meanWSpace2D_shiftUniform2D, witnessMeanSeq_zero,
      witnessMeanSeq, pow_one] at hm
    have hsmul : (1 / 3 : ℝ) • witnessVec2D = 0 := by
      simpa [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] using hm.symm
    exact witnessVec2D_ne_zero ((smul_eq_zero.1 hsmul).resolve_left (by norm_num))
  · have hlim_m : Tendsto witnessMeanSeq atTop (𝓝 witnessVec2D) := by
      have hp : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (2 / 3 : ℝ) ^ n) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      unfold witnessMeanSeq
      simpa using hp.smul_const witnessVec2D
    have hlim_μ : Tendsto μ atTop (𝓝 (shiftUniform2D witnessVec2D)) :=
      (isometry_shiftUniform2D.continuous.tendsto witnessVec2D).comp hlim_m
    have hK := hlim_μ.isCompact_insert_range
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) hK.isClosed)
  · have hzero : (fun n : ℕ ↦ shiftIndicatorReg (ν n)) = fun _ ↦ (0 : EReal) := by
      ext n
      exact shiftIndicatorReg_shiftUniform2D _
    rw [hzero, iSup_const]
    exact EReal.coe_lt_top 0

end JointWitness2D

end Papers.arxiv_2406_00502
