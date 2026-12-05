module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wang, Mirko Pasquini, Kévin Colin,
   Håkan Hjalmarsson, "Regret Minimization in Scalar, Static, Non-linear Optimization Problems",
   arXiv:2403.15344 (v2), https://arxiv.org/abs/2403.15344. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_15344/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Integration

/-!
# Cumulative Regret, Taylor Approximation, Fisher Information, and Upper Bound

Formalizes Sections II–III and Appendix A of Wang, Pasquini, Colin, and Hjalmarsson
(`arXiv:2403.15344v2`):

1. **Cumulative regret and certainty equivalence** (Section II): optimal policy map
   `IsOptimalInputMap`, certainty-equivalence + exploration decomposition `u_t = u_t^* + α_t`,
   and expected cumulative regret `expectedCumulativeRegret` (eq. (4)).
2. **Quadratic Taylor regret approximation** (Section III-A): algebraic identity at a
   stationary point (`J_u = 0`), scaled quadratic approximation `scaledApproxRegret`, and
   exact expectation decoupling `approxRegret` (eq. (7)) under independence of the
   exploration noise `α_t` and parameter estimation error `θ̂_t - θ₀`.
3. **Gaussian score and Fisher information** (Section III-B, Appendix A):
   Gaussian noise log-density score `gaussianNoiseScore`, orthogonal cross-term cancellation
   for independent zero-mean noise, and cumulative Fisher information `fisherInfo` (eq. (8)).
4. **Incremental information assumptions and regret upper bound** (Section III-B, Assumption 2):
   `SatisfiesIncrementalInfoAssumptions`, approximate Fisher information `approxFisherInfo`
   (eq. (13)), regret upper bound `regretUpperBound` (eq. (15)), monotonicity bound
   `approxRegret_le_regretUpperBound`, and terminal exploration elimination
   `regretUpperBound_zero_last_le` (eq. (16)).

## Main declarations

- `Papers.arxiv_2403_15344.IsOptimalInputMap`, `expectedCumulativeRegret`,
  `quadraticTaylorIncrement`, `scaledApproxRegret`, `approxRegret`,
  `integral_quadraticTaylorIncrement_eq`.
- `Papers.arxiv_2403_15344.gaussianNoiseScore`, `gaussianNoiseScore_eq_div_variance`,
  `fisherInfo`, `expected_sq_score_eq_fisherInfo_increment`.
- `Papers.arxiv_2403_15344.SatisfiesIncrementalInfoAssumptions`, `approxFisherInfo`,
  `regretUpperBound`, `reducedInfoFunc`, `reducedInitInfo`,
  `approxFisherInfo_ge_zero_second_arg`, `approxRegret_le_regretUpperBound`,
  `regretUpperBound_zero_last_le`, `regretUpperBound_eq_reduced`.

## Source correspondence

Anchored to `main_cdc_latex.tex` (`arXiv:2403.15344v2`):

- Section II (eqs. (1), (3), (4)):
  `IsOptimalInputMap`, `expectedCumulativeRegret`.
- Section III-A (eqs. (5)–(7)):
  `quadraticTaylorIncrement`, `scaledApproxRegret`, `approxRegret`,
  `integral_quadraticTaylorIncrement_eq`.
- Section III-B and Appendix A (eq. (8), eqs. (20)–(21)):
  `gaussianNoiseScore`, `gaussianNoiseScore_eq_div_variance`, `fisherInfo`,
  `expected_sq_score_eq_fisherInfo_increment`.
- Section III-B, Assumption 2 (`\label{as1}`), eqs. (13)–(16):
  `SatisfiesIncrementalInfoAssumptions`, `approxFisherInfo`, `regretUpperBound`,
  `reducedInfoFunc`, `reducedInitInfo`, `approxFisherInfo_ge_zero_second_arg`,
  `approxRegret_le_regretUpperBound`, `regretUpperBound_zero_last_le`,
  `regretUpperBound_eq_reduced`.

## Formalization notes

In `arXiv:2403.15344v2`, the unnumbered display inequality immediately following Assumption 2
(`main_cdc_latex.tex`, line 397) writes strict inequality
`\tilde{\mathbb{I}}_t > \mathbb{I}_0 + \sum_{s=1}^t \mathcal{I}(x_s, 0)`, whereas
Assumption 2 only states weak monotonicity in the second argument; the weak inequality `\ge`
holds in general (`approxFisherInfo_ge_zero_second_arg`) and suffices for the upper bound
`regretUpperBound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators NNReal

namespace Papers.arxiv_2403_15344

/-! ### 1. Problem Setup and Cumulative Regret (`\label{sec:method}`) -/

/-- Policy map `U : ℝ → ℝ` selecting a global minimizer `U θ` of `u ↦ Φ u θ` for each
parameter `θ` (`\eqref{eq:exploit}`, `\eqref{eq:exploit2}`). -/
def IsOptimalInputMap (Φ : ℝ → ℝ → ℝ) (U : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, IsMinOn (fun u ↦ Φ u θ) univ (U θ)

/-- Definitional unfolding of `IsOptimalInputMap`. -/
theorem isOptimalInputMap_def (Φ : ℝ → ℝ → ℝ) (U : ℝ → ℝ) :
    IsOptimalInputMap Φ U = ∀ θ : ℝ, IsMinOn (fun u ↦ Φ u θ) univ (U θ) :=
  rfl

@[simp, grind =] theorem isOptimalInputMap_iff (Φ : ℝ → ℝ → ℝ) (U : ℝ → ℝ) :
    IsOptimalInputMap Φ U ↔ ∀ θ : ℝ, IsMinOn (fun u ↦ Φ u θ) univ (U θ) :=
  Iff.rfl

/-- Expected cumulative regret `\bar{R}` over horizon `T` (`\eqref{eq:regret_alpha}`) for
certainty-equivalence inputs `uStar t` and exploration perturbations `alpha t` under probability
measure `P` at true parameter `θ₀`. -/
def expectedCumulativeRegret {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : ℝ → ℝ → ℝ) (θ₀ u₀Star : ℝ) (T : ℕ) (uStar alpha : Fin T → Ω → ℝ) : ℝ :=
  ∑ t : Fin T, ∫ ω, (Φ (uStar t ω + alpha t ω) θ₀ - Φ u₀Star θ₀) ∂P

/-- Definitional unfolding of `expectedCumulativeRegret`. -/
theorem expectedCumulativeRegret_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Φ : ℝ → ℝ → ℝ) (θ₀ u₀Star : ℝ) (T : ℕ) (uStar alpha : Fin T → Ω → ℝ) :
    expectedCumulativeRegret P Φ θ₀ u₀Star T uStar alpha =
      ∑ t : Fin T, ∫ ω, (Φ (uStar t ω + alpha t ω) θ₀ - Φ u₀Star θ₀) ∂P :=
  rfl

@[simp, grind =] theorem expectedCumulativeRegret_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Φ : ℝ → ℝ → ℝ) (θ₀ u₀Star : ℝ) (T : ℕ) (uStar alpha : Fin T → Ω → ℝ) :
    expectedCumulativeRegret P Φ θ₀ u₀Star T uStar alpha =
      ∑ t : Fin T, ∫ ω, (Φ (uStar t ω + alpha t ω) θ₀ - Φ u₀Star θ₀) ∂P :=
  rfl

/-- Expected cumulative regret is non-negative when `u₀Star` is a global minimizer of `Φ · θ₀`. -/
theorem expectedCumulativeRegret_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Φ : ℝ → ℝ → ℝ} {θ₀ u₀Star : ℝ} (hmin : IsMinOn (fun u ↦ Φ u θ₀) univ u₀Star)
    (T : ℕ) (uStar alpha : Fin T → Ω → ℝ) :
    0 ≤ expectedCumulativeRegret P Φ θ₀ u₀Star T uStar alpha := by
  rw [expectedCumulativeRegret_apply]
  refine Finset.sum_nonneg fun t _ ↦ integral_nonneg fun ω ↦ sub_nonneg.2 ?_
  exact hmin (mem_univ _)

/-! ### 2. Quadratic Taylor Regret Approximation (`\label{subsec_reg}`) -/

/-- Second-order Taylor increment around `u₀Star` with first derivative `J_u` and second
derivative `H_u` (`\eqref{eq:original R}`). -/
def quadraticTaylorIncrement (J_u H_u delta : ℝ) : ℝ :=
  delta * J_u + (H_u / 2) * delta ^ 2

/-- Definitional unfolding of `quadraticTaylorIncrement`. -/
theorem quadraticTaylorIncrement_def (J_u H_u delta : ℝ) :
    quadraticTaylorIncrement J_u H_u delta = delta * J_u + (H_u / 2) * delta ^ 2 :=
  rfl

@[simp, grind =] theorem quadraticTaylorIncrement_apply (J_u H_u delta : ℝ) :
    quadraticTaylorIncrement J_u H_u delta = delta * J_u + (H_u / 2) * delta ^ 2 :=
  rfl

/-- At an interior minimizer where `J_u = 0`, the second-order Taylor increment simplifies to
`(H_u / 2) * ((u_t^* - u_0^*)^2 + 2 (u_t^* - u_0^*) α_t + α_t^2)` (`\eqref{eq:taylor R}`). -/
theorem quadraticTaylorIncrement_zero_grad (H_u u_diff α : ℝ) :
    quadraticTaylorIncrement 0 H_u (u_diff + α) =
      (H_u / 2) * (u_diff ^ 2 + 2 * u_diff * α + α ^ 2) := by
  simp only [quadraticTaylorIncrement_apply]
  ring

/-- Scaled quadratic regret after linearizing `u_t^* - u_0^* ≈ (θ̂_t - θ₀) J_θ`
(`\eqref{eq:exp_R}`, first line). -/
def scaledApproxRegret {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J_θ θ₀ : ℝ) (T : ℕ) (θHat alpha : Fin T → Ω → ℝ) : ℝ :=
  ∑ t : Fin T, ∫ ω,
    ((θHat t ω - θ₀) ^ 2 * J_θ ^ 2 + 2 * (θHat t ω - θ₀) * J_θ * alpha t ω + alpha t ω ^ 2) ∂P

/-- Definitional unfolding of `scaledApproxRegret`. -/
theorem scaledApproxRegret_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J_θ θ₀ : ℝ) (T : ℕ) (θHat alpha : Fin T → Ω → ℝ) :
    scaledApproxRegret P J_θ θ₀ T θHat alpha =
      ∑ t : Fin T, ∫ ω,
        ((θHat t ω - θ₀) ^ 2 * J_θ ^ 2 +
          2 * (θHat t ω - θ₀) * J_θ * alpha t ω + alpha t ω ^ 2) ∂P :=
  rfl

/-- Decoupled approximate regret `\tilde{R}` (`\eqref{eq:exp_R}`, second line) expressed in terms
of estimator mean-squared errors `mse t` and exploration variances `x t`. -/
def approxRegret (J_θ : ℝ) (T : ℕ) (mse x : Fin T → ℝ) : ℝ :=
  J_θ ^ 2 * ∑ t : Fin T, mse t + ∑ t : Fin T, x t

/-- Definitional unfolding of `approxRegret`. -/
theorem approxRegret_def (J_θ : ℝ) (T : ℕ) (mse x : Fin T → ℝ) :
    approxRegret J_θ T mse x = J_θ ^ 2 * ∑ t : Fin T, mse t + ∑ t : Fin T, x t :=
  rfl

@[simp, grind =] theorem approxRegret_apply (J_θ : ℝ) (T : ℕ) (mse x : Fin T → ℝ) :
    approxRegret J_θ T mse x = J_θ ^ 2 * ∑ t : Fin T, mse t + ∑ t : Fin T, x t :=
  rfl

/-- **Exact expectation decoupling (`\eqref{eq:exp_R}`)**: when the exploration perturbation
`alpha t` is independent of the parameter estimate `θHat t`, has zero mean `∫ ω, alpha t ω ∂P = 0`,
and variance `∫ ω, alpha t ω ^ 2 ∂P = x t`, the cross term vanishes and `scaledApproxRegret`
equals `approxRegret`. -/
theorem integral_quadraticTaylorIncrement_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J_θ θ₀ : ℝ) (T : ℕ) (θHat alpha : Fin T → Ω → ℝ) (x : Fin T → ℝ)
    (hindep : ∀ t : Fin T, IndepFun (fun ω ↦ θHat t ω - θ₀) (alpha t) P)
    (hint_est : ∀ t : Fin T, Integrable (fun ω ↦ θHat t ω - θ₀) P)
    (hint_est_sq : ∀ t : Fin T, Integrable (fun ω ↦ (θHat t ω - θ₀) ^ 2) P)
    (hint_alpha : ∀ t : Fin T, Integrable (alpha t) P)
    (hint_alpha_sq : ∀ t : Fin T, Integrable (fun ω ↦ alpha t ω ^ 2) P)
    (hmean : ∀ t : Fin T, ∫ ω, alpha t ω ∂P = 0)
    (hvar : ∀ t : Fin T, ∫ ω, alpha t ω ^ 2 ∂P = x t) :
    scaledApproxRegret P J_θ θ₀ T θHat alpha =
      approxRegret J_θ T (fun t ↦ ∫ ω, (θHat t ω - θ₀) ^ 2 ∂P) x := by
  rw [scaledApproxRegret_def, approxRegret_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 : Integrable (fun ω ↦ (θHat t ω - θ₀) ^ 2 * J_θ ^ 2) P :=
    (hint_est_sq t).mul_const (J_θ ^ 2)
  have hcross_int : Integrable (fun ω ↦ (θHat t ω - θ₀) * alpha t ω) P :=
    (hindep t).integrable_mul (hint_est t) (hint_alpha t)
  have h2 : Integrable (fun ω ↦ 2 * (θHat t ω - θ₀) * J_θ * alpha t ω) P := by
    have : (fun ω ↦ 2 * (θHat t ω - θ₀) * J_θ * alpha t ω) =
        fun ω ↦ (2 * J_θ) * ((θHat t ω - θ₀) * alpha t ω) := by
      ext ω; ring
    rw [this]
    exact hcross_int.const_mul (2 * J_θ)
  have hint_step1 :
      ∫ ω, ((θHat t ω - θ₀) ^ 2 * J_θ ^ 2 +
        2 * (θHat t ω - θ₀) * J_θ * alpha t ω + alpha t ω ^ 2) ∂P =
      (∫ ω, ((θHat t ω - θ₀) ^ 2 * J_θ ^ 2 +
        2 * (θHat t ω - θ₀) * J_θ * alpha t ω) ∂P) +
      ∫ ω, alpha t ω ^ 2 ∂P :=
    integral_add (h1.add h2) (hint_alpha_sq t)
  have hint_step2 :
      ∫ ω, ((θHat t ω - θ₀) ^ 2 * J_θ ^ 2 +
        2 * (θHat t ω - θ₀) * J_θ * alpha t ω) ∂P =
      (∫ ω, (θHat t ω - θ₀) ^ 2 * J_θ ^ 2 ∂P) +
      ∫ ω, 2 * (θHat t ω - θ₀) * J_θ * alpha t ω ∂P :=
    integral_add h1 h2
  have hcross_zero : ∫ ω, 2 * (θHat t ω - θ₀) * J_θ * alpha t ω ∂P = 0 := by
    have hfn : (fun ω ↦ 2 * (θHat t ω - θ₀) * J_θ * alpha t ω) =
        fun ω ↦ (2 * J_θ) * ((θHat t ω - θ₀) * alpha t ω) := by
      ext ω; ring
    have hindep_prod := (hindep t).integral_fun_mul_eq_mul_integral
      (hint_est t).aestronglyMeasurable (hint_alpha t).aestronglyMeasurable
    rw [hfn, integral_const_mul, hindep_prod, hmean t, mul_zero, mul_zero]
  rw [hint_step1, hint_step2, integral_mul_const, hcross_zero, add_zero, hvar t,
    mul_comm (J_θ ^ 2)]

/-! ### 3. Gaussian Score Function and Fisher Information (`\label{subsec:fi}`,
`\label{sec:app1}`) -/

/-- Score contribution `-p_e'(e) / p_e(e)` for zero-mean Gaussian density `gaussianPDFReal 0 v`
(`\label{sec:app1}`, lines 606–628). -/
def gaussianNoiseScore (v : ℝ≥0) (e : ℝ) : ℝ :=
  -(deriv (gaussianPDFReal 0 v) e) / gaussianPDFReal 0 v e

/-- Definitional unfolding of `gaussianNoiseScore`. -/
theorem gaussianNoiseScore_def (v : ℝ≥0) (e : ℝ) :
    gaussianNoiseScore v e = -(deriv (gaussianPDFReal 0 v) e) / gaussianPDFReal 0 v e :=
  rfl

private lemma hasDerivAt_gaussianPDFReal_zero (v : ℝ≥0) (e : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(e / (v : ℝ)) * gaussianPDFReal 0 v e) e := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * (v : ℝ))) (-(e / (v : ℝ))) e := by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * e) e := by
      simpa using hasDerivAt_pow 2 e
    convert hpow.neg.div_const (2 * (v : ℝ)) using 1
    ring
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * (v : ℝ))))
      (Real.exp (-e ^ 2 / (2 * (v : ℝ))) * (-(e / (v : ℝ)))) e :=
    (Real.hasDerivAt_exp _).comp e h1
  have hpdf : gaussianPDFReal 0 v =
      fun x : ℝ ↦ (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
    ext x
    simp [gaussianPDFReal_def]
  rw [hpdf]
  convert hexp.const_mul (√(2 * Real.pi * (v : ℝ)))⁻¹ using 1
  ring

/-- For Gaussian noise with variance `v > 0`, the score function is `-p_e'(e)/p_e(e) = e / v`
(`\label{sec:app1}`, line 628). -/
theorem gaussianNoiseScore_eq_div_variance {v : ℝ≥0} (hv : v ≠ 0) (e : ℝ) :
    gaussianNoiseScore v e = e / (v : ℝ) := by
  rw [gaussianNoiseScore_def, (hasDerivAt_gaussianPDFReal_zero v e).deriv]
  have hne : gaussianPDFReal 0 v e ≠ 0 := ne_of_gt (gaussianPDFReal_pos 0 v e hv)
  field_simp [hne]

/-- Fisher information `\mathbb{I}_t` after `t` observations (`\eqref{eq:Fish_t}`) with prior
information `I₀` and noise variance `σSq`. -/
def fisherInfo {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I₀ σSq : ℝ) (t : ℕ) (dh_dθ : ℕ → Ω → ℝ) : ℝ :=
  I₀ + (1 / σSq) * ∑ s ∈ Finset.range t, ∫ ω, dh_dθ s ω ^ 2 ∂P

/-- Definitional unfolding of `fisherInfo`. -/
theorem fisherInfo_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I₀ σSq : ℝ) (t : ℕ) (dh_dθ : ℕ → Ω → ℝ) :
    fisherInfo P I₀ σSq t dh_dθ =
      I₀ + (1 / σSq) * ∑ s ∈ Finset.range t, ∫ ω, dh_dθ s ω ^ 2 ∂P :=
  rfl

@[simp, grind =] theorem fisherInfo_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I₀ σSq : ℝ) (t : ℕ) (dh_dθ : ℕ → Ω → ℝ) :
    fisherInfo P I₀ σSq t dh_dθ =
      I₀ + (1 / σSq) * ∑ s ∈ Finset.range t, ∫ ω, dh_dθ s ω ^ 2 ∂P :=
  rfl

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s', f i ω) = fun ω ↦ f a ω + ∑ i ∈ s', f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s', f i ω) = fun ω ↦ f a ω + ∑ i ∈ s', f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s'))
      (integrable_finset_sum_fun P s' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Fisher information expectation identity (Appendix A, `main_cdc_latex.tex`, lines 616–633)**:
given zero-mean white Gaussian noise sequence `e_s` with variance `σSq > 0` where `e_s` is
independent of `dh_dθ s` and, for every `r < s`, `e_s` is independent of
`(e_r, dh_dθ r, dh_dθ s)`, the expected squared score
`∫ ω, (∑ s ∈ range t, (e s ω / σSq) * dh_dθ s ω) ^ 2 ∂P` equals
`(1 / σSq) * ∑ s ∈ range t, ∫ ω, dh_dθ s ω ^ 2 ∂P`. -/
theorem expected_sq_score_eq_fisherInfo_increment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {σSq : ℝ} (hσ : 0 < σSq) (t : ℕ) (e dh_dθ : ℕ → Ω → ℝ)
    (hmean_e : ∀ s, ∫ ω, e s ω ∂P = 0)
    (hvar_e : ∀ s, ∫ ω, e s ω ^ 2 ∂P = σSq)
    (hindep_diag : ∀ s, IndepFun (fun ω ↦ e s ω ^ 2) (fun ω ↦ dh_dθ s ω ^ 2) P)
    (hindep_off : ∀ r s, r < s →
      IndepFun (fun ω ↦ e r ω * dh_dθ r ω * dh_dθ s ω) (e s) P)
    (hint_e : ∀ s, Integrable (e s) P)
    (hint_e_sq : ∀ s, Integrable (fun ω ↦ e s ω ^ 2) P)
    (hint_dh_sq : ∀ s, Integrable (fun ω ↦ dh_dθ s ω ^ 2) P)
    (hint_triple : ∀ r s, r < s →
      Integrable (fun ω ↦ e r ω * dh_dθ r ω * dh_dθ s ω) P)
    (hint_cross : ∀ r s, Integrable (fun ω ↦ (e r ω / σSq) * dh_dθ r ω *
      ((e s ω / σSq) * dh_dθ s ω)) P) :
    ∫ ω, (∑ s ∈ Finset.range t, (e s ω / σSq) * dh_dθ s ω) ^ 2 ∂P =
      (1 / σSq) * ∑ s ∈ Finset.range t, ∫ ω, dh_dθ s ω ^ 2 ∂P := by
  have hσ_ne : σSq ≠ 0 := ne_of_gt hσ
  have hsq_expand : (fun ω ↦ (∑ s ∈ Finset.range t, (e s ω / σSq) * dh_dθ s ω) ^ 2) =
      fun ω ↦ ∑ r ∈ Finset.range t, ∑ s ∈ Finset.range t,
        (e r ω / σSq) * dh_dθ r ω * ((e s ω / σSq) * dh_dθ s ω) := by
    ext ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hsq_expand, integral_finset_sum_fun P _ (fun r _ ↦
    integrable_finset_sum_fun P _ (fun s _ ↦ hint_cross r s))]
  have hinner : ∀ r ∈ Finset.range t,
      (∫ ω, ∑ s ∈ Finset.range t,
        (e r ω / σSq) * dh_dθ r ω * ((e s ω / σSq) * dh_dθ s ω) ∂P) =
      (1 / σSq) * ∫ ω, dh_dθ r ω ^ 2 ∂P := by
    intro r hr
    rw [integral_finset_sum_fun P _ (fun s _ ↦ hint_cross r s),
      Finset.sum_eq_single r (fun s hs hne ↦ ?_) (fun hnot ↦ absurd hr hnot)]
    · have hdiag_fn : (fun ω ↦ (e r ω / σSq) * dh_dθ r ω * ((e r ω / σSq) * dh_dθ r ω)) =
          fun ω ↦ (1 / σSq ^ 2) * (e r ω ^ 2 * dh_dθ r ω ^ 2) := by
        ext ω; field_simp [hσ_ne]
      rw [hdiag_fn, integral_const_mul,
        (hindep_diag r).integral_fun_mul_eq_mul_integral
          (hint_e_sq r).aestronglyMeasurable (hint_dh_sq r).aestronglyMeasurable,
        hvar_e r]
      field_simp [hσ_ne]
    · rcases lt_or_gt_of_ne hne with hsr | hrs
      · have hfn : (fun ω ↦ (e r ω / σSq) * dh_dθ r ω * ((e s ω / σSq) * dh_dθ s ω)) =
            fun ω ↦ (1 / σSq ^ 2) * ((e s ω * dh_dθ s ω * dh_dθ r ω) * e r ω) := by
          ext ω; field_simp [hσ_ne]
        rw [hfn, integral_const_mul,
          (hindep_off s r hsr).integral_fun_mul_eq_mul_integral
            (hint_triple s r hsr).aestronglyMeasurable (hint_e r).aestronglyMeasurable,
          hmean_e r, mul_zero, mul_zero]
      · have hfn : (fun ω ↦ (e r ω / σSq) * dh_dθ r ω * ((e s ω / σSq) * dh_dθ s ω)) =
            fun ω ↦ (1 / σSq ^ 2) * ((e r ω * dh_dθ r ω * dh_dθ s ω) * e s ω) := by
          ext ω; field_simp [hσ_ne]
        rw [hfn, integral_const_mul,
          (hindep_off r s hrs).integral_fun_mul_eq_mul_integral
            (hint_triple r s hrs).aestronglyMeasurable (hint_e s).aestronglyMeasurable,
          hmean_e s, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-! ### 4. Incremental Information Assumptions and Regret Upper Bound (Assumption 2) -/

/-- **Assumption 2 (`\label{as1}`)**: the incremental information function `I : ℝ → ℝ → ℝ`
is non-negative on `[0, ∞) × [0, ∞)`, monotonically increasing and convex in its first argument
on `[0, ∞)`, and monotonically increasing in its second argument on `[0, ∞)`. -/
def SatisfiesIncrementalInfoAssumptions (I : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ici (0 : ℝ), ∀ v ∈ Ici (0 : ℝ), 0 ≤ I x v) ∧
  (∀ v ∈ Ici (0 : ℝ), MonotoneOn (fun x ↦ I x v) (Ici (0 : ℝ))) ∧
  (∀ v ∈ Ici (0 : ℝ), ConvexOn ℝ (Ici (0 : ℝ)) (fun x ↦ I x v)) ∧
  (∀ x ∈ Ici (0 : ℝ), MonotoneOn (fun v ↦ I x v) (Ici (0 : ℝ)))

/-- Definitional unfolding of `SatisfiesIncrementalInfoAssumptions`. -/
theorem satisfiesIncrementalInfoAssumptions_def (I : ℝ → ℝ → ℝ) :
    SatisfiesIncrementalInfoAssumptions I =
      ((∀ x ∈ Ici (0 : ℝ), ∀ v ∈ Ici (0 : ℝ), 0 ≤ I x v) ∧
       (∀ v ∈ Ici (0 : ℝ), MonotoneOn (fun x ↦ I x v) (Ici (0 : ℝ))) ∧
       (∀ v ∈ Ici (0 : ℝ), ConvexOn ℝ (Ici (0 : ℝ)) (fun x ↦ I x v)) ∧
       (∀ x ∈ Ici (0 : ℝ), MonotoneOn (fun v ↦ I x v) (Ici (0 : ℝ)))) :=
  rfl

@[simp, grind =] theorem satisfiesIncrementalInfoAssumptions_iff (I : ℝ → ℝ → ℝ) :
    SatisfiesIncrementalInfoAssumptions I ↔
      (∀ x ∈ Ici (0 : ℝ), ∀ v ∈ Ici (0 : ℝ), 0 ≤ I x v) ∧
      (∀ v ∈ Ici (0 : ℝ), MonotoneOn (fun x ↦ I x v) (Ici (0 : ℝ))) ∧
      (∀ v ∈ Ici (0 : ℝ), ConvexOn ℝ (Ici (0 : ℝ)) (fun x ↦ I x v)) ∧
      (∀ x ∈ Ici (0 : ℝ), MonotoneOn (fun v ↦ I x v) (Ici (0 : ℝ))) :=
  Iff.rfl

/-- Approximate Fisher information `\tilde{\mathbb{I}}_t` (`\eqref{eq:I_at_t}`) at step `t`
given initial information `I₀`, exploration variances `x`, and prior variances `v`. -/
def approxFisherInfo (I : ℝ → ℝ → ℝ) (I₀ : ℝ) (x v : ℕ → ℝ) (t : ℕ) : ℝ :=
  I₀ + ∑ s ∈ Finset.range t, I (x s) (v s)

/-- Definitional unfolding of `approxFisherInfo`. -/
theorem approxFisherInfo_def (I : ℝ → ℝ → ℝ) (I₀ : ℝ) (x v : ℕ → ℝ) (t : ℕ) :
    approxFisherInfo I I₀ x v t = I₀ + ∑ s ∈ Finset.range t, I (x s) (v s) :=
  rfl

@[simp, grind =] theorem approxFisherInfo_apply (I : ℝ → ℝ → ℝ) (I₀ : ℝ) (x v : ℕ → ℝ) (t : ℕ) :
    approxFisherInfo I I₀ x v t = I₀ + ∑ s ∈ Finset.range t, I (x s) (v s) :=
  rfl

/-- Regret upper bound `R_{ub}` (`\eqref{eq:regret_ub}`) over horizon `T`. -/
def regretUpperBound (I : ℝ → ℝ → ℝ) (J_θ I₀ : ℝ) (T : ℕ) (x : ℕ → ℝ) : ℝ :=
  J_θ ^ 2 / I₀ +
    ∑ t ∈ Finset.Ico 1 T, J_θ ^ 2 / (I₀ + ∑ s ∈ Finset.range t, I (x s) 0) +
    ∑ t ∈ Finset.range T, x t

/-- Definitional unfolding of `regretUpperBound`. -/
theorem regretUpperBound_def (I : ℝ → ℝ → ℝ) (J_θ I₀ : ℝ) (T : ℕ) (x : ℕ → ℝ) :
    regretUpperBound I J_θ I₀ T x =
      J_θ ^ 2 / I₀ +
        ∑ t ∈ Finset.Ico 1 T, J_θ ^ 2 / (I₀ + ∑ s ∈ Finset.range t, I (x s) 0) +
        ∑ t ∈ Finset.range T, x t :=
  rfl

/-- Reduced single-argument information function `i(x) = I(x, 0) / J_θ^2`
(`main_cdc_latex.tex`, line 407). -/
def reducedInfoFunc (I : ℝ → ℝ → ℝ) (J_θ x : ℝ) : ℝ :=
  I x 0 / J_θ ^ 2

/-- Definitional unfolding of `reducedInfoFunc`. -/
theorem reducedInfoFunc_def (I : ℝ → ℝ → ℝ) (J_θ : ℝ) :
    reducedInfoFunc I J_θ = fun x ↦ I x 0 / J_θ ^ 2 :=
  rfl

@[simp, grind =] theorem reducedInfoFunc_apply (I : ℝ → ℝ → ℝ) (J_θ x : ℝ) :
    reducedInfoFunc I J_θ x = I x 0 / J_θ ^ 2 :=
  rfl

/-- Reduced initial information `i₀ = I₀ / J_θ^2` (`main_cdc_latex.tex`, line 409). -/
def reducedInitInfo (I₀ J_θ : ℝ) : ℝ :=
  I₀ / J_θ ^ 2

/-- Definitional unfolding of `reducedInitInfo`. -/
theorem reducedInitInfo_def (I₀ J_θ : ℝ) :
    reducedInitInfo I₀ J_θ = I₀ / J_θ ^ 2 :=
  rfl

@[simp, grind =] theorem reducedInitInfo_apply (I₀ J_θ : ℝ) :
    reducedInitInfo I₀ J_θ = I₀ / J_θ ^ 2 :=
  rfl

/-- Under Assumption 2 (`\label{as1}`), evaluating the second argument of `I` at `0` lower-bounds
the approximate Fisher information (Section III-B, unnumbered display after Assumption 2,
corrected to weak inequality `≥`). -/
theorem approxFisherInfo_ge_zero_second_arg {I : ℝ → ℝ → ℝ}
    (hI : SatisfiesIncrementalInfoAssumptions I) (I₀ : ℝ) {x v : ℕ → ℝ}
    (hx : ∀ s, 0 ≤ x s) (hv : ∀ s, 0 ≤ v s) (t : ℕ) :
    I₀ + ∑ s ∈ Finset.range t, I (x s) 0 ≤ approxFisherInfo I I₀ x v t := by
  rw [approxFisherInfo_apply]
  gcongr with s _
  exact hI.2.2.2 (x s) (hx s) (le_refl 0) (hv s) (hv s)

/-- Under Assumption 2 (`\label{as1}`) and `I₀ > 0`, the approximate regret (eq. (14))
is bounded above by `regretUpperBound` (eq. (15)). -/
theorem approxRegret_le_regretUpperBound {I : ℝ → ℝ → ℝ}
    (hI : SatisfiesIncrementalInfoAssumptions I) {I₀ : ℝ} (hI₀ : 0 < I₀) (J_θ : ℝ)
    (T : ℕ) {x v : ℕ → ℝ} (hx : ∀ s, 0 ≤ x s) (hv : ∀ s, 0 ≤ v s) :
    J_θ ^ 2 / I₀ +
      ∑ t ∈ Finset.Ico 1 T, J_θ ^ 2 / approxFisherInfo I I₀ x v t +
      ∑ t ∈ Finset.range T, x t ≤
    regretUpperBound I J_θ I₀ T x := by
  rw [regretUpperBound_def]
  have hsum :
      ∑ t ∈ Finset.Ico 1 T, J_θ ^ 2 / approxFisherInfo I I₀ x v t ≤
      ∑ t ∈ Finset.Ico 1 T, J_θ ^ 2 / (I₀ + ∑ s ∈ Finset.range t, I (x s) 0) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hpos : 0 < I₀ + ∑ s ∈ Finset.range t, I (x s) 0 :=
      add_pos_of_pos_of_nonneg hI₀
        (Finset.sum_nonneg fun s _ ↦ hI.1 (x s) (hx s) 0 (le_refl 0))
    exact div_le_div_of_nonneg_left (sq_nonneg J_θ) hpos
      (approxFisherInfo_ge_zero_second_arg hI I₀ hx hv t)
  linarith

/-- Setting the terminal exploration variance `x (T - 1) = 0` never increases
`regretUpperBound` (`main_cdc_latex.tex`, line 408). -/
theorem regretUpperBound_zero_last_le (I : ℝ → ℝ → ℝ) (J_θ I₀ : ℝ) {T : ℕ} (hT : 1 ≤ T)
    {x : ℕ → ℝ} (hx_last : 0 ≤ x (T - 1)) :
    regretUpperBound I J_θ I₀ T (Function.update x (T - 1) 0) ≤
      regretUpperBound I J_θ I₀ T x := by
  rw [regretUpperBound_def, regretUpperBound_def]
  have hsum_eq :
      ∑ t ∈ Finset.Ico 1 T,
        J_θ ^ 2 / (I₀ + ∑ s ∈ Finset.range t, I (Function.update x (T - 1) 0 s) 0) =
      ∑ t ∈ Finset.Ico 1 T, J_θ ^ 2 / (I₀ + ∑ s ∈ Finset.range t, I (x s) 0) := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    congr 2
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hlt : s < T - 1 := by
      have ht_lt : t < T := (Finset.mem_Ico.1 ht).2
      have hs_lt : s < t := Finset.mem_range.1 hs
      omega
    rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
  rw [hsum_eq]
  have hmem : T - 1 ∈ Finset.range T := Finset.mem_range.2 (by omega)
  have hlin : ∑ t ∈ Finset.range T, Function.update x (T - 1) 0 t ≤
      ∑ t ∈ Finset.range T, x t := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    by_cases h : t = T - 1
    · subst h; simp [hx_last]
    · simp [Function.update_of_ne h]
  linarith

/-- Reduced information function `reducedInfoFunc I J_θ` inherits non-negativity, monotonicity,
and convexity on `[0, ∞)` from Assumption 2 (`main_cdc_latex.tex`, line 407). -/
theorem reducedInfoFunc_properties {I : ℝ → ℝ → ℝ}
    (hI : SatisfiesIncrementalInfoAssumptions I) (J_θ : ℝ) :
    (∀ x ∈ Ici (0 : ℝ), 0 ≤ reducedInfoFunc I J_θ x) ∧
    MonotoneOn (reducedInfoFunc I J_θ) (Ici (0 : ℝ)) ∧
    ConvexOn ℝ (Ici (0 : ℝ)) (reducedInfoFunc I J_θ) := by
  refine ⟨fun x hx ↦ div_nonneg (hI.1 x hx 0 (le_refl 0)) (sq_nonneg J_θ),
    fun x hx y hy hxy ↦ div_le_div_of_nonneg_right (hI.2.1 0 (le_refl 0) hx hy hxy) (sq_nonneg J_θ),
    ?_⟩
  have hconv := hI.2.2.1 0 (le_refl 0)
  have hmul := hconv.smul (inv_nonneg.2 (sq_nonneg J_θ))
  convert hmul using 1
  ext x
  simp [reducedInfoFunc_apply, div_eq_inv_mul]

/-- Rewriting `regretUpperBound` in terms of `i₀ = I₀ / J_θ^2` and `i(x) = I(x, 0) / J_θ^2`
when `x (T - 1) = 0` (`\eqref{eq:final R}`). -/
theorem regretUpperBound_eq_reduced (I : ℝ → ℝ → ℝ) {J_θ : ℝ} (hJ : J_θ ≠ 0) (I₀ : ℝ)
    {T : ℕ} (hT : 1 ≤ T) {x : ℕ → ℝ} (hx_last : x (T - 1) = 0) :
    regretUpperBound I J_θ I₀ T x =
      1 / reducedInitInfo I₀ J_θ +
        ∑ t ∈ Finset.Ico 1 T,
          1 / (reducedInitInfo I₀ J_θ + ∑ s ∈ Finset.range t, reducedInfoFunc I J_θ (x s)) +
        ∑ t ∈ Finset.range (T - 1), x t := by
  have hJ2 : J_θ ^ 2 ≠ 0 := pow_ne_zero 2 hJ
  rw [regretUpperBound_def]
  have hfirst : J_θ ^ 2 / I₀ = 1 / reducedInitInfo I₀ J_θ := by
    simp only [reducedInitInfo_apply]
    field_simp [hJ2]
  have hsum_terms :
      ∑ t ∈ Finset.Ico 1 T, J_θ ^ 2 / (I₀ + ∑ s ∈ Finset.range t, I (x s) 0) =
      ∑ t ∈ Finset.Ico 1 T,
        1 / (reducedInitInfo I₀ J_θ + ∑ s ∈ Finset.range t, reducedInfoFunc I J_θ (x s)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [reducedInitInfo_apply, reducedInfoFunc_apply, ← Finset.sum_div]
    field_simp [hJ2]
  have hlin : ∑ t ∈ Finset.range T, x t = ∑ t ∈ Finset.range (T - 1), x t := by
    have hsplit : T = (T - 1) + 1 := by omega
    conv_lhs => rw [hsplit, Finset.sum_range_succ, hx_last, add_zero]
  rw [hfirst, hsum_terms, hlin]

end Papers.arxiv_2403_15344
