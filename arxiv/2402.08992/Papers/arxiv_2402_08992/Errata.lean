module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Variance Reduction and Low
   Sample Complexity in Stochastic Optimization via Proximal Point Method", arXiv:2402.08992v3,
   https://arxiv.org/abs/2402.08992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08992.ProximalSubproblem

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

import all Papers.arxiv_2402_08992.Concentration

/-!
# Formalization Notes: Pseudometric d_h, RGE Expectation, and Theorem 6.2 Stepsize Floor

This module formalizes three mathematical discrepancies in `arXiv:2402.08992v3`
(`paper_ver3.tex`) under all standing assumptions `(A1)`–`(A5)`:

1. **Surrogate distance `d_h` is a pseudometric, not a metric** (Step 4 of Algorithm 3
   `\label{alg:PB}`, line 688, and Lemma A.1 `\label{lem:dh}`, lines 1021–1040):
   The function `d_h(x, y) := |h(x) - h(y) + \langle \bar{s}(\tilde{w}) + (\tilde{w} - \bar{z})/
   \lambda, x - y \rangle|` satisfies nonnegativity, `d_h(x, x) = 0`, symmetry, and the triangle
   inequality (and is therefore a pseudometric, which suffices for Lemma B.1), but fails
   definiteness (`d_h(x, y) = 0 \implies x = y`). On `errataExampleProblem` (`d = 2`,
   `\mathrm{dom}\, h = \{x \in \mathbb{R}^2 : \|x\| \le 1\}`, `h \equiv 0`), the distinct points
   `x = 0` and `y = e_2` satisfy `d_h(x, y) = 0`.

2. **Data-dependent RGE selection violates `\mathbb{E}[\bar{s}_{j^*}(x)] = \nabla f(x)`**
   (Lemma C.1 `\label{lem:RGE}`, lines 1186, 1191, and Proposition 5.1 `\label{prop:boost}`,
   line 788):
   On `rgeErrataProblem` (`d = 1`, `\mathrm{dom}\, h = [-1, 1]`, `f(x) = \frac{1}{2}\|x\|^2`,
   `h \equiv 0`, `\mu = 1`, `L = 2`, `\sigma = 3`, `D = 2`, `P = (7/8)\delta_{\mathrm{false}} +
   (1/8)\delta_{\mathrm{true}}`) at `x = 0` (`\nabla f(0) = 0`) with `n = 4` independent blocks of
   size `q = 1`, for every selector `j^* \in \mathcal{J}` (`rgeIndexSet`),
   `\mathbb{E}[(\bar{s}_{j^*}(0))_1] \le -189/512 < 0`, so
   `\mathbb{E}[\bar{s}_{j^*}(0)] \ne \nabla f(0)` (`rge_false_expectation_counterexample`).

3. **Stepsize floor in `\eqref{def:tau}` prevents `\eqref{ineq:tau}` and falsifies literal
   Theorem 6.2** (`\label{thm:main}`, lines 903–968; propagated to Theorem 6.3
   `\label{thm:sample}`, lines 972–994):
   Under the PSS stepsize condition `\alpha \ge \frac{I/2 + \lambda L}{1 + I/2 + \lambda L}`,
   `\alpha^I > e^{-2}` holds uniformly for all `I \ge 1`, `\lambda > 0`,
   `L > 0`, and `\alpha < 1` (`pssStepsize_pow_gt_exp_neg_two`). Hence `\eqref{ineq:tau}`
   (`\alpha^I(\sigma D + LD^2/2) + \lambda\sigma^2/I \le \varepsilon/\kappa`) is unsatisfiable
   whenever `0 < \varepsilon < \kappa (\sigma D + LD^2/2) e^{-2}`, even when `\sigma = 0`
   (`pssStepsize_ineq_tau_false`). Moreover, on the concrete 1D deterministic (`\sigma = 0`)
   instance `errataMainExampleProblem` (`\mu = 1`, `L = 2`, `\kappa = 2 > 1`, `D = 2`,
   `x_* = 0`, `\phi_* = 0`), for every `K, I, n, q \ge 1`, `\lambda = 3I`, and
   `\alpha = \frac{I/2 + 2\lambda}{1 + I/2 + 2\lambda}`, every execution of Algorithm 1 starting
   from `\bar{z}_0 = e_1` oscillates as
   `(\bar{z}_k, \bar{w}_k) = ((-1)^k e_1, (-1)^k e_1)` with `\phi(\bar{w}_k) - \phi_* = 1/2`
   for all `1 \le k \le K`, falsifying `\mathbb{P}(\min_{1 \le k \le K} \phi(\bar{w}_k) -
   \phi_* \le \varepsilon) \ge 1 - p` for all `\varepsilon < 1/2` and `p \in (0, 1)`
   (`thm_main_literal_counterexample`).

## Main declarations

- `Papers.arxiv_2402_08992.surrogateDist`: The surrogate distance `d_h(x, y)` from Step 4 of
  Algorithm 3.
- `Papers.arxiv_2402_08992.surrogateDist_nonneg`,
  `Papers.arxiv_2402_08992.surrogateDist_self`,
  `Papers.arxiv_2402_08992.surrogateDist_symm`,
  `Papers.arxiv_2402_08992.surrogateDist_triangle`: Pseudometric properties of `d_h`
  (`\label{lem:dh}` repaired).
- `Papers.arxiv_2402_08992.twoPointProb`,
  `Papers.arxiv_2402_08992.errataExampleProblem`,
  `Papers.arxiv_2402_08992.surrogateDist_not_metric_counterexample`: Concrete 2D counterexample
  showing `d_h` is not a metric.
- `Papers.arxiv_2402_08992.rgeErrataProb`,
  `Papers.arxiv_2402_08992.rgeErrataProblem`,
  `Papers.arxiv_2402_08992.rge_false_expectation_counterexample`: Concrete 1D counterexample
  showing `\mathbb{E}[\bar{s}_{j^*}(x)] \ne \nabla f(x)` for data-dependent RGE selection.
- `Papers.arxiv_2402_08992.pssStepsize_pow_gt_exp_neg_two`,
  `Papers.arxiv_2402_08992.pssStepsize_ineq_tau_false`: Uniform lower bound `\exp(-2) < \alpha^I`
  under `\eqref{def:tau}` and unsatisfiability of `\eqref{ineq:tau}` for small `\varepsilon`.
- `Papers.arxiv_2402_08992.errataMainExampleProblem`,
  `Papers.arxiv_2402_08992.sppmIterates`,
  `Papers.arxiv_2402_08992.thm_main_literal_counterexample`: Concrete 1D deterministic
  counterexample to literal Theorem 6.2.

## Source correspondence

- `paper_ver3.tex` (`\label{alg:PPM}` line 169,
  `\label{alg:PSS}` line 199, `\label{alg:PB}` line 681, `\label{prop:boost}` line 788,
  `\label{thm:main}` lines 903–968, `\label{thm:sample}` lines 972–994, `\label{lem:dh}` lines
  1021–1040, `\label{lem:RGE}` lines 1186, 1191):
  - `\label{lem:dh}`: `Papers.arxiv_2402_08992.surrogateDist_nonneg`,
    `Papers.arxiv_2402_08992.surrogateDist_self`,
    `Papers.arxiv_2402_08992.surrogateDist_symm`,
    `Papers.arxiv_2402_08992.surrogateDist_triangle`, and counterexample
    `Papers.arxiv_2402_08992.surrogateDist_not_metric_counterexample`.
  - `\label{lem:RGE}`, `\label{prop:boost}`:
    `Papers.arxiv_2402_08992.rge_false_expectation_counterexample`.
  - `\label{thm:main}`, `\label{thm:sample}`:
    `Papers.arxiv_2402_08992.pssStepsize_pow_gt_exp_neg_two`,
    `Papers.arxiv_2402_08992.pssStepsize_ineq_tau_false`, and counterexample
    `Papers.arxiv_2402_08992.thm_main_literal_counterexample`.

## Formalization notes

- Lemma A.1 (`\label{lem:dh}`, `paper_ver3.tex` lines 1021–1023 in `arXiv:2402.08992v3`) asserts
  that `d_h(\cdot, \cdot)` is a metric, whereas its proof (lines 1031–1039) establishes only the
  pseudometric axioms. For `d = 2`, `\mathrm{dom}\, h = \{x \in \mathbb{R}^2 : \|x\| \le 1\}`,
  `h \equiv 0`, and direction `v = e_1`, the distinct points `x = 0` and `y = e_2` satisfy
  `d_h(x, y) = 0`.
- Lemma C.1 (`\label{lem:RGE}`, `paper_ver3.tex` lines 1186, 1191 in `arXiv:2402.08992v3`) and
  Proposition 5.1 (`\label{prop:boost}`, line 788) write `\mathbb{E}[\bar{s}_{j^*}(x)] = \nabla
  f(x)` for the STS-selected block index `j^* \in \mathcal{J}`. Because `j^*` depends on all `n`
  blocks, `\bar{s}_{j^*}(x)` is biased in general: on `rgeErrataProblem` (`n = 4`, `q = 1`,
  `x = 0`), `\nabla f(0) = 0` while `\mathbb{E}[(\bar{s}_{j^*}(0))_1] \le -189/512 < 0` for
  every selector `j^* \in \mathcal{J}`.
- Theorem 6.2 (`\label{thm:main}`, `paper_ver3.tex` lines 903–968 in `arXiv:2402.08992v3`, and
  consequently Theorem 6.3 `\label{thm:sample}`, lines 972–994) assumes
  `\alpha \ge \frac{I/2 + \lambda L}{1 + I/2 + \lambda L}` while claiming
  that choosing
  `I = \mathcal{O}(\max\{\kappa \log(\kappa/\varepsilon), \kappa \sigma^2 / (\mu \varepsilon)\})`
  enforces `\alpha^I(\sigma D + LD^2/2) + \lambda\sigma^2/I \le \varepsilon/\kappa` and
  `\mathbb{P}(\min_{1 \le k \le K} \phi(\bar{w}_k) - \phi_* \le
  \varepsilon) \ge 1 - p` for all `\varepsilon > 0`. Because `\alpha^I > e^{-2}` for every
  `I \ge 1`, `\eqref{ineq:tau}` cannot hold for small `\varepsilon`, and on the 1D deterministic
  instance `errataMainExampleProblem` (`\mu = 1, L = 2, \sigma = 0, D = 2`) with `\lambda = 3I`
  and `\bar{z}_0 = e_1`, SPPM oscillates between `e_1` and `-e_1` with constant objective gap
  `1/2` for all `K, I, n, q \ge 1`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2402_08992

attribute [local instance] CompositeObjective.isProbabilityMeasure_P
/-- The surrogate distance
`d_h(x, y) = |h(x) - h(y) + \langle \bar{s}(\tilde{w}) + (\tilde{w} - \bar{z})/\lambda,
x - y \rangle|` in Step 4 of Algorithm 3. -/
@[expose] noncomputable def surrogateDist {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (zBar wTilde sBar x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  |h x - h y + ⟪sBar + (1 / lam) • (wTilde - zBar), x - y⟫_ℝ|

theorem surrogateDist_def {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (zBar wTilde sBar x y : EuclideanSpace ℝ (Fin d)) :
    surrogateDist h lam zBar wTilde sBar x y =
      |h x - h y + ⟪sBar + (1 / lam) • (wTilde - zBar), x - y⟫_ℝ| := rfl

@[simp]
theorem surrogateDist_nonneg {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (zBar wTilde sBar x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ surrogateDist h lam zBar wTilde sBar x y :=
  abs_nonneg _

@[simp]
theorem surrogateDist_self {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (zBar wTilde sBar x : EuclideanSpace ℝ (Fin d)) :
    surrogateDist h lam zBar wTilde sBar x x = 0 := by
  simp [surrogateDist_def]

/-- Symmetry of the surrogate distance `d_h(x, y) = d_h(y, x)`. -/
theorem surrogateDist_symm {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (zBar wTilde sBar x y : EuclideanSpace ℝ (Fin d)) :
    surrogateDist h lam zBar wTilde sBar x y = surrogateDist h lam zBar wTilde sBar y x := by
  rw [surrogateDist_def, surrogateDist_def, ← abs_neg]
  congr 1
  have hsub : y - x = -(x - y) := (neg_sub x y).symm
  rw [hsub, inner_neg_right]
  ring

/-- Triangle inequality for the surrogate distance `d_h`. -/
theorem surrogateDist_triangle {d : ℕ} (h : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (zBar wTilde sBar x y z : EuclideanSpace ℝ (Fin d)) :
    surrogateDist h lam zBar wTilde sBar x z ≤
      surrogateDist h lam zBar wTilde sBar x y + surrogateDist h lam zBar wTilde sBar y z := by
  rw [surrogateDist_def, surrogateDist_def, surrogateDist_def]
  have hid : h x - h z + ⟪sBar + (1 / lam) • (wTilde - zBar), x - z⟫_ℝ =
      (h x - h y + ⟪sBar + (1 / lam) • (wTilde - zBar), x - y⟫_ℝ) +
        (h y - h z + ⟪sBar + (1 / lam) • (wTilde - zBar), y - z⟫_ℝ) := by
    have hvec : x - z = (x - y) + (y - z) := by abel
    rw [hvec, inner_add_right]
    ring
  rw [hid]
  exact abs_add_le _ _

private lemma half_norm_sq_strongConvex_one {d : ℕ} :
    StrongConvexOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (1 : ℝ)
      (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  refine ⟨convex_closedBall 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    have hsub_sq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right, conj_trivial]
    have hab1 : a = 1 - b := by linarith
    have hba1 : b = 1 - a := by linarith
    calc
      a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
          ((a * ‖x‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫_ℝ)) + (b * ‖y‖) ^ 2)
      _ = a * (1 - a) * ‖x‖ ^ 2 + b * (1 - b) * ‖y‖ ^ 2 - 2 * a * b * ⟪x, y⟫_ℝ := by ring
      _ = a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by rw [← hab1, ← hba1]; ring
      _ = a * b * ‖x - y‖ ^ 2 := by rw [← hsub_sq]
  simp only [smul_eq_mul]
  have := congrArg (fun t ↦ (1 / 2 : ℝ) * t) hid
  linarith

private lemma half_norm_sq_hasGradientAt {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  rw [hasGradientAt_iff_tendsto]
  have hid : ∀ y : EuclideanSpace ℝ (Fin d),
      (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, y - x⟫_ℝ =
        (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
    intro y
    have hy : y = (y - x) + x := by abel
    calc
      (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, y - x⟫_ℝ
        = (1 / 2 : ℝ) * ‖(y - x) + x‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, y - x⟫_ℝ := by
            rw [← hy]
      _ = (1 / 2 : ℝ) * (‖y - x‖ ^ 2 + 2 * ⟪y - x, x⟫_ℝ + ‖x‖ ^ 2) -
            (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, y - x⟫_ℝ := by
            rw [norm_add_sq_real]
      _ = (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
            rw [real_inner_comm (y - x) x]
            ring
  have hsimp : (fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖y - x‖⁻¹ * ‖(1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, y - x⟫_ℝ‖) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - x‖ := by
    ext y
    rw [hid y, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hyx : y = x
    · simp [hyx]
    · have hpos : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
      field_simp
  rw [hsimp]
  have h0 : Filter.Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - x‖)
      (nhds x) (nhds ((1 / 2 : ℝ) * ‖x - x‖)) :=
    (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto x
  simpa using h0

private lemma unitBall_diam {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall 0 1) (hy : y ∈ Metric.closedBall 0 1) :
    ‖x - y‖ ≤ 2 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  calc
    ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ 1 + 1 := add_le_add hx hy
    _ = 2 := by norm_num

section

/-- Uniform two-point probability measure on `Bool` assigning mass `1/2` to each outcome. -/
@[expose] noncomputable def twoPointProb : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

local instance instIsProbabilityMeasureTwoPointProb : IsProbabilityMeasure twoPointProb where
  measure_univ := by
    simp only [twoPointProb, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

private lemma integral_twoPointProb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool → E) :
    ∫ b, g b ∂twoPointProb = (1 / 2 : ℝ) • (g true + g false) := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  simp only [twoPointProb]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_add]

private noncomputable def errataF (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + (if b then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) * x 0

private noncomputable def errataS (x : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  x + (if b then (1 / 2 : ℝ) else (-1 / 2 : ℝ)) • EuclideanSpace.single 0 1

/-- Concrete two-dimensional stochastic composite problem satisfying all standing assumptions
`(A1)`–`(A5)` with `\mathrm{dom}\, h = \{x \in \mathbb{R}^2 : \|x\| \le 1\}`,
`f(x) = \frac{1}{2}\|x\|^2`, `h(x) = 0`, `\mu = 1`, `L = 2`, `\sigma = 1`, and `D = 2`. -/
noncomputable def errataExampleProblem : CompositeObjective 2 Bool where
  f := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  h := fun _ ↦ 0
  domH := Metric.closedBall 0 1
  gradF := fun x ↦ x
  F := errataF
  s := errataS
  P := twoPointProb
  μ := 1
  L := 2
  σ := 1
  D := 2
  isProbabilityMeasure_P := inferInstance
  mu_pos := zero_lt_one
  L_pos := zero_lt_two
  sigma_nonneg := zero_le_one
  D_pos := zero_lt_two
  domH_nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  domH_closed := Metric.isClosed_closedBall
  domH_convex := convex_closedBall 0 1
  h_lsc := continuousOn_const.lowerSemicontinuousOn
  h_convex := convexOn_const 0 (convex_closedBall 0 1)
  f_strongConvex := half_norm_sq_strongConvex_one
  f_hasGradientAt := fun x _ ↦ half_norm_sq_hasGradientAt x
  gradF_lipschitz := fun x _ y _ ↦ by linarith [norm_nonneg (x - y)]
  domH_diam := fun _ hx _ hy ↦ unitBall_diam hx hy
  oracleF_unbiased := fun x _ ↦ by
    rw [integral_twoPointProb]
    simp only [errataF, ↓reduceIte, Bool.false_eq_true, smul_eq_mul]
    ring
  oracleS_unbiased := fun x _ ↦ by
    rw [integral_twoPointProb]
    simp only [errataS, ↓reduceIte, Bool.false_eq_true]
    module
  oracleS_variance := fun x _ ↦ by
    rw [integral_twoPointProb]
    have hnorm : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by
      simp [PiLp.norm_single]
    simp only [errataS, add_sub_cancel_left, ↓reduceIte, Bool.false_eq_true, norm_smul,
      Real.norm_eq_abs, hnorm, mul_one, smul_eq_mul]
    norm_num
  oracleF_meas :=
    (measurable_const.mul (measurable_fst.norm.pow_const 2)).add <|
      Measurable.mul
        ((measurable_of_countable
          (fun b : Bool ↦ if b = true then (1 / 2 : ℝ) else (-1 / 2 : ℝ))).comp measurable_snd)
        ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_fst)
  oracleS_meas :=
    measurable_fst.add <|
      Measurable.smul_const
        ((measurable_of_countable
          (fun b : Bool ↦ if b = true then (1 / 2 : ℝ) else (-1 / 2 : ℝ))).comp measurable_snd) _
  gradF_meas := measurable_id
  oracleF_integrable := fun _ _ ↦ Integrable.of_finite
  oracleS_integrable := fun _ _ ↦ Integrable.of_finite
  oracleS_sq_integrable := fun _ _ ↦ Integrable.of_finite

end

/-- Compiling counterexample to Lemma A.1: on `errataExampleProblem` (which
satisfies all standing assumptions `(A1)`–`(A5)`), the distinct feasible points `x = 0` and
`y = e_2` in `\mathrm{dom}\, h` satisfy `surrogateDist ... x y = 0`. -/
theorem surrogateDist_not_metric_counterexample :
    ∃ (x y : EuclideanSpace ℝ (Fin 2)),
      x ∈ errataExampleProblem.domH ∧
      y ∈ errataExampleProblem.domH ∧
      x ≠ y ∧
      surrogateDist errataExampleProblem.h 1 0 0 (EuclideanSpace.single 0 1) x y = 0 := by
  refine ⟨0, EuclideanSpace.single 1 1, Metric.mem_closedBall_self zero_le_one, ?_, ?_, ?_⟩
  · dsimp only [errataExampleProblem]
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single]
    norm_num
  · intro h_eq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h_eq
    simp at h1
  · simp [surrogateDist_def, errataExampleProblem, PiLp.inner_apply, PiLp.single_apply]

/-! ### Counterexample to `\mathbb{E}[\bar{s}_{j^*}(x)] = \nabla f(x)` in RGE -/

/-- Asymmetric two-point probability measure on `Bool` assigning mass `7/8` to `false` and `1/8`
to `true`. -/
@[expose] noncomputable def rgeErrataProb : Measure Bool :=
  (7 / 8 : ℝ≥0∞) • Measure.dirac false + (1 / 8 : ℝ≥0∞) • Measure.dirac true

section

local instance instIsProbabilityMeasureRgeErrataProb : IsProbabilityMeasure rgeErrataProb where
  measure_univ := by
    simp only [rgeErrataProb, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.add_div, show (7 : ℝ≥0∞) + 1 = 8 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma integral_rgeErrataProb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Bool → E) :
    ∫ b, g b ∂rgeErrataProb = (7 / 8 : ℝ) • g false + (1 / 8 : ℝ) • g true := by
  have : IsFiniteMeasure ((7 / 8 : ℝ≥0∞) • Measure.dirac false) := ⟨by
    rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.div_lt_top (by norm_num) (by norm_num)⟩
  have : IsFiniteMeasure ((1 / 8 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  simp only [rgeErrataProb]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one]

private noncomputable def rgeErrataF (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + (if b then (7 : ℝ) else -1) * x 0

private noncomputable def rgeErrataS (x : EuclideanSpace ℝ (Fin 1)) (b : Bool) :
    EuclideanSpace ℝ (Fin 1) :=
  x + (if b then (7 : ℝ) else -1) • EuclideanSpace.single 0 1

/-- Concrete one-dimensional stochastic composite problem satisfying all standing assumptions
`(A1)`–`(A5)` with `\mathrm{dom}\, h = [-1, 1]`, `f(x) = \frac{1}{2}\|x\|^2`, `h(x) = 0`,
`\mu = 1`, `L = 2`, `\sigma = 3`, `D = 2`, and `P = (7/8)\delta_{\mathrm{false}} +
(1/8)\delta_{\mathrm{true}}`. -/
noncomputable def rgeErrataProblem : CompositeObjective 1 Bool where
  f := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  h := fun _ ↦ 0
  domH := Metric.closedBall 0 1
  gradF := fun x ↦ x
  F := rgeErrataF
  s := rgeErrataS
  P := rgeErrataProb
  μ := 1
  L := 2
  σ := 3
  D := 2
  isProbabilityMeasure_P := inferInstance
  mu_pos := zero_lt_one
  L_pos := zero_lt_two
  sigma_nonneg := by norm_num
  D_pos := zero_lt_two
  domH_nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  domH_closed := Metric.isClosed_closedBall
  domH_convex := convex_closedBall 0 1
  h_lsc := continuousOn_const.lowerSemicontinuousOn
  h_convex := convexOn_const 0 (convex_closedBall 0 1)
  f_strongConvex := half_norm_sq_strongConvex_one
  f_hasGradientAt := fun x _ ↦ half_norm_sq_hasGradientAt x
  gradF_lipschitz := fun x _ y _ ↦ by linarith [norm_nonneg (x - y)]
  domH_diam := fun _ hx _ hy ↦ unitBall_diam hx hy
  oracleF_unbiased := fun x _ ↦ by
    rw [integral_rgeErrataProb]
    simp only [rgeErrataF, Bool.false_eq_true, ↓reduceIte, smul_eq_mul]
    ring
  oracleS_unbiased := fun x _ ↦ by
    rw [integral_rgeErrataProb]
    simp only [rgeErrataS, Bool.false_eq_true, ↓reduceIte]
    module
  oracleS_variance := fun x _ ↦ by
    rw [integral_rgeErrataProb]
    have hnorm : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
      simp [PiLp.norm_single]
    simp only [rgeErrataS, add_sub_cancel_left, Bool.false_eq_true, ↓reduceIte, norm_smul,
      Real.norm_eq_abs, hnorm, mul_one, smul_eq_mul]
    norm_num
  oracleF_meas :=
    (measurable_const.mul (measurable_fst.norm.pow_const 2)).add <|
      Measurable.mul
        ((measurable_of_countable
          (fun b : Bool ↦ if b = true then (7 : ℝ) else -1)).comp measurable_snd)
        ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp measurable_fst)
  oracleS_meas :=
    measurable_fst.add <|
      Measurable.smul_const
        ((measurable_of_countable
          (fun b : Bool ↦ if b = true then (7 : ℝ) else -1)).comp measurable_snd) _
  gradF_meas := measurable_id
  oracleF_integrable := fun _ _ ↦ Integrable.of_finite
  oracleS_integrable := fun _ _ ↦ Integrable.of_finite
  oracleS_sq_integrable := fun _ _ ↦ Integrable.of_finite

end

private lemma rgeErrataProblem_P_false :
    rgeErrataProblem.P {false} = (7 / 8 : ℝ≥0∞) := by
  change rgeErrataProb {false} = (7 / 8 : ℝ≥0∞)
  simp [rgeErrataProb]

private lemma rgeErrataProblem_P_true :
    rgeErrataProblem.P {true} = (1 / 8 : ℝ≥0∞) := by
  change rgeErrataProb {true} = (1 / 8 : ℝ≥0∞)
  simp [rgeErrataProb]

private lemma rgeBlockAvg_eq_local
    (s : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) {n q : ℕ} (ξ : Fin n → Fin q → Bool) (j : Fin n) :
    rgeBlockAvg s x ξ j = (1 / (q : ℝ)) • ∑ i : Fin q, s x (ξ j i) := rfl

private lemma rgeIndexSet_eq_local
    (s : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) {n q : ℕ} (ξ : Fin n → Fin q → Bool) (hn : 1 ≤ n) :
    rgeIndexSet s x ξ hn = stsOutput (fun u v ↦ ‖u - v‖) (rgeBlockAvg s x ξ) hn := rfl

private lemma rgeEstimate_eq_local
    (s : EuclideanSpace ℝ (Fin 1) → Bool → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) {n q : ℕ} (ξ : Fin n → Fin q → Bool) (hn : 1 ≤ n) :
    rgeEstimate s x ξ hn = rgeBlockAvg s x ξ (rgeIndexSet_nonempty s x ξ hn).choose := rfl

private lemma rgeErrata_blockAvg_eq (ω : Fin 4 → Bool) (j : Fin 4) :
    rgeBlockAvg rgeErrataProblem.s 0 (fun j (_ : Fin 1) ↦ ω j) j =
      (if ω j then (7 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  rw [rgeBlockAvg_eq_local]
  simp [rgeErrataProblem, rgeErrataS]

private lemma rgeErrata_blockAvg_coord (ω : Fin 4 → Bool) (j : Fin 4) :
    (rgeBlockAvg rgeErrataProblem.s 0 (fun j (_ : Fin 1) ↦ ω j) j) 0 =
      if ω j then (7 : ℝ) else -1 := by
  rw [rgeErrata_blockAvg_eq, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  simp

private lemma rgeErrata_eq_false_of_three_false {ω : Fin 4 → Bool}
    (h3 : 3 ≤ (Finset.univ.filter fun i : Fin 4 ↦ ω i = false).card)
    {j : Fin 4}
    (hj : j ∈ rgeIndexSet rgeErrataProblem.s 0 (fun j (_ : Fin 1) ↦ ω j)
      (by norm_num : 1 ≤ 4)) :
    ω j = false := by
  let v : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
    rgeBlockAvg rgeErrataProblem.s 0 (fun j (_ : Fin 1) ↦ ω j)
  let d2 : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun u w ↦ ‖u - w‖
  let Fset : Finset (Fin 4) := Finset.univ.filter fun i : Fin 4 ↦ ω i = false
  have hF_ge : 3 ≤ Fset.card := h3
  have hv_false : ∀ {i k : Fin 4}, ω i = false → ω k = false → d2 (v i) (v k) = 0 := by
    intro i k hi hk
    simp only [d2, v, rgeErrata_blockAvg_eq, hi, hk, Bool.false_eq_true, ↓reduceIte, sub_self,
      norm_zero]
  have hρ_le_zero : ∀ i ∈ Fset, stsRadius d2 v i ≤ 0 := by
    intro i hi
    have hi_f : ω i = false := (Finset.mem_filter.mp hi).2
    by_contra hpos
    push Not at hpos
    have hhalf_pos : 0 < stsRadius d2 v i / 2 := half_pos hpos
    have hsub : Fset ⊆ Finset.univ.filter fun k ↦ d2 (v i) (v k) ≤ stsRadius d2 v i / 2 := by
      intro k hk
      have hk_f : ω k = false := (Finset.mem_filter.mp hk).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hv_false hi_f hk_f]
      exact hhalf_pos.le
    have hcard : 2 * 4 < 3 * stsBallCount d2 v (v i) (stsRadius d2 v i / 2) := by
      rw [stsBallCount_def]
      have hle_card := Finset.card_le_card hsub
      omega
    have hle := stsRadius_le_of_two_thirds d2 v i hhalf_pos hcard
    linarith
  have hbarRho : stsSecondTertile d2 v (by norm_num : 1 ≤ 4) ≤ 0 := by
    refine sts_secondTertile_le_of_two_thirds d2 v (by norm_num : 1 ≤ 4) ?_
    have hsub : Fset ⊆ Finset.univ.filter fun i ↦ stsRadius d2 v i ≤ 0 := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hρ_le_zero i hi⟩
    have hle_card := Finset.card_le_card hsub
    omega
  have hj_le : stsRadius d2 v j ≤ 0 := by
    have hmem : j ∈ stsOutput d2 v (by norm_num : 1 ≤ 4) := by
      rw [← rgeIndexSet_eq_local]
      exact hj
    rw [mem_stsOutput_iff] at hmem
    exact hmem.trans hbarRho
  have hball_cnt : 2 * 4 < 3 * stsBallCount d2 v (v j) (stsRadius d2 v j) :=
    stsBallCount_stsRadius d2 (by norm_num : 1 ≤ 4) v j
  by_contra hj_ne
  have hj_true : ω j = true := Bool.eq_true_of_not_eq_false hj_ne
  let Bset : Finset (Fin 4) := Finset.univ.filter fun k ↦ d2 (v j) (v k) ≤ stsRadius d2 v j
  have hdisj : Disjoint Fset Bset := by
    rw [Finset.disjoint_left]
    intro k hkF hkB
    have hk_f : ω k = false := (Finset.mem_filter.mp hkF).2
    have hk_le : d2 (v j) (v k) ≤ 0 := (Finset.mem_filter.mp hkB).2.trans hj_le
    have hk_zero : v j - v k = 0 := norm_eq_zero.mp (le_antisymm hk_le (norm_nonneg _))
    have hcoord := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hk_zero
    simp only [PiLp.sub_apply, PiLp.zero_apply, v, rgeErrata_blockAvg_coord, hj_true, hk_f,
      ↓reduceIte, Bool.false_eq_true] at hcoord
    norm_num at hcoord
  have hunion : (Fset ∪ Bset).card ≤ 4 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
  rw [Finset.card_union_of_disjoint hdisj] at hunion
  have hB_ge : 3 ≤ Bset.card := by
    rw [stsBallCount_def] at hball_cnt
    have hB_eq : Bset.card = (Finset.univ.filter fun k ↦ d2 (v j) (v k) ≤ stsRadius d2 v j).card :=
      rfl
    omega
  omega

private def rgeCoord0CLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ where
  toFun v := v 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

/-- Compiling counterexample to the false claim `\mathbb{E}[\bar{s}_{j^*}(x)] = \nabla f(x)`
used in Lemma C.1 (`\label{lem:RGE}`, `paper_ver3.tex:1186, 1191`) and Proposition 5.1
(`\label{prop:boost}`, `paper_ver3.tex:788`): on `rgeErrataProblem` at `x = 0 \in \mathrm{dom}\, h`
with `n = 4` i.i.d. draws of block size `q = 1`, `\nabla f(0) = 0`, yet for every selector
`j^*(\omega) \in \mathcal{J}(\omega)` (`rgeIndexSet`),
`\mathbb{E}[(\bar{s}_{j^*}(0))_1] \le -189/512 < 0`, so
`\mathbb{E}[\mathrm{RGE}(0, 4, 1)] \ne \nabla f(0)`. -/
theorem rge_false_expectation_counterexample :
    let P₀ : Measure (Fin 4 → Bool) := Measure.pi (fun _ : Fin 4 ↦ rgeErrataProblem.P)
    IsProbabilityMeasure P₀ ∧
    iIndepFun (fun j (ω : Fin 4 → Bool) ↦ ω j) P₀ ∧
    (∀ j : Fin 4, Measure.map (fun ω ↦ ω j) P₀ = rgeErrataProblem.P) ∧
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ rgeErrataProblem.domH ∧
    rgeErrataProblem.gradF 0 = 0 ∧
    (∀ jStar : (Fin 4 → Bool) → Fin 4,
      (∀ ω, jStar ω ∈ rgeIndexSet rgeErrataProblem.s 0
        (fun j (_ : Fin 1) ↦ ω j) (by norm_num : 1 ≤ 4)) →
      ∫ ω, (rgeBlockAvg rgeErrataProblem.s 0
        (fun j (_ : Fin 1) ↦ ω j) (jStar ω)) 0 ∂P₀ ≤ -189 / 512) ∧
    (∫ ω : Fin 4 → Bool,
      rgeEstimate rgeErrataProblem.s 0 (fun j (_ : Fin 1) ↦ ω j)
        (by norm_num : 1 ≤ 4) ∂P₀) ≠ rgeErrataProblem.gradF 0 := by
  intro P₀
  have hindep : iIndepFun (fun j (ω : Fin 4 → Bool) ↦ ω j) P₀ :=
    iIndepFun_pi (X := fun _ : Fin 4 ↦ id) (fun _ ↦ aemeasurable_id)
  have hlaw : ∀ j : Fin 4, Measure.map (fun ω ↦ ω j) P₀ = rgeErrataProblem.P :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin 4 ↦ rgeErrataProblem.P) j).map_eq
  have hdom : (0 : EuclideanSpace ℝ (Fin 1)) ∈ rgeErrataProblem.domH :=
    Metric.mem_closedBall_self zero_le_one
  have hgrad : rgeErrataProblem.gradF 0 = 0 := rfl
  have hbound : ∀ jStar : (Fin 4 → Bool) → Fin 4,
      (∀ ω, jStar ω ∈ rgeIndexSet rgeErrataProblem.s 0
        (fun j (_ : Fin 1) ↦ ω j) (by norm_num : 1 ≤ 4)) →
      ∫ ω, (rgeBlockAvg rgeErrataProblem.s 0
        (fun j (_ : Fin 1) ↦ ω j) (jStar ω)) 0 ∂P₀ ≤ -189 / 512 := by
    intro jStar hjStar
    let good : Finset (Fin 4 → Bool) :=
      Finset.univ.filter fun ω : Fin 4 → Bool ↦
        3 ≤ (Finset.univ.filter fun i : Fin 4 ↦ ω i = false).card
    let upper : (Fin 4 → Bool) → ℝ := fun ω ↦ if ω ∈ good then (-1 : ℝ) else 7
    have hint_lhs : Integrable (fun ω : Fin 4 → Bool ↦
        (rgeBlockAvg rgeErrataProblem.s 0 (fun j (_ : Fin 1) ↦ ω j) (jStar ω)) 0) P₀ :=
      Integrable.of_finite
    have hpoint : ∀ ω : Fin 4 → Bool,
        (rgeBlockAvg rgeErrataProblem.s 0 (fun j (_ : Fin 1) ↦ ω j) (jStar ω)) 0 ≤ upper ω := by
      intro ω
      rw [rgeErrata_blockAvg_coord]
      by_cases hω : ω ∈ good
      · have h3 : 3 ≤ (Finset.univ.filter fun i : Fin 4 ↦ ω i = false).card :=
          (Finset.mem_filter.mp hω).2
        have hf : ω (jStar ω) = false := rgeErrata_eq_false_of_three_false h3 (hjStar ω)
        simp [upper, hω, hf]
      · simp only [upper, hω, ↓reduceIte]
        split_ifs <;> norm_num
    have hint_le :
        ∫ ω : Fin 4 → Bool,
          (rgeBlockAvg rgeErrataProblem.s 0 (fun j (_ : Fin 1) ↦ ω j) (jStar ω)) 0 ∂P₀ ≤
          ∑ ω : Fin 4 → Bool, P₀.real {ω} * upper ω := by
      rw [integral_fintype hint_lhs]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      rw [smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hpoint ω) ENNReal.toReal_nonneg
    have hupper_eq : ∀ ω : Fin 4 → Bool,
        P₀.real {ω} * upper ω =
          7 * P₀.real {ω} - (if ω ∈ good then 8 * P₀.real {ω} else 0) := by
      intro ω
      by_cases hω : ω ∈ good <;> simp [upper, hω] <;> ring
    have hsum_univ : ∑ ω : Fin 4 → Bool, P₀.real {ω} = 1 := by
      rw [sum_measureReal_singleton]
      simp [measureReal_def]
    let ω₀ : Fin 4 → Bool := fun _ ↦ false
    let ω₁ : Fin 4 → Fin 4 → Bool := fun k i ↦ decide (i = k)
    let S : Finset (Fin 4 → Bool) := insert ω₀ (Finset.univ.image ω₁)
    have hS_sub : S ⊆ good := by
      intro ω hω
      rcases Finset.mem_insert.mp hω with rfl | hω
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
      · rcases Finset.mem_image.mp hω with ⟨k, _, rfl⟩
        fin_cases k <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
    have hω₀_notMem : ω₀ ∉ Finset.univ.image ω₁ := by
      intro h
      rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
      have hk_k := congrFun hk k
      simp [ω₀, ω₁] at hk_k
    have hω₁_inj : Function.Injective ω₁ := by
      intro a b hab
      have ha := congrFun hab a
      simpa [ω₁] using ha.symm
    have hP₀_singleton : ∀ ω : Fin 4 → Bool,
        P₀.real {ω} = ∏ j : Fin 4, rgeErrataProblem.P.real {ω j} := by
      intro ω
      simp only [Measure.real, P₀, Measure.pi_singleton, ENNReal.toReal_prod]
    have hP₀_ω₀ : P₀.real {ω₀} = (7 / 8 : ℝ) ^ 4 := by
      rw [hP₀_singleton]
      simp only [ω₀, Fin.prod_univ_four, Measure.real, rgeErrataProblem_P_false]
      norm_num
    have hP₀_ω₁ : ∀ k : Fin 4, P₀.real {ω₁ k} = (1 / 8 : ℝ) * (7 / 8 : ℝ) ^ 3 := by
      intro k
      rw [hP₀_singleton]
      fin_cases k <;>
        simp [ω₁, Fin.prod_univ_four, Measure.real, rgeErrataProblem_P_false,
          rgeErrataProblem_P_true] <;>
        norm_num
    have hS_sum : ∑ ω ∈ S, P₀.real {ω} = 3773 / 4096 := by
      rw [Finset.sum_insert hω₀_notMem, Finset.sum_image (fun a _ b _ h ↦ hω₁_inj h), hP₀_ω₀]
      simp_rw [hP₀_ω₁]
      norm_num
    have hgood_ge : (3773 / 4096 : ℝ) ≤ ∑ ω ∈ good, P₀.real {ω} := by
      rw [← hS_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ ENNReal.toReal_nonneg
    have hsum_eq :
        ∑ ω : Fin 4 → Bool, P₀.real {ω} * upper ω =
          7 - 8 * ∑ ω ∈ good, P₀.real {ω} := by
      simp_rw [hupper_eq, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        ← Finset.mul_sum, hsum_univ, mul_one]
    linarith
  refine ⟨inferInstance, hindep, hlaw, hdom, hgrad, hbound, ?_⟩
  intro heq
  let jStar₀ : (Fin 4 → Bool) → Fin 4 := fun ω ↦
    (rgeIndexSet_nonempty rgeErrataProblem.s 0 (fun j (_ : Fin 1) ↦ ω j)
      (by norm_num : 1 ≤ 4)).choose
  have hle := hbound jStar₀ fun ω ↦
    rgeEstimate_mem_rgeIndexSet rgeErrataProblem.s 0 (fun j (_ : Fin 1) ↦ ω j)
      (by norm_num : 1 ≤ 4)
  have hcoord :
      (∫ ω : Fin 4 → Bool,
          rgeEstimate rgeErrataProblem.s 0 (fun j (_ : Fin 1) ↦ ω j)
            (by norm_num : 1 ≤ 4) ∂P₀) 0 =
        ∫ ω, (rgeBlockAvg rgeErrataProblem.s 0
          (fun j (_ : Fin 1) ↦ ω j) (jStar₀ ω)) 0 ∂P₀ := by
    have hproj := rgeCoord0CLM.integral_comp_comm (μ := P₀) (Integrable.of_finite : Integrable
      (fun ω : Fin 4 → Bool ↦ rgeEstimate rgeErrataProblem.s 0
        (fun j (_ : Fin 1) ↦ ω j) (by norm_num : 1 ≤ 4)) P₀)
    simp_rw [rgeEstimate_eq_local] at hproj
    exact hproj.symm
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  rw [hgrad, PiLp.zero_apply, hcoord] at h0
  linarith

/-! ### Stepsize Floor Under `\eqref{def:tau}` and Counterexample to Literal Theorem 6.2 -/

/-- Under the PSS stepsize condition `\alpha \ge \frac{I/2 + \lambda L}{1 + I/2 + \lambda L}`,
`\alpha^I` is bounded away from `0` by `\exp(-2)` uniformly in `I \ge 1`,
`\lambda > 0`, and `L > 0`. -/
theorem pssStepsize_pow_gt_exp_neg_two {I : ℕ} (hI : 1 ≤ I) {lam L α : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (_hα1 : α < 1) (htau : pssStepsizeCond I lam L α) :
    Real.exp (-2) < α ^ I := by
  have hI_pos : (0 : ℝ) < (I : ℝ) := by positivity
  have hI_ne : I ≠ 0 := by omega
  set A : ℝ := (I : ℝ) / 2 + lam * L
  have hA_pos : 0 < A := by positivity
  have h1A_pos : 0 < 1 + A := by positivity
  have htau' : A / (1 + A) ≤ α := by
    have h := (pssStepsizeCond_iff I lam L α).mp htau
    dsimp only [A]
    rwa [← add_assoc]
  have hα_pos : 0 < α := lt_of_lt_of_le (div_pos hA_pos h1A_pos) htau'
  have h1m : 1 - α ≤ 1 / (1 + A) := by
    have hdiff : 1 - A / (1 + A) = 1 / (1 + A) := by field_simp; ring
    linarith
  have hratio_le : (1 - α) / α ≤ 1 / A := by
    have hdiv1 : (1 - α) / α ≤ (1 / (1 + A)) / α := div_le_div_of_nonneg_right h1m hα_pos.le
    have hdiv2 : (1 / (1 + A)) / α ≤ (1 / (1 + A)) / (A / (1 + A)) :=
      div_le_div_of_nonneg_left (by positivity) (div_pos hA_pos h1A_pos) htau'
    have hsimp : (1 / (1 + A)) / (A / (1 + A)) = 1 / A := by field_simp
    linarith
  have hratio_lt : (1 - α) / α < 2 / (I : ℝ) := by
    have hI2_pos : 0 < (I : ℝ) / 2 := by positivity
    have hI2_lt : (I : ℝ) / 2 < A := by simp only [A]; linarith [mul_pos hlam hL]
    have hinv : 1 / A < 1 / ((I : ℝ) / 2) := one_div_lt_one_div_of_lt hI2_pos hI2_lt
    have hsimp : 1 / ((I : ℝ) / 2) = 2 / (I : ℝ) := by field_simp
    linarith
  have hinv_α : 1 / α = 1 + (1 - α) / α := by field_simp; ring
  have hinv_lt : 1 / α < Real.exp (2 / (I : ℝ)) := by
    calc
      1 / α = 1 + (1 - α) / α := hinv_α
      _ ≤ Real.exp ((1 - α) / α) := by linarith [Real.add_one_le_exp ((1 - α) / α)]
      _ < Real.exp (2 / (I : ℝ)) := Real.exp_lt_exp.mpr hratio_lt
  have hpow_lt : (1 / α) ^ I < Real.exp 2 := by
    calc
      (1 / α) ^ I < (Real.exp (2 / (I : ℝ))) ^ I := pow_lt_pow_left₀ hinv_lt (by positivity) hI_ne
      _ = Real.exp ((I : ℝ) * (2 / (I : ℝ))) := (Real.exp_nat_mul (2 / (I : ℝ)) I).symm
      _ = Real.exp 2 := by congr 1; field_simp
  have hpow_pos : 0 < (1 / α) ^ I := by positivity
  have hinv_pow : (Real.exp 2)⁻¹ < ((1 / α) ^ I)⁻¹ :=
    (inv_lt_inv₀ (Real.exp_pos 2) hpow_pos).mpr hpow_lt
  have hlhs : (Real.exp 2)⁻¹ = Real.exp (-2) := (Real.exp_neg 2).symm
  have hrhs : ((1 / α) ^ I)⁻¹ = α ^ I := by simp [one_div, inv_pow]
  rwa [hlhs, hrhs] at hinv_pow

/-- For `0 < \varepsilon < \kappa (\sigma D + L D^2 / 2) \exp(-2)`, the inner-loop threshold
condition `\alpha^I(\sigma D + L D^2 / 2) + \lambda\sigma^2/I \le \varepsilon/\kappa` cannot be
satisfied on `prob` by any `I \ge 1`, `\lambda > 0`, and
`\alpha < 1` obeying `\eqref{def:tau}` (`pssStepsizeCond`). -/
theorem pssStepsize_ineq_tau_false {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) {I : ℕ} (hI : 1 ≤ I) {lam α ε : ℝ}
    (hlam : 0 < lam) (hα1 : α < 1) (htau : pssStepsizeCond I lam prob.L α)
    (hε : ε < prob.condNum * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) * Real.exp (-2)) :
    ¬ (α ^ I * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) + lam * prob.σ ^ 2 / (I : ℝ) ≤
      ε / prob.condNum) := by
  intro hle
  have hI_pos : (0 : ℝ) < (I : ℝ) := by positivity
  have hL : 0 < prob.L := prob.L_pos
  have hσ : 0 ≤ prob.σ := prob.sigma_nonneg
  have hD : 0 < prob.D := prob.D_pos
  have hκ : 0 < prob.condNum := by
    rw [prob.condNum_def]
    exact div_pos prob.L_pos prob.mu_pos
  have hC_pos : 0 < prob.σ * prob.D + prob.L * prob.D ^ 2 / 2 := by positivity
  have hαI := pssStepsize_pow_gt_exp_neg_two hI hlam hL hα1 htau
  have h1 : Real.exp (-2) * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) <
      α ^ I * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) :=
    mul_lt_mul_of_pos_right hαI hC_pos
  have h2 : 0 ≤ lam * prob.σ ^ 2 / (I : ℝ) := by positivity
  have h3 : ε / prob.condNum <
      Real.exp (-2) * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) := by
    rw [div_lt_iff₀ hκ]
    linarith
  linarith

/-- Concrete one-dimensional deterministic (`\sigma = 0`) stochastic composite problem
satisfying all standing assumptions `(A1)`–`(A5)` with `\mathrm{dom}\, h = [-1, 1]`,
`f(x) = \frac{1}{2}\|x\|^2`, `h(x) = 0`, `\mu = 1`, `L = 2`, `\kappa = 2 > 1`,
`\sigma = 0`, and `D = 2`. -/
noncomputable def errataMainExampleProblem : CompositeObjective 1 Unit where
  f := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  h := fun _ ↦ 0
  domH := Metric.closedBall 0 1
  gradF := fun x ↦ x
  F := fun x _ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  s := fun x _ ↦ x
  P := Measure.dirac ()
  μ := 1
  L := 2
  σ := 0
  D := 2
  isProbabilityMeasure_P := inferInstance
  mu_pos := zero_lt_one
  L_pos := zero_lt_two
  sigma_nonneg := le_rfl
  D_pos := zero_lt_two
  domH_nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  domH_closed := Metric.isClosed_closedBall
  domH_convex := convex_closedBall 0 1
  h_lsc := continuousOn_const.lowerSemicontinuousOn
  h_convex := convexOn_const 0 (convex_closedBall 0 1)
  f_strongConvex := half_norm_sq_strongConvex_one
  f_hasGradientAt := fun x _ ↦ half_norm_sq_hasGradientAt x
  gradF_lipschitz := fun x _ y _ ↦ by linarith [norm_nonneg (x - y)]
  domH_diam := fun _ hx _ hy ↦ unitBall_diam hx hy
  oracleF_unbiased := fun _ _ ↦ by simp
  oracleS_unbiased := fun _ _ ↦ by simp
  oracleS_variance := fun _ _ ↦ by simp
  oracleF_meas := measurable_const.mul (measurable_fst.norm.pow_const 2)
  oracleS_meas := measurable_fst
  gradF_meas := measurable_id
  oracleF_integrable := fun _ _ ↦ Integrable.of_finite
  oracleS_integrable := fun _ _ ↦ Integrable.of_finite
  oracleS_sq_integrable := fun _ _ ↦ Integrable.of_finite

/-- Condition number `\kappa = L / \mu = 2` of `errataMainExampleProblem`. -/
theorem errataMainExampleProblem_condNum : errataMainExampleProblem.condNum = 2 := by
  simp [CompositeObjective.condNum_def, errataMainExampleProblem]

/-- Unique global minimizer `x_* = 0` of `errataMainExampleProblem`. -/
theorem errataMainExampleProblem_globalMin : errataMainExampleProblem.globalMin = 0 := by
  symm
  refine errataMainExampleProblem.globalMin_eq_of_isMinOn
    (Metric.mem_closedBall_self zero_le_one) fun x _ ↦ ?_
  simp only [CompositeObjective.compositeObj_apply, errataMainExampleProblem, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  exact mul_nonneg (by norm_num) (sq_nonneg _)

/-- Optimal objective value `\phi_* = 0` of `errataMainExampleProblem`. -/
theorem errataMainExampleProblem_globalMinVal : errataMainExampleProblem.globalMinVal = 0 := by
  rw [CompositeObjective.globalMinVal_def, errataMainExampleProblem_globalMin]
  simp [CompositeObjective.compositeObj_apply, errataMainExampleProblem]

/-- Evaluation of `\phi` on coordinate vectors `c e_1` for `errataMainExampleProblem`. -/
theorem errataMainExampleProblem_compositeObj_single (c : ℝ) :
    errataMainExampleProblem.compositeObj (EuclideanSpace.single 0 c) = (1 / 2 : ℝ) * c ^ 2 := by
  simp [CompositeObjective.compositeObj_apply, errataMainExampleProblem, PiLp.norm_single, sq_abs]

private lemma mem_errataMain_domH_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ errataMainExampleProblem.domH ↔ |x 0| ≤ 1 := by
  change x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ↔ |x 0| ≤ 1
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma errataMain_pssSubproblemObj_eq (x₀ : EuclideanSpace ℝ (Fin 1)) (lam : ℝ)
    (S x : EuclideanSpace ℝ (Fin 1)) :
    pssSubproblemObj errataMainExampleProblem x₀ lam S x =
      S 0 * x 0 + (1 / (2 * lam)) * (x 0 - x₀ 0) ^ 2 := by
  rw [pssSubproblemObj_def]
  have hh : errataMainExampleProblem.h x = 0 := rfl
  have hip : ⟪S, x⟫_ℝ = S 0 * x 0 := by simp [PiLp.inner_apply, mul_comm]
  have hnorm : ‖x - x₀‖ ^ 2 = (x 0 - x₀ 0) ^ 2 := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sq_sqrt (sq_nonneg _)]
  rw [hh, hip, hnorm]
  ring

private lemma errataMain_pssSubproblemMinimizer_neg (x₀ : EuclideanSpace ℝ (Fin 1))
    {lam : ℝ} (hlam : 0 < lam) (S : EuclideanSpace ℝ (Fin 1))
    (hproj : x₀ 0 - lam * S 0 ≤ -1) :
    pssSubproblemMinimizer errataMainExampleProblem x₀ lam S =
      EuclideanSpace.single 0 (-1) := by
  set eNeg : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
  have heNeg_mem : eNeg ∈ errataMainExampleProblem.domH :=
    (mem_errataMain_domH_iff eNeg).mpr (by simp [eNeg])
  have heNeg_min :
      IsMinOn (pssSubproblemObj errataMainExampleProblem x₀ lam S)
        errataMainExampleProblem.domH eNeg := by
    intro x hx
    dsimp only [Set.mem_ofPred_eq]
    have hx_lo : -1 ≤ x 0 := (abs_le.mp ((mem_errataMain_domH_iff x).mp hx)).1
    rw [errataMain_pssSubproblemObj_eq, errataMain_pssSubproblemObj_eq]
    have he0 : eNeg 0 = -1 := by simp [eNeg]
    rw [he0]
    have hid :
        (S 0 * x 0 + (1 / (2 * lam)) * (x 0 - x₀ 0) ^ 2) -
            (S 0 * (-1) + (1 / (2 * lam)) * (-1 - x₀ 0) ^ 2) =
          (1 / (2 * lam)) * (x 0 + 1) * (x 0 - 1 - 2 * (x₀ 0 - lam * S 0)) := by
      field_simp; ring
    have hfac1 : 0 ≤ x 0 + 1 := by linarith
    have hfac2 : 0 ≤ x 0 - 1 - 2 * (x₀ 0 - lam * S 0) := by linarith
    have hdiff_nn : 0 ≤ (1 / (2 * lam)) * (x 0 + 1) * (x 0 - 1 - 2 * (x₀ 0 - lam * S 0)) := by
      positivity
    linarith
  exact (existsUnique_isMinOn_pssSubproblemObj errataMainExampleProblem x₀ hlam S).unique
    ⟨pssSubproblemMinimizer_mem errataMainExampleProblem x₀ hlam S,
     pssSubproblemMinimizer_isMinOn errataMainExampleProblem x₀ hlam S⟩
    ⟨heNeg_mem, heNeg_min⟩

private lemma errataMain_pssSubproblemMinimizer_pos (x₀ : EuclideanSpace ℝ (Fin 1))
    {lam : ℝ} (hlam : 0 < lam) (S : EuclideanSpace ℝ (Fin 1))
    (hproj : 1 ≤ x₀ 0 - lam * S 0) :
    pssSubproblemMinimizer errataMainExampleProblem x₀ lam S =
      EuclideanSpace.single 0 1 := by
  set ePos : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hePos_mem : ePos ∈ errataMainExampleProblem.domH :=
    (mem_errataMain_domH_iff ePos).mpr (by simp [ePos])
  have hePos_min :
      IsMinOn (pssSubproblemObj errataMainExampleProblem x₀ lam S)
        errataMainExampleProblem.domH ePos := by
    intro x hx
    dsimp only [Set.mem_ofPred_eq]
    have hx_hi : x 0 ≤ 1 := (abs_le.mp ((mem_errataMain_domH_iff x).mp hx)).2
    rw [errataMain_pssSubproblemObj_eq, errataMain_pssSubproblemObj_eq]
    have he0 : ePos 0 = 1 := by simp [ePos]
    rw [he0]
    have hid :
        (S 0 * x 0 + (1 / (2 * lam)) * (x 0 - x₀ 0) ^ 2) -
            (S 0 * 1 + (1 / (2 * lam)) * (1 - x₀ 0) ^ 2) =
          (1 / (2 * lam)) * (1 - x 0) * (2 * (x₀ 0 - lam * S 0) - 1 - x 0) := by
      field_simp; ring
    have hfac1 : 0 ≤ 1 - x 0 := by linarith
    have hfac2 : 0 ≤ 2 * (x₀ 0 - lam * S 0) - 1 - x 0 := by linarith
    have hdiff_nn : 0 ≤ (1 / (2 * lam)) * (1 - x 0) * (2 * (x₀ 0 - lam * S 0) - 1 - x 0) := by
      positivity
    linarith
  exact (existsUnique_isMinOn_pssSubproblemObj errataMainExampleProblem x₀ hlam S).unique
    ⟨pssSubproblemMinimizer_mem errataMainExampleProblem x₀ hlam S,
     pssSubproblemMinimizer_isMinOn errataMainExampleProblem x₀ hlam S⟩
    ⟨hePos_mem, hePos_min⟩

private lemma errataMain_alpha_pow_ge {I : ℕ} (hI : 1 ≤ I) {m : ℕ} (hm : m ≤ I) :
    let lam : ℝ := 3 * (I : ℝ)
    let α : ℝ := ((I : ℝ) / 2 + lam * 2) / (1 + (I : ℝ) / 2 + lam * 2)
    (11 : ℝ) / 13 ≤ α ^ m := by
  intro lam α
  have hI_pos : (0 : ℝ) < (I : ℝ) := by positivity
  have hI_ge : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI
  have hm_le : (m : ℝ) ≤ (I : ℝ) := by exact_mod_cast hm
  have hden_pos : 0 < 13 * (I : ℝ) + 2 := by positivity
  have hα_sub : α - 1 = -2 / (13 * (I : ℝ) + 2) := by
    simp only [α, lam]; field_simp; ring
  have hge_neg2 : (-2 : ℝ) ≤ α - 1 := by
    rw [hα_sub, neg_div, neg_le_neg_iff, div_le_iff₀ hden_pos]; linarith
  have hbern : 1 + (m : ℝ) * (α - 1) ≤ α ^ m := by
    simpa [add_sub_cancel] using one_add_mul_le_pow hge_neg2 m
  have hα_sub_nonpos : α - 1 ≤ 0 := by
    rw [hα_sub]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hden_pos.le
  have hmon : 1 + (I : ℝ) * (α - 1) ≤ 1 + (m : ℝ) * (α - 1) := by
    linarith [mul_le_mul_of_nonpos_right hm_le hα_sub_nonpos]
  have heq : 1 + (I : ℝ) * (α - 1) = (11 * (I : ℝ) + 2) / (13 * (I : ℝ) + 2) := by
    rw [hα_sub]; field_simp; ring
  have hbound : (11 : ℝ) / 13 ≤ (11 * (I : ℝ) + 2) / (13 * (I : ℝ) + 2) := by
    rw [div_le_div_iff₀ (by norm_num) hden_pos]; linarith
  linarith

private lemma errataMain_pss_from_pos {I : ℕ} (hI : 1 ≤ I) :
    let lam : ℝ := 3 * (I : ℝ)
    let α : ℝ := ((I : ℝ) / 2 + lam * 2) / (1 + (I : ℝ) / 2 + lam * 2)
    ∀ i : ℕ, 1 ≤ i → i ≤ I + 1 →
      (pssGradSeq errataMainExampleProblem (EuclideanSpace.single 0 1) α lam
          (fun _ ↦ ()) i) 0 = 2 * α ^ (i - 1) - 1 ∧
        pssIterateX errataMainExampleProblem (EuclideanSpace.single 0 1) α lam
          (fun _ ↦ ()) i = EuclideanSpace.single 0 (-1) ∧
        pssIterateY errataMainExampleProblem (EuclideanSpace.single 0 1) α lam
          (fun _ ↦ ()) i = EuclideanSpace.single 0 (-1) := by
  intro lam α i hi1 hiI
  have hI_pos : (0 : ℝ) < (I : ℝ) := by positivity
  have hI_ge : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI
  have hlam_pos : 0 < lam := by positivity
  induction i, hi1 using Nat.le_induction with
  | base =>
    have hS1 : pssGradSeq errataMainExampleProblem (EuclideanSpace.single 0 1) α lam
        (fun _ ↦ ()) 1 = EuclideanSpace.single 0 1 := pssGradSeq_one _ _ _ _ _
    have hx1 : pssIterateX errataMainExampleProblem (EuclideanSpace.single 0 1) α lam
        (fun _ ↦ ()) 1 = EuclideanSpace.single 0 (-1) := by
      rw [pssIterateX_one, hS1]
      refine errataMain_pssSubproblemMinimizer_neg _ hlam_pos _ ?_
      simp only [PiLp.single_apply, ↓reduceIte, mul_one, lam]; linarith
    refine ⟨?_, hx1, (pssIterateY_one _ _ _ _ _).trans hx1⟩
    simp only [hS1, PiLp.single_apply, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]; norm_num
  | succ k hk ih =>
    obtain ⟨hSk, hxk, hyk⟩ := ih (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hS_next :
        (pssGradSeq errataMainExampleProblem (EuclideanSpace.single 0 1) α lam
          (fun _ ↦ ()) (m + 2)) 0 = 2 * α ^ (m + 1) - 1 := by
      rw [pssGradSeq_succ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hSk, hxk]
      have hs : (errataMainExampleProblem.s (EuclideanSpace.single 0 (-1)) ()) 0 = -1 := by
        simp [errataMainExampleProblem]
      have hm_sub : m + 1 - 1 = m := by omega
      rw [hs, hm_sub, pow_succ]; ring
    have hpow_ge : (11 : ℝ) / 13 ≤ α ^ (m + 1) := errataMain_alpha_pow_ge hI (by omega)
    have hx_next :
        pssIterateX errataMainExampleProblem (EuclideanSpace.single 0 1) α lam
          (fun _ ↦ ()) (m + 2) = EuclideanSpace.single 0 (-1) := by
      rw [pssIterateX_succ]
      refine errataMain_pssSubproblemMinimizer_neg _ hlam_pos _ ?_
      rw [hS_next]; simp only [PiLp.single_apply, ↓reduceIte, lam]; nlinarith
    have hy_next :
        pssIterateY errataMainExampleProblem (EuclideanSpace.single 0 1) α lam
          (fun _ ↦ ()) (m + 2) = EuclideanSpace.single 0 (-1) := by
      rw [pssIterateY_succ, hyk, hx_next, ← add_smul, add_sub_cancel, one_smul]
    exact ⟨hS_next, hx_next, hy_next⟩

private lemma errataMain_pss_from_neg {I : ℕ} (hI : 1 ≤ I) :
    let lam : ℝ := 3 * (I : ℝ)
    let α : ℝ := ((I : ℝ) / 2 + lam * 2) / (1 + (I : ℝ) / 2 + lam * 2)
    ∀ i : ℕ, 1 ≤ i → i ≤ I + 1 →
      (pssGradSeq errataMainExampleProblem (EuclideanSpace.single 0 (-1)) α lam
          (fun _ ↦ ()) i) 0 = 1 - 2 * α ^ (i - 1) ∧
        pssIterateX errataMainExampleProblem (EuclideanSpace.single 0 (-1)) α lam
          (fun _ ↦ ()) i = EuclideanSpace.single 0 1 ∧
        pssIterateY errataMainExampleProblem (EuclideanSpace.single 0 (-1)) α lam
          (fun _ ↦ ()) i = EuclideanSpace.single 0 1 := by
  intro lam α i hi1 hiI
  have hI_pos : (0 : ℝ) < (I : ℝ) := by positivity
  have hI_ge : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI
  have hlam_pos : 0 < lam := by positivity
  induction i, hi1 using Nat.le_induction with
  | base =>
    have hS1 : pssGradSeq errataMainExampleProblem (EuclideanSpace.single 0 (-1)) α lam
        (fun _ ↦ ()) 1 = EuclideanSpace.single 0 (-1) := pssGradSeq_one _ _ _ _ _
    have hx1 : pssIterateX errataMainExampleProblem (EuclideanSpace.single 0 (-1)) α lam
        (fun _ ↦ ()) 1 = EuclideanSpace.single 0 1 := by
      rw [pssIterateX_one, hS1]
      refine errataMain_pssSubproblemMinimizer_pos _ hlam_pos _ ?_
      simp only [PiLp.single_apply, ↓reduceIte, lam]; linarith
    refine ⟨?_, hx1, (pssIterateY_one _ _ _ _ _).trans hx1⟩
    simp only [hS1, PiLp.single_apply, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]; norm_num
  | succ k hk ih =>
    obtain ⟨hSk, hxk, hyk⟩ := ih (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hS_next :
        (pssGradSeq errataMainExampleProblem (EuclideanSpace.single 0 (-1)) α lam
          (fun _ ↦ ()) (m + 2)) 0 = 1 - 2 * α ^ (m + 1) := by
      rw [pssGradSeq_succ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hSk, hxk]
      have hs : (errataMainExampleProblem.s (EuclideanSpace.single 0 1) ()) 0 = 1 := by
        simp [errataMainExampleProblem]
      have hm_sub : m + 1 - 1 = m := by omega
      rw [hs, hm_sub, pow_succ]; ring
    have hpow_ge : (11 : ℝ) / 13 ≤ α ^ (m + 1) := errataMain_alpha_pow_ge hI (by omega)
    have hx_next :
        pssIterateX errataMainExampleProblem (EuclideanSpace.single 0 (-1)) α lam
          (fun _ ↦ ()) (m + 2) = EuclideanSpace.single 0 1 := by
      rw [pssIterateX_succ]
      refine errataMain_pssSubproblemMinimizer_pos _ hlam_pos _ ?_
      rw [hS_next]; simp only [PiLp.single_apply, ↓reduceIte, lam]; nlinarith
    have hy_next :
        pssIterateY errataMainExampleProblem (EuclideanSpace.single 0 (-1)) α lam
          (fun _ ↦ ()) (m + 2) = EuclideanSpace.single 0 1 := by
      rw [pssIterateY_succ, hyk, hx_next, ← add_smul, add_sub_cancel, one_smul]
    exact ⟨hS_next, hx_next, hy_next⟩

/-- Realization of Algorithm 1 on `prob` starting from `\bar{z}_0`, where
at each outer iteration `k + 1`, candidates `j \in \{1, \dots, n\}` are produced by
`PSS(\bar{z}_k, \alpha, \lambda, I)` (`(x_{I+1}, y_{I+1})`) and `PB` returns candidate
`sel k : Fin n`. -/
noncomputable def sppmIterates {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (prob : CompositeObjective d Ω) (zBar₀ : EuclideanSpace ℝ (Fin d))
    (α lam : ℝ) {n : ℕ} (I : ℕ) (ξ : ℕ → Fin n → ℕ → Ω) (sel : ℕ → Fin n) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (zBar₀, zBar₀)
  | k + 1 =>
    let zPrev := (sppmIterates prob zBar₀ α lam I ξ sel k).1
    let j := sel k
    (pssIterateX prob zPrev α lam (ξ k j) (I + 1),
     pssIterateY prob zPrev α lam (ξ k j) (I + 1))

private lemma errataMain_sppmIterates_eq {I n : ℕ} (hI : 1 ≤ I)
    (ξ : ℕ → Fin n → ℕ → Unit) (sel : ℕ → Fin n) (k : ℕ) :
    let lam : ℝ := 3 * (I : ℝ)
    let α : ℝ := ((I : ℝ) / 2 + lam * 2) / (1 + (I : ℝ) / 2 + lam * 2)
    sppmIterates errataMainExampleProblem (EuclideanSpace.single 0 1) α lam I ξ sel k =
      (EuclideanSpace.single 0 ((-1 : ℝ) ^ k), EuclideanSpace.single 0 ((-1 : ℝ) ^ k)) := by
  intro lam α
  induction k with
  | zero => simp [sppmIterates]
  | succ m ih =>
    have hξ : ξ m (sel m) = fun _ ↦ () := funext fun _ ↦ rfl
    simp only [sppmIterates, ih, hξ]
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm1 : (-1 : ℝ) ^ m = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
      have hm2 : (-1 : ℝ) ^ (m + 1) = -1 := by rw [pow_succ, hm1]; ring
      obtain ⟨_, hx, hy⟩ := errataMain_pss_from_pos hI (I + 1) (by omega) le_rfl
      rw [hm1, hm2]; exact Prod.ext hx hy
    · have hm1 : (-1 : ℝ) ^ m = -1 := by rw [hr, pow_succ, pow_mul]; norm_num
      have hm2 : (-1 : ℝ) ^ (m + 1) = 1 := by rw [pow_succ, hm1]; ring
      obtain ⟨_, hx, hy⟩ := errataMain_pss_from_neg hI (I + 1) (by omega) le_rfl
      rw [hm1, hm2]; exact Prod.ext hx hy

/-- Compiling counterexample to literal Theorem 6.2: on
`errataMainExampleProblem` (which satisfies `(A1)`–`(A5)` with `\kappa = 2 > 1` and
`\sigma = 0`), for every `K, I, n, q \ge 1`, setting `\lambda = 3 I` and
`\alpha = \frac{I/2 + 2\lambda}{1 + I/2 + 2\lambda}` satisfies `\lambda \mu \ge 3`,
`\alpha \in (0, 1)`, `\eqref{def:tau}` (`pssStepsizeCond`), and `\eqref{ineq:q}`, yet for
every realization of Algorithm 1 starting from `\bar{z}_0 = e_1`,
`(\bar{z}_k, \bar{w}_k) = ((-1)^k e_1, (-1)^k e_1)` and `\phi(\bar{w}_k) - \phi_* = 1/2`
for all `1 \le k \le K`. Consequently, `\min_{1 \le k \le K} \phi(\bar{w}_k) - \phi_* > \varepsilon`
with probability `1` whenever `\varepsilon < 1/2`. -/
theorem thm_main_literal_counterexample {K I n q : ℕ}
    (_hK : 1 ≤ K) (hI : 1 ≤ I) (_hn : 1 ≤ n) (_hq : 1 ≤ q) :
    let lam : ℝ := 3 * (I : ℝ)
    let α : ℝ := ((I : ℝ) / 2 + lam * 2) / (1 + (I : ℝ) / 2 + lam * 2)
    let τ : ℝ := 8 * (α ^ I * (errataMainExampleProblem.σ * errataMainExampleProblem.D +
        errataMainExampleProblem.L * errataMainExampleProblem.D ^ 2 / 2) +
      lam * errataMainExampleProblem.σ ^ 2 / (I : ℝ))
    1 < errataMainExampleProblem.condNum ∧
    EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈ errataMainExampleProblem.domH ∧
    3 ≤ lam * errataMainExampleProblem.μ ∧
    0 < α ∧ α < 1 ∧
    pssStepsizeCond I lam errataMainExampleProblem.L α ∧
    18 * (1 + lam * errataMainExampleProblem.μ) * errataMainExampleProblem.σ ^ 2 /
      (lam * errataMainExampleProblem.L ^ 2 * τ) ≤ (q : ℝ) ∧
    ∀ (ξ : ℕ → Fin n → ℕ → Unit) (sel : ℕ → Fin n),
      (∀ k ∈ Finset.Icc 1 K,
        sppmIterates errataMainExampleProblem
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) α lam I ξ sel k =
          (EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ k),
           EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ k)) ∧
        errataMainExampleProblem.compositeObj
            (sppmIterates errataMainExampleProblem
              (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) α lam I ξ sel k).2 -
          errataMainExampleProblem.globalMinVal = 1 / 2) ∧
      ∀ {ε : ℝ}, ε < 1 / 2 →
        ¬ ∃ k ∈ Finset.Icc 1 K,
          errataMainExampleProblem.compositeObj
            (sppmIterates errataMainExampleProblem
              (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) α lam I ξ sel k).2 -
            errataMainExampleProblem.globalMinVal ≤ ε := by
  intro lam α τ
  have hI_pos : (0 : ℝ) < (I : ℝ) := by positivity
  have hI_ge : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast hI
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.zero_le q
  have hnum_pos : 0 < (I : ℝ) / 2 + lam * 2 := by positivity
  have hden_pos : 0 < 1 + (I : ℝ) / 2 + lam * 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [errataMainExampleProblem_condNum]; norm_num
  · rw [mem_errataMain_domH_iff]; simp
  · simp only [lam, errataMainExampleProblem]; linarith
  · exact div_pos hnum_pos hden_pos
  · rw [div_lt_one hden_pos]; linarith
  · rw [pssStepsizeCond_iff]; simp only [α, errataMainExampleProblem]; exact le_rfl
  · simp only [τ, errataMainExampleProblem, zero_mul, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
      zero_div]
    exact hq_nonneg
  · intro ξ sel
    have hall : ∀ k ∈ Finset.Icc 1 K,
        sppmIterates errataMainExampleProblem
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) α lam I ξ sel k =
          (EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ k),
           EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ k)) ∧
        errataMainExampleProblem.compositeObj
            (sppmIterates errataMainExampleProblem
              (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) α lam I ξ sel k).2 -
          errataMainExampleProblem.globalMinVal = 1 / 2 := by
      intro k _
      have hit := errataMain_sppmIterates_eq hI ξ sel k
      refine ⟨hit, ?_⟩
      rw [hit, errataMainExampleProblem_compositeObj_single,
        errataMainExampleProblem_globalMinVal]
      have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linarith
    refine ⟨hall, fun {ε} hε hex ↦ ?_⟩
    obtain ⟨k, hk, hle⟩ := hex
    have hgap := (hall k hk).2
    linarith

end Papers.arxiv_2402_08992
