module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. L. S. Prakasa Rao, "Estimation of bid
   and ask pricing for European option under mixed fractional Brownian motion environment with
   superimposed jumps", arXiv:2406.16373 (v1), https://arxiv.org/abs/2406.16373. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2406_16373.Pricing
public import Papers.arxiv_2406_16373.Processes

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Log-Normal Jump Distributions, Closed-Form Mixture CDF, and Canonical Realization

This module formalizes Section 4 of B. L. S. Prakasa Rao's paper *Estimation of bid and ask pricing
for European option under mixed fractional Brownian motion environment with superimposed jumps*
(`arXiv:2406.16373v1`, lines 365–409), together with a complete concrete 4-factor probability space
realizing the jump-mixed-fBM model in the arbitrage-free regime `H ∈ (3 / 4, 1)` and concrete
counterexamples to two typographical omissions in the source formulas:

1. **Log-normal jump moments and Gaussian log-returns**: positivity, `L^p` membership, exact
   mean `E[J_0] = exp (μ₁ + σ₁² / 2)`, Gaussian law of `log J_i`, exponential representation of the
   compound jump multiplier `J(t) = exp (∑_{i < N(t)} log J_i)`, and Gaussian law of the summed
   log-return `R_T + ∑_{i < n} log J_i`.
2. **Closed-form Poisson–Gaussian mixture CDF and Wang transform**: `logNormalJumpGn`,
   unconditional and conditional Poisson decomposition `cdf_sdeJumpStock_eq_tsum_cond_event` and
   `cdf_sdeJumpStock_eq_tsum_cond`, the repaired closed-form CDF series
   `cdf_sdeJumpStock_logNormal_eq_tsum`, and the repaired Wang transform formula
   `wangTransform_logNormalJumpGn_eq`.
3. **Canonical 4-factor probability space and intended-domain witness**: `JumpMixedFBMSpace`,
   `jumpMixedFBMLaw`, `canonWH`, `canonW`, `canonN`, `canonJ`, full joint 4-way independence,
   and an explicit non-degenerate witness at `H = 4 / 5` (`3 / 4 < H < 1`) where the CDF series,
   `L^2(P)` membership (hence Wang distorted integrability), and atomlessness (`NullSingletonClass`)
   all hold simultaneously.
4. **Source discrepancies and boundary witnesses**: Lean counterexamples on `jumpMixedFBMLaw` for
   the omitted inner minus sign in Section 3 (line 338) and the two missing-volatility-coefficient
   omissions in Section 4 (lines 393 and 408), plus a routine positive-support boundary check at
   `x = 0`.

## Main declarations

* `Papers.«arxiv-2406.16373».ae_pos_of_hasLaw_logNormalMeasure`,
  `Papers.«arxiv-2406.16373».memLp_of_hasLaw_logNormalMeasure`,
  `Papers.«arxiv-2406.16373».integral_eq_of_hasLaw_logNormalMeasure`,
  `Papers.«arxiv-2406.16373».hasLaw_log_of_hasLaw_logNormalMeasure`,
  `Papers.«arxiv-2406.16373».ae_jumpMultiplier_eq_exp_sum_log`,
  `Papers.«arxiv-2406.16373».hasLaw_logReturnMixedFBM_add_sum_log`.
* `Papers.«arxiv-2406.16373».logNormalJumpGn`,
  `Papers.«arxiv-2406.16373».cdf_sdeJumpStock_eq_tsum_cond_event`,
  `Papers.«arxiv-2406.16373».cdf_sdeJumpStock_eq_tsum_cond`,
  `Papers.«arxiv-2406.16373».cdf_sdeJumpStock_logNormal_eq_tsum`,
  `Papers.«arxiv-2406.16373».wangTransform_logNormalJumpGn_eq`.
* `Papers.«arxiv-2406.16373».JumpMixedFBMSpace`,
  `Papers.«arxiv-2406.16373».jumpMixedFBMLaw`,
  `Papers.«arxiv-2406.16373».canonWH`, `Papers.«arxiv-2406.16373».canonW`,
  `Papers.«arxiv-2406.16373».canonN`, `Papers.«arxiv-2406.16373».canonJ`,
  `Papers.«arxiv-2406.16373».intendedDomain_witness`.
* `Papers.«arxiv-2406.16373».boundary_cdf_logNormal_at_zero`,
  `Papers.«arxiv-2406.16373».sourceErrata_callAsk_missing_inner_neg`,
  `Papers.«arxiv-2406.16373».sourceErrata_cdf_missing_vol_coeffs`,
  `Papers.«arxiv-2406.16373».sourceErrata_wang_logNormalJumpGn_missing_vol_coeffs`.

## Source correspondence

* Section 4 (`arXiv:2406.16373v1`, lines 365–409):
  * Line 367: `integral_eq_of_hasLaw_logNormalMeasure`.
  * Line 368: `hasLaw_log_of_hasLaw_logNormalMeasure`.
  * Line 369: `ae_jumpMultiplier_eq_exp_sum_log`.
  * Lines 373–388: `cdf_sdeJumpStock_eq_tsum_cond_event`, `cdf_sdeJumpStock_eq_tsum_cond`.
  * Line 390: `hasLaw_logReturnMixedFBM_add_sum_log`.
  * Lines 398–403 (repaired log-normal mixture CDF and `G_n(x)`): `logNormalJumpGn`,
    `cdf_sdeJumpStock_logNormal_eq_tsum` (with explicit positive-support guard `0 < x`, and
    `cdf_sdeJumpStock_of_nonpos` / `boundary_cdf_logNormal_at_zero` for `x ≤ 0`).
  * Lines 406–408 (repaired): `wangTransform_logNormalJumpGn_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2406_16373

/-! ### 1. Log-normal jump properties and Gaussian log-return sums -/

section LogNormalJumps

private lemma memLp_id_logNormalMeasure (m : ℝ) (v : ℝ≥0) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (id : ℝ → ℝ) p (logNormalMeasure m v) := by
  by_cases hp0 : p = 0
  · rw [hp0]
    exact memLp_zero_iff_aestronglyMeasurable.mpr aestronglyMeasurable_id
  · rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp aestronglyMeasurable_id]
    have hint : Integrable (fun x : ℝ ↦ |x| ^ p.toReal) (logNormalMeasure m v) := by
      refine (integrable_rpow_logNormalMeasure m v p.toReal).congr ?_
      filter_upwards [ae_pos_logNormalMeasure m v] with x hx
      rw [abs_of_pos hx]
    have heq : (fun x : ℝ ↦ ‖id x‖ₑ ^ p.toReal) =ᵐ[logNormalMeasure m v]
        fun x : ℝ ↦ ENNReal.ofReal (|x| ^ p.toReal) := by
      filter_upwards [ae_pos_logNormalMeasure m v] with x _
      rw [id_eq, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg x) ENNReal.toReal_nonneg]
    rw [lintegral_congr_ae heq,
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top

/-- A log-normally distributed random variable is almost surely strictly positive. -/
theorem ae_pos_of_hasLaw_logNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hY : HasLaw Y (logNormalMeasure m v) P) :
    ∀ᵐ ω ∂P, 0 < Y ω :=
  (hY.ae_iff (p := fun x : ℝ ↦ 0 < x) (by fun_prop)).mpr (ae_pos_logNormalMeasure m v)

/-- A log-normally distributed random variable belongs to `L^p(P)` for every finite `p ≠ ∞`. -/
theorem memLp_of_hasLaw_logNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hY : HasLaw Y (logNormalMeasure m v) P)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp Y p P :=
  hY.memLp (memLp_id_logNormalMeasure m v hp)

/-- A log-normally distributed random variable is square-integrable (`MemLp Y 2 P`). -/
theorem memLp_two_of_hasLaw_logNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hY : HasLaw Y (logNormalMeasure m v) P) :
    MemLp Y 2 P :=
  memLp_of_hasLaw_logNormalMeasure hY ENNReal.ofNat_ne_top

/-- A log-normally distributed random variable is integrable under `P`. -/
theorem integrable_of_hasLaw_logNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hY : HasLaw Y (logNormalMeasure m v) P) :
    Integrable Y P := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  exact (memLp_of_hasLaw_logNormalMeasure hY ENNReal.one_ne_top).integrable le_rfl

/-- **Expectation of a log-normal jump**:
`E[Y] = exp (μ₁ + (1 / 2) * σ₁ ^ 2)` when `Y ∼ logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal`. -/
theorem integral_eq_of_hasLaw_logNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {μ₁ σ₁ : ℝ} (hY : HasLaw Y (logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal) P) :
    ∫ ω, Y ω ∂P = Real.exp (μ₁ + (1 / 2) * σ₁ ^ 2) := by
  rw [hY.integral_eq, integral_id_logNormalMeasure, Real.coe_toNNReal _ (sq_nonneg σ₁)]
  congr 1
  ring

/-- **Gaussian law of the log-jump**:
if `Y ∼ logNormalMeasure m v`, then `log Y ∼ gaussianReal m v`. -/
theorem hasLaw_log_of_hasLaw_logNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hY : HasLaw Y (logNormalMeasure m v) P) :
    HasLaw (fun ω ↦ Real.log (Y ω)) (gaussianReal m v) P := by
  have hlog : HasLaw Real.log (gaussianReal m v) (logNormalMeasure m v) :=
    { aemeasurable := measurable_log.aemeasurable
      map_eq := by
        rw [logNormalMeasure_map_exp, Measure.map_map measurable_log measurable_exp]
        have hid : Real.log ∘ Real.exp = id := funext Real.log_exp
        rw [hid, Measure.map_id] }
  exact hlog.comp hY

/-- **Exponential representation of the compound jump multiplier**:
when every jump `J i` is almost surely positive,
`jumpMultiplier N J t ω = exp (∑ i ∈ Finset.range (N t ω), log (J i ω))` almost surely. -/
theorem ae_jumpMultiplier_eq_exp_sum_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : ℝ≥0 → Ω → ℕ) {J : ℕ → Ω → ℝ} (hJ : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, jumpMultiplier N J t ω = Real.exp (∑ i ∈ Finset.range (N t ω), Real.log (J i ω)) := by
  filter_upwards [ae_all_iff.mpr hJ] with ω hω
  rw [jumpMultiplier_apply, Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ (Real.exp_log (hω i)).symm

/-- Gaussian law of a finite sum `∑ i ∈ Finset.range n, Real.log (J i)` of i.i.d. log-normal
jumps. -/
theorem hasLaw_sum_log_of_logNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ₁ σ₁ : ℝ} {J : ℕ → Ω → ℝ} (hJ_ind : iIndepFun J P)
    (hJ_law : ∀ i, HasLaw (J i) (logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal) P) (n : ℕ) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, Real.log (J i ω))
      (gaussianReal ((n : ℝ) * μ₁) (((n : ℝ) * σ₁ ^ 2).toNNReal)) P := by
  have : IsProbabilityMeasure P := hJ_ind.isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun i ω ↦ Real.log (J i ω)
  have hX_ind : iIndepFun X P := hJ_ind.comp (fun _ ↦ Real.log) (fun _ ↦ measurable_log)
  have hX_law : ∀ i, HasLaw (X i) (gaussianReal μ₁ (σ₁ ^ 2).toNNReal) P :=
    fun i ↦ hasLaw_log_of_hasLaw_logNormalMeasure (hJ_law i)
  induction n with
  | zero =>
    have h0 : (fun ω ↦ ∑ i ∈ Finset.range 0, X i ω) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      ae_of_all _ fun _ ↦ by simp
    simpa only [Nat.cast_zero, zero_mul, Real.toNNReal_zero, gaussianReal_zero_var] using
      hasLaw_dirac_of_ae_eq h0
  | succ n ih =>
    have hind0 := hX_ind.indepFun_sum_range_succ₀ (fun i ↦ (hX_law i).aemeasurable) n
    have hsum_eq : (∑ j ∈ Finset.range n, X j) = fun ω ↦ ∑ j ∈ Finset.range n, X j ω := by
      ext ω; simp [Finset.sum_apply]
    rw [hsum_eq] at hind0
    have hadd := hind0.hasLaw_add ih (hX_law n)
    rw [gaussianReal_conv_gaussianReal] at hadd
    have hm : (n : ℝ) * μ₁ + μ₁ = ((n + 1 : ℕ) : ℝ) * μ₁ := by
      push_cast; ring
    have hv : (((n : ℝ) * σ₁ ^ 2).toNNReal + (σ₁ ^ 2).toNNReal) =
        (((n + 1 : ℕ) : ℝ) * σ₁ ^ 2).toNNReal := by
      apply NNReal.coe_injective
      push_cast
      rw [Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg σ₁)),
        Real.coe_toNNReal _ (sq_nonneg σ₁),
        Real.coe_toNNReal _ (mul_nonneg (by positivity) (sq_nonneg σ₁))]
      ring
    rw [hm, hv] at hadd
    refine hadd.congr (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Pi.add_apply, X]
    exact Finset.sum_range_succ (fun i ↦ Real.log (J i ω)) n

/-- **Gaussian law of `logReturnMixedFBM + ∑_{i < n} log J_i`**:
for fixed jump count `n`, `R_T + ∑_{i < n} log J_i` is Gaussian with mean
`r T - (1 / 2) σ² T - (1 / 2) ε² T^{2 H} + n μ₁` and variance
`σ² T + ε² T^{2 H} + n σ₁²`. -/
theorem hasLaw_logReturnMixedFBM_add_sum_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) (r σ ε μ₁ σ₁ : ℝ) {W W_H : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {J : ℕ → Ω → ℝ} (hJ_ind : iIndepFun J P)
    (hJ_law : ∀ i, HasLaw (J i) (logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal) P)
    (T : ℝ≥0) (n : ℕ) (hind_BM : IndepFun (W T) (W_H T) P)
    (hind_WJ : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω i ↦ J i ω) P) :
    HasLaw (fun ω ↦ logReturnMixedFBM r σ ε H W W_H T ω + ∑ i ∈ Finset.range n, Real.log (J i ω))
      (gaussianReal
        (r * (T : ℝ) - (1 / 2) * σ ^ 2 * (T : ℝ) - (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H) +
          (n : ℝ) * μ₁)
        ((σ ^ 2 * (T : ℝ) + ε ^ 2 * (T : ℝ) ^ (2 * H) + (n : ℝ) * σ₁ ^ 2).toNNReal)) P := by
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hR_law := hasLaw_logReturnMixedFBM hH r σ ε hW hWH hind_BM
  have hS_law := hasLaw_sum_log_of_logNormal hJ_ind hJ_law n
  have hφ : Measurable fun p : ℝ × ℝ ↦
      r * (T : ℝ) - (1 / 2) * σ ^ 2 * (T : ℝ) - (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H) +
        σ * p.1 + ε * p.2 := by fun_prop
  have hψ : Measurable fun q : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, Real.log (q i) := by fun_prop
  have hind_RS : IndepFun (logReturnMixedFBM r σ ε H W W_H T)
      (fun ω ↦ ∑ i ∈ Finset.range n, Real.log (J i ω)) P :=
    (hind_WJ.comp hφ hψ).congr
      (ae_of_all _ fun ω ↦ (logReturnMixedFBM_apply r σ ε H W W_H T ω).symm)
      (ae_of_all _ fun _ ↦ rfl)
  have hadd := hind_RS.hasLaw_add hR_law hS_law
  rw [gaussianReal_conv_gaussianReal] at hadd
  have hv :
      ((σ ^ 2 * (T : ℝ) + ε ^ 2 * (T : ℝ) ^ (2 * H)).toNNReal + ((n : ℝ) * σ₁ ^ 2).toNNReal) =
        (σ ^ 2 * (T : ℝ) + ε ^ 2 * (T : ℝ) ^ (2 * H) + (n : ℝ) * σ₁ ^ 2).toNNReal := by
    apply NNReal.coe_injective
    have hv1 : 0 ≤ σ ^ 2 * (T : ℝ) + ε ^ 2 * (T : ℝ) ^ (2 * H) := by positivity
    have hv2 : 0 ≤ (n : ℝ) * σ₁ ^ 2 := by positivity
    rw [NNReal.coe_add, Real.coe_toNNReal _ hv1, Real.coe_toNNReal _ hv2,
      Real.coe_toNNReal _ (add_nonneg hv1 hv2)]
  rw [hv] at hadd
  exact hadd

end LogNormalJumps

/-! ### 2. Closed-form Poisson–Gaussian mixture CDF and Wang transform -/

section LogNormalMixtureCDF

/-- The `n`-th conditional Gaussian CDF term `G_n(x)` for the log-normal jump model:
`Φ((log x - log s₀ - (r T - (1 / 2) σ² T - (1 / 2) ε² T^{2H} + n μ₁)) /
  √(σ² T + ε² T^{2H} + n σ₁²))`. -/
def logNormalJumpGn (s₀ r σ ε H μ₁ σ₁ : ℝ) (T : ℝ≥0) (n : ℕ) (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1)
    ((Real.log x - Real.log s₀ -
      (r * (T : ℝ) - (1 / 2) * σ ^ 2 * (T : ℝ) - (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H) +
        (n : ℝ) * μ₁)) /
      √(σ ^ 2 * (T : ℝ) + ε ^ 2 * (T : ℝ) ^ (2 * H) + (n : ℝ) * σ₁ ^ 2))

/-- Definitional unfolding of `logNormalJumpGn`. -/
theorem logNormalJumpGn_def (s₀ r σ ε H μ₁ σ₁ : ℝ) (T : ℝ≥0) (n : ℕ) (x : ℝ) :
    logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x =
      cdf (gaussianReal 0 1)
        ((Real.log x - Real.log s₀ -
          (r * (T : ℝ) - (1 / 2) * σ ^ 2 * (T : ℝ) - (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H) +
            (n : ℝ) * μ₁)) /
          √(σ ^ 2 * (T : ℝ) + ε ^ 2 * (T : ℝ) ^ (2 * H) + (n : ℝ) * σ₁ ^ 2)) :=
  logNormalJumpGn.eq_def s₀ r σ ε H μ₁ σ₁ T n x

/-- Pointwise evaluation formula for `logNormalJumpGn`. -/
@[simp, grind =]
theorem logNormalJumpGn_apply (s₀ r σ ε H μ₁ σ₁ : ℝ) (T : ℝ≥0) (n : ℕ) (x : ℝ) :
    logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x =
      cdf (gaussianReal 0 1)
        ((Real.log x - Real.log s₀ -
          (r * (T : ℝ) - (1 / 2) * σ ^ 2 * (T : ℝ) - (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H) +
            (n : ℝ) * μ₁)) /
          √(σ ^ 2 * (T : ℝ) + ε ^ 2 * (T : ℝ) ^ (2 * H) + (n : ℝ) * σ₁ ^ 2)) :=
  logNormalJumpGn.eq_def s₀ r σ ε H μ₁ σ₁ T n x

/-- Strict positivity `0 < logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x`. -/
theorem logNormalJumpGn_pos (s₀ r σ ε H μ₁ σ₁ : ℝ) (T : ℝ≥0) (n : ℕ) (x : ℝ) :
    0 < logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x :=
  cdf_gaussianReal_pos 0 one_ne_zero _

/-- Strict upper bound `logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x < 1`. -/
theorem logNormalJumpGn_lt_one (s₀ r σ ε H μ₁ σ₁ : ℝ) (T : ℝ≥0) (n : ℕ) (x : ℝ) :
    logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x < 1 :=
  cdf_gaussianReal_lt_one 0 one_ne_zero _

/-- Open unit interval membership `logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x ∈ Set.Ioo 0 1`. -/
theorem logNormalJumpGn_mem_Ioo (s₀ r σ ε H μ₁ σ₁ : ℝ) (T : ℝ≥0) (n : ℕ) (x : ℝ) :
    logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨logNormalJumpGn_pos s₀ r σ ε H μ₁ σ₁ T n x, logNormalJumpGn_lt_one s₀ r σ ε H μ₁ σ₁ T n x⟩

/-- Summability of the Poisson-weighted `logNormalJumpGn` mixture series. -/
theorem summable_logNormalJumpGn_mul_poisson (s₀ r σ ε H μ₁ σ₁ : ℝ) (lam T : ℝ≥0) (x : ℝ) :
    Summable fun n : ℕ ↦
      logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x *
        (Real.exp (-(lam : ℝ) * (T : ℝ)) * ((lam : ℝ) * (T : ℝ)) ^ n / (n ! : ℝ)) := by
  have hsum : Summable fun n : ℕ ↦
      Real.exp (-(lam : ℝ) * (T : ℝ)) * ((lam : ℝ) * (T : ℝ)) ^ n / (n ! : ℝ) := by
    simpa only [NNReal.coe_mul, neg_mul] using (hasSum_one_poissonMeasure (lam * T)).summable
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum
  · exact mul_nonneg (logNormalJumpGn_pos _ _ _ _ _ _ _ _ _ _).le (by positivity)
  · exact mul_le_of_le_one_left (by positivity) (logNormalJumpGn_lt_one _ _ _ _ _ _ _ _ _ _).le

private lemma aemeasurable_sdeJumpStock_raw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (s₀ r σ ε : ℝ) {W W_H : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    {T : ℝ≥0} (hW : AEMeasurable (W T) P) (hWH : AEMeasurable (W_H T) P)
    (hN : AEMeasurable (N T) P) (hJ : ∀ i, AEMeasurable (J i) P) :
    AEMeasurable (sdeJumpStock s₀ r σ ε H W W_H N J T) P := by
  have hgeom : AEMeasurable (sdeGeomMixedFBM s₀ r σ ε H W W_H T) P := by
    have heq : sdeGeomMixedFBM s₀ r σ ε H W W_H T =
        fun ω ↦ s₀ * Real.exp (r * (T : ℝ) - (1 / 2) * σ ^ 2 * (T : ℝ) -
          (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H) + σ * W T ω + ε * W_H T ω) :=
      funext fun ω ↦ sdeGeomMixedFBM_apply s₀ r σ ε H W W_H T ω
    rw [heq]
    exact (((hW.const_mul σ).const_add _).add (hWH.const_mul ε)).exp.const_mul s₀
  have hmult : AEMeasurable (jumpMultiplier N J T) P := by
    have hm : Measurable fun p : ℕ × (ℕ → ℝ) ↦ ∏ i ∈ Finset.range p.1, p.2 i :=
      measurable_from_prod_countable_right fun n ↦
        Finset.measurable_prod (Finset.range n) fun i _ ↦ measurable_pi_apply i
    have heq : jumpMultiplier N J T = fun ω ↦ ∏ i ∈ Finset.range (N T ω), J i ω :=
      funext fun ω ↦ jumpMultiplier_apply N J T ω
    rw [heq]
    exact hm.comp_aemeasurable (hN.prodMk (aemeasurable_pi_iff.mpr hJ))
  have heq : sdeJumpStock s₀ r σ ε H W W_H N J T =
      fun ω ↦ sdeGeomMixedFBM s₀ r σ ε H W W_H T ω * jumpMultiplier N J T ω :=
    funext fun ω ↦ sdeJumpStock_apply s₀ r σ ε H W W_H N J T ω
  rw [heq]
  exact hgeom.mul hmult

/-- For `x ≤ 0`, `cdf (P.map (sdeJumpStock s₀ r σ ε H W W_H N J T)) x = 0` whenever `0 < s₀`
and each jump `J i` is almost surely positive. -/
theorem cdf_sdeJumpStock_of_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀) (r σ ε : ℝ)
    {W W_H : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {T : ℝ≥0}
    (hW : AEMeasurable (W T) P) (hWH : AEMeasurable (W_H T) P)
    (hN : AEMeasurable (N T) P) (hJ_meas : ∀ i, AEMeasurable (J i) P)
    (hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω) {x : ℝ} (hx : x ≤ 0) :
    cdf (P.map (sdeJumpStock s₀ r σ ε H W W_H N J T)) x = 0 := by
  have hS_meas := aemeasurable_sdeJumpStock_raw (H := H) s₀ r σ ε hW hWH hN hJ_meas
  have : IsProbabilityMeasure (P.map (sdeJumpStock s₀ r σ ε H W W_H N J T)) :=
    (Measure.isProbabilityMeasure_map_iff hS_meas).mpr inferInstance
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hS_meas measurableSet_Iic]
  have hsub : sdeJumpStock s₀ r σ ε H W W_H N J T ⁻¹' Set.Iic x ⊆
      {ω | ¬ 0 < sdeJumpStock s₀ r σ ε H W W_H N J T ω} :=
    fun ω (hω : sdeJumpStock s₀ r σ ε H W W_H N J T ω ≤ x) hpos ↦ by linarith
  have hnull : P (sdeJumpStock s₀ r σ ε H W W_H N J T ⁻¹' Set.Iic x) = 0 :=
    measure_mono_null hsub (ae_iff.mp (ae_sdeJumpStock_pos hs₀ r σ ε H W W_H N hJ_pos T))
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

private lemma ae_sdeJumpStock_le_iff_logReturn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀) (r σ ε : ℝ) (W W_H : ℝ≥0 → Ω → ℝ)
    (N : ℝ≥0 → Ω → ℕ) {J : ℕ → Ω → ℝ} (hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω)
    (T : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    ∀ᵐ ω ∂P, (sdeJumpStock s₀ r σ ε H W W_H N J T ω ≤ x) ↔
      logReturnMixedFBM r σ ε H W W_H T ω + ∑ i ∈ Finset.range (N T ω), Real.log (J i ω) ≤
        Real.log x - Real.log s₀ := by
  filter_upwards [ae_jumpMultiplier_eq_exp_sum_log N hJ_pos T] with ω hω
  rw [sdeJumpStock_apply, sdeGeomMixedFBM_eq_mul_exp, hω, mul_assoc, ← Real.exp_add]
  have hdiv : s₀ * Real.exp (logReturnMixedFBM r σ ε H W W_H T ω +
      ∑ i ∈ Finset.range (N T ω), Real.log (J i ω)) ≤ x ↔
      Real.exp (logReturnMixedFBM r σ ε H W W_H T ω +
        ∑ i ∈ Finset.range (N T ω), Real.log (J i ω)) ≤ x / s₀ := by
    rw [le_div_iff₀ hs₀, mul_comm]
  rw [hdiv, ← Real.le_log_iff_exp_le (div_pos hx hs₀), Real.log_div hx.ne' hs₀.ne']

private lemma cdf_sdeJumpStock_eq_tsum_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀) (r σ ε : ℝ)
    {W W_H : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {T : ℝ≥0}
    (hW : AEMeasurable (W T) P) (hWH : AEMeasurable (W_H T) P)
    (hN : AEMeasurable (N T) P) (hJ_meas : ∀ i, AEMeasurable (J i) P)
    (hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω) {x : ℝ} (hx : 0 < x) :
    cdf (P.map (sdeJumpStock s₀ r σ ε H W W_H N J T)) x =
      ∑' n : ℕ, P.real ({ω | logReturnMixedFBM r σ ε H W W_H T ω +
        ∑ i ∈ Finset.range n, Real.log (J i ω) ≤ Real.log x - Real.log s₀} ∩
        (N T ⁻¹' {n})) := by
  have hS_meas := aemeasurable_sdeJumpStock_raw (H := H) s₀ r σ ε hW hWH hN hJ_meas
  have : IsProbabilityMeasure (P.map (sdeJumpStock s₀ r σ ε H W W_H N J T)) :=
    (Measure.isProbabilityMeasure_map_iff hS_meas).mpr inferInstance
  rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hS_meas measurableSet_Iic]
  let b : ℝ := Real.log x - Real.log s₀
  let E : Set Ω := {ω | logReturnMixedFBM r σ ε H W W_H T ω +
    ∑ i ∈ Finset.range (N T ω), Real.log (J i ω) ≤ b}
  let En : ℕ → Set Ω := fun n ↦ {ω | logReturnMixedFBM r σ ε H W W_H T ω +
    ∑ i ∈ Finset.range n, Real.log (J i ω) ≤ b} ∩ (N T ⁻¹' {n})
  have hcongr : P (sdeJumpStock s₀ r σ ε H W W_H N J T ⁻¹' Set.Iic x) = P E := by
    apply measure_congr
    filter_upwards [ae_sdeJumpStock_le_iff_logReturn (H := H) hs₀ r σ ε W W_H N hJ_pos T hx]
      with ω hω
    simpa only [Set.mem_preimage, Set.mem_Iic, E, Set.mem_ofPred_eq, b] using hω
  have hUnion : E = ⋃ n : ℕ, En n := by
    ext ω
    simp only [E, En, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨N T ω, h, rfl⟩
    · rintro ⟨n, h1, rfl⟩
      exact h1
  have hdisj : Pairwise fun m n ↦ Disjoint (En m) (En n) := by
    intro m n hmn
    refine Set.disjoint_left.mpr fun ω hm hn ↦ hmn ?_
    exact hm.2.symm.trans hn.2
  have hnullMeas : ∀ n : ℕ, NullMeasurableSet (En n) P := by
    intro n
    have hm1 : AEMeasurable (fun ω ↦ logReturnMixedFBM r σ ε H W W_H T ω +
        ∑ i ∈ Finset.range n, Real.log (J i ω)) P := by
      have hR : AEMeasurable (logReturnMixedFBM r σ ε H W W_H T) P := by
        have heq : logReturnMixedFBM r σ ε H W W_H T =
            fun ω ↦ r * (T : ℝ) - (1 / 2) * σ ^ 2 * (T : ℝ) -
              (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H) + σ * W T ω + ε * W_H T ω :=
          funext fun ω ↦ logReturnMixedFBM_apply r σ ε H W W_H T ω
        rw [heq]
        exact (((hW.const_mul σ).const_add _).add (hWH.const_mul ε))
      have hS : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, Real.log (J i ω)) P := by
        have hsum := Finset.aemeasurable_sum (Finset.range n) fun i _ ↦
          measurable_log.comp_aemeasurable (hJ_meas i)
        refine hsum.congr (ae_of_all _ fun ω ↦ ?_)
        simp [Finset.sum_apply]
      exact hR.add hS
    exact (hm1.nullMeasurable measurableSet_Iic).inter
      (hN.nullMeasurable (measurableSet_singleton n))
  have hmeas_sum : P E = ∑' n : ℕ, P (En n) := by
    rw [hUnion]
    exact measure_iUnion₀ (hdisj.mono fun _ _ h ↦ h.aedisjoint) hnullMeas
  rw [measureReal_def, hcongr, hmeas_sum,
    ENNReal.tsum_toReal_eq (fun n ↦ measure_ne_top P (En n))]
  rfl

/-- **Poisson conditioning decomposition (conditional probability form)**:
`F_{S_T}(x) = ∑' n, P[R_T + ∑_{i < n} log J_i ≤ log x - log s₀ | N T ← n] * P(N T = n)`
whenever `0 < s₀`, `0 < x`, and each `J i` is almost surely positive. -/
theorem cdf_sdeJumpStock_eq_tsum_cond_event {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀) (r σ ε : ℝ)
    {W W_H : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {T : ℝ≥0}
    (hW : AEMeasurable (W T) P) (hWH : AEMeasurable (W_H T) P)
    (hN : AEMeasurable (N T) P) (hJ_meas : ∀ i, AEMeasurable (J i) P)
    (hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω) {x : ℝ} (hx : 0 < x) :
    cdf (P.map (sdeJumpStock s₀ r σ ε H W W_H N J T)) x =
      ∑' n : ℕ, (P[|N T ← n]).real {ω | logReturnMixedFBM r σ ε H W W_H T ω +
        ∑ i ∈ Finset.range n, Real.log (J i ω) ≤ Real.log x - Real.log s₀} *
        P.real {ω | N T ω = n} := by
  rw [cdf_sdeJumpStock_eq_tsum_inter hs₀ r σ ε hW hWH hN hJ_meas hJ_pos hx]
  refine tsum_congr fun n ↦ ?_
  let A : Set Ω := {ω | logReturnMixedFBM r σ ε H W W_H T ω +
    ∑ i ∈ Finset.range n, Real.log (J i ω) ≤ Real.log x - Real.log s₀}
  let B : Set Ω := N T ⁻¹' {n}
  have hA_null : NullMeasurableSet A P := by
    have hR : AEMeasurable (logReturnMixedFBM r σ ε H W W_H T) P := by
      have heq : logReturnMixedFBM r σ ε H W W_H T =
          fun ω ↦ r * (T : ℝ) - (1 / 2) * σ ^ 2 * (T : ℝ) -
            (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H) + σ * W T ω + ε * W_H T ω :=
        funext fun ω ↦ logReturnMixedFBM_apply r σ ε H W W_H T ω
      rw [heq]
      exact ((hW.const_mul σ).const_add _).add (hWH.const_mul ε)
    have hS : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, Real.log (J i ω)) P := by
      have hsum := Finset.aemeasurable_sum (Finset.range n) fun i _ ↦
        measurable_log.comp_aemeasurable (hJ_meas i)
      refine hsum.congr (ae_of_all _ fun ω ↦ ?_)
      simp [Finset.sum_apply]
    exact (hR.add hS).nullMeasurable measurableSet_Iic
  have hA_res : NullMeasurableSet A (P.restrict B) :=
    hA_null.mono_ac Measure.restrict_le_self.absolutelyContinuous
  by_cases hB : P B = 0
  · have hAB : P (A ∩ B) = 0 := measure_mono_null Set.inter_subset_right hB
    have hPB : P.real {ω | N T ω = n} = 0 := by
      rw [measureReal_def]
      change (P B).toReal = 0
      rw [hB, ENNReal.toReal_zero]
    rw [hPB, mul_zero, measureReal_def, hAB, ENNReal.toReal_zero]
  · have hcond : (P[|B]).real A = (P B)⁻¹.toReal * P.real (A ∩ B) := by
      rw [measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
        Measure.restrict_apply₀ hA_res, ENNReal.toReal_mul, measureReal_def]
    have hB_top : P B ≠ ∞ := measure_ne_top P B
    have hB_real : P.real B ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hB, hB_top⟩
    have hinv : (P B)⁻¹.toReal * P.real B = 1 := by
      rw [ENNReal.toReal_inv, ← measureReal_def, inv_mul_cancel₀ hB_real]
    change P.real (A ∩ B) = (P[|B]).real A * P.real B
    rw [hcond, mul_assoc, mul_comm (P.real (A ∩ B)) (P.real B), ← mul_assoc, hinv, one_mul]

/-- **Poisson conditioning decomposition (independent jump-count form)**:
when `N T` has law `Po(lam * T)` and is independent of `(W T, W_H T, J)`,
`F_{S_T}(x) = ∑' n, P(R_T + ∑_{i<n} log J_i ≤ log x - log s₀) * (exp (-lam T) * (lam T)^n / n!)`
for `0 < s₀` and `0 < x`. -/
theorem cdf_sdeJumpStock_eq_tsum_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀) (r σ ε : ℝ)
    {W W_H : ℝ≥0 → Ω → ℝ} {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {T : ℝ≥0}
    (hW : AEMeasurable (W T) P) (hWH : AEMeasurable (W_H T) P)
    (hN : HasLaw (N T) (poissonMeasure (lam * T)) P) (hJ_meas : ∀ i, AEMeasurable (J i) P)
    (hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω)
    (hind_N_rest : IndepFun (N T) (fun ω ↦ (W T ω, W_H T ω, fun i ↦ J i ω)) P)
    {x : ℝ} (hx : 0 < x) :
    cdf (P.map (sdeJumpStock s₀ r σ ε H W W_H N J T)) x =
      ∑' n : ℕ, P.real {ω | logReturnMixedFBM r σ ε H W W_H T ω +
          ∑ i ∈ Finset.range n, Real.log (J i ω) ≤ Real.log x - Real.log s₀} *
        (Real.exp (-(lam : ℝ) * (T : ℝ)) * ((lam : ℝ) * (T : ℝ)) ^ n / (n ! : ℝ)) := by
  rw [cdf_sdeJumpStock_eq_tsum_inter hs₀ r σ ε hW hWH hN.aemeasurable hJ_meas hJ_pos hx]
  refine tsum_congr fun n ↦ ?_
  let B : Set (ℝ × ℝ × (ℕ → ℝ)) :=
    {p | (r * (T : ℝ) - (1 / 2) * σ ^ 2 * (T : ℝ) -
      (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H) + σ * p.1 + ε * p.2.1) +
      ∑ i ∈ Finset.range n, Real.log (p.2.2 i) ≤ Real.log x - Real.log s₀}
  have hB_meas : MeasurableSet B := by
    have hfun : Measurable fun p : ℝ × ℝ × (ℕ → ℝ) ↦
        (r * (T : ℝ) - (1 / 2) * σ ^ 2 * (T : ℝ) -
          (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H) + σ * p.1 + ε * p.2.1) +
          ∑ i ∈ Finset.range n, Real.log (p.2.2 i) := by fun_prop
    exact hfun measurableSet_Iic
  have hinter : P ((fun ω ↦ (W T ω, W_H T ω, fun i ↦ J i ω)) ⁻¹' B ∩ N T ⁻¹' {n}) =
      P ((fun ω ↦ (W T ω, W_H T ω, fun i ↦ J i ω)) ⁻¹' B) * P (N T ⁻¹' {n}) := by
    rw [Set.inter_comm,
      hind_N_rest.measure_inter_preimage_eq_mul {n} B (measurableSet_singleton n) hB_meas,
      mul_comm]
  have hpre : (fun ω ↦ (W T ω, W_H T ω, fun i ↦ J i ω)) ⁻¹' B =
      {ω | logReturnMixedFBM r σ ε H W W_H T ω +
        ∑ i ∈ Finset.range n, Real.log (J i ω) ≤ Real.log x - Real.log s₀} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, logReturnMixedFBM_apply]
  have hN_prob : P.real (N T ⁻¹' {n}) =
      Real.exp (-(lam : ℝ) * (T : ℝ)) * ((lam : ℝ) * (T : ℝ)) ^ n / (n ! : ℝ) := by
    have h1 := hN.measureReal_eq (p := fun k : ℕ ↦ k = n) (measurableSet_singleton n)
    have hset : {k : ℕ | k = n} = {n} := by ext k; simp
    rw [hset, poissonMeasure_real_singleton] at h1
    have hpre_n : N T ⁻¹' {n} = {ω | N T ω = n} := rfl
    rw [hpre_n]
    simpa only [NNReal.coe_mul, neg_mul] using h1
  rw [← hpre, measureReal_def, hinter, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    hN_prob]

/-- **Closed-form CDF series for log-normal jumps**: for `0 < s₀`, `0 < T`, `(σ, ε) ≠ (0, 0)`,
`0 < H`, `0 < x`, and independent `W`, `W_H`, `N`, and i.i.d. log-normal `J`,
`F_{S_T}(x) = ∑' n, logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x * (exp (-lam T) * (lam T)^n / n!)`. -/
theorem cdf_sdeJumpStock_logNormal_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℝ} (hH : 0 < H) {s₀ : ℝ} (hs₀ : 0 < s₀) (r σ ε μ₁ σ₁ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (hσε : (σ, ε) ≠ (0, 0))
    {W W_H : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (hWH : IsFractionalBrownianMotion H W_H P)
    {lam : ℝ≥0} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ}
    (hN : IsPoissonCountingProcess lam N P)
    (hJ_ind : iIndepFun J P)
    (hJ_law : ∀ i, HasLaw (J i) (logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal) P)
    (hind_BM : IndepFun (W T) (W_H T) P)
    (hind_WJ : IndepFun (fun ω ↦ (W T ω, W_H T ω)) (fun ω i ↦ J i ω) P)
    (hind_N_rest : IndepFun (N T) (fun ω ↦ (W T ω, W_H T ω, fun i ↦ J i ω)) P)
    {x : ℝ} (hx : 0 < x) :
    cdf (P.map (sdeJumpStock s₀ r σ ε H W W_H N J T)) x =
      ∑' n : ℕ, logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x *
        (Real.exp (-(lam : ℝ) * (T : ℝ)) * ((lam : ℝ) * (T : ℝ)) ^ n / (n ! : ℝ)) := by
  have : IsProbabilityMeasure P := hWH.isProbabilityMeasure
  have hJ_pos : ∀ i, ∀ᵐ ω ∂P, 0 < J i ω := fun i ↦ ae_pos_of_hasLaw_logNormalMeasure (hJ_law i)
  rw [cdf_sdeJumpStock_eq_tsum_cond hs₀ r σ ε (hW.aemeasurable T) (hWH.aemeasurable T)
    (hN.hasLaw_eval T) (fun i ↦ (hJ_law i).aemeasurable) hJ_pos hind_N_rest hx]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hlaw := hasLaw_logReturnMixedFBM_add_sum_log hH r σ ε μ₁ σ₁ hW hWH hJ_ind hJ_law T n
    hind_BM hind_WJ
  have hv_pos : 0 < σ ^ 2 * (T : ℝ) + ε ^ 2 * (T : ℝ) ^ (2 * H) + (n : ℝ) * σ₁ ^ 2 := by
    have hdiff : 0 < σ ^ 2 * (T : ℝ) + ε ^ 2 * (T : ℝ) ^ (2 * H) := by
      have h1 := mixed_eff_var_pos (H := H) hT
        fun h ↦ hσε (Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
      linarith
    have h2 : 0 ≤ (n : ℝ) * σ₁ ^ 2 := by positivity
    linarith
  have hv_ne :
      (σ ^ 2 * (T : ℝ) + ε ^ 2 * (T : ℝ) ^ (2 * H) + (n : ℝ) * σ₁ ^ 2).toNNReal ≠ 0 := by
    simpa only [ne_eq, Real.toNNReal_eq_zero, not_le] using hv_pos
  have hprob := hlaw.measureReal_eq (p := fun y : ℝ ↦ y ≤ Real.log x - Real.log s₀)
    measurableSet_Iic
  change P.real {ω | logReturnMixedFBM r σ ε H W W_H T ω +
      ∑ i ∈ Finset.range n, Real.log (J i ω) ≤ Real.log x - Real.log s₀} =
    logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x
  rw [hprob, show {y : ℝ | y ≤ Real.log x - Real.log s₀} = Set.Iic (Real.log x - Real.log s₀) by
      ext; simp,
    ← cdf_eq_real, cdf_gaussianReal_eq_cdf_zero_one _ hv_ne,
    Real.coe_toNNReal _ hv_pos.le, logNormalJumpGn_apply]

/-- Evaluation of `wangTransform γ` on any standard Gaussian CDF value `cdf (gaussianReal 0 1) z`:
`wangTransform γ (cdf (gaussianReal 0 1) z) = cdf (gaussianReal 0 1) (z + γ)`. -/
theorem wangTransform_cdf_gaussianReal_zero_one (γ z : ℝ) :
    wangTransform γ (cdf (gaussianReal 0 1) z) = cdf (gaussianReal 0 1) (z + γ) := by
  have hz : cdf (gaussianReal 0 1) z ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨cdf_gaussianReal_pos 0 one_ne_zero z, cdf_gaussianReal_lt_one 0 one_ne_zero z⟩
  rw [wangTransform_of_mem_Ioo γ hz]
  have hinv : (gaussianReal 0 1).quantile (cdf (gaussianReal 0 1) z) = z := by
    rw [quantile_gaussianReal_zero_one hz, cdf_gaussianReal_zero_one]
    have h1 : 2 * ((1 + TauCeti.Real.erf (z / √2)) / 2) - 1 = TauCeti.Real.erf (z / √2) := by
      ring
    rw [h1, Real.erfInv_erf, mul_div_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
  rw [hinv]

/-- **Repaired Wang transform of `logNormalJumpGn`**:
`wangTransform γ (logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x)` shifts the standard-normal argument
of `logNormalJumpGn` by `+ γ`. -/
theorem wangTransform_logNormalJumpGn_eq (s₀ r σ ε H μ₁ σ₁ γ : ℝ) (T : ℝ≥0) (n : ℕ) (x : ℝ) :
    wangTransform γ (logNormalJumpGn s₀ r σ ε H μ₁ σ₁ T n x) =
      cdf (gaussianReal 0 1)
        ((Real.log x - Real.log s₀ -
          (r * (T : ℝ) - (1 / 2) * σ ^ 2 * (T : ℝ) - (1 / 2) * ε ^ 2 * (T : ℝ) ^ (2 * H) +
            (n : ℝ) * μ₁)) /
          √(σ ^ 2 * (T : ℝ) + ε ^ 2 * (T : ℝ) ^ (2 * H) + (n : ℝ) * σ₁ ^ 2) + γ) :=
  wangTransform_cdf_gaussianReal_zero_one γ _

end LogNormalMixtureCDF

/-! ### 3. Canonical 4-factor probability space and intended-domain witness -/

section CanonicalModel

/-- Canonical 4-factor sample space `(ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℕ → ℝ≥0) × (ℕ → ℝ)` supporting
independent fractional Brownian motion `W_H`, standard Brownian motion `W`, Poisson counting
process `N`, and i.i.d. log-normal jump sequence `J`. -/
abbrev JumpMixedFBMSpace : Type :=
  (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℕ → ℝ≥0) × (ℕ → ℝ)

private noncomputable def canonFbmMeasure {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    Measure (ℝ≥0 → ℝ) :=
  (exists_continuous_isFractionalBrownianMotion hH0 hH1).choose

private noncomputable def canonFbmProcess {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    ℝ≥0 → (ℝ≥0 → ℝ) → ℝ :=
  (exists_continuous_isFractionalBrownianMotion hH0 hH1).choose_spec.choose_spec.choose

private lemma isProbabilityMeasure_canonFbmMeasure {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    IsProbabilityMeasure (canonFbmMeasure hH0 hH1) :=
  (exists_continuous_isFractionalBrownianMotion hH0 hH1).choose_spec.choose

private lemma isFractionalBrownianMotion_canonFbmProcess {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    IsFractionalBrownianMotion H (canonFbmProcess hH0 hH1) (canonFbmMeasure hH0 hH1) :=
  (exists_continuous_isFractionalBrownianMotion hH0 hH1).choose_spec.choose_spec.choose_spec.1

private lemma continuous_canonFbmProcess {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (ω : ℝ≥0 → ℝ) : Continuous (canonFbmProcess hH0 hH1 · ω) :=
  (exists_continuous_isFractionalBrownianMotion hH0 hH1).choose_spec.choose_spec.choose_spec.2.1 ω

private lemma half_pos : (0 : ℝ) < 1 / 2 := by norm_num

private lemma half_le_one : (1 / 2 : ℝ) ≤ 1 := by norm_num

private noncomputable def canonBMMeasure : Measure (ℝ≥0 → ℝ) :=
  canonFbmMeasure half_pos half_le_one

private noncomputable def canonBMProcess : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ :=
  canonFbmProcess half_pos half_le_one

private lemma isProbabilityMeasure_canonBMMeasure : IsProbabilityMeasure canonBMMeasure :=
  isProbabilityMeasure_canonFbmMeasure half_pos half_le_one

private lemma isBrownianReal_canonBMProcess : IsBrownianReal canonBMProcess canonBMMeasure :=
  isBrownianReal_iff_isFractionalBrownianMotion_half.mpr
    (isFractionalBrownianMotion_canonFbmProcess half_pos half_le_one)

private lemma continuous_canonBMProcess (ω : ℝ≥0 → ℝ) : Continuous (canonBMProcess · ω) :=
  continuous_canonFbmProcess half_pos half_le_one ω

/-- Canonical 4-factor product probability measure on `JumpMixedFBMSpace` with Hurst exponent
`H ∈ (0, 1]` and log-normal jump parameters `μ₁, σ₁ : ℝ`. -/
def jumpMixedFBMLaw {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (μ₁ σ₁ : ℝ) :
    Measure JumpMixedFBMSpace :=
  (canonFbmMeasure hH0 hH1).prod
    (canonBMMeasure.prod
      (unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal)))

/-- Canonical fractional Brownian motion coordinate process on `JumpMixedFBMSpace`. -/
def canonWH {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (t : ℝ≥0) (ω : JumpMixedFBMSpace) : ℝ :=
  canonFbmProcess hH0 hH1 t ω.1

/-- Canonical standard Brownian motion coordinate process on `JumpMixedFBMSpace`. -/
def canonW (t : ℝ≥0) (ω : JumpMixedFBMSpace) : ℝ :=
  canonBMProcess t ω.2.1

/-- Canonical Poisson counting process coordinate on `JumpMixedFBMSpace`. -/
def canonN (lam : ℝ≥0) (t : ℝ≥0) (ω : JumpMixedFBMSpace) : ℕ :=
  poissonCountingProcess lam t ω.2.2.1

/-- Canonical jump-multiplier sequence coordinate on `JumpMixedFBMSpace`. -/
def canonJ (i : ℕ) (ω : JumpMixedFBMSpace) : ℝ :=
  ω.2.2.2 i

/-- Defining equation for `canonN`. -/
theorem canonN_def (lam : ℝ≥0) (t : ℝ≥0) (ω : JumpMixedFBMSpace) :
    canonN lam t ω = poissonCountingProcess lam t ω.2.2.1 :=
  canonN.eq_def lam t ω

/-- Pointwise evaluation formula for `canonJ`. -/
@[simp, grind =]
theorem canonJ_apply (i : ℕ) (ω : JumpMixedFBMSpace) :
    canonJ i ω = ω.2.2.2 i :=
  canonJ.eq_def i ω

/-- Every sample path of `canonWH hH0 hH1` is continuous. -/
theorem continuous_canonWH {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (ω : JumpMixedFBMSpace) :
    Continuous (canonWH hH0 hH1 · ω) :=
  continuous_canonFbmProcess hH0 hH1 ω.1

/-- Every sample path of `canonW` is continuous. -/
theorem continuous_canonW (ω : JumpMixedFBMSpace) :
    Continuous (canonW · ω) :=
  continuous_canonBMProcess ω.2.1

/-- `jumpMixedFBMLaw hH0 hH1 μ₁ σ₁` is a probability measure on `JumpMixedFBMSpace`. -/
instance isProbabilityMeasure_jumpMixedFBMLaw {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (μ₁ σ₁ : ℝ) :
    IsProbabilityMeasure (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) := by
  have := isProbabilityMeasure_canonFbmMeasure hH0 hH1
  have := isProbabilityMeasure_canonBMMeasure
  rw [jumpMixedFBMLaw]
  infer_instance

private lemma measurePreserving_proj1 {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (μ₁ σ₁ : ℝ) :
    MeasurePreserving (fun ω : JumpMixedFBMSpace ↦ ω.1)
      (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) (canonFbmMeasure hH0 hH1) := by
  have := isProbabilityMeasure_canonFbmMeasure hH0 hH1
  have := isProbabilityMeasure_canonBMMeasure
  exact measurePreserving_fst

private lemma measurePreserving_proj2 {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (μ₁ σ₁ : ℝ) :
    MeasurePreserving (fun ω : JumpMixedFBMSpace ↦ ω.2.1)
      (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) canonBMMeasure := by
  have := isProbabilityMeasure_canonFbmMeasure hH0 hH1
  have := isProbabilityMeasure_canonBMMeasure
  exact measurePreserving_fst.comp measurePreserving_snd

private lemma measurePreserving_proj3 {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (μ₁ σ₁ : ℝ) :
    MeasurePreserving (fun ω : JumpMixedFBMSpace ↦ ω.2.2.1)
      (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) unitExpSeqLaw := by
  have := isProbabilityMeasure_canonFbmMeasure hH0 hH1
  have := isProbabilityMeasure_canonBMMeasure
  exact measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)

private lemma measurePreserving_proj4 {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (μ₁ σ₁ : ℝ) :
    MeasurePreserving (fun ω : JumpMixedFBMSpace ↦ ω.2.2.2)
      (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁)
      (Measure.infinitePi fun _ : ℕ ↦ logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal) := by
  have := isProbabilityMeasure_canonFbmMeasure hH0 hH1
  have := isProbabilityMeasure_canonBMMeasure
  exact measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)

private lemma hasGaussianLaw_comp_measurePreserving {Ω Ω' E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] {P : Measure Ω} {P' : Measure Ω'} {proj : Ω → Ω'} {X : Ω' → E}
    (hmp : MeasurePreserving proj P P') (hX : HasGaussianLaw X P') :
    HasGaussianLaw (X ∘ proj) P where
  aemeasurable := hX.aemeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  isGaussian_map := by
    have h1 : AEMeasurable X (P.map proj) := by
      rw [hmp.map_eq]
      exact hX.aemeasurable
    rw [← AEMeasurable.map_map_of_aemeasurable h1 hmp.measurable.aemeasurable, hmp.map_eq]
    exact hX.isGaussian_map

private lemma isFractionalBrownianMotion_comp_measurePreserving {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {proj : Ω → Ω'} (hmp : MeasurePreserving proj P P')
    {H : ℝ} {X : ℝ≥0 → Ω' → ℝ} (hX : IsFractionalBrownianMotion H X P')
    (hcont : ∀ ω', Continuous (X · ω')) :
    IsFractionalBrownianMotion H (fun t ω ↦ X t (proj ω)) P where
  isGaussianProcess :=
    { hasGaussianLaw := fun I ↦
        hasGaussianLaw_comp_measurePreserving hmp (hX.isGaussianProcess.hasGaussianLaw I) }
  integral_eval t := by
    change ∫ ω, (X t ∘ proj) ω ∂P = 0
    rw [hmp.hasLaw.integral_comp (hX.aemeasurable t).aestronglyMeasurable, hX.integral_eval t]
  covariance_eval s t := by
    rw [hmp.hasLaw.covariance_fun_comp (hX.aemeasurable s) (hX.aemeasurable t),
      hX.covariance_eval s t]
  ae_continuous := ae_of_all _ fun ω ↦ hcont (proj ω)

/-- `canonWH hH0 hH1` is a fractional Brownian motion with Hurst parameter `H` under
`jumpMixedFBMLaw hH0 hH1 μ₁ σ₁`. -/
theorem isFractionalBrownianMotion_canonWH {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (μ₁ σ₁ : ℝ) :
    IsFractionalBrownianMotion H (canonWH hH0 hH1) (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) :=
  isFractionalBrownianMotion_comp_measurePreserving (measurePreserving_proj1 hH0 hH1 μ₁ σ₁)
    (isFractionalBrownianMotion_canonFbmProcess hH0 hH1) (continuous_canonFbmProcess hH0 hH1)

/-- `canonW` is a standard Brownian motion under `jumpMixedFBMLaw hH0 hH1 μ₁ σ₁`. -/
theorem isBrownianReal_canonW {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (μ₁ σ₁ : ℝ) :
    IsBrownianReal canonW (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) := by
  refine isBrownianReal_iff_isFractionalBrownianMotion_half.mpr ?_
  exact isFractionalBrownianMotion_comp_measurePreserving
    (measurePreserving_proj2 hH0 hH1 μ₁ σ₁)
    (isFractionalBrownianMotion_canonFbmProcess half_pos half_le_one) continuous_canonBMProcess

private lemma indepFun_comp_measurePreserving {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {P' : Measure Ω'} {proj : Ω → Ω'} {f : Ω' → α} {g : Ω' → β}
    (hmp : MeasurePreserving proj P P') (hf : Measurable f) (hg : Measurable g)
    (hfg : IndepFun f g P') :
    IndepFun (f ∘ proj) (g ∘ proj) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hfg ⊢
  intro s t hs ht
  have h1 : (f ∘ proj) ⁻¹' s ∩ (g ∘ proj) ⁻¹' t = proj ⁻¹' (f ⁻¹' s ∩ g ⁻¹' t) := rfl
  have h2 : (f ∘ proj) ⁻¹' s = proj ⁻¹' (f ⁻¹' s) := rfl
  have h3 : (g ∘ proj) ⁻¹' t = proj ⁻¹' (g ⁻¹' t) := rfl
  rw [h1, h2, h3, hmp.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet,
    hmp.measure_preimage (hf hs).nullMeasurableSet,
    hmp.measure_preimage (hg ht).nullMeasurableSet]
  exact hfg s t hs ht

/-- `canonN lam` is a rate-`lam` Poisson counting process under `jumpMixedFBMLaw hH0 hH1 μ₁ σ₁`. -/
theorem isPoissonCountingProcess_canonN {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1)
    (lam : ℝ≥0) (μ₁ σ₁ : ℝ) :
    IsPoissonCountingProcess lam (canonN lam) (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) := by
  have hN := isPoissonCountingProcess_poissonCountingProcess lam
  have hmp := measurePreserving_proj3 hH0 hH1 μ₁ σ₁
  refine
    { zero_time := fun ω ↦ hN.zero_time ω.2.2.1
      monotone := fun ω ↦ hN.monotone ω.2.2.1
      isCadlag := fun ω ↦ hN.isCadlag ω.2.2.1
      hasLaw_sub := fun s t hst ↦ (hN.hasLaw_sub hst).comp hmp.hasLaw
      indepFun_sub_history := fun s t hst ↦ ?_ }
  have hf : Measurable fun x : ℕ → ℝ≥0 ↦
      poissonCountingProcess lam t x - poissonCountingProcess lam s x :=
    (measurable_poissonCountingProcess lam t).sub (measurable_poissonCountingProcess lam s)
  have hg : Measurable fun x : ℕ → ℝ≥0 ↦ fun u : Set.Iic s ↦ poissonCountingProcess lam u.1 x :=
    measurable_pi_iff.mpr fun u ↦ measurable_poissonCountingProcess lam u.1
  exact indepFun_comp_measurePreserving hmp hf hg (hN.indepFun_sub_history hst)

/-- Each jump `canonJ i` has law `logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal` under
`jumpMixedFBMLaw hH0 hH1 μ₁ σ₁`. -/
theorem hasLaw_canonJ {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (μ₁ σ₁ : ℝ) (i : ℕ) :
    HasLaw (canonJ i) (logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal)
      (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) := by
  have heval : HasLaw (fun x : ℕ → ℝ ↦ x i) (logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal)
      (Measure.infinitePi fun _ : ℕ ↦ logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal) :=
    (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal) i).hasLaw
  exact (heval.comp (measurePreserving_proj4 hH0 hH1 μ₁ σ₁).hasLaw).congr
    (ae_of_all _ fun ω ↦ (canonJ_apply i ω).symm)

/-- The jump sequence `(canonJ i)_{i ∈ ℕ}` is mutually independent under
`jumpMixedFBMLaw hH0 hH1 μ₁ σ₁`. -/
theorem iIndepFun_canonJ {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (μ₁ σ₁ : ℝ) :
    iIndepFun canonJ (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) := by
  have hind : iIndepFun (fun i (x : ℕ → ℝ) ↦ x i)
      (Measure.infinitePi fun _ : ℕ ↦ logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hmp := measurePreserving_proj4 hH0 hH1 μ₁ σ₁
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro S sets hsets
  have h1 : (⋂ i ∈ S, canonJ i ⁻¹' sets i) =
      (fun ω : JumpMixedFBMSpace ↦ ω.2.2.2) ⁻¹' (⋂ i ∈ S, (fun x : ℕ → ℝ ↦ x i) ⁻¹' sets i) := by
    ext ω; simp [canonJ_apply]
  have hmeas_int : MeasurableSet (⋂ i ∈ S, (fun x : ℕ → ℝ ↦ x i) ⁻¹' sets i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ (measurable_pi_apply i) (hsets i hi)
  rw [h1, hmp.measure_preimage hmeas_int.nullMeasurableSet, hind S hsets]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hpre : canonJ i ⁻¹' sets i =
      (fun ω : JumpMixedFBMSpace ↦ ω.2.2.2) ⁻¹' ((fun x : ℕ → ℝ ↦ x i) ⁻¹' sets i) := by
    ext ω; simp [canonJ_apply]
  rw [hpre, hmp.measure_preimage ((measurable_pi_apply i) (hsets i hi)).nullMeasurableSet]

/-- Independence of `canonW t` and `canonWH hH0 hH1 t` under `jumpMixedFBMLaw`. -/
theorem indepFun_canonW_canonWH {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (μ₁ σ₁ : ℝ) (t : ℝ≥0) :
    IndepFun (canonW t) (canonWH hH0 hH1 t) (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) := by
  have := isProbabilityMeasure_canonFbmMeasure hH0 hH1
  have := isProbabilityMeasure_canonBMMeasure
  have hind : IndepFun (fun ω : JumpMixedFBMSpace ↦ ω.2.1) (fun ω : JumpMixedFBMSpace ↦ ω.1)
      (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) :=
    (indepFun_prod₀ aemeasurable_id aemeasurable_id).symm.comp
      measurable_fst measurable_id
  have h1 : AEMeasurable (canonBMProcess t)
      ((jumpMixedFBMLaw hH0 hH1 μ₁ σ₁).map (fun ω : JumpMixedFBMSpace ↦ ω.2.1)) := by
    rw [(measurePreserving_proj2 hH0 hH1 μ₁ σ₁).map_eq]
    exact isBrownianReal_canonBMProcess.aemeasurable t
  have h2 : AEMeasurable (canonFbmProcess hH0 hH1 t)
      ((jumpMixedFBMLaw hH0 hH1 μ₁ σ₁).map (fun ω : JumpMixedFBMSpace ↦ ω.1)) := by
    rw [(measurePreserving_proj1 hH0 hH1 μ₁ σ₁).map_eq]
    exact (isFractionalBrownianMotion_canonFbmProcess hH0 hH1).aemeasurable t
  exact (hind.comp₀ (measurePreserving_proj2 hH0 hH1 μ₁ σ₁).measurable.aemeasurable
    (measurePreserving_proj1 hH0 hH1 μ₁ σ₁).measurable.aemeasurable h1 h2).congr
    (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ rfl)

/-- Independence of `canonN lam t` and `canonJ` under `jumpMixedFBMLaw`. -/
theorem indepFun_canonN_canonJ {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (lam : ℝ≥0)
    (μ₁ σ₁ : ℝ) (t : ℝ≥0) :
    IndepFun (canonN lam t) (fun ω i ↦ canonJ i ω) (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) := by
  have := isProbabilityMeasure_canonFbmMeasure hH0 hH1
  have := isProbabilityMeasure_canonBMMeasure
  have hmp : MeasurePreserving (fun ω : JumpMixedFBMSpace ↦ ω.2.2)
      (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁)
      (unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal)) :=
    measurePreserving_snd.comp measurePreserving_snd
  have hind0 : IndepFun (fun q : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ q.1)
      (fun q : (ℕ → ℝ≥0) × (ℕ → ℝ) ↦ q.2)
      (unitExpSeqLaw.prod (Measure.infinitePi fun _ : ℕ ↦ logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal)) :=
    indepFun_prod measurable_id measurable_id
  have hind := indepFun_comp_measurePreserving hmp measurable_fst measurable_snd hind0
  exact (hind.comp (measurable_poissonCountingProcess lam t) measurable_id).congr
    (ae_of_all _ fun ω ↦ (canonN_def lam t ω).symm)
    (ae_of_all _ fun ω ↦ funext fun i ↦ (canonJ_apply i ω).symm)

private lemma measurePreserving_prodAssoc_symm {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite μ] [SFinite ν] [SFinite τ] :
    MeasurePreserving (fun p : α × (β × γ) ↦ ((p.1, p.2.1), p.2.2))
      (μ.prod (ν.prod τ)) ((μ.prod ν).prod τ) := by
  refine ⟨by fun_prop, ?_⟩
  rw [← Measure.prodAssoc_prod (μ := μ) (ν := ν) (τ := τ),
    Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable]
  have hid : ((fun p : α × (β × γ) ↦ ((p.1, p.2.1), p.2.2)) ∘ ⇑MeasurableEquiv.prodAssoc) =
      id := rfl
  rw [hid, Measure.map_id]

private lemma measurePreserving_prodAssoc {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (τ : Measure γ) [SFinite μ] [SFinite ν] [SFinite τ] :
    MeasurePreserving (fun p : (α × β) × γ ↦ (p.1.1, (p.1.2, p.2)))
      ((μ.prod ν).prod τ) (μ.prod (ν.prod τ)) :=
  ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩

/-- Joint independence of the diffusive pair `(canonW t, canonWH hH0 hH1 t)` and the jump pair
`(canonN lam t, canonJ)` under `jumpMixedFBMLaw`. -/
theorem indepFun_diffusive_jumps {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (lam : ℝ≥0)
    (μ₁ σ₁ : ℝ) (t : ℝ≥0) :
    IndepFun (fun ω ↦ (canonW t ω, canonWH hH0 hH1 t ω))
      (fun ω ↦ (canonN lam t ω, fun i ↦ canonJ i ω)) (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) := by
  have := isProbabilityMeasure_canonFbmMeasure hH0 hH1
  have := isProbabilityMeasure_canonBMMeasure
  let μ0 := canonFbmMeasure hH0 hH1
  let μ1 := canonBMMeasure
  let μ23 := unitExpSeqLaw.prod
    (Measure.infinitePi fun _ : ℕ ↦ logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal)
  have hmp : MeasurePreserving (fun ω : JumpMixedFBMSpace ↦ ((ω.1, ω.2.1), ω.2.2))
      (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) ((μ0.prod μ1).prod μ23) :=
    measurePreserving_prodAssoc_symm μ0 μ1 μ23
  have hind0 : IndepFun (fun p : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × ((ℕ → ℝ≥0) × (ℕ → ℝ)) ↦ p.1)
      (fun p : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × ((ℕ → ℝ≥0) × (ℕ → ℝ)) ↦ p.2) ((μ0.prod μ1).prod μ23) :=
    indepFun_prod measurable_id measurable_id
  have hind_fg := indepFun_comp_measurePreserving hmp measurable_fst measurable_snd hind0
  let phi : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → ℝ × ℝ :=
    fun p ↦ (canonBMProcess t p.2, canonFbmProcess hH0 hH1 t p.1)
  let psi : (ℕ → ℝ≥0) × (ℕ → ℝ) → ℕ × (ℕ → ℝ) :=
    fun q ↦ (poissonCountingProcess lam t q.1, q.2)
  have hf_map : (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁).map (fun ω : JumpMixedFBMSpace ↦ (ω.1, ω.2.1)) =
      μ0.prod μ1 :=
    (measurePreserving_fst.comp hmp).map_eq
  have hphi : AEMeasurable phi
      ((jumpMixedFBMLaw hH0 hH1 μ₁ σ₁).map (fun ω : JumpMixedFBMSpace ↦ (ω.1, ω.2.1))) := by
    rw [hf_map]
    have hbm : AEMeasurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ canonBMProcess t p.2) (μ0.prod μ1) :=
      (isBrownianReal_canonBMProcess.aemeasurable t).comp_quasiMeasurePreserving
        measurePreserving_snd.quasiMeasurePreserving
    have hfbm : AEMeasurable (fun p : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) ↦ canonFbmProcess hH0 hH1 t p.1)
        (μ0.prod μ1) :=
      ((isFractionalBrownianMotion_canonFbmProcess hH0 hH1).aemeasurable
        t).comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving
    exact hbm.prodMk hfbm
  have hpsi : AEMeasurable psi
      ((jumpMixedFBMLaw hH0 hH1 μ₁ σ₁).map (fun ω : JumpMixedFBMSpace ↦ ω.2.2)) :=
    ((measurable_poissonCountingProcess lam t).comp measurable_fst).prodMk
      measurable_snd |>.aemeasurable
  exact (hind_fg.comp₀ (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable hphi hpsi).congr
    (ae_of_all _ fun _ ↦ rfl)
    (ae_of_all _ fun ω ↦
      Prod.ext (canonN_def lam t ω).symm (funext fun i ↦ (canonJ_apply i ω).symm))

/-- Joint independence of `canonN lam t` from the remaining three components
`(canonW t, canonWH hH0 hH1 t, canonJ)` under `jumpMixedFBMLaw`. -/
theorem indepFun_canonN_diffusiveJ {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) (lam : ℝ≥0)
    (μ₁ σ₁ : ℝ) (t : ℝ≥0) :
    IndepFun (canonN lam t) (fun ω ↦ (canonW t ω, canonWH hH0 hH1 t ω, fun i ↦ canonJ i ω))
      (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁) := by
  have := isProbabilityMeasure_canonFbmMeasure hH0 hH1
  have := isProbabilityMeasure_canonBMMeasure
  let μ0 := canonFbmMeasure hH0 hH1
  let μ1 := canonBMMeasure
  let μ2 := unitExpSeqLaw
  let μ3 := Measure.infinitePi fun _ : ℕ ↦ logNormalMeasure μ₁ (σ₁ ^ 2).toNNReal
  have h1 := measurePreserving_prodAssoc_symm μ0 μ1 (μ2.prod μ3)
  have h2 : MeasurePreserving (Prod.map id Prod.swap)
      ((μ0.prod μ1).prod (μ2.prod μ3)) ((μ0.prod μ1).prod (μ3.prod μ2)) :=
    (MeasurePreserving.id (μ0.prod μ1)).prod Measure.measurePreserving_swap
  have h3 := measurePreserving_prodAssoc_symm (μ0.prod μ1) μ3 μ2
  have h4 : MeasurePreserving Prod.swap (((μ0.prod μ1).prod μ3).prod μ2)
      (μ2.prod ((μ0.prod μ1).prod μ3)) :=
    Measure.measurePreserving_swap
  have h5 : MeasurePreserving (Prod.map id (fun p : ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) × (ℕ → ℝ) ↦
        (p.1.1, (p.1.2, p.2))))
      (μ2.prod ((μ0.prod μ1).prod μ3)) (μ2.prod (μ0.prod (μ1.prod μ3))) :=
    (MeasurePreserving.id μ2).prod (measurePreserving_prodAssoc μ0 μ1 μ3)
  have hmp := h5.comp (h4.comp (h3.comp (h2.comp h1)))
  have hind0 : IndepFun (fun q : (ℕ → ℝ≥0) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℕ → ℝ)) ↦ q.1)
      (fun q : (ℕ → ℝ≥0) × ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℕ → ℝ)) ↦ q.2)
      (μ2.prod (μ0.prod (μ1.prod μ3))) :=
    indepFun_prod measurable_id measurable_id
  have hind_fg := indepFun_comp_measurePreserving hmp measurable_fst measurable_snd hind0
  let phi : (ℕ → ℝ≥0) → ℕ := poissonCountingProcess lam t
  let psi : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℕ → ℝ) → ℝ × ℝ × (ℕ → ℝ) :=
    fun q ↦ (canonBMProcess t q.2.1, canonFbmProcess hH0 hH1 t q.1, q.2.2)
  have hg_map : (jumpMixedFBMLaw hH0 hH1 μ₁ σ₁).map
      (fun ω : JumpMixedFBMSpace ↦ (ω.1, ω.2.1, ω.2.2.2)) = μ0.prod (μ1.prod μ3) :=
    (measurePreserving_snd.comp hmp).map_eq
  have hphi : AEMeasurable phi
      ((jumpMixedFBMLaw hH0 hH1 μ₁ σ₁).map (fun ω : JumpMixedFBMSpace ↦ ω.2.2.1)) :=
    (measurable_poissonCountingProcess lam t).aemeasurable
  have hpsi : AEMeasurable psi ((jumpMixedFBMLaw hH0 hH1 μ₁ σ₁).map
      (fun ω : JumpMixedFBMSpace ↦ (ω.1, ω.2.1, ω.2.2.2))) := by
    rw [hg_map]
    have hbm : AEMeasurable
        (fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℕ → ℝ) ↦ canonBMProcess t q.2.1)
        (μ0.prod (μ1.prod μ3)) :=
      (isBrownianReal_canonBMProcess.aemeasurable t).comp_quasiMeasurePreserving
        (measurePreserving_fst.comp measurePreserving_snd).quasiMeasurePreserving
    have hfbm : AEMeasurable
        (fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℕ → ℝ) ↦ canonFbmProcess hH0 hH1 t q.1)
        (μ0.prod (μ1.prod μ3)) :=
      ((isFractionalBrownianMotion_canonFbmProcess hH0 hH1).aemeasurable
        t).comp_quasiMeasurePreserving measurePreserving_fst.quasiMeasurePreserving
    have hj : AEMeasurable (fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℕ → ℝ) ↦ q.2.2)
        (μ0.prod (μ1.prod μ3)) :=
      (measurable_snd.comp measurable_snd).aemeasurable
    exact hbm.prodMk (hfbm.prodMk hj)
  have hf_meas : Measurable (fun ω : JumpMixedFBMSpace ↦ ω.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hg_meas : Measurable (fun ω : JumpMixedFBMSpace ↦ (ω.1, ω.2.1, ω.2.2.2)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  exact (hind_fg.comp₀ hf_meas.aemeasurable hg_meas.aemeasurable hphi hpsi).congr
    (ae_of_all _ fun ω ↦ (canonN_def lam t ω).symm)
    (ae_of_all _ fun ω ↦ by
      refine Prod.ext rfl (Prod.ext rfl (funext fun i ↦ (canonJ_apply i ω).symm)))

/-- **Intended-domain witness** in the arbitrage-free regime `H = 4 / 5 ∈ (3 / 4, 1)` at
`s₀ = 1, r = 0, σ = 2, ε = 2, lam = 1, μ₁ = 0, σ₁ = 1, T = 1, x = exp 1`:
on `(JumpMixedFBMSpace, jumpMixedFBMLaw)`, the closed-form Poisson–Gaussian CDF series, `L^2(P)`
membership (hence Wang distorted integrability for every `γ`), and atomlessness
(`NullSingletonClass`) all hold jointly and non-vacuously. -/
theorem intendedDomain_witness :
    let H : ℝ := 4 / 5
    let hH0 : 0 < H := by norm_num
    let hH1 : H ≤ 1 := by norm_num
    let P := jumpMixedFBMLaw hH0 hH1 0 1
    let S := sdeJumpStock 1 0 2 2 H canonW (canonWH hH0 hH1) (canonN 1) canonJ 1
    ((3 / 4 : ℝ) < H ∧ H < 1) ∧
    (cdf (P.map S) (Real.exp 1) =
      ∑' n : ℕ, logNormalJumpGn 1 0 2 2 H 0 1 1 n (Real.exp 1) *
        (Real.exp (-1) * 1 ^ n / (n ! : ℝ))) ∧
    MemLp S 2 P ∧
    (∀ γ : ℝ, IsDistortedIntegrable (wangTransform γ) P S) ∧
    NullSingletonClass (P.map S) := by
  intro H hH0 hH1 P S
  have hW := isBrownianReal_canonW hH0 hH1 0 1
  have hWH := isFractionalBrownianMotion_canonWH hH0 hH1 0 1
  have hN := isPoissonCountingProcess_canonN hH0 hH1 1 0 1
  have hJ_ind := iIndepFun_canonJ hH0 hH1 0 1
  have hJ_law := hasLaw_canonJ hH0 hH1 0 1
  have hind_BM := indepFun_canonW_canonWH hH0 hH1 0 1 1
  have hind_NJ := indepFun_canonN_canonJ hH0 hH1 1 0 1 1
  have hind_split := indepFun_diffusive_jumps hH0 hH1 1 0 1 1
  have hind_WJ : IndepFun (fun ω ↦ (canonW 1 ω, canonWH hH0 hH1 1 ω))
      (fun ω i ↦ canonJ i ω) P :=
    hind_split.comp measurable_id measurable_snd
  have hind_N_rest := indepFun_canonN_diffusiveJ hH0 hH1 1 0 1 1
  have hσε : ((2 : ℝ), (2 : ℝ)) ≠ (0, 0) := fun h ↦ by
    have h1 := congrArg Prod.fst h
    norm_num at h1
  have hcdf := cdf_sdeJumpStock_logNormal_eq_tsum hH0 zero_lt_one 0 2 2 0 1 zero_lt_one
    hσε hW hWH hN hJ_ind hJ_law hind_BM hind_WJ hind_N_rest (Real.exp_pos 1)
  have hmem : MemLp S 2 P :=
    memLp_two_sdeJumpStock hH0 1 0 2 2 hW hWH hN hJ_ind (fun i ↦ ⟨(hJ_law i).aemeasurable,
      (hJ_law 0).aemeasurable, by rw [(hJ_law i).map_eq, (hJ_law 0).map_eq]⟩)
      (memLp_two_of_hasLaw_logNormalMeasure (hJ_law 0)) hind_BM hind_NJ hind_split
  have hdist : ∀ γ : ℝ, IsDistortedIntegrable (wangTransform γ) P S :=
    fun γ ↦ isDistortedIntegrable_wangTransform_of_memLp_two hmem γ
  have hnull : NullSingletonClass (P.map S) :=
    nullSingletonClass_map_sdeJumpStock hH0 zero_lt_one 0 2 2 zero_lt_one hσε hW hWH
      (hN.hasLaw_eval 1).aemeasurable (fun i ↦ (hJ_law i).aemeasurable)
      (fun i ↦ ae_pos_of_hasLaw_logNormalMeasure (hJ_law i)) hind_BM hind_split
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, hmem, hdist, hnull⟩
  simpa only [NNReal.coe_one, neg_mul, mul_one] using hcdf

end CanonicalModel

/-! ### 4. Compiled-source discrepancy counterexamples and domain-guard witnesses -/

section SourceErrataWitnesses

/-- **Counterexample (missing `σ²` and `ε²` in mixture CDF series)**:
omitting `σ²` and `ε²` in the standard-deviation denominator `√(T + T^{2H} + n σ₁²)` yields a
strictly larger series on the canonical 4-factor model with `H = 4 / 5 ∈ (3 / 4, 1)`, `s₀ = 1,
r = 0, σ = 2, ε = 2, μ₁ = 0, σ₁ = 1, T = 1, x = exp 1` for every Poisson rate `lam : ℝ≥0`. -/
theorem sourceErrata_cdf_missing_vol_coeffs (lam : ℝ≥0) :
    let H : ℝ := 4 / 5
    let hH0 : 0 < H := by norm_num
    let hH1 : H ≤ 1 := by norm_num
    let P := jumpMixedFBMLaw hH0 hH1 0 1
    let S := sdeJumpStock 1 0 2 2 H canonW (canonWH hH0 hH1) (canonN lam) canonJ 1
    cdf (P.map S) (Real.exp 1) ≠
      ∑' n : ℕ, cdf (gaussianReal 0 1)
        ((Real.log (Real.exp 1) - Real.log 1 -
          (0 * (1 : ℝ≥0) - (1 / 2) * (2 : ℝ) ^ 2 * (1 : ℝ≥0) -
            (1 / 2) * (2 : ℝ) ^ 2 * ((1 : ℝ≥0) : ℝ) ^ (2 * H) + (n : ℝ) * 0)) /
          √((1 : ℝ≥0) + ((1 : ℝ≥0) : ℝ) ^ (2 * H) + (n : ℝ) * (1 : ℝ) ^ 2)) *
        (Real.exp (-(lam : ℝ) * (1 : ℝ≥0)) * ((lam : ℝ) * (1 : ℝ≥0)) ^ n / (n ! : ℝ)) := by
  intro H hH0 hH1 P S
  have hW := isBrownianReal_canonW hH0 hH1 0 1
  have hWH := isFractionalBrownianMotion_canonWH hH0 hH1 0 1
  have hN := isPoissonCountingProcess_canonN hH0 hH1 lam 0 1
  have hJ_ind := iIndepFun_canonJ hH0 hH1 0 1
  have hJ_law := hasLaw_canonJ hH0 hH1 0 1
  have hind_BM := indepFun_canonW_canonWH hH0 hH1 0 1 1
  have hind_split := indepFun_diffusive_jumps hH0 hH1 lam 0 1 1
  have hind_WJ : IndepFun (fun ω ↦ (canonW 1 ω, canonWH hH0 hH1 1 ω))
      (fun ω i ↦ canonJ i ω) P :=
    hind_split.comp measurable_id measurable_snd
  have hind_N_rest := indepFun_canonN_diffusiveJ hH0 hH1 lam 0 1 1
  have hσε : ((2 : ℝ), (2 : ℝ)) ≠ (0, 0) := fun h ↦ by
    have h1 := congrArg Prod.fst h
    norm_num at h1
  have hcdf := cdf_sdeJumpStock_logNormal_eq_tsum hH0 zero_lt_one 0 2 2 0 1 zero_lt_one
    hσε hW hWH hN hJ_ind hJ_law hind_BM hind_WJ hind_N_rest (Real.exp_pos 1)
  change cdf (P.map S) (Real.exp 1) ≠ _
  rw [hcdf]
  let w : ℕ → ℝ := fun n ↦ Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n ! : ℝ)
  have hw_pos : 0 < w 0 := by simp [w, Real.exp_pos]
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by dsimp only [w]; positivity
  have hw_sum : Summable w := by
    simpa only [w, NNReal.coe_one, mul_one, neg_mul] using
      (hasSum_one_poissonMeasure (lam * 1)).summable
  let f : ℕ → ℝ := fun n ↦ cdf (gaussianReal 0 1) (5 / √(8 + (n : ℝ))) * w n
  let g : ℕ → ℝ := fun n ↦ cdf (gaussianReal 0 1) (5 / √(2 + (n : ℝ))) * w n
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (cdf_nonneg _ _) (hw_nonneg n))
      (fun n ↦ mul_le_of_le_one_left (hw_nonneg n) (cdf_le_one _ _)) hw_sum
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (cdf_nonneg _ _) (hw_nonneg n))
      (fun n ↦ mul_le_of_le_one_left (hw_nonneg n) (cdf_le_one _ _)) hw_sum
  have hterm_lt : ∀ n : ℕ, cdf (gaussianReal 0 1) (5 / √(8 + (n : ℝ))) <
      cdf (gaussianReal 0 1) (5 / √(2 + (n : ℝ))) := fun n ↦ by
    refine strictMono_cdf_gaussianReal 0 one_ne_zero ?_
    have hsqrt_pos : 0 < √(2 + (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hsqrt_lt : √(2 + (n : ℝ)) < √(8 + (n : ℝ)) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    exact div_lt_div_of_pos_left (by norm_num) hsqrt_pos hsqrt_lt
  have hlt : ∑' n : ℕ, f n < ∑' n : ℕ, g n :=
    hf_sum.tsum_lt_tsum (fun n ↦ mul_le_mul_of_nonneg_right (hterm_lt n).le (hw_nonneg n))
      (mul_lt_mul_of_pos_right (hterm_lt 0) hw_pos) hg_sum
  have hLHS : (∑' n : ℕ, logNormalJumpGn 1 0 2 2 H 0 1 1 n (Real.exp 1) *
      (Real.exp (-(lam : ℝ) * (1 : ℝ≥0)) * ((lam : ℝ) * (1 : ℝ≥0)) ^ n / (n ! : ℝ))) =
      ∑' n : ℕ, f n := by
    refine tsum_congr fun n ↦ ?_
    simp only [f, w, logNormalJumpGn_apply, Real.log_exp, Real.log_one, NNReal.coe_one,
      Real.one_rpow, mul_one, sub_zero, mul_zero, add_zero]
    rw [show (1 : ℝ) - (0 - 1 / 2 * 2 ^ 2 - 1 / 2 * 2 ^ 2) = 5 by norm_num,
      show (2 : ℝ) ^ 2 + 2 ^ 2 + (n : ℝ) * 1 ^ 2 = 8 + (n : ℝ) by ring]
  have hRHS : (∑' n : ℕ, cdf (gaussianReal 0 1)
      ((Real.log (Real.exp 1) - Real.log 1 -
        (0 * (1 : ℝ≥0) - (1 / 2) * (2 : ℝ) ^ 2 * (1 : ℝ≥0) -
          (1 / 2) * (2 : ℝ) ^ 2 * ((1 : ℝ≥0) : ℝ) ^ (2 * H) + (n : ℝ) * 0)) /
        √((1 : ℝ≥0) + ((1 : ℝ≥0) : ℝ) ^ (2 * H) + (n : ℝ) * (1 : ℝ) ^ 2)) *
      (Real.exp (-(lam : ℝ) * (1 : ℝ≥0)) * ((lam : ℝ) * (1 : ℝ≥0)) ^ n / (n ! : ℝ))) =
      ∑' n : ℕ, g n := by
    refine tsum_congr fun n ↦ ?_
    simp only [g, w, Real.log_exp, Real.log_one, NNReal.coe_one, Real.one_rpow,
      mul_one, sub_zero, mul_zero, add_zero]
    rw [show (1 : ℝ) - (0 - 1 / 2 * 2 ^ 2 - 1 / 2 * 2 ^ 2) = 5 by norm_num,
      show (1 : ℝ) + 1 + (n : ℝ) * 1 ^ 2 = 2 + (n : ℝ) by ring]
  rw [hLHS, hRHS]
  exact hlt.ne

/-- **Domain-guard boundary witness at `x = 0`**: because `Real.log 0 = 0`, the closed-form series
`∑' n, logNormalJumpGn ... 0 * (exp (-lam T) * (lam T)^n / n!)` is strictly positive, whereas the
true distribution function satisfies `cdf (P.map S_T) 0 = 0`; this illustrates the positive-support
domain guard `0 < x` in `cdf_sdeJumpStock_logNormal_eq_tsum`. -/
theorem boundary_cdf_logNormal_at_zero :
    let H : ℝ := 4 / 5
    let hH0 : 0 < H := by norm_num
    let hH1 : H ≤ 1 := by norm_num
    let P := jumpMixedFBMLaw hH0 hH1 0 1
    let S := sdeJumpStock 1 0 2 2 H canonW (canonWH hH0 hH1) (canonN 1) canonJ 1
    cdf (P.map S) 0 = 0 ∧
      0 < ∑' n : ℕ, logNormalJumpGn 1 0 2 2 H 0 1 1 n 0 *
        (Real.exp (-1) * 1 ^ n / (n ! : ℝ)) ∧
      cdf (P.map S) 0 ≠ ∑' n : ℕ, logNormalJumpGn 1 0 2 2 H 0 1 1 n 0 *
        (Real.exp (-1) * 1 ^ n / (n ! : ℝ)) := by
  intro H hH0 hH1 P S
  have hW := isBrownianReal_canonW hH0 hH1 0 1
  have hWH := isFractionalBrownianMotion_canonWH hH0 hH1 0 1
  have hN := isPoissonCountingProcess_canonN hH0 hH1 1 0 1
  have hJ_law := hasLaw_canonJ hH0 hH1 0 1
  have hcdf0 : cdf (P.map S) 0 = 0 :=
    cdf_sdeJumpStock_of_nonpos (H := H) zero_lt_one 0 2 2 (hW.aemeasurable 1)
      (hWH.aemeasurable 1) (hN.hasLaw_eval 1).aemeasurable
      (fun i ↦ (hJ_law i).aemeasurable) (fun i ↦ ae_pos_of_hasLaw_logNormalMeasure (hJ_law i))
      le_rfl
  have hsum : Summable fun n : ℕ ↦ logNormalJumpGn 1 0 2 2 H 0 1 1 n 0 *
      (Real.exp (-1) * 1 ^ n / (n ! : ℝ)) := by
    simpa only [NNReal.coe_one, neg_mul, mul_one] using
      summable_logNormalJumpGn_mul_poisson 1 0 2 2 H 0 1 1 1 0
  have hnonneg : ∀ n : ℕ, 0 ≤ logNormalJumpGn 1 0 2 2 H 0 1 1 n 0 *
      (Real.exp (-1) * 1 ^ n / (n ! : ℝ)) := fun n ↦
    mul_nonneg (logNormalJumpGn_pos _ _ _ _ _ _ _ _ _ _).le (by positivity)
  have h0_pos : 0 < logNormalJumpGn 1 0 2 2 H 0 1 1 0 0 *
      (Real.exp (-1) * 1 ^ 0 / (0 ! : ℝ)) :=
    mul_pos (logNormalJumpGn_pos _ _ _ _ _ _ _ _ _ _) (by positivity)
  have htsum_pos : 0 < ∑' n : ℕ, logNormalJumpGn 1 0 2 2 H 0 1 1 n 0 *
      (Real.exp (-1) * 1 ^ n / (n ! : ℝ)) :=
    hsum.tsum_pos hnonneg 0 h0_pos
  exact ⟨hcdf0, htsum_pos, by rw [hcdf0]; exact htsum_pos.ne⟩

/-- **Counterexample (omitted inner minus sign in European call ask expression)**:
dropping the inner minus sign yields `-e^{-r T} E_{f_γ}[(S_T - K)^+]`, which is strictly negative on
the canonical 4-factor model with `H = 4 / 5 ∈ (3 / 4, 1)`, `s₀ = 1, K = 1, r = 0, σ = 2, ε = 2,
lam = 1, μ₁ = 0, σ₁ = 1, T = 1` for every `γ ≥ 0`, whereas the true call ask price is strictly
positive. -/
theorem sourceErrata_callAsk_missing_inner_neg {γ : ℝ} (hγ : 0 ≤ γ) :
    let H : ℝ := 4 / 5
    let hH0 : 0 < H := by norm_num
    let hH1 : H ≤ 1 := by norm_num
    let P := jumpMixedFBMLaw hH0 hH1 0 1
    let S := sdeJumpStock 1 0 2 2 H canonW (canonWH hH0 hH1) (canonN 1) canonJ 1
    let C : JumpMixedFBMSpace → ℝ := fun ω ↦ max (S ω - 1) 0
    ((-Real.exp (-(0 : ℝ) * (1 : ℝ≥0)) * distortedExpectation (wangTransform γ) P C < 0) ∧
      0 < askPrice P γ (fun ω ↦ Real.exp (-(0 : ℝ) * (1 : ℝ≥0)) * C ω) ∧
      -Real.exp (-(0 : ℝ) * (1 : ℝ≥0)) * distortedExpectation (wangTransform γ) P C ≠
        askPrice P γ (fun ω ↦ Real.exp (-(0 : ℝ) * (1 : ℝ≥0)) * C ω)) := by
  intro H hH0 hH1 P S C
  have hW := isBrownianReal_canonW hH0 hH1 0 1
  have hWH := isFractionalBrownianMotion_canonWH hH0 hH1 0 1
  have hN := isPoissonCountingProcess_canonN hH0 hH1 1 0 1
  have hJ_ind := iIndepFun_canonJ hH0 hH1 0 1
  have hJ_law := hasLaw_canonJ hH0 hH1 0 1
  have hJ_id : ∀ i, IdentDistrib (canonJ i) (canonJ 0) P P := fun i ↦
    ⟨(hJ_law i).aemeasurable, (hJ_law 0).aemeasurable,
      by rw [(hJ_law i).map_eq, (hJ_law 0).map_eq]⟩
  have hind_BM := indepFun_canonW_canonWH hH0 hH1 0 1 1
  have hind_NJ := indepFun_canonN_canonJ hH0 hH1 1 0 1 1
  have hind_split := indepFun_diffusive_jumps hH0 hH1 1 0 1 1
  have hind_WJ : IndepFun (fun ω ↦ (canonW 1 ω, canonWH hH0 hH1 1 ω))
      (fun ω i ↦ canonJ i ω) P :=
    hind_split.comp measurable_id measurable_snd
  have hind_N_rest := indepFun_canonN_diffusiveJ hH0 hH1 1 0 1 1
  have hσε : ((2 : ℝ), (2 : ℝ)) ≠ (0, 0) := fun h ↦ by
    have h1 := congrArg Prod.fst h
    norm_num at h1
  have hcdf2 := cdf_sdeJumpStock_logNormal_eq_tsum hH0 zero_lt_one 0 2 2 0 1 zero_lt_one
    hσε hW hWH hN hJ_ind hJ_law hind_BM hind_WJ hind_N_rest (by norm_num : (0 : ℝ) < 2)
  let w : ℕ → ℝ := fun n ↦ Real.exp (-1) * 1 ^ n / (n ! : ℝ)
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w n := fun n ↦ by dsimp only [w]; positivity
  have hw_hasSum : HasSum w 1 := by
    simpa only [w, NNReal.coe_one, mul_one, neg_mul] using hasSum_one_poissonMeasure (1 * 1)
  have hf_sum : Summable fun n : ℕ ↦ logNormalJumpGn 1 0 2 2 H 0 1 1 n 2 * w n := by
    simpa only [w, NNReal.coe_one, neg_mul, mul_one] using
      summable_logNormalJumpGn_mul_poisson 1 0 2 2 H 0 1 1 1 2
  have hgn_lt : ∀ n : ℕ, logNormalJumpGn 1 0 2 2 H 0 1 1 n 2 < 1 :=
    fun n ↦ logNormalJumpGn_lt_one 1 0 2 2 H 0 1 1 n 2
  have hw_pos0 : 0 < w 0 := by dsimp only [w]; positivity
  have hcdf2_lt_one : cdf (P.map S) 2 < 1 := by
    rw [hcdf2]
    have hlt : (∑' n : ℕ, logNormalJumpGn 1 0 2 2 H 0 1 1 n 2 * w n) < ∑' n : ℕ, w n :=
      hf_sum.tsum_lt_tsum (fun n ↦ mul_le_of_le_one_left (hw_nonneg n) (hgn_lt n).le)
        (mul_lt_of_lt_one_left hw_pos0 (hgn_lt 0)) hw_hasSum.summable
    rw [hw_hasSum.tsum_eq] at hlt
    simpa only [w, NNReal.coe_one, mul_one, neg_mul] using hlt
  have hS_mem : MemLp S 2 P :=
    memLp_two_sdeJumpStock hH0 1 0 2 2 hW hWH hN hJ_ind hJ_id
      (memLp_two_of_hasLaw_logNormalMeasure (hJ_law 0)) hind_BM hind_NJ hind_split
  have hS_meas : AEMeasurable S P := hS_mem.aestronglyMeasurable.aemeasurable
  have hC_meas : AEMeasurable C P := (hS_meas.sub aemeasurable_const).max aemeasurable_const
  have hint_pos : IsDistortedIntegrable (wangTransform γ) P C :=
    isDistortedIntegrable_callPayoff (instIsMonotoneDistortionWangTransform γ)
      (isDistortedIntegrable_wangTransform_of_memLp_two hS_mem γ) 1
  have hint_neg : IsDistortedIntegrable (wangTransform (-γ)) P C :=
    isDistortedIntegrable_callPayoff (instIsMonotoneDistortionWangTransform (-γ))
      (isDistortedIntegrable_wangTransform_of_memLp_two hS_mem (-γ)) 1
  have hIic0 : ∫ x in Set.Iic (0 : ℝ), wangTransform γ (P.real {ω | C ω ≤ x}) = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with x hne0 (hx : x ≤ 0)
    have hx_lt : x < 0 := lt_of_le_of_ne hx hne0
    have hemp : {ω | C ω ≤ x} = ∅ := Set.eq_empty_of_forall_notMem fun ω h ↦ by
      change C ω ≤ x at h
      have hc0 : 0 ≤ C ω := le_max_right _ _
      linarith
    simp [hemp]
  let δ : ℝ := 1 - wangTransform γ (cdf (P.map S) 2)
  have hδ_pos : 0 < δ := by
    have hmono := strictMonoOn_wangTransform γ
      ⟨cdf_nonneg (P.map S) 2, cdf_le_one (P.map S) 2⟩ ⟨zero_le_one, le_rfl⟩ hcdf2_lt_one
    rw [wangTransform_of_one_le γ le_rfl] at hmono
    exact sub_pos.mpr hmono
  have hIoi_ge : δ ≤ ∫ x in Set.Ioi (0 : ℝ), (1 - wangTransform γ (P.real {ω | C ω ≤ x})) := by
    have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi 0 := Set.Ioo_subset_Ioi_self
    have hIoo_int : IntegrableOn (fun x : ℝ ↦ 1 - wangTransform γ (P.real {ω | C ω ≤ x}))
        (Set.Ioo 0 1) := hint_pos.1.mono_set hIoo_sub
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ δ) (Set.Ioo (0 : ℝ) 1) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have h1 : δ ≤ ∫ x in Set.Ioo (0 : ℝ) 1, (1 - wangTransform γ (P.real {ω | C ω ≤ x})) := by
      have hconst_val : ∫ _ in Set.Ioo (0 : ℝ) 1, δ = δ := by
        simp [Real.volume_real_Ioo_of_le zero_le_one]
      rw [← hconst_val]
      refine setIntegral_mono_on hconst_int hIoo_int measurableSet_Ioo fun x hx ↦ ?_
      have hsub : {ω | C ω ≤ x} ⊆ {ω | S ω ≤ 2} := fun ω hω ↦ by
        change max (S ω - 1) 0 ≤ x at hω
        change S ω ≤ 2
        have hle : S ω - 1 ≤ x := (le_max_left _ _).trans hω
        linarith [hx.2]
      have hprob_le : P.real {ω | C ω ≤ x} ≤ cdf (P.map S) 2 := by
        rw [Measure.cdf_map P S hS_meas 2]
        exact measureReal_mono hsub (measure_ne_top P _)
      have hw_le := monotone_wangTransform γ hprob_le
      exact sub_le_sub_left hw_le 1
    have h2 : ∫ x in Set.Ioo (0 : ℝ) 1, (1 - wangTransform γ (P.real {ω | C ω ≤ x})) ≤
        ∫ x in Set.Ioi (0 : ℝ), (1 - wangTransform γ (P.real {ω | C ω ≤ x})) := by
      refine setIntegral_mono_set hint_pos.1 ?_ (ae_of_all _ fun _ hx ↦ hIoo_sub hx)
      exact ae_of_all _ fun x ↦ sub_nonneg.mpr
        ((instIsMonotoneDistortionWangTransform γ).le_one ⟨measureReal_nonneg, measureReal_le_one⟩)
    exact h1.trans h2
  have hE_pos : 0 < distortedExpectation (wangTransform γ) P C := by
    rw [distortedExpectation_apply, hIic0, sub_zero]
    exact hδ_pos.trans_le hIoi_ge
  have hbid_eq : bidPrice P γ (fun ω ↦ Real.exp (-(0 : ℝ) * (1 : ℝ≥0)) * C ω) =
      distortedExpectation (wangTransform γ) P C := by
    have heq : (fun ω ↦ Real.exp (-(0 : ℝ) * (1 : ℝ≥0)) * C ω) = C := by
      ext ω; simp
    rw [heq, bidPrice_eq P hint_pos]
  have hint_disc_pos := isDistortedIntegrable_const_mul_of_nonneg
    (instIsMonotoneDistortionWangTransform γ) P hint_pos (Real.exp_pos (-(0 : ℝ) * (1 : ℝ≥0))).le
  have hint_disc_neg := isDistortedIntegrable_const_mul_of_nonneg
    (instIsMonotoneDistortionWangTransform (-γ)) P hint_neg
    (Real.exp_pos (-(0 : ℝ) * (1 : ℝ≥0))).le
  have hle := bidPrice_le_askPrice P
    (hC_meas.const_mul (Real.exp (-(0 : ℝ) * (1 : ℝ≥0)))) hγ hint_disc_pos hint_disc_neg
  have herr_neg :
      -Real.exp (-(0 : ℝ) * (1 : ℝ≥0)) * distortedExpectation (wangTransform γ) P C < 0 := by
    simp only [neg_zero, zero_mul, Real.exp_zero]
    linarith
  have hask_pos : 0 < askPrice P γ (fun ω ↦ Real.exp (-(0 : ℝ) * (1 : ℝ≥0)) * C ω) :=
    hE_pos.trans_le (hbid_eq ▸ hle)
  exact ⟨herr_neg, hask_pos, (herr_neg.trans hask_pos).ne⟩

/-- **Counterexample (missing `σ²` and `ε²` in `f_γ(G_n(x))`)**:
omitting `σ²` and `ε²` in the standard-deviation denominator `√(T + T^{2H} + n σ₁²)` understates
the variance at `s₀ = 1, r = 0, σ = 2, ε = 2, H = 4 / 5, μ₁ = 0, σ₁ = 1, T = 1, x = exp 4`: the
true `wangTransform γ (logNormalJumpGn ...)` differs from the unscaled right-hand side for every
`n : ℕ` and every stress parameter `γ : ℝ` (including `n = 0, γ = 0` and `n = 0, γ = 1`). -/
theorem sourceErrata_wang_logNormalJumpGn_missing_vol_coeffs (n : ℕ) (γ : ℝ) :
    let H : ℝ := 4 / 5
    wangTransform γ (logNormalJumpGn 1 0 2 2 H 0 1 1 n (Real.exp 4)) ≠
      cdf (gaussianReal 0 1)
        ((Real.log (Real.exp 4) - Real.log 1 -
          (0 * (1 : ℝ≥0) - (1 / 2) * (2 : ℝ) ^ 2 * (1 : ℝ≥0) -
            (1 / 2) * (2 : ℝ) ^ 2 * ((1 : ℝ≥0) : ℝ) ^ (2 * H) + (n : ℝ) * 0)) /
          √((1 : ℝ≥0) + ((1 : ℝ≥0) : ℝ) ^ (2 * H) + (n : ℝ) * (1 : ℝ) ^ 2) + γ) := by
  intro H
  rw [wangTransform_logNormalJumpGn_eq]
  have hlt :
      ((Real.log (Real.exp 4) - Real.log 1 -
        (0 * (1 : ℝ≥0) - (1 / 2) * (2 : ℝ) ^ 2 * (1 : ℝ≥0) -
          (1 / 2) * (2 : ℝ) ^ 2 * ((1 : ℝ≥0) : ℝ) ^ (2 * H) + (n : ℝ) * 0)) /
        √((2 : ℝ) ^ 2 * (1 : ℝ≥0) + (2 : ℝ) ^ 2 * ((1 : ℝ≥0) : ℝ) ^ (2 * H) +
          (n : ℝ) * (1 : ℝ) ^ 2) + γ) <
      ((Real.log (Real.exp 4) - Real.log 1 -
        (0 * (1 : ℝ≥0) - (1 / 2) * (2 : ℝ) ^ 2 * (1 : ℝ≥0) -
          (1 / 2) * (2 : ℝ) ^ 2 * ((1 : ℝ≥0) : ℝ) ^ (2 * H) + (n : ℝ) * 0)) /
        √((1 : ℝ≥0) + ((1 : ℝ≥0) : ℝ) ^ (2 * H) + (n : ℝ) * (1 : ℝ) ^ 2) + γ) := by
    simp only [Real.log_exp, Real.log_one, NNReal.coe_one, Real.one_rpow, mul_one, sub_zero,
      mul_zero, add_zero]
    rw [show (4 : ℝ) - (0 - 1 / 2 * 2 ^ 2 - 1 / 2 * 2 ^ 2) = 8 by norm_num,
      show (2 : ℝ) ^ 2 + 2 ^ 2 + (n : ℝ) * 1 ^ 2 = 8 + (n : ℝ) by ring,
      show (1 : ℝ) + 1 + (n : ℝ) * 1 ^ 2 = 2 + (n : ℝ) by ring]
    have hden_pos : 0 < √(2 + (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hden_lt : √(2 + (n : ℝ)) < √(8 + (n : ℝ)) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 8) hden_pos hden_lt]
  exact (strictMono_cdf_gaussianReal 0 one_ne_zero hlt).ne

end SourceErrataWitnesses

end Papers.arxiv_2406_16373
