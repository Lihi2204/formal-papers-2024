module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli,
   Christopher S. A. Lauria, "A Novel Theoretical Framework for Exponential Smoothing",
   arXiv:2403.04345 (v1), https://arxiv.org/abs/2403.04345. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04345.MainTheorem
public import Papers.arxiv_2403_04345.StochasticGradient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Moving-Average and Autoregressive Trend-Stationary Models

This module formalizes the moving-average $\mathrm{MA}(1)$ and autoregressive $\mathrm{AR}(1)$
trend-stationary noise models, their exact autocovariance functions and Simple Exponential Smoothing
(SES) asymptotic smoothing variances, the covariance-sign improvement for negative $\mathrm{MA}(1)$
parameters, linear and sinusoidal trend increment bounds, and concrete non-vacuity tracking
witnesses from Bernardi, Lanconelli, and Lauria (`arXiv:2403.04345v1`).

## Main declarations

- `Papers.arxiv_2403_04345.ma1Filter` and `Papers.arxiv_2403_04345.ma1Process`: normalized
  causal $\mathrm{MA}(1)$ filter and Gaussian process
  $\varepsilon_t(\omega) = (\omega_t + a \omega_{t - 1}) / \sqrt{1 + a^2}$ on
  `(ℤ → ℝ, stdGaussianSeqMeasure)`, together with `ma1Process_eq_formula`,
  `isWeaklyStationary_ma1Process`, `integral_ma1Process_eq_zero`,
  `isTrendStationary_ma1Process`, and `trendStationaryDecomposition_ma1Process`.
- `Papers.arxiv_2403_04345.autocovariance_ma1Process_zero`,
  `Papers.arxiv_2403_04345.autocovariance_ma1Process_one`,
  `Papers.arxiv_2403_04345.autocovariance_ma1Process_neg_one`,
  `Papers.arxiv_2403_04345.autocovariance_ma1Process_of_two_le`: exact $\mathrm{MA}(1)$
  autocovariance values $\gamma(0) = 1$, $\gamma(\pm 1) = a / (1 + a^2)$, and $\gamma(h) = 0$ for
  $|h| \ge 2$.
- `Papers.arxiv_2403_04345.errata_ma1_autocovariance_counterexample`: counterexample at $a = 2$
  and $h = 1$ witnessing $\gamma(1) = 2 / 5 \ne 0$.
- `Papers.arxiv_2403_04345.sesAsymptoticVariance_ma1Process` and
  `Papers.arxiv_2403_04345.ma1_neg_param_improves_bound`: closed-form SES asymptotic variance for
  $\mathrm{MA}(1)$ noise and strict reduction when $a_1 < 0 < a_2$.
- `Papers.arxiv_2403_04345.ar1Process`, `Papers.arxiv_2403_04345.ar1Process_succ_ae`,
  `Papers.arxiv_2403_04345.isWeaklyStationary_ar1Process`,
  `Papers.arxiv_2403_04345.integral_ar1Process_eq_zero`,
  `Papers.arxiv_2403_04345.isTrendStationary_ar1Process`,
  `Papers.arxiv_2403_04345.trendStationaryDecomposition_ar1Process`,
  `Papers.arxiv_2403_04345.variance_ar1Process_eq`,
  `Papers.arxiv_2403_04345.autocovariance_ar1Process_eq`,
  `Papers.arxiv_2403_04345.sesAsymptoticVariance_ar1Process`: stationary causal Gaussian
  $\mathrm{AR}(1)$ process, almost-sure recursion $\varepsilon_{t + 1} = \theta \varepsilon_t +
  \omega_{t + 1}$, exponential autocovariance $\theta^{|h|} / (1 - \theta^2)$, and closed-form SES
  asymptotic variance.
- `Papers.arxiv_2403_04345.linearTrend` and `Papers.arxiv_2403_04345.sinusoidalTrend`: linear
  and sinusoidal trend trajectories with exact/Lipschitz increment bounds
  `abs_linearTrend_succ_sub` and `abs_sinusoidalTrend_succ_sub_le`.
- `Papers.arxiv_2403_04345.ma1_ses_limsup_le`, `Papers.arxiv_2403_04345.ar1_ses_limsup_le`,
  `Papers.arxiv_2403_04345.ma1_sesRecursion_limsup_le`,
  `Papers.arxiv_2403_04345.ar1_sesRecursion_limsup_le`,
  `Papers.arxiv_2403_04345.ma1_sinusoidal_figure_witness`,
  `Papers.arxiv_2403_04345.ar1_sinusoidal_figure_witness`,
  `Papers.arxiv_2403_04345.ma1_linear_figure_witness`,
  `Papers.arxiv_2403_04345.ar1_linear_figure_witness`: asymptotic mean-square tracking bounds and
  concrete simulation parameter witnesses.

## Source correspondence

Formalizes Section 4 of `arXiv:2403.04345v1` (`Smoothing_arxiv.tex`):

- Section 4.1, Equation `\label{ma1}`: `ma1Filter`, `ma1Process`, `ma1Process_eq_formula`,
  `ma1Autocov`, `trendStationaryDecomposition_ma1Process`, `autocovariance_ma1Process_zero`,
  `autocovariance_ma1Process_one`, `autocovariance_ma1Process_neg_one`,
  `autocovariance_ma1Process_of_two_le`, `sesAsymptoticVariance_ma1Process`,
  `sesUpperBound_ma1Process`, `ma1_neg_param_improves_bound`.
- Section 4.2, Equation `\label{ar1}`: `ar1Process`, `ar1Process_succ_ae`,
  `trendStationaryDecomposition_ar1Process`, `variance_ar1Process_eq`,
  `autocovariance_ar1Process_eq`, `sesAsymptoticVariance_ar1Process`, `sesUpperBound_ar1Process`.
- Figures 1–3: `linearTrend`,
  `sinusoidalTrend`, `abs_linearTrend_succ_sub`, `abs_sinusoidalTrend_succ_sub_le`,
  `ma1_ses_limsup_le`, `ar1_ses_limsup_le`, `ma1_sesRecursion_limsup_le`,
  `ar1_sesRecursion_limsup_le`, `ma1_sinusoidal_figure_witness`,
  `ar1_sinusoidal_figure_witness`, `ma1_linear_figure_witness`, `ar1_linear_figure_witness`.

## Formalization Notes

In Section 4.1 of `arXiv:2403.04345v1`, the third branch of the displayed
$\mathrm{MA}(1)$ autocovariance formula states $\gamma(t) = 0$ for $|t| \ge 1$ instead of
$|t| \ge 2$, overlapping with the second branch $\gamma(t) = a / (1 + a^2)$ for $|t| = 1$. At
$a = 2$ and $h = 1$, `errata_ma1_autocovariance_counterexample` verifies that
$\gamma(1) = 2 / 5 \ne 0$.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2403_04345

private lemma isWeaklyStationary_gaussianLinear {a : ℕ → ℝ}
    (ha : Summable (fun j : ℕ ↦ (a j) ^ 2)) :
    ProbabilityTheory.IsWeaklyStationary
      (ProbabilityTheory.gaussianLinearProcess a) ProbabilityTheory.stdGaussianSeqMeasure := by
  rw [ProbabilityTheory.isWeaklyStationary_iff]
  refine ⟨fun t ↦ ProbabilityTheory.memLp_two_gaussianLinearProcess ha t, fun t ↦ ?_, fun t s ↦ ?_⟩
  · rw [ProbabilityTheory.integral_gaussianLinearProcess_eq_zero ha t,
      ProbabilityTheory.integral_gaussianLinearProcess_eq_zero ha 0]
  · rw [ProbabilityTheory.covariance_gaussianLinearProcess_eq ha t s,
      ProbabilityTheory.covariance_gaussianLinearProcess_eq ha (t - s) 0, zero_sub,
      Int.natAbs_neg, ← Int.natAbs_neg (s - t), neg_sub]

/-! ### Moving-average MA(1) noise process -/

section MA1Process

/-- Moving-average filter $b_0 = (1 + a^2)^{-1/2}$, $b_1 = a (1 + a^2)^{-1/2}$, and $b_j = 0$
for $j \ge 2$, normalized to have unit $\ell^2$ norm. -/
noncomputable def ma1Filter (a : ℝ) : ℕ → ℝ
  | 0 => 1 / Real.sqrt (1 + a ^ 2)
  | 1 => a / Real.sqrt (1 + a ^ 2)
  | _ + 2 => 0

/-- Definitional characterization of `ma1Filter`. -/
lemma ma1Filter_def (a : ℝ) (j : ℕ) :
    ma1Filter a j = match j with
      | 0 => 1 / Real.sqrt (1 + a ^ 2)
      | 1 => a / Real.sqrt (1 + a ^ 2)
      | _ + 2 => 0 := by
  cases j with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Evaluation of `ma1Filter` at lag $0$. -/
@[simp, grind =]
lemma ma1Filter_zero (a : ℝ) : ma1Filter a 0 = 1 / Real.sqrt (1 + a ^ 2) := rfl

/-- Evaluation of `ma1Filter` at lag $1$. -/
@[simp, grind =]
lemma ma1Filter_one (a : ℝ) : ma1Filter a 1 = a / Real.sqrt (1 + a ^ 2) := rfl

/-- Vanishing of `ma1Filter` at all lags $j \ge 2$. -/
@[simp, grind =]
lemma ma1Filter_add_two (a : ℝ) (k : ℕ) : ma1Filter a (k + 2) = 0 := rfl

private lemma tsum_eq_add_of_add_two_eq_zero {f : ℕ → ℝ} (hf : ∀ k : ℕ, f (k + 2) = 0) :
    ∑' j : ℕ, f j = f 0 + f 1 := by
  have htsum : ∑' j : ℕ, f j = ∑ j ∈ Finset.range 2, f j := by
    refine tsum_eq_sum fun j hj ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp (Finset.mem_range.not.mp hj))
    exact hf k
  rw [htsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]

/-- Square-summability of the $\mathrm{MA}(1)$ filter `ma1Filter a` for every $a \in \mathbb{R}$. -/
theorem summable_sq_ma1Filter (a : ℝ) : Summable (fun j : ℕ ↦ (ma1Filter a j) ^ 2) := by
  refine summable_of_ne_finset_zero (s := Finset.range 2) fun j hj ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp (Finset.mem_range.not.mp hj))
  rw [ma1Filter_add_two, zero_pow (by norm_num)]

/-- Unit $\ell^2$-norm identity $\sum_{j = 0}^{\infty} b_j^2 = 1$ for `ma1Filter a`. -/
theorem tsum_sq_ma1Filter_eq_one (a : ℝ) : ∑' j : ℕ, (ma1Filter a j) ^ 2 = 1 := by
  rw [tsum_eq_add_of_add_two_eq_zero fun k ↦ by rw [ma1Filter_add_two, zero_pow (by norm_num)],
    ma1Filter_zero, ma1Filter_one]
  have hpos : 0 < 1 + a ^ 2 := by positivity
  rw [div_pow, div_pow, one_pow, Real.sq_sqrt hpos.le, ← add_div, div_self hpos.ne']

/-- Stationary Gaussian $\mathrm{MA}(1)$ innovation process
$\varepsilon_t(\omega) = (\omega_t + a \omega_{t - 1}) / \sqrt{1 + a^2}$ realized as a causal
Gaussian linear process on `(ℤ → ℝ, stdGaussianSeqMeasure)`. -/
noncomputable def ma1Process (a : ℝ) (t : ℤ) (ω : ℤ → ℝ) : ℝ :=
  ProbabilityTheory.gaussianLinearProcess (ma1Filter a) t ω

/-- Definitional equality for `ma1Process`. -/
lemma ma1Process_def (a : ℝ) (t : ℤ) :
    ma1Process a t = ProbabilityTheory.gaussianLinearProcess (ma1Filter a) t := rfl

/-- Pointwise evaluation of `ma1Process`. -/
@[simp, grind =]
lemma ma1Process_apply (a : ℝ) (t : ℤ) (ω : ℤ → ℝ) :
    ma1Process a t ω = ProbabilityTheory.gaussianLinearProcess (ma1Filter a) t ω := rfl

/-- Closed-form pointwise representation of the $\mathrm{MA}(1)$ process:
$\varepsilon_t(\omega) = \frac{\omega_t + a \omega_{t - 1}}{\sqrt{1 + a^2}}$ for every
$a \in \mathbb{R}$, $t \in \mathbb{Z}$, and $\omega \in \mathbb{Z} \to \mathbb{R}$. -/
theorem ma1Process_eq_formula (a : ℝ) (t : ℤ) (ω : ℤ → ℝ) :
    ma1Process a t ω = (ω t + a * ω (t - 1)) / Real.sqrt (1 + a ^ 2) := by
  have hconst : ∀ N : ℕ, 2 ≤ N →
      ProbabilityTheory.linearPartialSum (ma1Filter a) t N ω =
        (ω t + a * ω (t - 1)) / Real.sqrt (1 + a ^ 2) := fun N hN ↦ by
    rw [ProbabilityTheory.linearPartialSum_apply]
    have hsub :
        ∑ j ∈ Finset.range N, ma1Filter a j * ω (t - (j : ℤ)) =
          ∑ j ∈ Finset.range 2, ma1Filter a j * ω (t - (j : ℤ)) := by
      refine (Finset.sum_subset (Finset.range_mono hN) fun j _ hj ↦ ?_).symm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp (Finset.mem_range.not.mp hj))
      rw [ma1Filter_add_two, zero_mul]
    rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      ma1Filter_zero, ma1Filter_one]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one]
    ring
  have htend :
      Filter.Tendsto
        (fun N : ℕ ↦ ProbabilityTheory.linearPartialSum (ma1Filter a) t N ω)
        Filter.atTop (𝓝 ((ω t + a * ω (t - 1)) / Real.sqrt (1 + a ^ 2))) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ (hconst N hN).symm⟩)
  rw [ma1Process_apply, ProbabilityTheory.gaussianLinearProcess_apply]
  exact htend.limUnder_eq

/-- Weak stationarity of `ma1Process a` under `stdGaussianSeqMeasure`. -/
theorem isWeaklyStationary_ma1Process (a : ℝ) :
    ProbabilityTheory.IsWeaklyStationary
      (ma1Process a) ProbabilityTheory.stdGaussianSeqMeasure := by
  have heq : ma1Process a = ProbabilityTheory.gaussianLinearProcess (ma1Filter a) :=
    funext (ma1Process_def a)
  rw [heq]
  exact isWeaklyStationary_gaussianLinear (summable_sq_ma1Filter a)

/-- Zero expectation of `ma1Process a t` at every time $t \in \mathbb{Z}$. -/
theorem integral_ma1Process_eq_zero (a : ℝ) (t : ℤ) :
    ∫ ω, ma1Process a t ω ∂ProbabilityTheory.stdGaussianSeqMeasure = 0 := by
  simp_rw [ma1Process_apply]
  exact ProbabilityTheory.integral_gaussianLinearProcess_eq_zero (summable_sq_ma1Filter a) t

/-- Trend-stationarity of $X_t = m_t + \varepsilon_t$ for any deterministic trend
$m : \mathbb{Z} \to \mathbb{R}$ and $\mathrm{MA}(1)$ fluctuation process `ma1Process a`. -/
theorem isTrendStationary_ma1Process (a : ℝ) (m : ℤ → ℝ) :
    ProbabilityTheory.IsTrendStationary
      (fun t ω ↦ m t + ma1Process a t ω) m ProbabilityTheory.stdGaussianSeqMeasure :=
  ProbabilityTheory.IsTrendStationary.of_add_isWeaklyStationary
    (isWeaklyStationary_ma1Process a) (integral_ma1Process_eq_zero a 0) m

private lemma autocovariance_ma1Process_eq (a : ℝ) (h : ℤ) :
    ProbabilityTheory.autocovariance (ma1Process a) ProbabilityTheory.stdGaussianSeqMeasure h =
      ma1Filter a 0 * ma1Filter a h.natAbs + ma1Filter a 1 * ma1Filter a (1 + h.natAbs) := by
  rw [ProbabilityTheory.autocovariance_apply, ma1Process_def, ma1Process_def,
    ProbabilityTheory.covariance_gaussianLinearProcess_eq (summable_sq_ma1Filter a) h 0,
    zero_sub, Int.natAbs_neg]
  have htsum :=
    tsum_eq_add_of_add_two_eq_zero (f := fun j ↦ ma1Filter a j * ma1Filter a (j + h.natAbs))
      fun k ↦ by rw [ma1Filter_add_two, zero_mul]
  simpa only [zero_add] using htsum

/-- Lag-$0$ autocovariance (marginal variance) $\gamma(0) = 1$ of `ma1Process a`. -/
theorem autocovariance_ma1Process_zero (a : ℝ) :
    ProbabilityTheory.autocovariance (ma1Process a) ProbabilityTheory.stdGaussianSeqMeasure 0 =
      1 := by
  rw [autocovariance_ma1Process_eq, Int.natAbs_zero, add_zero, ma1Filter_zero, ma1Filter_one]
  have hpos : 0 < 1 + a ^ 2 := by positivity
  rw [div_mul_div_comm, div_mul_div_comm, one_mul, Real.mul_self_sqrt hpos.le, ← sq, ← add_div,
    div_self hpos.ne']

/-- Lag-$1$ autocovariance $\gamma(1) = a / (1 + a^2)$ of `ma1Process a`. -/
theorem autocovariance_ma1Process_one (a : ℝ) :
    ProbabilityTheory.autocovariance (ma1Process a) ProbabilityTheory.stdGaussianSeqMeasure 1 =
      a / (1 + a ^ 2) := by
  rw [autocovariance_ma1Process_eq, Int.natAbs_one, show (1 + 1 : ℕ) = 0 + 2 by rfl,
    ma1Filter_add_two, mul_zero, add_zero, ma1Filter_zero, ma1Filter_one]
  have hpos : 0 < 1 + a ^ 2 := by positivity
  rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hpos.le]

/-- Lag-$(-1)$ autocovariance $\gamma(-1) = a / (1 + a^2)$ of `ma1Process a`. -/
theorem autocovariance_ma1Process_neg_one (a : ℝ) :
    ProbabilityTheory.autocovariance (ma1Process a) ProbabilityTheory.stdGaussianSeqMeasure (-1) =
      a / (1 + a ^ 2) := by
  rw [(isWeaklyStationary_ma1Process a).autocovariance_neg 1, autocovariance_ma1Process_one]

/-- Vanishing of the autocovariance $\gamma(h) = 0$ of `ma1Process a` for all lags
$|h| \ge 2$. -/
theorem autocovariance_ma1Process_of_two_le (a : ℝ) {h : ℤ} (hh : 2 ≤ h.natAbs) :
    ProbabilityTheory.autocovariance (ma1Process a) ProbabilityTheory.stdGaussianSeqMeasure h =
      0 := by
  rw [autocovariance_ma1Process_eq]
  obtain ⟨k₁, hk₁⟩ := Nat.exists_eq_add_of_le' hh
  obtain ⟨k₂, hk₂⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ 1 + h.natAbs)
  rw [hk₂, hk₁, ma1Filter_add_two, ma1Filter_add_two, mul_zero, mul_zero, add_zero]

/-- Counterexample witnessing the typographical lag condition $|t| \ge 1$ instead of $|t| \ge 2$
in the $\mathrm{MA}(1)$ autocovariance formula: at $a = 2$ and lag $h = 1$, we have $|1| \ge 1$
yet $\gamma(1) = 2 / 5 \ne 0$. -/
theorem errata_ma1_autocovariance_counterexample :
    ProbabilityTheory.autocovariance (ma1Process 2) ProbabilityTheory.stdGaussianSeqMeasure 1 =
        2 / 5 ∧
      ProbabilityTheory.autocovariance (ma1Process 2) ProbabilityTheory.stdGaussianSeqMeasure 1 ≠
        0 := by
  have h1 :
      ProbabilityTheory.autocovariance (ma1Process 2) ProbabilityTheory.stdGaussianSeqMeasure 1 =
        2 / 5 := by
    rw [autocovariance_ma1Process_one]
    norm_num
  exact ⟨h1, by rw [h1]; norm_num⟩

/-- Closed-form asymptotic smoothing variance for the $\mathrm{MA}(1)$ noise process:
$$\sigma_{\mathrm{SES}}^2(\gamma, \alpha) = \frac{\alpha}{2 - \alpha} +
\frac{2\alpha(1 - \alpha)}{2 - \alpha} \frac{a}{1 + a^2}.$$ -/
theorem sesAsymptoticVariance_ma1Process (a α : ℝ) :
    ProbabilityTheory.sesAsymptoticVariance
        (ProbabilityTheory.autocovariance (ma1Process a) ProbabilityTheory.stdGaussianSeqMeasure)
        α =
      α / (2 - α) + 2 * α * (1 - α) / (2 - α) * (a / (1 + a ^ 2)) := by
  rw [ProbabilityTheory.sesAsymptoticVariance_def, autocovariance_ma1Process_zero]
  have htsum :
      (∑' k : ℕ,
        ProbabilityTheory.autocovariance (ma1Process a) ProbabilityTheory.stdGaussianSeqMeasure
          (k + 1 : ℤ) * (1 - α) ^ (k + 1)) =
        ProbabilityTheory.autocovariance (ma1Process a) ProbabilityTheory.stdGaussianSeqMeasure
          (0 + 1 : ℤ) * (1 - α) ^ (0 + 1) := by
    refine tsum_eq_single 0 fun k hk ↦ ?_
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hnat : 2 ≤ (k + 1 : ℤ).natAbs := by omega
    rw [autocovariance_ma1Process_of_two_le a hnat, zero_mul]
  rw [htsum, zero_add, zero_add, pow_one, autocovariance_ma1Process_one]
  ring

/-- Negative $\mathrm{MA}(1)$ parameter $a_1 < 0$ strictly reduces the asymptotic smoothing
variance compared to both white noise ($a = 0$) and any positive $\mathrm{MA}(1)$ parameter
$a_2 > 0$ whenever $0 < \alpha < 1$. -/
theorem ma1_neg_param_improves_bound {a₁ a₂ α : ℝ}
    (ha₁ : a₁ < 0) (ha₂ : 0 < a₂) (hα0 : 0 < α) (hα1 : α < 1) :
    ProbabilityTheory.sesAsymptoticVariance
        (ProbabilityTheory.autocovariance (ma1Process a₁) ProbabilityTheory.stdGaussianSeqMeasure)
        α <
      ProbabilityTheory.sesAsymptoticVariance
        (ProbabilityTheory.autocovariance (ma1Process 0) ProbabilityTheory.stdGaussianSeqMeasure)
        α ∧
    ProbabilityTheory.sesAsymptoticVariance
        (ProbabilityTheory.autocovariance (ma1Process a₁) ProbabilityTheory.stdGaussianSeqMeasure)
        α <
      ProbabilityTheory.sesAsymptoticVariance
        (ProbabilityTheory.autocovariance (ma1Process a₂) ProbabilityTheory.stdGaussianSeqMeasure)
        α := by
  rw [sesAsymptoticVariance_ma1Process a₁ α, sesAsymptoticVariance_ma1Process 0 α,
    sesAsymptoticVariance_ma1Process a₂ α]
  have hc_pos : 0 < 2 * α * (1 - α) / (2 - α) := by
    have h1 : 0 < 1 - α := by linarith
    have h2 : 0 < 2 - α := by linarith
    positivity
  have hneg : a₁ / (1 + a₁ ^ 2) < 0 := div_neg_of_neg_of_pos ha₁ (by positivity)
  have hpos : 0 < a₂ / (1 + a₂ ^ 2) := div_pos ha₂ (by positivity)
  have hlt0 :
      α / (2 - α) + 2 * α * (1 - α) / (2 - α) * (a₁ / (1 + a₁ ^ 2)) <
        α / (2 - α) + 2 * α * (1 - α) / (2 - α) * (0 / (1 + (0 : ℝ) ^ 2)) := by
    rw [zero_div, mul_zero, add_zero]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hc_pos hneg)
  have h0lt :
      α / (2 - α) + 2 * α * (1 - α) / (2 - α) * (0 / (1 + (0 : ℝ) ^ 2)) <
        α / (2 - α) + 2 * α * (1 - α) / (2 - α) * (a₂ / (1 + a₂ ^ 2)) := by
    rw [zero_div, mul_zero, add_zero]
    exact lt_add_of_pos_right _ (mul_pos hc_pos hpos)
  exact ⟨hlt0, hlt0.trans h0lt⟩

end MA1Process

/-! ### Autoregressive AR(1) noise process -/

section AR1Process

/-- Stationary causal Gaussian $\mathrm{AR}(1)$ innovation process
$\varepsilon_t(\omega) = \sum_{j = 0}^{\infty} \theta^j \omega_{t - j}$ ($0 < \theta < 1$) on
`(ℤ → ℝ, stdGaussianSeqMeasure)`. -/
noncomputable def ar1Process (θ : ℝ) (t : ℤ) (ω : ℤ → ℝ) : ℝ :=
  ProbabilityTheory.gaussianLinearProcess (ProbabilityTheory.arOneFilter 1 θ) t ω

/-- Definitional equality for `ar1Process`. -/
lemma ar1Process_def (θ : ℝ) (t : ℤ) :
    ar1Process θ t =
      ProbabilityTheory.gaussianLinearProcess (ProbabilityTheory.arOneFilter 1 θ) t := rfl

/-- Pointwise evaluation of `ar1Process`. -/
@[simp, grind =]
lemma ar1Process_apply (θ : ℝ) (t : ℤ) (ω : ℤ → ℝ) :
    ar1Process θ t ω =
      ProbabilityTheory.gaussianLinearProcess (ProbabilityTheory.arOneFilter 1 θ) t ω := rfl

/-- Almost-sure first-order autoregressive recurrence
$\varepsilon_{t + 1}(\omega) = \theta \varepsilon_t(\omega) + \omega_{t + 1}$ driven by i.i.d.
standard Gaussian innovations $\eta_t(\omega) = \omega_{t + 1}$. -/
theorem ar1Process_succ_ae {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (t : ℤ) :
    ar1Process θ (t + 1) =ᵐ[ProbabilityTheory.stdGaussianSeqMeasure]
      fun ω ↦ θ * ar1Process θ t ω + ω (t + 1) := by
  have hθ : |θ| < 1 := abs_lt.mpr ⟨by linarith, hθ1⟩
  have ha : Summable (fun j : ℕ ↦ (ProbabilityTheory.arOneFilter 1 θ j) ^ 2) :=
    ProbabilityTheory.summable_sq_arOneFilter 1 hθ
  have hsplit := ProbabilityTheory.gaussianLinearProcess_eq_past_add_future_ae ha t 1
  have htend := ProbabilityTheory.ae_tendsto_linearPartialSum ha t
  filter_upwards [hsplit, htend] with ω hω_split hω_tend
  have hpast :
      ProbabilityTheory.gaussianLinearPast (ProbabilityTheory.arOneFilter 1 θ) t 1 ω =
        θ * ProbabilityTheory.gaussianLinearProcess (ProbabilityTheory.arOneFilter 1 θ) t ω := by
    rw [ProbabilityTheory.gaussianLinearPast_apply, ProbabilityTheory.gaussianLinearProcess_apply]
    have hsum_eq :
        (fun N : ℕ ↦
          ProbabilityTheory.linearPartialSum
            (fun j ↦ ProbabilityTheory.arOneFilter 1 θ (j + 1)) t N ω) =
        fun N : ℕ ↦
          θ * ProbabilityTheory.linearPartialSum (ProbabilityTheory.arOneFilter 1 θ) t N ω := by
      ext N
      simp only [ProbabilityTheory.linearPartialSum_apply, ProbabilityTheory.arOneFilter_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hsum_eq]
    exact (hω_tend.const_mul θ).limUnder_eq
  have hfut :
      ProbabilityTheory.gaussianLinearFuture (ProbabilityTheory.arOneFilter 1 θ) t 1 ω =
        ω (t + 1) := by
    rw [ProbabilityTheory.gaussianLinearFuture_apply, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, ProbabilityTheory.arOneFilter_apply, pow_zero, one_mul,
      one_mul, Nat.cast_one, Nat.cast_zero, sub_zero]
  rw [ar1Process_apply, ar1Process_apply]
  have h1 : t + 1 = t + ((1 : ℕ) : ℤ) := by norm_num
  rw [h1, hω_split, hpast, hfut, ← h1]

/-- Weak stationarity of `ar1Process θ` under `stdGaussianSeqMeasure` for $0 < \theta < 1$. -/
theorem isWeaklyStationary_ar1Process {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ProbabilityTheory.IsWeaklyStationary
      (ar1Process θ) ProbabilityTheory.stdGaussianSeqMeasure := by
  have hθ : |θ| < 1 := abs_lt.mpr ⟨by linarith, hθ1⟩
  have heq : ar1Process θ =
      ProbabilityTheory.gaussianLinearProcess (ProbabilityTheory.arOneFilter 1 θ) :=
    funext (ar1Process_def θ)
  rw [heq]
  exact isWeaklyStationary_gaussianLinear (ProbabilityTheory.summable_sq_arOneFilter 1 hθ)

/-- Zero expectation of `ar1Process θ t` at every time $t \in \mathbb{Z}$. -/
theorem integral_ar1Process_eq_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (t : ℤ) :
    ∫ ω, ar1Process θ t ω ∂ProbabilityTheory.stdGaussianSeqMeasure = 0 := by
  have hθ : |θ| < 1 := abs_lt.mpr ⟨by linarith, hθ1⟩
  simp_rw [ar1Process_apply]
  exact ProbabilityTheory.integral_gaussianLinearProcess_eq_zero
    (ProbabilityTheory.summable_sq_arOneFilter 1 hθ) t

/-- Trend-stationarity of $X_t = m_t + \varepsilon_t$ for any deterministic trend
$m : \mathbb{Z} \to \mathbb{R}$ and $\mathrm{AR}(1)$ fluctuation process `ar1Process θ`. -/
theorem isTrendStationary_ar1Process {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (m : ℤ → ℝ) :
    ProbabilityTheory.IsTrendStationary
      (fun t ω ↦ m t + ar1Process θ t ω) m ProbabilityTheory.stdGaussianSeqMeasure :=
  ProbabilityTheory.IsTrendStationary.of_add_isWeaklyStationary
    (isWeaklyStationary_ar1Process hθ0 hθ1) (integral_ar1Process_eq_zero hθ0 hθ1 0) m

/-- Exact autocovariance formula $\gamma(h) = \theta^{|h|} / (1 - \theta^2)$ for `ar1Process θ`.
-/
theorem autocovariance_ar1Process_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (h : ℤ) :
    ProbabilityTheory.autocovariance (ar1Process θ) ProbabilityTheory.stdGaussianSeqMeasure h =
      θ ^ h.natAbs * (1 / (1 - θ ^ 2)) := by
  have hθ : |θ| < 1 := abs_lt.mpr ⟨by linarith, hθ1⟩
  have heq : ar1Process θ =
      ProbabilityTheory.gaussianLinearProcess (ProbabilityTheory.arOneFilter 1 θ) :=
    funext (ar1Process_def θ)
  rw [heq, ProbabilityTheory.autocovariance_arOneGaussian 1 hθ h, one_pow, mul_comm]

/-- Marginal variance $\mathrm{Var}(\varepsilon_t) = 1 / (1 - \theta^2)$ of `ar1Process θ`. -/
theorem variance_ar1Process_eq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (t : ℤ) :
    Var[ar1Process θ t; ProbabilityTheory.stdGaussianSeqMeasure] = 1 / (1 - θ ^ 2) := by
  rw [← (isWeaklyStationary_ar1Process hθ0 hθ1).autocovariance_zero_eq_variance t,
    autocovariance_ar1Process_eq hθ0 hθ1 0, Int.natAbs_zero, pow_zero, one_mul]

/-- Closed-form asymptotic smoothing variance for the $\mathrm{AR}(1)$ noise process:
$$\sigma_{\mathrm{SES}}^2(\gamma, \alpha) =
\frac{\alpha(1 + \theta(1 - \alpha))}{(2 - \alpha)(1 - \theta(1 - \alpha))}
\frac{1}{1 - \theta^2}.$$ -/
theorem sesAsymptoticVariance_ar1Process {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ProbabilityTheory.sesAsymptoticVariance
        (ProbabilityTheory.autocovariance (ar1Process θ) ProbabilityTheory.stdGaussianSeqMeasure)
        α =
      α * (1 + θ * (1 - α)) / ((2 - α) * (1 - θ * (1 - α))) * (1 / (1 - θ ^ 2)) := by
  have hθ : |θ| < 1 := abs_lt.mpr ⟨by linarith, hθ1⟩
  have heq : ar1Process θ =
      ProbabilityTheory.gaussianLinearProcess (ProbabilityTheory.arOneFilter 1 θ) :=
    funext (ar1Process_def θ)
  rw [heq]
  have hres :=
    (ProbabilityTheory.sesAsymptoticVariance_arOneGaussian one_pos hθ hα0 hα1).1
  rw [one_pow] at hres
  exact hres

end AR1Process

/-! ### Linear and sinusoidal trends and asymptotic tracking witnesses -/

section TrendsAndWitnesses

/-- Linear deterministic trend $m_t = m_0 + \delta t$ for $t \in \mathbb{Z}$. -/
def linearTrend (m₀ δ : ℝ) (t : ℤ) : ℝ := m₀ + δ * (t : ℝ)

/-- Definitional equality for `linearTrend`. -/
lemma linearTrend_def (m₀ δ : ℝ) :
    linearTrend m₀ δ = fun t : ℤ ↦ m₀ + δ * (t : ℝ) := rfl

/-- Evaluation of `linearTrend` at time $t \in \mathbb{Z}$. -/
@[simp, grind =]
lemma linearTrend_apply (m₀ δ : ℝ) (t : ℤ) :
    linearTrend m₀ δ t = m₀ + δ * (t : ℝ) := rfl

/-- Exact one-step increment magnitude $|m_{t + 1} - m_t| = |\delta|$ for `linearTrend m₀ δ`. -/
theorem abs_linearTrend_succ_sub (m₀ δ : ℝ) (t : ℤ) :
    |linearTrend m₀ δ (t + 1) - linearTrend m₀ δ t| = |δ| := by
  rw [linearTrend_apply, linearTrend_apply]
  push_cast
  rw [show m₀ + δ * ((t : ℝ) + 1) - (m₀ + δ * (t : ℝ)) = δ by ring]

/-- Sinusoidal deterministic trend $m_t = \sin(\omega t)$ for frequency $\omega \in \mathbb{R}$ and
time $t \in \mathbb{Z}$. -/
noncomputable def sinusoidalTrend (ωFreq : ℝ) (t : ℤ) : ℝ := Real.sin (ωFreq * (t : ℝ))

/-- Definitional equality for `sinusoidalTrend`. -/
lemma sinusoidalTrend_def (ωFreq : ℝ) :
    sinusoidalTrend ωFreq = fun t : ℤ ↦ Real.sin (ωFreq * (t : ℝ)) := rfl

/-- Evaluation of `sinusoidalTrend` at time $t \in \mathbb{Z}$. -/
@[simp, grind =]
lemma sinusoidalTrend_apply (ωFreq : ℝ) (t : ℤ) :
    sinusoidalTrend ωFreq t = Real.sin (ωFreq * (t : ℝ)) := rfl

/-- Uniform one-step Lipschitz bound $|m_{t + 1} - m_t| \le |\omega|$ for `sinusoidalTrend ωFreq`,
proved via the Mean Value Theorem on $\sin$. -/
theorem abs_sinusoidalTrend_succ_sub_le (ωFreq : ℝ) (t : ℤ) :
    |sinusoidalTrend ωFreq (t + 1) - sinusoidalTrend ωFreq t| ≤ |ωFreq| := by
  rw [sinusoidalTrend_apply, sinusoidalTrend_apply]
  push_cast
  have hab : (t : ℝ) < (t : ℝ) + 1 := by linarith
  have hcont :
      ContinuousOn (fun x : ℝ ↦ Real.sin (ωFreq * x)) (Set.Icc (t : ℝ) ((t : ℝ) + 1)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  have hderiv :
      ∀ x ∈ Set.Ioo (t : ℝ) ((t : ℝ) + 1),
        HasDerivAt (fun y : ℝ ↦ Real.sin (ωFreq * y)) (Real.cos (ωFreq * x) * ωFreq) x :=
    fun x _ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ ωFreq * y) ωFreq x := by
        simpa using (hasDerivAt_id x).const_mul ωFreq
      exact (Real.hasDerivAt_sin (ωFreq * x)).comp x hlin
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope _ _ hab hcont hderiv
  have hsub_eq :
      Real.sin (ωFreq * ((t : ℝ) + 1)) - Real.sin (ωFreq * (t : ℝ)) =
        Real.cos (ωFreq * c) * ωFreq := by
    rw [hc, show ((t : ℝ) + 1) - (t : ℝ) = 1 by ring, div_one]
  rw [hsub_eq, abs_mul]
  simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (ωFreq * c)) (abs_nonneg ωFreq)

/-- Explicit lag autocovariance function of `ma1Process a`:
$\gamma(0) = 1$, $\gamma(\pm 1) = a / (1 + a^2)$, and $\gamma(h) = 0$ for $|h| \ge 2$. -/
noncomputable def ma1Autocov (a : ℝ) (h : ℤ) : ℝ :=
  if h = 0 then 1 else if h.natAbs = 1 then a / (1 + a ^ 2) else 0

/-- Definitional characterization of `ma1Autocov`. -/
lemma ma1Autocov_def (a : ℝ) (h : ℤ) :
    ma1Autocov a h =
      if h = 0 then 1 else if h.natAbs = 1 then a / (1 + a ^ 2) else 0 :=
  rfl

/-- Evaluation of `ma1Autocov` at lag $0$. -/
@[simp, grind =]
lemma ma1Autocov_zero (a : ℝ) : ma1Autocov a 0 = 1 := rfl

/-- Evaluation of `ma1Autocov` at lag $1$. -/
@[simp, grind =]
lemma ma1Autocov_one (a : ℝ) : ma1Autocov a 1 = a / (1 + a ^ 2) := by
  simp [ma1Autocov_def]

/-- Evaluation of `ma1Autocov` at lag $-1$. -/
@[simp, grind =]
lemma ma1Autocov_neg_one (a : ℝ) : ma1Autocov a (-1) = a / (1 + a ^ 2) := by
  simp [ma1Autocov_def]

/-- Vanishing of `ma1Autocov` at all lags $|h| \ge 2$. -/
lemma ma1Autocov_of_two_le (a : ℝ) {h : ℤ} (hh : 2 ≤ h.natAbs) :
    ma1Autocov a h = 0 := by
  have h0 : h ≠ 0 := by omega
  have h1 : h.natAbs ≠ 1 := by omega
  simp [ma1Autocov_def, h0, h1]

/-- Instantiation of `TrendStationaryDecomposition` for $X_t = m_t + \varepsilon_t$ with
normalized $\mathrm{MA}(1)$ noise $\varepsilon_t = (\omega_t + a \omega_{t - 1}) / \sqrt{1 + a^2}$
and lag autocovariance `ma1Autocov a`. -/
theorem trendStationaryDecomposition_ma1Process (a : ℝ) (m : ℤ → ℝ) :
    TrendStationaryDecomposition
      (fun t ω ↦ m t + ma1Process a t ω) m (ma1Process a) (ma1Autocov a)
      ProbabilityTheory.stdGaussianSeqMeasure := by
  refine ⟨fun _ _ ↦ rfl, isWeaklyStationary_ma1Process a, integral_ma1Process_eq_zero a,
    fun t s ↦ ?_⟩
  rw [(isWeaklyStationary_ma1Process a).cov_eq_autocovariance t s]
  rcases lt_trichotomy (t - s).natAbs 1 with h0 | h1 | h2
  · have hts0 : t - s = 0 := Int.natAbs_eq_zero.mp (by omega)
    rw [hts0, autocovariance_ma1Process_zero, ma1Autocov_zero]
  · have hts0 : t - s ≠ 0 := by omega
    rcases Int.natAbs_eq (t - s) with hpos | hneg
    · have hts1 : t - s = 1 := by omega
      rw [hts1, autocovariance_ma1Process_one, ma1Autocov_one]
    · have hts1 : t - s = -1 := by omega
      rw [hts1, autocovariance_ma1Process_neg_one, ma1Autocov_neg_one]
  · rw [autocovariance_ma1Process_of_two_le a h2, ma1Autocov_of_two_le a h2]

/-- Instantiation of `TrendStationaryDecomposition` for $X_t = m_t + \varepsilon_t$ with causal
$\mathrm{AR}(1)$ noise $\varepsilon_t = \sum_{j = 0}^{\infty} \theta^j \omega_{t - j}$ and
exponential lag autocovariance $h \mapsto \theta^{|h|} / (1 - \theta^2)$. -/
theorem trendStationaryDecomposition_ar1Process {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (m : ℤ → ℝ) :
    TrendStationaryDecomposition
      (fun t ω ↦ m t + ar1Process θ t ω) m (ar1Process θ)
      (fun h : ℤ ↦ θ ^ h.natAbs * (1 / (1 - θ ^ 2)))
      ProbabilityTheory.stdGaussianSeqMeasure := by
  refine ⟨fun _ _ ↦ rfl, isWeaklyStationary_ar1Process hθ0 hθ1,
    integral_ar1Process_eq_zero hθ0 hθ1, fun t s ↦ ?_⟩
  rw [(isWeaklyStationary_ar1Process hθ0 hθ1).cov_eq_autocovariance t s,
    autocovariance_ar1Process_eq hθ0 hθ1]

/-- Evaluation of `sesUpperBound` on the $\mathrm{MA}(1)$ autocovariance function `ma1Autocov a`.
-/
theorem sesUpperBound_ma1Process (a α K : ℝ) :
    sesUpperBound (ma1Autocov a) α K =
      α / (2 - α) + 2 * α * (1 - α) / (2 - α) * (a / (1 + a ^ 2)) +
        (1 - α) ^ 2 / α ^ 2 * K ^ 2 := by
  have hcov :
      ma1Autocov a =
        ProbabilityTheory.autocovariance
          (ma1Process a) ProbabilityTheory.stdGaussianSeqMeasure := by
    ext h
    rcases lt_trichotomy h.natAbs 1 with h0 | h1 | h2
    · have hh0 : h = 0 := Int.natAbs_eq_zero.mp (by omega)
      rw [hh0, ma1Autocov_zero, autocovariance_ma1Process_zero]
    · rcases Int.natAbs_eq h with hpos | hneg
      · have hh1 : h = 1 := by omega
        rw [hh1, ma1Autocov_one, autocovariance_ma1Process_one]
      · have hh1 : h = -1 := by omega
        rw [hh1, ma1Autocov_neg_one, autocovariance_ma1Process_neg_one]
    · rw [ma1Autocov_of_two_le a h2, autocovariance_ma1Process_of_two_le a h2]
  rw [sesUpperBound_def, hcov]
  have hvar := sesAsymptoticVariance_ma1Process a α
  rw [ProbabilityTheory.sesAsymptoticVariance_def] at hvar
  rw [hvar]

/-- Evaluation of `sesUpperBound` on the $\mathrm{AR}(1)$ autocovariance function
$h \mapsto \theta^{|h|} / (1 - \theta^2)$. -/
theorem sesUpperBound_ar1Process {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (K : ℝ) :
    sesUpperBound (fun h : ℤ ↦ θ ^ h.natAbs * (1 / (1 - θ ^ 2))) α K =
      α * (1 + θ * (1 - α)) / ((2 - α) * (1 - θ * (1 - α))) * (1 / (1 - θ ^ 2)) +
        (1 - α) ^ 2 / α ^ 2 * K ^ 2 := by
  have hcov :
      ProbabilityTheory.autocovariance
          (ar1Process θ) ProbabilityTheory.stdGaussianSeqMeasure =
        fun h : ℤ ↦ θ ^ h.natAbs * (1 / (1 - θ ^ 2)) := by
    ext h
    exact autocovariance_ar1Process_eq hθ0 hθ1 h
  have hvar := sesAsymptoticVariance_ar1Process hθ0 hθ1 hα0 hα1
  rw [hcov, ProbabilityTheory.sesAsymptoticVariance_def] at hvar
  rw [sesUpperBound_def, hvar]

/-- Asymptotic mean-square tracking bound for $1$-indexed delayed Simple Exponential Smoothing
applied to a trend-stationary process $X_t = m_t + \varepsilon_t$ with $\mathrm{MA}(1)$ noise
$\varepsilon_t = (\omega_t + a \omega_{t - 1}) / \sqrt{1 + a^2}$ and uniform trend increment
bound $|m_{t + 1} - m_t| \le K$, obtained via `ses_trend_tracking_limsup_le_of_nonneg`. -/
theorem ma1_ses_limsup_le (a : ℝ) {m : ℤ → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t : ℕ, 1 ≤ t → |m (t + 1 : ℤ) - m (t : ℤ)| ≤ K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω,
          (ProbabilityTheory.sesSeqFromOne α
            (fun k ↦ m (k : ℤ) + ma1Process a (k : ℤ) ω) (t + 1) - m (t : ℤ)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure)
      Filter.atTop ≤
      α / (2 - α) + 2 * α * (1 - α) / (2 - α) * (a / (1 + a ^ 2)) +
        (1 - α) ^ 2 / α ^ 2 * K ^ 2 := by
  have hbound := ses_trend_tracking_limsup_le_of_nonneg
    (trendStationaryDecomposition_ma1Process a m)
    ((isLipschitzTrendNonneg_iff (m := fun t : ℕ ↦ m (t : ℤ))).mpr ⟨hK0, hK⟩)
    hα0 hα1
  rwa [sesUpperBound_ma1Process] at hbound

/-- Asymptotic mean-square tracking bound for $1$-indexed delayed Simple Exponential Smoothing
applied to a trend-stationary process $X_t = m_t + \varepsilon_t$ with $\mathrm{AR}(1)$ noise
$\varepsilon_{t + 1} = \theta \varepsilon_t + \omega_{t + 1}$ ($0 < \theta < 1$) and uniform trend
increment bound $|m_{t + 1} - m_t| \le K$, obtained via `ses_trend_tracking_limsup_le_of_nonneg`. -/
theorem ar1_ses_limsup_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {m : ℤ → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t : ℕ, 1 ≤ t → |m (t + 1 : ℤ) - m (t : ℤ)| ≤ K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω,
          (ProbabilityTheory.sesSeqFromOne α
            (fun k ↦ m (k : ℤ) + ar1Process θ (k : ℤ) ω) (t + 1) - m (t : ℤ)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure)
      Filter.atTop ≤
      α * (1 + θ * (1 - α)) / ((2 - α) * (1 - θ * (1 - α))) * (1 / (1 - θ ^ 2)) +
        (1 - α) ^ 2 / α ^ 2 * K ^ 2 := by
  have hbound := ses_trend_tracking_limsup_le_of_nonneg
    (trendStationaryDecomposition_ar1Process hθ0 hθ1 m)
    ((isLipschitzTrendNonneg_iff (m := fun t : ℕ ↦ m (t : ℤ))).mpr ⟨hK0, hK⟩)
    hα0 hα1
  rwa [sesUpperBound_ar1Process hθ0 hθ1 hα0 hα1] at hbound

/-- Asymptotic mean-square tracking bound for standard Simple Exponential Smoothing
`sesRecursion α s₀` initialized at any deterministic $s_0 \in \mathbb{R}$ (such as $s_0 = 8$)
on a trend-stationary process with $\mathrm{MA}(1)$ noise, where $S_t$ tracks $m_t$. -/
theorem ma1_sesRecursion_limsup_le (a s₀ : ℝ) {m : ℤ → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t : ℕ, |m (t + 1 : ℤ) - m (t : ℤ)| ≤ K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω,
          (sesRecursion α s₀
            (fun k ↦ m (k : ℤ) + ma1Process a (k : ℤ) ω) t - m (t : ℤ)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure)
      Filter.atTop ≤
      α / (2 - α) + 2 * α * (1 - α) / (2 - α) * (a / (1 + a ^ 2)) +
        (1 - α) ^ 2 / α ^ 2 * K ^ 2 := by
  have hshift := (isTrendStationary_ma1Process a m).shift 1
  have hK' : ∀ t : ℕ, |m ((t : ℤ) + 1 + 1) - m ((t : ℤ) + 1)| ≤ K := fun t ↦ by
    simpa [add_assoc] using hK (t + 1)
  have hbound := hshift.limsup_sesFilter_sub_sq_le (memLp_const s₀) hα0 hα1 hK0 hK'
  have hcov :
      ProbabilityTheory.autocovariance
          (fun t ω ↦ (m (t + 1) + ma1Process a (t + 1) ω) - m (t + 1))
          ProbabilityTheory.stdGaussianSeqMeasure =
        ProbabilityTheory.autocovariance
          (ma1Process a) ProbabilityTheory.stdGaussianSeqMeasure := by
    ext h
    rw [ProbabilityTheory.autocovariance_apply, ProbabilityTheory.autocovariance_apply]
    simp only [add_sub_cancel_left]
    rw [(isWeaklyStationary_ma1Process a).cov_eq (h + 1) (0 + 1),
      show h + 1 - (0 + 1) = h by omega]
  have heq :
      (fun t : ℕ ↦
        ∫ ω,
          (sesRecursion α s₀
            (fun k ↦ m (k : ℤ) + ma1Process a (k : ℤ) ω) (t + 1) -
            m ((t + 1 : ℕ) : ℤ)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure) =
      fun t : ℕ ↦
        ∫ ω,
          (ProbabilityTheory.sesFilter α s₀
            (fun k ↦ m ((k : ℤ) + 1) + ma1Process a ((k : ℤ) + 1) ω) (t + 1) -
            m ((t : ℤ) + 1)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure := by
    ext t
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [sesRecursion_eq_sesFilter]
    have hm_eq : m ((t + 1 : ℕ) : ℤ) = m ((t : ℤ) + 1) := by
      push_cast
      rfl
    have harg_eq :
        (fun k : ℕ ↦ m ((k + 1 : ℕ) : ℤ) + ma1Process a ((k + 1 : ℕ) : ℤ) ω) =
        fun k : ℕ ↦ m ((k : ℤ) + 1) + ma1Process a ((k : ℤ) + 1) ω := by
      ext k
      push_cast
      rfl
    rw [hm_eq, harg_eq]
  rw [hcov, sesAsymptoticVariance_ma1Process] at hbound
  rw [← Filter.limsup_nat_add _ 1]
  exact heq ▸ hbound

/-- Asymptotic mean-square tracking bound for standard Simple Exponential Smoothing
`sesRecursion α s₀` initialized at any deterministic $s_0 \in \mathbb{R}$ (such as $s_0 = 8$)
on a trend-stationary process with $\mathrm{AR}(1)$ noise ($0 < \theta < 1$), where $S_t$ tracks
$m_t$. -/
theorem ar1_sesRecursion_limsup_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (s₀ : ℝ)
    {m : ℤ → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ t : ℕ, |m (t + 1 : ℤ) - m (t : ℤ)| ≤ K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω,
          (sesRecursion α s₀
            (fun k ↦ m (k : ℤ) + ar1Process θ (k : ℤ) ω) t - m (t : ℤ)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure)
      Filter.atTop ≤
      α * (1 + θ * (1 - α)) / ((2 - α) * (1 - θ * (1 - α))) * (1 / (1 - θ ^ 2)) +
        (1 - α) ^ 2 / α ^ 2 * K ^ 2 := by
  have hshift := (isTrendStationary_ar1Process hθ0 hθ1 m).shift 1
  have hK' : ∀ t : ℕ, |m ((t : ℤ) + 1 + 1) - m ((t : ℤ) + 1)| ≤ K := fun t ↦ by
    simpa [add_assoc] using hK (t + 1)
  have hbound := hshift.limsup_sesFilter_sub_sq_le (memLp_const s₀) hα0 hα1 hK0 hK'
  have hcov :
      ProbabilityTheory.autocovariance
          (fun t ω ↦ (m (t + 1) + ar1Process θ (t + 1) ω) - m (t + 1))
          ProbabilityTheory.stdGaussianSeqMeasure =
        ProbabilityTheory.autocovariance
          (ar1Process θ) ProbabilityTheory.stdGaussianSeqMeasure := by
    ext h
    rw [ProbabilityTheory.autocovariance_apply, ProbabilityTheory.autocovariance_apply]
    simp only [add_sub_cancel_left]
    rw [(isWeaklyStationary_ar1Process hθ0 hθ1).cov_eq (h + 1) (0 + 1),
      show h + 1 - (0 + 1) = h by omega]
  have heq :
      (fun t : ℕ ↦
        ∫ ω,
          (sesRecursion α s₀
            (fun k ↦ m (k : ℤ) + ar1Process θ (k : ℤ) ω) (t + 1) -
            m ((t + 1 : ℕ) : ℤ)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure) =
      fun t : ℕ ↦
        ∫ ω,
          (ProbabilityTheory.sesFilter α s₀
            (fun k ↦ m ((k : ℤ) + 1) + ar1Process θ ((k : ℤ) + 1) ω) (t + 1) -
            m ((t : ℤ) + 1)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure := by
    ext t
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [sesRecursion_eq_sesFilter]
    have hm_eq : m ((t + 1 : ℕ) : ℤ) = m ((t : ℤ) + 1) := by
      push_cast
      rfl
    have harg_eq :
        (fun k : ℕ ↦ m ((k + 1 : ℕ) : ℤ) + ar1Process θ ((k + 1 : ℕ) : ℤ) ω) =
        fun k : ℕ ↦ m ((k : ℤ) + 1) + ar1Process θ ((k : ℤ) + 1) ω := by
      ext k
      push_cast
      rfl
    rw [hm_eq, harg_eq]
  rw [hcov, sesAsymptoticVariance_ar1Process hθ0 hθ1 hα0 hα1] at hbound
  rw [← Filter.limsup_nat_add _ 1]
  exact heq ▸ hbound

private lemma sinusoidalTrend_lipschitz_nat {ωFreq : ℝ} (hω : 0 ≤ ωFreq) (t : ℕ) :
    |sinusoidalTrend ωFreq (t + 1 : ℤ) - sinusoidalTrend ωFreq (t : ℤ)| ≤ ωFreq :=
  (abs_sinusoidalTrend_succ_sub_le ωFreq (t : ℤ)).trans_eq (abs_of_nonneg hω)

private lemma linearTrend_lipschitz_nat (m₀ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (t : ℕ) :
    |linearTrend m₀ δ (t + 1 : ℤ) - linearTrend m₀ δ (t : ℤ)| ≤ δ :=
  (abs_linearTrend_succ_sub m₀ δ (t : ℤ)).le.trans_eq (abs_of_nonneg hδ)

/-- Non-vacuity and quantitative tracking witness for the sinusoidal-trend $\mathrm{MA}(1)$
simulation with $a = -2/5 = -0.4$, $\alpha = 1/10 = 0.1$, and $m_t = \sin(\pi t / 1000)$ on
`(ℤ → ℝ, stdGaussianSeqMeasure)` (including both $1$-indexed delayed SES and $S_0 = 8$). -/
theorem ma1_sinusoidal_figure_witness :
    Nontrivial (ℤ → ℝ) ∧
    IsProbabilityMeasure ProbabilityTheory.stdGaussianSeqMeasure ∧
    TrendStationaryDecomposition
      (fun t ω ↦ sinusoidalTrend (Real.pi / 1000) t + ma1Process (-(2 / 5)) t ω)
      (sinusoidalTrend (Real.pi / 1000))
      (ma1Process (-(2 / 5)))
      (ma1Autocov (-(2 / 5)))
      ProbabilityTheory.stdGaussianSeqMeasure ∧
    IsLipschitzTrend
      (fun t : ℕ ↦ sinusoidalTrend (Real.pi / 1000) (t : ℤ))
      (Real.pi / 1000) ∧
    ProbabilityTheory.sesAsymptoticVariance
      (ProbabilityTheory.autocovariance (ma1Process (-(2 / 5)))
        ProbabilityTheory.stdGaussianSeqMeasure)
      (1 / 10) = 11 / 551 ∧
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω,
          (ProbabilityTheory.sesSeqFromOne (1 / 10)
            (fun k ↦ sinusoidalTrend (Real.pi / 1000) (k : ℤ) +
              ma1Process (-(2 / 5)) (k : ℤ) ω)
            (t + 1) - sinusoidalTrend (Real.pi / 1000) (t : ℤ)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure)
      Filter.atTop ≤
      11 / 551 + 81 * (Real.pi / 1000) ^ 2 ∧
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω,
          (sesRecursion (1 / 10) 8
            (fun k ↦ sinusoidalTrend (Real.pi / 1000) (k : ℤ) +
              ma1Process (-(2 / 5)) (k : ℤ) ω)
            t - sinusoidalTrend (Real.pi / 1000) (t : ℤ)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure)
      Filter.atTop ≤
      11 / 551 + 81 * (Real.pi / 1000) ^ 2 := by
  have hts :=
    trendStationaryDecomposition_ma1Process (-(2 / 5)) (sinusoidalTrend (Real.pi / 1000))
  have hKpos : 0 < Real.pi / 1000 := by positivity
  have hK0 : 0 ≤ Real.pi / 1000 := hKpos.le
  have hlip :
      IsLipschitzTrend
        (fun t : ℕ ↦ sinusoidalTrend (Real.pi / 1000) (t : ℤ))
        (Real.pi / 1000) :=
    ⟨hKpos, fun t _ ↦ sinusoidalTrend_lipschitz_nat hK0 t⟩
  have hvar :
      ProbabilityTheory.sesAsymptoticVariance
          (ProbabilityTheory.autocovariance (ma1Process (-(2 / 5)))
            ProbabilityTheory.stdGaussianSeqMeasure)
          (1 / 10) = 11 / 551 := by
    rw [sesAsymptoticVariance_ma1Process]
    norm_num
  have hlim1 := ses_trend_tracking_limsup_le hts hlip
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)
  have hlim2 := ma1_sesRecursion_limsup_le (-(2 / 5)) 8 hK0
    (fun t ↦ sinusoidalTrend_lipschitz_nat hK0 t)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)
  have hrhs :
      (1 / 10 : ℝ) / (2 - 1 / 10) +
          2 * (1 / 10) * (1 - 1 / 10) / (2 - 1 / 10) * (-(2 / 5) / (1 + (-(2 / 5)) ^ 2)) +
          (1 - 1 / 10) ^ 2 / (1 / 10) ^ 2 * (Real.pi / 1000) ^ 2 =
        11 / 551 + 81 * (Real.pi / 1000) ^ 2 := by
    ring
  rw [sesUpperBound_ma1Process, hrhs] at hlim1
  rw [hrhs] at hlim2
  exact ⟨inferInstance, inferInstance, hts, hlip, hvar, hlim1, hlim2⟩

/-- Non-vacuity and quantitative tracking witness for the sinusoidal-trend $\mathrm{AR}(1)$
simulation with $\theta = 1/5 = 0.2$, $\alpha = 1/10 = 0.1$, and $m_t = \sin(\pi t / 1000)$ on
`(ℤ → ℝ, stdGaussianSeqMeasure)` (including both $1$-indexed delayed SES and $S_0 = 8$). -/
theorem ar1_sinusoidal_figure_witness :
    Nontrivial (ℤ → ℝ) ∧
    IsProbabilityMeasure ProbabilityTheory.stdGaussianSeqMeasure ∧
    TrendStationaryDecomposition
      (fun t ω ↦ sinusoidalTrend (Real.pi / 1000) t + ar1Process (1 / 5) t ω)
      (sinusoidalTrend (Real.pi / 1000))
      (ar1Process (1 / 5))
      (fun h : ℤ ↦ (1 / 5 : ℝ) ^ h.natAbs * (1 / (1 - (1 / 5 : ℝ) ^ 2)))
      ProbabilityTheory.stdGaussianSeqMeasure ∧
    IsLipschitzTrend
      (fun t : ℕ ↦ sinusoidalTrend (Real.pi / 1000) (t : ℤ))
      (Real.pi / 1000) ∧
    ProbabilityTheory.sesAsymptoticVariance
      (ProbabilityTheory.autocovariance (ar1Process (1 / 5))
        ProbabilityTheory.stdGaussianSeqMeasure)
      (1 / 10) = 1475 / 18696 ∧
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω,
          (ProbabilityTheory.sesSeqFromOne (1 / 10)
            (fun k ↦ sinusoidalTrend (Real.pi / 1000) (k : ℤ) +
              ar1Process (1 / 5) (k : ℤ) ω)
            (t + 1) - sinusoidalTrend (Real.pi / 1000) (t : ℤ)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure)
      Filter.atTop ≤
      1475 / 18696 + 81 * (Real.pi / 1000) ^ 2 ∧
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω,
          (sesRecursion (1 / 10) 8
            (fun k ↦ sinusoidalTrend (Real.pi / 1000) (k : ℤ) +
              ar1Process (1 / 5) (k : ℤ) ω)
            t - sinusoidalTrend (Real.pi / 1000) (t : ℤ)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure)
      Filter.atTop ≤
      1475 / 18696 + 81 * (Real.pi / 1000) ^ 2 := by
  have hθ0 : (0 : ℝ) < 1 / 5 := by norm_num
  have hθ1 : (1 / 5 : ℝ) < 1 := by norm_num
  have hα0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hα1 : (1 / 10 : ℝ) < 1 := by norm_num
  have hts :=
    trendStationaryDecomposition_ar1Process hθ0 hθ1 (sinusoidalTrend (Real.pi / 1000))
  have hKpos : 0 < Real.pi / 1000 := by positivity
  have hK0 : 0 ≤ Real.pi / 1000 := hKpos.le
  have hlip :
      IsLipschitzTrend
        (fun t : ℕ ↦ sinusoidalTrend (Real.pi / 1000) (t : ℤ))
        (Real.pi / 1000) :=
    ⟨hKpos, fun t _ ↦ sinusoidalTrend_lipschitz_nat hK0 t⟩
  have hvar :
      ProbabilityTheory.sesAsymptoticVariance
          (ProbabilityTheory.autocovariance (ar1Process (1 / 5))
            ProbabilityTheory.stdGaussianSeqMeasure)
          (1 / 10) = 1475 / 18696 := by
    rw [sesAsymptoticVariance_ar1Process hθ0 hθ1 hα0 hα1]
    norm_num
  have hlim1 := ses_trend_tracking_limsup_le hts hlip hα0 hα1
  have hlim2 := ar1_sesRecursion_limsup_le hθ0 hθ1 8 hK0
    (fun t ↦ sinusoidalTrend_lipschitz_nat hK0 t) hα0 hα1
  have hrhs :
      (1 / 10 : ℝ) * (1 + 1 / 5 * (1 - 1 / 10)) /
            ((2 - 1 / 10) * (1 - 1 / 5 * (1 - 1 / 10))) * (1 / (1 - (1 / 5 : ℝ) ^ 2)) +
          (1 - 1 / 10) ^ 2 / (1 / 10) ^ 2 * (Real.pi / 1000) ^ 2 =
        1475 / 18696 + 81 * (Real.pi / 1000) ^ 2 := by
    ring
  rw [sesUpperBound_ar1Process hθ0 hθ1 hα0 hα1, hrhs] at hlim1
  rw [hrhs] at hlim2
  exact ⟨inferInstance, inferInstance, hts, hlip, hvar, hlim1, hlim2⟩

/-- Non-vacuity and quantitative comparison witness for the linear-trend $\mathrm{MA}(1)$
simulations with $m_t = 2 + (1 / 10) t$, $\alpha = 1 / 10$, comparing $a = -2 / 5$ against
$a = 2$ on `(ℤ → ℝ, stdGaussianSeqMeasure)`. -/
theorem ma1_linear_figure_witness :
    TrendStationaryDecomposition
      (fun t ω ↦ linearTrend 2 (1 / 10) t + ma1Process (-(2 / 5)) t ω)
      (linearTrend 2 (1 / 10))
      (ma1Process (-(2 / 5)))
      (ma1Autocov (-(2 / 5)))
      ProbabilityTheory.stdGaussianSeqMeasure ∧
    IsLipschitzTrend
      (fun t : ℕ ↦ linearTrend 2 (1 / 10) (t : ℤ))
      (1 / 10) ∧
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω,
          (ProbabilityTheory.sesSeqFromOne (1 / 10)
            (fun k ↦ linearTrend 2 (1 / 10) (k : ℤ) + ma1Process (-(2 / 5)) (k : ℤ) ω)
            (t + 1) - linearTrend 2 (1 / 10) (t : ℤ)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure)
      Filter.atTop ≤ 45731 / 55100 ∧
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω,
          (ProbabilityTheory.sesSeqFromOne (1 / 10)
            (fun k ↦ linearTrend 2 (1 / 10) (k : ℤ) + ma1Process 2 (k : ℤ) ω)
            (t + 1) - linearTrend 2 (1 / 10) (t : ℤ)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure)
      Filter.atTop ≤ 1711 / 1900 ∧
    (45731 / 55100 : ℝ) < 1711 / 1900 := by
  have hts1 :=
    trendStationaryDecomposition_ma1Process (-(2 / 5)) (linearTrend 2 (1 / 10))
  have hts2 :=
    trendStationaryDecomposition_ma1Process 2 (linearTrend 2 (1 / 10))
  have hKpos : (0 : ℝ) < 1 / 10 := by norm_num
  have hK0 : (0 : ℝ) ≤ 1 / 10 := hKpos.le
  have hlip :
      IsLipschitzTrend (fun t : ℕ ↦ linearTrend 2 (1 / 10) (t : ℤ)) (1 / 10) :=
    ⟨hKpos, fun t _ ↦ linearTrend_lipschitz_nat 2 hK0 t⟩
  have hneg := ses_trend_tracking_limsup_le hts1 hlip
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)
  have hpos := ses_trend_tracking_limsup_le hts2 hlip
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1)
  have hrhs1 :
      (1 / 10 : ℝ) / (2 - 1 / 10) +
          2 * (1 / 10) * (1 - 1 / 10) / (2 - 1 / 10) * (-(2 / 5) / (1 + (-(2 / 5)) ^ 2)) +
          (1 - 1 / 10) ^ 2 / (1 / 10) ^ 2 * (1 / 10) ^ 2 =
        45731 / 55100 := by
    norm_num
  have hrhs2 :
      (1 / 10 : ℝ) / (2 - 1 / 10) +
          2 * (1 / 10) * (1 - 1 / 10) / (2 - 1 / 10) * (2 / (1 + (2 : ℝ) ^ 2)) +
          (1 - 1 / 10) ^ 2 / (1 / 10) ^ 2 * (1 / 10) ^ 2 =
        1711 / 1900 := by
    norm_num
  rw [sesUpperBound_ma1Process, hrhs1] at hneg
  rw [sesUpperBound_ma1Process, hrhs2] at hpos
  exact ⟨hts1, hlip, hneg, hpos, by norm_num⟩

/-- Non-vacuity and quantitative tracking witness for the linear-trend $\mathrm{AR}(1)$
simulation with $m_t = 1 / 10 + (1 / 100) t$, $\theta = 1 / 5$, and $\alpha = 1 / 10$ on
`(ℤ → ℝ, stdGaussianSeqMeasure)`. -/
theorem ar1_linear_figure_witness :
    TrendStationaryDecomposition
      (fun t ω ↦ linearTrend (1 / 10) (1 / 100) t + ar1Process (1 / 5) t ω)
      (linearTrend (1 / 10) (1 / 100))
      (ar1Process (1 / 5))
      (fun h : ℤ ↦ (1 / 5 : ℝ) ^ h.natAbs * (1 / (1 - (1 / 5 : ℝ) ^ 2)))
      ProbabilityTheory.stdGaussianSeqMeasure ∧
    IsLipschitzTrend
      (fun t : ℕ ↦ linearTrend (1 / 10) (1 / 100) (t : ℤ))
      (1 / 100) ∧
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω,
          (ProbabilityTheory.sesSeqFromOne (1 / 10)
            (fun k ↦ linearTrend (1 / 10) (1 / 100) (k : ℤ) + ar1Process (1 / 5) (k : ℤ) ω)
            (t + 1) - linearTrend (1 / 10) (1 / 100) (t : ℤ)) ^ 2
          ∂ProbabilityTheory.stdGaussianSeqMeasure)
      Filter.atTop ≤ 2033047 / 23370000 := by
  have hθ0 : (0 : ℝ) < 1 / 5 := by norm_num
  have hθ1 : (1 / 5 : ℝ) < 1 := by norm_num
  have hα0 : (0 : ℝ) < 1 / 10 := by norm_num
  have hα1 : (1 / 10 : ℝ) < 1 := by norm_num
  have hts :=
    trendStationaryDecomposition_ar1Process hθ0 hθ1 (linearTrend (1 / 10) (1 / 100))
  have hKpos : (0 : ℝ) < 1 / 100 := by norm_num
  have hK0 : (0 : ℝ) ≤ 1 / 100 := hKpos.le
  have hlip :
      IsLipschitzTrend (fun t : ℕ ↦ linearTrend (1 / 10) (1 / 100) (t : ℤ)) (1 / 100) :=
    ⟨hKpos, fun t _ ↦ linearTrend_lipschitz_nat (1 / 10) hK0 t⟩
  have hbound := ses_trend_tracking_limsup_le hts hlip hα0 hα1
  have hrhs :
      (1 / 10 : ℝ) * (1 + 1 / 5 * (1 - 1 / 10)) /
            ((2 - 1 / 10) * (1 - 1 / 5 * (1 - 1 / 10))) * (1 / (1 - (1 / 5 : ℝ) ^ 2)) +
          (1 - 1 / 10) ^ 2 / (1 / 10) ^ 2 * (1 / 100) ^ 2 =
        2033047 / 23370000 := by
    norm_num
  rw [sesUpperBound_ar1Process hθ0 hθ1 hα0 hα1, hrhs] at hbound
  exact ⟨hts, hlip, hbound⟩

end TrendsAndWitnesses

end Papers.arxiv_2403_04345
