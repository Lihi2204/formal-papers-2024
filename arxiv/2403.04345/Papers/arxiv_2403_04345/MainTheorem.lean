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

public import PaperLib.Statistics.TimeSeries.ExponentialSmoothing
import PaperLib.Statistics.TimeSeries.WhiteNoise
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Mean-Square Trend Tracking Theorem and Proof Analysis

This module formalizes the standing assumptions, main asymptotic mean-square tracking bound,
learning-rate trade-off asymptotics, and step-by-step recurrence analysis for Simple Exponential
Smoothing (SES) on trend-stationary stochastic processes from Bernardi, Lanconelli, and Lauria
(arXiv:2403.04345v1).

## Main declarations

- `Papers.arxiv_2403_04345.TrendStationaryDecomposition`: additive decomposition
  $X_t = m_t + \varepsilon_t$ with centered weakly stationary fluctuations $\varepsilon$ and
  lag autocovariance function $\gamma$, together with its bridge to
  `ProbabilityTheory.IsTrendStationary`, evenness, and positive definiteness.
- `Papers.arxiv_2403_04345.IsLipschitzTrend` and
  `Papers.arxiv_2403_04345.IsLipschitzTrendNonneg`: uniform trend-increment bounds
  $|m_{t + 1} - m_t| \le K$ for $t \ge 1$.
- `Papers.arxiv_2403_04345.sesSeqFromOne_closed_form`,
  `Papers.arxiv_2403_04345.sesSeqFromOne_sub_trend`,
  `Papers.arxiv_2403_04345.sesSeqFromOne_sub_trend_sq`,
  `Papers.arxiv_2403_04345.sesSeqFromOne_cross_term_eq`: algebraic filter and tracking-error
  identities for the $1$-indexed delayed SES estimator.
- `Papers.arxiv_2403_04345.integral_sesSeqFromOne_sub_trend_sq_succ` and
  `Papers.arxiv_2403_04345.integral_sesFilter_det_sub_trend_sq_succ`: exact finite-horizon
  mean-square error recurrences for random initialization $\hat{m}_1 = X_1$ and deterministic
  initialization $S_1 = s_1$.
- `Papers.arxiv_2403_04345.sesMeanError`, `Papers.arxiv_2403_04345.double_sum_geom_eq_sub`,
  `Papers.arxiv_2403_04345.tendsto_pow_mul_sum_lag_zero`: deterministic mean-error recurrence,
  double-sum geometric rearrangement, and Cauchy–Schwarz lag-decay estimate.
- `Papers.arxiv_2403_04345.sesUpperBound`,
  `Papers.arxiv_2403_04345.ses_trend_tracking_limsup_le`,
  `Papers.arxiv_2403_04345.ses_trend_tracking_limsup_le_of_nonneg`,
  `Papers.arxiv_2403_04345.ses_trend_tracking_eventually_lt`: main asymptotic mean-square
  tracking theorem for $\alpha \in (0, 1)$ and $K > 0$ (as well as $K \ge 0$).
- `Papers.arxiv_2403_04345.sesUpperBound_decomp`,
  `Papers.arxiv_2403_04345.tendsto_sesUpperBound_noise_zero`,
  `Papers.arxiv_2403_04345.tendsto_sesUpperBound_trend_atTop`: variance/correlation/trend
  decomposition and small-learning-rate $\alpha \to 0^+$ asymptotics.
- `Papers.arxiv_2403_04345.errata_recursive_missing_initial_cov_counterexample`,
  `Papers.arxiv_2403_04345.errata_initial_mse_and_closed_form_counterexample`, and
  `Papers.arxiv_2403_04345.errata_small_alpha_noise_counterexample`: Rademacher counterexamples
  witnessing two transient-term slips in Section 5 and the small-$\alpha$ noise limit claim in
  Section 3.

## Source correspondence

Formalizes Sections 3 and 5 of `arXiv:2403.04345v1` (`Smoothing_arxiv.tex`):

- `\label{sub2}`: Section 3 setup (`TrendStationaryDecomposition`, `IsLipschitzTrend`).
- `\label{Stationarity}`: Assumption 3.1 (`TrendStationaryDecomposition`).
- `\label{ltvp}`: Assumption 3.2 (`IsLipschitzTrend`).
- `\label{t1}`, `\label{limsup}`: Theorem 3.1 (`sesUpperBound`,
  `ses_trend_tracking_limsup_le`, `ses_trend_tracking_limsup_le_of_nonneg`,
  `ses_trend_tracking_eventually_lt`).
- `\label{contribution}`: Remark 3.1 and learning-rate discussion (`sesUpperBound_decomp`,
  `tendsto_sesUpperBound_noise_zero`, `tendsto_sesUpperBound_trend_atTop`,
  `errata_small_alpha_noise_counterexample`).
- `\label{sec3}`: Section 5 proof analysis.
- `\label{fun}`: `sesSeqFromOne_closed_form`.
- `\label{start}`: `sesSeqFromOne_sub_trend`.
- `\label{square}`: `sesSeqFromOne_sub_trend_sq`.
- `\label{doublep}`: `sesSeqFromOne_cross_term_eq`.
- `\label{recursive}`: `integral_sesSeqFromOne_sub_trend_sq_succ` (exact recurrence with initial
  covariance term) and `integral_sesFilter_det_sub_trend_sq_succ` (deterministic-start version).
- `\label{t23}`, `\label{t22}`: `sesMeanError`, `sesMeanError_one`, `sesMeanError_succ`,
  `sesMeanError_eq_sum`.
- `\label{b}`: `double_sum_geom_eq_sub` and `tendsto_pow_mul_sum_lag_zero`.

## Formalization Notes

Three discrepancies in Sections 3 and 5 of `arXiv:2403.04345v1` are documented and repaired
without affecting the validity of Theorem 3.1:

1. In Section 3 (`\label{sub2}`, immediately following Theorem 3.1), the discussion states that
   as $\alpha \to 0^+$, the first two terms on the right-hand side of `\eqref{limsup}` converge to
   $0$ under Assumptions 3.1 and 3.2 alone. Without a decay or summability condition on $\gamma$
   (such as $\sum_{k = 0}^{\infty} |\gamma(k + 1)| < \infty$ in `tendsto_sesUpperBound_noise_zero`),
   the time-invariant Rademacher process $X_t(\omega) = t + \varepsilon_0(\omega)$ ($\gamma(h)
   \equiv 1$, $K = 1 > 0$) has noise contribution identically equal to $1$ for all
   $\alpha \in (0, 1)$, converging to $1 \ne 0$ as $\alpha \to 0^+$
   (`errata_small_alpha_noise_counterexample`).
2. In Section 5, when taking expectations in `\eqref{recursive}`, the initial
   cross-term $2 \alpha (1 - \alpha)^t \mathbb{E}[\hat{m}_1 (X_t - m_t^\star)] =
   2 \alpha (1 - \alpha)^t \gamma(t - 1)$ vanishes when $\hat{m}_1$ is deterministic, but is
   nonzero in general for the random initialization $\hat{m}_1 = X_1$ (at $t = 1$ with
   unit-variance white noise and $\alpha = 1/2$, the exact left-hand side is $1$ while the
   formula omitting $2 \alpha (1 - \alpha)^t \gamma(t - 1)$ evaluates to $1/2$).
3. In Section 5, under $m_0^\star = m_1^\star$, the initial mean error
   $v_1 = \mathbb{E}[\hat{m}_1 - m_0^\star]$ vanishes, whereas the initial mean-square error is
   $D_1 = \mathbb{E}[(X_1 - m_1^\star)^2] = \gamma(0)$ rather than $0$, and unrolling $D_t$ gives
   upper summation index $t - 2$ rather than $t - 1$ in the last sum of `\eqref{b}` (evaluating to
   $-1/4 < 0$ at $t = 1$ for unit-variance white noise and zero trend).
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ProbabilityTheory Topology

namespace Papers.arxiv_2403_04345

/-! ### Standing assumptions -/

section Assumptions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Trend-stationary decomposition of a real-valued discrete-time process $X_t = m_t +
\varepsilon_t$ with centered weakly stationary fluctuation process $\varepsilon$ and lag
autocovariance function $\gamma : \mathbb{Z} \to \mathbb{R}$. -/
def TrendStationaryDecomposition (X : ℤ → Ω → ℝ) (m : ℤ → ℝ) (ε : ℤ → Ω → ℝ)
    (γ : ℤ → ℝ) (μ : Measure Ω) : Prop :=
  (∀ t : ℤ, ∀ ω : Ω, X t ω = m t + ε t ω) ∧
    ProbabilityTheory.IsWeaklyStationary ε μ ∧
    (∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0) ∧
    (∀ t s : ℤ, cov[ε t, ε s; μ] = γ (t - s))

/-- Definitional equality for `TrendStationaryDecomposition`. -/
lemma trendStationaryDecomposition_def (X : ℤ → Ω → ℝ) (m : ℤ → ℝ) (ε : ℤ → Ω → ℝ)
    (γ : ℤ → ℝ) (μ : Measure Ω) :
    TrendStationaryDecomposition X m ε γ μ =
      ((∀ t : ℤ, ∀ ω : Ω, X t ω = m t + ε t ω) ∧
        ProbabilityTheory.IsWeaklyStationary ε μ ∧
        (∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0) ∧
        (∀ t s : ℤ, cov[ε t, ε s; μ] = γ (t - s))) :=
  rfl

/-- Unfolding equivalence characterizing `TrendStationaryDecomposition`. -/
@[simp, grind =]
lemma trendStationaryDecomposition_iff {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {ε : ℤ → Ω → ℝ}
    {γ : ℤ → ℝ} {μ : Measure Ω} :
    TrendStationaryDecomposition X m ε γ μ ↔
      (∀ t : ℤ, ∀ ω : Ω, X t ω = m t + ε t ω) ∧
        ProbabilityTheory.IsWeaklyStationary ε μ ∧
        (∀ t : ℤ, ∫ ω, ε t ω ∂μ = 0) ∧
        (∀ t s : ℤ, cov[ε t, ε s; μ] = γ (t - s)) :=
  Iff.rfl

/-- A process admitting a `TrendStationaryDecomposition` around $m$ satisfies
`ProbabilityTheory.IsTrendStationary X m μ`. -/
theorem TrendStationaryDecomposition.isTrendStationary {X : ℤ → Ω → ℝ} {m : ℤ → ℝ}
    {ε : ℤ → Ω → ℝ} {γ : ℤ → ℝ} {μ : Measure Ω}
    (hX : TrendStationaryDecomposition X m ε γ μ) :
    ProbabilityTheory.IsTrendStationary X m μ := by
  have hfun : X = fun t ω ↦ m t + ε t ω := by
    ext t ω
    exact hX.1 t ω
  rw [hfun]
  exact ProbabilityTheory.IsTrendStationary.of_add_isWeaklyStationary hX.2.1 (hX.2.2.1 0) m

/-- Under `TrendStationaryDecomposition X m ε γ μ`, the lag-$h$ autocovariance of both $\varepsilon$
and $X - m$ equals $\gamma(h)$. -/
theorem TrendStationaryDecomposition.gamma_eq_autocovariance {X : ℤ → Ω → ℝ} {m : ℤ → ℝ}
    {ε : ℤ → Ω → ℝ} {γ : ℤ → ℝ} {μ : Measure Ω}
    (hX : TrendStationaryDecomposition X m ε γ μ) (h : ℤ) :
    γ h = ProbabilityTheory.autocovariance ε μ h ∧
      ProbabilityTheory.autocovariance (fun t ω ↦ X t ω - m t) μ h = γ h := by
  have hε : ProbabilityTheory.autocovariance ε μ h = γ h := by
    rw [ProbabilityTheory.autocovariance_apply, hX.2.2.2 h 0, sub_zero]
  have hsub : (fun t ω ↦ X t ω - m t) = ε := by
    ext t ω
    rw [hX.1 t ω]
    ring
  rw [hsub]
  exact ⟨hε.symm, hε⟩

/-- The autocovariance function $\gamma$ in a `TrendStationaryDecomposition` is even:
$\gamma(-h) = \gamma(h)$. -/
theorem TrendStationaryDecomposition.gamma_even {X : ℤ → Ω → ℝ} {m : ℤ → ℝ}
    {ε : ℤ → Ω → ℝ} {γ : ℤ → ℝ} {μ : Measure Ω}
    (hX : TrendStationaryDecomposition X m ε γ μ) (h : ℤ) :
    γ (-h) = γ h := by
  rw [(hX.gamma_eq_autocovariance (-h)).1, (hX.gamma_eq_autocovariance h).1]
  exact hX.2.1.autocovariance_neg h

/-- On a finite measure space, the complexified autocovariance sequence $h \mapsto (\gamma(h) :
\mathbb{C})$ of a `TrendStationaryDecomposition` is positive definite on $\mathbb{Z}$. -/
theorem TrendStationaryDecomposition.isPositiveDefiniteSub_gamma {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {ε : ℤ → Ω → ℝ} {γ : ℤ → ℝ}
    (hX : TrendStationaryDecomposition X m ε γ μ) :
    TauCeti.IsPositiveDefiniteSub (fun h : ℤ ↦ (γ h : ℂ)) := by
  have hfun : (fun h : ℤ ↦ (γ h : ℂ)) =
      fun h : ℤ ↦ (ProbabilityTheory.autocovariance ε μ h : ℂ) := by
    ext h
    rw [(hX.gamma_eq_autocovariance h).1]
  rw [hfun]
  exact hX.2.1.isPositiveDefiniteSub_autocovariance

/-- Uniform Lipschitz trend assumption with strictly positive bound $K > 0$:
$|m_{t + 1} - m_t| \le K$ for all $t \ge 1$. -/
def IsLipschitzTrend (m : ℕ → ℝ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ t : ℕ, 1 ≤ t → |m (t + 1) - m t| ≤ K

/-- Definitional equality for `IsLipschitzTrend`. -/
lemma isLipschitzTrend_def (m : ℕ → ℝ) (K : ℝ) :
    IsLipschitzTrend m K = (0 < K ∧ ∀ t : ℕ, 1 ≤ t → |m (t + 1) - m t| ≤ K) :=
  rfl

/-- Unfolding equivalence characterizing `IsLipschitzTrend`. -/
@[simp, grind =]
lemma isLipschitzTrend_iff {m : ℕ → ℝ} {K : ℝ} :
    IsLipschitzTrend m K ↔ 0 < K ∧ ∀ t : ℕ, 1 ≤ t → |m (t + 1) - m t| ≤ K :=
  Iff.rfl

/-- Uniform Lipschitz trend assumption with nonnegative bound $K \ge 0$:
$|m_{t + 1} - m_t| \le K$ for all $t \ge 1$. -/
def IsLipschitzTrendNonneg (m : ℕ → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ t : ℕ, 1 ≤ t → |m (t + 1) - m t| ≤ K

/-- Definitional equality for `IsLipschitzTrendNonneg`. -/
lemma isLipschitzTrendNonneg_def (m : ℕ → ℝ) (K : ℝ) :
    IsLipschitzTrendNonneg m K = (0 ≤ K ∧ ∀ t : ℕ, 1 ≤ t → |m (t + 1) - m t| ≤ K) :=
  rfl

/-- Unfolding equivalence characterizing `IsLipschitzTrendNonneg`. -/
@[simp, grind =]
lemma isLipschitzTrendNonneg_iff {m : ℕ → ℝ} {K : ℝ} :
    IsLipschitzTrendNonneg m K ↔ 0 ≤ K ∧ ∀ t : ℕ, 1 ≤ t → |m (t + 1) - m t| ≤ K :=
  Iff.rfl

/-- Weakening from `IsLipschitzTrend` ($K > 0$) to `IsLipschitzTrendNonneg` ($K \ge 0$). -/
lemma IsLipschitzTrend.to_nonneg {m : ℕ → ℝ} {K : ℝ} (hm : IsLipschitzTrend m K) :
    IsLipschitzTrendNonneg m K :=
  ⟨hm.1.le, hm.2⟩

end Assumptions

/-! ### Filter identities and exact finite-horizon MSE recurrences -/

section FilterAndMSERecurrence

/-- Closed-form geometric convolution expansion of the $1$-indexed delayed SES estimator for $t \ge
1$:
$$\hat{m}_t = (1 - \alpha)^{t - 1} X_1 +
\alpha \sum_{j = 1}^{t - 1} (1 - \alpha)^{t - 1 - j} X_j.$$ -/
theorem sesSeqFromOne_closed_form (α : ℝ) (X : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ProbabilityTheory.sesSeqFromOne α X t =
      (1 - α) ^ (t - 1) * X 1 +
        α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * X j :=
  ProbabilityTheory.sesSeqFromOne_eq_sum α X ht

/-- Centered one-step error recursion for the $1$-indexed delayed SES estimator at $t \ge 1$:
$$\hat{m}_{t + 1} - m_t = (1 - \alpha)(\hat{m}_t - m_t) + \alpha(X_t - m_t).$$ -/
theorem sesSeqFromOne_sub_trend (α : ℝ) (X m : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ProbabilityTheory.sesSeqFromOne α X (t + 1) - m t =
      (1 - α) * (ProbabilityTheory.sesSeqFromOne α X t - m t) + α * (X t - m t) := by
  rw [ProbabilityTheory.sesSeqFromOne_succ_of_pos α X ht]
  ring

/-- Quadratic expansion of the centered one-step error for the $1$-indexed delayed SES estimator at
$t \ge 1$:
$$(\hat{m}_{t + 1} - m_t)^2 = (1 - \alpha)^2(\hat{m}_t - m_t)^2 +
2\alpha(1 - \alpha)(\hat{m}_t - m_t)(X_t - m_t) + \alpha^2(X_t - m_t)^2.$$ -/
theorem sesSeqFromOne_sub_trend_sq (α : ℝ) (X m : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (ProbabilityTheory.sesSeqFromOne α X (t + 1) - m t) ^ 2 =
      (1 - α) ^ 2 * (ProbabilityTheory.sesSeqFromOne α X t - m t) ^ 2 +
        2 * α * (1 - α) * (ProbabilityTheory.sesSeqFromOne α X t - m t) * (X t - m t) +
        α ^ 2 * (X t - m t) ^ 2 := by
  rw [sesSeqFromOne_sub_trend α X m ht]
  ring

/-- Four-term decomposition of the cross product $(\hat{m}_t - m_t)(X_t - m_t)$ for $t \ge 1$. -/
theorem sesSeqFromOne_cross_term_eq (α : ℝ) (X m : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (ProbabilityTheory.sesSeqFromOne α X t - m t) * (X t - m t) =
      (1 - α) ^ (t - 1) * X 1 * (X t - m t) +
        α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * (X j - m j) * (X t - m t) +
        α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * m j * (X t - m t) -
        m t * (X t - m t) := by
  rw [sesSeqFromOne_closed_form α X ht]
  have hsplit :
      (∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * X j) =
        (∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * (X j - m j)) +
          ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * m j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h1 :
      (∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * (X j - m j)) * (X t - m t) =
        ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * (X j - m j) * (X t - m t) :=
    Finset.sum_mul _ _ _
  have h2 :
      (∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * m j) * (X t - m t) =
        ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * m j * (X t - m t) :=
    Finset.sum_mul _ _ _
  have hmul :
      α * ((∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * (X j - m j) +
        ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * m j) * (X t - m t)) =
        α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * (X j - m j) * (X t - m t) +
        α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * m j * (X t - m t) := by
    rw [add_mul, h1, h2, mul_add]
  rw [hsplit, sub_mul, add_mul, mul_assoc α _ (X t - m t), hmul]
  ring

private lemma TrendStationaryDecomposition.integral_mul_noise {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {ε : ℤ → Ω → ℝ}
    {γ : ℤ → ℝ} (hX : TrendStationaryDecomposition X m ε γ μ) (u v : ℤ) :
    ∫ ω, ε u ω * ε v ω ∂μ = γ (u - v) := by
  have hc := ProbabilityTheory.covariance_eq_sub (hX.2.1.memLp u) (hX.2.1.memLp v)
  have hmul : (ε u * ε v) = fun ω ↦ ε u ω * ε v ω := rfl
  rw [hX.2.2.2 u v, hX.2.2.1 u, hX.2.2.1 v, zero_mul, sub_zero, hmul] at hc
  exact hc.symm

private lemma integral_sesFilter_sub_trend_sq_succ {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {ε : ℤ → Ω → ℝ}
    {γ : ℤ → ℝ} (hX : TrendStationaryDecomposition X m ε γ μ) (α : ℝ)
    {S₁ : Ω → ℝ} (hS₁ : MemLp S₁ 2 μ) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (ProbabilityTheory.sesFilter α (S₁ ω)
        (fun j ↦ X ((j + 1 : ℕ) : ℤ) ω) t - m (t : ℤ)) ^ 2 ∂μ =
      (1 - α) ^ 2 *
        ∫ ω, (ProbabilityTheory.sesFilter α (S₁ ω)
          (fun j ↦ X ((j + 1 : ℕ) : ℤ) ω) (t - 1) - m (t : ℤ)) ^ 2 ∂μ +
      2 * α * (1 - α) ^ t * (∫ ω, S₁ ω * ε (t : ℤ) ω ∂μ) +
      2 * α ^ 2 * ∑ k ∈ Finset.range t, (1 - α) ^ k * γ (k : ℤ) -
      α ^ 2 * γ 0 := by
  let F : ℕ → Ω → ℝ := fun k ω ↦
    ProbabilityTheory.sesFilter α (S₁ ω) (fun j ↦ X ((j + 1 : ℕ) : ℤ) ω) k
  have hF_mem : ∀ k : ℕ, MemLp (F k) 2 μ := fun k ↦ by
    simpa [F] using (hX.isTrendStationary.shift 1).memLp_sesFilter α hS₁ k
  have hF_succ : ∀ ω : Ω,
      F t ω = (1 - α) * F (t - 1) ω + α * X (t : ℤ) ω := fun ω ↦ by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ht
    subst hk
    simp only [F, Nat.add_sub_cancel, ProbabilityTheory.sesFilter_succ]
  have hF_prev : ∀ ω : Ω,
      F (t - 1) ω = (1 - α) ^ (t - 1) * S₁ ω +
        α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * X (j : ℤ) ω := fun ω ↦ by
    dsimp only [F]
    rw [ProbabilityTheory.sesFilter_eq_sum]
    congr 2
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun a _ b _ hab ↦ by omega)
      (fun j hj ↦ ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
        by have := Finset.mem_Ico.mp hj; omega⟩)
      (fun j hj ↦ ?_)
    have hj_lt : j < t - 1 := Finset.mem_range.mp hj
    have hj_eq : ((j + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) := rfl
    rw [show t - 1 - 1 - j = t - 1 - (j + 1) by omega, hj_eq]
  have hpt : ∀ ω : Ω,
      (F t ω - m (t : ℤ)) ^ 2 =
        (1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 +
        2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω) +
        (∑ j ∈ Finset.Ico 1 t,
          2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω)) +
        (∑ j ∈ Finset.Ico 1 t,
          2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω) -
        2 * α * (1 - α) * m (t : ℤ) * ε (t : ℤ) ω +
        α ^ 2 * (ε (t : ℤ) ω) ^ 2 := fun ω ↦ by
    have hXt : X (t : ℤ) ω - m (t : ℤ) = ε (t : ℤ) ω := by
      rw [hX.1 (t : ℤ) ω]
      ring
    have hpow_t : (1 - α) * (1 - α) ^ (t - 1) = (1 - α) ^ t := by
      rw [← pow_succ', show (t - 1) + 1 = t by omega]
    have hsplit_X :
        (∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * X (j : ℤ) ω) =
          (∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω) +
            ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * m (j : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hX.1 (j : ℤ) ω]
      ring
    have hsum1 :
        2 * α * (1 - α) *
            (α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω) *
            ε (t : ℤ) ω =
          ∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω) := by
      have hpull :
          2 * α * (1 - α) *
              (α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω) *
              ε (t : ℤ) ω =
            ∑ j ∈ Finset.Ico 1 t,
              2 * α * (1 - α) * (α * ((1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω)) *
                ε (t : ℤ) ω := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      rw [hpull]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < t := (Finset.mem_Ico.mp hj).2
      have hpow_j : (1 - α) * (1 - α) ^ (t - 1 - j) = (1 - α) ^ (t - j) := by
        rw [← pow_succ', show (t - 1 - j) + 1 = t - j by omega]
      calc 2 * α * (1 - α) * (α * ((1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω)) * ε (t : ℤ) ω
          = 2 * α ^ 2 * ((1 - α) * (1 - α) ^ (t - 1 - j)) *
              (ε (j : ℤ) ω * ε (t : ℤ) ω) := by ring
        _ = 2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω) := by rw [hpow_j]
    have hsum2 :
        2 * α * (1 - α) *
            (α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * m (j : ℤ)) *
            ε (t : ℤ) ω =
          ∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω := by
      have hpull :
          2 * α * (1 - α) *
              (α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * m (j : ℤ)) *
              ε (t : ℤ) ω =
            ∑ j ∈ Finset.Ico 1 t,
              2 * α * (1 - α) * (α * ((1 - α) ^ (t - 1 - j) * m (j : ℤ))) *
                ε (t : ℤ) ω := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      rw [hpull]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < t := (Finset.mem_Ico.mp hj).2
      have hpow_j : (1 - α) * (1 - α) ^ (t - 1 - j) = (1 - α) ^ (t - j) := by
        rw [← pow_succ', show (t - 1 - j) + 1 = t - j by omega]
      calc 2 * α * (1 - α) * (α * ((1 - α) ^ (t - 1 - j) * m (j : ℤ))) * ε (t : ℤ) ω
          = 2 * α ^ 2 * ((1 - α) * (1 - α) ^ (t - 1 - j)) * m (j : ℤ) *
              ε (t : ℤ) ω := by ring
        _ = 2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω := by rw [hpow_j]
    have hcross :
        2 * α * (1 - α) * (F (t - 1) ω - m (t : ℤ)) * ε (t : ℤ) ω =
          2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω) +
          (∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω)) +
          (∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω) -
          2 * α * (1 - α) * m (t : ℤ) * ε (t : ℤ) ω := by
      rw [hF_prev ω, hsplit_X]
      have hexp :
          2 * α * (1 - α) *
              ((1 - α) ^ (t - 1) * S₁ ω +
                α * ((∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω) +
                  ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * m (j : ℤ)) - m (t : ℤ)) *
              ε (t : ℤ) ω =
            2 * α * ((1 - α) * (1 - α) ^ (t - 1)) * (S₁ ω * ε (t : ℤ) ω) +
            2 * α * (1 - α) *
              (α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω) *
              ε (t : ℤ) ω +
            2 * α * (1 - α) *
              (α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * m (j : ℤ)) *
              ε (t : ℤ) ω -
            2 * α * (1 - α) * m (t : ℤ) * ε (t : ℤ) ω := by ring
      rw [hexp, hpow_t, hsum1, hsum2]
    calc (F t ω - m (t : ℤ)) ^ 2
        = ((1 - α) * (F (t - 1) ω - m (t : ℤ)) + α * ε (t : ℤ) ω) ^ 2 := by
          rw [hF_succ ω, ← hXt]
          ring_nf
      _ = (1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 +
            2 * α * (1 - α) * (F (t - 1) ω - m (t : ℤ)) * ε (t : ℤ) ω +
            α ^ 2 * (ε (t : ℤ) ω) ^ 2 := by ring
      _ = (1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 +
            2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω) +
            (∑ j ∈ Finset.Ico 1 t,
              2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω)) +
            (∑ j ∈ Finset.Ico 1 t,
              2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω) -
            2 * α * (1 - α) * m (t : ℤ) * ε (t : ℤ) ω +
            α ^ 2 * (ε (t : ℤ) ω) ^ 2 := by
          rw [hcross]
          ring
  have hint0 : Integrable (fun ω ↦ (1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2) μ :=
    ((hF_mem (t - 1)).sub (memLp_const (m (t : ℤ)))).integrable_sq.const_mul _
  have hint1 : Integrable (fun ω ↦ 2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω)) μ :=
    (hS₁.integrable_mul (hX.2.1.memLp (t : ℤ))).const_mul _
  have hint2 : ∀ j ∈ Finset.Ico 1 t,
      Integrable (fun ω ↦ 2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω)) μ :=
    fun j _ ↦ ((hX.2.1.memLp (j : ℤ)).integrable_mul (hX.2.1.memLp (t : ℤ))).const_mul _
  have hint3 : ∀ j ∈ Finset.Ico 1 t,
      Integrable (fun ω ↦ 2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω) μ :=
    fun j _ ↦ ((hX.2.1.memLp (t : ℤ)).integrable one_le_two).const_mul _
  have hint4 : Integrable (fun ω ↦ 2 * α * (1 - α) * m (t : ℤ) * ε (t : ℤ) ω) μ :=
    ((hX.2.1.memLp (t : ℤ)).integrable one_le_two).const_mul _
  have hint5 : Integrable (fun ω ↦ α ^ 2 * (ε (t : ℤ) ω) ^ 2) μ :=
    (hX.2.1.memLp (t : ℤ)).integrable_sq.const_mul _
  have hint_sum2 : Integrable (fun ω ↦ ∑ j ∈ Finset.Ico 1 t,
      2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω)) μ :=
    integrable_finsetSum _ hint2
  have hint_sum3 : Integrable (fun ω ↦ ∑ j ∈ Finset.Ico 1 t,
      2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω) μ :=
    integrable_finsetSum _ hint3
  have hi0 : ∫ ω, (1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 ∂μ =
      (1 - α) ^ 2 * ∫ ω, (F (t - 1) ω - m (t : ℤ)) ^ 2 ∂μ :=
    integral_const_mul _ _
  have hi1 : ∫ ω, 2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω) ∂μ =
      2 * α * (1 - α) ^ t * ∫ ω, S₁ ω * ε (t : ℤ) ω ∂μ :=
    integral_const_mul _ _
  have hi2 :
      (∫ ω, ∑ j ∈ Finset.Ico 1 t,
          2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω) ∂μ) =
        2 * α ^ 2 * ∑ k ∈ Finset.Ico 1 t, (1 - α) ^ k * γ (k : ℤ) := by
    rw [integral_finsetSum _ hint2]
    have hterm : ∀ j ∈ Finset.Ico 1 t,
        (∫ ω, 2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω) ∂μ) =
          2 * α ^ 2 * ((1 - α) ^ (t - j) * γ ((t - j : ℕ) : ℤ)) := fun j hj ↦ by
      have hj_lt : j < t := (Finset.mem_Ico.mp hj).2
      rw [integral_const_mul, hX.integral_mul_noise (j : ℤ) (t : ℤ)]
      have hev : γ ((j : ℤ) - (t : ℤ)) = γ ((t - j : ℕ) : ℤ) := by
        rw [show (j : ℤ) - (t : ℤ) = -((t - j : ℕ) : ℤ) by omega, hX.gamma_even]
      rw [hev, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun j _ ↦ t - j)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hj; omega,
        by have := Finset.mem_Ico.mp hj; omega⟩)
      (fun a ha b hb hab ↦ by
        have ha' := Finset.mem_Ico.mp ha
        have hb' := Finset.mem_Ico.mp hb
        omega)
      (fun k hk ↦ ⟨t - k, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hk; omega,
        by have := Finset.mem_Ico.mp hk; omega⟩,
        by have := Finset.mem_Ico.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  have hi3 :
      (∫ ω, ∑ j ∈ Finset.Ico 1 t,
          2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω ∂μ) = 0 := by
    rw [integral_finsetSum _ hint3]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, hX.2.2.1 (t : ℤ), mul_zero]
  have hi4 : ∫ ω, 2 * α * (1 - α) * m (t : ℤ) * ε (t : ℤ) ω ∂μ = 0 := by
    rw [integral_const_mul, hX.2.2.1 (t : ℤ), mul_zero]
  have hi5 : ∫ ω, α ^ 2 * (ε (t : ℤ) ω) ^ 2 ∂μ = α ^ 2 * γ 0 := by
    rw [integral_const_mul]
    have hsq : (fun ω ↦ (ε (t : ℤ) ω) ^ 2) = fun ω ↦ ε (t : ℤ) ω * ε (t : ℤ) ω := by
      ext ω
      ring
    rw [hsq, hX.integral_mul_noise (t : ℤ) (t : ℤ), sub_self]
  have hrange :
      (∑ k ∈ Finset.range t, (1 - α) ^ k * γ (k : ℤ)) =
        γ 0 + ∑ k ∈ Finset.Ico 1 t, (1 - α) ^ k * γ (k : ℤ) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m' + 1),
      pow_zero, Nat.cast_zero, one_mul, zero_add]
  have hint01 : Integrable (fun ω ↦ (1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 +
      2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω)) μ := hint0.add hint1
  have hint012 : Integrable (fun ω ↦ (1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 +
      2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω) +
      ∑ j ∈ Finset.Ico 1 t,
        2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω)) μ :=
    hint01.add hint_sum2
  have hint0123 : Integrable (fun ω ↦ (1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 +
      2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω) +
      (∑ j ∈ Finset.Ico 1 t,
        2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω)) +
      ∑ j ∈ Finset.Ico 1 t,
        2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω) μ :=
    hint012.add hint_sum3
  have hint01234 : Integrable (fun ω ↦ (1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 +
      2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω) +
      (∑ j ∈ Finset.Ico 1 t,
        2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω)) +
      (∑ j ∈ Finset.Ico 1 t,
        2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω) -
      2 * α * (1 - α) * m (t : ℤ) * ε (t : ℤ) ω) μ :=
    hint0123.sub hint4
  have hstep5 := integral_add hint01234 hint5
  have hstep4 := integral_sub hint0123 hint4
  have hstep3 := integral_add hint012 hint_sum3
  have hstep2 := integral_add hint01 hint_sum2
  have hstep1 := integral_add hint0 hint1
  calc ∫ ω, (F t ω - m (t : ℤ)) ^ 2 ∂μ
      = ∫ ω, ((1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 +
          2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω) +
          (∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω)) +
          (∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω) -
          2 * α * (1 - α) * m (t : ℤ) * ε (t : ℤ) ω +
          α ^ 2 * (ε (t : ℤ) ω) ^ 2) ∂μ :=
        integral_congr_ae (ae_of_all _ hpt)
    _ = (∫ ω, ((1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 +
          2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω) +
          (∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω)) +
          (∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω) -
          2 * α * (1 - α) * m (t : ℤ) * ε (t : ℤ) ω) ∂μ) +
          ∫ ω, α ^ 2 * (ε (t : ℤ) ω) ^ 2 ∂μ := hstep5
    _ = (∫ ω, ((1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 +
          2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω) +
          (∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω)) +
          (∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω)) ∂μ) -
          (∫ ω, 2 * α * (1 - α) * m (t : ℤ) * ε (t : ℤ) ω ∂μ) +
          ∫ ω, α ^ 2 * (ε (t : ℤ) ω) ^ 2 ∂μ := by
        rw [hstep4]
    _ = (∫ ω, ((1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 +
          2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω) +
          (∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω))) ∂μ) +
          (∫ ω, ∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω ∂μ) -
          (∫ ω, 2 * α * (1 - α) * m (t : ℤ) * ε (t : ℤ) ω ∂μ) +
          ∫ ω, α ^ 2 * (ε (t : ℤ) ω) ^ 2 ∂μ := by
        rw [hstep3]
    _ = (∫ ω, ((1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 +
          2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω)) ∂μ) +
          (∫ ω, ∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω) ∂μ) +
          (∫ ω, ∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω ∂μ) -
          (∫ ω, 2 * α * (1 - α) * m (t : ℤ) * ε (t : ℤ) ω ∂μ) +
          ∫ ω, α ^ 2 * (ε (t : ℤ) ω) ^ 2 ∂μ := by
        rw [hstep2]
    _ = (∫ ω, (1 - α) ^ 2 * (F (t - 1) ω - m (t : ℤ)) ^ 2 ∂μ) +
          (∫ ω, 2 * α * (1 - α) ^ t * (S₁ ω * ε (t : ℤ) ω) ∂μ) +
          (∫ ω, ∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * (ε (j : ℤ) ω * ε (t : ℤ) ω) ∂μ) +
          (∫ ω, ∑ j ∈ Finset.Ico 1 t,
            2 * α ^ 2 * (1 - α) ^ (t - j) * m (j : ℤ) * ε (t : ℤ) ω ∂μ) -
          (∫ ω, 2 * α * (1 - α) * m (t : ℤ) * ε (t : ℤ) ω ∂μ) +
          ∫ ω, α ^ 2 * (ε (t : ℤ) ω) ^ 2 ∂μ := by
        rw [hstep1]
    _ = (1 - α) ^ 2 * ∫ ω, (F (t - 1) ω - m (t : ℤ)) ^ 2 ∂μ +
          2 * α * (1 - α) ^ t * (∫ ω, S₁ ω * ε (t : ℤ) ω ∂μ) +
          2 * α ^ 2 * ∑ k ∈ Finset.range t, (1 - α) ^ k * γ (k : ℤ) -
          α ^ 2 * γ 0 := by
        rw [hi0, hi1, hi2, hi3, hi4, hi5, hrange]
        ring

/-- **Exact finite-horizon MSE recurrence for the $1$-indexed delayed SES estimator.** For $t \ge 1$
and $\beta = 1 - \alpha$,
$$\mathbb{E}\bigl[(\hat{m}_{t + 1} - m_t)^2\bigr] = \beta^2 \mathbb{E}\bigl[(\hat{m}_t -
m_t)^2\bigr] + 2\alpha \beta^t \gamma(t - 1) +
2\alpha^2 \sum_{k = 0}^{t - 1} \beta^k \gamma(k) - \alpha^2 \gamma(0).$$ -/
theorem integral_sesSeqFromOne_sub_trend_sq_succ {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {ε : ℤ → Ω → ℝ}
    {γ : ℤ → ℝ} (hX : TrendStationaryDecomposition X m ε γ μ) (α : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (ProbabilityTheory.sesSeqFromOne α (fun k ↦ X (k : ℤ) ω) (t + 1) -
        m (t : ℤ)) ^ 2 ∂μ =
      (1 - α) ^ 2 *
        ∫ ω, (ProbabilityTheory.sesSeqFromOne α (fun k ↦ X (k : ℤ) ω) t -
          m (t : ℤ)) ^ 2 ∂μ +
      2 * α * (1 - α) ^ t * γ ((t : ℤ) - 1) +
      2 * α ^ 2 * ∑ k ∈ Finset.range t, (1 - α) ^ k * γ (k : ℤ) -
      α ^ 2 * γ 0 := by
  have hS₁ : MemLp (fun ω ↦ X 1 ω) 2 μ := hX.isTrendStationary.memLp 1
  have hrec := integral_sesFilter_sub_trend_sq_succ hX α hS₁ ht
  have hLHS :
      (∫ ω, (ProbabilityTheory.sesSeqFromOne α (fun k ↦ X (k : ℤ) ω) (t + 1) -
        m (t : ℤ)) ^ 2 ∂μ) =
      ∫ ω, (ProbabilityTheory.sesFilter α (X 1 ω)
        (fun j ↦ X ((j + 1 : ℕ) : ℤ) ω) t - m (t : ℤ)) ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [ProbabilityTheory.sesSeqFromOne_succ_eq_sesFilter]
    rfl
  have hprev :
      (∫ ω, (ProbabilityTheory.sesSeqFromOne α (fun k ↦ X (k : ℤ) ω) t -
        m (t : ℤ)) ^ 2 ∂μ) =
      ∫ ω, (ProbabilityTheory.sesFilter α (X 1 ω)
        (fun j ↦ X ((j + 1 : ℕ) : ℤ) ω) (t - 1) - m (t : ℤ)) ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ht
    subst hk
    dsimp only
    rw [Nat.add_sub_cancel, ProbabilityTheory.sesSeqFromOne_succ_eq_sesFilter]
    rfl
  have hcov : ∫ ω, X 1 ω * ε (t : ℤ) ω ∂μ = γ ((t : ℤ) - 1) := by
    have hpt : (fun ω ↦ X 1 ω * ε (t : ℤ) ω) =
        fun ω ↦ m 1 * ε (t : ℤ) ω + ε 1 ω * ε (t : ℤ) ω := by
      ext ω
      rw [hX.1 1 ω]
      ring
    have ha : Integrable (fun ω ↦ m 1 * ε (t : ℤ) ω) μ :=
      ((hX.2.1.memLp (t : ℤ)).integrable one_le_two).const_mul _
    have hb : Integrable (fun ω ↦ ε 1 ω * ε (t : ℤ) ω) μ :=
      (hX.2.1.memLp 1).integrable_mul (hX.2.1.memLp (t : ℤ))
    rw [hpt, integral_add ha hb, integral_const_mul, hX.2.2.1 (t : ℤ), mul_zero, zero_add,
      hX.integral_mul_noise 1 (t : ℤ), show (1 : ℤ) - (t : ℤ) = -((t : ℤ) - 1) by omega,
      hX.gamma_even]
  rw [hLHS, hprev, hrec, hcov]

/-- **Deterministic-start finite-horizon MSE recurrence.** When initialized at a deterministic
constant $S_1 = s_1 \in \mathbb{R}$, the initial cross-covariance term vanishes and the MSE
satisfies
$$\mathbb{E}\bigl[(S_{t + 1} - m_t)^2\bigr] = \beta^2 \mathbb{E}\bigl[(S_t - m_t)^2\bigr] +
2\alpha^2 \sum_{k = 0}^{t - 1} \beta^k \gamma(k) - \alpha^2 \gamma(0).$$ -/
theorem integral_sesFilter_det_sub_trend_sq_succ {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {ε : ℤ → Ω → ℝ}
    {γ : ℤ → ℝ} (hX : TrendStationaryDecomposition X m ε γ μ) (α s₁ : ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (ProbabilityTheory.sesFilter α s₁ (fun j ↦ X ((j + 1 : ℕ) : ℤ) ω) t -
        m (t : ℤ)) ^ 2 ∂μ =
      (1 - α) ^ 2 *
        ∫ ω, (ProbabilityTheory.sesFilter α s₁
          (fun j ↦ X ((j + 1 : ℕ) : ℤ) ω) (t - 1) - m (t : ℤ)) ^ 2 ∂μ +
      2 * α ^ 2 * ∑ k ∈ Finset.range t, (1 - α) ^ k * γ (k : ℤ) -
      α ^ 2 * γ 0 := by
  have hrec := integral_sesFilter_sub_trend_sq_succ hX α (memLp_const s₁) ht
  have hzero : ∫ ω, s₁ * ε (t : ℤ) ω ∂μ = 0 := by
    rw [integral_const_mul, hX.2.2.1 (t : ℤ), mul_zero]
  rw [hzero, mul_zero, add_zero] at hrec
  exact hrec

/-! ### Mean error recurrence, double-sum rearrangement, and lag decay -/

/-- Deterministic mean tracking error $v_t = \hat{m}_t^{(m)} - m_{t - 1}$ for the $1$-indexed
delayed SES estimator applied to the trend sequence $m$. -/
def sesMeanError (α : ℝ) (m : ℕ → ℝ) (t : ℕ) : ℝ :=
  ProbabilityTheory.sesSeqFromOne α m t - m (t - 1)

/-- Definitional equality for `sesMeanError`. -/
lemma sesMeanError_def (α : ℝ) (m : ℕ → ℝ) (t : ℕ) :
    sesMeanError α m t = ProbabilityTheory.sesSeqFromOne α m t - m (t - 1) :=
  rfl

/-- Initial condition $v_1 = 0$ for `sesMeanError` under $m_0 = m_1$. -/
lemma sesMeanError_one (α : ℝ) (m : ℕ → ℝ) (hm0 : m 0 = m 1) :
    sesMeanError α m 1 = 0 := by
  rw [sesMeanError_def, Nat.sub_self, ProbabilityTheory.sesSeqFromOne_one, hm0, sub_self]

/-- One-step recurrence for `sesMeanError` at $t \ge 1$:
$$v_{t + 1} = (1 - \alpha) v_t - (1 - \alpha)(m_t - m_{t - 1}).$$ -/
lemma sesMeanError_succ (α : ℝ) (m : ℕ → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    sesMeanError α m (t + 1) =
      (1 - α) * sesMeanError α m t - (1 - α) * (m t - m (t - 1)) := by
  rw [sesMeanError_def, sesMeanError_def, Nat.add_sub_cancel,
    ProbabilityTheory.sesSeqFromOne_succ_of_pos α m ht]
  ring

/-- Closed-form solution of the mean error recurrence for $t \ge 1$ under $m_0 = m_1$:
$$v_t = -\sum_{h = 1}^{t - 1} (1 - \alpha)^{t - h}(m_h - m_{h - 1}).$$ -/
theorem sesMeanError_eq_sum (α : ℝ) (m : ℕ → ℝ) (hm0 : m 0 = m 1) {t : ℕ} (ht : 1 ≤ t) :
    sesMeanError α m t =
      -∑ h ∈ Finset.Ico 1 t, (1 - α) ^ (t - h) * (m h - m (h - 1)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [zero_add, sesMeanError_one α m hm0]
      simp
    · have ht1 : 1 ≤ t := ht_pos
      rw [sesMeanError_succ α m ht1, ih ht1, Finset.sum_Ico_succ_top ht1]
      have hterm :
          (∑ h ∈ Finset.Ico 1 t, (1 - α) ^ (t + 1 - h) * (m h - m (h - 1))) =
            (1 - α) * ∑ h ∈ Finset.Ico 1 t, (1 - α) ^ (t - h) * (m h - m (h - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h hh ↦ ?_
        have hh_lt : h < t := (Finset.mem_Ico.mp hh).2
        rw [show t + 1 - h = (t - h) + 1 by omega, pow_succ']
        ring
      rw [hterm, Nat.add_sub_cancel_left, pow_one]
      ring

/-- Under `TrendStationaryDecomposition`, the expected tracking error
$\mathbb{E}[\hat{m}_t - m_{t - 1}]$ equals `sesMeanError` applied to the trend $m$. -/
theorem integral_sesSeqFromOne_sub_trend_eq_sesMeanError {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {ε : ℤ → Ω → ℝ}
    {γ : ℤ → ℝ} (hX : TrendStationaryDecomposition X m ε γ μ) (α : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (ProbabilityTheory.sesSeqFromOne α (fun k ↦ X (k : ℤ) ω) t -
        m ((t - 1 : ℕ) : ℤ)) ∂μ =
      sesMeanError α (fun k ↦ m (k : ℤ)) t := by
  have h1 : Integrable (fun ω ↦ (1 - α) ^ (t - 1) * ε 1 ω) μ :=
    ((hX.2.1.memLp 1).integrable one_le_two).const_mul _
  have h2 : Integrable (fun ω ↦
      α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω) μ := by
    have hsum : Integrable (fun ω ↦
        ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω) μ :=
      integrable_finsetSum _ fun j _ ↦
        ((hX.2.1.memLp (j : ℤ)).integrable one_le_two).const_mul _
    exact hsum.const_mul α
  have hnoise_int : Integrable (fun ω ↦ (1 - α) ^ (t - 1) * ε 1 ω +
      α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω) μ :=
    h1.add h2
  have hpt : ∀ ω : Ω,
      ProbabilityTheory.sesSeqFromOne α (fun k ↦ X (k : ℤ) ω) t - m ((t - 1 : ℕ) : ℤ) =
        sesMeanError α (fun k ↦ m (k : ℤ)) t +
          ((1 - α) ^ (t - 1) * ε 1 ω +
            α * ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω) := fun ω ↦ by
    rw [sesSeqFromOne_closed_form α (fun k ↦ X (k : ℤ) ω) ht,
      sesMeanError_def, sesSeqFromOne_closed_form α (fun k ↦ m (k : ℤ)) ht]
    have hsplit :
        (∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * X (j : ℤ) ω) =
          (∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * m (j : ℤ)) +
            ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hX.1 (j : ℤ) ω]
      ring
    have hX1 : X ((1 : ℕ) : ℤ) ω = m ((1 : ℕ) : ℤ) + ε 1 ω := hX.1 1 ω
    rw [hX1, hsplit]
    ring
  have hsum_eq :
      (∫ ω, ∑ j ∈ Finset.Ico 1 t, (1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω ∂μ) =
        ∑ j ∈ Finset.Ico 1 t, ∫ ω, (1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω ∂μ :=
    integral_finsetSum _ fun j _ ↦
      ((hX.2.1.memLp (j : ℤ)).integrable one_le_two).const_mul _
  rw [integral_congr_ae (ae_of_all _ hpt),
    integral_add (integrable_const _) hnoise_int,
    integral_const, probReal_univ, one_smul, integral_add h1 h2,
    integral_const_mul, hX.2.2.1 1, mul_zero, zero_add, integral_const_mul, hsum_eq]
  have hsum_zero :
      (∑ j ∈ Finset.Ico 1 t, ∫ ω, (1 - α) ^ (t - 1 - j) * ε (j : ℤ) ω ∂μ) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, hX.2.2.1 (j : ℤ), mul_zero]
  rw [hsum_zero, mul_zero, add_zero]

/-- Double-sum geometric rearrangement identity for autocovariance weights:
$$2\alpha^2 \sum_{k = 0}^{t - 2} \gamma(k) \sum_{i = 0}^{t - 2 - k} \beta^{2i + k} =
\frac{2\alpha}{2 - \alpha} \left[ \sum_{k = 0}^{t - 2} \gamma(k)\beta^k -
\beta^{2t - 2} \sum_{k = 0}^{t - 2} \gamma(k)\beta^{-k} \right].$$ -/
theorem double_sum_geom_eq_sub (γ : ℤ → ℝ) {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (hα2 : α ≠ 2) (t : ℕ) :
    2 * α ^ 2 *
        ∑ k ∈ Finset.range (t - 1),
          γ (k : ℤ) * ∑ i ∈ Finset.range (t - 1 - k), (1 - α) ^ (2 * i + k) =
      2 * α / (2 - α) *
        ((∑ k ∈ Finset.range (t - 1), γ (k : ℤ) * (1 - α) ^ k) -
          (1 - α) ^ (2 * t - 2) *
            ∑ k ∈ Finset.range (t - 1), γ (k : ℤ) * (1 - α) ^ (-(k : ℤ))) := by
  rcases le_or_gt t 1 with ht1 | ht2
  · have ht0 : t - 1 = 0 := by omega
    simp [ht0]
  · have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
    have h2α : 2 - α ≠ 0 := sub_ne_zero.mpr hα2.symm
    have hr2_ne : (1 - α) ^ 2 ≠ 1 := by
      intro h
      have hfac : α * (2 - α) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with rfl | h2
      · exact hα0 rfl
      · exact h2α h2
    have hden_ne : (1 - α) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hr2_ne
    have hinner : ∀ k ∈ Finset.range (t - 1),
        2 * α ^ 2 * (γ (k : ℤ) * ∑ i ∈ Finset.range (t - 1 - k), (1 - α) ^ (2 * i + k)) =
          2 * α / (2 - α) * (γ (k : ℤ) * (1 - α) ^ k -
            (1 - α) ^ (2 * t - 2) * (γ (k : ℤ) * (1 - α) ^ (-(k : ℤ)))) := by
      intro k hk
      have hk_lt : k < t - 1 := Finset.mem_range.mp hk
      have hpow_split : (fun i : ℕ ↦ (1 - α) ^ (2 * i + k)) =
          fun i : ℕ ↦ (1 - α) ^ k * ((1 - α) ^ 2) ^ i := by
        ext i
        rw [add_comm, pow_add, pow_mul]
      rw [hpow_split, ← Finset.mul_sum, geom_sum_eq hr2_ne, ← pow_mul]
      have hzpow : (1 - α) ^ (2 * t - 2) * (1 - α) ^ (-(k : ℤ)) =
          (1 - α) ^ (k + 2 * (t - 1 - k)) := by
        rw [zpow_neg, zpow_natCast]
        have hexp : 2 * t - 2 = (k + 2 * (t - 1 - k)) + k := by omega
        rw [hexp, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero k h1α), mul_one]
      have halg :
          2 * α ^ 2 * (γ (k : ℤ) *
            ((1 - α) ^ k * (((1 - α) ^ (2 * (t - 1 - k)) - 1) / ((1 - α) ^ 2 - 1)))) =
          2 * α / (2 - α) * (γ (k : ℤ) * (1 - α) ^ k -
            γ (k : ℤ) * (1 - α) ^ (k + 2 * (t - 1 - k))) := by
        rw [pow_add]
        field_simp [hα0, h2α, hden_ne]
        ring
      rw [halg, ← hzpow]
      ring
    rw [Finset.mul_sum, Finset.sum_congr rfl hinner, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Cauchy–Schwarz geometric lag-decay estimate: for any `TrendStationaryDecomposition` on a
finite measure space and $0 < \alpha < 1$,
$$\lim_{t \to \infty} (1 - \alpha)^{2t - 2} \sum_{k = 0}^{t - 2} \gamma(k)(1 - \alpha)^{-k} = 0.$$
-/
theorem tendsto_pow_mul_sum_lag_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : ℤ → Ω → ℝ} {m : ℤ → ℝ} {ε : ℤ → Ω → ℝ} {γ : ℤ → ℝ}
    (hX : TrendStationaryDecomposition X m ε γ μ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto
      (fun t : ℕ ↦
        (1 - α) ^ (2 * t - 2) *
          ∑ k ∈ Finset.range (t - 1), γ (k : ℤ) * (1 - α) ^ (-(k : ℤ)))
      atTop (𝓝 0) := by
  have h1α0 : 0 ≤ 1 - α := by linarith
  have h1α1 : 1 - α < 1 := by linarith
  have h1α_ne : 1 - α ≠ 0 := by linarith
  have hγ0 : 0 ≤ γ 0 := by
    rw [(hX.gamma_eq_autocovariance 0).1]
    exact ProbabilityTheory.autocovariance_zero_nonneg ε μ
  let B : ℕ → ℝ := fun t ↦ γ 0 * ((1 - α) ^ t * (1 / α))
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one h1α0 h1α1
    simpa [B] using (hpow.mul_const (1 / α)).const_mul (γ 0)
  have habs_le : ∀ᶠ t : ℕ in atTop,
      |(1 - α) ^ (2 * t - 2) *
        ∑ k ∈ Finset.range (t - 1), γ (k : ℤ) * (1 - α) ^ (-(k : ℤ))| ≤ B t := by
    filter_upwards [eventually_ge_atTop 2] with t ht2
    have hrew :
        (1 - α) ^ (2 * t - 2) *
          (∑ k ∈ Finset.range (t - 1), γ (k : ℤ) * (1 - α) ^ (-(k : ℤ))) =
        (1 - α) ^ t *
          ∑ j ∈ Finset.range (t - 1), γ ((t - 2 - j : ℕ) : ℤ) * (1 - α) ^ j := by
      have href :
          (∑ j ∈ Finset.range (t - 1),
            (1 - α) ^ t * (γ ((t - 2 - j : ℕ) : ℤ) * (1 - α) ^ j)) =
          ∑ k ∈ Finset.range (t - 1),
            (1 - α) ^ t * (γ (k : ℤ) * (1 - α) ^ (t - 2 - k)) := by
        rw [← Finset.sum_range_reflect
          (fun k ↦ (1 - α) ^ t * (γ (k : ℤ) * (1 - α) ^ (t - 2 - k))) (t - 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < t - 1 := Finset.mem_range.mp hj
        rw [show t - 1 - 1 - j = t - 2 - j by omega, show t - 2 - (t - 2 - j) = j by omega]
      rw [Finset.mul_sum, Finset.mul_sum, href]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < t - 1 := Finset.mem_range.mp hk
      have hzpow : (1 - α) ^ (2 * t - 2) * (1 - α) ^ (-(k : ℤ)) =
          (1 - α) ^ t * (1 - α) ^ (t - 2 - k) := by
        rw [zpow_neg, zpow_natCast]
        have hexp : 2 * t - 2 = (t + (t - 2 - k)) + k := by omega
        rw [hexp, pow_add, pow_add, mul_assoc ((1 - α) ^ t * (1 - α) ^ (t - 2 - k)),
          mul_inv_cancel₀ (pow_ne_zero k h1α_ne), mul_one]
      calc (1 - α) ^ (2 * t - 2) * (γ (k : ℤ) * (1 - α) ^ (-(k : ℤ)))
          = γ (k : ℤ) * ((1 - α) ^ (2 * t - 2) * (1 - α) ^ (-(k : ℤ))) := by ring
        _ = γ (k : ℤ) * ((1 - α) ^ t * (1 - α) ^ (t - 2 - k)) := by rw [hzpow]
        _ = (1 - α) ^ t * (γ (k : ℤ) * (1 - α) ^ (t - 2 - k)) := by ring
    have hsum_le :
        |∑ j ∈ Finset.range (t - 1), γ ((t - 2 - j : ℕ) : ℤ) * (1 - α) ^ j| ≤
          γ 0 * (1 / α) := by
      have hterm : ∀ j ∈ Finset.range (t - 1),
          |γ ((t - 2 - j : ℕ) : ℤ) * (1 - α) ^ j| ≤ γ 0 * (1 - α) ^ j := fun j _ ↦ by
        rw [abs_mul, abs_pow, abs_of_nonneg h1α0]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h1α0 j)
        rw [(hX.gamma_eq_autocovariance ((t - 2 - j : ℕ) : ℤ)).1,
          (hX.gamma_eq_autocovariance 0).1]
        exact hX.2.1.abs_autocovariance_le _
      have hgeom : ∑ j ∈ Finset.range (t - 1), (1 - α) ^ j ≤ 1 / α := by
        rw [geom_sum_eq h1α1.ne]
        have hrew_div : ((1 - α) ^ (t - 1) - 1) / (1 - α - 1) =
            (1 - (1 - α) ^ (t - 1)) / α := by
          field_simp [hα0.ne']
          ring
        rw [hrew_div]
        exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg h1α0 _)) hα0.le
      calc |∑ j ∈ Finset.range (t - 1), γ ((t - 2 - j : ℕ) : ℤ) * (1 - α) ^ j|
          ≤ ∑ j ∈ Finset.range (t - 1), |γ ((t - 2 - j : ℕ) : ℤ) * (1 - α) ^ j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (t - 1), γ 0 * (1 - α) ^ j := Finset.sum_le_sum hterm
        _ = γ 0 * ∑ j ∈ Finset.range (t - 1), (1 - α) ^ j := (Finset.mul_sum _ _ _).symm
        _ ≤ γ 0 * (1 / α) := mul_le_mul_of_nonneg_left hgeom hγ0
    rw [hrew, abs_mul, abs_pow, abs_of_nonneg h1α0]
    calc (1 - α) ^ t *
          |∑ j ∈ Finset.range (t - 1), γ ((t - 2 - j : ℕ) : ℤ) * (1 - α) ^ j|
        ≤ (1 - α) ^ t * (γ 0 * (1 / α)) :=
          mul_le_mul_of_nonneg_left hsum_le (pow_nonneg h1α0 t)
      _ = B t := by dsimp only [B]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hB_lim.neg) hB_lim ?_ ?_
  · filter_upwards [habs_le] with t ht
    exact (abs_le.mp ht).1
  · filter_upwards [habs_le] with t ht
    exact (abs_le.mp ht).2

end FilterAndMSERecurrence

/-! ### Main mean-square trend tracking theorem and learning-rate asymptotics -/

section MainTheoremAndAsymptotics

/-- Asymptotic mean-square tracking upper bound
$$B(\gamma, \alpha, K) := \frac{\alpha}{2 - \alpha} \gamma(0) +
\frac{2\alpha}{2 - \alpha} \sum_{k = 0}^{\infty} \gamma(k + 1)(1 - \alpha)^{k + 1} +
\frac{(1 - \alpha)^2}{\alpha^2} K^2.$$ -/
noncomputable def sesUpperBound (γ : ℤ → ℝ) (α K : ℝ) : ℝ :=
  α / (2 - α) * γ 0 +
    2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1) +
    (1 - α) ^ 2 / α ^ 2 * K ^ 2

/-- Definitional equality for `sesUpperBound`. -/
lemma sesUpperBound_def (γ : ℤ → ℝ) (α K : ℝ) :
    sesUpperBound γ α K =
      α / (2 - α) * γ 0 +
        2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1) +
        (1 - α) ^ 2 / α ^ 2 * K ^ 2 :=
  rfl

/-- **Main asymptotic mean-square trend tracking bound (nonnegative Lipschitz constant).**
For a `TrendStationaryDecomposition` $X_t = m_t + \varepsilon_t$ on a probability space with
$|m_{t + 1} - m_t| \le K$ ($K \ge 0$) for all $t \ge 1$ and smoothing parameter $0 < \alpha < 1$,
$$\limsup_{t \to \infty} \mathbb{E}\bigl[(\hat{m}_{t + 1} - m_t)^2\bigr] \le
\mathrm{sesUpperBound}(\gamma, \alpha, K).$$ -/
theorem ses_trend_tracking_limsup_le_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {m : ℤ → ℝ}
    {ε : ℤ → Ω → ℝ} {γ : ℤ → ℝ} (hX : TrendStationaryDecomposition X m ε γ μ)
    {K : ℝ} (hm : IsLipschitzTrendNonneg (fun t : ℕ ↦ m (t : ℤ)) K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω, (ProbabilityTheory.sesSeqFromOne α (fun k ↦ X (k : ℤ) ω) (t + 1) -
          m (t : ℤ)) ^ 2 ∂μ)
      atTop ≤ sesUpperBound γ α K := by
  have hbound := hX.isTrendStationary.limsup_sesSeqFromOne_sub_sq_le hα0 hα1 hm.1 hm.2
  have hcov : ProbabilityTheory.autocovariance (fun t ω ↦ X t ω - m t) μ = γ := by
    ext h
    exact (hX.gamma_eq_autocovariance h).2
  rw [hcov, ProbabilityTheory.sesAsymptoticVariance_def] at hbound
  simpa only [sesUpperBound_def] using hbound

/-- **Main asymptotic mean-square trend tracking theorem.**
For a `TrendStationaryDecomposition` $X_t = m_t + \varepsilon_t$ on a probability space with
strictly positive Lipschitz constant $K > 0$ ($|m_{t + 1} - m_t| \le K$ for all $t \ge 1$) and
smoothing parameter $0 < \alpha < 1$,
$$\limsup_{t \to \infty} \mathbb{E}\bigl[(\hat{m}_{t + 1} - m_t)^2\bigr] \le
\frac{\alpha}{2 - \alpha} \gamma(0) +
\frac{2\alpha}{2 - \alpha} \sum_{k = 0}^{\infty} \gamma(k + 1)(1 - \alpha)^{k + 1} +
\frac{(1 - \alpha)^2}{\alpha^2} K^2.$$ -/
theorem ses_trend_tracking_limsup_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {m : ℤ → ℝ}
    {ε : ℤ → Ω → ℝ} {γ : ℤ → ℝ} (hX : TrendStationaryDecomposition X m ε γ μ)
    {K : ℝ} (hm : IsLipschitzTrend (fun t : ℕ ↦ m (t : ℤ)) K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Filter.limsup
      (fun t : ℕ ↦
        ∫ ω, (ProbabilityTheory.sesSeqFromOne α (fun k ↦ X (k : ℤ) ω) (t + 1) -
          m (t : ℤ)) ^ 2 ∂μ)
      atTop ≤ sesUpperBound γ α K :=
  ses_trend_tracking_limsup_le_of_nonneg hX hm.to_nonneg hα0 hα1

/-- **Eventual $\delta$-tight mean-square tracking bound.** Under the hypotheses of
`ses_trend_tracking_limsup_le_of_nonneg`, for every $\delta > 0$, eventually as $t \to \infty$,
$$\mathbb{E}\bigl[(\hat{m}_{t + 1} - m_t)^2\bigr] < \mathrm{sesUpperBound}(\gamma, \alpha, K) +
\delta.$$ -/
theorem ses_trend_tracking_eventually_lt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℤ → Ω → ℝ} {m : ℤ → ℝ}
    {ε : ℤ → Ω → ℝ} {γ : ℤ → ℝ} (hX : TrendStationaryDecomposition X m ε γ μ)
    {K : ℝ} (hm : IsLipschitzTrendNonneg (fun t : ℕ ↦ m (t : ℤ)) K)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℕ in atTop,
      ∫ ω, (ProbabilityTheory.sesSeqFromOne α (fun k ↦ X (k : ℤ) ω) (t + 1) -
        m (t : ℤ)) ^ 2 ∂μ < sesUpperBound γ α K + δ := by
  have hshift := hX.isTrendStationary.shift 1
  have hS₀ : MemLp (fun ω ↦ X 1 ω) 2 μ := hX.isTrendStationary.memLp 1
  have hK' : ∀ t : ℕ, |m ((t + 1 : ℕ) + 1 : ℤ) - m ((t + 1 : ℕ) : ℤ)| ≤ K := fun t ↦ by
    simpa [add_assoc] using hm.2 (t + 1) (by omega)
  have hev := hshift.eventually_sesFilter_sub_sq_lt hS₀ hα0 hα1 hm.1 hK' hδ
  have hcov : ProbabilityTheory.autocovariance (fun t ω ↦ X (t + 1) ω - m (t + 1)) μ = γ := by
    ext h
    rw [ProbabilityTheory.autocovariance_apply,
      hX.isTrendStationary.isWeaklyStationary.cov_eq (h + 1) (0 + 1),
      show h + 1 - (0 + 1) = h by omega]
    simpa [ProbabilityTheory.autocovariance_apply] using (hX.gamma_eq_autocovariance h).2
  rw [hcov, ProbabilityTheory.sesAsymptoticVariance_def, ← sesUpperBound_def] at hev
  rw [eventually_atTop] at hev ⊢
  obtain ⟨N, hN⟩ := hev
  refine ⟨N + 1, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ t by omega)
  have hkN : N ≤ k := by omega
  simpa [ProbabilityTheory.sesSeqFromOne_succ_eq_sesFilter, add_assoc] using hN k hkN

/-- Three-component decomposition of `sesUpperBound` into observation variance, lag correlation
structure, and trend dynamics. -/
theorem sesUpperBound_decomp (γ : ℤ → ℝ) (α K : ℝ) :
    sesUpperBound γ α K =
      (α / (2 - α) * γ 0) +
        (2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1)) +
        ((1 - α) ^ 2 / α ^ 2 * K ^ 2) :=
  rfl

/-- As the smoothing parameter $\alpha \to 0^+$, the combined noise variance and correlation
contribution in `sesUpperBound` converges to $0$ whenever $\sum_{k = 0}^{\infty} |\gamma(k + 1)| <
\infty$. -/
theorem tendsto_sesUpperBound_noise_zero {γ : ℤ → ℝ}
    (hγ : Summable (fun k : ℕ ↦ |γ (k + 1 : ℤ)|)) :
    Tendsto
      (fun α : ℝ ↦
        α / (2 - α) * γ 0 +
          2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hvar : Tendsto (fun α : ℝ ↦ α / (2 - α) * γ 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ α / (2 - α) * γ 0) 0 := by
      refine ContinuousAt.mul ?_ continuousAt_const
      exact continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  let S : ℝ := ∑' k : ℕ, |γ (k + 1 : ℤ)|
  have hB : Tendsto (fun α : ℝ ↦ (2 * α / (2 - α)) * S) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ (2 * α / (2 - α)) * S) 0 := by
      refine ContinuousAt.mul ?_ continuousAt_const
      exact (continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (by norm_num)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
    rw [← Set.Ioi_inter_Iio]
    exact Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos))
  have hle : ∀ᶠ α : ℝ in 𝓝[>] (0 : ℝ),
      |2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1)| ≤
        (2 * α / (2 - α)) * S := by
    filter_upwards [hIoo] with α hα
    have hα0 : 0 < α := hα.1
    have hα1 : α < 1 := hα.2
    have h1α0 : 0 ≤ 1 - α := by linarith
    have h1α1 : 1 - α ≤ 1 := by linarith
    have hnorm_le : ∀ k : ℕ, ‖γ (k + 1 : ℤ) * (1 - α) ^ (k + 1)‖ ≤ |γ (k + 1 : ℤ)| :=
      fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h1α0]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h1α0 h1α1)
    have hsum_norm : Summable (fun k : ℕ ↦ ‖γ (k + 1 : ℤ) * (1 - α) ^ (k + 1)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hγ
    have htsum_le : |∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1)| ≤ S := by
      rw [← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hnorm_le hγ)
    have hpref : 0 ≤ 2 * α / (2 - α) := div_nonneg (by linarith) (by linarith)
    rw [abs_mul, abs_of_nonneg hpref]
    exact mul_le_mul_of_nonneg_left htsum_le hpref
  have hcorr :
      Tendsto (fun α : ℝ ↦ 2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hB.neg) hB ?_ ?_
    · filter_upwards [hle] with α hα
      exact (abs_le.mp hα).1
    · filter_upwards [hle] with α hα
      exact (abs_le.mp hα).2
  simpa using hvar.add hcorr

/-- When the Lipschitz trend constant satisfies $K > 0$, the trend-tracking bias penalty
$\frac{(1 - \alpha)^2}{\alpha^2} K^2$ diverges to $+\infty$ as $\alpha \to 0^+$. -/
theorem tendsto_sesUpperBound_trend_atTop {K : ℝ} (hK : 0 < K) :
    Tendsto (fun α : ℝ ↦ (1 - α) ^ 2 / α ^ 2 * K ^ 2) (𝓝[>] (0 : ℝ)) atTop := by
  have heq : (fun α : ℝ ↦ (1 - α) ^ 2 / α ^ 2 * K ^ 2) =
      fun α : ℝ ↦ ((1 - α) ^ 2 * K ^ 2) * (α ^ 2)⁻¹ := by
    ext α
    ring
  rw [heq]
  have hnum : Tendsto (fun α : ℝ ↦ (1 - α) ^ 2 * K ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (K ^ 2)) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ (1 - α) ^ 2 * K ^ 2) 0 :=
      ((continuousAt_const.sub continuousAt_id).pow 2).mul continuousAt_const
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hsq_pos : Tendsto (fun α : ℝ ↦ α ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun α : ℝ ↦ α ^ 2) 0 := (continuous_pow 2).continuousAt
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
    · filter_upwards [self_mem_nhdsWithin] with α hα
      exact sq_pos_of_pos hα
  have hinv : Tendsto (fun α : ℝ ↦ (α ^ 2)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsq_pos
  exact hnum.pos_mul_atTop (sq_pos_of_pos hK) hinv

end MainTheoremAndAsymptotics

/-! ### Counterexamples to Section 5 transient-term discrepancies -/

section Section5Counterexamples

private lemma rademacher_trendStationaryDecomposition :
    TrendStationaryDecomposition
      ProbabilityTheory.rademacherCoordProcess
      (fun _ : ℤ ↦ (0 : ℝ))
      ProbabilityTheory.rademacherCoordProcess
      (fun h : ℤ ↦ if h = 0 then (1 : ℝ) else 0)
      (Measure.infinitePi (Function.const ℤ ProbabilityTheory.fairCoinMeasure)) := by
  have hwn := ProbabilityTheory.isWhiteNoise_rademacherCoordProcess
  refine ⟨fun t ω ↦ (zero_add _).symm, hwn.isWeaklyStationary, hwn.integral_eq_zero,
    fun t s ↦ ?_⟩
  by_cases hts : t = s
  · subst hts
    dsimp only
    rw [sub_self, ite_eq_left rfl,
      ProbabilityTheory.covariance_self (hwn.memLp t).aemeasurable, hwn.variance_eq t]
  · have hne : t - s ≠ 0 := sub_ne_zero.mpr hts
    dsimp only
    rw [ite_eq_right hne, hwn.cov_eq_zero hts]

/-- **Counterexample witnessing the omitted initial-covariance term in the MSE recurrence.**
On the two-sided Rademacher white-noise process ($\gamma(0) = 1$, $\gamma(h) = 0$ for $h \ne 0$)
with zero trend $m \equiv 0$ and smoothing parameter $\alpha = 1/2$, at time $t = 1$ the exact
mean-square error $\mathbb{E}[(\hat{m}_2 - m_1)^2]$ equals $1$, whereas the recurrence formula
omitting $2\alpha(1 - \alpha)^t \gamma(t - 1)$ evaluates to $1/2$. -/
theorem errata_recursive_missing_initial_cov_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (X : ℤ → Ω → ℝ) (m : ℤ → ℝ) (ε : ℤ → Ω → ℝ) (γ : ℤ → ℝ),
      @IsProbabilityMeasure Ω mΩ μ ∧
      TrendStationaryDecomposition X m ε γ μ ∧
      γ 0 = 1 ∧
      (∫ ω, (ProbabilityTheory.sesSeqFromOne (1 / 2)
          (fun k ↦ X (k : ℤ) ω) 2 - m 1) ^ 2 ∂μ = 1) ∧
      ((1 / 2 : ℝ) ^ 2 *
          ∫ ω, (ProbabilityTheory.sesSeqFromOne (1 / 2)
            (fun k ↦ X (k : ℤ) ω) 1 - m 1) ^ 2 ∂μ +
        2 * (1 / 2 : ℝ) ^ 2 * γ 0 - (1 / 2 : ℝ) ^ 2 * γ 0 = 1 / 2) ∧
      (∫ ω, (ProbabilityTheory.sesSeqFromOne (1 / 2)
          (fun k ↦ X (k : ℤ) ω) 2 - m 1) ^ 2 ∂μ ≠
        (1 / 2 : ℝ) ^ 2 *
          ∫ ω, (ProbabilityTheory.sesSeqFromOne (1 / 2)
            (fun k ↦ X (k : ℤ) ω) 1 - m 1) ^ 2 ∂μ +
        2 * (1 / 2 : ℝ) ^ 2 * γ 0 - (1 / 2 : ℝ) ^ 2 * γ 0) := by
  let μ : Measure (ℤ → Bool) :=
    Measure.infinitePi (Function.const ℤ ProbabilityTheory.fairCoinMeasure)
  let X : ℤ → (ℤ → Bool) → ℝ := ProbabilityTheory.rademacherCoordProcess
  let m : ℤ → ℝ := fun _ ↦ 0
  let γ : ℤ → ℝ := fun h ↦ if h = 0 then (1 : ℝ) else 0
  have hts : TrendStationaryDecomposition X m X γ μ := rademacher_trendStationaryDecomposition
  have hsq1 : ∫ ω, (X 1 ω) ^ 2 ∂μ = 1 :=
    ProbabilityTheory.isWhiteNoise_rademacherCoordProcess.integral_sq_eq 1
  have h2_eq :
      (∫ ω, (ProbabilityTheory.sesSeqFromOne (1 / 2)
          (fun k ↦ X (k : ℤ) ω) 2 - m 1) ^ 2 ∂μ) = 1 := by
    have hfun :
        (fun ω ↦ (ProbabilityTheory.sesSeqFromOne (1 / 2)
          (fun k ↦ X (k : ℤ) ω) 2 - m 1) ^ 2) =
        fun ω ↦ (X 1 ω) ^ 2 := by
      ext ω
      rw [ProbabilityTheory.sesSeqFromOne_succ_of_pos (1 / 2) (fun k ↦ X (k : ℤ) ω) le_rfl,
        ProbabilityTheory.sesSeqFromOne_one]
      simp only [Nat.cast_one]
      dsimp only [X, m]
      ring
    rw [hfun, hsq1]
  have h1_eq :
      (∫ ω, (ProbabilityTheory.sesSeqFromOne (1 / 2)
          (fun k ↦ X (k : ℤ) ω) 1 - m 1) ^ 2 ∂μ) = 1 := by
    have hfun :
        (fun ω ↦ (ProbabilityTheory.sesSeqFromOne (1 / 2)
          (fun k ↦ X (k : ℤ) ω) 1 - m 1) ^ 2) =
        fun ω ↦ (X 1 ω) ^ 2 := by
      ext ω
      rw [ProbabilityTheory.sesSeqFromOne_one]
      simp only [Nat.cast_one]
      dsimp only [X, m]
      ring
    rw [hfun, hsq1]
  have hrhs :
      (1 / 2 : ℝ) ^ 2 *
          ∫ ω, (ProbabilityTheory.sesSeqFromOne (1 / 2)
            (fun k ↦ X (k : ℤ) ω) 1 - m 1) ^ 2 ∂μ +
        2 * (1 / 2 : ℝ) ^ 2 * γ 0 - (1 / 2 : ℝ) ^ 2 * γ 0 = 1 / 2 := by
    rw [h1_eq]
    dsimp only [γ]
    norm_num
  refine ⟨ℤ → Bool, inferInstance, μ, X, m, X, γ, inferInstance, hts, rfl, h2_eq, hrhs, ?_⟩
  rw [h2_eq, hrhs]
  norm_num

/-- **Counterexample witnessing the initial MSE $D_1 = \gamma(0) \ne 0$ and the off-by-one upper
summation index at $t = 1$ in the unrolled closed-form MSE formula.**
On the two-sided Rademacher white-noise process ($\gamma(0) = 1$) with zero trend $m \equiv 0$ and
$\alpha = 1/2$, the initial mean-square error is $D_1 = \mathbb{E}[(\hat{m}_1 - m_0)^2] = 1 \ne 0$,
whereas evaluating the unrolled closed-form expression with upper summation index $i < t$ at $t = 1$
yields $-1/4 < 0$ (differing from both $1$ and $0$). -/
theorem errata_initial_mse_and_closed_form_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (X : ℤ → Ω → ℝ) (m : ℤ → ℝ) (ε : ℤ → Ω → ℝ) (γ : ℤ → ℝ),
      @IsProbabilityMeasure Ω mΩ μ ∧
      TrendStationaryDecomposition X m ε γ μ ∧
      m 0 = 0 ∧
      m 1 = 0 ∧
      (∫ ω, (ProbabilityTheory.sesSeqFromOne (1 / 2)
          (fun k ↦ X (k : ℤ) ω) 1 - m 0) ^ 2 ∂μ = 1) ∧
      (∫ ω, (ProbabilityTheory.sesSeqFromOne (1 / 2)
          (fun k ↦ X (k : ℤ) ω) 1 - m 0) ^ 2 ∂μ ≠ 0) ∧
      let unrolledFormula : ℝ :=
        (1 / 2 : ℝ) ^ (2 * 1) *
            (∑ h ∈ Finset.Ico (1 : ℕ) 1,
              (1 / 2 : ℝ) ^ (-(h : ℤ)) * (m (h : ℤ) - m ((h - 1 : ℕ) : ℤ))) ^ 2 +
          2 * (1 / 2 : ℝ) ^ 2 *
            ∑ k ∈ Finset.range (1 - 1),
              γ (k : ℤ) * ∑ i ∈ Finset.range (1 - 1 - k), (1 / 2 : ℝ) ^ (2 * i + k) -
          (1 / 2 : ℝ) ^ 2 * γ 0 * ∑ i ∈ Finset.range 1, (1 / 2 : ℝ) ^ (2 * i)
      unrolledFormula = -1 / 4 ∧ unrolledFormula < 0 ∧
        unrolledFormula ≠ 1 ∧ unrolledFormula ≠ 0 := by
  let μ : Measure (ℤ → Bool) :=
    Measure.infinitePi (Function.const ℤ ProbabilityTheory.fairCoinMeasure)
  let X : ℤ → (ℤ → Bool) → ℝ := ProbabilityTheory.rademacherCoordProcess
  let m : ℤ → ℝ := fun _ ↦ 0
  let γ : ℤ → ℝ := fun h ↦ if h = 0 then (1 : ℝ) else 0
  have hts : TrendStationaryDecomposition X m X γ μ := rademacher_trendStationaryDecomposition
  have hd1 :
      (∫ ω, (ProbabilityTheory.sesSeqFromOne (1 / 2)
          (fun k ↦ X (k : ℤ) ω) 1 - m 0) ^ 2 ∂μ) = 1 := by
    have hfun :
        (fun ω ↦ (ProbabilityTheory.sesSeqFromOne (1 / 2)
          (fun k ↦ X (k : ℤ) ω) 1 - m 0) ^ 2) =
        fun ω ↦ (X 1 ω) ^ 2 := by
      ext ω
      rw [ProbabilityTheory.sesSeqFromOne_one]
      simp only [Nat.cast_one]
      dsimp only [X, m]
      ring
    rw [hfun, ProbabilityTheory.isWhiteNoise_rademacherCoordProcess.integral_sq_eq 1]
  refine ⟨ℤ → Bool, inferInstance, μ, X, m, X, γ, inferInstance, hts, rfl, rfl, hd1,
    by rw [hd1]; norm_num, ?_⟩
  dsimp only
  simp only [Finset.Ico_self, Finset.sum_empty, Nat.sub_self, Finset.range_zero,
    Finset.range_one, Finset.sum_singleton, mul_zero, add_zero]
  dsimp only [γ]
  norm_num

/-- **Counterexample showing that the small-$\alpha$ noise limit requires lag-decay hypotheses.**
On the nontrivial probability space $(\mathbb{Z} \to \mathrm{Bool}, \mu_{\mathrm{fair}})$ with
time-invariant Rademacher noise $\varepsilon_t(\omega) = \varepsilon_0(\omega)$ ($\gamma(h) \equiv
1$) and linear trend $m_t = t$ ($K = 1 > 0$), both `TrendStationaryDecomposition` and
`IsLipschitzTrend` hold, yet for every $\alpha \in (0, 1)$ the combined variance and lag-correlation
contribution in `sesUpperBound` equals $1$, so its limit as $\alpha \to 0^+$ is $1 \ne 0$ (and the
correlation series term alone converges to $1 \ne 0$). -/
theorem errata_small_alpha_noise_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (X : ℤ → Ω → ℝ) (m : ℤ → ℝ) (ε : ℤ → Ω → ℝ) (γ : ℤ → ℝ) (K : ℝ),
      Nontrivial Ω ∧
      @IsProbabilityMeasure Ω mΩ μ ∧
      TrendStationaryDecomposition X m ε γ μ ∧
      IsLipschitzTrend (fun t : ℕ ↦ m (t : ℤ)) K ∧
      (∀ α ∈ Set.Ioo (0 : ℝ) 1,
        α / (2 - α) * γ 0 +
          2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1) = 1) ∧
      Tendsto
        (fun α : ℝ ↦
          α / (2 - α) * γ 0 +
            2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto
        (fun α : ℝ ↦
          2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      ¬ Tendsto
        (fun α : ℝ ↦
          α / (2 - α) * γ 0 +
            2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ : Measure (ℤ → Bool) :=
    Measure.infinitePi (Function.const ℤ ProbabilityTheory.fairCoinMeasure)
  let ε : ℤ → (ℤ → Bool) → ℝ := fun _ ω ↦ ProbabilityTheory.rademacherCoordProcess 0 ω
  let m : ℤ → ℝ := fun t ↦ (t : ℝ)
  let X : ℤ → (ℤ → Bool) → ℝ := fun t ω ↦ m t + ε t ω
  let γ : ℤ → ℝ := fun _ ↦ 1
  have hwn := ProbabilityTheory.isWhiteNoise_rademacherCoordProcess
  have hstat : ProbabilityTheory.IsWeaklyStationary ε μ := by
    rw [ProbabilityTheory.isWeaklyStationary_iff]
    refine ⟨fun _ ↦ hwn.memLp 0, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hcov : ∀ t s : ℤ, cov[ε t, ε s; μ] = γ (t - s) := fun t s ↦ by
    dsimp only [ε, γ]
    rw [ProbabilityTheory.covariance_self (hwn.memLp 0).aemeasurable, hwn.variance_eq 0]
  have hts : TrendStationaryDecomposition X m ε γ μ :=
    ⟨fun _ _ ↦ rfl, hstat, fun _ ↦ hwn.integral_eq_zero 0, hcov⟩
  have hlip : IsLipschitzTrend (fun t : ℕ ↦ m (t : ℤ)) 1 := by
    refine ⟨one_pos, fun t _ ↦ ?_⟩
    dsimp only [m]
    push_cast
    norm_num
  have hconst_val : ∀ α ∈ Set.Ioo (0 : ℝ) 1,
      α / (2 - α) * γ 0 +
        2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1) = 1 := by
    intro α hα
    have hα0 : α ≠ 0 := hα.1.ne'
    have h2α : 2 - α ≠ 0 := by linarith [hα.2]
    have hnorm : ‖1 - α‖ < 1 := by
      rw [Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hα.1, hα.2]
    have htsum : (∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1)) = (1 - α) / α := by
      have hterm : (fun k : ℕ ↦ γ (k + 1 : ℤ) * (1 - α) ^ (k + 1)) =
          fun k : ℕ ↦ (1 - α) * (1 - α) ^ k := by
        ext k
        dsimp only [γ]
        rw [one_mul, pow_succ']
      rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hnorm]
      have h1sub : 1 - (1 - α) = α := by ring
      rw [h1sub, div_eq_mul_inv]
    dsimp only [γ]
    rw [htsum]
    field_simp [hα0, h2α]
    ring
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
    rw [← Set.Ioi_inter_Iio]
    exact Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos))
  have hlim1 :
      Tendsto
        (fun α : ℝ ↦
          α / (2 - α) * γ 0 +
            2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hIoo] with α hα
    exact (hconst_val α hα).symm
  have hvar : Tendsto (fun α : ℝ ↦ α / (2 - α) * γ 0) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun α : ℝ ↦ α / (2 - α) * γ 0) 0 :=
      (continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)).mul
        continuousAt_const
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hlim2 :
      Tendsto
        (fun α : ℝ ↦
          2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hsub :
        (fun α : ℝ ↦ 2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1)) =
        fun α : ℝ ↦
          (α / (2 - α) * γ 0 +
            2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1)) -
          (α / (2 - α) * γ 0) := by
      ext α
      ring
    rw [hsub]
    simpa using hlim1.sub hvar
  have hnot0 :
      ¬ Tendsto
        (fun α : ℝ ↦
          α / (2 - α) * γ 0 +
            2 * α / (2 - α) * ∑' k : ℕ, γ (k + 1 : ℤ) * (1 - α) ^ (k + 1))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro h0
    have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
    exact one_ne_zero (tendsto_nhds_unique hlim1 h0)
  exact ⟨ℤ → Bool, inferInstance, μ, X, m, ε, γ, 1, inferInstance, inferInstance,
    hts, hlip, hconst_val, hlim1, hlim2, hnot0⟩

end Section5Counterexamples

end Papers.arxiv_2403_04345
