module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenia Franco, Juan J. L. Velázquez, "A
   stochastic version of the Hopfield-Ninio kinetic proofreading model", arXiv:2405.10580,
   https://arxiv.org/abs/2405.10580v1, DOI: https://doi.org/10.1137/24m1664861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2405_10580.Inhomogeneous
public import Papers.arxiv_2405_10580.Specificity

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Large-Step Asymptotics of the Inhomogeneous Kinetic Proofreading Model

This module formalizes the unrescaled-to-rescaled constant-rate ODE bridge and the large-`N`
asymptotic theory of the inhomogeneous Hopfield-Ninio kinetic proofreading (KPR) model from
Franco and Velázquez (`arXiv:2405.10580`, DOI `10.1137/24m1664861`):

1. Equivalence under time rescaling `t = φ * t̄` and `τ = φ * τ̄` between the unrescaled
   constant-rate KPR ODE system and the dimensionless constant-rate KPR ODE system, together with
   pointwise identifications of `inhomogKprState`, `inhomogKprResponse`, `inhomogProb`,
   `inhomogMultiProb`, and `inhomogCriticalTime` at homogeneous parameters.
2. Convergence of the critical unbinding time `inhomogCriticalTime N (M N) b` as `N → ∞` in the
   exponential trial regime `log (M N) / N → r > 0` when the empirical probability measures
   `inhomogEmpiricalProbMeasure N b` converge weakly to `μ` and the weights satisfy a uniform
   positive lower bound `0 < c ≤ b k`, alongside a counterexample showing that positivity `0 < b k`
   alone does not prevent `inhomogCriticalTime N (M N) b → ∞` when `μ = δ_0`.
3. Universal Gumbel response-probability transition profile `1 - exp (-exp ξ)` around the critical
   unbinding time with asymptotic transition-scale factor
   `D = ∫ x, (1 + T̄ * max x 0)⁻¹ ∂μ`, its homogeneous specialization `D = 1 - exp (-r)`, and a
   counterexample to the literal formula `D = μ([0, ∞))`.

## Main declarations

* `Papers.arxiv_2405_10580.isInhomogKprOdeSol_const_iff_isConstantRateKprOdeSol`,
  `Papers.arxiv_2405_10580.inhomogKprState_const_eq_constantRateKprState`,
  `Papers.arxiv_2405_10580.inhomogKprResponse_const_eq_constantRateKprResponse`,
  `Papers.arxiv_2405_10580.inhomogProb_const`,
  `Papers.arxiv_2405_10580.inhomogMultiProb_const`,
  `Papers.arxiv_2405_10580.inhomogCriticalTime_const_eq_criticalTime`: bridge between the
  unrescaled constant-rate KPR model, the dimensionless constant-rate model, and homogeneous
  specializations of the state-dependent model.
* `Papers.arxiv_2405_10580.inhomogEmpiricalProbMeasure`: totalized `ProbabilityMeasure ℝ` wrapper
  for `inhomogEmpiricalMeasure`.
* `Papers.arxiv_2405_10580.inhomogCriticalTime_literal_counterexample`: counterexample with
  `b k = (k + 1)⁻¹ > 0` and `M N = 2 ^ N` whose empirical measures converge weakly to `δ_0` while
  `inhomogCriticalTime N (M N) b → ∞`.
* `Papers.arxiv_2405_10580.inhomogLogObjective`,
  `Papers.arxiv_2405_10580.inhomogLimitCriticalTime`,
  `Papers.arxiv_2405_10580.tendsto_inhomogCriticalTime`: logarithmic limit objective, unique
  positive asymptotic critical unbinding time, and convergence of `inhomogCriticalTime N (M N) b`
  under `0 < c ≤ b k`.
* `Papers.arxiv_2405_10580.inhomogScaleFactor`,
  `Papers.arxiv_2405_10580.tendsto_inhomogScaleFactor`,
  `Papers.arxiv_2405_10580.tendsto_inhomogMultiProb_critical`: asymptotic transition-scale factor
  `D` and universal Gumbel transition limit `1 - exp (-exp ξ)`.
* `Papers.arxiv_2405_10580.inhomogLimitCriticalTime_dirac_one`,
  `Papers.arxiv_2405_10580.inhomogScaleFactor_dirac_one`,
  `Papers.arxiv_2405_10580.inhomogScaleFactor_literal_counterexample`: homogeneous specialization
  at `δ_1` and counterexample to the literal equality `D = μ([0, ∞))`.

## Source correspondence

Compiled source: `arXiv:2405.10580` (`main.tex`):
* `\label{ODE kpr overline t}` and rescaling to `\label{ODE kpr}`:
  `isInhomogKprOdeSol_const_iff_isConstantRateKprOdeSol`,
  `inhomogKprState_const_eq_constantRateKprState`,
  `inhomogKprResponse_const_eq_constantRateKprResponse`,
  `inhomogProb_const`, `inhomogMultiProb_const`, `inhomogCriticalTime_const_eq_criticalTime`.
* `\label{lem:existence of critical time diff rates}`:
  `inhomogEmpiricalProbMeasure`, `inhomogCriticalTime_literal_counterexample`,
  `inhomogLogObjective`, `measure_Iio_eq_zero_of_tendsto_inhomogEmpiricalProbMeasure`,
  `existsUnique_inhomogLogObjective_eq_neg`, `inhomogLimitCriticalTime`,
  `tendsto_inhomogCriticalTime`.
* Unlabelled proposition in `\label{sec:different rates}` following
  `\label{lem:existence of critical time diff rates}`:
  `inhomogScaleFactor`, `inhomogScaleFactor_pos`, `inhomogScaleFactor_lt_one`,
  `tendsto_inhomogScaleFactor`, `tendsto_inhomogMultiProb_critical`,
  `inhomogLimitCriticalTime_dirac_one`, `inhomogScaleFactor_dirac_one`,
  `inhomogScaleFactor_literal_counterexample`.

## Formalization Notes

* In `\label{lem:existence of critical time diff rates}`, assuming only `b_k > 0` and weak
  convergence of `(1 / N) ∑_{k=1}^N δ_{b_k}` to a probability measure `μ` allows mass to concentrate
  at `0`: for `b_k = 1 / (k + 1)` and `M_N = 2 ^ N` (`r = log 2`), the empirical measures converge
  weakly to `δ_0`, `∫_{(0, ∞)} log (x T / (1 + x T)) dδ_0(x) = 0 ≠ -log 2` for all `T > 0`, and
  `inhomogCriticalTime N (M_N) b → ∞`; see `inhomogCriticalTime_literal_counterexample`. Imposing a
  uniform positive lower bound `0 < c ≤ b_k` rules out mass near `0` (`μ((-∞, c)) = 0`) and yields
  `tendsto_inhomogCriticalTime`.
* In the unlabelled proposition at the end of `\label{sec:different rates}`, the display defines
  `D := lim_{N → ∞} (1 / N) ∑_{k=1}^N 1 / (1 + τ̃_c b_k)` and equates this limit to `μ([0, ∞))`.
  Because `τ̃_c` converges to a positive finite limit `T̄ > 0` when `log M_N / N → r > 0`, the limit
  is `∫_{[0, ∞)} (1 + T̄ x)⁻¹ dμ(x) < 1` rather than `μ([0, ∞)) = 1` (already for `b_k ≡ 1`,
  `M_N = 2 ^ N`, `μ = δ_1`, one has `D = 1 / 2 ≠ 1 = μ([0, ∞))`); see
  `inhomogScaleFactor_literal_counterexample` and `tendsto_inhomogMultiProb_critical`.
-/

@[expose] public section

namespace Papers.arxiv_2405_10580

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

/-! ### Private analytic and measure-theoretic helpers -/

private lemma abs_sub_le_abs_add_abs (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa [sub_eq_add_neg] using abs_add_le x (-y)

private lemma tendsto_const_div_natCast_atTop (C : ℝ) :
    Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h
  exact h.congr fun N ↦ (div_eq_mul_inv C (N : ℝ)).symm

private lemma tendsto_two_pow_and_log_div :
    Tendsto (fun N : ℕ ↦ ((2 ^ N : ℕ) : ℝ)) atTop atTop ∧
      Tendsto (fun N : ℕ ↦ Real.log ((2 ^ N : ℕ) : ℝ) / N) atTop (𝓝 (Real.log 2)) := by
  refine ⟨?_, tendsto_const_nhds.congr' ?_⟩
  · simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_left₀ _ hN']

private lemma tendsto_cesaro_mean {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a k) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds] at ha ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ha (ε / 2) (half_pos hε))
  set C : ℝ := ∑ k ∈ Finset.range K, |a k - L|
  filter_upwards [eventually_ge_atTop (max K 1),
    (tendsto_const_div_natCast_atTop C).eventually (Iio_mem_nhds (half_pos hε))] with N hN hCN
  have hNK : K ≤ N := le_trans (le_max_left _ _) hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (le_trans (le_max_right _ _) hN)
  have hdiff : (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, a k) - L =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (a k - L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
  have hsplit : ∑ k ∈ Finset.range N, |a k - L| ≤ C + ((N - K : ℕ) : ℝ) * (ε / 2) := by
    conv_lhs => rw [← Nat.add_sub_of_le hNK, Finset.sum_range_add]
    have htail : ∑ j ∈ Finset.range (N - K), |a (K + j) - L| ≤ ((N - K : ℕ) : ℝ) * (ε / 2) :=
      (Finset.sum_le_sum fun j _ ↦
        (Real.dist_eq (a (K + j)) L ▸ hK (K + j) (Nat.le_add_right K j)).le).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    linarith
  have hsub_le : ((N - K : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N K
  have hsum_abs : |∑ k ∈ Finset.range N, (a k - L)| ≤ C + (N : ℝ) * (ε / 2) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (hsplit.trans (by nlinarith [mul_le_mul_of_nonneg_right hsub_le (half_pos hε).le]))
  have hCN' : C / (N : ℝ) < ε / 2 := hCN
  have hdiv := (mul_le_mul_of_nonneg_left hsum_abs (inv_pos.mpr hN_pos).le).trans_eq
    (by field_simp [hN_pos.ne'] : (N : ℝ)⁻¹ * (C + (N : ℝ) * (ε / 2)) = C / (N : ℝ) + ε / 2)
  linarith

private lemma tendsto_integral_of_bounded_continuous {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hμ : Tendsto μs atTop (𝓝 μ)) {f : ℝ → ℝ}
    (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Tendsto (fun N ↦ ∫ x, f x ∂(μs N : Measure ℝ)) atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    (BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (2 * B) fun x y ↦ by
      rw [Real.dist_eq]
      exact (abs_sub_le_abs_add_abs (f x) (f y)).trans (by linarith [hB x, hB y]))

private lemma integrable_of_bounded_continuous (μ : Measure ℝ) [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.mono' (integrable_const B) hf.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)

private noncomputable def clampedLogKernel (c τ x : ℝ) : ℝ :=
  Real.log (max x c * τ / (1 + max x c * τ))

private lemma continuous_clampedLogKernel {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) :
    Continuous (clampedLogKernel c τ) := by
  unfold clampedLogKernel
  have hnum : Continuous fun x : ℝ ↦ max x c * τ :=
    (continuous_id.max continuous_const).mul continuous_const
  refine Real.continuousOn_log.comp_continuous
    (hnum.div (continuous_const.add hnum) fun x ↦ by
      have : 0 < max x c := lt_of_lt_of_le hc (le_max_right x c); positivity) fun x ↦ ?_
  have : 0 < max x c := lt_of_lt_of_le hc (le_max_right x c)
  exact (by positivity : 0 < max x c * τ / (1 + max x c * τ)).ne'

private lemma clampedLogKernel_bounds {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (x : ℝ) :
    Real.log (c * τ / (1 + c * τ)) ≤ clampedLogKernel c τ x ∧ clampedLogKernel c τ x ≤ 0 := by
  unfold clampedLogKernel
  have hmax_ge : c ≤ max x c := le_max_right x c
  have hmax_pos : 0 < max x c := lt_of_lt_of_le hc hmax_ge
  have hq_pos : 0 < c * τ / (1 + c * τ) := by positivity
  have hq_le : c * τ / (1 + c * τ) ≤ max x c * τ / (1 + max x c * τ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hq_lt_one : max x c * τ / (1 + max x c * τ) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [mul_pos hmax_pos hτ]
  exact ⟨Real.log_le_log hq_pos hq_le, Real.log_nonpos (hq_pos.le.trans hq_le) hq_lt_one.le⟩

private lemma abs_clampedLogKernel_le {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) (x : ℝ) :
    |clampedLogKernel c τ x| ≤ -Real.log (c * τ / (1 + c * τ)) := by
  obtain ⟨hlo, hhi⟩ := clampedLogKernel_bounds hc hτ x
  rw [abs_of_nonpos hhi]; linarith

private lemma abs_clampedLogKernel_sub_le {c τ₁ τ₂ : ℝ} (hc : 0 < c)
    (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂) (x : ℝ) :
    |clampedLogKernel c τ₁ x - clampedLogKernel c τ₂ x| ≤ |Real.log (τ₁ / τ₂)| := by
  have haux : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      0 ≤ clampedLogKernel c b x - clampedLogKernel c a x ∧
        clampedLogKernel c b x - clampedLogKernel c a x ≤ Real.log (b / a) := by
    intro a b ha hab
    have hb : 0 < b := lt_of_lt_of_le ha hab
    set u := max x c
    have hu : 0 < u := lt_of_lt_of_le hc (le_max_right x c)
    have h1a_pos : 0 < 1 + u * a := by positivity
    have h1b_pos : 0 < 1 + u * b := by positivity
    have hdiff : clampedLogKernel c b x - clampedLogKernel c a x =
        Real.log ((b * (1 + u * a)) / (a * (1 + u * b))) := by
      unfold clampedLogKernel
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [hu.ne', ha.ne', hb.ne', h1a_pos.ne', h1b_pos.ne']; dsimp [u]; ring
    rw [hdiff]
    have hge1 : 1 ≤ (b * (1 + u * a)) / (a * (1 + u * b)) := by
      rw [one_le_div (mul_pos ha h1b_pos)]; nlinarith
    have hle_ba : (b * (1 + u * a)) / (a * (1 + u * b)) ≤ b / a := by
      rw [div_le_div_iff₀ (mul_pos ha h1b_pos) ha]
      have hub : u * a ≤ u * b := mul_le_mul_of_nonneg_left hab hu.le
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : 1 + u * a ≤ 1 + u * b) hb.le) ha.le]
    exact ⟨Real.log_nonneg hge1, Real.log_le_log (by positivity) hle_ba⟩
  rcases le_total τ₁ τ₂ with hle | hle
  · obtain ⟨h0, hup⟩ := haux hτ₁ hle
    rw [← abs_neg, neg_sub, abs_of_nonneg h0, ← inv_div τ₂ τ₁, Real.log_inv, abs_neg,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hτ₁).mpr hle))]
    exact hup
  · obtain ⟨h0, hup⟩ := haux hτ₂ hle
    rw [abs_of_nonneg h0, abs_of_nonneg (Real.log_nonneg ((one_le_div hτ₂).mpr hle))]
    exact hup

private lemma abs_log_one_add_sub_self_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h1u : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_pos : 0 < 1 + u := by linarith
  have hle_u : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
  have hneg : -Real.log (1 + u) ≤ (1 + u)⁻¹ - 1 := by
    rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
  have hdiff_le : u - Real.log (1 + u) ≤ u ^ 2 / (1 + u) := by
    have hident : u + ((1 + u)⁻¹ - 1) = u ^ 2 / (1 + u) := by field_simp [h1u_pos.ne']; ring
    linarith
  rw [← abs_neg, neg_sub, abs_of_nonneg (by linarith)]
  exact hdiff_le.trans ((div_le_iff₀ h1u_pos).mpr (by nlinarith [sq_nonneg u]))

private lemma tendsto_one_add_pow_exp_aux {a : ℝ} {u : ℕ → ℝ} {v : ℕ → ℕ}
    (hv : Tendsto (fun n ↦ (v n : ℝ)) atTop atTop)
    (hu : Tendsto (fun n ↦ (v n : ℝ) * u n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (1 + u n) ^ (v n)) atTop (𝓝 (Real.exp a)) := by
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have hprod := (tendsto_inv_atTop_zero.comp hv).mul hu
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hv.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]; field_simp [hn.ne']
  have hdiff : Tendsto (fun n ↦ (v n : ℝ) * Real.log (1 + u n) - (v n : ℝ) * u n)
      atTop (𝓝 0) := by
    have hprod0 : Tendsto (fun n ↦ |2 * ((v n : ℝ) * u n) * u n|) atTop (𝓝 0) := by
      have h := ((hu.const_mul 2).mul hu0).abs; rwa [mul_zero, abs_zero] at h
    refine squeeze_zero_norm' ?_ hprod0
    filter_upwards [hu0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn
    have hu_half : |u n| ≤ 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hn.le
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (v n))]
    have habs : |2 * ((v n : ℝ) * u n) * u n| = (v n : ℝ) * (2 * (u n) ^ 2) := by
      rw [show 2 * ((v n : ℝ) * u n) * u n = (2 * (v n : ℝ)) * (u n) ^ 2 by ring,
        abs_mul, abs_of_nonneg (by positivity), abs_sq]; ring
    linarith [mul_le_mul_of_nonneg_left (abs_log_one_add_sub_self_le hu_half)
      (Nat.cast_nonneg (v n))]
  have hlog : Tendsto (fun n ↦ (v n : ℝ) * Real.log (1 + u n)) atTop (𝓝 a) := by
    have h := hdiff.add hu; rw [zero_add] at h; exact h.congr fun n ↦ by ring
  refine (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
  filter_upwards [hu0.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with n hn
  have hpos : 0 < 1 + u n := by linarith
  change Real.exp ((v n : ℝ) * Real.log (1 + u n)) = (1 + u n) ^ v n
  rw [← Real.log_pow, Real.exp_log (pow_pos hpos _)]

/-! ### Section 1: Bridge Between Unrescaled and Rescaled Constant-Rate KPR Models -/

/-- Equivalence between the unrescaled constant-rate KPR ODE system with phosphorylation rate
`φ > 0` and unbinding time `τ_bar ≠ 0` and the dimensionless constant-rate KPR ODE system under
time rescaling `t = φ * t_bar` and dimensionless detachment time `φ * τ_bar`. -/
theorem isInhomogKprOdeSol_const_iff_isConstantRateKprOdeSol
    {N : ℕ} (hN : 1 ≤ N) {φ τ_bar : ℝ} (hφ : 0 < φ) (hτ : τ_bar ≠ 0)
    (n : ℝ → Fin N → ℝ) (R : ℝ → ℝ) :
    IsInhomogKprOdeSol N hN (fun _ ↦ φ) (fun _ ↦ τ_bar) n R ↔
      IsConstantRateKprOdeSol N hN (φ * τ_bar)
        (fun t k ↦ n (t / φ) k) (fun t ↦ R (t / φ)) := by
  rw [isInhomogKprOdeSol_def, isConstantRateKprOdeSol_iff]
  have hφ0 : φ ≠ 0 := hφ.ne'
  have hφτ : φ * τ_bar ≠ 0 := mul_ne_zero hφ0 hτ
  have hdiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s / φ) φ⁻¹ t := fun t ↦ by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const φ⁻¹
  have hmul : ∀ {f : ℝ → ℝ} {a t_bar : ℝ}, HasDerivAt (fun s ↦ f (s / φ)) a (φ * t_bar) →
      HasDerivAt f (a * φ) t_bar := fun {f a t_bar} hd ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ φ * u) φ t_bar := by
      simpa using (hasDerivAt_id t_bar).const_mul φ
    have hcomp := HasDerivAt.comp (h₂ := fun s ↦ f (s / φ)) t_bar hd hlin
    have hfun : ((fun s ↦ f (s / φ)) ∘ fun u ↦ φ * u) = f := by
      ext s; dsimp only [Function.comp_apply]; rw [mul_div_cancel_left₀ s hφ0]
    rwa [hfun] at hcomp
  constructor
  · rintro ⟨hn0, hR0, hd0, hdk, hdR⟩
    refine ⟨by simpa [zero_div] using hn0, by simpa [zero_div] using hR0,
      fun t ↦ (HasDerivAt.comp (h₂ := fun s ↦ n s ⟨0, hN⟩) t (hd0 (t / φ)) (hdiv t)).congr_deriv
        (by field_simp [hφ0, hτ, hφτ]; ring),
      fun t k hk ↦ (HasDerivAt.comp (h₂ := fun s ↦ n s k) t (hdk (t / φ) k hk)
        (hdiv t)).congr_deriv (by field_simp [hφ0, hτ, hφτ]; ring),
      fun t ↦ (HasDerivAt.comp (h₂ := R) t (hdR (t / φ)) (hdiv t)).congr_deriv
        (by field_simp [hφ0])⟩
  · rintro ⟨hn0, hR0, hd0, hdk, hdR⟩
    refine ⟨by simpa [zero_div] using hn0, by simpa [zero_div] using hR0,
      fun t_bar ↦ (hmul (hd0 (φ * t_bar))).congr_deriv
        (by rw [mul_div_cancel_left₀ t_bar hφ0]; field_simp [hφ0, hτ, hφτ]; ring),
      fun t_bar k hk ↦ (hmul (hdk (φ * t_bar) k hk)).congr_deriv
        (by rw [mul_div_cancel_left₀ t_bar hφ0]; field_simp [hφ0, hτ, hφτ]; ring),
      fun t_bar ↦ (hmul (hdR (φ * t_bar))).congr_deriv
        (by rw [mul_div_cancel_left₀ t_bar hφ0]; ring)⟩

/-- Identification of the Volterra state occupancy `inhomogKprState` at constant parameters
`(φ, τ_bar)` with the dimensionless Erlang state occupancy `constantRateKprState (φ * τ_bar)` at
rescaled time `φ * t_bar`. -/
theorem inhomogKprState_const_eq_constantRateKprState
    {φ τ_bar : ℝ} (hφ : 0 < φ) (hτ : τ_bar ≠ 0) (k : ℕ) (t_bar : ℝ) :
    inhomogKprState (fun _ ↦ φ) (fun _ ↦ τ_bar) k t_bar =
      constantRateKprState (φ * τ_bar) k (φ * t_bar) := by
  have hsol := (isInhomogKprOdeSol_const_iff_isConstantRateKprOdeSol (Nat.succ_pos k) hφ hτ
    _ _).mp (isInhomogKprOdeSol_inhomogKpr (k + 1) (Nat.succ_pos k) (fun _ ↦ φ) (fun _ ↦ τ_bar))
  have heq := (constantRateKpr_eq_of_isConstantRateKprOdeSol (Nat.succ_pos k) hsol).1
    (φ * t_bar) ⟨k, Nat.lt_succ_self k⟩
  dsimp only at heq; rwa [mul_div_cancel_left₀ t_bar hφ.ne'] at heq

/-- Identification of the cumulative response `inhomogKprResponse` at constant parameters
`(φ, τ_bar)` with `constantRateKprResponse N (φ * τ_bar)` at rescaled time `φ * t_bar`. -/
theorem inhomogKprResponse_const_eq_constantRateKprResponse
    (N : ℕ) {φ τ_bar : ℝ} (hφ : 0 < φ) (hτ : τ_bar ≠ 0) (t_bar : ℝ) :
    inhomogKprResponse N (fun _ ↦ φ) (fun _ ↦ τ_bar) t_bar =
      constantRateKprResponse N (φ * τ_bar) (φ * t_bar) := by
  have hpos : ∀ {M : ℕ} (hM : 1 ≤ M),
      inhomogKprResponse M (fun _ ↦ φ) (fun _ ↦ τ_bar) t_bar =
        constantRateKprResponse M (φ * τ_bar) (φ * t_bar) := fun {M} hM ↦ by
    have hsol := (isInhomogKprOdeSol_const_iff_isConstantRateKprOdeSol hM hφ hτ _ _).mp
      (isInhomogKprOdeSol_inhomogKpr M hM (fun _ ↦ φ) (fun _ ↦ τ_bar))
    have heq : inhomogKprResponse M (fun _ ↦ φ) (fun _ ↦ τ_bar) (φ * t_bar / φ) =
        constantRateKprResponse M (φ * τ_bar) (φ * t_bar) :=
      (constantRateKpr_eq_of_isConstantRateKprOdeSol hM hsol).2 (φ * t_bar)
    rwa [mul_div_cancel_left₀ t_bar hφ.ne'] at heq
  cases N with
  | zero => simpa [inhomogKprResponse_def, constantRateKprResponse_def] using hpos le_rfl
  | succ m => exact hpos (Nat.succ_pos m)

/-- At unit relative weights `b ≡ 1`, `inhomogProb N (fun _ ↦ 1) τ` coincides with
`singleTrialProb τ N`. -/
theorem inhomogProb_const (N : ℕ) (τ : ℝ) :
    inhomogProb N (fun _ ↦ 1) τ = singleTrialProb τ N := by
  rw [inhomogProb_def, singleTrialProb_def]
  simp only [one_mul, Finset.prod_const, Finset.card_range]

/-- At unit relative weights `b ≡ 1`, `inhomogMultiProb N M (fun _ ↦ 1) τ` coincides with
`multiTrialProb τ N M`. -/
theorem inhomogMultiProb_const (N M : ℕ) (τ : ℝ) :
    inhomogMultiProb N M (fun _ ↦ 1) τ = multiTrialProb τ N M := by
  rw [inhomogMultiProb_def, inhomogProb_const, multiTrialProb_def]

/-- At unit relative weights `b ≡ 1`, `inhomogCriticalTime N M (fun _ ↦ 1)` coincides with
`criticalTime M N` for `1 ≤ N` and `1 < M`. -/
theorem inhomogCriticalTime_const_eq_criticalTime {N M : ℕ} (hN : 1 ≤ N) (hM : 1 < M) :
    inhomogCriticalTime N M (fun _ ↦ 1) = criticalTime M N := by
  rw [inhomogCriticalTime_const hN hM, criticalTime_def]

/-! ### Section 2: Empirical Probability Measure and Asymptotic Critical Unbinding Time -/

/-- Totalized empirical probability measure on `ℝ` associated with `b : ℕ → ℝ`, equal to
`inhomogEmpiricalMeasure N b` for `1 ≤ N` and `Measure.dirac 1` at `N = 0`. -/
noncomputable def inhomogEmpiricalProbMeasure (N : ℕ) (b : ℕ → ℝ) : ProbabilityMeasure ℝ :=
  if hN : 1 ≤ N then
    ⟨inhomogEmpiricalMeasure N b, isProbabilityMeasure_inhomogEmpiricalMeasure hN b⟩
  else
    ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩

/-- Definitional unfolding of `inhomogEmpiricalProbMeasure`. -/
theorem inhomogEmpiricalProbMeasure_def (N : ℕ) (b : ℕ → ℝ) :
    inhomogEmpiricalProbMeasure N b =
      if hN : 1 ≤ N then
        ⟨inhomogEmpiricalMeasure N b, isProbabilityMeasure_inhomogEmpiricalMeasure hN b⟩
      else
        ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩ := rfl

/-- At `N = 0`, `inhomogEmpiricalProbMeasure 0 b` coerces to `Measure.dirac 1`. -/
@[simp, grind =]
theorem coe_inhomogEmpiricalProbMeasure_zero (b : ℕ → ℝ) :
    (inhomogEmpiricalProbMeasure 0 b : Measure ℝ) = Measure.dirac 1 := by
  simp [inhomogEmpiricalProbMeasure_def]

/-- For `1 ≤ N`, `inhomogEmpiricalProbMeasure N b` coerces to `inhomogEmpiricalMeasure N b`. -/
@[simp, grind =]
theorem coe_inhomogEmpiricalProbMeasure {N : ℕ} (hN : 1 ≤ N) (b : ℕ → ℝ) :
    (inhomogEmpiricalProbMeasure N b : Measure ℝ) = inhomogEmpiricalMeasure N b := by
  simp [inhomogEmpiricalProbMeasure_def, hN]

/-- Bochner integral against `inhomogEmpiricalProbMeasure N b` for `1 ≤ N` as an arithmetic mean
over `Finset.range N`. -/
theorem integral_inhomogEmpiricalProbMeasure {N : ℕ} (hN : 1 ≤ N) (b : ℕ → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(inhomogEmpiricalProbMeasure N b : Measure ℝ) =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, f (b k) := by
  rw [coe_inhomogEmpiricalProbMeasure hN, integral_inhomogEmpiricalMeasure]

/-- Counterexample showing that without a uniform positive lower bound on `b k`, positivity
`0 < b k` and weak convergence of the empirical measures to a probability measure `μ` do not imply
convergence of `inhomogCriticalTime N (M N) b` to a finite limit: for `b k = (k + 1)⁻¹` and
`M N = 2 ^ N`, the empirical probability measures converge weakly to `Measure.dirac 0`, yet
`inhomogCriticalTime N (M N) b → ∞` and the integral over `(0, ∞)` against `Measure.dirac 0`
vanishes for every `T > 0`. -/
theorem inhomogCriticalTime_literal_counterexample :
    let b : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
    let M : ℕ → ℕ := fun N ↦ 2 ^ N
    let μ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
    (∀ k, 0 < b k) ∧
    Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop ∧
    Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 (Real.log 2)) ∧
    Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N b) atTop (𝓝 μ) ∧
    Tendsto (fun N : ℕ ↦ inhomogCriticalTime N (M N) b) atTop atTop ∧
    (∀ T_bar ∈ Set.Ioi (0 : ℝ),
      ¬ Tendsto (fun N : ℕ ↦ inhomogCriticalTime N (M N) b) atTop (𝓝 T_bar)) ∧
    (∀ T > 0,
      ∫ x in Set.Ioi (0 : ℝ), Real.log (x * T / (1 + x * T)) ∂(μ : Measure ℝ) = 0 ∧
      ∫ x in Set.Ioi (0 : ℝ), Real.log (x * T / (1 + x * T)) ∂(μ : Measure ℝ) ≠
        -Real.log 2) := by
  intro b M μ
  have hb_pos : ∀ k, 0 < b k := fun k ↦ by dsimp [b]; positivity
  obtain ⟨hM_top, hlog⟩ := tendsto_two_pow_and_log_div
  have hμ_lim : Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N b) atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    have hb_zero : Tendsto b atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hces := tendsto_cesaro_mean (f.continuous.continuousAt.tendsto.comp hb_zero)
    rw [show ∫ x, f x ∂(μ : Measure ℝ) = f 0 by dsimp [μ]; simp]
    refine hces.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (integral_inhomogEmpiricalProbMeasure hN b f).symm
  have hcrit_top : Tendsto (fun N : ℕ ↦ inhomogCriticalTime N (M N) b) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    set T : ℝ := max B 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set K₀ : ℕ := max 1 (Nat.ceil (3 * T))
    have hK₀_ge : 3 * T ≤ (K₀ : ℝ) :=
      le_trans (Nat.le_ceil (3 * T)) (by exact_mod_cast le_max_right 1 (Nat.ceil (3 * T)))
    refine ⟨2 * K₀, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := by have : 1 ≤ K₀ := le_max_left _ _; omega
    have hMN : 1 < M N := by
      dsimp [M]; have : 2 ^ 1 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN1; omega
    have hNK₀ : K₀ ≤ N := by omega
    have hprob_bound : inhomogProb N b T ≤ (1 / 2 : ℝ) ^ N := by
      rw [inhomogProb_def, ← Nat.add_sub_of_le hNK₀, Finset.prod_range_add]
      have hhead : ∏ k ∈ Finset.range K₀, b k * T / (1 + b k * T) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun k _ ↦ by have := hb_pos k; positivity) fun k _ ↦ ?_
        have hk := hb_pos k; rw [div_le_one (by positivity)]; linarith [mul_pos hk hT_pos]
      have htail : ∏ j ∈ Finset.range (N - K₀),
          b (K₀ + j) * T / (1 + b (K₀ + j) * T) ≤ (1 / 4 : ℝ) ^ (N - K₀) := by
        have hle_prod : ∏ j ∈ Finset.range (N - K₀),
            b (K₀ + j) * T / (1 + b (K₀ + j) * T) ≤
            ∏ _j ∈ Finset.range (N - K₀), (1 / 4 : ℝ) := by
          refine Finset.prod_le_prod₀
            (fun j _ ↦ by have := hb_pos (K₀ + j); positivity) fun j _ ↦ ?_
          dsimp [b]
          have hkj_pos : (0 : ℝ) < ((K₀ + j : ℕ) : ℝ) + 1 := by positivity
          have hkj_ge : 3 * T ≤ ((K₀ + j : ℕ) : ℝ) :=
            hK₀_ge.trans (by exact_mod_cast Nat.le_add_right K₀ j)
          rw [div_le_iff₀ (by positivity)]
          have h1 : (((K₀ + j : ℕ) : ℝ) + 1) * ((((K₀ + j : ℕ) : ℝ) + 1)⁻¹ * T) = T := by
            field_simp [hkj_pos.ne']
          have h2 : (((K₀ + j : ℕ) : ℝ) + 1) *
              (1 / 4 * (1 + (((K₀ + j : ℕ) : ℝ) + 1)⁻¹ * T)) =
              (((K₀ + j : ℕ) : ℝ) + 1 + T) / 4 := by field_simp [hkj_pos.ne']
          nlinarith
        simpa using hle_prod
      have htail_nn : 0 ≤ ∏ j ∈ Finset.range (N - K₀), b (K₀ + j) * T / (1 + b (K₀ + j) * T) :=
        Finset.prod_nonneg fun j _ ↦ by have := hb_pos (K₀ + j); positivity
      have hpow_le : (1 / 4 : ℝ) ^ (N - K₀) ≤ (1 / 2 : ℝ) ^ (K₀ + (N - K₀)) := by
        rw [show (1 / 4 : ℝ) ^ (N - K₀) = (1 / 2 : ℝ) ^ (2 * (N - K₀)) by rw [pow_mul]; norm_num]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact (mul_le_mul hhead htail htail_nn zero_le_one).trans (by simpa using hpow_le)
    have hM_prob_le : (M N : ℝ) * inhomogProb N b T ≤ 1 := by
      dsimp [M]; rw [Nat.cast_pow, Nat.cast_ofNat]
      exact (mul_le_mul_of_nonneg_left hprob_bound (by positivity)).trans_eq
        (by rw [← mul_pow]; norm_num)
    have hcrit_eq := mul_inhomogProb_inhomogCriticalTime_eq_one hN1 hMN (fun k _ ↦ hb_pos k)
    have hcrit_pos := inhomogCriticalTime_pos hN1 hMN (fun k _ ↦ hb_pos k)
    have hT_le_crit : T ≤ inhomogCriticalTime N (M N) b := by
      by_contra hlt; push Not at hlt
      have hstrict := strictMonoOn_inhomogProb hN1 (fun k _ ↦ hb_pos k) hcrit_pos.le hT_pos.le hlt
      linarith [mul_lt_mul_of_pos_left hstrict (by positivity : (0 : ℝ) < M N)]
    exact le_trans (le_max_left B 1) hT_le_crit
  have hno_fin : ∀ T_bar ∈ Set.Ioi (0 : ℝ),
      ¬ Tendsto (fun N : ℕ ↦ inhomogCriticalTime N (M N) b) atTop (𝓝 T_bar) := fun T_bar _ hlim ↦ by
    obtain ⟨N, h1, h2⟩ := ((hcrit_top.eventually_gt_atTop (T_bar + 1)).and
      (hlim.eventually (Iio_mem_nhds (by linarith : T_bar < T_bar + 1)))).exists
    linarith [show inhomogCriticalTime N (M N) b < T_bar + 1 from h2]
  have hzero_int : ∀ T > 0,
      ∫ x in Set.Ioi (0 : ℝ), Real.log (x * T / (1 + x * T)) ∂(μ : Measure ℝ) = 0 ∧
      ∫ x in Set.Ioi (0 : ℝ), Real.log (x * T / (1 + x * T)) ∂(μ : Measure ℝ) ≠
        -Real.log 2 := fun T _ ↦ by
    have hrest : (μ : Measure ℝ).restrict (Set.Ioi 0) = 0 := by
      rw [Measure.restrict_eq_zero]; dsimp [μ]; rw [Measure.dirac_apply' 0 measurableSet_Ioi]; simp
    have hint0 : ∫ x in Set.Ioi (0 : ℝ), Real.log (x * T / (1 + x * T)) ∂(μ : Measure ℝ) = 0 := by
      rw [hrest, integral_zero_measure]
    exact ⟨hint0, by rw [hint0]; linarith [Real.log_pos one_lt_two]⟩
  exact ⟨hb_pos, hM_top, hlog, hμ_lim, hcrit_top, hno_fin, hzero_int⟩

/-- Logarithmic limit objective `∫ x, log (x * τ / (1 + x * τ)) dμ(x)` governing the asymptotic
critical unbinding time for a limiting weight distribution `μ`. -/
noncomputable def inhomogLogObjective (μ : ProbabilityMeasure ℝ) (τ : ℝ) : ℝ :=
  ∫ x, Real.log (x * τ / (1 + x * τ)) ∂(μ : Measure ℝ)

/-- Definitional unfolding of `inhomogLogObjective`. -/
theorem inhomogLogObjective_def (μ : ProbabilityMeasure ℝ) (τ : ℝ) :
    inhomogLogObjective μ τ = ∫ x, Real.log (x * τ / (1 + x * τ)) ∂(μ : Measure ℝ) := rfl

private lemma ae_mem_Ici_of_measure_Iio_eq_zero {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) :
    ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Set.Ici c := by
  rw [ae_iff]
  have hset : {x : ℝ | x ∉ Set.Ici c} = Set.Iio c := by ext x; simp
  rwa [hset]

private lemma inhomogLogObjective_eq_integral_clamped {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) (τ : ℝ) :
    inhomogLogObjective μ τ = ∫ x, clampedLogKernel c τ x ∂(μ : Measure ℝ) := by
  rw [inhomogLogObjective_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Ici_of_measure_Iio_eq_zero hμc] with x hx
  unfold clampedLogKernel; rw [max_eq_left hx]

/-- When `μ` assigns zero mass to `(-∞, c)` with `0 < c`, `inhomogLogObjective μ τ` equals the
set integral over `(0, ∞)`. -/
theorem inhomogLogObjective_eq_setIntegral_Ioi {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hc : 0 < c) (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) (τ : ℝ) :
    inhomogLogObjective μ τ =
      ∫ x in Set.Ioi (0 : ℝ), Real.log (x * τ / (1 + x * τ)) ∂(μ : Measure ℝ) := by
  rw [inhomogLogObjective_def]; symm
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hμc
  push Not at hx; exact lt_of_le_of_lt (not_lt.mp hx.1) hc

/-- Weak limit probability measures of `inhomogEmpiricalProbMeasure N (b N)` inherit any uniform
lower bound `c ≤ b N k`: `(μ : Measure ℝ) (Set.Iio c) = 0`. -/
theorem measure_Iio_eq_zero_of_tendsto_inhomogEmpiricalProbMeasure_array
    {b : ℕ → ℕ → ℝ} {c : ℝ} (hb : ∀ N, ∀ k < N, c ≤ b N k) {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N (b N)) atTop (𝓝 μ)) :
    (μ : Measure ℝ) (Set.Iio c) = 0 := by
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ (isOpen_Iio (a := c))
  have hev0 : Tendsto
      (fun N : ℕ ↦ (inhomogEmpiricalProbMeasure N (b N) : Measure ℝ) (Set.Iio c))
      atTop (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [coe_inhomogEmpiricalProbMeasure hN]
    exact (inhomogEmpiricalMeasure_Iio_eq_zero (hb N)).symm)
  rw [hev0.liminf_eq] at hport; exact nonpos_iff_eq_zero.mp hport

/-- Weak limit probability measures of `inhomogEmpiricalProbMeasure N b` inherit any uniform lower
bound `c ≤ b k`: `(μ : Measure ℝ) (Set.Iio c) = 0`. -/
theorem measure_Iio_eq_zero_of_tendsto_inhomogEmpiricalProbMeasure
    {b : ℕ → ℝ} {c : ℝ} (hb : ∀ k, c ≤ b k) {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N b) atTop (𝓝 μ)) :
    (μ : Measure ℝ) (Set.Iio c) = 0 :=
  measure_Iio_eq_zero_of_tendsto_inhomogEmpiricalProbMeasure_array (fun _ k _ ↦ hb k) hμ

/-- Strict monotonicity of `inhomogLogObjective μ` on `(0, ∞)` when `0 < c` and
`(μ : Measure ℝ) (Set.Iio c) = 0`. -/
theorem strictMonoOn_inhomogLogObjective {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hc : 0 < c) (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) :
    StrictMonoOn (inhomogLogObjective μ) (Set.Ioi 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have hτ₁' : 0 < τ₁ := hτ₁
  have hτ₂' : 0 < τ₂ := hτ₂
  rw [inhomogLogObjective_eq_integral_clamped hμc τ₁,
    inhomogLogObjective_eq_integral_clamped hμc τ₂]
  have hint1 := integrable_of_bounded_continuous (μ : Measure ℝ)
    (continuous_clampedLogKernel hc hτ₁') (abs_clampedLogKernel_le hc hτ₁')
  have hint2 := integrable_of_bounded_continuous (μ : Measure ℝ)
    (continuous_clampedLogKernel hc hτ₂') (abs_clampedLogKernel_le hc hτ₂')
  have hpos_pt : ∀ x : ℝ, 0 < clampedLogKernel c τ₂ x - clampedLogKernel c τ₁ x := fun x ↦ by
    unfold clampedLogKernel
    have hu : 0 < max x c := lt_of_lt_of_le hc (le_max_right x c)
    refine sub_pos.mpr (Real.log_lt_log (by positivity) ?_)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hsupp : Function.support (fun x ↦ clampedLogKernel c τ₂ x - clampedLogKernel c τ₁ x) =
      Set.univ := by ext x; simp [(hpos_pt x).ne']
  have hpos_int : 0 <
      ∫ x, (clampedLogKernel c τ₂ x - clampedLogKernel c τ₁ x) ∂(μ : Measure ℝ) := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hpos_pt x).le) (hint2.sub hint1), hsupp]
    simp
  rw [integral_sub hint2 hint1] at hpos_int; linarith

/-- Continuity of `inhomogLogObjective μ` on `(0, ∞)` when `0 < c` and
`(μ : Measure ℝ) (Set.Iio c) = 0`. -/
theorem continuousOn_inhomogLogObjective {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hc : 0 < c) (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) :
    ContinuousOn (inhomogLogObjective μ) (Set.Ioi 0) := by
  intro τ₀ hτ₀
  have hτ₀' : 0 < τ₀ := hτ₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  have hcont_log : ContinuousAt (fun τ : ℝ ↦ |Real.log (τ / τ₀)|) τ₀ :=
    continuous_abs.continuousAt.comp
      ((Real.continuousAt_log (div_self hτ₀'.ne' ▸ one_ne_zero)).comp
        (continuousAt_id.div continuousAt_const hτ₀'.ne'))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont_log ε hε
  refine ⟨min δ₁ (τ₀ / 2), lt_min hδ₁_pos (half_pos hτ₀'), fun τ hτ_pos hdist ↦ ?_⟩
  have hτ' : 0 < τ := hτ_pos
  have hlog_lt : |Real.log (τ / τ₀)| < ε := by
    simpa [div_self hτ₀'.ne', Real.dist_eq] using hδ₁ (lt_of_lt_of_le hdist (min_le_left _ _))
  rw [Real.dist_eq, inhomogLogObjective_eq_integral_clamped hμc τ,
    inhomogLogObjective_eq_integral_clamped hμc τ₀]
  have hint1 := integrable_of_bounded_continuous (μ : Measure ℝ)
    (continuous_clampedLogKernel hc hτ') (abs_clampedLogKernel_le hc hτ')
  have hint0 := integrable_of_bounded_continuous (μ : Measure ℝ)
    (continuous_clampedLogKernel hc hτ₀') (abs_clampedLogKernel_le hc hτ₀')
  rw [← integral_sub hint1 hint0]
  have hnorm_le : |∫ x, (clampedLogKernel c τ x - clampedLogKernel c τ₀ x) ∂(μ : Measure ℝ)| ≤
      ∫ x, |clampedLogKernel c τ x - clampedLogKernel c τ₀ x| ∂(μ : Measure ℝ) := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x ↦ clampedLogKernel c τ x - clampedLogKernel c τ₀ x)
  have hint_le : ∫ x, |clampedLogKernel c τ x - clampedLogKernel c τ₀ x| ∂(μ : Measure ℝ) ≤
      |Real.log (τ / τ₀)| := by
    simpa using integral_mono (hint1.sub hint0).abs (integrable_const _)
      (abs_clampedLogKernel_sub_le hc hτ' hτ₀')
  exact lt_of_le_of_lt (hnorm_le.trans hint_le) hlog_lt

/-- Right-hand boundary limit `inhomogLogObjective μ τ → -∞` as `τ → 0⁺` when `0 < c` and
`(μ : Measure ℝ) (Set.Iio c) = 0`. -/
theorem tendsto_inhomogLogObjective_nhdsGT_zero {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hc : 0 < c) (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) :
    Tendsto (inhomogLogObjective μ) (𝓝[>] 0) atBot := by
  let A : ℕ → Set ℝ := fun n ↦ Set.Iic ((n : ℝ) + c)
  have hA_mono : Monotone A := fun m n hmn x hx ↦
    hx.trans (by linarith [Nat.cast_le (α := ℝ).mpr hmn])
  have hA_union : ⋃ n : ℕ, A n = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, A, Set.mem_Iic]
    exact ⟨Nat.ceil (x - c), by linarith [Nat.le_ceil (x - c)]⟩
  have hA_lim : Tendsto (fun n : ℕ ↦ (μ : Measure ℝ) (A n)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop hA_mono (μ := (μ : Measure ℝ))
    rwa [hA_union, measure_univ] at h
  obtain ⟨n₀, hn₀⟩ :=
    (hA_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))).exists
  set K : ℝ := (n₀ : ℝ) + c
  have hcK : c ≤ K := by dsimp [K]; linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hK_pos : 0 < K := lt_of_lt_of_le hc hcK
  have hμK : (1 / 2 : ℝ) ≤ (μ : Measure ℝ).real (Set.Iic K) := by
    rw [measureReal_def]
    have hle := ENNReal.toReal_mono (measure_ne_top (μ : Measure ℝ) (Set.Iic K))
      (show (1 / 2 : ℝ≥0∞) < (μ : Measure ℝ) (Set.Iic K) from hn₀).le
    norm_num at hle; exact hle
  have hquot_gt : Tendsto (fun τ : ℝ ↦ K * τ / (1 + K * τ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun τ : ℝ ↦ K * τ / (1 + K * τ)) 0 :=
        ((continuous_const.mul continuous_id).continuousAt).div
          (continuous_const.add (continuous_const.mul continuous_id)).continuousAt (by simp)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hτ' : 0 < τ := hτ; exact div_pos (mul_pos hK_pos hτ') (by positivity)
  refine tendsto_atBot_mono' (𝓝[>] 0) ?_
    ((Real.tendsto_log_nhdsGT_zero.comp hquot_gt).const_mul_atBot (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ' : 0 < τ := hτ
  rw [inhomogLogObjective_eq_integral_clamped hμc τ]
  have hint := integrable_of_bounded_continuous (μ : Measure ℝ)
    (continuous_clampedLogKernel hc hτ') (abs_clampedLogKernel_le hc hτ')
  have hlogK_nonpos : Real.log (K * τ / (1 + K * τ)) ≤ 0 :=
    Real.log_nonpos (by positivity)
      (by rw [div_le_one (by positivity)]; linarith [mul_pos hK_pos hτ'])
  have hpt : ∀ x : ℝ, clampedLogKernel c τ x ≤
      (Set.Iic K).indicator (fun _ ↦ Real.log (K * τ / (1 + K * τ))) x := fun x ↦ by
    by_cases hx : x ∈ Set.Iic K
    · rw [Set.indicator_of_mem hx]; unfold clampedLogKernel
      have hmax_le : max x c ≤ K := max_le hx hcK
      have hmax_pos : 0 < max x c := lt_of_lt_of_le hc (le_max_right x c)
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · rw [Set.indicator_of_notMem hx]; exact (clampedLogKernel_bounds hc hτ' x).2
  have hle_ind := integral_mono hint ((integrable_const _).indicator measurableSet_Iic) hpt
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul] at hle_ind
  dsimp only [Function.comp_apply]; nlinarith

/-- Upper boundary limit `inhomogLogObjective μ τ → 0` as `τ → ∞` when `0 < c` and
`(μ : Measure ℝ) (Set.Iio c) = 0`. -/
theorem tendsto_inhomogLogObjective_atTop {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hc : 0 < c) (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) :
    Tendsto (inhomogLogObjective μ) atTop (𝓝 0) := by
  have hquot : Tendsto (fun τ : ℝ ↦ c * τ / (1 + c * τ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun τ : ℝ ↦ c / (τ⁻¹ + c)) atTop (𝓝 (c / (0 + c))) :=
      tendsto_const_nhds.div (tendsto_inv_atTop_zero.add tendsto_const_nhds) (by linarith)
    rw [zero_add, div_self hc.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ; field_simp [hτ.ne']
  have hlog_lo : Tendsto (fun τ : ℝ ↦ Real.log (c * τ / (1 + c * τ))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot; rwa [Real.log_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog_lo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [inhomogLogObjective_eq_integral_clamped hμc τ]
    simpa using integral_mono (integrable_const _)
      (integrable_of_bounded_continuous (μ : Measure ℝ)
        (continuous_clampedLogKernel hc hτ) (abs_clampedLogKernel_le hc hτ))
      fun x ↦ (clampedLogKernel_bounds hc hτ x).1
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    rw [inhomogLogObjective_eq_integral_clamped hμc τ]
    simpa using integral_mono
      (integrable_of_bounded_continuous (μ : Measure ℝ)
        (continuous_clampedLogKernel hc hτ) (abs_clampedLogKernel_le hc hτ))
      (integrable_const _) fun x ↦ (clampedLogKernel_bounds hc hτ x).2

/-- Existence and uniqueness of the positive solution `T_bar > 0` to
`inhomogLogObjective μ T_bar = -r` when `0 < c`, `(μ : Measure ℝ) (Set.Iio c) = 0`, and `0 < r`. -/
theorem existsUnique_inhomogLogObjective_eq_neg {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hc : 0 < c) (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) {r : ℝ} (hr : 0 < r) :
    ∃! T_bar : ℝ, 0 < T_bar ∧ inhomogLogObjective μ T_bar = -r := by
  obtain ⟨τ₁, hτ₁_lt, hτ₁_pos⟩ :=
    (((tendsto_inhomogLogObjective_nhdsGT_zero hc hμc).eventually_lt_atBot (-r)).and
      self_mem_nhdsWithin).exists
  have hτ₁_pos' : 0 < τ₁ := hτ₁_pos
  obtain ⟨τ₂, hτ₂_ge, hτ₂_gt⟩ := (eventually_ge_atTop τ₁ |>.and
    ((tendsto_inhomogLogObjective_atTop hc hμc).eventually
      (Ioi_mem_nhds (by linarith : -r < 0)))).exists
  have hcont : ContinuousOn (inhomogLogObjective μ) (Set.Icc τ₁ τ₂) :=
    (continuousOn_inhomogLogObjective hc hμc).mono fun x hx ↦ lt_of_lt_of_le hτ₁_pos' hx.1
  obtain ⟨T_bar, hT_mem, hT_eq⟩ :=
    intermediate_value_Icc hτ₂_ge hcont ⟨hτ₁_lt.le, le_of_lt hτ₂_gt⟩
  have hT_pos : 0 < T_bar := lt_of_lt_of_le hτ₁_pos' hT_mem.1
  refine ⟨T_bar, ⟨hT_pos, hT_eq⟩, fun T' ⟨hT'_pos, hT'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_inhomogLogObjective hc hμc).injOn hT'_pos hT_pos (hT'_eq.trans hT_eq.symm)

/-- Asymptotic critical unbinding time `T̄` solving `inhomogLogObjective μ T̄ = -r`, defined via
`sSup {τ : ℝ | 0 < τ ∧ inhomogLogObjective μ τ ≤ -r}`. -/
noncomputable def inhomogLimitCriticalTime (μ : ProbabilityMeasure ℝ) (r : ℝ) : ℝ :=
  sSup {τ : ℝ | 0 < τ ∧ inhomogLogObjective μ τ ≤ -r}

/-- Definitional unfolding of `inhomogLimitCriticalTime`. -/
theorem inhomogLimitCriticalTime_def (μ : ProbabilityMeasure ℝ) (r : ℝ) :
    inhomogLimitCriticalTime μ r = sSup {τ : ℝ | 0 < τ ∧ inhomogLogObjective μ τ ≤ -r} := rfl

private lemma inhomogLimitCriticalTime_eq_of_root {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hc : 0 < c) (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) {r T₀ : ℝ}
    (hT₀_pos : 0 < T₀) (hT₀_eq : inhomogLogObjective μ T₀ = -r) :
    inhomogLimitCriticalTime μ r = T₀ := by
  rw [inhomogLimitCriticalTime_def]
  set S : Set ℝ := {τ : ℝ | 0 < τ ∧ inhomogLogObjective μ τ ≤ -r}
  have hmem : T₀ ∈ S := ⟨hT₀_pos, hT₀_eq.le⟩
  have hbdd : ∀ τ ∈ S, τ ≤ T₀ := fun τ hτ ↦ by
    by_contra hgt; push Not at hgt
    linarith [strictMonoOn_inhomogLogObjective hc hμc hT₀_pos hτ.1 hgt, hτ.2, hT₀_eq]
  exact le_antisymm (csSup_le ⟨T₀, hmem⟩ hbdd) (le_csSup ⟨T₀, hbdd⟩ hmem)

/-- Positivity of `inhomogLimitCriticalTime μ r` when `0 < c`, `(μ : Measure ℝ) (Set.Iio c) = 0`,
and `0 < r`. -/
theorem inhomogLimitCriticalTime_pos {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hc : 0 < c) (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) {r : ℝ} (hr : 0 < r) :
    0 < inhomogLimitCriticalTime μ r := by
  obtain ⟨T₀, ⟨hT₀_pos, hT₀_eq⟩, _⟩ := existsUnique_inhomogLogObjective_eq_neg hc hμc hr
  rwa [inhomogLimitCriticalTime_eq_of_root hc hμc hT₀_pos hT₀_eq]

/-- Defining equation `inhomogLogObjective μ (inhomogLimitCriticalTime μ r) = -r` when `0 < c`,
`(μ : Measure ℝ) (Set.Iio c) = 0`, and `0 < r`. -/
theorem inhomogLimitCriticalTime_spec {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hc : 0 < c) (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) {r : ℝ} (hr : 0 < r) :
    inhomogLogObjective μ (inhomogLimitCriticalTime μ r) = -r := by
  obtain ⟨T₀, ⟨hT₀_pos, hT₀_eq⟩, _⟩ := existsUnique_inhomogLogObjective_eq_neg hc hμc hr
  rwa [inhomogLimitCriticalTime_eq_of_root hc hμc hT₀_pos hT₀_eq]

/-- Uniqueness characterization of `inhomogLimitCriticalTime μ r` among positive roots of
`inhomogLogObjective μ T_bar = -r` when `0 < c` and `(μ : Measure ℝ) (Set.Iio c) = 0`. -/
theorem inhomogLimitCriticalTime_unique {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hc : 0 < c) (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) {r T_bar : ℝ}
    (hT_pos : 0 < T_bar) (hT_eq : inhomogLogObjective μ T_bar = -r) :
    inhomogLimitCriticalTime μ r = T_bar :=
  inhomogLimitCriticalTime_eq_of_root hc hμc hT_pos hT_eq

private lemma tendsto_inv_mul_log_inhomogProb_array {b : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hb : ∀ N, ∀ k < N, c ≤ b N k) {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N (b N)) atTop (𝓝 μ))
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (inhomogProb N (b N) τ))
      atTop (𝓝 (inhomogLogObjective μ τ)) := by
  have hμc := measure_Iio_eq_zero_of_tendsto_inhomogEmpiricalProbMeasure_array hb hμ
  have hint_lim := tendsto_integral_of_bounded_continuous hμ
    (continuous_clampedLogKernel hc hτ) (abs_clampedLogKernel_le hc hτ)
  rw [← inhomogLogObjective_eq_integral_clamped hμc τ] at hint_lim
  refine hint_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [integral_inhomogEmpiricalProbMeasure hN, inhomogProb_def, Real.log_prod]
  · congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      unfold clampedLogKernel
      rw [max_eq_left (hb N k (Finset.mem_range.mp hk))]
  · intro k hk
    have hbk : 0 < b N k := lt_of_lt_of_le hc (hb N k (Finset.mem_range.mp hk))
    exact (by positivity : 0 < b N k * τ / (1 + b N k * τ)).ne'

/-- Convergence of the inhomogeneous critical unbinding time `inhomogCriticalTime N (M N) (b N)`
for a triangular array `{b N k}_{k < N}` to `inhomogLimitCriticalTime μ r` as `N → ∞` when
`M N → ∞`, `log (M N) / N → r > 0`, `0 < c ≤ b N k` for `k < N`, and
`inhomogEmpiricalProbMeasure N (b N)` converges weakly to `μ`. -/
theorem tendsto_inhomogCriticalTime_array {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    {r : ℝ} (hr : 0 < r)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 r))
    {b : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ N, ∀ k < N, c ≤ b N k)
    {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N (b N)) atTop (𝓝 μ)) :
    Tendsto (fun N : ℕ ↦ inhomogCriticalTime N (M N) (b N))
      atTop (𝓝 (inhomogLimitCriticalTime μ r)) := by
  have hμc := measure_Iio_eq_zero_of_tendsto_inhomogEmpiricalProbMeasure_array hb hμ
  set T_bar := inhomogLimitCriticalTime μ r
  have hT_pos : 0 < T_bar := inhomogLimitCriticalTime_pos hc hμc hr
  have hT_spec : inhomogLogObjective μ T_bar = -r := inhomogLimitCriticalTime_spec hc hμc hr
  have hb_pos : ∀ N, ∀ k < N, 0 < b N k := fun N k hk ↦ lt_of_lt_of_le hc (hb N k hk)
  have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N := by
    filter_upwards [hM.eventually_gt_atTop 1] with N hMN; exact_mod_cast hMN
  have hcrit_log : Tendsto
      (fun N : ℕ ↦
        (N : ℝ)⁻¹ * Real.log (inhomogProb N (b N) (inhomogCriticalTime N (M N) (b N))))
      atTop (𝓝 (-r)) := hlog.neg.congr' (by
    filter_upwards [eventually_ge_atTop 1, hMgt] with N hN hMN
    rw [eq_inv_of_mul_eq_one_right
      (mul_inhomogProb_inhomogCriticalTime_eq_one hN hMN (hb_pos N)), Real.log_inv]
    ring)
  have hcmp : ∀ {N : ℕ} (hN : 1 ≤ N) {τ₁ τ₂ : ℝ}, 0 < τ₁ → 0 < τ₂ →
      (N : ℝ)⁻¹ * Real.log (inhomogProb N (b N) τ₁) <
        (N : ℝ)⁻¹ * Real.log (inhomogProb N (b N) τ₂) →
      τ₁ < τ₂ := fun {N} hN {τ₁ τ₂} hτ₁ hτ₂ hlt ↦ by
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hlog_lt : Real.log (inhomogProb N (b N) τ₁) < Real.log (inhomogProb N (b N) τ₂) := by
      simpa [mul_inv_cancel_left₀ hN_pos.ne'] using mul_lt_mul_of_pos_left hlt hN_pos
    have hprob_lt := (Real.log_lt_log_iff (inhomogProb_pos hτ₁ (hb_pos N))
      (inhomogProb_pos hτ₂ (hb_pos N))).mp hlog_lt
    by_contra hge; push Not at hge
    linarith [monotoneOn_inhomogProb (N := N) (fun k hk ↦ (hb_pos N k hk).le)
      hτ₂.le hτ₁.le hge]
  rw [tendsto_order]; constructor
  · intro τ_lo hτ_lo
    rcases le_or_gt τ_lo 0 with hτ_lo_le | hτ_lo_pos
    · filter_upwards [eventually_ge_atTop 1, hMgt] with N hN hMN
      exact lt_of_le_of_lt hτ_lo_le (inhomogCriticalTime_pos hN hMN (hb_pos N))
    · have hobj_lt : inhomogLogObjective μ τ_lo < -r :=
        hT_spec ▸ strictMonoOn_inhomogLogObjective hc hμc hτ_lo_pos hT_pos hτ_lo
      filter_upwards [eventually_ge_atTop 1, hMgt,
        (tendsto_inv_mul_log_inhomogProb_array hc hb hμ hτ_lo_pos).eventually
          (Iio_mem_nhds (by linarith : inhomogLogObjective μ τ_lo <
            (inhomogLogObjective μ τ_lo + -r) / 2)),
        hcrit_log.eventually
          (Ioi_mem_nhds (by linarith : (inhomogLogObjective μ τ_lo + -r) / 2 < -r))]
        with N hN hMN hlt1 hlt2
      exact hcmp hN hτ_lo_pos (inhomogCriticalTime_pos hN hMN (hb_pos N)) (lt_trans hlt1 hlt2)
  · intro τ_hi hτ_hi
    have hτ_hi_pos : 0 < τ_hi := lt_trans hT_pos hτ_hi
    have hobj_gt : -r < inhomogLogObjective μ τ_hi :=
      hT_spec ▸ strictMonoOn_inhomogLogObjective hc hμc hT_pos hτ_hi_pos hτ_hi
    filter_upwards [eventually_ge_atTop 1, hMgt,
      hcrit_log.eventually
        (Iio_mem_nhds (by linarith : -r < (-r + inhomogLogObjective μ τ_hi) / 2)),
      (tendsto_inv_mul_log_inhomogProb_array hc hb hμ hτ_hi_pos).eventually
        (Ioi_mem_nhds (by linarith : (-r + inhomogLogObjective μ τ_hi) / 2 <
          inhomogLogObjective μ τ_hi))] with N hN hMN hlt1 hlt2
    exact hcmp hN (inhomogCriticalTime_pos hN hMN (hb_pos N)) hτ_hi_pos (lt_trans hlt1 hlt2)

/-- Convergence of the inhomogeneous critical unbinding time `inhomogCriticalTime N (M N) b` to
`inhomogLimitCriticalTime μ r` as `N → ∞` when `M N → ∞`, `log (M N) / N → r > 0`, `0 < c ≤ b k`,
and `inhomogEmpiricalProbMeasure N b` converges weakly to `μ`. -/
theorem tendsto_inhomogCriticalTime {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    {r : ℝ} (hr : 0 < r)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 r))
    {b : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ k, c ≤ b k)
    {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N b) atTop (𝓝 μ)) :
    Tendsto (fun N : ℕ ↦ inhomogCriticalTime N (M N) b)
      atTop (𝓝 (inhomogLimitCriticalTime μ r)) :=
  tendsto_inhomogCriticalTime_array hM hr hlog hc (fun _ k _ ↦ hb k) hμ

/-! ### Section 3: Universal Transition Profile and Asymptotic Scale Factor -/

/-- Asymptotic transition-scale factor
`D = ∫ x, (1 + inhomogLimitCriticalTime μ r * max x 0)⁻¹ dμ(x)` governing the `1 / N` transition
window of `inhomogMultiProb`. -/
noncomputable def inhomogScaleFactor (μ : ProbabilityMeasure ℝ) (r : ℝ) : ℝ :=
  ∫ x, (1 + inhomogLimitCriticalTime μ r * max x 0)⁻¹ ∂(μ : Measure ℝ)

/-- Definitional unfolding of `inhomogScaleFactor`. -/
theorem inhomogScaleFactor_def (μ : ProbabilityMeasure ℝ) (r : ℝ) :
    inhomogScaleFactor μ r =
      ∫ x, (1 + inhomogLimitCriticalTime μ r * max x 0)⁻¹ ∂(μ : Measure ℝ) := rfl

/-- When `μ` assigns zero mass to `(-∞, 0)`, `inhomogScaleFactor μ r` equals the set integral
`∫ x in Set.Ici 0, (1 + inhomogLimitCriticalTime μ r * x)⁻¹ dμ(x)`. -/
theorem inhomogScaleFactor_eq_setIntegral_Ici {μ : ProbabilityMeasure ℝ}
    (hμ0 : (μ : Measure ℝ) (Set.Iio 0) = 0) (r : ℝ) :
    inhomogScaleFactor μ r =
      ∫ x in Set.Ici (0 : ℝ), (1 + inhomogLimitCriticalTime μ r * x)⁻¹ ∂(μ : Measure ℝ) := by
  rw [inhomogScaleFactor_def]
  have hrestrict : ∫ x in Set.Ici (0 : ℝ),
      (1 + inhomogLimitCriticalTime μ r * max x 0)⁻¹ ∂(μ : Measure ℝ) =
      ∫ x, (1 + inhomogLimitCriticalTime μ r * max x 0)⁻¹ ∂(μ : Measure ℝ) := by
    refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hμ0
    push Not at hx; exact lt_of_not_ge hx.1
  rw [← hrestrict]
  exact setIntegral_congr_fun measurableSet_Ici fun x hx ↦ by rw [max_eq_left hx]

private lemma continuous_scaleKernel {T_bar : ℝ} (hT : 0 ≤ T_bar) :
    Continuous (fun x : ℝ ↦ (1 + T_bar * max x 0)⁻¹) := by
  have hden : Continuous fun x : ℝ ↦ 1 + T_bar * max x 0 :=
    continuous_const.add (continuous_const.mul (continuous_id.max continuous_const))
  exact hden.inv₀ fun x ↦ by linarith [mul_nonneg hT (le_max_right x 0)]

private lemma abs_scaleKernel_le_one {T_bar : ℝ} (hT : 0 ≤ T_bar) (x : ℝ) :
    |(1 + T_bar * max x 0)⁻¹| ≤ 1 := by
  have hge : 1 ≤ 1 + T_bar * max x 0 := by linarith [mul_nonneg hT (le_max_right x 0)]
  rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hge))]
  exact inv_le_one_of_one_le₀ hge

/-- Strict positivity `0 < inhomogScaleFactor μ r` when `0 < c`, `(μ : Measure ℝ) (Set.Iio c) = 0`,
and `0 < r`. -/
theorem inhomogScaleFactor_pos {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hc : 0 < c) (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) {r : ℝ} (hr : 0 < r) :
    0 < inhomogScaleFactor μ r := by
  rw [inhomogScaleFactor_def]
  have hT := (inhomogLimitCriticalTime_pos hc hμc hr).le
  have hint := integrable_of_bounded_continuous (μ : Measure ℝ)
    (continuous_scaleKernel hT) (abs_scaleKernel_le_one hT)
  have hpos_pt : ∀ x : ℝ, 0 < (1 + inhomogLimitCriticalTime μ r * max x 0)⁻¹ := fun x ↦
    inv_pos.mpr (by linarith [mul_nonneg hT (le_max_right x 0)])
  have hsupp : Function.support (fun x : ℝ ↦ (1 + inhomogLimitCriticalTime μ r * max x 0)⁻¹) =
      Set.univ := by ext x; exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ (hpos_pt x).ne'⟩
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ (hpos_pt x).le) hint, hsupp]; simp

/-- Strict upper bound `inhomogScaleFactor μ r < 1` when `0 < c`,
`(μ : Measure ℝ) (Set.Iio c) = 0`, and `0 < r`. -/
theorem inhomogScaleFactor_lt_one {μ : ProbabilityMeasure ℝ} {c : ℝ}
    (hc : 0 < c) (hμc : (μ : Measure ℝ) (Set.Iio c) = 0) {r : ℝ} (hr : 0 < r) :
    inhomogScaleFactor μ r < 1 := by
  rw [inhomogScaleFactor_def]
  set T_bar := inhomogLimitCriticalTime μ r
  have hT_pos : 0 < T_bar := inhomogLimitCriticalTime_pos hc hμc hr
  have hint := integrable_of_bounded_continuous (μ : Measure ℝ)
    (continuous_scaleKernel hT_pos.le) (abs_scaleKernel_le_one hT_pos.le)
  have hae : ∀ᵐ x ∂(μ : Measure ℝ), (1 + T_bar * max x 0)⁻¹ ≤ (1 + T_bar * c)⁻¹ := by
    filter_upwards [ae_mem_Ici_of_measure_Iio_eq_zero hμc] with x hx
    have hx_ge : c ≤ x := hx
    rw [max_eq_left (hc.le.trans hx_ge)]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hle : ∫ x, (1 + T_bar * max x 0)⁻¹ ∂(μ : Measure ℝ) ≤ (1 + T_bar * c)⁻¹ := by
    simpa using integral_mono_ae hint (integrable_const _) hae
  exact lt_of_le_of_lt hle (inv_lt_one_of_one_lt₀ (by linarith [mul_pos hT_pos hc]))

/-- Convergence of the empirical transition-scale average
`(1 / N) ∑_{k < N} (1 + inhomogCriticalTime N (M N) (b N) * b N k)⁻¹` for a triangular array
`{b N k}_{k < N}` to `inhomogScaleFactor μ r`. -/
theorem tendsto_inhomogScaleFactor_array {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    {r : ℝ} (hr : 0 < r)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 r))
    {b : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ N, ∀ k < N, c ≤ b N k)
    {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N (b N)) atTop (𝓝 μ)) :
    Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (1 + inhomogCriticalTime N (M N) (b N) * b N k)⁻¹)
      atTop (𝓝 (inhomogScaleFactor μ r)) := by
  have hμc := measure_Iio_eq_zero_of_tendsto_inhomogEmpiricalProbMeasure_array hb hμ
  set T_bar := inhomogLimitCriticalTime μ r
  have hT_pos : 0 < T_bar := inhomogLimitCriticalTime_pos hc hμc hr
  have hτ_lim := tendsto_inhomogCriticalTime_array hM hr hlog hc hb hμ
  have hfixed : Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (1 + T_bar * b N k)⁻¹)
      atTop (𝓝 (inhomogScaleFactor μ r)) := by
    have hint_lim := tendsto_integral_of_bounded_continuous hμ
      (continuous_scaleKernel hT_pos.le) (abs_scaleKernel_le_one hT_pos.le)
    rw [← inhomogScaleFactor_def] at hint_lim
    refine hint_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [integral_inhomogEmpiricalProbMeasure hN]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [max_eq_left (le_trans hc.le (hb N k (Finset.mem_range.mp hk)))]
  have hdiff : Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * (∑ k ∈ Finset.range N, (1 + inhomogCriticalTime N (M N) (b N) * b N k)⁻¹) -
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (1 + T_bar * b N k)⁻¹) atTop (𝓝 0) := by
    have herr : Tendsto (fun N : ℕ ↦ |T_bar - inhomogCriticalTime N (M N) (b N)| / T_bar)
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun N : ℕ ↦ T_bar - inhomogCriticalTime N (M N) (b N))
          atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := T_bar)).sub hτ_lim; rwa [sub_self] at h
      simpa using hsub.abs.div_const T_bar
    have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N := by
      filter_upwards [hM.eventually_gt_atTop 1] with N hMN; exact_mod_cast hMN
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [eventually_ge_atTop 1, hMgt] with N hN hMN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    set τN := inhomogCriticalTime N (M N) (b N)
    have hτN_pos : 0 < τN :=
      inhomogCriticalTime_pos hN hMN (fun k hk ↦ lt_of_lt_of_le hc (hb N k hk))
    rw [Real.norm_eq_abs, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr hN_pos)]
    have hsum_le : |∑ k ∈ Finset.range N, ((1 + τN * b N k)⁻¹ - (1 + T_bar * b N k)⁻¹)| ≤
        (N : ℝ) * (|T_bar - τN| / T_bar) := by
      have hterm : ∑ k ∈ Finset.range N, |(1 + τN * b N k)⁻¹ - (1 + T_bar * b N k)⁻¹| ≤
          ∑ _k ∈ Finset.range N, (|T_bar - τN| / T_bar) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hbk_pos : 0 < b N k := lt_of_lt_of_le hc (hb N k (Finset.mem_range.mp hk))
        have h1 : 0 < 1 + τN * b N k := by positivity
        have h2 : 0 < 1 + T_bar * b N k := by positivity
        have hsub_eq : (1 + τN * b N k)⁻¹ - (1 + T_bar * b N k)⁻¹ =
            (T_bar - τN) * b N k / ((1 + τN * b N k) * (1 + T_bar * b N k)) := by
          field_simp [h1.ne', h2.ne']; ring
        rw [hsub_eq, abs_div, abs_mul, abs_of_pos hbk_pos,
          abs_of_pos (mul_pos h1 h2), div_le_div_iff₀ (mul_pos h1 h2) hT_pos]
        have hden_ge : T_bar * b N k ≤ (1 + τN * b N k) * (1 + T_bar * b N k) := by
          nlinarith [mul_pos hτN_pos hbk_pos, mul_pos hT_pos hbk_pos]
        nlinarith [abs_nonneg (T_bar - τN)]
      simpa [Finset.sum_const, nsmul_eq_mul] using (Finset.abs_sum_le_sum_abs _ _).trans hterm
    exact (mul_le_mul_of_nonneg_left hsum_le (inv_pos.mpr hN_pos).le).trans_eq
      (inv_mul_cancel_left₀ hN_pos.ne' _)
  simpa using hdiff.add hfixed

/-- Convergence of the empirical transition-scale average
`(1 / N) ∑_{k < N} (1 + inhomogCriticalTime N (M N) b * b k)⁻¹` to `inhomogScaleFactor μ r`. -/
theorem tendsto_inhomogScaleFactor {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    {r : ℝ} (hr : 0 < r)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 r))
    {b : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ k, c ≤ b k)
    {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N b) atTop (𝓝 μ)) :
    Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (1 + inhomogCriticalTime N (M N) b * b k)⁻¹)
      atTop (𝓝 (inhomogScaleFactor μ r)) :=
  tendsto_inhomogScaleFactor_array hM hr hlog hc (fun _ k _ ↦ hb k) hμ

/-- Universal Gumbel transition profile for the multi-trial response probability in the
inhomogeneous KPR model for a triangular array `{b N k}_{k < N}`: when `M N → ∞`,
`log (M N) / N → r > 0`, `0 < c ≤ b N k` (`k < N`), and
`inhomogEmpiricalProbMeasure N (b N) → μ`, for every `ξ ∈ ℝ`,
`inhomogMultiProb N (M N) (b N) (τ̃_c * (1 + ξ / (N * D))) → 1 - exp (-exp ξ)`. -/
theorem tendsto_inhomogMultiProb_critical_array {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    {r : ℝ} (hr : 0 < r)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 r))
    {b : ℕ → ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ N, ∀ k < N, c ≤ b N k)
    {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N (b N)) atTop (𝓝 μ))
    (ξ : ℝ) :
    Tendsto (fun N : ℕ ↦
      inhomogMultiProb N (M N) (b N)
        (inhomogCriticalTime N (M N) (b N) *
          (1 + ξ / ((N : ℝ) * inhomogScaleFactor μ r))))
      atTop (𝓝 (1 - Real.exp (-Real.exp ξ))) := by
  have hμc := measure_Iio_eq_zero_of_tendsto_inhomogEmpiricalProbMeasure_array hb hμ
  set D := inhomogScaleFactor μ r
  have hD_pos : 0 < D := inhomogScaleFactor_pos hc hμc hr
  set x : ℝ := ξ / D
  have hx_eq : ∀ N : ℕ, ξ / ((N : ℝ) * D) = x / (N : ℝ) := fun N ↦ by
    dsimp [x]; rw [div_div, mul_comm]
  have hb_pos : ∀ N, ∀ k < N, 0 < b N k := fun N k hk ↦ lt_of_lt_of_le hc (hb N k hk)
  have hMgt : ∀ᶠ N : ℕ in atTop, 1 < M N := by
    filter_upwards [hM.eventually_gt_atTop 1] with N hMN; exact_mod_cast hMN
  have hxN_zero := tendsto_const_div_natCast_atTop |x|
  have hquad_zero := tendsto_const_div_natCast_atTop (4 * x ^ 2)
  let scaleSeq : ℕ → ℝ := fun N ↦
    (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (1 + inhomogCriticalTime N (M N) (b N) * b N k)⁻¹
  have hlin_lim : Tendsto (fun N : ℕ ↦ x * scaleSeq N) atTop (𝓝 ξ) := by
    have h := (tendsto_inhomogScaleFactor_array hM hr hlog hc hb hμ).const_mul x
    rwa [show x * D = ξ from div_mul_cancel₀ ξ hD_pos.ne'] at h
  let τ' : ℕ → ℝ := fun N ↦ inhomogCriticalTime N (M N) (b N) * (1 + ξ / ((N : ℝ) * D))
  have hlog_MG : Tendsto (fun N : ℕ ↦ Real.log ((M N : ℝ) * inhomogProb N (b N) (τ' N)))
      atTop (𝓝 ξ) := by
    have hrem : Tendsto (fun N : ℕ ↦
        Real.log ((M N : ℝ) * inhomogProb N (b N) (τ' N)) - x * scaleSeq N) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hquad_zero
      filter_upwards [eventually_ge_atTop 1, hMgt,
        hxN_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN hMN hxN_lt
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hxN_half : |x / (N : ℝ)| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hN_pos]; exact le_of_lt hxN_lt
      have h1xN_pos : 0 < 1 + x / (N : ℝ) := by linarith [(abs_le.mp hxN_half).1]
      set τN := inhomogCriticalTime N (M N) (b N)
      have hτN_pos : 0 < τN := inhomogCriticalTime_pos hN hMN (hb_pos N)
      have hM_inv : (M N : ℝ) = (inhomogProb N (b N) τN)⁻¹ :=
        eq_inv_of_mul_eq_one_left
          (mul_inhomogProb_inhomogCriticalTime_eq_one hN hMN (hb_pos N))
      let θ : ℕ → ℝ := fun k ↦ b N k * τN / (1 + b N k * τN)
      have hθ_pos : ∀ k < N, 0 < θ k := fun k hk ↦ by
        dsimp [θ]; have := hb_pos N k hk; positivity
      have hθ_lt_one : ∀ k < N, θ k < 1 := fun k hk ↦ by
        dsimp [θ]; have hbk := hb_pos N k hk
        rw [div_lt_one (by positivity)]; linarith [mul_pos hbk hτN_pos]
      have habs_u : ∀ k < N, |x / (N : ℝ) * θ k| ≤ 1 / 2 := fun k hk ↦ by
        rw [abs_mul, abs_of_pos (hθ_pos k hk)]
        exact (mul_le_mul_of_nonneg_left (hθ_lt_one k hk).le (abs_nonneg _)).trans
          (by simpa using hxN_half)
      have h1u_pos : ∀ k < N, 0 < 1 + x / (N : ℝ) * θ k := fun k hk ↦ by
        linarith [(abs_le.mp (habs_u k hk)).1]
      have hprod_eq : (M N : ℝ) * inhomogProb N (b N) (τ' N) =
          ∏ k ∈ Finset.range N, (1 + x / (N : ℝ)) / (1 + x / (N : ℝ) * θ k) := by
        dsimp [τ']
        rw [hx_eq N, hM_inv, inhomogProb_def, inhomogProb_def, ← Finset.prod_inv_distrib,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hk' : k < N := Finset.mem_range.mp hk
        have hbk := hb_pos N k hk'
        have h1 : 1 + b N k * τN ≠ 0 := by positivity
        have h2 : 1 + b N k * (τN * (1 + x / (N : ℝ))) ≠ 0 := by positivity
        dsimp [θ]; field_simp [hbk.ne', hτN_pos.ne', h1, h2, (h1u_pos k hk').ne']; ring
      have hlog_decomp : Real.log ((M N : ℝ) * inhomogProb N (b N) (τ' N)) =
          (N : ℝ) * Real.log (1 + x / (N : ℝ)) -
            ∑ k ∈ Finset.range N, Real.log (1 + x / (N : ℝ) * θ k) := by
        rw [hprod_eq, Real.log_prod fun k hk ↦
          (div_pos h1xN_pos (h1u_pos k (Finset.mem_range.mp hk))).ne']
        rw [Finset.sum_congr rfl fun k hk ↦
            Real.log_div h1xN_pos.ne' (h1u_pos k (Finset.mem_range.mp hk)).ne',
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hlin_decomp : x * scaleSeq N =
          (N : ℝ) * (x / (N : ℝ)) - ∑ k ∈ Finset.range N, (x / (N : ℝ) * θ k) := by
        have hscale_eq : scaleSeq N = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (1 + τN * b N k)⁻¹ := rfl
        rw [hscale_eq]; dsimp [θ]
        have h1θ : ∀ k ∈ Finset.range N,
            (1 + τN * b N k)⁻¹ = 1 - b N k * τN / (1 + b N k * τN) := fun k hk ↦ by
          have hbk := hb_pos N k (Finset.mem_range.mp hk)
          field_simp [(by positivity : 1 + b N k * τN ≠ 0),
            (by positivity : 1 + τN * b N k ≠ 0)]; ring
        rw [Finset.sum_congr rfl h1θ]
        rw [show (N : ℝ) * (x / (N : ℝ)) = ∑ _k ∈ Finset.range N, (x / (N : ℝ)) by
          simp [Finset.sum_const, nsmul_eq_mul], ← Finset.sum_sub_distrib]
        have hsum_eq : ∑ k ∈ Finset.range N,
              (x / (N : ℝ) - x / (N : ℝ) * (b N k * τN / (1 + b N k * τN))) =
            (x / (N : ℝ)) * ∑ k ∈ Finset.range N, (1 - b N k * τN / (1 + b N k * τN)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum_eq]; ring
      rw [Real.norm_eq_abs, hlog_decomp, hlin_decomp]
      have hrearr : (N : ℝ) * Real.log (1 + x / (N : ℝ)) -
            (∑ k ∈ Finset.range N, Real.log (1 + x / (N : ℝ) * θ k)) -
            ((N : ℝ) * (x / (N : ℝ)) - ∑ k ∈ Finset.range N, (x / (N : ℝ) * θ k)) =
          (N : ℝ) * (Real.log (1 + x / (N : ℝ)) - x / (N : ℝ)) -
            ∑ k ∈ Finset.range N,
              (Real.log (1 + x / (N : ℝ) * θ k) - x / (N : ℝ) * θ k) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hrearr]
      have hb1 : |(N : ℝ) * (Real.log (1 + x / (N : ℝ)) - x / (N : ℝ))| ≤
          2 * x ^ 2 / (N : ℝ) := by
        rw [abs_mul, abs_of_pos hN_pos]
        exact (mul_le_mul_of_nonneg_left (abs_log_one_add_sub_self_le hxN_half) hN_pos.le).trans_eq
          (by field_simp [hN_pos.ne'])
      have hb2 : |∑ k ∈ Finset.range N,
          (Real.log (1 + x / (N : ℝ) * θ k) - x / (N : ℝ) * θ k)| ≤ 2 * x ^ 2 / (N : ℝ) := by
        have hterm : ∑ k ∈ Finset.range N,
            |Real.log (1 + x / (N : ℝ) * θ k) - x / (N : ℝ) * θ k| ≤
            ∑ _k ∈ Finset.range N, (2 * (x / (N : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk' : k < N := Finset.mem_range.mp hk
          have hq := abs_log_one_add_sub_self_le (habs_u k hk')
          have hθ2 : (θ k) ^ 2 ≤ 1 := pow_le_one₀ (hθ_pos k hk').le (hθ_lt_one k hk').le
          rw [mul_pow] at hq; nlinarith [sq_nonneg (x / (N : ℝ))]
        exact ((Finset.abs_sum_le_sum_abs _ _).trans hterm).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_pos.ne'])
      exact (abs_sub_le_abs_add_abs
        ((N : ℝ) * (Real.log (1 + x / (N : ℝ)) - x / (N : ℝ)))
        (∑ k ∈ Finset.range N, (Real.log (1 + x / (N : ℝ) * θ k) - x / (N : ℝ) * θ k))).trans
        ((add_le_add hb1 hb2).trans_eq (by ring))
    simpa using hrem.add hlin_lim
  have hMG : Tendsto (fun N : ℕ ↦ (M N : ℝ) * inhomogProb N (b N) (τ' N))
      atTop (𝓝 (Real.exp ξ)) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hlog_MG).congr' ?_
    filter_upwards [eventually_ge_atTop 1, hMgt,
      hxN_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with N hN hMN hxN_lt
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hxN_half : |x / (N : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hN_pos]; exact le_of_lt hxN_lt
    have h1xN_pos : 0 < 1 + x / (N : ℝ) := by linarith [(abs_le.mp hxN_half).1]
    have hτ'_pos : 0 < τ' N := by
      dsimp [τ']; rw [hx_eq N]
      exact mul_pos (inhomogCriticalTime_pos hN hMN (hb_pos N)) h1xN_pos
    exact Real.exp_log (mul_pos (by positivity) (inhomogProb_pos hτ'_pos (hb_pos N)))
  have hneg : Tendsto (fun N : ℕ ↦ (M N : ℝ) * (-inhomogProb N (b N) (τ' N)))
      atTop (𝓝 (-Real.exp ξ)) := by simpa [mul_neg] using hMG.neg
  refine ((tendsto_one_add_pow_exp_aux hM hneg).const_sub 1).congr fun N ↦ ?_
  rw [inhomogMultiProb_def, ← sub_eq_add_neg]

/-- Universal Gumbel transition profile for the multi-trial response probability in the
inhomogeneous KPR model: when `M N → ∞`, `log (M N) / N → r > 0`, `0 < c ≤ b k`, and
`inhomogEmpiricalProbMeasure N b → μ`, for every `ξ ∈ ℝ`,
`inhomogMultiProb N (M N) b (τ̃_c * (1 + ξ / (N * D))) → 1 - exp (-exp ξ)`. -/
theorem tendsto_inhomogMultiProb_critical {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop)
    {r : ℝ} (hr : 0 < r)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 r))
    {b : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hb : ∀ k, c ≤ b k)
    {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N b) atTop (𝓝 μ))
    (ξ : ℝ) :
    Tendsto (fun N : ℕ ↦
      inhomogMultiProb N (M N) b
        (inhomogCriticalTime N (M N) b *
          (1 + ξ / ((N : ℝ) * inhomogScaleFactor μ r))))
      atTop (𝓝 (1 - Real.exp (-Real.exp ξ))) :=
  tendsto_inhomogMultiProb_critical_array hM hr hlog hc (fun _ k _ ↦ hb k) hμ ξ

/-- Homogeneous specialization at `Measure.dirac 1`: for `0 < r`,
`inhomogLimitCriticalTime ⟨Measure.dirac 1, _⟩ r = (exp r - 1)⁻¹`. -/
theorem inhomogLimitCriticalTime_dirac_one {r : ℝ} (hr : 0 < r) :
    inhomogLimitCriticalTime ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩ r =
      (Real.exp r - 1)⁻¹ := by
  let μ : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩
  have hμ1 : (μ : Measure ℝ) (Set.Iio 1) = 0 := by
    dsimp [μ]; rw [Measure.dirac_apply' 1 measurableSet_Iio]; simp
  have hexp_gt : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
  have hT_pos : 0 < (Real.exp r - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hexp_gt)
  have hobj : inhomogLogObjective μ (Real.exp r - 1)⁻¹ = -r := by
    rw [inhomogLogObjective_def]; dsimp [μ]; rw [integral_dirac]
    have hsub_ne : Real.exp r - 1 ≠ 0 := (sub_pos.mpr hexp_gt).ne'
    have hquot : 1 * (Real.exp r - 1)⁻¹ / (1 + 1 * (Real.exp r - 1)⁻¹) = Real.exp (-r) := by
      rw [Real.exp_neg]
      field_simp [hsub_ne, (by positivity : 1 + 1 * (Real.exp r - 1)⁻¹ ≠ 0),
        (Real.exp_pos r).ne']; ring
    rw [hquot, Real.log_exp]
  exact inhomogLimitCriticalTime_unique zero_lt_one hμ1 hT_pos hobj

/-- Homogeneous specialization at `Measure.dirac 1`: for `0 < r`,
`inhomogScaleFactor ⟨Measure.dirac 1, _⟩ r = 1 - exp (-r)`. -/
theorem inhomogScaleFactor_dirac_one {r : ℝ} (hr : 0 < r) :
    inhomogScaleFactor
      (⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ) r =
      1 - Real.exp (-r) := by
  let μ : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩
  change inhomogScaleFactor μ r = 1 - Real.exp (-r)
  have hT : inhomogLimitCriticalTime μ r = (Real.exp r - 1)⁻¹ :=
    inhomogLimitCriticalTime_dirac_one hr
  have hcoe : (μ : Measure ℝ) = Measure.dirac 1 := rfl
  rw [inhomogScaleFactor_def, hT, hcoe, integral_dirac, max_eq_left zero_le_one, mul_one,
    Real.exp_neg]
  have hexp_gt : 1 < Real.exp r := Real.one_lt_exp_iff.mpr hr
  have hsub_ne : Real.exp r - 1 ≠ 0 := (sub_pos.mpr hexp_gt).ne'
  have hden : 1 + (Real.exp r - 1)⁻¹ ≠ 0 := by
    have : 0 < (Real.exp r - 1)⁻¹ := inv_pos.mpr (sub_pos.mpr hexp_gt); linarith
  field_simp [hsub_ne, hden, (Real.exp_pos r).ne']; ring

/-- Counterexample to the literal equality `D = μ([0, ∞))`: for `b ≡ 1`, `M N = 2 ^ N`
(`r = log 2 > 0`), and `μ = Measure.dirac 1`, `((μ : Measure ℝ) (Set.Ici 0)).toReal = 1`, yet the
empirical scale average `(1 / N) ∑_{k < N} (1 + τ̃_c * b_k)⁻¹` converges to `1 / 2 ≠ 1`, and
evaluating `inhomogMultiProb N (M N) b (τ̃_c * (1 + ξ / (N * 1)))` at `ξ = 1` converges to
`1 - exp (-exp (1 / 2)) ≠ 1 - exp (-exp 1)`. -/
theorem inhomogScaleFactor_literal_counterexample :
    let b : ℕ → ℝ := fun _ ↦ 1
    let M : ℕ → ℕ := fun N ↦ 2 ^ N
    let μ : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩
    Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop ∧
    Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 (Real.log 2)) ∧
    Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N b) atTop (𝓝 μ) ∧
    ((μ : Measure ℝ) (Set.Ici 0)).toReal = 1 ∧
    Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (1 + inhomogCriticalTime N (M N) b * b k)⁻¹)
      atTop (𝓝 (1 / 2 : ℝ)) ∧
    (1 / 2 : ℝ) ≠ ((μ : Measure ℝ) (Set.Ici 0)).toReal ∧
    Tendsto (fun N : ℕ ↦
      inhomogMultiProb N (M N) b
        (inhomogCriticalTime N (M N) b * (1 + 1 / ((N : ℝ) * 1))))
      atTop (𝓝 (1 - Real.exp (-Real.exp (1 / 2)))) ∧
    1 - Real.exp (-Real.exp (1 / 2)) ≠ 1 - Real.exp (-Real.exp 1) := by
  intro b M μ
  obtain ⟨hM_top, hlog⟩ := tendsto_two_pow_and_log_div
  have hμ_eq : ∀ N : ℕ, inhomogEmpiricalProbMeasure N b = μ := fun N ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    cases N with
    | zero => simp [μ]
    | succ m =>
      rw [coe_inhomogEmpiricalProbMeasure (Nat.succ_pos m)]
      ext s _hs; rw [inhomogEmpiricalMeasure_apply]; dsimp [b, μ]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
          (ENNReal.natCast_ne_top (m + 1)), one_mul]
  have hμ_lim : Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N b) atTop (𝓝 μ) := by
    simp [hμ_eq]
  have hμ_Ici : ((μ : Measure ℝ) (Set.Ici 0)).toReal = 1 := by
    dsimp [μ]
    rw [Measure.dirac_apply' 1 measurableSet_Ici, Set.indicator_of_mem (by norm_num : (0 : ℝ) ≤ 1)]
    simp
  have hr_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hD_val : inhomogScaleFactor μ (Real.log 2) = 1 / 2 := by
    dsimp [μ]; rw [inhomogScaleFactor_dirac_one hr_pos, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have hscale_lim : Tendsto (fun N : ℕ ↦
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (1 + inhomogCriticalTime N (M N) b * b k)⁻¹)
      atTop (𝓝 (1 / 2 : ℝ)) :=
    hD_val ▸ tendsto_inhomogScaleFactor hM_top hr_pos hlog zero_lt_one (fun _ ↦ le_rfl) hμ_lim
  have htrans : Tendsto (fun N : ℕ ↦
      inhomogMultiProb N (M N) b
        (inhomogCriticalTime N (M N) b * (1 + 1 / ((N : ℝ) * 1))))
      atTop (𝓝 (1 - Real.exp (-Real.exp (1 / 2)))) := by
    have hgen := tendsto_inhomogMultiProb_critical hM_top hr_pos hlog zero_lt_one
      (fun _ ↦ le_rfl) hμ_lim (1 / 2)
    rw [hD_val] at hgen
    exact hgen.congr fun N ↦ by congr 2; ring
  have hval_ne : 1 - Real.exp (-Real.exp (1 / 2)) ≠ 1 - Real.exp (-Real.exp 1) := fun heq ↦ by
    have h1 : Real.exp (-Real.exp (1 / 2)) = Real.exp (-Real.exp 1) := by linarith
    have h2 : (1 / 2 : ℝ) = 1 := Real.exp_injective (neg_inj.mp (Real.exp_injective h1))
    norm_num at h2
  exact ⟨hM_top, hlog, hμ_lim, hμ_Ici, hscale_lim, by rw [hμ_Ici]; norm_num, htrans, hval_ne⟩

private lemma inhomogEmpiricalProbMeasure_const_one (N : ℕ) :
    inhomogEmpiricalProbMeasure N (fun _ ↦ 1) =
      (⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure ℝ) := by
  apply ProbabilityMeasure.toMeasure_injective
  cases N with
  | zero => simp
  | succ m =>
    rw [coe_inhomogEmpiricalProbMeasure (Nat.succ_pos m)]
    ext s _hs; rw [inhomogEmpiricalMeasure_apply]; dsimp
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
        (ENNReal.natCast_ne_top (m + 1)), one_mul]

/-- Counterexample showing that even when `0 < b N k` for all `N, k` and
`inhomogEmpiricalProbMeasure N (b N)` converges weakly to a probability measure `μ` with NO atom
at `0` (`(μ : Measure ℝ) {0} = 0`), `inhomogCriticalTime N (M N) (b N)` can fail to converge to
`inhomogLimitCriticalTime μ β` without a uniform positive lower bound `0 < c ≤ b N k`: for
`b N k := if k = 0 then Real.exp (-2 * Real.log 2 * N) else 1`, `M N := 2 ^ N`, `β := Real.log 2`,
and `μ := δ_1`, one has `(μ : Measure ℝ) {0} = 0`, `inhomogEmpiricalProbMeasure N (b N) → δ_1`,
and `inhomogLimitCriticalTime μ β = 1`, yet `inhomogCriticalTime N (M N) (b N) → ∞`. -/
theorem inhomogCriticalTime_no_atom_counterexample :
    let β : ℝ := Real.log 2
    let b : ℕ → ℕ → ℝ := fun N k ↦ if k = 0 then Real.exp (-2 * β * (N : ℝ)) else 1
    let M : ℕ → ℕ := fun N ↦ 2 ^ N
    let μ : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩
    0 < β ∧
    (∀ N k, 0 < b N k) ∧
    Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop ∧
    Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 β) ∧
    (μ : Measure ℝ) {0} = 0 ∧
    Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N (b N)) atTop (𝓝 μ) ∧
    inhomogLimitCriticalTime μ β = 1 ∧
    Tendsto (fun N : ℕ ↦ inhomogCriticalTime N (M N) (b N)) atTop atTop ∧
    ¬ Tendsto (fun N : ℕ ↦ inhomogCriticalTime N (M N) (b N))
      atTop (𝓝 (inhomogLimitCriticalTime μ β)) := by
  intro β b M μ
  have hβ_pos : 0 < β := Real.log_pos one_lt_two
  have hb_pos : ∀ N k, 0 < b N k := fun N k ↦ by
    dsimp only [b]; split_ifs; exacts [Real.exp_pos _, zero_lt_one]
  obtain ⟨hM_top, hlog⟩ := tendsto_two_pow_and_log_div
  have hμ_zero : (μ : Measure ℝ) {0} = 0 := by
    dsimp only [μ]; rw [ProbabilityMeasure.coe_mk,
      Measure.dirac_apply' 1 (measurableSet_singleton 0)]
    simp
  have hμ_lim : Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N (b N)) atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
    rw [show ∫ x, f x ∂(μ : Measure ℝ) = f 1 by dsimp only [μ]; simp]
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * f (b N 0)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const ‖f‖)
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm (b N 0)) (inv_nonneg.mpr hN_pos.le)
    have h2 : Tendsto (fun N : ℕ ↦ (1 - (N : ℝ)⁻¹) * f 1) atTop (𝓝 (f 1)) := by
      have hsub : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (N : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa using hsub.mul_const (f 1)
    have hsum := h1.add h2
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr hN
    rw [integral_inhomogEmpiricalProbMeasure hN,
      ← Finset.add_sum_erase (Finset.range N) (fun k ↦ f (b N k)) h0_mem]
    have herase : ∑ k ∈ (Finset.range N).erase 0, f (b N k) = ((N - 1 : ℕ) : ℝ) * f 1 := by
      have hcongr : ∑ k ∈ (Finset.range N).erase 0, f (b N k) =
          ∑ _k ∈ (Finset.range N).erase 0, f 1 :=
        Finset.sum_congr rfl fun k hk ↦ by simp [b, Finset.ne_of_mem_erase hk]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem h0_mem, Finset.card_range,
        nsmul_eq_mul]
    rw [herase, Nat.cast_sub hN, Nat.cast_one]; field_simp [hN_pos.ne']
  have hTbar : inhomogLimitCriticalTime μ β = 1 := by
    dsimp only [μ, β]; rw [inhomogLimitCriticalTime_dirac_one hβ_pos, Real.exp_log two_pos]
    norm_num
  have hcrit_top : Tendsto (fun N : ℕ ↦ inhomogCriticalTime N (M N) (b N)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hβ_pos))
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hMN : 1 < M N := by
      dsimp only [M]; have : 2 ^ 1 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN; omega
    set τN := inhomogCriticalTime N (M N) (b N)
    have hτN_pos : 0 < τN := inhomogCriticalTime_pos hN hMN (fun k _ ↦ hb_pos N k)
    have hcrit_eq := mul_inhomogProb_inhomogCriticalTime_eq_one hN hMN (fun k _ ↦ hb_pos N k)
    have hprob_le : inhomogProb N (b N) τN ≤ b N 0 * τN := by
      rw [inhomogProb_def, ← Finset.mul_prod_erase (Finset.range N) _ (Finset.mem_range.mpr hN)]
      have hfac0 : b N 0 * τN / (1 + b N 0 * τN) ≤ b N 0 * τN :=
        div_le_self (by positivity) (by linarith [mul_pos (hb_pos N 0) hτN_pos])
      have hrest_nn : 0 ≤ ∏ k ∈ (Finset.range N).erase 0, b N k * τN / (1 + b N k * τN) :=
        Finset.prod_nonneg fun k _ ↦ by have := hb_pos N k; positivity
      have hrest_le : ∏ k ∈ (Finset.range N).erase 0, b N k * τN / (1 + b N k * τN) ≤ 1 := by
        refine Finset.prod_le_one₀
          (fun k _ ↦ by have := hb_pos N k; positivity) fun k _ ↦ ?_
        have hbk := hb_pos N k; rw [div_le_one (by positivity)]; linarith [mul_pos hbk hτN_pos]
      exact (mul_le_mul hfac0 hrest_le hrest_nn (by positivity)).trans_eq (mul_one _)
    have hMb0 : (M N : ℝ) * b N 0 = Real.exp (-(β * (N : ℝ))) := by
      have hM_exp : (M N : ℝ) = Real.exp (β * (N : ℝ)) := by
        dsimp only [M, β]
        rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]
      rw [hM_exp, show b N 0 = Real.exp (-2 * β * (N : ℝ)) by simp [b], ← Real.exp_add]
      congr 1; ring
    have hle_prod : 1 ≤ Real.exp (-(β * (N : ℝ))) * τN := by
      calc (1 : ℝ) = (M N : ℝ) * inhomogProb N (b N) τN := hcrit_eq.symm
        _ ≤ (M N : ℝ) * (b N 0 * τN) := mul_le_mul_of_nonneg_left hprob_le (by positivity)
        _ = Real.exp (-(β * (N : ℝ))) * τN := by rw [← mul_assoc, hMb0]
    calc Real.exp (β * (N : ℝ)) = Real.exp (β * (N : ℝ)) * 1 := (mul_one _).symm
      _ ≤ Real.exp (β * (N : ℝ)) * (Real.exp (-(β * (N : ℝ))) * τN) :=
          mul_le_mul_of_nonneg_left hle_prod (Real.exp_pos _).le
      _ = τN := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hno_lim : ¬ Tendsto (fun N : ℕ ↦ inhomogCriticalTime N (M N) (b N))
      atTop (𝓝 (inhomogLimitCriticalTime μ β)) := fun hlim ↦ by
    obtain ⟨N, h1, h2⟩ := ((hcrit_top.eventually_gt_atTop 2).and
      (hlim.eventually (Iio_mem_nhds (by linarith [hTbar] :
        inhomogLimitCriticalTime μ β < 2)))).exists
    linarith [show inhomogCriticalTime N (M N) (b N) < 2 from h2]
  exact ⟨hβ_pos, hb_pos, hM_top, hlog, hμ_zero, hμ_lim, hTbar, hcrit_top, hno_lim⟩

/-- Unconditional non-vacuity witness for the Section 9 triangular-array limit theorems:
`b N k ≡ 1`, `c = 1`, `M N = 2 ^ N`, `β = log 2`, `μ = δ_1`, `Tbar = 1`, `ξ = 0` satisfy all
joint hypotheses and limit conclusions of `tendsto_inhomogCriticalTime_array`,
`tendsto_inhomogScaleFactor_array`, and `tendsto_inhomogMultiProb_critical_array`. -/
theorem exists_inhomogCritical_witness :
    ∃ (b : ℕ → ℕ → ℝ) (c : ℝ) (M : ℕ → ℕ) (β : ℝ) (μ : ProbabilityMeasure ℝ) (Tbar ξ : ℝ),
      Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop ∧
      0 < β ∧
      Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 β) ∧
      0 < c ∧
      (∀ N, ∀ k < N, c ≤ b N k) ∧
      Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N (b N)) atTop (𝓝 μ) ∧
      (μ : Measure ℝ) (Set.Iio c) = 0 ∧
      0 < Tbar ∧
      inhomogLogObjective μ Tbar = -β ∧
      inhomogLimitCriticalTime μ β = Tbar ∧
      Tendsto (fun N : ℕ ↦ inhomogCriticalTime N (M N) (b N)) atTop (𝓝 Tbar) ∧
      Tendsto (fun N : ℕ ↦
        (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (1 + inhomogCriticalTime N (M N) (b N) * b N k)⁻¹)
        atTop (𝓝 (inhomogScaleFactor μ β)) ∧
      Tendsto (fun N : ℕ ↦
        inhomogMultiProb N (M N) (b N)
          (inhomogCriticalTime N (M N) (b N) *
            (1 + ξ / ((N : ℝ) * inhomogScaleFactor μ β))))
        atTop (𝓝 (1 - Real.exp (-Real.exp ξ))) := by
  let b : ℕ → ℕ → ℝ := fun _ _ ↦ 1
  let c : ℝ := 1
  let M : ℕ → ℕ := fun N ↦ 2 ^ N
  let β : ℝ := Real.log 2
  let μ : ProbabilityMeasure ℝ := ⟨Measure.dirac 1, Measure.dirac.isProbabilityMeasure⟩
  let Tbar : ℝ := 1
  let ξ : ℝ := 0
  obtain ⟨hM, hlog⟩ := tendsto_two_pow_and_log_div
  have hβ : 0 < β := Real.log_pos one_lt_two
  have hc : 0 < c := zero_lt_one
  have hb : ∀ N, ∀ k < N, c ≤ b N k := fun _ _ _ ↦ le_rfl
  have hμ : Tendsto (fun N : ℕ ↦ inhomogEmpiricalProbMeasure N (b N)) atTop (𝓝 μ) := by
    simpa [b, μ, inhomogEmpiricalProbMeasure_const_one] using tendsto_const_nhds
  have hμc : (μ : Measure ℝ) (Set.Iio c) = 0 :=
    measure_Iio_eq_zero_of_tendsto_inhomogEmpiricalProbMeasure_array hb hμ
  have hT_lim : inhomogLimitCriticalTime μ β = Tbar := by
    dsimp only [μ, β, Tbar]; rw [inhomogLimitCriticalTime_dirac_one hβ, Real.exp_log two_pos]
    norm_num
  have hT_spec : inhomogLogObjective μ Tbar = -β :=
    hT_lim ▸ inhomogLimitCriticalTime_spec hc hμc hβ
  exact ⟨b, c, M, β, μ, Tbar, ξ, hM, hβ, hlog, hc, hb, hμ, hμc, zero_lt_one, hT_spec, hT_lim,
    hT_lim ▸ tendsto_inhomogCriticalTime_array hM hβ hlog hc hb hμ,
    tendsto_inhomogScaleFactor_array hM hβ hlog hc hb hμ,
    tendsto_inhomogMultiProb_critical_array hM hβ hlog hc hb hμ ξ⟩

end Papers.arxiv_2405_10580
