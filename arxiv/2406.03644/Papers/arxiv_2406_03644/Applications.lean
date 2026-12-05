module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "On Exponential
   Convergence of Random Variables", arXiv:2406.03644, https://arxiv.org/abs/2406.03644, DOI:
   https://doi.org/10.4064/am2540-7-2024. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03644.HittingTimes

import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Applications to Optimization, Risk-Sensitive Control, and Estimation

This module formalizes Section 3 of Dawid Tarłowski, *On Exponential Convergence
of Random Variables* (`arXiv:2406.03644`), applying the general rate and hitting-time theorems
from `ConvergenceRate` and `HittingTimes` to three domains:

1. **Optimization** (Subsection 3.1): trajectory rate, tail-probability rate, integrability, and
   logarithmic growth rate of expected $\varepsilon$-sublevel hitting times
   $\tau_\varepsilon = \inf\{t \in \mathbb{N} \colon f(X_t) < f_{\min} + \varepsilon\}$ for a
   measurable objective $f : K \to \mathbb{R}$ attaining its global minimum $f_{\min}$
   (`IsLeast (Set.range f) f_min`) on a measurable space $K$ (specializing to a metric space
   $(K, d)$ with its Borel $\sigma$-algebra).
2. **Risk-sensitive stochastic control** (Subsection 3.2): the long-run risk-sensitive growth
   criterion $C_\gamma = \liminf_{t \to \infty} \frac{1}{t \gamma} \log \mathbb{E}[W_t^\gamma]$ for
   a positive wealth process $W_t : \Omega \to (0, \infty)$ with risk-aversion parameter
   $\gamma < 0$, its almost-sure log-growth lower bound $\liminf_{t \to \infty} t^{-1} \log W_t \ge
   C_\gamma$, integrability and logarithmic growth $\limsup_{b \to \infty} \mathbb{E}[T_b] / \log b
   \le 1 / C_\gamma$ of barrier hitting times $T_b = \inf\{t \in \mathbb{N} \colon W_t > b\}$
   when $C_\gamma > 0$, the Lyapunov moment inequality $\mathbb{E}[X_t^{p_1}]^{1/p_1} \le
   \mathbb{E}[X_t^{p_2}]^{1/p_2}$, monotonicity of $\gamma \mapsto C_\gamma$ on $(-\infty, 0)$,
   and the zero-risk-aversion limit $\lim_{\gamma \to 0^-} C_\gamma$.
3. **Estimation** (Subsection 3.3): trajectory exponential convergence rates and ball-hitting time
   bounds from mean squared error on $\mathbb{R}$ and from mean metric distance
   $\mathbb{E}[d(Z_t, \theta)]$ on a metric space $(K, d)$.

## Main declarations

- `Papers.arxiv_2406_03644.hittingAfter_sublevel_eq`,
  `Papers.arxiv_2406_03644.lintegral_hittingAfter_sublevel_lt_top`,
  `Papers.arxiv_2406_03644.limsup_lintegral_hittingAfter_sublevel_div_abs_log_le`,
  `Papers.arxiv_2406_03644.exists_factor_lintegral_hittingAfter_sublevel_le`,
  `Papers.arxiv_2406_03644.prob_expConvRate_sub_min_le_lintegral`,
  `Papers.arxiv_2406_03644.exists_tendsto_expConvRate_meas_ge_add_le`: optimization sublevel
  hitting-time bounds and trajectory/tail convergence rates.
- `Papers.arxiv_2406_03644.riskSensitiveCriterion`,
  `Papers.arxiv_2406_03644.ae_exp_riskSensitiveCriterion_le_liminf_rpow`,
  `Papers.arxiv_2406_03644.ae_riskSensitiveCriterion_le_liminf_inv_mul_log`,
  `Papers.arxiv_2406_03644.lintegral_hittingAfter_gt_lt_top_of_riskSensitiveCriterion_pos`,
  `Papers.arxiv_2406_03644.limsup_lintegral_hittingAfter_gt_div_log_le`: risk-sensitive
  criterion, trajectory log-growth lower bound, and barrier hitting-time bounds.
- `Papers.arxiv_2406_03644.lintegral_rpow_rpow_inv_le_of_le`,
  `Papers.arxiv_2406_03644.lintegral_ofReal_rpow_le_of_le`,
  `Papers.arxiv_2406_03644.riskSensitiveCriterion_mono`,
  `Papers.arxiv_2406_03644.tendsto_riskSensitiveCriterion_nhdsLT_zero`,
  `Papers.arxiv_2406_03644.ae_sSup_riskSensitiveCriterion_le_liminf_inv_mul_log`,
  `Papers.arxiv_2406_03644.lintegral_hittingAfter_gt_lt_top_of_sSup_riskSensitiveCriterion_pos`,
  `Papers.arxiv_2406_03644.limsup_lintegral_hittingAfter_gt_div_log_le_of_sSup`,
  `Papers.arxiv_2406_03644.exists_tendsto_riskSensitiveCriterion_nhdsLT_zero`: Lyapunov moment
  monotonicity, monotonicity in $\gamma < 0$, and the $\gamma \to 0^-$ limit.
- `Papers.arxiv_2406_03644.prob_expConvRate_sq_dist_le_and_dist_le`,
  `Papers.arxiv_2406_03644.prob_expConvRate_dist_le_lintegral`,
  `Papers.arxiv_2406_03644.ae_expConvRate_dist_le_one_of_tendsto_lintegral`,
  `Papers.arxiv_2406_03644.lintegral_hittingAfter_ball_lt_top`,
  `Papers.arxiv_2406_03644.limsup_lintegral_hittingAfter_ball_div_abs_log_le`,
  `Papers.arxiv_2406_03644.limsup_lintegral_hittingAfter_ball_div_abs_log_le_of_sq`: MSE and
  metric estimator convergence rates and ball-hitting time bounds.
- `Papers.arxiv_2406_03644.exists_nondegenerate_riskSensitive_and_expConv_witness`: joint
  non-vacuity witness on `(Bool, boolFairMeasure)`.
- `Papers.arxiv_2406_03644.counterexample_fixed_eps_sublevel_hitting_bound`: counterexample on
  `(0, 1)` for the Subsection 3.1 fixed-$\varepsilon$ limit-index typo.

## Source correspondence

Corresponds to `Exponential.Tar.tex` (`arXiv:2406.03644`):
- Subsection 3.1 (Optimization, lines 347–357):
  `hittingAfter_sublevel_eq`, `lintegral_hittingAfter_sublevel_lt_top`,
  `limsup_lintegral_hittingAfter_sublevel_div_abs_log_le`,
  `exists_factor_lintegral_hittingAfter_sublevel_le`,
  `prob_expConvRate_sub_min_le_lintegral`, `exists_tendsto_expConvRate_meas_ge_add_le`.
- Subsection 3.2, Equation (10), Equation (13),
  Equation (14), Equation (15), and Theorem 6 (`\label{BAR}`,
  lines 360–420):
  `riskSensitiveCriterion`, `exp_mul_riskSensitiveCriterion_eq_expConvRate`,
  `ae_exp_riskSensitiveCriterion_le_liminf_rpow`,
  `ae_riskSensitiveCriterion_le_liminf_inv_mul_log`,
  `lintegral_hittingAfter_gt_lt_top_of_riskSensitiveCriterion_pos`,
  `limsup_lintegral_hittingAfter_gt_div_log_le`.
- Subsection 3.2, Equation (11), Equation (12), and
  Conclusion 7 (lines 378–395):
  `lintegral_rpow_rpow_inv_le_of_le`, `lintegral_ofReal_rpow_le_of_le`,
  `riskSensitiveCriterion_mono`, `tendsto_riskSensitiveCriterion_nhdsLT_zero`,
  `ae_sSup_riskSensitiveCriterion_le_liminf_inv_mul_log`,
  `lintegral_hittingAfter_gt_lt_top_of_sSup_riskSensitiveCriterion_pos`,
  `limsup_lintegral_hittingAfter_gt_div_log_le_of_sSup`,
  `exists_tendsto_riskSensitiveCriterion_nhdsLT_zero`.
- Subsection 3.3 (Estimation, lines 426–431):
  `prob_expConvRate_sq_dist_le_and_dist_le`, `prob_expConvRate_dist_le_lintegral`,
  `ae_expConvRate_dist_le_one_of_tendsto_lintegral`, `lintegral_hittingAfter_ball_lt_top`,
  `limsup_lintegral_hittingAfter_ball_div_abs_log_le`,
  `limsup_lintegral_hittingAfter_ball_div_abs_log_le_of_sq`.

## Formalization Notes

- Subsection 3.1 (`Exponential.Tar.tex`, line 352) writes `\limsup_{t\to\infty}` in the bound
  `\limsup_{t\to\infty} E[\tau_\varepsilon] / |\log(\varepsilon)| \le -1/\log(A)` where
  `\limsup_{\varepsilon\to 0^+}` is intended (as in Theorem 4 / `\label{T2}` and the surrounding
  prose). Formalized with the intended limit `\varepsilon \to 0^+` in
  `limsup_lintegral_hittingAfter_sublevel_div_abs_log_le`, with fixed-`\varepsilon`
  counterexample `counterexample_fixed_eps_sublevel_hitting_bound`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_03644

/-! ### Subsection 3.1: Optimization -/

/-- Congruence helper for discrete `hittingAfter` when two processes have identical step-wise
membership in their respective target sets. -/
private theorem hittingAfter_congr_nat {Ω β₁ β₂ : Type*} {u₁ : ℕ → Ω → β₁}
    {u₂ : ℕ → Ω → β₂} {s₁ : Set β₁} {s₂ : Set β₂} (n : ℕ)
    (h : ∀ j ω, u₁ j ω ∈ s₁ ↔ u₂ j ω ∈ s₂) :
    hittingAfter u₁ s₁ n = hittingAfter u₂ s₂ n := by
  ext ω
  have hle : ∀ m : WithTop ℕ, hittingAfter u₁ s₁ n ω ≤ m ↔ hittingAfter u₂ s₂ n ω ≤ m := by
    intro m
    cases m with
    | top => simp
    | coe k =>
      change hittingAfter u₁ s₁ n ω ≤ (k : WithTop ℕ) ↔ hittingAfter u₂ s₂ n ω ≤ (k : WithTop ℕ)
      rw [Nat.cast_withTop, hittingAfter_le_iff, hittingAfter_le_iff]
      exact exists_congr fun j ↦ and_congr_right fun _ ↦ h j ω
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

/-- Sublevel hitting time `hittingAfter X {x | f x < f_min + ε} 0` coincides with the hitting time
of `Set.Iio ε` by the optimality gap `f (X t ω) - f_min`. -/
theorem hittingAfter_sublevel_eq {Ω K : Type*} (f : K → ℝ) (f_min : ℝ)
    (X : ℕ → Ω → K) (ε : ℝ) :
    hittingAfter X {x : K | f x < f_min + ε} 0 =
      hittingAfter (fun t ω ↦ f (X t ω) - f_min) (Set.Iio ε) 0 :=
  hittingAfter_congr_nat 0 fun j ω ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_Iio, sub_lt_iff_lt_add']

/-- When the exponential convergence rate of the expected optimality gap `E[f(X_t) - f_min]` is
strictly less than `1`, the `ε`-sublevel hitting time `τ_ε = inf {t ∈ ℕ : f(X_t) < f_min + ε}`
has finite expectation for every `ε > 0` (on any measurable space `K`, specializing to a metric
space with its Borel σ-algebra). -/
theorem lintegral_hittingAfter_sublevel_lt_top {Ω K : Type*} [MeasurableSpace Ω]
    [MeasurableSpace K] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {f : K → ℝ} (hf_meas : Measurable f) {f_min : ℝ} (hmin : IsLeast (Set.range f) f_min)
    {X : ℕ → Ω → K} (hX_meas : ∀ t, Measurable (X t))
    (hA : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (f (X t ω) - f_min) ∂ℙ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X {x : K | f x < f_min + ε} 0 ω) ∂ℙ) < ⊤ := by
  rw [hittingAfter_sublevel_eq]
  exact lintegral_hittingAfter_lt_top_of_expConvRate_lt_one ℙ
    (fun t ↦ (hf_meas.comp (hX_meas t)).sub measurable_const)
    (fun t ω ↦ sub_nonneg.mpr (hmin.2 ⟨X t ω, rfl⟩)) hA hε

/-- When `A = expConvRate (E[f(X_t) - f_min]) < 1`, the expected `ε`-sublevel hitting time
satisfies `limsup_{ε → 0^+} E[τ_ε] / |log ε| ≤ |log A|⁻¹`. -/
theorem limsup_lintegral_hittingAfter_sublevel_div_abs_log_le {Ω K : Type*} [MeasurableSpace Ω]
    [MeasurableSpace K] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {f : K → ℝ} (hf_meas : Measurable f) {f_min : ℝ} (hmin : IsLeast (Set.range f) f_min)
    {X : ℕ → Ω → K} (hX_meas : ∀ t, Measurable (X t))
    (hA : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (f (X t ω) - f_min) ∂ℙ) < 1) :
    limsup (fun ε : ℝ ↦
        (∫⁻ ω, ENat.toENNReal (hittingAfter X {x : K | f x < f_min + ε} 0 ω) ∂ℙ) /
          (ENNReal.ofReal ε).log.abs)
      (𝓝[>] 0) ≤
      (expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (f (X t ω) - f_min) ∂ℙ)).log.abs⁻¹ := by
  simp_rw [hittingAfter_sublevel_eq]
  exact limsup_lintegral_hittingAfter_div_abs_log_le ℙ
    (fun t ↦ (hf_meas.comp (hX_meas t)).sub measurable_const)
    (fun t ω ↦ sub_nonneg.mpr (hmin.2 ⟨X t ω, rfl⟩)) hA

/-- Under `A = expConvRate (E[f(X_t) - f_min]) < 1`, there exists `C : ℝ → ℝ` nonnegative on
`(0, 1)` such that `E[τ_ε] ≤ C(ε) * |log ε|` for all `ε ∈ (0, 1)` and
`limsup_{ε → 0^+} C(ε) ≤ |log A|⁻¹`. -/
theorem exists_factor_lintegral_hittingAfter_sublevel_le {Ω K : Type*} [MeasurableSpace Ω]
    [MeasurableSpace K] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {f : K → ℝ} (hf_meas : Measurable f) {f_min : ℝ} (hmin : IsLeast (Set.range f) f_min)
    {X : ℕ → Ω → K} (hX_meas : ∀ t, Measurable (X t))
    (hA : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (f (X t ω) - f_min) ∂ℙ) < 1) :
    ∃ C : ℝ → ℝ,
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ C ε) ∧
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (∫⁻ ω, ENat.toENNReal (hittingAfter X {x : K | f x < f_min + ε} 0 ω) ∂ℙ).toReal ≤
          C ε * |Real.log ε|) ∧
      limsup (fun ε : ℝ ↦ ENNReal.ofReal (C ε)) (𝓝[>] 0) ≤
        (expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (f (X t ω) - f_min) ∂ℙ)).log.abs⁻¹ := by
  refine ⟨fun ε ↦
    (∫⁻ ω, ENat.toENNReal (hittingAfter X {x : K | f x < f_min + ε} 0 ω) ∂ℙ).toReal /
      |Real.log ε|, ?_, ?_, ?_⟩
  · intro ε _
    exact div_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
  · intro ε ⟨hε0, hε1⟩
    have hlog_ne : |Real.log ε| ≠ 0 :=
      abs_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hε0 hε1.ne)
    rw [div_mul_cancel₀ _ hlog_ne]
  · have hcongr : (fun ε : ℝ ↦
        ENNReal.ofReal
          ((∫⁻ ω, ENat.toENNReal (hittingAfter X {x : K | f x < f_min + ε} 0 ω) ∂ℙ).toReal /
            |Real.log ε|)) =ᶠ[𝓝[>] 0]
        fun ε : ℝ ↦
          (∫⁻ ω, ENat.toENNReal (hittingAfter X {x : K | f x < f_min + ε} 0 ω) ∂ℙ) /
            (ENNReal.ofReal ε).log.abs := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
      have hfin : (∫⁻ ω, ENat.toENNReal (hittingAfter X {x : K | f x < f_min + ε} 0 ω) ∂ℙ) ≠ ⊤ :=
        (lintegral_hittingAfter_sublevel_lt_top ℙ hf_meas hmin hX_meas hA hε0).ne
      have habs_pos : 0 < |Real.log ε| :=
        abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hε0 hε1.ne)
      rw [ENNReal.ofReal_div_of_pos habs_pos, ENNReal.ofReal_toReal hfin,
        ENNReal.log_ofReal_of_pos hε0, EReal.abs_def]
    rw [limsup_congr hcongr]
    exact limsup_lintegral_hittingAfter_sublevel_div_abs_log_le ℙ hf_meas hmin hX_meas hA

/-- Almost-sure trajectory exponential convergence rate bound for the optimality gap
`f(X_t) - f_min`. -/
theorem prob_expConvRate_sub_min_le_lintegral {Ω K : Type*} [MeasurableSpace Ω]
    [MeasurableSpace K] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {f : K → ℝ} (hf_meas : Measurable f) {f_min : ℝ} (hmin : IsLeast (Set.range f) f_min)
    {X : ℕ → Ω → K} (hX_meas : ∀ t, Measurable (X t)) :
    ℙ {ω | expConvRate (fun t ↦ ENNReal.ofReal (f (X t ω) - f_min)) ≤
        expConvRate (fun t ↦ ∫⁻ ω', ENNReal.ofReal (f (X t ω') - f_min) ∂ℙ)} = 1 :=
  prob_expConvRate_le_lintegral ℙ
    (fun t ↦ (hf_meas.comp (hX_meas t)).sub measurable_const)
    (fun t ω ↦ sub_nonneg.mpr (hmin.2 ⟨X t ω, rfl⟩))

/-- Existence of the right-hand limit `lim_{ε → 0^+} expConvRate (μ [f(X_t) ≥ f_min + ε])` and
its upper bound by `expConvRate (∫⁻ ω, f(X_t ω) - f_min ∂μ)` for any measure `μ`. -/
theorem exists_tendsto_expConvRate_meas_ge_add_le {Ω K : Type*} [MeasurableSpace Ω]
    [MeasurableSpace K] (μ : Measure Ω)
    {f : K → ℝ} (hf_meas : Measurable f) {f_min : ℝ} (hmin : IsLeast (Set.range f) f_min)
    {X : ℕ → Ω → K} (hX_meas : ∀ t, Measurable (X t)) :
    ∃ L : ℝ≥0∞,
      Tendsto (fun ε : ℝ ↦ expConvRate (fun t ↦ μ {ω | f_min + ε ≤ f (X t ω)})) (𝓝[>] 0) (𝓝 L) ∧
        L ≤ expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (f (X t ω) - f_min) ∂μ) := by
  have hset : ∀ (ε : ℝ) (t : ℕ),
      {ω | f_min + ε ≤ f (X t ω)} = {ω | ε ≤ f (X t ω) - f_min} := by
    intro ε t
    ext ω
    simp only [mem_ofPred_eq, le_sub_iff_add_le']
  simp_rw [hset]
  exact exists_tendsto_expConvRate_meas_ge_le μ
    (fun t ↦ (hf_meas.comp (hX_meas t)).sub measurable_const)
    (fun t ω ↦ sub_nonneg.mpr (hmin.2 ⟨X t ω, rfl⟩))

/-! ### Subsection 3.2: Risk-sensitive stochastic control -/

/-- Long-run risk-sensitive log-wealth growth criterion
`C_γ = liminf_{t → ∞} (1 / t) * (1 / γ) * log (E[W_t^γ])` in `EReal`. -/
noncomputable def riskSensitiveCriterion {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) (W : ℕ → Ω → ℝ) (γ : ℝ) : EReal :=
  liminf (fun t : ℕ ↦
    (((t : ℝ)⁻¹ * γ⁻¹ * Real.log (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ).toReal : ℝ) : EReal))
    atTop

/-- Unfolded formula for `riskSensitiveCriterion`. -/
theorem riskSensitiveCriterion_def {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) (W : ℕ → Ω → ℝ) (γ : ℝ) :
    riskSensitiveCriterion ℙ W γ =
      liminf (fun t : ℕ ↦
        (((t : ℝ)⁻¹ * γ⁻¹ * Real.log (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ).toReal : ℝ) : EReal))
        atTop := by
  rfl

/-- On a probability space, a positive measurable function with finite Lebesgue integral has
strictly positive `toReal` integral. -/
private theorem toReal_lintegral_ofReal_pos {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {g : Ω → ℝ} (hg_meas : Measurable g) (hg_pos : ∀ ω, 0 < g ω)
    (hg_fin : (∫⁻ ω, ENNReal.ofReal (g ω) ∂ℙ) < ⊤) :
    0 < (∫⁻ ω, ENNReal.ofReal (g ω) ∂ℙ).toReal := by
  refine ENNReal.toReal_pos ?_ hg_fin.ne
  intro h0
  rw [lintegral_eq_zero_iff hg_meas.ennreal_ofReal] at h0
  have hae : ∀ᵐ _ω ∂ℙ, False := by
    filter_upwards [h0] with ω hω
    exact (ENNReal.ofReal_pos.mpr (hg_pos ω)).ne' hω
  have hmeas0 : ℙ Set.univ = 0 := by simpa using ae_iff.mp hae
  exact one_ne_zero (measure_univ.symm.trans hmeas0)

/-- For `γ < 0`, multiplying `EReal` elements by `(γ : EReal)` is an antitone order anti-iso
interchanging `liminf` and `limsup`. -/
private theorem coe_neg_mul_liminf_eq_limsup {γ : ℝ} (hγ : γ < 0) (u : ℕ → ℝ) :
    (γ : EReal) * liminf (fun t : ℕ ↦ (u t : EReal)) atTop =
      limsup (fun t : ℕ ↦ ((γ * u t : ℝ) : EReal)) atTop := by
  have hcancel_inv : ∀ z : EReal, ((γ⁻¹ : ℝ) : EReal) * ((γ : EReal) * z) = z := by
    intro z
    cases z with
    | bot =>
      simp [EReal.coe_mul_bot_of_neg hγ, EReal.coe_mul_top_of_neg (inv_lt_zero.mpr hγ)]
    | top =>
      simp [EReal.coe_mul_top_of_neg hγ, EReal.coe_mul_bot_of_neg (inv_lt_zero.mpr hγ)]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hγ.ne, one_mul]
  have hcancel_mul : ∀ z : EReal, (γ : EReal) * (((γ⁻¹ : ℝ) : EReal) * z) = z := by
    intro z
    cases z with
    | bot =>
      simp [EReal.coe_mul_bot_of_neg (inv_lt_zero.mpr hγ), EReal.coe_mul_top_of_neg hγ]
    | top =>
      simp [EReal.coe_mul_top_of_neg (inv_lt_zero.mpr hγ), EReal.coe_mul_bot_of_neg hγ]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hγ.ne, one_mul]
  let φ : EReal ≃o ERealᵒᵈ :=
    { toFun := fun x ↦ OrderDual.toDual ((γ : EReal) * x)
      invFun := fun y ↦ ((γ⁻¹ : ℝ) : EReal) * OrderDual.ofDual y
      left_inv := fun x ↦ by
        simp only [OrderDual.ofDual_toDual]
        exact hcancel_inv x
      right_inv := fun y ↦
        OrderDual.ofDual.injective (by
          simp only [OrderDual.ofDual_toDual]
          exact hcancel_mul (OrderDual.ofDual y))
      map_rel_iff' := by
        intro a b
        simp only [Equiv.coe_fn_mk, OrderDual.toDual_le_toDual]
        refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
        · have h' : ((γ : EReal) * a) * ((γ⁻¹ : ℝ) : EReal) ≤
              ((γ : EReal) * b) * ((γ⁻¹ : ℝ) : EReal) :=
            EReal.mul_le_mul_of_nonpos_right hab (EReal.coe_nonpos.mpr (inv_lt_zero.mpr hγ).le)
          rwa [mul_comm _ ((γ⁻¹ : ℝ) : EReal), mul_comm _ ((γ⁻¹ : ℝ) : EReal),
            hcancel_inv a, hcancel_inv b] at h'
        · rw [mul_comm (γ : EReal) b, mul_comm (γ : EReal) a]
          exact EReal.mul_le_mul_of_nonpos_right hab (EReal.coe_nonpos.mpr hγ.le) }
  have hmap := OrderIso.liminf_apply φ (u := fun t : ℕ ↦ (u t : EReal)) (f := atTop)
  change OrderDual.toDual ((γ : EReal) * liminf (fun t : ℕ ↦ (u t : EReal)) atTop) =
    OrderDual.toDual (limsup (fun t : ℕ ↦ (γ : EReal) * (u t : EReal)) atTop) at hmap
  have heq : (γ : EReal) * liminf (fun t : ℕ ↦ (u t : EReal)) atTop =
      limsup (fun t : ℕ ↦ (γ : EReal) * (u t : EReal)) atTop :=
    OrderDual.toDual.injective hmap
  rw [heq]
  exact limsup_congr (Eventually.of_forall fun t ↦ (EReal.coe_mul γ (u t)).symm)

/-- Identity connecting the risk-sensitive criterion `C_γ` with the exponential convergence rate
of `E[W_t^γ]`: `exp(γ * C_γ) = expConvRate (E[W_t^γ])`. -/
theorem exp_mul_riskSensitiveCriterion_eq_expConvRate {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t)) (hW_pos : ∀ t ω, 0 < W t ω)
    {γ : ℝ} (hγ : γ < 0)
    (hW_fin : ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤) :
    EReal.exp ((γ : EReal) * riskSensitiveCriterion ℙ W γ) =
      expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) := by
  rw [riskSensitiveCriterion_def, coe_neg_mul_liminf_eq_limsup hγ, ← exp_limsup_inv_mul_log]
  congr 1
  refine limsup_congr (Eventually.of_forall fun t ↦ ?_)
  set e : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ
  have he_pos : 0 < e.toReal :=
    toReal_lintegral_ofReal_pos ℙ ((hW_meas t).pow_const γ)
      (fun ω ↦ Real.rpow_pos_of_pos (hW_pos t ω) γ) (hW_fin t)
  have he_eq : ENNReal.ofReal e.toReal = e := ENNReal.ofReal_toReal (hW_fin t).ne
  have hlog : e.log = (Real.log e.toReal : EReal) := by
    rw [← ENNReal.log_ofReal_of_pos he_pos, he_eq]
  rw [hlog, ← EReal.coe_mul]
  congr 1
  field_simp [hγ.ne]

/-- For `γ < 0` and positive measurable random variables `W_t` with `E[W_t^γ] < ∞`, the
trajectory root growth satisfies `exp(C_γ) ≤ liminf_{t → ∞} (W_t)^{1/t}` almost surely. -/
theorem ae_exp_riskSensitiveCriterion_le_liminf_rpow {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t)) (hW_pos : ∀ t ω, 0 < W t ω)
    {γ : ℝ} (hγ : γ < 0)
    (hW_fin : ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤) :
    ∀ᵐ ω ∂ℙ,
      EReal.exp (riskSensitiveCriterion ℙ W γ) ≤
        liminf (fun t : ℕ ↦ ENNReal.ofReal (W t ω) ^ (t : ℝ)⁻¹) atTop := by
  have hae := ae_expConvRate_ennreal_le_lintegral ℙ
    (fun t ↦ ((hW_meas t).pow_const γ).ennreal_ofReal)
  rw [← exp_mul_riskSensitiveCriterion_eq_expConvRate ℙ hW_meas hW_pos hγ hW_fin] at hae
  filter_upwards [hae] with ω hω
  have hlog_le : (expConvRate (fun t ↦ ENNReal.ofReal (W t ω ^ γ))).log ≤
      (γ : EReal) * riskSensitiveCriterion ℙ W γ := by
    calc
      (expConvRate (fun t ↦ ENNReal.ofReal (W t ω ^ γ))).log
          ≤ (EReal.exp ((γ : EReal) * riskSensitiveCriterion ℙ W γ)).log :=
            ENNReal.log_monotone hω
      _ = (γ : EReal) * riskSensitiveCriterion ℙ W γ :=
            EReal.log_exp ((γ : EReal) * riskSensitiveCriterion ℙ W γ)
  have hlog_eq : (expConvRate (fun t ↦ ENNReal.ofReal (W t ω ^ γ))).log =
      (γ : EReal) * liminf (fun t : ℕ ↦ (((t : ℝ)⁻¹ * Real.log (W t ω) : ℝ) : EReal)) atTop := by
    rw [log_expConvRate, coe_neg_mul_liminf_eq_limsup hγ]
    refine limsup_congr (Eventually.of_forall fun t ↦ ?_)
    have hrpow : ENNReal.ofReal (W t ω ^ γ) = ENNReal.ofReal (W t ω) ^ γ :=
      (ENNReal.ofReal_rpow_of_pos (hW_pos t ω)).symm
    rw [hrpow, ENNReal.log_rpow, ENNReal.log_ofReal_of_pos (hW_pos t ω),
      ← EReal.coe_mul, ← EReal.coe_mul]
    congr 1
    ring
  rw [hlog_eq] at hlog_le
  have hmul_inv : ((γ : EReal) *
      liminf (fun t : ℕ ↦ (((t : ℝ)⁻¹ * Real.log (W t ω) : ℝ) : EReal)) atTop) *
      ((γ⁻¹ : ℝ) : EReal) ≥
      ((γ : EReal) * riskSensitiveCriterion ℙ W γ) * ((γ⁻¹ : ℝ) : EReal) :=
    EReal.mul_le_mul_of_nonpos_right hlog_le (EReal.coe_nonpos.mpr (inv_lt_zero.mpr hγ).le)
  have hcancel : ∀ x : EReal, ((γ : EReal) * x) * ((γ⁻¹ : ℝ) : EReal) = x := by
    intro x
    rw [mul_comm]
    cases x with
    | bot =>
      simp [EReal.coe_mul_bot_of_neg hγ, EReal.coe_mul_top_of_neg (inv_lt_zero.mpr hγ)]
    | top =>
      simp [EReal.coe_mul_top_of_neg hγ, EReal.coe_mul_bot_of_neg (inv_lt_zero.mpr hγ)]
    | coe r =>
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ hγ.ne, one_mul]
  rw [hcancel, hcancel] at hmul_inv
  have hexp := EReal.exp_monotone hmul_inv
  have hrhs : EReal.exp (liminf (fun t : ℕ ↦ (((t : ℝ)⁻¹ * Real.log (W t ω) : ℝ) : EReal)) atTop) =
      liminf (fun t : ℕ ↦ ENNReal.ofReal (W t ω) ^ (t : ℝ)⁻¹) atTop := by
    change EReal.expOrderIso
      (liminf (fun t : ℕ ↦ (((t : ℝ)⁻¹ * Real.log (W t ω) : ℝ) : EReal)) atTop) = _
    rw [OrderIso.liminf_apply EReal.expOrderIso]
    refine liminf_congr (Eventually.of_forall fun t ↦ ?_)
    change ENNReal.ofReal (Real.exp ((t : ℝ)⁻¹ * Real.log (W t ω))) =
      ENNReal.ofReal (W t ω) ^ (t : ℝ)⁻¹
    rw [ENNReal.ofReal_rpow_of_pos (hW_pos t ω), Real.rpow_def_of_pos (hW_pos t ω), mul_comm]
  exact hexp.trans_eq hrhs

/-- For `γ < 0` and positive measurable random variables `W_t` with `E[W_t^γ] < ∞`, the
asymptotic log-wealth growth rate satisfies `liminf_{t → ∞} (1 / t) * log W_t ≥ C_γ` almost
surely. -/
theorem ae_riskSensitiveCriterion_le_liminf_inv_mul_log {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t)) (hW_pos : ∀ t ω, 0 < W t ω)
    {γ : ℝ} (hγ : γ < 0)
    (hW_fin : ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤) :
    ∀ᵐ ω ∂ℙ,
      riskSensitiveCriterion ℙ W γ ≤
        liminf (fun t : ℕ ↦ (((t : ℝ)⁻¹ * Real.log (W t ω) : ℝ) : EReal)) atTop := by
  filter_upwards [ae_exp_riskSensitiveCriterion_le_liminf_rpow ℙ hW_meas hW_pos hγ hW_fin] with ω hω
  have hlog := ENNReal.log_monotone hω
  rw [EReal.log_exp] at hlog
  refine hlog.trans_eq ?_
  change ENNReal.logOrderIso (liminf (fun t : ℕ ↦ ENNReal.ofReal (W t ω) ^ (t : ℝ)⁻¹) atTop) = _
  rw [OrderIso.liminf_apply ENNReal.logOrderIso]
  refine liminf_congr (Eventually.of_forall fun t ↦ ?_)
  change (ENNReal.ofReal (W t ω) ^ (t : ℝ)⁻¹).log = (((t : ℝ)⁻¹ * Real.log (W t ω) : ℝ) : EReal)
  rw [ENNReal.log_rpow, ENNReal.log_ofReal_of_pos (hW_pos t ω), ← EReal.coe_mul]

/-- For `γ < 0`, `b > 0`, and positive `W`, the barrier hitting time `T_b = inf {t ∈ ℕ : W_t > b}`
coincides with the sublevel hitting time `τ_{b^γ} = inf {t ∈ ℕ : W_t^γ < b^γ}`. -/
theorem hittingAfter_gt_eq_hittingAfter_rpow_lt {Ω : Type*} {W : ℕ → Ω → ℝ}
    (hW_pos : ∀ t ω, 0 < W t ω) {γ : ℝ} (hγ : γ < 0) {b : ℝ} (hb : 0 < b) :
    hittingAfter W (Set.Ioi b) 0 =
      hittingAfter (fun t ω ↦ W t ω ^ γ) (Set.Iio (b ^ γ)) 0 :=
  hittingAfter_congr_nat 0 fun j ω ↦
    (Real.rpow_lt_rpow_iff_of_neg (hW_pos j ω) hb hγ).symm

/-- When `γ < 0`, `E[W_t^γ] < ∞` for all `t`, and `0 < C_γ`, the barrier hitting time
`T_b = inf {t ∈ ℕ : W_t > b}` has finite expectation for every `b : ℝ`. -/
theorem lintegral_hittingAfter_gt_lt_top_of_riskSensitiveCriterion_pos {Ω : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t)) (hW_pos : ∀ t ω, 0 < W t ω)
    {γ : ℝ} (hγ : γ < 0)
    (hW_fin : ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤)
    (hC_pos : (0 : EReal) < riskSensitiveCriterion ℙ W γ)
    (b : ℝ) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter W (Set.Ioi b) 0 ω) ∂ℙ) < ⊤ := by
  by_cases hb : 0 < b
  · rw [hittingAfter_gt_eq_hittingAfter_rpow_lt hW_pos hγ hb]
    have hmul_neg : (γ : EReal) * riskSensitiveCriterion ℙ W γ < 0 :=
      EReal.mul_neg_iff.mpr (Or.inr ⟨EReal.coe_neg'.mpr hγ, hC_pos⟩)
    have hA_lt_one : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < 1 := by
      rw [← exp_mul_riskSensitiveCriterion_eq_expConvRate ℙ hW_meas hW_pos hγ hW_fin,
        ← EReal.exp_zero]
      exact EReal.exp_strictMono hmul_neg
    exact lintegral_hittingAfter_lt_top_of_expConvRate_lt_one ℙ
      (fun t ↦ (hW_meas t).pow_const γ)
      (fun t ω ↦ Real.rpow_nonneg (hW_pos t ω).le γ) hA_lt_one (Real.rpow_pos_of_pos hb γ)
  · have hhit : (fun ω ↦ ENat.toENNReal (hittingAfter W (Set.Ioi b) 0 ω)) = fun _ ↦ 0 := by
      ext ω
      have h0 : hittingAfter W (Set.Ioi b) 0 ω = (0 : ℕ) :=
        le_antisymm (hittingAfter_le_of_mem le_rfl ((not_lt.mp hb).trans_lt (hW_pos 0 ω))) bot_le
      rw [h0]
      exact Nat.cast_zero
    rw [hhit, lintegral_zero]
    exact ENNReal.zero_lt_top

/-- Order isomorphism `y ↦ c * y` on `ℝ≥0∞` for `0 < c < ⊤`. -/
private noncomputable def ennrealMulOrderIsoApp {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc_top : c ≠ ⊤) :
    ℝ≥0∞ ≃o ℝ≥0∞ where
  toFun y := c * y
  invFun y := c⁻¹ * y
  left_inv y := by dsimp; rw [← mul_assoc, ENNReal.inv_mul_cancel hc₀ hc_top, one_mul]
  right_inv y := by dsimp; rw [← mul_assoc, ENNReal.mul_inv_cancel hc₀ hc_top, one_mul]
  map_rel_iff' := by
    intro a b
    dsimp
    refine ⟨fun h ↦ ?_, fun h ↦ by gcongr⟩
    have h' : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc₀ hc_top, one_mul, one_mul] at h'

/-- Helper evaluating `(EReal.exp ((γ : EReal) * C)).log.abs⁻¹` for `γ < 0` and `0 < C`. -/
private theorem exp_neg_mul_log_abs_inv {γ : ℝ} (hγ : γ < 0) {C : EReal} (hC : (0 : EReal) < C) :
    (EReal.exp ((γ : EReal) * C)).log.abs⁻¹ = ENNReal.ofReal (-γ)⁻¹ * C.toENNReal⁻¹ := by
  rw [EReal.log_exp]
  cases C with
  | bot => exact absurd hC (not_lt_of_gt EReal.bot_lt_zero)
  | top =>
    have hmul : (γ : EReal) * ⊤ = ⊥ := EReal.coe_mul_top_of_neg hγ
    simp [hmul]
  | coe c =>
    have hc_pos : 0 < c := EReal.coe_pos.mp hC
    have hneg_γ : 0 < -γ := neg_pos.mpr hγ
    have hmul_neg : γ * c < 0 := mul_neg_of_neg_of_pos hγ hc_pos
    rw [← EReal.coe_mul, EReal.abs_def, abs_of_neg hmul_neg]
    have heq_prod : -(γ * c) = (-γ) * c := by ring
    rw [heq_prod, ENNReal.ofReal_mul hneg_γ.le, EReal.real_coe_toENNReal,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hneg_γ).ne') (Or.inl ENNReal.ofReal_ne_top),
      ENNReal.ofReal_inv_of_pos hneg_γ]

/-- When `γ < 0`, `E[W_t^γ] < ∞` for all `t`, and `0 < C_γ`, the expected barrier hitting times
`E[T_b]` satisfy `limsup_{b → +∞} E[T_b] / log b ≤ C_γ⁻¹` (with right-hand side `0` when
`C_γ = +∞`). -/
theorem limsup_lintegral_hittingAfter_gt_div_log_le {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t)) (hW_pos : ∀ t ω, 0 < W t ω)
    {γ : ℝ} (hγ : γ < 0)
    (hW_fin : ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤)
    (hC_pos : (0 : EReal) < riskSensitiveCriterion ℙ W γ) :
    limsup (fun b : ℝ ↦
        (∫⁻ ω, ENat.toENNReal (hittingAfter W (Set.Ioi b) 0 ω) ∂ℙ) /
          (ENNReal.ofReal b).log.abs)
      atTop ≤
      (riskSensitiveCriterion ℙ W γ).toENNReal⁻¹ := by
  have hneg_γ : 0 < -γ := neg_pos.mpr hγ
  have hmul_neg : (γ : EReal) * riskSensitiveCriterion ℙ W γ < 0 :=
    EReal.mul_neg_iff.mpr (Or.inr ⟨EReal.coe_neg'.mpr hγ, hC_pos⟩)
  have hA_eq := exp_mul_riskSensitiveCriterion_eq_expConvRate ℙ hW_meas hW_pos hγ hW_fin
  have hA_lt_one : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < 1 := by
    rw [← hA_eq, ← EReal.exp_zero]
    exact EReal.exp_strictMono hmul_neg
  set g : ℝ → ℝ≥0∞ := fun ε ↦
    (∫⁻ ω, ENat.toENNReal
      (hittingAfter (fun t ω ↦ W t ω ^ γ) (Set.Iio ε) 0 ω) ∂ℙ) / (ENNReal.ofReal ε).log.abs
  have hT2 :
      limsup g (𝓝[>] 0) ≤ ENNReal.ofReal (-γ)⁻¹ * (riskSensitiveCriterion ℙ W γ).toENNReal⁻¹ := by
    calc
      limsup g (𝓝[>] 0)
          ≤ (expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ)).log.abs⁻¹ :=
            limsup_lintegral_hittingAfter_div_abs_log_le ℙ
              (fun t ↦ (hW_meas t).pow_const γ)
              (fun t ω ↦ Real.rpow_nonneg (hW_pos t ω).le γ) hA_lt_one
      _ = (EReal.exp ((γ : EReal) * riskSensitiveCriterion ℙ W γ)).log.abs⁻¹ := by rw [← hA_eq]
      _ = ENNReal.ofReal (-γ)⁻¹ * (riskSensitiveCriterion ℙ W γ).toENNReal⁻¹ :=
            exp_neg_mul_log_abs_inv hγ hC_pos
  have htend_rpow : Tendsto (fun b : ℝ ↦ b ^ γ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [neg_neg] using tendsto_rpow_neg_atTop hneg_γ)
      (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
        exact Real.rpow_pos_of_pos hb γ)
  have hc₀ : ENNReal.ofReal (-γ) ≠ 0 := (ENNReal.ofReal_pos.mpr hneg_γ).ne'
  have hc_top : ENNReal.ofReal (-γ) ≠ ⊤ := ENNReal.ofReal_ne_top
  have heq_ev : (fun b : ℝ ↦
      (∫⁻ ω, ENat.toENNReal (hittingAfter W (Set.Ioi b) 0 ω) ∂ℙ) /
        (ENNReal.ofReal b).log.abs) =ᶠ[atTop]
      fun b : ℝ ↦ ennrealMulOrderIsoApp hc₀ hc_top (g (b ^ γ)) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with b hb
    have hb0 : 0 < b := zero_lt_one.trans hb
    have hbγ0 : 0 < b ^ γ := Real.rpow_pos_of_pos hb0 γ
    have hbγ1 : b ^ γ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb hγ
    have hlogb_pos : 0 < Real.log b := Real.log_pos hb
    have hlogbγ_neg : Real.log (b ^ γ) < 0 := Real.log_neg hbγ0 hbγ1
    have habs_b : (ENNReal.ofReal b).log.abs = ENNReal.ofReal (Real.log b) := by
      rw [ENNReal.log_ofReal_of_pos hb0, EReal.abs_def, abs_of_pos hlogb_pos]
    have habs_bγ : (ENNReal.ofReal (b ^ γ)).log.abs =
        ENNReal.ofReal (-γ) * ENNReal.ofReal (Real.log b) := by
      rw [ENNReal.log_ofReal_of_pos hbγ0, EReal.abs_def, abs_of_neg hlogbγ_neg,
        Real.log_rpow hb0]
      have heq_prod : -(γ * Real.log b) = (-γ) * Real.log b := by ring
      rw [heq_prod, ENNReal.ofReal_mul hneg_γ.le]
    dsimp [g, ennrealMulOrderIsoApp]
    rw [hittingAfter_gt_eq_hittingAfter_rpow_lt hW_pos hγ hb0, habs_b, habs_bγ,
      div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl hc₀) (Or.inl hc_top)]
    calc
      (∫⁻ ω, ENat.toENNReal (hittingAfter (fun t ω ↦ W t ω ^ γ) (Set.Iio (b ^ γ)) 0 ω) ∂ℙ) *
          (ENNReal.ofReal (Real.log b))⁻¹
          = (ENNReal.ofReal (-γ) * (ENNReal.ofReal (-γ))⁻¹) *
              ((∫⁻ ω, ENat.toENNReal
                (hittingAfter (fun t ω ↦ W t ω ^ γ) (Set.Iio (b ^ γ)) 0 ω) ∂ℙ) *
                (ENNReal.ofReal (Real.log b))⁻¹) := by
            rw [ENNReal.mul_inv_cancel hc₀ hc_top, one_mul]
      _ = ENNReal.ofReal (-γ) *
            ((∫⁻ ω, ENat.toENNReal
              (hittingAfter (fun t ω ↦ W t ω ^ γ) (Set.Iio (b ^ γ)) 0 ω) ∂ℙ) *
              ((ENNReal.ofReal (-γ))⁻¹ * (ENNReal.ofReal (Real.log b))⁻¹)) := by ring
  have hcomp_le : limsup (fun b : ℝ ↦ g (b ^ γ)) atTop ≤ limsup g (𝓝[>] 0) := by
    refine le_of_forall_gt fun y hy ↦ ?_
    obtain ⟨z, hgz, hzy⟩ := exists_between hy
    obtain ⟨B, hB⟩ := eventually_atTop.mp (htend_rpow.eventually (eventually_lt_of_limsup_lt hgz))
    exact (limsup_le_of_le (by isBoundedDefault)
      (eventually_atTop.mpr ⟨B, fun b hb ↦ (hB b hb).le⟩)).trans_lt hzy
  calc
    limsup (fun b : ℝ ↦
        (∫⁻ ω, ENat.toENNReal (hittingAfter W (Set.Ioi b) 0 ω) ∂ℙ) / (ENNReal.ofReal b).log.abs)
        atTop
        = limsup (fun b : ℝ ↦ ennrealMulOrderIsoApp hc₀ hc_top (g (b ^ γ))) atTop :=
          limsup_congr heq_ev
    _ = ennrealMulOrderIsoApp hc₀ hc_top (limsup (fun b : ℝ ↦ g (b ^ γ)) atTop) :=
          (OrderIso.limsup_apply (ennrealMulOrderIsoApp hc₀ hc_top)).symm
    _ = ENNReal.ofReal (-γ) * limsup (fun b : ℝ ↦ g (b ^ γ)) atTop := rfl
    _ ≤ ENNReal.ofReal (-γ) * limsup g (𝓝[>] 0) := mul_le_mul_right hcomp_le _
    _ ≤ ENNReal.ofReal (-γ) *
          (ENNReal.ofReal (-γ)⁻¹ * (riskSensitiveCriterion ℙ W γ).toENNReal⁻¹) :=
          mul_le_mul_right hT2 _
    _ = (riskSensitiveCriterion ℙ W γ).toENNReal⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos hneg_γ, ← mul_assoc,
            ENNReal.mul_inv_cancel hc₀ hc_top, one_mul]

/-- Lyapunov moment monotonicity on a probability space:
`(∫⁻ ω, g ω ^ p₁ ∂ℙ) ^ p₁⁻¹ ≤ (∫⁻ ω, g ω ^ p₂ ∂ℙ) ^ p₂⁻¹` for measurable `g : Ω → ℝ≥0∞` and
`0 < p₁ ≤ p₂`. -/
theorem lintegral_rpow_rpow_inv_le_of_le {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {g : Ω → ℝ≥0∞} (hg : Measurable g) {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) :
    (∫⁻ ω, g ω ^ p₁ ∂ℙ) ^ p₁⁻¹ ≤ (∫⁻ ω, g ω ^ p₂ ∂ℙ) ^ p₂⁻¹ := by
  have hp₂ : 0 < p₂ := hp₁.trans_le hp₁₂
  set q₁ : ℝ≥0∞ := ENNReal.ofReal p₁
  set q₂ : ℝ≥0∞ := ENNReal.ofReal p₂
  have hq₁₀ : q₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hp₁).ne'
  have hq₁_top : q₁ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hq₂₀ : q₂ ≠ 0 := (ENNReal.ofReal_pos.mpr hp₂).ne'
  have hq₂_top : q₂ ≠ ⊤ := ENNReal.ofReal_ne_top
  have h1 := TauCeti.eLpNorm_eq_lintegral_rpow (μ := ℙ) hq₁₀ hq₁_top hg.aemeasurable
  have h2 := TauCeti.eLpNorm_eq_lintegral_rpow (μ := ℙ) hq₂₀ hq₂_top hg.aemeasurable
  rw [ENNReal.toReal_ofReal hp₁.le, one_div] at h1
  rw [ENNReal.toReal_ofReal hp₂.le, one_div] at h2
  rw [← h1, ← h2]
  exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp₁₂)

/-- Real-valued Lyapunov moment monotonicity on a probability space:
`(E[X^{p₁}])^{1/p₁} ≤ (E[X^{p₂}])^{1/p₂}` for nonnegative measurable `X : Ω → ℝ` and
`0 < p₁ ≤ p₂`. -/
theorem lintegral_ofReal_rpow_le_of_le {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {X : Ω → ℝ} (hX_meas : Measurable X) (hX_nonneg : ∀ ω, 0 ≤ X ω)
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) :
    (∫⁻ ω, ENNReal.ofReal (X ω ^ p₁) ∂ℙ) ^ p₁⁻¹ ≤
      (∫⁻ ω, ENNReal.ofReal (X ω ^ p₂) ∂ℙ) ^ p₂⁻¹ := by
  have hp₂ : 0 < p₂ := hp₁.trans_le hp₁₂
  have heq₁ : (fun ω ↦ ENNReal.ofReal (X ω ^ p₁)) = fun ω ↦ ENNReal.ofReal (X ω) ^ p₁ := by
    ext ω; exact (ENNReal.ofReal_rpow_of_nonneg (hX_nonneg ω) hp₁.le).symm
  have heq₂ : (fun ω ↦ ENNReal.ofReal (X ω ^ p₂)) = fun ω ↦ ENNReal.ofReal (X ω) ^ p₂ := by
    ext ω; exact (ENNReal.ofReal_rpow_of_nonneg (hX_nonneg ω) hp₂.le).symm
  rw [heq₁, heq₂]
  exact lintegral_rpow_rpow_inv_le_of_le ℙ hX_meas.ennreal_ofReal hp₁ hp₁₂

/-- Monotonicity of the risk-sensitive growth criterion on `(-∞, 0)`: for `γ₁ ≤ γ₂ < 0`, if
`E[W_t^{γ₁}] < ∞` for all `t`, then `C_{γ₁} ≤ C_{γ₂}`. -/
theorem riskSensitiveCriterion_mono {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t)) (hW_pos : ∀ t ω, 0 < W t ω)
    {γ₁ γ₂ : ℝ} (hγ₁₂ : γ₁ ≤ γ₂) (hγ₂ : γ₂ < 0)
    (hW_fin₁ : ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ₁) ∂ℙ) < ⊤) :
    riskSensitiveCriterion ℙ W γ₁ ≤ riskSensitiveCriterion ℙ W γ₂ := by
  have hγ₁ : γ₁ < 0 := hγ₁₂.trans_lt hγ₂
  have hp₁ : 0 < -γ₂ := neg_pos.mpr hγ₂
  have hp₂ : 0 < -γ₁ := neg_pos.mpr hγ₁
  have hp₁₂ : -γ₂ ≤ -γ₁ := neg_le_neg hγ₁₂
  rw [riskSensitiveCriterion_def, riskSensitiveCriterion_def]
  refine liminf_le_liminf (Eventually.of_forall fun t ↦ ?_)
  rw [EReal.coe_le_coe_iff]
  set g : Ω → ℝ≥0∞ := fun ω ↦ (ENNReal.ofReal (W t ω))⁻¹
  have hg_meas : Measurable g := (hW_meas t).ennreal_ofReal.inv
  have hg_rpow : ∀ (γ : ℝ) (ω : Ω), g ω ^ (-γ) = ENNReal.ofReal (W t ω ^ γ) := by
    intro γ ω
    dsimp [g]
    rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul, neg_neg,
      ENNReal.ofReal_rpow_of_pos (hW_pos t ω)]
  have hlyap : (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ₂) ∂ℙ) ^ (-γ₂)⁻¹ ≤
      (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ₁) ∂ℙ) ^ (-γ₁)⁻¹ := by
    simpa only [hg_rpow] using lintegral_rpow_rpow_inv_le_of_le ℙ hg_meas hp₁ hp₁₂
  set e₁ : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (W t ω ^ γ₁) ∂ℙ
  set e₂ : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (W t ω ^ γ₂) ∂ℙ
  have he₁_fin : e₁ < ⊤ := hW_fin₁ t
  have hrhs_fin : e₁ ^ (-γ₁)⁻¹ < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp₂.le) he₁_fin.ne
  have hlhs_fin : e₂ ^ (-γ₂)⁻¹ < ⊤ := hlyap.trans_lt hrhs_fin
  have he₂_fin : e₂ < ⊤ := by
    have hpow := ENNReal.rpow_lt_top_of_nonneg hp₁.le hlhs_fin.ne
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hp₁.ne', ENNReal.rpow_one] at hpow
  have he₁_pos : 0 < e₁.toReal :=
    toReal_lintegral_ofReal_pos ℙ ((hW_meas t).pow_const γ₁)
      (fun ω ↦ Real.rpow_pos_of_pos (hW_pos t ω) γ₁) he₁_fin
  have he₂_pos : 0 < e₂.toReal :=
    toReal_lintegral_ofReal_pos ℙ ((hW_meas t).pow_const γ₂)
      (fun ω ↦ Real.rpow_pos_of_pos (hW_pos t ω) γ₂) he₂_fin
  have hreal_rpow : e₂.toReal ^ (-γ₂)⁻¹ ≤ e₁.toReal ^ (-γ₁)⁻¹ := by
    rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow]
    exact ENNReal.toReal_mono hrhs_fin.ne hlyap
  have hlog_le : (-γ₂)⁻¹ * Real.log e₂.toReal ≤ (-γ₁)⁻¹ * Real.log e₁.toReal := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos he₂_pos _) hreal_rpow
    rwa [Real.log_rpow he₂_pos, Real.log_rpow he₁_pos] at hlog
  have hmul_le : γ₁⁻¹ * Real.log e₁.toReal ≤ γ₂⁻¹ * Real.log e₂.toReal := by
    rw [inv_neg, neg_mul, inv_neg, neg_mul] at hlog_le
    linarith
  have ht_nonneg : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr t.cast_nonneg
  calc
    (t : ℝ)⁻¹ * γ₁⁻¹ * Real.log e₁.toReal
        = (t : ℝ)⁻¹ * (γ₁⁻¹ * Real.log e₁.toReal) := by ring
    _ ≤ (t : ℝ)⁻¹ * (γ₂⁻¹ * Real.log e₂.toReal) := mul_le_mul_of_nonneg_left hmul_le ht_nonneg
    _ = (t : ℝ)⁻¹ * γ₂⁻¹ * Real.log e₂.toReal := by ring

/-- When `E[W_t^γ] < ∞` for all `t` and all `γ < 0` sufficiently close to `0`,
`riskSensitiveCriterion ℙ W γ` converges as `γ → 0^-` to its supremum over
`{γ < 0 | ∀ t, E[W_t^γ] < ∞}`. -/
theorem tendsto_riskSensitiveCriterion_nhdsLT_zero {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t)) (hW_pos : ∀ t ω, 0 < W t ω)
    (hW_fin_nhds : ∀ᶠ (γ : ℝ) in 𝓝[<] (0 : ℝ),
      ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤) :
    Tendsto (riskSensitiveCriterion ℙ W) (𝓝[<] (0 : ℝ))
      (𝓝 (sSup ((riskSensitiveCriterion ℙ W) ''
        {γ : ℝ | γ < 0 ∧ ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤}))) := by
  set S : Set ℝ := {γ : ℝ | γ < 0 ∧ ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤}
  set L : EReal := sSup ((riskSensitiveCriterion ℙ W) '' S)
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨_, ⟨γ₁, hγ₁, rfl⟩, haγ₁⟩ := lt_sSup_iff.mp ha
    filter_upwards [Ioo_mem_nhdsLT hγ₁.1] with γ ⟨hγ₁γ, hγ0⟩
    exact haγ₁.trans_le (riskSensitiveCriterion_mono ℙ hW_meas hW_pos hγ₁γ.le hγ0 hγ₁.2)
  · filter_upwards [self_mem_nhdsWithin, hW_fin_nhds] with γ hγ0 hγ_fin
    exact (le_sSup (s := (riskSensitiveCriterion ℙ W) '' S) ⟨γ, ⟨hγ0, hγ_fin⟩, rfl⟩).trans_lt hb

/-- If `E[W_t^γ] < ∞` for all `t` and all `γ < 0` sufficiently close to `0`, then the left-hand
limit `C = lim_{γ → 0^-} C_γ` bounds the almost-sure log-growth rate of `W_t` from below. -/
theorem ae_sSup_riskSensitiveCriterion_le_liminf_inv_mul_log {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t)) (hW_pos : ∀ t ω, 0 < W t ω)
    (hW_fin_nhds : ∀ᶠ (γ : ℝ) in 𝓝[<] (0 : ℝ),
      ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤) :
    ∀ᵐ ω ∂ℙ,
      sSup ((riskSensitiveCriterion ℙ W) ''
        {γ : ℝ | γ < 0 ∧ ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤}) ≤
        liminf (fun t : ℕ ↦ (((t : ℝ)⁻¹ * Real.log (W t ω) : ℝ) : EReal)) atTop := by
  obtain ⟨γ₀, hγ₀_neg, hγ₀⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hW_fin_nhds
  set γ : ℕ → ℝ := fun n ↦ γ₀ / ((n : ℝ) + 2)
  have hγ_mem : ∀ n : ℕ, γ n ∈ Set.Ioo γ₀ 0 := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hn_gt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hγ₀_lt : γ₀ < 0 := hγ₀_neg
    refine ⟨?_, div_neg_of_neg_of_pos hγ₀_lt hn_pos⟩
    dsimp [γ]
    rw [lt_div_iff₀ hn_pos]
    nlinarith
  have htend_γ : Tendsto γ atTop (𝓝[<] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n ↦ (hγ_mem n).2)
    have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [γ] using tendsto_const_nhds.div_atTop hadd
  have htend_C :=
    (tendsto_riskSensitiveCriterion_nhdsLT_zero ℙ hW_meas hW_pos hW_fin_nhds).comp htend_γ
  have hae_all : ∀ᵐ ω ∂ℙ, ∀ n : ℕ,
      riskSensitiveCriterion ℙ W (γ n) ≤
        liminf (fun t : ℕ ↦ (((t : ℝ)⁻¹ * Real.log (W t ω) : ℝ) : EReal)) atTop :=
    ae_all_iff.mpr fun n ↦
      ae_riskSensitiveCriterion_le_liminf_inv_mul_log ℙ hW_meas hW_pos (hγ_mem n).2 (hγ₀ (hγ_mem n))
  filter_upwards [hae_all] with ω hω
  exact le_of_tendsto' htend_C hω

/-- If the supremum `C = sSup {C_γ | γ < 0, ∀ t, E[W_t^γ] < ∞}` is strictly positive, then the
barrier hitting times `T_b = inf {t ∈ ℕ : W_t > b}` have finite expectation for every `b : ℝ`. -/
theorem lintegral_hittingAfter_gt_lt_top_of_sSup_riskSensitiveCriterion_pos {Ω : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t)) (hW_pos : ∀ t ω, 0 < W t ω)
    (hC_pos : (0 : EReal) < sSup ((riskSensitiveCriterion ℙ W) ''
      {γ : ℝ | γ < 0 ∧ ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤}))
    (b : ℝ) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter W (Set.Ioi b) 0 ω) ∂ℙ) < ⊤ := by
  obtain ⟨_, ⟨γ, hγ, rfl⟩, hγ_pos⟩ := lt_sSup_iff.mp hC_pos
  exact lintegral_hittingAfter_gt_lt_top_of_riskSensitiveCriterion_pos
    ℙ hW_meas hW_pos hγ.1 hγ.2 hγ_pos b

/-- If the supremum `C = sSup {C_γ | γ < 0, ∀ t, E[W_t^γ] < ∞}` is strictly positive, then the
expected barrier hitting times satisfy `limsup_{b → +∞} E[T_b] / log b ≤ C⁻¹`. -/
theorem limsup_lintegral_hittingAfter_gt_div_log_le_of_sSup {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t)) (hW_pos : ∀ t ω, 0 < W t ω)
    (hC_pos : (0 : EReal) < sSup ((riskSensitiveCriterion ℙ W) ''
      {γ : ℝ | γ < 0 ∧ ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤})) :
    limsup (fun b : ℝ ↦
        (∫⁻ ω, ENat.toENNReal (hittingAfter W (Set.Ioi b) 0 ω) ∂ℙ) /
          (ENNReal.ofReal b).log.abs)
      atTop ≤
      (sSup ((riskSensitiveCriterion ℙ W) ''
        {γ : ℝ | γ < 0 ∧ ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤})).toENNReal⁻¹ := by
  set S : Set ℝ := {γ : ℝ | γ < 0 ∧ ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤}
  set L : EReal := sSup ((riskSensitiveCriterion ℙ W) '' S)
  have hbound_of_lt : ∀ r : ℝ, 0 < r → (r : EReal) < L →
      limsup (fun b : ℝ ↦
        (∫⁻ ω, ENat.toENNReal (hittingAfter W (Set.Ioi b) 0 ω) ∂ℙ) /
          (ENNReal.ofReal b).log.abs) atTop ≤ (ENNReal.ofReal r)⁻¹ := by
    intro r hr0 hrL
    obtain ⟨_, ⟨γ, hγ, rfl⟩, hrγ⟩ := lt_sSup_iff.mp hrL
    have hγ_pos : (0 : EReal) < riskSensitiveCriterion ℙ W γ :=
      (EReal.coe_pos.mpr hr0).trans hrγ
    have hinv_le : (riskSensitiveCriterion ℙ W γ).toENNReal⁻¹ ≤ (ENNReal.ofReal r)⁻¹ := by
      refine ENNReal.inv_le_inv.mpr ?_
      rw [← EReal.real_coe_toENNReal r]
      exact EReal.toENNReal_le_toENNReal hrγ.le
    exact (limsup_lintegral_hittingAfter_gt_div_log_le ℙ hW_meas hW_pos hγ.1 hγ.2 hγ_pos).trans
      hinv_le
  cases hL : L with
  | bot =>
    rw [hL] at hC_pos
    exact absurd hC_pos (not_lt_of_gt EReal.bot_lt_zero)
  | top =>
    simp only [EReal.toENNReal_top, ENNReal.inv_top]
    have htend : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
      have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hadd
      have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0).congr fun _ ↦ rfl
      refine hof.congr fun n ↦ ?_
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [ENNReal.ofReal_inv_of_pos hn]
    refine ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact hbound_of_lt ((n : ℝ) + 1) hn (hL ▸ EReal.coe_lt_top _)
  | coe c =>
    rw [hL] at hC_pos
    have hc_pos : 0 < c := EReal.coe_pos.mp hC_pos
    rw [EReal.real_coe_toENNReal]
    set seq : ℕ → ℝ := fun n ↦ c - c / ((n : ℝ) + 2)
    have htend_seq : Tendsto seq atTop (𝓝 c) := by
      have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hdiv0 : Tendsto (fun n : ℕ ↦ c / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hadd
      simpa [seq] using tendsto_const_nhds.sub hdiv0
    have htend_inv : Tendsto (fun n : ℕ ↦ (ENNReal.ofReal (seq n))⁻¹)
        atTop (𝓝 (ENNReal.ofReal c)⁻¹) :=
      (continuous_inv.continuousAt.tendsto.comp
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_seq))
    refine ge_of_tendsto htend_inv (Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv_lt : c / ((n : ℝ) + 2) < c :=
      div_lt_self hc_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hdiv_pos : 0 < c / ((n : ℝ) + 2) := div_pos hc_pos hn_pos
    exact hbound_of_lt (seq n) (sub_pos.mpr hdiv_lt)
      (hL ▸ EReal.coe_lt_coe_iff.mpr (sub_lt_self c hdiv_pos))

/-- When `E[W_t^γ] < ∞` for all `t` and all `γ < 0` sufficiently close to `0`, the left-hand
limit `C = lim_{γ → 0^-} C_γ` exists in `EReal`, bounds `liminf_{t → ∞} t⁻¹ log W_t` from below
almost surely, and when `0 < C` ensures finite expected hitting times `E[T_b] < ∞` for all
`b : ℝ` with `limsup_{b → +∞} E[T_b] / log b ≤ C⁻¹`. -/
theorem exists_tendsto_riskSensitiveCriterion_nhdsLT_zero {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {W : ℕ → Ω → ℝ} (hW_meas : ∀ t, Measurable (W t)) (hW_pos : ∀ t ω, 0 < W t ω)
    (hW_fin_nhds : ∀ᶠ (γ : ℝ) in 𝓝[<] (0 : ℝ),
      ∀ t, (∫⁻ ω, ENNReal.ofReal (W t ω ^ γ) ∂ℙ) < ⊤) :
    ∃ C : EReal,
      Tendsto (riskSensitiveCriterion ℙ W) (𝓝[<] (0 : ℝ)) (𝓝 C) ∧
      (∀ᵐ ω ∂ℙ, C ≤ liminf (fun t : ℕ ↦ (((t : ℝ)⁻¹ * Real.log (W t ω) : ℝ) : EReal)) atTop) ∧
      ((0 : EReal) < C →
        (∀ b : ℝ, (∫⁻ ω, ENat.toENNReal (hittingAfter W (Set.Ioi b) 0 ω) ∂ℙ) < ⊤) ∧
        limsup (fun b : ℝ ↦
            (∫⁻ ω, ENat.toENNReal (hittingAfter W (Set.Ioi b) 0 ω) ∂ℙ) /
              (ENNReal.ofReal b).log.abs)
          atTop ≤ C.toENNReal⁻¹) := by
  refine ⟨_, tendsto_riskSensitiveCriterion_nhdsLT_zero ℙ hW_meas hW_pos hW_fin_nhds,
    ae_sSup_riskSensitiveCriterion_le_liminf_inv_mul_log ℙ hW_meas hW_pos hW_fin_nhds,
    fun hC ↦ ⟨fun b ↦
      lintegral_hittingAfter_gt_lt_top_of_sSup_riskSensitiveCriterion_pos
        ℙ hW_meas hW_pos hC b,
      limsup_lintegral_hittingAfter_gt_div_log_le_of_sSup ℙ hW_meas hW_pos hC⟩⟩

/-! ### Subsection 3.3: Estimation -/

/-- Trajectory exponential convergence rate bounds for a real-valued estimator `Z_t` of `θ : ℝ`
from the exponential convergence rate of the mean squared error `E[|Z_t - θ|^2]`. -/
theorem prob_expConvRate_sq_dist_le_and_dist_le {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ t, Measurable (Z t)) (θ : ℝ) :
    ℙ {ω | expConvRate (fun t ↦ ENNReal.ofReal (|Z t ω - θ| ^ 2)) ≤
        expConvRate (fun t ↦ ∫⁻ ω', ENNReal.ofReal (|Z t ω' - θ| ^ 2) ∂ℙ) ∧
      expConvRate (fun t ↦ ENNReal.ofReal |Z t ω - θ|) ≤
        expConvRate (fun t ↦ ∫⁻ ω', ENNReal.ofReal (|Z t ω' - θ| ^ 2) ∂ℙ) ^ ((2 : ℝ)⁻¹)} = 1 := by
  have hsq_meas : ∀ t, Measurable (fun ω ↦ |Z t ω - θ| ^ 2) := fun t ↦
    (continuous_abs.measurable.comp ((hZ_meas t).sub measurable_const)).pow_const 2
  have hprob := prob_expConvRate_le_lintegral ℙ hsq_meas (fun _ _ ↦ sq_nonneg _)
  have hset : {ω | expConvRate (fun t ↦ ENNReal.ofReal (|Z t ω - θ| ^ 2)) ≤
      expConvRate (fun t ↦ ∫⁻ ω', ENNReal.ofReal (|Z t ω' - θ| ^ 2) ∂ℙ)} =
      {ω | expConvRate (fun t ↦ ENNReal.ofReal (|Z t ω - θ| ^ 2)) ≤
        expConvRate (fun t ↦ ∫⁻ ω', ENNReal.ofReal (|Z t ω' - θ| ^ 2) ∂ℙ) ∧
        expConvRate (fun t ↦ ENNReal.ofReal |Z t ω - θ|) ≤
          expConvRate (fun t ↦ ∫⁻ ω', ENNReal.ofReal (|Z t ω' - θ| ^ 2) ∂ℙ) ^ ((2 : ℝ)⁻¹)} := by
    ext ω
    simp only [mem_ofPred_eq, iff_self_and]
    intro hle
    have h2 : expConvRate (fun t ↦ ENNReal.ofReal (|Z t ω - θ| ^ 2)) =
        expConvRate (fun t ↦ ENNReal.ofReal |Z t ω - θ|) ^ (2 : ℝ) := by
      have hcongr : (fun t ↦ ENNReal.ofReal (|Z t ω - θ| ^ 2)) =
          fun t ↦ ENNReal.ofReal |Z t ω - θ| ^ (2 : ℝ) := by
        ext t
        rw [ENNReal.ofReal_pow (abs_nonneg _), ENNReal.rpow_two]
      rw [hcongr, expConvRate_rpow _ zero_lt_two]
    rw [h2] at hle
    have hrpow := ENNReal.rpow_le_rpow hle (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one] at hrpow
  rwa [← hset]

/-- Almost-sure trajectory exponential convergence rate bound for an estimator `Z_t` in a metric
space `(K, d)` from the exponential convergence rate of the mean distance `E[d(Z_t, θ)]`. -/
theorem prob_expConvRate_dist_le_lintegral {Ω K : Type*} [MeasurableSpace Ω]
    [MetricSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {Z : ℕ → Ω → K} (hZ_meas : ∀ t, Measurable (Z t)) (θ : K) :
    ℙ {ω | expConvRate (fun t ↦ ENNReal.ofReal (dist (Z t ω) θ)) ≤
        expConvRate (fun t ↦ ∫⁻ ω', ENNReal.ofReal (dist (Z t ω') θ) ∂ℙ)} = 1 :=
  prob_expConvRate_le_lintegral ℙ
    (fun t ↦ (continuous_id.dist continuous_const).measurable.comp (hZ_meas t))
    (fun _ _ ↦ dist_nonneg)

/-- If a metric-space estimator `Z_t` converges in `L¹(μ)` to `θ` (so `∫⁻ d(Z_t, θ) ∂μ → 0` in
`ℝ≥0∞`), then the integral exponential convergence rate of `d(Z_t, θ)` is at most `1`, and
therefore `expConvRate (fun t ↦ ENNReal.ofReal (dist (Z t ω) θ)) ≤ 1` `μ`-almost everywhere. -/
theorem ae_expConvRate_dist_le_one_of_tendsto_lintegral {Ω K : Type*} [MeasurableSpace Ω]
    [MetricSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (μ : Measure Ω)
    {Z : ℕ → Ω → K} (hZ_meas : ∀ t, Measurable (Z t)) (θ : K)
    (htend : Tendsto (fun t ↦ ∫⁻ ω, ENNReal.ofReal (dist (Z t ω) θ) ∂μ) atTop (𝓝 0)) :
    expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (dist (Z t ω) θ) ∂μ) ≤ 1 ∧
      ∀ᵐ ω ∂μ, expConvRate (fun t ↦ ENNReal.ofReal (dist (Z t ω) θ)) ≤ 1 := by
  have hev : ∀ᶠ t in atTop, (∫⁻ ω, ENNReal.ofReal (dist (Z t ω) θ) ∂μ) ≤ 1 :=
    htend.eventually (ge_mem_nhds zero_lt_one)
  have hrate : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (dist (Z t ω) θ) ∂μ) ≤ 1 :=
    (expConvRate_mono hev).trans_eq expConvRate_const_one
  refine ⟨hrate, ?_⟩
  have hae := ae_expConvRate_le_lintegral μ (X := fun t ω ↦ dist (Z t ω) θ)
    (fun t ↦ (continuous_id.dist (continuous_const (y := θ))).measurable.comp (hZ_meas t))
    (fun _ _ ↦ dist_nonneg)
  exact hae.mono fun _ hω ↦ hω.trans hrate

/-- Integrability of the `ε`-ball hitting time `hittingAfter Z (Metric.ball θ ε) 0` for a
metric-space estimator `Z_t` whose expected distance `E[d(Z_t, θ)]` converges exponentially
fast with rate `< 1`. -/
theorem lintegral_hittingAfter_ball_lt_top {Ω K : Type*} [MeasurableSpace Ω]
    [MetricSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {Z : ℕ → Ω → K} (hZ_meas : ∀ t, Measurable (Z t)) (θ : K)
    (hA : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (dist (Z t ω) θ) ∂ℙ) < 1)
    {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter Z (Metric.ball θ ε) 0 ω) ∂ℙ) < ⊤ := by
  have heq : hittingAfter Z (Metric.ball θ ε) 0 =
      hittingAfter (fun t ω ↦ dist (Z t ω) θ) (Set.Iio ε) 0 :=
    hittingAfter_congr_nat 0 fun _ _ ↦ Metric.mem_ball
  rw [heq]
  exact lintegral_hittingAfter_lt_top_of_expConvRate_lt_one ℙ
    (fun t ↦ (continuous_id.dist (continuous_const (y := θ))).measurable.comp (hZ_meas t))
    (fun _ _ ↦ dist_nonneg) hA hε

/-- Logarithmic growth bound for the expected `ε`-ball hitting time of a metric-space estimator
`Z_t` when `A = expConvRate (E[d(Z_t, θ)]) < 1`. -/
theorem limsup_lintegral_hittingAfter_ball_div_abs_log_le {Ω K : Type*} [MeasurableSpace Ω]
    [MetricSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {Z : ℕ → Ω → K} (hZ_meas : ∀ t, Measurable (Z t)) (θ : K)
    (hA : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (dist (Z t ω) θ) ∂ℙ) < 1) :
    limsup (fun ε : ℝ ↦
        (∫⁻ ω, ENat.toENNReal (hittingAfter Z (Metric.ball θ ε) 0 ω) ∂ℙ) /
          (ENNReal.ofReal ε).log.abs)
      (𝓝[>] 0) ≤
      (expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (dist (Z t ω) θ) ∂ℙ)).log.abs⁻¹ := by
  have heq : ∀ ε : ℝ, hittingAfter Z (Metric.ball θ ε) 0 =
      hittingAfter (fun t ω ↦ dist (Z t ω) θ) (Set.Iio ε) 0 := fun _ ↦
    hittingAfter_congr_nat 0 fun _ _ ↦ Metric.mem_ball
  simp_rw [heq]
  exact limsup_lintegral_hittingAfter_div_abs_log_le ℙ
    (fun t ↦ (continuous_id.dist (continuous_const (y := θ))).measurable.comp (hZ_meas t))
    (fun _ _ ↦ dist_nonneg) hA

/-- For a real-valued estimator `Z_t` of `θ : ℝ` whose mean squared error has exponential
convergence rate `C = expConvRate (E[|Z_t - θ|^2]) < 1`, the expected `ε`-ball hitting times
`τ_ε = hittingAfter Z (Metric.ball θ ε) 0` are finite for every `ε > 0` and satisfy
`limsup_{ε → 0^+} E[τ_ε] / |log ε| ≤ |log √C|⁻¹`. -/
theorem limsup_lintegral_hittingAfter_ball_div_abs_log_le_of_sq {Ω : Type*} [MeasurableSpace Ω]
    (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ t, Measurable (Z t)) (θ : ℝ)
    (hC : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (|Z t ω - θ| ^ 2) ∂ℙ) < 1) :
    (∀ ε : ℝ, 0 < ε → (∫⁻ ω, ENat.toENNReal (hittingAfter Z (Metric.ball θ ε) 0 ω) ∂ℙ) < ⊤) ∧
    limsup (fun ε : ℝ ↦
        (∫⁻ ω, ENat.toENNReal (hittingAfter Z (Metric.ball θ ε) 0 ω) ∂ℙ) /
          (ENNReal.ofReal ε).log.abs)
      (𝓝[>] 0) ≤
      (expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (|Z t ω - θ| ^ 2) ∂ℙ) ^
        ((2 : ℝ)⁻¹)).log.abs⁻¹ := by
  have hdist_le : ∀ t : ℕ,
      ∫⁻ ω, ENNReal.ofReal (dist (Z t ω) θ) ∂ℙ ≤
        (∫⁻ ω, ENNReal.ofReal (|Z t ω - θ| ^ 2) ∂ℙ) ^ ((2 : ℝ)⁻¹) := by
    intro t
    have hlyap := lintegral_ofReal_rpow_le_of_le ℙ (X := fun ω ↦ |Z t ω - θ|)
      (continuous_abs.measurable.comp ((hZ_meas t).sub measurable_const))
      (fun ω ↦ abs_nonneg (Z t ω - θ)) zero_lt_one (by norm_num : (1 : ℝ) ≤ 2)
    simpa only [Real.dist_eq, Real.rpow_one, inv_one, ENNReal.rpow_one, Real.rpow_two] using hlyap
  have hrate_le : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (dist (Z t ω) θ) ∂ℙ) ≤
      expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (|Z t ω - θ| ^ 2) ∂ℙ) ^ ((2 : ℝ)⁻¹) := by
    refine (expConvRate_mono (Eventually.of_forall hdist_le)).trans_eq ?_
    exact expConvRate_rpow _ (by norm_num)
  have hrpow_lt_one :
      expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (|Z t ω - θ| ^ 2) ∂ℙ) ^ ((2 : ℝ)⁻¹) < 1 := by
    simpa only [ENNReal.one_rpow] using
      ENNReal.rpow_lt_rpow hC (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hA : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (dist (Z t ω) θ) ∂ℙ) < 1 :=
    hrate_le.trans_lt hrpow_lt_one
  refine ⟨fun ε hε ↦ lintegral_hittingAfter_ball_lt_top ℙ hZ_meas θ hA hε, ?_⟩
  refine (limsup_lintegral_hittingAfter_ball_div_abs_log_le ℙ hZ_meas θ hA).trans ?_
  by_cases h0 : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (|Z t ω - θ| ^ 2) ∂ℙ) = 0
  · have hA0 : expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (dist (Z t ω) θ) ∂ℙ) = 0 :=
      le_antisymm (hrate_le.trans_eq (by rw [h0, ENNReal.zero_rpow_of_pos (by positivity)]))
        zero_le
    simp [hA0]
  · rw [ENNReal.inv_le_inv]
    have hlog_le :
        (expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (dist (Z t ω) θ) ∂ℙ)).log ≤
          (expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (|Z t ω - θ| ^ 2) ∂ℙ) ^
            ((2 : ℝ)⁻¹)).log :=
      ENNReal.log_monotone hrate_le
    have hrhs_neg :
        (expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (|Z t ω - θ| ^ 2) ∂ℙ) ^
          ((2 : ℝ)⁻¹)).log ≤ 0 := by
      rw [← ENNReal.log_one]
      exact ENNReal.log_monotone hrpow_lt_one.le
    cases hl : (expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (dist (Z t ω) θ) ∂ℙ)).log with
    | bot => simp
    | top =>
      rw [hl] at hlog_le
      exact absurd (hlog_le.trans hrhs_neg) (not_le_of_gt (EReal.coe_lt_top 0))
    | coe x =>
      have hx : x ≤ 0 := EReal.coe_nonpos.mp (hl ▸ hlog_le.trans hrhs_neg)
      have hne_zero :
          expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (|Z t ω - θ| ^ 2) ∂ℙ) ^ ((2 : ℝ)⁻¹) ≠ 0 := by
        simpa [ENNReal.rpow_eq_zero_iff] using fun h ↦ h0 h
      have hne_top :
          expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (|Z t ω - θ| ^ 2) ∂ℙ) ^ ((2 : ℝ)⁻¹) ≠ ⊤ :=
        (hrpow_lt_one.trans ENNReal.one_lt_top).ne
      set r : ℝ≥0∞ :=
        expConvRate (fun t ↦ ∫⁻ ω, ENNReal.ofReal (|Z t ω - θ| ^ 2) ∂ℙ) ^ ((2 : ℝ)⁻¹)
      have hr_log : r.log = (Real.log r.toReal : EReal) :=
        ENNReal.log_pos_real hne_zero hne_top
      have hr_neg : Real.log r.toReal < 0 := by
        have hr1 : r.toReal < 1 := by
          simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hrpow_lt_one
        exact Real.log_neg (ENNReal.toReal_pos hne_zero hne_top) hr1
      rw [hr_log] at hlog_le
      rw [hl, EReal.coe_le_coe_iff] at hlog_le
      rw [hr_log, EReal.abs_def, EReal.abs_def, abs_of_nonpos hx, abs_of_neg hr_neg]
      exact ENNReal.ofReal_le_ofReal (neg_le_neg hlog_le)

/-! ### Joint non-vacuity and compiled-source erratum counterexample -/

/-- Fair coin-flip probability measure on `Bool` for non-vacuity and counterexample witnesses. -/
private noncomputable def boolFairMeasure : Measure Bool :=
  ((2 : ℝ≥0∞)⁻¹) • Measure.dirac true + ((2 : ℝ≥0∞)⁻¹) • Measure.dirac false

private theorem isProbabilityMeasure_boolFairMeasure : IsProbabilityMeasure boolFairMeasure := by
  refine ⟨?_⟩
  simp only [boolFairMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)

/-- Joint non-vacuity witness on a non-degenerate two-state probability space `(Bool, ℙ)`:
the two-state wealth process `W t true = 2^t`, `W t false = 4^t` has strictly positive atom weights
`0 < ℙ {true}` and `0 < ℙ {false}`, distinct trajectories `W 1 true ≠ W 1 false`, finite negative
moments `E[W_t^γ] < ∞` for all `γ < 0` and `t ∈ ℕ` (hence also eventually on `𝓝[<] 0`), strictly
positive risk-sensitive growth rate `0 < riskSensitiveCriterion ℙ W (-1)`, and exponential
convergence rate `< 1` for `E[W_t^{-1}]`. -/
theorem exists_nondegenerate_riskSensitive_and_expConv_witness :
    ∃ (ℙ : Measure Bool) (_ : IsProbabilityMeasure ℙ) (W : ℕ → Bool → ℝ),
      0 < ℙ {true} ∧
      0 < ℙ {false} ∧
      W 1 true ≠ W 1 false ∧
      (∀ t, Measurable (W t)) ∧
      (∀ t b, 0 < W t b) ∧
      (∀ γ < (0 : ℝ), ∀ t, (∫⁻ b, ENNReal.ofReal (W t b ^ γ) ∂ℙ) < ⊤) ∧
      (∀ᶠ (γ : ℝ) in 𝓝[<] (0 : ℝ), ∀ t, (∫⁻ b, ENNReal.ofReal (W t b ^ γ) ∂ℙ) < ⊤) ∧
      (0 : EReal) < riskSensitiveCriterion ℙ W (-1) ∧
      expConvRate (fun t ↦ ∫⁻ b, ENNReal.ofReal (W t b ^ (-1 : ℝ)) ∂ℙ) < 1 := by
  let _ : IsProbabilityMeasure boolFairMeasure := isProbabilityMeasure_boolFairMeasure
  let W : ℕ → Bool → ℝ := fun t b ↦ if b then (2 : ℝ) ^ t else (4 : ℝ) ^ t
  have hW_meas : ∀ t, Measurable (W t) := fun _ ↦ measurable_of_countable _
  have hW_pos : ∀ t b, 0 < W t b := fun t b ↦ by
    dsimp [W]
    split_ifs <;> positivity
  have hhalf_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  have hprob_true : 0 < boolFairMeasure {true} := by
    simp only [boolFairMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton true),
      Set.indicator_of_notMem (by simp : false ∉ ({true} : Set Bool)),
      Pi.one_apply, mul_one, mul_zero, add_zero]
    exact hhalf_pos
  have hprob_false : 0 < boolFairMeasure {false} := by
    simp only [boolFairMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simp : true ∉ ({false} : Set Bool)),
      Set.indicator_of_mem (Set.mem_singleton false),
      Pi.one_apply, mul_one, mul_zero, zero_add]
    exact hhalf_pos
  have hW_distinct : W 1 true ≠ W 1 false := by
    dsimp [W]
    norm_num
  have hhalf_top : (2 : ℝ≥0∞)⁻¹ < ⊤ := ENNReal.inv_lt_top.mpr zero_lt_two
  have hW_fin : ∀ (γ : ℝ), ∀ t : ℕ, (∫⁻ b, ENNReal.ofReal (W t b ^ γ) ∂boolFairMeasure) < ⊤ := by
    intro γ t
    simp only [boolFairMeasure, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top hhalf_top ENNReal.ofReal_lt_top,
        ENNReal.mul_lt_top hhalf_top ENNReal.ofReal_lt_top⟩
  have hhalf_ne_zero : (2 : ℝ≥0∞)⁻¹ ≠ 0 := hhalf_pos.ne'
  have he_eq : ∀ t : ℕ,
      ∫⁻ b, ENNReal.ofReal (W t b ^ (-1 : ℝ)) ∂boolFairMeasure =
        (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ ^ t + (4 : ℝ≥0∞)⁻¹ ^ t) := by
    intro t
    have h2 : ENNReal.ofReal (((2 : ℝ) ^ t) ^ (-1 : ℝ)) = (2 : ℝ≥0∞)⁻¹ ^ t := by
      rw [← ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ t),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, ENNReal.rpow_neg_one,
        ← ENNReal.inv_pow]
    have h4 : ENNReal.ofReal (((4 : ℝ) ^ t) ^ (-1 : ℝ)) = (4 : ℝ≥0∞)⁻¹ ^ t := by
      rw [← ENNReal.ofReal_rpow_of_pos (by positivity : (0 : ℝ) < (4 : ℝ) ^ t),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, ENNReal.rpow_neg_one,
        ← ENNReal.inv_pow]
    simp only [boolFairMeasure, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul, W, ↓reduceIte,
      Bool.false_eq_true]
    rw [h2, h4, mul_add]
  have hrate_eq :
      expConvRate (fun t ↦ ∫⁻ b, ENNReal.ofReal (W t b ^ (-1 : ℝ)) ∂boolFairMeasure) =
        (2 : ℝ≥0∞)⁻¹ := by
    have hcongr : (fun t ↦ ∫⁻ b, ENNReal.ofReal (W t b ^ (-1 : ℝ)) ∂boolFairMeasure) =
        fun t ↦ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ ^ t + (4 : ℝ≥0∞)⁻¹ ^ t) := funext he_eq
    rw [hcongr, expConvRate_const_mul hhalf_ne_zero hhalf_top.ne]
    refine le_antisymm ?_ ?_
    · have hle : ∀ t : ℕ, (2 : ℝ≥0∞)⁻¹ ^ t + (4 : ℝ≥0∞)⁻¹ ^ t ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ t := by
        intro t
        have h42 : (4 : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ :=
          ENNReal.inv_le_inv.mpr (by norm_num)
        calc
          (2 : ℝ≥0∞)⁻¹ ^ t + (4 : ℝ≥0∞)⁻¹ ^ t ≤ (2 : ℝ≥0∞)⁻¹ ^ t + (2 : ℝ≥0∞)⁻¹ ^ t := by
            gcongr
          _ = 2 * (2 : ℝ≥0∞)⁻¹ ^ t := (two_mul _).symm
      refine (expConvRate_mono (Eventually.of_forall hle)).trans_eq ?_
      rw [expConvRate_const_mul two_ne_zero ENNReal.ofNat_ne_top, expConvRate_geom]
    · refine (expConvRate_geom (2 : ℝ≥0∞)⁻¹).symm.trans_le ?_
      exact expConvRate_mono (Eventually.of_forall fun _ ↦ le_self_add)
  have hrate_lt :
      expConvRate (fun t ↦ ∫⁻ b, ENNReal.ofReal (W t b ^ (-1 : ℝ)) ∂boolFairMeasure) < 1 := by
    rw [hrate_eq, ENNReal.inv_lt_one]
    norm_num
  have hC_pos : (0 : EReal) < riskSensitiveCriterion boolFairMeasure W (-1) := by
    have hexp := exp_mul_riskSensitiveCriterion_eq_expConvRate
      boolFairMeasure hW_meas hW_pos (by norm_num : (-1 : ℝ) < 0) (hW_fin (-1))
    rw [hrate_eq] at hexp
    have hlog_eq : ((-1 : ℝ) : EReal) * riskSensitiveCriterion boolFairMeasure W (-1) =
        ((2 : ℝ≥0∞)⁻¹).log := by
      rw [← hexp, EReal.log_exp]
    have hlog_neg : ((2 : ℝ≥0∞)⁻¹).log < 0 := by
      rw [ENNReal.log_lt_zero_iff, ENNReal.inv_lt_one]
      norm_num
    rw [← hlog_eq] at hlog_neg
    by_contra hle
    push Not at hle
    have hmul_nonneg :
        (0 : EReal) ≤ ((-1 : ℝ) : EReal) * riskSensitiveCriterion boolFairMeasure W (-1) := by
      rw [EReal.coe_neg, EReal.coe_one, neg_one_mul, EReal.neg_nonneg]
      exact hle
    exact not_le_of_gt hlog_neg hmul_nonneg
  exact ⟨boolFairMeasure, isProbabilityMeasure_boolFairMeasure, W, hprob_true, hprob_false,
    hW_distinct, hW_meas, hW_pos, fun γ _ ↦ hW_fin γ,
    Eventually.of_forall (fun γ ↦ hW_fin γ), hC_pos, hrate_lt⟩

/-- There exist a probability space, a nonnegative Borel-measurable objective `f : ℝ → ℝ`
attaining its global minimum `f_min` (`IsLeast (Set.range f) f_min`), and a measurable process
`X : ℕ → Bool → ℝ` such that `A = expConvRate (E[f(X_t) - f_min]) = 2⁻¹ < 1`, yet for **every**
fixed threshold `ε ∈ (0, 1)` the constant-in-`t` quantity
`limsup_{t → ∞} E[τ_ε] / |log ε| = E[τ_ε] / |log ε|` strictly exceeds `|log A|⁻¹`. -/
theorem counterexample_fixed_eps_sublevel_hitting_bound :
    ∃ (ℙ : Measure Bool) (_ : IsProbabilityMeasure ℙ)
      (f : ℝ → ℝ) (f_min : ℝ) (X : ℕ → Bool → ℝ),
      Measurable f ∧ (∀ x : ℝ, 0 ≤ f x) ∧ IsLeast (Set.range f) f_min ∧
      (∀ t, Measurable (X t)) ∧
      expConvRate (fun t ↦ ∫⁻ b, ENNReal.ofReal (f (X t b) - f_min) ∂ℙ) = (2 : ℝ≥0∞)⁻¹ ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (expConvRate (fun t ↦ ∫⁻ b, ENNReal.ofReal (f (X t b) - f_min) ∂ℙ)).log.abs⁻¹ <
          limsup (fun _t : ℕ ↦
            (∫⁻ b, ENat.toENNReal
              (hittingAfter X {x : ℝ | f x < f_min + ε} 0 b) ∂ℙ) /
              (ENNReal.ofReal ε).log.abs) atTop := by
  let _ : IsProbabilityMeasure boolFairMeasure := isProbabilityMeasure_boolFairMeasure
  let f : ℝ → ℝ := abs
  let f_min : ℝ := 0
  let X : ℕ → Bool → ℝ := fun t b ↦ if b then 4 * (2 : ℝ)⁻¹ ^ t else 8 * (2 : ℝ)⁻¹ ^ t
  have hf_meas : Measurable f := continuous_abs.measurable
  have hf_nonneg : ∀ x : ℝ, 0 ≤ f x := abs_nonneg
  have hmin : IsLeast (Set.range f) f_min :=
    ⟨⟨0, abs_zero⟩, by rintro _ ⟨x, rfl⟩; exact abs_nonneg x⟩
  have hX_meas : ∀ t, Measurable (X t) := fun _ ↦ measurable_of_countable _
  have hX_nonneg : ∀ t b, 0 ≤ X t b := fun t b ↦ by
    dsimp [X]
    split_ifs <;> positivity
  have hfX : ∀ t b, f (X t b) - f_min = X t b := fun t b ↦ by
    dsimp [f, f_min]
    rw [sub_zero, abs_of_nonneg (hX_nonneg t b)]
  have hhalf_ofReal : ENNReal.ofReal (2 : ℝ)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hrate :
      expConvRate (fun t ↦ ∫⁻ b, ENNReal.ofReal (f (X t b) - f_min) ∂boolFairMeasure) =
        (2 : ℝ≥0∞)⁻¹ := by
    have hev : (fun t ↦ ∫⁻ b, ENNReal.ofReal (f (X t b) - f_min) ∂boolFairMeasure) =ᶠ[atTop]
        fun t ↦ (6 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ t := by
      filter_upwards with t
      have h2 : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ t) = (2 : ℝ≥0∞)⁻¹ ^ t := by
        rw [ENNReal.ofReal_pow (by positivity), hhalf_ofReal]
      simp_rw [hfX]
      simp only [boolFairMeasure, lintegral_add_measure, lintegral_smul_measure,
        lintegral_dirac' _ (measurable_of_countable _), smul_eq_mul, X, ↓reduceIte,
        Bool.false_eq_true]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, h2]
      calc
        (2 : ℝ≥0∞)⁻¹ * (4 * (2 : ℝ≥0∞)⁻¹ ^ t) + (2 : ℝ≥0∞)⁻¹ * (8 * (2 : ℝ≥0∞)⁻¹ ^ t)
            = ((2 : ℝ≥0∞)⁻¹ * 4 + (2 : ℝ≥0∞)⁻¹ * 8) * (2 : ℝ≥0∞)⁻¹ ^ t := by ring
        _ = 6 * (2 : ℝ≥0∞)⁻¹ ^ t := by
              congr 1
              have h4 : (2 : ℝ≥0∞)⁻¹ * 4 = (2 : ℝ≥0∞)⁻¹ * (2 * 2) := by norm_num
              have h8 : (2 : ℝ≥0∞)⁻¹ * 8 = (2 : ℝ≥0∞)⁻¹ * (2 * 4) := by norm_num
              rw [h4, h8, ← mul_assoc, ← mul_assoc,
                ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, one_mul]
              norm_num
    rw [expConvRate_congr hev,
      expConvRate_const_mul (by norm_num) ENNReal.ofNat_ne_top, expConvRate_geom]
  refine ⟨boolFairMeasure, isProbabilityMeasure_boolFairMeasure, f, f_min, X,
    hf_meas, hf_nonneg, hmin, hX_meas, hrate, ?_⟩
  rintro ε ⟨hε0, hε1⟩
  rw [hrate, limsup_const]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogε_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hneg_logε_pos : 0 < -Real.log ε := neg_pos.mpr hlogε_neg
  have habs_half : ((2 : ℝ≥0∞)⁻¹).log.abs = ENNReal.ofReal (Real.log 2) := by
    rw [← hhalf_ofReal, ENNReal.log_ofReal_of_pos (by positivity), EReal.abs_def, Real.log_inv,
      abs_neg, abs_of_pos hlog2_pos]
  have habs_ε : (ENNReal.ofReal ε).log.abs = ENNReal.ofReal (-Real.log ε) := by
    rw [ENNReal.log_ofReal_of_pos hε0, EReal.abs_def, abs_of_neg hlogε_neg]
  have hlhs : ((2 : ℝ≥0∞)⁻¹).log.abs⁻¹ = ENNReal.ofReal ((Real.log 2)⁻¹) := by
    rw [habs_half, ENNReal.ofReal_inv_of_pos hlog2_pos]
  set E : ℝ≥0∞ := ∫⁻ b, ENat.toENNReal (hittingAfter X {x : ℝ | f x < f_min + ε} 0 b)
    ∂boolFairMeasure
  have hhit_lower : ∀ b : Bool,
      ENNReal.ofReal ((-Real.log ε) / Real.log 2 + 1) ≤
        ENat.toENNReal (hittingAfter X {x : ℝ | f x < f_min + ε} 0 b) := by
    intro b
    cases hτ : hittingAfter X {x : ℝ | f x < f_min + ε} 0 b with
    | top => exact le_top
    | coe k =>
      have hk_mem : X k b < ε := by
        have hle : hittingAfter X {x : ℝ | f x < f_min + ε} 0 b ≤ (k : WithTop ℕ) := by
          rw [hτ, Nat.cast_withTop]
        rw [Nat.cast_withTop, hittingAfter_le_iff] at hle
        obtain ⟨j, ⟨-, hjk⟩, hj_mem⟩ := hle
        simp only [Set.mem_ofPred_eq, f, f_min, zero_add, abs_of_nonneg (hX_nonneg j b)] at hj_mem
        have hmono : X k b ≤ X j b := by
          dsimp [X]
          split_ifs
          · exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by positivity) (by norm_num) hjk) (by positivity)
          · exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by positivity) (by norm_num) hjk) (by positivity)
        exact hmono.trans_lt hj_mem
      have h4_le : 4 * (2 : ℝ)⁻¹ ^ k ≤ X k b := by
        dsimp [X]
        split_ifs
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      have hpow_lt : 4 * (2 : ℝ)⁻¹ ^ k < ε := h4_le.trans_lt hk_mem
      have hmul_gt : 4 / ε < (2 : ℝ) ^ k := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        rw [div_lt_iff₀ hε0]
        calc
          4 = (4 * (2 : ℝ)⁻¹ ^ k) * (2 : ℝ) ^ k := by
            rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
          _ < ε * (2 : ℝ) ^ k := mul_lt_mul_of_pos_right hpow_lt h2pos
          _ = (2 : ℝ) ^ k * ε := mul_comm _ _
      have hlog_lt : Real.log (4 / ε) < (k : ℝ) * Real.log 2 := by
        have h := Real.log_lt_log (div_pos (by positivity) hε0) hmul_gt
        rwa [Real.log_pow] at h
      have hlog4 : Real.log (4 / ε) = 2 * Real.log 2 + (-Real.log ε) := by
        rw [Real.log_div (by positivity) hε0.ne',
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        ring
      have hk_gt : (-Real.log ε) / Real.log 2 + 1 ≤ (k : ℝ) := by
        rw [div_add_one hlog2_pos.ne', div_le_iff₀ hlog2_pos]
        linarith
      change ENNReal.ofReal ((-Real.log ε) / Real.log 2 + 1) ≤ (k : ℝ≥0∞)
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hk_gt
  have hE_ge : ENNReal.ofReal ((-Real.log ε) / Real.log 2 + 1) ≤ E := by
    calc
      ENNReal.ofReal ((-Real.log ε) / Real.log 2 + 1)
          = ∫⁻ _b, ENNReal.ofReal ((-Real.log ε) / Real.log 2 + 1) ∂boolFairMeasure := by
            rw [lintegral_const, measure_univ, mul_one]
      _ ≤ E := lintegral_mono hhit_lower
  have hratio_gt : ENNReal.ofReal ((Real.log 2)⁻¹) <
      ENNReal.ofReal ((-Real.log ε) / Real.log 2 + 1) / ENNReal.ofReal (-Real.log ε) := by
    rw [← ENNReal.ofReal_div_of_pos hneg_logε_pos,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (inv_nonneg.mpr hlog2_pos.le)]
    rw [add_div, div_right_comm, div_self hneg_logε_pos.ne', one_div]
    exact lt_add_of_pos_right _ (div_pos one_pos hneg_logε_pos)
  rw [hlhs, habs_ε]
  exact hratio_gt.trans_le (ENNReal.div_le_div_right hE_ge _)

end Papers.arxiv_2406_03644
