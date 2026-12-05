module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "High Probability Latency Sequential Change Detection over an Unknown Finite Horizon",
   arXiv:2408.05817 (v1), https://arxiv.org/abs/2408.05817v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2408_05817.AppendixLemmas
public import Papers.arxiv_2408_05817.TVTCusum

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Information-Theoretic Latency Lower Bound and TVT-CuSum Order-Optimality

This module formalizes Section IV of Yu-Han Huang and Venugopal V.
Veeravalli, *High Probability Latency Quickest Change Detection over a Finite Horizon*
(`arXiv:2408.05817v1`), under standard Lean axioms:

1. **Sublinear horizon scaling** (`optLatency_div_tendsto_zero`,
   `eventually_two_mul_optLatency_lt`): using the $O(\log T)$ latency upper bound of TVT-CuSum,
   $d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) / T \to 0$ as $T \to \infty$, so
   $2 d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) < T$ holds for all sufficiently large $T$.
2. **Asymptotic information-theoretic lower bound** (`optLatency_asymptotic_lower_bound`,
   `obliviousOptLatency_asymptotic_lower_bound`): for all $\delta_{\mathrm{F}}, \delta_{\mathrm{D}}
   \in (0, 1)$ with $\delta_{\mathrm{F}} + \delta_{\mathrm{D}} < 1$,
   $$d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \ge
     \left(\frac{1}{C} + o(1)\right)\left(\log T + \log\frac{1}{\delta_{\mathrm{F}}} +
       \log(1 - \delta_{\mathrm{F}} - \delta_{\mathrm{D}}) + o(1)\right)$$
   as $T \to \infty$, where $C = \log \mathbb{E}_{f_1}[f_1(X)/f_0(X)] > 0$.
3. **Leading-order logarithmic lower bound and order-optimality of TVT-CuSum**
   (`optLatency_log_asymptotic_lower_bound`,
   `eventually_one_div_chi2UpperConst_sub_mul_log_le_optLatency`,
   `obliviousOptLatency_log_asymptotic_lower_bound`, `tvtCusumLatency_order_optimal`):
   $d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \ge \frac{1}{C} \log T (1 + o(1))$, matching
   the $O(\log T)$ upper scaling of $d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}})$ for any
   $r > 1$.

## Main declarations

- Sublinear scaling of optimal latency:
  `Papers.arxiv_2408_05817.optLatency_div_tendsto_zero`,
  `Papers.arxiv_2408_05817.eventually_two_mul_optLatency_lt`.
- Asymptotic lower bounds on optimal causal and horizon-oblivious latency:
  `Papers.arxiv_2408_05817.optLatency_asymptotic_lower_bound`,
  `Papers.arxiv_2408_05817.optLatency_log_asymptotic_lower_bound`,
  `Papers.arxiv_2408_05817.eventually_one_div_chi2UpperConst_sub_mul_log_le_optLatency`,
  `Papers.arxiv_2408_05817.obliviousOptLatency_asymptotic_lower_bound`,
  `Papers.arxiv_2408_05817.obliviousOptLatency_log_asymptotic_lower_bound`.
- Asymptotic lower bound and order-optimality of TVT-CuSum:
  `Papers.arxiv_2408_05817.tvtCusumLatency_asymptotic_lower_bound`,
  `Papers.arxiv_2408_05817.tvtCusumLatency_log_asymptotic_lower_bound`,
  `Papers.arxiv_2408_05817.tvtCusumLatency_order_optimal`.

## Source correspondence

- `\label{sec:LowBound}` (`arXiv:2408.05817v1`, Section IV): asymptotic information-theoretic
  lower bound on high-probability detection delay.
- `\label{thm:low_bound_HPDD}` and `\label{eq:d_lower}` (`arXiv:2408.05817v1`, Section IV,
  Theorem 3): full asymptotic lower bound on $d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}})$,
  formalized via `optLatency_asymptotic_lower_bound` (and extended to `obliviousOptLatency` via
  `obliviousOptLatency_asymptotic_lower_bound`).
- Section IV, Corollary 1 (`arXiv:2408.05817v1`, `4_LowBound.tex`): leading-order logarithmic
  lower bound $d^*(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) \ge \frac{1}{C} \log T (1 + o(1))$,
  formalized via `optLatency_log_asymptotic_lower_bound` and
  `eventually_one_div_chi2UpperConst_sub_mul_log_le_optLatency`.
- Section IV, order-optimality of TVT-CuSum (`arXiv:2408.05817v1`, `4_LowBound.tex`): matching
  $O(\log T)$ upper and $(1/C - o(1))\log T$ lower scaling of $d_r(T, \delta_{\mathrm{F}},
  \delta_{\mathrm{D}})$ for $r > 1$, formalized via `tvtCusumLatency_order_optimal`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace Papers.arxiv_2408_05817

section AsymptoticLowerBound

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  refine (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.congr fun x ↦ ?_
  rw [Real.rpow_one]

private lemma tendsto_log_div_natCast_atTop :
    Tendsto (fun T : ℕ ↦ Real.log (T : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
  tendsto_log_div_self_atTop.comp tendsto_natCast_atTop_atTop

/-- The optimal high-probability latency satisfies `d*(T, δ_F, δ_D) / T → 0` as `T → ∞`. -/
theorem optLatency_div_tendsto_zero
    {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {δ_F δ_D : ℝ} (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    Tendsto (fun T : ℕ ↦ (optLatency lam f₀ f₁ T δ_F δ_D : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := tvtCusumLatency_le_const_mul_log hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne (by norm_num : (1 : ℝ) < 2) hδF hδD
  have hu_lim : Tendsto (fun T : ℕ ↦ B * (Real.log (T : ℝ) / (T : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_log_div_natCast_atTop.const_mul B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu_lim ?_ ?_
  · exact Eventually.of_forall fun T ↦ by positivity
  · filter_upwards [eventually_ge_atTop 2] with T hT
    have hT1 : 1 ≤ T := by omega
    have hle_tvt : (optLatency lam f₀ f₁ T δ_F δ_D : ℝ) ≤
        (tvtCusumLatency lam f₀ f₁ 2 T δ_F δ_D : ℝ) :=
      Nat.cast_le.mpr (optLatency_le_tvtCusumLatency hf₀_meas hf₁_meas hf₀_nn hf₁_nn
        hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT1 (by norm_num : (1 : ℝ) < 2) hδF hδD)
    calc (optLatency lam f₀ f₁ T δ_F δ_D : ℝ) / (T : ℝ)
      _ ≤ (tvtCusumLatency lam f₀ f₁ 2 T δ_F δ_D : ℝ) / (T : ℝ) :=
          div_le_div_of_nonneg_right hle_tvt (Nat.cast_nonneg T)
      _ ≤ (B * Real.log (T : ℝ)) / (T : ℝ) :=
          div_le_div_of_nonneg_right (hB T hT) (Nat.cast_nonneg T)
      _ = B * (Real.log (T : ℝ) / (T : ℝ)) := mul_div_assoc B _ _

/-- For all sufficiently large horizons `T`, `2 * d*(T, δ_F, δ_D) < T`. -/
theorem eventually_two_mul_optLatency_lt
    {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {δ_F δ_D : ℝ} (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) :
    ∀ᶠ T : ℕ in atTop, 2 * optLatency lam f₀ f₁ T δ_F δ_D < T := by
  have hlim := optLatency_div_tendsto_zero hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hδF hδD
  have hlt : ∀ᶠ T : ℕ in atTop, (optLatency lam f₀ f₁ T δ_F δ_D : ℝ) / (T : ℝ) < 1 / 2 :=
    hlim.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hlt, eventually_ge_atTop 1] with T hT_lt hT1
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_div_iff₀ hT_pos zero_lt_two, one_mul] at hT_lt
  have hcast : ((2 * optLatency lam f₀ f₁ T δ_F δ_D : ℕ) : ℝ) < (T : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_lt.mp hcast

/-- Asymptotic information-theoretic lower bound on the optimal high-probability latency
`d*(T, δ_F, δ_D)` as `T → ∞` when `δ_F, δ_D ∈ (0, 1)` and `δ_F + δ_D < 1`. -/
theorem optLatency_asymptotic_lower_bound
    {lam : Measure 𝒳} [SigmaFinite lam] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {δ_F δ_D : ℝ} (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1)
    (hsum : δ_F + δ_D < 1) :
    ∃ α β : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧
      ∀ T : ℕ, 1 ≤ T →
        (1 / chi2UpperConst lam f₀ f₁ + α T) *
          (Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D) + β T) ≤
        (optLatency lam f₀ f₁ T δ_F δ_D : ℝ) := by
  let C : ℝ := chi2UpperConst lam f₀ f₁
  have hC_pos : 0 < C := chi2UpperConst_pos hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int hne
  let d : ℕ → ℝ := fun T ↦ (optLatency lam f₀ f₁ T δ_F δ_D : ℝ)
  have hd_atTop : Tendsto (fun T : ℕ ↦ optLatency lam f₀ f₁ T δ_F δ_D) atTop atTop :=
    tendsto_optLatency_atTop hf₀_meas hf₁_meas hf₀_nn hf₁_nn
      hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int hδF hsum
  have hd_real_atTop : Tendsto d atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hd_atTop
  let c : ℕ → ℝ := fun T ↦ C + (d T) ^ (-(1 / 2 : ℝ))
  let ctilde : ℕ → ℝ := fun T ↦ c T + Real.log (d T) / d T
  let s : ℕ → ℝ := fun T ↦ 1 - 2 * d T / (T : ℝ)
  let eps : ℕ → ℝ := fun T ↦ Real.exp (-d T * (c T - C))
  have hc_lim : Tendsto c atTop (𝓝 C) := by
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    simpa [c] using tendsto_const_nhds.add (hrpow.comp hd_real_atTop)
  have hctilde_lim : Tendsto ctilde atTop (𝓝 C) := by
    simpa [ctilde] using hc_lim.add (tendsto_log_div_self_atTop.comp hd_real_atTop)
  have hα_lim : Tendsto (fun T : ℕ ↦ 1 / ctilde T - 1 / C) atTop (𝓝 0) := by
    have hinv : Tendsto (fun T : ℕ ↦ 1 / ctilde T) atTop (𝓝 (1 / C)) :=
      tendsto_const_nhds.div hctilde_lim hC_pos.ne'
    simpa using hinv.sub (tendsto_const_nhds (x := 1 / C))
  have hs_lim : Tendsto s atTop (𝓝 1) := by
    have hdiv := optLatency_div_tendsto_zero hf₀_meas hf₁_meas hf₀_nn hf₁_nn
      hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hδF hδD
    have h2 : Tendsto (fun T : ℕ ↦ 2 * d T / (T : ℝ)) atTop (𝓝 0) := by
      simpa [d, mul_div_assoc] using hdiv.const_mul (2 : ℝ)
    simpa [s] using (tendsto_const_nhds (x := (1 : ℝ))).sub h2
  have hlogs_lim : Tendsto (fun T : ℕ ↦ Real.log (s T)) atTop (𝓝 0) := by
    simpa using hs_lim.log one_ne_zero
  have heps_lim : Tendsto eps atTop (𝓝 0) := by
    have hrpow_half : Tendsto (fun T : ℕ ↦ (d T) ^ (1 / 2 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hd_real_atTop
    have hexp_lim : Tendsto (fun T : ℕ ↦ Real.exp (-((d T) ^ (1 / 2 : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hrpow_half)
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with T hT1
    have hd_pos : 0 < d T :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_optLatency hT1 hδF.1.le))
    have hexp_eq : -((d T) ^ (1 / 2 : ℝ)) = -d T * (c T - C) := by
      dsimp only [c]
      have hmul : d T * (d T) ^ (-(1 / 2 : ℝ)) = (d T) ^ (1 / 2 : ℝ) := by
        calc d T * (d T) ^ (-(1 / 2 : ℝ))
          _ = (d T) ^ (1 : ℝ) * (d T) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = (d T) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hd_pos _ _).symm
          _ = (d T) ^ (1 / 2 : ℝ) := by norm_num
      linarith
    dsimp only [eps]
    rw [hexp_eq]
  have hrem_pos : 0 < 1 - δ_F - δ_D := by linarith
  have hlogeps_lim :
      Tendsto (fun T : ℕ ↦ Real.log (1 - δ_F - δ_D - eps T) - Real.log (1 - δ_F - δ_D))
        atTop (𝓝 0) := by
    have hsub : Tendsto (fun T : ℕ ↦ 1 - δ_F - δ_D - eps T) atTop (𝓝 (1 - δ_F - δ_D)) := by
      simpa using (tendsto_const_nhds (x := 1 - δ_F - δ_D)).sub heps_lim
    simpa using (hsub.log hrem_pos.ne').sub (tendsto_const_nhds (x := Real.log (1 - δ_F - δ_D)))
  have hβ_lim :
      Tendsto (fun T : ℕ ↦
          Real.log (s T) + Real.log (1 - δ_F - δ_D - eps T) - Real.log (1 - δ_F - δ_D))
        atTop (𝓝 0) := by
    simpa [add_sub_assoc] using hlogs_lim.add hlogeps_lim
  have hev_all : ∀ᶠ T : ℕ in atTop,
      1 ≤ T ∧ 2 * optLatency lam f₀ f₁ T δ_F δ_D < T ∧ eps T < 1 - δ_F - δ_D := by
    filter_upwards [eventually_ge_atTop 1,
      eventually_two_mul_optLatency_lt hf₀_meas hf₁_meas hf₀_nn hf₁_nn
        hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hδF hδD,
      heps_lim.eventually (Iio_mem_nhds hrem_pos)] with T h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨T₀, hT₀_prop⟩ := Filter.eventually_atTop.mp hev_all
  let α : ℕ → ℝ := fun T ↦ if T₀ ≤ T then 1 / ctilde T - 1 / C else 0
  let β : ℕ → ℝ := fun T ↦
    if T₀ ≤ T then
      Real.log (s T) + Real.log (1 - δ_F - δ_D - eps T) - Real.log (1 - δ_F - δ_D)
    else
      -(Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D))
  refine ⟨α, β, ?_, ?_, ?_⟩
  · refine hα_lim.congr' ?_
    filter_upwards [eventually_ge_atTop T₀] with T hT
    exact (ite_eq_left hT).symm
  · refine hβ_lim.congr' ?_
    filter_upwards [eventually_ge_atTop T₀] with T hT
    exact (ite_eq_left hT).symm
  · intro T hT1
    by_cases hT₀ : T₀ ≤ T
    · obtain ⟨_, hdT, heps_lt⟩ := hT₀_prop T hT₀
      have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd_pos : 0 < d T :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_optLatency hT1 hδF.1.le))
      have hd_ge_one : 1 ≤ d T := by
        dsimp only [d]
        exact Nat.one_le_cast.mpr (one_le_optLatency hT1 hδF.1.le)
      have hden_pos : (0 : ℝ) < (T : ℝ) - 2 * d T := by
        have hcast : ((2 * optLatency lam f₀ f₁ T δ_F δ_D : ℕ) : ℝ) < (T : ℝ) :=
          Nat.cast_lt.mpr hdT
        push_cast at hcast
        dsimp only [d]
        linarith
      have hs_eq : s T = ((T : ℝ) - 2 * d T) / (T : ℝ) := by
        dsimp only [s]
        field_simp [hT_pos.ne']
      have hs_pos : 0 < s T := by
        rw [hs_eq]
        exact div_pos hden_pos hT_pos
      have hsT_eq : (T : ℝ) - 2 * d T = s T * (T : ℝ) := by
        rw [hs_eq, div_mul_cancel₀ _ hT_pos.ne']
      have hctilde_pos : 0 < ctilde T := by
        have hrpow_pos : 0 < (d T) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hd_pos _
        have hlog_nn : 0 ≤ Real.log (d T) := Real.log_nonneg hd_ge_one
        have hdiv_nn : 0 ≤ Real.log (d T) / d T := div_nonneg hlog_nn hd_pos.le
        dsimp only [ctilde, c]
        linarith
      have hexp_ctilde : d T * Real.exp (d T * c T) = Real.exp (ctilde T * d T) := by
        have harg : ctilde T * d T = d T * c T + Real.log (d T) := by
          dsimp only [ctilde]
          field_simp [hd_pos.ne']
        rw [harg, Real.exp_add, Real.exp_log hd_pos, mul_comm]
      have hbound := delta_D_ge_one_sub_delta_F_sub_optLatency hf₀_meas hf₁_meas hf₀_nn hf₁_nn
        hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int (c T) hT1 hδF.1 hdT
      change 1 - δ_F - (d T * Real.exp (d T * c T) * δ_F) / ((T : ℝ) - 2 * d T) - eps T ≤ δ_D
        at hbound
      rw [hexp_ctilde, hsT_eq] at hbound
      have hrem_eps_pos : 0 < 1 - δ_F - δ_D - eps T := sub_pos.mpr heps_lt
      have hfrac_ge :
          1 - δ_F - δ_D - eps T ≤ (Real.exp (ctilde T * d T) * δ_F) / (s T * (T : ℝ)) := by
        linarith
      have hsT_pos : 0 < s T * (T : ℝ) := mul_pos hs_pos hT_pos
      have hexp_ge :
          (T : ℝ) * (1 / δ_F) * s T * (1 - δ_F - δ_D - eps T) ≤ Real.exp (ctilde T * d T) := by
        rw [le_div_iff₀ hsT_pos] at hfrac_ge
        have hmul :
            (T : ℝ) * (1 / δ_F) * s T * (1 - δ_F - δ_D - eps T) * δ_F ≤
              Real.exp (ctilde T * d T) * δ_F := by
          calc (T : ℝ) * (1 / δ_F) * s T * (1 - δ_F - δ_D - eps T) * δ_F
            _ = (1 - δ_F - δ_D - eps T) * (s T * (T : ℝ)) := by
                field_simp [hδF.1.ne']
            _ ≤ Real.exp (ctilde T * d T) * δ_F := hfrac_ge
        exact le_of_mul_le_mul_right hmul hδF.1
      have hinvF_pos : 0 < 1 / δ_F := one_div_pos.mpr hδF.1
      have hprod_pos : 0 < (T : ℝ) * (1 / δ_F) * s T * (1 - δ_F - δ_D - eps T) :=
        mul_pos (mul_pos (mul_pos hT_pos hinvF_pos) hs_pos) hrem_eps_pos
      have hlog_le :
          Real.log ((T : ℝ) * (1 / δ_F) * s T * (1 - δ_F - δ_D - eps T)) ≤ ctilde T * d T := by
        calc Real.log ((T : ℝ) * (1 / δ_F) * s T * (1 - δ_F - δ_D - eps T))
          _ ≤ Real.log (Real.exp (ctilde T * d T)) :=
              Real.log_le_log hprod_pos hexp_ge
          _ = ctilde T * d T := Real.log_exp _
      have hlog_expand :
          Real.log ((T : ℝ) * (1 / δ_F) * s T * (1 - δ_F - δ_D - eps T)) =
            Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (s T) +
              Real.log (1 - δ_F - δ_D - eps T) := by
        have h1 : (T : ℝ) * (1 / δ_F) * s T ≠ 0 :=
          (mul_pos (mul_pos hT_pos hinvF_pos) hs_pos).ne'
        have h2 : (T : ℝ) * (1 / δ_F) ≠ 0 := (mul_pos hT_pos hinvF_pos).ne'
        rw [Real.log_mul h1 hrem_eps_pos.ne', Real.log_mul h2 hs_pos.ne',
          Real.log_mul hT_pos.ne' hinvF_pos.ne']
      rw [hlog_expand] at hlog_le
      dsimp only [α, β]
      rw [ite_eq_left hT₀, ite_eq_left hT₀]
      have hα_simp : 1 / C + (1 / ctilde T - 1 / C) = 1 / ctilde T := by ring
      have hβ_simp :
          Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D) +
              (Real.log (s T) + Real.log (1 - δ_F - δ_D - eps T) - Real.log (1 - δ_F - δ_D)) =
            Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (s T) +
              Real.log (1 - δ_F - δ_D - eps T) := by
        ring
      rw [hα_simp, hβ_simp]
      calc (1 / ctilde T) *
            (Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (s T) +
              Real.log (1 - δ_F - δ_D - eps T))
        _ ≤ (1 / ctilde T) * (ctilde T * d T) :=
            mul_le_mul_of_nonneg_left hlog_le (one_div_nonneg.mpr hctilde_pos.le)
        _ = d T := by
            field_simp [hctilde_pos.ne']
    · dsimp only [α, β]
      rw [ite_eq_right hT₀, ite_eq_right hT₀]
      have hzero :
          Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D) +
            -(Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D)) = 0 :=
        add_neg_cancel _
      rw [hzero, mul_zero]
      exact Nat.cast_nonneg _

/-- Leading-order logarithmic lower bound `d*(T, δ_F, δ_D) ≥ (1 / C) * log T * (1 + o(1))` as
`T → ∞` when `δ_F, δ_D ∈ (0, 1)` and `δ_F + δ_D < 1`. -/
theorem optLatency_log_asymptotic_lower_bound
    {lam : Measure 𝒳} [SigmaFinite lam] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {δ_F δ_D : ℝ} (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1)
    (hsum : δ_F + δ_D < 1) :
    ∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧
      ∀ T : ℕ, 1 ≤ T →
        (1 / chi2UpperConst lam f₀ f₁) * Real.log (T : ℝ) * (1 + γ T) ≤
          (optLatency lam f₀ f₁ T δ_F δ_D : ℝ) := by
  obtain ⟨α, β, hα, hβ, hbound⟩ := optLatency_asymptotic_lower_bound hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int hne hδF hδD hsum
  let C : ℝ := chi2UpperConst lam f₀ f₁
  have hC_pos : 0 < C := chi2UpperConst_pos hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int hne
  let K₀ : ℝ := Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D)
  let γ : ℕ → ℝ := fun T ↦ (1 + C * α T) * (1 + (K₀ + β T) / Real.log (T : ℝ)) - 1
  refine ⟨γ, ?_, ?_⟩
  · have h1 : Tendsto (fun T : ℕ ↦ 1 + C * α T) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hα.const_mul C)
    have hinv_log : Tendsto (fun T : ℕ ↦ (Real.log (T : ℝ))⁻¹) atTop (𝓝 0) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have hK : Tendsto (fun T : ℕ ↦ K₀ + β T) atTop (𝓝 K₀) := by
      simpa using (tendsto_const_nhds (x := K₀)).add hβ
    have hdiv : Tendsto (fun T : ℕ ↦ (K₀ + β T) / Real.log (T : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hK.mul hinv_log
    have h2 : Tendsto (fun T : ℕ ↦ 1 + (K₀ + β T) / Real.log (T : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    simpa [γ] using (h1.mul h2).sub (tendsto_const_nhds (x := (1 : ℝ)))
  · intro T hT1
    rcases eq_or_lt_of_le hT1 with rfl | hT2
    · simp
    · have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast hT2)
      have hfactor :
          (1 / C) * Real.log (T : ℝ) * (1 + γ T) =
            (1 / C + α T) *
              (Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D) + β T) := by
        dsimp only [γ, K₀]
        field_simp [hC_pos.ne', hlog_pos.ne']
        ring
      rw [hfactor]
      exact hbound T hT1

/-- Explicit `ε`-form of the asymptotic logarithmic lower bound: for every `ε > 0`,
`(1 / C - ε) * log T ≤ d*(T, δ_F, δ_D)` for all sufficiently large `T`. -/
theorem eventually_one_div_chi2UpperConst_sub_mul_log_le_optLatency
    {lam : Measure 𝒳} [SigmaFinite lam] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {δ_F δ_D : ℝ} (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1)
    (hsum : δ_F + δ_D < 1) :
    ∀ ε > 0, ∀ᶠ T : ℕ in atTop,
      (1 / chi2UpperConst lam f₀ f₁ - ε) * Real.log (T : ℝ) ≤
        (optLatency lam f₀ f₁ T δ_F δ_D : ℝ) := by
  intro ε hε
  obtain ⟨γ, hγ, hbound⟩ := optLatency_log_asymptotic_lower_bound hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int hne hδF hδD hsum
  let C : ℝ := chi2UpperConst lam f₀ f₁
  have hC_pos : 0 < C := chi2UpperConst_pos hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int hne
  have hγ_ge : ∀ᶠ T : ℕ in atTop, -(ε * C) < γ T :=
    hγ.eventually (Ioi_mem_nhds (neg_lt_zero.mpr (mul_pos hε hC_pos)))
  filter_upwards [hγ_ge, eventually_ge_atTop 2] with T hγT hT2
  have hT1 : 1 ≤ T := by omega
  have hlog_nn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT1)
  have hfactor : (1 / C - ε) * Real.log (T : ℝ) = (1 / C) * Real.log (T : ℝ) * (1 - ε * C) := by
    field_simp [hC_pos.ne']
  calc (1 / C - ε) * Real.log (T : ℝ)
    _ = (1 / C) * Real.log (T : ℝ) * (1 - ε * C) := hfactor
    _ ≤ (1 / C) * Real.log (T : ℝ) * (1 + γ T) := by
        refine mul_le_mul_of_nonneg_left (by linarith) ?_
        exact mul_nonneg (one_div_nonneg.mpr hC_pos.le) hlog_nn
    _ ≤ (optLatency lam f₀ f₁ T δ_F δ_D : ℝ) := hbound T hT1

/-- Asymptotic lower bound on the optimal horizon-oblivious latency as `T → ∞`. -/
theorem obliviousOptLatency_asymptotic_lower_bound
    {lam : Measure 𝒳} [SigmaFinite lam] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {δ_F δ_D : ℝ} (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1)
    (hsum : δ_F + δ_D < 1) :
    ∃ α β : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧
      ∀ T : ℕ, 1 ≤ T →
        (1 / chi2UpperConst lam f₀ f₁ + α T) *
          (Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D) + β T) ≤
        (obliviousOptLatency lam f₀ f₁ T δ_F δ_D : ℝ) := by
  obtain ⟨α, β, hα, hβ, hbound⟩ := optLatency_asymptotic_lower_bound hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int hne hδF hδD hsum
  exact ⟨α, β, hα, hβ, fun T hT1 ↦
    (hbound T hT1).trans (Nat.cast_le.mpr optLatency_le_obliviousOptLatency)⟩

/-- Leading-order logarithmic lower bound on the optimal horizon-oblivious latency as `T → ∞`. -/
theorem obliviousOptLatency_log_asymptotic_lower_bound
    {lam : Measure 𝒳} [SigmaFinite lam] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {δ_F δ_D : ℝ} (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1)
    (hsum : δ_F + δ_D < 1) :
    ∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧
      ∀ T : ℕ, 1 ≤ T →
        (1 / chi2UpperConst lam f₀ f₁) * Real.log (T : ℝ) * (1 + γ T) ≤
          (obliviousOptLatency lam f₀ f₁ T δ_F δ_D : ℝ) := by
  obtain ⟨γ, hγ, hbound⟩ := optLatency_log_asymptotic_lower_bound hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int hne hδF hδD hsum
  exact ⟨γ, hγ, fun T hT1 ↦
    (hbound T hT1).trans (Nat.cast_le.mpr optLatency_le_obliviousOptLatency)⟩

/-- Asymptotic lower bound on the TVT-CuSum high-probability latency `d_r(T, δ_F, δ_D)` as
`T → ∞` for `r > 1`. -/
theorem tvtCusumLatency_asymptotic_lower_bound
    {lam : Measure 𝒳} [SigmaFinite lam] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D : ℝ} (hr : 1 < r) (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1)
    (hsum : δ_F + δ_D < 1) :
    ∃ α β : ℕ → ℝ, Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧
      ∀ T : ℕ, 1 ≤ T →
        (1 / chi2UpperConst lam f₀ f₁ + α T) *
          (Real.log (T : ℝ) + Real.log (1 / δ_F) + Real.log (1 - δ_F - δ_D) + β T) ≤
        (tvtCusumLatency lam f₀ f₁ r T δ_F δ_D : ℝ) := by
  obtain ⟨α, β, hα, hβ, hbound⟩ := optLatency_asymptotic_lower_bound hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int hne hδF hδD hsum
  refine ⟨α, β, hα, hβ, fun T hT1 ↦ ?_⟩
  exact (hbound T hT1).trans (Nat.cast_le.mpr (optLatency_le_tvtCusumLatency hf₀_meas hf₁_meas
    hf₀_nn hf₁_nn hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT1 hr hδF hδD))

/-- Leading-order logarithmic lower bound on the TVT-CuSum high-probability latency
`d_r(T, δ_F, δ_D)` as `T → ∞` for `r > 1`. -/
theorem tvtCusumLatency_log_asymptotic_lower_bound
    {lam : Measure 𝒳} [SigmaFinite lam] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D : ℝ} (hr : 1 < r) (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1)
    (hsum : δ_F + δ_D < 1) :
    ∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧
      ∀ T : ℕ, 1 ≤ T →
        (1 / chi2UpperConst lam f₀ f₁) * Real.log (T : ℝ) * (1 + γ T) ≤
          (tvtCusumLatency lam f₀ f₁ r T δ_F δ_D : ℝ) := by
  obtain ⟨γ, hγ, hbound⟩ := optLatency_log_asymptotic_lower_bound hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int hne hδF hδD hsum
  refine ⟨γ, hγ, fun T hT1 ↦ ?_⟩
  exact (hbound T hT1).trans (Nat.cast_le.mpr (optLatency_le_tvtCusumLatency hf₀_meas hf₁_meas
    hf₀_nn hf₁_nn hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hT1 hr hδF hδD))

/-- Order-optimality of the TVT-CuSum detector: for any `r > 1` and `δ_F, δ_D ∈ (0, 1)` with
`δ_F + δ_D < 1`, its high-probability detection latency `d_r(T, δ_F, δ_D)` satisfies both an
`O(log T)` upper bound and a matching `(1 / C) log T (1 + o(1))` asymptotic lower bound. -/
theorem tvtCusumLatency_order_optimal
    {lam : Measure 𝒳} [SigmaFinite lam] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D : ℝ} (hr : 1 < r) (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1)
    (hsum : δ_F + δ_D < 1) :
    (∃ B > 0, ∀ T ≥ 2,
      (tvtCusumLatency lam f₀ f₁ r T δ_F δ_D : ℝ) ≤ B * Real.log (T : ℝ)) ∧
    (∃ γ : ℕ → ℝ, Tendsto γ atTop (𝓝 0) ∧
      ∀ T : ℕ, 1 ≤ T →
        (1 / chi2UpperConst lam f₀ f₁) * Real.log (T : ℝ) * (1 + γ T) ≤
          (tvtCusumLatency lam f₀ f₁ r T δ_F δ_D : ℝ)) :=
  ⟨tvtCusumLatency_le_const_mul_log hf₀_meas hf₁_meas hf₀_nn hf₁_nn
      hf₀_pos hf₁_pos hf₀_lint hf₁_lint hne hr hδF hδD,
    tvtCusumLatency_log_asymptotic_lower_bound hf₀_meas hf₁_meas hf₀_nn hf₁_nn
      hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int hne hr hδF hδD hsum⟩

end AsymptoticLowerBound

end Papers.arxiv_2408_05817
