module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Venugopal V. Veeravalli,
   "High Probability Latency Sequential Change Detection over an Unknown Finite Horizon",
   arXiv:2408.05817 (v2), https://arxiv.org/abs/2408.05817v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2408_05817.TVTCusum
public import Papers.arxiv_2408_05817.AppendixLemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Count

/-!
# Formalization Notes Counterexamples for Finite-Horizon Quickest Change Detection

This module constructs explicit counterexamples on genuine discrete probability spaces (`Bool` and
`Fin 3` equipped with `Measure.count`) demonstrating all statement and proof-step discrepancies
identified in Yu-Han Huang and Venugopal V. Veeravalli, *High Probability Latency Quickest Change
Detection over a Finite Horizon* (`arXiv:2408.05817v2`), under standard Lean axioms:

1. **Missing integer ceiling in the TVT-CuSum latency upper bound**:
   - On `Bool` with $T = 1$, $r = 2$, $\delta_{\mathrm{F}} = \delta_{\mathrm{D}} = 9/10$,
     $f_0(\mathrm{true}) = 1/1000$, $f_0(\mathrm{false}) = 999/1000$, and $f_1 = 1 - f_0$, we have
     $d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) = 1$ whereas the un-ceiled bound
     `tvtCusumBoundReal` at $\theta = 1/2$ (and hence its infimum over $\theta \in (0, 1)$) is
     strictly less than $1$.
   - On `Fin 3` with $T = 2$, $r = 2$, $\delta_{\mathrm{F}} = 99/100$, $\delta_{\mathrm{D}} = 1/8$,
     $f_0 = (13/100, 1/10000, 8699/10000)$, and $f_1 = (13/100, 8699/10000, 1/10000)$—where the
     post-change window $\{1, \dots, T - d\} = \{1\}$ is nonempty for $d = 1$—we have
     $d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}}) = 2$ while `tvtCusumBoundReal` at
     $\theta = 1/2$ (and its infimum over $\theta \in (0, 1)$) is strictly less than $2$.
2. **Positive-index window false-alarm denominator (`\label{eq:FA_window_tilnu}` and
   `\label{lem:LowBoundFA}`)**:
   - On `Fin 3` with $T = 4$, $d = 2$, $\delta_{\mathrm{F}} = 5/8$,
     $f_0 = (1/4, 1/4, 1/2)$, $f_1 = (1/2, 1/4, 1/4)$, and the causal stopping time $\tau$ firing
     at $1$ if $X_1 = 0$ and at $2$ if $X_1 \neq 0$ and $X_2 \in \{0, 1\}$, we have
     $\mathbb{P}_\infty(\tau \le 4) = 5/8 \le \delta_{\mathrm{F}}$, yet for every positive
     $\nu \in \{1, 2\}$,
     $\mathbb{P}_\infty(\nu \le \tau < \nu + 2) > 5/16 =
     \delta_{\mathrm{F}} / \lfloor T / d \rfloor$,
     whereas $\nu = 0$ achieves $4/16 \le 5/16$ and the repaired denominator
     $\lfloor T / d \rfloor - 1 = 1$ holds.
3. **Proof-step inequality reversals (`\label{eq:sub_mart}` and `\label{eq:lem_4_proof_1}`)**:
   - Because $C = \log \mathbb{E}_{f_1}[f_1(X)/f_0(X)] > 0$ whenever $f_0 \neq f_1$, we have
     $e^0 P < e^C P$ for every $P > 0$ (reversing $e^C \prod \le e^0 \prod$ in
     `\label{eq:sub_mart}`).
   - Because $c > C$ implies $c - C > 0$, substituting an upper bound $\bar{d} > d^*$ for $d^*$
     gives $-e^{-d^*(c - C)} < -e^{-\bar{d}(c - C)}$ (reversing the lower-bound direction in
     `\label{eq:lem_4_proof_1}`), whereas $d^* \ge 1$ yields $-e^{-(c - C)} \le -e^{-d^*(c - C)}$.

## Main declarations

- Binary (`T = 1`) ceiling-gap counterexample:
  `Papers.arxiv_2408_05817.boolGapPreDensity`,
  `Papers.arxiv_2408_05817.boolGapPostDensity`,
  `Papers.arxiv_2408_05817.tvtCusumBoundReal_lt_one_boolGap`,
  `Papers.arxiv_2408_05817.tvtCusumLatency_eq_one_boolGap`,
  `Papers.arxiv_2408_05817.tvtCusumBoundReal_lt_tvtCusumLatency_boolGap`, and
  `Papers.arxiv_2408_05817.iInf_tvtCusumBoundReal_lt_tvtCusumLatency_boolGap`.
- Ternary (`T = 2`) nonempty-window ceiling-gap counterexample:
  `Papers.arxiv_2408_05817.fin3GapPreDensity`,
  `Papers.arxiv_2408_05817.fin3GapPostDensity`,
  `Papers.arxiv_2408_05817.two_le_tvtCusumLatency_fin3Gap`,
  `Papers.arxiv_2408_05817.tvtCusumBoundReal_lt_two_fin3Gap`,
  `Papers.arxiv_2408_05817.tvtCusumLatency_eq_two_fin3Gap`,
  `Papers.arxiv_2408_05817.tvtCusumBoundReal_lt_tvtCusumLatency_fin3Gap`, and
  `Papers.arxiv_2408_05817.iInf_tvtCusumBoundReal_lt_tvtCusumLatency_fin3Gap`.
- Positive-index false-alarm window counterexample:
  `Papers.arxiv_2408_05817.fin3WindowPreDensity`,
  `Papers.arxiv_2408_05817.fin3WindowPostDensity`,
  `Papers.arxiv_2408_05817.fin3WindowStoppingTime`,
  `Papers.arxiv_2408_05817.isStoppingTime_fin3WindowStoppingTime`,
  `Papers.arxiv_2408_05817.fin3WindowStoppingTime_false_alarm_eq`,
  `Papers.arxiv_2408_05817.fin3WindowStoppingTime_pos_window_gt`,
  `Papers.arxiv_2408_05817.not_exists_pos_window_false_alarm_le_floor_div`, and
  `Papers.arxiv_2408_05817.fin3WindowStoppingTime_repaired_pos_window_le`.
- Proof-step inequality reversals:
  `Papers.arxiv_2408_05817.one_lt_exp_chi2UpperConst`,
  `Papers.arxiv_2408_05817.exp_zero_mul_lt_exp_chi2UpperConst_mul`,
  `Papers.arxiv_2408_05817.exp_zero_mul_subMartingaleSeq_lt`,
  `Papers.arxiv_2408_05817.exp_zero_mul_lt_exp_chi2UpperConst_mul_fin3Window`,
  `Papers.arxiv_2408_05817.neg_exp_neg_mul_lt_of_lt`,
  `Papers.arxiv_2408_05817.neg_exp_neg_optLatency_lt_of_lt`,
  `Papers.arxiv_2408_05817.neg_exp_neg_one_le_neg_exp_neg_optLatency`, and
  `Papers.arxiv_2408_05817.neg_exp_neg_optLatency_lt_fin3Window`.

## Source correspondence

- `\label{prop:HPDD_CuSum}` and `\label{eq:HPDD_upp}` (`arXiv:2408.05817v2`, Section III,
  Theorem 2, Eq. (10)): real-valued latency upper bound without integer ceiling.
- `\label{eq:FA_window_tilnu}` (`arXiv:2408.05817v2`, Section IV, Eq. (17)) and
  `\label{lem:LowBoundFA}` (`arXiv:2408.05817v2`, Appendix B, Lemma 2): positive-index window
  false-alarm bound with denominator $\lfloor T / d \rfloor$.
- `\label{eq:sub_mart}` (`arXiv:2408.05817v2`, Appendix C, Lemma 3, Eq. (28)): submartingale
  one-step inequality $e^C \prod \le e^0 \prod$.
- `\label{eq:lem_4_proof_1}` (`arXiv:2408.05817v2`, Appendix D, Lemma 4, Eq. (29)): substitution
  of $\bar{d} \ge d^*$ in $-e^{-d^*(c - C)}$.

## Formalization Notes

1. `\label{eq:HPDD_upp}` (`arXiv:2408.05817v2`, Theorem 2, Eq. (10)): $d_r(T, \delta_{\mathrm{F}},
   \delta_{\mathrm{D}})$ is an integer infimum over $d \in \mathbb{N}$, whereas the right-hand
   side omits $\lceil \cdot \rceil$. Both `tvtCusumBoundReal_lt_tvtCusumLatency_boolGap` and
   `tvtCusumBoundReal_lt_tvtCusumLatency_fin3Gap` exhibit genuine discrete models where
   `tvtCusumBoundReal` (and its infimum over $\theta \in (0, 1)$) is strictly smaller than
   $d_r(T, \delta_{\mathrm{F}}, \delta_{\mathrm{D}})$.
2. `\label{eq:FA_window_tilnu}` and `\label{lem:LowBoundFA}` (`arXiv:2408.05817v2`, Section IV
   and Appendix B): the pigeonhole argument partitions $[0, d \lfloor T / d \rfloor)$ into
   $\lfloor T / d \rfloor$ blocks starting at $0$. Restricting $\tilde{\nu}$ to
   $\{1, \dots, T - d\}$ drops the initial block $[0, d)$, so the denominator
   $\lfloor T / d \rfloor$ fails (`fin3WindowStoppingTime_pos_window_gt`) and must be replaced by
   $\lfloor T / d \rfloor - 1$ (`fin3WindowStoppingTime_repaired_pos_window_le`).
3. `\label{eq:sub_mart}` and `\label{eq:lem_4_proof_1}` (`arXiv:2408.05817v2`, Appendices C and D):
   `\label{eq:sub_mart}` writes $\le$ instead of $\ge$ in $e^C \prod \ge e^0 \prod$ (since $C > 0$),
   and `\label{eq:lem_4_proof_1}` substitutes $\bar{d} \ge d^*$ into $-e^{-d^*(c - C)}$, which
   weakens the subtracted term in the opposite direction because $-e^{-d^*(c - C)} \le
   -e^{-\bar{d}(c - C)}$ for $c > C$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_05817

section DiscreteCountHelpers

private lemma measurable_of_discrete {𝒳 : Type*} [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] (f : 𝒳 → ℝ) :
    Measurable f :=
  fun s _ ↦ DiscreteMeasurableSpace.forall_measurableSet (f ⁻¹' s)

private lemma lintegral_ofReal_count_eq_one_of_sum {𝒳 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [Fintype 𝒳] {f : 𝒳 → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hsum : ∑ x : 𝒳, f x = 1) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂Measure.count = 1 := by
  rw [lintegral_fintype]
  simp only [Measure.count_singleton, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hf x), hsum, ENNReal.ofReal_one]

private lemma not_ae_eq_count_of_ne {𝒳 : Type*} [MeasurableSpace 𝒳] {f₀ f₁ : 𝒳 → ℝ}
    (x : 𝒳) (hx : f₀ x ≠ f₁ x) :
    ¬ (f₀ =ᵐ[Measure.count] f₁) :=
  fun h ↦ hx (Measure.ae_count_iff.mp h x)

private lemma integrable_lr_postStepMeasure_count {𝒳 : Type*} [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] [Finite 𝒳] {f₀ f₁ : 𝒳 → ℝ} (hf₁ : ∀ x, 0 ≤ f₁ x) :
    Integrable (lr f₀ f₁) (postStepMeasure Measure.count f₁) := by
  let _ := Fintype.ofFinite 𝒳
  rw [integrable_postStepMeasure_iff hf₁ (measurable_of_discrete f₁)]
  refine ⟨(measurable_of_discrete _).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_fintype]
  simp only [Measure.count_singleton, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top

private lemma preStepMeasure_count_real_finset {𝒳 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {f : 𝒳 → ℝ} (hf : ∀ x, 0 ≤ f x) (s : Finset 𝒳) :
    (preStepMeasure Measure.count f).real (↑s : Set 𝒳) = ∑ x ∈ s, f x := by
  rw [measureReal_def, preStepMeasure_def, withDensity_apply _ s.measurableSet, lintegral_finset]
  simp only [Measure.count_singleton, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hf x),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ ↦ hf x)]

private lemma postStepMeasure_count_real_finset {𝒳 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {f : 𝒳 → ℝ} (hf : ∀ x, 0 ≤ f x) (s : Finset 𝒳) :
    (postStepMeasure Measure.count f).real (↑s : Set 𝒳) = ∑ x ∈ s, f x := by
  rw [postStepMeasure_def, ← preStepMeasure_def]
  exact preStepMeasure_count_real_finset hf s

private lemma preChangeMeasure_count_real_obs_mem {𝒳 : Type*} [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] {f₀ : 𝒳 → ℝ}
    (hf₀ : ∀ x, 0 ≤ f₀ x) (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂Measure.count = 1)
    (n : ℕ) (s : Finset 𝒳) :
    (preChangeMeasure Measure.count f₀).real {ω | ω n ∈ s} = ∑ x ∈ s, f₀ x := by
  have hlaw := hasLaw_obs_preChangeMeasure hf₀_lint n
  have hset : {ω : ℕ → 𝒳 | ω n ∈ s} = (obs n) ⁻¹' (↑s : Set 𝒳) := rfl
  rw [hset, measureReal_def, ← Measure.map_apply (measurable_obs n) s.measurableSet,
    hlaw.map_eq, ← measureReal_def]
  exact preStepMeasure_count_real_finset hf₀ s

private lemma postChangeMeasure_count_real_obs_mem {𝒳 : Type*} [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] {f₀ f₁ : 𝒳 → ℝ}
    (hf₁ : ∀ x, 0 ≤ f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂Measure.count = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂Measure.count = 1)
    {n ν : ℕ} (hn : ν ≤ n) (s : Finset 𝒳) :
    (postChangeMeasure Measure.count f₀ f₁ ν).real {ω | ω n ∈ s} = ∑ x ∈ s, f₁ x := by
  have hlaw := hasLaw_obs_postChangeMeasure_of_ge hf₀_lint hf₁_lint hn
  have hset : {ω : ℕ → 𝒳 | ω n ∈ s} = (obs n) ⁻¹' (↑s : Set 𝒳) := rfl
  rw [hset, measureReal_def, ← Measure.map_apply (measurable_obs n) s.measurableSet,
    hlaw.map_eq, ← measureReal_def]
  exact postStepMeasure_count_real_finset hf₁ s

private lemma preChangeMeasure_count_real_obs_inter {𝒳 : Type*} [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] {f₀ : 𝒳 → ℝ}
    (hf₀ : ∀ x, 0 ≤ f₀ x) (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂Measure.count = 1)
    {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂) (s₁ s₂ : Finset 𝒳) :
    (preChangeMeasure Measure.count f₀).real {ω | ω n₁ ∈ s₁ ∧ ω n₂ ∈ s₂} =
      (∑ x ∈ s₁, f₀ x) * (∑ x ∈ s₂, f₀ x) := by
  have hind := (iIndepFun_obs_preChangeMeasure hf₀_lint).indepFun hne
  have hset : {ω : ℕ → 𝒳 | ω n₁ ∈ s₁ ∧ ω n₂ ∈ s₂} =
      (obs n₁) ⁻¹' (↑s₁ : Set 𝒳) ∩ (obs n₂) ⁻¹' (↑s₂ : Set 𝒳) := rfl
  rw [hset, measureReal_def,
    hind.measure_inter_preimage_eq_mul _ _ s₁.measurableSet s₂.measurableSet,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  exact congrArg₂ (· * ·)
    (preChangeMeasure_count_real_obs_mem hf₀ hf₀_lint n₁ s₁)
    (preChangeMeasure_count_real_obs_mem hf₀ hf₀_lint n₂ s₂)

private lemma nullLLRCgf_count_half_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    [DiscreteMeasurableSpace 𝒳] [Fintype 𝒳] {f₀ f₁ : 𝒳 → ℝ}
    (hf₀ : ∀ x, 0 < f₀ x) (hf₁ : ∀ x, 0 < f₁ x) :
    nullLLRCgf Measure.count f₀ f₁ (1 / 2) =
      Real.log (∑ x : 𝒳, Real.sqrt (f₀ x * f₁ x)) := by
  rw [nullLLRCgf_eq_log_integral,
    integral_postStepMeasure (fun x ↦ (hf₁ x).le) (measurable_of_discrete f₁),
    integral_count]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h0 : 0 < f₀ x := hf₀ x
  have h1 : 0 < f₁ x := hf₁ x
  rw [smul_eq_mul, mul_comm (1 / 2 : ℝ), ← Real.rpow_def_of_pos (div_pos h0 h1),
    ← Real.sqrt_eq_rpow, Real.sqrt_div h0.le]
  calc f₁ x * (Real.sqrt (f₀ x) / Real.sqrt (f₁ x))
    _ = (Real.sqrt (f₁ x) * Real.sqrt (f₁ x)) * (Real.sqrt (f₀ x) / Real.sqrt (f₁ x)) := by
        rw [Real.mul_self_sqrt h1.le]
    _ = Real.sqrt (f₁ x) * (Real.sqrt (f₁ x) * (Real.sqrt (f₀ x) / Real.sqrt (f₁ x))) := by
        ring
    _ = Real.sqrt (f₁ x) * Real.sqrt (f₀ x) := by
        rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr h1).ne']
    _ = Real.sqrt (f₀ x) * Real.sqrt (f₁ x) := mul_comm _ _
    _ = Real.sqrt (f₀ x * f₁ x) := (Real.sqrt_mul h0.le _).symm

private lemma zetaReal_two_le : zetaReal 2 ≤ 7 / 4 := by
  rw [zetaReal_def]
  let a : ℕ → ℝ := fun n ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)
  let b : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 1
    | 1 => 1 / 4
    | k + 2 => 1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)
  have ha_sum : Summable a := summable_one_div_nat_add_one_rpow.mpr (by norm_num)
  have hab : ∀ n : ℕ, a n ≤ b n := by
    intro n
    rcases n with _ | _ | k
    · simp [a, b]
    · norm_num [a, b]
    · dsimp only [a, b]
      rw [Real.rpow_two]
      have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hk3 : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
      have hdiff : 1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ) =
          1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by
        field_simp [hk2.ne', hk3.ne']
        push_cast
        ring
      rw [hdiff]
      refine div_le_div_of_nonneg_left zero_le_one (mul_pos hk2 hk3) ?_
      have hle : ((k + 2 : ℕ) : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (k + 2)
      nlinarith
  have hb_sum : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 2), b n = 7 / 4 - 1 / ((N + 2 : ℕ) : ℝ) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num [b]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [b]
      ring
  refine le_of_tendsto' ha_sum.hasSum.tendsto_sum_nat fun c ↦ ?_
  rcases c with _ | _ | k
  · simp
    norm_num
  · rw [Finset.sum_range_one]
    norm_num [a]
  · calc ∑ n ∈ Finset.range (k + 2), a n
      _ ≤ ∑ n ∈ Finset.range (k + 2), b n := Finset.sum_le_sum fun n _ ↦ hab n
      _ = 7 / 4 - 1 / ((k + 2 : ℕ) : ℝ) := hb_sum k
      _ ≤ 7 / 4 := by
          have hpos : (0 : ℝ) ≤ 1 / ((k + 2 : ℕ) : ℝ) := by positivity
          linarith

private lemma iInf_tvtCusumBoundReal_lt_of_lt {𝒳 : Type*} [MeasurableSpace 𝒳]
    {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {r δ_F δ_D θ B : ℝ} {T : ℕ} (hT : 1 ≤ T) (hr : 1 < r)
    (hδF : δ_F ∈ Set.Ioo 0 1) (hδD : δ_D ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 1)
    (hlt : tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ < B) :
    (⨅ θ' : Set.Ioo (0 : ℝ) 1, tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ'.1) < B := by
  have hbdd : BddBelow
      (Set.range fun θ' : Set.Ioo (0 : ℝ) 1 ↦ tvtCusumBoundReal lam f₀ f₁ r T δ_F δ_D θ'.1) :=
    ⟨0, by
      rintro _ ⟨θ', rfl⟩
      exact (tvtCusumBoundReal_pos hf₀_meas hf₁_meas hf₀_nn hf₁_nn hf₀_pos hf₁_pos
        hf₀_lint hf₁_lint hne hT hr hδF hδD θ'.2).le⟩
  exact (ciInf_le hbdd ⟨θ, hθ⟩).trans_lt hlt

end DiscreteCountHelpers

section Erratum1CeilingGap

/-- Pre-change Bernoulli density on `Bool` for the `T = 1` ceiling-gap counterexample:
`f₀(true) = 1 / 1000`, `f₀(false) = 999 / 1000`. -/
noncomputable def boolGapPreDensity (b : Bool) : ℝ :=
  if b then 1 / 1000 else 999 / 1000

theorem boolGapPreDensity_def :
    boolGapPreDensity = fun b : Bool ↦ if b then 1 / 1000 else 999 / 1000 :=
  rfl

@[simp, grind =]
theorem boolGapPreDensity_apply (b : Bool) :
    boolGapPreDensity b = if b then 1 / 1000 else 999 / 1000 :=
  rfl

/-- Post-change Bernoulli density on `Bool` for the `T = 1` ceiling-gap counterexample:
`f₁(true) = 999 / 1000`, `f₁(false) = 1 / 1000`. -/
noncomputable def boolGapPostDensity (b : Bool) : ℝ :=
  if b then 999 / 1000 else 1 / 1000

theorem boolGapPostDensity_def :
    boolGapPostDensity = fun b : Bool ↦ if b then 999 / 1000 else 1 / 1000 :=
  rfl

@[simp, grind =]
theorem boolGapPostDensity_apply (b : Bool) :
    boolGapPostDensity b = if b then 999 / 1000 else 1 / 1000 :=
  rfl

/-- Measurability of `boolGapPreDensity`. -/
theorem measurable_boolGapPreDensity : Measurable boolGapPreDensity :=
  measurable_of_discrete boolGapPreDensity

/-- Measurability of `boolGapPostDensity`. -/
theorem measurable_boolGapPostDensity : Measurable boolGapPostDensity :=
  measurable_of_discrete boolGapPostDensity

/-- Strict positivity of `boolGapPreDensity`. -/
theorem boolGapPreDensity_pos (b : Bool) : 0 < boolGapPreDensity b := by
  cases b <;> norm_num

/-- Strict positivity of `boolGapPostDensity`. -/
theorem boolGapPostDensity_pos (b : Bool) : 0 < boolGapPostDensity b := by
  cases b <;> norm_num

/-- Normalization of `boolGapPreDensity` under `Measure.count`. -/
theorem lintegral_boolGapPreDensity :
    ∫⁻ b, ENNReal.ofReal (boolGapPreDensity b) ∂Measure.count = 1 := by
  refine lintegral_ofReal_count_eq_one_of_sum (fun b ↦ (boolGapPreDensity_pos b).le) ?_
  rw [Fintype.sum_bool]
  norm_num

/-- Normalization of `boolGapPostDensity` under `Measure.count`. -/
theorem lintegral_boolGapPostDensity :
    ∫⁻ b, ENNReal.ofReal (boolGapPostDensity b) ∂Measure.count = 1 := by
  refine lintegral_ofReal_count_eq_one_of_sum (fun b ↦ (boolGapPostDensity_pos b).le) ?_
  rw [Fintype.sum_bool]
  norm_num

/-- Distinctness of `boolGapPreDensity` and `boolGapPostDensity` under `Measure.count`. -/
theorem boolGapDensities_not_ae_eq :
    ¬ (boolGapPreDensity =ᵐ[Measure.count] boolGapPostDensity) :=
  not_ae_eq_count_of_ne true (by norm_num)

/-- Integrability of `lr boolGapPreDensity boolGapPostDensity` under the post-change step law. -/
theorem integrable_lr_boolGap :
    Integrable (lr boolGapPreDensity boolGapPostDensity)
      (postStepMeasure Measure.count boolGapPostDensity) :=
  integrable_lr_postStepMeasure_count fun b ↦ (boolGapPostDensity_pos b).le

private lemma abs_nullLLRCgf_boolGap_gt_two :
    2 < |nullLLRCgf Measure.count boolGapPreDensity boolGapPostDensity (1 / 2)| := by
  rw [nullLLRCgf_count_half_eq boolGapPreDensity_pos boolGapPostDensity_pos, Fintype.sum_bool]
  have hsum_eq : Real.sqrt (boolGapPreDensity true * boolGapPostDensity true) +
      Real.sqrt (boolGapPreDensity false * boolGapPostDensity false) =
      2 * Real.sqrt (999 / 1000000) := by
    have h1 : boolGapPreDensity true * boolGapPostDensity true = 999 / 1000000 := by norm_num
    have h2 : boolGapPreDensity false * boolGapPostDensity false = 999 / 1000000 := by norm_num
    rw [h1, h2]
    ring
  rw [hsum_eq]
  have hsqrt_pos : 0 < Real.sqrt (999 / 1000000) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt (999 / 1000000) < 32 / 1000 := by
    have h32 : (32 / 1000 : ℝ) = Real.sqrt ((32 / 1000) ^ 2) :=
      (Real.sqrt_sq (by norm_num)).symm
    rw [h32]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hexp2 : Real.exp 2 < 9 := by
    have h1 : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h1, Real.exp_add]
    have he := Real.exp_one_lt_three
    have he_pos := Real.exp_pos 1
    nlinarith
  have hexp_neg2 : 1 / 9 < Real.exp (-2) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (Real.exp_pos 2) hexp2
  have hmgf_lt : 2 * Real.sqrt (999 / 1000000) < Real.exp (-2) := by linarith
  have hlog_lt : Real.log (2 * Real.sqrt (999 / 1000000)) < -2 := by
    rw [← Real.log_exp (-2)]
    exact Real.log_lt_log (by positivity) hmgf_lt
  rw [abs_of_neg (by linarith)]
  linarith

/-- On the binary `T = 1` model (`r = 2`, `δ_F = δ_D = 9 / 10`, `θ = 1 / 2`), the un-ceiled
Chernoff upper-bound expression `tvtCusumBoundReal` is strictly less than `1`. -/
theorem tvtCusumBoundReal_lt_one_boolGap :
    tvtCusumBoundReal Measure.count boolGapPreDensity boolGapPostDensity
      2 1 (9 / 10) (9 / 10) (1 / 2) < 1 := by
  rw [tvtCusumBoundReal_def]
  have habs := abs_nullLLRCgf_boolGap_gt_two
  have hlog1 : Real.log ((1 : ℕ) : ℝ) = 0 := by simp
  have hlog109 : Real.log (1 / (9 / 10 : ℝ)) ≤ 1 / 9 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (9 / 10))
    linarith
  have hlogZ : Real.log (zetaReal 2) ≤ 3 / 4 := by
    have hpos := zetaReal_pos (by norm_num : (1 : ℝ) < 2)
    have h1 := Real.log_le_sub_one_of_pos hpos
    linarith [zetaReal_two_le]
  have hnum_le : Real.log (1 / (9 / 10 : ℝ)) + (1 / 2) * Real.log (1 / (9 / 10)) +
      2 * (1 / 2) * Real.log ((1 : ℕ) : ℝ) + (1 / 2) * Real.log (zetaReal 2) ≤ 13 / 24 := by
    rw [hlog1]
    linarith
  have hinv_lt : 1 / |nullLLRCgf Measure.count boolGapPreDensity boolGapPostDensity (1 / 2)| <
      1 / 2 :=
    one_div_lt_one_div_of_lt zero_lt_two habs
  have hnum_nn : 0 ≤ Real.log (1 / (9 / 10 : ℝ)) + (1 / 2) * Real.log (1 / (9 / 10)) +
      2 * (1 / 2) * Real.log ((1 : ℕ) : ℝ) + (1 / 2) * Real.log (zetaReal 2) := by
    have h1 : 0 ≤ Real.log (1 / (9 / 10 : ℝ)) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (zetaReal 2) :=
      Real.log_nonneg (one_lt_zetaReal (by norm_num : (1 : ℝ) < 2)).le
    rw [hlog1]
    linarith
  nlinarith

/-- On the binary `T = 1` model (`r = 2`, `δ_F = δ_D = 9 / 10`), the integer latency
`tvtCusumLatency` equals `1`. -/
theorem tvtCusumLatency_eq_one_boolGap :
    tvtCusumLatency Measure.count boolGapPreDensity boolGapPostDensity
      2 1 (9 / 10) (9 / 10) = 1 := by
  have hge : 1 ≤ tvtCusumLatency Measure.count boolGapPreDensity boolGapPostDensity
      2 1 (9 / 10) (9 / 10) :=
    one_le_tvtCusumLatency measurable_boolGapPreDensity measurable_boolGapPostDensity
      (fun b ↦ (boolGapPreDensity_pos b).le) (fun b ↦ (boolGapPostDensity_pos b).le)
      (ae_of_all _ boolGapPreDensity_pos) (ae_of_all _ boolGapPostDensity_pos)
      lintegral_boolGapPreDensity lintegral_boolGapPostDensity boolGapDensities_not_ae_eq
      le_rfl (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hle : tvtCusumLatency Measure.count boolGapPreDensity boolGapPostDensity
      2 1 (9 / 10) (9 / 10) ≤ 1 := by
    have hceil_bound := tvtCusumLatency_le_natCeil_bound
      measurable_boolGapPreDensity measurable_boolGapPostDensity
      (fun b ↦ (boolGapPreDensity_pos b).le) (fun b ↦ (boolGapPostDensity_pos b).le)
      (ae_of_all _ boolGapPreDensity_pos) (ae_of_all _ boolGapPostDensity_pos)
      lintegral_boolGapPreDensity lintegral_boolGapPostDensity boolGapDensities_not_ae_eq
      (r := 2) (δ_F := 9 / 10) (δ_D := 9 / 10) (θ := 1 / 2) (T := 1)
      le_rfl (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩
    have hceil_le : Nat.ceil (tvtCusumBoundReal Measure.count boolGapPreDensity
        boolGapPostDensity 2 1 (9 / 10) (9 / 10) (1 / 2)) ≤ 1 :=
      Nat.ceil_le.mpr (by exact_mod_cast tvtCusumBoundReal_lt_one_boolGap.le)
    exact hceil_bound.trans hceil_le
  exact le_antisymm hle hge

/-- On the binary `T = 1` model, `tvtCusumBoundReal` at `θ = 1 / 2` is strictly smaller than
`tvtCusumLatency`, disproving the un-ceiled upper bound. -/
theorem tvtCusumBoundReal_lt_tvtCusumLatency_boolGap :
    tvtCusumBoundReal Measure.count boolGapPreDensity boolGapPostDensity
      2 1 (9 / 10) (9 / 10) (1 / 2) <
      (tvtCusumLatency Measure.count boolGapPreDensity boolGapPostDensity
        2 1 (9 / 10) (9 / 10) : ℝ) := by
  rw [tvtCusumLatency_eq_one_boolGap, Nat.cast_one]
  exact tvtCusumBoundReal_lt_one_boolGap

/-- On the binary `T = 1` model, even the infimum of `tvtCusumBoundReal` over `θ ∈ (0, 1)` is
strictly smaller than `tvtCusumLatency`, directly disproving `\label{eq:HPDD_upp}` as stated. -/
theorem iInf_tvtCusumBoundReal_lt_tvtCusumLatency_boolGap :
    (⨅ θ : Set.Ioo (0 : ℝ) 1,
      tvtCusumBoundReal Measure.count boolGapPreDensity boolGapPostDensity
        2 1 (9 / 10) (9 / 10) θ.1) <
      (tvtCusumLatency Measure.count boolGapPreDensity boolGapPostDensity
        2 1 (9 / 10) (9 / 10) : ℝ) :=
  iInf_tvtCusumBoundReal_lt_of_lt measurable_boolGapPreDensity measurable_boolGapPostDensity
    (fun b ↦ (boolGapPreDensity_pos b).le) (fun b ↦ (boolGapPostDensity_pos b).le)
    (ae_of_all _ boolGapPreDensity_pos) (ae_of_all _ boolGapPostDensity_pos)
    lintegral_boolGapPreDensity lintegral_boolGapPostDensity boolGapDensities_not_ae_eq
    le_rfl (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ tvtCusumBoundReal_lt_tvtCusumLatency_boolGap

/-- Pre-change ternary density on `Fin 3` for the `T = 2` nonempty-window ceiling-gap
counterexample: `f₀ = (13 / 100, 1 / 10000, 8699 / 10000)`. -/
noncomputable def fin3GapPreDensity : Fin 3 → ℝ :=
  ![13 / 100, 1 / 10000, 8699 / 10000]

theorem fin3GapPreDensity_def :
    fin3GapPreDensity = ![13 / 100, 1 / 10000, 8699 / 10000] :=
  rfl

@[simp, grind =]
theorem fin3GapPreDensity_apply (i : Fin 3) :
    fin3GapPreDensity i = ![13 / 100, 1 / 10000, 8699 / 10000] i :=
  rfl

/-- Post-change ternary density on `Fin 3` for the `T = 2` nonempty-window ceiling-gap
counterexample: `f₁ = (13 / 100, 8699 / 10000, 1 / 10000)`. -/
noncomputable def fin3GapPostDensity : Fin 3 → ℝ :=
  ![13 / 100, 8699 / 10000, 1 / 10000]

theorem fin3GapPostDensity_def :
    fin3GapPostDensity = ![13 / 100, 8699 / 10000, 1 / 10000] :=
  rfl

@[simp, grind =]
theorem fin3GapPostDensity_apply (i : Fin 3) :
    fin3GapPostDensity i = ![13 / 100, 8699 / 10000, 1 / 10000] i :=
  rfl

/-- Measurability of `fin3GapPreDensity`. -/
theorem measurable_fin3GapPreDensity : Measurable fin3GapPreDensity :=
  measurable_of_discrete fin3GapPreDensity

/-- Measurability of `fin3GapPostDensity`. -/
theorem measurable_fin3GapPostDensity : Measurable fin3GapPostDensity :=
  measurable_of_discrete fin3GapPostDensity

/-- Strict positivity of `fin3GapPreDensity`. -/
theorem fin3GapPreDensity_pos (i : Fin 3) : 0 < fin3GapPreDensity i := by
  fin_cases i <;> norm_num

/-- Strict positivity of `fin3GapPostDensity`. -/
theorem fin3GapPostDensity_pos (i : Fin 3) : 0 < fin3GapPostDensity i := by
  fin_cases i <;> norm_num

/-- Normalization of `fin3GapPreDensity` under `Measure.count`. -/
theorem lintegral_fin3GapPreDensity :
    ∫⁻ i, ENNReal.ofReal (fin3GapPreDensity i) ∂Measure.count = 1 := by
  refine lintegral_ofReal_count_eq_one_of_sum (fun i ↦ (fin3GapPreDensity_pos i).le) ?_
  rw [Fin.sum_univ_three]
  norm_num

/-- Normalization of `fin3GapPostDensity` under `Measure.count`. -/
theorem lintegral_fin3GapPostDensity :
    ∫⁻ i, ENNReal.ofReal (fin3GapPostDensity i) ∂Measure.count = 1 := by
  refine lintegral_ofReal_count_eq_one_of_sum (fun i ↦ (fin3GapPostDensity_pos i).le) ?_
  rw [Fin.sum_univ_three]
  norm_num

/-- Distinctness of `fin3GapPreDensity` and `fin3GapPostDensity` under `Measure.count`. -/
theorem fin3GapDensities_not_ae_eq :
    ¬ (fin3GapPreDensity =ᵐ[Measure.count] fin3GapPostDensity) :=
  not_ae_eq_count_of_ne 1 (by norm_num)

/-- Integrability of `lr fin3GapPreDensity fin3GapPostDensity` under the post-change step law. -/
theorem integrable_lr_fin3Gap :
    Integrable (lr fin3GapPreDensity fin3GapPostDensity)
      (postStepMeasure Measure.count fin3GapPostDensity) :=
  integrable_lr_postStepMeasure_count fun i ↦ (fin3GapPostDensity_pos i).le

/-- On the ternary `T = 2` model (`r = 2`, `δ_F = 99 / 100`, `δ_D = 1 / 8`), `d = 1` fails the
post-change delay constraint at `ν = 1 ∈ {1, ..., T - d}`, so `2 ≤ tvtCusumLatency`. -/
theorem two_le_tvtCusumLatency_fin3Gap :
    2 ≤ tvtCusumLatency Measure.count fin3GapPreDensity fin3GapPostDensity
      2 2 (99 / 100) (1 / 8) := by
  by_contra! hlt
  have hge1 : 1 ≤ tvtCusumLatency Measure.count fin3GapPreDensity fin3GapPostDensity
      2 2 (99 / 100) (1 / 8) :=
    one_le_tvtCusumLatency measurable_fin3GapPreDensity measurable_fin3GapPostDensity
      (fun i ↦ (fin3GapPreDensity_pos i).le) (fun i ↦ (fin3GapPostDensity_pos i).le)
      (ae_of_all _ fin3GapPreDensity_pos) (ae_of_all _ fin3GapPostDensity_pos)
      lintegral_fin3GapPreDensity lintegral_fin3GapPostDensity fin3GapDensities_not_ae_eq
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have heq1 : tvtCusumLatency Measure.count fin3GapPreDensity fin3GapPostDensity
      2 2 (99 / 100) (1 / 8) = 1 := by omega
  have hne := tvtCusumLatency_nonempty measurable_fin3GapPreDensity measurable_fin3GapPostDensity
    (fun i ↦ (fin3GapPreDensity_pos i).le) (fun i ↦ (fin3GapPostDensity_pos i).le)
    (ae_of_all _ fin3GapPreDensity_pos) (ae_of_all _ fin3GapPostDensity_pos)
    lintegral_fin3GapPreDensity lintegral_fin3GapPostDensity fin3GapDensities_not_ae_eq
    (r := 2) (δ_F := 99 / 100) (δ_D := 1 / 8) (T := 2)
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hmem := Nat.sInf_mem hne
  rw [← tvtCusumLatency_def, heq1] at hmem
  have hdd := hmem.2 1 (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩)
  let P₁ := postChangeMeasure Measure.count fin3GapPreDensity fin3GapPostDensity 1
  have hP₁_prob : IsProbabilityMeasure P₁ :=
    isProbabilityMeasure_postChangeMeasure lintegral_fin3GapPreDensity
      lintegral_fin3GapPostDensity 1
  have hsub : {ω : ℕ → Fin 3 | ω 1 ∈ ({0} : Finset (Fin 3))} ⊆
      {ω : ℕ → Fin 3 |
        ((1 + 1 : ℕ) : WithTop ℕ) ≤ tvtCusumStoppingTime fin3GapPreDensity fin3GapPostDensity
          (99 / 100) 2 ω} := by
    intro ω hω
    have hω0 : ω 1 = 0 := by simpa using hω
    rw [Set.mem_ofPred_eq, le_tvtCusumStoppingTime_iff (by norm_num)]
    intro n hn
    have hn1 : n = 1 := by
      simp only [Nat.reduceSubDiff, Finset.mem_Icc] at hn
      omega
    subst hn1
    have hstat : tvtCusumStat fin3GapPreDensity fin3GapPostDensity 1 ω = 0 := by
      rw [tvtCusumStat_succ, tvtCusumStat_zero, max_self, zero_add, llr_apply, hω0]
      norm_num
    rw [hstat]
    exact tvtThreshold_pos (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hprob_eq : P₁.real {ω : ℕ → Fin 3 | ω 1 ∈ ({0} : Finset (Fin 3))} = 13 / 100 := by
    rw [postChangeMeasure_count_real_obs_mem (fun i ↦ (fin3GapPostDensity_pos i).le)
      lintegral_fin3GapPreDensity lintegral_fin3GapPostDensity le_rfl ({0} : Finset (Fin 3))]
    simp
  have hle : (13 / 100 : ℝ) ≤ 1 / 8 := by
    rw [← hprob_eq]
    exact (measureReal_mono hsub).trans hdd
  norm_num at hle

private lemma abs_nullLLRCgf_fin3Gap_gt :
    9 / 5 < |nullLLRCgf Measure.count fin3GapPreDensity fin3GapPostDensity (1 / 2)| := by
  rw [nullLLRCgf_count_half_eq fin3GapPreDensity_pos fin3GapPostDensity_pos, Fin.sum_univ_three]
  have hsum_eq :
      Real.sqrt (fin3GapPreDensity 0 * fin3GapPostDensity 0) +
        Real.sqrt (fin3GapPreDensity 1 * fin3GapPostDensity 1) +
        Real.sqrt (fin3GapPreDensity 2 * fin3GapPostDensity 2) =
      13 / 100 + 2 * Real.sqrt (8699 / 100000000) := by
    have h0 : Real.sqrt (fin3GapPreDensity 0 * fin3GapPostDensity 0) = 13 / 100 := by
      have : fin3GapPreDensity 0 * fin3GapPostDensity 0 = (13 / 100) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    have h1 : fin3GapPreDensity 1 * fin3GapPostDensity 1 = 8699 / 100000000 := by norm_num
    have h2 : fin3GapPreDensity 2 * fin3GapPostDensity 2 = 8699 / 100000000 := by norm_num
    rw [h0, h1, h2]
    ring
  rw [hsum_eq]
  have hsqrt_pos : 0 < Real.sqrt (8699 / 100000000) := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt (8699 / 100000000) < 1 / 100 := by
    have h100 : (1 / 100 : ℝ) = Real.sqrt ((1 / 100) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h100]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hexp95 : Real.exp (9 / 5) < 20 / 3 := by
    have hsplit : (9 / 5 : ℝ) = (1 + 1) - 1 / 5 := by norm_num
    rw [hsplit, Real.exp_sub, Real.exp_add]
    have he := Real.exp_one_lt_d9
    have he_pos := Real.exp_pos 1
    have hden : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by
      linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
    have hnum_lt : Real.exp 1 * Real.exp 1 < 739 / 100 := by nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hexp_neg95 : 3 / 20 < Real.exp (-(9 / 5)) := by
    rw [Real.exp_neg]
    have hinv := inv_strictAnti₀ (Real.exp_pos (9 / 5)) hexp95
    linarith
  have hmgf_lt : 13 / 100 + 2 * Real.sqrt (8699 / 100000000) < Real.exp (-(9 / 5)) := by
    linarith
  have hlog_lt : Real.log (13 / 100 + 2 * Real.sqrt (8699 / 100000000)) < -(9 / 5) := by
    rw [← Real.log_exp (-(9 / 5))]
    exact Real.log_lt_log (by positivity) hmgf_lt
  rw [abs_of_neg (by linarith)]
  linarith

/-- On the ternary `T = 2` model (`r = 2`, `δ_F = 99 / 100`, `δ_D = 1 / 8`, `θ = 1 / 2`), the
un-ceiled Chernoff upper-bound expression `tvtCusumBoundReal` is strictly less than `2`. -/
theorem tvtCusumBoundReal_lt_two_fin3Gap :
    tvtCusumBoundReal Measure.count fin3GapPreDensity fin3GapPostDensity
      2 2 (99 / 100) (1 / 8) (1 / 2) < 2 := by
  rw [tvtCusumBoundReal_def]
  have habs := abs_nullLLRCgf_fin3Gap_gt
  have hlog8 : Real.log (1 / (1 / 8 : ℝ)) = 3 * Real.log 2 := by
    have h8 : (1 / (1 / 8 : ℝ)) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.log_pow]
    ring
  have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogF : Real.log (1 / (99 / 100 : ℝ)) ≤ 1 / 99 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (99 / 100))
    linarith
  have hlogZ : Real.log (zetaReal 2) ≤ 3 / 4 := by
    have hpos := zetaReal_pos (by norm_num : (1 : ℝ) < 2)
    have h1 := Real.log_le_sub_one_of_pos hpos
    linarith [zetaReal_two_le]
  have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  have hnum_le : Real.log (1 / (1 / 8 : ℝ)) + (1 / 2) * Real.log (1 / (99 / 100)) +
      2 * (1 / 2) * Real.log ((2 : ℕ) : ℝ) + (1 / 2) * Real.log (zetaReal 2) ≤ 319 / 100 := by
    rw [hlog8, hcast2]
    linarith
  have hnum_nn : 0 ≤ Real.log (1 / (1 / 8 : ℝ)) + (1 / 2) * Real.log (1 / (99 / 100)) +
      2 * (1 / 2) * Real.log ((2 : ℕ) : ℝ) + (1 / 2) * Real.log (zetaReal 2) := by
    have h1 : 0 ≤ Real.log (1 / (1 / 8 : ℝ)) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (1 / (99 / 100 : ℝ)) := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.log (zetaReal 2) :=
      Real.log_nonneg (one_lt_zetaReal (by norm_num : (1 : ℝ) < 2)).le
    linarith
  have hinv_lt : 1 / |nullLLRCgf Measure.count fin3GapPreDensity fin3GapPostDensity (1 / 2)| <
      5 / 9 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  nlinarith

/-- On the ternary `T = 2` model (`r = 2`, `δ_F = 99 / 100`, `δ_D = 1 / 8`), the integer latency
`tvtCusumLatency` equals `2`. -/
theorem tvtCusumLatency_eq_two_fin3Gap :
    tvtCusumLatency Measure.count fin3GapPreDensity fin3GapPostDensity
      2 2 (99 / 100) (1 / 8) = 2 := by
  have hle : tvtCusumLatency Measure.count fin3GapPreDensity fin3GapPostDensity
      2 2 (99 / 100) (1 / 8) ≤ 2 := by
    have hceil_bound := tvtCusumLatency_le_natCeil_bound
      measurable_fin3GapPreDensity measurable_fin3GapPostDensity
      (fun i ↦ (fin3GapPreDensity_pos i).le) (fun i ↦ (fin3GapPostDensity_pos i).le)
      (ae_of_all _ fin3GapPreDensity_pos) (ae_of_all _ fin3GapPostDensity_pos)
      lintegral_fin3GapPreDensity lintegral_fin3GapPostDensity fin3GapDensities_not_ae_eq
      (r := 2) (δ_F := 99 / 100) (δ_D := 1 / 8) (θ := 1 / 2) (T := 2)
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩
    have hceil_le : Nat.ceil (tvtCusumBoundReal Measure.count fin3GapPreDensity
        fin3GapPostDensity 2 2 (99 / 100) (1 / 8) (1 / 2)) ≤ 2 :=
      Nat.ceil_le.mpr (by exact_mod_cast tvtCusumBoundReal_lt_two_fin3Gap.le)
    exact hceil_bound.trans hceil_le
  exact le_antisymm hle two_le_tvtCusumLatency_fin3Gap

/-- On the ternary `T = 2` model, `tvtCusumBoundReal` at `θ = 1 / 2` is strictly smaller than
`tvtCusumLatency`, disproving the un-ceiled upper bound with a nonempty post-change window. -/
theorem tvtCusumBoundReal_lt_tvtCusumLatency_fin3Gap :
    tvtCusumBoundReal Measure.count fin3GapPreDensity fin3GapPostDensity
      2 2 (99 / 100) (1 / 8) (1 / 2) <
      (tvtCusumLatency Measure.count fin3GapPreDensity fin3GapPostDensity
        2 2 (99 / 100) (1 / 8) : ℝ) := by
  rw [tvtCusumLatency_eq_two_fin3Gap]
  norm_num
  exact tvtCusumBoundReal_lt_two_fin3Gap

/-- On the ternary `T = 2` model, even the infimum of `tvtCusumBoundReal` over `θ ∈ (0, 1)` is
strictly smaller than `tvtCusumLatency`, directly disproving `\label{eq:HPDD_upp}` as stated. -/
theorem iInf_tvtCusumBoundReal_lt_tvtCusumLatency_fin3Gap :
    (⨅ θ : Set.Ioo (0 : ℝ) 1,
      tvtCusumBoundReal Measure.count fin3GapPreDensity fin3GapPostDensity
        2 2 (99 / 100) (1 / 8) θ.1) <
      (tvtCusumLatency Measure.count fin3GapPreDensity fin3GapPostDensity
        2 2 (99 / 100) (1 / 8) : ℝ) :=
  iInf_tvtCusumBoundReal_lt_of_lt measurable_fin3GapPreDensity measurable_fin3GapPostDensity
    (fun i ↦ (fin3GapPreDensity_pos i).le) (fun i ↦ (fin3GapPostDensity_pos i).le)
    (ae_of_all _ fin3GapPreDensity_pos) (ae_of_all _ fin3GapPostDensity_pos)
    lintegral_fin3GapPreDensity lintegral_fin3GapPostDensity fin3GapDensities_not_ae_eq
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ tvtCusumBoundReal_lt_tvtCusumLatency_fin3Gap

end Erratum1CeilingGap

section Erratum2PositiveWindow

/-- Pre-change ternary density on `Fin 3` for the positive-index false-alarm window counterexample
and inequality-reversal counterexamples: `f₀ = (1 / 4, 1 / 4, 1 / 2)`. -/
noncomputable def fin3WindowPreDensity : Fin 3 → ℝ :=
  ![1 / 4, 1 / 4, 1 / 2]

theorem fin3WindowPreDensity_def :
    fin3WindowPreDensity = ![1 / 4, 1 / 4, 1 / 2] :=
  rfl

@[simp, grind =]
theorem fin3WindowPreDensity_apply (i : Fin 3) :
    fin3WindowPreDensity i = ![1 / 4, 1 / 4, 1 / 2] i :=
  rfl

/-- Post-change ternary density on `Fin 3` for the positive-index false-alarm window
counterexample and inequality-reversal counterexamples: `f₁ = (1 / 2, 1 / 4, 1 / 4)`. -/
noncomputable def fin3WindowPostDensity : Fin 3 → ℝ :=
  ![1 / 2, 1 / 4, 1 / 4]

theorem fin3WindowPostDensity_def :
    fin3WindowPostDensity = ![1 / 2, 1 / 4, 1 / 4] :=
  rfl

@[simp, grind =]
theorem fin3WindowPostDensity_apply (i : Fin 3) :
    fin3WindowPostDensity i = ![1 / 2, 1 / 4, 1 / 4] i :=
  rfl

/-- Causal stopping time on `ℕ → Fin 3` firing at time `1` when `X₁ = 0` and at time `2` when
`X₁ ≠ 0` and `X₂ ∈ {0, 1}` (and never firing otherwise). -/
noncomputable def fin3WindowStoppingTime (ω : ℕ → Fin 3) : WithTop ℕ :=
  if ω 1 = 0 then (1 : WithTop ℕ)
  else if ω 2 = 0 ∨ ω 2 = 1 then (2 : WithTop ℕ)
  else ⊤

theorem fin3WindowStoppingTime_def :
    fin3WindowStoppingTime = fun ω : ℕ → Fin 3 ↦
      if ω 1 = 0 then (1 : WithTop ℕ)
      else if ω 2 = 0 ∨ ω 2 = 1 then (2 : WithTop ℕ)
      else ⊤ :=
  rfl

@[simp, grind =]
theorem fin3WindowStoppingTime_apply (ω : ℕ → Fin 3) :
    fin3WindowStoppingTime ω =
      if ω 1 = 0 then (1 : WithTop ℕ)
      else if ω 2 = 0 ∨ ω 2 = 1 then (2 : WithTop ℕ)
      else ⊤ :=
  rfl

/-- Measurability of `fin3WindowPreDensity`. -/
theorem measurable_fin3WindowPreDensity : Measurable fin3WindowPreDensity :=
  measurable_of_discrete fin3WindowPreDensity

/-- Measurability of `fin3WindowPostDensity`. -/
theorem measurable_fin3WindowPostDensity : Measurable fin3WindowPostDensity :=
  measurable_of_discrete fin3WindowPostDensity

/-- Strict positivity of `fin3WindowPreDensity`. -/
theorem fin3WindowPreDensity_pos (i : Fin 3) : 0 < fin3WindowPreDensity i := by
  fin_cases i <;> norm_num

/-- Strict positivity of `fin3WindowPostDensity`. -/
theorem fin3WindowPostDensity_pos (i : Fin 3) : 0 < fin3WindowPostDensity i := by
  fin_cases i <;> norm_num

/-- Normalization of `fin3WindowPreDensity` under `Measure.count`. -/
theorem lintegral_fin3WindowPreDensity :
    ∫⁻ i, ENNReal.ofReal (fin3WindowPreDensity i) ∂Measure.count = 1 := by
  refine lintegral_ofReal_count_eq_one_of_sum (fun i ↦ (fin3WindowPreDensity_pos i).le) ?_
  rw [Fin.sum_univ_three]
  norm_num

/-- Normalization of `fin3WindowPostDensity` under `Measure.count`. -/
theorem lintegral_fin3WindowPostDensity :
    ∫⁻ i, ENNReal.ofReal (fin3WindowPostDensity i) ∂Measure.count = 1 := by
  refine lintegral_ofReal_count_eq_one_of_sum (fun i ↦ (fin3WindowPostDensity_pos i).le) ?_
  rw [Fin.sum_univ_three]
  norm_num

/-- Distinctness of `fin3WindowPreDensity` and `fin3WindowPostDensity` under `Measure.count`. -/
theorem fin3WindowDensities_not_ae_eq :
    ¬ (fin3WindowPreDensity =ᵐ[Measure.count] fin3WindowPostDensity) :=
  not_ae_eq_count_of_ne 0 (by norm_num)

/-- Integrability of `lr fin3WindowPreDensity fin3WindowPostDensity` under the post-change step
law. -/
theorem integrable_lr_fin3Window :
    Integrable (lr fin3WindowPreDensity fin3WindowPostDensity)
      (postStepMeasure Measure.count fin3WindowPostDensity) :=
  integrable_lr_postStepMeasure_count fun i ↦ (fin3WindowPostDensity_pos i).le

private lemma fin3WindowStoppingTime_le_iff (k : ℕ) (ω : ℕ → Fin 3) :
    fin3WindowStoppingTime ω ≤ WithTop.some k ↔
      (1 ≤ k ∧ ω 1 = 0) ∨ (2 ≤ k ∧ ω 1 ≠ 0 ∧ (ω 2 = 0 ∨ ω 2 = 1)) := by
  rw [fin3WindowStoppingTime_apply]
  by_cases h1 : ω 1 = 0
  · rw [ite_eq_left h1]
    change WithTop.some 1 ≤ WithTop.some k ↔ _
    simp [h1]
  · rw [ite_eq_right h1]
    by_cases h2 : ω 2 = 0 ∨ ω 2 = 1
    · rw [ite_eq_left h2]
      change WithTop.some 2 ≤ WithTop.some k ↔ _
      simp [h1, h2]
    · rw [ite_eq_right h2]
      simp [h1, h2]

private lemma fin3_ne_zero_iff (x : Fin 3) : x ≠ 0 ↔ x = 1 ∨ x = 2 := by
  fin_cases x <;> decide

private lemma withTop_le_and_lt_iff (x : WithTop ℕ) {a b : ℕ} (hb : 1 ≤ b) :
    (a : WithTop ℕ) ≤ x ∧ x < (b : WithTop ℕ) ↔
      x ≤ WithTop.some (b - 1) ∧ (a = 0 ∨ ¬ x ≤ WithTop.some (a - 1)) := by
  cases x with
  | top => simp
  | coe m =>
    change WithTop.some a ≤ WithTop.some m ∧ WithTop.some m < WithTop.some b ↔
      WithTop.some m ≤ WithTop.some (b - 1) ∧ (a = 0 ∨ ¬ WithTop.some m ≤ WithTop.some (a - 1))
    simp only [WithTop.coe_le_coe, WithTop.coe_lt_coe]
    omega

/-- `fin3WindowStoppingTime` is a causal stopping time with respect to `obsFiltration`. -/
theorem isStoppingTime_fin3WindowStoppingTime :
    IsStoppingTime obsFiltration fin3WindowStoppingTime := by
  intro n
  rcases n with _ | _ | k
  · have hemp : {ω : ℕ → Fin 3 | fin3WindowStoppingTime ω ≤ WithTop.some 0} = ∅ := by
      ext ω
      rw [Set.mem_ofPred_eq, fin3WindowStoppingTime_le_iff]
      simp
    change MeasurableSet[obsFiltration 0] {ω | fin3WindowStoppingTime ω ≤ WithTop.some 0}
    rw [hemp]
    exact @MeasurableSet.empty _ (obsFiltration 0)
  · have hset : {ω : ℕ → Fin 3 | fin3WindowStoppingTime ω ≤ WithTop.some (0 + 1)} =
        (obs 1) ⁻¹' ({0} : Set (Fin 3)) := by
      ext ω
      rw [Set.mem_ofPred_eq, fin3WindowStoppingTime_le_iff]
      simp
    change MeasurableSet[obsFiltration (0 + 1)]
      {ω | fin3WindowStoppingTime ω ≤ WithTop.some (0 + 1)}
    rw [hset]
    exact (measurableSet_singleton (0 : Fin 3)).preimage
      (measurable_obs_of_mem_Icc (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))
  · have hset : {ω : ℕ → Fin 3 | fin3WindowStoppingTime ω ≤ WithTop.some (k + 1 + 1)} =
        (obs 1) ⁻¹' ({0} : Set (Fin 3)) ∪ (obs 2) ⁻¹' ({0, 1} : Set (Fin 3)) := by
      ext ω
      rw [Set.mem_ofPred_eq, fin3WindowStoppingTime_le_iff]
      simp only [Set.mem_union, Set.mem_preimage, obs_apply,
        Set.mem_singleton_iff, Set.mem_insert_iff]
      have h1 : 1 ≤ k + 1 + 1 := by omega
      have h2 : 2 ≤ k + 1 + 1 := by omega
      simp only [h1, h2, true_and]
      tauto
    change MeasurableSet[obsFiltration (k + 1 + 1)]
      {ω | fin3WindowStoppingTime ω ≤ WithTop.some (k + 1 + 1)}
    rw [hset]
    have hm1 : MeasurableSet[obsFiltration (k + 1 + 1)] ((obs 1) ⁻¹' ({0} : Set (Fin 3))) :=
      (measurableSet_singleton (0 : Fin 3)).preimage
        (measurable_obs_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    have hm2 : MeasurableSet[obsFiltration (k + 1 + 1)] ((obs 2) ⁻¹' ({0, 1} : Set (Fin 3))) :=
      (DiscreteMeasurableSpace.forall_measurableSet ({0, 1} : Set (Fin 3))).preimage
        (measurable_obs_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    exact hm1.union hm2

private lemma fin3Window_event1_real :
    (preChangeMeasure Measure.count fin3WindowPreDensity).real
      {ω : ℕ → Fin 3 | ω 1 ∈ ({0} : Finset (Fin 3))} = 4 / 16 := by
  rw [preChangeMeasure_count_real_obs_mem (fun i ↦ (fin3WindowPreDensity_pos i).le)
    lintegral_fin3WindowPreDensity 1 ({0} : Finset (Fin 3))]
  norm_num

private lemma fin3Window_event2_real :
    (preChangeMeasure Measure.count fin3WindowPreDensity).real
      {ω : ℕ → Fin 3 | ω 1 ∈ ({1, 2} : Finset (Fin 3)) ∧ ω 2 ∈ ({0, 1} : Finset (Fin 3))} =
      6 / 16 := by
  rw [preChangeMeasure_count_real_obs_inter (fun i ↦ (fin3WindowPreDensity_pos i).le)
    lintegral_fin3WindowPreDensity (by decide : (1 : ℕ) ≠ 2)
    ({1, 2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3))]
  have hs1 : ∑ x ∈ ({1, 2} : Finset (Fin 3)), fin3WindowPreDensity x = 3 / 4 := by
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    norm_num
  have hs2 : ∑ x ∈ ({0, 1} : Finset (Fin 3)), fin3WindowPreDensity x = 1 / 2 := by
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  rw [hs1, hs2]
  norm_num

private lemma fin3Window_union_real :
    (preChangeMeasure Measure.count fin3WindowPreDensity).real
      ({ω : ℕ → Fin 3 | ω 1 ∈ ({0} : Finset (Fin 3))} ∪
        {ω : ℕ → Fin 3 | ω 1 ∈ ({1, 2} : Finset (Fin 3)) ∧ ω 2 ∈ ({0, 1} : Finset (Fin 3))}) =
      10 / 16 := by
  have hprob := isProbabilityMeasure_preChangeMeasure lintegral_fin3WindowPreDensity
  have hdisj : Disjoint
      {ω : ℕ → Fin 3 | ω 1 ∈ ({0} : Finset (Fin 3))}
      {ω : ℕ → Fin 3 | ω 1 ∈ ({1, 2} : Finset (Fin 3)) ∧ ω 2 ∈ ({0, 1} : Finset (Fin 3))} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    simp only [Finset.mem_singleton, Finset.mem_insert, Set.mem_ofPred_eq] at h1 h2
    omega
  have hm2 : MeasurableSet
      {ω : ℕ → Fin 3 | ω 1 ∈ ({1, 2} : Finset (Fin 3)) ∧ ω 2 ∈ ({0, 1} : Finset (Fin 3))} := by
    have heq : {ω : ℕ → Fin 3 | ω 1 ∈ ({1, 2} : Finset (Fin 3)) ∧
          ω 2 ∈ ({0, 1} : Finset (Fin 3))} =
        (obs 1) ⁻¹' (↑({1, 2} : Finset (Fin 3)) : Set (Fin 3)) ∩
          (obs 2) ⁻¹' (↑({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := rfl
    rw [heq]
    exact ((measurable_obs 1) (Finset.measurableSet _)).inter
      ((measurable_obs 2) (Finset.measurableSet _))
  rw [measureReal_union hdisj hm2, fin3Window_event1_real, fin3Window_event2_real]
  norm_num

/-- Total false-alarm probability over horizon `T = 4` for `fin3WindowStoppingTime` equals
`5 / 8`. -/
theorem fin3WindowStoppingTime_false_alarm_eq :
    (preChangeMeasure Measure.count fin3WindowPreDensity).real
      {ω | fin3WindowStoppingTime ω ≤ (4 : WithTop ℕ)} = 5 / 8 := by
  have hset : {ω : ℕ → Fin 3 | fin3WindowStoppingTime ω ≤ (4 : WithTop ℕ)} =
      {ω : ℕ → Fin 3 | ω 1 ∈ ({0} : Finset (Fin 3))} ∪
        {ω : ℕ → Fin 3 | ω 1 ∈ ({1, 2} : Finset (Fin 3)) ∧ ω 2 ∈ ({0, 1} : Finset (Fin 3))} := by
    ext ω
    change fin3WindowStoppingTime ω ≤ WithTop.some 4 ↔ _
    simp only [fin3WindowStoppingTime_le_iff, Set.mem_union, Set.mem_ofPred_eq,
      Finset.mem_singleton, Finset.mem_insert]
    by_cases h1 : ω 1 = 0
    · simp [h1]
    · simp [h1, (fin3_ne_zero_iff (ω 1)).mp h1]
  rw [hset, fin3Window_union_real]
  norm_num

/-- `fin3WindowStoppingTime` satisfies the horizon-`4` false-alarm constraint with `δ_F = 5 / 8`. -/
theorem fin3WindowStoppingTime_false_alarm_le :
    (preChangeMeasure Measure.count fin3WindowPreDensity).real
      {ω | fin3WindowStoppingTime ω ≤ (4 : WithTop ℕ)} ≤ 5 / 8 :=
  fin3WindowStoppingTime_false_alarm_eq.le

/-- On the initial block `[0, 2)` (`ν = 0`), `fin3WindowStoppingTime` has false-alarm probability
`4 / 16 ≤ 5 / 16 = (5 / 8) / ⌊4 / 2⌋`. -/
theorem fin3WindowStoppingTime_window_zero_eq :
    (preChangeMeasure Measure.count fin3WindowPreDensity).real
      {ω | ((0 : ℕ) : WithTop ℕ) ≤ fin3WindowStoppingTime ω ∧
        fin3WindowStoppingTime ω < ((0 + 2 : ℕ) : WithTop ℕ)} = 4 / 16 := by
  have hset : {ω : ℕ → Fin 3 | ((0 : ℕ) : WithTop ℕ) ≤ fin3WindowStoppingTime ω ∧
        fin3WindowStoppingTime ω < ((0 + 2 : ℕ) : WithTop ℕ)} =
      {ω : ℕ → Fin 3 | ω 1 ∈ ({0} : Finset (Fin 3))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, withTop_le_and_lt_iff _ (by norm_num : 1 ≤ 0 + 2),
      Nat.reduceSubDiff, fin3WindowStoppingTime_le_iff, Finset.mem_singleton]
    by_cases h1 : ω 1 = 0 <;> simp [h1]
  rw [hset, fin3Window_event1_real]

/-- On the shifted window `[1, 3)` (`ν = 1`), `fin3WindowStoppingTime` has false-alarm probability
`10 / 16 > 5 / 16`. -/
theorem fin3WindowStoppingTime_window_one_eq :
    (preChangeMeasure Measure.count fin3WindowPreDensity).real
      {ω | ((1 : ℕ) : WithTop ℕ) ≤ fin3WindowStoppingTime ω ∧
        fin3WindowStoppingTime ω < ((1 + 2 : ℕ) : WithTop ℕ)} = 10 / 16 := by
  have hset : {ω : ℕ → Fin 3 | ((1 : ℕ) : WithTop ℕ) ≤ fin3WindowStoppingTime ω ∧
        fin3WindowStoppingTime ω < ((1 + 2 : ℕ) : WithTop ℕ)} =
      {ω : ℕ → Fin 3 | ω 1 ∈ ({0} : Finset (Fin 3))} ∪
        {ω : ℕ → Fin 3 | ω 1 ∈ ({1, 2} : Finset (Fin 3)) ∧ ω 2 ∈ ({0, 1} : Finset (Fin 3))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, withTop_le_and_lt_iff _ (by norm_num : 1 ≤ 1 + 2),
      Nat.reduceSubDiff, fin3WindowStoppingTime_le_iff, Set.mem_union,
      Finset.mem_singleton, Finset.mem_insert]
    by_cases h1 : ω 1 = 0
    · simp [h1]
    · simp [h1, (fin3_ne_zero_iff (ω 1)).mp h1]
  rw [hset, fin3Window_union_real]

/-- On the shifted window `[2, 4)` (`ν = 2`), `fin3WindowStoppingTime` has false-alarm probability
`6 / 16 > 5 / 16`. -/
theorem fin3WindowStoppingTime_window_two_eq :
    (preChangeMeasure Measure.count fin3WindowPreDensity).real
      {ω | ((2 : ℕ) : WithTop ℕ) ≤ fin3WindowStoppingTime ω ∧
        fin3WindowStoppingTime ω < ((2 + 2 : ℕ) : WithTop ℕ)} = 6 / 16 := by
  have hset : {ω : ℕ → Fin 3 | ((2 : ℕ) : WithTop ℕ) ≤ fin3WindowStoppingTime ω ∧
        fin3WindowStoppingTime ω < ((2 + 2 : ℕ) : WithTop ℕ)} =
      {ω : ℕ → Fin 3 | ω 1 ∈ ({1, 2} : Finset (Fin 3)) ∧ ω 2 ∈ ({0, 1} : Finset (Fin 3))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, withTop_le_and_lt_iff _ (by norm_num : 1 ≤ 2 + 2),
      Nat.reduceSubDiff, fin3WindowStoppingTime_le_iff, Finset.mem_singleton,
      Finset.mem_insert]
    by_cases h1 : ω 1 = 0
    · simp [h1]
    · simp [h1, (fin3_ne_zero_iff (ω 1)).mp h1]
  rw [hset, fin3Window_event2_real]

/-- For every positive change-point `ν ∈ {1, ..., 4 - 2}`, the window false-alarm probability
strictly exceeds `δ_F / ⌊4 / 2⌋ = 5 / 16`. -/
theorem fin3WindowStoppingTime_pos_window_gt :
    ∀ ν ∈ Finset.Icc (1 : ℕ) (4 - 2),
      (5 / 8 : ℝ) / ((4 / 2 : ℕ) : ℝ) <
        (preChangeMeasure Measure.count fin3WindowPreDensity).real
          {ω | (ν : WithTop ℕ) ≤ fin3WindowStoppingTime ω ∧
            fin3WindowStoppingTime ω < ((ν + 2 : ℕ) : WithTop ℕ)} := by
  intro ν hν
  have hν_cases : ν = 1 ∨ ν = 2 := by
    simp only [Finset.mem_Icc] at hν
    omega
  rcases hν_cases with rfl | rfl
  · rw [fin3WindowStoppingTime_window_one_eq]
    norm_num
  · rw [fin3WindowStoppingTime_window_two_eq]
    norm_num

/-- Direct negation of `\label{eq:FA_window_tilnu}` (and `\label{lem:LowBoundFA}` with positive
`ν ∈ {1, ..., T - d}`): no `ν ∈ {1, ..., 4 - 2}` satisfies
`ℙ_∞(ν ≤ τ < ν + 2) ≤ (5 / 8) / ⌊4 / 2⌋`. -/
theorem not_exists_pos_window_false_alarm_le_floor_div :
    ¬ (∃ ν ∈ Finset.Icc (1 : ℕ) (4 - 2),
      (preChangeMeasure Measure.count fin3WindowPreDensity).real
        {ω | (ν : WithTop ℕ) ≤ fin3WindowStoppingTime ω ∧
          fin3WindowStoppingTime ω < ((ν + 2 : ℕ) : WithTop ℕ)} ≤
        (5 / 8 : ℝ) / ((4 / 2 : ℕ) : ℝ)) := by
  rintro ⟨ν, hν, hle⟩
  exact not_lt_of_ge hle (fin3WindowStoppingTime_pos_window_gt ν hν)

/-- With the repaired positive-index denominator `⌊4 / 2⌋ - 1 = 1`
(`exists_window_false_alarm_le_pos`), there exists `ν ∈ {1, ..., 4 - 2}` satisfying the window
false-alarm bound. -/
theorem fin3WindowStoppingTime_repaired_pos_window_le :
    ∃ ν ∈ Finset.Icc (1 : ℕ) (4 - 2),
      (preChangeMeasure Measure.count fin3WindowPreDensity).real
        {ω | (ν : WithTop ℕ) ≤ fin3WindowStoppingTime ω ∧
          fin3WindowStoppingTime ω < ((ν + 2 : ℕ) : WithTop ℕ)} ≤
        (5 / 8 : ℝ) / (((4 / 2 : ℕ) - 1 : ℕ) : ℝ) :=
  exists_window_false_alarm_le_pos (T := 4) (d := 2) (by norm_num) (by norm_num)
    isStoppingTime_fin3WindowStoppingTime fin3WindowStoppingTime_false_alarm_le

end Erratum2PositiveWindow

section Erratum3InequalityReversals

/-- Whenever `f₀` and `f₁` are not `λ`-almost everywhere equal and `f₁ / f₀` is `f₁ dλ`-integrable,
`1 < exp C`, where `C = chi2UpperConst lam f₀ f₁`. -/
theorem one_lt_exp_chi2UpperConst {𝒳 : Type*} [MeasurableSpace 𝒳]
    {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    (hne : ¬ (f₀ =ᵐ[lam] f₁)) :
    1 < Real.exp (chi2UpperConst lam f₀ f₁) :=
  Real.one_lt_exp_iff.mpr (chi2UpperConst_pos hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int hne)

/-- For any positive factor `P > 0`, `exp 0 * P < exp C * P` whenever `f₀` and `f₁` are distinct,
reversing the inequality direction `e^C ∏ ≤ e^0 ∏` in `\label{eq:sub_mart}`. -/
theorem exp_zero_mul_lt_exp_chi2UpperConst_mul {𝒳 : Type*} [MeasurableSpace 𝒳]
    {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_nn : ∀ x, 0 ≤ f₀ x) (hf₁_nn : ∀ x, 0 ≤ f₁ x)
    (hf₀_pos : ∀ᵐ x ∂lam, 0 < f₀ x) (hf₁_pos : ∀ᵐ x ∂lam, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    {P : ℝ} (hP : 0 < P) :
    Real.exp 0 * P < Real.exp (chi2UpperConst lam f₀ f₁) * P := by
  rw [Real.exp_zero]
  exact mul_lt_mul_of_pos_right (one_lt_exp_chi2UpperConst hf₀_meas hf₁_meas hf₀_nn hf₁_nn
    hf₀_pos hf₁_pos hf₀_lint hf₁_lint hlr_int hne) hP

/-- For everywhere strictly positive distinct densities `f₀, f₁`, the cumulative likelihood-ratio
product `subMartingaleSeq` satisfies `exp 0 * M_m^(ν)(ω) < exp C * M_m^(ν)(ω)` at every path `ω`,
reversing `\label{eq:sub_mart}`. -/
theorem exp_zero_mul_subMartingaleSeq_lt {𝒳 : Type*} [MeasurableSpace 𝒳]
    {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀_pos_all : ∀ x, 0 < f₀ x) (hf₁_pos_all : ∀ x, 0 < f₁ x)
    (hf₀_lint : ∫⁻ x, ENNReal.ofReal (f₀ x) ∂lam = 1)
    (hf₁_lint : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂lam = 1)
    (hlr_int : Integrable (lr f₀ f₁) (postStepMeasure lam f₁))
    (hne : ¬ (f₀ =ᵐ[lam] f₁))
    (ν m : ℕ) (ω : ℕ → 𝒳) :
    Real.exp 0 * subMartingaleSeq f₀ f₁ ν m ω <
      Real.exp (chi2UpperConst lam f₀ f₁) * subMartingaleSeq f₀ f₁ ν m ω := by
  have hM_pos : 0 < subMartingaleSeq f₀ f₁ ν m ω := by
    rw [subMartingaleSeq_apply]
    exact Finset.prod_pos fun i _ ↦ div_pos (hf₁_pos_all (ω i)) (hf₀_pos_all (ω i))
  exact exp_zero_mul_lt_exp_chi2UpperConst_mul hf₀_meas hf₁_meas
    (fun x ↦ (hf₀_pos_all x).le) (fun x ↦ (hf₁_pos_all x).le)
    (ae_of_all _ hf₀_pos_all) (ae_of_all _ hf₁_pos_all)
    hf₀_lint hf₁_lint hlr_int hne hM_pos

/-- Explicit value `C = log(11 / 8)` on the ternary witness `(fin3WindowPreDensity,
fin3WindowPostDensity)`. -/
theorem chi2UpperConst_fin3Window_eq :
    chi2UpperConst Measure.count fin3WindowPreDensity fin3WindowPostDensity =
      Real.log (11 / 8) := by
  rw [chi2UpperConst_eq_log_integral,
    integral_postStepMeasure (fun i ↦ (fin3WindowPostDensity_pos i).le)
      measurable_fin3WindowPostDensity,
    integral_count, Fin.sum_univ_three]
  congr 1
  simp only [smul_eq_mul]
  norm_num

/-- Concrete instantiation of the `\label{eq:sub_mart}` inequality reversal on the ternary witness
`(fin3WindowPreDensity, fin3WindowPostDensity)` at every path `ω`. -/
theorem exp_zero_mul_lt_exp_chi2UpperConst_mul_fin3Window (ν m : ℕ) (ω : ℕ → Fin 3) :
    Real.exp 0 * subMartingaleSeq fin3WindowPreDensity fin3WindowPostDensity ν m ω <
      Real.exp (chi2UpperConst Measure.count fin3WindowPreDensity fin3WindowPostDensity) *
        subMartingaleSeq fin3WindowPreDensity fin3WindowPostDensity ν m ω :=
  exp_zero_mul_subMartingaleSeq_lt measurable_fin3WindowPreDensity measurable_fin3WindowPostDensity
    fin3WindowPreDensity_pos fin3WindowPostDensity_pos
    lintegral_fin3WindowPreDensity lintegral_fin3WindowPostDensity
    integrable_lr_fin3Window fin3WindowDensities_not_ae_eq ν m ω

/-- Whenever `C < c` and `(d_star : ℝ) < (d_bar : ℝ)`, `-exp(-d_star * (c - C)) <
-exp(-d_bar * (c - C))`, showing that substituting `d_bar > d_star` into `-exp(-d_star * (c - C))`
moves the expression in the opposite direction from `\label{eq:lem_4_proof_1}`. -/
theorem neg_exp_neg_mul_lt_of_lt {C c : ℝ} {d_star d_bar : ℕ}
    (hc : C < c) (hd : d_star < d_bar) :
    -Real.exp (-(d_star : ℝ) * (c - C)) < -Real.exp (-(d_bar : ℝ) * (c - C)) := by
  have hdiff : 0 < c - C := sub_pos.mpr hc
  have hd_real : (d_star : ℝ) < (d_bar : ℝ) := Nat.cast_lt.mpr hd
  have hexp_arg : -(d_bar : ℝ) * (c - C) < -(d_star : ℝ) * (c - C) := by nlinarith
  exact neg_lt_neg (Real.exp_lt_exp.mpr hexp_arg)

/-- Specialization of `neg_exp_neg_mul_lt_of_lt` to the optimal latency `optLatency` on any
model when `chi2UpperConst lam f₀ f₁ < c` and `optLatency lam f₀ f₁ T δ_F δ_D < d_bar`. -/
theorem neg_exp_neg_optLatency_lt_of_lt {𝒳 : Type*} [MeasurableSpace 𝒳]
    {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ} {T d_bar : ℕ} {δ_F δ_D c : ℝ}
    (hc : chi2UpperConst lam f₀ f₁ < c)
    (hd : optLatency lam f₀ f₁ T δ_F δ_D < d_bar) :
    -Real.exp (-(optLatency lam f₀ f₁ T δ_F δ_D : ℝ) * (c - chi2UpperConst lam f₀ f₁)) <
      -Real.exp (-(d_bar : ℝ) * (c - chi2UpperConst lam f₀ f₁)) :=
  neg_exp_neg_mul_lt_of_lt hc hd

/-- Repaired lower bound on `-exp(-d* * (c - C))`: for `1 ≤ T`, `0 ≤ δ_F`, and `C < c`,
`1 ≤ optLatency` yields `-exp(-1 * (c - C)) ≤ -exp(-d* * (c - C))`. -/
theorem neg_exp_neg_one_le_neg_exp_neg_optLatency {𝒳 : Type*} [MeasurableSpace 𝒳]
    {lam : Measure 𝒳} {f₀ f₁ : 𝒳 → ℝ} {T : ℕ} {δ_F δ_D c : ℝ}
    (hT : 1 ≤ T) (hδF : 0 ≤ δ_F) (hc : chi2UpperConst lam f₀ f₁ < c) :
    -Real.exp (-1 * (c - chi2UpperConst lam f₀ f₁)) ≤
      -Real.exp (-(optLatency lam f₀ f₁ T δ_F δ_D : ℝ) * (c - chi2UpperConst lam f₀ f₁)) := by
  have hd1 : (1 : ℝ) ≤ (optLatency lam f₀ f₁ T δ_F δ_D : ℝ) :=
    Nat.one_le_cast.mpr (one_le_optLatency hT hδF)
  have hdiff : 0 < c - chi2UpperConst lam f₀ f₁ := sub_pos.mpr hc
  have hexp_arg : -(optLatency lam f₀ f₁ T δ_F δ_D : ℝ) * (c - chi2UpperConst lam f₀ f₁) ≤
      -1 * (c - chi2UpperConst lam f₀ f₁) := by nlinarith
  exact neg_le_neg (Real.exp_le_exp.mpr hexp_arg)

/-- On the ternary witness `(fin3WindowPreDensity, fin3WindowPostDensity)` with `T = 2`,
`δ_F = 5 / 8`, and `δ_D = 1 / 2`, the optimal causal latency equals `1`. -/
theorem optLatency_fin3Window_eq_one :
    optLatency Measure.count fin3WindowPreDensity fin3WindowPostDensity 2 (5 / 8) (1 / 2) = 1 := by
  have hge : 1 ≤ optLatency Measure.count fin3WindowPreDensity fin3WindowPostDensity
      2 (5 / 8) (1 / 2) :=
    one_le_optLatency (by norm_num) (by norm_num)
  have hle : optLatency Measure.count fin3WindowPreDensity fin3WindowPostDensity
      2 (5 / 8) (1 / 2) ≤ 1 := by
    refine optLatency_le_of_isQCDFeasible ⟨le_rfl, fin3WindowStoppingTime,
      isStoppingTime_fin3WindowStoppingTime, ?_, ?_⟩
    · have hsub : {ω : ℕ → Fin 3 | fin3WindowStoppingTime ω ≤ (2 : WithTop ℕ)} ⊆
          {ω : ℕ → Fin 3 | fin3WindowStoppingTime ω ≤ (4 : WithTop ℕ)} := by
        intro ω hω
        rw [Set.mem_ofPred_eq] at hω ⊢
        exact le_trans hω (by norm_num)
      have hprob := isProbabilityMeasure_preChangeMeasure lintegral_fin3WindowPreDensity
      exact (measureReal_mono hsub).trans fin3WindowStoppingTime_false_alarm_le
    · intro ν hν
      have hν1 : ν = 1 := by
        simp only [Nat.reduceSubDiff, Finset.mem_Icc] at hν
        omega
      subst hν1
      have hsub : {ω : ℕ → Fin 3 | ((1 + 1 : ℕ) : WithTop ℕ) ≤ fin3WindowStoppingTime ω} ⊆
          {ω : ℕ → Fin 3 | ω 1 ∈ ({1, 2} : Finset (Fin 3))} := by
        intro ω hω
        rw [Set.mem_ofPred_eq] at hω ⊢
        by_cases h1 : ω 1 = 0
        · rw [fin3WindowStoppingTime_apply, ite_eq_left h1] at hω
          exact absurd hω (by norm_num)
        · simp [(fin3_ne_zero_iff (ω 1)).mp h1]
      have hprob := isProbabilityMeasure_postChangeMeasure
        lintegral_fin3WindowPreDensity lintegral_fin3WindowPostDensity 1
      have hmem :
          (postChangeMeasure Measure.count fin3WindowPreDensity fin3WindowPostDensity 1).real
            {ω : ℕ → Fin 3 | ω 1 ∈ ({1, 2} : Finset (Fin 3))} = 1 / 2 := by
        rw [postChangeMeasure_count_real_obs_mem (fun i ↦ (fin3WindowPostDensity_pos i).le)
          lintegral_fin3WindowPreDensity lintegral_fin3WindowPostDensity le_rfl
          ({1, 2} : Finset (Fin 3)), Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
        norm_num
      exact (measureReal_mono hsub).trans hmem.le
  exact le_antisymm hle hge

/-- Concrete instantiation of the `\label{eq:lem_4_proof_1}` exponent-term inequality reversal on
the ternary witness `(fin3WindowPreDensity, fin3WindowPostDensity)` with `d* = 1 < 2 = d_bar`
and `c = 1 > C = log(11 / 8)`. -/
theorem neg_exp_neg_optLatency_lt_fin3Window :
    -Real.exp (-(optLatency Measure.count fin3WindowPreDensity fin3WindowPostDensity
        2 (5 / 8) (1 / 2) : ℝ) *
        (1 - chi2UpperConst Measure.count fin3WindowPreDensity fin3WindowPostDensity)) <
      -Real.exp (-(2 : ℝ) *
        (1 - chi2UpperConst Measure.count fin3WindowPreDensity fin3WindowPostDensity)) := by
  have hc : chi2UpperConst Measure.count fin3WindowPreDensity fin3WindowPostDensity < 1 := by
    rw [chi2UpperConst_fin3Window_eq]
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 8)
    linarith
  have hd : optLatency Measure.count fin3WindowPreDensity fin3WindowPostDensity
      2 (5 / 8) (1 / 2) < 2 := by
    rw [optLatency_fin3Window_eq_one]
    norm_num
  exact neg_exp_neg_optLatency_lt_of_lt hc hd

end Erratum3InequalityReversals

end Papers.arxiv_2408_05817
