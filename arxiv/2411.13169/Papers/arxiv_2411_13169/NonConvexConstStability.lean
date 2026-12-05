module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Li Shen, Zerui Tao, Yan Sun,
   Guodong Zheng, Dacheng Tao, "A Unified Analysis for Finite Weight Averaging",
   arXiv:2411.13169 (v1), https://arxiv.org/abs/2411.13169. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13169.UniformSampling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ConditionalProbability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Non-Convex Stability Analysis: Conditioning, Tail Expansion, and Constant Stepsizes

Conditioning inequality, trajectory tail-average bounds, expected no-hit discrepancy recurrence,
and constant-stepsize uniform stability and generalization bounds for Finite Weight Averaging on
smooth non-convex losses (`arXiv:2411.13169v1`, Section 3.2), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2411.13169».abs_expectation_sub_le_of_bounded_lipschitz`,
  `Papers.«arxiv-2411.13169».abs_expectation_sub_le_cond`,
  `Papers.«arxiv-2411.13169».unifIdxMeasure_real_agree_pos`: hitting-time decomposition and strict
  positivity of the conditioning event for `n ≥ 2`.
* `Papers.«arxiv-2411.13169».norm_sgdIterate_sub_le_exp_const_of_same_tail`,
  `Papers.«arxiv-2411.13169».norm_sgdIterate_sub_le_exp_decay_of_same_tail`,
  `Papers.«arxiv-2411.13169».not_norm_sgdIterate_sub_le_exp_without_same_tail`: exponential
  tail-average bounds under identical tail samples and `[0, 1]`-bounded counterexample.
* `Papers.«arxiv-2411.13169».noHitSet`, `Papers.«arxiv-2411.13169».noHitDiff`,
  `Papers.«arxiv-2411.13169».noHitDiff_succ_le`,
  `Papers.«arxiv-2411.13169».setIntegral_fwaIterate_abs_diff_le`: prefix-avoidance event,
  expected iterate-discrepancy recurrence, and restricted FWA loss-difference reduction.
* `Papers.«arxiv-2411.13169».fwa_integral_abs_sub_nonconvex_const`,
  `Papers.«arxiv-2411.13169».fwa_uniformStability_nonconvex_const`,
  `Papers.«arxiv-2411.13169».fwa_uniformStability_nonconvex_const_paperBound`,
  `Papers.«arxiv-2411.13169».fwa_genError_nonconvex_const`: constant-stepsize stability and
  generalization-in-expectation bounds (valid without `[0, 1]`-boundedness).

## Source correspondence

Corresponds to `non-convex.tex` (`:3-36, 101-103`,
Eq. `\label{nonconvex-basic}`, Lemma `\label{Lemma_noncon}`,
Theorem `\label{thm:stability-non-with}`, Eq. `\label{result-5.3}`) and
`appendix.tex` (`:95-218`, `\label{proof-noncon-basic}`,
`\label{proof-Lemma_noncon}`, `\label{proof-thm-non-with}`).

## Formalization notes

In `non-convex.tex:9-23` (Lemma `\label{Lemma_noncon}`) and `appendix.tex:116-138`, stepwise
`(1 + α_t β)`-expansiveness is applied across `T - k + 1, ..., T` without requiring identical tail
samples; sampling the differing example at step `T - 1` violates both bounds (`e^{1/2} < 2`,
`not_norm_sgdIterate_sub_le_exp_without_same_tail`). Requiring identical tail samples repairs the
lemma, while Theorem `\label{thm:stability-non-with}` holds unconditionally via `noHitDiff_succ_le`
with rate `2 c L² e^{cβ} / n`, implying `O(T^{cβ / (cβ + k)} / n)` without `[0, 1]`-boundedness.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_13169

/-! ### 1. Bounded-Lipschitz Conditioning Inequality -/

section NonconvexBasic

private lemma abs_sub_le_one_of_mem_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) : |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

variable {E Z : Type*} [NormedAddCommGroup E]

/-- For a `[0, 1]`-valued `L`-Lipschitz loss `w ↦ F w z` and observables `wbar, wbar'` whose
prefix counterparts `wbar_t0, wbar'_t0` agree whenever `ω` avoids `i₀` before step `t₀`, the
expected absolute loss difference under `unifIdxMeasure n T` is bounded by `t₀ / n` plus `L` times
the integral of `‖wbar ω - wbar' ω‖` over `{ω | ‖wbar_t0 ω - wbar'_t0 ω‖ = 0}`. -/
theorem abs_expectation_sub_le_of_bounded_lipschitz {n T : ℕ} [NeZero n] (t₀ : ℕ)
    (F : E → Z → ℝ) (z : Z) {L : ℝ} (hF_range : ∀ w : E, F w z ∈ Set.Icc (0 : ℝ) 1)
    (hF_lip : ∀ u v : E, |F u z - F v z| ≤ L * ‖u - v‖)
    (wbar wbar' wbar_t0 wbar'_t0 : (Fin T → Fin n) → E) (i₀ : Fin n)
    (h_agree : ∀ ω : Fin T → Fin n,
      (∀ s : Fin T, (s : ℕ) < t₀ → ω s ≠ i₀) → ‖wbar_t0 ω - wbar'_t0 ω‖ = 0) :
    ∫ ω : Fin T → Fin n, |F (wbar ω) z - F (wbar' ω) z| ∂(unifIdxMeasure n T) ≤ (t₀ : ℝ) / (n : ℝ) +
      L * ∫ ω in {ω : Fin T → Fin n | ‖wbar_t0 ω - wbar'_t0 ω‖ = 0},
        ‖wbar ω - wbar' ω‖ ∂(unifIdxMeasure n T) := by
  let μ : Measure (Fin T → Fin n) := unifIdxMeasure n T
  have : IsProbabilityMeasure μ := isProbabilityMeasure_unifIdxMeasure n T
  let E_ξ : Set (Fin T → Fin n) := {ω | ‖wbar_t0 ω - wbar'_t0 ω‖ = 0}
  let Hit : Set (Fin T → Fin n) := {ω | ∃ s : Fin T, (s : ℕ) < t₀ ∧ ω s = i₀}
  have hsplit := (integral_add_compl (f := fun ω ↦ |F (wbar ω) z - F (wbar' ω) z|) (μ := μ)
    (s := E_ξ) MeasurableSet.of_discrete Integrable.of_finite).symm
  have hpart1 : ∫ ω in E_ξ, |F (wbar ω) z - F (wbar' ω) z| ∂μ ≤
      L * ∫ ω in E_ξ, ‖wbar ω - wbar' ω‖ ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ hF_lip _ _
  have hsub : E_ξᶜ ⊆ Hit := fun ω hω ↦ by
    by_contra hno; exact hω (h_agree ω fun s hs heq ↦ hno ⟨s, hs, heq⟩)
  have hpart2 : ∫ ω in E_ξᶜ, |F (wbar ω) z - F (wbar' ω) z| ∂μ ≤ (t₀ : ℝ) / (n : ℝ) := by
    calc ∫ ω in E_ξᶜ, |F (wbar ω) z - F (wbar' ω) z| ∂μ
        ≤ ∫ _ω in E_ξᶜ, (1 : ℝ) ∂μ := integral_mono Integrable.of_finite Integrable.of_finite
          fun ω ↦ abs_sub_le_one_of_mem_Icc (hF_range _) (hF_range _)
      _ = μ.real E_ξᶜ := by simp [Measure.real_def]
      _ ≤ μ.real Hit := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (t₀ : ℝ) / (n : ℝ) := unifIdxMeasure_prob_hit_le i₀ t₀
  rw [hsplit]; linarith

/-- When `{ω | ‖wbar_t0 ω - wbar'_t0 ω‖ = 0}` has positive probability under `unifIdxMeasure n T`
and `0 ≤ L`, the expected absolute loss difference of a `[0, 1]`-valued `L`-Lipschitz loss `F · z`
is at most `t₀ / n` plus `L` times the conditional expectation of `‖wbar ω - wbar' ω‖` given
`{ω | ‖wbar_t0 ω - wbar'_t0 ω‖ = 0}`. -/
theorem abs_expectation_sub_le_cond {n T : ℕ} [NeZero n] (t₀ : ℕ) (F : E → Z → ℝ) (z : Z)
    {L : ℝ} (hL : 0 ≤ L) (hF_range : ∀ w : E, F w z ∈ Set.Icc (0 : ℝ) 1)
    (hF_lip : ∀ u v : E, |F u z - F v z| ≤ L * ‖u - v‖)
    (wbar wbar' wbar_t0 wbar'_t0 : (Fin T → Fin n) → E) (i₀ : Fin n)
    (h_agree : ∀ ω : Fin T → Fin n,
      (∀ s : Fin T, (s : ℕ) < t₀ → ω s ≠ i₀) → ‖wbar_t0 ω - wbar'_t0 ω‖ = 0)
    (hpos : 0 < (unifIdxMeasure n T).real {ω : Fin T → Fin n | ‖wbar_t0 ω - wbar'_t0 ω‖ = 0}) :
    ∫ ω : Fin T → Fin n, |F (wbar ω) z - F (wbar' ω) z| ∂(unifIdxMeasure n T) ≤ (t₀ : ℝ) / (n : ℝ) +
      L * ∫ ω, ‖wbar ω - wbar' ω‖
        ∂((unifIdxMeasure n T)[|{ω : Fin T → Fin n | ‖wbar_t0 ω - wbar'_t0 ω‖ = 0}]) := by
  let μ : Measure (Fin T → Fin n) := unifIdxMeasure n T
  have : IsProbabilityMeasure μ := isProbabilityMeasure_unifIdxMeasure n T
  let E_ξ : Set (Fin T → Fin n) := {ω | ‖wbar_t0 ω - wbar'_t0 ω‖ = 0}
  have hbase := abs_expectation_sub_le_of_bounded_lipschitz t₀ F z hF_range hF_lip
    wbar wbar' wbar_t0 wbar'_t0 i₀ h_agree
  have hpos' : (μ E_ξ).toReal ≠ 0 := by simpa [μ, E_ξ, Measure.real_def] using hpos.ne'
  have hset_le : ∫ ω in E_ξ, ‖wbar ω - wbar' ω‖ ∂μ ≤ ∫ ω, ‖wbar ω - wbar' ω‖ ∂(μ[|E_ξ]) := by
    rw [show ∫ ω in E_ξ, ‖wbar ω - wbar' ω‖ ∂μ = μ.real E_ξ * ∫ ω, ‖wbar ω - wbar' ω‖ ∂(μ[|E_ξ]) by
      rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        Measure.real_def, ← mul_assoc, mul_inv_cancel₀ hpos', one_mul]]
    exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ norm_nonneg _) measureReal_le_one
  linarith [mul_le_mul_of_nonneg_left hset_le hL]

/-- Whenever `1 < n` and `wbar_t0, wbar'_t0` agree on every sample path avoiding `i₀` before step
`t₀`, the agreement event `{ω | ‖wbar_t0 ω - wbar'_t0 ω‖ = 0}` has strictly positive probability
under `unifIdxMeasure n T`. -/
theorem unifIdxMeasure_real_agree_pos {n T : ℕ} (hn : 1 < n) (t₀ : ℕ)
    (wbar_t0 wbar'_t0 : (Fin T → Fin n) → E) (i₀ : Fin n)
    (h_agree : ∀ ω : Fin T → Fin n,
      (∀ s : Fin T, (s : ℕ) < t₀ → ω s ≠ i₀) → ‖wbar_t0 ω - wbar'_t0 ω‖ = 0) :
    0 < (unifIdxMeasure n T).real {ω : Fin T → Fin n | ‖wbar_t0 ω - wbar'_t0 ω‖ = 0} := by
  have : NeZero n := ⟨by omega⟩
  have : IsProbabilityMeasure (unifIdxMeasure n T) := isProbabilityMeasure_unifIdxMeasure n T
  let j : Fin n := if (i₀ : ℕ) = 0 then ⟨1, hn⟩ else ⟨0, by omega⟩
  have hj : j ≠ i₀ := by
    dsimp [j]; split_ifs with h <;> intro heq <;> simp [Fin.ext_iff] at heq <;> omega
  have hmono : (unifIdxMeasure n T).real {fun _ : Fin T ↦ j} ≤
      (unifIdxMeasure n T).real {ω : Fin T → Fin n | ‖wbar_t0 ω - wbar'_t0 ω‖ = 0} :=
    measureReal_mono (Set.singleton_subset_iff.mpr (h_agree _ fun _ _ ↦ hj)) (measure_ne_top _ _)
  have hsing : 0 < (unifIdxMeasure n T).real {fun _ : Fin T ↦ j} := by
    rw [measureReal_def, unifIdxMeasure_singleton, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  exact hsing.trans_le hmono

end NonconvexBasic

/-! ### 2. Tail-Average Expansion Bounds and Counterexample -/

section LemmaNoncon

private lemma hasLipschitzGrad_real_of_hasDerivAt {β : ℝ} {f g : ℝ → ℝ}
    (hβ : 0 ≤ β) (hderiv : ∀ w, HasDerivAt f (g w) w)
    (hlip : ∀ u v, |g u - g v| ≤ β * |u - v|) : TauCeti.HasLipschitzGrad β f g := by
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hβ, fun w ↦ ?_, fun u v ↦ ?_⟩
  · have hclm : ContinuousLinearMap.toSpanSingleton ℝ (g w) = innerSL ℝ (g w) := by
      ext; simp [mul_comm]
    rw [← hclm]; exact (hderiv w).hasFDerivAt
  · simpa [Real.norm_eq_abs] using hlip u v

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sgdIterate_sub_le_prod {n : ℕ} {β : ℝ} (F : E → Z → ℝ) (gradF : E → Z → E)
    (hF_smooth : ∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z))
    (S S' : Fin n → Z) (α : ℕ → ℝ) (hα : ∀ t, 0 ≤ α t) (w₀ : E) (idx : ℕ → Fin n)
    {a b : ℕ} (hab : a ≤ b) (hsame : ∀ s ∈ Finset.Ico a b, S (idx s) = S' (idx s))
    {M : ℝ} (hM : 1 ≤ M) (hstep : ∀ s ∈ Finset.Ico a b, 1 + α (s + 1) * β ≤ M) :
    ‖sgdIterate gradF S α w₀ idx b - sgdIterate gradF S' α w₀ idx b‖ ≤
      M ^ (b - a) * ‖sgdIterate gradF S α w₀ idx a - sgdIterate gradF S' α w₀ idx a‖ := by
  have haux : ∀ d : ℕ, a + d ≤ b →
      ‖sgdIterate gradF S α w₀ idx (a + d) - sgdIterate gradF S' α w₀ idx (a + d)‖ ≤
        M ^ d * ‖sgdIterate gradF S α w₀ idx a - sgdIterate gradF S' α w₀ idx a‖ := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have hmem : a + d ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hexp : ‖sgdIterate gradF S α w₀ idx (a + d + 1) -
          sgdIterate gradF S' α w₀ idx (a + d + 1)‖ ≤
            (1 + α (a + d + 1) * β) *
              ‖sgdIterate gradF S α w₀ idx (a + d) - sgdIterate gradF S' α w₀ idx (a + d)‖ := by
        rw [sgdIterate_succ, sgdIterate_succ, ← hsame (a + d) hmem]
        simpa only [sgdStep_apply] using
          norm_sgdStep_sub_le_of_smooth (hF_smooth (S (idx (a + d)))) (hα (a + d + 1)) _ _
      rw [← Nat.add_assoc, pow_succ', mul_assoc]
      exact hexp.trans (mul_le_mul (hstep (a + d) hmem) (ih (by omega))
        (norm_nonneg _) (by positivity))
  simpa [Nat.add_sub_cancel' hab] using haux (b - a) (by omega)

private lemma norm_sgdIterate_sub_le_exp_of_same_tail_aux {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (F : E → Z → ℝ) (gradF : E → Z → E)
    (hF_smooth : ∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z))
    (S S' : Fin n → Z) (α : ℕ → ℝ) (hα : ∀ t, 0 ≤ α t) (w₀ : E) (idx : ℕ → Fin n)
    {T k : ℕ} (hk : 0 < k) (hkT : k ≤ T)
    (hsame : ∀ s ∈ Finset.Ico (T - k + 1) T, S (idx s) = S' (idx s))
    {γ : ℝ} (hγ : 0 ≤ γ) (hstep : ∀ s ∈ Finset.Ico (T - k + 1) T, α (s + 1) ≤ γ) :
    let w := sgdIterate gradF S α w₀ idx
    let w' := sgdIterate gradF S' α w₀ idx
    ‖w T - w' T‖ ≤ Real.exp (γ * β * (k : ℝ)) *
      ((k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (T - k + 1) T, ‖w i - w' i‖) := by
  intro w w'; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let M : ℝ := 1 + γ * β
  have hM : 1 ≤ M := by dsimp [M]; linarith [mul_nonneg hγ hβ]
  have hterm : ∀ i ∈ Finset.Icc (T - k + 1) T,
      ‖w T - w' T‖ ≤ Real.exp (γ * β * (k : ℝ)) * ‖w i - w' i‖ := fun i hi ↦ by
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    have hsub {s : ℕ} (hs : s ∈ Finset.Ico i T) : s ∈ Finset.Ico (T - k + 1) T :=
      Finset.mem_Ico.mpr ⟨le_trans hi1 (Finset.mem_Ico.mp hs).1, (Finset.mem_Ico.mp hs).2⟩
    have hprod := norm_sgdIterate_sub_le_prod F gradF hF_smooth S S' α hα w₀ idx hi2
      (fun s hs ↦ hsame s (hsub hs)) hM
      (fun s hs ↦ by dsimp [M]; linarith [mul_le_mul_of_nonneg_right (hstep s (hsub hs)) hβ])
    have hexp : M ^ (T - i) ≤ Real.exp (γ * β * (k : ℝ)) := by
      have h1 : M ≤ Real.exp (γ * β) := by simpa [M, add_comm] using Real.add_one_le_exp (γ * β)
      calc M ^ (T - i) ≤ M ^ k := pow_le_pow_right₀ hM (by omega)
        _ ≤ (Real.exp (γ * β)) ^ k := pow_le_pow_left₀ (by linarith) h1 k
        _ = Real.exp (γ * β * (k : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    exact hprod.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
  have hsum : (k : ℝ) * ‖w T - w' T‖ ≤
      Real.exp (γ * β * (k : ℝ)) * ∑ i ∈ Finset.Icc (T - k + 1) T, ‖w i - w' i‖ := by
    calc (k : ℝ) * ‖w T - w' T‖ = ∑ _i ∈ Finset.Icc (T - k + 1) T, ‖w T - w' T‖ := by
          rw [Finset.sum_const, Nat.card_Icc, show T + 1 - (T - k + 1) = k by omega, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.Icc (T - k + 1) T, Real.exp (γ * β * (k : ℝ)) * ‖w i - w' i‖ :=
          Finset.sum_le_sum hterm
      _ = Real.exp (γ * β * (k : ℝ)) * ∑ i ∈ Finset.Icc (T - k + 1) T, ‖w i - w' i‖ :=
          (Finset.mul_sum ..).symm
  calc ‖w T - w' T‖ = (k : ℝ)⁻¹ * ((k : ℝ) * ‖w T - w' T‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
    _ ≤ (k : ℝ)⁻¹ * (Real.exp (γ * β * (k : ℝ)) * ∑ i ∈ Finset.Icc (T - k + 1) T, ‖w i - w' i‖) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Real.exp (γ * β * (k : ℝ)) *
          ((k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (T - k + 1) T, ‖w i - w' i‖) := by ring

/-- Under `β`-smoothness (`0 ≤ β`) and constant stepsize `α _ = c / T` (`0 ≤ c`), if two SGD
trajectories on `S, S'` evaluate identical samples `S (idx s) = S' (idx s)` on the tail window
`s ∈ Finset.Ico (T - k + 1) T` (`0 < k ≤ T`), then
`‖w T - w' T‖ ≤ exp (c * β * k / T) * (k⁻¹ * ∑ i ∈ Finset.Icc (T - k + 1) T, ‖w i - w' i‖)`. -/
theorem norm_sgdIterate_sub_le_exp_const_of_same_tail {n : ℕ} {β c : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (F : E → Z → ℝ) (gradF : E → Z → E)
    (hF_smooth : ∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z))
    (S S' : Fin n → Z) (w₀ : E) (idx : ℕ → Fin n) {T k : ℕ} (hk : 0 < k) (hkT : k ≤ T)
    (hsame : ∀ s ∈ Finset.Ico (T - k + 1) T, S (idx s) = S' (idx s)) :
    let α : ℕ → ℝ := fun _ ↦ c / (T : ℝ)
    let w := sgdIterate gradF S α w₀ idx
    let w' := sgdIterate gradF S' α w₀ idx
    ‖w T - w' T‖ ≤ Real.exp (c * β * (k : ℝ) / (T : ℝ)) *
      ((k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (T - k + 1) T, ‖w i - w' i‖) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le hk hkT)
  simpa [show c / (T : ℝ) * β * (k : ℝ) = c * β * (k : ℝ) / (T : ℝ) by ring] using
    norm_sgdIterate_sub_le_exp_of_same_tail_aux hβ F gradF hF_smooth S S'
      (fun _ ↦ c / (T : ℝ)) (fun _ ↦ div_nonneg hc hT_pos.le) w₀ idx hk hkT hsame
      (div_nonneg hc hT_pos.le) (fun _ _ ↦ le_rfl)

/-- Under `β`-smoothness (`0 ≤ β`) and decaying stepsizes `α t = c / t` (`0 ≤ c`), if two SGD
trajectories on `S, S'` evaluate identical samples `S (idx s) = S' (idx s)` on the tail window
`s ∈ Finset.Ico (T - k + 1) T` (`0 < k < T`), then
`‖w T - w' T‖ ≤ exp (c * β * k / (T - k)) *
  (k⁻¹ * ∑ i ∈ Finset.Icc (T - k + 1) T, ‖w i - w' i‖)`. -/
theorem norm_sgdIterate_sub_le_exp_decay_of_same_tail {n : ℕ} {β c : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (F : E → Z → ℝ) (gradF : E → Z → E)
    (hF_smooth : ∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z))
    (S S' : Fin n → Z) (w₀ : E) (idx : ℕ → Fin n) {T k : ℕ} (hk : 0 < k) (hkT : k < T)
    (hsame : ∀ s ∈ Finset.Ico (T - k + 1) T, S (idx s) = S' (idx s)) :
    let α : ℕ → ℝ := fun t ↦ c / (t : ℝ)
    let w := sgdIterate gradF S α w₀ idx
    let w' := sgdIterate gradF S' α w₀ idx
    ‖w T - w' T‖ ≤ Real.exp (c * β * (k : ℝ) / ((T : ℝ) - (k : ℝ))) *
      ((k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (T - k + 1) T, ‖w i - w' i‖) := by
  have hTmk_pos : (0 : ℝ) < (T : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkT)
  have h := norm_sgdIterate_sub_le_exp_of_same_tail_aux hβ F gradF hF_smooth S S'
    (fun t ↦ c / (t : ℝ)) (fun t ↦ div_nonneg hc (Nat.cast_nonneg t)) w₀ idx hk hkT.le hsame
    (div_nonneg hc hTmk_pos.le) (fun s hs ↦ by
      have hs1 : T - k + 1 ≤ s := (Finset.mem_Ico.mp hs).1
      have hcast : ((T - k : ℕ) : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_sub hkT.le] at hcast
      exact div_le_div_of_nonneg_left hc hTmk_pos hcast)
  simpa [show c / ((T : ℝ) - (k : ℝ)) * β * (k : ℝ) =
      c * β * (k : ℝ) / ((T : ℝ) - (k : ℝ)) by ring] using h

/-- Without the identical-tail-sample condition on `Finset.Ico (T - k + 1) T`, there exist
datasets `S, S' : Fin 2 → Fin 2` differing in at most one coordinate and a `[0, 1]`-valued,
`(1 / 2)`-smooth, `(1 / 2)`-Lipschitz, non-convex loss `F : ℝ → Fin 2 → ℝ` for which both the
constant-stepsize (`α _ = 2 / T`) and decaying-stepsize (`α t = 2 / t`) exponential tail-average
bounds with `c = 2` and `β = 1 / 2` fail. -/
theorem not_norm_sgdIterate_sub_le_exp_without_same_tail :
    ∃ (F : ℝ → Fin 2 → ℝ) (gradF : ℝ → Fin 2 → ℝ) (S S' : Fin 2 → Fin 2),
      DifferInAtMostOne S S' ∧ (∀ w z, F w z ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ z, TauCeti.HasLipschitzGrad (1 / 2 : ℝ) (fun w ↦ F w z) (fun w ↦ gradF w z)) ∧
      (∀ z u v, |F u z - F v z| ≤ (1 / 2 : ℝ) * ‖u - v‖) ∧
      (∃ z, ¬ ConvexOn ℝ Set.univ (fun w ↦ F w z)) ∧
      (∃ (T k : ℕ) (idx : ℕ → Fin 2), 1 ≤ k ∧ k < T ∧
        let α : ℕ → ℝ := fun _ ↦ (2 : ℝ) / (T : ℝ)
        let w := sgdIterate gradF S α 0 idx
        let w' := sgdIterate gradF S' α 0 idx
        Real.exp ((2 : ℝ) * (1 / 2 : ℝ) * (k : ℝ) / (T : ℝ)) *
          ((k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (T - k + 1) T, ‖w i - w' i‖) < ‖w T - w' T‖) ∧
      (∃ (T k : ℕ) (idx : ℕ → Fin 2), 1 ≤ k ∧ k < T ∧
        let α : ℕ → ℝ := fun t ↦ (2 : ℝ) / (t : ℝ)
        let w := sgdIterate gradF S α 0 idx
        let w' := sgdIterate gradF S' α 0 idx
        Real.exp ((2 : ℝ) * (1 / 2 : ℝ) * (k : ℝ) / ((T : ℝ) - (k : ℝ))) *
          ((k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (T - k + 1) T, ‖w i - w' i‖) < ‖w T - w' T‖) := by
  let F : ℝ → Fin 2 → ℝ := fun w z ↦ 1 / 2 + (1 / 2) * (z : ℝ) * Real.sin w
  let gradF : ℝ → Fin 2 → ℝ := fun w z ↦ (1 / 2) * (z : ℝ) * Real.cos w
  let S : Fin 2 → Fin 2 := ![0, 0]
  let S' : Fin 2 → Fin 2 := ![0, 1]
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have htraj : ∀ (T : ℕ) (α : ℕ → ℝ), 3 ≤ T → α T = (2 : ℝ) / (T : ℝ) →
      let idx : ℕ → Fin 2 := fun t ↦ if t = T - 1 then (1 : Fin 2) else 0
      let w := sgdIterate gradF S α 0 idx
      let w' := sgdIterate gradF S' α 0 idx
      Real.exp (1 / 2 : ℝ) *
        ((2 : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (T - 2 + 1) T, ‖w i - w' i‖) < ‖w T - w' T‖ := by
    intro T α hT hαT idx w w'
    have hw_zero : ∀ t, w t = 0 := fun t ↦ by
      induction t with
      | zero => simp [w, sgdIterate_zero]
      | succ t ih =>
        have h0 : S (idx t) = 0 := by dsimp [idx]; split_ifs <;> rfl
        rw [show w (t + 1) = w t - α (t + 1) • gradF (w t) (S (idx t)) from
          sgdIterate_succ .., ih, h0]; simp [gradF]
    have hw'_zero : ∀ t ≤ T - 1, w' t = 0 := fun t ht ↦ by
      induction t with
      | zero => simp [w', sgdIterate_zero]
      | succ t ih =>
        have hne : t ≠ T - 1 := by omega
        rw [show w' (t + 1) = w' t - α (t + 1) • gradF (w' t) (S' (idx t)) from
          sgdIterate_succ .., ih (by omega), show S' (idx t) = 0 by simp [idx, hne, S']]
        simp [gradF]
    have hw'T : w' T = -(1 / (T : ℝ)) := by
      have hstep := sgdIterate_succ gradF S' α 0 idx (T - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ T)] at hstep
      dsimp [w'] at hw'_zero ⊢
      rw [hstep, hw'_zero (T - 1) (le_refl _),
        show S' (idx (T - 1)) = 1 by simp [idx, S'], hαT]
      simp [gradF, Real.cos_zero]; ring
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hIcc : Finset.Icc (T - 2 + 1) T = {T - 1, T} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    have hsum : ∑ i ∈ Finset.Icc (T - 2 + 1) T, ‖w i - w' i‖ = 1 / (T : ℝ) := by
      rw [hIcc, Finset.sum_pair (by omega), hw_zero (T - 1), hw_zero T,
        hw'_zero (T - 1) (le_refl _), hw'T]; simp
    rw [hsum, hw_zero T, hw'T]
    simp only [zero_sub, norm_neg, Real.norm_eq_abs, abs_div, abs_one, abs_of_pos hT_pos]
    have h1 := mul_lt_mul_of_pos_right hexp_half (by positivity : 0 < (2 : ℝ)⁻¹ * (1 / (T : ℝ)))
    linarith [show (2 : ℝ) * ((2 : ℝ)⁻¹ * (1 / (T : ℝ))) = 1 / (T : ℝ) by ring]
  refine ⟨F, gradF, S, S', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact differInAtMostOne_iff.mpr (Or.inl ⟨1, fun j hj ↦ by fin_cases j <;> simp_all [S, S']⟩)
  · intro w z
    rcases Fin.exists_fin_two.mp ⟨z, rfl⟩ with rfl | rfl <;>
      · dsimp [F]; constructor <;> linarith [Real.neg_one_le_sin w, Real.sin_le_one w]
  · intro z
    refine hasLipschitzGrad_real_of_hasDerivAt (by norm_num)
      (fun w ↦ by simpa [F, gradF] using
        ((Real.hasDerivAt_sin w).const_mul ((1 / 2 : ℝ) * (z : ℝ))).const_add (1 / 2 : ℝ))
      fun u v ↦ ?_
    have hz : |(z : ℝ)| ≤ 1 := by fin_cases z <;> norm_num
    have hcos : |Real.cos u - Real.cos v| ≤ |u - v| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul u v
    rw [show gradF u z - gradF v z = (1 / 2) * ((z : ℝ) * (Real.cos u - Real.cos v)) by
      dsimp [gradF]; ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul hz hcos (abs_nonneg _) zero_le_one)
      (by norm_num)
  · intro z u v
    have hz : |(z : ℝ)| ≤ 1 := by fin_cases z <;> norm_num
    have hsin : |Real.sin u - Real.sin v| ≤ |u - v| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul u v
    rw [show F u z - F v z = (1 / 2) * ((z : ℝ) * (Real.sin u - Real.sin v)) by
      dsimp [F]; ring, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul hz hsin (abs_nonneg _) zero_le_one)
      (by norm_num)
  · refine ⟨1, fun hconv ↦ ?_⟩
    have hmid := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ Real.pi)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • Real.pi = Real.pi / 2 by ring] at hmid
    simp [F, Real.sin_zero, Real.sin_pi, Real.sin_pi_div_two] at hmid; norm_num at hmid
  · refine ⟨4, 2, fun t ↦ if t = 4 - 1 then (1 : Fin 2) else 0, by omega, by omega, ?_⟩
    convert htraj 4 (fun _ ↦ (2 : ℝ) / (4 : ℝ)) (by omega) rfl using 3; norm_num
  · refine ⟨6, 2, fun t ↦ if t = 6 - 1 then (1 : Fin 2) else 0, by omega, by omega, ?_⟩
    convert htraj 6 (fun t ↦ (2 : ℝ) / (t : ℝ)) (by omega) (by norm_num) using 3; norm_num

end LemmaNoncon

/-! ### 3. Shared Prefix-Avoidance Expected Discrepancy Recurrence -/

section NoHitRecurrence

/-- Event that a finite sample-index sequence `ω : Fin t → Fin n` avoids coordinate `i₀` during
the first `t₀` steps. -/
def noHitSet (t₀ t : ℕ) {n : ℕ} (i₀ : Fin n) : Set (Fin t → Fin n) :=
  {ω | ∀ s : Fin t, (s : ℕ) < t₀ → ω s ≠ i₀}

theorem noHitSet_def (t₀ t : ℕ) {n : ℕ} (i₀ : Fin n) :
    noHitSet t₀ t i₀ = {ω | ∀ s : Fin t, (s : ℕ) < t₀ → ω s ≠ i₀} := by rfl

@[simp] theorem mem_noHitSet_iff {t₀ t : ℕ} {n : ℕ} {i₀ : Fin n} {ω : Fin t → Fin n} :
    ω ∈ noHitSet t₀ t i₀ ↔ ∀ s : Fin t, (s : ℕ) < t₀ → ω s ≠ i₀ := by
  rw [noHitSet_def]; rfl

private lemma mem_noHitSet_snoc_iff {t₀ t : ℕ} {n : ℕ} (ht : t₀ ≤ t) (i₀ : Fin n)
    (ω' : Fin t → Fin n) (j : Fin n) :
    Fin.snoc ω' j ∈ noHitSet t₀ (t + 1) i₀ ↔ ω' ∈ noHitSet t₀ t i₀ := by
  simp only [mem_noHitSet_iff]
  refine ⟨fun h s hs ↦ by simpa [Fin.snoc_castSucc] using h (Fin.castSucc s) hs, fun h s hs ↦ ?_⟩
  have hlt : (s : ℕ) < t := lt_of_lt_of_le hs ht
  rw [show s = Fin.castSucc ⟨s, hlt⟩ from rfl, Fin.snoc_castSucc]; exact h ⟨s, hlt⟩ hs

/-- At threshold `t₀ = 0`, `noHitSet 0 t i₀` equals `Set.univ`. -/
@[simp] theorem noHitSet_zero {n : ℕ} (t : ℕ) (i₀ : Fin n) :
    noHitSet 0 t i₀ = Set.univ := by ext ω; simp

variable {E Z : Type*} [NormedAddCommGroup E]

/-- Restricted integral over `noHitSet t₀ t i₀` of the norm difference between step-`t` SGD
iterates on datasets `S` and `S'` under `unifIdxMeasure n t`. -/
def noHitDiff [SMul ℝ E] {n : ℕ} [NeZero n] (gradF : E → Z → E) (S S' : Fin n → Z) (α : ℕ → ℝ)
    (w₀ : E) (i₀ : Fin n) (t₀ t : ℕ) : ℝ :=
  ∫ ω in noHitSet t₀ t i₀,
    ‖sgdIterate gradF S α w₀ (extendIdx ω) t -
      sgdIterate gradF S' α w₀ (extendIdx ω) t‖ ∂(unifIdxMeasure n t)

theorem noHitDiff_def [SMul ℝ E] {n : ℕ} [NeZero n] (gradF : E → Z → E) (S S' : Fin n → Z)
    (α : ℕ → ℝ) (w₀ : E) (i₀ : Fin n) (t₀ t : ℕ) :
    noHitDiff gradF S S' α w₀ i₀ t₀ t = ∫ ω in noHitSet t₀ t i₀,
      ‖sgdIterate gradF S α w₀ (extendIdx ω) t -
        sgdIterate gradF S' α w₀ (extendIdx ω) t‖ ∂(unifIdxMeasure n t) := by rfl

/-- Non-negativity of `noHitDiff`. -/
theorem noHitDiff_nonneg [SMul ℝ E] {n : ℕ} [NeZero n] (gradF : E → Z → E) (S S' : Fin n → Z)
    (α : ℕ → ℝ) (w₀ : E) (i₀ : Fin n) (t₀ t : ℕ) :
    0 ≤ noHitDiff gradF S S' α w₀ i₀ t₀ t := by
  rw [noHitDiff_def]; exact setIntegral_nonneg MeasurableSet.of_discrete fun _ _ ↦ norm_nonneg _

private lemma setIntegral_noHit_sgdIterate_eq_zero [SMul ℝ E] {n : ℕ} [NeZero n]
    (gradF : E → Z → E) {S S' : Fin n → Z} (α : ℕ → ℝ) (w₀ : E)
    {i₀ : Fin n} (hdiff : ∀ j, j ≠ i₀ → S j = S' j) {t₀ i T : ℕ} (hi : i ≤ t₀) (hiT : i ≤ T) :
    ∫ ω in noHitSet t₀ T i₀,
        ‖sgdIterate gradF S α w₀ (extendIdx ω) i -
          sgdIterate gradF S' α w₀ (extendIdx ω) i‖ ∂(unifIdxMeasure n T) = 0 := by
  rw [← integral_indicator MeasurableSet.of_discrete]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ noHitSet t₀ T i₀
  · rw [Set.indicator_of_mem hω, sgdIterate_eq_of_no_hit gradF α w₀ (extendIdx ω) hdiff i
      (fun s hs ↦ by
        rw [extendIdx_apply_lt _ (lt_of_lt_of_le hs hiT)]
        exact (mem_noHitSet_iff.mp hω) ⟨s, lt_of_lt_of_le hs hiT⟩ (lt_of_lt_of_le hs hi)),
      sub_self, norm_zero]; rfl
  · simp [hω]

/-- On `noHitSet t₀ T i₀` with `i ≤ t₀ ≤ T`, two SGD trajectories on datasets agreeing outside
`i₀` coincide at step `i`, so the restricted integral of their norm difference vanishes. -/
theorem setIntegral_noHit_sgdIterate_eq_of_lt [SMul ℝ E] {n : ℕ} [NeZero n]
    (gradF : E → Z → E) {S S' : Fin n → Z} (α : ℕ → ℝ) (w₀ : E)
    {i₀ : Fin n} (hdiff : ∀ j, j ≠ i₀ → S j = S' j) {t₀ i T : ℕ} (hi : i ≤ t₀) (hT : t₀ ≤ T) :
    ∫ ω in noHitSet t₀ T i₀,
        ‖sgdIterate gradF S α w₀ (extendIdx ω) i -
          sgdIterate gradF S' α w₀ (extendIdx ω) i‖ ∂(unifIdxMeasure n T) = 0 :=
  setIntegral_noHit_sgdIterate_eq_zero gradF α w₀ hdiff hi (le_trans hi hT)

/-- When `t ≤ t₀` and `S, S'` agree outside `i₀`, `noHitDiff gradF S S' α w₀ i₀ t₀ t = 0`. -/
theorem noHitDiff_eq_zero_of_le [SMul ℝ E] {n : ℕ} [NeZero n] (gradF : E → Z → E)
    {S S' : Fin n → Z} (α : ℕ → ℝ) (w₀ : E) {i₀ : Fin n} (hdiff : ∀ j, j ≠ i₀ → S j = S' j)
    {t₀ t : ℕ} (ht : t ≤ t₀) : noHitDiff gradF S S' α w₀ i₀ t₀ t = 0 := by
  rw [noHitDiff_def]; exact setIntegral_noHit_sgdIterate_eq_zero gradF α w₀ hdiff ht (le_refl t)

/-- Horizon-projection identity: for `t₀ ≤ i ≤ T`, integrating the step-`i` iterate discrepancy
over `noHitSet t₀ T i₀` against `unifIdxMeasure n T` equals `noHitDiff` at step `i`. -/
theorem setIntegral_noHit_sgdIterate_eq_of_ge [SMul ℝ E] {n : ℕ} [NeZero n]
    (gradF : E → Z → E) (S S' : Fin n → Z) (α : ℕ → ℝ) (w₀ : E)
    (i₀ : Fin n) {t₀ i T : ℕ} (hi : t₀ ≤ i) (hiT : i ≤ T) :
    ∫ ω in noHitSet t₀ T i₀,
        ‖sgdIterate gradF S α w₀ (extendIdx ω) i -
          sgdIterate gradF S' α w₀ (extendIdx ω) i‖ ∂(unifIdxMeasure n T) =
      noHitDiff gradF S S' α w₀ i₀ t₀ i := by
  rw [noHitDiff_def, ← integral_indicator MeasurableSet.of_discrete,
    ← integral_indicator MeasurableSet.of_discrete]
  refine integral_unifIdxMeasure_lift (fun m ω ↦ (noHitSet t₀ m i₀).indicator (fun ω' ↦
      ‖sgdIterate gradF S α w₀ (extendIdx ω') i -
        sgdIterate gradF S' α w₀ (extendIdx ω') i‖) ω) (fun m hm ω' j ↦ ?_) T hiT
  have hm0 : t₀ ≤ m := le_trans hi hm
  by_cases hω' : ω' ∈ noHitSet t₀ m i₀
  · rw [Set.indicator_of_mem hω',
      Set.indicator_of_mem ((mem_noHitSet_snoc_iff hm0 i₀ ω' j).mpr hω'),
      sgdIterate_congr_idx gradF S α w₀ (fun s hs ↦ extendIdx_snoc_lt ω' j (lt_of_lt_of_le hs hm)),
      sgdIterate_congr_idx gradF S' α w₀ (fun s hs ↦ extendIdx_snoc_lt ω' j (lt_of_lt_of_le hs hm))]
  · rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem
      (by rwa [mem_noHitSet_snoc_iff hm0 i₀ ω' j])]

/-- One-step recurrence for `noHitDiff` when `t₀ ≤ t`: under `L`-Lipschitz continuity and
`β`-smoothness, `noHitDiff ... (t + 1) ≤ (1 + α (t + 1) * β) * noHitDiff ... t +
2 * L * α (t + 1) / n`. -/
theorem noHitDiff_succ_le [InnerProductSpace ℝ E] {n : ℕ} [NeZero n] {L β : ℝ} (hL : 0 ≤ L)
    (F : E → Z → ℝ) (gradF : E → Z → E)
    (hF_lip : ∀ z u v, |F u z - F v z| ≤ L * ‖u - v‖)
    (hF_smooth : ∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z))
    {S S' : Fin n → Z} {i₀ : Fin n} (hdiff : ∀ j, j ≠ i₀ → S j = S' j)
    (α : ℕ → ℝ) (w₀ : E) {t₀ t : ℕ} (hα : 0 ≤ α (t + 1)) (ht : t₀ ≤ t) :
    noHitDiff gradF S S' α w₀ i₀ t₀ (t + 1) ≤
      (1 + α (t + 1) * β) * noHitDiff gradF S S' α w₀ i₀ t₀ t + 2 * L * α (t + 1) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hβ : 0 ≤ β := (hF_smooth (S i₀)).nonneg
  have hgrad_le : ∀ w z, ‖gradF w z‖ ≤ L := fun w z ↦
    norm_grad_le_of_lipschitz (g := fun u ↦ gradF u z) hL (hF_lip z) ((hF_smooth z).hasFDerivAt w)
  have : IsProbabilityMeasure (unifIdxMeasure n t) := isProbabilityMeasure_unifIdxMeasure n t
  let f : (Fin (t + 1) → Fin n) → ℝ := (noHitSet t₀ (t + 1) i₀).indicator fun ω ↦
    ‖sgdIterate gradF S α w₀ (extendIdx ω) (t + 1) -
      sgdIterate gradF S' α w₀ (extendIdx ω) (t + 1)‖
  rw [noHitDiff_def, ← integral_indicator MeasurableSet.of_discrete]
  change ∫ ω, f ω ∂(unifIdxMeasure n (t + 1)) ≤ _; rw [integral_unifIdxMeasure_snoc]
  have hind (j : Fin n) : (fun ω' : Fin t → Fin n ↦ f (Fin.snoc ω' j)) =
      (noHitSet t₀ t i₀).indicator (fun ω' ↦
        ‖sgdIterate gradF S α w₀ (extendIdx (Fin.snoc ω' j)) (t + 1) -
          sgdIterate gradF S' α w₀ (extendIdx (Fin.snoc ω' j)) (t + 1)‖) := by
    ext ω'; dsimp [f]; by_cases hω' : ω' ∈ noHitSet t₀ t i₀
    · rw [Set.indicator_of_mem hω',
        Set.indicator_of_mem ((mem_noHitSet_snoc_iff ht i₀ ω' j).mpr hω')]
    · rw [Set.indicator_of_notMem hω',
        Set.indicator_of_notMem (by rwa [mem_noHitSet_snoc_iff ht i₀ ω' j])]
  have h_same (j : Fin n) (hj : j ≠ i₀) :
      ∫ ω' : Fin t → Fin n, f (Fin.snoc ω' j) ∂(unifIdxMeasure n t) ≤
        (1 + α (t + 1) * β) * noHitDiff gradF S S' α w₀ i₀ t₀ t := by
    rw [hind j, noHitDiff_def, ← integral_indicator MeasurableSet.of_discrete, ← integral_const_mul]
    refine integral_mono Integrable.of_finite Integrable.of_finite fun ω' ↦ ?_
    by_cases hω' : ω' ∈ noHitSet t₀ t i₀
    · rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω', sgdIterate_succ, sgdIterate_succ,
        extendIdx_snoc_last, ← hdiff j hj,
        sgdIterate_congr_idx gradF S α w₀ (fun s hs ↦ extendIdx_snoc_lt ω' j hs),
        sgdIterate_congr_idx gradF S' α w₀ (fun s hs ↦ extendIdx_snoc_lt ω' j hs)]
      simpa only [sgdStep_apply] using norm_sgdStep_sub_le_of_smooth (hF_smooth (S j)) hα _ _
    · simp [hω']
  have h_hit : ∫ ω' : Fin t → Fin n, f (Fin.snoc ω' i₀) ∂(unifIdxMeasure n t) ≤
      (1 + α (t + 1) * β) * noHitDiff gradF S S' α w₀ i₀ t₀ t + 2 * L * α (t + 1) := by
    rw [hind i₀]
    have hpt : ∀ ω' : Fin t → Fin n,
        (noHitSet t₀ t i₀).indicator (fun ω' ↦
          ‖sgdIterate gradF S α w₀ (extendIdx (Fin.snoc ω' i₀)) (t + 1) -
            sgdIterate gradF S' α w₀ (extendIdx (Fin.snoc ω' i₀)) (t + 1)‖) ω' ≤
          (1 + α (t + 1) * β) * (noHitSet t₀ t i₀).indicator (fun ω' ↦
            ‖sgdIterate gradF S α w₀ (extendIdx ω') t -
              sgdIterate gradF S' α w₀ (extendIdx ω') t‖) ω' + 2 * L * α (t + 1) := fun ω' ↦ by
      by_cases hω' : ω' ∈ noHitSet t₀ t i₀
      · rw [Set.indicator_of_mem hω', Set.indicator_of_mem hω', sgdIterate_succ, sgdIterate_succ,
          extendIdx_snoc_last,
          sgdIterate_congr_idx gradF S α w₀ (fun s hs ↦ extendIdx_snoc_lt ω' i₀ hs),
          sgdIterate_congr_idx gradF S' α w₀ (fun s hs ↦ extendIdx_snoc_lt ω' i₀ hs)]
        set u := sgdIterate gradF S α w₀ (extendIdx ω') t
        set v := sgdIterate gradF S' α w₀ (extendIdx ω') t
        rw [show (u - α (t + 1) • gradF u (S i₀)) - (v - α (t + 1) • gradF v (S' i₀)) =
            (u - v) - α (t + 1) • (gradF u (S i₀) - gradF v (S' i₀)) by rw [smul_sub]; abel]
        have hsmul : ‖α (t + 1) • (gradF u (S i₀) - gradF v (S' i₀))‖ ≤
            α (t + 1) * (‖gradF u (S i₀)‖ + ‖gradF v (S' i₀)‖) := by
          rw [norm_smul, Real.norm_of_nonneg hα]
          exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hα
        have htri : ‖(u - v) - α (t + 1) • (gradF u (S i₀) - gradF v (S' i₀))‖ ≤
            ‖u - v‖ + α (t + 1) * (‖gradF u (S i₀)‖ + ‖gradF v (S' i₀)‖) :=
          (norm_sub_le (u - v) _).trans (by gcongr)
        have h2 := mul_le_mul_of_nonneg_left
          (add_le_add (hgrad_le u (S i₀)) (hgrad_le v (S' i₀))) hα
        have h3 : ‖u - v‖ ≤ (1 + α (t + 1) * β) * ‖u - v‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (by linarith [mul_nonneg hα hβ])
        linarith
      · rw [Set.indicator_of_notMem hω', Set.indicator_of_notMem hω']; positivity
    refine (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq ?_
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const]
    simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      integral_indicator MeasurableSet.of_discrete, ← noHitDiff_def]; ring
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin n ↦ ∫ ω' : Fin t → Fin n, f (Fin.snoc ω' j) ∂(unifIdxMeasure n t))
    (Finset.mem_univ i₀)
  have herase : ∑ j ∈ Finset.univ.erase i₀,
      ∫ ω' : Fin t → Fin n, f (Fin.snoc ω' j) ∂(unifIdxMeasure n t) ≤
        ((n : ℝ) - 1) * ((1 + α (t + 1) * β) * noHitDiff gradF S S' α w₀ i₀ t₀ t) := by
    refine (Finset.sum_le_sum fun j hj ↦ h_same j (Finset.mem_erase.mp hj).1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_fin, Nat.cast_sub (NeZero.pos n), Nat.cast_one]
  have hsum_le : ∑ j : Fin n, ∫ ω' : Fin t → Fin n, f (Fin.snoc ω' j) ∂(unifIdxMeasure n t) ≤
      (n : ℝ) * ((1 + α (t + 1) * β) * noHitDiff gradF S S' α w₀ i₀ t₀ t) + 2 * L * α (t + 1) := by
    linarith
  calc (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ ω' : Fin t → Fin n, f (Fin.snoc ω' j) ∂(unifIdxMeasure n t)
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ((1 + α (t + 1) * β) * noHitDiff gradF S S' α w₀ i₀ t₀ t) +
          2 * L * α (t + 1)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (1 + α (t + 1) * β) * noHitDiff gradF S S' α w₀ i₀ t₀ t + 2 * L * α (t + 1) / (n : ℝ) := by
        field_simp

/-- Upper bound `L * B` on the restricted integral over `E₀` of the absolute loss difference
between two FWA iterates with unit weights on `Finset.Icc 1 k` (`1 ≤ k`), given a uniform bound `B`
on the restricted integrals of the constituent iterate norm differences. -/
theorem setIntegral_fwaIterate_abs_diff_le [NormedSpace ℝ E] {n T k : ℕ} [NeZero n] (hk : 1 ≤ k)
    {ρ : ℕ → ℝ} (hρ : ∀ j ∈ Finset.Icc 1 k, ρ j = 1) (F : E → Z → ℝ) (z : Z) {L : ℝ} (hL : 0 ≤ L)
    (hF_lip : ∀ u v : E, |F u z - F v z| ≤ L * ‖u - v‖)
    (w w' : (Fin T → Fin n) → ℕ → E) (E₀ : Set (Fin T → Fin n)) {B : ℝ}
    (hB : ∀ j ∈ Finset.Icc 1 k,
      ∫ ω in E₀, ‖w ω (T - k + j) - w' ω (T - k + j)‖ ∂(unifIdxMeasure n T) ≤ B) :
    ∫ ω in E₀, |F (fwaIterate (w ω) ρ T k) z - F (fwaIterate (w' ω) ρ T k) z|
        ∂(unifIdxMeasure n T) ≤ L * B := by
  have : IsProbabilityMeasure (unifIdxMeasure n T) := isProbabilityMeasure_unifIdxMeasure n T
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp_rw [show ∀ u : ℕ → E, fwaIterate u ρ T k = fwaIterate u (fun _ ↦ (1 : ℝ)) T k from
    fun u ↦ fwaIterate_congr_rho u hρ]
  have hint_norm : ∫ ω in E₀, ‖fwaIterate (w ω) (fun _ ↦ (1 : ℝ)) T k -
      fwaIterate (w' ω) (fun _ ↦ (1 : ℝ)) T k‖ ∂(unifIdxMeasure n T) ≤ B := by
    calc ∫ ω in E₀, ‖fwaIterate (w ω) (fun _ ↦ (1 : ℝ)) T k -
            fwaIterate (w' ω) (fun _ ↦ (1 : ℝ)) T k‖ ∂(unifIdxMeasure n T)
        ≤ ∫ ω in E₀, (k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 k, ‖w ω (T - k + j) - w' ω (T - k + j)‖
            ∂(unifIdxMeasure n T) :=
          integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ by
            rw [fwaIterate_def, fwaIterate_def]
            simp only [one_smul, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
              abs_inv, abs_of_pos hk_pos]
            exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hk_pos.le)
      _ = (k : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 k,
            ∫ ω in E₀, ‖w ω (T - k + j) - w' ω (T - k + j)‖ ∂(unifIdxMeasure n T) := by
          rw [integral_const_mul, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      _ ≤ (k : ℝ)⁻¹ * ∑ _j ∈ Finset.Icc 1 k, B := by gcongr with j hj; exact hB j hj
      _ = B := by
          rw [Finset.sum_const, show (Finset.Icc 1 k).card = k by rw [Nat.card_Icc]; omega,
            nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk_pos.ne', one_mul]
  calc ∫ ω in E₀, |F (fwaIterate (w ω) (fun _ ↦ (1 : ℝ)) T k) z -
          F (fwaIterate (w' ω) (fun _ ↦ (1 : ℝ)) T k) z| ∂(unifIdxMeasure n T)
      ≤ L * ∫ ω in E₀, ‖fwaIterate (w ω) (fun _ ↦ (1 : ℝ)) T k -
          fwaIterate (w' ω) (fun _ ↦ (1 : ℝ)) T k‖ ∂(unifIdxMeasure n T) := by
        rw [← integral_const_mul]
        exact integral_mono Integrable.of_finite Integrable.of_finite (fun ω ↦ hF_lip _ _)
    _ ≤ L * B := mul_le_mul_of_nonneg_left hint_norm hL

end NoHitRecurrence

/-! ### 4. Constant-Stepsize Uniform Stability and Generalization Bounds -/

section ConstStability

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expected absolute loss difference bound `2 * c * L ^ 2 * exp (c * β) / n` for FWA with unit
weights on `Finset.Icc 1 k` (`1 ≤ k ≤ T`) and stepsizes `0 ≤ α t ≤ c / T` on `L`-Lipschitz,
`β`-smooth losses over datasets differing in at most one coordinate. -/
theorem fwa_integral_abs_sub_nonconvex_const {T k n : ℕ} [NeZero n] (hk : 1 ≤ k) (hkT : k ≤ T)
    {ρ : ℕ → ℝ} (hρ : ∀ j ∈ Finset.Icc 1 k, ρ j = 1) {L β : ℝ} (c : ℝ) (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (hc : 0 ≤ c) (F : E → Z → ℝ) (gradF : E → Z → E) (w₀ : E)
    (hF_lip : ∀ z u v, |F u z - F v z| ≤ L * ‖u - v‖)
    (hF_smooth : ∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z))
    (α : ℕ → ℝ) (hα : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t ∧ α t ≤ c / (T : ℝ))
    {S S' : Fin n → Z} (hdiff : DifferInAtMostOne S S') (z : Z) :
    ∫ ω : Fin T → Fin n, |F (fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k) z -
        F (fwaIterate (sgdIterate gradF S' α w₀ (extendIdx ω)) ρ T k) z| ∂(unifIdxMeasure n T) ≤
      2 * c * L ^ 2 * Real.exp (c * β) / (n : ℝ) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (le_trans hk hkT)
  rcases differInAtMostOne_iff.mp hdiff with ⟨i₀, hi₀⟩ | rfl
  · let Δ := noHitDiff gradF S S' α w₀ i₀ 0
    let M : ℝ := 1 + c * β / (T : ℝ)
    let A : ℝ := 2 * c * L / ((n : ℝ) * (T : ℝ))
    have hM : 1 ≤ M := by dsimp [M]; linarith [div_nonneg (mul_nonneg hc hβ) hT_pos.le]
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hΔ_bound : ∀ t ≤ T, Δ t ≤ (t : ℝ) * A * M ^ t := fun t ht ↦ by
      induction t with
      | zero => simp [Δ, noHitDiff_eq_zero_of_le gradF α w₀ hi₀ (le_refl 0)]
      | succ t ih =>
        have ht1 : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, ht⟩
        have hstep := noHitDiff_succ_le hL F gradF hF_lip hF_smooth hi₀ α w₀
          (hα (t + 1) ht1).1 (Nat.zero_le t)
        have h1 : 1 + α (t + 1) * β ≤ M := by
          have := mul_le_mul_of_nonneg_right (hα (t + 1) ht1).2 hβ
          dsimp [M]; rw [div_mul_eq_mul_div] at this; linarith
        have h2 : 2 * L * α (t + 1) / (n : ℝ) ≤ A :=
          (by gcongr; exact (hα (t + 1) ht1).2 : _ ≤ 2 * L * (c / (T : ℝ)) / (n : ℝ)).trans_eq
            (by dsimp [A]; ring)
        have hnn : 0 ≤ Δ t := noHitDiff_nonneg gradF S S' α w₀ i₀ 0 t
        calc Δ (t + 1) ≤ M * Δ t + A :=
              hstep.trans (add_le_add (mul_le_mul_of_nonneg_right h1 hnn) h2)
          _ ≤ M * ((t : ℝ) * A * M ^ t) + A * M ^ (t + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith))
                (le_mul_of_one_le_right hA (one_le_pow₀ hM))
          _ = ((t + 1 : ℕ) : ℝ) * A * M ^ (t + 1) := by push_cast; rw [pow_succ']; ring
    have hexp : M ^ T ≤ Real.exp (c * β) := by
      calc M ^ T ≤ (Real.exp (c * β / (T : ℝ))) ^ T := pow_le_pow_left₀ (by positivity)
            (by simpa [M, add_comm] using Real.add_one_le_exp (c * β / (T : ℝ))) T
        _ = Real.exp (c * β) := by rw [← Real.exp_nat_mul]; congr 1; field_simp
    have hΔ_le : ∀ t ≤ T, Δ t ≤ 2 * c * L * Real.exp (c * β) / (n : ℝ) := fun t ht ↦ by
      calc Δ t ≤ (t : ℝ) * A * M ^ t := hΔ_bound t ht
        _ ≤ (T : ℝ) * A * Real.exp (c * β) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hA)
              ((pow_le_pow_right₀ hM ht).trans hexp) (by positivity) (by positivity)
        _ = 2 * c * L * Real.exp (c * β) / (n : ℝ) := by dsimp [A]; field_simp
    have h_fwa := setIntegral_fwaIterate_abs_diff_le
      (B := 2 * c * L * Real.exp (c * β) / (n : ℝ)) hk hρ F z hL (hF_lip z)
      (fun ω ↦ sgdIterate gradF S α w₀ (extendIdx ω))
      (fun ω ↦ sgdIterate gradF S' α w₀ (extendIdx ω)) Set.univ fun j hj ↦ by
      have hjle : j ≤ k := (Finset.mem_Icc.mp hj).2
      have heq := setIntegral_noHit_sgdIterate_eq_of_ge gradF S S' α w₀ i₀
        (Nat.zero_le _) (by omega : T - k + j ≤ T)
      rw [noHitSet_zero] at heq; rw [heq]; exact hΔ_le (T - k + j) (by omega)
    rw [Measure.restrict_univ] at h_fwa; exact h_fwa.trans_eq (by ring)
  · simp only [sub_self, abs_zero, integral_zero]; positivity

/-- Uniform stability `2 * c * L ^ 2 * exp (c * β) / n` of FWA with unit weights on
`Finset.Icc 1 k` (`1 ≤ k ≤ T`) and stepsizes `0 ≤ α t ≤ c / T` (`1 ≤ t ≤ T`) for `L`-Lipschitz,
`β`-smooth losses. -/
theorem fwa_uniformStability_nonconvex_const {T k n : ℕ} [NeZero n] (hk : 1 ≤ k) (hkT : k ≤ T)
    {ρ : ℕ → ℝ} (hρ : ∀ j ∈ Finset.Icc 1 k, ρ j = 1) {L β : ℝ} (c : ℝ) (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (hc : 0 ≤ c) (F : E → Z → ℝ) (gradF : E → Z → E) (w₀ : E)
    (hF_lip : ∀ z u v, |F u z - F v z| ≤ L * ‖u - v‖)
    (hF_smooth : ∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z))
    (α : ℕ → ℝ) (hα : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t ∧ α t ≤ c / (T : ℝ)) :
    IsUniformlyStable (fun S ω ↦ fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k)
      (unifIdxMeasure n T) F (2 * c * L ^ 2 * Real.exp (c * β) / (n : ℝ)) :=
  isUniformlyStable_unifIdx_of_integral_abs_sub_le fun _ _ hdiff z ↦
    fwa_integral_abs_sub_nonconvex_const hk hkT hρ c hL hβ hc F gradF w₀ hF_lip hF_smooth α hα
      hdiff z

/-- Uniform stability `C * T ^ (c * β / (c * β + k)) / n` (with `C = 2 * c * L ^ 2 * exp (c * β)`)
of FWA with unit weights on `Finset.Icc 1 k` (`1 ≤ k ≤ T`) and stepsizes `0 ≤ α t ≤ c / T`
(`1 ≤ t ≤ T`) for `L`-Lipschitz, `β`-smooth losses. -/
theorem fwa_uniformStability_nonconvex_const_paperBound {T k n : ℕ} [NeZero n]
    (hk : 1 ≤ k) (hkT : k ≤ T) {ρ : ℕ → ℝ} (hρ : ∀ j ∈ Finset.Icc 1 k, ρ j = 1)
    {L β : ℝ} (c : ℝ) (hL : 0 ≤ L) (hβ : 0 ≤ β) (hc : 0 ≤ c)
    (F : E → Z → ℝ) (gradF : E → Z → E) (w₀ : E)
    (hF_lip : ∀ z u v, |F u z - F v z| ≤ L * ‖u - v‖)
    (hF_smooth : ∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z))
    (α : ℕ → ℝ) (hα : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t ∧ α t ≤ c / (T : ℝ)) :
    let C : ℝ := 2 * c * L ^ 2 * Real.exp (c * β)
    IsUniformlyStable (fun S ω ↦ fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k)
      (unifIdxMeasure n T) F (C * (T : ℝ) ^ (c * β / (c * β + (k : ℝ))) / (n : ℝ)) := by
  intro C
  have hbase := fwa_uniformStability_nonconvex_const (n := n) hk hkT hρ c hL hβ hc F gradF w₀
    hF_lip hF_smooth α hα
  rw [isUniformlyStable_iff] at hbase ⊢; intro S S' hdiff z
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_trans hk hkT
  have hrpow : (1 : ℝ) ≤ (T : ℝ) ^ (c * β / (c * β + (k : ℝ))) :=
    Real.one_le_rpow hT1 (by positivity)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine (hbase S S' hdiff z).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  simpa [C] using mul_le_mul_of_nonneg_left hrpow hC

/-- Expected generalization error bound `2 * c * L ^ 2 * exp (c * β) / n` for FWA with unit weights
on `Finset.Icc 1 k` (`1 ≤ k ≤ T`) and stepsizes `0 ≤ α t ≤ c / T` (`1 ≤ t ≤ T`) on `L`-Lipschitz,
`β`-smooth losses over i.i.d. samples `S ~ Dⁿ` and uniform index draws `ω ~ unifIdxMeasure n T`. -/
theorem fwa_genError_nonconvex_const [MeasurableSpace Z] {T k n : ℕ} [NeZero n]
    (D : Measure Z) [IsProbabilityMeasure D] (hk : 1 ≤ k) (hkT : k ≤ T)
    {ρ : ℕ → ℝ} (hρ : ∀ j ∈ Finset.Icc 1 k, ρ j = 1) {L β : ℝ} (c : ℝ) (hL : 0 ≤ L) (hβ : 0 ≤ β)
    (hc : 0 ≤ c) (F : E → Z → ℝ) (gradF : E → Z → E) (w₀ : E)
    (hF_lip : ∀ z u v, |F u z - F v z| ≤ L * ‖u - v‖)
    (hF_smooth : ∀ z, TauCeti.HasLipschitzGrad β (fun w ↦ F w z) (fun w ↦ gradF w z))
    (α : ℕ → ℝ) (hα : ∀ t ∈ Finset.Icc 1 T, 0 ≤ α t ∧ α t ≤ c / (T : ℝ))
    (h_int : Integrable (fun p : ((Fin n → Z) × Z) × (Fin T → Fin n) ↦
        F (fwaIterate (sgdIterate gradF p.1.1 α w₀ (extendIdx p.2)) ρ T k) p.1.2)
      (((Measure.pi (fun _ : Fin n ↦ D)).prod D).prod (unifIdxMeasure n T)))
    (h_int_diag : ∀ i : Fin n, Integrable (fun p : (Fin n → Z) × (Fin T → Fin n) ↦
        F (fwaIterate (sgdIterate gradF p.1 α w₀ (extendIdx p.2)) ρ T k) (p.1 i))
      ((Measure.pi (fun _ : Fin n ↦ D)).prod (unifIdxMeasure n T))) :
    |∫ S : Fin n → Z, ∫ ω : Fin T → Fin n,
        genError D F S (fwaIterate (sgdIterate gradF S α w₀ (extendIdx ω)) ρ T k)
          ∂(unifIdxMeasure n T) ∂(Measure.pi (fun _ : Fin n ↦ D))| ≤
      2 * c * L ^ 2 * Real.exp (c * β) / (n : ℝ) :=
  generalization_in_expectation_unifIdx D _ F
    (fwa_uniformStability_nonconvex_const hk hkT hρ c hL hβ hc F gradF w₀ hF_lip hF_smooth α hα)
    h_int h_int_diag

end ConstStability

end Papers.arxiv_2411_13169
