/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Dylan Zhang, Hanning Zhang,
   Xingyuan Pan, Minrui Xu, Jipeng Zhang, Renjie Pi, Xiaoyu Wang, Tong Zhang, "ScaleBiO:
   Scalable Bilevel Optimization for LLM Data Reweighting", arXiv:2406.19976 (v1),
   https://arxiv.org/abs/2406.19976. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19976.Convergence
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation

/-!
# Theorem 1 Complexity Schedules and Random-Iterate Bounds

Elimination of initial primal-gap dependence, concrete complexity rates for the Theorem 1
power-law schedule `(K^{1/7}, K^{-4/7}, K^{-5/7})`, `O(K^{-2/7})` recovery under large training
batches `B ≥ K^{1/7}` (or `σ₂ = 0`), `O(K^{-2/7})` warm-start convergence under `(K^{1/7},
K^{-5/7}, K^{-5/7})`, unconditional `O(K^{-1/4})` cold-start convergence under `(K^{1/8}, K^{-5/8},
K^{-3/4})`, and uniform random-iterate formulations matching Theorem 1 of Pan et al.
(`arXiv:2406.19976v1`).

## Main declarations

* Initial gap elimination and schedule coefficients:
  `Papers.arxiv_2406_19976.ScaleBiOIterate.auxGap_w_integrable`,
  `Papers.arxiv_2406_19976.ScaleBiOIterate.integral_primalGap_le_auxGap`,
  `Papers.arxiv_2406_19976.scaleBiOInitObjConst`,
  `Papers.arxiv_2406_19976.scaleBiOInitGapConst`,
  `Papers.arxiv_2406_19976.scaleBiOVar₁Const`,
  `Papers.arxiv_2406_19976.scaleBiOVar₂Const`,
  `Papers.arxiv_2406_19976.bilevel_complexity_power_schedule_initBound`.
* Ergodic complexity rates:
  `Papers.arxiv_2406_19976.bilevel_complexity_theorem1_schedule`,
  `Papers.arxiv_2406_19976.bilevel_complexity_theorem1_baseSchedule`,
  `Papers.arxiv_2406_19976.bilevel_complexity_two_sevenths_of_batch`,
  `Papers.arxiv_2406_19976.bilevel_complexity_two_sevenths_warmStart`,
  `Papers.arxiv_2406_19976.bilevel_complexity_two_sevenths_warmStart_L2`,
  `Papers.arxiv_2406_19976.bilevel_complexity_one_fourth_coldStart`,
  `Papers.arxiv_2406_19976.bilevel_complexity_one_fourth_coldStart_base`.
* Uniform random-iterate bounds (`E[‖∇ℒ(λ̃)‖²]`):
  `Papers.arxiv_2406_19976.bilevel_complexity_random_iterate_eq`,
  `Papers.arxiv_2406_19976.bilevel_complexity_theorem1_random_iterate`,
  `Papers.arxiv_2406_19976.bilevel_complexity_two_sevenths_of_batch_random_iterate`,
  `Papers.arxiv_2406_19976.bilevel_complexity_two_sevenths_warmStart_random_iterate`,
  `Papers.arxiv_2406_19976.bilevel_complexity_one_fourth_coldStart_random_iterate`.

## Source correspondence

From `acl_latex.tex` (`arXiv:2406.19976v1`):

* Theorem `\label{thm:bilevel:complexity}` (`acl_latex.tex:380-390`) and Appendix D
  (`acl_latex.tex:1014-1045`).

## Formalization Notes

See `README.md#formalization-notes` for Theorem 1:
the `(K^{1/7}, K^{-4/7}, K^{-5/7})` schedule yields `O(σ₂² / (B K^{1/7}))` unless `B ≥ K^{1/7}`
or `σ₂ = 0` (`bilevel_complexity_two_sevenths_of_batch`), whereas `(K^{1/7}, K^{-5/7}, K^{-5/7})`
with `O(K^{-1/7})` warm start achieves `O(K^{-2/7})` (`bilevel_complexity_two_sevenths_warmStart`)
and `(K^{1/8}, K^{-5/8}, K^{-3/4})` achieves `O(K^{-1/4})` unconditionally
(`bilevel_complexity_one_fourth_coldStart`).
-/

noncomputable section

public section

namespace Papers.arxiv_2406_19976

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

section InitGapElimination

variable {H₁ H₂ Ω : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {L₁ L₂ : H₁ → H₂ → ℝ}
  {J B : ℕ} {Bu Bw : Fin J → Type*}
  [∀ j, NormedAddCommGroup (Bu j)] [∀ j, InnerProductSpace ℝ (Bu j)]
  [∀ j, NormedAddCommGroup (Bw j)] [∀ j, InnerProductSpace ℝ (Bw j)]

/-- Integrability of `auxGap L₂ (alg.lam k ω) (alg.w k ω)` at step `k`. -/
theorem ScaleBiOIterate.auxGap_w_integrable (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (k : ℕ) :
    Integrable (fun ω ↦ auxGap L₂ (alg.lam k ω) (alg.w k ω)) μ := by
  simpa only [prodEval_toLp] using
    integrable_comp_of_hasLipschitzGrad (hasLipschitzGrad_prodEval_auxGap h)
      (memLp_toLp_prod (alg.lam_memLp k) (alg.w_memLp k))

/-- Expectation upper bound on `primalGap` in terms of `auxGap` at iteration `k`:
`∫ primalGap L₁ L₂ alg.α (alg.lam k) (alg.w k) ≤ ℓ₁₀^2/(2*μ₂) + (ℓ₁₀^2/(2*μ₂))/alg.α +
(1 + alg.α) * ∫ auxGap L₂ (alg.lam k) (alg.w k)` when `2 * ℓ₁₁ / μ₂ < alg.α`. -/
theorem ScaleBiOIterate.integral_primalGap_le_auxGap
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    (hα : 2 * ℓ₁₁ / μ₂ < alg.α) (k : ℕ) :
    ∫ ω, primalGap L₁ L₂ alg.α (alg.lam k ω) (alg.w k ω) ∂μ ≤
      ℓ₁₀ ^ 2 / (2 * μ₂) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / alg.α +
        (1 + alg.α) * ∫ ω, auxGap L₂ (alg.lam k ω) (alg.w k ω) ∂μ := by
  have hi_l := alg.primalGap_integrable h hα k
  have hi_r : Integrable (fun ω ↦ ℓ₁₀ ^ 2 / (2 * μ₂) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / alg.α +
      (1 + alg.α) * auxGap L₂ (alg.lam k ω) (alg.w k ω)) μ :=
    (integrable_const _).add ((alg.auxGap_w_integrable h k).const_mul _)
  have hm := integral_mono hi_l hi_r fun ω ↦
    primalGap_le_auxGap_add h hα (alg.lam k ω) (alg.w k ω)
  rw [integral_add (integrable_const _) ((alg.auxGap_w_integrable h k).const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at hm
  exact hm

/-- Initialization objective-gap prefactor multiplying `K ^ (b - 1)` in power-law complexity
bounds. -/
def scaleBiOInitObjConst (J : ℕ) (ℓ₁₀ ℓ₂₁ μ₂ α₀ η₀ ηLam₀ Δ₀ : ℝ) : ℝ :=
  (4 / ηLam₀) * (Δ₀ + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) +
    (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
      (ℓ₁₀ ^ 2 / (2 * μ₂) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀)

/-- Defining formula for `scaleBiOInitObjConst`. -/
theorem scaleBiOInitObjConst_def (J : ℕ) (ℓ₁₀ ℓ₂₁ μ₂ α₀ η₀ ηLam₀ Δ₀ : ℝ) :
    scaleBiOInitObjConst J ℓ₁₀ ℓ₂₁ μ₂ α₀ η₀ ηLam₀ Δ₀ =
      (4 / ηLam₀) * (Δ₀ + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) +
        (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
          (ℓ₁₀ ^ 2 / (2 * μ₂) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) := by rfl

/-- Initialization inner-gap prefactor multiplying `K ^ (a + c - 1)` in power-law complexity
bounds. -/
def scaleBiOInitGapConst (J : ℕ) (ℓ₂₁ μ₂ α₀ η₀ Gu₀ Gw₀ : ℝ) : ℝ :=
  (16 * (J : ℝ) / η₀) * α₀ * ((ℓ₂₁ / μ₂) ^ 2 + 1) * Gu₀ +
    (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * (1 + α₀) * Gw₀

/-- Defining formula for `scaleBiOInitGapConst`. -/
theorem scaleBiOInitGapConst_def (J : ℕ) (ℓ₂₁ μ₂ α₀ η₀ Gu₀ Gw₀ : ℝ) :
    scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀ Gu₀ Gw₀ =
      (16 * (J : ℝ) / η₀) * α₀ * ((ℓ₂₁ / μ₂) ^ 2 + 1) * Gu₀ +
        (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * (1 + α₀) * Gw₀ := by rfl

/-- Nonnegativity of `scaleBiOInitGapConst`. -/
theorem scaleBiOInitGapConst_nonneg (J : ℕ) {ℓ₂₁ μ₂ α₀ η₀ Gu₀ Gw₀ : ℝ}
    (hα₀ : 0 ≤ α₀) (hη₀ : 0 ≤ η₀) (hGu₀ : 0 ≤ Gu₀) (hGw₀ : 0 ≤ Gw₀) :
    0 ≤ scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀ Gu₀ Gw₀ := by
  rw [scaleBiOInitGapConst_def]; positivity

/-- Validation gradient-variance prefactor multiplying `K ^ (c - a) * (σ₁ ^ 2 / B)`. -/
def scaleBiOVar₁Const (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ : ℝ) : ℝ :=
  (4 * ηLam₀ + 32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * η₀) *
    primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀

/-- Defining formula for `scaleBiOVar₁Const`. -/
theorem scaleBiOVar₁Const_def (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ : ℝ) :
    scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ =
      (4 * ηLam₀ + 32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * η₀) *
        primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ := by rfl

/-- Nonnegativity of `scaleBiOVar₁Const`. -/
theorem scaleBiOVar₁Const_nonneg {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α₀ η₀ ηLam₀ : ℝ} (hα₀ : 0 ≤ α₀) (hη₀ : 0 ≤ η₀) (hηLam₀ : 0 ≤ ηLam₀) :
    0 ≤ scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ := by
  rw [scaleBiOVar₁Const_def]
  exact mul_nonneg (by positivity) (primalGapSmoothConst_nonneg h hα₀)

/-- Training gradient-variance prefactor multiplying `K ^ (3 * c - a) * (σ₂ ^ 2 / B)`. -/
def scaleBiOVar₂Const (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ : ℝ) : ℝ :=
  16 * primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ * α₀ ^ 2 * ηLam₀ +
    (8 * α₀ ^ 3 * ((ℓ₂₁ / μ₂) ^ 2 + 1) * auxGapSmoothConst ℓ₂₁ μ₂ +
      32 * α₀ ^ 2 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
        primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀) * η₀

/-- Defining formula for `scaleBiOVar₂Const`. -/
theorem scaleBiOVar₂Const_def (ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ : ℝ) :
    scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ =
      16 * primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ * α₀ ^ 2 * ηLam₀ +
        (8 * α₀ ^ 3 * ((ℓ₂₁ / μ₂) ^ 2 + 1) * auxGapSmoothConst ℓ₂₁ μ₂ +
          32 * α₀ ^ 2 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
            primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀) * η₀ := by rfl

/-- Nonnegativity of `scaleBiOVar₂Const`. -/
theorem scaleBiOVar₂Const_nonneg {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {α₀ η₀ ηLam₀ : ℝ} (hα₀ : 0 ≤ α₀) (hη₀ : 0 ≤ η₀) (hηLam₀ : 0 ≤ ηLam₀) :
    0 ≤ scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ := by
  rw [scaleBiOVar₂Const_def]
  have hLF := primalGapSmoothConst_nonneg h hα₀
  have hLG := auxGapSmoothConst_nonneg h.hℓ₂₁ h.hμ₂.le
  positivity

/-- General power-law schedule bound after eliminating initial `primalGap` expectation in favor of
`auxGap L₂ (alg.lam 0) (alg.w 0)` and `ℓ₁₀ ^ 2 / (2 * μ₂)`. -/
theorem bilevel_complexity_power_schedule_initBound
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {a b c α₀ η₀ ηLam₀ : ℝ} (hc0 : 0 ≤ c) (hca : c ≤ a) (hab : a ≤ b)
    (hα₀_pos : 0 < α₀) (hα_gt : 2 * ℓ₁₁ / μ₂ < alg.α)
    (hη₀_pos : 0 < η₀)
    (hη₀_le : η₀ ≤ 1 / (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ + 1))
    (hηLam₀_pos : 0 < ηLam₀)
    (hηLam₀_le : ηLam₀ ≤ η₀ / (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4))
    {K : ℕ} (hK : 1 ≤ K)
    (hα_eq : alg.α = α₀ * (K : ℝ) ^ c) (hηu_eq : alg.ηu = η₀ / (K : ℝ) ^ a)
    (hηw_eq : alg.ηw = η₀ / (K : ℝ) ^ a) (hηLam_eq : alg.ηLam = ηLam₀ / (K : ℝ) ^ b) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ ≤
      2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α₀) ^ 2 * (K : ℝ) ^ (-(2 * c)) +
        scaleBiOInitObjConst J ℓ₁₀ ℓ₂₁ μ₂ α₀ η₀ ηLam₀
          (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ) * (K : ℝ) ^ (b - 1) +
        scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀
          (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ)
          (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ) * (K : ℝ) ^ (a + c - 1) +
        scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * (K : ℝ) ^ (c - a) *
          (alg.σ₁ ^ 2 / (B : ℝ)) +
        scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * (K : ℝ) ^ (3 * c - a) *
          (alg.σ₂ ^ 2 / (B : ℝ)) := by
  have hpow := bilevel_complexity_power_schedule alg h hL_min hc0 hca hab hα₀_pos hα_gt hη₀_pos
    hη₀_le hηLam₀_pos hηLam₀_le hK hα_eq hηu_eq hηw_eq hηLam_eq
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := zero_lt_one.trans_le hK1
  have hKc1 : (1 : ℝ) ≤ (K : ℝ) ^ c := Real.one_le_rpow hK1 hc0
  have hpg : ∫ ω, primalGap L₁ L₂ alg.α (alg.lam 0 ω) (alg.w 0 ω) ∂μ ≤
      (ℓ₁₀ ^ 2 / (2 * μ₂) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) +
        (1 + α₀) * (K : ℝ) ^ c * ∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ := by
    have h1 := alg.integral_primalGap_le_auxGap h hα_gt 0
    have hdiv : (ℓ₁₀ ^ 2 / (2 * μ₂)) / alg.α ≤ (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀ := by
      rw [hα_eq]
      exact div_le_div_of_nonneg_left (by positivity [h.hℓ₁₀, h.hμ₂.le]) hα₀_pos
        (le_mul_of_one_le_right hα₀_pos.le hKc1)
    have h1α : 1 + alg.α ≤ (1 + α₀) * (K : ℝ) ^ c := by
      rw [hα_eq]; linarith
    have hw_nn : 0 ≤ ∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ :=
      integral_nonneg (μ := μ) fun ω ↦ auxGap_nonneg h (alg.lam 0 ω) (alg.w 0 ω)
    linarith [mul_le_mul_of_nonneg_right h1α hw_nn]
  have hp_ac : (K : ℝ) ^ (a + c - b) * (K : ℝ) ^ (b - 1) = (K : ℝ) ^ (a + c - 1) := by
    rw [← Real.rpow_add hKpos]; congr 1; ring
  have hp_ab : (K : ℝ) ^ (a - b) * (K : ℝ) ^ (b - 1) = (K : ℝ) ^ (a - 1) := by
    rw [← Real.rpow_add hKpos]; congr 1; ring
  have hp_c : (K : ℝ) ^ c * (K : ℝ) ^ (a - 1) = (K : ℝ) ^ (a + c - 1) := by
    rw [← Real.rpow_add hKpos]; congr 1; ring
  have hKab1 : (K : ℝ) ^ (a - 1) ≤ (K : ℝ) ^ (b - 1) :=
    Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  have hKcb_ca : (K : ℝ) ^ (c - b) ≤ (K : ℝ) ^ (c - a) :=
    Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  have hK3cb_ca : (K : ℝ) ^ (3 * c - b) ≤ (K : ℝ) ^ (3 * c - a) :=
    Real.rpow_le_rpow_of_exponent_le hK1 (by linarith)
  set LF₀ := primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀
  set LG := auxGapSmoothConst ℓ₂₁ μ₂
  have hLF₀_nn : 0 ≤ LF₀ := primalGapSmoothConst_nonneg h hα₀_pos.le
  have hLG_nn : 0 ≤ LG := auxGapSmoothConst_nonneg h.hℓ₂₁ h.hμ₂.le
  have hWF_nn : 0 ≤ (4 / ηLam₀) * (16 * (J : ℝ) * (ηLam₀ / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1)) := by
    positivity
  have hinit_pg :
      (4 / ηLam₀) * (16 * (J : ℝ) * (ηLam₀ / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1)) *
          (∫ ω, primalGap L₁ L₂ alg.α (alg.lam 0 ω) (alg.w 0 ω) ∂μ) *
          (K : ℝ) ^ (a - b) * (K : ℝ) ^ (b - 1) ≤
        (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
            (ℓ₁₀ ^ 2 / (2 * μ₂) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) * (K : ℝ) ^ (b - 1) +
          (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * (1 + α₀) *
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ) * (K : ℝ) ^ (a + c - 1) := by
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpg
      (Real.rpow_pos_of_pos hKpos (a - 1)).le) (by positivity :
        0 ≤ (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1))
    have hc1 : (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
        (ℓ₁₀ ^ 2 / (2 * μ₂) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) * (K : ℝ) ^ (a - 1) ≤
        (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
          (ℓ₁₀ ^ 2 / (2 * μ₂) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) * (K : ℝ) ^ (b - 1) :=
      mul_le_mul_of_nonneg_left hKab1 (by positivity [h.hℓ₁₀, h.hμ₂.le])
    have heq_l : (4 / ηLam₀) * (16 * (J : ℝ) * (ηLam₀ / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1)) *
        (∫ ω, primalGap L₁ L₂ alg.α (alg.lam 0 ω) (alg.w 0 ω) ∂μ) *
        (K : ℝ) ^ (a - b) * (K : ℝ) ^ (b - 1) =
        (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
          ((∫ ω, primalGap L₁ L₂ alg.α (alg.lam 0 ω) (alg.w 0 ω) ∂μ) * (K : ℝ) ^ (a - 1)) := by
      rw [mul_assoc _ ((K : ℝ) ^ (a - b)) ((K : ℝ) ^ (b - 1)), hp_ab]
      field_simp [hηLam₀_pos.ne']; ring
    have heq_r : (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
        (((ℓ₁₀ ^ 2 / (2 * μ₂) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) +
          (1 + α₀) * (K : ℝ) ^ c * ∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ) *
          (K : ℝ) ^ (a - 1)) =
        (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
            (ℓ₁₀ ^ 2 / (2 * μ₂) + (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) * (K : ℝ) ^ (a - 1) +
          (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * (1 + α₀) *
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ) * (K : ℝ) ^ (a + c - 1) := by
      rw [add_mul, mul_add]
      congr 1; · ring
      calc (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) *
            ((1 + α₀) * (K : ℝ) ^ c * (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ) *
              (K : ℝ) ^ (a - 1))
          = (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * (1 + α₀) *
              (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ) *
              ((K : ℝ) ^ c * (K : ℝ) ^ (a - 1)) := by ring
        _ = _ := by rw [hp_c]
    rw [heq_l]; exact (hmul.trans_eq heq_r).trans (add_le_add hc1 le_rfl)
  have hinit_u : (4 / ηLam₀) * (4 * (J : ℝ) * (ηLam₀ / η₀) * α₀ * ((ℓ₂₁ / μ₂) ^ 2 + 1)) *
        (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ) * (K : ℝ) ^ (a + c - b) *
        (K : ℝ) ^ (b - 1) =
      (16 * (J : ℝ) / η₀) * α₀ * ((ℓ₂₁ / μ₂) ^ 2 + 1) *
        (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ) * (K : ℝ) ^ (a + c - 1) := by
    rw [mul_assoc _ ((K : ℝ) ^ (a + c - b)) ((K : ℝ) ^ (b - 1)), hp_ac]
    field_simp [hηLam₀_pos.ne']; ring
  have hv1 : (4 * LF₀ * ηLam₀ * (K : ℝ) ^ (c - b) +
        32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * LF₀ * η₀ * (K : ℝ) ^ (c - a)) *
        (alg.σ₁ ^ 2 / (B : ℝ)) ≤
      scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * (K : ℝ) ^ (c - a) *
        (alg.σ₁ ^ 2 / (B : ℝ)) := by
    rw [scaleBiOVar₁Const_def]
    have h1 := mul_le_mul_of_nonneg_left hKcb_ca (by positivity : 0 ≤ 4 * LF₀ * ηLam₀)
    have h2 : (4 * LF₀ * ηLam₀ * (K : ℝ) ^ (c - b) +
          32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * LF₀ * η₀ * (K : ℝ) ^ (c - a)) ≤
        (4 * ηLam₀ + 32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * η₀) * LF₀ * (K : ℝ) ^ (c - a) := by
      linarith [show (4 * ηLam₀ + 32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * η₀) * LF₀ *
          (K : ℝ) ^ (c - a) = 4 * LF₀ * ηLam₀ * (K : ℝ) ^ (c - a) +
          32 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * LF₀ * η₀ * (K : ℝ) ^ (c - a) by ring]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hv2 : (16 * LF₀ * α₀ ^ 2 * ηLam₀ * (K : ℝ) ^ (3 * c - b) +
        (8 * α₀ ^ 3 * ((ℓ₂₁ / μ₂) ^ 2 + 1) * LG * η₀ +
          32 * α₀ ^ 2 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * LF₀ * η₀) *
          (K : ℝ) ^ (3 * c - a)) * (alg.σ₂ ^ 2 / (B : ℝ)) ≤
      scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * (K : ℝ) ^ (3 * c - a) *
        (alg.σ₂ ^ 2 / (B : ℝ)) := by
    rw [scaleBiOVar₂Const_def]
    have h1 := mul_le_mul_of_nonneg_left hK3cb_ca (by positivity : 0 ≤ 16 * LF₀ * α₀ ^ 2 * ηLam₀)
    have h2 : 16 * LF₀ * α₀ ^ 2 * ηLam₀ * (K : ℝ) ^ (3 * c - b) +
          (8 * α₀ ^ 3 * ((ℓ₂₁ / μ₂) ^ 2 + 1) * LG * η₀ +
            32 * α₀ ^ 2 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * LF₀ * η₀) *
            (K : ℝ) ^ (3 * c - a) ≤
        (16 * LF₀ * α₀ ^ 2 * ηLam₀ +
          (8 * α₀ ^ 3 * ((ℓ₂₁ / μ₂) ^ 2 + 1) * LG +
            32 * α₀ ^ 2 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * LF₀) * η₀) *
            (K : ℝ) ^ (3 * c - a) := by
      linarith [show (16 * LF₀ * α₀ ^ 2 * ηLam₀ +
            (8 * α₀ ^ 3 * ((ℓ₂₁ / μ₂) ^ 2 + 1) * LG +
              32 * α₀ ^ 2 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * LF₀) * η₀) *
              (K : ℝ) ^ (3 * c - a) =
          16 * LF₀ * α₀ ^ 2 * ηLam₀ * (K : ℝ) ^ (3 * c - a) +
            (8 * α₀ ^ 3 * ((ℓ₂₁ / μ₂) ^ 2 + 1) * LG * η₀ +
              32 * α₀ ^ 2 * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * LF₀ * η₀) *
              (K : ℝ) ^ (3 * c - a) by ring]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  rw [scaleBiOInitObjConst_def, scaleBiOInitGapConst_def]
  linarith [hpow, hinit_pg, hinit_u, hv1, hv2, show
    (4 / ηLam₀) * ((∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ +
        (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) +
      (4 * (J : ℝ) * (ηLam₀ / η₀) * α₀ * ((ℓ₂₁ / μ₂) ^ 2 + 1)) *
        (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ) * (K : ℝ) ^ (a + c - b) +
      (16 * (J : ℝ) * (ηLam₀ / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1)) *
        (∫ ω, primalGap L₁ L₂ alg.α (alg.lam 0 ω) (alg.w 0 ω) ∂μ) * (K : ℝ) ^ (a - b)) *
        (K : ℝ) ^ (b - 1) =
    (4 / ηLam₀) * (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ +
        (ℓ₁₀ ^ 2 / (2 * μ₂)) / α₀) * (K : ℝ) ^ (b - 1) +
      (4 / ηLam₀) * (4 * (J : ℝ) * (ηLam₀ / η₀) * α₀ * ((ℓ₂₁ / μ₂) ^ 2 + 1)) *
        (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ) * (K : ℝ) ^ (a + c - b) *
        (K : ℝ) ^ (b - 1) +
      (4 / ηLam₀) * (16 * (J : ℝ) * (ηLam₀ / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1)) *
        (∫ ω, primalGap L₁ L₂ alg.α (alg.lam 0 ω) (alg.w 0 ω) ∂μ) * (K : ℝ) ^ (a - b) *
        (K : ℝ) ^ (b - 1) by ring]

end InitGapElimination

section ConcreteTheorem1Schedules

variable {H₁ H₂ Ω : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {L₁ L₂ : H₁ → H₂ → ℝ}
  {J B : ℕ} {Bu Bw : Fin J → Type*}
  [∀ j, NormedAddCommGroup (Bu j)] [∀ j, InnerProductSpace ℝ (Bu j)]
  [∀ j, NormedAddCommGroup (Bw j)] [∀ j, InnerProductSpace ℝ (Bw j)]

private lemma rpow_neg_eq_div {x p C : ℝ} (hx : 0 ≤ x) :
    C * x ^ (-p) = C / x ^ p := by
  rw [Real.rpow_neg hx, div_eq_mul_inv]

private lemma base_alpha_gt {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {c : ℝ} (hc : 0 ≤ c) {K : ℕ} (hK : 1 ≤ K) :
    2 * ℓ₁₁ / μ₂ < scaleBiOBaseAlpha ℓ₁₁ μ₂ * (K : ℝ) ^ c := by
  have hα₀ : 0 < scaleBiOBaseAlpha ℓ₁₁ μ₂ := by
    rw [scaleBiOBaseAlpha_def]; positivity [h.hℓ₁₁, h.hμ₂.le]
  have hKc1 : (1 : ℝ) ≤ (K : ℝ) ^ c := Real.one_le_rpow (by exact_mod_cast hK) hc
  have hlt : 2 * ℓ₁₁ / μ₂ < scaleBiOBaseAlpha ℓ₁₁ μ₂ := by
    rw [scaleBiOBaseAlpha_def]; linarith
  exact hlt.trans_le (le_mul_of_one_le_right hα₀.le hKc1)

private lemma base_params_pos {L₁ L₂ : H₁ → H₂ → ℝ} {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ}
    (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) (J : ℕ) :
    0 < scaleBiOBaseAlpha ℓ₁₁ μ₂ ∧
      0 < scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ ∧
      0 < scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by
  have hα₀ : 0 < scaleBiOBaseAlpha ℓ₁₁ μ₂ := by
    rw [scaleBiOBaseAlpha_def]; positivity [h.hℓ₁₁, h.hμ₂.le]
  have hLF₀ : 0 ≤ primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂) :=
    primalGapSmoothConst_nonneg h hα₀.le
  have hη₀ : 0 < scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by
    rw [scaleBiOBaseInnerStep_def]; positivity
  have hηLam₀ : 0 < scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ := by
    rw [scaleBiOBaseOuterStep_def]; positivity
  exact ⟨hα₀, hη₀, hηLam₀⟩

/-- **Theorem 1 schedule bound** (`\label{thm:bilevel:complexity}`, `(a, b, c) = (4/7, 5/7, 1/7)`):
the printed `K^{1/7}` penalty and `(K^{-4/7}, K^{-5/7})` step sizes yield explicit
`O(1 / K^{2/7} + σ₁² / (B K^{3/7}) + σ₂² / (B K^{1/7}))` ergodic hypergradient convergence. -/
theorem bilevel_complexity_theorem1_schedule
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {α₀ η₀ ηLam₀ : ℝ} (hα₀_pos : 0 < α₀) (hα_gt : 2 * ℓ₁₁ / μ₂ < alg.α)
    (hη₀_pos : 0 < η₀)
    (hη₀_le : η₀ ≤ 1 / (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ + 1))
    (hηLam₀_pos : 0 < ηLam₀)
    (hηLam₀_le : ηLam₀ ≤ η₀ / (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4))
    {K : ℕ} (hK : 1 ≤ K)
    (hα_eq : alg.α = α₀ * (K : ℝ) ^ (1 / 7 : ℝ))
    (hηu_eq : alg.ηu = η₀ / (K : ℝ) ^ (4 / 7 : ℝ))
    (hηw_eq : alg.ηw = η₀ / (K : ℝ) ^ (4 / 7 : ℝ))
    (hηLam_eq : alg.ηLam = ηLam₀ / (K : ℝ) ^ (5 / 7 : ℝ)) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ ≤
      (2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α₀) ^ 2 +
          scaleBiOInitObjConst J ℓ₁₀ ℓ₂₁ μ₂ α₀ η₀ ηLam₀
            (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ) +
          scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ)
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ)) / (K : ℝ) ^ (2 / 7 : ℝ) +
        scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ *
          (alg.σ₁ ^ 2 / (B : ℝ)) / (K : ℝ) ^ (3 / 7 : ℝ) +
        scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ *
          (alg.σ₂ ^ 2 / (B : ℝ)) / (K : ℝ) ^ (1 / 7 : ℝ) := by
  have hgen := bilevel_complexity_power_schedule_initBound alg h hL_min
    (by norm_num : (0 : ℝ) ≤ 1 / 7) (by norm_num : (1 / 7 : ℝ) ≤ 4 / 7)
    (by norm_num : (4 / 7 : ℝ) ≤ 5 / 7) hα₀_pos hα_gt hη₀_pos hη₀_le hηLam₀_pos hηLam₀_le hK
    hα_eq hηu_eq hηw_eq hηLam_eq
  have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have he1 : -(2 * (1 / 7 : ℝ)) = -(2 / 7 : ℝ) := by norm_num
  have he2 : (5 / 7 : ℝ) - 1 = -(2 / 7 : ℝ) := by norm_num
  have he3 : (4 / 7 : ℝ) + 1 / 7 - 1 = -(2 / 7 : ℝ) := by norm_num
  have he4 : (1 / 7 : ℝ) - 4 / 7 = -(3 / 7 : ℝ) := by norm_num
  have he5 : 3 * (1 / 7 : ℝ) - 4 / 7 = -(1 / 7 : ℝ) := by norm_num
  rw [he1, he2, he3, he4, he5] at hgen
  refine hgen.trans_eq ?_
  simp_rw [mul_assoc _ ((K : ℝ) ^ (-(3 / 7 : ℝ))), mul_comm ((K : ℝ) ^ (-(3 / 7 : ℝ))) _]
  simp_rw [mul_assoc _ ((K : ℝ) ^ (-(1 / 7 : ℝ))), mul_comm ((K : ℝ) ^ (-(1 / 7 : ℝ))) _]
  rw [← mul_assoc _ _ ((K : ℝ) ^ (-(3 / 7 : ℝ))), ← mul_assoc _ _ ((K : ℝ) ^ (-(1 / 7 : ℝ)))]
  rw [rpow_neg_eq_div hKnn, rpow_neg_eq_div hKnn, rpow_neg_eq_div hKnn,
    rpow_neg_eq_div hKnn, rpow_neg_eq_div hKnn]
  ring

/-- Canonical base-parameter specialization of `bilevel_complexity_theorem1_schedule` using
`scaleBiOBaseAlpha`, `scaleBiOBaseInnerStep`, and `scaleBiOBaseOuterStep`, eliminating all
step-size and `2 * ℓ₁₁ / μ₂ < α` side hypotheses. -/
theorem bilevel_complexity_theorem1_baseSchedule
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {K : ℕ} (hK : 1 ≤ K)
    (hα_eq : alg.α = scaleBiOBaseAlpha ℓ₁₁ μ₂ * (K : ℝ) ^ (1 / 7 : ℝ))
    (hηu_eq : alg.ηu = scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / (K : ℝ) ^ (4 / 7 : ℝ))
    (hηw_eq : alg.ηw = scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / (K : ℝ) ^ (4 / 7 : ℝ))
    (hηLam_eq : alg.ηLam = scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / (K : ℝ) ^ (5 / 7 : ℝ)) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ ≤
      (2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / scaleBiOBaseAlpha ℓ₁₁ μ₂) ^ 2 +
          scaleBiOInitObjConst J ℓ₁₀ ℓ₂₁ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂)
            (scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
            (scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
            (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ) +
          scaleBiOInitGapConst J ℓ₂₁ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂)
            (scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ)
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ)) / (K : ℝ) ^ (2 / 7 : ℝ) +
        scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂)
          (scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
          (scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) *
          (alg.σ₁ ^ 2 / (B : ℝ)) / (K : ℝ) ^ (3 / 7 : ℝ) +
        scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂)
          (scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
          (scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) *
          (alg.σ₂ ^ 2 / (B : ℝ)) / (K : ℝ) ^ (1 / 7 : ℝ) := by
  obtain ⟨hα₀, hη₀, hηLam₀⟩ := base_params_pos h J
  have hα_gt : 2 * ℓ₁₁ / μ₂ < alg.α :=
    hα_eq ▸ base_alpha_gt h (by norm_num : (0 : ℝ) ≤ 1 / 7) hK
  exact bilevel_complexity_theorem1_schedule alg h hL_min hα₀ hα_gt hη₀
    (scaleBiOBaseInnerStep_def _ _ _ _ _).le hηLam₀
    (scaleBiOBaseOuterStep_def _ _ _ _ _ _).le hK hα_eq hηu_eq hηw_eq hηLam_eq

/-- **Large-batch / noiseless-inner Theorem 1 `O(K^{-2/7})` recovery**: under the printed
`(K^{1/7}, K^{-4/7}, K^{-5/7})` schedule, if `σ₂ = 0` or `K^{1/7} ≤ B`, then the ergodic expected
squared hypergradient norm is bounded by `C / K^{2/7}` with `C` independent of `K` and `B`. -/
theorem bilevel_complexity_two_sevenths_of_batch
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {α₀ η₀ ηLam₀ : ℝ} (hα₀_pos : 0 < α₀) (hα_gt : 2 * ℓ₁₁ / μ₂ < alg.α)
    (hη₀_pos : 0 < η₀)
    (hη₀_le : η₀ ≤ 1 / (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ + 1))
    (hηLam₀_pos : 0 < ηLam₀)
    (hηLam₀_le : ηLam₀ ≤ η₀ / (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4))
    {K : ℕ} (hK : 1 ≤ K)
    (hbatch : alg.σ₂ = 0 ∨ (K : ℝ) ^ (1 / 7 : ℝ) ≤ (B : ℝ))
    (hα_eq : alg.α = α₀ * (K : ℝ) ^ (1 / 7 : ℝ))
    (hηu_eq : alg.ηu = η₀ / (K : ℝ) ^ (4 / 7 : ℝ))
    (hηw_eq : alg.ηw = η₀ / (K : ℝ) ^ (4 / 7 : ℝ))
    (hηLam_eq : alg.ηLam = ηLam₀ / (K : ℝ) ^ (5 / 7 : ℝ)) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ ≤
      (2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α₀) ^ 2 +
          scaleBiOInitObjConst J ℓ₁₀ ℓ₂₁ μ₂ α₀ η₀ ηLam₀
            (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ) +
          scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ)
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ) +
          scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₁ ^ 2 +
          scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₂ ^ 2) /
        (K : ℝ) ^ (2 / 7 : ℝ) := by
  have ht1 := bilevel_complexity_theorem1_schedule alg h hL_min hα₀_pos hα_gt hη₀_pos hη₀_le
    hηLam₀_pos hηLam₀_le hK hα_eq hηu_eq hηw_eq hηLam_eq
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := zero_lt_one.trans_le hK1
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast alg.hB
  have hK17_pos : 0 < (K : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos hKpos _
  have hK27_pos : 0 < (K : ℝ) ^ (2 / 7 : ℝ) := Real.rpow_pos_of_pos hKpos _
  have hV₁_nn := scaleBiOVar₁Const_nonneg h hα₀_pos.le hη₀_pos.le hηLam₀_pos.le
  have hV₂_nn := scaleBiOVar₂Const_nonneg h hα₀_pos.le hη₀_pos.le hηLam₀_pos.le
  have hv1 : scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ *
        (alg.σ₁ ^ 2 / (B : ℝ)) / (K : ℝ) ^ (3 / 7 : ℝ) ≤
      scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₁ ^ 2 /
        (K : ℝ) ^ (2 / 7 : ℝ) := by
    have hdivB : alg.σ₁ ^ 2 / (B : ℝ) ≤ alg.σ₁ ^ 2 := div_le_self (sq_nonneg _) hB1
    have hpow : (K : ℝ) ^ (2 / 7 : ℝ) ≤ (K : ℝ) ^ (3 / 7 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdivB hV₁_nn)
      (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) hK27_pos hpow)
  have hv2 : scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ *
        (alg.σ₂ ^ 2 / (B : ℝ)) / (K : ℝ) ^ (1 / 7 : ℝ) ≤
      scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₂ ^ 2 /
        (K : ℝ) ^ (2 / 7 : ℝ) := by
    rcases hbatch with hσ₂ | hKB
    · rw [hσ₂]; simp
    · have hinv : (alg.σ₂ ^ 2 / (B : ℝ)) / (K : ℝ) ^ (1 / 7 : ℝ) ≤
          alg.σ₂ ^ 2 / (K : ℝ) ^ (2 / 7 : ℝ) := by
        have hmul : (K : ℝ) ^ (2 / 7 : ℝ) ≤ (B : ℝ) * (K : ℝ) ^ (1 / 7 : ℝ) := by
          have heq : (K : ℝ) ^ (2 / 7 : ℝ) = (K : ℝ) ^ (1 / 7 : ℝ) * (K : ℝ) ^ (1 / 7 : ℝ) := by
            rw [← Real.rpow_add hKpos]; congr 1; norm_num
          rw [heq]; exact mul_le_mul_of_nonneg_right hKB hK17_pos.le
        rw [div_div, mul_comm (B : ℝ) ((K : ℝ) ^ (1 / 7 : ℝ))]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hK27_pos (by linarith)
      have hm := mul_le_mul_of_nonneg_left hinv hV₂_nn
      simpa only [mul_div_assoc] using hm
  refine ht1.trans ((add_le_add (add_le_add le_rfl hv1) hv2).trans_eq ?_)
  ring

/-- **Warm-start `O(K^{-2/7})` repair**: under `(α, η_u, η_w, η_λ) = (α₀ K^{1/7}, η₀ / K^{5/7},
η₀ / K^{5/7}, η_{λ,0} / K^{5/7})` and `O(K^{-1/7})` warm-started initial inner gaps, ergodic
stationarity decays at `O(K^{-2/7})` uniformly over all batch sizes `B ≥ 1`. -/
theorem bilevel_complexity_two_sevenths_warmStart
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {α₀ η₀ ηLam₀ C_u0 C_w0 : ℝ} (hα₀_pos : 0 < α₀) (hα_gt : 2 * ℓ₁₁ / μ₂ < alg.α)
    (hη₀_pos : 0 < η₀)
    (hη₀_le : η₀ ≤ 1 / (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ + 1))
    (hηLam₀_pos : 0 < ηLam₀)
    (hηLam₀_le : ηLam₀ ≤ η₀ / (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4))
    {K : ℕ} (hK : 1 ≤ K)
    (hu₀_warm : ∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ ≤ C_u0 / (K : ℝ) ^ (1 / 7 : ℝ))
    (hw₀_warm : ∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ ≤ C_w0 / (K : ℝ) ^ (1 / 7 : ℝ))
    (hα_eq : alg.α = α₀ * (K : ℝ) ^ (1 / 7 : ℝ))
    (hηu_eq : alg.ηu = η₀ / (K : ℝ) ^ (5 / 7 : ℝ))
    (hηw_eq : alg.ηw = η₀ / (K : ℝ) ^ (5 / 7 : ℝ))
    (hηLam_eq : alg.ηLam = ηLam₀ / (K : ℝ) ^ (5 / 7 : ℝ)) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ ≤
      (2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α₀) ^ 2 +
          scaleBiOInitObjConst J ℓ₁₀ ℓ₂₁ μ₂ α₀ η₀ ηLam₀
            (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ) +
          scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀ C_u0 C_w0 +
          scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₁ ^ 2 +
          scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₂ ^ 2) /
        (K : ℝ) ^ (2 / 7 : ℝ) := by
  have hgen := bilevel_complexity_power_schedule_initBound alg h hL_min
    (by norm_num : (0 : ℝ) ≤ 1 / 7) (by norm_num : (1 / 7 : ℝ) ≤ 5 / 7)
    (by norm_num : (5 / 7 : ℝ) ≤ 5 / 7) hα₀_pos hα_gt hη₀_pos hη₀_le hηLam₀_pos hηLam₀_le hK
    hα_eq hηu_eq hηw_eq hηLam_eq
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := zero_lt_one.trans_le hK1
  have hKnn : (0 : ℝ) ≤ K := hKpos.le
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast alg.hB
  have hK17_pos : 0 < (K : ℝ) ^ (1 / 7 : ℝ) := Real.rpow_pos_of_pos hKpos _
  have hJ_nn : (0 : ℝ) ≤ (16 * (J : ℝ) / η₀) * α₀ * ((ℓ₂₁ / μ₂) ^ 2 + 1) := by positivity
  have hJw_nn : (0 : ℝ) ≤ (64 * (J : ℝ) / η₀) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) * (1 + α₀) := by
    positivity
  have hgap : scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀
        (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ)
        (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ) * (K : ℝ) ^ (5 / 7 + 1 / 7 - 1 : ℝ) ≤
      scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀ C_u0 C_w0 / (K : ℝ) ^ (2 / 7 : ℝ) := by
    have hmono : scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀
          (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ)
          (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ) ≤
        scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀ C_u0 C_w0 / (K : ℝ) ^ (1 / 7 : ℝ) := by
      rw [scaleBiOInitGapConst_def, scaleBiOInitGapConst_def]
      refine (add_le_add (mul_le_mul_of_nonneg_left hu₀_warm hJ_nn)
        (mul_le_mul_of_nonneg_left hw₀_warm hJw_nn)).trans_eq ?_
      ring
    have hm := mul_le_mul_of_nonneg_right hmono
      (by positivity : 0 ≤ (K : ℝ) ^ (5 / 7 + 1 / 7 - 1 : ℝ))
    refine hm.trans_eq ?_
    have he1 : (K : ℝ) ^ (5 / 7 + 1 / 7 - 1 : ℝ) / (K : ℝ) ^ (1 / 7 : ℝ) =
        1 / (K : ℝ) ^ (2 / 7 : ℝ) := by
      rw [show (5 / 7 + 1 / 7 - 1 : ℝ) = -(1 / 7 : ℝ) by norm_num, Real.rpow_neg hKnn,
        ← one_div, div_div, ← Real.rpow_add hKpos]; norm_num
    rw [mul_comm_div, he1, mul_one_div]
  have hv1 : scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ *
        (K : ℝ) ^ ((1 / 7 : ℝ) - 5 / 7) * (alg.σ₁ ^ 2 / (B : ℝ)) ≤
      scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₁ ^ 2 /
        (K : ℝ) ^ (2 / 7 : ℝ) := by
    have hV₁_nn := scaleBiOVar₁Const_nonneg h hα₀_pos.le hη₀_pos.le hηLam₀_pos.le
    have hle1 : (K : ℝ) ^ ((1 / 7 : ℝ) - 5 / 7) ≤ (K : ℝ) ^ (-(2 / 7 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
    have hle2 : alg.σ₁ ^ 2 / (B : ℝ) ≤ alg.σ₁ ^ 2 := div_le_self (sq_nonneg _) hB1
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hle1 hV₁_nn) hle2
      (by positivity) (by positivity)).trans_eq ?_
    rw [rpow_neg_eq_div hKnn]; ring
  have hv2 : scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ *
        (K : ℝ) ^ (3 * (1 / 7 : ℝ) - 5 / 7) * (alg.σ₂ ^ 2 / (B : ℝ)) ≤
      scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₂ ^ 2 /
        (K : ℝ) ^ (2 / 7 : ℝ) := by
    have hV₂_nn := scaleBiOVar₂Const_nonneg h hα₀_pos.le hη₀_pos.le hηLam₀_pos.le
    have hle2 : alg.σ₂ ^ 2 / (B : ℝ) ≤ alg.σ₂ ^ 2 := div_le_self (sq_nonneg _) hB1
    refine (mul_le_mul_of_nonneg_left hle2 (by positivity)).trans_eq ?_
    rw [show 3 * (1 / 7 : ℝ) - 5 / 7 = -(2 / 7 : ℝ) by norm_num, rpow_neg_eq_div hKnn]; ring
  have he1 : -(2 * (1 / 7 : ℝ)) = -(2 / 7 : ℝ) := by norm_num
  have he2 : (5 / 7 : ℝ) - 1 = -(2 / 7 : ℝ) := by norm_num
  rw [he1, he2] at hgen
  refine hgen.trans ((add_le_add (add_le_add (add_le_add le_rfl hgap) hv1) hv2).trans_eq ?_)
  rw [rpow_neg_eq_div hKnn, rpow_neg_eq_div hKnn]; ring

/-- `L²`-distance warm-start corollary of `bilevel_complexity_two_sevenths_warmStart`: if
`E[‖u₀ - w_*(λ₀)‖²] ≤ D_u0 / K^{1/7}` and `E[‖w₀ - w_*(λ₀)‖²] ≤ D_w0 / K^{1/7}`, then the
`(K^{1/7}, K^{-5/7}, K^{-5/7})` schedule achieves `O(K^{-2/7})` for all `B ≥ 1`. -/
theorem bilevel_complexity_two_sevenths_warmStart_L2
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {α₀ η₀ ηLam₀ D_u0 D_w0 : ℝ} (hα₀_pos : 0 < α₀) (hα_gt : 2 * ℓ₁₁ / μ₂ < alg.α)
    (hη₀_pos : 0 < η₀)
    (hη₀_le : η₀ ≤ 1 / (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ + 1))
    (hηLam₀_pos : 0 < ηLam₀)
    (hηLam₀_le : ηLam₀ ≤ η₀ / (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4))
    {K : ℕ} (hK : 1 ≤ K)
    (hu₀_dist : ∫ ω, ‖alg.u 0 ω - lowerOpt L₂ (alg.lam 0 ω)‖ ^ 2 ∂μ ≤
      D_u0 / (K : ℝ) ^ (1 / 7 : ℝ))
    (hw₀_dist : ∫ ω, ‖alg.w 0 ω - lowerOpt L₂ (alg.lam 0 ω)‖ ^ 2 ∂μ ≤
      D_w0 / (K : ℝ) ^ (1 / 7 : ℝ))
    (hα_eq : alg.α = α₀ * (K : ℝ) ^ (1 / 7 : ℝ))
    (hηu_eq : alg.ηu = η₀ / (K : ℝ) ^ (5 / 7 : ℝ))
    (hηw_eq : alg.ηw = η₀ / (K : ℝ) ^ (5 / 7 : ℝ))
    (hηLam_eq : alg.ηLam = ηLam₀ / (K : ℝ) ^ (5 / 7 : ℝ)) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ ≤
      (2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α₀) ^ 2 +
          scaleBiOInitObjConst J ℓ₁₀ ℓ₂₁ μ₂ α₀ η₀ ηLam₀
            (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ) +
          scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀ (ℓ₂₁ / 2 * D_u0) (ℓ₂₁ / 2 * D_w0) +
          scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₁ ^ 2 +
          scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₂ ^ 2) /
        (K : ℝ) ^ (2 / 7 : ℝ) := by
  have hlow_lp : MemLp (fun ω ↦ lowerOpt L₂ (alg.lam 0 ω)) 2 μ := by
    have hcont : Continuous (lowerOpt L₂) :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (ℓ₂₁ / μ₂)) fun x y ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal _ (div_nonneg h.hℓ₂₁ h.hμ₂.le)] using
          norm_lowerOpt_sub_le h x y).continuous
    refine MemLp.mono' ((memLp_const ‖lowerOpt L₂ 0‖).add
        ((alg.lam_memLp 0).norm.const_mul (ℓ₂₁ / μ₂)))
      (hcont.comp_aestronglyMeasurable ((alg.lam_adapted 0).aestronglyMeasurable.mono (ℱ.le 0)))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsub := norm_lowerOpt_sub_le h (alg.lam 0 ω) 0; rw [sub_zero] at hsub
    exact ((congrArg norm (add_sub_cancel (lowerOpt L₂ 0)
      (lowerOpt L₂ (alg.lam 0 ω))).symm).le.trans (norm_add_le _ _)).trans
      (add_le_add le_rfl hsub)
  have hgap_of : ∀ (x : Ω → H₂) (_hx : MemLp x 2 μ) {D : ℝ}
      (hx_int : Integrable (fun ω ↦ auxGap L₂ (alg.lam 0 ω) (x ω)) μ)
      (hx_dist : ∫ ω, ‖x ω - lowerOpt L₂ (alg.lam 0 ω)‖ ^ 2 ∂μ ≤ D / (K : ℝ) ^ (1 / 7 : ℝ)),
      ∫ ω, auxGap L₂ (alg.lam 0 ω) (x ω) ∂μ ≤ (ℓ₂₁ / 2 * D) / (K : ℝ) ^ (1 / 7 : ℝ) := by
    intro x hx D hx_int hx_dist
    have hsq_int : Integrable (fun ω ↦ ‖x ω - lowerOpt L₂ (alg.lam 0 ω)‖ ^ 2) μ :=
      (hx.sub hlow_lp).norm.integrable_sq
    have hm := integral_mono hx_int (hsq_int.const_mul (ℓ₂₁ / 2)) fun ω ↦
      auxGap_le_half_smooth_norm_sq h (alg.lam 0 ω) (x ω)
    rw [integral_const_mul] at hm
    exact hm.trans ((mul_le_mul_of_nonneg_left hx_dist (div_nonneg h.hℓ₂₁ zero_le_two)).trans_eq
      (by ring))
  exact bilevel_complexity_two_sevenths_warmStart alg h hL_min hα₀_pos hα_gt hη₀_pos hη₀_le
    hηLam₀_pos hηLam₀_le hK
    (hgap_of (alg.u 0) (alg.u_memLp 0) (alg.auxGap_integrable h 0) hu₀_dist)
    (hgap_of (alg.w 0) (alg.w_memLp 0) (alg.auxGap_w_integrable h 0) hw₀_dist)
    hα_eq hηu_eq hηw_eq hηLam_eq

/-- **Unconditional cold-start `O(K^{-1/4})` convergence**: under `(α, η_u, η_w, η_λ) =
(α₀ K^{1/8}, η₀ / K^{5/8}, η₀ / K^{5/8}, η_{λ,0} / K^{3/4})`, ergodic stationarity decays at
`O(K^{-1/4})` for arbitrary `L²` initialization and all batch sizes `B ≥ 1`. -/
theorem bilevel_complexity_one_fourth_coldStart
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {α₀ η₀ ηLam₀ : ℝ} (hα₀_pos : 0 < α₀) (hα_gt : 2 * ℓ₁₁ / μ₂ < alg.α)
    (hη₀_pos : 0 < η₀)
    (hη₀_le : η₀ ≤ 1 / (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ + 1))
    (hηLam₀_pos : 0 < ηLam₀)
    (hηLam₀_le : ηLam₀ ≤ η₀ / (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4))
    {K : ℕ} (hK : 1 ≤ K)
    (hα_eq : alg.α = α₀ * (K : ℝ) ^ (1 / 8 : ℝ))
    (hηu_eq : alg.ηu = η₀ / (K : ℝ) ^ (5 / 8 : ℝ))
    (hηw_eq : alg.ηw = η₀ / (K : ℝ) ^ (5 / 8 : ℝ))
    (hηLam_eq : alg.ηLam = ηLam₀ / (K : ℝ) ^ (3 / 4 : ℝ)) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ ≤
      (2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α₀) ^ 2 +
          scaleBiOInitObjConst J ℓ₁₀ ℓ₂₁ μ₂ α₀ η₀ ηLam₀
            (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ) +
          scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ)
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ) +
          scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₁ ^ 2 +
          scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₂ ^ 2) /
        (K : ℝ) ^ (1 / 4 : ℝ) := by
  have hgen := bilevel_complexity_power_schedule_initBound alg h hL_min
    (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 5 / 8)
    (by norm_num : (5 / 8 : ℝ) ≤ 3 / 4) hα₀_pos hα_gt hη₀_pos hη₀_le hηLam₀_pos hηLam₀_le hK
    hα_eq hηu_eq hηw_eq hηLam_eq
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKnn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast alg.hB
  have hV₁_nn := scaleBiOVar₁Const_nonneg h hα₀_pos.le hη₀_pos.le hηLam₀_pos.le
  have hV₂_nn := scaleBiOVar₂Const_nonneg h hα₀_pos.le hη₀_pos.le hηLam₀_pos.le
  have hv1 : scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ *
        (K : ℝ) ^ ((1 / 8 : ℝ) - 5 / 8) * (alg.σ₁ ^ 2 / (B : ℝ)) ≤
      scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₁ ^ 2 /
        (K : ℝ) ^ (1 / 4 : ℝ) := by
    have hle1 : (K : ℝ) ^ ((1 / 8 : ℝ) - 5 / 8) ≤ (K : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
    have hle2 : alg.σ₁ ^ 2 / (B : ℝ) ≤ alg.σ₁ ^ 2 := div_le_self (sq_nonneg _) hB1
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hle1 hV₁_nn) hle2
      (by positivity) (by positivity)).trans_eq ?_
    rw [rpow_neg_eq_div hKnn]; ring
  have hv2 : scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ *
        (K : ℝ) ^ (3 * (1 / 8 : ℝ) - 5 / 8) * (alg.σ₂ ^ 2 / (B : ℝ)) ≤
      scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₂ ^ 2 /
        (K : ℝ) ^ (1 / 4 : ℝ) := by
    have hle2 : alg.σ₂ ^ 2 / (B : ℝ) ≤ alg.σ₂ ^ 2 := div_le_self (sq_nonneg _) hB1
    refine (mul_le_mul_of_nonneg_left hle2 (by positivity)).trans_eq ?_
    rw [show 3 * (1 / 8 : ℝ) - 5 / 8 = -(1 / 4 : ℝ) by norm_num, rpow_neg_eq_div hKnn]; ring
  have he1 : -(2 * (1 / 8 : ℝ)) = -(1 / 4 : ℝ) := by norm_num
  have he2 : (3 / 4 : ℝ) - 1 = -(1 / 4 : ℝ) := by norm_num
  have he3 : (5 / 8 : ℝ) + 1 / 8 - 1 = -(1 / 4 : ℝ) := by norm_num
  rw [he1, he2, he3] at hgen
  refine hgen.trans ((add_le_add (add_le_add le_rfl hv1) hv2).trans_eq ?_)
  rw [rpow_neg_eq_div hKnn, rpow_neg_eq_div hKnn, rpow_neg_eq_div hKnn]; ring

/-- Canonical base-parameter specialization of `bilevel_complexity_one_fourth_coldStart` using
`scaleBiOBaseAlpha`, `scaleBiOBaseInnerStep`, and `scaleBiOBaseOuterStep`, yielding unconditional
`O(K^{-1/4})` convergence with no step-size or `α` side conditions. -/
theorem bilevel_complexity_one_fourth_coldStart_base
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {K : ℕ} (hK : 1 ≤ K)
    (hα_eq : alg.α = scaleBiOBaseAlpha ℓ₁₁ μ₂ * (K : ℝ) ^ (1 / 8 : ℝ))
    (hηu_eq : alg.ηu = scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / (K : ℝ) ^ (5 / 8 : ℝ))
    (hηw_eq : alg.ηw = scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / (K : ℝ) ^ (5 / 8 : ℝ))
    (hηLam_eq : alg.ηLam = scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / (K : ℝ) ^ (3 / 4 : ℝ)) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ ≤
      (2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / scaleBiOBaseAlpha ℓ₁₁ μ₂) ^ 2 +
          scaleBiOInitObjConst J ℓ₁₀ ℓ₂₁ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂)
            (scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
            (scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
            (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ) +
          scaleBiOInitGapConst J ℓ₂₁ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂)
            (scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ)
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ) +
          scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂)
            (scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
            (scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) * alg.σ₁ ^ 2 +
          scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂)
            (scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
            (scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) * alg.σ₂ ^ 2) /
        (K : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨hα₀, hη₀, hηLam₀⟩ := base_params_pos h J
  have hα_gt : 2 * ℓ₁₁ / μ₂ < alg.α :=
    hα_eq ▸ base_alpha_gt h (by norm_num : (0 : ℝ) ≤ 1 / 8) hK
  exact bilevel_complexity_one_fourth_coldStart alg h hL_min hα₀ hα_gt hη₀
    (scaleBiOBaseInnerStep_def _ _ _ _ _).le hηLam₀
    (scaleBiOBaseOuterStep_def _ _ _ _ _ _).le hK hα_eq hηu_eq hηw_eq hηLam_eq

end ConcreteTheorem1Schedules

section RandomIterateBounds

variable {H₁ H₂ Ω : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {L₁ L₂ : H₁ → H₂ → ℝ}
  {J B : ℕ} {Bu Bw : Fin J → Type*}
  [∀ j, NormedAddCommGroup (Bu j)] [∀ j, InnerProductSpace ℝ (Bu j)]
  [∀ j, NormedAddCommGroup (Bw j)] [∀ j, InnerProductSpace ℝ (Bw j)]

/-- Expected squared hypergradient norm at an independently and uniformly sampled iterate index
`idx : Ω → Fin K` equals the ergodic average `(1 / K) * ∑ k ∈ Finset.range K, E[‖∇ℒ(λ_k)‖²]`. -/
theorem bilevel_complexity_random_iterate_eq
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {K : ℕ} {idx : Ω → Fin K} (hidx : Measurable idx)
    (hidx_unif : ∀ k : Fin K, μ.real {ω | idx ω = k} = 1 / (K : ℝ))
    (hidx_indep : Indep (MeasurableSpace.comap idx ⊤) (ℱ (K - 1)) μ) :
    ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam (idx ω).1 ω)‖ ^ 2 ∂μ =
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ := by
  let f : Fin K → Ω → ℝ := fun k ω ↦ ‖gradient (bilevelObj L₁ L₂) (alg.lam k.1 ω)‖ ^ 2
  let χ : Fin K → Ω → ℝ := fun k ↦ {ω | idx ω = k}.indicator (fun _ ↦ 1)
  have hdecomp : (fun ω ↦ ‖gradient (bilevelObj L₁ L₂) (alg.lam (idx ω).1 ω)‖ ^ 2) =
      fun ω ↦ ∑ k : Fin K, χ k ω * f k ω := by
    ext ω
    rw [Finset.sum_eq_single (idx ω)]
    · simp [χ, f]
    · intro k _ hne
      have hnot : ω ∉ {ω' | idx ω' = k} := fun hmem ↦ hne (Eq.symm hmem)
      simp [χ, hnot]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ (idx ω)))
  have hf_sm : ∀ k : Fin K, StronglyMeasurable[ℱ (K - 1)] (f k) := fun k ↦
    ((continuous_pow 2).comp continuous_norm |>.comp
      (continuous_gradient_bilevelObj h)).comp_stronglyMeasurable
      ((alg.lam_adapted k.1).mono (ℱ.mono (Nat.le_pred_of_lt k.2)))
  have hf_int : ∀ k : Fin K, Integrable (f k) μ := fun k ↦ by
    have hα : 2 * ℓ₁₁ / μ₂ < 2 * ℓ₁₁ / μ₂ + 1 := lt_add_one _
    have hsm := hasLipschitzGrad_minimaxReducedObj h hα
    set gΓ := gradient (minimaxReducedObj L₁ L₂ (2 * ℓ₁₁ / μ₂ + 1))
    have hgΓ_lp : MemLp (fun ω ↦ gΓ (alg.lam k.1 ω)) 2 μ := by
      refine MemLp.mono' ((memLp_const ‖gΓ 0‖).add
          ((alg.lam_memLp k.1).norm.const_mul (smoothnessConstantGamma ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)))
        (hsm.continuous_grad.comp_aestronglyMeasurable
          ((alg.lam_adapted k.1).aestronglyMeasurable.mono (ℱ.le k.1)))
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hlip := hsm.lipschitz (alg.lam k.1 ω) 0; rw [sub_zero] at hlip
      exact ((congrArg norm (add_sub_cancel (gΓ 0) (gΓ (alg.lam k.1 ω))).symm).le.trans
        (norm_add_le _ _)).trans (add_le_add le_rfl hlip)
    refine ((integrable_const (2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ /
        (2 * ℓ₁₁ / μ₂ + 1)) ^ 2)).add (hgΓ_lp.norm.integrable_sq.const_mul 2)).mono'
      ((hf_sm k).mono (ℱ.le (K - 1))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have htri : ‖gradient (bilevelObj L₁ L₂) (alg.lam k.1 ω)‖ ≤
        hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / (2 * ℓ₁₁ / μ₂ + 1) + ‖gΓ (alg.lam k.1 ω)‖ := by
      simpa only [sub_add_cancel] using (norm_add_le
        (gradient (bilevelObj L₁ L₂) (alg.lam k.1 ω) - gΓ (alg.lam k.1 ω))
        (gΓ (alg.lam k.1 ω))).trans (add_le_add
        (norm_gradient_bilevelObj_sub_minimaxReducedObj_le h hα (alg.lam k.1 ω)) le_rfl)
    have hαpos : 0 < 2 * ℓ₁₁ / μ₂ + 1 := by positivity [h.hℓ₁₁, h.hμ₂.le]
    have hsq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg
      (div_nonneg (hypergradGapConst_nonneg h) hαpos.le) (norm_nonneg _))).2 htri
    nlinarith [sq_nonneg (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / (2 * ℓ₁₁ / μ₂ + 1) -
      ‖gΓ (alg.lam k.1 ω)‖)]
  have hterm_int : ∀ k : Fin K, Integrable (fun ω ↦ χ k ω * f k ω) μ := fun k ↦ by
    have heq : (fun ω ↦ χ k ω * f k ω) = {ω | idx ω = k}.indicator (f k) := by
      ext ω; by_cases hω : idx ω = k <;> simp [χ, hω]
    rw [heq]; exact (hf_int k).indicator (hidx (measurableSet_singleton k))
  have hterm_int_eq : ∀ k : Fin K,
      ∫ ω, χ k ω * f k ω ∂μ = (1 / (K : ℝ)) * ∫ ω, f k ω ∂μ := fun k ↦ by
    have hχ_int : Integrable (χ k) μ :=
      (integrable_const (1 : ℝ)).indicator (hidx (measurableSet_singleton k))
    have hχ_sm : StronglyMeasurable[MeasurableSpace.comap idx ⊤] (χ k) :=
      stronglyMeasurable_const.indicator ⟨{k}, trivial, rfl⟩
    have hunif := condExp_indep_eq hidx.comap_le (ℱ.le (K - 1)) hχ_sm hidx_indep
    have hint_χ : ∫ ω, χ k ω ∂μ = 1 / (K : ℝ) := by
      have hm : MeasurableSet {ω | idx ω = k} := hidx (measurableSet_singleton k)
      dsimp only [χ]
      rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one, hidx_unif k]
    have hpull := condExp_mul_of_stronglyMeasurable_right (hf_sm k) (hterm_int k) hχ_int
    have hae : μ[fun ω ↦ χ k ω * f k ω | ℱ (K - 1)] =ᵐ[μ] fun ω ↦ (1 / (K : ℝ)) * f k ω := by
      filter_upwards [hpull, hunif] with ω hω₁ hω₂
      change μ[χ k * f k | ℱ (K - 1)] ω = _
      rw [hω₁]; change μ[χ k | ℱ (K - 1)] ω * f k ω = _; rw [hω₂, hint_χ]
    calc ∫ ω, χ k ω * f k ω ∂μ
        = ∫ ω, μ[fun ω' ↦ χ k ω' * f k ω' | ℱ (K - 1)] ω ∂μ :=
          (integral_condExp (ℱ.le (K - 1))).symm
      _ = ∫ ω, (1 / (K : ℝ)) * f k ω ∂μ := integral_congr_ae hae
      _ = (1 / (K : ℝ)) * ∫ ω, f k ω ∂μ := integral_const_mul _ _
  rw [hdecomp, integral_finsetSum _ fun k _ ↦ hterm_int k]
  simp_rw [hterm_int_eq, ← Finset.mul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam k ω)‖ ^ 2 ∂μ) K

/-- **Theorem 1 random-iterate bound**: expected squared
hypergradient norm at a uniformly chosen iterate `idx : Ω → Fin K` under `(K^{1/7}, K^{-4/7},
K^{-5/7})`. -/
theorem bilevel_complexity_theorem1_random_iterate
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {α₀ η₀ ηLam₀ : ℝ} (hα₀_pos : 0 < α₀) (hα_gt : 2 * ℓ₁₁ / μ₂ < alg.α)
    (hη₀_pos : 0 < η₀)
    (hη₀_le : η₀ ≤ 1 / (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ + 1))
    (hηLam₀_pos : 0 < ηLam₀)
    (hηLam₀_le : ηLam₀ ≤ η₀ / (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4))
    {K : ℕ} (hK : 1 ≤ K) {idx : Ω → Fin K} (hidx : Measurable idx)
    (hidx_unif : ∀ k : Fin K, μ.real {ω | idx ω = k} = 1 / (K : ℝ))
    (hidx_indep : Indep (MeasurableSpace.comap idx ⊤) (ℱ (K - 1)) μ)
    (hα_eq : alg.α = α₀ * (K : ℝ) ^ (1 / 7 : ℝ))
    (hηu_eq : alg.ηu = η₀ / (K : ℝ) ^ (4 / 7 : ℝ))
    (hηw_eq : alg.ηw = η₀ / (K : ℝ) ^ (4 / 7 : ℝ))
    (hηLam_eq : alg.ηLam = ηLam₀ / (K : ℝ) ^ (5 / 7 : ℝ)) :
    ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam (idx ω).1 ω)‖ ^ 2 ∂μ ≤
      (2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α₀) ^ 2 +
          scaleBiOInitObjConst J ℓ₁₀ ℓ₂₁ μ₂ α₀ η₀ ηLam₀
            (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ) +
          scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ)
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ)) / (K : ℝ) ^ (2 / 7 : ℝ) +
        scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ *
          (alg.σ₁ ^ 2 / (B : ℝ)) / (K : ℝ) ^ (3 / 7 : ℝ) +
        scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ *
          (alg.σ₂ ^ 2 / (B : ℝ)) / (K : ℝ) ^ (1 / 7 : ℝ) := by
  rw [bilevel_complexity_random_iterate_eq alg h hidx hidx_unif hidx_indep]
  exact bilevel_complexity_theorem1_schedule alg h hL_min hα₀_pos hα_gt hη₀_pos hη₀_le
    hηLam₀_pos hηLam₀_le hK hα_eq hηu_eq hηw_eq hηLam_eq

/-- Random-iterate `O(K^{-2/7})` recovery under `(K^{1/7}, K^{-4/7}, K^{-5/7})` when `σ₂ = 0` or
`K^{1/7} ≤ B`. -/
theorem bilevel_complexity_two_sevenths_of_batch_random_iterate
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {α₀ η₀ ηLam₀ : ℝ} (hα₀_pos : 0 < α₀) (hα_gt : 2 * ℓ₁₁ / μ₂ < alg.α)
    (hη₀_pos : 0 < η₀)
    (hη₀_le : η₀ ≤ 1 / (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ + 1))
    (hηLam₀_pos : 0 < ηLam₀)
    (hηLam₀_le : ηLam₀ ≤ η₀ / (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4))
    {K : ℕ} (hK : 1 ≤ K) {idx : Ω → Fin K} (hidx : Measurable idx)
    (hidx_unif : ∀ k : Fin K, μ.real {ω | idx ω = k} = 1 / (K : ℝ))
    (hidx_indep : Indep (MeasurableSpace.comap idx ⊤) (ℱ (K - 1)) μ)
    (hbatch : alg.σ₂ = 0 ∨ (K : ℝ) ^ (1 / 7 : ℝ) ≤ (B : ℝ))
    (hα_eq : alg.α = α₀ * (K : ℝ) ^ (1 / 7 : ℝ))
    (hηu_eq : alg.ηu = η₀ / (K : ℝ) ^ (4 / 7 : ℝ))
    (hηw_eq : alg.ηw = η₀ / (K : ℝ) ^ (4 / 7 : ℝ))
    (hηLam_eq : alg.ηLam = ηLam₀ / (K : ℝ) ^ (5 / 7 : ℝ)) :
    ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam (idx ω).1 ω)‖ ^ 2 ∂μ ≤
      (2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α₀) ^ 2 +
          scaleBiOInitObjConst J ℓ₁₀ ℓ₂₁ μ₂ α₀ η₀ ηLam₀
            (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ) +
          scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ)
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ) +
          scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₁ ^ 2 +
          scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₂ ^ 2) /
        (K : ℝ) ^ (2 / 7 : ℝ) := by
  rw [bilevel_complexity_random_iterate_eq alg h hidx hidx_unif hidx_indep]
  exact bilevel_complexity_two_sevenths_of_batch alg h hL_min hα₀_pos hα_gt hη₀_pos hη₀_le
    hηLam₀_pos hηLam₀_le hK hbatch hα_eq hηu_eq hηw_eq hηLam_eq

/-- Random-iterate `O(K^{-2/7})` warm-start convergence under `(K^{1/7}, K^{-5/7}, K^{-5/7})` for
all `B ≥ 1`. -/
theorem bilevel_complexity_two_sevenths_warmStart_random_iterate
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {α₀ η₀ ηLam₀ C_u0 C_w0 : ℝ} (hα₀_pos : 0 < α₀) (hα_gt : 2 * ℓ₁₁ / μ₂ < alg.α)
    (hη₀_pos : 0 < η₀)
    (hη₀_le : η₀ ≤ 1 / (primalGapSmoothConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ + 1))
    (hηLam₀_pos : 0 < ηLam₀)
    (hηLam₀_le : ηLam₀ ≤ η₀ / (32 * (J : ℝ) * ((1 / 2 + ℓ₂₁ / μ₂) ^ 2 + 1) + 4))
    {K : ℕ} (hK : 1 ≤ K) {idx : Ω → Fin K} (hidx : Measurable idx)
    (hidx_unif : ∀ k : Fin K, μ.real {ω | idx ω = k} = 1 / (K : ℝ))
    (hidx_indep : Indep (MeasurableSpace.comap idx ⊤) (ℱ (K - 1)) μ)
    (hu₀_warm : ∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ ≤ C_u0 / (K : ℝ) ^ (1 / 7 : ℝ))
    (hw₀_warm : ∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ ≤ C_w0 / (K : ℝ) ^ (1 / 7 : ℝ))
    (hα_eq : alg.α = α₀ * (K : ℝ) ^ (1 / 7 : ℝ))
    (hηu_eq : alg.ηu = η₀ / (K : ℝ) ^ (5 / 7 : ℝ))
    (hηw_eq : alg.ηw = η₀ / (K : ℝ) ^ (5 / 7 : ℝ))
    (hηLam_eq : alg.ηLam = ηLam₀ / (K : ℝ) ^ (5 / 7 : ℝ)) :
    ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam (idx ω).1 ω)‖ ^ 2 ∂μ ≤
      (2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / α₀) ^ 2 +
          scaleBiOInitObjConst J ℓ₁₀ ℓ₂₁ μ₂ α₀ η₀ ηLam₀
            (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ) +
          scaleBiOInitGapConst J ℓ₂₁ μ₂ α₀ η₀ C_u0 C_w0 +
          scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₁ ^ 2 +
          scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ α₀ η₀ ηLam₀ * alg.σ₂ ^ 2) /
        (K : ℝ) ^ (2 / 7 : ℝ) := by
  rw [bilevel_complexity_random_iterate_eq alg h hidx hidx_unif hidx_indep]
  exact bilevel_complexity_two_sevenths_warmStart alg h hL_min hα₀_pos hα_gt hη₀_pos hη₀_le
    hηLam₀_pos hηLam₀_le hK hu₀_warm hw₀_warm hα_eq hηu_eq hηw_eq hηLam_eq

/-- Random-iterate unconditional `O(K^{-1/4})` cold-start convergence under
`(K^{1/8}, K^{-5/8}, K^{-3/4})` with canonical base constants and all batch sizes `B ≥ 1`. -/
theorem bilevel_complexity_one_fourth_coldStart_random_iterate
    (alg : ScaleBiOIterate μ ℱ L₁ L₂ J B Bu Bw)
    {ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ : ℝ} (h : ScaleBiOAssumptions L₁ L₂ ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
    {L_min : ℝ} (hL_min : ∀ l : H₁, L_min ≤ bilevelObj L₁ L₂ l)
    {K : ℕ} (hK : 1 ≤ K) {idx : Ω → Fin K} (hidx : Measurable idx)
    (hidx_unif : ∀ k : Fin K, μ.real {ω | idx ω = k} = 1 / (K : ℝ))
    (hidx_indep : Indep (MeasurableSpace.comap idx ⊤) (ℱ (K - 1)) μ)
    (hα_eq : alg.α = scaleBiOBaseAlpha ℓ₁₁ μ₂ * (K : ℝ) ^ (1 / 8 : ℝ))
    (hηu_eq : alg.ηu = scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / (K : ℝ) ^ (5 / 8 : ℝ))
    (hηw_eq : alg.ηw = scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / (K : ℝ) ^ (5 / 8 : ℝ))
    (hηLam_eq : alg.ηLam = scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / (K : ℝ) ^ (3 / 4 : ℝ)) :
    ∫ ω, ‖gradient (bilevelObj L₁ L₂) (alg.lam (idx ω).1 ω)‖ ^ 2 ∂μ ≤
      (2 * (hypergradGapConst ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ / scaleBiOBaseAlpha ℓ₁₁ μ₂) ^ 2 +
          scaleBiOInitObjConst J ℓ₁₀ ℓ₂₁ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂)
            (scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
            (scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
            (∫ ω, (bilevelObj L₁ L₂ (alg.lam 0 ω) - L_min) ∂μ) +
          scaleBiOInitGapConst J ℓ₂₁ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂)
            (scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.u 0 ω) ∂μ)
            (∫ ω, auxGap L₂ (alg.lam 0 ω) (alg.w 0 ω) ∂μ) +
          scaleBiOVar₁Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂)
            (scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
            (scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) * alg.σ₁ ^ 2 +
          scaleBiOVar₂Const ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂ (scaleBiOBaseAlpha ℓ₁₁ μ₂)
            (scaleBiOBaseInnerStep ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂)
            (scaleBiOBaseOuterStep J ℓ₁₀ ℓ₁₁ ℓ₂₁ ℓ₂₂ μ₂) * alg.σ₂ ^ 2) /
        (K : ℝ) ^ (1 / 4 : ℝ) := by
  rw [bilevel_complexity_random_iterate_eq alg h hidx hidx_unif hidx_indep]
  exact bilevel_complexity_one_fourth_coldStart_base alg h hL_min hK hα_eq hηu_eq hηw_eq hηLam_eq

end RandomIterateBounds

end Papers.arxiv_2406_19976
