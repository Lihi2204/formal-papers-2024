module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Adelman, Cagla Keceli, Alba V.
   Olivares-Nadal, "Thompson Sampling for Infinite-Horizon Discounted Decision Processes",
   arXiv:2405.08253 (v1), https://arxiv.org/abs/2405.08253. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08253.CanonicalSpace

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Infinite-Horizon Discounted Objective Functions and Bellman Verification

This module defines the infinite-horizon expected discounted reward objective `discountedValue0`
($V_{x_0}^{\mu,\theta}(0)$) and period-`n` continuation value `discountedValueFrom`
($V_{x_0}^{\mu,\theta}(n)$) on the canonical adaptive control probability space, together with
conditional continuation values `condValueFrom`, stationary deterministic policy lifts, Bellman
verification (`discountedValue0_le_of_isBellmanOptimal`), attainment by the Bellman-optimal
policy (`discountedValue0_eq_of_constOptimal`), and the period-`n` shifting identity.

## Main declarations

* `Papers.«arxiv-2405.08253».discountedValue0`, `Papers.«arxiv-2405.08253».discountedValueFrom`:
  expected infinite-horizon discounted rewards from period `0` and period `n`.
* `Papers.«arxiv-2405.08253».condValueFrom`: conditional continuation value given a period-`n`
  history `H_n`.
* `Papers.«arxiv-2405.08253».stationaryPolicy`: lift of a measurable admissible stationary
  deterministic policy family `P → 𝒳 → 𝒰` to a `RandomizedPolicy`.
* `Papers.«arxiv-2405.08253».discountedValueFrom_le_integral_optimalValue`,
  `Papers.«arxiv-2405.08253».discountedValueFrom_eq_integral_optimalValue_of_constOptimal`,
  `Papers.«arxiv-2405.08253».optimalValue_eq_iSup_discountedValue0`: Bellman verification and policy
  optimality.

## Source correspondence

* `Thompson-Sampling.tex` (`arXiv:2405.08253v4`):
  Section 3.2.3 (Objective Function: Equations `V(0)`, `V(n)`, `v(x)`) and Section 5.2
  (Equation `shifting`).

-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2405_08253

section DiscountedValues

variable {𝒳 𝒰 P : Type*}
  [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
  [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]
  (M : ParametricMDP 𝒳 𝒰 P)

/-- Pathwise discounted reward series starting from period `n`: `∑' k, β ^ k * R_{k + n}`. -/
noncomputable def discountedTail (β : ℝ) (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ :=
  ∑' k : ℕ, β ^ k * (rewardVar (k + n) ω : ℝ)

/-- Definitional formula for `discountedTail`. -/
theorem discountedTail_def (β : ℝ) (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    discountedTail M β n ω = ∑' k : ℕ, β ^ k * (rewardVar (k + n) ω : ℝ) := by rfl

/-- Summability of the discounted reward series on every sample path for `0 ≤ β < 1`. -/
theorem summable_discountedTail {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ)
    (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    Summable (fun k : ℕ ↦ β ^ k * (rewardVar (k + n) ω : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hβ0 k)
    (M.Rset_nonneg _ (rewardVar (k + n) ω).2)) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M.rewardBound)
  exact mul_le_mul_of_nonneg_left (M.coe_le_rewardBound _) (pow_nonneg hβ0 k)

/-- Nonnegativity of `discountedTail` for `0 ≤ β`. -/
theorem discountedTail_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    0 ≤ discountedTail M β n ω :=
  tsum_nonneg fun k ↦ mul_nonneg (pow_nonneg hβ0 k) (M.Rset_nonneg _ (rewardVar (k + n) ω).2)

/-- Uniform upper bound `M.rewardBound / (1 - β)` on `discountedTail` for `0 ≤ β < 1`. -/
theorem discountedTail_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ)
    (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    discountedTail M β n ω ≤ M.rewardBound / (1 - β) := by
  calc discountedTail M β n ω
      ≤ ∑' k : ℕ, β ^ k * M.rewardBound :=
        (summable_discountedTail M hβ0 hβ1 n ω).tsum_le_tsum
          (fun k ↦ mul_le_mul_of_nonneg_left (M.coe_le_rewardBound _) (pow_nonneg hβ0 k))
          ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M.rewardBound)
    _ = (∑' k : ℕ, β ^ k) * M.rewardBound := tsum_mul_right
    _ = (1 - β)⁻¹ * M.rewardBound := by rw [tsum_geometric_of_lt_one hβ0 hβ1]
    _ = M.rewardBound / (1 - β) := by rw [div_eq_inv_mul]

/-- Uniform norm bound `‖discountedTail M β n ω‖ ≤ M.rewardBound / (1 - β)` for `0 ≤ β < 1`. -/
theorem norm_discountedTail_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ)
    (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    ‖discountedTail M β n ω‖ ≤ M.rewardBound / (1 - β) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (discountedTail_nonneg M hβ0 n ω)]
  exact discountedTail_le M hβ0 hβ1 n ω

/-- Measurability of `discountedTail M β n` on `SampleSpace`. -/
@[fun_prop] theorem measurable_discountedTail (β : ℝ) (n : ℕ) :
    Measurable (discountedTail M β n) := by
  have hterm : ∀ k : ℕ, Measurable (fun ω : SampleSpace 𝒳 𝒰 P M.Rset ↦
      β ^ k * (rewardVar (k + n) ω : ℝ)) := fun k ↦
    measurable_const.mul (continuous_subtype_val.measurable.comp (measurable_rewardVar (k + n)))
  exact Measurable.tsum hterm

/-- Integrability of `discountedTail M β n` under any probability measure on `SampleSpace`. -/
theorem integrable_discountedTail {Q : Measure (SampleSpace 𝒳 𝒰 P M.Rset)} [IsProbabilityMeasure Q]
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    Integrable (discountedTail M β n) Q :=
  (integrable_const (M.rewardBound / (1 - β))).mono'
    (measurable_discountedTail M β n).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ norm_discountedTail_le M hβ0 hβ1 n ω)

/-- One-step decomposition of `discountedTail M β n`:
`discountedTail M β n ω = R_n(ω) + β * discountedTail M β (n + 1) ω`. -/
theorem discountedTail_succ {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ)
    (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    discountedTail M β n ω = (rewardVar n ω : ℝ) + β * discountedTail M β (n + 1) ω := by
  rw [discountedTail_def, (summable_discountedTail M hβ0 hβ1 n ω).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, zero_add, pow_succ', mul_assoc, discountedTail_def, tsum_mul_left]
  congr 2; exact tsum_congr fun k ↦ by ring_nf

/-- Expected discounted reward starting from period `0`:
`V_{x_0}^{\mu,\theta}(0) = \mathbb{E}_{x_0}^{\mu,\theta}[\sum_{t=0}^\infty \beta^t R_t]`. -/
noncomputable def discountedValue0 (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    (β : ℝ) (x₀ : 𝒳) : ℝ :=
  ∫ ω, discountedTail M β 0 ω ∂trajMeasure M π μ θ x₀

/-- Definitional formula for `discountedValue0`. -/
theorem discountedValue0_def (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    (β : ℝ) (x₀ : 𝒳) :
    discountedValue0 M π μ θ β x₀ = ∫ ω, discountedTail M β 0 ω ∂trajMeasure M π μ θ x₀ := by rfl

/-- Expected discounted continuation value starting from period `n`:
`V_{x_0}^{\mu,\theta}(n) = \mathbb{E}_{x_0}^{\mu,\theta}[\sum_{t=n}^\infty \beta^{t-n} R_t]`. -/
noncomputable def discountedValueFrom (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    (β : ℝ) (x₀ : 𝒳) (n : ℕ) : ℝ :=
  ∫ ω, discountedTail M β n ω ∂trajMeasure M π μ θ x₀

/-- Definitional formula for `discountedValueFrom`. -/
theorem discountedValueFrom_def (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    (β : ℝ) (x₀ : 𝒳) (n : ℕ) :
    discountedValueFrom M π μ θ β x₀ n =
      ∫ ω, discountedTail M β n ω ∂trajMeasure M π μ θ x₀ := by rfl

/-- At `n = 0`, `discountedValueFrom` coincides with `discountedValue0`. -/
@[simp, grind =] theorem discountedValueFrom_zero (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) (β : ℝ) (x₀ : 𝒳) :
    discountedValueFrom M π μ θ β x₀ 0 = discountedValue0 M π μ θ β x₀ := by rfl

/-- Conditional continuation value given a period-`n` history `h : History 𝒳 𝒰 P M.Rset n`. -/
noncomputable def condValueFrom (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    (β : ℝ) (n : ℕ) (h : History 𝒳 𝒰 P M.Rset n) : ℝ :=
  ∫ ω, discountedTail M β n ω ∂trajFromHistory M π μ θ n h

/-- Definitional formula for `condValueFrom`. -/
theorem condValueFrom_def (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    (β : ℝ) (n : ℕ) (h : History 𝒳 𝒰 P M.Rset n) :
    condValueFrom M π μ θ β n h = ∫ ω, discountedTail M β n ω ∂trajFromHistory M π μ θ n h := by rfl

/-- At `n = 0`, `condValueFrom` evaluated at `(Fin.elim0, x₀)` equals `discountedValue0`. -/
theorem condValueFrom_zero (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    (β : ℝ) (x₀ : 𝒳) :
    condValueFrom M π μ θ β 0 (Fin.elim0, x₀) = discountedValue0 M π μ θ β x₀ := by
  rw [condValueFrom_def, discountedValue0_def, trajFromHistory_zero_apply]

/-- Uniform bounds `0 ≤ condValueFrom ≤ M.rewardBound / (1 - β)` for `0 ≤ β < 1`. -/
theorem condValueFrom_nonneg (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    {β : ℝ} (hβ0 : 0 ≤ β) (n : ℕ) (h : History 𝒳 𝒰 P M.Rset n) :
    0 ≤ condValueFrom M π μ θ β n h :=
  integral_nonneg fun ω ↦ discountedTail_nonneg M hβ0 n ω

/-- Uniform upper bound on `condValueFrom` for `0 ≤ β < 1`. -/
theorem condValueFrom_le (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) (h : History 𝒳 𝒰 P M.Rset n) :
    condValueFrom M π μ θ β n h ≤ M.rewardBound / (1 - β) := by
  calc condValueFrom M π μ θ β n h
      ≤ ∫ _, M.rewardBound / (1 - β) ∂trajFromHistory M π μ θ n h :=
        integral_mono (integrable_discountedTail M hβ0 hβ1 n) (integrable_const _)
          (discountedTail_le M hβ0 hβ1 n)
    _ = M.rewardBound / (1 - β) := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Uniform bounds `0 ≤ discountedValueFrom ≤ M.rewardBound / (1 - β)` for `0 ≤ β < 1`. -/
theorem discountedValueFrom_nonneg (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    {β : ℝ} (hβ0 : 0 ≤ β) (x₀ : 𝒳) (n : ℕ) :
    0 ≤ discountedValueFrom M π μ θ β x₀ n :=
  integral_nonneg fun ω ↦ discountedTail_nonneg M hβ0 n ω

/-- Uniform upper bound on `discountedValueFrom` for `0 ≤ β < 1`. -/
theorem discountedValueFrom_le (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x₀ : 𝒳) (n : ℕ) :
    discountedValueFrom M π μ θ β x₀ n ≤ M.rewardBound / (1 - β) := by
  calc discountedValueFrom M π μ θ β x₀ n
      ≤ ∫ _, M.rewardBound / (1 - β) ∂trajMeasure M π μ θ x₀ :=
        integral_mono (integrable_discountedTail M hβ0 hβ1 n) (integrable_const _)
          (discountedTail_le M hβ0 hβ1 n)
    _ = M.rewardBound / (1 - β) := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Interchange of expectation and infinite series in `discountedValueFrom`. -/
theorem discountedValueFrom_eq_tsum_integral (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x₀ : 𝒳) (n : ℕ) :
    discountedValueFrom M π μ θ β x₀ n =
      ∑' k : ℕ, β ^ k * ∫ ω, (rewardVar (k + n) ω : ℝ) ∂trajMeasure M π μ θ x₀ := by
  let Q := trajMeasure M π μ θ x₀
  have hint : ∀ k : ℕ, Integrable (fun ω : SampleSpace 𝒳 𝒰 P M.Rset ↦
      β ^ k * (rewardVar (k + n) ω : ℝ)) Q := fun k ↦
    (integrable_const (β ^ k * M.rewardBound)).mono'
      (measurable_const.mul (continuous_subtype_val.measurable.comp
        (measurable_rewardVar (k + n)))).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hβ0 k)
          (M.Rset_nonneg _ (rewardVar (k + n) ω).2))]
        exact mul_le_mul_of_nonneg_left (M.coe_le_rewardBound _) (pow_nonneg hβ0 k))
  have hsum : Summable (fun k : ℕ ↦
      ∫ ω, ‖β ^ k * (rewardVar (k + n) ω : ℝ)‖ ∂Q) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M.rewardBound)
    calc ∫ ω, ‖β ^ k * (rewardVar (k + n) ω : ℝ)‖ ∂Q
        ≤ ∫ _, β ^ k * M.rewardBound ∂Q :=
          integral_mono (hint k).norm (integrable_const _) fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hβ0 k)
              (M.Rset_nonneg _ (rewardVar (k + n) ω).2))]
            exact mul_le_mul_of_nonneg_left (M.coe_le_rewardBound _) (pow_nonneg hβ0 k)
      _ = β ^ k * M.rewardBound := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [discountedValueFrom_def]
  simp_rw [discountedTail_def]
  change ∫ ω, ∑' k : ℕ, β ^ k * (rewardVar (k + n) ω : ℝ) ∂Q =
    ∑' k : ℕ, β ^ k * ∫ ω, (rewardVar (k + n) ω : ℝ) ∂Q
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  exact tsum_congr fun k ↦ integral_const_mul (β ^ k) _

/-- Tower property relating `discountedValueFrom` and `condValueFrom`. -/
theorem integral_condValueFrom_historyProj (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (x₀ : 𝒳) (n : ℕ) :
    ∫ ω, condValueFrom M π μ θ β n (historyProj n ω) ∂trajMeasure M π μ θ x₀ =
      discountedValueFrom M π μ θ β x₀ n :=
  (integral_trajMeasure_eq_integral_trajFromHistory M π μ θ x₀ n
    (integrable_discountedTail M hβ0 hβ1 n)).symm

/-- Measurability of `condValueFrom` as a function of the history `h`. -/
@[fun_prop] theorem measurable_condValueFrom (π : PosteriorRule M) (μ : RandomizedPolicy M) (θ : P)
    (β : ℝ) (n : ℕ) :
    Measurable (condValueFrom M π μ θ β n) :=
  (measurable_discountedTail M β n).stronglyMeasurable.integral_kernel.measurable

private lemma measurable_snocHistory (n : ℕ) :
    Measurable (fun p : History 𝒳 𝒰 P M.Rset n × (P × 𝒰 × ↥M.Rset × 𝒳) ↦
      ((Fin.snoc p.1.1 (p.1.2, p.2.1, p.2.2.1, p.2.2.2.1), p.2.2.2.2) :
        History 𝒳 𝒰 P M.Rset (n + 1))) := by
  refine (Measurable.of_eval fun j ↦ Fin.lastCases ?_ (fun i ↦ ?_) j).prodMk
    measurable_snd.snd.snd.snd
  · simp only [Fin.snoc_last]
    exact measurable_fst.snd.prodMk (measurable_snd.fst.prodMk
      (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.fst))
  · simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply i).comp measurable_fst.fst

/-- One-step Bellman expansion of `condValueFrom M π μ θ β n h` via `periodKernel`. -/
theorem condValueFrom_eq_integral_periodKernel (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) (h : History 𝒳 𝒰 P M.Rset n) :
    condValueFrom M π μ θ β n h =
      ∫ z : P × 𝒰 × ↥M.Rset × 𝒳,
        ((z.2.2.1 : ℝ) + β * condValueFrom M π μ θ β (n + 1)
          (Fin.snoc h.1 (h.2, z.1, z.2.1, z.2.2.1), z.2.2.2))
        ∂periodKernel M π μ θ n h := by
  let Q := trajFromHistory M π μ θ n h
  have hdecomp : condValueFrom M π μ θ β n h =
      ∫ ω, (rewardVar n ω : ℝ) ∂Q + β * ∫ ω, discountedTail M β (n + 1) ω ∂Q := by
    rw [condValueFrom_def]
    have h1 : Integrable (fun ω : SampleSpace 𝒳 𝒰 P M.Rset ↦ (rewardVar n ω : ℝ)) Q :=
      (integrable_const M.rewardBound).mono'
        (continuous_subtype_val.measurable.comp (measurable_rewardVar n)).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ M.abs_coe_le_rewardBound _)
    have h2 : Integrable (fun ω ↦ β * discountedTail M β (n + 1) ω) Q :=
      (integrable_discountedTail M hβ0 hβ1 (n + 1)).const_mul β
    calc ∫ ω, discountedTail M β n ω ∂Q
        = ∫ ω, ((rewardVar n ω : ℝ) + β * discountedTail M β (n + 1) ω) ∂Q :=
          integral_congr_ae (ae_of_all _ (discountedTail_succ M hβ0 hβ1 n))
      _ = ∫ ω, (rewardVar n ω : ℝ) ∂Q + ∫ ω, β * discountedTail M β (n + 1) ω ∂Q :=
          integral_add h1 h2
      _ = ∫ ω, (rewardVar n ω : ℝ) ∂Q + β * ∫ ω, discountedTail M β (n + 1) ω ∂Q := by
          rw [integral_const_mul]
  have hr : ∫ ω, (rewardVar n ω : ℝ) ∂Q =
      ∫ z : P × 𝒰 × ↥M.Rset × 𝒳, (z.2.2.1 : ℝ) ∂periodKernel M π μ θ n h := by
    let g : History 𝒳 𝒰 P M.Rset n → P × 𝒰 × ↥M.Rset × 𝒳 → ℝ := fun _ z ↦ (z.2.2.1 : ℝ)
    have hg : Measurable (Function.uncurry g) :=
      continuous_subtype_val.measurable.comp measurable_snd.snd.snd.fst
    have hstep := integral_one_step_eq_integral_periodKernel_trajFromHistory M π μ θ
      (le_rfl : n ≤ n) h hg.stronglyMeasurable
      ⟨M.rewardBound, fun _ z ↦ M.abs_coe_le_rewardBound z.2.2.1⟩
    have hconst : ∫ ω, ∫ z, (z.2.2.1 : ℝ) ∂periodKernel M π μ θ n (historyProj n ω) ∂Q =
        ∫ z : P × 𝒰 × ↥M.Rset × 𝒳, (z.2.2.1 : ℝ) ∂periodKernel M π μ θ n h := by
      have hae : (fun ω ↦ ∫ z, (z.2.2.1 : ℝ) ∂periodKernel M π μ θ n (historyProj n ω)) =ᵐ[Q]
          fun _ ↦ ∫ z, (z.2.2.1 : ℝ) ∂periodKernel M π μ θ n h := by
        filter_upwards [trajFromHistory_historyProj_ae M π μ θ n h] with ω hω
        rw [hω]
      rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact hstep.trans hconst
  have htail : ∫ ω, discountedTail M β (n + 1) ω ∂Q =
      ∫ z : P × 𝒰 × ↥M.Rset × 𝒳,
        condValueFrom M π μ θ β (n + 1) (Fin.snoc h.1 (h.2, z.1, z.2.1, z.2.2.1), z.2.2.2)
        ∂periodKernel M π μ θ n h := by
    rw [integral_trajFromHistory_eq_integral_trajFromHistory M π μ θ (Nat.le_succ n) h
      (integrable_discountedTail M hβ0 hβ1 (n + 1))]
    change ∫ ω, condValueFrom M π μ θ β (n + 1) (historyProj (n + 1) ω) ∂Q = _
    let g : History 𝒳 𝒰 P M.Rset n → P × 𝒰 × ↥M.Rset × 𝒳 → ℝ := fun h' z ↦
      condValueFrom M π μ θ β (n + 1) (Fin.snoc h'.1 (h'.2, z.1, z.2.1, z.2.2.1), z.2.2.2)
    have hg : Measurable (Function.uncurry g) :=
      (measurable_condValueFrom M π μ θ β (n + 1)).comp (measurable_snocHistory M n)
    have hB : ∃ C : ℝ, ∀ h' z, |g h' z| ≤ C :=
      ⟨M.rewardBound / (1 - β), fun h' z ↦ by
        rw [abs_of_nonneg (condValueFrom_nonneg M π μ θ hβ0 _ _)]
        exact condValueFrom_le M π μ θ hβ0 hβ1 _ _⟩
    have hstep : ∫ ω, condValueFrom M π μ θ β (n + 1) (historyProj (n + 1) ω) ∂Q =
        ∫ ω, ∫ z, g (historyProj n ω) z ∂periodKernel M π μ θ n (historyProj n ω) ∂Q := by
      have hheq : ∀ ω, condValueFrom M π μ θ β (n + 1) (historyProj (n + 1) ω) =
          g (historyProj n ω) (paramVar n ω, controlVar n ω, rewardVar n ω, stateVar (n + 1) ω) :=
        fun ω ↦ by
          simp only [historyProj_succ, g, historyProj_eq_snd, stateVar_apply, paramVar_apply,
            controlVar_apply, rewardVar_apply]
      simp_rw [hheq]
      exact integral_one_step_eq_integral_periodKernel_trajFromHistory M π μ θ (le_rfl : n ≤ n)
        h hg.stronglyMeasurable hB
    rw [hstep]
    have hae : (fun ω ↦ ∫ z, g (historyProj n ω) z ∂periodKernel M π μ θ n (historyProj n ω)) =ᵐ[Q]
        fun _ ↦ ∫ z, g h z ∂periodKernel M π μ θ n h := by
      filter_upwards [trajFromHistory_historyProj_ae M π μ θ n h] with ω hω
      rw [hω]
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hint_r : Integrable (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦ (z.2.2.1 : ℝ))
      (periodKernel M π μ θ n h) :=
    (integrable_const M.rewardBound).mono'
      (Measurable.aestronglyMeasurable (continuous_subtype_val.measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
      (ae_of_all _ fun z ↦ M.abs_coe_le_rewardBound z.2.2.1)
  have hint_tail : Integrable (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦
      β * condValueFrom M π μ θ β (n + 1)
        (Fin.snoc h.1 (h.2, z.1, z.2.1, z.2.2.1), z.2.2.2)) (periodKernel M π μ θ n h) := by
    have hsnoc : Measurable (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦
        ((Fin.snoc h.1 (h.2, z.1, z.2.1, z.2.2.1), z.2.2.2) : History 𝒳 𝒰 P M.Rset (n + 1))) :=
      (measurable_snocHistory M n).comp (measurable_const.prodMk measurable_id)
    refine (integrable_const (β * (M.rewardBound / (1 - β)))).mono'
      (measurable_const.mul ((measurable_condValueFrom M π μ θ β (n + 1)).comp
        hsnoc)).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hβ0 (condValueFrom_nonneg M π μ θ hβ0 _ _))]
    exact mul_le_mul_of_nonneg_left (condValueFrom_le M π μ θ hβ0 hβ1 _ _) hβ0
  rw [hdecomp, hr, htail, ← integral_const_mul, ← integral_add hint_r hint_tail]

/-- Lift a measurable admissible stationary deterministic policy family `μ_det : P → 𝒳 → 𝒰` to
a `RandomizedPolicy M`. -/
@[expose] noncomputable def stationaryPolicy (μ_det : P → 𝒳 → 𝒰)
    (h_meas : ∀ γ, Measurable (μ_det γ)) (h_adm : ∀ γ x, μ_det γ x ∈ M.admissible x) :
    RandomizedPolicy M where
  kernel _ := Kernel.deterministic
    (fun p : History 𝒳 𝒰 P M.Rset _ × P ↦ μ_det p.2 p.1.2)
    (by
      have hm : Measurable (Function.uncurry μ_det) := measurable_from_prod_countable_right h_meas
      exact hm.comp (measurable_snd.prodMk measurable_fst.snd))
  isMarkovKernel _ := inferInstance
  admissible_ae _ h γ := by
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (measurableSet_admissible M h.2),
      Set.indicator_of_mem (h_adm γ h.2)]
    rfl

/-- Evaluation of `stationaryPolicy` at `(h, γ)` is the Dirac mass at `μ_det γ h.2`. -/
@[simp, grind =] theorem stationaryPolicy_kernel_apply (μ_det : P → 𝒳 → 𝒰)
    (h_meas : ∀ γ, Measurable (μ_det γ)) (h_adm : ∀ γ x, μ_det γ x ∈ M.admissible x)
    (t : ℕ) (h : History 𝒳 𝒰 P M.Rset t) (γ : P) :
    (stationaryPolicy M μ_det h_meas h_adm).kernel t (h, γ) = Measure.dirac (μ_det γ h.2) := by
  rw [stationaryPolicy, Kernel.deterministic_apply]

/-- Finite-horizon Bellman upper bound: for any admissible policy `μ` and Bellman-optimal
`(ν, μ_opt)`, `condValueFrom M π μ θ β n h ≤ ν θ h.2 + β ^ K * (M.rewardBound / (1 - β))`. -/
theorem condValueFrom_le_optimalValue_add_geom (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) :
    ∀ (K n : ℕ) (h : History 𝒳 𝒰 P M.Rset n),
      condValueFrom M π μ θ β n h ≤ ν θ h.2 + β ^ K * (M.rewardBound / (1 - β)) := by
  intro K
  induction K with
  | zero =>
    intro n h
    rw [pow_zero, one_mul]
    linarith [condValueFrom_le M π μ θ hβ0 hβ1 n h, hopt.value_nonneg hβ0 hβ1 θ h.2]
  | succ K ih =>
    intro n h
    rw [condValueFrom_eq_integral_periodKernel M π μ θ hβ0 hβ1 n h]
    let g : P × 𝒰 × ↥M.Rset × 𝒳 → ℝ := fun z ↦
      (z.2.2.1 : ℝ) + β * condValueFrom M π μ θ β (n + 1)
        (Fin.snoc h.1 (h.2, z.1, z.2.1, z.2.2.1), z.2.2.2)
    have hg_meas : Measurable g := by
      have hsnoc : Measurable (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦
          ((Fin.snoc h.1 (h.2, z.1, z.2.1, z.2.2.1), z.2.2.2) : History 𝒳 𝒰 P M.Rset (n + 1))) :=
        (measurable_snocHistory M n).comp (measurable_const.prodMk measurable_id)
      have hm2 : Measurable (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦
          condValueFrom M π μ θ β (n + 1)
            (Fin.snoc h.1 (h.2, z.1, z.2.1, z.2.2.1), z.2.2.2)) :=
        (measurable_condValueFrom M π μ θ β (n + 1)).comp hsnoc
      exact (continuous_subtype_val.measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).add (hm2.const_mul β)
    have hg_bdd : ∃ C : ℝ, ∀ z, |g z| ≤ C := by
      refine ⟨M.rewardBound + β * (M.rewardBound / (1 - β)), fun z ↦ ?_⟩
      have h0 : 0 ≤ g z := add_nonneg (M.Rset_nonneg _ z.2.2.1.2)
        (mul_nonneg hβ0 (condValueFrom_nonneg M π μ θ hβ0 _ _))
      rw [abs_of_nonneg h0]
      exact add_le_add (M.coe_le_rewardBound z.2.2.1)
        (mul_le_mul_of_nonneg_left (condValueFrom_le M π μ θ hβ0 hβ1 _ _) hβ0)
    rw [integral_periodKernel_real M π μ θ n h hg_meas hg_bdd]
    have h_inner : ∀ γ u, u ∈ M.admissible h.2 →
        (∫ r : ↥M.Rset, ∫ x' : 𝒳,
            ((r : ℝ) + β * condValueFrom M π μ θ β (n + 1)
              (Fin.snoc h.1 (h.2, γ, u, r), x'))
            ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u)) ≤
          ν θ h.2 + β ^ (K + 1) * (M.rewardBound / (1 - β)) := by
      intro γ u hu
      have h_step_x : ∀ r : ↥M.Rset,
          (∫ x' : 𝒳, ((r : ℝ) + β * condValueFrom M π μ θ β (n + 1)
              (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂M.transitionKernel θ (h.2, u)) ≤
            (r : ℝ) + β * ∫ x' : 𝒳, ν θ x' ∂M.transitionKernel θ (h.2, u) +
              β ^ (K + 1) * (M.rewardBound / (1 - β)) := by
        intro r
        let T := M.transitionKernel θ (h.2, u)
        have h_int_cv : Integrable (fun x' ↦
            condValueFrom M π μ θ β (n + 1) (Fin.snoc h.1 (h.2, γ, u, r), x')) T := by
          have hmeas_x : Measurable (fun x' : 𝒳 ↦
              ((Fin.snoc h.1 (h.2, γ, u, r), x') : History 𝒳 𝒰 P M.Rset (n + 1))) :=
            measurable_const.prodMk measurable_id
          refine (integrable_const (M.rewardBound / (1 - β))).mono'
            ((measurable_condValueFrom M π μ θ β (n + 1)).comp hmeas_x).aestronglyMeasurable
            (ae_of_all _ fun x' ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (condValueFrom_nonneg M π μ θ hβ0 _ _)]
          exact condValueFrom_le M π μ θ hβ0 hβ1 _ _
        have h_int_ν : Integrable (ν θ) T := by
          obtain ⟨C, hC⟩ := hopt.ν_bdd θ
          refine (integrable_const C).mono' (hopt.ν_measurable θ).aestronglyMeasurable
            (ae_of_all _ fun x' ↦ ?_)
          rw [Real.norm_eq_abs]; exact hC x'
        rw [integral_add (integrable_const _) (h_int_cv.const_mul β),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
        have h_mono : ∫ x', condValueFrom M π μ θ β (n + 1)
              (Fin.snoc h.1 (h.2, γ, u, r), x') ∂T ≤
            ∫ x', (ν θ x' + β ^ K * (M.rewardBound / (1 - β))) ∂T :=
          integral_mono h_int_cv (h_int_ν.add (integrable_const _)) fun x' ↦ ih (n + 1) _
        rw [integral_add h_int_ν (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul] at h_mono
        calc (r : ℝ) + β * ∫ x', condValueFrom M π μ θ β (n + 1)
                (Fin.snoc h.1 (h.2, γ, u, r), x') ∂T
            ≤ (r : ℝ) + β * ((∫ x', ν θ x' ∂T) + β ^ K * (M.rewardBound / (1 - β))) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left h_mono hβ0)
          _ = (r : ℝ) + β * ∫ x', ν θ x' ∂T + β ^ (K + 1) * (M.rewardBound / (1 - β)) := by
              rw [pow_succ']; ring
      let R := M.rewardKernel θ (h.2, u)
      have h_int_r : Integrable (fun r : ↥M.Rset ↦
          ∫ x' : 𝒳, ((r : ℝ) + β * condValueFrom M π μ θ β (n + 1)
            (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂M.transitionKernel θ (h.2, u)) R := by
        refine (integrable_const (M.rewardBound + β * (M.rewardBound / (1 - β)))).mono' ?_
          (ae_of_all _ fun r ↦ ?_)
        · have hsnoc_r : Measurable (fun p : ↥M.Rset × 𝒳 ↦
              ((Fin.snoc h.1 (h.2, γ, u, p.1), p.2) : History 𝒳 𝒰 P M.Rset (n + 1))) :=
            (measurable_snocHistory M n).comp
              (measurable_const.prodMk (measurable_const.prodMk
                (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))))
          have hunc : Measurable (Function.uncurry fun (r : ↥M.Rset) (x' : 𝒳) ↦
              (r : ℝ) + β * condValueFrom M π μ θ β (n + 1)
                (Fin.snoc h.1 (h.2, γ, u, r), x')) :=
            (continuous_subtype_val.measurable.comp measurable_fst).add
              (measurable_const.mul ((measurable_condValueFrom M π μ θ β (n + 1)).comp hsnoc_r))
          exact (hunc.stronglyMeasurable.integral_kernel_prod_right
            (κ := Kernel.const ↥M.Rset (M.transitionKernel θ (h.2, u)))).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x' ↦
            add_nonneg (M.Rset_nonneg _ r.2)
              (mul_nonneg hβ0 (condValueFrom_nonneg M π μ θ hβ0 _ _)))]
          calc ∫ x', ((r : ℝ) + β * condValueFrom M π μ θ β (n + 1)
                  (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂M.transitionKernel θ (h.2, u)
              ≤ ∫ _ : 𝒳, (M.rewardBound + β * (M.rewardBound / (1 - β)))
                  ∂M.transitionKernel θ (h.2, u) :=
                integral_mono
                  ((integrable_const (M.rewardBound + β * (M.rewardBound / (1 - β)))).mono'
                    ?_ (ae_of_all _ fun x' ↦ ?_))
                  (integrable_const _) fun x' ↦ add_le_add (M.coe_le_rewardBound r)
                    (mul_le_mul_of_nonneg_left (condValueFrom_le M π μ θ hβ0 hβ1 _ _) hβ0)
            _ = M.rewardBound + β * (M.rewardBound / (1 - β)) := by
                rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
          · have hmx : Measurable (fun x' : 𝒳 ↦
                ((Fin.snoc h.1 (h.2, γ, u, r), x') : History 𝒳 𝒰 P M.Rset (n + 1))) :=
              measurable_const.prodMk measurable_id
            exact (measurable_const.add (measurable_const.mul
              ((measurable_condValueFrom M π μ θ β (n + 1)).comp hmx))).aestronglyMeasurable
          · rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (M.Rset_nonneg _ r.2)
              (mul_nonneg hβ0 (condValueFrom_nonneg M π μ θ hβ0 _ _)))]
            exact add_le_add (M.coe_le_rewardBound r)
              (mul_le_mul_of_nonneg_left (condValueFrom_le M π μ θ hβ0 hβ1 _ _) hβ0)
      have h_int_val : Integrable (fun r : ↥M.Rset ↦ (r : ℝ)) R :=
        (integrable_const M.rewardBound).mono'
          (Measurable.aestronglyMeasurable continuous_subtype_val.measurable)
          (ae_of_all _ M.abs_coe_le_rewardBound)
      have h_int_rhs_r : Integrable (fun r : ↥M.Rset ↦
          (r : ℝ) + β * (∫ x', ν θ x' ∂M.transitionKernel θ (h.2, u)) +
            β ^ (K + 1) * (M.rewardBound / (1 - β))) R :=
        (h_int_val.add (integrable_const _)).add (integrable_const _)
      calc ∫ r : ↥M.Rset, ∫ x' : 𝒳,
              ((r : ℝ) + β * condValueFrom M π μ θ β (n + 1)
                (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂M.transitionKernel θ (h.2, u) ∂R
          ≤ ∫ r : ↥M.Rset, ((r : ℝ) + β * (∫ x', ν θ x' ∂M.transitionKernel θ (h.2, u)) +
              β ^ (K + 1) * (M.rewardBound / (1 - β))) ∂R :=
            integral_mono h_int_r h_int_rhs_r h_step_x
        _ = M.expectedReward θ h.2 u + β * ∫ x', ν θ x' ∂M.transitionKernel θ (h.2, u) +
              β ^ (K + 1) * (M.rewardBound / (1 - β)) := by
            rw [integral_add (f := fun r : ↥M.Rset ↦ (r : ℝ) +
                  β * ∫ x', ν θ x' ∂M.transitionKernel θ (h.2, u))
                (g := fun _ : ↥M.Rset ↦ β ^ (K + 1) * (M.rewardBound / (1 - β)))
                (h_int_val.add (integrable_const _)) (integrable_const _),
              integral_add (f := fun r : ↥M.Rset ↦ (r : ℝ))
                (g := fun _ : ↥M.Rset ↦ β * ∫ x', ν θ x' ∂M.transitionKernel θ (h.2, u))
                h_int_val (integrable_const _),
              integral_const, probReal_univ, smul_eq_mul, one_mul,
              integral_const, probReal_univ, smul_eq_mul, one_mul,
              ← M.expectedReward_eq_integral_rewardKernel θ h.2 u]
        _ = M.bellmanEval θ β (ν θ) h.2 u + β ^ (K + 1) * (M.rewardBound / (1 - β)) := by
            rw [M.bellmanEval_def]
        _ ≤ ν θ h.2 + β ^ (K + 1) * (M.rewardBound / (1 - β)) :=
            add_le_add (hopt.bellman_le θ h.2 u hu) le_rfl
    let C₀ := M.rewardBound + β * (M.rewardBound / (1 - β))
    have h_int_u : ∀ γ, Integrable (fun u : 𝒰 ↦ ∫ r : ↥M.Rset, ∫ x' : 𝒳,
        ((r : ℝ) + β * condValueFrom M π μ θ β (n + 1)
          (Fin.snoc h.1 (h.2, γ, u, r), x'))
        ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u)) (μ.kernel n (h, γ)) := by
      intro γ
      refine (integrable_const C₀).mono' ?_ (ae_of_all _ fun u ↦ ?_)
      · have hsnoc_u : Measurable (fun p : (𝒰 × ↥M.Rset) × 𝒳 ↦
            ((Fin.snoc h.1 (h.2, γ, p.1.1, p.1.2), p.2) : History 𝒳 𝒰 P M.Rset (n + 1))) :=
          (measurable_snocHistory M n).comp
            (f := fun p : (𝒰 × ↥M.Rset) × 𝒳 ↦ (h, (γ, p.1.1, p.1.2, p.2)))
            (measurable_const.prodMk (measurable_const.prodMk
              (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))))
        have hunc1 : Measurable (Function.uncurry fun (p : 𝒰 × ↥M.Rset) (x' : 𝒳) ↦
            (p.2 : ℝ) + β * condValueFrom M π μ θ β (n + 1)
              (Fin.snoc h.1 (h.2, γ, p.1, p.2), x')) :=
          (continuous_subtype_val.measurable.comp measurable_fst.snd).add
            (measurable_const.mul ((measurable_condValueFrom M π μ θ β (n + 1)).comp hsnoc_u))
        let κ₂ : Kernel (𝒰 × ↥M.Rset) 𝒳 :=
          ((M.transitionKernel θ).comap (fun u : 𝒰 ↦ (h.2, u))
            (measurable_const.prodMk measurable_id)).comap
            (Prod.fst : 𝒰 × ↥M.Rset → 𝒰) measurable_fst
        have hunc2 : Measurable (Function.uncurry fun (u : 𝒰) (r : ↥M.Rset) ↦
            ∫ x' : 𝒳, ((r : ℝ) + β * condValueFrom M π μ θ β (n + 1)
              (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂M.transitionKernel θ (h.2, u)) :=
          (hunc1.stronglyMeasurable.integral_kernel_prod_right (κ := κ₂)).measurable
        let κ₁ : Kernel 𝒰 ↥M.Rset :=
          (M.rewardKernel θ).comap (fun u : 𝒰 ↦ (h.2, u)) (measurable_const.prodMk measurable_id)
        exact (hunc2.stronglyMeasurable.integral_kernel_prod_right (κ := κ₁)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun r ↦ integral_nonneg fun x' ↦
          add_nonneg (M.Rset_nonneg _ r.2)
            (mul_nonneg hβ0 (condValueFrom_nonneg M π μ θ hβ0 _ _)))]
        calc ∫ r : ↥M.Rset, ∫ x' : 𝒳, ((r : ℝ) + β * condValueFrom M π μ θ β (n + 1)
                (Fin.snoc h.1 (h.2, γ, u, r), x'))
              ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u)
            ≤ ∫ _ : ↥M.Rset, C₀ ∂M.rewardKernel θ (h.2, u) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun r ↦ integral_nonneg fun x' ↦
                add_nonneg (M.Rset_nonneg _ r.2)
                  (mul_nonneg hβ0 (condValueFrom_nonneg M π μ θ hβ0 _ _)))
                (integrable_const C₀) (ae_of_all _ fun r ↦ ?_)
              calc ∫ x' : 𝒳, ((r : ℝ) + β * condValueFrom M π μ θ β (n + 1)
                      (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂M.transitionKernel θ (h.2, u)
                  ≤ ∫ _ : 𝒳, C₀ ∂M.transitionKernel θ (h.2, u) :=
                    integral_mono_of_nonneg (ae_of_all _ fun x' ↦
                      add_nonneg (M.Rset_nonneg _ r.2)
                        (mul_nonneg hβ0 (condValueFrom_nonneg M π μ θ hβ0 _ _)))
                      (integrable_const C₀) (ae_of_all _ fun x' ↦
                        add_le_add (M.coe_le_rewardBound r)
                          (mul_le_mul_of_nonneg_left (condValueFrom_le M π μ θ hβ0 hβ1 _ _) hβ0))
                _ = C₀ := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
          _ = C₀ := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h_outer : ∀ γ, (∫ u, ∫ r : ↥M.Rset, ∫ x' : 𝒳,
          ((r : ℝ) + β * condValueFrom M π μ θ β (n + 1)
            (Fin.snoc h.1 (h.2, γ, u, r), x'))
          ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u) ∂μ.kernel n (h, γ)) ≤
        ν θ h.2 + β ^ (K + 1) * (M.rewardBound / (1 - β)) := by
      intro γ
      calc ∫ u, ∫ r : ↥M.Rset, ∫ x' : 𝒳,
              ((r : ℝ) + β * condValueFrom M π μ θ β (n + 1)
                (Fin.snoc h.1 (h.2, γ, u, r), x'))
              ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u) ∂μ.kernel n (h, γ)
          ≤ ∫ _, (ν θ h.2 + β ^ (K + 1) * (M.rewardBound / (1 - β))) ∂μ.kernel n (h, γ) := by
            refine integral_mono_ae (h_int_u γ) (integrable_const _) ?_
            filter_upwards [μ.ae_mem_admissible n h γ] with u hu
            exact h_inner γ u hu
        _ = ν θ h.2 + β ^ (K + 1) * (M.rewardBound / (1 - β)) := by
            rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h_fin : ∫ γ : P, ∫ u, ∫ r : ↥M.Rset, ∫ x' : 𝒳,
          ((r : ℝ) + β * condValueFrom M π μ θ β (n + 1)
            (Fin.snoc h.1 (h.2, γ, u, r), x'))
          ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u)
          ∂μ.kernel n (h, γ) ∂π.kernel n h ≤
        ∫ _ : P, (ν θ h.2 + β ^ (K + 1) * (M.rewardBound / (1 - β))) ∂π.kernel n h :=
      integral_mono (Integrable.of_finite) (integrable_const _) h_outer
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h_fin

/-- Bellman verification inequality: for any admissible policy `μ` and Bellman-optimal `(ν, μ_opt)`,
`condValueFrom M π μ θ β n h ≤ ν θ h.2`. -/
theorem condValueFrom_le_optimalValue (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (n : ℕ) (h : History 𝒳 𝒰 P M.Rset n) :
    condValueFrom M π μ θ β n h ≤ ν θ h.2 := by
  refine le_of_tendsto_of_tendsto
    (f := fun _ : ℕ ↦ condValueFrom M π μ θ β n h)
    (g := fun K : ℕ ↦ ν θ h.2 + β ^ K * (M.rewardBound / (1 - β)))
    (b := (atTop : Filter ℕ))
    (tendsto_const_nhds (x := condValueFrom M π μ θ β n h)) ?_
    (Eventually.of_forall fun K : ℕ ↦
      condValueFrom_le_optimalValue_add_geom M π μ θ hβ0 hβ1 hopt K n h)
  simpa using (tendsto_const_nhds (x := ν θ h.2)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul
      (tendsto_const_nhds (x := M.rewardBound / (1 - β))))

/-- Period-`n` Bellman upper bound:
`V_{x_0}^{\mu,\theta}(n) ≤ \mathbb{E}_{x_0}^{\mu,\theta}[\nu^\theta(X_n)]`. -/
theorem discountedValueFrom_le_integral_optimalValue (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (x₀ : 𝒳) (n : ℕ) :
    discountedValueFrom M π μ θ β x₀ n ≤
      ∫ ω, ν θ (stateVar n ω) ∂trajMeasure M π μ θ x₀ := by
  rw [← integral_condValueFrom_historyProj M π μ θ hβ0 hβ1 x₀ n]
  obtain ⟨C, hC⟩ := hopt.ν_bdd θ
  have hint_cv : Integrable (fun ω ↦ condValueFrom M π μ θ β n (historyProj n ω))
      (trajMeasure M π μ θ x₀) :=
    (integrable_const (M.rewardBound / (1 - β))).mono'
      ((measurable_condValueFrom M π μ θ β n).comp (measurable_historyProj n)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (condValueFrom_nonneg M π μ θ hβ0 _ _)]
        exact condValueFrom_le M π μ θ hβ0 hβ1 _ _)
  have hint_ν : Integrable (fun ω ↦ ν θ (stateVar n ω)) (trajMeasure M π μ θ x₀) :=
    (integrable_const C).mono'
      ((hopt.ν_measurable θ).comp (measurable_stateVar n)).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hC _)
  refine integral_mono hint_cv hint_ν fun ω ↦ ?_
  rw [← historyProj_eq_snd n ω]
  exact condValueFrom_le_optimalValue M π μ θ hβ0 hβ1 hopt n (historyProj n ω)

/-- Period-`0` Bellman upper bound: `V_{x_0}^{\mu,\theta}(0) ≤ \nu^\theta(x_0)`. -/
theorem discountedValue0_le_of_isBellmanOptimal (π : PosteriorRule M) (μ : RandomizedPolicy M)
    (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (x₀ : 𝒳) :
    discountedValue0 M π μ θ β x₀ ≤ ν θ x₀ := by
  rw [← condValueFrom_zero M π μ θ β x₀]
  exact condValueFrom_le_optimalValue M π μ θ hβ0 hβ1 hopt 0 (Fin.elim0, x₀)

/-- Finite-horizon Bellman lower bound for a stationary Bellman-optimal policy `μ_opt` (when `π`
concentrates on `θ` or when `μ_opt` is applied under true parameter `θ` regardless of `Θ_t`). -/
theorem optimalValue_sub_geom_le_condValueFrom_of_constOptimal (π : PosteriorRule M)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) :
    let μ_θ := stationaryPolicy M (fun _ x ↦ μ_opt θ x)
      (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)
    ∀ (K n : ℕ) (h : History 𝒳 𝒰 P M.Rset n),
      ν θ h.2 - β ^ K * (M.rewardBound / (1 - β)) ≤ condValueFrom M π μ_θ θ β n h := by
  intro μ_θ K
  induction K with
  | zero =>
    intro n h
    rw [pow_zero, one_mul]
    linarith [condValueFrom_nonneg M π μ_θ θ hβ0 n h,
      hopt.abs_value_le hβ0 hβ1 θ h.2, le_abs_self (ν θ h.2)]
  | succ K ih =>
    intro n h
    rw [condValueFrom_eq_integral_periodKernel M π μ_θ θ hβ0 hβ1 n h]
    let g : P × 𝒰 × ↥M.Rset × 𝒳 → ℝ := fun z ↦
      (z.2.2.1 : ℝ) + β * condValueFrom M π μ_θ θ β (n + 1)
        (Fin.snoc h.1 (h.2, z.1, z.2.1, z.2.2.1), z.2.2.2)
    have hg_meas : Measurable g := by
      have hsnoc : Measurable (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦
          ((Fin.snoc h.1 (h.2, z.1, z.2.1, z.2.2.1), z.2.2.2) : History 𝒳 𝒰 P M.Rset (n + 1))) :=
        (measurable_snocHistory M n).comp (measurable_const.prodMk measurable_id)
      have hm1 : Measurable (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦ (z.2.2.1 : ℝ)) :=
        continuous_subtype_val.measurable.comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))
      have hm2 : Measurable (fun z : P × 𝒰 × ↥M.Rset × 𝒳 ↦
          β * condValueFrom M π μ_θ θ β (n + 1)
            (Fin.snoc h.1 (h.2, z.1, z.2.1, z.2.2.1), z.2.2.2)) :=
        measurable_const.mul ((measurable_condValueFrom M π μ_θ θ β (n + 1)).comp hsnoc)
      exact hm1.add hm2
    have hg_bdd : ∃ C : ℝ, ∀ z, |g z| ≤ C := by
      refine ⟨M.rewardBound + β * (M.rewardBound / (1 - β)), fun z ↦ ?_⟩
      have h0 : 0 ≤ g z := add_nonneg (M.Rset_nonneg _ z.2.2.1.2)
        (mul_nonneg hβ0 (condValueFrom_nonneg M π μ_θ θ hβ0 _ _))
      rw [abs_of_nonneg h0]
      exact add_le_add (M.coe_le_rewardBound z.2.2.1)
        (mul_le_mul_of_nonneg_left (condValueFrom_le M π μ_θ θ hβ0 hβ1 _ _) hβ0)
    rw [integral_periodKernel_real M π μ_θ θ n h hg_meas hg_bdd]
    have h_inner : ∀ γ : P,
        (∫ r : ↥M.Rset, ∫ x' : 𝒳,
            ((r : ℝ) + β * condValueFrom M π μ_θ θ β (n + 1)
              (Fin.snoc h.1 (h.2, γ, μ_opt θ h.2, r), x'))
            ∂M.transitionKernel θ (h.2, μ_opt θ h.2) ∂M.rewardKernel θ (h.2, μ_opt θ h.2)) ≥
          ν θ h.2 - β ^ (K + 1) * (M.rewardBound / (1 - β)) := by
      intro γ
      let u := μ_opt θ h.2
      let T := M.transitionKernel θ (h.2, u)
      let R := M.rewardKernel θ (h.2, u)
      have h_step_x : ∀ r : ↥M.Rset,
          (r : ℝ) + β * (∫ x', ν θ x' ∂T) - β ^ (K + 1) * (M.rewardBound / (1 - β)) ≤
            ∫ x' : 𝒳, ((r : ℝ) + β * condValueFrom M π μ_θ θ β (n + 1)
              (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂T := by
        intro r
        have h_int_cv : Integrable (fun x' ↦
            condValueFrom M π μ_θ θ β (n + 1) (Fin.snoc h.1 (h.2, γ, u, r), x')) T := by
          have hmx : Measurable (fun x' : 𝒳 ↦
              ((Fin.snoc h.1 (h.2, γ, u, r), x') : History 𝒳 𝒰 P M.Rset (n + 1))) :=
            measurable_const.prodMk measurable_id
          refine (integrable_const (M.rewardBound / (1 - β))).mono'
            ((measurable_condValueFrom M π μ_θ θ β (n + 1)).comp hmx).aestronglyMeasurable
            (ae_of_all _ fun x' ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (condValueFrom_nonneg M π μ_θ θ hβ0 _ _)]
          exact condValueFrom_le M π μ_θ θ hβ0 hβ1 _ _
        have h_int_ν : Integrable (ν θ) T := by
          obtain ⟨C, hC⟩ := hopt.ν_bdd θ
          refine (integrable_const C).mono' (hopt.ν_measurable θ).aestronglyMeasurable
            (ae_of_all _ fun x' ↦ ?_)
          rw [Real.norm_eq_abs]; exact hC x'
        rw [integral_add (integrable_const _) (h_int_cv.const_mul β),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
        have h_mono : (∫ x', ν θ x' ∂T) - β ^ K * (M.rewardBound / (1 - β)) ≤
            ∫ x', condValueFrom M π μ_θ θ β (n + 1)
              (Fin.snoc h.1 (h.2, γ, u, r), x') ∂T := by
          have h1 := integral_mono (f := fun x' : 𝒳 ↦ ν θ x' - β ^ K * (M.rewardBound / (1 - β)))
            (h_int_ν.sub (integrable_const _)) h_int_cv
            (fun x' ↦ ih (n + 1) (Fin.snoc h.1 (h.2, γ, u, r), x'))
          rwa [integral_sub (f := ν θ) (g := fun _ : 𝒳 ↦ β ^ K * (M.rewardBound / (1 - β)))
            h_int_ν (integrable_const _), integral_const, probReal_univ,
            smul_eq_mul, one_mul] at h1
        calc (r : ℝ) + β * (∫ x', ν θ x' ∂T) - β ^ (K + 1) * (M.rewardBound / (1 - β))
            = (r : ℝ) + β * ((∫ x', ν θ x' ∂T) - β ^ K * (M.rewardBound / (1 - β))) := by
              rw [pow_succ']; ring
          _ ≤ (r : ℝ) + β * ∫ x', condValueFrom M π μ_θ θ β (n + 1)
                (Fin.snoc h.1 (h.2, γ, u, r), x') ∂T :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left h_mono hβ0)
      have h_int_r : Integrable (fun r : ↥M.Rset ↦
          ∫ x' : 𝒳, ((r : ℝ) + β * condValueFrom M π μ_θ θ β (n + 1)
            (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂T) R := by
        refine (integrable_const (M.rewardBound + β * (M.rewardBound / (1 - β)))).mono' ?_
          (ae_of_all _ fun r ↦ ?_)
        · have hsnoc_r : Measurable (fun p : ↥M.Rset × 𝒳 ↦
              ((Fin.snoc h.1 (h.2, γ, u, p.1), p.2) : History 𝒳 𝒰 P M.Rset (n + 1))) :=
            (measurable_snocHistory M n).comp
              (measurable_const.prodMk (measurable_const.prodMk
                (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))))
          have hunc : Measurable (Function.uncurry fun (r : ↥M.Rset) (x' : 𝒳) ↦
              (r : ℝ) + β * condValueFrom M π μ_θ θ β (n + 1)
                (Fin.snoc h.1 (h.2, γ, u, r), x')) :=
            (continuous_subtype_val.measurable.comp measurable_fst).add
              (measurable_const.mul ((measurable_condValueFrom M π μ_θ θ β (n + 1)).comp hsnoc_r))
          exact (hunc.stronglyMeasurable.integral_kernel_prod_right
            (κ := Kernel.const ↥M.Rset T)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x' ↦
            add_nonneg (M.Rset_nonneg _ r.2)
              (mul_nonneg hβ0 (condValueFrom_nonneg M π μ_θ θ hβ0 _ _)))]
          calc ∫ x', ((r : ℝ) + β * condValueFrom M π μ_θ θ β (n + 1)
                  (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂T
              ≤ ∫ _ : 𝒳, (M.rewardBound + β * (M.rewardBound / (1 - β))) ∂T :=
                integral_mono_of_nonneg (ae_of_all _ fun x' ↦
                  add_nonneg (M.Rset_nonneg _ r.2)
                    (mul_nonneg hβ0 (condValueFrom_nonneg M π μ_θ θ hβ0 _ _)))
                  (integrable_const _) (ae_of_all _ fun x' ↦
                    add_le_add (M.coe_le_rewardBound r)
                      (mul_le_mul_of_nonneg_left (condValueFrom_le M π μ_θ θ hβ0 hβ1 _ _) hβ0))
            _ = M.rewardBound + β * (M.rewardBound / (1 - β)) := by
                rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have h_int_val : Integrable (fun r : ↥M.Rset ↦ (r : ℝ)) R :=
        (integrable_const M.rewardBound).mono'
          (Measurable.aestronglyMeasurable continuous_subtype_val.measurable)
          (ae_of_all _ M.abs_coe_le_rewardBound)
      have h_int_lhs_r : Integrable (fun r : ↥M.Rset ↦
          (r : ℝ) + β * (∫ x', ν θ x' ∂T) - β ^ (K + 1) * (M.rewardBound / (1 - β))) R :=
        (h_int_val.add (integrable_const _)).sub (integrable_const _)
      calc ν θ h.2 - β ^ (K + 1) * (M.rewardBound / (1 - β))
          = M.bellmanEval θ β (ν θ) h.2 u - β ^ (K + 1) * (M.rewardBound / (1 - β)) := by
            rw [hopt.bellman_attain θ h.2]
        _ = M.expectedReward θ h.2 u + β * (∫ x', ν θ x' ∂T) -
              β ^ (K + 1) * (M.rewardBound / (1 - β)) := by rw [M.bellmanEval_def]
        _ = ∫ r : ↥M.Rset, ((r : ℝ) + β * (∫ x', ν θ x' ∂T) -
              β ^ (K + 1) * (M.rewardBound / (1 - β))) ∂R := by
            rw [integral_sub (f := fun r : ↥M.Rset ↦ (r : ℝ) + β * ∫ x', ν θ x' ∂T)
                (g := fun _ : ↥M.Rset ↦ β ^ (K + 1) * (M.rewardBound / (1 - β)))
                (h_int_val.add (integrable_const _)) (integrable_const _),
              integral_add (f := fun r : ↥M.Rset ↦ (r : ℝ))
                (g := fun _ : ↥M.Rset ↦ β * ∫ x', ν θ x' ∂T)
                h_int_val (integrable_const _),
              integral_const, probReal_univ, smul_eq_mul, one_mul,
              integral_const, probReal_univ, smul_eq_mul, one_mul,
              ← M.expectedReward_eq_integral_rewardKernel θ h.2 u]
        _ ≤ ∫ r : ↥M.Rset, ∫ x' : 𝒳, ((r : ℝ) + β * condValueFrom M π μ_θ θ β (n + 1)
              (Fin.snoc h.1 (h.2, γ, u, r), x')) ∂T ∂R :=
            integral_mono h_int_lhs_r h_int_r h_step_x
    have h_outer : ∀ γ : P,
        ν θ h.2 - β ^ (K + 1) * (M.rewardBound / (1 - β)) ≤
          ∫ u, ∫ r : ↥M.Rset, ∫ x' : 𝒳,
            ((r : ℝ) + β * condValueFrom M π μ_θ θ β (n + 1)
              (Fin.snoc h.1 (h.2, γ, u, r), x'))
            ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u) ∂μ_θ.kernel n (h, γ) := by
      intro γ
      rw [stationaryPolicy_kernel_apply, integral_dirac]
      exact h_inner γ
    have h_fin : ∫ _ : P, (ν θ h.2 - β ^ (K + 1) * (M.rewardBound / (1 - β))) ∂π.kernel n h ≤
        ∫ γ : P, ∫ u, ∫ r : ↥M.Rset, ∫ x' : 𝒳,
          ((r : ℝ) + β * condValueFrom M π μ_θ θ β (n + 1)
            (Fin.snoc h.1 (h.2, γ, u, r), x'))
          ∂M.transitionKernel θ (h.2, u) ∂M.rewardKernel θ (h.2, u)
          ∂μ_θ.kernel n (h, γ) ∂π.kernel n h :=
      integral_mono (integrable_const _) (Integrable.of_finite) h_outer
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h_fin

/-- Exact attainment of the Bellman optimal value by the `θ`-optimal stationary policy:
`condValueFrom M π μ_θ θ β n h = ν θ h.2`. -/
theorem condValueFrom_eq_optimalValue_of_constOptimal (π : PosteriorRule M)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (n : ℕ) (h : History 𝒳 𝒰 P M.Rset n) :
    let μ_θ := stationaryPolicy M (fun _ x ↦ μ_opt θ x)
      (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)
    condValueFrom M π μ_θ θ β n h = ν θ h.2 := by
  intro μ_θ
  refine le_antisymm (condValueFrom_le_optimalValue M π μ_θ θ hβ0 hβ1 hopt n h) ?_
  refine le_of_tendsto_of_tendsto
    (f := fun K : ℕ ↦ ν θ h.2 - β ^ K * (M.rewardBound / (1 - β)))
    (g := fun _ : ℕ ↦ condValueFrom M π μ_θ θ β n h)
    (b := (atTop : Filter ℕ)) ?_
    (tendsto_const_nhds (x := condValueFrom M π μ_θ θ β n h))
    (Eventually.of_forall fun K : ℕ ↦
      optimalValue_sub_geom_le_condValueFrom_of_constOptimal M π hβ0 hβ1 hopt θ K n h)
  simpa using (tendsto_const_nhds (x := ν θ h.2)).sub
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul
      (tendsto_const_nhds (x := M.rewardBound / (1 - β))))

/-- Period-`n` shifting identity: under the `θ`-optimal policy,
`V_{x_0}^{\mu^\theta,\theta}(n) = \mathbb{E}_{x_0}^{\mu^\theta,\theta}[\nu^\theta(X_n)]`. -/
theorem discountedValueFrom_eq_integral_optimalValue_of_constOptimal (π : PosteriorRule M)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (n : ℕ) :
    let μ_θ := stationaryPolicy M (fun _ x ↦ μ_opt θ x)
      (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)
    discountedValueFrom M π μ_θ θ β x₀ n =
      ∫ ω, ν θ (stateVar n ω) ∂trajMeasure M π μ_θ θ x₀ := by
  intro μ_θ
  rw [← integral_condValueFrom_historyProj M π μ_θ θ hβ0 hβ1 x₀ n]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [← historyProj_eq_snd n ω]
  exact condValueFrom_eq_optimalValue_of_constOptimal M π hβ0 hβ1 hopt θ n (historyProj n ω)

/-- Period-`0` optimality: `V_{x_0}^{\mu^\theta,\theta}(0) = \nu^\theta(x_0)`. -/
theorem discountedValue0_eq_of_constOptimal (π : PosteriorRule M)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) :
    let μ_θ := stationaryPolicy M (fun _ x ↦ μ_opt θ x)
      (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)
    discountedValue0 M π μ_θ θ β x₀ = ν θ x₀ := by
  intro μ_θ
  rw [← condValueFrom_zero M π μ_θ θ β x₀]
  exact condValueFrom_eq_optimalValue_of_constOptimal M π hβ0 hβ1 hopt θ 0 (Fin.elim0, x₀)

/-- Supremum characterization of the optimal value function over all admissible policies
`μ : RandomizedPolicy M`: `\nu^\theta(x_0) = \sup_{\mu \in \mathcal{M}} V_{x_0}^{\mu,\theta}(0)`. -/
theorem optimalValue_eq_iSup_discountedValue0 (π : PosteriorRule M)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) :
    ν θ x₀ = ⨆ μ : RandomizedPolicy M, discountedValue0 M π μ θ β x₀ := by
  let μ_θ := stationaryPolicy M (fun _ x ↦ μ_opt θ x)
    (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)
  have : Nonempty (RandomizedPolicy M) := ⟨μ_θ⟩
  have hbdd : BddAbove (Set.range fun μ : RandomizedPolicy M ↦ discountedValue0 M π μ θ β x₀) :=
    ⟨ν θ x₀, by
      rintro _ ⟨μ, rfl⟩
      exact discountedValue0_le_of_isBellmanOptimal M π μ θ hβ0 hβ1 hopt x₀⟩
  refine le_antisymm ?_ ?_
  · rw [← discountedValue0_eq_of_constOptimal M π hβ0 hβ1 hopt θ x₀]
    exact le_ciSup hbdd μ_θ
  · exact ciSup_le fun μ ↦ discountedValue0_le_of_isBellmanOptimal M π μ θ hβ0 hβ1 hopt x₀

end DiscountedValues

end Papers.arxiv_2405_08253
