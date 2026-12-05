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

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Average
public import Papers.arxiv_2405_08253.ValueFunctions

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Decomposition of Expected Regret and Temporal-Difference Error Analysis

This module formalizes the infinite-horizon discounted regret decomposition into finite-horizon,
state, and residual regrets, proves the equivalence between asymptotic discount optimality (ADO)
and vanishing expected residual regret, establishes the discounted series representation and
convergence-in-probability characterization via the temporal-difference error $\phi^\theta$, and
derives the conditional expectation factorization and uniform lower bound on $\phi^\theta$ under
certainty-equivalence policies, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.08253».expectedRegret0`, `Papers.«arxiv-2405.08253».expectedRegretN`,
  `Papers.«arxiv-2405.08253».expectedFiniteRegret0`,
  `Papers.«arxiv-2405.08253».expectedFiniteRegretN`,
  `Papers.«arxiv-2405.08253».expectedTailRegret0`,
  `Papers.«arxiv-2405.08253».expectedTailRegretN`: standard infinite-horizon, finite-horizon, and
  tail expected regrets in period-`0` and period-`n` units, with `expectedTailRegretN_le`.
* `Papers.«arxiv-2405.08253».expectedStateRegret`,
  `Papers.«arxiv-2405.08253».expectedResidualRegret`,
  `Papers.«arxiv-2405.08253».expectedRegret0_decomposition`,
  `Papers.«arxiv-2405.08253».expectedRegretN_decomposition`: three-way regret decomposition and
  state-regret vanishing on `Subsingleton 𝒳`.
* `Papers.«arxiv-2405.08253».IsAsymptoticallyDiscountOptimal`,
  `Papers.«arxiv-2405.08253».VanishingExpectedResidualRegret`,
  `Papers.«arxiv-2405.08253».isAsymptoticallyDiscountOptimal_iff_vanishingExpectedResidualRegret`:
  ADO and vanishing expected residual regret equivalence.
* `Papers.«arxiv-2405.08253».ParametricMDP.tdError`,
  `Papers.«arxiv-2405.08253».expectedResidualRegret_eq_neg_tsum_tdError`,
  `Papers.«arxiv-2405.08253».vanishingExpectedResidualRegret_iff_forall_tendstoInMeasure_tdError`:
  temporal-difference error series and convergence-in-measure characterization.
* `Papers.«arxiv-2405.08253».integral_tdError_stationaryOptimal_eq_prob_ne_mul_setAverage`,
  `Papers.«arxiv-2405.08253».neg_integral_tdError_stationaryOptimal_le_rewardBound`: conditional
  expectation factorization and uniform conditional lower bound.

## Source correspondence

* `TS_DIH_20260921_noformat.tex` (`arXiv:2405.08253v4`):
  Section 3 (expected residual regret), Section 3.1 (Lemma 3.1), Section 3.2 (temporal-difference
  error and Lemma 3.2), Section 5 (expected TD-error decomposition and Lemma 5.1), and
  Appendix A (finite-horizon, state, and residual regret decomposition).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2405_08253

private lemma integral_le_const_of_le {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {f : α → ℝ} {C : ℝ} (hf : Integrable f Q) (hC : ∀ x, f x ≤ C) :
    ∫ x, f x ∂Q ≤ C := by
  simpa [probReal_univ] using integral_mono hf (integrable_const C) hC

private lemma abs_integral_le_of_bound {α : Type*} [MeasurableSpace α] {Q : Measure α}
    [IsProbabilityMeasure Q] {f : α → ℝ} {C : ℝ} (hf : Integrable f Q) (hC : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂Q| ≤ C := by
  have hnorm := norm_integral_le_integral_norm (μ := Q) f
  simp only [Real.norm_eq_abs] at hnorm; exact hnorm.trans (integral_le_const_of_le hf.norm hC)

variable {𝒳 𝒰 P : Type*}
  [TopologicalSpace 𝒳] [MeasurableSpace 𝒳] [BorelSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [TopologicalSpace 𝒰] [MeasurableSpace 𝒰] [BorelSpace 𝒰] [StandardBorelSpace 𝒰]
  [Fintype P] [MeasurableSpace P] [DiscreteMeasurableSpace P] [Nonempty P]
  (M : ParametricMDP 𝒳 𝒰 P)

private lemma integrable_rewardVar_coe {Q : Measure (SampleSpace 𝒳 𝒰 P M.Rset)}
    [IsProbabilityMeasure Q] (t : ℕ) : Integrable (fun ω ↦ (rewardVar t ω : ℝ)) Q :=
  (integrable_const M.rewardBound).mono'
    (continuous_subtype_val.measurable.comp (measurable_rewardVar t)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ M.abs_coe_le_rewardBound _)

/-! ### Standard infinite-horizon, finite-horizon, and tail expected regret -/

section StandardRegret
variable (π : PosteriorRule M) (μ : RandomizedPolicy M)

/-- Infinite-horizon expected discounted regret in period-`0` units: `ν θ x₀ - V(0)`. -/
noncomputable def expectedRegret0 (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) (x₀ : 𝒳) : ℝ :=
  ν θ x₀ - discountedValue0 M π μ θ β x₀
/-- Definitional formula for `expectedRegret0`. -/
theorem expectedRegret0_def (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) (x₀ : 𝒳) :
    expectedRegret0 M π μ θ β ν x₀ = ν θ x₀ - discountedValue0 M π μ θ β x₀ := by rfl
/-- Nonnegativity of `expectedRegret0` under Bellman optimality (`0 ≤ β < 1`). -/
theorem expectedRegret0_nonneg (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (x₀ : 𝒳) :
    0 ≤ expectedRegret0 M π μ θ β ν x₀ :=
  sub_nonneg.mpr (discountedValue0_le_of_isBellmanOptimal M π μ θ hβ0 hβ1 hopt x₀)
/-- Express `expectedRegret0` as the period-`0` value gap against the `θ`-optimal stationary
policy. -/
theorem expectedRegret0_eq_sub_constOptimal {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) :
    expectedRegret0 M π μ θ β ν x₀ =
      discountedValue0 M π (stationaryPolicy M (fun _ x ↦ μ_opt θ x) (fun _ ↦ hopt.μ_measurable θ)
        (fun _ x ↦ hopt.μ_admissible θ x)) θ β x₀ - discountedValue0 M π μ θ β x₀ := by
  rw [expectedRegret0_def, discountedValue0_eq_of_constOptimal M π hβ0 hβ1 hopt θ x₀]

/-- Pathwise finite-horizon discounted reward sum over periods `0, ..., n - 1`. -/
noncomputable def discountedFiniteSum (β : ℝ) (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ :=
  ∑ t ∈ Finset.range n, β ^ t * (rewardVar t ω : ℝ)
/-- Definitional formula for `discountedFiniteSum`. -/
theorem discountedFiniteSum_def (β : ℝ) (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    discountedFiniteSum M β n ω = ∑ t ∈ Finset.range n, β ^ t * (rewardVar t ω : ℝ) := by rfl
/-- Zero-horizon evaluation of `discountedFiniteSum`. -/
@[simp, grind =] theorem discountedFiniteSum_zero (β : ℝ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    discountedFiniteSum M β 0 ω = 0 := by simp [discountedFiniteSum_def]
/-- One-step recurrence for `discountedFiniteSum`. -/
theorem discountedFiniteSum_succ (β : ℝ) (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    discountedFiniteSum M β (n + 1) ω =
      discountedFiniteSum M β n ω + β ^ n * (rewardVar n ω : ℝ) := by
  rw [discountedFiniteSum_def, discountedFiniteSum_def, Finset.sum_range_succ]
/-- Measurability of `discountedFiniteSum M β n`. -/
@[fun_prop] theorem measurable_discountedFiniteSum (β : ℝ) (n : ℕ) :
    Measurable (discountedFiniteSum M β n) := Finset.measurable_sum _ fun t _ ↦
  measurable_const.mul (continuous_subtype_val.measurable.comp (measurable_rewardVar t))
/-- Integrability of `discountedFiniteSum M β n` under any trajectory probability measure. -/
theorem integrable_discountedFiniteSum {Q : Measure (SampleSpace 𝒳 𝒰 P M.Rset)}
    [IsProbabilityMeasure Q] (β : ℝ) (n : ℕ) : Integrable (discountedFiniteSum M β n) Q := by
  induction n with
  | zero => rw [funext (discountedFiniteSum_zero M β)]; exact integrable_const 0
  | succ n ih =>
    rw [funext (discountedFiniteSum_succ M β n)]
    exact ih.add ((integrable_rewardVar_coe M n).const_mul (β ^ n))
/-- Splitting the infinite discounted reward tail at horizon `n`. -/
theorem discountedTail_zero_eq_discountedFiniteSum_add {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (n : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) :
    discountedTail M β 0 ω = discountedFiniteSum M β n ω + β ^ n * discountedTail M β n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, discountedTail_succ M hβ0 hβ1 n ω, discountedFiniteSum_succ, pow_succ']; ring

/-- Expected finite-horizon discounted reward over periods `0, ..., n - 1` under policy `μ`. -/
noncomputable def expectedFiniteReward (θ : P) (β : ℝ) (x₀ : 𝒳) (n : ℕ) : ℝ :=
  ∫ ω, discountedFiniteSum M β n ω ∂trajMeasure M π μ θ x₀
/-- Definitional formula for `expectedFiniteReward`. -/
theorem expectedFiniteReward_def (θ : P) (β : ℝ) (x₀ : 𝒳) (n : ℕ) :
    expectedFiniteReward M π μ θ β x₀ n =
      ∫ ω, discountedFiniteSum M β n ω ∂trajMeasure M π μ θ x₀ := by rfl
/-- Zero-horizon evaluation of `expectedFiniteReward`. -/
@[simp, grind =] theorem expectedFiniteReward_zero (θ : P) (β : ℝ) (x₀ : 𝒳) :
    expectedFiniteReward M π μ θ β x₀ 0 = 0 := by simp [expectedFiniteReward_def]
/-- Splitting `discountedValue0` into expected finite-horizon reward and discounted continuation
value from period `n`. -/
theorem discountedValue0_eq_expectedFiniteReward_add (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (x₀ : 𝒳) (n : ℕ) : discountedValue0 M π μ θ β x₀ =
      expectedFiniteReward M π μ θ β x₀ n + β ^ n * discountedValueFrom M π μ θ β x₀ n := by
  rw [discountedValue0_def, expectedFiniteReward_def, discountedValueFrom_def,
    integral_congr_ae (ae_of_all _ (discountedTail_zero_eq_discountedFiniteSum_add M hβ0 hβ1 n)),
    integral_add (integrable_discountedFiniteSum M β n)
      ((integrable_discountedTail M hβ0 hβ1 n).const_mul (β ^ n)), integral_const_mul]

/-- Expected finite-horizon regret over periods `0, ..., n - 1` in period-`0` units. -/
noncomputable def expectedFiniteRegret0 {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (n : ℕ) : ℝ :=
  expectedFiniteReward M π (stationaryPolicy M (fun _ x ↦ μ_opt θ x) (fun _ ↦ hopt.μ_measurable θ)
    (fun _ x ↦ hopt.μ_admissible θ x)) θ β x₀ n - expectedFiniteReward M π μ θ β x₀ n
/-- Definitional formula for `expectedFiniteRegret0`. -/
theorem expectedFiniteRegret0_def {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (n : ℕ) :
    expectedFiniteRegret0 M π μ hopt θ x₀ n =
      expectedFiniteReward M π (stationaryPolicy M (fun _ x ↦ μ_opt θ x)
        (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)) θ β x₀ n -
        expectedFiniteReward M π μ θ β x₀ n := by rfl
/-- Zero-horizon evaluation of `expectedFiniteRegret0`. -/
@[simp, grind =] theorem expectedFiniteRegret0_zero {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) :
    expectedFiniteRegret0 M π μ hopt θ x₀ 0 = 0 := by simp [expectedFiniteRegret0_def]

/-- Expected continuation regret from period `n` onward evaluated in period-`0` units. -/
noncomputable def expectedTailRegret0 {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (n : ℕ) : ℝ :=
  β ^ n * (discountedValueFrom M π (stationaryPolicy M (fun _ x ↦ μ_opt θ x)
    (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)) θ β x₀ n -
    discountedValueFrom M π μ θ β x₀ n)
/-- Definitional formula for `expectedTailRegret0`. -/
theorem expectedTailRegret0_def {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (n : ℕ) :
    expectedTailRegret0 M π μ hopt θ x₀ n =
      β ^ n * (discountedValueFrom M π (stationaryPolicy M (fun _ x ↦ μ_opt θ x)
        (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)) θ β x₀ n -
        discountedValueFrom M π μ θ β x₀ n) := by rfl
/-- Splitting `expectedRegret0` into period-`0` finite-horizon regret plus tail regret. -/
theorem expectedRegret0_eq_finite_add_tail {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳)
    (n : ℕ) : expectedRegret0 M π μ θ β ν x₀ =
      expectedFiniteRegret0 M π μ hopt θ x₀ n + expectedTailRegret0 M π μ hopt θ x₀ n := by
  rw [expectedRegret0_eq_sub_constOptimal M π μ hβ0 hβ1 hopt θ x₀,
    discountedValue0_eq_expectedFiniteReward_add M π _ θ hβ0 hβ1 x₀ n,
    discountedValue0_eq_expectedFiniteReward_add M π μ θ hβ0 hβ1 x₀ n,
    expectedFiniteRegret0_def, expectedTailRegret0_def]; ring

/-- Infinite-horizon expected regret expressed in period-`n` units via `(β ^ n)⁻¹`. -/
noncomputable def expectedRegretN (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) (x₀ : 𝒳) (n : ℕ) : ℝ :=
  expectedRegret0 M π μ θ β ν x₀ * (β ^ n)⁻¹
/-- Definitional formula for `expectedRegretN`. -/
theorem expectedRegretN_def (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) (x₀ : 𝒳) (n : ℕ) :
    expectedRegretN M π μ θ β ν x₀ n = expectedRegret0 M π μ θ β ν x₀ * (β ^ n)⁻¹ := by rfl
/-- Period-`0` evaluation of `expectedRegretN`. -/
@[simp, grind =] theorem expectedRegretN_zero (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) (x₀ : 𝒳) :
    expectedRegretN M π μ θ β ν x₀ 0 = expectedRegret0 M π μ θ β ν x₀ := by
  simp [expectedRegretN_def]

/-- Expected finite-horizon regret over periods `0, ..., n - 1` expressed in period-`n` units. -/
noncomputable def expectedFiniteRegretN {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (n : ℕ) : ℝ :=
  expectedFiniteRegret0 M π μ hopt θ x₀ n * (β ^ n)⁻¹
/-- Definitional formula for `expectedFiniteRegretN`. -/
theorem expectedFiniteRegretN_def {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (n : ℕ) :
    expectedFiniteRegretN M π μ hopt θ x₀ n =
      expectedFiniteRegret0 M π μ hopt θ x₀ n * (β ^ n)⁻¹ := by rfl
/-- Zero-horizon evaluation of `expectedFiniteRegretN`. -/
@[simp, grind =] theorem expectedFiniteRegretN_zero {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) :
    expectedFiniteRegretN M π μ hopt θ x₀ 0 = 0 := by simp [expectedFiniteRegretN_def]

/-- Expected continuation regret from period `n` onward expressed in period-`n` units. -/
noncomputable def expectedTailRegretN {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (n : ℕ) : ℝ :=
  discountedValueFrom M π (stationaryPolicy M (fun _ x ↦ μ_opt θ x) (fun _ ↦ hopt.μ_measurable θ)
    (fun _ x ↦ hopt.μ_admissible θ x)) θ β x₀ n - discountedValueFrom M π μ θ β x₀ n
/-- Definitional formula for `expectedTailRegretN`. -/
theorem expectedTailRegretN_def {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (n : ℕ) :
    expectedTailRegretN M π μ hopt θ x₀ n =
      discountedValueFrom M π (stationaryPolicy M (fun _ x ↦ μ_opt θ x)
        (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)) θ β x₀ n -
        discountedValueFrom M π μ θ β x₀ n := by rfl
/-- Splitting `expectedRegretN` into finite-horizon and continuation regrets in period-`n` units
for `0 < β < 1`. -/
theorem expectedRegretN_eq_finite_add_tail {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳)
    (n : ℕ) : expectedRegretN M π μ θ β ν x₀ n =
      expectedFiniteRegretN M π μ hopt θ x₀ n + expectedTailRegretN M π μ hopt θ x₀ n := by
  rw [expectedRegretN_def, expectedRegret0_eq_finite_add_tail M π μ hβ0.le hβ1 hopt θ x₀ n,
    expectedFiniteRegretN_def, expectedTailRegret0_def, expectedTailRegretN_def, add_mul,
    mul_comm (β ^ n), mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hβ0.ne'), mul_one]

private lemma integrable_optimalValue_stateVar {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (t : ℕ) :
    Integrable (fun ω ↦ ν θ (stateVar t ω)) (trajMeasure M π μ θ x₀) := by
  obtain ⟨C, hC⟩ := hopt.ν_bdd θ
  exact (integrable_const C).mono'
    ((hopt.ν_measurable θ).comp (measurable_stateVar t)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hC _)

/-- Uniform upper bound `2 * B / (1 - β)` on `expectedTailRegretN` under any expected-reward
bound `B ≥ 0`. -/
theorem expectedTailRegretN_le_two_mul_div {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (hB : ∀ γ x u, |M.expectedReward γ x u| ≤ B) (hB0 : 0 ≤ B) (θ : P) (x₀ : 𝒳) (n : ℕ) :
    expectedTailRegretN M π μ hopt θ x₀ n ≤ 2 * B / (1 - β) := by
  let μ_θ := stationaryPolicy M (fun _ x ↦ μ_opt θ x) (fun _ ↦ hopt.μ_measurable θ)
    (fun _ x ↦ hopt.μ_admissible θ x)
  have hle_opt : discountedValueFrom M π μ_θ θ β x₀ n ≤ B / (1 - β) := by
    rw [discountedValueFrom_eq_integral_optimalValue_of_constOptimal M π hβ0 hβ1 hopt θ x₀ n]
    exact integral_le_const_of_le (integrable_optimalValue_stateVar M π μ_θ hopt θ x₀ n)
      fun _ ↦ (le_abs_self _).trans (hopt.abs_value_le_of_bound hβ0 hβ1 hB θ _)
  have h2 : B / (1 - β) + B / (1 - β) = 2 * B / (1 - β) := by ring
  rw [expectedTailRegretN_def]; linarith [discountedValueFrom_nonneg M π μ θ hβ0 x₀ n,
    div_nonneg hB0 (sub_pos.mpr hβ1).le]
/-- Uniform upper bound `2 * M.rewardBound / (1 - β)` on `expectedTailRegretN`. -/
theorem expectedTailRegretN_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳)
    (n : ℕ) : expectedTailRegretN M π μ hopt θ x₀ n ≤ 2 * M.rewardBound / (1 - β) :=
  expectedTailRegretN_le_two_mul_div M π μ hβ0 hβ1 hopt
    M.abs_expectedReward_le_rewardBound M.rewardBound_nonneg θ x₀ n

end StandardRegret

/-! ### Expected state regret, expected residual regret, and three-way decomposition -/

section ComponentsOfRegret
variable (π : PosteriorRule M) (μ : RandomizedPolicy M)

/-- Expected state regret `𝒮_{x₀}^{μ,θ}(n)` comparing `𝔼[ν θ X_n]` under `μ_θ` versus `μ`. -/
noncomputable def expectedStateRegret {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (n : ℕ) : ℝ :=
  (∫ ω, ν θ (stateVar n ω) ∂trajMeasure M π (stationaryPolicy M (fun _ x ↦ μ_opt θ x)
    (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)) θ x₀) -
    ∫ ω, ν θ (stateVar n ω) ∂trajMeasure M π μ θ x₀
/-- Definitional formula for `expectedStateRegret`. -/
theorem expectedStateRegret_def {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (n : ℕ) :
    expectedStateRegret M π μ hopt θ x₀ n =
      (∫ ω, ν θ (stateVar n ω) ∂trajMeasure M π (stationaryPolicy M (fun _ x ↦ μ_opt θ x)
        (fun _ ↦ hopt.μ_measurable θ) (fun _ x ↦ hopt.μ_admissible θ x)) θ x₀) -
        ∫ ω, ν θ (stateVar n ω) ∂trajMeasure M π μ θ x₀ := by rfl
/-- Zero-horizon evaluation of `expectedStateRegret`. -/
@[simp, grind =] theorem expectedStateRegret_zero {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) :
    expectedStateRegret M π μ hopt θ x₀ 0 = 0 := by
  have h0 (μ') : ∫ ω, ν θ (stateVar 0 ω) ∂trajMeasure M π μ' θ x₀ = ν θ x₀ := by
    rw [integral_congr_ae ((ae_stateVar_zero M π μ' θ x₀).mono fun _ h ↦ congrArg (ν θ) h),
      integral_const, probReal_univ, one_smul]
  rw [expectedStateRegret_def, h0, h0, sub_self]
/-- Expected state regret vanishes identically when the state space is a subsingleton. -/
theorem expectedStateRegret_eq_zero_of_subsingleton [Subsingleton 𝒳]
    {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P)
    (x₀ : 𝒳) (n : ℕ) : expectedStateRegret M π μ hopt θ x₀ n = 0 := by
  have hconst (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ν θ (stateVar n ω) = ν θ x₀ :=
    congrArg (ν θ) (Subsingleton.elim _ _)
  rw [expectedStateRegret_def]
  simp_rw [hconst, integral_const, probReal_univ, one_smul, sub_self]

/-- Expected residual regret `ℛ_{x₀}^{μ,θ}(n) = 𝔼_{x₀}^{μ,θ}[ν θ X_n] - V_{x₀}^{μ,θ}(n)`. -/
noncomputable def expectedResidualRegret (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) (x₀ : 𝒳) (n : ℕ) : ℝ :=
  (∫ ω, ν θ (stateVar n ω) ∂trajMeasure M π μ θ x₀) - discountedValueFrom M π μ θ β x₀ n
/-- Definitional formula for `expectedResidualRegret`. -/
theorem expectedResidualRegret_def (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) (x₀ : 𝒳) (n : ℕ) :
    expectedResidualRegret M π μ θ β ν x₀ n =
      (∫ ω, ν θ (stateVar n ω) ∂trajMeasure M π μ θ x₀) -
        discountedValueFrom M π μ θ β x₀ n := by rfl
/-- Period-`0` evaluation of `expectedResidualRegret`. -/
@[simp, grind =] theorem expectedResidualRegret_zero (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) (x₀ : 𝒳) :
    expectedResidualRegret M π μ θ β ν x₀ 0 = expectedRegret0 M π μ θ β ν x₀ := by
  rw [expectedResidualRegret_def, integral_congr_ae ((ae_stateVar_zero M π μ θ x₀).mono
    fun _ h ↦ congrArg (ν θ) h), integral_const, probReal_univ, one_smul,
    discountedValueFrom_zero, expectedRegret0_def]
/-- Nonnegativity of `expectedResidualRegret` under Bellman optimality (`0 ≤ β < 1`). -/
theorem expectedResidualRegret_nonneg (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (x₀ : 𝒳) (n : ℕ) :
    0 ≤ expectedResidualRegret M π μ θ β ν x₀ n :=
  sub_nonneg.mpr (discountedValueFrom_le_integral_optimalValue M π μ θ hβ0 hβ1 hopt x₀ n)
/-- Uniform upper bound `M.rewardBound / (1 - β)` on `expectedResidualRegret`. -/
theorem expectedResidualRegret_le (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (x₀ : 𝒳) (n : ℕ) :
    expectedResidualRegret M π μ θ β ν x₀ n ≤ M.rewardBound / (1 - β) := by
  have hle := integral_le_const_of_le (integrable_optimalValue_stateVar M π μ hopt θ x₀ n)
    fun _ ↦ (le_abs_self _).trans (hopt.abs_value_le hβ0 hβ1 θ _)
  rw [expectedResidualRegret_def]; linarith [discountedValueFrom_nonneg M π μ θ hβ0 x₀ n]
/-- Express `expectedResidualRegret` using the policy supremum representation of `ν θ (X_n)`. -/
theorem expectedResidualRegret_eq_integral_iSup_sub (θ : P) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (x₀ : 𝒳) (n : ℕ) :
    expectedResidualRegret M π μ θ β ν x₀ n =
      (∫ ω, (⨆ μ' : RandomizedPolicy M, discountedValue0 M π μ' θ β (stateVar n ω))
        ∂trajMeasure M π μ θ x₀) - discountedValueFrom M π μ θ β x₀ n := by
  rw [expectedResidualRegret_def]; congr 1
  exact integral_congr_ae (ae_of_all _ fun ω ↦
    optimalValue_eq_iSup_discountedValue0 M π hβ0 hβ1 hopt θ (stateVar n ω))
/-- Splitting `expectedTailRegretN` into expected state regret plus expected residual regret. -/
theorem expectedTailRegretN_eq_state_add_residual {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳)
    (n : ℕ) : expectedTailRegretN M π μ hopt θ x₀ n =
      expectedStateRegret M π μ hopt θ x₀ n + expectedResidualRegret M π μ θ β ν x₀ n := by
  rw [expectedTailRegretN_def,
    discountedValueFrom_eq_integral_optimalValue_of_constOptimal M π hβ0 hβ1 hopt θ x₀ n,
    expectedStateRegret_def, expectedResidualRegret_def]; ring
/-- Period-`0` three-way decomposition of `expectedRegret0` into finite-horizon, state, and
residual regrets for `0 ≤ β < 1`. -/
theorem expectedRegret0_decomposition {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳)
    (n : ℕ) : expectedRegret0 M π μ θ β ν x₀ =
      expectedFiniteRegret0 M π μ hopt θ x₀ n + β ^ n * expectedStateRegret M π μ hopt θ x₀ n +
        β ^ n * expectedResidualRegret M π μ θ β ν x₀ n := by
  have htail : expectedTailRegret0 M π μ hopt θ x₀ n =
      β ^ n * expectedTailRegretN M π μ hopt θ x₀ n := by rfl
  rw [expectedRegret0_eq_finite_add_tail M π μ hβ0 hβ1 hopt θ x₀ n, htail,
    expectedTailRegretN_eq_state_add_residual M π μ hβ0 hβ1 hopt θ x₀ n]; ring
/-- Period-`n` three-way decomposition of `expectedRegretN` into finite-horizon, state, and
residual regrets for `0 < β < 1`. -/
theorem expectedRegretN_decomposition {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳)
    (n : ℕ) : expectedRegretN M π μ θ β ν x₀ n =
      expectedFiniteRegretN M π μ hopt θ x₀ n + expectedStateRegret M π μ hopt θ x₀ n +
        expectedResidualRegret M π μ θ β ν x₀ n := by
  rw [expectedRegretN_eq_finite_add_tail M π μ hβ0 hβ1 hopt θ x₀ n,
    expectedTailRegretN_eq_state_add_residual M π μ hβ0.le hβ1 hopt θ x₀ n]; ring

end ComponentsOfRegret

/-! ### Asymptotic discount optimality and vanishing expected residual regret -/

section AsymptoticDiscountOptimality
variable (π : PosteriorRule M) (μ : RandomizedPolicy M)

/-- A policy `μ` is `θ`-asymptotically discount optimal (ADO) if
`|V_{x₀}^{μ,θ}(n) - 𝔼_{x₀}^{μ,θ}[ν θ (X_n)]| → 0` as `n → ∞` for every initial state `x₀`. -/
def IsAsymptoticallyDiscountOptimal (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) : Prop :=
  ∀ x₀ : 𝒳, Tendsto (fun n ↦ |discountedValueFrom M π μ θ β x₀ n -
    ∫ ω, ν θ (stateVar n ω) ∂trajMeasure M π μ θ x₀|) atTop (𝓝 0)
/-- Definitional characterization of `IsAsymptoticallyDiscountOptimal`. -/
theorem isAsymptoticallyDiscountOptimal_def (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) :
    IsAsymptoticallyDiscountOptimal M π μ θ β ν ↔
      ∀ x₀ : 𝒳, Tendsto (fun n ↦ |discountedValueFrom M π μ θ β x₀ n -
        ∫ ω, ν θ (stateVar n ω) ∂trajMeasure M π μ θ x₀|) atTop (𝓝 0) := by rfl
/-- The absolute value inside the ADO limit equals `expectedResidualRegret` for `0 ≤ β < 1`. -/
theorem abs_discountedValueFrom_sub_eq_expectedResidualRegret {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳)
    (n : ℕ) : |discountedValueFrom M π μ θ β x₀ n -
      ∫ ω, ν θ (stateVar n ω) ∂trajMeasure M π μ θ x₀| =
        expectedResidualRegret M π μ θ β ν x₀ n := by
  rw [abs_sub_comm, ← expectedResidualRegret_def,
    abs_of_nonneg (expectedResidualRegret_nonneg M π μ θ hβ0 hβ1 hopt x₀ n)]

/-- Vanishing expected residual regret: `expectedResidualRegret ... n → 0` for every `x₀`. -/
def VanishingExpectedResidualRegret (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) : Prop :=
  ∀ x₀ : 𝒳, Tendsto (expectedResidualRegret M π μ θ β ν x₀) atTop (𝓝 0)
/-- Definitional characterization of `VanishingExpectedResidualRegret`. -/
theorem vanishingExpectedResidualRegret_def (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) :
    VanishingExpectedResidualRegret M π μ θ β ν ↔
      ∀ x₀ : 𝒳, Tendsto (expectedResidualRegret M π μ θ β ν x₀) atTop (𝓝 0) := by rfl
/-- Equivalence between `θ`-asymptotic discount optimality and vanishing expected residual regret
for any admissible policy (`0 ≤ β < 1`). -/
theorem isAsymptoticallyDiscountOptimal_iff_vanishingExpectedResidualRegret {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) :
    IsAsymptoticallyDiscountOptimal M π μ θ β ν ↔
      VanishingExpectedResidualRegret M π μ θ β ν := by
  rw [isAsymptoticallyDiscountOptimal_def, vanishingExpectedResidualRegret_def]
  simp_rw [abs_discountedValueFrom_sub_eq_expectedResidualRegret M π μ hβ0 hβ1 hopt θ]

end AsymptoticDiscountOptimality

/-! ### Temporal-difference error and convergence-in-probability characterization -/

section TemporalDifferenceError

/-- Temporal-difference error `φ^θ(x, u) = r^θ(x, u) + β ∫ ν^θ(y) Q^θ(dy | x, u) - ν^θ(x)`. -/
noncomputable def ParametricMDP.tdError (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) (x : 𝒳) (u : 𝒰) : ℝ :=
  M.bellmanEval θ β (ν θ) x u - ν θ x
/-- Definitional formula for `ParametricMDP.tdError`. -/
theorem tdError_def (θ : P) (β : ℝ) (ν : P → 𝒳 → ℝ) (x : 𝒳) (u : 𝒰) :
    M.tdError θ β ν x u = M.bellmanEval θ β (ν θ) x u - ν θ x := by rfl
/-- Joint measurability of `ParametricMDP.tdError` when `ν θ` is measurable. -/
theorem measurable_tdError (θ : P) (β : ℝ) {ν : P → 𝒳 → ℝ} (hν : Measurable (ν θ)) :
    Measurable (fun p : 𝒳 × 𝒰 ↦ M.tdError θ β ν p.1 p.2) := by
  simp_rw [tdError_def]; exact (M.measurable_bellmanEval θ β hν).sub (hν.comp measurable_fst)
/-- Nonpositivity of `ParametricMDP.tdError` at any admissible control under Bellman
optimality. -/
theorem tdError_nonpos_of_admissible {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x : 𝒳) (u : 𝒰) (hu : u ∈ M.admissible x) :
    M.tdError θ β ν x u ≤ 0 := by
  rw [tdError_def]; exact sub_nonpos.mpr (hopt.bellman_le θ x u hu)
/-- `ParametricMDP.tdError` vanishes at the Bellman-optimal control `μ_opt θ x`. -/
theorem tdError_optimal_eq_zero {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x : 𝒳) :
    M.tdError θ β ν x (μ_opt θ x) = 0 := by
  rw [tdError_def, hopt.bellman_attain θ x, sub_self]
/-- Uniform bound `2 * B / (1 - β)` on `|M.tdError θ β ν x u|` under expected-reward bound
`B`. -/
theorem abs_tdError_le_of_bound {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (hB : ∀ γ x u, |M.expectedReward γ x u| ≤ B) (θ : P) (x : 𝒳) (u : 𝒰) :
    |M.tdError θ β ν x u| ≤ 2 * B / (1 - β) := by
  have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
  have hint : Integrable (ν θ) (M.transitionKernel θ (x, u)) :=
    (integrable_const (B / (1 - β))).mono' (hopt.ν_measurable θ).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; exact hopt.abs_value_le_of_bound hβ0 hβ1 hB θ y)
  have hbell : |M.bellmanEval θ β (ν θ) x u| ≤ B / (1 - β) := by
    rw [M.bellmanEval_def]
    calc |M.expectedReward θ x u + β * ∫ y, ν θ y ∂M.transitionKernel θ (x, u)|
        ≤ B + β * (B / (1 - β)) := (abs_add_le _ _).trans (add_le_add (hB θ x u) (by
          rw [abs_mul, abs_of_nonneg hβ0]; exact mul_le_mul_of_nonneg_left
            (abs_integral_le_of_bound hint (hopt.abs_value_le_of_bound hβ0 hβ1 hB θ)) hβ0))
      _ = B / (1 - β) := by field_simp [h1β]; ring
  rw [tdError_def]; linarith [(abs_sub (M.bellmanEval θ β (ν θ) x u) (ν θ x)).trans
    (add_le_add hbell (hopt.abs_value_le_of_bound hβ0 hβ1 hB θ x)),
    show B / (1 - β) + B / (1 - β) = 2 * B / (1 - β) by ring]
/-- Uniform bound `2 * M.rewardBound / (1 - β)` on `|M.tdError θ β ν x u|`. -/
theorem abs_tdError_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (θ : P) (x : 𝒳) (u : 𝒰) : |M.tdError θ β ν x u| ≤ 2 * M.rewardBound / (1 - β) :=
  abs_tdError_le_of_bound M hβ0 hβ1 hopt M.abs_expectedReward_le_rewardBound θ x u

variable (π : PosteriorRule M) (μ : RandomizedPolicy M)

private lemma integrable_tdError_trajMeasure {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (θ : P) (x₀ : 𝒳) (t : ℕ) :
    Integrable (fun ω ↦ M.tdError θ β ν (stateVar t ω) (controlVar t ω))
      (trajMeasure M π μ θ x₀) :=
  (integrable_const (2 * M.rewardBound / (1 - β))).mono'
    ((measurable_tdError M θ β (hopt.ν_measurable θ)).comp
      ((measurable_stateVar t).prodMk (measurable_controlVar t))).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_tdError_le M hβ0 hβ1 hopt θ _ _)
/-- Almost-sure nonpositivity of `M.tdError θ β ν (stateVar t ω) (controlVar t ω)` under any
admissible policy. -/
theorem ae_tdError_nonpos {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (t : ℕ) :
    ∀ᵐ ω ∂trajMeasure M π μ θ x₀, M.tdError θ β ν (stateVar t ω) (controlVar t ω) ≤ 0 := by
  filter_upwards [ae_admissibleTraj M π μ θ x₀] with ω hω; rw [mem_admissibleTraj] at hω
  exact tdError_nonpos_of_admissible M hopt θ _ _ (by simpa using hω t)
private lemma neg_integral_tdError_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (θ : P) (x₀ : 𝒳) (t : ℕ) :
    0 ≤ - ∫ ω, M.tdError θ β ν (stateVar t ω) (controlVar t ω) ∂trajMeasure M π μ θ x₀ := by
  have hle0 := integral_mono_ae (integrable_tdError_trajMeasure M π μ hβ0 hβ1 hopt θ x₀ t)
    (integrable_const 0) (ae_tdError_nonpos M π μ hopt θ x₀ t)
  rw [integral_const, smul_zero] at hle0; exact neg_nonneg.mpr hle0

/-- Expected temporal-difference error identity equating `𝔼[φ^θ(X_t, U_t)]` to
`𝔼[R_t + β ν^θ(X_{t+1}) - ν^θ(X_t)]`. -/
theorem integral_tdError_eq_bellman_diff {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (t : ℕ) :
    ∫ ω, M.tdError θ β ν (stateVar t ω) (controlVar t ω) ∂trajMeasure M π μ θ x₀ =
      ∫ ω, ((rewardVar t ω : ℝ) + β * ν θ (stateVar (t + 1) ω) - ν θ (stateVar t ω))
        ∂trajMeasure M π μ θ x₀ := by
  obtain ⟨C, hC⟩ := hopt.ν_bdd θ; let Q := trajMeasure M π μ θ x₀
  let B := M.rewardBound + |β| * C
  have hν_int (p : 𝒳 × 𝒰) : Integrable (ν θ) (M.transitionKernel θ p) :=
    (integrable_const C).mono' (hopt.ν_measurable θ).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)
  have hbell_bdd (x u) : |M.bellmanEval θ β (ν θ) x u| ≤ B := by
    rw [M.bellmanEval_def]; refine (abs_add_le _ _).trans (add_le_add
      (M.abs_expectedReward_le_rewardBound _ _ _) ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      (abs_integral_le_of_bound (hν_int (x, u)) hC) (abs_nonneg β)
  have hint₁ : Integrable (fun ω ↦ M.tdError θ β ν (stateVar t ω) (controlVar t ω)) Q :=
    (integrable_const (B + C)).mono' ((measurable_tdError M θ β (hopt.ν_measurable θ)).comp
      ((measurable_stateVar t).prodMk (measurable_controlVar t))).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, tdError_def]
        exact (abs_sub _ _).trans (add_le_add (hbell_bdd _ _) (hC _)))
  have hint₂ : Integrable
      (fun ω ↦ (rewardVar t ω : ℝ) + β * ν θ (stateVar (t + 1) ω) - ν θ (stateVar t ω)) Q :=
    ((integrable_rewardVar_coe M t).add
      ((integrable_optimalValue_stateVar M π μ hopt θ x₀ (t + 1)).const_mul β)).sub
      (integrable_optimalValue_stateVar M π μ hopt θ x₀ t)
  rw [← sub_eq_zero, ← integral_sub hint₁ hint₂]
  let g : History 𝒳 𝒰 P M.Rset t → P × 𝒰 × ↥M.Rset × 𝒳 → ℝ :=
    fun h' z ↦ M.bellmanEval θ β (ν θ) h'.2 z.2.1 - ((z.2.2.1 : ℝ) + β * ν θ z.2.2.2)
  have hg_meas : Measurable (Function.uncurry g) :=
    ((M.measurable_bellmanEval θ β (hopt.ν_measurable θ)).comp
      (measurable_fst.snd.prodMk measurable_snd.snd.fst)).sub
      ((continuous_subtype_val.measurable.comp measurable_snd.snd.snd.fst).add
        (measurable_const.mul ((hopt.ν_measurable θ).comp measurable_snd.snd.snd.snd)))
  have hg_bdd : ∃ K : ℝ, ∀ h' z, |g h' z| ≤ K := ⟨2 * B, fun h' z ↦ by
    have hb₂ : |(z.2.2.1 : ℝ) + β * ν θ z.2.2.2| ≤ B := (abs_add_le _ _).trans
      (add_le_add (M.abs_coe_le_rewardBound z.2.2.1)
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC z.2.2.2) (abs_nonneg β)))
    dsimp only [g]; linarith [hbell_bdd h'.2 z.2.1,
      abs_sub (M.bellmanEval θ β (ν θ) h'.2 z.2.1) ((z.2.2.1 : ℝ) + β * ν θ z.2.2.2)]⟩
  have hcongr : (fun ω ↦ M.tdError θ β ν (stateVar t ω) (controlVar t ω) -
      ((rewardVar t ω : ℝ) + β * ν θ (stateVar (t + 1) ω) - ν θ (stateVar t ω))) = fun ω ↦
      g (historyProj t ω) (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω) := by
    ext ω; dsimp only [g]; rw [historyProj_eq_snd, tdError_def]; ring
  change ∫ ω, (M.tdError θ β ν (stateVar t ω) (controlVar t ω) -
      ((rewardVar t ω : ℝ) + β * ν θ (stateVar (t + 1) ω) - ν θ (stateVar t ω))) ∂Q = 0
  rw [hcongr, integral_one_step_eq_integral_periodKernel_real M π μ θ x₀ t hg_meas hg_bdd]
  refine (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)).trans (integral_zero _ _)
  let h' := historyProj t ω; obtain ⟨K, hK⟩ := hg_bdd
  have hm : Measurable (g h') := hg_meas.comp (measurable_const.prodMk measurable_id)
  rw [integral_periodKernel_real M π μ θ t h' hm ⟨K, hK h'⟩]
  refine (integral_congr_ae (ae_of_all _ fun γ ↦ (integral_congr_ae
    (ae_of_all _ fun u ↦ ?_)).trans (integral_zero _ _))).trans (integral_zero _ _)
  let T := M.transitionKernel θ (h'.2, u); let R := M.rewardKernel θ (h'.2, u)
  have hr : Integrable (fun r : ↥M.Rset ↦ (r : ℝ)) R :=
    (integrable_const M.rewardBound).mono' continuous_subtype_val.measurable.aestronglyMeasurable
      (ae_of_all _ M.abs_coe_le_rewardBound)
  have hx (r : ↥M.Rset) : ∫ x', g h' (γ, u, r, x') ∂T =
      M.bellmanEval θ β (ν θ) h'.2 u - ((r : ℝ) + β * ∫ x', ν θ x' ∂T) := by
    dsimp only [g]; rw [integral_sub (integrable_const (M.bellmanEval θ β (ν θ) h'.2 u))
      ((integrable_const (r : ℝ)).fun_add ((hν_int (h'.2, u)).const_mul β)),
      integral_add (integrable_const (r : ℝ)) ((hν_int (h'.2, u)).const_mul β),
      integral_const_mul, integral_const, integral_const, probReal_univ, one_smul, one_smul]
  change ∫ r : ↥M.Rset, ∫ x' : 𝒳, g h' (γ, u, r, x') ∂T ∂R = 0; simp_rw [hx]
  rw [integral_sub (integrable_const (M.bellmanEval θ β (ν θ) h'.2 u))
      (hr.fun_add (integrable_const (β * ∫ x', ν θ x' ∂T))),
    integral_add hr (integrable_const (β * ∫ x', ν θ x' ∂T)), integral_const, integral_const,
    probReal_univ, one_smul, one_smul, ← M.expectedReward_eq_integral_rewardKernel θ h'.2 u,
    M.bellmanEval_def, sub_self]

/-- Discounted temporal-difference error series representation of `expectedResidualRegret`. -/
theorem expectedResidualRegret_eq_neg_tsum_tdError {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (θ : P) (x₀ : 𝒳) (n : ℕ) : expectedResidualRegret M π μ θ β ν x₀ n =
      - ∑' k : ℕ, β ^ k * ∫ ω,
        M.tdError θ β ν (stateVar (k + n) ω) (controlVar (k + n) ω) ∂trajMeasure M π μ θ x₀ := by
  let Q := trajMeasure M π μ θ x₀
  let a (k : ℕ) : ℝ :=
    β ^ k * ∫ ω, M.tdError θ β ν (stateVar (k + n) ω) (controlVar (k + n) ω) ∂Q
  let r (k : ℕ) : ℝ := β ^ k * ∫ ω, (rewardVar (k + n) ω : ℝ) ∂Q
  let v (k : ℕ) : ℝ := β ^ k * ∫ ω, ν θ (stateVar (k + n) ω) ∂Q
  have hstep (k : ℕ) : a k = r k + (v (k + 1) - v k) := by
    dsimp only [a, r, v]
    have hrw := integrable_rewardVar_coe M (Q := Q) (k + n)
    have hν0 := integrable_optimalValue_stateVar M π μ hopt θ x₀ (k + n)
    have hν1 := integrable_optimalValue_stateVar M π μ hopt θ x₀ (k + n + 1)
    have hbd : ∫ ω, M.tdError θ β ν (stateVar (k + n) ω) (controlVar (k + n) ω) ∂Q =
        ∫ ω, ((rewardVar (k + n) ω : ℝ) + β * ν θ (stateVar (k + n + 1) ω) -
          ν θ (stateVar (k + n) ω)) ∂Q :=
      integral_tdError_eq_bellman_diff M π μ hopt θ x₀ (k + n)
    rw [integral_sub (hrw.fun_add (hν1.const_mul β)) hν0, integral_add hrw (hν1.const_mul β),
      integral_const_mul] at hbd
    rw [hbd, show k + n + 1 = k + 1 + n by omega, pow_succ']; ring
  have hsum_a : Summable a := Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right (2 * M.rewardBound / (1 - β))) fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 k)]
      exact mul_le_mul_of_nonneg_left
        (abs_integral_le_of_bound (integrable_tdError_trajMeasure M π μ hβ0 hβ1 hopt θ x₀ (k + n))
          fun _ ↦ abs_tdError_le M hβ0 hβ1 hopt θ _ _) (pow_nonneg hβ0 k)
  have hsum_r : Summable r := Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (pow_nonneg hβ0 k)
      (integral_nonneg fun ω ↦ M.Rset_nonneg _ (rewardVar (k + n) ω).2))
    (fun k ↦ mul_le_mul_of_nonneg_left (integral_le_const_of_le (integrable_rewardVar_coe M _)
      fun _ ↦ M.coe_le_rewardBound _) (pow_nonneg hβ0 k))
    ((summable_geometric_of_lt_one hβ0 hβ1).mul_right M.rewardBound)
  have hv_zero : Tendsto v atTop (𝓝 0) := by
    have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).mul
      (tendsto_const_nhds (x := M.rewardBound / (1 - β)))
    rw [zero_mul] at hlim; refine squeeze_zero_norm (fun k ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hβ0 k)]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_le_of_bound (integrable_optimalValue_stateVar M π μ hopt θ x₀ (k + n))
        fun _ ↦ hopt.abs_value_le hβ0 hβ1 θ _) (pow_nonneg hβ0 k)
  have htend_lhs := hsum_a.hasSum.tendsto_sum_nat
  have hpartial (K) : ∑ k ∈ Finset.range K, a k = (∑ k ∈ Finset.range K, r k) + v K - v 0 := by
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_range_sub]; ring
  simp_rw [hpartial] at htend_lhs
  have heq := tendsto_nhds_unique htend_lhs
    ((hsum_r.hasSum.tendsto_sum_nat.add hv_zero).sub tendsto_const_nhds)
  rw [(discountedValueFrom_eq_tsum_integral M π μ θ hβ0 hβ1 x₀ n).symm, add_zero,
    show v 0 = ∫ ω, ν θ (stateVar n ω) ∂Q by simp [v]] at heq
  change expectedResidualRegret M π μ θ β ν x₀ n = - ∑' k, a k
  rw [expectedResidualRegret_def, heq]; ring

private lemma tendsto_residualRegret_iff_neg_integral_tdError
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) :
    Tendsto (expectedResidualRegret M π μ θ β ν x₀) atTop (𝓝 0) ↔
      Tendsto (fun t ↦ - ∫ ω, M.tdError θ β ν (stateVar t ω) (controlVar t ω)
        ∂trajMeasure M π μ θ x₀) atTop (𝓝 0) := by
  let Q := trajMeasure M π μ θ x₀; let C := 2 * M.rewardBound / (1 - β)
  let d (t : ℕ) : ℝ := - ∫ ω, M.tdError θ β ν (stateVar t ω) (controlVar t ω) ∂Q
  have hd_nonneg : ∀ t, 0 ≤ d t := neg_integral_tdError_nonneg M π μ hβ0 hβ1 hopt θ x₀
  have hd_le (t : ℕ) : d t ≤ C := (neg_le_abs _).trans
    (abs_integral_le_of_bound (integrable_tdError_trajMeasure M π μ hβ0 hβ1 hopt θ x₀ t)
      fun _ ↦ abs_tdError_le M hβ0 hβ1 hopt θ _ _)
  have hsum_d (n : ℕ) : Summable (fun k : ℕ ↦ β ^ k * d (k + n)) :=
    Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg hβ0 k) (hd_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hd_le _) (pow_nonneg hβ0 k))
      ((summable_geometric_of_lt_one hβ0 hβ1).mul_right C)
  have hrep (n : ℕ) : expectedResidualRegret M π μ θ β ν x₀ n = ∑' k : ℕ, β ^ k * d (k + n) := by
    rw [expectedResidualRegret_eq_neg_tsum_tdError M π μ hβ0 hβ1 hopt θ x₀ n, ← tsum_neg]
    exact tsum_congr fun k ↦ by dsimp only [d]; ring
  refine ⟨fun hR ↦ squeeze_zero hd_nonneg (fun n ↦ ?_) hR, fun hd_zero ↦ ?_⟩
  · change d n ≤ expectedResidualRegret M π μ θ β ν x₀ n
    rw [hrep n, show d n = β ^ 0 * d (0 + n) by rw [pow_zero, one_mul, zero_add]]
    exact (hsum_d n).le_tsum 0 fun k _ ↦ mul_nonneg (pow_nonneg hβ0 k) (hd_nonneg _)
  rw [Metric.tendsto_atTop] at hd_zero ⊢; intro ε hε; have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  obtain ⟨N, hN⟩ := hd_zero ((ε / 2) * (1 - β)) (mul_pos (half_pos hε) h1β)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (expectedResidualRegret_nonneg M π μ θ hβ0 hβ1 hopt x₀ n), hrep n]
  have hterm (k : ℕ) : β ^ k * d (k + n) ≤ β ^ k * ((ε / 2) * (1 - β)) := by
    have hk := hN (k + n) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg _)] at hk
    exact mul_le_mul_of_nonneg_left hk.le (pow_nonneg hβ0 k)
  calc ∑' k : ℕ, β ^ k * d (k + n)
      ≤ ∑' k : ℕ, β ^ k * ((ε / 2) * (1 - β)) := (hsum_d n).tsum_le_tsum hterm
        ((summable_geometric_of_lt_one hβ0 hβ1).mul_right ((ε / 2) * (1 - β)))
    _ = ε / 2 := by rw [tsum_mul_right, tsum_geometric_of_lt_one hβ0 hβ1]; field_simp [h1β.ne']
    _ < ε := half_lt_self hε

/-- Vanishing expected residual regret iff `φ^θ(X_t, U_t) → 0` in probability. -/
theorem tendsto_expectedResidualRegret_zero_iff_tendstoInMeasure_tdError
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) :
    Tendsto (expectedResidualRegret M π μ θ β ν x₀) atTop (𝓝 0) ↔
      TendstoInMeasure (trajMeasure M π μ θ x₀)
        (fun t ω ↦ M.tdError θ β ν (stateVar t ω) (controlVar t ω)) (atTop : Filter ℕ) 0 := by
  rw [tendsto_residualRegret_iff_neg_integral_tdError M π μ hβ0 hβ1 hopt θ x₀,
    tendstoInMeasure_iff_measureReal_norm]
  let Q := trajMeasure M π μ θ x₀; let C := 2 * M.rewardBound / (1 - β)
  let X (t : ℕ) (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ :=
    M.tdError θ β ν (stateVar t ω) (controlVar t ω)
  let A (δ : ℝ) (t : ℕ) : Set (SampleSpace 𝒳 𝒰 P M.Rset) :=
    {ω | δ ≤ ‖X t ω - (0 : SampleSpace _ _ _ _ → ℝ) ω‖}
  have hX_meas (t : ℕ) : Measurable (X t) :=
    (measurable_tdError M θ β (hopt.ν_measurable θ)).comp
      ((measurable_stateVar t).prodMk (measurable_controlVar t))
  have hA_meas (δ : ℝ) (t : ℕ) : MeasurableSet (A δ t) :=
    measurableSet_le measurable_const ((hX_meas t).sub measurable_const).norm
  have hX_int : ∀ t, Integrable (X t) Q := integrable_tdError_trajMeasure M π μ hβ0 hβ1 hopt θ x₀
  constructor
  · intro hd ε hε
    have hlim : Tendsto (fun t ↦ (- ∫ ω, X t ω ∂Q) / ε) atTop (𝓝 0) := by
      have hc := hd.div_const ε; rwa [zero_div] at hc
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun t ↦ (le_div_iff₀' hε).mpr ?_) hlim
    have hle_ae : ((A ε t).indicator fun _ ↦ ε) ≤ᵐ[Q] fun ω ↦ -(X t ω) := by
      filter_upwards [ae_tdError_nonpos M π μ hopt θ x₀ t] with ω hω
      by_cases hm : ω ∈ A ε t
      · rw [Set.indicator_of_mem hm]; have h1 : ε ≤ ‖X t ω - 0‖ := hm
        rwa [sub_zero, Real.norm_eq_abs, abs_of_nonpos hω] at h1
      · rw [Set.indicator_of_notMem hm]; exact neg_nonneg.mpr hω
    have hint_le := integral_mono_ae ((integrable_const ε).indicator (hA_meas ε t))
      (show Integrable (fun ω ↦ -(X t ω)) Q from (hX_int t).neg) hle_ae
    rwa [integral_indicator_const _ (hA_meas ε t), smul_eq_mul, mul_comm, integral_neg] at hint_le
  · intro hprob; rw [Metric.tendsto_atTop]; intro ε hε
    have hc : Tendsto (fun t ↦ C * Q.real (A (ε / 2) t)) atTop (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul (hprob (ε / 2) (half_pos hε))
    rw [mul_zero] at hc
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hc.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N, fun t ht ↦ ?_⟩
    have hpt (ω) : -(X t ω) ≤ ε / 2 + C * (A (ε / 2) t).indicator (fun _ ↦ (1 : ℝ)) ω := by
      by_cases hm : ω ∈ A (ε / 2) t
      · rw [Set.indicator_of_mem hm, mul_one]
        have hleC := (neg_le_abs _).trans
          (abs_tdError_le M hβ0 hβ1 hopt θ (stateVar t ω) (controlVar t ω))
        change -(X t ω) ≤ C at hleC; linarith [half_pos hε]
      · rw [Set.indicator_of_notMem hm, mul_zero, add_zero]
        have hlt : ¬ ε / 2 ≤ ‖X t ω - 0‖ := hm
        rw [sub_zero, Real.norm_eq_abs] at hlt; exact (neg_le_abs _).trans (not_le.mp hlt).le
    have h1 : Integrable (fun ω ↦ C * (A (ε / 2) t).indicator (fun _ ↦ (1 : ℝ)) ω) Q :=
      ((integrable_const (1 : ℝ) : Integrable _ Q).indicator (hA_meas (ε / 2) t)).const_mul C
    have hub := integral_mono (show Integrable (fun ω ↦ -(X t ω)) Q from (hX_int t).neg)
      ((integrable_const (ε / 2)).fun_add h1) hpt
    rw [integral_neg, integral_add (integrable_const _) h1, integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_indicator_const _ (hA_meas (ε / 2) t),
      smul_eq_mul, mul_one] at hub
    rw [Real.dist_eq, sub_zero]; change |- ∫ ω, X t ω ∂Q| < ε
    rw [abs_of_nonneg (neg_integral_tdError_nonneg M π μ hβ0 hβ1 hopt θ x₀ t)]; linarith [hN t ht]
/-- Global equivalence between `VanishingExpectedResidualRegret` and convergence in probability
of `M.tdError θ β ν (X_t) (U_t)` to `0` across all initial states. -/
theorem vanishingExpectedResidualRegret_iff_forall_tendstoInMeasure_tdError
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) :
    VanishingExpectedResidualRegret M π μ θ β ν ↔
      ∀ x₀ : 𝒳, TendstoInMeasure (trajMeasure M π μ θ x₀)
        (fun t ω ↦ M.tdError θ β ν (stateVar t ω) (controlVar t ω)) (atTop : Filter ℕ) 0 := by
  rw [vanishingExpectedResidualRegret_def]
  exact forall_congr' fun x₀ ↦
    tendsto_expectedResidualRegret_zero_iff_tendstoInMeasure_tdError M π μ hβ0 hβ1 hopt θ x₀
end TemporalDifferenceError

/-! ### Conditional expectation factorization and uniform lower bound on `tdError` -/

section StationaryOptimalTDError
variable (π : PosteriorRule M)

/-- Under the certainty-equivalence stationary policy `stationaryPolicy M μ_opt ...`, the
temporal-difference error vanishes almost surely on `{paramVar t ω = θ}`. -/
theorem ae_tdError_eq_zero_of_paramVar_eq {β : ℝ} {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (t : ℕ) :
    ∀ᵐ ω ∂trajMeasure M π (stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible) θ x₀,
      paramVar t ω = θ → M.tdError θ β ν (stateVar t ω) (controlVar t ω) = 0 := by
  let τ := stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible
  let S : Set (P × 𝒳 × 𝒰) := {p | p.1 = θ ∧ M.tdError θ β ν p.2.1 p.2.2 ≠ 0}
  have hS : MeasurableSet S := (measurableSet_eq_fun measurable_fst measurable_const).inter
    ((measurableSet_eq_fun ((measurable_tdError M θ β (hopt.ν_measurable θ)).comp measurable_snd)
      measurable_const).compl)
  let g (h' : History 𝒳 𝒰 P M.Rset t) (z : P × 𝒰 × ↥M.Rset × 𝒳) : ℝ≥0∞ :=
    S.indicator 1 (z.1, h'.2, z.2.1)
  have hg : Measurable (Function.uncurry g) := (measurable_const.indicator hS).comp
    (measurable_snd.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd.fst))
  rw [ae_iff]
  have hset : {ω : SampleSpace 𝒳 𝒰 P M.Rset |
      ¬ (paramVar t ω = θ → M.tdError θ β ν (stateVar t ω) (controlVar t ω) = 0)} =
      (fun ω ↦ (paramVar t ω, (historyProj t ω).2, controlVar t ω)) ⁻¹' S := by
    ext ω; simp [S, not_imp]
  have hm_pre : Measurable (fun ω : SampleSpace 𝒳 𝒰 P M.Rset ↦
      (paramVar t ω, (historyProj t ω).2, controlVar t ω)) := (measurable_paramVar t).prodMk
    ((measurable_snd.comp (measurable_historyProj t)).prodMk (measurable_controlVar t))
  rw [hset, ← lintegral_indicator_one (hS.preimage hm_pre)]
  change ∫⁻ ω, g (historyProj t ω)
    (paramVar t ω, controlVar t ω, rewardVar t ω, stateVar (t + 1) ω) ∂trajMeasure M π τ θ x₀ = 0
  rw [lintegral_one_step_eq_lintegral_periodKernel M π τ θ x₀ t hg]
  have hzero (h') : ∫⁻ z, g h' z ∂periodKernel M π τ θ t h' = 0 := by
    have hm : Measurable (g h') := hg.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_periodKernel M π τ θ t h' hm]
    have hinner (γ) : ∫⁻ u, ∫⁻ r, ∫⁻ x', g h' (γ, u, r, x')
        ∂M.transitionKernel θ (h'.2, u) ∂M.rewardKernel θ (h'.2, u) ∂τ.kernel t (h', γ) = 0 := by
      simp_rw [show ∀ u r x', g h' (γ, u, r, x') = S.indicator 1 (γ, h'.2, u) from
        fun _ _ _ ↦ rfl, lintegral_const, measure_univ, mul_one]
      have hmu : Measurable (fun u : 𝒰 ↦ S.indicator (1 : P × 𝒳 × 𝒰 → ℝ≥0∞) (γ, h'.2, u)) :=
        (measurable_const.indicator hS).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [stationaryPolicy_kernel_apply, lintegral_dirac' _ hmu]
      by_cases hγ : γ = θ
      · subst hγ; simp [S, tdError_optimal_eq_zero M hopt γ h'.2]
      · simp [S, hγ]
    simp_rw [hinner, lintegral_zero]
  simp_rw [hzero, lintegral_zero]

/-- Conditional expectation factorization `𝔼[φ^θ(X_t, U_t)] = ℙ(Θ_t ≠ θ) * 𝔼[φ^θ | Θ_t ≠ θ]`. -/
theorem integral_tdError_stationaryOptimal_eq_prob_ne_mul_setAverage
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰}
    (hopt : M.IsBellmanOptimal β ν μ_opt) (θ : P) (x₀ : 𝒳) (t : ℕ) :
    ∫ ω, M.tdError θ β ν (stateVar t ω) (controlVar t ω)
        ∂trajMeasure M π (stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible) θ x₀ =
      (trajMeasure M π (stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible) θ x₀).real
          {ω | paramVar t ω ≠ θ} *
        ⨍ ω in {ω | paramVar t ω ≠ θ}, M.tdError θ β ν (stateVar t ω) (controlVar t ω)
          ∂trajMeasure M π
            (stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible) θ x₀ := by
  let τ := stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible
  let Q := trajMeasure M π τ θ x₀
  let A : Set (SampleSpace 𝒳 𝒰 P M.Rset) := {ω | paramVar t ω ≠ θ}
  let f (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ := M.tdError θ β ν (stateVar t ω) (controlVar t ω)
  have hA : MeasurableSet A :=
    (measurableSet_eq_fun (measurable_paramVar t) measurable_const).compl
  have hcompl_zero : ∫ ω in Aᶜ, f ω ∂Q = 0 := by
    rw [← integral_indicator hA.compl, integral_congr_ae (g := fun _ ↦ (0 : ℝ))
      ((ae_tdError_eq_zero_of_paramVar_eq M π hopt θ x₀ t).mono fun ω hω ↦ by
        by_cases hm : ω ∈ Aᶜ
        · rw [Set.indicator_of_mem hm]; exact hω (not_not.mp hm)
        · simp [hm]), integral_zero]
  have htot := integral_add_compl hA (integrable_tdError_trajMeasure M π τ hβ0 hβ1 hopt θ x₀ t)
  rw [hcompl_zero, add_zero] at htot
  rw [← htot, ← smul_eq_mul, MeasureTheory.measure_smul_setAverage f (measure_ne_top Q A)]

/-- Uniform lower bound `-2 * B * ((1 + β) / (1 - β))` on `⨍ ω in {Θ_t ≠ θ}, φ^θ(X_t, U_t) ∂Q`. -/
theorem neg_two_mul_bound_le_setAverage_tdError_paramVar_ne {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (hB0 : 0 ≤ B)
    (hB : ∀ γ x u, |M.expectedReward γ x u| ≤ B) (θ : P) (x₀ : 𝒳) (t : ℕ) :
    -2 * B * ((1 + β) / (1 - β)) ≤
      ⨍ ω in {ω | paramVar t ω ≠ θ}, M.tdError θ β ν (stateVar t ω) (controlVar t ω)
        ∂trajMeasure M π (stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible) θ x₀ := by
  let τ := stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible
  let Q := trajMeasure M π τ θ x₀
  let A : Set (SampleSpace 𝒳 𝒰 P M.Rset) := {ω | paramVar t ω ≠ θ}
  let f (ω : SampleSpace 𝒳 𝒰 P M.Rset) : ℝ := M.tdError θ β ν (stateVar t ω) (controlVar t ω)
  let L : ℝ := -2 * B * ((1 + β) / (1 - β)); have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hL_nonpos : L ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (by linarith) h1β.le)
  have hpt (ω) : L ≤ f ω := by
    have habs : -(2 * B / (1 - β)) ≤ f ω :=
      neg_le_of_abs_le (abs_tdError_le_of_bound M hβ0 hβ1 hopt hB θ _ _)
    have hle1 : 2 * B / (1 - β) ≤ 2 * B * ((1 + β) / (1 - β)) := by
      rw [show 2 * B / (1 - β) = 2 * B * (1 / (1 - β)) by ring]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ 1 + β) h1β.le)
        (mul_nonneg zero_le_two hB0)
    dsimp only [L]; linarith
  change L ≤ ⨍ ω in A, f ω ∂Q
  by_cases hQA : Q A = 0
  · rw [MeasureTheory.setAverage_eq, Measure.real, hQA, ENNReal.toReal_zero, inv_zero, zero_smul]
    exact hL_nonpos
  · rw [← MeasureTheory.setAverage_const hQA (measure_ne_top Q A) L,
      MeasureTheory.setAverage_eq, MeasureTheory.setAverage_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (integral_mono (integrable_const L).integrableOn
      (integrable_tdError_trajMeasure M π τ hβ0 hβ1 hopt θ x₀ t).integrableOn hpt)
      (inv_nonneg.mpr measureReal_nonneg)
/-- Uniform lower bound `-2 * M.rewardBound * ((1 + β) / (1 - β))` on the conditional expected
temporal-difference error given `Θ_t ≠ θ`. -/
theorem neg_two_mul_rewardBound_le_setAverage_tdError_paramVar_ne {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (θ : P) (x₀ : 𝒳) (t : ℕ) : -2 * M.rewardBound * ((1 + β) / (1 - β)) ≤
      ⨍ ω in {ω | paramVar t ω ≠ θ}, M.tdError θ β ν (stateVar t ω) (controlVar t ω)
        ∂trajMeasure M π (stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible) θ x₀ :=
  neg_two_mul_bound_le_setAverage_tdError_paramVar_ne M π hβ0 hβ1 hopt
    M.rewardBound_nonneg M.abs_expectedReward_le_rewardBound θ x₀ t

/-- Upper bound on `-𝔼[φ^θ(X_t, U_t)]` by `2 * B * ((1 + β) / (1 - β)) * ℙ(Θ_t ≠ θ)` under
an expected-reward bound `B ≥ 0`. -/
theorem neg_integral_tdError_stationaryOptimal_le {β B : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt) (hB0 : 0 ≤ B)
    (hB : ∀ γ x u, |M.expectedReward γ x u| ≤ B) (θ : P) (x₀ : 𝒳) (t : ℕ) :
    -(∫ ω, M.tdError θ β ν (stateVar t ω) (controlVar t ω)
        ∂trajMeasure M π (stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible) θ x₀) ≤
      2 * B * ((1 + β) / (1 - β)) *
        (trajMeasure M π (stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible) θ x₀).real
          {ω | paramVar t ω ≠ θ} := by
  rw [integral_tdError_stationaryOptimal_eq_prob_ne_mul_setAverage M π hβ0 hβ1 hopt θ x₀ t]
  have hcond := neg_two_mul_bound_le_setAverage_tdError_paramVar_ne M π hβ0 hβ1 hopt hB0 hB θ x₀ t
  have hmul := mul_le_mul_of_nonneg_left hcond (measureReal_nonneg
    (μ := trajMeasure M π (stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible) θ x₀)
    (s := {ω | paramVar t ω ≠ θ}))
  linarith
/-- Upper bound on `-𝔼[φ^θ(X_t, U_t)]` by `2 * M.rewardBound * ((1 + β) / (1 - β)) * ℙ(Θ_t ≠ θ)`. -/
theorem neg_integral_tdError_stationaryOptimal_le_rewardBound {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {ν : P → 𝒳 → ℝ} {μ_opt : P → 𝒳 → 𝒰} (hopt : M.IsBellmanOptimal β ν μ_opt)
    (θ : P) (x₀ : 𝒳) (t : ℕ) : -(∫ ω, M.tdError θ β ν (stateVar t ω) (controlVar t ω)
        ∂trajMeasure M π (stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible) θ x₀) ≤
      2 * M.rewardBound * ((1 + β) / (1 - β)) *
        (trajMeasure M π (stationaryPolicy M μ_opt hopt.μ_measurable hopt.μ_admissible) θ x₀).real
          {ω | paramVar t ω ≠ θ} :=
  neg_integral_tdError_stationaryOptimal_le M π hβ0 hβ1 hopt
    M.rewardBound_nonneg M.abs_expectedReward_le_rewardBound θ x₀ t

end StationaryOptimalTDError

end Papers.arxiv_2405_08253
