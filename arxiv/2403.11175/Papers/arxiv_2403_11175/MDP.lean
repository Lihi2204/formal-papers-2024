module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingru Li, Zhi-Quan Luo, "Prior-dependent
   analysis of posterior sampling reinforcement learning with function approximation",
   arXiv:2403.11175 (v1), https://arxiv.org/abs/2403.11175v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Process.Filtration

import Mathlib.Data.List.MinMax
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Finite-Horizon Measurable MDPs, Value Iteration, Simulation Lemma, and Linear Mixture Kernels

Formalization in Lean with standard axioms of the Markov decision process foundations, dynamic
programming value iteration, trajectory rollouts, estimation error decomposition, martingale
difference conditional expectation identity, simulation lemma, and value-correlated linear
mixture MDP structures from Yingru Li and Zhi-Quan Luo, *"Prior-dependent analysis of posterior
sampling reinforcement learning with function approximation"* (`arXiv:2403.11175v1`).

## Main declarations

- `Papers.arxiv_2403_11175.FiniteHorizonMDP`, `Papers.arxiv_2403_11175.DetPolicy`,
  `Papers.arxiv_2403_11175.kernelOp`: measurable finite-horizon Markov decision processes on
  general state and action spaces, deterministic Markov policies, and one-step transition
  expectation operators.
- `Papers.arxiv_2403_11175.valFun`, `Papers.arxiv_2403_11175.qValFun`,
  `Papers.arxiv_2403_11175.expectedVal`, `Papers.arxiv_2403_11175.IsOptimalPolicy`,
  `Papers.arxiv_2403_11175.isOptimalPolicy_of_bellman_greedy`,
  `Papers.arxiv_2403_11175.dpviPolicy`, `Papers.arxiv_2403_11175.isOptimalPolicy_dpviPolicy`:
  stage-$h$ state and action value functions, expected policy value, Bellman optimality sufficiency,
  and backward dynamic programming value iteration.
- `Papers.arxiv_2403_11175.trajMeasureMDP`,
  `Papers.arxiv_2403_11175.estimation_error_decomposition`,
  `Papers.arxiv_2403_11175.abs_estimation_error_decomposition`,
  `Papers.arxiv_2403_11175.martingale_diff_condExp`,
  `Papers.arxiv_2403_11175.simulation_lemma`: Ionescu–Tulcea on-policy trajectory measure,
  one-step estimation error decomposition, conditional-kernel martingale difference vanishing, and
  the value-targeted simulation lemma.
- `Papers.arxiv_2403_11175.valueCorFeat`, `Papers.arxiv_2403_11175.IsLinearMixtureKernel`,
  `Papers.arxiv_2403_11175.isLinearMixtureKernel_of_withDensity`,
  `Papers.arxiv_2403_11175.AsmpFeature`,
  `Papers.arxiv_2403_11175.norm_valueCorFeat_le_of_mem_Icc`,
  `Papers.arxiv_2403_11175.measurable_valueCorFeat_param`: value-correlated features, linear
  mixture transition kernels from Radon–Nikodym densities, feature norm bounds, and joint
  parametric measurability.

## Source correspondence

- `sections/pre.tex`:
  - Finite-horizon MDP and deterministic policies: `FiniteHorizonMDP`, `DetPolicy`, `kernelOp`,
    `valFun`, `qValFun`, `expectedVal`, `IsOptimalPolicy`.
  - Linear mixture MDPs and : `valueCorFeat`,
    `IsLinearMixtureKernel`, `isLinearMixtureKernel_of_withDensity`.
- `sections/statement.tex`:
  - : `AsmpFeature`, `norm_valueCorFeat_le_of_mem_Icc`,
    `measurable_valueCorFeat_param`.
- `sections/analysis_perspective.tex`:
  - : `isOptimalPolicy_of_bellman_greedy`, `dpviPolicy`,
    `isOptimalPolicy_dpviPolicy`.
  - : `trajMeasureMDP`, `simulation_lemma`.
- `appendix/prelim_proofs.tex`:
  - : `estimation_error_decomposition`,
    `abs_estimation_error_decomposition`.
  - : `martingale_diff_condExp`, `condExp_stage_martingaleDiff`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11175

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Finite-Horizon Measurable MDPs and Deterministic Policies -/

section CoreDefinitions

/-- A finite-horizon Markov decision process $M = (\mathcal{S}, \mathcal{A}, P, R, H, \rho)$ on
general measurable state and action spaces with horizon $H \in \mathbb{N}$ and rewards in $[0, 1]$.
-/
@[ext]
structure FiniteHorizonMDP (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] (H : ℕ) where
  /-- Stage-$h$ transition probability kernel $P(h, s, a) \in \Delta(\mathcal{S})$. -/
  transition : Fin H → S → A → Measure S
  /-- Every state-action transition measure is a probability measure. -/
  isProbabilityMeasure_transition : ∀ h s a, IsProbabilityMeasure (transition h s a)
  /-- Joint measurability of the transition kernel on $\mathcal{S} \times \mathcal{A}$. -/
  measurable_transition : ∀ h, Measurable (fun p : S × A ↦ transition h p.1 p.2)
  /-- Stage-$h$ expected reward function $R(h, s, a) \in [0, 1]$. -/
  reward : Fin H → S → A → ℝ
  /-- Joint measurability of the reward function on $\mathcal{S} \times \mathcal{A}$. -/
  measurable_reward : ∀ h, Measurable (fun p : S × A ↦ reward h p.1 p.2)
  /-- Boundedness of rewards in $[0, 1]$. -/
  reward_mem_Icc : ∀ h s a, reward h s a ∈ Set.Icc (0 : ℝ) 1
  /-- Initial state distribution $\rho \in \Delta(\mathcal{S})$. -/
  initDist : Measure S
  /-- The initial state distribution is a probability measure. -/
  isProbabilityMeasure_initDist : IsProbabilityMeasure initDist

instance instIsProbabilityMeasureTransition {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) (h : Fin H) (s : S) (a : A) :
    IsProbabilityMeasure (M.transition h s a) :=
  M.isProbabilityMeasure_transition h s a

instance instIsProbabilityMeasureInitDist {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) :
    IsProbabilityMeasure M.initDist :=
  M.isProbabilityMeasure_initDist

/-- The state space of any `FiniteHorizonMDP` is nonempty since `M.initDist` is a probability
measure. -/
lemma FiniteHorizonMDP.nonempty_state {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) : Nonempty S := by
  by_contra hne
  have hemp : (Set.univ : Set S) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne)
  have h1 : M.initDist Set.univ = 1 := IsProbabilityMeasure.measure_univ
  rw [hemp, measure_empty] at h1
  exact zero_ne_one h1

/-- Stage-`h` transition kernel viewed as a `ProbabilityTheory.Kernel (S × A) S`. -/
def FiniteHorizonMDP.transitionKernel {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) (h : Fin H) : Kernel (S × A) S where
  toFun p := M.transition h p.1 p.2
  measurable' := M.measurable_transition h

instance instIsMarkovKernelTransitionKernel {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) (h : Fin H) :
    IsMarkovKernel (M.transitionKernel h) :=
  ⟨fun p ↦ M.isProbabilityMeasure_transition h p.1 p.2⟩

/-- A deterministic Markov policy $\pi = \{\pi_h\}_{h=0}^{H-1}$ mapping each stage $h$ and state
$s \in \mathcal{S}$ measurably to an action $a \in \mathcal{A}$. -/
@[ext]
structure DetPolicy (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] (H : ℕ) where
  /-- Stage-$h$ action selection map $\pi_h : \mathcal{S} \to \mathcal{A}$. -/
  act : Fin H → S → A
  /-- Measurability of the stage-$h$ action map. -/
  measurable_act : ∀ h, Measurable (act h)

/-- One-step transition expectation operator $(P V)(h, s, a) = \int_{\mathcal{S}} V(s') \,
\mathrm{d}P(h, s, a)(s')$. -/
@[expose] def kernelOp {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (V : S → ℝ) (h : Fin H) (s : S) (a : A) : ℝ :=
  ∫ s', V s' ∂(M.transition h s a)

/-- Definitional unfolding of `kernelOp`. -/
lemma kernelOp_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (V : S → ℝ) (h : Fin H) (s : S) (a : A) :
    kernelOp M V h s a = ∫ s', V s' ∂(M.transition h s a) := rfl

/-- Evaluation formula for `kernelOp`. -/
@[simp, grind =]
lemma kernelOp_apply {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (V : S → ℝ) (h : Fin H) (s : S) (a : A) :
    kernelOp M V h s a = ∫ s', V s' ∂(M.transition h s a) := rfl

/-- Applying `kernelOp` to the zero function yields zero. -/
lemma kernelOp_zero {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (h : Fin H) (s : S) (a : A) :
    kernelOp M 0 h s a = 0 := by
  simp [kernelOp]

/-- Applying `kernelOp` to a constant function yields that constant. -/
lemma kernelOp_const {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (c : ℝ) (h : Fin H) (s : S) (a : A) :
    kernelOp M (fun _ ↦ c) h s a = c := by
  simp [kernelOp]

private lemma integrable_of_mem_Icc {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] {V : S → ℝ} (hV : Measurable V) {a b : ℝ}
    (hbdd : ∀ s, V s ∈ Set.Icc a b) : Integrable V μ := by
  refine Integrable.mono' (integrable_const (max |a| |b|)) hV.aestronglyMeasurable ?_
  filter_upwards with s
  rw [Real.norm_eq_abs, abs_le]
  have hs := hbdd s
  constructor
  · have h1 : -|a| ≤ a := neg_abs_le a
    have h2 : |a| ≤ max |a| |b| := le_max_left _ _
    linarith [hs.1]
  · have h1 : b ≤ |b| := le_abs_self b
    have h2 : |b| ≤ max |a| |b| := le_max_right _ _
    linarith [hs.2]

private lemma integrable_of_abs_le {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] {V : S → ℝ} (hV : Measurable V) {C : ℝ}
    (hbdd : ∀ s, |V s| ≤ C) : Integrable V μ := by
  refine Integrable.mono' (integrable_const C) hV.aestronglyMeasurable ?_
  filter_upwards with s
  exact hbdd s

/-- Joint measurability of `(s, a) ↦ kernelOp M V h s a` when `V` is measurable. -/
theorem measurable_kernelOp_prod {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (h : Fin H) {V : S → ℝ} (hV : Measurable V) :
    Measurable (fun p : S × A ↦ kernelOp M V h p.1 p.2) :=
  (hV.stronglyMeasurable.integral_kernel (κ := M.transitionKernel h)).measurable

/-- State measurability of `s ↦ kernelOp M V h s a` for fixed action `a`. -/
theorem measurable_kernelOp {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (h : Fin H) {V : S → ℝ} (hV : Measurable V) (a : A) :
    Measurable (fun s : S ↦ kernelOp M V h s a) :=
  (measurable_kernelOp_prod M h hV).comp (measurable_id.prodMk measurable_const)

/-- State measurability of `s ↦ kernelOp M V h s (π.act h s)` along a deterministic policy `π`. -/
theorem measurable_kernelOp_policy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin H) {V : S → ℝ}
    (hV : Measurable V) :
    Measurable (fun s : S ↦ kernelOp M V h s (π.act h s)) :=
  (measurable_kernelOp_prod M h hV).comp (measurable_id.prodMk (π.measurable_act h))

/-- Nonnegativity of `kernelOp M V` when `V` is pointwise nonnegative. -/
theorem kernelOp_nonneg {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (h : Fin H) (s : S) (a : A) {V : S → ℝ}
    (hV : ∀ s', 0 ≤ V s') :
    0 ≤ kernelOp M V h s a :=
  integral_nonneg hV

/-- Upper bound `kernelOp M V h s a ≤ C` when `V s' ∈ [0, C]` for all `s'`. -/
theorem kernelOp_le_of_mem_Icc {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (h : Fin H) (s : S) (a : A) {C : ℝ} {V : S → ℝ}
    (hV : ∀ s', V s' ∈ Set.Icc (0 : ℝ) C) :
    kernelOp M V h s a ≤ C := by
  have ⟨s₀⟩ := M.nonempty_state
  have hC : 0 ≤ C := (hV s₀).1.trans (hV s₀).2
  by_cases hint : Integrable V (M.transition h s a)
  · exact (integral_mono hint (integrable_const C) fun s' ↦ (hV s').2).trans_eq (by simp)
  · rw [kernelOp, integral_undef hint]
    exact hC

/-- Interval preservation `kernelOp M V h s a ∈ [0, C]` when `V s' ∈ [0, C]` for all `s'`. -/
theorem kernelOp_mem_Icc {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (h : Fin H) (s : S) (a : A) {C : ℝ} {V : S → ℝ}
    (hV : ∀ s', V s' ∈ Set.Icc (0 : ℝ) C) :
    kernelOp M V h s a ∈ Set.Icc (0 : ℝ) C :=
  ⟨kernelOp_nonneg M h s a fun s' ↦ (hV s').1, kernelOp_le_of_mem_Icc M h s a hV⟩

/-- Monotonicity of `kernelOp` for integrable value functions. -/
theorem kernelOp_mono {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (h : Fin H) (s : S) (a : A) {V W : S → ℝ}
    (hV : Integrable V (M.transition h s a)) (hW : Integrable W (M.transition h s a))
    (hVW : ∀ s', V s' ≤ W s') :
    kernelOp M V h s a ≤ kernelOp M W h s a :=
  integral_mono hV hW hVW

/-- Linearity of `kernelOp` with respect to subtraction of integrable functions. -/
theorem kernelOp_sub {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (h : Fin H) (s : S) (a : A) {V W : S → ℝ}
    (hV : Integrable V (M.transition h s a)) (hW : Integrable W (M.transition h s a)) :
    kernelOp M (fun s' ↦ V s' - W s') h s a = kernelOp M V h s a - kernelOp M W h s a :=
  integral_sub hV hW

/-- Triangle inequality `|kernelOp M V h s a| ≤ kernelOp M |V| h s a`. -/
theorem abs_kernelOp_le_kernelOp_abs {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (h : Fin H) (s : S) (a : A) (V : S → ℝ) :
    |kernelOp M V h s a| ≤ kernelOp M (fun s' ↦ |V s'|) h s a := by
  by_cases hint : Integrable V (M.transition h s a)
  · simpa [kernelOp, Real.norm_eq_abs] using norm_integral_le_integral_norm V
  · rw [kernelOp, integral_undef hint, abs_zero]
    exact kernelOp_nonneg M h s a fun s' ↦ abs_nonneg (V s')

/-- Difference bound `|kernelOp Mhat V h s a - kernelOp M V h s a| ≤ C` whenever `V` takes values
in `[0, C]`. -/
theorem abs_kernelOp_sub_kernelOp_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M Mhat : FiniteHorizonMDP S A H) (h : Fin H) (s : S) (a : A) {C : ℝ} {V : S → ℝ}
    (hV : ∀ s', V s' ∈ Set.Icc (0 : ℝ) C) :
    |kernelOp Mhat V h s a - kernelOp M V h s a| ≤ C := by
  have h1 := kernelOp_mem_Icc Mhat h s a hV
  have h2 := kernelOp_mem_Icc M h s a hV
  exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩

end CoreDefinitions

/-! ### 2. Value Functions, Bellman Optimality, and Value Iteration -/

section ValueFunctions

/-- Stage-$h$ state value function $V_{\pi, h}^M(s)$ under MDP `M` and deterministic policy `π`,
defined recursively for $h < H$ and equal to $0$ for $h \ge H$. -/
def valFun {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : ℕ) (s : S) : ℝ :=
  if hh : h < H then
    M.reward ⟨h, hh⟩ s (π.act ⟨h, hh⟩ s) +
      kernelOp M (valFun M π (h + 1)) ⟨h, hh⟩ s (π.act ⟨h, hh⟩ s)
  else 0
termination_by H - h

/-- Stage-$h$ state-action value function $Q_{\pi, h}^M(s, a) = R(h, s, a) +
(P V_{\pi, h+1}^M)(h, s, a)$. -/
@[expose] def qValFun {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin H) (s : S) (a : A) : ℝ :=
  M.reward h s a + kernelOp M (valFun M π (h.1 + 1)) h s a

/-- Definitional unfolding of `qValFun`. -/
lemma qValFun_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin H) (s : S) (a : A) :
    qValFun M π h s a = M.reward h s a + kernelOp M (valFun M π (h.1 + 1)) h s a := rfl

/-- Evaluation formula for `qValFun`. -/
@[simp, grind =]
lemma qValFun_apply {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin H) (s : S) (a : A) :
    qValFun M π h s a = M.reward h s a + kernelOp M (valFun M π (h.1 + 1)) h s a := rfl

/-- Expected value $\bar{V}_\pi^M = \mathbb{E}_{s_0 \sim \rho}[V_{\pi, 0}^M(s_0)]$ of policy `π`
under MDP `M`. -/
@[expose] def expectedVal {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) : ℝ :=
  ∫ s₀, valFun M π 0 s₀ ∂M.initDist

/-- Definitional unfolding of `expectedVal`. -/
lemma expectedVal_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) :
    expectedVal M π = ∫ s₀, valFun M π 0 s₀ ∂M.initDist := rfl

/-- Terminal and post-horizon value functions vanish: $V_{\pi, h}^M(s) = 0$ for $H \le h$. -/
theorem valFun_ge_horizon {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) {h : ℕ} (hh : H ≤ h) (s : S) :
    valFun M π h s = 0 := by
  rw [valFun, dite_eq_right (not_lt.mpr hh)]

/-- Terminal value function vanishes at stage $H$: $V_{\pi, H}^M(s) = 0$. -/
@[simp, grind =]
lemma valFun_horizon {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (s : S) :
    valFun M π H s = 0 :=
  valFun_ge_horizon M π le_rfl s

/-- Bellman recursion for `valFun` at stages $h < H$. -/
theorem valFun_succ_of_lt {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) {h : ℕ} (hh : h < H) (s : S) :
    valFun M π h s =
      M.reward ⟨h, hh⟩ s (π.act ⟨h, hh⟩ s) +
        kernelOp M (valFun M π (h + 1)) ⟨h, hh⟩ s (π.act ⟨h, hh⟩ s) := by
  rw [valFun, dite_eq_left hh]

/-- Relation $V_{\pi, h}^M(s) = Q_{\pi, h}^M(s, \pi_h(s))$ for $h \in \mathrm{Fin}\,H$. -/
theorem valFun_eq_qValFun {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin H) (s : S) :
    valFun M π h.1 s = qValFun M π h s (π.act h s) := by
  rw [valFun_succ_of_lt M π h.2 s, qValFun]

/-- Measurability of $s \mapsto V_{\pi, h}^M(s)$ for every stage $h \in \mathbb{N}$. -/
theorem measurable_valFun {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : ℕ) :
    Measurable (valFun M π h) := by
  by_cases hh : h < H
  · have heq : valFun M π h = fun s ↦
        M.reward ⟨h, hh⟩ s (π.act ⟨h, hh⟩ s) +
          kernelOp M (valFun M π (h + 1)) ⟨h, hh⟩ s (π.act ⟨h, hh⟩ s) :=
      funext fun s ↦ valFun_succ_of_lt M π hh s
    rw [heq]
    have ih := measurable_valFun M π (h + 1)
    have hrew := (M.measurable_reward ⟨h, hh⟩).comp
      (measurable_id.prodMk (π.measurable_act ⟨h, hh⟩))
    exact hrew.add (measurable_kernelOp_policy M π ⟨h, hh⟩ ih)
  · have heq : valFun M π h = fun _ ↦ 0 :=
      funext fun s ↦ valFun_ge_horizon M π (not_lt.mp hh) s
    rw [heq]
    exact measurable_const
termination_by H - h

/-- Joint measurability of $(s, a) \mapsto Q_{\pi, h}^M(s, a)$ on $\mathcal{S} \times \mathcal{A}$.
-/
theorem measurable_qValFun {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin H) :
    Measurable (fun p : S × A ↦ qValFun M π h p.1 p.2) :=
  (M.measurable_reward h).add (measurable_kernelOp_prod M h (measurable_valFun M π (h.1 + 1)))

/-- Nonnegativity of the stage-$h$ value function: $0 \le V_{\pi, h}^M(s)$. -/
theorem valFun_nonneg {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : ℕ) (s : S) :
    0 ≤ valFun M π h s := by
  by_cases hh : h < H
  · rw [valFun_succ_of_lt M π hh s]
    exact add_nonneg (M.reward_mem_Icc ⟨h, hh⟩ s (π.act ⟨h, hh⟩ s)).1
      (kernelOp_nonneg M ⟨h, hh⟩ s (π.act ⟨h, hh⟩ s) fun s' ↦ valFun_nonneg M π (h + 1) s')
  · rw [valFun_ge_horizon M π (not_lt.mp hh) s]
termination_by H - h

/-- Natural-number horizon-difference bound $V_{\pi, h}^M(s) \le H - h$ for all $h \in \mathbb{N}$.
-/
theorem valFun_le_horizon_tsub {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : ℕ) (s : S) :
    valFun M π h s ≤ ((H - h : ℕ) : ℝ) := by
  by_cases hh : h < H
  · rw [valFun_succ_of_lt M π hh s]
    have ih : ∀ s', valFun M π (h + 1) s' ∈ Set.Icc (0 : ℝ) ((H - (h + 1) : ℕ) : ℝ) :=
      fun s' ↦ ⟨valFun_nonneg M π (h + 1) s', valFun_le_horizon_tsub M π (h + 1) s'⟩
    have h1 := (M.reward_mem_Icc ⟨h, hh⟩ s (π.act ⟨h, hh⟩ s)).2
    have h2 := kernelOp_le_of_mem_Icc M ⟨h, hh⟩ s (π.act ⟨h, hh⟩ s) ih
    have hsub : H - h = (H - (h + 1)) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
    linarith
  · rw [valFun_ge_horizon M π (not_lt.mp hh) s]
    positivity
termination_by H - h

/-- Horizon-difference upper bound $V_{\pi, h}^M(s) \le H - h$ for $h \le H$. -/
theorem valFun_le_horizon_sub {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) {h : ℕ} (hh : h ≤ H) (s : S) :
    valFun M π h s ≤ (H : ℝ) - (h : ℝ) := by
  rw [← Nat.cast_sub hh]
  exact valFun_le_horizon_tsub M π h s

/-- Boundedness of $V_{\pi, h}^M(s)$ in $[0, H]$ for all $h \in \mathbb{N}$ and $s \in \mathcal{S}$.
-/
theorem valFun_mem_Icc {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : ℕ) (s : S) :
    valFun M π h s ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
  refine ⟨valFun_nonneg M π h s, (valFun_le_horizon_tsub M π h s).trans ?_⟩
  exact Nat.cast_le.mpr (Nat.sub_le H h)

/-- Boundedness of $Q_{\pi, h}^M(s, a)$ in $[0, H]$ for all $h \in \mathrm{Fin}\,H$ and
$(s, a) \in \mathcal{S} \times \mathcal{A}$. -/
theorem qValFun_mem_Icc {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin H) (s : S) (a : A) :
    qValFun M π h s a ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
  rw [qValFun_apply]
  have h1 := M.reward_mem_Icc h s a
  have ih : ∀ s', valFun M π (h.1 + 1) s' ∈ Set.Icc (0 : ℝ) ((H - (h.1 + 1) : ℕ) : ℝ) :=
    fun s' ↦ ⟨valFun_nonneg M π (h.1 + 1) s', valFun_le_horizon_tsub M π (h.1 + 1) s'⟩
  have h2 := kernelOp_mem_Icc M h s a ih
  have hsub : H - (h.1 + 1) + 1 ≤ H := by omega
  have hcast : ((H - (h.1 + 1) : ℕ) : ℝ) + 1 ≤ (H : ℝ) := by
    exact_mod_cast hsub
  exact ⟨add_nonneg h1.1 h2.1, by linarith [h1.2, h2.2]⟩

/-- Boundedness of $\bar{V}_\pi^M$ in $[0, H]$. -/
theorem expectedVal_mem_Icc {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) :
    expectedVal M π ∈ Set.Icc (0 : ℝ) (H : ℝ) := by
  rw [expectedVal_def]
  refine ⟨integral_nonneg fun s₀ ↦ valFun_nonneg M π 0 s₀, ?_⟩
  have hint : Integrable (valFun M π 0) M.initDist :=
    integrable_of_mem_Icc (measurable_valFun M π 0) fun s₀ ↦ valFun_mem_Icc M π 0 s₀
  exact (integral_mono hint (integrable_const (H : ℝ)) fun s₀ ↦
    (valFun_mem_Icc M π 0 s₀).2).trans_eq (by simp)

/-- A deterministic policy $\pi$ is optimal for `M` if $V_{\pi', h}^M(s) \le V_{\pi, h}^M(s)$ for
every policy $\pi'$, stage $h \in \mathrm{Fin}\,H$, and state $s \in \mathcal{S}$. -/
@[expose] def IsOptimalPolicy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) : Prop :=
  ∀ (π' : DetPolicy S A H) (h : Fin H) (s : S), valFun M π' h.1 s ≤ valFun M π h.1 s

/-- Definitional unfolding of `IsOptimalPolicy`. -/
lemma isOptimalPolicy_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) :
    IsOptimalPolicy M π =
      (∀ (π' : DetPolicy S A H) (h : Fin H) (s : S), valFun M π' h.1 s ≤ valFun M π h.1 s) :=
  rfl

/-- Characterization of `IsOptimalPolicy`. -/
@[simp, grind =]
lemma isOptimalPolicy_iff {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) :
    IsOptimalPolicy M π ↔
      ∀ (π' : DetPolicy S A H) (h : Fin H) (s : S), valFun M π' h.1 s ≤ valFun M π h.1 s :=
  Iff.rfl

/-- Any optimal policy maximizes expected value: $\bar{V}_{\pi'}^M \le \bar{V}_\pi^M$. -/
theorem expectedVal_le_of_isOptimalPolicy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) {π : DetPolicy S A H} (hπ : IsOptimalPolicy M π)
    (π' : DetPolicy S A H) :
    expectedVal M π' ≤ expectedVal M π := by
  rcases H with _ | H
  · simp [expectedVal_def]
  · rw [expectedVal_def, expectedVal_def]
    have hint' : Integrable (valFun M π' 0) M.initDist :=
      integrable_of_mem_Icc (measurable_valFun M π' 0) fun s₀ ↦ valFun_mem_Icc M π' 0 s₀
    have hint : Integrable (valFun M π 0) M.initDist :=
      integrable_of_mem_Icc (measurable_valFun M π 0) fun s₀ ↦ valFun_mem_Icc M π 0 s₀
    exact integral_mono hint' hint fun s₀ ↦ hπ π' ⟨0, Nat.zero_lt_succ H⟩ s₀

private lemma valFun_le_of_bellman_greedy_aux {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H)
    (hgreedy : ∀ (h : Fin H) (s : S) (a : A), qValFun M π h s a ≤ valFun M π h.1 s)
    (π' : DetPolicy S A H) (h : ℕ) (s : S) :
    valFun M π' h s ≤ valFun M π h s := by
  by_cases hh : h < H
  · rw [valFun_eq_qValFun M π' ⟨h, hh⟩ s, qValFun_apply]
    have hint' : Integrable (valFun M π' (h + 1)) (M.transition ⟨h, hh⟩ s (π'.act ⟨h, hh⟩ s)) :=
      integrable_of_mem_Icc (measurable_valFun M π' (h + 1)) fun s' ↦ valFun_mem_Icc M π' (h + 1) s'
    have hint : Integrable (valFun M π (h + 1)) (M.transition ⟨h, hh⟩ s (π'.act ⟨h, hh⟩ s)) :=
      integrable_of_mem_Icc (measurable_valFun M π (h + 1)) fun s' ↦ valFun_mem_Icc M π (h + 1) s'
    have hmono := kernelOp_mono M ⟨h, hh⟩ s (π'.act ⟨h, hh⟩ s) hint' hint
      fun s' ↦ valFun_le_of_bellman_greedy_aux M π hgreedy π' (h + 1) s'
    have hgreedy' := hgreedy ⟨h, hh⟩ s (π'.act ⟨h, hh⟩ s)
    rw [qValFun_apply] at hgreedy'
    linarith
  · rw [valFun_ge_horizon M π' (not_lt.mp hh) s, valFun_ge_horizon M π (not_lt.mp hh) s]
termination_by H - h

/-- Bellman optimality sufficiency: if $Q_{\pi, h}^M(s, a) \le V_{\pi, h}^M(s)$ for all $(h, s, a)$,
then $\pi$ is an optimal policy for `M`. -/
theorem isOptimalPolicy_of_bellman_greedy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H)
    (hgreedy : ∀ (h : Fin H) (s : S) (a : A), qValFun M π h s a ≤ valFun M π h.1 s) :
    IsOptimalPolicy M π :=
  fun π' h s ↦ valFun_le_of_bellman_greedy_aux M π hgreedy π' h.1 s

private noncomputable def argmaxList {S A : Type*} (g : S → A → ℝ) (a₀ : A) :
    List A → S → A
  | [], _ => a₀
  | a :: l, s =>
      let b := argmaxList g a₀ l s
      if g s b < g s a then a else b

private lemma le_argmaxList_of_mem {S A : Type*} (g : S → A → ℝ) (a₀ : A) (l : List A)
    (s : S) {x : A} (hx : x ∈ l) :
    g s x ≤ g s (argmaxList g a₀ l s) := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [argmaxList]
    split_ifs with hlt
    · rcases List.mem_cons.mp hx with rfl | hxl
      · exact le_rfl
      · exact (ih hxl).trans hlt.le
    · rcases List.mem_cons.mp hx with rfl | hxl
      · exact not_lt.mp hlt
      · exact ih hxl

private lemma measurable_argmaxList {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Finite A] [MeasurableSingletonClass A] (g : S → A → ℝ) (a₀ : A)
    (hg : ∀ a : A, Measurable (fun s ↦ g s a)) (l : List A) :
    Measurable (argmaxList g a₀ l) := by
  let fA : Fintype A := Fintype.ofFinite A
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    have hcomp : Measurable (fun s ↦ g s (argmaxList g a₀ l s)) := by
      have heq : (fun s ↦ g s (argmaxList g a₀ l s)) =
          fun s ↦ ∑ c ∈ @Finset.univ A fA,
            (argmaxList g a₀ l ⁻¹' {c}).indicator (fun s ↦ g s c) s := by
        ext s
        rw [Finset.sum_eq_single (argmaxList g a₀ l s)]
        · simp
        · intro c _ hc
          rw [Set.indicator_of_notMem]
          simp [Ne.symm hc]
        · intro hmem
          exact absurd (@Finset.mem_univ A fA _) hmem
      rw [heq]
      exact Finset.measurable_sum _ fun c _ ↦ (hg c).indicator (ih (MeasurableSet.singleton c))
    exact Measurable.ite (measurableSet_lt hcomp (hg a)) measurable_const ih

private noncomputable def argmaxAction {S A : Type*} [Fintype A] [Nonempty A]
    (g : S → A → ℝ) (s : S) : A :=
  argmaxList g (Classical.arbitrary A) (Finset.univ : Finset A).toList s

private lemma le_argmaxAction {S A : Type*} [Fintype A] [Nonempty A]
    (g : S → A → ℝ) (s : S) (a : A) :
    g s a ≤ g s (argmaxAction g s) :=
  le_argmaxList_of_mem g (Classical.arbitrary A) (Finset.univ : Finset A).toList s
    (Finset.mem_toList.mpr (Finset.mem_univ a))

private lemma measurable_argmaxAction {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    {g : S → A → ℝ} (hg : ∀ a : A, Measurable (fun s ↦ g s a)) :
    Measurable (argmaxAction g) :=
  measurable_argmaxList g (Classical.arbitrary A) hg (Finset.univ : Finset A).toList

private noncomputable def dpviVal {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (M : FiniteHorizonMDP S A H) (h : ℕ) (s : S) : ℝ :=
  if hh : h < H then
    Finset.univ.sup' Finset.univ_nonempty
      (fun a ↦ M.reward ⟨h, hh⟩ s a + kernelOp M (dpviVal M (h + 1)) ⟨h, hh⟩ s a)
  else 0
termination_by H - h

private lemma measurable_dpviVal {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] {H : ℕ} (M : FiniteHorizonMDP S A H) (h : ℕ) :
    Measurable (dpviVal M h) := by
  by_cases hh : h < H
  · have heq : dpviVal M h = fun s ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun a ↦ M.reward ⟨h, hh⟩ s a + kernelOp M (dpviVal M (h + 1)) ⟨h, hh⟩ s a) := by
      ext s
      rw [dpviVal, dite_eq_left hh]
    rw [heq]
    have ih := measurable_dpviVal M (h + 1)
    convert Finset.measurable_sup' Finset.univ_nonempty
      (f := fun a s ↦ M.reward ⟨h, hh⟩ s a + kernelOp M (dpviVal M (h + 1)) ⟨h, hh⟩ s a)
      (fun a _ ↦ ((M.measurable_reward ⟨h, hh⟩).comp (measurable_id.prodMk measurable_const)).add
        ((measurable_kernelOp_prod M ⟨h, hh⟩ ih).comp (measurable_id.prodMk measurable_const)))
    using 1
    ext s
    simp [Finset.sup'_apply]
  · have heq : dpviVal M h = fun _ ↦ 0 := by
      ext s
      rw [dpviVal, dite_eq_right hh]
    rw [heq]
    exact measurable_const
termination_by H - h

/-- Backward dynamic programming value iteration policy $\pi^{\mathrm{DPVI}}$ on a finite-horizon
MDP with finite nonempty action space. -/
def dpviPolicy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] [MeasurableSingletonClass A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) : DetPolicy S A H where
  act h := argmaxAction (fun s a ↦ M.reward h s a + kernelOp M (dpviVal M (h.1 + 1)) h s a)
  measurable_act h := by
    refine measurable_argmaxAction fun a ↦ ?_
    exact ((M.measurable_reward h).comp (measurable_id.prodMk measurable_const)).add
      ((measurable_kernelOp_prod M h (measurable_dpviVal M (h.1 + 1))).comp
        (measurable_id.prodMk measurable_const))

private lemma valFun_dpviPolicy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] [MeasurableSingletonClass A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (h : ℕ) (s : S) :
    valFun M (dpviPolicy M) h s = dpviVal M h s := by
  by_cases hh : h < H
  · rw [valFun_succ_of_lt M (dpviPolicy M) hh s, dpviVal, dite_eq_left hh]
    have ih : valFun M (dpviPolicy M) (h + 1) = dpviVal M (h + 1) :=
      funext fun s' ↦ valFun_dpviPolicy M (h + 1) s'
    rw [ih]
    let q : S → A → ℝ := fun s' a ↦
      M.reward ⟨h, hh⟩ s' a + kernelOp M (dpviVal M (h + 1)) ⟨h, hh⟩ s' a
    change q s (argmaxAction q s) = Finset.univ.sup' Finset.univ_nonempty (fun a ↦ q s a)
    exact le_antisymm
      (Finset.le_sup' (fun a ↦ q s a) (Finset.mem_univ (argmaxAction q s)))
      (Finset.sup'_le Finset.univ_nonempty _ fun a _ ↦ le_argmaxAction q s a)
  · rw [valFun_ge_horizon M (dpviPolicy M) (not_lt.mp hh) s, dpviVal, dite_eq_right hh]
termination_by H - h

/-- Backward dynamic programming value iteration produces an optimal deterministic policy. -/
theorem isOptimalPolicy_dpviPolicy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] [MeasurableSingletonClass A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) :
    IsOptimalPolicy M (dpviPolicy M) := by
  refine isOptimalPolicy_of_bellman_greedy M (dpviPolicy M) fun h s a ↦ ?_
  rw [qValFun_apply, valFun_dpviPolicy M h.1 s]
  have ih : valFun M (dpviPolicy M) (h.1 + 1) = dpviVal M (h.1 + 1) :=
    funext fun s' ↦ valFun_dpviPolicy M (h.1 + 1) s'
  rw [ih, dpviVal, dite_eq_left h.2]
  exact Finset.le_sup'
    (fun a' ↦ M.reward h s a' + kernelOp M (dpviVal M (h.1 + 1)) h s a') (Finset.mem_univ a)

/-- Bellman optimality equation satisfied by `dpviPolicy M`: at every stage $h \in \mathrm{Fin}\,H$
and state $s \in \mathcal{S}$, $V_{\pi^{\mathrm{DPVI}}, h}^M(s) = \max_{a \in \mathcal{A}}
Q_{\pi^{\mathrm{DPVI}}, h}^M(s, a)$. -/
theorem valFun_dpviPolicy_eq_sup' {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] [MeasurableSingletonClass A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (h : Fin H) (s : S) :
    valFun M (dpviPolicy M) h.1 s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ qValFun M (dpviPolicy M) h s a) := by
  rw [valFun_dpviPolicy M h.1 s, dpviVal, dite_eq_left h.2]
  have ih : dpviVal M (h.1 + 1) = valFun M (dpviPolicy M) (h.1 + 1) :=
    funext fun s' ↦ (valFun_dpviPolicy M (h.1 + 1) s').symm
  rw [ih]
  rfl

end ValueFunctions

/-! ### 3. On-Policy Trajectory Rollout, Error Decomposition, and Simulation Lemma -/

section TrajectoryAndSimulation

/-- Stage-`h` state-to-state Markov transition kernel $s \mapsto P(h, s, \pi_h(s))$ induced by a
deterministic policy `π`. -/
@[expose] def policyKernel {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin H) : Kernel S S where
  toFun s := M.transition h s (π.act h s)
  measurable' := (M.measurable_transition h).comp (measurable_id.prodMk (π.measurable_act h))

instance instIsMarkovKernelPolicyKernel {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin H) :
    IsMarkovKernel (policyKernel M π h) :=
  ⟨fun s ↦ M.isProbabilityMeasure_transition h s (π.act h s)⟩

private noncomputable def mdpStepKernel {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, S) S :=
  if hn : n < H then
    { toFun := fun x ↦
        let s := x ⟨n, Finset.mem_Iic.mpr le_rfl⟩
        M.transition ⟨n, hn⟩ s (π.act ⟨n, hn⟩ s)
      measurable' := by
        have hs : Measurable (fun x : Π _ : Finset.Iic n, S ↦
            x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) := measurable_pi_apply _
        exact (M.measurable_transition ⟨n, hn⟩).comp
          (hs.prodMk ((π.measurable_act ⟨n, hn⟩).comp hs)) }
  else
    Kernel.deterministic (fun x : Π _ : Finset.Iic n, S ↦
      x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (measurable_pi_apply _)

private instance instIsMarkovKernelMdpStepKernel {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] {H : ℕ} (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (n : ℕ) :
    IsMarkovKernel (mdpStepKernel M π n) := by
  unfold mdpStepKernel
  split_ifs with hn
  · exact ⟨fun x ↦ M.isProbabilityMeasure_transition ⟨n, hn⟩ _ _⟩
  · infer_instance

/-- On-policy trajectory distribution on $\mathbb{N} \to \mathcal{S}$ obtained by sampling
$s_0 \sim \rho$ and stepping with $P(h, s_h, \pi_h(s_h))$ for $0 \le h < H$. -/
def trajMeasureMDP {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) : Measure (ℕ → S) :=
  ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ S) M.initDist (mdpStepKernel M π)

instance isProbabilityMeasure_trajMeasureMDP {S A : Type*} [MeasurableSpace S]
    [MeasurableSpace A] {H : ℕ} (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) :
    IsProbabilityMeasure (trajMeasureMDP M π) := by
  unfold trajMeasureMDP
  infer_instance

/-- The marginal distribution of `trajMeasureMDP M π` at stage $0$ equals `M.initDist`. -/
theorem trajMeasureMDP_map_zero {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) :
    (trajMeasureMDP M π).map (fun traj ↦ traj 0) = M.initDist := by
  let e₀ : (Π _ : Finset.Iic 0, S) ≃ᵐ S :=
    MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ S)
  have hcomp : (fun traj : ℕ → S ↦ traj 0) = e₀ ∘ Preorder.frestrictLe 0 := by
    ext traj
    rfl
  rw [hcomp, ← Measure.map_map e₀.measurable (Preorder.measurable_frestrictLe 0)]
  rw [trajMeasureMDP, ProbabilityTheory.Kernel.trajMeasure]
  rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0)]
  rw [ProbabilityTheory.Kernel.traj_map_frestrictLe, ProbabilityTheory.Kernel.partialTraj_self]
  rw [Measure.id_comp, Measure.map_map e₀.measurable e₀.symm.measurable]
  simp

/-- The joint distribution of `(traj h.1, traj (h.1 + 1))` under `trajMeasureMDP M π` is the
composition-product of the stage-`h` state marginal and `policyKernel M π h`. -/
theorem trajMeasureMDP_map_pair {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin H) :
    ((trajMeasureMDP M π).map (fun traj ↦ traj h.1)) ⊗ₘ (policyKernel M π h) =
      (trajMeasureMDP M π).map (fun traj ↦ (traj h.1, traj (h.1 + 1))) := by
  let evalLast : (Π _ : Finset.Iic h.1, S) → S := fun u ↦ u ⟨h.1, Finset.mem_Iic.mpr le_rfl⟩
  have heval : Measurable evalLast := measurable_pi_apply _
  have hstep : ∀ u : Π _ : Finset.Iic h.1, S,
      mdpStepKernel M π h.1 u = policyKernel M π h (evalLast u) := by
    intro u
    unfold mdpStepKernel
    rw [dite_eq_left h.2]
    rfl
  have hmap_eval : ((trajMeasureMDP M π).map (Preorder.frestrictLe h.1)).map evalLast =
      (trajMeasureMDP M π).map (fun traj ↦ traj h.1) := by
    rw [Measure.map_map heval (Preorder.measurable_frestrictLe h.1)]
    rfl
  have hjoint :
      (((trajMeasureMDP M π).map (Preorder.frestrictLe h.1)) ⊗ₘ (mdpStepKernel M π h.1)).map
        (Prod.map evalLast id) =
      (trajMeasureMDP M π).map (fun traj ↦ (traj h.1, traj (h.1 + 1))) := by
    rw [trajMeasureMDP,
      ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
    rw [Measure.map_map (heval.prodMap measurable_id)
      ((Preorder.measurable_frestrictLe h.1).prodMk (measurable_pi_apply (h.1 + 1)))]
    rfl
  rw [← hjoint]
  symm
  refine Measure.ext_prod fun {A₁ B₁} hA₁ hB₁ ↦ ?_
  rw [Measure.map_apply (heval.prodMap measurable_id) (hA₁.prod hB₁)]
  have hpre : Prod.map evalLast id ⁻¹' (A₁ ×ˢ B₁) = (evalLast ⁻¹' A₁) ×ˢ B₁ := by
    ext ⟨u, s'⟩
    simp
  rw [hpre, Measure.compProd_apply_prod (heval hA₁) hB₁, Measure.compProd_apply_prod hA₁ hB₁]
  simp_rw [hstep]
  rw [← hmap_eval, setLIntegral_map hA₁ ((policyKernel M π h).measurable_coe hB₁) heval]

/-- The stage-`(h + 1)` state marginal of `trajMeasureMDP M π` is the pushforward of the stage-`h`
state marginal by `policyKernel M π h`. -/
theorem trajMeasureMDP_map_succ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin H) :
    (trajMeasureMDP M π).map (fun traj ↦ traj (h.1 + 1)) =
      (policyKernel M π h) ∘ₘ ((trajMeasureMDP M π).map (fun traj ↦ traj h.1)) := by
  have hsnd := congrArg Measure.snd (trajMeasureMDP_map_pair M π h)
  have hpair : Measurable (fun traj : ℕ → S ↦ (traj h.1, traj (h.1 + 1))) :=
    (measurable_pi_apply h.1).prodMk (measurable_pi_apply (h.1 + 1))
  rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd hpair] at hsnd
  exact hsnd.symm

/-- One-step tower expectation along `trajMeasureMDP M π` for measurable bounded functions. -/
theorem integral_trajMeasureMDP_succ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin H) {g : S → ℝ}
    (hg : Measurable g) (hg_bdd : ∃ C : ℝ, ∀ s, |g s| ≤ C) :
    ∫ traj, g (traj (h.1 + 1)) ∂(trajMeasureMDP M π) =
      ∫ traj, kernelOp M g h (traj h.1) (π.act h (traj h.1)) ∂(trajMeasureMDP M π) := by
  rcases hg_bdd with ⟨C, hC⟩
  have hpair_meas : Measurable (fun traj : ℕ → S ↦ (traj h.1, traj (h.1 + 1))) :=
    (measurable_pi_apply h.1).prodMk (measurable_pi_apply (h.1 + 1))
  have hg2_meas : Measurable (fun p : S × S ↦ g p.2) := hg.comp measurable_snd
  have hg2_int : Integrable (fun p : S × S ↦ g p.2)
      ((trajMeasureMDP M π).map (fun traj ↦ (traj h.1, traj (h.1 + 1)))) :=
    integrable_of_abs_le hg2_meas fun p ↦ hC p.2
  have hg2_int' : Integrable (fun p : S × S ↦ g p.2)
      (((trajMeasureMDP M π).map (fun traj ↦ traj h.1)) ⊗ₘ (policyKernel M π h)) := by
    rwa [trajMeasureMDP_map_pair M π h]
  have hk_meas : Measurable (fun s : S ↦ ∫ s', g s' ∂(policyKernel M π h s)) :=
    (hg.stronglyMeasurable.integral_kernel (κ := policyKernel M π h)).measurable
  calc
    ∫ traj, g (traj (h.1 + 1)) ∂(trajMeasureMDP M π)
      = ∫ p, g p.2 ∂((trajMeasureMDP M π).map (fun traj ↦ (traj h.1, traj (h.1 + 1)))) := by
          rw [integral_map hpair_meas.aemeasurable hg2_meas.aestronglyMeasurable]
    _ = ∫ p, g p.2 ∂(((trajMeasureMDP M π).map (fun traj ↦ traj h.1)) ⊗ₘ (policyKernel M π h)) := by
          rw [trajMeasureMDP_map_pair M π h]
    _ = ∫ s, (∫ s', g s' ∂(policyKernel M π h s))
          ∂((trajMeasureMDP M π).map (fun traj ↦ traj h.1)) :=
          Measure.integral_compProd hg2_int'
    _ = ∫ traj, kernelOp M g h (traj h.1) (π.act h (traj h.1)) ∂(trajMeasureMDP M π) := by
          rw [integral_map (measurable_pi_apply h.1).aemeasurable hk_meas.aestronglyMeasurable]
          rfl

/-- One-step estimation error decomposition for $\Delta_h(s) = V_{\pi, h}^{\hat{M}}(s) -
V_{\pi, h}^M(s)$ when `Mhat` and `M` share the same reward function. -/
theorem estimation_error_decomposition {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M Mhat : FiniteHorizonMDP S A H) (π : DetPolicy S A H)
    (hrew : Mhat.reward = M.reward) (h : Fin H) (s s' : S) :
    valFun Mhat π h.1 s - valFun M π h.1 s =
      (kernelOp Mhat (valFun Mhat π (h.1 + 1)) h s (π.act h s) -
        kernelOp M (valFun Mhat π (h.1 + 1)) h s (π.act h s)) +
      (valFun Mhat π (h.1 + 1) s' - valFun M π (h.1 + 1) s') +
      (kernelOp M (fun y ↦ valFun Mhat π (h.1 + 1) y - valFun M π (h.1 + 1) y) h s (π.act h s) -
        (valFun Mhat π (h.1 + 1) s' - valFun M π (h.1 + 1) s')) := by
  rw [valFun_eq_qValFun Mhat π h s, valFun_eq_qValFun M π h s, qValFun_apply, qValFun_apply, hrew]
  have hint_hat : Integrable (valFun Mhat π (h.1 + 1)) (M.transition h s (π.act h s)) :=
    integrable_of_mem_Icc (measurable_valFun Mhat π (h.1 + 1))
      fun y ↦ valFun_mem_Icc Mhat π (h.1 + 1) y
  have hint : Integrable (valFun M π (h.1 + 1)) (M.transition h s (π.act h s)) :=
    integrable_of_mem_Icc (measurable_valFun M π (h.1 + 1))
      fun y ↦ valFun_mem_Icc M π (h.1 + 1) y
  rw [kernelOp_sub M h s (π.act h s) hint_hat hint]
  ring

/-- Absolute estimation error decomposition for $|\Delta_h(s)| = |V_{\pi, h}^{\hat{M}}(s) -
V_{\pi, h}^M(s)|$ when `Mhat` and `M` share the same reward function. -/
theorem abs_estimation_error_decomposition {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M Mhat : FiniteHorizonMDP S A H) (π : DetPolicy S A H)
    (hrew : Mhat.reward = M.reward) (h : Fin H) (s s' : S) :
    |valFun Mhat π h.1 s - valFun M π h.1 s| ≤
      |kernelOp Mhat (valFun Mhat π (h.1 + 1)) h s (π.act h s) -
        kernelOp M (valFun Mhat π (h.1 + 1)) h s (π.act h s)| +
      |valFun Mhat π (h.1 + 1) s' - valFun M π (h.1 + 1) s'| +
      (kernelOp M (fun y ↦ |valFun Mhat π (h.1 + 1) y - valFun M π (h.1 + 1) y|) h s (π.act h s) -
        |valFun Mhat π (h.1 + 1) s' - valFun M π (h.1 + 1) s'|) := by
  rw [valFun_eq_qValFun Mhat π h s, valFun_eq_qValFun M π h s, qValFun_apply, qValFun_apply, hrew]
  have hint_hat : Integrable (valFun Mhat π (h.1 + 1)) (M.transition h s (π.act h s)) :=
    integrable_of_mem_Icc (measurable_valFun Mhat π (h.1 + 1))
      fun y ↦ valFun_mem_Icc Mhat π (h.1 + 1) y
  have hint : Integrable (valFun M π (h.1 + 1)) (M.transition h s (π.act h s)) :=
    integrable_of_mem_Icc (measurable_valFun M π (h.1 + 1))
      fun y ↦ valFun_mem_Icc M π (h.1 + 1) y
  have hsplit :
      (M.reward h s (π.act h s) + kernelOp Mhat (valFun Mhat π (h.1 + 1)) h s (π.act h s)) -
        (M.reward h s (π.act h s) + kernelOp M (valFun M π (h.1 + 1)) h s (π.act h s)) =
      (kernelOp Mhat (valFun Mhat π (h.1 + 1)) h s (π.act h s) -
        kernelOp M (valFun Mhat π (h.1 + 1)) h s (π.act h s)) +
      kernelOp M (fun y ↦ valFun Mhat π (h.1 + 1) y - valFun M π (h.1 + 1) y) h s (π.act h s) := by
    rw [kernelOp_sub M h s (π.act h s) hint_hat hint]
    ring
  rw [hsplit]
  have htri := abs_add_le
    (kernelOp Mhat (valFun Mhat π (h.1 + 1)) h s (π.act h s) -
      kernelOp M (valFun Mhat π (h.1 + 1)) h s (π.act h s))
    (kernelOp M (fun y ↦ valFun Mhat π (h.1 + 1) y - valFun M π (h.1 + 1) y) h s (π.act h s))
  have habs := abs_kernelOp_le_kernelOp_abs M h s (π.act h s)
    (fun y ↦ valFun Mhat π (h.1 + 1) y - valFun M π (h.1 + 1) y)
  linarith

private lemma compProd_real_apply_prod {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : Measure Ω) [IsFiniteMeasure μ] (K : Kernel Ω S) [IsMarkovKernel K]
    {A : Set Ω} (hA : MeasurableSet A) {B : Set S} (hB : MeasurableSet B) :
    (μ ⊗ₘ K).real (A ×ˢ B) = ∫ ω in A, (K ω).real B ∂μ := by
  have hint_K : IntegrableOn (fun ω ↦ (K ω).real B) A μ := by
    refine IntegrableOn.mono_set ?_ (Set.subset_univ A)
    rw [integrableOn_univ]
    refine integrable_of_abs_le ((K.measurable_coe hB).ennreal_toReal) (C := 1) fun ω ↦ ?_
    rw [abs_of_nonneg measureReal_nonneg]
    exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ B))).trans_eq
      (by simp)
  change ((μ ⊗ₘ K) (A ×ˢ B)).toReal = _
  rw [Measure.compProd_apply_prod hA hB]
  have hnonneg : 0 ≤ᵐ[μ.restrict A] fun ω ↦ (K ω).real B :=
    ae_of_all _ fun _ ↦ measureReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hint_K.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  exact (ENNReal.ofReal_toReal (measure_ne_top (K ω) B)).symm

private lemma compProd_eq_of_rect {Ω S : Type*} [m : MeasurableSpace Ω] [MeasurableSpace S]
    (μ_m : Measure Ω) [IsFiniteMeasure μ_m] (K : Kernel Ω S) [IsMarkovKernel K]
    (ν : Measure (Ω × S)) [IsFiniteMeasure ν]
    (hrect : ∀ A B, MeasurableSet A → MeasurableSet B →
      ∫ ω in A, (K ω).real B ∂μ_m = ν.real (A ×ˢ B)) :
    μ_m ⊗ₘ K = ν := by
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    ((compProd_real_apply_prod μ_m K hA hB).trans (hrect A B hA hB))

private lemma martingale_diff_aux {Ω S : Type*} [m : MeasurableSpace Ω] [MeasurableSpace S]
    (μ_m : Measure Ω) [IsFiniteMeasure μ_m]
    {κ : Ω → Measure S} (hκ_prob : ∀ ω, IsProbabilityMeasure (κ ω))
    (hκ_meas : ∀ B, MeasurableSet B → Measurable (fun ω ↦ κ ω B))
    {ν : Measure (Ω × S)} [IsFiniteMeasure ν]
    (hrect : ∀ A B, MeasurableSet A → MeasurableSet B →
      ∫ ω in A, (κ ω).real B ∂μ_m = ν.real (A ×ˢ B))
    {Δ : Ω → S → ℝ} (hΔ_meas : Measurable (Function.uncurry Δ))
    (hΔ_bdd : ∃ C : ℝ, ∀ ω y, |Δ ω y| ≤ C) :
    StronglyMeasurable (fun ω ↦ ∫ y, Δ ω y ∂κ ω) ∧
      ∀ A : Set Ω, MeasurableSet A →
        ∫ ω in A, (∫ y, Δ ω y ∂κ ω) ∂μ_m = ∫ p in A ×ˢ Set.univ, Δ p.1 p.2 ∂ν := by
  rcases hΔ_bdd with ⟨C, hC⟩
  let K : Kernel Ω S :=
    { toFun := κ
      measurable' := Measure.measurable_of_measurable_coe κ hκ_meas }
  have hK_markov : IsMarkovKernel K := ⟨hκ_prob⟩
  have hcomp : μ_m ⊗ₘ K = ν := compProd_eq_of_rect μ_m K ν hrect
  have hF_smeas : StronglyMeasurable (fun ω ↦ ∫ y, Δ ω y ∂κ ω) :=
    MeasureTheory.StronglyMeasurable.integral_kernel_prod_right' (κ := K)
      hΔ_meas.stronglyMeasurable
  refine ⟨hF_smeas, fun A hA ↦ ?_⟩
  have hint : IntegrableOn (fun p : Ω × S ↦ Δ p.1 p.2) (A ×ˢ Set.univ) (μ_m ⊗ₘ K) := by
    refine IntegrableOn.mono_set ?_ (Set.subset_univ _)
    rw [integrableOn_univ]
    exact integrable_of_abs_le hΔ_meas fun p ↦ hC p.1 p.2
  rw [← hcomp, Measure.setIntegral_compProd hA MeasurableSet.univ hint]
  simp_rw [Measure.restrict_univ]
  rfl

private lemma setIntegral_map_of_measurable {Ω Y : Type*} [m₀ : MeasurableSpace Ω]
    [mY : MeasurableSpace Y] {μ : Measure Ω} {φ : Ω → Y} (hφ : Measurable φ)
    {f : Y → ℝ} (hf : Measurable f) {s : Set Y} (hs : MeasurableSet s) :
    ∫ y in s, f y ∂(μ.map φ) = ∫ ω in φ ⁻¹' s, f (φ ω) ∂μ :=
  setIntegral_map hs hf.stronglyMeasurable.aestronglyMeasurable hφ.aemeasurable

/-- General conditional-kernel martingale difference lemma: if `s' : Ω → S` has regular
conditional kernel `κ` given a sub-$\sigma$-algebra `m ≤ m₀` and `Δ : Ω → S → ℝ` is jointly
`m.prod inferInstance`-measurable and bounded, then
$\mathbb{E}[\int \Delta(\omega, y)\,\mathrm{d}\kappa_\omega(y) - \Delta(\omega, s'(\omega)) \mid m]
= 0$ almost surely. -/
theorem martingale_diff_condExp {Ω S : Type*} {m : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] [MeasurableSpace S] (hm : m ≤ m₀)
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {s' : Ω → S} (hs' : Measurable s')
    {κ : Ω → Measure S} (hκ_prob : ∀ ω, IsProbabilityMeasure (κ ω))
    (hκ_meas : ∀ B, MeasurableSet B → Measurable[m] (fun ω ↦ κ ω B))
    (hκ_cond : ∀ A B, MeasurableSet[m] A → MeasurableSet B →
      ∫ ω in A, (κ ω).real B ∂μ = μ.real (A ∩ s' ⁻¹' B))
    {Δ : Ω → S → ℝ} (hΔ_meas : Measurable[m.prod inferInstance] (Function.uncurry Δ))
    (hΔ_bdd : ∃ C : ℝ, ∀ ω y, |Δ ω y| ≤ C) :
    μ[fun ω ↦ (∫ y, Δ ω y ∂κ ω) - Δ ω (s' ω) | m] =ᵐ[μ] 0 := by
  rcases hΔ_bdd with ⟨C, hC⟩
  let φ : Ω → Ω × S := fun ω ↦ (ω, s' ω)
  have hφ_meas : @Measurable Ω (Ω × S) m₀ (m.prod inferInstance) φ :=
    (measurable_id'' hm).prodMk hs'
  let ν : @Measure (Ω × S) (m.prod inferInstance) :=
    @Measure.map Ω (Ω × S) m₀ (m.prod inferInstance) φ μ
  have hν_fin : @IsFiniteMeasure (Ω × S) (m.prod inferInstance) ν := by
    refine @IsFiniteMeasure.mk (Ω × S) (m.prod inferInstance) ν ?_
    rw [@Measure.map_apply Ω (Ω × S) m₀ (m.prod inferInstance) μ φ hφ_meas Set.univ
      MeasurableSet.univ]
    exact measure_lt_top μ _
  have hrect : ∀ A B, MeasurableSet[m] A → MeasurableSet B →
      ∫ ω in A, (κ ω).real B ∂(μ.trim hm) = ν.real (A ×ˢ B) := by
    intro A B hA hB
    have hK_real_meas : StronglyMeasurable[m] (fun ω ↦ (κ ω).real B) :=
      (hκ_meas B hB).ennreal_toReal.stronglyMeasurable
    rw [← setIntegral_trim hm hK_real_meas hA]
    have hν_real : ν.real (A ×ˢ B) = μ.real (A ∩ s' ⁻¹' B) := by
      have hpre : φ ⁻¹' (A ×ˢ B) = A ∩ s' ⁻¹' B := by
        ext ω
        simp [φ]
      simp only [ν, Measure.real,
        @Measure.map_apply Ω (Ω × S) m₀ (m.prod inferInstance) μ φ hφ_meas (A ×ˢ B) (hA.prod hB),
        hpre]
    rw [hν_real]
    exact hκ_cond A B hA hB
  obtain ⟨hF_smeas_m, haux⟩ := @martingale_diff_aux Ω S m inferInstance (μ.trim hm) _
    κ hκ_prob hκ_meas ν hν_fin hrect Δ hΔ_meas ⟨C, hC⟩
  let F : Ω → ℝ := fun ω ↦ ∫ y, Δ ω y ∂κ ω
  let G : Ω → ℝ := fun ω ↦ Δ ω (s' ω)
  have hF_meas_m₀ : Measurable F := hF_smeas_m.measurable.mono hm le_rfl
  have hF_int : Integrable F μ := by
    refine integrable_of_abs_le hF_meas_m₀ (C := max C 0) fun ω ↦ ?_
    have hprob := hκ_prob ω
    have hint_y : Integrable (fun y ↦ Δ ω y) (κ ω) :=
      integrable_of_abs_le (hΔ_meas.comp (@measurable_prodMk_left Ω S m inferInstance ω))
        fun y ↦ hC ω y
    calc
      |∫ y, Δ ω y ∂κ ω| ≤ ∫ y, |Δ ω y| ∂κ ω := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y ↦ Δ ω y)
      _ ≤ ∫ _, max C 0 ∂κ ω :=
        integral_mono hint_y.norm (integrable_const (max C 0)) fun y ↦
          (hC ω y).trans (le_max_left C 0)
      _ = max C 0 := by simp
  have hΔ_meas_m₀ : Measurable (Function.uncurry Δ) :=
    hΔ_meas.mono (MeasurableSpace.prod_mono hm le_rfl) le_rfl
  have hG_meas_m₀ : Measurable G := hΔ_meas_m₀.comp (measurable_id.prodMk hs')
  have hG_int : Integrable G μ := integrable_of_abs_le hG_meas_m₀ fun ω ↦ hC ω (s' ω)
  have hsetInt : ∀ A : Set Ω, MeasurableSet[m] A → ∫ ω in A, F ω ∂μ = ∫ ω in A, G ω ∂μ := by
    intro A hA
    rw [setIntegral_trim hm hF_smeas_m hA, haux A hA]
    have hpreA : φ ⁻¹' (A ×ˢ Set.univ) = A := by
      ext ω
      simp [φ]
    have hmap := @setIntegral_map_of_measurable Ω (Ω × S) m₀ (m.prod inferInstance) μ φ hφ_meas
      (Function.uncurry Δ) hΔ_meas (A ×ˢ Set.univ) (hA.prod MeasurableSet.univ)
    rw [hpreA] at hmap
    exact hmap
  have hcond_G : μ[G | m] =ᵐ[μ] F :=
    (ae_eq_condExp_of_forall_setIntegral_eq hm hG_int (fun _ _ _ ↦ hF_int.integrableOn)
      (fun A hA _ ↦ hsetInt A hA) hF_smeas_m.aestronglyMeasurable).symm
  have hcond_F : μ[F | m] =ᵐ[μ] F :=
    (condExp_of_stronglyMeasurable hm hF_smeas_m hF_int).eventuallyEq
  change μ[F - G | m] =ᵐ[μ] 0
  filter_upwards [condExp_sub hF_int hG_int (m := m), hcond_F, hcond_G] with ω hsub h1 h2
  rw [Pi.zero_apply, hsub, Pi.sub_apply, h1, h2, sub_self]

/-- Specialization of `martingale_diff_condExp` to the stage-`h` canonical filtration `piLE h.1`
along `trajMeasureMDP M π`. -/
theorem condExp_stage_martingaleDiff {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H : ℕ} (M : FiniteHorizonMDP S A H) (π : DetPolicy S A H) (h : Fin H)
    {Δ : (ℕ → S) → S → ℝ}
    (hΔ_meas : Measurable[(MeasureTheory.Filtration.piLE h.1).prod inferInstance]
      (Function.uncurry Δ))
    (hΔ_bdd : ∃ C : ℝ, ∀ traj y, |Δ traj y| ≤ C) :
    (trajMeasureMDP M π)[fun traj ↦
      (∫ y, Δ traj y ∂(M.transition h (traj h.1) (π.act h (traj h.1)))) -
        Δ traj (traj (h.1 + 1)) | MeasureTheory.Filtration.piLE h.1] =ᵐ[trajMeasureMDP M π] 0 := by
  let evalLast : (Π _ : Finset.Iic h.1, S) → S := fun u ↦ u ⟨h.1, Finset.mem_Iic.mpr le_rfl⟩
  have heval : Measurable evalLast := measurable_pi_apply _
  refine martingale_diff_condExp (MeasureTheory.Filtration.piLE.le h.1)
    (measurable_pi_apply (h.1 + 1))
    (fun traj ↦ M.isProbabilityMeasure_transition h (traj h.1) (π.act h (traj h.1)))
    (fun B hB ↦ ?_) (fun A₀ B hA₀ hB ↦ ?_) hΔ_meas hΔ_bdd
  · rw [MeasureTheory.Filtration.piLE_eq_comap_frestrictLe]
    have hK_meas : Measurable (fun u : Π _ : Finset.Iic h.1, S ↦
        (policyKernel M π h (evalLast u)) B) :=
      ((policyKernel M π h).measurable_coe hB).comp heval
    exact hK_meas.comp (Measurable.of_comap_le le_rfl)
  · rw [MeasureTheory.Filtration.piLE_eq_comap_frestrictLe] at hA₀
    rcases hA₀ with ⟨A₁, hA₁, rfl⟩
    let μ := trajMeasureMDP M π
    have hstep : ∀ u : Π _ : Finset.Iic h.1, S,
        mdpStepKernel M π h.1 u = M.transition h (evalLast u) (π.act h (evalLast u)) := by
      intro u
      unfold mdpStepKernel
      rw [dite_eq_left h.2]
      rfl
    have hK_real_meas : Measurable (fun u : Π _ : Finset.Iic h.1, S ↦
        (M.transition h (evalLast u) (π.act h (evalLast u))).real B) :=
      (((policyKernel M π h).measurable_coe hB).comp heval).ennreal_toReal
    let f_res : (ℕ → S) → (Π _ : Finset.Iic h.1, S) := Preorder.frestrictLe h.1
    have hf_res : Measurable f_res := Preorder.measurable_frestrictLe h.1
    have hlhs : ∫ traj in f_res ⁻¹' A₁,
        (M.transition h (traj h.1) (π.act h (traj h.1))).real B ∂μ =
        ∫ u in A₁, (M.transition h (evalLast u) (π.act h (evalLast u))).real B
          ∂(μ.map f_res) := by
      symm
      exact setIntegral_map hA₁ hK_real_meas.aestronglyMeasurable hf_res.aemeasurable
    have hrhs : μ.real (f_res ⁻¹' A₁ ∩ (fun traj ↦ traj (h.1 + 1)) ⁻¹' B) =
        ((μ.map f_res) ⊗ₘ (mdpStepKernel M π h.1)).real (A₁ ×ˢ B) := by
      have htraj : μ = ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ S)
          M.initDist (mdpStepKernel M π) := rfl
      have hpair_res : Measurable (fun traj : ℕ → S ↦ (f_res traj, traj (h.1 + 1))) :=
        hf_res.prodMk (measurable_pi_apply (h.1 + 1))
      have hpre_res : (fun traj : ℕ → S ↦ (f_res traj, traj (h.1 + 1))) ⁻¹' (A₁ ×ˢ B) =
          f_res ⁻¹' A₁ ∩ (fun traj ↦ traj (h.1 + 1)) ⁻¹' B := by
        ext traj
        simp
      rw [htraj, ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
      change μ.real (f_res ⁻¹' A₁ ∩ (fun traj ↦ traj (h.1 + 1)) ⁻¹' B) =
        (μ.map (fun traj : ℕ → S ↦ (f_res traj, traj (h.1 + 1)))).real (A₁ ×ˢ B)
      rw [Measure.real, Measure.real, Measure.map_apply hpair_res (hA₁.prod hB), hpre_res]
    rw [hlhs, hrhs, compProd_real_apply_prod (μ.map f_res) (mdpStepKernel M π h.1) hA₁ hB]
    refine setIntegral_congr_fun hA₁ fun u _ ↦ ?_
    rw [hstep u]

/-- Simulation lemma: when `Mhat` and `M` share the same reward function and initial state
distribution, the value difference $\bar{V}_\pi^{\hat{M}} - \bar{V}_\pi^M$ equals the expected
sum of value-targeted model errors along an on-policy trajectory under `M`. -/
theorem simulation_lemma {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H : ℕ}
    (M Mhat : FiniteHorizonMDP S A H) (π : DetPolicy S A H)
    (hrew : Mhat.reward = M.reward) (hinit : Mhat.initDist = M.initDist) :
    expectedVal Mhat π - expectedVal M π =
      ∑ h : Fin H, ∫ traj,
        (kernelOp Mhat (valFun Mhat π (h.1 + 1)) h (traj h.1) (π.act h (traj h.1)) -
          kernelOp M (valFun Mhat π (h.1 + 1)) h (traj h.1) (π.act h (traj h.1)))
        ∂(trajMeasureMDP M π) := by
  let μ : Measure (ℕ → S) := trajMeasureMDP M π
  let Δ : ℕ → S → ℝ := fun k s ↦ valFun Mhat π k s - valFun M π k s
  have hΔ_meas : ∀ k, Measurable (Δ k) :=
    fun k ↦ (measurable_valFun Mhat π k).sub (measurable_valFun M π k)
  have hΔ_bdd : ∀ k s, |Δ k s| ≤ (H : ℝ) := fun k s ↦ by
    have h1 := valFun_mem_Icc Mhat π k s
    have h2 := valFun_mem_Icc M π k s
    exact abs_sub_le_iff.mpr ⟨by linarith [h1.2, h2.1], by linarith [h2.2, h1.1]⟩
  have hΔ_int : ∀ k, Integrable (fun traj : ℕ → S ↦ Δ k (traj k)) μ := fun k ↦
    integrable_of_abs_le ((hΔ_meas k).comp (measurable_pi_apply k)) fun traj ↦ hΔ_bdd k (traj k)
  have hstep : ∀ h : Fin H,
      ∫ traj,
        (kernelOp Mhat (valFun Mhat π (h.1 + 1)) h (traj h.1) (π.act h (traj h.1)) -
          kernelOp M (valFun Mhat π (h.1 + 1)) h (traj h.1) (π.act h (traj h.1))) ∂μ =
      (∫ traj, Δ h.1 (traj h.1) ∂μ) - (∫ traj, Δ (h.1 + 1) (traj (h.1 + 1)) ∂μ) := by
    intro h
    let err : (ℕ → S) → ℝ := fun traj ↦
      kernelOp Mhat (valFun Mhat π (h.1 + 1)) h (traj h.1) (π.act h (traj h.1)) -
        kernelOp M (valFun Mhat π (h.1 + 1)) h (traj h.1) (π.act h (traj h.1))
    let md : (ℕ → S) → ℝ := fun traj ↦
      kernelOp M (Δ (h.1 + 1)) h (traj h.1) (π.act h (traj h.1)) - Δ (h.1 + 1) (traj (h.1 + 1))
    have herr_meas : Measurable err :=
      ((measurable_kernelOp_policy Mhat π h (measurable_valFun Mhat π (h.1 + 1))).sub
        (measurable_kernelOp_policy M π h (measurable_valFun Mhat π (h.1 + 1)))).comp
        (measurable_pi_apply h.1)
    have herr_int : Integrable err μ :=
      integrable_of_abs_le herr_meas fun traj ↦
        abs_kernelOp_sub_kernelOp_le M Mhat h (traj h.1) (π.act h (traj h.1))
          (fun y ↦ valFun_mem_Icc Mhat π (h.1 + 1) y)
    have hkΔ_meas : Measurable (fun traj : ℕ → S ↦
        kernelOp M (Δ (h.1 + 1)) h (traj h.1) (π.act h (traj h.1))) :=
      (measurable_kernelOp_policy M π h (hΔ_meas (h.1 + 1))).comp (measurable_pi_apply h.1)
    have hkΔ_int : Integrable (fun traj : ℕ → S ↦
        kernelOp M (Δ (h.1 + 1)) h (traj h.1) (π.act h (traj h.1))) μ := by
      refine integrable_of_abs_le hkΔ_meas (C := (H : ℝ)) fun traj ↦ ?_
      refine (abs_kernelOp_le_kernelOp_abs M h (traj h.1) (π.act h (traj h.1))
        (Δ (h.1 + 1))).trans ?_
      exact kernelOp_le_of_mem_Icc M h (traj h.1) (π.act h (traj h.1))
        fun y ↦ ⟨abs_nonneg _, hΔ_bdd (h.1 + 1) y⟩
    have hmd_int : Integrable md μ := hkΔ_int.sub (hΔ_int (h.1 + 1))
    have hmd_zero : ∫ traj, md traj ∂μ = 0 := by
      rw [integral_sub hkΔ_int (hΔ_int (h.1 + 1))]
      rw [integral_trajMeasureMDP_succ M π h (hΔ_meas (h.1 + 1)) ⟨H, hΔ_bdd (h.1 + 1)⟩]
      exact sub_self _
    have hdecomp : (fun traj : ℕ → S ↦ Δ h.1 (traj h.1)) =
        fun traj ↦ err traj + (Δ (h.1 + 1) (traj (h.1 + 1)) + md traj) := by
      ext traj
      linarith [estimation_error_decomposition M Mhat π hrew h (traj h.1) (traj (h.1 + 1))]
    have hsum_int : Integrable (fun traj ↦ Δ (h.1 + 1) (traj (h.1 + 1)) + md traj) μ :=
      (hΔ_int (h.1 + 1)).add hmd_int
    have hint_lhs : ∫ traj, Δ h.1 (traj h.1) ∂μ =
        ∫ traj, err traj ∂μ + (∫ traj, Δ (h.1 + 1) (traj (h.1 + 1)) ∂μ + ∫ traj, md traj ∂μ) := by
      conv_lhs => rw [hdecomp]
      rw [integral_add herr_int hsum_int, integral_add (hΔ_int (h.1 + 1)) hmd_int]
    linarith
  have hsum :
      (∑ h : Fin H, ∫ traj,
        (kernelOp Mhat (valFun Mhat π (h.1 + 1)) h (traj h.1) (π.act h (traj h.1)) -
          kernelOp M (valFun Mhat π (h.1 + 1)) h (traj h.1) (π.act h (traj h.1))) ∂μ) =
      (∫ traj, Δ 0 (traj 0) ∂μ) - (∫ traj, Δ H (traj H) ∂μ) := by
    simp_rw [hstep]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      (∫ traj, Δ k (traj k) ∂μ) - (∫ traj, Δ (k + 1) (traj (k + 1)) ∂μ))]
    exact Finset.sum_range_sub' (fun k ↦ ∫ traj, Δ k (traj k) ∂μ) H
  rw [hsum]
  have hH : ∫ traj, Δ H (traj H) ∂μ = 0 := by
    have hzero : (fun traj : ℕ → S ↦ Δ H (traj H)) = fun _ ↦ (0 : ℝ) := by
      ext traj
      simp [Δ]
    rw [hzero, integral_const, smul_zero]
  have h0 : ∫ traj, Δ 0 (traj 0) ∂μ = expectedVal Mhat π - expectedVal M π := by
    have hmap : ∫ traj, Δ 0 (traj 0) ∂μ = ∫ s₀, Δ 0 s₀ ∂(μ.map (fun traj ↦ traj 0)) := by
      rw [integral_map (measurable_pi_apply 0).aemeasurable (hΔ_meas 0).aestronglyMeasurable]
    rw [hmap, trajMeasureMDP_map_zero M π]
    have hint_hat : Integrable (valFun Mhat π 0) M.initDist :=
      integrable_of_mem_Icc (measurable_valFun Mhat π 0) fun s₀ ↦ valFun_mem_Icc Mhat π 0 s₀
    have hint : Integrable (valFun M π 0) M.initDist :=
      integrable_of_mem_Icc (measurable_valFun M π 0) fun s₀ ↦ valFun_mem_Icc M π 0 s₀
    have hhat : ∫ s₀, valFun Mhat π 0 s₀ ∂M.initDist = expectedVal Mhat π := by
      rw [← hinit, expectedVal_def]
    rw [integral_sub hint_hat hint, hhat]
    rfl
  rw [hH, sub_zero, h0]

end TrajectoryAndSimulation

/-! ### 4. Linear Mixture MDPs and Value-Correlated Features -/

section LinearMixtureMDP

/-- Value-correlated feature vector
$\phi_V(h, s, a) = \int_{\mathcal{S}} V(s') \phi(s' \mid h, s, a) \,\mathrm{d}\nu(s') \in
\mathbb{R}^d$. -/
@[expose] def valueCorFeat {S A : Type*} [MeasurableSpace S] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (V : S → ℝ) (h : Fin H) (s : S) (a : A) : EuclideanSpace ℝ (Fin d) :=
  ∫ s', V s' • φ h s a s' ∂ν

/-- Definitional unfolding of `valueCorFeat`. -/
lemma valueCorFeat_def {S A : Type*} [MeasurableSpace S] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (V : S → ℝ) (h : Fin H) (s : S) (a : A) :
    valueCorFeat ν φ V h s a = ∫ s', V s' • φ h s a s' ∂ν := rfl

/-- Evaluation formula for `valueCorFeat`. -/
@[simp, grind =]
lemma valueCorFeat_apply {S A : Type*} [MeasurableSpace S] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (V : S → ℝ) (h : Fin H) (s : S) (a : A) :
    valueCorFeat ν φ V h s a = ∫ s', V s' • φ h s a s' ∂ν := rfl

/-- Value-correlated feature of the zero function vanishes. -/
lemma valueCorFeat_zero {S A : Type*} [MeasurableSpace S] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (h : Fin H) (s : S) (a : A) :
    valueCorFeat ν φ 0 h s a = 0 := by
  simp [valueCorFeat]

/-- Scaling homogeneity of `valueCorFeat`: $\phi_{c V}(h, s, a) = c\,\phi_V(h, s, a)$. -/
lemma valueCorFeat_smul {S A : Type*} [MeasurableSpace S] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (V : S → ℝ) (h : Fin H) (s : S) (a : A) :
    valueCorFeat ν φ (fun s' ↦ c * V s') h s a = c • valueCorFeat ν φ V h s a := by
  simp_rw [valueCorFeat_apply, mul_smul]
  exact integral_smul c (fun s' ↦ V s' • φ h s a s')

/-- A finite-horizon MDP `M` is a linear mixture MDP with feature map `φ` and parameter vectors
$\theta = (\theta_0, \ldots, \theta_{H-1})$ if $\int_{\mathcal{S}} V(s')\,\mathrm{d}P(h, s, a)(s')
= \langle \theta_h, \phi_V(h, s, a) \rangle$ for all measurable bounded functions $V$. -/
@[expose] def IsLinearMixtureKernel {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (M : FiniteHorizonMDP S A H) (θ : Fin H → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (h : Fin H) (s : S) (a : A) (V : S → ℝ),
    Measurable V → (∃ C : ℝ, ∀ s', |V s'| ≤ C) →
      ∫ s', V s' ∂(M.transition h s a) = ⟪θ h, valueCorFeat ν φ V h s a⟫

/-- Definitional unfolding of `IsLinearMixtureKernel`. -/
lemma isLinearMixtureKernel_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (M : FiniteHorizonMDP S A H) (θ : Fin H → EuclideanSpace ℝ (Fin d)) :
    IsLinearMixtureKernel ν φ M θ =
      (∀ (h : Fin H) (s : S) (a : A) (V : S → ℝ),
        Measurable V → (∃ C : ℝ, ∀ s', |V s'| ≤ C) →
          ∫ s', V s' ∂(M.transition h s a) = ⟪θ h, valueCorFeat ν φ V h s a⟫) := rfl

/-- Characterization of `IsLinearMixtureKernel`. -/
@[simp, grind =]
lemma isLinearMixtureKernel_iff {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (M : FiniteHorizonMDP S A H) (θ : Fin H → EuclideanSpace ℝ (Fin d)) :
    IsLinearMixtureKernel ν φ M θ ↔
      ∀ (h : Fin H) (s : S) (a : A) (V : S → ℝ),
        Measurable V → (∃ C : ℝ, ∀ s', |V s'| ≤ C) →
          ∫ s', V s' ∂(M.transition h s a) = ⟪θ h, valueCorFeat ν φ V h s a⟫ := Iff.rfl

/-- Sufficient Radon–Nikodym density criterion for `IsLinearMixtureKernel`: if `φ h s a` is
`ν`-integrable and `M.transition h s a` has `ν`-density $s' \mapsto \langle \theta_h,
\phi(s' \mid h, s, a) \rangle \ge 0$ $\nu$-a.e., then `M` is a linear mixture MDP. -/
theorem isLinearMixtureKernel_of_withDensity {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H d : ℕ} (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (M : FiniteHorizonMDP S A H) (θ : Fin H → EuclideanSpace ℝ (Fin d))
    (hφ_int : ∀ (h : Fin H) (s : S) (a : A), Integrable (φ h s a) ν)
    (hdens : ∀ (h : Fin H) (s : S) (a : A),
      M.transition h s a = ν.withDensity (fun s' ↦ ENNReal.ofReal ⟪θ h, φ h s a s'⟫))
    (hnonneg : ∀ (h : Fin H) (s : S) (a : A), ∀ᵐ s' ∂ν, 0 ≤ ⟪θ h, φ h s a s'⟫) :
    IsLinearMixtureKernel ν φ M θ := by
  intro h s a V hV ⟨C, hC⟩
  have hinner_aem : AEStronglyMeasurable (fun s' ↦ ⟪θ h, φ h s a s'⟫) ν :=
    ((hφ_int h s a).const_inner (θ h)).aestronglyMeasurable
  have hdens_aem : AEMeasurable (fun s' ↦ ENNReal.ofReal ⟪θ h, φ h s a s'⟫) ν :=
    hinner_aem.aemeasurable.ennreal_ofReal
  have hlt_top : ∀ᵐ s' ∂ν, ENNReal.ofReal ⟪θ h, φ h s a s'⟫ < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [hdens h s a, integral_withDensity_eq_integral_toReal_smul₀ hdens_aem hlt_top]
  have hae_eq : (fun s' ↦ (ENNReal.ofReal ⟪θ h, φ h s a s'⟫).toReal • V s') =ᵐ[ν]
      fun s' ↦ ⟪θ h, V s' • φ h s a s'⟫ := by
    filter_upwards [hnonneg h s a] with s' hs'
    rw [ENNReal.toReal_ofReal hs', smul_eq_mul, inner_smul_right, mul_comm]
  rw [integral_congr_ae hae_eq]
  have hVφ_int : Integrable (fun s' ↦ V s' • φ h s a s') ν := by
    refine Integrable.mono' ((hφ_int h s a).norm.const_mul (max C 0))
      (hV.aestronglyMeasurable.smul (hφ_int h s a).aestronglyMeasurable) ?_
    filter_upwards with s'
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hC s').trans (le_max_left C 0)) (norm_nonneg _)
  rw [integral_inner hVφ_int (θ h), valueCorFeat_apply]

/-- Feature regularity assumption: for every $(h, s, a)$ and every measurable $V : \mathcal{S} \to
[0, 1]$, the value-correlated feature satisfies $\|\phi_V(h, s, a)\|_2 \le 1$. -/
@[expose] def AsmpFeature {S A : Type*} [MeasurableSpace S] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ (h : Fin H) (s : S) (a : A) (V : S → ℝ),
    Measurable V → (∀ s', V s' ∈ Set.Icc (0 : ℝ) 1) → ‖valueCorFeat ν φ V h s a‖ ≤ 1

/-- Definitional unfolding of `AsmpFeature`. -/
lemma asmpFeature_def {S A : Type*} [MeasurableSpace S] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)) :
    AsmpFeature ν φ =
      (∀ (h : Fin H) (s : S) (a : A) (V : S → ℝ),
        Measurable V → (∀ s', V s' ∈ Set.Icc (0 : ℝ) 1) → ‖valueCorFeat ν φ V h s a‖ ≤ 1) := rfl

/-- Characterization of `AsmpFeature`. -/
@[simp, grind =]
lemma asmpFeature_iff {S A : Type*} [MeasurableSpace S] {H d : ℕ}
    (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d)) :
    AsmpFeature ν φ ↔
      ∀ (h : Fin H) (s : S) (a : A) (V : S → ℝ),
        Measurable V → (∀ s', V s' ∈ Set.Icc (0 : ℝ) 1) → ‖valueCorFeat ν φ V h s a‖ ≤ 1 := Iff.rfl

/-- Homogeneous scaling of `AsmpFeature`: if $0 \le C$ and $V(s') \in [0, C]$ for all $s'$, then
$\|\phi_V(h, s, a)\|_2 \le C$. -/
theorem norm_valueCorFeat_le_of_mem_Icc {S A : Type*} [MeasurableSpace S]
    {H d : ℕ} (ν : Measure S) (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (hfeat : AsmpFeature ν φ) (h : Fin H) (s : S) (a : A) {C : ℝ} (hC : 0 ≤ C)
    {V : S → ℝ} (hV : Measurable V) (hV_Icc : ∀ s', V s' ∈ Set.Icc (0 : ℝ) C) :
    ‖valueCorFeat ν φ V h s a‖ ≤ C := by
  rcases eq_or_lt_of_le hC with rfl | hC_pos
  · have hV0 : V = 0 := funext fun s' ↦ le_antisymm (hV_Icc s').2 (hV_Icc s').1
    rw [hV0, valueCorFeat_zero, norm_zero]
  · let W : S → ℝ := fun s' ↦ C⁻¹ * V s'
    have hW_meas : Measurable W := hV.const_mul C⁻¹
    have hW_Icc : ∀ s', W s' ∈ Set.Icc (0 : ℝ) 1 := fun s' ↦ by
      refine ⟨mul_nonneg (inv_nonneg.mpr hC) (hV_Icc s').1, ?_⟩
      calc
        C⁻¹ * V s' ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left (hV_Icc s').2 (inv_nonneg.mpr hC)
        _ = 1 := inv_mul_cancel₀ hC_pos.ne'
    have hV_eq : V = fun s' ↦ C * W s' := funext fun s' ↦ by
      simp [W, mul_inv_cancel_left₀ hC_pos.ne']
    rw [hV_eq, valueCorFeat_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hC]
    exact (mul_le_mul_of_nonneg_left (hfeat h s a W hW_meas hW_Icc) hC).trans_eq (mul_one C)

/-- Joint parametric measurability of $\omega \mapsto \phi_{V(\omega)}(h, s(\omega), a(\omega))$
for measurable state, action, and value-function families over an `SFinite` reference measure `ν`.
-/
theorem measurable_valueCorFeat_param {S A Θ : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Θ] {H d : ℕ} (ν : Measure S) [SFinite ν]
    (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ h, Measurable (fun q : S × A × S ↦ φ h q.1 q.2.1 q.2.2))
    (h : Fin H) {s : Θ → S} (hs : Measurable s) {a : Θ → A} (ha : Measurable a)
    {V : Θ → S → ℝ} (hV : Measurable (Function.uncurry V)) :
    Measurable (fun ω : Θ ↦ valueCorFeat ν φ (V ω) h (s ω) (a ω)) := by
  let F : Θ × S → EuclideanSpace ℝ (Fin d) := fun p ↦ V p.1 p.2 • φ h (s p.1) (a p.1) p.2
  have hF_meas : Measurable F := by
    have harg : Measurable (fun p : Θ × S ↦ (s p.1, a p.1, p.2)) :=
      (hs.comp measurable_fst).prodMk ((ha.comp measurable_fst).prodMk measurable_snd)
    exact hV.smul ((hφ h).comp harg)
  exact hF_meas.stronglyMeasurable.integral_prod_right'.measurable

/-- Product measurability of $(s, a) \mapsto \phi_V(h, s, a)$ for fixed measurable $V$. -/
theorem measurable_valueCorFeat_prod {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {H d : ℕ} (ν : Measure S) [SFinite ν]
    (φ : Fin H → S → A → S → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ h, Measurable (fun q : S × A × S ↦ φ h q.1 q.2.1 q.2.2))
    (h : Fin H) {V : S → ℝ} (hV : Measurable V) :
    Measurable (fun p : S × A ↦ valueCorFeat ν φ V h p.1 p.2) :=
  measurable_valueCorFeat_param ν φ hφ h measurable_fst measurable_snd (hV.comp measurable_snd)

end LinearMixtureMDP

/-! ### 5. Non-Vacuity Benchmark Witness on a Two-State Linear Mixture MDP -/

section BenchmarkNonVacuity

private def benchPhi (_ : Fin 2) (_ : Fin 2) (a s' : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦
    if i = 0 then (if s' = a then (1 / 2 : ℝ) else 0)
    else (if s' ≠ a then (1 / 2 : ℝ) else 0))

private def benchTheta (_ : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (3 / 2 : ℝ) else 1 / 2)

private lemma benchTheta_inner_benchPhi (h s a s' : Fin 2) :
    ⟪benchTheta h, benchPhi h s a s'⟫ = if s' = a then (3 / 4 : ℝ) else 1 / 4 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [benchTheta, benchPhi, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  fin_cases a <;> fin_cases s' <;> norm_num

private noncomputable def benchMDP : FiniteHorizonMDP (Fin 2) (Fin 2) 2 where
  transition h _ a :=
    Measure.count.withDensity (fun s' ↦ ENNReal.ofReal ⟪benchTheta h, benchPhi h 0 a s'⟫)
  isProbabilityMeasure_transition h _ a := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_count, tsum_fintype,
      Fin.sum_univ_two]
    simp only [benchTheta_inner_benchPhi]
    fin_cases a <;>
    · split_ifs at * <;> try contradiction
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  measurable_transition _ := measurable_of_finite (α := Fin 2 × Fin 2) _
  reward _ s _ := if s = 0 then 1 else 0
  measurable_reward _ := measurable_of_finite (α := Fin 2 × Fin 2) _
  reward_mem_Icc _ s _ := by
    split_ifs <;> simp
  initDist := Measure.dirac 0
  isProbabilityMeasure_initDist := inferInstance

private lemma benchMDP_isLinearMixture :
    IsLinearMixtureKernel Measure.count benchPhi benchMDP benchTheta := by
  refine isLinearMixtureKernel_of_withDensity Measure.count benchPhi benchMDP benchTheta
    (fun h s a ↦ ?_) (fun h _ a ↦ rfl) (fun h _ a ↦ ?_)
  · refine Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_of_finite (benchPhi h s a)).aestronglyMeasurable (ae_of_all _ fun s' ↦ ?_)
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [benchPhi, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    fin_cases a <;> fin_cases s' <;>
      · norm_num
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
  · refine ae_of_all _ fun s' ↦ ?_
    rw [benchTheta_inner_benchPhi]
    split_ifs <;> norm_num

private lemma benchPhi_asmpFeature : AsmpFeature Measure.count benchPhi := by
  intro h s a V _ hV_Icc
  rw [valueCorFeat_apply, integral_count, Fin.sum_univ_two, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
  have h0 := hV_Icc 0
  have h1 := hV_Icc 1
  simp only [Set.mem_Icc] at h0 h1
  fin_cases a
  · simp [benchPhi, abs_of_nonneg h0.1, abs_of_nonneg h1.1]
    nlinarith
  · simp [benchPhi, abs_of_nonneg h0.1, abs_of_nonneg h1.1]
    nlinarith

private lemma benchMDP_dpvi_optimal :
    IsOptimalPolicy benchMDP (dpviPolicy benchMDP) :=
  isOptimalPolicy_dpviPolicy benchMDP

end BenchmarkNonVacuity

end Papers.arxiv_2403_11175

end
end
