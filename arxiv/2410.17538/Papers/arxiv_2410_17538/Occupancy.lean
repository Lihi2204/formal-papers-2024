module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Hu, Tianyi Chen, Na Li, Kai Wang, Bo
   Dai, "Primal-Dual Spectral Representation for Off-policy Evaluation", arXiv:2410.17538 (v1),
   https://arxiv.org/abs/2410.17538. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.WithDensity
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Markov Decision Process Densities, Trajectory Laws, and Discounted Occupancy Measures

This module formalizes the measure-theoretic Markov decision process carriers, transition and
policy densities with respect to `σ`-finite reference measures, Markov transition kernels,
canonical trajectory laws via `TauCeti.Probability.markovChainLaw`, importance-sampling change of
variable, and normalized discounted state and state-action occupancy densities with their Bellman
flow equations from `arXiv:2410.17538v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_17538.IsProbDensity`, `densityMeasure`, `IsTransitionDensity`,
  `IsPolicyDensity`, `IsBoundedReward`: probability, transition, and policy densities with respect
  to `σ`-finite reference measures, together with `Measure.withDensity` probability bridges.
* `Papers.arxiv_2410_17538.saTransitionDensity`, `saTransitionKernel`, `saTrajectoryLaw`:
  coupled state-action transition density
  $P^\pi(s', a' \mid s, a) = P(s' \mid s, a)\pi(a' \mid s')$, Markov kernel, and infinite-horizon
  trajectory law.
* `Papers.arxiv_2410_17538.stationaryCorrectionRatio`, `is_change_of_variable`:
  stationary distribution correction ratio $\zeta(s, a) = d^\pi(s, a) / d^{\mathcal{D}}(s, a)$ and
  importance-sampling expectation identity.
* `Papers.arxiv_2410_17538.stateStepDensityENNReal`, `stateOccupancyENNReal`,
  `stateOccupancy`, `saOccupancy`, `saOccupancy_bellman_of_lt_top`,
  `saOccupancy_bellman_of_integrable`: step-$t$ marginal densities, normalized discounted state and
  state-action occupancy densities, probability-density proofs, and Bellman flow equations.

## Source correspondence

* `sections/02-settings.tex`:
  discounted MDP specification, $d_P^\pi(s)$, $d_P^\pi(s, a)$, and importance-sampling ratio
  $\zeta(s, a)$.
* `sections/03-algorithm.tex` (proof of Lemma 1): Bellman flow recursion for $d_P^\pi(s, a)$.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_17538

/-! ### Probability, transition, and policy densities -/

section Densities

/-- A real-valued function `p : α → ℝ` is a probability density with respect to a measure `ν` if it
is measurable, pointwise nonnegative, and integrates to `1` against `ν`. -/
@[expose, nolint defsWithUnderscore]
def IsProbDensity {α : Type*} [MeasurableSpace α] (ν : Measure α) (p : α → ℝ) : Prop :=
  Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂ν = 1

lemma isProbDensity_def {α : Type*} [MeasurableSpace α] (ν : Measure α) (p : α → ℝ) :
    IsProbDensity ν p = (Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂ν = 1) := by rfl

@[simp]
lemma isProbDensity_iff {α : Type*} [MeasurableSpace α] {ν : Measure α} {p : α → ℝ} :
    IsProbDensity ν p ↔ Measurable p ∧ (∀ x, 0 ≤ p x) ∧ ∫ x, p x ∂ν = 1 := by
  rw [isProbDensity_def]

/-- Measure `p · ν` induced by a real density `p : α → ℝ` against reference measure `ν`. -/
@[nolint defsWithUnderscore]
noncomputable def densityMeasure {α : Type*} [MeasurableSpace α]
    (ν : Measure α) (p : α → ℝ) : Measure α :=
  ν.withDensity (fun x ↦ ENNReal.ofReal (p x))

lemma densityMeasure_def {α : Type*} [MeasurableSpace α] (ν : Measure α) (p : α → ℝ) :
    densityMeasure ν p = ν.withDensity (fun x ↦ ENNReal.ofReal (p x)) := by rfl

lemma IsProbDensity.measurable {α : Type*} [MeasurableSpace α] {ν : Measure α} {p : α → ℝ}
    (hp : IsProbDensity ν p) : Measurable p := hp.1

lemma IsProbDensity.nonneg {α : Type*} [MeasurableSpace α] {ν : Measure α} {p : α → ℝ}
    (hp : IsProbDensity ν p) (x : α) : 0 ≤ p x := hp.2.1 x

lemma IsProbDensity.integral_eq_one {α : Type*} [MeasurableSpace α] {ν : Measure α} {p : α → ℝ}
    (hp : IsProbDensity ν p) : ∫ x, p x ∂ν = 1 := hp.2.2

/-- A probability density requires its domain to be nonempty. -/
lemma IsProbDensity.nonempty {α : Type*} [MeasurableSpace α] {ν : Measure α} {p : α → ℝ}
    (hp : IsProbDensity ν p) : Nonempty α := by
  by_contra hemp
  have _ : IsEmpty α := not_nonempty_iff.mp hemp
  have h0 : ∫ x, p x ∂ν = 0 := integral_of_isEmpty
  linarith [hp.integral_eq_one]

/-- A probability density is integrable against its reference measure. -/
lemma IsProbDensity.integrable {α : Type*} [MeasurableSpace α] {ν : Measure α} {p : α → ℝ}
    (hp : IsProbDensity ν p) : Integrable p ν := by
  by_contra hnot
  have h0 : ∫ x, p x ∂ν = 0 := integral_undef hnot
  linarith [hp.integral_eq_one]

/-- Lebesgue integral of `ENNReal.ofReal ∘ p` equals `1` for any `IsProbDensity ν p`. -/
lemma IsProbDensity.lintegral_ofReal_eq_one {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {p : α → ℝ} (hp : IsProbDensity ν p) :
    ∫⁻ x, ENNReal.ofReal (p x) ∂ν = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal hp.integrable (ae_of_all ν hp.nonneg)
  rw [hp.integral_eq_one, ENNReal.ofReal_one] at h
  exact h.symm

/-- `densityMeasure ν p` is a probability measure whenever `IsProbDensity ν p`. -/
theorem IsProbDensity.isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {p : α → ℝ} (hp : IsProbDensity ν p) :
    IsProbabilityMeasure (densityMeasure ν p) where
  measure_univ := by
    rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      hp.lintegral_ofReal_eq_one]

/-- Integration against `densityMeasure ν p` rewrites as weighted integration against `ν`. -/
theorem integral_densityMeasure {α : Type*} [MeasurableSpace α] {ν : Measure α} {p : α → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ x, 0 ≤ p x) (g : α → ℝ) :
    ∫ x, g x ∂(densityMeasure ν p) = ∫ x, p x * g x ∂ν := by
  rw [densityMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hp_meas.ennreal_ofReal
      (ae_of_all ν fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all ν fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hp_nn x), smul_eq_mul]

/-- A bounded measurable function is integrable against `p · ν` when `IsProbDensity ν p`. -/
lemma IsProbDensity.integrable_mul_of_bdd {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {p : α → ℝ} (hp : IsProbDensity ν p) {g : α → ℝ}
    (hg_meas : Measurable g) {B : ℝ} (hg_bdd : ∀ x, |g x| ≤ B) :
    Integrable (fun x ↦ p x * g x) ν := by
  refine (hp.integrable.mul_const B).mono' (hp.measurable.mul hg_meas).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg x)]
  exact mul_le_mul_of_nonneg_left (hg_bdd x) (hp.nonneg x)

/-- Product of two probability densities is a probability density on the product space. -/
theorem IsProbDensity.prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} [SigmaFinite ν] {ν' : Measure β} [SigmaFinite ν']
    {p : α → ℝ} {q : β → ℝ} (hp : IsProbDensity ν p) (hq : IsProbDensity ν' q) :
    IsProbDensity (ν.prod ν') (fun xy ↦ p xy.1 * q xy.2) := by
  refine ⟨(hp.measurable.comp measurable_fst).mul (hq.measurable.comp measurable_snd),
    fun xy ↦ mul_nonneg (hp.nonneg xy.1) (hq.nonneg xy.2), ?_⟩
  rw [integral_prod_mul, hp.integral_eq_one, hq.integral_eq_one, mul_one]

/-- Transition density predicate $P : (S \times A) \to S \to \mathbb{R}$ with respect to `νS`. -/
@[expose, nolint defsWithUnderscore]
def IsTransitionDensity {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (νS : Measure S) (P : S × A → S → ℝ) : Prop :=
  Measurable (Function.uncurry P) ∧ ∀ sa, IsProbDensity νS (P sa)

lemma isTransitionDensity_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (νS : Measure S) (P : S × A → S → ℝ) :
    IsTransitionDensity νS P =
      (Measurable (Function.uncurry P) ∧ ∀ sa, IsProbDensity νS (P sa)) := by rfl

@[simp]
lemma isTransitionDensity_iff {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {νS : Measure S} {P : S × A → S → ℝ} :
    IsTransitionDensity νS P ↔
      Measurable (Function.uncurry P) ∧ ∀ sa, IsProbDensity νS (P sa) := by
  rw [isTransitionDensity_def]

/-- Stationary Markov policy density predicate $\pi : S \to A \to \mathbb{R}$ with respect to
`νA`. -/
@[expose, nolint defsWithUnderscore]
def IsPolicyDensity {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (νA : Measure A) (π : S → A → ℝ) : Prop :=
  Measurable (Function.uncurry π) ∧ ∀ s, IsProbDensity νA (π s)

lemma isPolicyDensity_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (νA : Measure A) (π : S → A → ℝ) :
    IsPolicyDensity νA π =
      (Measurable (Function.uncurry π) ∧ ∀ s, IsProbDensity νA (π s)) := by rfl

@[simp]
lemma isPolicyDensity_iff {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {νA : Measure A} {π : S → A → ℝ} :
    IsPolicyDensity νA π ↔
      Measurable (Function.uncurry π) ∧ ∀ s, IsProbDensity νA (π s) := by
  rw [isPolicyDensity_def]

/-- Bounded reward predicate $r : S \times A \to [0, 1]$. -/
@[expose, nolint defsWithUnderscore]
def IsBoundedReward {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (r : S × A → ℝ) : Prop :=
  Measurable r ∧ ∀ sa, 0 ≤ r sa ∧ r sa ≤ 1

lemma isBoundedReward_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (r : S × A → ℝ) :
    IsBoundedReward r = (Measurable r ∧ ∀ sa, 0 ≤ r sa ∧ r sa ≤ 1) := by rfl

@[simp]
lemma isBoundedReward_iff {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {r : S × A → ℝ} :
    IsBoundedReward r ↔ Measurable r ∧ ∀ sa, 0 ≤ r sa ∧ r sa ≤ 1 := by
  rw [isBoundedReward_def]

lemma IsBoundedReward.abs_le_one {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {r : S × A → ℝ} (hr : IsBoundedReward r) (sa : S × A) : |r sa| ≤ 1 :=
  abs_le.mpr ⟨by linarith [(hr.2 sa).1], (hr.2 sa).2⟩

/-- Coupled state-action transition density
$P^\pi(s', a' \mid s, a) = P(s' \mid s, a) \pi(a' \mid s')$. -/
@[nolint defsWithUnderscore]
def saTransitionDensity {S A : Type*} (P : S × A → S → ℝ) (π : S → A → ℝ)
    (sa sa' : S × A) : ℝ :=
  P sa sa'.1 * π sa'.1 sa'.2

lemma saTransitionDensity_def {S A : Type*} (P : S × A → S → ℝ) (π : S → A → ℝ) :
    saTransitionDensity P π = fun sa sa' ↦ P sa sa'.1 * π sa'.1 sa'.2 := by rfl

@[simp]
lemma saTransitionDensity_apply {S A : Type*} (P : S × A → S → ℝ) (π : S → A → ℝ)
    (sa sa' : S × A) :
    saTransitionDensity P π sa sa' = P sa sa'.1 * π sa'.1 sa'.2 := by rfl

/-- Joint state-policy density $(\mu_0 \otimes \pi)(s, a) = \mu_0(s)\pi(a \mid s)$ is a
probability density on $S \times A$ with respect to `νS.prod νA`. -/
theorem IsProbDensity.compPolicy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {νS : Measure S} {νA : Measure A} [SigmaFinite νA]
    {μ₀ : S → ℝ} {π : S → A → ℝ}
    (hμ₀ : IsProbDensity νS μ₀) (hπ : IsPolicyDensity νA π) :
    IsProbDensity (νS.prod νA) (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2) := by
  have hm : Measurable (fun sa : S × A ↦ μ₀ sa.1 * π sa.1 sa.2) :=
    (hμ₀.measurable.comp measurable_fst).mul hπ.1
  have hnn : ∀ sa : S × A, 0 ≤ μ₀ sa.1 * π sa.1 sa.2 :=
    fun sa ↦ mul_nonneg (hμ₀.nonneg sa.1) ((hπ.2 sa.1).nonneg sa.2)
  refine ⟨hm, hnn, ?_⟩
  have hlint : ∫⁻ sa, ENNReal.ofReal (μ₀ sa.1 * π sa.1 sa.2) ∂(νS.prod νA) = 1 := by
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    dsimp only
    have hmul (s : S) (a : A) :
        ENNReal.ofReal (μ₀ s * π s a) = ENNReal.ofReal (μ₀ s) * ENNReal.ofReal (π s a) :=
      ENNReal.ofReal_mul (hμ₀.nonneg s)
    simp_rw [hmul]
    have hinner : ∀ s, ∫⁻ a, ENNReal.ofReal (μ₀ s) * ENNReal.ofReal (π s a) ∂νA =
        ENNReal.ofReal (μ₀ s) := fun s ↦ by
      rw [lintegral_const_mul _ (hπ.2 s).measurable.ennreal_ofReal,
        (hπ.2 s).lintegral_ofReal_eq_one, mul_one]
    simp_rw [hinner]
    exact hμ₀.lintegral_ofReal_eq_one
  have hint : Integrable (fun sa : S × A ↦ μ₀ sa.1 * π sa.1 sa.2) (νS.prod νA) :=
    ⟨hm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), hlint]
      exact ENNReal.one_lt_top⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)
  rw [hlint] at heq
  exact ENNReal.ofReal_eq_one.mp heq

/-- For valid `P` and `π`, `saTransitionDensity P π sa` is a probability density on `S × A`. -/
theorem saTransitionDensity_isProbDensity {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {νS : Measure S} {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hπ : IsPolicyDensity νA π) (sa : S × A) :
    IsProbDensity (νS.prod νA) (saTransitionDensity P π sa) :=
  (hP.2 sa).compPolicy hπ

lemma measurable_uncurry_saTransitionDensity {S A : Type*}
    [MeasurableSpace S] [MeasurableSpace A] {P : S × A → S → ℝ} {π : S → A → ℝ}
    (hP : Measurable (Function.uncurry P)) (hπ : Measurable (Function.uncurry π)) :
    Measurable (Function.uncurry (saTransitionDensity P π)) :=
  (hP.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (hπ.comp measurable_snd)

/-- Canonical `ProbabilityTheory.Kernel` on `S × A` induced by `saTransitionDensity P π`. -/
@[nolint defsWithUnderscore]
noncomputable def saTransitionKernel {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (νS : Measure S) [SigmaFinite νS] (νA : Measure A) [SigmaFinite νA]
    (P : S × A → S → ℝ) (π : S → A → ℝ) : Kernel (S × A) (S × A) :=
  Kernel.withDensity (Kernel.const (S × A) (νS.prod νA))
    (fun sa sa' ↦ ENNReal.ofReal (saTransitionDensity P π sa sa'))

lemma saTransitionKernel_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (νS : Measure S) [SigmaFinite νS] (νA : Measure A) [SigmaFinite νA]
    (P : S × A → S → ℝ) (π : S → A → ℝ) :
    saTransitionKernel νS νA P π =
      Kernel.withDensity (Kernel.const (S × A) (νS.prod νA))
        (fun sa sa' ↦ ENNReal.ofReal (saTransitionDensity P π sa sa')) := by rfl

/-- `saTransitionKernel` is a Markov kernel when `P` and `π` are valid transition/policy
densities. -/
theorem isMarkovKernel_saTransitionKernel {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hπ : IsPolicyDensity νA π) :
    IsMarkovKernel (saTransitionKernel νS νA P π) := by
  refine ⟨fun sa ↦ ?_⟩
  have hm : Measurable (Function.uncurry fun sa sa' ↦
      ENNReal.ofReal (saTransitionDensity P π sa sa')) :=
    (measurable_uncurry_saTransitionDensity hP.1 hπ.1).ennreal_ofReal
  rw [saTransitionKernel_def, Kernel.withDensity_apply _ hm sa, Kernel.const_apply]
  exact (saTransitionDensity_isProbDensity hP hπ sa).isProbabilityMeasure

/-- Canonical infinite-horizon state-action trajectory measure on `ℕ → S × A` built via
`TauCeti.Probability.markovChainLaw`. -/
@[nolint defsWithUnderscore]
noncomputable def saTrajectoryLaw {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {π : S → A → ℝ}
    (μ₀ : S → ℝ) (hP : IsTransitionDensity νS P) (hπ : IsPolicyDensity νA π) :
    Measure (ℕ → S × A) :=
  let _ : IsMarkovKernel (saTransitionKernel νS νA P π) :=
    isMarkovKernel_saTransitionKernel hP hπ
  TauCeti.Probability.markovChainLaw
    (densityMeasure (νS.prod νA) (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
    (saTransitionKernel νS νA P π)

lemma saTrajectoryLaw_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {π : S → A → ℝ}
    (μ₀ : S → ℝ) (hP : IsTransitionDensity νS P) (hπ : IsPolicyDensity νA π) :
    saTrajectoryLaw μ₀ hP hπ =
      @TauCeti.Probability.markovChainLaw (S × A) _
        (densityMeasure (νS.prod νA) (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2))
        (saTransitionKernel νS νA P π) (isMarkovKernel_saTransitionKernel hP hπ) := by
  rfl

lemma saTrajectoryLaw_map_eval_zero {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {π : S → A → ℝ}
    (μ₀ : S → ℝ) (hP : IsTransitionDensity νS P) (hπ : IsPolicyDensity νA π) :
    (saTrajectoryLaw μ₀ hP hπ).map (fun τ ↦ τ 0) =
      densityMeasure (νS.prod νA) (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2) := by
  rw [saTrajectoryLaw_def]
  exact @TauCeti.Probability.markovChainLaw_map_eval_zero (S × A) _ _ _
    (isMarkovKernel_saTransitionKernel hP hπ)

lemma saTrajectoryLaw_map_eval_succ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {π : S → A → ℝ}
    (μ₀ : S → ℝ) (hP : IsTransitionDensity νS P) (hπ : IsPolicyDensity νA π) (t : ℕ) :
    (saTrajectoryLaw μ₀ hP hπ).map (fun τ ↦ τ (t + 1)) =
      saTransitionKernel νS νA P π ∘ₘ ((saTrajectoryLaw μ₀ hP hπ).map (fun τ ↦ τ t)) := by
  rw [saTrajectoryLaw_def]
  exact @TauCeti.Probability.markovChainLaw_map_eval_succ (S × A) _ _ _
    (isMarkovKernel_saTransitionKernel hP hπ) t

lemma saTrajectoryLaw_map_pair_succ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {νS : Measure S} [SigmaFinite νS] {νA : Measure A} [SigmaFinite νA]
    {P : S × A → S → ℝ} {π : S → A → ℝ}
    (μ₀ : S → ℝ) (hμ₀ : IsProbDensity νS μ₀) (hP : IsTransitionDensity νS P)
    (hπ : IsPolicyDensity νA π) (t : ℕ) :
    (saTrajectoryLaw μ₀ hP hπ).map (fun τ ↦ (τ t, τ (t + 1))) =
      ((saTrajectoryLaw μ₀ hP hπ).map (fun τ ↦ τ t)) ⊗ₘ saTransitionKernel νS νA P π := by
  have _ : IsProbabilityMeasure
      (densityMeasure (νS.prod νA) (fun sa ↦ μ₀ sa.1 * π sa.1 sa.2)) :=
    (hμ₀.compPolicy hπ).isProbabilityMeasure
  rw [saTrajectoryLaw_def]
  exact @TauCeti.Probability.markovChainLaw_map_pair_succ (S × A) _ _ _
    (isMarkovKernel_saTransitionKernel hP hπ) inferInstance t

/-- Stationary distribution correction ratio $\zeta(s, a) = d^\pi(s, a) / d^{\mathcal{D}}(s, a)$
(defined to vanish where the denominator vanishes). -/
@[nolint defsWithUnderscore]
noncomputable def stationaryCorrectionRatio {S A : Type*}
    (dPi dData : S × A → ℝ) (sa : S × A) : ℝ :=
  dPi sa / dData sa

lemma stationaryCorrectionRatio_def {S A : Type*} (dPi dData : S × A → ℝ) :
    stationaryCorrectionRatio dPi dData = fun sa ↦ dPi sa / dData sa := by rfl

@[simp]
lemma stationaryCorrectionRatio_apply {S A : Type*} (dPi dData : S × A → ℝ) (sa : S × A) :
    stationaryCorrectionRatio dPi dData sa = dPi sa / dData sa := by rfl

/-- Importance-sampling expectation change of variable: when `dData sa = 0 → dPi sa = 0` almost
everywhere with respect to `ν`, integrating `dPi * f` equals integrating `dData * (ζ * f)`. -/
theorem is_change_of_variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {ν : Measure (S × A)} {dPi dData f : S × A → ℝ}
    (hsupp : ∀ᵐ sa ∂ν, dData sa = 0 → dPi sa = 0) :
    ∫ sa, dPi sa * f sa ∂ν =
      ∫ sa, dData sa * (stationaryCorrectionRatio dPi dData sa * f sa) ∂ν := by
  refine integral_congr_ae ?_
  filter_upwards [hsupp] with sa hsa
  by_cases h0 : dData sa = 0
  · simp [h0, hsa h0]
  · simp only [stationaryCorrectionRatio_apply]
    field_simp [h0]

end Densities

/-! ### Step marginals, discounted occupancies, and Bellman flow -/

section Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Extended-nonnegative step-`t` marginal state density $d_{P, t}^\pi(s)$ under initial density
`μ₀` and policy `π`. -/
@[nolint defsWithUnderscore]
noncomputable def stateStepDensityENNReal (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (μ₀ : S → ℝ) (π : S → A → ℝ) : ℕ → S → ℝ≥0∞
  | 0 => fun s ↦ ENNReal.ofReal (μ₀ s)
  | t + 1 => fun s' ↦
      ∫⁻ sa, stateStepDensityENNReal νS νA P μ₀ π t sa.1 *
        ENNReal.ofReal (π sa.1 sa.2 * P sa s') ∂(νS.prod νA)

@[simp]
lemma stateStepDensityENNReal_zero (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (μ₀ : S → ℝ) (π : S → A → ℝ) (s : S) :
    stateStepDensityENNReal νS νA P μ₀ π 0 s = ENNReal.ofReal (μ₀ s) := by rfl

@[simp]
lemma stateStepDensityENNReal_succ (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (μ₀ : S → ℝ) (π : S → A → ℝ) (t : ℕ) (s' : S) :
    stateStepDensityENNReal νS νA P μ₀ π (t + 1) s' =
      ∫⁻ sa, stateStepDensityENNReal νS νA P μ₀ π t sa.1 *
        ENNReal.ofReal (π sa.1 sa.2 * P sa s') ∂(νS.prod νA) := by rfl

lemma measurable_stateStepDensityENNReal {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ} {π : S → A → ℝ}
    (hP : Measurable (Function.uncurry P)) (hμ₀ : Measurable μ₀)
    (hπ : Measurable (Function.uncurry π)) :
    ∀ t : ℕ, Measurable (stateStepDensityENNReal νS νA P μ₀ π t)
  | 0 => hμ₀.ennreal_ofReal
  | t + 1 => by
      have ih := measurable_stateStepDensityENNReal (νS := νS) (νA := νA) hP hμ₀ hπ t
      have hm : Measurable (fun p : (S × A) × S ↦
          stateStepDensityENNReal νS νA P μ₀ π t p.1.1 *
            ENNReal.ofReal (π p.1.1 p.1.2 * P p.1 p.2)) :=
        (ih.comp (measurable_fst.comp measurable_fst)).mul
          (((hπ.comp measurable_fst).mul hP).ennreal_ofReal)
      exact hm.lintegral_prod_left'

/-- Lebesgue integral of `stateStepDensityENNReal` at every step `t` equals `1`. -/
theorem lintegral_stateStepDensityENNReal {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀) (hπ : IsPolicyDensity νA π) :
    ∀ t : ℕ, ∫⁻ s, stateStepDensityENNReal νS νA P μ₀ π t s ∂νS = 1
  | 0 => hμ₀.lintegral_ofReal_eq_one
  | t + 1 => by
      have ih := lintegral_stateStepDensityENNReal hP hμ₀ hπ t
      have hm_t := measurable_stateStepDensityENNReal (νS := νS) (νA := νA) hP.1 hμ₀.1 hπ.1 t
      have hm : Measurable (fun p : (S × A) × S ↦
          stateStepDensityENNReal νS νA P μ₀ π t p.1.1 *
            ENNReal.ofReal (π p.1.1 p.1.2 * P p.1 p.2)) :=
        (hm_t.comp (measurable_fst.comp measurable_fst)).mul
          (((hπ.1.comp measurable_fst).mul hP.1).ennreal_ofReal)
      change ∫⁻ s', ∫⁻ sa, stateStepDensityENNReal νS νA P μ₀ π t sa.1 *
          ENNReal.ofReal (π sa.1 sa.2 * P sa s') ∂(νS.prod νA) ∂νS = 1
      rw [← lintegral_prod_symm _ hm.aemeasurable, lintegral_prod _ hm.aemeasurable]
      have hinner1 : ∀ sa : S × A, ∫⁻ s', stateStepDensityENNReal νS νA P μ₀ π t sa.1 *
          ENNReal.ofReal (π sa.1 sa.2 * P sa s') ∂νS =
          stateStepDensityENNReal νS νA P μ₀ π t sa.1 * ENNReal.ofReal (π sa.1 sa.2) :=
        fun sa ↦ by
          simp_rw [ENNReal.ofReal_mul ((hπ.2 sa.1).nonneg sa.2), ← mul_assoc]
          rw [lintegral_const_mul _ (hP.2 sa).measurable.ennreal_ofReal,
            (hP.2 sa).lintegral_ofReal_eq_one, mul_one]
      simp_rw [hinner1]
      have hm_sa : Measurable (fun sa : S × A ↦
          stateStepDensityENNReal νS νA P μ₀ π t sa.1 * ENNReal.ofReal (π sa.1 sa.2)) :=
        (hm_t.comp measurable_fst).mul hπ.1.ennreal_ofReal
      rw [lintegral_prod _ hm_sa.aemeasurable]
      have hinner2 : ∀ s : S, ∫⁻ a, stateStepDensityENNReal νS νA P μ₀ π t s *
          ENNReal.ofReal (π s a) ∂νA = stateStepDensityENNReal νS νA P μ₀ π t s := fun s ↦ by
        rw [lintegral_const_mul _ (hπ.2 s).measurable.ennreal_ofReal,
          (hπ.2 s).lintegral_ofReal_eq_one, mul_one]
      simp_rw [hinner2]
      exact ih

/-- Extended-nonnegative discounted state occupancy series
$\sum_{t=0}^\infty (1 - \gamma) \gamma^t d_{P, t}^\pi(s)$. -/
@[nolint defsWithUnderscore]
noncomputable def stateOccupancyENNReal (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) (s : S) : ℝ≥0∞ :=
  ∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t) * stateStepDensityENNReal νS νA P μ₀ π t s

lemma stateOccupancyENNReal_def (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) :
    stateOccupancyENNReal νS νA P μ₀ γ π = fun s ↦
      ∑' t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ t) * stateStepDensityENNReal νS νA P μ₀ π t s := by
  rfl

/-- Normalized discounted state occupancy density $d_P^\pi(s)$. -/
@[nolint defsWithUnderscore]
noncomputable def stateOccupancy (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) (s : S) : ℝ :=
  (stateOccupancyENNReal νS νA P μ₀ γ π s).toReal

lemma stateOccupancy_def (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) :
    stateOccupancy νS νA P μ₀ γ π =
      fun s ↦ (stateOccupancyENNReal νS νA P μ₀ γ π s).toReal := by rfl

/-- Normalized discounted state-action occupancy density
$d_P^\pi(s, a) = d_P^\pi(s) \pi(a \mid s)$. -/
@[nolint defsWithUnderscore]
noncomputable def saOccupancy (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) (sa : S × A) : ℝ :=
  stateOccupancy νS νA P μ₀ γ π sa.1 * π sa.1 sa.2

lemma saOccupancy_def (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) :
    saOccupancy νS νA P μ₀ γ π =
      fun sa ↦ stateOccupancy νS νA P μ₀ γ π sa.1 * π sa.1 sa.2 := by rfl

@[simp]
lemma saOccupancy_apply (νS : Measure S) (νA : Measure A)
    (P : S × A → S → ℝ) (μ₀ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) (sa : S × A) :
    saOccupancy νS νA P μ₀ γ π sa = stateOccupancy νS νA P μ₀ γ π sa.1 * π sa.1 sa.2 := by rfl

/-- Lebesgue integral of `stateOccupancyENNReal` equals `1` for $\gamma \in [0, 1)$. -/
theorem lintegral_stateOccupancyENNReal {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) :
    ∫⁻ s, stateOccupancyENNReal νS νA P μ₀ γ π s ∂νS = 1 := by
  have hm : ∀ t : ℕ, Measurable (fun s ↦
      ENNReal.ofReal ((1 - γ) * γ ^ t) * stateStepDensityENNReal νS νA P μ₀ π t s) :=
    fun t ↦ (measurable_stateStepDensityENNReal hP.1 hμ₀.1 hπ.1 t).const_mul _
  simp only [stateOccupancyENNReal_def]
  rw [lintegral_tsum (fun t ↦ (hm t).aemeasurable)]
  have hterm : ∀ t : ℕ, ∫⁻ s,
      ENNReal.ofReal ((1 - γ) * γ ^ t) * stateStepDensityENNReal νS νA P μ₀ π t s ∂νS =
      ENNReal.ofReal ((1 - γ) * γ ^ t) := fun t ↦ by
    rw [lintegral_const_mul _ (measurable_stateStepDensityENNReal hP.1 hμ₀.1 hπ.1 t),
      lintegral_stateStepDensityENNReal hP hμ₀ hπ t, mul_one]
  simp_rw [hterm]
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁.le
  have hsum : Summable (fun t : ℕ ↦ (1 - γ) * γ ^ t) :=
    (summable_geometric_of_lt_one hγ₀ hγ₁).mul_left (1 - γ)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg h1γ (pow_nonneg hγ₀ t)) hsum,
    tsum_mul_left, tsum_geometric_of_lt_one hγ₀ hγ₁,
    mul_inv_cancel₀ (sub_ne_zero.mpr hγ₁.ne'), ENNReal.ofReal_one]

/-- `stateOccupancyENNReal` is finite `νS`-almost everywhere. -/
theorem ae_stateOccupancyENNReal_lt_top {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) :
    ∀ᵐ s ∂νS, stateOccupancyENNReal νS νA P μ₀ γ π s < ⊤ := by
  have hm : Measurable (stateOccupancyENNReal νS νA P μ₀ γ π) :=
    Measurable.tsum fun t ↦
      (measurable_stateStepDensityENNReal hP.1 hμ₀.1 hπ.1 t).const_mul _
  exact ae_lt_top hm ((lintegral_stateOccupancyENNReal hP hμ₀ hγ₀ hγ₁ hπ).trans_lt
    ENNReal.one_lt_top).ne

/-- `stateOccupancy` is a valid probability density on `(S, νS)` for $\gamma \in [0, 1)$. -/
theorem isProbDensity_stateOccupancy {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) :
    IsProbDensity νS (stateOccupancy νS νA P μ₀ γ π) := by
  have hm_enn : Measurable (stateOccupancyENNReal νS νA P μ₀ γ π) :=
    Measurable.tsum fun t ↦
      (measurable_stateStepDensityENNReal hP.1 hμ₀.1 hπ.1 t).const_mul _
  have hlint := lintegral_stateOccupancyENNReal hP hμ₀ hγ₀ hγ₁ hπ
  have hfin := ae_stateOccupancyENNReal_lt_top hP hμ₀ hγ₀ hγ₁ hπ
  refine ⟨hm_enn.ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  rw [stateOccupancy_def, integral_toReal hm_enn.aemeasurable hfin, hlint, ENNReal.toReal_one]

/-- `saOccupancy` is a valid probability density on `S × A` for $\gamma \in [0, 1)$. -/
theorem isProbDensity_saOccupancy {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) :
    IsProbDensity (νS.prod νA) (saOccupancy νS νA P μ₀ γ π) :=
  (isProbDensity_stateOccupancy hP hμ₀ hγ₀ hγ₁ hπ).compPolicy hπ

/-- Extended-nonnegative Bellman flow equation for `stateOccupancyENNReal` at every state `s'`. -/
theorem stateOccupancyENNReal_bellman {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : Measurable (Function.uncurry P)) (hμ₀ : Measurable μ₀)
    (hγ₀ : 0 ≤ γ) (hπ : Measurable (Function.uncurry π)) (s' : S) :
    stateOccupancyENNReal νS νA P μ₀ γ π s' =
      ENNReal.ofReal (1 - γ) * ENNReal.ofReal (μ₀ s') +
        ENNReal.ofReal γ * ∫⁻ sa, stateOccupancyENNReal νS νA P μ₀ γ π sa.1 *
          ENNReal.ofReal (π sa.1 sa.2 * P sa s') ∂(νS.prod νA) := by
  rw [stateOccupancyENNReal_def]
  dsimp only
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp only [pow_zero, mul_one, stateStepDensityENNReal_zero]
  congr 1
  have hm_step : ∀ t : ℕ, Measurable (fun sa : S × A ↦
      (ENNReal.ofReal ((1 - γ) * γ ^ t) * stateStepDensityENNReal νS νA P μ₀ π t sa.1) *
        ENNReal.ofReal (π sa.1 sa.2 * P sa s')) := fun t ↦
    (((measurable_stateStepDensityENNReal (νS := νS) (νA := νA) hP hμ₀ hπ t).comp
      measurable_fst).const_mul _).mul
      ((hπ.mul (hP.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal)
  have hterm : ∀ t : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ (t + 1)) *
      stateStepDensityENNReal νS νA P μ₀ π (t + 1) s' =
      ENNReal.ofReal γ * ∫⁻ sa,
        (ENNReal.ofReal ((1 - γ) * γ ^ t) * stateStepDensityENNReal νS νA P μ₀ π t sa.1) *
          ENNReal.ofReal (π sa.1 sa.2 * P sa s') ∂(νS.prod νA) := fun t ↦ by
    rw [show (1 - γ) * γ ^ (t + 1) = γ * ((1 - γ) * γ ^ t) by ring,
      ENNReal.ofReal_mul hγ₀, mul_assoc, stateStepDensityENNReal_succ]
    congr 1
    have hm_inner : Measurable (fun sa : S × A ↦
        stateStepDensityENNReal νS νA P μ₀ π t sa.1 *
          ENNReal.ofReal (π sa.1 sa.2 * P sa s')) :=
      ((measurable_stateStepDensityENNReal (νS := νS) (νA := νA) hP hμ₀ hπ t).comp
        measurable_fst).mul
        ((hπ.mul (hP.comp (measurable_id.prodMk measurable_const))).ennreal_ofReal)
    rw [← lintegral_const_mul _ hm_inner]
    exact lintegral_congr fun _ ↦ (mul_assoc _ _ _).symm
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left, ← lintegral_tsum (fun t ↦ (hm_step t).aemeasurable)]
  congr 1
  refine lintegral_congr fun sa ↦ ?_
  rw [← ENNReal.tsum_mul_right]

/-- Pointwise real Bellman flow equation for `saOccupancy` at every `(s', a')` with finite
`stateOccupancyENNReal` (in particular whenever incoming transition density into `s'` is
integrable against `saOccupancy`, and `νS`-almost everywhere unconditionally). -/
theorem saOccupancy_bellman_of_lt_top {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π)
    {s' : S} (hs' : stateOccupancyENNReal νS νA P μ₀ γ π s' < ⊤) (a' : A) :
    saOccupancy νS νA P μ₀ γ π (s', a') =
      (1 - γ) * μ₀ s' * π s' a' +
        γ * ∫ sa, saOccupancy νS νA P μ₀ γ π sa * saTransitionDensity P π sa (s', a')
          ∂(νS.prod νA) := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁.le
  rcases hγ₀.eq_or_lt with rfl | hγ_pos
  · simp only [saOccupancy_apply, stateOccupancy_def, stateOccupancyENNReal_def, sub_zero,
      one_mul, zero_mul, add_zero]
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp [pow_succ, ENNReal.toReal_ofReal (hμ₀.nonneg s')]
  have hbell := stateOccupancyENNReal_bellman (νS := νS) (νA := νA) hP.1 hμ₀.1 hγ₀ hπ.1 s'
  have hfin_ae : ∀ᵐ sa ∂(νS.prod νA), stateOccupancyENNReal νS νA P μ₀ γ π sa.1 < ⊤ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_stateOccupancyENNReal_lt_top hP hμ₀ hγ₀ hγ₁ hπ)
  have hae_eq : (fun sa : S × A ↦ stateOccupancyENNReal νS νA P μ₀ γ π sa.1 *
      ENNReal.ofReal (π sa.1 sa.2 * P sa s')) =ᵐ[νS.prod νA]
      fun sa ↦ ENNReal.ofReal (saOccupancy νS νA P μ₀ γ π sa * P sa s') := by
    filter_upwards [hfin_ae] with sa hsa
    have hnn1 : 0 ≤ stateOccupancy νS νA P μ₀ γ π sa.1 := ENNReal.toReal_nonneg
    rw [show saOccupancy νS νA P μ₀ γ π sa * P sa s' =
        stateOccupancy νS νA P μ₀ γ π sa.1 * (π sa.1 sa.2 * P sa s') by
      simp only [saOccupancy_apply]; ring,
      ENNReal.ofReal_mul hnn1]
    congr 1
    exact (ENNReal.ofReal_toReal hsa.ne).symm
  rw [lintegral_congr_ae hae_eq] at hbell
  have hlt_lint : ∫⁻ sa, ENNReal.ofReal (saOccupancy νS νA P μ₀ γ π sa * P sa s')
      ∂(νS.prod νA) < ⊤ := by
    by_contra hge
    rw [not_lt, top_le_iff] at hge
    rw [hge, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hγ_pos).ne', add_top] at hbell
    exact hs'.ne hbell
  have hsa_prob := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπ
  have hf_meas : Measurable (fun sa : S × A ↦ saOccupancy νS νA P μ₀ γ π sa * P sa s') :=
    hsa_prob.measurable.mul (hP.1.comp (measurable_id.prodMk measurable_const))
  have hf_nn : ∀ sa : S × A, 0 ≤ saOccupancy νS νA P μ₀ γ π sa * P sa s' :=
    fun sa ↦ mul_nonneg (hsa_prob.nonneg sa) ((hP.2 sa).nonneg s')
  have hint : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ π sa * P sa s') (νS.prod νA) :=
    ⟨hf_meas.aestronglyMeasurable, by
      rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)]⟩
  have hstate_eq : stateOccupancy νS νA P μ₀ γ π s' =
      (1 - γ) * μ₀ s' + γ * ∫ sa, saOccupancy νS νA P μ₀ γ π sa * P sa s' ∂(νS.prod νA) := by
    rw [stateOccupancy_def]
    dsimp only
    rw [hbell, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt_lint.ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal h1γ, ENNReal.toReal_ofReal (hμ₀.nonneg s'),
      ENNReal.toReal_ofReal hγ₀, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn),
      ENNReal.toReal_ofReal (integral_nonneg hf_nn)]
  calc saOccupancy νS νA P μ₀ γ π (s', a')
      = stateOccupancy νS νA P μ₀ γ π s' * π s' a' := by rfl
    _ = ((1 - γ) * μ₀ s' +
          γ * ∫ sa, saOccupancy νS νA P μ₀ γ π sa * P sa s' ∂(νS.prod νA)) * π s' a' := by
        rw [hstate_eq]
    _ = (1 - γ) * μ₀ s' * π s' a' +
          γ * ((∫ sa, saOccupancy νS νA P μ₀ γ π sa * P sa s' ∂(νS.prod νA)) * π s' a') := by ring
    _ = (1 - γ) * μ₀ s' * π s' a' +
          γ * ∫ sa, saOccupancy νS νA P μ₀ γ π sa * saTransitionDensity P π sa (s', a')
            ∂(νS.prod νA) := by
        rw [← integral_mul_const]
        refine congrArg ((1 - γ) * μ₀ s' * π s' a' + γ * ·)
          (integral_congr_ae (ae_of_all _ fun sa ↦ ?_))
        dsimp only
        simp only [saTransitionDensity_apply]
        ring

/-- Pointwise Bellman flow equation for `saOccupancy` when incoming transition density into `s'`
is integrable against `saOccupancy` (automatic whenever `sa ↦ P sa s'` is bounded). -/
theorem saOccupancy_bellman_of_integrable {νS : Measure S} [SigmaFinite νS]
    {νA : Measure A} [SigmaFinite νA] {P : S × A → S → ℝ} {μ₀ : S → ℝ}
    {γ : ℝ} {π : S → A → ℝ}
    (hP : IsTransitionDensity νS P) (hμ₀ : IsProbDensity νS μ₀)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hπ : IsPolicyDensity νA π) {s' : S}
    (hint : Integrable (fun sa ↦ saOccupancy νS νA P μ₀ γ π sa * P sa s') (νS.prod νA))
    (a' : A) :
    saOccupancy νS νA P μ₀ γ π (s', a') =
      (1 - γ) * μ₀ s' * π s' a' +
        γ * ∫ sa, saOccupancy νS νA P μ₀ γ π sa * saTransitionDensity P π sa (s', a')
          ∂(νS.prod νA) := by
  refine saOccupancy_bellman_of_lt_top hP hμ₀ hγ₀ hγ₁ hπ ?_ a'
  rw [stateOccupancyENNReal_bellman (νS := νS) (νA := νA) hP.1 hμ₀.1 hγ₀ hπ.1 s']
  have hfin_ae : ∀ᵐ sa ∂(νS.prod νA), stateOccupancyENNReal νS νA P μ₀ γ π sa.1 < ⊤ :=
    Measure.quasiMeasurePreserving_fst.ae (ae_stateOccupancyENNReal_lt_top hP hμ₀ hγ₀ hγ₁ hπ)
  have hae_eq : (fun sa : S × A ↦ stateOccupancyENNReal νS νA P μ₀ γ π sa.1 *
      ENNReal.ofReal (π sa.1 sa.2 * P sa s')) =ᵐ[νS.prod νA]
      fun sa ↦ ENNReal.ofReal (saOccupancy νS νA P μ₀ γ π sa * P sa s') := by
    filter_upwards [hfin_ae] with sa hsa
    have hnn1 : 0 ≤ stateOccupancy νS νA P μ₀ γ π sa.1 := ENNReal.toReal_nonneg
    rw [show saOccupancy νS νA P μ₀ γ π sa * P sa s' =
        stateOccupancy νS νA P μ₀ γ π sa.1 * (π sa.1 sa.2 * P sa s') by
      simp only [saOccupancy_apply]; ring,
      ENNReal.ofReal_mul hnn1]
    congr 1
    exact (ENNReal.ofReal_toReal hsa.ne).symm
  rw [lintegral_congr_ae hae_eq]
  have hsa_prob := isProbDensity_saOccupancy hP hμ₀ hγ₀ hγ₁ hπ
  have hf_nn : ∀ sa : S × A, 0 ≤ saOccupancy νS νA P μ₀ γ π sa * P sa s' :=
    fun sa ↦ mul_nonneg (hsa_prob.nonneg sa) ((hP.2 sa).nonneg s')
  have hlt : ∫⁻ sa, ENNReal.ofReal (saOccupancy νS νA P μ₀ γ π sa * P sa s') ∂(νS.prod νA) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)).mp hint.2
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt⟩

end Occupancy

end Papers.arxiv_2410_17538
