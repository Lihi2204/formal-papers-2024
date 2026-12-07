module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hristina Topalova and Nadia Zlateva, "Generic continuity of the perturbed minima of certain
parametric optimization problems", arXiv:2410.09526 (v2), https://arxiv.org/abs/2410.09526v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.Convex.IsPerturbationSpace.Basic

/-!
# Foundations of Perturbed Parametric Minimization (`arXiv:2410.09526`)

Core definitions and foundational characterizations for parametric optimization on metric spaces
following Hristina Topalova and Nadia Zlateva, *Generic continuity of the perturbed minima of
certain parametric optimization problems* (`arXiv:2410.09526v2`), instantiated from the general
library module `PaperLib.Optimization.Convex.IsPerturbationSpace.Basic`:

- Proper bounded-below extended-real objectives
  (`Papers.arxiv_2410_09526.IsProperBddBelow`) and preservation of properness and lower
  semicontinuity under bounded continuous real perturbations.
- The `ε`-argmin sublevel sets `Ω_f(ε)` (`Papers.arxiv_2410_09526.epsArgmin`), their
  nonemptiness, monotonicity, closedness, and exact `0`-argmin characterization.
- Strong minima (`Papers.arxiv_2410_09526.IsStrongMin`), uniqueness, global optimality,
  and the complete-metric-space vanishing-diameter characterization via `Metric.ediam`.
- Closed-ball infimal regularizations `(v)_ε` (`Papers.arxiv_2410_09526.ballInfReg`) and
  uniform epi-continuity (`Papers.arxiv_2410_09526.IsUniformlyEpiContinuous`).
- Packaging into `BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ`
  (`Papers.arxiv_2410_09526.bucOf`) and parametric continuity into `BUC(X)`.
- Perturbation spaces (`Papers.arxiv_2410_09526.IsPerturbationSpace`) with two-sided
  Lipschitz evaluation control, together with the origin-only cone variant
  (`Papers.arxiv_2410_09526.IsWeakPerturbationSpace`) and their equivalence on additive
  groups.

## Main declarations

- `Papers.arxiv_2410_09526.IsProperBddBelow`,
  `Papers.arxiv_2410_09526.isProperBddBelow_def`,
  `Papers.arxiv_2410_09526.isProperBddBelow_iff`,
  `Papers.arxiv_2410_09526.IsProperBddBelow.nonempty`,
  `Papers.arxiv_2410_09526.IsProperBddBelow.ne_bot`,
  `Papers.arxiv_2410_09526.IsProperBddBelow.iInf_ne_top`,
  `Papers.arxiv_2410_09526.IsProperBddBelow.iInf_ne_bot`,
  `Papers.arxiv_2410_09526.IsProperBddBelow.coe_toReal_iInf`,
  `Papers.arxiv_2410_09526.IsProperBddBelow.exists_lt_iInf_add`,
  `Papers.arxiv_2410_09526.IsProperBddBelow.add_bounded`,
  `Papers.arxiv_2410_09526.isProperBddBelow_const_zero`,
  `Papers.arxiv_2410_09526.lowerSemicontinuous_add_coe`
- `Papers.arxiv_2410_09526.epsArgmin`,
  `Papers.arxiv_2410_09526.epsArgmin_def`,
  `Papers.arxiv_2410_09526.mem_epsArgmin_iff`,
  `Papers.arxiv_2410_09526.epsArgmin_nonempty`,
  `Papers.arxiv_2410_09526.epsArgmin_mono`,
  `Papers.arxiv_2410_09526.isClosed_epsArgmin`,
  `Papers.arxiv_2410_09526.mem_epsArgmin_zero_iff`
- `Papers.arxiv_2410_09526.IsStrongMin`,
  `Papers.arxiv_2410_09526.isStrongMin_def`,
  `Papers.arxiv_2410_09526.isStrongMin_iff`,
  `Papers.arxiv_2410_09526.IsStrongMin.eq_iInf`,
  `Papers.arxiv_2410_09526.IsStrongMin.le`,
  `Papers.arxiv_2410_09526.IsStrongMin.isMin`,
  `Papers.arxiv_2410_09526.IsStrongMin.unique`,
  `Papers.arxiv_2410_09526.IsStrongMin.mem_epsArgmin`,
  `Papers.arxiv_2410_09526.ediam_le_of_subset_closedBall`,
  `Papers.arxiv_2410_09526.IsStrongMin.forall_subset_closedBall`,
  `Papers.arxiv_2410_09526.tendsto_ediam_epsArgmin_iff`,
  `Papers.arxiv_2410_09526.exists_isStrongMin_iff_forall_ediam_lt`,
  `Papers.arxiv_2410_09526.exists_isStrongMin_iff_tendsto_ediam`
- `Papers.arxiv_2410_09526.ballInfReg`,
  `Papers.arxiv_2410_09526.ballInfReg_def`,
  `Papers.arxiv_2410_09526.ballInfReg_le_of_mem_closedBall`,
  `Papers.arxiv_2410_09526.ballInfReg_le_self`,
  `Papers.arxiv_2410_09526.ballInfReg_anti`,
  `Papers.arxiv_2410_09526.iInf_le_ballInfReg`,
  `Papers.arxiv_2410_09526.le_ballInfReg_iff`
- `Papers.arxiv_2410_09526.IsUniformlyEpiContinuous`,
  `Papers.arxiv_2410_09526.isUniformlyEpiContinuous_def`,
  `Papers.arxiv_2410_09526.isUniformlyEpiContinuous_iff`,
  `Papers.arxiv_2410_09526.IsUniformlyEpiContinuous.cond1`,
  `Papers.arxiv_2410_09526.IsUniformlyEpiContinuous.cond2`,
  `Papers.arxiv_2410_09526.isUniformlyEpiContinuous_const`
- `Papers.arxiv_2410_09526.bucOf`,
  `Papers.arxiv_2410_09526.bucOf_def`,
  `Papers.arxiv_2410_09526.bucOf_coe_apply`,
  `Papers.arxiv_2410_09526.continuous_bucOf_iff`
- `Papers.arxiv_2410_09526.IsPerturbationSpace`,
  `Papers.arxiv_2410_09526.IsWeakPerturbationSpace`,
  `Papers.arxiv_2410_09526.IsPerturbationSpace.toWeak`,
  `Papers.arxiv_2410_09526.IsWeakPerturbationSpace.toPerturbationSpace_of_addCommGroup`,
  `Papers.arxiv_2410_09526.isWeakPerturbationSpace_iff_isPerturbationSpace`,
  `Papers.arxiv_2410_09526.IsPerturbationSpace.toBUC`,
  `Papers.arxiv_2410_09526.IsPerturbationSpace.toBUC_coe_apply`,
  `Papers.arxiv_2410_09526.IsPerturbationSpace.continuous_toBUC`,
  `Papers.arxiv_2410_09526.IsWeakPerturbationSpace.toBUC`,
  `Papers.arxiv_2410_09526.IsWeakPerturbationSpace.toBUC_coe_apply`,
  `Papers.arxiv_2410_09526.IsWeakPerturbationSpace.continuous_toBUC`

## Source correspondence

- `intro-a.tex`: Section 1, `ε`-argmin sets
  `Ω_f(ε)`, uniform epi-continuity, closed-ball
  regularization, `BUC(X)`, perturbation spaces, and
  strong minima.

## Formalization Notes

- In `arXiv:2410.09526v2`, `intro-a.tex` states condition (iii) on a convex
  cone `G` only at the origin (`‖g_p‖_∞ ≤ c(p) ρ(g, 0)`), whereas the openness step in `var.tex`
  (lines 64–70) applies this bound to differences `g'_p - g_p` for `g, g' ∈ G`. On additive groups
  the two conditions coincide (`IsWeakPerturbationSpace.toPerturbationSpace_of_addCommGroup`), while
  for general convex cones `IsPerturbationSpace` records the two-point Lipschitz bound
  `|eval g₁ p x - eval g₂ p x| ≤ c * dist g₁ g₂` needed for the variational principle; see
  `Papers/arxiv_2410_09526/Counterexample.lean` and `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2410_09526

/-! ### 1. Proper Bounded-Below Extended-Real Objectives -/

section ProperBddBelow

variable {X : Type*}

/-- An extended-real objective `f : X → EReal` is proper and bounded below if it attains a value
strictly below `⊤` and admits a uniform real lower bound `c ≤ f x`. -/
abbrev IsProperBddBelow (f : X → EReal) : Prop :=
  Optimization.IsProperBddBelow f

/-- Unfolding characterization of `IsProperBddBelow`. -/
theorem isProperBddBelow_def (f : X → EReal) :
    IsProperBddBelow f ↔ (∃ x, f x ≠ ⊤) ∧ ∃ c : ℝ, ∀ x, (c : EReal) ≤ f x :=
  Optimization.isProperBddBelow_def f

/-- Equivalence characterization of `IsProperBddBelow`. -/
theorem isProperBddBelow_iff {f : X → EReal} :
    IsProperBddBelow f ↔ (∃ x, f x ≠ ⊤) ∧ ∃ c : ℝ, ∀ x, (c : EReal) ≤ f x :=
  Optimization.isProperBddBelow_iff

/-- The domain of a proper bounded-below objective is nonempty. -/
theorem IsProperBddBelow.nonempty {f : X → EReal} (hf : IsProperBddBelow f) : Nonempty X :=
  Optimization.IsProperBddBelow.nonempty hf

/-- A proper bounded-below objective never takes the value `⊥`. -/
theorem IsProperBddBelow.ne_bot {f : X → EReal} (hf : IsProperBddBelow f) (x : X) :
    f x ≠ ⊥ :=
  Optimization.IsProperBddBelow.ne_bot hf x

/-- The global infimum of a proper bounded-below objective is strictly below `⊤`. -/
theorem IsProperBddBelow.iInf_ne_top {f : X → EReal} (hf : IsProperBddBelow f) :
    (⨅ x, f x) ≠ ⊤ :=
  Optimization.IsProperBddBelow.iInf_ne_top hf

/-- The global infimum of a proper bounded-below objective is strictly above `⊥`. -/
theorem IsProperBddBelow.iInf_ne_bot {f : X → EReal} (hf : IsProperBddBelow f) :
    (⨅ x, f x) ≠ ⊥ :=
  Optimization.IsProperBddBelow.iInf_ne_bot hf

/-- The global infimum of a proper bounded-below objective equals the coercion of its `toReal`. -/
theorem IsProperBddBelow.coe_toReal_iInf {f : X → EReal} (hf : IsProperBddBelow f) :
    (((⨅ x, f x).toReal : ℝ) : EReal) = ⨅ x, f x :=
  Optimization.IsProperBddBelow.coe_toReal_iInf hf

/-- For any `ε > 0`, a proper bounded-below objective admits a point strictly within `ε` of its
global infimum. -/
theorem IsProperBddBelow.exists_lt_iInf_add {f : X → EReal} (hf : IsProperBddBelow f)
    {ε : ℝ} (hε : 0 < ε) : ∃ x, f x < (⨅ y, f y) + (ε : EReal) :=
  Optimization.IsProperBddBelow.exists_lt_iInf_add hf hε

/-- Adding a uniformly bounded real-valued function preserves `IsProperBddBelow`. -/
theorem IsProperBddBelow.add_bounded {f : X → EReal} {g : X → ℝ}
    (hf : IsProperBddBelow f) (hg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    IsProperBddBelow (fun x ↦ f x + (g x : EReal)) :=
  Optimization.IsProperBddBelow.add_bounded hf hg

/-- The constant zero extended-real objective on a nonempty type is proper and bounded below. -/
theorem isProperBddBelow_const_zero [Nonempty X] :
    IsProperBddBelow (fun _ : X ↦ (0 : EReal)) :=
  Optimization.isProperBddBelow_const_zero

/-- Adding the coercion of a continuous real-valued function to a lower semicontinuous
extended-real function preserves lower semicontinuity. -/
theorem lowerSemicontinuous_add_coe [TopologicalSpace X] {f : X → EReal} {g : X → ℝ}
    (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ f x + (g x : EReal)) :=
  Optimization.lowerSemicontinuous_add_coe hf hg

end ProperBddBelow

/-! ### 2. `ε`-Argmin Sublevel Sets `Ω_f(ε)` -/

section EpsArgmin

variable {X : Type*}

/-- The `ε`-argmin sublevel set `Ω_f(ε) = {x ∈ X | f x ≤ (⨅ y, f y) + ε}` of `f : X → EReal`. -/
abbrev epsArgmin (f : X → EReal) (ε : ℝ) : Set X :=
  Optimization.epsArgmin f ε

/-- Unfolding characterization of `epsArgmin`. -/
theorem epsArgmin_def (f : X → EReal) (ε : ℝ) :
    epsArgmin f ε = {x | f x ≤ (⨅ y, f y) + (ε : EReal)} :=
  Optimization.epsArgmin_def f ε

/-- Membership characterization of `epsArgmin`. -/
theorem mem_epsArgmin_iff {f : X → EReal} {ε : ℝ} {x : X} :
    x ∈ epsArgmin f ε ↔ f x ≤ (⨅ y, f y) + (ε : EReal) :=
  Optimization.mem_epsArgmin_iff

/-- For a proper bounded-below objective and `ε > 0`, the `ε`-argmin set is nonempty. -/
theorem epsArgmin_nonempty {f : X → EReal} (hf : IsProperBddBelow f) {ε : ℝ} (hε : 0 < ε) :
    (epsArgmin f ε).Nonempty :=
  Optimization.epsArgmin_nonempty hf hε

/-- Monotonicity of `epsArgmin` in the tolerance `ε`. -/
theorem epsArgmin_mono {f : X → EReal} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    epsArgmin f ε₁ ⊆ epsArgmin f ε₂ :=
  Optimization.epsArgmin_mono hε

/-- Every `ε`-argmin set of a lower semicontinuous objective is closed. -/
theorem isClosed_epsArgmin [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) (ε : ℝ) :
    IsClosed (epsArgmin f ε) :=
  Optimization.isClosed_epsArgmin hf ε

/-- Membership in `epsArgmin f 0` is equivalent to attaining the global infimum of `f`. -/
theorem mem_epsArgmin_zero_iff {f : X → EReal} {x : X} :
    x ∈ epsArgmin f 0 ↔ f x = ⨅ y, f y :=
  Optimization.mem_epsArgmin_zero_iff

end EpsArgmin

/-! ### 3. Strong Minima and Vanishing-Diameter Characterization -/

section StrongMin

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- A point `x₀ : X` is a strong minimum of `f : X → EReal` if every minimizing sequence
`u : ℕ → X` (satisfying `f (u n) → ⨅ x, f x`) converges to `x₀`. -/
abbrev IsStrongMin (f : X → EReal) (x₀ : X) : Prop :=
  Optimization.IsStrongMin f x₀

/-- Unfolding characterization of `IsStrongMin`. -/
theorem isStrongMin_def (f : X → EReal) (x₀ : X) :
    IsStrongMin f x₀ ↔
      ∀ u : ℕ → X, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (⨅ x, f x)) → Tendsto u atTop (𝓝 x₀) :=
  Optimization.isStrongMin_def f x₀

/-- Equivalence characterization of `IsStrongMin`. -/
theorem isStrongMin_iff {f : X → EReal} {x₀ : X} :
    IsStrongMin f x₀ ↔
      ∀ u : ℕ → X, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (⨅ x, f x)) → Tendsto u atTop (𝓝 x₀) :=
  Optimization.isStrongMin_iff

/-- A strong minimum of a lower semicontinuous objective attains the global infimum. -/
theorem IsStrongMin.eq_iInf {f : X → EReal} {x₀ : X} (h : IsStrongMin f x₀)
    (hlsc : LowerSemicontinuous f) : f x₀ = ⨅ x, f x :=
  Optimization.IsStrongMin.eq_iInf h hlsc

/-- A strong minimum of a lower semicontinuous objective is less than or equal to every value of
`f`. -/
theorem IsStrongMin.le {f : X → EReal} {x₀ : X} (h : IsStrongMin f x₀)
    (hlsc : LowerSemicontinuous f) (x : X) : f x₀ ≤ f x :=
  Optimization.IsStrongMin.le h hlsc x

/-- A strong minimum of a lower semicontinuous objective is a global minimizer on `Set.univ`. -/
theorem IsStrongMin.isMin {f : X → EReal} {x₀ : X} (h : IsStrongMin f x₀)
    (hlsc : LowerSemicontinuous f) : IsMinOn f univ x₀ :=
  Optimization.IsStrongMin.isMin h hlsc

/-- Uniqueness of the strong minimum in a `T2Space`. -/
theorem IsStrongMin.unique [T2Space X] {f : X → EReal} {x₁ x₂ : X}
    (h₁ : IsStrongMin f x₁) (h₂ : IsStrongMin f x₂) : x₁ = x₂ :=
  Optimization.IsStrongMin.unique h₁ h₂

/-- A strong minimum of a lower semicontinuous objective belongs to `epsArgmin f ε` for every
`0 ≤ ε`. -/
theorem IsStrongMin.mem_epsArgmin {f : X → EReal} {x₀ : X} (h : IsStrongMin f x₀)
    (hlsc : LowerSemicontinuous f) {ε : ℝ} (hε : 0 ≤ ε) : x₀ ∈ epsArgmin f ε :=
  Optimization.IsStrongMin.mem_epsArgmin h hlsc hε

end Topological

section Metric

/-- Extended diameter bound for subsets of a closed metric ball of radius `r ≥ 0`. -/
theorem ediam_le_of_subset_closedBall {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {x : X} {r : ℝ} (hs : s ⊆ Metric.closedBall x r) (hr : 0 ≤ r) :
    Metric.ediam s ≤ ENNReal.ofReal (2 * r) :=
  Optimization.ediam_le_of_subset_closedBall hs hr

/-- If `x₀` is a strong minimum of `f`, then for every `r > 0` there exists `ε > 0` such that
`epsArgmin f ε ⊆ Metric.closedBall x₀ r`. -/
theorem IsStrongMin.forall_subset_closedBall {X : Type*} [PseudoMetricSpace X]
    {f : X → EReal} {x₀ : X} (h : IsStrongMin f x₀) :
    ∀ r > 0, ∃ ε > 0, epsArgmin f ε ⊆ Metric.closedBall x₀ r :=
  Optimization.IsStrongMin.forall_subset_closedBall h

/-- Equivalence between right-continuity of `Metric.ediam (epsArgmin f ε) → 0` as `ε → 0⁺` and
existence of arbitrarily small-ediameter `ε`-argmin sets. -/
theorem tendsto_ediam_epsArgmin_iff {X : Type*} [PseudoMetricSpace X] (f : X → EReal) :
    Tendsto (fun ε : ℝ ↦ Metric.ediam (epsArgmin f ε)) (𝓝[>] 0) (𝓝 0) ↔
      ∀ r > 0, ∃ ε > 0, Metric.ediam (epsArgmin f ε) < ENNReal.ofReal r :=
  Optimization.tendsto_ediam_epsArgmin_iff f

/-- Complete-metric-space characterization of attainment of a strong minimum by arbitrarily small
extended diameters of `epsArgmin f ε`. -/
theorem exists_isStrongMin_iff_forall_ediam_lt {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → EReal} (hf : IsProperBddBelow f) :
    (∃ x₀, IsStrongMin f x₀) ↔
      ∀ r > 0, ∃ ε > 0, Metric.ediam (epsArgmin f ε) < ENNReal.ofReal r :=
  Optimization.exists_isStrongMin_iff_forall_ediam_lt hf

/-- Complete-metric-space characterization of attainment of a strong minimum by convergence of
`Metric.ediam (epsArgmin f ε) → 0` as `ε → 0⁺`. -/
theorem exists_isStrongMin_iff_tendsto_ediam {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → EReal} (hf : IsProperBddBelow f) :
    (∃ x₀, IsStrongMin f x₀) ↔
      Tendsto (fun ε : ℝ ↦ Metric.ediam (epsArgmin f ε)) (𝓝[>] 0) (𝓝 0) :=
  Optimization.exists_isStrongMin_iff_tendsto_ediam hf

end Metric

end StrongMin

/-! ### 4. Closed-Ball Infimal Regularization `(v)_ε` -/

section BallInfReg

variable {X : Type*} [PseudoMetricSpace X]

/-- Closed-ball infimal regularization `(v)_ε(x) = ⨅ y ∈ Metric.closedBall x ε, v y`. -/
noncomputable abbrev ballInfReg (v : X → EReal) (ε : ℝ) (x : X) : EReal :=
  Optimization.ballInfReg v ε x

/-- Unfolding characterization of `ballInfReg`. -/
theorem ballInfReg_def (v : X → EReal) (ε : ℝ) (x : X) :
    ballInfReg v ε x = ⨅ y ∈ Metric.closedBall x ε, v y :=
  Optimization.ballInfReg_def v ε x

/-- Every value of `v` on `Metric.closedBall x ε` bounds `ballInfReg v ε x` from above. -/
theorem ballInfReg_le_of_mem_closedBall {v : X → EReal} {ε : ℝ} {x y : X}
    (hy : y ∈ Metric.closedBall x ε) :
    ballInfReg v ε x ≤ v y :=
  Optimization.ballInfReg_le_of_mem_closedBall hy

/-- For `0 ≤ ε`, the closed-ball regularization is bounded above by `v x`. -/
theorem ballInfReg_le_self {v : X → EReal} {ε : ℝ} (hε : 0 ≤ ε) (x : X) :
    ballInfReg v ε x ≤ v x :=
  Optimization.ballInfReg_le_self hε x

/-- Antitonicity of `ballInfReg v ε x` in the radius `ε`. -/
theorem ballInfReg_anti {v : X → EReal} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : X) :
    ballInfReg v ε₂ x ≤ ballInfReg v ε₁ x :=
  Optimization.ballInfReg_anti hε x

/-- The global infimum of `v` bounds `ballInfReg v ε x` from below. -/
theorem iInf_le_ballInfReg (v : X → EReal) (ε : ℝ) (x : X) :
    (⨅ y, v y) ≤ ballInfReg v ε x :=
  Optimization.iInf_le_ballInfReg v ε x

/-- Lower-bound characterization of `ballInfReg`. -/
theorem le_ballInfReg_iff {v : X → EReal} {ε : ℝ} {x : X} {a : EReal} :
    a ≤ ballInfReg v ε x ↔ ∀ y ∈ Metric.closedBall x ε, a ≤ v y :=
  Optimization.le_ballInfReg_iff

end BallInfReg

/-! ### 5. Uniform Epi-Continuity -/

section UniformEpiContinuity

variable {P X : Type*} [PseudoMetricSpace P] [PseudoMetricSpace X]

/-- Uniform epi-continuity of a parametric family `f : P → X → EReal`, combining pointwise
approximate recovery with a uniform regularized lower bound across `X`. -/
abbrev IsUniformlyEpiContinuous (f : P → X → EReal) : Prop :=
  Optimization.IsUniformlyEpiContinuous f

/-- Unfolding characterization of `IsUniformlyEpiContinuous`. -/
theorem isUniformlyEpiContinuous_def (f : P → X → EReal) :
    IsUniformlyEpiContinuous f ↔
      (∀ p : P, ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
        ∃ xq ∈ Metric.closedBall x ε, f q xq ≤ f p x + (ε : EReal)) ∧
      (∀ p : P, ∀ ε > 0, ∃ δ > 0, ∀ x : X, ∀ q ∈ Metric.closedBall p δ,
        ballInfReg (f p) ε x - (ε : EReal) ≤ f q x) :=
  Optimization.isUniformlyEpiContinuous_def f

/-- Equivalence characterization of `IsUniformlyEpiContinuous`. -/
theorem isUniformlyEpiContinuous_iff {f : P → X → EReal} :
    IsUniformlyEpiContinuous f ↔
      (∀ p : P, ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
        ∃ xq ∈ Metric.closedBall x ε, f q xq ≤ f p x + (ε : EReal)) ∧
      (∀ p : P, ∀ ε > 0, ∃ δ > 0, ∀ x : X, ∀ q ∈ Metric.closedBall p δ,
        ballInfReg (f p) ε x - (ε : EReal) ≤ f q x) :=
  Optimization.isUniformlyEpiContinuous_iff

/-- First condition (approximate recovery) of `IsUniformlyEpiContinuous`. -/
theorem IsUniformlyEpiContinuous.cond1 {f : P → X → EReal} (hf : IsUniformlyEpiContinuous f)
    (p : P) (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ Metric.closedBall p δ,
      ∃ xq ∈ Metric.closedBall x ε, f q xq ≤ f p x + (ε : EReal) :=
  Optimization.IsUniformlyEpiContinuous.cond1 hf p x hε

/-- Second condition (uniform regularized lower bound) of `IsUniformlyEpiContinuous`. -/
theorem IsUniformlyEpiContinuous.cond2 {f : P → X → EReal} (hf : IsUniformlyEpiContinuous f)
    (p : P) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : X, ∀ q ∈ Metric.closedBall p δ,
      ballInfReg (f p) ε x - (ε : EReal) ≤ f q x :=
  Optimization.IsUniformlyEpiContinuous.cond2 hf p hε

/-- Any parameter-independent family `fun _ x ↦ f₀ x` is uniformly epi-continuous. -/
theorem isUniformlyEpiContinuous_const (f₀ : X → EReal) :
    IsUniformlyEpiContinuous (fun _ : P ↦ f₀) :=
  Optimization.isUniformlyEpiContinuous_const f₀

end UniformEpiContinuity

/-! ### 6. Bounded Uniformly Continuous Functions `BUC(X)` -/

section BUC

/-- Construct an element of `BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ` from a
uniformly continuous real-valued function `g : X → ℝ` admitting a uniform bound. -/
noncomputable abbrev bucOf {X : Type*} [UniformSpace X] (g : X → ℝ)
    (huc : UniformContinuous g) (hbdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ :=
  Optimization.bucOf g huc hbdd

/-- Unfolding characterization of `bucOf`. -/
theorem bucOf_def {X : Type*} [UniformSpace X] (g : X → ℝ)
    (huc : UniformContinuous g) (hbdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    bucOf g huc hbdd =
      ⟨BoundedContinuousFunction.ofNormedAddCommGroup g huc.continuous hbdd.choose
        hbdd.choose_spec,
        (BoundedContinuousFunction.mem_uniformContinuousSubmodule _).mpr huc⟩ :=
  Optimization.bucOf_def g huc hbdd

/-- Pointwise evaluation of `bucOf`. -/
theorem bucOf_coe_apply {X : Type*} [UniformSpace X] (g : X → ℝ)
    (huc : UniformContinuous g) (hbdd : ∃ C : ℝ, ∀ x, |g x| ≤ C) (x : X) :
    ((bucOf g huc hbdd : X →ᵇ ℝ) x) = g x :=
  Optimization.bucOf_coe_apply g huc hbdd x

/-- Continuity of `p ↦ bucOf (g p) ...` into `BUC(X)` is equivalent to local uniform convergence
in `x : X` as `q → p`. -/
theorem continuous_bucOf_iff {P X : Type*} [PseudoMetricSpace P] [UniformSpace X]
    (g : P → X → ℝ) (huc : ∀ p, UniformContinuous (g p))
    (hbdd : ∀ p, ∃ C : ℝ, ∀ x, |g p x| ≤ C) :
    Continuous (fun p ↦ bucOf (g p) (huc p) (hbdd p)) ↔
      ∀ p : P, ∀ ε > 0, ∃ δ > 0, ∀ q : P, dist q p < δ → ∀ x : X, |g q x - g p x| < ε :=
  Optimization.continuous_bucOf_iff g huc hbdd

end BUC

/-! ### 7. Perturbation Spaces and Weak Cone Perturbation Spaces -/

section PerturbationSpace

variable {P X G : Type*} [MetricSpace P] [MetricSpace X] [MetricSpace G]

section Cone

variable [AddCommMonoid G] [Module ℝ≥0 G]

/-- A perturbation space `(G, dist)` of functions `eval : G → P → X → ℝ` for `f : P → X → EReal`,
equipped with translation-invariant metric, cone operations, `BUC(X)` regularity and parametric
continuity, two-point Lipschitz evaluation control, and arbitrary-precision small-ediameter
perturbations. -/
abbrev IsPerturbationSpace (f : P → X → EReal) (eval : G → P → X → ℝ) : Prop :=
  Optimization.IsPerturbationSpace f eval

/-- Weak perturbation space on a convex cone `G`, replacing two-point Lipschitz evaluation control
by the origin-only bound `|eval g p x| ≤ c * dist g 0`. -/
abbrev IsWeakPerturbationSpace (f : P → X → EReal) (eval : G → P → X → ℝ) : Prop :=
  Optimization.IsWeakPerturbationSpace f eval

/-- Every `IsPerturbationSpace` satisfies `IsWeakPerturbationSpace`. -/
theorem IsPerturbationSpace.toWeak {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsPerturbationSpace f eval) : IsWeakPerturbationSpace f eval :=
  Optimization.IsPerturbationSpace.toWeak hG

/-- View a perturbation `g : G` at parameter `p : P` as an element of `BUC(X)`. -/
noncomputable abbrev IsPerturbationSpace.toBUC {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsPerturbationSpace f eval) (g : G) (p : P) :
    BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ :=
  Optimization.IsPerturbationSpace.toBUC hG g p

/-- Pointwise evaluation of `IsPerturbationSpace.toBUC`. -/
theorem IsPerturbationSpace.toBUC_coe_apply {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsPerturbationSpace f eval) (g : G) (p : P) (x : X) :
    ((hG.toBUC g p : X →ᵇ ℝ) x) = eval g p x :=
  Optimization.IsPerturbationSpace.toBUC_coe_apply hG g p x

/-- For each `g : G` in a perturbation space, `p ↦ hG.toBUC g p` is continuous from `P` into
`BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ`. -/
theorem IsPerturbationSpace.continuous_toBUC {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsPerturbationSpace f eval) (g : G) :
    Continuous (hG.toBUC g) :=
  Optimization.IsPerturbationSpace.continuous_toBUC hG g

/-- View a weak-cone perturbation `g : G` at parameter `p : P` as an element of `BUC(X)`. -/
noncomputable abbrev IsWeakPerturbationSpace.toBUC {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsWeakPerturbationSpace f eval) (g : G) (p : P) :
    BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ :=
  Optimization.IsWeakPerturbationSpace.toBUC hG g p

/-- Pointwise evaluation of `IsWeakPerturbationSpace.toBUC`. -/
theorem IsWeakPerturbationSpace.toBUC_coe_apply {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsWeakPerturbationSpace f eval) (g : G) (p : P) (x : X) :
    ((hG.toBUC g p : X →ᵇ ℝ) x) = eval g p x :=
  Optimization.IsWeakPerturbationSpace.toBUC_coe_apply hG g p x

/-- For each `g : G` in a weak perturbation space, `p ↦ hG.toBUC g p` is continuous from `P` into
`BoundedContinuousFunction.uniformContinuousSubmodule ℝ X ℝ`. -/
theorem IsWeakPerturbationSpace.continuous_toBUC {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsWeakPerturbationSpace f eval) (g : G) :
    Continuous (hG.toBUC g) :=
  Optimization.IsWeakPerturbationSpace.continuous_toBUC hG g

end Cone

section Group

variable [AddCommGroup G] [Module ℝ≥0 G]

/-- When `G` is an additive commutative group, `IsWeakPerturbationSpace` upgrades automatically to
`IsPerturbationSpace` via `g₁ - g₂`. -/
theorem IsWeakPerturbationSpace.toPerturbationSpace_of_addCommGroup
    {f : P → X → EReal} {eval : G → P → X → ℝ}
    (hG : IsWeakPerturbationSpace f eval) : IsPerturbationSpace f eval :=
  Optimization.IsWeakPerturbationSpace.toPerturbationSpace_of_addCommGroup hG

/-- On an additive commutative group `G`, `IsWeakPerturbationSpace` and `IsPerturbationSpace` are
equivalent. -/
theorem isWeakPerturbationSpace_iff_isPerturbationSpace
    {f : P → X → EReal} {eval : G → P → X → ℝ} :
    IsWeakPerturbationSpace f eval ↔ IsPerturbationSpace f eval :=
  Optimization.isWeakPerturbationSpace_iff_isPerturbationSpace

end Group

end PerturbationSpace

end Papers.arxiv_2410_09526
