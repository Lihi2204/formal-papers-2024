module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PureJumpProcess.JumpChain
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Stochastic Reaction Networks, Sensitivities, and Regularity Assumptions

Core definitions for Badolle–Gupta–Khammash (`arXiv:2410.11471`,
`main.tex`, Sections 2–3) under standard Lean axioms:

1. **Species counts, stoichiometric displacements, and coordinate derivatives**:
   `stateNorm`, `IsAdmissibleStep`, `displaceState`, `stateDiff`, `positiveDriftSet`,
   `partialDeriv`, `partialDeriv2`, `partialDeriv3`.
2. **Stochastic reaction networks and CTMC dynamics**:
   `ReactionNetwork`, `ReactionNetwork.srnJumpMap`, `ReactionNetwork.srnRate`,
   `ReactionNetwork.totalPropensity`, `ReactionNetwork.srnGenerator`, `ReactionNetwork.srnLaw`,
   `ReactionNetwork.expectedOutput`, `ReactionNetwork.firstOrderSensitivity`,
   `ReactionNetwork.secondOrderSensitivity`, `fdParamStencil`,
   `ReactionNetwork.secondOrderFiniteDiff`.
3. **Polynomial growth, literal and repaired regularity assumptions, and BPA path functionals**:
   `HasPolyGrowth`, `ReactionNetwork.SatisfiesPropensityDynkinAt`,
   `ReactionNetwork.SatisfiesPropensityRegularityLiteral`,
   `ReactionNetwork.SatisfiesPropensityDynkinOn`,
   `ReactionNetwork.SatisfiesPropensityRegularityOn`,
   `ReactionNetwork.firstOrderPathFunctional`, `ReactionNetwork.secondOrderPathFunctional`.

## Main declarations

* `Papers.arxiv_2410_11471.ReactionNetwork`
* `Papers.arxiv_2410_11471.ReactionNetwork.srnGenerator`
* `Papers.arxiv_2410_11471.ReactionNetwork.srnLaw`
* `Papers.arxiv_2410_11471.ReactionNetwork.expectedOutput`
* `Papers.arxiv_2410_11471.ReactionNetwork.firstOrderSensitivity`
* `Papers.arxiv_2410_11471.ReactionNetwork.secondOrderSensitivity`
* `Papers.arxiv_2410_11471.HasPolyGrowth`
* `Papers.arxiv_2410_11471.ReactionNetwork.SatisfiesPropensityDynkinAt`
* `Papers.arxiv_2410_11471.ReactionNetwork.SatisfiesPropensityRegularityLiteral`
* `Papers.arxiv_2410_11471.ReactionNetwork.SatisfiesPropensityDynkinOn`
* `Papers.arxiv_2410_11471.ReactionNetwork.SatisfiesPropensityRegularityOn`
* `Papers.arxiv_2410_11471.ReactionNetwork.firstOrderPathFunctional`
* `Papers.arxiv_2410_11471.ReactionNetwork.secondOrderPathFunctional`

## Source correspondence

* `main.tex`:
  * `\label{eq:def_generator}` (lines 145–148): `ReactionNetwork.srnGenerator`.
  * Lines 163–172:
    `ReactionNetwork.expectedOutput`, `ReactionNetwork.firstOrderSensitivity`,
    `ReactionNetwork.secondOrderSensitivity`.
  * `\label{eq:second_order_finite_difference}` (lines 190–200):
    `fdParamStencil`, `ReactionNetwork.secondOrderFiniteDiff`.
  * `\label{assumption:propensity_dynkin}` (lines 206–220):
    `ReactionNetwork.SatisfiesPropensityDynkinAt`, `ReactionNetwork.SatisfiesPropensityDynkinOn`.
  * Lines 222–225 and `\label{assumption:polynomial_growth}` (lines 238–241): `HasPolyGrowth`.
  * `\label{assumption:propensity_regularity}` (lines 227–236):
    `ReactionNetwork.SatisfiesPropensityRegularityLiteral`,
    `ReactionNetwork.SatisfiesPropensityRegularityOn`.
  * `\label{eq:thm}` (lines 250–257) and `\label{eq:first_order_bpa}` (lines 298–303):
    `ReactionNetwork.secondOrderPathFunctional`, `ReactionNetwork.firstOrderPathFunctional`.

## Source notes

* `\label{assumption:propensity_dynkin}` and `\label{assumption:propensity_regularity}` in
  `main.tex:206-236`: Assumption 2.1 is stated only at the single parameter $\theta$, and
  Assumption 2.2 imposes polynomial growth on $\partial_{i,j}^2 \lambda_k$ and
  $\partial_{i,i,j}^3 \lambda_k, \partial_{i,j,j}^3 \lambda_k$ while omitting polynomial growth of
  the first-order partial derivatives $\partial_i \lambda_k, \partial_j \lambda_k$ that appear in
  `\label{eq:thm}`. Both literal predicates (`SatisfiesPropensityDynkinAt`,
  `SatisfiesPropensityRegularityLiteral`) and the sharp neighborhood predicates
  (`SatisfiesPropensityDynkinOn`, `SatisfiesPropensityRegularityOn`) are defined here; see
  `SensitivityCounterexamples.lean` and `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval NNReal Topology

namespace Papers.arxiv_2410_11471

/-! ### 1. Species Counts, Stoichiometric Displacements, and Coordinate Partials -/

section StateAndDerivatives

/-- Total molecular population $\lvert x \rvert = \sum_{c=1}^N x_c$ of a state
$x \in \mathbb{N}^N$. -/
def stateNorm {N : ℕ} (x : Fin N → ℕ) : ℕ :=
  ∑ c : Fin N, x c

theorem stateNorm_def {N : ℕ} (x : Fin N → ℕ) :
    stateNorm x = ∑ c : Fin N, x c := by rfl

@[simp, grind =]
theorem stateNorm_apply {N : ℕ} (x : Fin N → ℕ) :
    stateNorm x = ∑ c : Fin N, x c := by rfl

theorem stateNorm_zero (N : ℕ) :
    stateNorm (0 : Fin N → ℕ) = 0 := by
  simp [stateNorm]

/-- Stoichiometric admissibility $(x + \zeta) \succcurlyeq 0$ at state $x \in \mathbb{N}^N$ for a
displacement vector $\zeta \in \mathbb{Z}^N$. -/
def IsAdmissibleStep {N : ℕ} (ζ : Fin N → ℤ) (x : Fin N → ℕ) : Prop :=
  ∀ c : Fin N, 0 ≤ (x c : ℤ) + ζ c

theorem isAdmissibleStep_def {N : ℕ} (ζ : Fin N → ℤ) (x : Fin N → ℕ) :
    IsAdmissibleStep ζ x ↔ ∀ c : Fin N, 0 ≤ (x c : ℤ) + ζ c := by rfl

@[simp, grind =]
theorem isAdmissibleStep_iff {N : ℕ} (ζ : Fin N → ℤ) (x : Fin N → ℕ) :
    IsAdmissibleStep ζ x ↔ ∀ c : Fin N, 0 ≤ (x c : ℤ) + ζ c := by rfl

instance instDecidableIsAdmissibleStep {N : ℕ} (ζ : Fin N → ℤ) (x : Fin N → ℕ) :
    Decidable (IsAdmissibleStep ζ x) := by
  rw [isAdmissibleStep_iff]
  infer_instance

/-- Post-reaction state $x + \zeta \in \mathbb{N}^N$ when $(x + \zeta) \succcurlyeq 0$, leaving $x$
unchanged when $\zeta$ is stoichiometrically inadmissible at $x$. -/
def displaceState {N : ℕ} (ζ : Fin N → ℤ) (x : Fin N → ℕ) : Fin N → ℕ :=
  if ∀ c : Fin N, 0 ≤ (x c : ℤ) + ζ c then fun c ↦ ((x c : ℤ) + ζ c).toNat else x

theorem displaceState_def {N : ℕ} (ζ : Fin N → ℤ) (x : Fin N → ℕ) :
    displaceState ζ x =
      if ∀ c : Fin N, 0 ≤ (x c : ℤ) + ζ c then fun c ↦ ((x c : ℤ) + ζ c).toNat else x := by rfl

/-- When $(x + \zeta) \succcurlyeq 0$, `displaceState ζ x` equals $x + \zeta$ in $\mathbb{Z}^N$
componentwise with zero truncation. -/
theorem displaceState_apply_of_admissible {N : ℕ} {ζ : Fin N → ℤ} {x : Fin N → ℕ}
    (h : IsAdmissibleStep ζ x) (c : Fin N) :
    ((displaceState ζ x c : ℕ) : ℤ) = (x c : ℤ) + ζ c := by
  have hadm : ∀ i : Fin N, 0 ≤ (x i : ℤ) + ζ i := h
  rw [displaceState, ite_eq_left_iff.mpr fun h' ↦ absurd hadm h']
  exact Int.toNat_of_nonneg (hadm c)

/-- When $(x + \zeta) \not\succcurlyeq 0$, `displaceState ζ x` returns $x$. -/
theorem displaceState_of_not_admissible {N : ℕ} {ζ : Fin N → ℤ} {x : Fin N → ℕ}
    (h : ¬ IsAdmissibleStep ζ x) :
    displaceState ζ x = x := by
  rw [isAdmissibleStep_iff] at h
  simp [displaceState, h]

/-- Net population change of `displaceState` under stoichiometric admissibility. -/
theorem stateNorm_displaceState_of_admissible {N : ℕ} {ζ : Fin N → ℤ} {x : Fin N → ℕ}
    (h : IsAdmissibleStep ζ x) :
    (stateNorm (displaceState ζ x) : ℤ) = (stateNorm x : ℤ) + ∑ c : Fin N, ζ c := by
  simp only [stateNorm, Nat.cast_sum, displaceState_apply_of_admissible h, Finset.sum_add_distrib]

/-- Upper bound on `stateNorm (displaceState ζ x)` valid unconditionally for every $x$ and
$\zeta$. -/
theorem stateNorm_displaceState_le {N : ℕ} (ζ : Fin N → ℤ) (x : Fin N → ℕ) :
    stateNorm (displaceState ζ x) ≤ stateNorm x + ∑ c : Fin N, (ζ c).natAbs := by
  by_cases h : IsAdmissibleStep ζ x
  · zify
    rw [stateNorm_displaceState_of_admissible h]
    gcongr with c
    exact le_abs_self (ζ c)
  · rw [displaceState_of_not_admissible h]
    exact Nat.le_add_right _ _

/-- Discrete reaction difference operator $\Delta_\zeta f(x) = f(x + \zeta) - f(x)$. -/
def stateDiff {N : ℕ} (ζ : Fin N → ℤ) (f : (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) : ℝ :=
  f (displaceState ζ x) - f x

theorem stateDiff_def {N : ℕ} (ζ : Fin N → ℤ) (f : (Fin N → ℕ) → ℝ) :
    stateDiff ζ f = fun x ↦ f (displaceState ζ x) - f x := by rfl

@[simp, grind =]
theorem stateDiff_apply {N : ℕ} (ζ : Fin N → ℤ) (f : (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) :
    stateDiff ζ f x = f (displaceState ζ x) - f x := by rfl

/-- Set $P = \{k : \sum_{c=1}^N \zeta_{k,c} > 0\}$ of reactions with strictly positive net effect
on the total molecular population. -/
def positiveDriftSet {N M : ℕ} (ζ : Fin M → Fin N → ℤ) : Finset (Fin M) :=
  Finset.univ.filter fun k ↦ 0 < ∑ c : Fin N, ζ k c

theorem positiveDriftSet_def {N M : ℕ} (ζ : Fin M → Fin N → ℤ) :
    positiveDriftSet ζ = Finset.univ.filter fun k ↦ 0 < ∑ c : Fin N, ζ k c := by rfl

@[simp, grind =]
theorem mem_positiveDriftSet_iff {N M : ℕ} {ζ : Fin M → Fin N → ℤ} {k : Fin M} :
    k ∈ positiveDriftSet ζ ↔ 0 < ∑ c : Fin N, ζ k c := by
  simp [positiveDriftSet]

/-- First-order coordinate partial derivative $\frac{\partial g}{\partial \theta_i}(\theta)$ on
$\mathbb{R}^d$. -/
def partialDeriv {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) : ℝ :=
  deriv (fun s : ℝ ↦ g (θ + s • Pi.single i (1 : ℝ))) 0

theorem partialDeriv_def {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℝ) :
    partialDeriv i g = fun θ ↦ deriv (fun s : ℝ ↦ g (θ + s • Pi.single i (1 : ℝ))) 0 := by rfl

@[simp, grind =]
theorem partialDeriv_apply {d : ℕ} (i : Fin d) (g : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    partialDeriv i g θ = deriv (fun s : ℝ ↦ g (θ + s • Pi.single i (1 : ℝ))) 0 := by rfl

/-- Second-order coordinate partial derivative
$\frac{\partial^2 g}{\partial \theta_i \partial \theta_j}(\theta) =
\partial_i (\partial_j g)(\theta)$, handling both $i \ne j$ and $i = j$ uniformly. -/
def partialDeriv2 {d : ℕ} (i j : Fin d) (g : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) : ℝ :=
  partialDeriv i (partialDeriv j g) θ

theorem partialDeriv2_def {d : ℕ} (i j : Fin d) (g : (Fin d → ℝ) → ℝ) :
    partialDeriv2 i j g = partialDeriv i (partialDeriv j g) := by rfl

@[simp, grind =]
theorem partialDeriv2_apply {d : ℕ} (i j : Fin d) (g : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    partialDeriv2 i j g θ = partialDeriv i (partialDeriv j g) θ := by rfl

/-- Third-order coordinate partial derivative
$\frac{\partial^3 g}{\partial \theta_{i_1} \partial \theta_{i_2} \partial \theta_{i_3}}(\theta)$. -/
def partialDeriv3 {d : ℕ} (i₁ i₂ i₃ : Fin d) (g : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) : ℝ :=
  partialDeriv i₁ (partialDeriv2 i₂ i₃ g) θ

theorem partialDeriv3_def {d : ℕ} (i₁ i₂ i₃ : Fin d) (g : (Fin d → ℝ) → ℝ) :
    partialDeriv3 i₁ i₂ i₃ g = partialDeriv i₁ (partialDeriv2 i₂ i₃ g) := by rfl

@[simp, grind =]
theorem partialDeriv3_apply {d : ℕ} (i₁ i₂ i₃ : Fin d) (g : (Fin d → ℝ) → ℝ) (θ : Fin d → ℝ) :
    partialDeriv3 i₁ i₂ i₃ g θ = partialDeriv i₁ (partialDeriv2 i₂ i₃ g) θ := by rfl

/-- Axis-aligned open parameter box $(\theta - \varepsilon, \theta + \varepsilon) \subseteq
\mathbb{R}^d$. -/
def paramBox {d : ℕ} (θ : Fin d → ℝ) (ε : ℝ) : Set (Fin d → ℝ) :=
  {ξ | ∀ m : Fin d, |ξ m - θ m| < ε}

theorem paramBox_def {d : ℕ} (θ : Fin d → ℝ) (ε : ℝ) :
    paramBox θ ε = {ξ | ∀ m : Fin d, |ξ m - θ m| < ε} := by rfl

@[simp, grind =]
theorem mem_paramBox_iff {d : ℕ} {θ ξ : Fin d → ℝ} {ε : ℝ} :
    ξ ∈ paramBox θ ε ↔ ∀ m : Fin d, |ξ m - θ m| < ε := by rfl

theorem self_mem_paramBox {d : ℕ} (θ : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    θ ∈ paramBox θ ε := fun m ↦ by simp [hε]

theorem isOpen_paramBox {d : ℕ} (θ : Fin d → ℝ) (ε : ℝ) :
    IsOpen (paramBox θ ε) := by
  have heq : paramBox θ ε = ⋂ m : Fin d, {ξ : Fin d → ℝ | |ξ m - θ m| < ε} := by
    ext ξ; simp [paramBox]
  rw [heq]
  exact isOpen_iInter_of_finite fun m ↦
    isOpen_lt ((continuous_apply m).sub continuous_const).abs continuous_const

end StateAndDerivatives

/-! ### 2. Stochastic Reaction Networks, CTMC Law, and Parameter Sensitivities -/

/-- A parameterized stochastic reaction network with $N$ molecular species, $M$ chemical reactions,
and $d$ real parameters, given by stoichiometric vectors $\zeta_k \in \mathbb{Z}^N$ and propensity
functions $\lambda_k : \mathbb{N}^N \times \mathbb{R}^d \to \mathbb{R}$. -/
@[ext]
structure ReactionNetwork (N M d : ℕ) where
  /-- Stoichiometric displacement vector $\zeta_k \in \mathbb{Z}^N$ of reaction $k$. -/
  stoich : Fin M → Fin N → ℤ
  /-- Parameterized propensity function $\lambda_k(x, \theta)$ of reaction $k$. -/
  propensity : Fin M → (Fin N → ℕ) → (Fin d → ℝ) → ℝ

namespace ReactionNetwork

variable {N M d : ℕ}

/-- Channel jump map $x \mapsto x + \zeta_k$ of a `ReactionNetwork`. -/
def srnJumpMap (net : ReactionNetwork N M d) (k : Fin M) (x : Fin N → ℕ) : Fin N → ℕ :=
  displaceState (net.stoich k) x

theorem srnJumpMap_def (net : ReactionNetwork N M d) :
    net.srnJumpMap = fun k x ↦ displaceState (net.stoich k) x := by rfl

@[simp, grind =]
theorem srnJumpMap_apply (net : ReactionNetwork N M d) (k : Fin M) (x : Fin N → ℕ) :
    net.srnJumpMap k x = displaceState (net.stoich k) x := by rfl

/-- Channel rate function $(k, x) \mapsto \lambda_k(x, \theta)$ at fixed parameter $\theta$. -/
def srnRate (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (k : Fin M) (x : Fin N → ℕ) : ℝ :=
  net.propensity k x θ

theorem srnRate_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) :
    net.srnRate θ = fun k x ↦ net.propensity k x θ := by rfl

@[simp, grind =]
theorem srnRate_apply (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (k : Fin M) (x : Fin N → ℕ) :
    net.srnRate θ k x = net.propensity k x θ := by rfl

/-- Sum of propensities $\lambda_0(x, \theta) = \sum_{k=1}^M \lambda_k(x, \theta)$. -/
def totalPropensity (net : ReactionNetwork N M d) (x : Fin N → ℕ) (θ : Fin d → ℝ) : ℝ :=
  ProbabilityTheory.totalJumpRate (net.srnRate θ) x

theorem totalPropensity_def (net : ReactionNetwork N M d) (x : Fin N → ℕ) (θ : Fin d → ℝ) :
    net.totalPropensity x θ = ProbabilityTheory.totalJumpRate (net.srnRate θ) x := by rfl

@[simp, grind =]
theorem totalPropensity_apply (net : ReactionNetwork N M d) (x : Fin N → ℕ) (θ : Fin d → ℝ) :
    net.totalPropensity x θ = ∑ k : Fin M, net.propensity k x θ := by rfl

/-- Discrete CTMC generator
$(\mathbb{A}_\theta f)(x) = \sum_{k=1}^M \lambda_k(x, \theta)\,\Delta_{\zeta_k} f(x)$. -/
def srnGenerator (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) : ℝ :=
  ProbabilityTheory.jumpOp net.srnJumpMap (net.srnRate θ) f x

theorem srnGenerator_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (f : (Fin N → ℕ) → ℝ) :
    net.srnGenerator θ f = ProbabilityTheory.jumpOp net.srnJumpMap (net.srnRate θ) f := by rfl

@[simp, grind =]
theorem srnGenerator_apply (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (x : Fin N → ℕ) :
    net.srnGenerator θ f x =
      ∑ k : Fin M, net.propensity k x θ * stateDiff (net.stoich k) f x := by
  simp [srnGenerator, ProbabilityTheory.jumpOp_apply]

/-- Canonical pure-jump CTMC path law `jumpChainLaw` of `net` at parameter $\theta$ and initial
state $x_0 \in \mathbb{N}^N$. -/
def srnLaw (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x₀ : Fin N → ℕ) :
    Measure (ℕ → (Fin N → ℕ) × ℝ≥0∞) :=
  ProbabilityTheory.jumpChainLaw net.srnJumpMap (net.srnRate θ) x₀

theorem srnLaw_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x₀ : Fin N → ℕ) :
    net.srnLaw θ x₀ = ProbabilityTheory.jumpChainLaw net.srnJumpMap (net.srnRate θ) x₀ := by rfl

instance instIsProbabilityMeasureSrnLaw (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (x₀ : Fin N → ℕ) : IsProbabilityMeasure (net.srnLaw θ x₀) := by
  rw [srnLaw_def]
  infer_instance

/-- Expected output $\Psi_\theta(x, f, t) = \mathbb{E}_x[f(X_\theta(t))]$ at time $t \in
\mathbb{R}_+$. -/
def expectedOutput (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x : Fin N → ℕ)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ ω, f (ProbabilityTheory.jumpProcess ω t) ∂net.srnLaw θ x

theorem expectedOutput_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x : Fin N → ℕ)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.expectedOutput θ x f t =
      ∫ ω, f (ProbabilityTheory.jumpProcess ω t) ∂net.srnLaw θ x := by rfl

/-- First-order parameter sensitivity
$S_\theta^{(i)}(x, f, t) = \frac{\partial \Psi_\theta}{\partial \theta_i}(x, f, t)$. -/
def firstOrderSensitivity (net : ReactionNetwork N M d) (i : Fin d) (θ : Fin d → ℝ)
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) : ℝ :=
  partialDeriv i (fun ξ ↦ net.expectedOutput ξ x f t) θ

theorem firstOrderSensitivity_def (net : ReactionNetwork N M d) (i : Fin d) (θ : Fin d → ℝ)
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.firstOrderSensitivity i θ x f t =
      partialDeriv i (fun ξ ↦ net.expectedOutput ξ x f t) θ := by rfl

/-- Second-order parameter sensitivity
$S_\theta^{(i,j)}(x, f, t) =
\frac{\partial^2 \Psi_\theta}{\partial \theta_i \partial \theta_j}(x, f, t)$. -/
def secondOrderSensitivity (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) : ℝ :=
  partialDeriv2 i j (fun ξ ↦ net.expectedOutput ξ x f t) θ

theorem secondOrderSensitivity_def (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.secondOrderSensitivity i j θ x f t =
      partialDeriv2 i j (fun ξ ↦ net.expectedOutput ξ x f t) θ := by rfl

theorem secondOrderSensitivity_eq_partialDeriv_first (net : ReactionNetwork N M d) (i j : Fin d)
    (θ : Fin d → ℝ) (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.secondOrderSensitivity i j θ x f t =
      partialDeriv i (fun ξ ↦ net.firstOrderSensitivity j ξ x f t) θ := by rfl

/-- Matrix $[\Delta S_\theta(x, f, t)]_{i,k} = \Delta_{\zeta_k} S_\theta^{(i)}(x, f, t)$ from
Section 4.1.1 of the source paper. -/
def deltaSensitivityMatrix (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x : Fin N → ℕ)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) : Matrix (Fin d) (Fin M) ℝ :=
  Matrix.of fun i k ↦ stateDiff (net.stoich k) (fun y ↦ net.firstOrderSensitivity i θ y f t) x

theorem deltaSensitivityMatrix_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x : Fin N → ℕ)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) :
    net.deltaSensitivityMatrix θ x f t = Matrix.of fun i k ↦
      stateDiff (net.stoich k) (fun y ↦ net.firstOrderSensitivity i θ y f t) x := by rfl

@[simp, grind =]
theorem deltaSensitivityMatrix_apply (net : ReactionNetwork N M d) (θ : Fin d → ℝ) (x : Fin N → ℕ)
    (f : (Fin N → ℕ) → ℝ) (t : ℝ≥0) (i : Fin d) (k : Fin M) :
    net.deltaSensitivityMatrix θ x f t i k =
      stateDiff (net.stoich k) (fun y ↦ net.firstOrderSensitivity i θ y f t) x := by rfl

/-- Parameter Jacobian $[J_\theta \lambda(x, \theta)]_{k, j} =
\frac{\partial \lambda_k}{\partial \theta_j}(x, \theta)$ of the propensities at $(x, \theta)$. -/
def propensityJacobian (net : ReactionNetwork N M d) (x : Fin N → ℕ) (θ : Fin d → ℝ) :
    Matrix (Fin M) (Fin d) ℝ :=
  Matrix.of fun k j ↦ partialDeriv j (net.propensity k x) θ

theorem propensityJacobian_def (net : ReactionNetwork N M d) (x : Fin N → ℕ) (θ : Fin d → ℝ) :
    net.propensityJacobian x θ = Matrix.of fun k j ↦ partialDeriv j (net.propensity k x) θ := by rfl

@[simp, grind =]
theorem propensityJacobian_apply (net : ReactionNetwork N M d) (x : Fin N → ℕ) (θ : Fin d → ℝ)
    (k : Fin M) (j : Fin d) :
    net.propensityJacobian x θ k j = partialDeriv j (net.propensity k x) θ := by rfl

end ReactionNetwork

/-- Four-point parameter perturbation stencil
$\hat{\theta}^\varepsilon = (\theta + \varepsilon(e_i + e_j), \theta + \varepsilon e_i,
\theta + \varepsilon e_j, \theta)$ used in finite-difference estimation and the Appendix four-way
split coupling. -/
def fdParamStencil {d : ℕ} (θ : Fin d → ℝ) (i j : Fin d) (ε : ℝ) : Fin 4 → (Fin d → ℝ)
  | 0 => θ + ε • (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  | 1 => θ + ε • Pi.single i (1 : ℝ)
  | 2 => θ + ε • Pi.single j (1 : ℝ)
  | 3 => θ

@[simp, grind =]
theorem fdParamStencil_zero {d : ℕ} (θ : Fin d → ℝ) (i j : Fin d) (ε : ℝ) :
    fdParamStencil θ i j ε 0 = θ + ε • (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) := by rfl

@[simp, grind =]
theorem fdParamStencil_one {d : ℕ} (θ : Fin d → ℝ) (i j : Fin d) (ε : ℝ) :
    fdParamStencil θ i j ε 1 = θ + ε • Pi.single i (1 : ℝ) := by rfl

@[simp, grind =]
theorem fdParamStencil_two {d : ℕ} (θ : Fin d → ℝ) (i j : Fin d) (ε : ℝ) :
    fdParamStencil θ i j ε 2 = θ + ε • Pi.single j (1 : ℝ) := by rfl

@[simp, grind =]
theorem fdParamStencil_three {d : ℕ} (θ : Fin d → ℝ) (i j : Fin d) (ε : ℝ) :
    fdParamStencil θ i j ε 3 = θ := by rfl

namespace ReactionNetwork

variable {N M d : ℕ}

/-- Forward second-order finite-difference approximation
$\varepsilon^{-2}\bigl(\Psi_{\theta_1^\varepsilon}(x,f,T) - \Psi_{\theta_2^\varepsilon}(x,f,T) -
\Psi_{\theta_3^\varepsilon}(x,f,T) + \Psi_{\theta_4^\varepsilon}(x,f,T)\bigr)$. -/
def secondOrderFiniteDiff (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (ε : ℝ) : ℝ :=
  (net.expectedOutput (fdParamStencil θ i j ε 0) x f T -
    net.expectedOutput (fdParamStencil θ i j ε 1) x f T -
    net.expectedOutput (fdParamStencil θ i j ε 2) x f T +
    net.expectedOutput (fdParamStencil θ i j ε 3) x f T) / ε ^ 2

theorem secondOrderFiniteDiff_def (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (x : Fin N → ℕ) (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (ε : ℝ) :
    net.secondOrderFiniteDiff i j θ x f T ε =
      (net.expectedOutput (fdParamStencil θ i j ε 0) x f T -
        net.expectedOutput (fdParamStencil θ i j ε 1) x f T -
        net.expectedOutput (fdParamStencil θ i j ε 2) x f T +
        net.expectedOutput (fdParamStencil θ i j ε 3) x f T) / ε ^ 2 := by rfl

end ReactionNetwork

/-! ### 3. Polynomial Growth, Regularity Assumptions, and BPA Trajectory Integrals -/

/-- Polynomial growth on $\mathbb{N}^N$: there exist $C \ge 0$ and $r \ge 0$ such that
$\lvert f(x) \rvert \le C (1 + \lvert x \rvert^r)$ for every $x \in \mathbb{N}^N$. -/
def HasPolyGrowth {N : ℕ} (f : (Fin N → ℕ) → ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, |f x| ≤ C * (1 + (stateNorm x : ℝ) ^ r)

theorem hasPolyGrowth_def {N : ℕ} (f : (Fin N → ℕ) → ℝ) :
    HasPolyGrowth f ↔
      ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, |f x| ≤ C * (1 + (stateNorm x : ℝ) ^ r) :=
  by rfl

@[simp, grind =]
theorem hasPolyGrowth_iff {N : ℕ} (f : (Fin N → ℕ) → ℝ) :
    HasPolyGrowth f ↔
      ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, |f x| ≤ C * (1 + (stateNorm x : ℝ) ^ r) :=
  by rfl

private lemma one_add_rpow_le_one_add_pow {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    1 + u ^ r ≤ 2 * (1 + u) ^ ⌈r⌉₊ := by
  have h1 : 1 ≤ (1 + u) ^ ⌈r⌉₊ := one_le_pow₀ (by linarith)
  rcases le_or_gt u 1 with hu1 | hu1
  · rcases eq_or_lt_of_le hu with rfl | hupos
    · rcases eq_or_lt_of_le hr with rfl | hrpos
      · simp; linarith
      · rw [Real.zero_rpow hrpos.ne']; linarith
    · have hrpow : u ^ r ≤ 1 := Real.rpow_le_one hu hu1 hr
      linarith
  · have hceil : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
    have hrpow : u ^ r ≤ u ^ (⌈r⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1.le hceil
    rw [Real.rpow_natCast] at hrpow
    have hpow : u ^ ⌈r⌉₊ ≤ (1 + u) ^ ⌈r⌉₊ := pow_le_pow_left₀ hu (by linarith) ⌈r⌉₊
    linarith

/-- Equivalence between `HasPolyGrowth` and integer-exponent bounds $C (1 + \lvert x \rvert)^m$. -/
theorem hasPolyGrowth_iff_nat_pow {N : ℕ} (f : (Fin N → ℕ) → ℝ) :
    HasPolyGrowth f ↔
      ∃ C ≥ (0 : ℝ), ∃ m : ℕ, ∀ x : Fin N → ℕ, |f x| ≤ C * (1 + (stateNorm x : ℝ)) ^ m := by
  constructor
  · rintro ⟨C, hC, r, hr, hbound⟩
    refine ⟨2 * C, by positivity, ⌈r⌉₊, fun x ↦ (hbound x).trans ?_⟩
    have hle := one_add_rpow_le_one_add_pow (Nat.cast_nonneg (stateNorm x)) hr
    nlinarith
  · rintro ⟨C, hC, m, hbound⟩
    refine ⟨C * (2 : ℝ) ^ m, by positivity, m, Nat.cast_nonneg m, fun x ↦ (hbound x).trans ?_⟩
    have hu : 0 ≤ (stateNorm x : ℝ) := Nat.cast_nonneg _
    rw [Real.rpow_natCast]
    rcases le_or_gt (stateNorm x : ℝ) 1 with h1 | h1
    · have hp1 : (1 + (stateNorm x : ℝ)) ^ m ≤ (2 : ℝ) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
      have hp2 : 1 ≤ 1 + (stateNorm x : ℝ) ^ m := by linarith [pow_nonneg hu m]
      calc C * (1 + (stateNorm x : ℝ)) ^ m
          ≤ C * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hp1 hC
        _ = C * (2 : ℝ) ^ m * 1 := (mul_one _).symm
        _ ≤ C * (2 : ℝ) ^ m * (1 + (stateNorm x : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hp2 (by positivity)
    · have hp1 : (1 + (stateNorm x : ℝ)) ^ m ≤ (2 * (stateNorm x : ℝ)) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith) m
      rw [mul_pow] at hp1
      have hp2 : (stateNorm x : ℝ) ^ m ≤ 1 + (stateNorm x : ℝ) ^ m := by linarith
      calc C * (1 + (stateNorm x : ℝ)) ^ m
          ≤ C * ((2 : ℝ) ^ m * (stateNorm x : ℝ) ^ m) := mul_le_mul_of_nonneg_left hp1 hC
        _ = C * (2 : ℝ) ^ m * (stateNorm x : ℝ) ^ m := (mul_assoc _ _ _).symm
        _ ≤ C * (2 : ℝ) ^ m * (1 + (stateNorm x : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hp2 (by positivity)

namespace ReactionNetwork

variable {N M d : ℕ}

/-- Literal Assumption 3.1 evaluated at a single parameter
$\theta \in \mathbb{R}^d$. -/
def SatisfiesPropensityDynkinAt (net : ReactionNetwork N M d) (θ : Fin d → ℝ) : Prop :=
  (∀ k : Fin M, ∀ x : Fin N → ℕ, 0 < net.propensity k x θ → IsAdmissibleStep (net.stoich k) x) ∧
  (∃ C > (0 : ℝ), ∀ x : Fin N → ℕ,
    (∑ k ∈ positiveDriftSet net.stoich, net.propensity k x θ) ≤ C * (1 + (stateNorm x : ℝ)))

theorem satisfiesPropensityDynkinAt_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ) :
    net.SatisfiesPropensityDynkinAt θ ↔
      (∀ k x, 0 < net.propensity k x θ → IsAdmissibleStep (net.stoich k) x) ∧
      (∃ C > (0 : ℝ), ∀ x,
        (∑ k ∈ positiveDriftSet net.stoich, net.propensity k x θ) ≤
          C * (1 + (stateNorm x : ℝ))) := by rfl

/-- Literal Assumption 3.2 at $\theta \in \mathbb{R}^d$
for $(i, j) \in [\![1, d]\!]^2$. -/
def SatisfiesPropensityRegularityLiteral (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) : Prop :=
  (∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiff ℝ 3 (net.propensity k x)) ∧
  (∀ k : Fin M, HasPolyGrowth (fun x ↦ partialDeriv2 i j (net.propensity k x) θ)) ∧
  (∀ k : Fin M, ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
    ∀ x : Fin N → ℕ, ∀ ξ ∈ paramBox θ ε,
      max |partialDeriv3 i i j (net.propensity k x) ξ|
        |partialDeriv3 i j j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))

theorem satisfiesPropensityRegularityLiteral_def (net : ReactionNetwork N M d) (θ : Fin d → ℝ)
    (i j : Fin d) :
    net.SatisfiesPropensityRegularityLiteral θ i j ↔
      (∀ k x, ContDiff ℝ 3 (net.propensity k x)) ∧
      (∀ k, HasPolyGrowth (fun x ↦ partialDeriv2 i j (net.propensity k x) θ)) ∧
      (∀ k, ∃ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ),
        ∀ x, ∀ ξ ∈ paramBox θ ε,
          max |partialDeriv3 i i j (net.propensity k x) ξ|
            |partialDeriv3 i j j (net.propensity k x) ξ| ≤
              C * (1 + (stateNorm x : ℝ) ^ r)) := by rfl

/-- Repaired neighborhood form of Assumption 3.1 on a parameter region $U \subseteq \mathbb{R}^d$:
nonnegativity, stoichiometric admissibility, and uniform linear growth of positive-effect
propensities across $\xi \in U$. -/
def SatisfiesPropensityDynkinOn (net : ReactionNetwork N M d) (U : Set (Fin d → ℝ)) : Prop :=
  (∀ k : Fin M, ∀ x : Fin N → ℕ, ∀ ξ ∈ U, 0 ≤ net.propensity k x ξ) ∧
  (∀ k : Fin M, ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
    0 < net.propensity k x ξ → IsAdmissibleStep (net.stoich k) x) ∧
  (∃ C > (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
    (∑ k ∈ positiveDriftSet net.stoich, net.propensity k x ξ) ≤ C * (1 + (stateNorm x : ℝ)))

theorem satisfiesPropensityDynkinOn_def (net : ReactionNetwork N M d) (U : Set (Fin d → ℝ)) :
    net.SatisfiesPropensityDynkinOn U ↔
      (∀ k x, ∀ ξ ∈ U, 0 ≤ net.propensity k x ξ) ∧
      (∀ k x, ∀ ξ ∈ U, 0 < net.propensity k x ξ → IsAdmissibleStep (net.stoich k) x) ∧
      (∃ C > (0 : ℝ), ∀ x, ∀ ξ ∈ U,
        (∑ k ∈ positiveDriftSet net.stoich, net.propensity k x ξ) ≤
          C * (1 + (stateNorm x : ℝ))) := by rfl

/-- Under `SatisfiesPropensityDynkinOn net U` on an open set $U$, any reaction $k$ that is
stoichiometrically inadmissible at $x$ vanishes identically on $U$, and hence all its parameter
derivatives at $\theta \in U$ vanish. -/
theorem propensity_eq_zero_of_not_admissible {net : ReactionNetwork N M d} {U : Set (Fin d → ℝ)}
    (hdyn : net.SatisfiesPropensityDynkinOn U) {k : Fin M} {x : Fin N → ℕ}
    (hinadm : ¬ IsAdmissibleStep (net.stoich k) x) {ξ : Fin d → ℝ} (hξ : ξ ∈ U) :
    net.propensity k x ξ = 0 := by
  have hnn := hdyn.1 k x ξ hξ
  by_contra hne
  exact hinadm (hdyn.2.1 k x ξ hξ (lt_of_le_of_ne hnn (Ne.symm hne)))

/-- Repaired neighborhood regularity condition for $(i, j) \in [\![1, d]\!]^2$ on an open set
$U \subseteq \mathbb{R}^d$: $C^3$ smoothness on $U$ together with uniform polynomial growth in $x$
across $\xi \in U$ of $\partial_i \lambda_k$, $\partial_j \lambda_k$, and
$\partial_{i,j}^2 \lambda_k$. -/
def SatisfiesPropensityRegularityOn (net : ReactionNetwork N M d) (U : Set (Fin d → ℝ))
    (i j : Fin d) : Prop :=
  (∀ k : Fin M, ∀ x : Fin N → ℕ, ContDiffOn ℝ 3 (net.propensity k x) U) ∧
  (∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
    |partialDeriv i (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r)) ∧
  (∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
    |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r)) ∧
  (∀ k : Fin M, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x : Fin N → ℕ, ∀ ξ ∈ U,
    |partialDeriv2 i j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r))

theorem satisfiesPropensityRegularityOn_def (net : ReactionNetwork N M d) (U : Set (Fin d → ℝ))
    (i j : Fin d) :
    net.SatisfiesPropensityRegularityOn U i j ↔
      (∀ k x, ContDiffOn ℝ 3 (net.propensity k x) U) ∧
      (∀ k, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x, ∀ ξ ∈ U,
        |partialDeriv i (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r)) ∧
      (∀ k, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x, ∀ ξ ∈ U,
        |partialDeriv j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r)) ∧
      (∀ k, ∃ C ≥ (0 : ℝ), ∃ r ≥ (0 : ℝ), ∀ x, ∀ ξ ∈ U,
        |partialDeriv2 i j (net.propensity k x) ξ| ≤ C * (1 + (stateNorm x : ℝ) ^ r)) :=
  by rfl

/-- First-order BPA trajectory functional $s_\theta^{(j)}(f, T)$ from `\label{eq:first_order_bpa}`:
$\sum_{k=1}^M \int_0^T \frac{\partial \lambda_k}{\partial \theta_j}(X_\theta(u), \theta)\,
\Delta_{\zeta_k} \Psi_\theta(X_\theta(u), f, T - u)\,du$. -/
def firstOrderPathFunctional (net : ReactionNetwork N M d) (j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) : ℝ :=
  ∑ k : Fin M, ∫ u in (0 : ℝ)..(T : ℝ),
    partialDeriv j (net.propensity k (ProbabilityTheory.jumpProcess ω (Real.toNNReal u))) θ *
      stateDiff (net.stoich k)
        (fun y ↦ net.expectedOutput θ y f (Real.toNNReal ((T : ℝ) - u)))
        (ProbabilityTheory.jumpProcess ω (Real.toNNReal u))

theorem firstOrderPathFunctional_def (net : ReactionNetwork N M d) (j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) :
    net.firstOrderPathFunctional j θ f T ω =
      ∑ k : Fin M, ∫ u in (0 : ℝ)..(T : ℝ),
        partialDeriv j (net.propensity k (ProbabilityTheory.jumpProcess ω (Real.toNNReal u))) θ *
          stateDiff (net.stoich k)
            (fun y ↦ net.expectedOutput θ y f (Real.toNNReal ((T : ℝ) - u)))
            (ProbabilityTheory.jumpProcess ω (Real.toNNReal u)) := by rfl

/-- Second-order BPA trajectory functional $s_\theta^{(i,j)}(f, T)$ from `\label{eq:thm}`:
three-term trajectory integral combining
$\partial_{i,j}^2 \lambda_k \, \Delta_{\zeta_k} \Psi_\theta$,
$\partial_i \lambda_k \, \Delta_{\zeta_k} S_\theta^{(j)}$, and
$\partial_j \lambda_k \, \Delta_{\zeta_k} S_\theta^{(i)}$. -/
def secondOrderPathFunctional (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) : ℝ :=
  ∑ k : Fin M, (
    (∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv2 i j (net.propensity k (ProbabilityTheory.jumpProcess ω (Real.toNNReal s))) θ *
        stateDiff (net.stoich k)
          (fun y ↦ net.expectedOutput θ y f (Real.toNNReal ((T : ℝ) - s)))
          (ProbabilityTheory.jumpProcess ω (Real.toNNReal s))) +
    (∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv i (net.propensity k (ProbabilityTheory.jumpProcess ω (Real.toNNReal s))) θ *
        stateDiff (net.stoich k)
          (fun y ↦ net.firstOrderSensitivity j θ y f (Real.toNNReal ((T : ℝ) - s)))
          (ProbabilityTheory.jumpProcess ω (Real.toNNReal s))) +
    (∫ s in (0 : ℝ)..(T : ℝ),
      partialDeriv j (net.propensity k (ProbabilityTheory.jumpProcess ω (Real.toNNReal s))) θ *
        stateDiff (net.stoich k)
          (fun y ↦ net.firstOrderSensitivity i θ y f (Real.toNNReal ((T : ℝ) - s)))
          (ProbabilityTheory.jumpProcess ω (Real.toNNReal s))))

theorem secondOrderPathFunctional_def (net : ReactionNetwork N M d) (i j : Fin d) (θ : Fin d → ℝ)
    (f : (Fin N → ℕ) → ℝ) (T : ℝ≥0) (ω : ℕ → (Fin N → ℕ) × ℝ≥0∞) :
    net.secondOrderPathFunctional i j θ f T ω =
      ∑ k : Fin M, (
        (∫ s in (0 : ℝ)..(T : ℝ),
          partialDeriv2 i j
            (net.propensity k (ProbabilityTheory.jumpProcess ω (Real.toNNReal s))) θ *
            stateDiff (net.stoich k)
              (fun y ↦ net.expectedOutput θ y f (Real.toNNReal ((T : ℝ) - s)))
              (ProbabilityTheory.jumpProcess ω (Real.toNNReal s))) +
        (∫ s in (0 : ℝ)..(T : ℝ),
          partialDeriv i
            (net.propensity k (ProbabilityTheory.jumpProcess ω (Real.toNNReal s))) θ *
            stateDiff (net.stoich k)
              (fun y ↦ net.firstOrderSensitivity j θ y f (Real.toNNReal ((T : ℝ) - s)))
              (ProbabilityTheory.jumpProcess ω (Real.toNNReal s))) +
        (∫ s in (0 : ℝ)..(T : ℝ),
          partialDeriv j
            (net.propensity k (ProbabilityTheory.jumpProcess ω (Real.toNNReal s))) θ *
            stateDiff (net.stoich k)
              (fun y ↦ net.firstOrderSensitivity i θ y f (Real.toNNReal ((T : ℝ) - s)))
              (ProbabilityTheory.jumpProcess ω (Real.toNNReal s)))) := by rfl

end ReactionNetwork

end Papers.arxiv_2410_11471
