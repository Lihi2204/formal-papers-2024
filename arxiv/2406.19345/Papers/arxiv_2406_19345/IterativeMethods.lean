module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oday Hazaimah, "A Third Order Dynamical System for Mixed Variational Inequalities",
arXiv:2406.19345 (v1), https://arxiv.org/abs/2406.19345. Original paper copyright (c) 2024 Oday
Hazaimah, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2406_19345.ResolventOperators

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Third-Order Resolvent Dynamical System and Inertial Iterative Schemes

Formalization of the third-order resolvent dynamical system and its finite-difference inertial
implicit and explicit proximal discretizations (`main.tex`,
`arXiv:2406.19345v1`, Section 3 intro and Section 3.1, lines 283–356):

1. **Third-order resolvent dynamical system and reductions**: `IsThirdOrderResolventODESolution`,
   `IsThirdOrderResolventIVPSolution`, reductions to the second-order resolvent system
   ($\alpha = 0, \gamma = 1$), the first-order resolvent system ($\alpha = \beta = 0$) with exact
   $\gamma^{-1}$ scaling and counterexample to $\gamma$ scaling, and the fixed-point equation
   ($\alpha = \beta = \gamma = 0$), together with coincidence of stationary equilibria and mixed
   variational inequality solutions.
2. **Finite-difference operators and algebraic numerator identities**: `centralThirdDiff`,
   `centralSecondDiff`, `backwardFirstDiff`, `forwardFirstDiff`, `implicitBackwardNumerator`,
   `implicitForwardNumerator`, and exact algebraic combination identities.
3. **Implicit and explicit inertial proximal schemes**: `IsImplicitResolventStep`,
`IsAlgorithm1FixedPointStep`,
   `IsAlgorithm1VariationalStep`, exact variational equivalences together with
   counterexamples separating `\label{discrete}`, and `\label{MVI-alg}`, exact
   algebraic characterization of the explicit scheme with a counterexample when
   $\varphi \ne 0$, and the forward-difference implicit scheme (`IsForwardImplicitResolventStep`,
   `IsAlgorithm2FixedPointStep`).

## Main declarations

- `Papers.arxiv_2406_19345.IsThirdOrderResolventODESolution`,
  `Papers.arxiv_2406_19345.isThirdOrderResolventODESolution_def`,
  `Papers.arxiv_2406_19345.isThirdOrderResolventODESolution_iff`,
  `Papers.arxiv_2406_19345.IsThirdOrderResolventIVPSolution`,
  `Papers.arxiv_2406_19345.isThirdOrderResolventIVPSolution_def`,
  `Papers.arxiv_2406_19345.isThirdOrderResolventIVPSolution_iff`,
  `Papers.arxiv_2406_19345.isThirdOrderResolventODESolution_zero_alpha_one_gamma_iff`,
  `Papers.arxiv_2406_19345.isThirdOrderResolventODESolution_zero_alpha_beta_iff`,
  `Papers.arxiv_2406_19345.isThirdOrderResolventODESolution_zero_alpha_beta_one_gamma_iff`,
  `Papers.arxiv_2406_19345.firstOrderReduction_scaling_counterexample`,
  `Papers.arxiv_2406_19345.isThirdOrderResolventODESolution_zero_all_iff`,
  `Papers.arxiv_2406_19345.const_isThirdOrderResolventODESolution_iff_eq_forwardBackwardMap`,
  `Papers.arxiv_2406_19345.const_isThirdOrderResolventODESolution_iff_isMVISolution`
- `Papers.arxiv_2406_19345.centralThirdDiff`, `Papers.arxiv_2406_19345.centralSecondDiff`,
  `Papers.arxiv_2406_19345.backwardFirstDiff`, `Papers.arxiv_2406_19345.forwardFirstDiff`,
  `Papers.arxiv_2406_19345.implicitBackwardNumerator`,
  `Papers.arxiv_2406_19345.implicitBackwardNumerator_eq_sum`,
  `Papers.arxiv_2406_19345.finiteDiff_backward_comb_eq`,
  `Papers.arxiv_2406_19345.implicitForwardNumerator`,
  `Papers.arxiv_2406_19345.implicitForwardNumerator_eq_sum`,
  `Papers.arxiv_2406_19345.finiteDiff_forward_comb_eq`
- `Papers.arxiv_2406_19345.IsImplicitResolventStep`,
  `Papers.arxiv_2406_19345.IsAlgorithm1FixedPointStep`,
  `Papers.arxiv_2406_19345.IsAlgorithm1VariationalStep`,
  `Papers.arxiv_2406_19345.isAlgorithm1VariationalStep_iff_eq_proximalMap`,
  `Papers.arxiv_2406_19345.isAlgorithm1FixedPointStep_iff_variational`,
  `Papers.arxiv_2406_19345.implicitResolvent_not_iff_algorithm1FixedPoint_counterexample`,
  `Papers.arxiv_2406_19345.algorithm1_fixedPoint_not_iff_variational_counterexample`,
  `Papers.arxiv_2406_19345.proximalMap_zero_eq`,
  `Papers.arxiv_2406_19345.explicitStepRHS`, `Papers.arxiv_2406_19345.paperExplicitStepRHS`,
  `Papers.arxiv_2406_19345.explicitDiscretization_iff_eq_explicitStepRHS`,
  `Papers.arxiv_2406_19345.explicitStepRHS_eq_paperExplicitStepRHS_of_zero`,
  `Papers.arxiv_2406_19345.explicitStepRHS_ne_paperExplicitStepRHS_counterexample`,
  `Papers.arxiv_2406_19345.IsForwardImplicitResolventStep`,
  `Papers.arxiv_2406_19345.IsAlgorithm2FixedPointStep`

## Source correspondence

Read against `main.tex` (`arXiv:2406.19345v1`, Section 3,
lines 283–356):

- `\label{third-ord DS}` (lines 284–296): `IsThirdOrderResolventODESolution`,
  `IsThirdOrderResolventIVPSolution`,
  `isThirdOrderResolventODESolution_zero_alpha_one_gamma_iff`,
  `isThirdOrderResolventODESolution_zero_alpha_beta_iff`,
  `isThirdOrderResolventODESolution_zero_alpha_beta_one_gamma_iff`,
  `firstOrderReduction_scaling_counterexample`,
  `isThirdOrderResolventODESolution_zero_all_iff`,
  `const_isThirdOrderResolventODESolution_iff_isMVISolution`.
- `\label{discrete}` (lines 302–306): `centralThirdDiff`, `centralSecondDiff`,
  `backwardFirstDiff`, `IsImplicitResolventStep`,
  `implicitResolvent_not_iff_algorithm1FixedPoint_counterexample`.
- `\label{Algorithm1}`, `\label{algorithm}` (lines 309–316): `implicitBackwardNumerator`,
  `implicitBackwardNumerator_eq_sum`, `finiteDiff_backward_comb_eq`,
  `IsAlgorithm1FixedPointStep`, `isAlgorithm1FixedPointStep_iff_variational`.
- `\label{MVI-alg}` (lines 319–326): `IsAlgorithm1VariationalStep`,
  `isAlgorithm1VariationalStep_iff_eq_proximalMap`,
  `algorithm1_fixedPoint_not_iff_variational_counterexample`.
- `\label{explicit}` (lines 328–338): `explicitStepRHS`, `paperExplicitStepRHS`,
  `explicitDiscretization_iff_eq_explicitStepRHS`,
  `explicitStepRHS_eq_paperExplicitStepRHS_of_zero`,
  `explicitStepRHS_ne_paperExplicitStepRHS_counterexample`.
- `\label{last-implicit}`, `\label{Algorithm2}` (lines 340–353): `forwardFirstDiff`,
  `implicitForwardNumerator`, `implicitForwardNumerator_eq_sum`,
  `finiteDiff_forward_comb_eq`, `IsForwardImplicitResolventStep`, `IsAlgorithm2FixedPointStep`.

## Formalization Notes

- **First-order reduction scaling (`main.tex`, line 294)**: Setting $\alpha = \beta = 0$ in
  `\label{third-ord DS}` yields $\gamma \dot{x} + x = J_\varphi(x - \lambda T(x))$, i.e.,
  $\dot{x} = \gamma^{-1}[J_\varphi(x - \lambda T(x)) - x]$ rather than multiplying by $\gamma$
  (`isThirdOrderResolventODESolution_zero_alpha_beta_iff`,
  `firstOrderReduction_scaling_counterexample`).
- **Resolvent placement and variational form of Algorithm 1 (`\label{discrete}`, lines
  302–326)**: Moving the finite-difference term
  $\Delta_n$ inside the resolvent separates `IsImplicitResolventStep` from
  `IsAlgorithm1FixedPointStep` when $\varphi \ne 0$
  (`implicitResolvent_not_iff_algorithm1FixedPoint_counterexample`). Moreover,
  `IsAlgorithm1FixedPointStep` ($x_{n+2} = \mathrm{prox}_{\tau\varphi}(x_n - \lambda T(x_{n+2}) -
  \Delta_n)$) yields an extra $(x_{n+2} - x_n)$ term in its variational inequality
  (`isAlgorithm1FixedPointStep_iff_variational`,
  `algorithm1_fixedPoint_not_iff_variational_counterexample`), whereas
  `IsAlgorithm1VariationalStep` is equivalent to
  $x_{n+2} = \mathrm{prox}_{\tau\varphi}(x_{n+2} - \lambda T(x_{n+2}) - \Delta_n)$
  (`isAlgorithm1VariationalStep_iff_eq_proximalMap`).
- **Explicit inertial step placement of $J_\varphi$ (`\label{explicit}`, lines 334–338)**: Solving
  the linear discretization for $x_{n+2}$ keeps $J_\varphi(x_n - \lambda T(x_n))$ outside the
  linear combination of iterates (`explicitDiscretization_iff_eq_explicitStepRHS`). Placing
  $J_\varphi$ outside the full bracket (`paperExplicitStepRHS`) agrees when $\varphi = 0$
  (`explicitStepRHS_eq_paperExplicitStepRHS_of_zero`) but fails for constrained indicators
  (`explicitStepRHS_ne_paperExplicitStepRHS_counterexample`).
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2406_19345

/-! ### 1. Third-Order Resolvent Dynamical System -/

section ThirdOrderODE

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A trajectory $x : \mathbb{R} \to H$ solves the *third-order resolvent dynamical system* on
$[t_0, \infty)$ with parameters $(\alpha, \beta, \gamma)$, proximal step $\tau \ge 0$, and forward
step $\lambda \in \mathbb{R}$ if $x$ has pointwise derivatives up to the active differential order
and $\alpha \dddot{x}(t) + \beta \ddot{x}(t) + \gamma \dot{x}(t) + x(t) =
\mathrm{prox}_{\tau \varphi}(x(t) - \lambda T(x(t)))$ for every $t \ge t_0$. -/
noncomputable def IsThirdOrderResolventODESolution (T : H → H) (φ : H → EReal)
    (α β γ : ℝ) (τ : ℝ≥0) (lam t₀ : ℝ) (x : ℝ → H) : Prop :=
  ∀ t : ℝ, t₀ ≤ t →
    (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 → DifferentiableAt ℝ x t) ∧
    (α ≠ 0 ∨ β ≠ 0 → DifferentiableAt ℝ (deriv x) t) ∧
    (α ≠ 0 → DifferentiableAt ℝ (deriv (deriv x)) t) ∧
    α • deriv (deriv (deriv x)) t + β • deriv (deriv x) t + γ • deriv x t + x t =
      forwardBackwardMap T φ τ lam (x t)

/-- Definitional equality for `IsThirdOrderResolventODESolution`. -/
theorem isThirdOrderResolventODESolution_def (T : H → H) (φ : H → EReal)
    (α β γ : ℝ) (τ : ℝ≥0) (lam t₀ : ℝ) (x : ℝ → H) :
    IsThirdOrderResolventODESolution T φ α β γ τ lam t₀ x =
      (∀ t : ℝ, t₀ ≤ t →
        (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 → DifferentiableAt ℝ x t) ∧
        (α ≠ 0 ∨ β ≠ 0 → DifferentiableAt ℝ (deriv x) t) ∧
        (α ≠ 0 → DifferentiableAt ℝ (deriv (deriv x)) t) ∧
        α • deriv (deriv (deriv x)) t + β • deriv (deriv x) t + γ • deriv x t + x t =
          forwardBackwardMap T φ τ lam (x t)) :=
  rfl

/-- Unfolding characterization for `IsThirdOrderResolventODESolution`. -/
@[simp, grind =]
theorem isThirdOrderResolventODESolution_iff {T : H → H} {φ : H → EReal}
    {α β γ : ℝ} {τ : ℝ≥0} {lam t₀ : ℝ} {x : ℝ → H} :
    IsThirdOrderResolventODESolution T φ α β γ τ lam t₀ x ↔
      ∀ t : ℝ, t₀ ≤ t →
        (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 → DifferentiableAt ℝ x t) ∧
        (α ≠ 0 ∨ β ≠ 0 → DifferentiableAt ℝ (deriv x) t) ∧
        (α ≠ 0 → DifferentiableAt ℝ (deriv (deriv x)) t) ∧
        α • deriv (deriv (deriv x)) t + β • deriv (deriv x) t + γ • deriv x t + x t =
          forwardBackwardMap T φ τ lam (x t) :=
  Iff.rfl

/-- Initial value problem for the third-order resolvent dynamical system on $[t_0, \infty)$ with
initial position $x(t_0) = x_0$, velocity $\dot{x}(t_0) = x_1$, and acceleration
$\ddot{x}(t_0) = x_2$. -/
noncomputable def IsThirdOrderResolventIVPSolution (T : H → H) (φ : H → EReal)
    (α β γ : ℝ) (τ : ℝ≥0) (lam t₀ : ℝ) (x₀ x₁ x₂ : H) (x : ℝ → H) : Prop :=
  IsThirdOrderResolventODESolution T φ α β γ τ lam t₀ x ∧
    x t₀ = x₀ ∧ deriv x t₀ = x₁ ∧ deriv (deriv x) t₀ = x₂

/-- Definitional equality for `IsThirdOrderResolventIVPSolution`. -/
theorem isThirdOrderResolventIVPSolution_def (T : H → H) (φ : H → EReal)
    (α β γ : ℝ) (τ : ℝ≥0) (lam t₀ : ℝ) (x₀ x₁ x₂ : H) (x : ℝ → H) :
    IsThirdOrderResolventIVPSolution T φ α β γ τ lam t₀ x₀ x₁ x₂ x =
      (IsThirdOrderResolventODESolution T φ α β γ τ lam t₀ x ∧
        x t₀ = x₀ ∧ deriv x t₀ = x₁ ∧ deriv (deriv x) t₀ = x₂) :=
  rfl

/-- Unfolding characterization for `IsThirdOrderResolventIVPSolution`. -/
@[simp, grind =]
theorem isThirdOrderResolventIVPSolution_iff {T : H → H} {φ : H → EReal}
    {α β γ : ℝ} {τ : ℝ≥0} {lam t₀ : ℝ} {x₀ x₁ x₂ : H} {x : ℝ → H} :
    IsThirdOrderResolventIVPSolution T φ α β γ τ lam t₀ x₀ x₁ x₂ x ↔
      IsThirdOrderResolventODESolution T φ α β γ τ lam t₀ x ∧
        x t₀ = x₀ ∧ deriv x t₀ = x₁ ∧ deriv (deriv x) t₀ = x₂ :=
  Iff.rfl

/-- Setting $\alpha = 0$ and $\gamma = 1$ reduces `IsThirdOrderResolventODESolution` to the
second-order resolvent dynamical system $\beta \ddot{x} + \dot{x} + x =
\mathrm{prox}_{\tau \varphi}(x - \lambda T(x))$. -/
theorem isThirdOrderResolventODESolution_zero_alpha_one_gamma_iff {T : H → H} {φ : H → EReal}
    {β : ℝ} {τ : ℝ≥0} {lam t₀ : ℝ} {x : ℝ → H} :
    IsThirdOrderResolventODESolution T φ 0 β 1 τ lam t₀ x ↔
      ∀ t : ℝ, t₀ ≤ t →
        DifferentiableAt ℝ x t ∧
        (β ≠ 0 → DifferentiableAt ℝ (deriv x) t) ∧
        β • deriv (deriv x) t + deriv x t + x t = forwardBackwardMap T φ τ lam (x t) := by
  simp [IsThirdOrderResolventODESolution]

/-- Setting $\alpha = 0$ and $\beta = 0$ with $\gamma \ne 0$ reduces
`IsThirdOrderResolventODESolution` to the first-order resolvent dynamical system
$\dot{x} = \gamma^{-1} (\mathrm{prox}_{\tau \varphi}(x - \lambda T(x)) - x)$. -/
theorem isThirdOrderResolventODESolution_zero_alpha_beta_iff {T : H → H} {φ : H → EReal}
    {γ : ℝ} (hγ : γ ≠ 0) {τ : ℝ≥0} {lam t₀ : ℝ} {x : ℝ → H} :
    IsThirdOrderResolventODESolution T φ 0 0 γ τ lam t₀ x ↔
      ∀ t : ℝ, t₀ ≤ t →
        DifferentiableAt ℝ x t ∧
        deriv x t = γ⁻¹ • (forwardBackwardMap T φ τ lam (x t) - x t) := by
  rw [isThirdOrderResolventODESolution_iff]
  refine forall₂_congr fun t _ ↦ ?_
  constructor
  · rintro ⟨hx, -, -, heq⟩
    simp only [zero_smul, zero_add] at heq
    refine ⟨hx (Or.inr (Or.inr hγ)), ?_⟩
    calc deriv x t = (γ⁻¹ * γ) • deriv x t := by rw [inv_mul_cancel₀ hγ, one_smul]
      _ = γ⁻¹ • (γ • deriv x t) := by rw [smul_smul]
      _ = γ⁻¹ • (forwardBackwardMap T φ τ lam (x t) - x t) := by
          rw [← heq, add_sub_cancel_right]
  · rintro ⟨hx, heq⟩
    refine ⟨fun _ ↦ hx, fun h ↦ h.elim (fun h0 ↦ (h0 rfl).elim) (fun h0 ↦ (h0 rfl).elim),
      fun h0 ↦ (h0 rfl).elim, ?_⟩
    simp only [zero_smul, zero_add]
    rw [heq, smul_smul, mul_inv_cancel₀ hγ, one_smul, sub_add_cancel]

/-- Unit-gain first-order reduction ($\alpha = 0, \beta = 0, \gamma = 1$):
$\dot{x} = \mathrm{prox}_{\tau \varphi}(x - \lambda T(x)) - x$. -/
theorem isThirdOrderResolventODESolution_zero_alpha_beta_one_gamma_iff {T : H → H} {φ : H → EReal}
    {τ : ℝ≥0} {lam t₀ : ℝ} {x : ℝ → H} :
    IsThirdOrderResolventODESolution T φ 0 0 1 τ lam t₀ x ↔
      ∀ t : ℝ, t₀ ≤ t →
        DifferentiableAt ℝ x t ∧
        deriv x t = forwardBackwardMap T φ τ lam (x t) - x t := by
  simpa using isThirdOrderResolventODESolution_zero_alpha_beta_iff (one_ne_zero (α := ℝ))
    (T := T) (φ := φ) (τ := τ) (lam := lam) (t₀ := t₀) (x := x)

/-- Setting $\alpha = \beta = \gamma = 0$ reduces `IsThirdOrderResolventODESolution` to the
algebraic fixed-point equation $x(t) = \mathrm{prox}_{\tau \varphi}(x(t) - \lambda T(x(t)))$. -/
theorem isThirdOrderResolventODESolution_zero_all_iff {T : H → H} {φ : H → EReal}
    {τ : ℝ≥0} {lam t₀ : ℝ} {x : ℝ → H} :
    IsThirdOrderResolventODESolution T φ 0 0 0 τ lam t₀ x ↔
      ∀ t : ℝ, t₀ ≤ t → x t = forwardBackwardMap T φ τ lam (x t) := by
  simp [IsThirdOrderResolventODESolution]

/-- A constant trajectory $t \mapsto x^*$ solves the third-order resolvent ODE on $[t_0, \infty)$ if
and only if $x^*$ is a fixed point of `forwardBackwardMap T φ τ lam`. -/
theorem const_isThirdOrderResolventODESolution_iff_eq_forwardBackwardMap {T : H → H} {φ : H → EReal}
    {α β γ : ℝ} {τ : ℝ≥0} {lam t₀ : ℝ} {xStar : H} :
    IsThirdOrderResolventODESolution T φ α β γ τ lam t₀ (fun _ ↦ xStar) ↔
      xStar = forwardBackwardMap T φ τ lam xStar := by
  rw [isThirdOrderResolventODESolution_iff]
  simp only [deriv_const', differentiableAt_const, implies_true, true_and, smul_zero, zero_add]
  exact ⟨fun h ↦ h t₀ le_rfl, fun h _ _ ↦ h⟩

end ThirdOrderODE

section ThirdOrderODEHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Equilibrium–MVI coincidence**: on a complete real inner product space, for proper lower
semicontinuous $\varphi$ with convex real epigraph and $\tau > 0$ with $(\tau : \mathbb{R}) =
\lambda$, a constant trajectory $t \mapsto x^*$ is an equilibrium of the third-order resolvent
dynamical system if and only if $x^*$ solves `IsMVISolution T φ xStar`. -/
theorem const_isThirdOrderResolventODESolution_iff_isMVISolution {T : H → H} {φ : H → EReal}
    (hφ : TauCeti.IsProper φ) (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)})
    (hlsc : LowerSemicontinuous φ) {α β γ : ℝ} {τ : ℝ≥0} (hτ : 0 < τ) {lam t₀ : ℝ}
    (hlam : (τ : ℝ) = lam) {xStar : H} :
    IsThirdOrderResolventODESolution T φ α β γ τ lam t₀ (fun _ ↦ xStar) ↔
      IsMVISolution T φ xStar := by
  rw [const_isThirdOrderResolventODESolution_iff_eq_forwardBackwardMap,
    eq_forwardBackwardMap_iff_isMVISolution hφ hconv hlsc hτ, ← hlam,
    div_self (NNReal.coe_pos.mpr hτ).ne', one_smul]

/-- For the zero regularizer $\varphi = 0$ and $\tau > 0$,
$\mathrm{prox}_{\tau \cdot 0} = \mathrm{id}$. -/
theorem proximalMap_zero_eq {τ : ℝ≥0} (hτ : 0 < τ) (z : H) :
    TauCeti.proximalMap (0 : H → EReal) τ z = z := by
  have hzero : (0 : H → EReal) = fun _ : H ↦ ((0 : ℝ) : EReal) := rfl
  have hprop : TauCeti.IsProper (0 : H → EReal) := by
    rw [hzero, TauCeti.isProper_iff]
    exact ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hepi : Convex ℝ {p : H × ℝ | (0 : H → EReal) p.1 ≤ (p.2 : EReal)} := by
    have hset :
        {p : H × ℝ | (0 : H → EReal) p.1 ≤ (p.2 : EReal)} = {p : H × ℝ | 0 ≤ p.2} := by
      ext p
      rw [hzero]
      simp
    rw [hset]
    exact convex_halfSpace_ge (LinearMap.snd ℝ H ℝ).isLinear 0
  have hlsc : LowerSemicontinuous (0 : H → EReal) := by
    rw [hzero]
    exact lowerSemicontinuous_const
  symm
  rw [eq_proximalMap_iff_variational_inequality hprop hepi hlsc hτ, hzero]
  simp

end ThirdOrderODEHilbert

/-- Counterexample to the multiplicative factor $\gamma$ in the first-order reduction
($\alpha = \beta = 0$): for $T = \mathrm{id}$, $\varphi = 0$, $\tau = \lambda = 1$, and
$\gamma = 2$ on $\mathbb{R}$, $x(t) = e^{-t/2}$ solves $2\dot{x} + x = \mathrm{prox}_0(x - T(x))$,
yet $\dot{x}(0) = -1/2 \ne -2 = 2 (\mathrm{prox}_0(x(0) - T(x(0))) - x(0))$. -/
theorem firstOrderReduction_scaling_counterexample :
    let x : ℝ → ℝ := fun t ↦ Real.exp (-(t / 2))
    IsThirdOrderResolventODESolution (id : ℝ → ℝ) 0 0 0 2 1 1 0 x ∧
      deriv x 0 ≠ (2 : ℝ) • (forwardBackwardMap (id : ℝ → ℝ) 0 1 1 (x 0) - x 0) := by
  intro x
  have hhas : ∀ t : ℝ, HasDerivAt x (-(1 / 2 : ℝ) * Real.exp (-(t / 2))) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(s / 2)) (-(1 / 2 : ℝ)) t :=
      ((hasDerivAt_id' t).div_const 2).neg
    convert hlin.exp using 1
    ring
  refine ⟨?_, ?_⟩
  · rw [isThirdOrderResolventODESolution_zero_alpha_beta_iff (by norm_num : (2 : ℝ) ≠ 0)]
    intro t _
    refine ⟨(hhas t).differentiableAt, ?_⟩
    rw [(hhas t).deriv, forwardBackwardMap_apply, proximalMap_zero_eq zero_lt_one]
    dsimp [x]
    ring
  · rw [(hhas 0).deriv, forwardBackwardMap_apply, proximalMap_zero_eq zero_lt_one]
    dsimp [x]
    norm_num

/-! ### 2. Finite-Difference Operators and Algebraic Identities -/

section FiniteDifferences

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Third-order central finite-difference operator
$\frac{x_{n+2} - 2 x_{n+1} + 2 x_{n-1} - x_{n-2}}{2 h^3}$. -/
noncomputable def centralThirdDiff (h : ℝ) (x : ℕ → H) (n : ℕ) : H :=
  ((2 * h ^ 3)⁻¹) • (x (n + 2) - (2 : ℝ) • x (n + 1) + (2 : ℝ) • x (n - 1) - x (n - 2))

/-- Definitional formula for `centralThirdDiff`. -/
theorem centralThirdDiff_def (h : ℝ) (x : ℕ → H) (n : ℕ) :
    centralThirdDiff h x n =
      ((2 * h ^ 3)⁻¹) • (x (n + 2) - (2 : ℝ) • x (n + 1) + (2 : ℝ) • x (n - 1) - x (n - 2)) :=
  rfl

/-- Second-order central finite-difference operator
$\frac{x_{n+1} - 2 x_n + x_{n-1}}{h^2}$. -/
noncomputable def centralSecondDiff (h : ℝ) (x : ℕ → H) (n : ℕ) : H :=
  (h ^ 2)⁻¹ • (x (n + 1) - (2 : ℝ) • x n + x (n - 1))

/-- Definitional formula for `centralSecondDiff`. -/
theorem centralSecondDiff_def (h : ℝ) (x : ℕ → H) (n : ℕ) :
    centralSecondDiff h x n = (h ^ 2)⁻¹ • (x (n + 1) - (2 : ℝ) • x n + x (n - 1)) :=
  rfl

/-- First-order backward finite-difference operator $\frac{x_n - x_{n-1}}{h}$. -/
noncomputable def backwardFirstDiff (h : ℝ) (x : ℕ → H) (n : ℕ) : H :=
  h⁻¹ • (x n - x (n - 1))

/-- Definitional formula for `backwardFirstDiff`. -/
theorem backwardFirstDiff_def (h : ℝ) (x : ℕ → H) (n : ℕ) :
    backwardFirstDiff h x n = h⁻¹ • (x n - x (n - 1)) :=
  rfl

/-- First-order forward finite-difference operator $\frac{x_{n+1} - x_n}{h}$. -/
noncomputable def forwardFirstDiff (h : ℝ) (x : ℕ → H) (n : ℕ) : H :=
  h⁻¹ • (x (n + 1) - x n)

/-- Definitional formula for `forwardFirstDiff`. -/
theorem forwardFirstDiff_def (h : ℝ) (x : ℕ → H) (n : ℕ) :
    forwardFirstDiff h x n = h⁻¹ • (x (n + 1) - x n) :=
  rfl

/-- Combined numerator of the central-backward finite-difference stencil:
$\alpha x_{n+2} - 2(\alpha - \beta h) x_{n+1} - 2(2\beta h - \gamma h^2) x_n +
2(\alpha + \beta h - \gamma h^2) x_{n-1} - \alpha x_{n-2}$. -/
def implicitBackwardNumerator (α β γ h : ℝ) (x : ℕ → H) (n : ℕ) : H :=
  α • x (n + 2) - (2 * (α - β * h)) • x (n + 1) -
    (2 * (2 * β * h - γ * h ^ 2)) • x n +
    (2 * (α + β * h - γ * h ^ 2)) • x (n - 1) - α • x (n - 2)

/-- Definitional formula for `implicitBackwardNumerator`. -/
theorem implicitBackwardNumerator_def (α β γ h : ℝ) (x : ℕ → H) (n : ℕ) :
    implicitBackwardNumerator α β γ h x n =
      α • x (n + 2) - (2 * (α - β * h)) • x (n + 1) -
        (2 * (2 * β * h - γ * h ^ 2)) • x n +
        (2 * (α + β * h - γ * h ^ 2)) • x (n - 1) - α • x (n - 2) :=
  rfl

/-- Exact decomposition of `implicitBackwardNumerator` into third-order central, second-order
central, and first-order backward difference increments. -/
theorem implicitBackwardNumerator_eq_sum (α β γ h : ℝ) (x : ℕ → H) (n : ℕ) :
    implicitBackwardNumerator α β γ h x n =
      α • (x (n + 2) - (2 : ℝ) • x (n + 1) + (2 : ℝ) • x (n - 1) - x (n - 2)) +
        (2 * β * h) • (x (n + 1) - (2 : ℝ) • x n + x (n - 1)) +
        (2 * γ * h ^ 2) • (x n - x (n - 1)) := by
  rw [implicitBackwardNumerator_def]
  module

/-- Exact algebraic combination of `centralThirdDiff`, `centralSecondDiff`, and
`backwardFirstDiff` for any nonzero step size $h \ne 0$. -/
theorem finiteDiff_backward_comb_eq {h : ℝ} (hh : h ≠ 0) (α β γ : ℝ) (x : ℕ → H) (n : ℕ) :
    α • centralThirdDiff h x n + β • centralSecondDiff h x n + γ • backwardFirstDiff h x n =
      ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n := by
  rw [implicitBackwardNumerator_eq_sum, centralThirdDiff_def, centralSecondDiff_def,
    backwardFirstDiff_def]
  have h1 : α * (2 * h ^ 3)⁻¹ = (2 * h ^ 3)⁻¹ * α := by ring
  have h2 : β * (h ^ 2)⁻¹ = (2 * h ^ 3)⁻¹ * (2 * β * h) := by field_simp [hh]
  have h3 : γ * h⁻¹ = (2 * h ^ 3)⁻¹ * (2 * γ * h ^ 2) := by field_simp [hh]
  simp only [smul_add, smul_smul, h1, h2, h3]

/-- Combined numerator of the central-forward finite-difference stencil:
$\alpha x_{n+2} - 2(\alpha - \beta h - \gamma h^2) x_{n+1} - 2(2\beta h + \gamma h^2) x_n +
2(\alpha + \beta h) x_{n-1} - \alpha x_{n-2}$. -/
def implicitForwardNumerator (α β γ h : ℝ) (x : ℕ → H) (n : ℕ) : H :=
  α • x (n + 2) - (2 * (α - β * h - γ * h ^ 2)) • x (n + 1) -
    (2 * (2 * β * h + γ * h ^ 2)) • x n +
    (2 * (α + β * h)) • x (n - 1) - α • x (n - 2)

/-- Definitional formula for `implicitForwardNumerator`. -/
theorem implicitForwardNumerator_def (α β γ h : ℝ) (x : ℕ → H) (n : ℕ) :
    implicitForwardNumerator α β γ h x n =
      α • x (n + 2) - (2 * (α - β * h - γ * h ^ 2)) • x (n + 1) -
        (2 * (2 * β * h + γ * h ^ 2)) • x n +
        (2 * (α + β * h)) • x (n - 1) - α • x (n - 2) :=
  rfl

/-- Exact decomposition of `implicitForwardNumerator` into third-order central, second-order
central, and first-order forward difference increments. -/
theorem implicitForwardNumerator_eq_sum (α β γ h : ℝ) (x : ℕ → H) (n : ℕ) :
    implicitForwardNumerator α β γ h x n =
      α • (x (n + 2) - (2 : ℝ) • x (n + 1) + (2 : ℝ) • x (n - 1) - x (n - 2)) +
        (2 * β * h) • (x (n + 1) - (2 : ℝ) • x n + x (n - 1)) +
        (2 * γ * h ^ 2) • (x (n + 1) - x n) := by
  rw [implicitForwardNumerator_def]
  module

/-- Exact algebraic combination of `centralThirdDiff`, `centralSecondDiff`, and
`forwardFirstDiff` for any nonzero step size $h \ne 0$. -/
theorem finiteDiff_forward_comb_eq {h : ℝ} (hh : h ≠ 0) (α β γ : ℝ) (x : ℕ → H) (n : ℕ) :
    α • centralThirdDiff h x n + β • centralSecondDiff h x n + γ • forwardFirstDiff h x n =
      ((2 * h ^ 3)⁻¹) • implicitForwardNumerator α β γ h x n := by
  rw [implicitForwardNumerator_eq_sum, centralThirdDiff_def, centralSecondDiff_def,
    forwardFirstDiff_def]
  have h1 : α * (2 * h ^ 3)⁻¹ = (2 * h ^ 3)⁻¹ * α := by ring
  have h2 : β * (h ^ 2)⁻¹ = (2 * h ^ 3)⁻¹ * (2 * β * h) := by field_simp [hh]
  have h3 : γ * h⁻¹ = (2 * h ^ 3)⁻¹ * (2 * γ * h ^ 2) := by field_simp [hh]
  simp only [smul_add, smul_smul, h1, h2, h3]

end FiniteDifferences

/-! ### 3. Implicit and Explicit Inertial Proximal Schemes -/

section Schemes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Implicit central-backward finite-difference resolvent equation:
$\alpha D_c^3 x_n + \beta D_c^2 x_n + \gamma D_-^1 x_n + x_{n+2} =
\mathrm{prox}_{\tau \varphi}(x_n - \lambda T(x_{n+2}))$. -/
noncomputable def IsImplicitResolventStep (T : H → H) (φ : H → EReal)
    (α β γ : ℝ) (τ : ℝ≥0) (lam h : ℝ) (x : ℕ → H) (n : ℕ) : Prop :=
  α • centralThirdDiff h x n + β • centralSecondDiff h x n +
    γ • backwardFirstDiff h x n + x (n + 2) =
    TauCeti.proximalMap φ τ (x n - lam • T (x (n + 2)))

/-- Definitional equality for `IsImplicitResolventStep`. -/
theorem isImplicitResolventStep_def (T : H → H) (φ : H → EReal)
    (α β γ : ℝ) (τ : ℝ≥0) (lam h : ℝ) (x : ℕ → H) (n : ℕ) :
    IsImplicitResolventStep T φ α β γ τ lam h x n =
      (α • centralThirdDiff h x n + β • centralSecondDiff h x n +
        γ • backwardFirstDiff h x n + x (n + 2) =
        TauCeti.proximalMap φ τ (x n - lam • T (x (n + 2)))) :=
  rfl

/-- Unfolding characterization for `IsImplicitResolventStep`. -/
@[simp, grind =]
theorem isImplicitResolventStep_iff {T : H → H} {φ : H → EReal}
    {α β γ : ℝ} {τ : ℝ≥0} {lam h : ℝ} {x : ℕ → H} {n : ℕ} :
    IsImplicitResolventStep T φ α β γ τ lam h x n ↔
      α • centralThirdDiff h x n + β • centralSecondDiff h x n +
        γ • backwardFirstDiff h x n + x (n + 2) =
        TauCeti.proximalMap φ τ (x n - lam • T (x (n + 2))) :=
  Iff.rfl

/-- Inertial proximal fixed-point update with central-backward differences:
$x_{n+2} = \mathrm{prox}_{\tau \varphi}(x_n - \lambda T(x_{n+2}) -
(2 h^3)^{-1} \mathrm{implicitBackwardNumerator}\;\alpha\;\beta\;\gamma\;h\;x\;n)$. -/
noncomputable def IsAlgorithm1FixedPointStep (T : H → H) (φ : H → EReal)
    (α β γ : ℝ) (τ : ℝ≥0) (lam h : ℝ) (x : ℕ → H) (n : ℕ) : Prop :=
  x (n + 2) =
    TauCeti.proximalMap φ τ
      (x n - lam • T (x (n + 2)) - ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n)

/-- Definitional equality for `IsAlgorithm1FixedPointStep`. -/
theorem isAlgorithm1FixedPointStep_def (T : H → H) (φ : H → EReal)
    (α β γ : ℝ) (τ : ℝ≥0) (lam h : ℝ) (x : ℕ → H) (n : ℕ) :
    IsAlgorithm1FixedPointStep T φ α β γ τ lam h x n =
      (x (n + 2) =
        TauCeti.proximalMap φ τ
          (x n - lam • T (x (n + 2)) -
            ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n)) :=
  rfl

/-- Unfolding characterization for `IsAlgorithm1FixedPointStep`. -/
@[simp, grind =]
theorem isAlgorithm1FixedPointStep_iff {T : H → H} {φ : H → EReal}
    {α β γ : ℝ} {τ : ℝ≥0} {lam h : ℝ} {x : ℕ → H} {n : ℕ} :
    IsAlgorithm1FixedPointStep T φ α β γ τ lam h x n ↔
      x (n + 2) =
        TauCeti.proximalMap φ τ
          (x n - lam • T (x (n + 2)) -
            ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n) :=
  Iff.rfl

/-- Variational inequality formulation of the inertial central-backward proximal update:
$\varphi(x_{n+2})$ is finite and for all $y \in H$ with $\varphi(y) \ne \top$,
$0 \le \langle \lambda T(x_{n+2}) + (2 h^3)^{-1} \mathrm{implicitBackwardNumerator}\;
\alpha\;\beta\;\gamma\;h\;x\;n, y - x_{n+2} \rangle +
\varrho \varphi(y) - \varrho \varphi(x_{n+2})$. -/
def IsAlgorithm1VariationalStep (T : H → H) (φ : H → EReal)
    (α β γ h lam rho : ℝ) (x : ℕ → H) (n : ℕ) : Prop :=
  φ (x (n + 2)) ≠ ⊥ ∧ φ (x (n + 2)) ≠ ⊤ ∧
    ∀ y : H, φ y ≠ ⊤ →
      0 ≤ ⟪lam • T (x (n + 2)) + ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n,
            y - x (n + 2)⟫_ℝ +
          rho * (φ y).toReal - rho * (φ (x (n + 2))).toReal

/-- Definitional equality for `IsAlgorithm1VariationalStep`. -/
theorem isAlgorithm1VariationalStep_def (T : H → H) (φ : H → EReal)
    (α β γ h lam rho : ℝ) (x : ℕ → H) (n : ℕ) :
    IsAlgorithm1VariationalStep T φ α β γ h lam rho x n =
      (φ (x (n + 2)) ≠ ⊥ ∧ φ (x (n + 2)) ≠ ⊤ ∧
        ∀ y : H, φ y ≠ ⊤ →
          0 ≤ ⟪lam • T (x (n + 2)) + ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n,
                y - x (n + 2)⟫_ℝ +
              rho * (φ y).toReal - rho * (φ (x (n + 2))).toReal) :=
  rfl

/-- Unfolding characterization for `IsAlgorithm1VariationalStep`. -/
@[simp, grind =]
theorem isAlgorithm1VariationalStep_iff {T : H → H} {φ : H → EReal}
    {α β γ h lam rho : ℝ} {x : ℕ → H} {n : ℕ} :
    IsAlgorithm1VariationalStep T φ α β γ h lam rho x n ↔
      φ (x (n + 2)) ≠ ⊥ ∧ φ (x (n + 2)) ≠ ⊤ ∧
        ∀ y : H, φ y ≠ ⊤ →
          0 ≤ ⟪lam • T (x (n + 2)) + ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n,
                y - x (n + 2)⟫_ℝ +
              rho * (φ y).toReal - rho * (φ (x (n + 2))).toReal :=
  Iff.rfl

/-- **Variational–proximal equivalence for `IsAlgorithm1VariationalStep`**: on a complete real inner
product space, for proper lower semicontinuous $\varphi$ with convex real epigraph and $\tau > 0$,
`IsAlgorithm1VariationalStep T φ α β γ h lam (τ : ℝ) x n` holds if and only if
$x_{n+2} = \mathrm{prox}_{\tau \varphi}(x_{n+2} - \lambda T(x_{n+2}) -
(2 h^3)^{-1} \mathrm{implicitBackwardNumerator}\;\alpha\;\beta\;\gamma\;h\;x\;n)$. -/
theorem isAlgorithm1VariationalStep_iff_eq_proximalMap [CompleteSpace H] {T : H → H}
    {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    {α β γ h lam : ℝ} {τ : ℝ≥0} (hτ : 0 < τ) {x : ℕ → H} {n : ℕ} :
    IsAlgorithm1VariationalStep T φ α β γ h lam (τ : ℝ) x n ↔
      x (n + 2) =
        TauCeti.proximalMap φ τ
          (x (n + 2) - lam • T (x (n + 2)) -
            ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n) := by
  rw [isAlgorithm1VariationalStep_iff,
    eq_proximalMap_iff_variational_inequality hφ hconv hlsc hτ]
  refine ⟨fun ⟨_, htop, hall⟩ ↦ ⟨htop, fun y hy ↦ ?_⟩,
    fun ⟨htop, hall⟩ ↦ ⟨hφ.ne_bot _, htop, fun y hy ↦ ?_⟩⟩
  · have hsub :
        (x (n + 2) - lam • T (x (n + 2)) -
            ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n) - x (n + 2) =
          -(lam • T (x (n + 2)) + ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n) := by
      abel
    rw [hsub, inner_neg_left]
    linarith [hall y hy]
  · have hsub :
        (x (n + 2) - lam • T (x (n + 2)) -
            ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n) - x (n + 2) =
          -(lam • T (x (n + 2)) + ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n) := by
      abel
    have hy' := hall y hy
    rw [hsub, inner_neg_left] at hy'
    linarith

/-- **Exact variational characterization of `IsAlgorithm1FixedPointStep`**: on a complete real inner
product space, for proper lower semicontinuous $\varphi$ with convex real epigraph and $\tau > 0$,
`IsAlgorithm1FixedPointStep T φ α β γ τ lam h x n` is equivalent to the variational inequality
carrying the additional term $x_{n+2} - x_n$. -/
theorem isAlgorithm1FixedPointStep_iff_variational [CompleteSpace H] {T : H → H}
    {φ : H → EReal} (hφ : TauCeti.IsProper φ)
    (hconv : Convex ℝ {p : H × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hlsc : LowerSemicontinuous φ)
    {α β γ h lam : ℝ} {τ : ℝ≥0} (hτ : 0 < τ) {x : ℕ → H} {n : ℕ} :
    IsAlgorithm1FixedPointStep T φ α β γ τ lam h x n ↔
      φ (x (n + 2)) ≠ ⊤ ∧
        ∀ y : H, φ y ≠ ⊤ →
          0 ≤ ⟪(x (n + 2) - x n) + lam • T (x (n + 2)) +
                  ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n,
                y - x (n + 2)⟫_ℝ +
              (τ : ℝ) * (φ y).toReal - (τ : ℝ) * (φ (x (n + 2))).toReal := by
  rw [isAlgorithm1FixedPointStep_iff,
    eq_proximalMap_iff_variational_inequality hφ hconv hlsc hτ]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  have hsub :
      (x n - lam • T (x (n + 2)) -
          ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n) - x (n + 2) =
        -((x (n + 2) - x n) + lam • T (x (n + 2)) +
          ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n) := by
    abel
  rw [hsub, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- When $\varphi = 0$, $h \ne 0$, and $\tau > 0$ (so $\mathrm{prox}_{\tau\varphi} = \mathrm{id}$),
`IsImplicitResolventStep` and `IsAlgorithm1FixedPointStep` are equivalent. -/
theorem isImplicitResolventStep_iff_algorithm1FixedPointStep_of_zero [CompleteSpace H]
    {T : H → H} {α β γ : ℝ} {τ : ℝ≥0} (hτ : 0 < τ) {lam h : ℝ} (hh : h ≠ 0) {x : ℕ → H} {n : ℕ} :
    IsImplicitResolventStep T 0 α β γ τ lam h x n ↔
      IsAlgorithm1FixedPointStep T 0 α β γ τ lam h x n := by
  rw [isImplicitResolventStep_iff, isAlgorithm1FixedPointStep_iff,
    finiteDiff_backward_comb_eq hh α β γ x n, proximalMap_zero_eq hτ, proximalMap_zero_eq hτ]
  exact ⟨fun heq ↦ by rw [← heq]; abel, fun heq ↦ by
    calc ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n + x (n + 2)
        = ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n +
            (x n - lam • T (x (n + 2)) -
              ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator α β γ h x n) :=
          congrArg _ heq
      _ = x n - lam • T (x (n + 2)) := by abel⟩

/-- Counterexample separating `IsImplicitResolventStep` from `IsAlgorithm1FixedPointStep` when
$\varphi \ne 0$: for $\varphi = I_{\{0\}}$, $T = 0$, $\alpha = \beta = \gamma = h = \tau =
\lambda = 1$, and $x_k = \mathbf{1}_{k = 2}$ at $n = 2$, `IsAlgorithm1FixedPointStep` holds while
`IsImplicitResolventStep` fails. -/
theorem implicitResolvent_not_iff_algorithm1FixedPoint_counterexample :
    let φ : ℝ → EReal := VariationalAnalysis.charIndicator ({0} : Set ℝ)
    let x : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 0
    IsAlgorithm1FixedPointStep (0 : ℝ → ℝ) φ 1 1 1 1 1 1 x 2 ∧
      ¬ IsImplicitResolventStep (0 : ℝ → ℝ) φ 1 1 1 1 1 1 x 2 := by
  intro φ x
  have hne : ({0} : Set ℝ).Nonempty := Set.singleton_nonempty 0
  have hcl : IsClosed ({0} : Set ℝ) := isClosed_singleton
  have hconv : Convex ℝ ({0} : Set ℝ) := convex_singleton 0
  have hproj : ∀ z : ℝ, TauCeti.proximalMap φ 1 z = 0 := fun z ↦ by
    rw [proximalMap_charIndicator_eq_nearestPointProj hne hcl hconv zero_lt_one]
    exact nearestPointProj_mem_of_isClosed_convex hne hcl hconv z
  refine ⟨?_, ?_⟩
  · rw [isAlgorithm1FixedPointStep_iff, hproj]
    simp [x]
  · rw [isImplicitResolventStep_iff, hproj, centralThirdDiff_def, centralSecondDiff_def,
      backwardFirstDiff_def]
    simp [x]
    norm_num

/-- Counterexample separating `IsAlgorithm1FixedPointStep` from `IsAlgorithm1VariationalStep`: for
$T = 0$, $\varphi = 0$, $\alpha = \beta = \gamma = h = \tau = \lambda = 1$, and the sequence
$(0, 0, 1, 0, 2, 0, \dots)$ at $n = 2$, `IsAlgorithm1VariationalStep` holds while
`IsAlgorithm1FixedPointStep` fails ($2 \ne 1$). -/
theorem algorithm1_fixedPoint_not_iff_variational_counterexample :
    let x : ℕ → ℝ := fun k ↦ if k = 2 then 1 else if k = 4 then 2 else 0
    IsAlgorithm1VariationalStep (0 : ℝ → ℝ) 0 1 1 1 1 1 1 x 2 ∧
      ¬ IsAlgorithm1FixedPointStep (0 : ℝ → ℝ) 0 1 1 1 1 1 1 x 2 := by
  intro x
  have hnum : implicitBackwardNumerator 1 1 1 1 x 2 = 0 := by
    rw [implicitBackwardNumerator_def]
    simp [x]
    norm_num
  refine ⟨?_, ?_⟩
  · have hzero : (0 : ℝ → EReal) = fun _ : ℝ ↦ ((0 : ℝ) : EReal) := rfl
    rw [isAlgorithm1VariationalStep_iff, hzero, hnum]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun _ _ ↦ by simp⟩
  · rw [isAlgorithm1FixedPointStep_iff, hnum, proximalMap_zero_eq zero_lt_one]
    simp [x]

/-- Exact algebraic explicit update solving
$D_c^3 x_n + D_c^2 x_n + D_-^1 x_n + x_{n+2} = \mathrm{prox}_{\tau \varphi}(x_n - \lambda T(x_n))$
for $x_{n+2}$, where $\hat{h} = 2 h^3$. -/
noncomputable def explicitStepRHS (T : H → H) (φ : H → EReal) (τ : ℝ≥0) (lam h : ℝ)
    (x : ℕ → H) (n : ℕ) : H :=
  let hHat := 2 * h ^ 3
  (hHat / (1 + hHat)) •
    (forwardBackwardMap T φ τ lam (x n) + (2 / h ^ 2 - 1 / h) • x n -
      hHat⁻¹ •
        ((2 * h - 2) • x (n + 1) + (2 + 2 * h - 2 * h ^ 2) • x (n - 1) - x (n - 2)))

/-- Definitional formula for `explicitStepRHS`. -/
theorem explicitStepRHS_def (T : H → H) (φ : H → EReal) (τ : ℝ≥0) (lam h : ℝ)
    (x : ℕ → H) (n : ℕ) :
    explicitStepRHS T φ τ lam h x n =
      ((2 * h ^ 3) / (1 + 2 * h ^ 3)) •
        (forwardBackwardMap T φ τ lam (x n) + (2 / h ^ 2 - 1 / h) • x n -
          (2 * h ^ 3)⁻¹ •
            ((2 * h - 2) • x (n + 1) + (2 + 2 * h - 2 * h ^ 2) • x (n - 1) - x (n - 2))) :=
  rfl

/-- Alternative explicit update placing $\mathrm{prox}_{\tau \varphi}$ outside the combined
finite-difference history terms. -/
noncomputable def paperExplicitStepRHS (T : H → H) (φ : H → EReal) (τ : ℝ≥0) (lam h : ℝ)
    (x : ℕ → H) (n : ℕ) : H :=
  let hHat := 2 * h ^ 3
  (hHat / (1 + hHat)) •
    TauCeti.proximalMap φ τ
      ((1 - 1 / h + 2 / h ^ 2) • x n - lam • T (x n) -
        hHat⁻¹ •
          ((2 * h - 2) • x (n + 1) + (2 + 2 * h - 2 * h ^ 2) • x (n - 1) - x (n - 2)))

/-- Definitional formula for `paperExplicitStepRHS`. -/
theorem paperExplicitStepRHS_def (T : H → H) (φ : H → EReal) (τ : ℝ≥0) (lam h : ℝ)
    (x : ℕ → H) (n : ℕ) :
    paperExplicitStepRHS T φ τ lam h x n =
      ((2 * h ^ 3) / (1 + 2 * h ^ 3)) •
        TauCeti.proximalMap φ τ
          ((1 - 1 / h + 2 / h ^ 2) • x n - lam • T (x n) -
            (2 * h ^ 3)⁻¹ •
              ((2 * h - 2) • x (n + 1) + (2 + 2 * h - 2 * h ^ 2) • x (n - 1) - x (n - 2))) :=
  rfl

/-- **Algebraic equivalence for the explicit discretization**: for $h \ne 0$ and
$1 + 2 h^3 \ne 0$, the explicit finite-difference equation
$D_c^3 x_n + D_c^2 x_n + D_-^1 x_n + x_{n+2} = \mathrm{prox}_{\tau \varphi}(x_n - \lambda T(x_n))$
holds if and only if $x_{n+2} = \mathrm{explicitStepRHS}\;T\;\varphi\;\tau\;\lambda\;h\;x\;n$. -/
theorem explicitDiscretization_iff_eq_explicitStepRHS {T : H → H} {φ : H → EReal}
    {τ : ℝ≥0} {lam h : ℝ} (hh : h ≠ 0) (hh1 : 1 + 2 * h ^ 3 ≠ 0) {x : ℕ → H} {n : ℕ} :
    centralThirdDiff h x n + centralSecondDiff h x n +
        backwardFirstDiff h x n + x (n + 2) =
      forwardBackwardMap T φ τ lam (x n) ↔
      x (n + 2) = explicitStepRHS T φ τ lam h x n := by
  have hcomb :
      centralThirdDiff h x n + centralSecondDiff h x n + backwardFirstDiff h x n =
        ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator 1 1 1 h x n := by
    simpa only [one_smul] using finiteDiff_backward_comb_eq hh 1 1 1 x n
  rw [hcomb]
  have hh3 : (2 * h ^ 3 : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 3 hh)
  have hdecomp :
      ((2 * h ^ 3)⁻¹) • implicitBackwardNumerator 1 1 1 h x n + x (n + 2) =
        ((1 + 2 * h ^ 3) / (2 * h ^ 3)) • x (n + 2) -
          (2 / h ^ 2 - 1 / h) • x n +
          ((2 * h ^ 3)⁻¹) •
            ((2 * h - 2) • x (n + 1) + (2 + 2 * h - 2 * h ^ 2) • x (n - 1) - x (n - 2)) := by
    have c1 : (2 * h ^ 3)⁻¹ * (1 : ℝ) + 1 = (1 + 2 * h ^ 3) / (2 * h ^ 3) := by field_simp [hh3]
    have c2 : (2 * h ^ 3)⁻¹ * (2 * (1 - 1 * h)) = -((2 * h ^ 3)⁻¹ * (2 * h - 2)) := by ring
    have c3 : (2 * h ^ 3)⁻¹ * (2 * (2 * 1 * h - 1 * h ^ 2)) = 2 / h ^ 2 - 1 / h := by
      field_simp [hh]
    have c4 : (2 * h ^ 3)⁻¹ * (2 * (1 + 1 * h - 1 * h ^ 2)) =
        (2 * h ^ 3)⁻¹ * (2 + 2 * h - 2 * h ^ 2) := by ring
    rw [implicitBackwardNumerator_def]
    simp only [smul_add, smul_sub, smul_smul]
    rw [c2, c3, c4, ← c1]
    module
  rw [hdecomp, explicitStepRHS_def]
  have hinv : ((2 * h ^ 3) / (1 + 2 * h ^ 3)) * ((1 + 2 * h ^ 3) / (2 * h ^ 3)) = 1 := by
    field_simp [hh1, hh3]
  constructor
  · intro heq
    have h1 :
        ((1 + 2 * h ^ 3) / (2 * h ^ 3)) • x (n + 2) =
          forwardBackwardMap T φ τ lam (x n) + (2 / h ^ 2 - 1 / h) • x n -
            ((2 * h ^ 3)⁻¹) •
              ((2 * h - 2) • x (n + 1) + (2 + 2 * h - 2 * h ^ 2) • x (n - 1) - x (n - 2)) := by
      rw [← heq]
      abel
    calc x (n + 2) =
          (((2 * h ^ 3) / (1 + 2 * h ^ 3)) * ((1 + 2 * h ^ 3) / (2 * h ^ 3))) • x (n + 2) := by
          rw [hinv, one_smul]
      _ = ((2 * h ^ 3) / (1 + 2 * h ^ 3)) •
            (((1 + 2 * h ^ 3) / (2 * h ^ 3)) • x (n + 2)) := by rw [smul_smul]
      _ = _ := by rw [h1]
  · intro heq
    rw [heq, smul_smul]
    have hinv' : ((1 + 2 * h ^ 3) / (2 * h ^ 3)) * ((2 * h ^ 3) / (1 + 2 * h ^ 3)) = 1 := by
      field_simp [hh1, hh3]
    rw [hinv', one_smul]
    abel

/-- When $\varphi = 0$ and $\tau > 0$ (so $\mathrm{prox}_{\tau \varphi} = \mathrm{id}$),
`explicitStepRHS` and `paperExplicitStepRHS` coincide identically. -/
theorem explicitStepRHS_eq_paperExplicitStepRHS_of_zero [CompleteSpace H] {T : H → H}
    {τ : ℝ≥0} (hτ : 0 < τ) {lam h : ℝ} {x : ℕ → H} {n : ℕ} :
    explicitStepRHS T 0 τ lam h x n = paperExplicitStepRHS T 0 τ lam h x n := by
  rw [explicitStepRHS_def, paperExplicitStepRHS_def, forwardBackwardMap_apply,
    proximalMap_zero_eq hτ, proximalMap_zero_eq hτ]
  congr 1
  module

/-- When $\varphi \ne 0$, `paperExplicitStepRHS` (which places $\mathrm{prox}_{\tau \varphi}$
outside the finite-difference combination) differs from `explicitStepRHS`: for $H = \mathbb{R}$,
$T = 0$, $\varphi = I_{\{0\}}$, $\tau = \lambda = h = 1$, and $x_k \equiv 1$,
`explicitStepRHS` yields $4/3$ whereas `paperExplicitStepRHS` yields $0$. -/
theorem explicitStepRHS_ne_paperExplicitStepRHS_counterexample :
    let φ : ℝ → EReal := VariationalAnalysis.charIndicator ({0} : Set ℝ)
    explicitStepRHS (0 : ℝ → ℝ) φ 1 1 1 (fun _ ↦ (1 : ℝ)) 2 ≠
      paperExplicitStepRHS (0 : ℝ → ℝ) φ 1 1 1 (fun _ ↦ (1 : ℝ)) 2 := by
  intro φ
  have hne : ({0} : Set ℝ).Nonempty := Set.singleton_nonempty 0
  have hcl : IsClosed ({0} : Set ℝ) := isClosed_singleton
  have hconv : Convex ℝ ({0} : Set ℝ) := convex_singleton 0
  have hproj : ∀ z : ℝ, TauCeti.proximalMap φ 1 z = 0 := by
    intro z
    rw [proximalMap_charIndicator_eq_nearestPointProj hne hcl hconv zero_lt_one]
    exact nearestPointProj_mem_of_isClosed_convex hne hcl hconv z
  rw [explicitStepRHS_def, paperExplicitStepRHS_def, forwardBackwardMap_apply, hproj, hproj]
  norm_num

/-- Forward-difference implicit resolvent equation:
$\alpha D_c^3 x_n + \beta D_c^2 x_n + \gamma D_+^1 x_n + x_{n+2} =
\mathrm{prox}_{\tau \varphi}(x_n - \lambda T(x_{n+1}))$. -/
noncomputable def IsForwardImplicitResolventStep (T : H → H) (φ : H → EReal)
    (α β γ : ℝ) (τ : ℝ≥0) (lam h : ℝ) (x : ℕ → H) (n : ℕ) : Prop :=
  α • centralThirdDiff h x n + β • centralSecondDiff h x n +
    γ • forwardFirstDiff h x n + x (n + 2) =
    TauCeti.proximalMap φ τ (x n - lam • T (x (n + 1)))

/-- Definitional equality for `IsForwardImplicitResolventStep`. -/
theorem isForwardImplicitResolventStep_def (T : H → H) (φ : H → EReal)
    (α β γ : ℝ) (τ : ℝ≥0) (lam h : ℝ) (x : ℕ → H) (n : ℕ) :
    IsForwardImplicitResolventStep T φ α β γ τ lam h x n =
      (α • centralThirdDiff h x n + β • centralSecondDiff h x n +
        γ • forwardFirstDiff h x n + x (n + 2) =
        TauCeti.proximalMap φ τ (x n - lam • T (x (n + 1)))) :=
  rfl

/-- Unfolding characterization for `IsForwardImplicitResolventStep`. -/
@[simp, grind =]
theorem isForwardImplicitResolventStep_iff {T : H → H} {φ : H → EReal}
    {α β γ : ℝ} {τ : ℝ≥0} {lam h : ℝ} {x : ℕ → H} {n : ℕ} :
    IsForwardImplicitResolventStep T φ α β γ τ lam h x n ↔
      α • centralThirdDiff h x n + β • centralSecondDiff h x n +
        γ • forwardFirstDiff h x n + x (n + 2) =
        TauCeti.proximalMap φ τ (x n - lam • T (x (n + 1))) :=
  Iff.rfl

/-- Inertial proximal fixed-point update with central-forward differences:
$x_{n+2} = \mathrm{prox}_{\tau \varphi}(x_n - \lambda T(x_{n+1}) -
(2 h^3)^{-1} \mathrm{implicitForwardNumerator}\;\alpha\;\beta\;\gamma\;h\;x\;n)$. -/
noncomputable def IsAlgorithm2FixedPointStep (T : H → H) (φ : H → EReal)
    (α β γ : ℝ) (τ : ℝ≥0) (lam h : ℝ) (x : ℕ → H) (n : ℕ) : Prop :=
  x (n + 2) =
    TauCeti.proximalMap φ τ
      (x n - lam • T (x (n + 1)) - ((2 * h ^ 3)⁻¹) • implicitForwardNumerator α β γ h x n)

/-- Definitional equality for `IsAlgorithm2FixedPointStep`. -/
theorem isAlgorithm2FixedPointStep_def (T : H → H) (φ : H → EReal)
    (α β γ : ℝ) (τ : ℝ≥0) (lam h : ℝ) (x : ℕ → H) (n : ℕ) :
    IsAlgorithm2FixedPointStep T φ α β γ τ lam h x n =
      (x (n + 2) =
        TauCeti.proximalMap φ τ
          (x n - lam • T (x (n + 1)) -
            ((2 * h ^ 3)⁻¹) • implicitForwardNumerator α β γ h x n)) :=
  rfl

/-- Unfolding characterization for `IsAlgorithm2FixedPointStep`. -/
@[simp, grind =]
theorem isAlgorithm2FixedPointStep_iff {T : H → H} {φ : H → EReal}
    {α β γ : ℝ} {τ : ℝ≥0} {lam h : ℝ} {x : ℕ → H} {n : ℕ} :
    IsAlgorithm2FixedPointStep T φ α β γ τ lam h x n ↔
      x (n + 2) =
        TauCeti.proximalMap φ τ
          (x n - lam • T (x (n + 1)) -
            ((2 * h ^ 3)⁻¹) • implicitForwardNumerator α β γ h x n) :=
  Iff.rfl

/-- When $\varphi = 0$, $h \ne 0$, and $\tau > 0$ (so $\mathrm{prox}_{\tau\varphi} = \mathrm{id}$),
`IsForwardImplicitResolventStep` and `IsAlgorithm2FixedPointStep` are equivalent. -/
theorem isForwardImplicitResolventStep_iff_algorithm2FixedPointStep_of_zero [CompleteSpace H]
    {T : H → H} {α β γ : ℝ} {τ : ℝ≥0} (hτ : 0 < τ) {lam h : ℝ} (hh : h ≠ 0) {x : ℕ → H} {n : ℕ} :
    IsForwardImplicitResolventStep T 0 α β γ τ lam h x n ↔
      IsAlgorithm2FixedPointStep T 0 α β γ τ lam h x n := by
  rw [isForwardImplicitResolventStep_iff, isAlgorithm2FixedPointStep_iff,
    finiteDiff_forward_comb_eq hh α β γ x n, proximalMap_zero_eq hτ, proximalMap_zero_eq hτ]
  exact ⟨fun heq ↦ by rw [← heq]; abel, fun heq ↦ by
    calc ((2 * h ^ 3)⁻¹) • implicitForwardNumerator α β γ h x n + x (n + 2)
        = ((2 * h ^ 3)⁻¹) • implicitForwardNumerator α β γ h x n +
            (x n - lam • T (x (n + 1)) -
              ((2 * h ^ 3)⁻¹) • implicitForwardNumerator α β γ h x n) :=
          congrArg _ heq
      _ = x n - lam • T (x (n + 1)) := by abel⟩

/-- Counterexample separating `IsForwardImplicitResolventStep` from `IsAlgorithm2FixedPointStep`
when $\varphi \ne 0$: for $\varphi = I_{\{0\}}$, $T = 0$,
$\alpha = \beta = \gamma = h = \tau = \lambda = 1$, and $x_k = \mathbf{1}_{k = 2}$ at $n = 2$,
`IsAlgorithm2FixedPointStep` holds while `IsForwardImplicitResolventStep` fails ($-3 \ne 0$). -/
theorem forwardImplicitResolvent_not_iff_algorithm2FixedPoint_counterexample :
    let φ : ℝ → EReal := VariationalAnalysis.charIndicator ({0} : Set ℝ)
    let x : ℕ → ℝ := fun k ↦ if k = 2 then 1 else 0
    IsAlgorithm2FixedPointStep (0 : ℝ → ℝ) φ 1 1 1 1 1 1 x 2 ∧
      ¬ IsForwardImplicitResolventStep (0 : ℝ → ℝ) φ 1 1 1 1 1 1 x 2 := by
  intro φ x
  have hne : ({0} : Set ℝ).Nonempty := Set.singleton_nonempty 0
  have hcl : IsClosed ({0} : Set ℝ) := isClosed_singleton
  have hconv : Convex ℝ ({0} : Set ℝ) := convex_singleton 0
  have hproj : ∀ z : ℝ, TauCeti.proximalMap φ 1 z = 0 := fun z ↦ by
    rw [proximalMap_charIndicator_eq_nearestPointProj hne hcl hconv zero_lt_one]
    exact nearestPointProj_mem_of_isClosed_convex hne hcl hconv z
  refine ⟨?_, ?_⟩
  · rw [isAlgorithm2FixedPointStep_iff, hproj]
    simp [x]
  · rw [isForwardImplicitResolventStep_iff, hproj, centralThirdDiff_def, centralSecondDiff_def,
      forwardFirstDiff_def]
    simp [x]
    norm_num

end Schemes

end Papers.arxiv_2406_19345
