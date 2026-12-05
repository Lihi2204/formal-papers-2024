module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhui Li, Shi Pu, Jianqi Chen, Junfeng
   Wu, "Linear Convergence Analysis of Single-loop Algorithm for Bilevel Optimization via
   Small-gain Theorem", arXiv:2412.00659 (v1), https://arxiv.org/abs/2412.00659. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

import PaperLib.Optimization.Bilevel.DualReformulation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Bilevel Optimization Preliminaries, Implicit Hypergradient, and Solution Lipschitz Continuity

This module formalizes under standard Lean axioms the problem formulation, single-loop iterative
algorithm, standing strong-convexity and Lipschitz-smoothness assumptions, implicit-function
hypergradient derivation, and Lipschitz continuity of the lower-level solution map for
`arXiv:2412.00659v1`.

## Main declarations

- Partial gradients and second-order operators: `gradOmega`, `gradV`, `hessVV`, `hessOmegaV`,
  `norm_hessOmegaV`.
- Lower-level solution, reduced objective, approximated hypergradient, and single-loop dynamics:
  `lowerSol`, `upperObj`, `upperMin`, `approxGrad`, `singleLoopStep`, `singleLoopIter`,
  `omegaIter`, `vIter`.
- Standing assumptions: `AssumptionLowerStrongly`, `AssumptionLower`, `AssumptionUpper`,
  `AssumptionCrossHessianBound`.
- Strong convexity optimality and monotonicity on Euclidean spaces:
  `isMinOn_univ_unique_of_strongConvexOn`, `existsUnique_isMinOn_univ_of_strongConvexOn`,
  `add_inner_gradient_le_of_strongConvexOn`, `isMinOn_univ_iff_gradient_eq_zero`,
  `strong_monotonicity_gradient`, `inner_gradient_min_sub_le_neg_mul`, `inner_gradient_min_sub_le`,
  `isMinOn_lowerSol`, `gradV_lowerSol`, `inner_gradV_lowerSol_sub_le_neg_mul`,
  `inner_gradV_lowerSol_sub_le`, `isMinOn_upperMin`, `gradient_upperObj_upperMin`,
  `inner_gradient_upperObj_upperMin_sub_le_neg_mul`, `inner_gradient_upperObj_upperMin_sub_le`.
- Hessian invertibility and implicit-function hypergradient identity: `isSelfAdjoint_hessVV`,
  `coercive_hessVV`, `norm_hessVV_apply_ge`, `isInvertible_hessVV`, `norm_hessVV_inverse_le`,
  `hasStrictFDerivAt_lowerSol`, `differentiable_lowerSol`,
  `adjoint_fderiv_lowerSol_comp_hessVV_add_hessOmegaV`, `differentiable_upperObj`,
  `gradient_upperObj_chain_rule`, `gradient_upperObj_eq_approxGrad`, `approxGrad_upperMin_lowerSol`.
- Lower-level solution Lipschitz bound, unbounded-gradient remark, and statement-discrepancy
  witnesses: `lowerSol_lipschitz`, `not_bddAbove_norm_gradient_of_strongConvexOn`,
  `not_exists_all_pairs_strong_convex_ineq`, `errataQuadraticF`, `errataQuadraticG`,
  `errata_quadratic_satisfies_assumptions_and_refutes_all_pairs`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2412.00659v1`):
- `\eqref{equ:BLO-problem}`: `lowerSol`, `upperObj`, `upperMin`.
- `\eqref{equ:update_dynamics}` and Section 2.1 hypergradient derivation: `gradOmega`, `gradV`,
  `hessVV`, `hessOmegaV`, `approxGrad`, `singleLoopStep`, `singleLoopIter`, `omegaIter`, `vIter`,
  `hasStrictFDerivAt_lowerSol`, `adjoint_fderiv_lowerSol_comp_hessVV_add_hessOmegaV`,
  `gradient_upperObj_chain_rule`, `gradient_upperObj_eq_approxGrad`.
- `\label{assumption_lower}`,
  `\label{assumption_lower_smooth}`: `AssumptionLowerStrongly`, `AssumptionLower`.
- `\label{assumption_upper}`,
  `\label{assumption_upper_smooth}`: `AssumptionUpper`.
- `\label{remark1}`: `not_bddAbove_norm_gradient_of_strongConvexOn`.
- `\label{assumption_continuous_v*}`: `AssumptionCrossHessianBound`.
- `\label{lemma:v*_lipschitz}` (and inverse Hessian norm bound preceding it):
  `norm_hessVV_inverse_le`, `lowerSol_lipschitz`.

## Formalization Notes

In `main.tex` (`arXiv:2412.00659v1`), the parenthetical clauses in
Assumption 1.1 and Assumption 2.1 write
`"i.e., ⟨∇_v g(ω, v), v' - v⟩ ≤ -(μ_g / 2) ‖v - v'‖_2^2 holds for any ω, v, v'"` and
`"i.e., ⟨∇_ω f_*(ω), ω' - ω⟩ ≤ -(μ_f / 2) ‖ω - ω'‖_2^2 holds for all ω, ω'"`. On any nonzero
Euclidean space with `μ > 0`, no vector field satisfies `⟨G(x), y - x⟩ ≤ -(μ / 2) ‖x - y‖^2` for
all pairs `(x, y)` (`not_exists_all_pairs_strong_convex_ineq`), because `y ↦ ⟨G(x), y - x⟩` is
linear in `y - x` while the right-hand side is strictly negative for both `y - x = e` and
`y - x = -e`. Under standard `μ`-strong convexity (`StrongConvexOn Set.univ μ`), the paraboloid
bound `h(x) + ⟨∇h(x), y - x⟩ + (μ / 2) ‖y - x‖^2 ≤ h(y)` holds for all `x, y`, yielding
`⟨∇h(x), x* - x⟩ ≤ -(μ / 2) ‖x - x*‖^2` (and `≤ -μ ‖x - x*‖^2`) when `y = x*` is the global
minimizer—the specialization used throughout Section 3.2. Both `AssumptionLowerStrongly` and
`AssumptionUpper` formalize standard `μ`-strong convexity via `StrongConvexOn Set.univ`, and
`errata_quadratic_satisfies_assumptions_and_refutes_all_pairs` records a concrete one-dimensional
quadratic bilevel instance satisfying all standing assumptions while refuting both literal
all-pairs parenthetical inequalities.
-/

@[expose] public section

open Filter Set
open scoped Topology Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2412_00659

/-! ### 1. Partial Gradients and Second-Order Partial Operators -/

section PartialOperators

variable {m n : ℕ}

/-- Partial gradient $\nabla_\omega f(\omega, v) \in \mathbb{R}^m$ with respect to $\omega$. -/
noncomputable def gradOmega (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  gradient (fun ω' ↦ f ω' v) ω

theorem gradOmega_def (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    gradOmega f ω v = gradient (fun ω' ↦ f ω' v) ω := rfl

/-- Partial gradient $\nabla_v h(\omega, v) \in \mathbb{R}^n$ with respect to $v$. -/
noncomputable def gradV (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  gradient (h ω) v

theorem gradV_def (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    gradV h ω v = gradient (h ω) v := rfl

/-- Lower-level Hessian operator $\nabla_{vv}^2 g(\omega, v) : \mathbb{R}^n \to_L \mathbb{R}^n$. -/
noncomputable def hessVV (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun v' ↦ gradient (g ω) v') v

theorem hessVV_def (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    hessVV g ω v = fderiv ℝ (fun v' ↦ gradient (g ω) v') v := rfl

/-- Cross second-derivative operator $\nabla_{\omega v}^2 g(\omega, v) : \mathbb{R}^n \to_L
\mathbb{R}^m$, defined as the adjoint of $D_\omega (\nabla_v g)(\omega, v)$. -/
noncomputable def hessOmegaV (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  ContinuousLinearMap.adjoint (fderiv ℝ (fun ω' ↦ gradient (g ω') v) ω)

theorem hessOmegaV_def (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    hessOmegaV g ω v = ContinuousLinearMap.adjoint (fderiv ℝ (fun ω' ↦ gradient (g ω') v) ω) := rfl

/-- The operator norm of `hessOmegaV g ω v` equals $\Vert D_\omega (\nabla_v g)(\omega, v)\Vert$. -/
theorem norm_hessOmegaV (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ‖hessOmegaV g ω v‖ = ‖fderiv ℝ (fun ω' ↦ gradient (g ω') v) ω‖ :=
  ContinuousLinearMap.adjoint.norm_map _

end PartialOperators

/-! ### 2. Lower-Level Solution, Reduced Objective, Approximated Gradient, and Single-Loop Update -/

section AlgorithmDefs

variable {m n : ℕ} (f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)

/-- Lower-level optimal response $v_*(\omega) \in \arg\min_v g(\omega, v)$ when a global minimizer
exists, and $0$ otherwise. -/
noncomputable def lowerSol (ω : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) := by
  classical exact if h : ∃ v, IsMinOn (g ω) Set.univ v then h.choose else 0

theorem lowerSol_def (ω : EuclideanSpace ℝ (Fin m)) :
    lowerSol g ω = by classical exact if h : ∃ v, IsMinOn (g ω) Set.univ v then h.choose else 0 :=
  rfl

/-- Reduced upper-level objective $f_*(\omega) := f(\omega, v_*(\omega))$. -/
noncomputable def upperObj (ω : EuclideanSpace ℝ (Fin m)) : ℝ := f ω (lowerSol g ω)

theorem upperObj_def : upperObj f g = fun ω ↦ f ω (lowerSol g ω) := rfl

@[simp, grind =] theorem upperObj_apply (ω : EuclideanSpace ℝ (Fin m)) :
    upperObj f g ω = f ω (lowerSol g ω) := rfl

/-- Global minimizer $\omega^* \in \arg\min_\omega f_*(\omega)$ when one exists, and $0$ else. -/
noncomputable def upperMin : EuclideanSpace ℝ (Fin m) := by
  classical exact if h : ∃ ω, IsMinOn (upperObj f g) Set.univ ω then h.choose else 0

theorem upperMin_def : upperMin f g =
    by classical exact if h : ∃ ω, IsMinOn (upperObj f g) Set.univ ω then h.choose else 0 := rfl

/-- Approximated hypergradient $\tilde{\nabla} f(\omega, v) := \nabla_\omega f(\omega, v) -
\nabla_{\omega v}^2 g(\omega, v) [\nabla_{vv}^2 g(\omega, v)]^{-1} \nabla_v f(\omega, v)$. -/
noncomputable def approxGrad (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  gradOmega f ω v - hessOmegaV g ω v ((hessVV g ω v).inverse (gradV f ω v))

theorem approxGrad_def (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    approxGrad f g ω v =
      gradOmega f ω v - hessOmegaV g ω v ((hessVV g ω v).inverse (gradV f ω v)) := rfl

section Iterates

variable (α β : ℝ)

/-- One joint iteration step $(\omega, v) \mapsto
(\omega - \alpha \tilde{\nabla} f(\omega, v), v - \beta \nabla_v g(\omega, v))$. -/
noncomputable def singleLoopStep (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  (p.1 - α • approxGrad f g p.1 p.2, p.2 - β • gradV g p.1 p.2)

theorem singleLoopStep_def (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    singleLoopStep f g α β p = (p.1 - α • approxGrad f g p.1 p.2, p.2 - β • gradV g p.1 p.2) := rfl

@[simp, grind =] theorem singleLoopStep_fst
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (singleLoopStep f g α β p).1 = p.1 - α • approxGrad f g p.1 p.2 := rfl

@[simp, grind =] theorem singleLoopStep_snd
    (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    (singleLoopStep f g α β p).2 = p.2 - β • gradV g p.1 p.2 := rfl

variable (ω₀ : EuclideanSpace ℝ (Fin m)) (v₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ)

/-- Joint iterate $(\omega_k, v_k)$ of the single-loop algorithm after $k$ steps. -/
noncomputable def singleLoopIter : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
  (singleLoopStep f g α β)^[k] (ω₀, v₀)

theorem singleLoopIter_def : singleLoopIter f g α β ω₀ v₀ k =
    (singleLoopStep f g α β)^[k] (ω₀, v₀) := rfl

@[simp, grind =] theorem singleLoopIter_zero : singleLoopIter f g α β ω₀ v₀ 0 = (ω₀, v₀) := rfl

@[simp, grind =] theorem singleLoopIter_succ : singleLoopIter f g α β ω₀ v₀ (k + 1) =
    singleLoopStep f g α β (singleLoopIter f g α β ω₀ v₀ k) :=
  Function.iterate_succ_apply' (singleLoopStep f g α β) k (ω₀, v₀)

/-- Upper-level iterate $\omega_k \in \mathbb{R}^m$ generated by the single-loop algorithm. -/
noncomputable def omegaIter : EuclideanSpace ℝ (Fin m) := (singleLoopIter f g α β ω₀ v₀ k).1

theorem omegaIter_def : omegaIter f g α β ω₀ v₀ k = (singleLoopIter f g α β ω₀ v₀ k).1 := rfl

/-- Lower-level iterate $v_k \in \mathbb{R}^n$ generated by the single-loop algorithm. -/
noncomputable def vIter : EuclideanSpace ℝ (Fin n) := (singleLoopIter f g α β ω₀ v₀ k).2

theorem vIter_def : vIter f g α β ω₀ v₀ k = (singleLoopIter f g α β ω₀ v₀ k).2 := rfl

@[simp, grind =] theorem omegaIter_zero : omegaIter f g α β ω₀ v₀ 0 = ω₀ := rfl

@[simp, grind =] theorem vIter_zero : vIter f g α β ω₀ v₀ 0 = v₀ := rfl

@[simp, grind =] theorem omegaIter_succ : omegaIter f g α β ω₀ v₀ (k + 1) =
    omegaIter f g α β ω₀ v₀ k -
      α • approxGrad f g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k) := by
  rw [omegaIter_def, singleLoopIter_succ, singleLoopStep_fst, ← omegaIter_def, ← vIter_def]

@[simp, grind =] theorem vIter_succ : vIter f g α β ω₀ v₀ (k + 1) =
    vIter f g α β ω₀ v₀ k -
      β • gradV g (omegaIter f g α β ω₀ v₀ k) (vIter f g α β ω₀ v₀ k) := by
  rw [vIter_def, singleLoopIter_succ, singleLoopStep_snd, ← omegaIter_def, ← vIter_def]

end Iterates

end AlgorithmDefs

/-! ### 3. Standing Bilevel Optimization Assumptions -/

section Assumptions

variable {m n : ℕ} (f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)

/-- Uniform $\mu_g$-strong convexity ($\mu_g > 0$) of $v \mapsto g(\omega, v)$ on $\mathbb{R}^n$. -/
def AssumptionLowerStrongly (μ_g : ℝ) : Prop := 0 < μ_g ∧ ∀ ω, StrongConvexOn Set.univ μ_g (g ω)

theorem assumptionLowerStrongly_def (μ_g : ℝ) :
    AssumptionLowerStrongly g μ_g = (0 < μ_g ∧ ∀ ω, StrongConvexOn Set.univ μ_g (g ω)) := rfl

@[simp, grind =] theorem assumptionLowerStrongly_iff (μ_g : ℝ) :
    AssumptionLowerStrongly g μ_g ↔ 0 < μ_g ∧ ∀ ω, StrongConvexOn Set.univ μ_g (g ω) := Iff.rfl

/-- Lower-level regularity combining uniform $\mu_g$-strong convexity of $g(\omega, \cdot)$ with
uniform $L_g$-Lipschitz continuity ($L_g > 0$) of $\nabla_v g(\omega, \cdot)$. -/
def AssumptionLower (μ_g L_g : ℝ) : Prop :=
  AssumptionLowerStrongly g μ_g ∧ 0 < L_g ∧
    ∀ ω v v', ‖gradV g ω v - gradV g ω v'‖ ≤ L_g * ‖v - v'‖

theorem assumptionLower_def (μ_g L_g : ℝ) : AssumptionLower g μ_g L_g =
    (AssumptionLowerStrongly g μ_g ∧ 0 < L_g ∧
      ∀ ω v v', ‖gradV g ω v - gradV g ω v'‖ ≤ L_g * ‖v - v'‖) := rfl

@[simp, grind =] theorem assumptionLower_iff (μ_g L_g : ℝ) : AssumptionLower g μ_g L_g ↔
    AssumptionLowerStrongly g μ_g ∧ 0 < L_g ∧
      ∀ ω v v', ‖gradV g ω v - gradV g ω v'‖ ≤ L_g * ‖v - v'‖ := Iff.rfl

/-- Upper-level regularity combining $\mu_f$-strong convexity ($\mu_f > 0$) of $f_*$ with
$H_\omega$-Lipschitz ($H_\omega \ge 0$) and $H_v$-Lipschitz ($H_v > 0$) smoothness of
$\tilde{\nabla} f$. -/
def AssumptionUpper (μ_f H_ω H_v : ℝ) : Prop :=
  0 < μ_f ∧ 0 ≤ H_ω ∧ 0 < H_v ∧ StrongConvexOn Set.univ μ_f (upperObj f g) ∧
    (∀ ω ω' v, ‖approxGrad f g ω v - approxGrad f g ω' v‖ ≤ H_ω * ‖ω - ω'‖) ∧
    ∀ ω v v', ‖approxGrad f g ω v - approxGrad f g ω v'‖ ≤ H_v * ‖v - v'‖

theorem assumptionUpper_def (μ_f H_ω H_v : ℝ) : AssumptionUpper f g μ_f H_ω H_v =
    (0 < μ_f ∧ 0 ≤ H_ω ∧ 0 < H_v ∧ StrongConvexOn Set.univ μ_f (upperObj f g) ∧
      (∀ ω ω' v, ‖approxGrad f g ω v - approxGrad f g ω' v‖ ≤ H_ω * ‖ω - ω'‖) ∧
      ∀ ω v v', ‖approxGrad f g ω v - approxGrad f g ω v'‖ ≤ H_v * ‖v - v'‖) := rfl

@[simp, grind =] theorem assumptionUpper_iff (μ_f H_ω H_v : ℝ) : AssumptionUpper f g μ_f H_ω H_v ↔
    0 < μ_f ∧ 0 ≤ H_ω ∧ 0 < H_v ∧ StrongConvexOn Set.univ μ_f (upperObj f g) ∧
      (∀ ω ω' v, ‖approxGrad f g ω v - approxGrad f g ω' v‖ ≤ H_ω * ‖ω - ω'‖) ∧
      ∀ ω v v', ‖approxGrad f g ω v - approxGrad f g ω v'‖ ≤ H_v * ‖v - v'‖ := Iff.rfl

/-- Uniform strict bound $\Vert \nabla_{\omega v}^2 g(\omega, v) \Vert < H$ ($H > 0$). -/
def AssumptionCrossHessianBound (H : ℝ) : Prop := 0 < H ∧ ∀ ω v, ‖hessOmegaV g ω v‖ < H

theorem assumptionCrossHessianBound_def (H : ℝ) :
    AssumptionCrossHessianBound g H = (0 < H ∧ ∀ ω v, ‖hessOmegaV g ω v‖ < H) := rfl

@[simp, grind =] theorem assumptionCrossHessianBound_iff (H : ℝ) :
    AssumptionCrossHessianBound g H ↔ 0 < H ∧ ∀ ω v, ‖hessOmegaV g ω v‖ < H := Iff.rfl

end Assumptions

/-! ### 4. Strong Convexity Optimality and Gradient Monotonicity on Euclidean Space -/

section StrongConvexity

/-- Global minimizers of a $\mu$-strongly convex function ($\mu > 0$) on $\mathbb{R}^d$ are
unique. -/
theorem isMinOn_univ_unique_of_strongConvexOn {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hμ : 0 < μ) (hsc : StrongConvexOn Set.univ μ h)
    (hx : IsMinOn h Set.univ x) (hy : IsMinOn h Set.univ y) : x = y := by
  by_contra hne
  have hmid : h ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < (1 / 2 : ℝ) * h x + (1 / 2 : ℝ) * h y := by
    simpa [smul_eq_mul] using (hsc.strictConvexOn hμ).2 (mem_univ x) (mem_univ y) hne
      (by positivity) (by positivity) (by ring)
  have hle_x : h x ≤ h ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := hx (mem_univ _)
  have hle_y : h y ≤ h ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := hy (mem_univ _)
  linarith

/-- Every $\mu$-strongly convex function ($\mu > 0$) on $\mathbb{R}^d$ has a unique global
minimizer. -/
theorem existsUnique_isMinOn_univ_of_strongConvexOn {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : ℝ} (hμ : 0 < μ) (hsc : StrongConvexOn Set.univ μ h) :
    ∃! x : EuclideanSpace ℝ (Fin d), IsMinOn h Set.univ x := by
  obtain ⟨x, hx⟩ := Optimization.Bilevel.exists_isMinOn_univ_of_strongConvexOn hμ hsc
  exact ⟨x, hx, fun y hy ↦ isMinOn_univ_unique_of_strongConvexOn hμ hsc hy hx⟩

/-- First-order paraboloid bound $h(x) + \langle \nabla h(x), y - x \rangle +
(\mu / 2)\Vert y - x\Vert^2 \le h(y)$ for differentiable $\mu$-strongly convex $h$. -/
theorem add_inner_gradient_le_of_strongConvexOn {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hd : Differentiable ℝ h) (hsc : StrongConvexOn Set.univ μ h)
    (x y : EuclideanSpace ℝ (Fin d)) :
    h x + ⟪gradient h x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ h y := by
  have hfd := hsc.add_add_le_of_hasFDerivWithinAt (mem_univ x) (mem_univ y)
    (hd x).hasFDerivAt.hasFDerivWithinAt
  rwa [inner_gradient_left]

/-- First-order optimality for differentiable $\mu$-strongly convex $h$ ($\mu > 0$): $x$ minimizes
$h$ on $\mathbb{R}^d$ iff $\nabla h(x) = 0$. -/
theorem isMinOn_univ_iff_gradient_eq_zero {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hμ : 0 < μ) (hd : Differentiable ℝ h)
    (hsc : StrongConvexOn Set.univ μ h) : IsMinOn h Set.univ x ↔ gradient h x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hgrad y _ ↦ ?_⟩
  · have hloc : IsLocalMin h x := Eventually.of_forall fun y ↦ hx (mem_univ y)
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    rw [toDual_gradient, hloc.hasFDerivAt_eq_zero (hd x).hasFDerivAt, map_zero]
  · have hpar := add_inner_gradient_le_of_strongConvexOn hd hsc x y
    rw [hgrad, inner_zero_left, add_zero] at hpar
    have hnonneg : 0 ≤ μ / 2 * ‖y - x‖ ^ 2 := by positivity
    change h x ≤ h y; linarith

/-- Strong monotonicity $\mu \Vert x - y\Vert^2 \le \langle \nabla h(x) - \nabla h(y), x - y\rangle$
of the gradient of a differentiable $\mu$-strongly convex function. -/
theorem strong_monotonicity_gradient {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    (hd : Differentiable ℝ h) (hsc : StrongConvexOn Set.univ μ h)
    (x y : EuclideanSpace ℝ (Fin d)) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪gradient h x - gradient h y, x - y⟫_ℝ := by
  have h1 := add_inner_gradient_le_of_strongConvexOn hd hsc x y
  have h2 := add_inner_gradient_le_of_strongConvexOn hd hsc y x
  rw [norm_sub_rev y x] at h1
  have hinner : ⟪gradient h x, y - x⟫_ℝ + ⟪gradient h y, x - y⟫_ℝ =
      -⟪gradient h x - gradient h y, x - y⟫_ℝ := by
    have hsub : y - x = -(x - y) := by abel
    rw [hsub, inner_neg_right, inner_sub_left]; ring
  linarith

/-- Full-modulus minimizer bound $\langle \nabla h(x), x^* - x\rangle \le -\mu \Vert x - x^*\Vert^2$
for differentiable $\mu$-strongly convex $h$ ($\mu > 0$). -/
theorem inner_gradient_min_sub_le_neg_mul {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    {x xStar : EuclideanSpace ℝ (Fin d)} (hμ : 0 < μ) (hd : Differentiable ℝ h)
    (hsc : StrongConvexOn Set.univ μ h) (hmin : IsMinOn h Set.univ xStar) :
    ⟪gradient h x, xStar - x⟫_ℝ ≤ -μ * ‖x - xStar‖ ^ 2 := by
  have hgrad0 : gradient h xStar = 0 := (isMinOn_univ_iff_gradient_eq_zero hμ hd hsc).1 hmin
  have hmon := strong_monotonicity_gradient hd hsc x xStar
  rw [hgrad0, sub_zero] at hmon
  have hneg : ⟪gradient h x, xStar - x⟫_ℝ = -⟪gradient h x, x - xStar⟫_ℝ := by
    have hsub : xStar - x = -(x - xStar) := by abel
    rw [hsub, inner_neg_right]
  linarith

/-- Half-modulus minimizer bound
$\langle \nabla h(x), x^* - x\rangle \le -(\mu / 2) \Vert x - x^*\Vert^2$ for differentiable
$\mu$-strongly convex $h$ ($\mu > 0$). -/
theorem inner_gradient_min_sub_le {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ} {μ : ℝ}
    {x xStar : EuclideanSpace ℝ (Fin d)} (hμ : 0 < μ) (hd : Differentiable ℝ h)
    (hsc : StrongConvexOn Set.univ μ h) (hmin : IsMinOn h Set.univ xStar) :
    ⟪gradient h x, xStar - x⟫_ℝ ≤ -(μ / 2) * ‖x - xStar‖ ^ 2 := by
  have hfull := inner_gradient_min_sub_le_neg_mul hμ hd hsc hmin (x := x)
  nlinarith [sq_nonneg ‖x - xStar‖]

variable {m n : ℕ} {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}

/-- Under `AssumptionLowerStrongly g μ_g`, `lowerSol g ω` minimizes $g(\omega, \cdot)$. -/
theorem isMinOn_lowerSol {μ_g : ℝ} (hLower : AssumptionLowerStrongly g μ_g)
    (ω : EuclideanSpace ℝ (Fin m)) : IsMinOn (g ω) Set.univ (lowerSol g ω) := by
  have hex := Optimization.Bilevel.exists_isMinOn_univ_of_strongConvexOn hLower.1 (hLower.2 ω)
  classical rw [lowerSol_def, dite_eq_left hex]; exact hex.choose_spec

/-- Under `AssumptionLowerStrongly g μ_g`, `lowerSol g ω = v` iff $v$ minimizes
$g(\omega, \cdot)$. -/
theorem lowerSol_eq_iff_isMinOn {μ_g : ℝ} (hLower : AssumptionLowerStrongly g μ_g)
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    lowerSol g ω = v ↔ IsMinOn (g ω) Set.univ v :=
  ⟨fun h ↦ h ▸ isMinOn_lowerSol hLower ω, fun hv ↦
    isMinOn_univ_unique_of_strongConvexOn hLower.1 (hLower.2 ω) (isMinOn_lowerSol hLower ω) hv⟩

/-- Stationarity $\nabla_v g(\omega, v_*(\omega)) = 0$ under `AssumptionLowerStrongly g μ_g`. -/
theorem gradV_lowerSol {μ_g : ℝ} {ω : EuclideanSpace ℝ (Fin m)} (hd : Differentiable ℝ (g ω))
    (hLower : AssumptionLowerStrongly g μ_g) : gradV g ω (lowerSol g ω) = 0 :=
  (isMinOn_univ_iff_gradient_eq_zero hLower.1 hd (hLower.2 ω)).1 (isMinOn_lowerSol hLower ω)

/-- Under differentiability and `AssumptionLowerStrongly g μ_g`, `lowerSol g ω = v` iff
$\nabla_v g(\omega, v) = 0$. -/
theorem lowerSol_eq_iff_gradV_eq_zero {μ_g : ℝ} {ω : EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin n)} (hd : Differentiable ℝ (g ω))
    (hLower : AssumptionLowerStrongly g μ_g) : lowerSol g ω = v ↔ gradV g ω v = 0 := by
  rw [lowerSol_eq_iff_isMinOn hLower, isMinOn_univ_iff_gradient_eq_zero hLower.1 hd (hLower.2 ω),
    gradV_def]

/-- Strong monotonicity of $\nabla_v g(\omega, \cdot)$ under `AssumptionLowerStrongly g μ_g`. -/
theorem strong_monotonicity_gradV {μ_g : ℝ} {ω : EuclideanSpace ℝ (Fin m)}
    (hd : Differentiable ℝ (g ω)) (hLower : AssumptionLowerStrongly g μ_g)
    (v v' : EuclideanSpace ℝ (Fin n)) :
    μ_g * ‖v - v'‖ ^ 2 ≤ ⟪gradV g ω v - gradV g ω v', v - v'⟫_ℝ :=
  strong_monotonicity_gradient hd (hLower.2 ω) v v'

/-- Full-modulus lower-level minimizer bound $\langle \nabla_v g(\omega, v), v_*(\omega) - v\rangle
\le -\mu_g \Vert v - v_*(\omega)\Vert^2$. -/
theorem inner_gradV_lowerSol_sub_le_neg_mul {μ_g : ℝ} {ω : EuclideanSpace ℝ (Fin m)}
    (hd : Differentiable ℝ (g ω)) (hLower : AssumptionLowerStrongly g μ_g)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪gradV g ω v, lowerSol g ω - v⟫_ℝ ≤ -μ_g * ‖v - lowerSol g ω‖ ^ 2 :=
  inner_gradient_min_sub_le_neg_mul hLower.1 hd (hLower.2 ω) (isMinOn_lowerSol hLower ω)

/-- Half-modulus lower-level minimizer bound $\langle \nabla_v g(\omega, v), v_*(\omega) - v\rangle
\le -(\mu_g / 2) \Vert v - v_*(\omega)\Vert^2$. -/
theorem inner_gradV_lowerSol_sub_le {μ_g : ℝ} {ω : EuclideanSpace ℝ (Fin m)}
    (hd : Differentiable ℝ (g ω)) (hLower : AssumptionLowerStrongly g μ_g)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪gradV g ω v, lowerSol g ω - v⟫_ℝ ≤ -(μ_g / 2) * ‖v - lowerSol g ω‖ ^ 2 :=
  inner_gradient_min_sub_le hLower.1 hd (hLower.2 ω) (isMinOn_lowerSol hLower ω)

/-- Under $\mu_f$-strong convexity ($\mu_f > 0$), `upperMin f g` minimizes `upperObj f g`. -/
theorem isMinOn_upperMin {μ_f : ℝ} (hμ : 0 < μ_f)
    (hsc : StrongConvexOn Set.univ μ_f (upperObj f g)) :
    IsMinOn (upperObj f g) Set.univ (upperMin f g) := by
  have hex := Optimization.Bilevel.exists_isMinOn_univ_of_strongConvexOn hμ hsc
  classical rw [upperMin_def, dite_eq_left hex]; exact hex.choose_spec

/-- Under $\mu_f$-strong convexity ($\mu_f > 0$), `upperMin f g = ω` iff $\omega$ minimizes
`upperObj f g`. -/
theorem upperMin_eq_iff_isMinOn {μ_f : ℝ} (hμ : 0 < μ_f)
    (hsc : StrongConvexOn Set.univ μ_f (upperObj f g)) (ω : EuclideanSpace ℝ (Fin m)) :
    upperMin f g = ω ↔ IsMinOn (upperObj f g) Set.univ ω :=
  ⟨fun h ↦ h ▸ isMinOn_upperMin hμ hsc,
    fun hω ↦ isMinOn_univ_unique_of_strongConvexOn hμ hsc (isMinOn_upperMin hμ hsc) hω⟩

/-- Stationarity $\nabla f_*(\omega^*) = 0$ under differentiability and $\mu_f$-strong convexity. -/
theorem gradient_upperObj_upperMin {μ_f : ℝ} (hμ : 0 < μ_f) (hd : Differentiable ℝ (upperObj f g))
    (hsc : StrongConvexOn Set.univ μ_f (upperObj f g)) :
    gradient (upperObj f g) (upperMin f g) = 0 :=
  (isMinOn_univ_iff_gradient_eq_zero hμ hd hsc).1 (isMinOn_upperMin hμ hsc)

/-- Under differentiability and $\mu_f$-strong convexity ($\mu_f > 0$), `upperMin f g = ω` iff
$\nabla f_*(\omega) = 0$. -/
theorem upperMin_eq_iff_gradient_eq_zero {μ_f : ℝ} (hμ : 0 < μ_f)
    (hd : Differentiable ℝ (upperObj f g)) (hsc : StrongConvexOn Set.univ μ_f (upperObj f g))
    (ω : EuclideanSpace ℝ (Fin m)) : upperMin f g = ω ↔ gradient (upperObj f g) ω = 0 := by
  rw [upperMin_eq_iff_isMinOn hμ hsc, isMinOn_univ_iff_gradient_eq_zero hμ hd hsc]

/-- Full-modulus upper-level minimizer bound
$\langle \nabla f_*(\omega), \omega^* - \omega\rangle \le -\mu_f \Vert \omega - \omega^*\Vert^2$. -/
theorem inner_gradient_upperObj_upperMin_sub_le_neg_mul {μ_f : ℝ} (hμ : 0 < μ_f)
    (hd : Differentiable ℝ (upperObj f g)) (hsc : StrongConvexOn Set.univ μ_f (upperObj f g))
    (ω : EuclideanSpace ℝ (Fin m)) :
    ⟪gradient (upperObj f g) ω, upperMin f g - ω⟫_ℝ ≤ -μ_f * ‖ω - upperMin f g‖ ^ 2 :=
  inner_gradient_min_sub_le_neg_mul hμ hd hsc (isMinOn_upperMin hμ hsc)

/-- Half-modulus upper-level minimizer bound $\langle \nabla f_*(\omega), \omega^* - \omega\rangle
\le -(\mu_f / 2) \Vert \omega - \omega^*\Vert^2$. -/
theorem inner_gradient_upperObj_upperMin_sub_le {μ_f : ℝ} (hμ : 0 < μ_f)
    (hd : Differentiable ℝ (upperObj f g)) (hsc : StrongConvexOn Set.univ μ_f (upperObj f g))
    (ω : EuclideanSpace ℝ (Fin m)) :
    ⟪gradient (upperObj f g) ω, upperMin f g - ω⟫_ℝ ≤ -(μ_f / 2) * ‖ω - upperMin f g‖ ^ 2 :=
  inner_gradient_min_sub_le hμ hd hsc (isMinOn_upperMin hμ hsc)

end StrongConvexity

/-! ### 5. Hessian Coercivity, Invertibility, and Implicit-Function Hypergradient Identity -/

section ImplicitHypergradient

variable {m n : ℕ} {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}

private lemma contDiff_slice_right {k : WithTop ℕ∞}
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiff ℝ k (Function.uncurry h)) (ω : EuclideanSpace ℝ (Fin m)) : ContDiff ℝ k (h ω) :=
  hh.comp (contDiff_const.prodMk contDiff_id)

private lemma differentiable_slice_right {k : WithTop ℕ∞} (hk : k ≠ 0)
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : ContDiff ℝ k (Function.uncurry h)) (ω : EuclideanSpace ℝ (Fin m)) :
    Differentiable ℝ (h ω) :=
  (contDiff_slice_right hh ω).differentiable hk

private lemma fderiv_slice_right_eq {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Differentiable ℝ (Function.uncurry h)) (ω : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (h ω) v = (fderiv ℝ (Function.uncurry h) (ω, v)).comp
      (.inr ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) := by
  change fderiv ℝ (Function.uncurry h ∘ fun v' ↦ (ω, v')) v = _
  exact ((hh (ω, v)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right ω v)).fderiv

private lemma fderiv_slice_left_eq {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Differentiable ℝ (Function.uncurry h)) (ω : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : fderiv ℝ (fun ω' ↦ h ω' v) ω =
      (fderiv ℝ (Function.uncurry h) (ω, v)).comp
        (.inl ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n))) := by
  change fderiv ℝ (Function.uncurry h ∘ fun ω' ↦ (ω', v)) ω = _
  exact ((hh (ω, v)).hasFDerivAt.comp ω (hasFDerivAt_prodMk_left ω v)).fderiv

private lemma contDiff_uncurry_gradV (hg : ContDiff ℝ 2 (Function.uncurry g)) :
    ContDiff ℝ 1 (Function.uncurry (gradV g)) := by
  let E₁ := EuclideanSpace ℝ (Fin m)
  let E₂ := EuclideanSpace ℝ (Fin n)
  let inrComp := (ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) ℝ).flip (.inr ℝ E₁ E₂)
  let dualSymm : (E₂ →L[ℝ] ℝ) →L[ℝ] E₂ :=
    (InnerProductSpace.toDual ℝ E₂).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp := (dualSymm.comp inrComp).contDiff.comp (hg.fderiv_right (m := 1) le_rfl)
  have heq : Function.uncurry (gradV g) =
      fun p : E₁ × E₂ ↦ dualSymm (inrComp (fderiv ℝ (Function.uncurry g) p)) := by
    ext p : 1
    apply (InnerProductSpace.toDual ℝ E₂).injective
    change InnerProductSpace.toDual ℝ E₂ (gradient (g p.1) p.2) = _
    rw [toDual_gradient, fderiv_slice_right_eq (hg.differentiable two_ne_zero) p.1 p.2]
    exact ((InnerProductSpace.toDual ℝ E₂).apply_symm_apply _).symm
  rwa [heq]

/-- Symmetry (self-adjointness) of `hessVV g ω v` when `(ω, v) ↦ g ω v` is $C^2$. -/
theorem isSelfAdjoint_hessVV (hg : ContDiff ℝ 2 (Function.uncurry g))
    (ω : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    IsSelfAdjoint (hessVV g ω v) := by
  let E₂ := EuclideanSpace ℝ (Fin n)
  let D : StrongDual ℝ E₂ →L[ℝ] E₂ :=
    (InnerProductSpace.toDual ℝ E₂).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hφ : ContDiff ℝ 2 (g ω) := contDiff_slice_right hg ω
  have hdf := (hφ.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero (x := v)
  have hgrad_eq : gradient (g ω) = D ∘ fderiv ℝ (g ω) := by
    ext v' : 1; apply (InnerProductSpace.toDual ℝ E₂).injective
    rw [toDual_gradient]; exact ((InnerProductSpace.toDual ℝ E₂).apply_symm_apply _).symm
  have hhess : hessVV g ω v = D.comp (fderiv ℝ (fderiv ℝ (g ω)) v) := by
    rw [hessVV_def]; change fderiv ℝ (gradient (g ω)) v = _; rw [hgrad_eq]
    exact (D.hasFDerivAt.comp v hdf.hasFDerivAt).fderiv
  have hsymm2 : IsSymmSndFDerivAt ℝ (g ω) v := hφ.contDiffAt.isSymmSndFDerivAt (by simp)
  refine LinearMap.IsSymmetric.isSelfAdjoint fun u w ↦ ?_
  change ⟪hessVV g ω v u, w⟫_ℝ = ⟪u, hessVV g ω v w⟫_ℝ
  rw [real_inner_comm (hessVV g ω v w) u, hhess, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ E₂).symm (fderiv ℝ (fderiv ℝ (g ω)) v u), w⟫_ℝ =
    ⟪(InnerProductSpace.toDual ℝ E₂).symm (fderiv ℝ (fderiv ℝ (g ω)) v w), u⟫_ℝ
  rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
  exact hsymm2.eq u w

/-- The Hilbert-space adjoint of `hessVV g ω v` equals `hessVV g ω v` under $C^2$ smoothness. -/
theorem adjoint_hessVV (hg : ContDiff ℝ 2 (Function.uncurry g)) (ω : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) :
    ContinuousLinearMap.adjoint (hessVV g ω v) = hessVV g ω v :=
  (isSelfAdjoint_hessVV hg ω v).adjoint_eq

/-- Coercivity $\mu_g \Vert u\Vert^2 \le \langle \nabla_{vv}^2 g(\omega, v) u, u\rangle$ under $C^2$
smoothness and `AssumptionLowerStrongly g μ_g`. -/
theorem coercive_hessVV {μ_g : ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (ω : EuclideanSpace ℝ (Fin m))
    (v u : EuclideanSpace ℝ (Fin n)) : μ_g * ‖u‖ ^ 2 ≤ ⟪hessVV g ω v u, u⟫_ℝ := by
  have hd_g : Differentiable ℝ (g ω) := differentiable_slice_right two_ne_zero hg ω
  have hgrad_c1 : ContDiff ℝ 1 (gradient (g ω)) :=
    (contDiff_uncurry_gradV hg).comp (contDiff_const.prodMk contDiff_id)
  have hfd : HasFDerivAt (gradient (g ω)) (hessVV g ω v) v :=
    (hgrad_c1.differentiable one_ne_zero v).hasFDerivAt
  have hline : HasDerivAt (gradient (g ω) ∘ fun t : ℝ ↦ v + t • u) (hessVV g ω v u) 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ v + t • u) u 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add v
      rwa [one_smul] at h1
    have hfd0 : HasFDerivAt (gradient (g ω)) (hessVV g ω v) (v + (0 : ℝ) • u) := by
      rw [zero_smul, add_zero]; exact hfd
    exact hfd0.comp_hasDerivAt (0 : ℝ) hpath
  have hslope_gt := (hasDerivAt_iff_tendsto_slope.1 hline).mono_left
    (nhdsWithin_mono 0 (s := Set.Ioi (0 : ℝ)) fun _ ht ↦ ne_of_gt ht)
  have hinner_tendsto :
      Tendsto (fun t : ℝ ↦ ⟪slope (gradient (g ω) ∘ fun t : ℝ ↦ v + t • u) 0 t, u⟫_ℝ)
        (𝓝[Set.Ioi 0] 0) (𝓝 ⟪hessVV g ω v u, u⟫_ℝ) :=
    Filter.Tendsto.inner hslope_gt tendsto_const_nhds
  refine ge_of_tendsto hinner_tendsto (eventually_nhdsWithin_iff.2 <| Eventually.of_forall ?_)
  intro t (ht : 0 < t)
  have hmon := strong_monotonicity_gradient hd_g (hLower.2 ω) (v + t • u) v
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, inner_smul_right] at hmon
  simp only [slope_def_module, Function.comp_apply, sub_zero, zero_smul, add_zero, inner_smul_left,
    RCLike.conj_to_real]
  rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos ht)]
  calc
    t ^ 2 * (μ_g * ‖u‖ ^ 2) = μ_g * (t * ‖u‖) ^ 2 := by ring
    _ ≤ t * ⟪gradient (g ω) (v + t • u) - gradient (g ω) v, u⟫_ℝ := hmon
    _ = t ^ 2 * (t⁻¹ * ⟪gradient (g ω) (v + t • u) - gradient (g ω) v, u⟫_ℝ) := by
      field_simp [ht.ne']

/-- Lower bound $\mu_g \Vert u\Vert \le \Vert \nabla_{vv}^2 g(\omega, v) u\Vert$ under $C^2$
smoothness and `AssumptionLowerStrongly g μ_g`. -/
theorem norm_hessVV_apply_ge {μ_g : ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (ω : EuclideanSpace ℝ (Fin m))
    (v u : EuclideanSpace ℝ (Fin n)) : μ_g * ‖u‖ ≤ ‖hessVV g ω v u‖ := by
  by_cases hu : u = 0
  · simp [hu]
  · refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 hu)
    calc
      (μ_g * ‖u‖) * ‖u‖ = μ_g * ‖u‖ ^ 2 := by ring
      _ ≤ ⟪hessVV g ω v u, u⟫_ℝ := coercive_hessVV hg hLower ω v u
      _ ≤ ‖hessVV g ω v u‖ * ‖u‖ := real_inner_le_norm _ _

/-- Invertibility of `hessVV g ω v` under $C^2$ smoothness and `AssumptionLowerStrongly g μ_g`. -/
theorem isInvertible_hessVV {μ_g : ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (ω : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : (hessVV g ω v).IsInvertible := by
  have hinj : Function.Injective (hessVV g ω v).toLinearMap := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have hge := norm_hessVV_apply_ge hg hLower ω v u
    have hzero : ‖hessVV g ω v u‖ = 0 := by
      change ‖(hessVV g ω v).toLinearMap u‖ = 0; rw [hu, norm_zero]
    exact norm_le_zero_iff.1 (by nlinarith [hLower.1])
  have hbij : Function.Bijective (hessVV g ω v).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  refine ⟨(LinearEquiv.ofBijective (hessVV g ω v).toLinearMap hbij).toContinuousLinearEquiv, ?_⟩
  ext u; rfl

/-- Operator-norm bound $\Vert [\nabla_{vv}^2 g(\omega, v)]^{-1}\Vert \le 1 / \mu_g$ under $C^2$
smoothness and `AssumptionLowerStrongly g μ_g`. -/
theorem norm_hessVV_inverse_le {μ_g : ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (ω : EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin n)) : ‖(hessVV g ω v).inverse‖ ≤ 1 / μ_g := by
  have hμ_pos : 0 < μ_g := hLower.1
  have hinv := isInvertible_hessVV hg hLower ω v
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hge := norm_hessVV_apply_ge hg hLower ω v ((hessVV g ω v).inverse w)
  rw [hinv.self_apply_inverse] at hge
  rwa [one_div_mul_eq_div, le_div_iff₀' hμ_pos]

/-- Strict Fréchet derivative $D v_*(\omega) = -[\nabla_{vv}^2 g(\omega, v_*(\omega))]^{-1} \circ
D_\omega (\nabla_v g)(\omega, v_*(\omega))$ via the bivariate implicit function theorem. -/
theorem hasStrictFDerivAt_lowerSol {μ_g : ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (ω : EuclideanSpace ℝ (Fin m)) :
    HasStrictFDerivAt (lowerSol g)
      (-(hessVV g ω (lowerSol g ω)).inverse ∘L
        fderiv ℝ (fun ω' ↦ gradV g ω' (lowerSol g ω)) ω) ω := by
  let E₁ := EuclideanSpace ℝ (Fin m)
  let E₂ := EuclideanSpace ℝ (Fin n)
  let v₀ : E₂ := lowerSol g ω
  have hΨ : ContDiff ℝ 1 (Function.uncurry (gradV g)) := contDiff_uncurry_gradV hg
  have hΨ_diff : Differentiable ℝ (Function.uncurry (gradV g)) := hΨ.differentiable one_ne_zero
  have hΨ_fderiv_cont := hΨ.continuous_fderiv one_ne_zero
  let f₁ : E₁ → E₂ → E₁ →L[ℝ] E₂ := fun ω' v' ↦
    (fderiv ℝ (Function.uncurry (gradV g)) (ω', v')).comp (.inl ℝ E₁ E₂)
  let f₂ : E₁ → E₂ → E₂ →L[ℝ] E₂ := fun ω' v' ↦
    (fderiv ℝ (Function.uncurry (gradV g)) (ω', v')).comp (.inr ℝ E₁ E₂)
  have hdf₁_all : ∀ p : E₁ × E₂, HasFDerivAt (gradV g · p.2) (f₁ p.1 p.2) p.1 := fun p ↦ by
    change HasFDerivAt (Function.uncurry (gradV g) ∘ fun ω' ↦ (ω', p.2)) (f₁ p.1 p.2) p.1
    exact (hΨ_diff p).hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
  have hdf₂_all : ∀ p : E₁ × E₂, HasFDerivAt (gradV g p.1 ·) (f₂ p.1 p.2) p.2 := fun p ↦ by
    change HasFDerivAt (Function.uncurry (gradV g) ∘ fun v' ↦ (p.1, v')) (f₂ p.1 p.2) p.2
    exact (hΨ_diff p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  have hf₁_eq : f₁ ω v₀ = fderiv ℝ (fun ω' ↦ gradV g ω' v₀) ω := (hdf₁_all (ω, v₀)).fderiv.symm
  have hf₂_eq : ∀ ω' v', f₂ ω' v' = hessVV g ω' v' := fun ω' v' ↦ (hdf₂_all (ω', v')).fderiv.symm
  have df₁ : ∀ᶠ p in 𝓝 (ω, v₀), HasFDerivAt (gradV g · p.2) (f₁ p.1 p.2) p.1 :=
    Eventually.of_forall hdf₁_all
  have df₂ : ∀ᶠ p in 𝓝 (ω, v₀), HasFDerivAt (gradV g p.1 ·) (f₂ p.1 p.2) p.2 :=
    Eventually.of_forall hdf₂_all
  have cf₁ : ContinuousAt (Function.uncurry f₁) (ω, v₀) :=
    (((ContinuousLinearMap.compL ℝ E₁ (E₁ × E₂) E₂).flip
      (.inl ℝ E₁ E₂)).continuous.comp hΨ_fderiv_cont).continuousAt
  have cf₂ : ContinuousAt (Function.uncurry f₂) (ω, v₀) :=
    (((ContinuousLinearMap.compL ℝ E₂ (E₁ × E₂) E₂).flip
      (.inr ℝ E₁ E₂)).continuous.comp hΨ_fderiv_cont).continuousAt
  have if₂u : (f₂ ω v₀).IsInvertible := hf₂_eq ω v₀ ▸ isInvertible_hessVV hg hLower ω v₀
  have hψ_deriv := hasStrictFDerivAt_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hψ_ev_zero := eventually_apply_implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u
  have hv₀_zero := gradV_lowerSol (differentiable_slice_right two_ne_zero hg ω) hLower
  have hloc_eq : lowerSol g =ᶠ[𝓝 ω] implicitFunctionOfBivariate df₁ df₂ cf₁ cf₂ if₂u := by
    filter_upwards [hψ_ev_zero] with ω' hω'
    exact (lowerSol_eq_iff_gradV_eq_zero (differentiable_slice_right two_ne_zero hg ω') hLower).2
      (hv₀_zero ▸ hω')
  rw [hf₁_eq, hf₂_eq] at hψ_deriv
  exact (hloc_eq.hasStrictFDerivAt_iff fun _ ↦ rfl).2 hψ_deriv

/-- Explicit Fréchet derivative formula for `lowerSol g`. -/
theorem fderiv_lowerSol {μ_g : ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (ω : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (lowerSol g) ω =
      -(hessVV g ω (lowerSol g ω)).inverse ∘L
        fderiv ℝ (fun ω' ↦ gradV g ω' (lowerSol g ω)) ω :=
  (hasStrictFDerivAt_lowerSol hg hLower ω).hasFDerivAt.fderiv

/-- Global Fréchet differentiability of `lowerSol g` under $C^2$ smoothness and
`AssumptionLowerStrongly g μ_g`. -/
theorem differentiable_lowerSol {μ_g : ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) : Differentiable ℝ (lowerSol g) :=
  fun ω ↦ (hasStrictFDerivAt_lowerSol hg hLower ω).hasFDerivAt.differentiableAt

/-- Adjoint differentiated optimality identity $(D v_*(\omega))^\dagger
\nabla_{vv}^2 g(\omega, v_*(\omega)) + \nabla_{\omega v}^2 g(\omega, v_*(\omega)) = 0$. -/
theorem adjoint_fderiv_lowerSol_comp_hessVV_add_hessOmegaV {μ_g : ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLowerStrongly g μ_g)
    (ω : EuclideanSpace ℝ (Fin m)) :
    (ContinuousLinearMap.adjoint (fderiv ℝ (lowerSol g) ω)).comp (hessVV g ω (lowerSol g ω)) +
      hessOmegaV g ω (lowerSol g ω) = 0 := by
  have hinv := isInvertible_hessVV hg hLower ω (lowerSol g ω)
  have hpre : (hessVV g ω (lowerSol g ω)).comp (fderiv ℝ (lowerSol g) ω) +
      fderiv ℝ (fun ω' ↦ gradient (g ω') (lowerSol g ω)) ω = 0 := by
    rw [fderiv_lowerSol hg hLower ω]; ext d; simp [gradV_def, hinv.self_apply_inverse]
  have hadj := congrArg ContinuousLinearMap.adjoint hpre
  rwa [map_add, map_zero, ContinuousLinearMap.adjoint_comp, adjoint_hessVV hg] at hadj

/-- Explicit formula $(D v_*(\omega))^\dagger =
-\nabla_{\omega v}^2 g(\omega, v_*(\omega)) [\nabla_{vv}^2 g(\omega, v_*(\omega))]^{-1}$. -/
theorem adjoint_fderiv_lowerSol {μ_g : ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (ω : EuclideanSpace ℝ (Fin m)) :
    ContinuousLinearMap.adjoint (fderiv ℝ (lowerSol g) ω) =
      -(hessOmegaV g ω (lowerSol g ω)).comp (hessVV g ω (lowerSol g ω)).inverse := by
  have hinv := isInvertible_hessVV hg hLower ω (lowerSol g ω)
  have hsub := eq_neg_of_add_eq_zero_left
    (adjoint_fderiv_lowerSol_comp_hessVV_add_hessOmegaV hg hLower ω)
  have hcomp := congrArg (fun T ↦ T.comp (hessVV g ω (lowerSol g ω)).inverse) hsub
  simpa [ContinuousLinearMap.comp_assoc, hinv.self_comp_inverse, ContinuousLinearMap.neg_comp]
    using hcomp

/-- Global differentiability of $f_*(\omega) = f(\omega, v_*(\omega))$ when $f$ is $C^1$, $g$ is
$C^2$, and `AssumptionLowerStrongly g μ_g` holds. -/
theorem differentiable_upperObj {μ_g : ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLowerStrongly g μ_g) :
    Differentiable ℝ (upperObj f g) := by
  change Differentiable ℝ (fun ω ↦ Function.uncurry f (ω, lowerSol g ω))
  exact (hf.differentiable one_ne_zero).comp
    (differentiable_id.prodMk (differentiable_lowerSol hg hLower))

/-- Chain-rule formula $\nabla f_*(\omega) = \nabla_\omega f(\omega, v_*(\omega)) +
(D v_*(\omega))^\dagger \nabla_v f(\omega, v_*(\omega))$. -/
theorem gradient_upperObj_chain_rule {μ_g : ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLowerStrongly g μ_g)
    (ω : EuclideanSpace ℝ (Fin m)) :
    gradient (upperObj f g) ω =
      gradOmega f ω (lowerSol g ω) +
        ContinuousLinearMap.adjoint (fderiv ℝ (lowerSol g) ω) (gradV f ω (lowerSol g ω)) := by
  let v₀ := lowerSol g ω
  have hf_diff : Differentiable ℝ (Function.uncurry f) := hf.differentiable one_ne_zero
  have hv_diff : Differentiable ℝ (lowerSol g) := differentiable_lowerSol hg hLower
  have hpair := (hasFDerivAt_id ω).prodMk (hv_diff ω).hasFDerivAt
  have hupper_fd : fderiv ℝ (upperObj f g) ω = (fderiv ℝ (Function.uncurry f) (ω, v₀)).comp
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prod (fderiv ℝ (lowerSol g) ω)) := by
    change fderiv ℝ (Function.uncurry f ∘ fun ω' ↦ (ω', lowerSol g ω')) ω = _
    exact ((hf_diff (ω, v₀)).hasFDerivAt.comp ω hpair).fderiv
  refine ext_inner_right ℝ fun d ↦ ?_
  rw [inner_gradient_left, hupper_fd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  have hsplit : (d, fderiv ℝ (lowerSol g) ω d) = (d, 0) + (0, fderiv ℝ (lowerSol g) ω d) := by
    ext <;> simp
  rw [hsplit, map_add, inner_add_left, ContinuousLinearMap.adjoint_inner_left]
  have hleft : fderiv ℝ (Function.uncurry f) (ω, v₀) (d, 0) = ⟪gradOmega f ω v₀, d⟫_ℝ := by
    rw [gradOmega_def, inner_gradient_left, fderiv_slice_left_eq hf_diff ω v₀]; rfl
  have hright : fderiv ℝ (Function.uncurry f) (ω, v₀) (0, fderiv ℝ (lowerSol g) ω d) =
      ⟪gradV f ω v₀, fderiv ℝ (lowerSol g) ω d⟫_ℝ := by
    rw [gradV_def, inner_gradient_left, fderiv_slice_right_eq hf_diff ω v₀]; rfl
  rw [hleft, hright]

/-- Exact implicit-function hypergradient identity
$\nabla f_*(\omega) = \tilde{\nabla} f(\omega, v_*(\omega))$. -/
theorem gradient_upperObj_eq_approxGrad {μ_g : ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLowerStrongly g μ_g)
    (ω : EuclideanSpace ℝ (Fin m)) :
    gradient (upperObj f g) ω = approxGrad f g ω (lowerSol g ω) := by
  rw [gradient_upperObj_chain_rule hf hg hLower ω, adjoint_fderiv_lowerSol hg hLower ω,
    neg_apply, ContinuousLinearMap.comp_apply, ← sub_eq_add_neg, approxGrad_def]

/-- Under $C^1$ smoothness of $f$, $C^2$ smoothness of $g$, `AssumptionLowerStrongly`, and
`AssumptionUpper`, $\nabla f_*(\omega^*) = 0$. -/
theorem gradient_upperObj_upperMin_of_assumptionUpper {μ_g μ_f H_ω H_v : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v) :
    gradient (upperObj f g) (upperMin f g) = 0 :=
  gradient_upperObj_upperMin hUpper.1 (differentiable_upperObj hf hg hLower) hUpper.2.2.2.1

/-- Under $C^1$ smoothness of $f$, $C^2$ smoothness of $g$, `AssumptionLowerStrongly`, and
`AssumptionUpper`, $\tilde{\nabla} f(\omega^*, v_*(\omega^*)) = 0$. -/
theorem approxGrad_upperMin_lowerSol {μ_g μ_f H_ω H_v : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v) :
    approxGrad f g (upperMin f g) (lowerSol g (upperMin f g)) = 0 := by
  rw [← gradient_upperObj_eq_approxGrad hf hg hLower (upperMin f g)]
  exact gradient_upperObj_upperMin_of_assumptionUpper hf hg hLower hUpper

/-- Full-modulus strong-convexity bound for $\tilde{\nabla} f(\omega, v_*(\omega))$ against
$\omega^* = \mathrm{upperMin}(f, g)$. -/
theorem inner_approxGrad_lowerSol_upperMin_sub_le_neg_mul {μ_g μ_f H_ω H_v : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (ω : EuclideanSpace ℝ (Fin m)) :
    ⟪approxGrad f g ω (lowerSol g ω), upperMin f g - ω⟫_ℝ ≤ -μ_f * ‖ω - upperMin f g‖ ^ 2 := by
  rw [← gradient_upperObj_eq_approxGrad hf hg hLower ω]
  exact inner_gradient_upperObj_upperMin_sub_le_neg_mul hUpper.1
    (differentiable_upperObj hf hg hLower) hUpper.2.2.2.1 ω

/-- Half-modulus strong-convexity bound for $\tilde{\nabla} f(\omega, v_*(\omega))$ against
$\omega^* = \mathrm{upperMin}(f, g)$. -/
theorem inner_approxGrad_lowerSol_upperMin_sub_le {μ_g μ_f H_ω H_v : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (ω : EuclideanSpace ℝ (Fin m)) :
    ⟪approxGrad f g ω (lowerSol g ω), upperMin f g - ω⟫_ℝ ≤
      -(μ_f / 2) * ‖ω - upperMin f g‖ ^ 2 := by
  rw [← gradient_upperObj_eq_approxGrad hf hg hLower ω]
  exact inner_gradient_upperObj_upperMin_sub_le hUpper.1
    (differentiable_upperObj hf hg hLower) hUpper.2.2.2.1 ω

end ImplicitHypergradient

/-! ### 6. Lipschitz Continuity of `lowerSol`, Unbounded Gradients, and Errata Witnesses -/

section LipschitzAndErrata

/-- Global $(H / \mu_g)$-Lipschitz continuity of $v_*(\cdot)$ under $C^2$ smoothness of $g$,
`AssumptionLowerStrongly g μ_g`, and `AssumptionCrossHessianBound g H`. -/
theorem lowerSol_lipschitz {m n : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ} {μ_g H : ℝ}
    (hg : ContDiff ℝ 2 (Function.uncurry g)) (hLower : AssumptionLowerStrongly g μ_g)
    (hCross : AssumptionCrossHessianBound g H) (ω ω' : EuclideanSpace ℝ (Fin m)) :
    ‖lowerSol g ω - lowerSol g ω'‖ ≤ (H / μ_g) * ‖ω - ω'‖ := by
  have hd : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin m))),
      DifferentiableAt ℝ (lowerSol g) z := fun z _ ↦ differentiable_lowerSol hg hLower z
  have hbound : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin m))),
      ‖fderiv ℝ (lowerSol g) z‖ ≤ H / μ_g := fun z _ ↦ by
    rw [fderiv_lowerSol hg hLower z, norm_neg]
    have hcomp := ContinuousLinearMap.opNorm_comp_le (hessVV g z (lowerSol g z)).inverse
      (fderiv ℝ (fun ω'' ↦ gradV g ω'' (lowerSol g z)) z)
    have hinv_le := norm_hessVV_inverse_le hg hLower z (lowerSol g z)
    have hcross_le : ‖fderiv ℝ (fun ω'' ↦ gradV g ω'' (lowerSol g z)) z‖ ≤ H := by
      change ‖fderiv ℝ (fun ω'' ↦ gradient (g ω'') (lowerSol g z)) z‖ ≤ H
      rw [← norm_hessOmegaV g z (lowerSol g z)]; exact (hCross.2 z (lowerSol g z)).le
    have hμ_pos : 0 < μ_g := hLower.1
    exact hcomp.trans <| (mul_le_mul hinv_le hcross_le (norm_nonneg _) (by positivity)).trans_eq
      (one_div_mul_eq_div μ_g H)
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le hd hbound (mem_univ ω) (mem_univ ω')

/-- On a nonzero Euclidean space $\mathbb{R}^m$ ($m \ge 1$), no differentiable $\mu_f$-strongly
convex function ($\mu_f > 0$) has a uniformly bounded gradient. -/
theorem not_bddAbove_norm_gradient_of_strongConvexOn {m : ℕ} [NeZero m]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} {μ_f : ℝ}
    (hμ : 0 < μ_f) (hd : Differentiable ℝ h) (hsc : StrongConvexOn Set.univ μ_f h) :
    ¬ ∃ B : ℝ, ∀ ω : EuclideanSpace ℝ (Fin m), ‖gradient h ω‖ ≤ B := by
  rintro ⟨B, hB⟩
  have hB0 : 0 ≤ B := (norm_nonneg (gradient h 0)).trans (hB 0)
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, NeZero.pos m⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let t : ℝ := (2 * B + 1) / μ_f
  have ht_pos : 0 < t := by positivity
  let ω : EuclideanSpace ℝ (Fin m) := t • e₀
  have hnorm_ω : ‖ω‖ = t := by rw [norm_smul, he₀, mul_one, Real.norm_of_nonneg ht_pos.le]
  have hmon := strong_monotonicity_gradient hd hsc ω 0
  rw [sub_zero, hnorm_ω] at hmon
  have hcs : ⟪gradient h ω - gradient h 0, ω⟫_ℝ ≤ (2 * B) * t :=
    (real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hB ω) (hB 0)))
        (norm_nonneg ω)).trans_eq (by rw [hnorm_ω]; ring)
  have hlin : μ_f * t ≤ 2 * B := le_of_mul_le_mul_right
    ((by ring : (μ_f * t) * t = μ_f * t ^ 2).trans_le (hmon.trans hcs)) ht_pos
  have hmu_t : μ_f * t = 2 * B + 1 := mul_div_cancel₀ (2 * B + 1) hμ.ne'
  linarith

/-- On $\mathbb{R}^d$ ($d \ge 1$) with $\mu > 0$, no $G : \mathbb{R}^d \to \mathbb{R}^d$ satisfies
$\langle G(x), y - x\rangle \le -(\mu / 2) \Vert x - y\Vert^2$ simultaneously for all $(x, y)$. -/
theorem not_exists_all_pairs_strong_convex_ineq {d : ℕ} [NeZero d] {μ : ℝ} (hμ : 0 < μ) :
    ¬ ∃ G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ∀ x y : EuclideanSpace ℝ (Fin d), ⟪G x, y - x⟫_ℝ ≤ -(μ / 2) * ‖x - y‖ ^ 2 := by
  rintro ⟨G, hG⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have h1 := hG 0 e₀; have h2 := hG 0 (-e₀)
  simp only [sub_zero, zero_sub, norm_neg, he₀, one_pow, mul_one, inner_neg_right] at h1 h2
  linarith

/-- Concrete quadratic upper objective $f(\omega, v) = \frac{1}{2}\Vert\omega\Vert^2 +
\frac{1}{2}\Vert v\Vert^2$ on $\mathbb{R}^1 \times \mathbb{R}^1$. -/
noncomputable def errataQuadraticF (ω v : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖ω‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2

theorem errataQuadraticF_def (ω v : EuclideanSpace ℝ (Fin 1)) :
    errataQuadraticF ω v = (1 / 2 : ℝ) * ‖ω‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2 := rfl

/-- Concrete quadratic lower objective $g(\omega, v) = \frac{1}{2}\Vert v\Vert^2$ on
$\mathbb{R}^1 \times \mathbb{R}^1$. -/
noncomputable def errataQuadraticG :
    EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2

theorem errataQuadraticG_def (ω v : EuclideanSpace ℝ (Fin 1)) :
    errataQuadraticG ω v = (1 / 2 : ℝ) * ‖v‖ ^ 2 := rfl

private lemma gradient_half_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x = x := by
  have hfd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  refine ext_inner_right ℝ fun y ↦ ?_; rw [inner_gradient_left, hfd.fderiv]; simp

private lemma strongConvexOn_half_norm_sq (d : ℕ) :
    StrongConvexOn Set.univ 1 (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hzero : (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 - 1 / (2 : ℝ) * ‖z‖ ^ 2) =
      fun _ ↦ (0 : ℝ) := by ext z; ring
  rw [hzero]; exact convexOn_const 0 convex_univ

/-- The quadratic bilevel problem `(errataQuadraticF, errataQuadraticG)` on
$\mathbb{R}^1 \times \mathbb{R}^1$ is $C^2$ and satisfies `AssumptionLower` with
$(\mu_g, L_g) = (1, 1)$, `AssumptionUpper` with $(\mu_f, H_\omega, H_v) = (1, 1, 1)$, and
`AssumptionCrossHessianBound` with $H = 1$, while refuting both literal all-pairs parenthetical
inequalities. -/
theorem errata_quadratic_satisfies_assumptions_and_refutes_all_pairs :
    ContDiff ℝ 2 (Function.uncurry errataQuadraticF) ∧
      ContDiff ℝ 2 (Function.uncurry errataQuadraticG) ∧
      AssumptionLower errataQuadraticG 1 1 ∧
      AssumptionUpper errataQuadraticF errataQuadraticG 1 1 1 ∧
      AssumptionCrossHessianBound errataQuadraticG 1 ∧
      (¬ ∀ ω v v' : EuclideanSpace ℝ (Fin 1),
          ⟪gradV errataQuadraticG ω v, v' - v⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖v - v'‖ ^ 2) ∧
      (¬ ∀ ω ω' : EuclideanSpace ℝ (Fin 1),
          ⟪gradient (upperObj errataQuadraticF errataQuadraticG) ω, ω' - ω⟫_ℝ ≤
            -(1 / 2 : ℝ) * ‖ω - ω'‖ ^ 2) := by
  have hcf : ContDiff ℝ 2 (Function.uncurry errataQuadraticF) :=
    (contDiff_const.mul (contDiff_fst.norm_sq ℝ)).add (contDiff_const.mul (contDiff_snd.norm_sq ℝ))
  have hcg : ContDiff ℝ 2 (Function.uncurry errataQuadraticG) :=
    contDiff_const.mul (contDiff_snd.norm_sq ℝ)
  have hgradV_g : ∀ ω v, gradV errataQuadraticG ω v = v := fun _ v ↦ gradient_half_norm_sq v
  have hgradOmega_f : ∀ ω v, gradOmega errataQuadraticF ω v = ω := fun ω v ↦ by
    rw [gradOmega_def]
    have hfd : HasFDerivAt (fun ω' : EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * ‖ω'‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2) ((1 / 2 : ℝ) • (2 • innerSL ℝ ω)) ω := by
      simpa using ((hasStrictFDerivAt_norm_sq ω).hasFDerivAt.const_mul (1 / 2 : ℝ)).add_const
        ((1 / 2 : ℝ) * ‖v‖ ^ 2)
    refine ext_inner_right ℝ fun y ↦ ?_
    change ⟪gradient (fun ω' ↦ (1 / 2 : ℝ) * ‖ω'‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2) ω, y⟫_ℝ = ⟪ω, y⟫_ℝ
    rw [inner_gradient_left, hfd.fderiv]; simp
  have hhessOV_g : ∀ ω v, hessOmegaV errataQuadraticG ω v = 0 := fun ω v ↦ by
    rw [hessOmegaV_def]
    have hconst : (fun ω' : EuclideanSpace ℝ (Fin 1) ↦ gradient (errataQuadraticG ω') v) =
        fun _ ↦ v := funext fun _ ↦ gradient_half_norm_sq v
    rw [hconst, fderiv_const_apply, map_zero]
  have happrox : ∀ ω v, approxGrad errataQuadraticF errataQuadraticG ω v = ω := fun ω v ↦ by
    rw [approxGrad_def, hgradOmega_f, hhessOV_g, zero_apply, sub_zero]
  have hlower_strong : AssumptionLowerStrongly errataQuadraticG 1 :=
    ⟨zero_lt_one, fun _ ↦ strongConvexOn_half_norm_sq 1⟩
  have hlower : AssumptionLower errataQuadraticG 1 1 :=
    ⟨hlower_strong, zero_lt_one, fun ω v v' ↦ by rw [hgradV_g, hgradV_g, one_mul]⟩
  have hlowerSol_g : ∀ ω, lowerSol errataQuadraticG ω = 0 := fun ω ↦ by
    rw [lowerSol_eq_iff_gradV_eq_zero (differentiable_slice_right two_ne_zero hcg ω) hlower_strong,
      hgradV_g]
  have hupperObj_eq : upperObj errataQuadraticF errataQuadraticG =
      fun ω ↦ (1 / 2 : ℝ) * ‖ω‖ ^ 2 := by
    ext ω; simp [upperObj_apply, hlowerSol_g, errataQuadraticF_def]
  have hupper : AssumptionUpper errataQuadraticF errataQuadraticG 1 1 1 :=
    ⟨zero_lt_one, zero_le_one, zero_lt_one, hupperObj_eq ▸ strongConvexOn_half_norm_sq 1,
      fun ω ω' v ↦ by rw [happrox, happrox, one_mul],
      fun ω v v' ↦ by rw [happrox, happrox, sub_self, norm_zero, one_mul]; exact norm_nonneg _⟩
  have hcross : AssumptionCrossHessianBound errataQuadraticG 1 :=
    ⟨zero_lt_one, fun ω v ↦ by rw [hhessOV_g, norm_zero]; exact zero_lt_one⟩
  have hrefute_g : ¬ ∀ ω v v' : EuclideanSpace ℝ (Fin 1),
      ⟪gradV errataQuadraticG ω v, v' - v⟫_ℝ ≤ -(1 / 2 : ℝ) * ‖v - v'‖ ^ 2 := fun hall ↦
    not_exists_all_pairs_strong_convex_ineq (d := 1) zero_lt_one
      ⟨gradV errataQuadraticG 0, fun v v' ↦ hall 0 v v'⟩
  have hrefute_f : ¬ ∀ ω ω' : EuclideanSpace ℝ (Fin 1),
      ⟪gradient (upperObj errataQuadraticF errataQuadraticG) ω, ω' - ω⟫_ℝ ≤
        -(1 / 2 : ℝ) * ‖ω - ω'‖ ^ 2 := fun hall ↦
    not_exists_all_pairs_strong_convex_ineq (d := 1) zero_lt_one
      ⟨gradient (upperObj errataQuadraticF errataQuadraticG), hall⟩
  exact ⟨hcf, hcg, hlower, hupper, hcross, hrefute_g, hrefute_f⟩

end LipschitzAndErrata

end Papers.arxiv_2412_00659
