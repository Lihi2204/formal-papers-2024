module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Motahareh Sohrabi, Juan Ramirez, Tianyue H.
   Zhang, Simon Lacoste-Julien, Jose Gallego-Posada, "On PI Controllers for Updating Lagrange
   Multipliers in Constrained Optimization", arXiv:2406.04558 (v1),
   https://arxiv.org/abs/2406.04558v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Constrained Optimization, Lagrangians, GDA Dynamics, and Dual Restarts

Formalization of Section 3 of Sohrabi et al.,
*On PI Controllers for Updating Lagrange Multipliers in Constrained Optimization*
(`arXiv:2406.04558v1`), under standard Lean axioms:

1. **Constrained optimization problem**: `ConstrainedOptProblem` (`g(x) ≤ 0`, `h(x) = 0`),
   feasibility (`IsFeasible`, `feasibleSet`), and canonical bridge `toNonlinearProgram` to
   `Optimization.NonlinearProgram`.
2. **Lagrangians & saddle points**: split (`lagrangianSplit`) and stacked (`stackedCon`,
   `lagrangian`) Lagrangians, `IsSaddlePoint`, equivalence with constrained optimality and
   complementary slackness (`isSaddlePoint_implies_feasible_and_min`,
   `isSaddlePoint_of_feasible_min_lagrangian`), and KKT characterization
   (`isKKTPoint_toNonlinearProgram_iff`).
3. **Transpose Jacobian & Lagrangian gradients**: `transposeJacobian`, `gradient_lagrangianSplit`,
   `gradient_lagrangian_eq_add_jacobian_mulVec`, and dual affine derivatives
   (`hasFDerivAt_lagrangian_dual`, `hasGradientAt_lagrangian_dual`).
4. **Simultaneous & alternating GDA**: non-negative orthant projection `projNonneg`, `simGDAStep`,
   `simGDASeq`, `altGDAStep`, `altGDASeq` (using the updated multiplier $\theta_{t+1}$ in the
   primal step rather than the typographical $\theta_t$ in the expanded equation), and dual
   non-negativity.
5. **Dual restarts**: `dualRestart`, non-negativity, preservation on active constraints, and
   game-theoretic best-response optimality (`dualRestart_best_response`).
6. **Non-degenerate witness**: explicit strictly convex quadratic program on
   `EuclideanSpace ℝ (Fin 2)` with active inequality and equality constraints, global saddle
   point, KKT/LICQ certificates, and an explicit alternating GDA step.
-/

public section

namespace Papers.arxiv_2406_04558

open Filter Set
open scoped BigOperators Gradient InnerProductSpace Matrix

/-! ### 1. Constrained Optimization Problems and Bridge to `NonlinearProgram` -/

section Problem

/-- A constrained optimization problem $\min_x f(x)$ subject to $g(x) \le 0$ (`ineqCon`) and
$h(x) = 0$ (`eqCon`). -/
@[ext]
structure ConstrainedOptProblem (E ιIneq ιEq : Type*) where
  /-- Objective function $f$. -/
  obj : E → ℝ
  /-- Inequality constraint functions $g$ (`g x j ≤ 0`). -/
  ineqCon : E → ιIneq → ℝ
  /-- Equality constraint functions $h$ (`h x i = 0`). -/
  eqCon : E → ιEq → ℝ

namespace ConstrainedOptProblem

variable {E ιIneq ιEq : Type*}

/-- Canonical conversion to `Optimization.NonlinearProgram` by flipping inequality signs so that
`g(x) ≤ 0` corresponds to `0 ≤ -g(x)`. -/
def toNonlinearProgram (P : ConstrainedOptProblem E ιIneq ιEq) :
    Optimization.NonlinearProgram E ιEq ιIneq where
  obj := P.obj
  eqCon i x := P.eqCon x i
  ineqCon j x := -P.ineqCon x j

/-- Definitional unfolding of `ConstrainedOptProblem.toNonlinearProgram`. -/
theorem toNonlinearProgram_def (P : ConstrainedOptProblem E ιIneq ιEq) :
    P.toNonlinearProgram =
      ⟨P.obj, fun i x ↦ P.eqCon x i, fun j x ↦ -P.ineqCon x j⟩ := by rfl

@[simp, grind =] theorem toNonlinearProgram_obj (P : ConstrainedOptProblem E ιIneq ιEq) :
    P.toNonlinearProgram.obj = P.obj := by rfl

@[simp, grind =] theorem toNonlinearProgram_eqCon (P : ConstrainedOptProblem E ιIneq ιEq)
    (i : ιEq) (x : E) : P.toNonlinearProgram.eqCon i x = P.eqCon x i := by rfl

@[simp, grind =] theorem toNonlinearProgram_ineqCon (P : ConstrainedOptProblem E ιIneq ιEq)
    (j : ιIneq) (x : E) : P.toNonlinearProgram.ineqCon j x = -P.ineqCon x j := by rfl

/-- Feasibility predicate: `P.ineqCon x j ≤ 0` for all `j` and `P.eqCon x i = 0` for all `i`. -/
def IsFeasible (P : ConstrainedOptProblem E ιIneq ιEq) (x : E) : Prop :=
  (∀ j, P.ineqCon x j ≤ 0) ∧ (∀ i, P.eqCon x i = 0)

/-- Definitional unfolding of `ConstrainedOptProblem.IsFeasible`. -/
theorem isFeasible_def (P : ConstrainedOptProblem E ιIneq ιEq) (x : E) :
    P.IsFeasible x = ((∀ j, P.ineqCon x j ≤ 0) ∧ (∀ i, P.eqCon x i = 0)) := by rfl

@[simp, grind =] theorem isFeasible_iff (P : ConstrainedOptProblem E ιIneq ιEq) (x : E) :
    P.IsFeasible x ↔ (∀ j, P.ineqCon x j ≤ 0) ∧ (∀ i, P.eqCon x i = 0) := by rfl

/-- The feasible set `{x | P.IsFeasible x}` of `P`. -/
def feasibleSet (P : ConstrainedOptProblem E ιIneq ιEq) : Set E := {x | P.IsFeasible x}

/-- Definitional unfolding of `ConstrainedOptProblem.feasibleSet`. -/
theorem feasibleSet_def (P : ConstrainedOptProblem E ιIneq ιEq) :
    P.feasibleSet = {x | P.IsFeasible x} := by rfl

@[simp, grind =] theorem mem_feasibleSet_iff (P : ConstrainedOptProblem E ιIneq ιEq) {x : E} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := by rfl

/-- Equivalence between feasibility of `P` and feasibility of `P.toNonlinearProgram`. -/
theorem isFeasible_iff_nonlinearProgram (P : ConstrainedOptProblem E ιIneq ιEq) (x : E) :
    P.IsFeasible x ↔ P.toNonlinearProgram.IsFeasible x := by
  simp only [isFeasible_iff, Optimization.NonlinearProgram.isFeasible_iff,
    toNonlinearProgram_eqCon, toNonlinearProgram_ineqCon, neg_nonneg]
  exact and_comm

/-- Equality of feasible sets for `P` and `P.toNonlinearProgram`. -/
theorem feasibleSet_eq_nonlinearProgram (P : ConstrainedOptProblem E ιIneq ιEq) :
    P.feasibleSet = P.toNonlinearProgram.feasibleSet := by
  ext x
  exact P.isFeasible_iff_nonlinearProgram x

end ConstrainedOptProblem

end Problem

/-! ### 2. Lagrangians, Saddle Points, and KKT Equivalence -/

section Lagrangians

namespace ConstrainedOptProblem

section Defs
variable {E ιIneq ιEq : Type*} [Fintype ιIneq] [Fintype ιEq]

/-- Split Lagrangian $\mathcal{L}(x, \lambda, \mu) = f(x) + \lambda^\top g(x) +
\mu^\top h(x)$. -/
def lagrangianSplit (P : ConstrainedOptProblem E ιIneq ιEq) (x : E)
    (lam : ιIneq → ℝ) (mu : ιEq → ℝ) : ℝ :=
  P.obj x + (∑ j, lam j * P.ineqCon x j) + (∑ i, mu i * P.eqCon x i)

/-- Definitional unfolding of `ConstrainedOptProblem.lagrangianSplit`. -/
theorem lagrangianSplit_def (P : ConstrainedOptProblem E ιIneq ιEq) :
    P.lagrangianSplit = fun x lam mu ↦
      P.obj x + (∑ j, lam j * P.ineqCon x j) + (∑ i, mu i * P.eqCon x i) := by rfl

@[simp, grind =] theorem lagrangianSplit_apply (P : ConstrainedOptProblem E ιIneq ιEq) (x : E)
    (lam : ιIneq → ℝ) (mu : ιEq → ℝ) :
    P.lagrangianSplit x lam mu =
      P.obj x + (∑ j, lam j * P.ineqCon x j) + (∑ i, mu i * P.eqCon x i) := by rfl

/-- Bridge between `lagrangianSplit` and `Optimization.NonlinearProgram.lagrangian` via sign
negation on equality multipliers. -/
theorem lagrangianSplit_eq_nonlinearProgram (P : ConstrainedOptProblem E ιIneq ιEq) (x : E)
    (lam : ιIneq → ℝ) (mu : ιEq → ℝ) :
    P.lagrangianSplit x lam mu = P.toNonlinearProgram.lagrangian x (-mu) lam := by
  simp only [lagrangianSplit_apply, Optimization.NonlinearProgram.lagrangian_apply,
    toNonlinearProgram_obj, toNonlinearProgram_eqCon, toNonlinearProgram_ineqCon, Pi.neg_apply,
    neg_mul, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  ring

end Defs

section Stacked
variable {E ιIneq ιEq : Type*}

/-- Stacked constraint vector $c(x) = [g(x), h(x)]^\top$ indexed by `ιIneq ⊕ ιEq`. -/
def stackedCon (P : ConstrainedOptProblem E ιIneq ιEq) (x : E) : ιIneq ⊕ ιEq → ℝ :=
  Sum.elim (P.ineqCon x) (P.eqCon x)

/-- Definitional unfolding of `ConstrainedOptProblem.stackedCon`. -/
theorem stackedCon_def (P : ConstrainedOptProblem E ιIneq ιEq) :
    P.stackedCon = fun x ↦ Sum.elim (P.ineqCon x) (P.eqCon x) := by rfl

@[simp, grind =] theorem stackedCon_apply (P : ConstrainedOptProblem E ιIneq ιEq) (x : E) :
    P.stackedCon x = Sum.elim (P.ineqCon x) (P.eqCon x) := by rfl

/-- Inequality block evaluation of `stackedCon`. -/
theorem stackedCon_apply_inl (P : ConstrainedOptProblem E ιIneq ιEq) (x : E) (j : ιIneq) :
    P.stackedCon x (Sum.inl j) = P.ineqCon x j := by rfl

/-- Equality block evaluation of `stackedCon`. -/
theorem stackedCon_apply_inr (P : ConstrainedOptProblem E ιIneq ιEq) (x : E) (i : ιEq) :
    P.stackedCon x (Sum.inr i) = P.eqCon x i := by rfl

end Stacked

section UnifiedLagrangian
variable {E ιIneq ιEq : Type*} [Fintype ιIneq] [Fintype ιEq]

/-- Unified Lagrangian $\mathcal{L}(x, \theta) = f(x) + \theta^\top c(x)$. -/
def lagrangian (P : ConstrainedOptProblem E ιIneq ιEq) (x : E)
    (theta : ιIneq ⊕ ιEq → ℝ) : ℝ :=
  P.obj x + ∑ k, theta k * P.stackedCon x k

/-- Definitional unfolding of `ConstrainedOptProblem.lagrangian`. -/
theorem lagrangian_def (P : ConstrainedOptProblem E ιIneq ιEq) :
    P.lagrangian = fun x theta ↦ P.obj x + ∑ k, theta k * P.stackedCon x k := by rfl

@[simp, grind =] theorem lagrangian_apply (P : ConstrainedOptProblem E ιIneq ιEq) (x : E)
    (theta : ιIneq ⊕ ιEq → ℝ) :
    P.lagrangian x theta = P.obj x + ∑ k, theta k * P.stackedCon x k := by rfl

/-- Decomposition of the unified Lagrangian on `Sum.elim lam mu` into `lagrangianSplit`. -/
theorem lagrangian_sum_elim (P : ConstrainedOptProblem E ιIneq ιEq) (x : E)
    (lam : ιIneq → ℝ) (mu : ιEq → ℝ) :
    P.lagrangian x (Sum.elim lam mu) = P.lagrangianSplit x lam mu := by
  simp only [lagrangian_apply, lagrangianSplit_apply, stackedCon_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, add_assoc]

/-- Decomposition of `P.lagrangian x theta` into split multipliers `theta ∘ Sum.inl` and
`theta ∘ Sum.inr`. -/
theorem lagrangian_eq_lagrangianSplit (P : ConstrainedOptProblem E ιIneq ιEq) (x : E)
    (theta : ιIneq ⊕ ιEq → ℝ) :
    P.lagrangian x theta = P.lagrangianSplit x (theta ∘ Sum.inl) (theta ∘ Sum.inr) := by
  simp only [lagrangian_apply, lagrangianSplit_apply, stackedCon_apply, Fintype.sum_sum_type,
    Function.comp_apply, Sum.elim_inl, Sum.elim_inr, add_assoc]

/-- Saddle point predicate for the min-max Lagrangian game: `(xStar, lamStar, muStar)`
satisfies `0 ≤ lamStar`, minimizes `lagrangianSplit · lamStar muStar` in `x`, and maximizes
`lagrangianSplit xStar · ·` over `lam ≥ 0` and unconstrained `mu`. -/
def IsSaddlePoint (P : ConstrainedOptProblem E ιIneq ιEq) (xStar : E)
    (lamStar : ιIneq → ℝ) (muStar : ιEq → ℝ) : Prop :=
  (∀ j, 0 ≤ lamStar j) ∧
  (∀ x, P.lagrangianSplit xStar lamStar muStar ≤ P.lagrangianSplit x lamStar muStar) ∧
  (∀ lam mu, (∀ j, 0 ≤ lam j) →
    P.lagrangianSplit xStar lam mu ≤ P.lagrangianSplit xStar lamStar muStar)

/-- Definitional unfolding of `ConstrainedOptProblem.IsSaddlePoint`. -/
theorem isSaddlePoint_def (P : ConstrainedOptProblem E ιIneq ιEq) (xStar : E)
    (lamStar : ιIneq → ℝ) (muStar : ιEq → ℝ) :
    P.IsSaddlePoint xStar lamStar muStar =
      ((∀ j, 0 ≤ lamStar j) ∧
        (∀ x, P.lagrangianSplit xStar lamStar muStar ≤ P.lagrangianSplit x lamStar muStar) ∧
        (∀ lam mu, (∀ j, 0 ≤ lam j) →
          P.lagrangianSplit xStar lam mu ≤ P.lagrangianSplit xStar lamStar muStar)) := by rfl

@[simp, grind =] theorem isSaddlePoint_iff (P : ConstrainedOptProblem E ιIneq ιEq) (xStar : E)
    (lamStar : ιIneq → ℝ) (muStar : ιEq → ℝ) :
    P.IsSaddlePoint xStar lamStar muStar ↔
      (∀ j, 0 ≤ lamStar j) ∧
      (∀ x, P.lagrangianSplit xStar lamStar muStar ≤ P.lagrangianSplit x lamStar muStar) ∧
      (∀ lam mu, (∀ j, 0 ≤ lam j) →
        P.lagrangianSplit xStar lam mu ≤ P.lagrangianSplit xStar lamStar muStar) := by rfl

/-- Every saddle point of the Lagrangian is feasible, satisfies complementary slackness, and
globally minimizes the objective over the feasible set. -/
theorem isSaddlePoint_implies_feasible_and_min {P : ConstrainedOptProblem E ιIneq ιEq}
    {xStar : E} {lamStar : ιIneq → ℝ} {muStar : ιEq → ℝ}
    (hs : P.IsSaddlePoint xStar lamStar muStar) :
    P.IsFeasible xStar ∧
      (∀ j, lamStar j * P.ineqCon xStar j = 0) ∧
      (∀ x, P.IsFeasible x → P.obj xStar ≤ P.obj x) := by
  classical
  rcases (P.isSaddlePoint_iff xStar lamStar muStar).1 hs with ⟨hlam, hmin, hmax⟩
  have hineq : ∀ j₀, P.ineqCon xStar j₀ ≤ 0 := by
    intro j₀
    have hpert := hmax (Function.update lamStar j₀ (lamStar j₀ + 1)) muStar fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; simp only [Function.update_self]; linarith [hlam j]
      · simp only [Function.update_of_ne hj]; exact hlam j
    simp only [lagrangianSplit_apply] at hpert
    have hsum : ∑ j, Function.update lamStar j₀ (lamStar j₀ + 1) j * P.ineqCon xStar j ≤
        ∑ j, lamStar j * P.ineqCon xStar j := by linarith
    have hdiff : ∑ j, (Function.update lamStar j₀ (lamStar j₀ + 1) j * P.ineqCon xStar j -
        lamStar j * P.ineqCon xStar j) ≤ 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have hsingle : ∀ j ∈ Finset.univ, j ≠ j₀ →
        Function.update lamStar j₀ (lamStar j₀ + 1) j * P.ineqCon xStar j -
          lamStar j * P.ineqCon xStar j = 0 := fun j _ hj ↦ by
      simp [Function.update_of_ne hj]
    rw [Finset.sum_eq_single j₀ hsingle (by simp), Function.update_self] at hdiff
    linarith
  have heq : ∀ i₀, P.eqCon xStar i₀ = 0 := by
    intro i₀
    have hplus := hmax lamStar (Function.update muStar i₀ (muStar i₀ + 1)) hlam
    have hminus := hmax lamStar (Function.update muStar i₀ (muStar i₀ - 1)) hlam
    simp only [lagrangianSplit_apply] at hplus hminus
    have hsum1 : ∑ i, (Function.update muStar i₀ (muStar i₀ + 1) i * P.eqCon xStar i -
        muStar i * P.eqCon xStar i) ≤ 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have hsum2 : ∑ i, (Function.update muStar i₀ (muStar i₀ - 1) i * P.eqCon xStar i -
        muStar i * P.eqCon xStar i) ≤ 0 := by
      rw [Finset.sum_sub_distrib]; linarith
    have h1 : ∀ i ∈ Finset.univ, i ≠ i₀ →
        Function.update muStar i₀ (muStar i₀ + 1) i * P.eqCon xStar i -
          muStar i * P.eqCon xStar i = 0 := fun i _ hi ↦ by simp [Function.update_of_ne hi]
    have h2 : ∀ i ∈ Finset.univ, i ≠ i₀ →
        Function.update muStar i₀ (muStar i₀ - 1) i * P.eqCon xStar i -
          muStar i * P.eqCon xStar i = 0 := fun i _ hi ↦ by simp [Function.update_of_ne hi]
    rw [Finset.sum_eq_single i₀ h1 (by simp), Function.update_self] at hsum1
    rw [Finset.sum_eq_single i₀ h2 (by simp), Function.update_self] at hsum2
    linarith
  have hfeas : P.IsFeasible xStar := ⟨hineq, heq⟩
  have hzero_sum : ∑ j, lamStar j * P.ineqCon xStar j = 0 := by
    have h0 := hmax 0 muStar (fun _ ↦ le_rfl)
    simp only [lagrangianSplit_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero] at h0
    have hle : ∑ j, lamStar j * P.ineqCon xStar j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam j) (hineq j)
    linarith
  have hcompl : ∀ j, lamStar j * P.ineqCon xStar j = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hlam j) (hineq j)).1 hzero_sum
    intro j
    exact hall j (Finset.mem_univ j)
  refine ⟨hfeas, hcompl, fun x hx ↦ ?_⟩
  have hx' := (P.isFeasible_iff x).1 hx
  have hLstar : P.lagrangianSplit xStar lamStar muStar = P.obj xStar := by
    simp [lagrangianSplit_apply, hzero_sum, heq]
  have hLx : P.lagrangianSplit x lamStar muStar ≤ P.obj x := by
    have h1 : ∑ j, lamStar j * P.ineqCon x j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam j) (hx'.1 j)
    have h2 : ∑ i, muStar i * P.eqCon x i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hx'.2 i]
    simp only [lagrangianSplit_apply, h2, add_zero]
    linarith
  linarith [hmin x]

/-- Converse saddle-point characterization: feasibility, dual non-negativity, complementary
slackness, and global primal minimization of the Lagrangian imply `IsSaddlePoint`. -/
theorem isSaddlePoint_of_feasible_min_lagrangian {P : ConstrainedOptProblem E ιIneq ιEq}
    {xStar : E} {lamStar : ιIneq → ℝ} {muStar : ιEq → ℝ}
    (hfeas : P.IsFeasible xStar) (hlam : ∀ j, 0 ≤ lamStar j)
    (hcompl : ∀ j, lamStar j * P.ineqCon xStar j = 0)
    (hmin : ∀ x, P.lagrangianSplit xStar lamStar muStar ≤ P.lagrangianSplit x lamStar muStar) :
    P.IsSaddlePoint xStar lamStar muStar := by
  refine (P.isSaddlePoint_iff xStar lamStar muStar).2 ⟨hlam, hmin, fun lam mu hlam' ↦ ?_⟩
  have hf := (P.isFeasible_iff xStar).1 hfeas
  have hLstar : P.lagrangianSplit xStar lamStar muStar = P.obj xStar := by
    simp [lagrangianSplit_apply, hcompl, hf.2]
  have hL : P.lagrangianSplit xStar lam mu ≤ P.obj xStar := by
    have h1 : ∑ j, lam j * P.ineqCon xStar j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam' j) (hf.1 j)
    have h2 : ∑ i, mu i * P.eqCon xStar i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hf.2 i]
    simp only [lagrangianSplit_apply, h2, add_zero]
    linarith
  linarith

end UnifiedLagrangian

section KKTBridge
variable {E ιIneq ιEq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιIneq] [Fintype ιEq]

/-- KKT equivalence between `P.toNonlinearProgram.IsKKTPoint x (-mu) lam` and the split
Lagrangian stationarity, feasibility, dual non-negativity, and complementary slackness of `P`. -/
theorem isKKTPoint_toNonlinearProgram_iff (P : ConstrainedOptProblem E ιIneq ιEq) {x : E}
    (lam : ιIneq → ℝ) (mu : ιEq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hg : ∀ j, DifferentiableAt ℝ (fun y ↦ P.ineqCon y j) x)
    (hh : ∀ i, DifferentiableAt ℝ (fun y ↦ P.eqCon y i) x) :
    P.toNonlinearProgram.IsKKTPoint x (-mu) lam ↔
      P.IsFeasible x ∧ (∀ j, 0 ≤ lam j) ∧ (∀ j, lam j * P.ineqCon x j = 0) ∧
        ∇ (fun y ↦ P.lagrangianSplit y lam mu) x = 0 := by
  rw [P.toNonlinearProgram.isKKTPoint_iff_gradient_lagrangian (-mu) lam hf
    (fun i ↦ hh i) (fun j ↦ (hg j).neg)]
  have hL : (fun y ↦ P.toNonlinearProgram.lagrangian y (-mu) lam) =
      fun y ↦ P.lagrangianSplit y lam mu := by
    ext y; exact (P.lagrangianSplit_eq_nonlinearProgram y lam mu).symm
  rw [hL, ← P.isFeasible_iff_nonlinearProgram x]
  simp only [toNonlinearProgram_ineqCon, mul_neg, neg_eq_zero]

/-- Any saddle point whose objective and constraints are differentiable at `xStar` yields a
KKT point `(xStar, -muStar, lamStar)` of `P.toNonlinearProgram`. -/
theorem isKKTPoint_toNonlinearProgram_of_isSaddlePoint {P : ConstrainedOptProblem E ιIneq ιEq}
    {xStar : E} {lamStar : ιIneq → ℝ} {muStar : ιEq → ℝ}
    (hs : P.IsSaddlePoint xStar lamStar muStar)
    (hf : DifferentiableAt ℝ P.obj xStar)
    (hg : ∀ j, DifferentiableAt ℝ (fun y ↦ P.ineqCon y j) xStar)
    (hh : ∀ i, DifferentiableAt ℝ (fun y ↦ P.eqCon y i) xStar) :
    P.toNonlinearProgram.IsKKTPoint xStar (-muStar) lamStar := by
  obtain ⟨hfeas, hcompl, _⟩ := isSaddlePoint_implies_feasible_and_min hs
  have hlam : ∀ j, 0 ≤ lamStar j := ((P.isSaddlePoint_iff xStar lamStar muStar).1 hs).1
  have hmin : IsLocalMin (fun y ↦ P.lagrangianSplit y lamStar muStar) xStar :=
    Filter.Eventually.of_forall (((P.isSaddlePoint_iff xStar lamStar muStar).1 hs).2.1)
  have hgrad : ∇ (fun y ↦ P.lagrangianSplit y lamStar muStar) xStar = 0 := by
    rw [gradient, IsLocalMin.fderiv_eq_zero hmin, map_zero]
  exact (P.isKKTPoint_toNonlinearProgram_iff lamStar muStar hf hg hh).2
    ⟨hfeas, hlam, hcompl, hgrad⟩

end KKTBridge

end ConstrainedOptProblem

end Lagrangians

/-! ### 3. Transpose Jacobian and Lagrangian Gradients -/

section Calculus

private lemma gradient_finset_sum {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : Finset κ) (F : κ → E → ℝ) {x : E}
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    ∇ (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, ∇ (F k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gradient]
  | @insert a s ha ih =>
    have haDiff : DifferentiableAt ℝ (F a) x := hF a (Finset.mem_insert_self a s)
    have hsDiff : DifferentiableAt ℝ (fun y ↦ ∑ k ∈ s, F k y) x :=
      DifferentiableAt.fun_sum fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    have hfun : (fun y ↦ ∑ k ∈ insert a s, F k y) = F a + fun y ↦ ∑ k ∈ s, F k y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, TauCeti.gradient_add haDiff hsDiff, Finset.sum_insert ha,
      ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]

/-- The transpose Jacobian $J F(x) = [\nabla F_1(x), \dots, \nabla F_p(x)] \in \mathbb{R}^{d
\times p}$ of a map $F : \mathbb{R}^d \to \mathbb{R}^p$. -/
noncomputable def transposeJacobian {ιX ιOut : Type*} [Fintype ιX]
    (F : EuclideanSpace ℝ ιX → ιOut → ℝ) (x : EuclideanSpace ℝ ιX) : Matrix ιX ιOut ℝ :=
  Matrix.of fun r j ↦ (∇ (fun y ↦ F y j) x).ofLp r

/-- Definitional unfolding of `transposeJacobian`. -/
theorem transposeJacobian_def {ιX ιOut : Type*} [Fintype ιX] :
    @transposeJacobian ιX ιOut _ =
      fun F x ↦ Matrix.of fun r j ↦ (∇ (fun y ↦ F y j) x).ofLp r := by rfl

@[simp, grind =] theorem transposeJacobian_apply {ιX ιOut : Type*} [Fintype ιX]
    (F : EuclideanSpace ℝ ιX → ιOut → ℝ) (x : EuclideanSpace ℝ ιX) (r : ιX) (j : ιOut) :
    transposeJacobian F x r j = (∇ (fun y ↦ F y j) x).ofLp r := by rfl

namespace ConstrainedOptProblem

/-- Gradient of the split Lagrangian $\nabla_x \mathcal{L}(x, \lambda, \mu) = \nabla f(x) +
\sum_j \lambda_j \nabla g_j(x) + \sum_i \mu_i \nabla h_i(x)$. -/
theorem gradient_lagrangianSplit {E ιIneq ιEq : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype ιIneq] [Fintype ιEq]
    (P : ConstrainedOptProblem E ιIneq ιEq) {x : E} (lam : ιIneq → ℝ) (mu : ιEq → ℝ)
    (hf : DifferentiableAt ℝ P.obj x)
    (hg : ∀ j, DifferentiableAt ℝ (fun y ↦ P.ineqCon y j) x)
    (hh : ∀ i, DifferentiableAt ℝ (fun y ↦ P.eqCon y i) x) :
    ∇ (fun y ↦ P.lagrangianSplit y lam mu) x =
      ∇ P.obj x + (∑ j, lam j • ∇ (fun y ↦ P.ineqCon y j) x) +
        (∑ i, mu i • ∇ (fun y ↦ P.eqCon y i) x) := by
  have hL : (fun y ↦ P.lagrangianSplit y lam mu) =
      fun y ↦ P.toNonlinearProgram.lagrangian y (-mu) lam := by
    ext y; exact P.lagrangianSplit_eq_nonlinearProgram y lam mu
  rw [hL, P.toNonlinearProgram.gradient_lagrangian (-mu) lam hf (fun i ↦ hh i)
    (fun j ↦ (hg j).neg)]
  have hneg : ∀ j, ∇ (P.toNonlinearProgram.ineqCon j) x = -∇ (fun y ↦ P.ineqCon y j) x := by
    intro j
    have hfun : P.toNonlinearProgram.ineqCon j = -(fun y ↦ P.ineqCon y j) := by
      ext y; simp
    rw [hfun, TauCeti.gradient_neg]
  have heq : ∀ i, P.toNonlinearProgram.eqCon i = fun y ↦ P.eqCon y i := fun _ ↦ by
    ext y; simp
  simp only [toNonlinearProgram_obj, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib,
    sub_neg_eq_add, hneg, smul_neg, heq]
  abel

/-- Gradient of the unified Lagrangian in transpose-Jacobian form:
$\nabla_x \mathcal{L}(x, \theta) = \nabla f(x) + J c(x) \theta$. -/
theorem gradient_lagrangian_eq_add_jacobian_mulVec {ιX ιIneq ιEq : Type*} [Fintype ιX]
    [Fintype ιIneq] [Fintype ιEq]
    (P : ConstrainedOptProblem (EuclideanSpace ℝ ιX) ιIneq ιEq)
    {x : EuclideanSpace ℝ ιX} (theta : ιIneq ⊕ ιEq → ℝ)
    (hf : DifferentiableAt ℝ P.obj x)
    (hc : ∀ k, DifferentiableAt ℝ (fun y ↦ P.stackedCon y k) x) :
    ∇ (fun y ↦ P.lagrangian y theta) x =
      ∇ P.obj x + WithLp.toLp 2 (transposeJacobian P.stackedCon x *ᵥ theta) := by
  have hsumDiff : DifferentiableAt ℝ (fun y ↦ ∑ k, theta k * P.stackedCon y k) x :=
    DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul (hc k) (theta k)
  have hfun : (fun y ↦ P.lagrangian y theta) =
      P.obj + fun y ↦ ∑ k, theta k * P.stackedCon y k := by
    ext y; exact P.lagrangian_apply y theta
  rw [hfun, TauCeti.gradient_add hf hsumDiff,
    gradient_finset_sum Finset.univ (fun k y ↦ theta k * P.stackedCon y k)
      fun k _ ↦ DifferentiableAt.const_mul (hc k) (theta k)]
  congr 1
  ext r
  have hsmul : ∀ k, ∇ (fun y ↦ theta k * P.stackedCon y k) x =
      theta k • ∇ (fun y ↦ P.stackedCon y k) x := fun k ↦ by
    have hmul : (fun y ↦ theta k * P.stackedCon y k) = theta k • (fun y ↦ P.stackedCon y k) := rfl
    rw [hmul, TauCeti.gradient_const_smul]
    simp
  simp only [hsmul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, transposeJacobian_apply]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Fréchet derivative of the unified Lagrangian with respect to the dual variable `theta`. -/
theorem hasFDerivAt_lagrangian_dual {E ιIneq ιEq : Type*} [Fintype ιIneq] [Fintype ιEq]
    (P : ConstrainedOptProblem E ιIneq ιEq) (x : E) (theta : ιIneq ⊕ ιEq → ℝ) :
    HasFDerivAt (fun t : ιIneq ⊕ ιEq → ℝ ↦ P.lagrangian x t)
      (∑ k : ιIneq ⊕ ιEq,
        P.stackedCon x k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιIneq ⊕ ιEq ↦ ℝ) k)
      theta := by
  let L : (ιIneq ⊕ ιEq → ℝ) →L[ℝ] ℝ :=
    ∑ k : ιIneq ⊕ ιEq,
      P.stackedCon x k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιIneq ⊕ ιEq ↦ ℝ) k
  have hL : (fun t : ιIneq ⊕ ιEq → ℝ ↦ P.lagrangian x t) = fun t ↦ P.obj x + L t := by
    ext t
    simp only [lagrangian_apply, L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hL]
  exact L.hasFDerivAt.const_add (P.obj x)

/-- Gradient of the unified Lagrangian with respect to `theta` on `EuclideanSpace` equals
`P.stackedCon x` ($\nabla_\theta \mathcal{L}(x, \theta) = c(x)$). -/
theorem hasGradientAt_lagrangian_dual {E ιIneq ιEq : Type*} [Fintype ιIneq] [Fintype ιEq]
    (P : ConstrainedOptProblem E ιIneq ιEq) (x : E)
    (theta : EuclideanSpace ℝ (ιIneq ⊕ ιEq)) :
    HasGradientAt (fun t : EuclideanSpace ℝ (ιIneq ⊕ ιEq) ↦ P.lagrangian x t)
      (WithLp.toLp 2 (P.stackedCon x)) theta := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let c : EuclideanSpace ℝ (ιIneq ⊕ ιEq) := WithLp.toLp 2 (P.stackedCon x)
  have hfun : (fun t : EuclideanSpace ℝ (ιIneq ⊕ ιEq) ↦ P.lagrangian x t) =
      fun t ↦ P.obj x + (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (ιIneq ⊕ ιEq)) c) t := by
    ext t
    simp only [lagrangian_apply, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, c]
  rw [hfun]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (ιIneq ⊕ ιEq)) c).hasFDerivAt.const_add
    (P.obj x)

/-- Explicit formula `∇_theta L(x, theta) = c(x)` on `EuclideanSpace`. -/
theorem gradient_lagrangian_dual {E ιIneq ιEq : Type*} [Fintype ιIneq] [Fintype ιEq]
    (P : ConstrainedOptProblem E ιIneq ιEq) (x : E)
    (theta : EuclideanSpace ℝ (ιIneq ⊕ ιEq)) :
    ∇ (fun t : EuclideanSpace ℝ (ιIneq ⊕ ιEq) ↦ P.lagrangian x t) theta =
      WithLp.toLp 2 (P.stackedCon x) :=
  (P.hasGradientAt_lagrangian_dual x theta).gradient

end ConstrainedOptProblem

end Calculus

/-! ### 4. Simultaneous and Alternating Gradient Descent-Ascent -/

section GDA

/-- Coordinate-wise projection $\Pi_{\mathbb{R}^m_+}(v) = \max(0, v)$ onto the non-negative
orthant. -/
def projNonneg {ιIneq : Type*} (v : ιIneq → ℝ) : ιIneq → ℝ := fun j ↦ max 0 (v j)

/-- Definitional unfolding of `projNonneg`. -/
theorem projNonneg_def {ιIneq : Type*} :
    @projNonneg ιIneq = fun v j ↦ max 0 (v j) := by rfl

@[simp, grind =] theorem projNonneg_apply {ιIneq : Type*} (v : ιIneq → ℝ) (j : ιIneq) :
    projNonneg v j = max 0 (v j) := by rfl

/-- Every coordinate of `projNonneg v` is non-negative. -/
theorem projNonneg_nonneg {ιIneq : Type*} (v : ιIneq → ℝ) (j : ιIneq) :
    0 ≤ projNonneg v j := le_max_left _ _

/-- `projNonneg v = v` if and only if all coordinates of `v` are non-negative. -/
theorem projNonneg_eq_self_iff {ιIneq : Type*} {v : ιIneq → ℝ} :
    projNonneg v = v ↔ ∀ j, 0 ≤ v j := by
  simp only [funext_iff, projNonneg_apply, max_eq_right_iff]

/-- Dual projection $\Pi_{\mathbb{R}^m_+ \times \mathbb{R}^n}$ onto the stacked multiplier cone:
projects inequality coordinates to $\mathbb{R}_{\ge 0}$ and leaves equality coordinates free. -/
def projDual {ιIneq ιEq : Type*} (theta : ιIneq ⊕ ιEq → ℝ) : ιIneq ⊕ ιEq → ℝ :=
  Sum.elim (projNonneg (theta ∘ Sum.inl)) (theta ∘ Sum.inr)

/-- Definitional unfolding of `projDual`. -/
theorem projDual_def {ιIneq ιEq : Type*} :
    @projDual ιIneq ιEq =
      fun theta ↦ Sum.elim (projNonneg (theta ∘ Sum.inl)) (theta ∘ Sum.inr) := by rfl

@[simp, grind =] theorem projDual_apply {ιIneq ιEq : Type*} (theta : ιIneq ⊕ ιEq → ℝ) :
    projDual theta = Sum.elim (projNonneg (theta ∘ Sum.inl)) (theta ∘ Sum.inr) := by rfl

/-- Every inequality coordinate of `projDual theta` is non-negative. -/
theorem projDual_inl_nonneg {ιIneq ιEq : Type*} (theta : ιIneq ⊕ ιEq → ℝ) (j : ιIneq) :
    0 ≤ projDual theta (Sum.inl j) := by
  rw [projDual_apply, Sum.elim_inl]
  exact projNonneg_nonneg _ _

namespace ConstrainedOptProblem

variable {E ιIneq ιEq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιIneq] [Fintype ιEq]

/-- One step of simultaneous gradient descent-ascent (`eq:simultaneous_gda_updates`):
updates `x`, `lam`, and `mu` using the current iterate `(x, lam, mu)`. -/
noncomputable def simGDAStep (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (state : E × (ιIneq → ℝ) × (ιEq → ℝ)) : E × (ιIneq → ℝ) × (ιEq → ℝ) :=
  (state.1 - lrP • ∇ (fun y ↦ P.lagrangianSplit y state.2.1 state.2.2) state.1,
    projNonneg (fun j ↦ state.2.1 j + lrD * P.ineqCon state.1 j),
    fun i ↦ state.2.2 i + lrD * P.eqCon state.1 i)

/-- Definitional unfolding of `ConstrainedOptProblem.simGDAStep`. -/
theorem simGDAStep_def (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ) :
    P.simGDAStep lrP lrD = fun state ↦
      (state.1 - lrP • ∇ (fun y ↦ P.lagrangianSplit y state.2.1 state.2.2) state.1,
        projNonneg (fun j ↦ state.2.1 j + lrD * P.ineqCon state.1 j),
        fun i ↦ state.2.2 i + lrD * P.eqCon state.1 i) := by rfl

@[simp, grind =] theorem simGDAStep_apply (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (state : E × (ιIneq → ℝ) × (ιEq → ℝ)) :
    P.simGDAStep lrP lrD state =
      (state.1 - lrP • ∇ (fun y ↦ P.lagrangianSplit y state.2.1 state.2.2) state.1,
        projNonneg (fun j ↦ state.2.1 j + lrD * P.ineqCon state.1 j),
        fun i ↦ state.2.2 i + lrD * P.eqCon state.1 i) := by rfl

/-- Trajectory generated by iterating `simGDAStep` from `(x₀, lam₀, mu₀)`. -/
noncomputable def simGDASeq (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ) : ℕ → E × (ιIneq → ℝ) × (ιEq → ℝ)
  | 0 => (x₀, lam₀, mu₀)
  | t + 1 => P.simGDAStep lrP lrD (P.simGDASeq lrP lrD x₀ lam₀ mu₀ t)

@[simp, grind =] theorem simGDASeq_zero (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ) :
    P.simGDASeq lrP lrD x₀ lam₀ mu₀ 0 = (x₀, lam₀, mu₀) := by rfl

@[simp, grind =] theorem simGDASeq_succ (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ) (t : ℕ) :
    P.simGDASeq lrP lrD x₀ lam₀ mu₀ (t + 1) =
      P.simGDAStep lrP lrD (P.simGDASeq lrP lrD x₀ lam₀ mu₀ t) := by rfl

/-- Definitional unfolding of `ConstrainedOptProblem.simGDASeq`. -/
theorem simGDASeq_def (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ) :
    P.simGDASeq lrP lrD x₀ lam₀ mu₀ = Nat.rec (x₀, lam₀, mu₀)
      fun _ s ↦ P.simGDAStep lrP lrD s := by
  funext t
  induction t with
  | zero => exact P.simGDASeq_zero lrP lrD x₀ lam₀ mu₀
  | succ t ih => simp only [simGDASeq_succ, ih]

/-- After any positive number of simultaneous GDA steps, inequality multipliers are
non-negative. -/
theorem simGDASeq_lam_nonneg (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (x₀ : E) (lam₀ : ιIneq → ℝ) (mu₀ : ιEq → ℝ) {t : ℕ} (ht : 1 ≤ t) (j : ιIneq) :
    0 ≤ (P.simGDASeq lrP lrD x₀ lam₀ mu₀ t).2.1 j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  simp only [simGDASeq_succ, simGDAStep_apply]
  exact projNonneg_nonneg _ j

/-- If the initial inequality multipliers are non-negative, every simultaneous GDA iterate has
non-negative inequality multipliers. -/
theorem simGDASeq_lam_nonneg_of_nonneg (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (x₀ : E) {lam₀ : ιIneq → ℝ} (hlam₀ : ∀ j, 0 ≤ lam₀ j) (mu₀ : ιEq → ℝ) (t : ℕ)
    (j : ιIneq) : 0 ≤ (P.simGDASeq lrP lrD x₀ lam₀ mu₀ t).2.1 j := by
  cases t with
  | zero => exact hlam₀ j
  | succ k => exact P.simGDASeq_lam_nonneg lrP lrD x₀ lam₀ mu₀ (Nat.succ_pos k) j

/-- One step of alternating gradient descent-ascent (`eq:alternating_gda_updates`): first
updates and projects the dual variable to `thetaNext`, then performs primal gradient descent on
`P.lagrangian · thetaNext`. -/
noncomputable def altGDAStep (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (state : E × (ιIneq ⊕ ιEq → ℝ)) : E × (ιIneq ⊕ ιEq → ℝ) :=
  let thetaNext := projDual (fun k ↦ state.2 k + lrD * P.stackedCon state.1 k)
  let xNext := state.1 - lrP • ∇ (fun y ↦ P.lagrangian y thetaNext) state.1
  (xNext, thetaNext)

/-- Definitional unfolding of `ConstrainedOptProblem.altGDAStep`. -/
theorem altGDAStep_def (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ) :
    P.altGDAStep lrP lrD = fun state ↦
      let thetaNext := projDual (fun k ↦ state.2 k + lrD * P.stackedCon state.1 k)
      (state.1 - lrP • ∇ (fun y ↦ P.lagrangian y thetaNext) state.1, thetaNext) := by rfl

@[simp, grind =] theorem altGDAStep_apply (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (state : E × (ιIneq ⊕ ιEq → ℝ)) :
    P.altGDAStep lrP lrD state =
      let thetaNext := projDual (fun k ↦ state.2 k + lrD * P.stackedCon state.1 k)
      (state.1 - lrP • ∇ (fun y ↦ P.lagrangian y thetaNext) state.1, thetaNext) := by rfl

/-- Trajectory generated by iterating `altGDAStep` from `(x₀, theta₀)`. -/
noncomputable def altGDASeq (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (x₀ : E) (theta₀ : ιIneq ⊕ ιEq → ℝ) : ℕ → E × (ιIneq ⊕ ιEq → ℝ)
  | 0 => (x₀, theta₀)
  | t + 1 => P.altGDAStep lrP lrD (P.altGDASeq lrP lrD x₀ theta₀ t)

@[simp, grind =] theorem altGDASeq_zero (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (x₀ : E) (theta₀ : ιIneq ⊕ ιEq → ℝ) :
    P.altGDASeq lrP lrD x₀ theta₀ 0 = (x₀, theta₀) := by rfl

@[simp, grind =] theorem altGDASeq_succ (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (x₀ : E) (theta₀ : ιIneq ⊕ ιEq → ℝ) (t : ℕ) :
    P.altGDASeq lrP lrD x₀ theta₀ (t + 1) =
      P.altGDAStep lrP lrD (P.altGDASeq lrP lrD x₀ theta₀ t) := by rfl

/-- Definitional unfolding of `ConstrainedOptProblem.altGDASeq`. -/
theorem altGDASeq_def (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (x₀ : E) (theta₀ : ιIneq ⊕ ιEq → ℝ) :
    P.altGDASeq lrP lrD x₀ theta₀ = Nat.rec (x₀, theta₀)
      fun _ s ↦ P.altGDAStep lrP lrD s := by
  funext t
  induction t with
  | zero => exact P.altGDASeq_zero lrP lrD x₀ theta₀
  | succ t ih => simp only [altGDASeq_succ, ih]

/-- The primal iterate of `altGDAStep` evaluates the Lagrangian gradient at the updated dual
multiplier `(P.altGDAStep lrP lrD state).2`. -/
theorem altGDAStep_primal_eq_gradient_lagrangian (P : ConstrainedOptProblem E ιIneq ιEq)
    (lrP lrD : ℝ) (state : E × (ιIneq ⊕ ιEq → ℝ)) :
    (P.altGDAStep lrP lrD state).1 =
      state.1 - lrP • ∇ (fun y ↦ P.lagrangian y (P.altGDAStep lrP lrD state).2) state.1 := by rfl

/-- Euclidean expansion of the alternating primal step using the transpose Jacobian and the
updated multiplier `(P.altGDAStep lrP lrD state).2`. -/
theorem altGDAStep_primal_eq_add_jacobian_mulVec {ιX : Type*} [Fintype ιX]
    (P : ConstrainedOptProblem (EuclideanSpace ℝ ιX) ιIneq ιEq) (lrP lrD : ℝ)
    (state : EuclideanSpace ℝ ιX × (ιIneq ⊕ ιEq → ℝ))
    (hf : DifferentiableAt ℝ P.obj state.1)
    (hc : ∀ k, DifferentiableAt ℝ (fun y ↦ P.stackedCon y k) state.1) :
    (P.altGDAStep lrP lrD state).1 =
      state.1 - lrP • (∇ P.obj state.1 +
        WithLp.toLp 2 (transposeJacobian P.stackedCon state.1 *ᵥ
          (P.altGDAStep lrP lrD state).2)) := by
  rw [P.altGDAStep_primal_eq_gradient_lagrangian,
    P.gradient_lagrangian_eq_add_jacobian_mulVec _ hf hc]

/-- After any positive number of alternating GDA steps, inequality multipliers are
non-negative. -/
theorem altGDASeq_lam_nonneg (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (x₀ : E) (theta₀ : ιIneq ⊕ ιEq → ℝ) {t : ℕ} (ht : 1 ≤ t) (j : ιIneq) :
    0 ≤ (P.altGDASeq lrP lrD x₀ theta₀ t).2 (Sum.inl j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [altGDASeq_succ, altGDAStep_apply]
  exact projDual_inl_nonneg _ j

/-- If the initial inequality multipliers are non-negative, every alternating GDA iterate has
non-negative inequality multipliers. -/
theorem altGDASeq_lam_nonneg_of_nonneg (P : ConstrainedOptProblem E ιIneq ιEq) (lrP lrD : ℝ)
    (x₀ : E) {theta₀ : ιIneq ⊕ ιEq → ℝ} (htheta₀ : ∀ j, 0 ≤ theta₀ (Sum.inl j)) (t : ℕ)
    (j : ιIneq) : 0 ≤ (P.altGDASeq lrP lrD x₀ theta₀ t).2 (Sum.inl j) := by
  cases t with
  | zero => exact htheta₀ j
  | succ k => exact P.altGDASeq_lam_nonneg lrP lrD x₀ theta₀ (Nat.succ_pos k) j

end ConstrainedOptProblem

end GDA

/-! ### 5. Dual Restarts -/

section DualRestarts

namespace ConstrainedOptProblem

variable {E ιIneq ιEq : Type*}

/-- Dual restart operator: resets the inequality multiplier `lam j` to `0` whenever the
inequality constraint `P.ineqCon x j < 0` is strictly satisfied. -/
noncomputable def dualRestart (P : ConstrainedOptProblem E ιIneq ιEq) (x : E)
    (lam : ιIneq → ℝ) : ιIneq → ℝ :=
  fun j ↦ if P.ineqCon x j < 0 then 0 else lam j

/-- Definitional unfolding of `ConstrainedOptProblem.dualRestart`. -/
theorem dualRestart_def (P : ConstrainedOptProblem E ιIneq ιEq) :
    P.dualRestart = fun x lam j ↦ if P.ineqCon x j < 0 then 0 else lam j := by rfl

@[simp, grind =] theorem dualRestart_apply (P : ConstrainedOptProblem E ιIneq ιEq) (x : E)
    (lam : ιIneq → ℝ) (j : ιIneq) :
    P.dualRestart x lam j = if P.ineqCon x j < 0 then 0 else lam j := by rfl

/-- Dual restarts preserve non-negativity of inequality multipliers. -/
theorem dualRestart_nonneg (P : ConstrainedOptProblem E ιIneq ιEq) (x : E)
    {lam : ιIneq → ℝ} (hlam : ∀ j, 0 ≤ lam j) (j : ιIneq) :
    0 ≤ P.dualRestart x lam j := by
  rw [dualRestart_apply]
  split_ifs
  · exact le_rfl
  · exact hlam j

/-- Dual restarts leave multipliers on active (`P.ineqCon x j = 0`) inequality constraints
unchanged. -/
theorem dualRestart_eq_of_eq_zero (P : ConstrainedOptProblem E ιIneq ιEq) {x : E}
    (lam : ιIneq → ℝ) {j : ιIneq} (hj : P.ineqCon x j = 0) :
    P.dualRestart x lam j = lam j := by
  simp [dualRestart_apply, hj]

/-- Dual restarts set the multiplier to `0` when the constraint is strictly satisfied. -/
theorem dualRestart_eq_zero_of_neg (P : ConstrainedOptProblem E ιIneq ιEq) {x : E}
    (lam : ιIneq → ℝ) {j : ιIneq} (hj : P.ineqCon x j < 0) :
    P.dualRestart x lam j = 0 := by
  simp [dualRestart_apply, hj]

/-- Game-theoretic best response: when `P.ineqCon x j < 0`, resetting the multiplier to `0`
maximizes `l * P.ineqCon x j` over `l ≥ 0` and strictly beats every positive `l > 0`. -/
theorem dualRestart_best_response (P : ConstrainedOptProblem E ιIneq ιEq) {x : E}
    (lam : ιIneq → ℝ) {j : ιIneq} (hj : P.ineqCon x j < 0) :
    (∀ l : ℝ, 0 ≤ l → l * P.ineqCon x j ≤ P.dualRestart x lam j * P.ineqCon x j) ∧
      (∀ l : ℝ, 0 < l → l * P.ineqCon x j < P.dualRestart x lam j * P.ineqCon x j) := by
  rw [P.dualRestart_eq_zero_of_neg lam hj, zero_mul]
  exact ⟨fun l hl ↦ mul_nonpos_of_nonneg_of_nonpos hl hj.le,
    fun l hl ↦ mul_neg_of_pos_of_neg hl hj⟩

/-- At any feasible point `x` and non-negative `lam`, applying `dualRestart` does not decrease
the split Lagrangian and raises it to the objective value `P.obj x`. -/
theorem lagrangianSplit_le_dualRestart [Fintype ιIneq] [Fintype ιEq]
    (P : ConstrainedOptProblem E ιIneq ιEq) {x : E} (hx : P.IsFeasible x)
    {lam : ιIneq → ℝ} (hlam : ∀ j, 0 ≤ lam j) (mu : ιEq → ℝ) :
    P.lagrangianSplit x lam mu ≤ P.lagrangianSplit x (P.dualRestart x lam) mu ∧
      P.lagrangianSplit x (P.dualRestart x lam) mu = P.obj x := by
  have hx' := (P.isFeasible_iff x).1 hx
  have hrestart_prod : ∀ j, P.dualRestart x lam j * P.ineqCon x j = 0 := by
    intro j
    rcases lt_or_eq_of_le (hx'.1 j) with hlt | heq
    · rw [P.dualRestart_eq_zero_of_neg lam hlt, zero_mul]
    · rw [heq, mul_zero]
  have hle : ∑ j, lam j * P.ineqCon x j ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam j) (hx'.1 j)
  have hval : P.lagrangianSplit x (P.dualRestart x lam) mu = P.obj x := by
    have hsum_zero : ∑ j, P.dualRestart x lam j * P.ineqCon x j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hrestart_prod j
    rw [lagrangianSplit_apply, hsum_zero]
    simp [hx'.2]
  have hsplit : P.lagrangianSplit x lam mu ≤ P.obj x := by
    have heq_sum : ∑ i, mu i * P.eqCon x i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hx'.2 i]
    simp only [lagrangianSplit_apply, heq_sum, add_zero]
    linarith
  exact ⟨by linarith, hval⟩

end ConstrainedOptProblem

end DualRestarts

/-! ### 6. Non-Degenerate Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def quadCMP : ConstrainedOptProblem R2 (Fin 1) (Fin 1) where
  obj x := ‖x‖ ^ 2
  ineqCon x _ := 2 - x 0
  eqCon x _ := x 0 + x 1 - 3

private noncomputable def quadXStar : R2 := WithLp.toLp 2 ![2, 1]
private def quadLamStar : Fin 1 → ℝ := fun _ ↦ 2
private def quadMuStar : Fin 1 → ℝ := fun _ ↦ -2

private lemma quad_obj_eq (x : R2) : quadCMP.obj x = x 0 ^ 2 + x 1 ^ 2 := by
  change ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma quad_gradient_obj (x : R2) : ∇ quadCMP.obj x = (2 : ℝ) • x := by
  have hfun : quadCMP.obj = fun y : R2 ↦ ‖y - 0‖ ^ 2 := by
    ext y; simp [quadCMP]
  rw [hfun, TauCeti.gradient_norm_sq_sub (0 : R2) x, sub_zero]

private lemma quad_gradient_ineq (x : R2) :
    ∇ (fun y : R2 ↦ quadCMP.ineqCon y 0) x = -WithLp.toLp 2 ![1, 0] := by
  have hfd0 := ((hasFDerivAt_const (2 : ℝ) x).sub
    (InnerProductSpace.toDual ℝ R2 (WithLp.toLp 2 ![1, 0])).hasFDerivAt)
  have hfd : HasFDerivAt (fun y : R2 ↦ quadCMP.ineqCon y 0)
      (InnerProductSpace.toDual ℝ R2 (-WithLp.toLp 2 ![1, 0])) x := by
    refine (hfd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · simp [quadCMP, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    · ext v; simp [map_neg]
  exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient

private lemma quad_gradient_eq (x : R2) :
    ∇ (fun y : R2 ↦ quadCMP.eqCon y 0) x = WithLp.toLp 2 ![1, 1] := by
  have hdual : (fun y : R2 ↦ y 0 + y 1 - 3) =
      fun y ↦ (InnerProductSpace.toDual ℝ R2 (WithLp.toLp 2 ![1, 1])) y - 3 := by
    ext y
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have hgrad : HasGradientAt (fun y : R2 ↦ y 0 + y 1 - 3) (WithLp.toLp 2 ![1, 1]) x := by
    rw [hdual, hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ R2 (WithLp.toLp 2 ![1, 1])).hasFDerivAt.sub_const 3
  exact hgrad.gradient

private lemma quad_obj_differentiableAt (x : R2) :
    DifferentiableAt ℝ quadCMP.obj x := by
  have hfun : quadCMP.obj = fun y : R2 ↦ y 0 ^ 2 + y 1 ^ 2 := funext quad_obj_eq
  rw [hfun]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.pow 2)

/-- Non-degenerate witness on `EuclideanSpace ℝ (Fin 2)`: the strictly convex quadratic program
$\min \{ \|x\|_2^2 \mid 2 - x_0 \le 0,\; x_0 + x_1 - 3 = 0 \}$ admits a unique global saddle point
$x^* = (2, 1)$ with $\lambda^* = 2 > 0$, $\mu^* = -2 \ne 0$, satisfies LICQ and KKT, and has an
explicit non-trivial alternating GDA step from $x_0 = (3, 1)$, $\lambda_0 = 0$, $\mu_0 = 1$. -/
theorem exists_saddlePoint_and_altGDAStep_fin2 :
    ∃ (P : ConstrainedOptProblem (EuclideanSpace ℝ (Fin 2)) (Fin 1) (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 2)) (lamStar muStar : Fin 1 → ℝ)
      (x0 : EuclideanSpace ℝ (Fin 2)) (theta0 : Fin 1 ⊕ Fin 1 → ℝ),
      P.IsSaddlePoint xStar lamStar muStar ∧
      0 < lamStar 0 ∧ muStar 0 ≠ 0 ∧
      P.toNonlinearProgram.HasLICQ xStar ∧
      P.toNonlinearProgram.IsKKTPoint xStar (-muStar) lamStar ∧
      (P.altGDAStep (1 / 2) 1 (x0, theta0)).1 = WithLp.toLp 2 ![-1, -1] ∧
      (P.altGDAStep (1 / 2) 1 (x0, theta0)).2 (Sum.inl 0) = 0 ∧
      (P.altGDAStep (1 / 2) 1 (x0, theta0)).2 (Sum.inr 0) = 2 := by
  have hfeas : quadCMP.IsFeasible quadXStar := by
    rw [ConstrainedOptProblem.isFeasible_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases j; simp [quadCMP, quadXStar]
    · fin_cases i; simp [quadCMP, quadXStar]; norm_num
  have hcompl : ∀ j, quadLamStar j * quadCMP.ineqCon quadXStar j = 0 := fun j ↦ by
    fin_cases j; simp [quadCMP, quadLamStar, quadXStar]
  have hmin : ∀ x, quadCMP.lagrangianSplit quadXStar quadLamStar quadMuStar ≤
      quadCMP.lagrangianSplit x quadLamStar quadMuStar := fun x ↦ by
    simp only [ConstrainedOptProblem.lagrangianSplit_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, quad_obj_eq]
    have hx0star : quadXStar 0 = 2 := rfl
    have hx1star : quadXStar 1 = 1 := rfl
    simp only [hx0star, hx1star, quadCMP, quadLamStar, quadMuStar]
    nlinarith [sq_nonneg (x 0 - 2), sq_nonneg (x 1 - 1)]
  have hsaddle : quadCMP.IsSaddlePoint quadXStar quadLamStar quadMuStar :=
    ConstrainedOptProblem.isSaddlePoint_of_feasible_min_lagrangian hfeas
      (fun _ ↦ by norm_num [quadLamStar]) hcompl hmin
  have hlicq : quadCMP.toNonlinearProgram.HasLICQ quadXStar := by
    rw [quadCMP.toNonlinearProgram.hasLICQ_iff_gradient, Fintype.linearIndependent_iff]
    intro c hc k
    have hsum : (∑ i : Fin 1 ⊕ {j : Fin 1 // quadCMP.toNonlinearProgram.ineqCon j quadXStar = 0},
        c i • Sum.elim (fun i ↦ ∇ (quadCMP.toNonlinearProgram.eqCon i) quadXStar)
          (fun j ↦ ∇ (quadCMP.toNonlinearProgram.ineqCon j.1) quadXStar) i) = 0 := hc
    have hact : quadCMP.toNonlinearProgram.ineqCon 0 quadXStar = 0 := by
      simp [quadCMP, quadXStar]
    have hneg_ineq : ∇ (quadCMP.toNonlinearProgram.ineqCon 0) quadXStar =
        WithLp.toLp 2 ![1, 0] := by
      have hfun : quadCMP.toNonlinearProgram.ineqCon 0 = -(fun y ↦ quadCMP.ineqCon y 0) := by
        ext y; simp
      rw [hfun, TauCeti.gradient_neg, quad_gradient_ineq, neg_neg]
    have heq_grad : ∇ (quadCMP.toNonlinearProgram.eqCon 0) quadXStar =
        WithLp.toLp 2 ![1, 1] := quad_gradient_eq quadXStar
    rw [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      at hsum
    have hsub_sum : ∀ g : {j : Fin 1 // quadCMP.toNonlinearProgram.ineqCon j quadXStar = 0} → R2,
        (∑ j, g j) = g ⟨(0 : Fin 1), hact⟩ := by
      intro g
      refine Finset.sum_eq_single (⟨(0 : Fin 1), hact⟩ :
          {j : Fin 1 // quadCMP.toNonlinearProgram.ineqCon j quadXStar = 0})
        (fun b _ hb ↦ ?_) (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
      exfalso; exact hb (Subtype.ext (Fin.eq_zero b.1))
    rw [hsub_sum] at hsum
    simp only [Sum.elim_inl, Sum.elim_inr, heq_grad, hneg_ineq] at hsum
    have h0 := congr_arg (fun v : R2 ↦ v 0) hsum
    have h1 := congr_arg (fun v : R2 ↦ v 1) hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rcases k with i | ⟨j, hj⟩
    · have hi : i = 0 := Fin.eq_zero i
      subst hi
      linarith
    · have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      linarith
  have hkkt : quadCMP.toNonlinearProgram.IsKKTPoint quadXStar (-quadMuStar) quadLamStar := by
    have hf : DifferentiableAt ℝ quadCMP.obj quadXStar := quad_obj_differentiableAt quadXStar
    have hg : ∀ j, DifferentiableAt ℝ (fun y ↦ quadCMP.ineqCon y j) quadXStar := fun j ↦ by
      fin_cases j
      exact (differentiableAt_const _).sub
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    have hh : ∀ i, DifferentiableAt ℝ (fun y ↦ quadCMP.eqCon y i) quadXStar := fun i ↦ by
      fin_cases i
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.add
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt).sub
        (differentiableAt_const _)
    exact ConstrainedOptProblem.isKKTPoint_toNonlinearProgram_of_isSaddlePoint hsaddle hf hg hh
  let x0 : R2 := WithLp.toLp 2 ![3, 1]
  let theta0 : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  have htheta_inl : (quadCMP.altGDAStep (1 / 2) 1 (x0, theta0)).2 (Sum.inl 0) = 0 := by
    simp [ConstrainedOptProblem.altGDAStep_apply, theta0, x0, quadCMP]
    norm_num
  have htheta_inr : (quadCMP.altGDAStep (1 / 2) 1 (x0, theta0)).2 (Sum.inr 0) = 2 := by
    simp [ConstrainedOptProblem.altGDAStep_apply, theta0, x0, quadCMP]
    norm_num
  have hxNext : (quadCMP.altGDAStep (1 / 2) 1 (x0, theta0)).1 = WithLp.toLp 2 ![-1, -1] := by
    rw [ConstrainedOptProblem.altGDAStep_primal_eq_gradient_lagrangian]
    have hthetaNext : (quadCMP.altGDAStep (1 / 2) 1 (x0, theta0)).2 =
        Sum.elim (fun _ ↦ 0) (fun _ ↦ 2) := by
      ext k
      rcases k with j | i
      · fin_cases j; exact htheta_inl
      · fin_cases i; exact htheta_inr
    rw [hthetaNext]
    have hLfun : (fun y : R2 ↦ quadCMP.lagrangian y (Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ 2))) =
        fun y ↦ quadCMP.lagrangianSplit y (fun _ ↦ 0) (fun _ ↦ 2) := by
      ext y; exact quadCMP.lagrangian_sum_elim y _ _
    have hf : DifferentiableAt ℝ quadCMP.obj x0 := quad_obj_differentiableAt x0
    have hg : ∀ j, DifferentiableAt ℝ (fun y ↦ quadCMP.ineqCon y j) x0 := fun j ↦ by
      fin_cases j
      exact (differentiableAt_const _).sub
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    have hh : ∀ i, DifferentiableAt ℝ (fun y ↦ quadCMP.eqCon y i) x0 := fun i ↦ by
      fin_cases i
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.add
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt).sub
        (differentiableAt_const _)
    rw [hLfun, quadCMP.gradient_lagrangianSplit _ _ hf hg hh, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Finset.sum_singleton, quad_gradient_obj,
      quad_gradient_ineq, quad_gradient_eq]
    ext r
    fin_cases r <;> simp [x0]
  exact ⟨quadCMP, quadXStar, quadLamStar, quadMuStar, x0, theta0, hsaddle,
    by norm_num [quadLamStar], by norm_num [quadMuStar], hlicq, hkkt,
    hxNext, htheta_inl, htheta_inr⟩

end Witness

end Papers.arxiv_2406_04558
