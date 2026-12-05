module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Viet An, Nguyen Van Tuyen, "On
   second-order optimality conditions for $C^{1,1}$ optimization problems via Lagrangian
   functions", arXiv:2412.19557, https://arxiv.org/abs/2412.19557. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Papers.arxiv_2412_19557.SufficientConditions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Second-Order Sufficient Optimality Conditions in Multiobjective Optimization

Formalization of Section 5 of `arXiv:2412.19557`: constrained $C^{1,1}$ multiobjective
optimization problems `(MP)` with finite inequality and equality constraints, critical directions
$K(x)$, multiobjective Lagrange multipliers $A(\bar{x})$, local weak efficient solutions and
isolated local solutions of order 2, multiplier nonemptiness under MSCQ (Proposition 5.3),
second-order sufficient optimality conditions via the limiting second-order subdifferential of
the multiobjective Lagrangian (Theorem 5.4), and Example 5.5.

## Main declarations

- `Papers.arxiv_2412_19557.MultiobjectiveProblem`:
  multiobjective optimization problem `(MP)` with objectives $\varphi_1, \dots, \varphi_q$ and
  constraints $g_i(x) \le 0$, $h_j(x) = 0$.
- `Papers.arxiv_2412_19557.MultiobjectiveProblem.lagrangian`,
  `Papers.arxiv_2412_19557.MultiobjectiveProblem.criticalCone`,
  `Papers.arxiv_2412_19557.MultiobjectiveProblem.lagrangeMultipliers`:
  multiobjective Lagrangian $\mathcal{L}(x, \alpha, \lambda, \mu)$, critical cone $K(x)$, and
  multiplier set $A(\bar{x})$.
- `Papers.arxiv_2412_19557.MultiobjectiveProblem.IsLocalWeakEfficient`,
  `Papers.arxiv_2412_19557.MultiobjectiveProblem.IsIsolatedLocalSolOrder2`:
  local weak efficiency (bridged to `Multiobjective.IsLocallyWeaklyEfficient`) and isolated
  local solutions of order 2.
- `Papers.arxiv_2412_19557.MultiobjectiveProblem.proposition_5_3`:
  Proposition 5.3 (nonnegativity of $\max_{l \in L} \langle \nabla \varphi_l(\bar{x}), v \rangle$
  on $T(\bar{x}, X)$ and nonemptiness of $A(\bar{x})$ under MSCQ).
- `Papers.arxiv_2412_19557.MultiobjectiveProblem.secondOrder_sufficient`:
  Theorem 5.4 (`\label{suffi_MP}`, second-order sufficient optimality condition for isolated
  local solutions of order 2 of `(MP)`).
- `Papers.arxiv_2412_19557.example55Problem`,
  `Papers.arxiv_2412_19557.example55_isolated_local_sol_order2`:
  complete formalization of Example 5.5 on $\mathbb{R}$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2412.19557`, Section 5):
- Problem `(MP)`, Lagrangian, critical cone $K(x)$, and Definition 5.1
  ($A(\bar{x})$): `MultiobjectiveProblem`, `lagrangian`, `criticalCone`, `lagrangeMultipliers`.
- Definition 5.2 (i)–(ii): `IsLocalWeakEfficient`, `IsIsolatedLocalSolOrder2`.
- Proposition 5.3: `exists_obj_gradient_inner_nonneg_of_isLocalWeakEfficient`,
  `lagrangeMultipliers_nonempty_of_isLocalWeakEfficient_of_mscq`, `proposition_5_3`.
- Theorem 5.4: `MultiobjectiveProblem.secondOrder_sufficient`.
- Example 5.5: `example55Problem`, `example55_stationary`, `example55_tangentCone_eq`,
  `example55_criticalCone_eq`, `example55_secondOrderSubdiff_lagrangian`,
  `example55_isolated_local_sol_order2`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators InnerProductSpace ContDiff NNReal

namespace Papers.arxiv_2412_19557

private lemma toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : InnerProductSpace.toDual ℝ H g = innerSL ℝ g := by
  ext v; rfl

/-! ### 1. Multiobjective Problem Formulation `(MP)`, Cones, and Multipliers -/

/-- A finite-constraint multiobjective optimization problem `(MP)` on `H` minimizing
$\varphi(x) = (\varphi_1(x), \dots, \varphi_q(x))$ subject to `ineqCon i x ≤ 0` (`i : Fin m`)
and `eqCon j x = 0` (`j : Fin p`). -/
@[ext]
structure MultiobjectiveProblem (H : Type*) (q m p : ℕ) where
  /-- Objective functions $\varphi_l : H \to \mathbb{R}$ for $l \in L = \{1, \dots, q\}$. -/
  obj : Fin q → H → ℝ
  /-- Inequality constraint functions $g_i : H \to \mathbb{R}$ ($g_i(x) \le 0$). -/
  ineqCon : Fin m → H → ℝ
  /-- Equality constraint functions $h_j : H \to \mathbb{R}$ ($h_j(x) = 0$). -/
  eqCon : Fin p → H → ℝ

namespace MultiobjectiveProblem

section Basic

variable {H : Type*} {q m p : ℕ}

/-- Constraint-only single-objective problem sharing the feasible set of `P`. -/
def toConstraintProblem (P : MultiobjectiveProblem H q m p) : ConstrainedProblem H m p where
  obj := fun _ ↦ 0
  ineqCon := P.ineqCon
  eqCon := P.eqCon

/-- Weighted scalarization $\sum_{l \in L} \alpha_l \varphi_l(x)$ as a `ConstrainedProblem`. -/
def scalarize (P : MultiobjectiveProblem H q m p) (alpha : Fin q → ℝ) :
    ConstrainedProblem H m p where
  obj := fun x ↦ ∑ l : Fin q, alpha l * P.obj l x
  ineqCon := P.ineqCon
  eqCon := P.eqCon

/-- Feasibility predicate: $g_i(x) \le 0$ for all $i$ and $h_j(x) = 0$ for all $j$. -/
def IsFeasible (P : MultiobjectiveProblem H q m p) (x : H) : Prop :=
  (∀ i : Fin m, P.ineqCon i x ≤ 0) ∧ (∀ j : Fin p, P.eqCon j x = 0)

/-- Definitional unfolding of `MultiobjectiveProblem.IsFeasible`. -/
theorem isFeasible_def (P : MultiobjectiveProblem H q m p) (x : H) :
    P.IsFeasible x = ((∀ i : Fin m, P.ineqCon i x ≤ 0) ∧ (∀ j : Fin p, P.eqCon j x = 0)) := rfl

/-- Logical characterization of `MultiobjectiveProblem.IsFeasible`. -/
@[simp, grind =]
theorem isFeasible_iff (P : MultiobjectiveProblem H q m p) (x : H) :
    P.IsFeasible x ↔ (∀ i : Fin m, P.ineqCon i x ≤ 0) ∧ (∀ j : Fin p, P.eqCon j x = 0) :=
  Iff.rfl

/-- Agreement of `IsFeasible` with `toConstraintProblem.IsFeasible`. -/
theorem toConstraintProblem_isFeasible_iff (P : MultiobjectiveProblem H q m p) (x : H) :
    P.toConstraintProblem.IsFeasible x ↔ P.IsFeasible x := Iff.rfl

/-- Agreement of `IsFeasible` with `(P.scalarize alpha).IsFeasible`. -/
theorem scalarize_isFeasible_iff (P : MultiobjectiveProblem H q m p) (alpha : Fin q → ℝ) (x : H) :
    (P.scalarize alpha).IsFeasible x ↔ P.IsFeasible x := Iff.rfl

/-- The feasible set $X := \{x \in H \mid g_i(x) \le 0, h_j(x) = 0\}$. -/
def feasibleSet (P : MultiobjectiveProblem H q m p) : Set H := {x | P.IsFeasible x}

/-- Definitional unfolding of `MultiobjectiveProblem.feasibleSet`. -/
theorem feasibleSet_def (P : MultiobjectiveProblem H q m p) :
    P.feasibleSet = {x | P.IsFeasible x} := rfl

/-- Membership characterization for `MultiobjectiveProblem.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff (P : MultiobjectiveProblem H q m p) {x : H} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- `toConstraintProblem.feasibleSet` coincides with `P.feasibleSet`. -/
@[simp]
theorem toConstraintProblem_feasibleSet (P : MultiobjectiveProblem H q m p) :
    P.toConstraintProblem.feasibleSet = P.feasibleSet := rfl

/-- `(P.scalarize alpha).feasibleSet` coincides with `P.feasibleSet`. -/
@[simp]
theorem scalarize_feasibleSet (P : MultiobjectiveProblem H q m p) (alpha : Fin q → ℝ) :
    (P.scalarize alpha).feasibleSet = P.feasibleSet := rfl

/-- The active inequality index set $I^0(x) := \{i \in \{1, \dots, m\} \mid g_i(x) = 0\}$. -/
noncomputable def activeIndexSet (P : MultiobjectiveProblem H q m p) (x : H) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ P.ineqCon i x = 0

/-- Definitional unfolding of `MultiobjectiveProblem.activeIndexSet`. -/
theorem activeIndexSet_def (P : MultiobjectiveProblem H q m p) (x : H) :
    P.activeIndexSet x = Finset.univ.filter fun i ↦ P.ineqCon i x = 0 := rfl

/-- Membership characterization for `MultiobjectiveProblem.activeIndexSet`. -/
@[simp, grind =]
theorem mem_activeIndexSet_iff (P : MultiobjectiveProblem H q m p) {x : H} {i : Fin m} :
    i ∈ P.activeIndexSet x ↔ P.ineqCon i x = 0 := by
  simp [activeIndexSet]

/-- `toConstraintProblem.activeIndexSet` coincides with `P.activeIndexSet`. -/
@[simp]
theorem toConstraintProblem_activeIndexSet (P : MultiobjectiveProblem H q m p) (x : H) :
    P.toConstraintProblem.activeIndexSet x = P.activeIndexSet x := rfl

/-- `(P.scalarize alpha).activeIndexSet` coincides with `P.activeIndexSet`. -/
@[simp]
theorem scalarize_activeIndexSet (P : MultiobjectiveProblem H q m p) (alpha : Fin q → ℝ) (x : H) :
    (P.scalarize alpha).activeIndexSet x = P.activeIndexSet x := rfl

/-- Every objective and constraint function of a $C^{1,1}$ multiobjective problem is $C^{1,1}$. -/
def IsC11Problem [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : MultiobjectiveProblem H q m p) : Prop :=
  (∀ l : Fin q, IsC11 (P.obj l)) ∧
  (∀ i : Fin m, IsC11 (P.ineqCon i)) ∧
  (∀ j : Fin p, IsC11 (P.eqCon j))

/-- Definitional unfolding of `MultiobjectiveProblem.IsC11Problem`. -/
theorem isC11Problem_def [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : MultiobjectiveProblem H q m p) :
    P.IsC11Problem =
      ((∀ l : Fin q, IsC11 (P.obj l)) ∧
       (∀ i : Fin m, IsC11 (P.ineqCon i)) ∧
       (∀ j : Fin p, IsC11 (P.eqCon j))) := rfl

/-- Logical characterization of `MultiobjectiveProblem.IsC11Problem`. -/
@[simp, grind =]
theorem isC11Problem_iff [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : MultiobjectiveProblem H q m p) :
    P.IsC11Problem ↔
      (∀ l : Fin q, IsC11 (P.obj l)) ∧
      (∀ i : Fin m, IsC11 (P.ineqCon i)) ∧
      (∀ j : Fin p, IsC11 (P.eqCon j)) := Iff.rfl

/-- Scalarization preserves $C^{1,1}$ regularity. -/
theorem IsC11Problem.scalarize [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : MultiobjectiveProblem H q m p} (hP : P.IsC11Problem) (alpha : Fin q → ℝ) :
    (P.scalarize alpha).IsC11Problem :=
  ⟨IsC11.sum Finset.univ fun l _ ↦ (hP.1 l).const_smul (alpha l), hP.2.1, hP.2.2⟩

/-- Metric subregularity constraint qualification (MSCQ) at $\bar{x} \in X$ for `(MP)`. -/
def HasMSCQ [NormedAddCommGroup H] (P : MultiobjectiveProblem H q m p) (xBar : H) : Prop :=
  P.toConstraintProblem.HasMSCQ xBar

/-- Definitional unfolding of `MultiobjectiveProblem.HasMSCQ`. -/
theorem hasMSCQ_def [NormedAddCommGroup H] (P : MultiobjectiveProblem H q m p) (xBar : H) :
    P.HasMSCQ xBar = P.toConstraintProblem.HasMSCQ xBar := rfl

/-- Logical characterization of `MultiobjectiveProblem.HasMSCQ`. -/
@[simp, grind =]
theorem hasMSCQ_iff [NormedAddCommGroup H] (P : MultiobjectiveProblem H q m p) (xBar : H) :
    P.HasMSCQ xBar ↔
      xBar ∈ P.feasibleSet ∧ ∃ U ∈ 𝓝 xBar, ∃ κ > (0 : ℝ),
        ∀ x ∈ U, Metric.infDist x P.feasibleSet ≤
          κ * ((∑ i : Fin m, max (P.ineqCon i x) 0) + (∑ j : Fin p, |P.eqCon j x|)) := Iff.rfl

/-- The multiobjective Lagrangian function
$\mathcal{L}(x, \alpha, \lambda, \mu) = \sum_{l \in L} \alpha_l \varphi_l(x) +
  \sum_{i \in I} \lambda_i g_i(x) + \sum_{j \in J} \mu_j h_j(x)$. -/
def lagrangian (P : MultiobjectiveProblem H q m p) (x : H) (alpha : Fin q → ℝ)
    (lam : Fin m → ℝ) (mu : Fin p → ℝ) : ℝ :=
  (∑ l : Fin q, alpha l * P.obj l x) +
    (∑ i : Fin m, lam i * P.ineqCon i x) +
    (∑ j : Fin p, mu j * P.eqCon j x)

/-- Definitional unfolding of `MultiobjectiveProblem.lagrangian`. -/
theorem lagrangian_def (P : MultiobjectiveProblem H q m p) (x : H) (alpha : Fin q → ℝ)
    (lam : Fin m → ℝ) (mu : Fin p → ℝ) :
    P.lagrangian x alpha lam mu =
      (∑ l : Fin q, alpha l * P.obj l x) +
        (∑ i : Fin m, lam i * P.ineqCon i x) +
        (∑ j : Fin p, mu j * P.eqCon j x) := rfl

/-- Evaluation lemma for `MultiobjectiveProblem.lagrangian`. -/
@[simp, grind =]
theorem lagrangian_apply (P : MultiobjectiveProblem H q m p) (x : H) (alpha : Fin q → ℝ)
    (lam : Fin m → ℝ) (mu : Fin p → ℝ) :
    P.lagrangian x alpha lam mu =
      (∑ l : Fin q, alpha l * P.obj l x) +
        (∑ i : Fin m, lam i * P.ineqCon i x) +
        (∑ j : Fin p, mu j * P.eqCon j x) := rfl

/-- The multiobjective Lagrangian equals the scalarized single-objective Lagrangian. -/
theorem scalarize_lagrangian_eq (P : MultiobjectiveProblem H q m p) (x : H) (alpha : Fin q → ℝ)
    (lam : Fin m → ℝ) (mu : Fin p → ℝ) :
    (P.scalarize alpha).lagrangian x lam mu = P.lagrangian x alpha lam mu := rfl

/-- **Definition 5.2 (i)**: $\bar{x} \in X$ is a *local weak efficient solution* of `(MP)` if
there exists a neighborhood $U \in \mathcal{N}(\bar{x})$ such that for every $x \in X \cap U$,
$\max\{\varphi_1(x) - \varphi_1(\bar{x}), \dots, \varphi_q(x) - \varphi_q(\bar{x})\} \ge 0$
(equivalently, $\varphi_l(\bar{x}) \le \varphi_l(x)$ for some $l \in L$). -/
def IsLocalWeakEfficient [TopologicalSpace H] (P : MultiobjectiveProblem H q m p)
    (xBar : H) : Prop :=
  xBar ∈ P.feasibleSet ∧ ∃ U ∈ 𝓝 xBar,
    ∀ x ∈ P.feasibleSet ∩ U, ∃ l : Fin q, P.obj l xBar ≤ P.obj l x

/-- Definitional unfolding of `MultiobjectiveProblem.IsLocalWeakEfficient`. -/
theorem isLocalWeakEfficient_def [TopologicalSpace H] (P : MultiobjectiveProblem H q m p)
    (xBar : H) :
    P.IsLocalWeakEfficient xBar =
      (xBar ∈ P.feasibleSet ∧ ∃ U ∈ 𝓝 xBar,
        ∀ x ∈ P.feasibleSet ∩ U, ∃ l : Fin q, P.obj l xBar ≤ P.obj l x) := rfl

/-- Logical characterization of `MultiobjectiveProblem.IsLocalWeakEfficient`. -/
@[simp, grind =]
theorem isLocalWeakEfficient_iff [TopologicalSpace H] (P : MultiobjectiveProblem H q m p)
    {xBar : H} :
    P.IsLocalWeakEfficient xBar ↔
      xBar ∈ P.feasibleSet ∧ ∃ U ∈ 𝓝 xBar,
        ∀ x ∈ P.feasibleSet ∩ U, ∃ l : Fin q, P.obj l xBar ≤ P.obj l x := Iff.rfl

/-- Bridge between `MultiobjectiveProblem.IsLocalWeakEfficient` and the canonical
`Multiobjective.IsLocallyWeaklyEfficient` predicate. -/
theorem isLocalWeakEfficient_iff_isLocallyWeaklyEfficient [TopologicalSpace H]
    (P : MultiobjectiveProblem H q m p) (xBar : H) :
    P.IsLocalWeakEfficient xBar ↔
      Multiobjective.IsLocallyWeaklyEfficient P.feasibleSet (fun x l ↦ P.obj l x) xBar := by
  rw [isLocalWeakEfficient_iff, Multiobjective.isLocallyWeaklyEfficient_iff]
  refine and_congr_right fun hxBar ↦ exists_congr fun U ↦ and_congr_right fun hU ↦ ?_
  rw [Multiobjective.isWeaklyEfficient_iff_exists_le]
  exact ⟨fun h ↦ ⟨⟨hxBar, mem_of_mem_nhds hU⟩, h⟩, fun h ↦ h.2⟩

/-- Supremum characterization of `IsLocalWeakEfficient` for nonempty objective index sets
(`max {φ₁(x) - φ₁(xBar), ..., φ_q(x) - φ_q(xBar)} ≥ 0`). -/
theorem isLocalWeakEfficient_iff_sup'_nonneg [TopologicalSpace H] [NeZero q]
    (P : MultiobjectiveProblem H q m p) (xBar : H) :
    P.IsLocalWeakEfficient xBar ↔
      xBar ∈ P.feasibleSet ∧ ∃ U ∈ 𝓝 xBar, ∀ x ∈ P.feasibleSet ∩ U,
        0 ≤ Finset.univ.sup' Finset.univ_nonempty fun l : Fin q ↦ P.obj l x - P.obj l xBar := by
  rw [isLocalWeakEfficient_iff]
  refine and_congr_right fun _ ↦ exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun x _ ↦ ?_
  rw [Finset.le_sup'_iff]
  simp only [Finset.mem_univ, true_and, sub_nonneg]

/-- **Definition 5.2 (ii)**: $\bar{x} \in X$ is an *isolated local solution of order $2$* of `(MP)`
if there exist $\beta > 0$ and a neighborhood $U \in \mathcal{N}(\bar{x})$ such that for every
$x \in X \cap U$,
$\max\{\varphi_1(x) - \varphi_1(\bar{x}), \dots, \varphi_q(x) - \varphi_q(\bar{x})\} \ge
\beta \|x - \bar{x}\|^2$. -/
def IsIsolatedLocalSolOrder2 [NormedAddCommGroup H] (P : MultiobjectiveProblem H q m p)
    (xBar : H) : Prop :=
  xBar ∈ P.feasibleSet ∧ ∃ β > (0 : ℝ), ∃ U ∈ 𝓝 xBar,
    ∀ x ∈ P.feasibleSet ∩ U, ∃ l : Fin q, β * ‖x - xBar‖ ^ 2 ≤ P.obj l x - P.obj l xBar

/-- Definitional unfolding of `MultiobjectiveProblem.IsIsolatedLocalSolOrder2`. -/
theorem isIsolatedLocalSolOrder2_def [NormedAddCommGroup H] (P : MultiobjectiveProblem H q m p)
    (xBar : H) :
    P.IsIsolatedLocalSolOrder2 xBar =
      (xBar ∈ P.feasibleSet ∧ ∃ β > (0 : ℝ), ∃ U ∈ 𝓝 xBar,
        ∀ x ∈ P.feasibleSet ∩ U, ∃ l : Fin q, β * ‖x - xBar‖ ^ 2 ≤ P.obj l x - P.obj l xBar) :=
  rfl

/-- Logical characterization of `MultiobjectiveProblem.IsIsolatedLocalSolOrder2`. -/
@[simp, grind =]
theorem isIsolatedLocalSolOrder2_iff [NormedAddCommGroup H] (P : MultiobjectiveProblem H q m p)
    {xBar : H} :
    P.IsIsolatedLocalSolOrder2 xBar ↔
      xBar ∈ P.feasibleSet ∧ ∃ β > (0 : ℝ), ∃ U ∈ 𝓝 xBar,
        ∀ x ∈ P.feasibleSet ∩ U, ∃ l : Fin q, β * ‖x - xBar‖ ^ 2 ≤ P.obj l x - P.obj l xBar :=
  Iff.rfl

/-- Supremum characterization of `IsIsolatedLocalSolOrder2` for nonempty objective index sets
(`max {φ₁(x) - φ₁(xBar), ..., φ_q(x) - φ_q(xBar)} ≥ β ‖x - xBar‖²`). -/
theorem isIsolatedLocalSolOrder2_iff_sup'_ge [NormedAddCommGroup H] [NeZero q]
    (P : MultiobjectiveProblem H q m p) (xBar : H) :
    P.IsIsolatedLocalSolOrder2 xBar ↔
      xBar ∈ P.feasibleSet ∧ ∃ β > (0 : ℝ), ∃ U ∈ 𝓝 xBar,
        ∀ x ∈ P.feasibleSet ∩ U, β * ‖x - xBar‖ ^ 2 ≤
          Finset.univ.sup' Finset.univ_nonempty fun l : Fin q ↦ P.obj l x - P.obj l xBar := by
  rw [isIsolatedLocalSolOrder2_iff]
  refine and_congr_right fun _ ↦ exists_congr fun β ↦ and_congr_right fun _ ↦
    exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun x _ ↦ ?_
  rw [Finset.le_sup'_iff]
  simp only [Finset.mem_univ, true_and]

end Basic

section ConesAndMultipliers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {q m p : ℕ}

/-- The linearized feasible cone $L(\bar{x}, X)$ at $\bar{x}$. -/
def linearizedCone (P : MultiobjectiveProblem H q m p) (x : H) : Set H :=
  {v | (∀ i ∈ P.activeIndexSet x, ⟪gradient (P.ineqCon i) x, v⟫_ℝ ≤ 0) ∧
    (∀ j : Fin p, ⟪gradient (P.eqCon j) x, v⟫_ℝ = 0)}

/-- Definitional unfolding of `MultiobjectiveProblem.linearizedCone`. -/
theorem linearizedCone_def (P : MultiobjectiveProblem H q m p) (x : H) :
    P.linearizedCone x =
      {v | (∀ i ∈ P.activeIndexSet x, ⟪gradient (P.ineqCon i) x, v⟫_ℝ ≤ 0) ∧
        (∀ j : Fin p, ⟪gradient (P.eqCon j) x, v⟫_ℝ = 0)} := rfl

/-- Membership characterization for `MultiobjectiveProblem.linearizedCone`. -/
@[simp, grind =]
theorem mem_linearizedCone_iff (P : MultiobjectiveProblem H q m p) {x v : H} :
    v ∈ P.linearizedCone x ↔
      (∀ i ∈ P.activeIndexSet x, ⟪gradient (P.ineqCon i) x, v⟫_ℝ ≤ 0) ∧
      (∀ j : Fin p, ⟪gradient (P.eqCon j) x, v⟫_ℝ = 0) := Iff.rfl

/-- `toConstraintProblem.linearizedCone` coincides with `P.linearizedCone`. -/
@[simp]
theorem toConstraintProblem_linearizedCone (P : MultiobjectiveProblem H q m p) (x : H) :
    P.toConstraintProblem.linearizedCone x = P.linearizedCone x := rfl

/-- Global $C^{1,1}$ regularity of `fun x ↦ P.lagrangian x alpha lam mu`. -/
theorem IsC11Problem.lagrangian {P : MultiobjectiveProblem H q m p} (hP : P.IsC11Problem)
    (alpha : Fin q → ℝ) (lam : Fin m → ℝ) (mu : Fin p → ℝ) :
    IsC11 (fun x ↦ P.lagrangian x alpha lam mu) :=
  (hP.scalarize alpha).lagrangian lam mu

/-- Gradient formula for `fun x ↦ P.lagrangian x alpha lam mu`. -/
theorem gradient_lagrangian (P : MultiobjectiveProblem H q m p) {x : H} (alpha : Fin q → ℝ)
    (lam : Fin m → ℝ) (mu : Fin p → ℝ)
    (hφ : ∀ l : Fin q, DifferentiableAt ℝ (P.obj l) x)
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (P.ineqCon i) x)
    (hh : ∀ j : Fin p, DifferentiableAt ℝ (P.eqCon j) x) :
    gradient (fun y ↦ P.lagrangian y alpha lam mu) x =
      (∑ l : Fin q, alpha l • gradient (P.obj l) x) +
        (∑ i : Fin m, lam i • gradient (P.ineqCon i) x) +
        (∑ j : Fin p, mu j • gradient (P.eqCon j) x) := by
  have h1 : HasFDerivAt (fun y ↦ ∑ l : Fin q, alpha l * P.obj l y)
      (innerSL ℝ (∑ l : Fin q, alpha l • gradient (P.obj l) x)) x := by
    have hterm : ∀ l ∈ (Finset.univ : Finset (Fin q)),
        HasFDerivAt (fun y ↦ alpha l * P.obj l y)
          (innerSL ℝ (alpha l • gradient (P.obj l) x)) x := by
      intro l _
      have hl := (hφ l).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hl
      simpa only [map_smul] using hl.const_mul (alpha l)
    simpa only [map_sum] using HasFDerivAt.fun_sum hterm
  have h2 : HasFDerivAt (fun y ↦ ∑ i : Fin m, lam i * P.ineqCon i y)
      (innerSL ℝ (∑ i : Fin m, lam i • gradient (P.ineqCon i) x)) x := by
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        HasFDerivAt (fun y ↦ lam i * P.ineqCon i y)
          (innerSL ℝ (lam i • gradient (P.ineqCon i) x)) x := by
      intro i _
      have hi := (hg i).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hi
      simpa only [map_smul] using hi.const_mul (lam i)
    simpa only [map_sum] using HasFDerivAt.fun_sum hterm
  have h3 : HasFDerivAt (fun y ↦ ∑ j : Fin p, mu j * P.eqCon j y)
      (innerSL ℝ (∑ j : Fin p, mu j • gradient (P.eqCon j) x)) x := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin p)),
        HasFDerivAt (fun y ↦ mu j * P.eqCon j y)
          (innerSL ℝ (mu j • gradient (P.eqCon j) x)) x := by
      intro j _
      have hj := (hh j).hasGradientAt
      rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL] at hj
      simpa only [map_smul] using hj.const_mul (mu j)
    simpa only [map_sum] using HasFDerivAt.fun_sum hterm
  have htot : HasGradientAt (fun y ↦ P.lagrangian y alpha lam mu)
      ((∑ l : Fin q, alpha l • gradient (P.obj l) x) +
        (∑ i : Fin m, lam i • gradient (P.ineqCon i) x) +
        (∑ j : Fin p, mu j • gradient (P.eqCon j) x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL]
    simpa only [lagrangian_apply, map_add] using (h1.fun_add h2).fun_add h3
  exact htot.gradient

/-- The set $K(x)$ of critical directions of `(MP)` at $x$: vectors $v \in H$ satisfying
$\langle \nabla \varphi_l(x), v \rangle \le 0$ for all $l \in L$,
$\langle \nabla \varphi_l(x), v \rangle = 0$ for at least one $l \in L$,
$\langle \nabla g_i(x), v \rangle \le 0$ for $i \in I^0(x)$, and
$\langle \nabla h_j(x), v \rangle = 0$ for $j \in J$. -/
def criticalCone (P : MultiobjectiveProblem H q m p) (x : H) : Set H :=
  {v | (∀ l : Fin q, ⟪gradient (P.obj l) x, v⟫_ℝ ≤ 0) ∧
    (∃ l : Fin q, ⟪gradient (P.obj l) x, v⟫_ℝ = 0) ∧
    (∀ i ∈ P.activeIndexSet x, ⟪gradient (P.ineqCon i) x, v⟫_ℝ ≤ 0) ∧
    (∀ j : Fin p, ⟪gradient (P.eqCon j) x, v⟫_ℝ = 0)}

/-- Definitional unfolding of `MultiobjectiveProblem.criticalCone`. -/
theorem criticalCone_def (P : MultiobjectiveProblem H q m p) (x : H) :
    P.criticalCone x =
      {v | (∀ l : Fin q, ⟪gradient (P.obj l) x, v⟫_ℝ ≤ 0) ∧
        (∃ l : Fin q, ⟪gradient (P.obj l) x, v⟫_ℝ = 0) ∧
        (∀ i ∈ P.activeIndexSet x, ⟪gradient (P.ineqCon i) x, v⟫_ℝ ≤ 0) ∧
        (∀ j : Fin p, ⟪gradient (P.eqCon j) x, v⟫_ℝ = 0)} := rfl

/-- Membership characterization for `MultiobjectiveProblem.criticalCone`. -/
@[simp, grind =]
theorem mem_criticalCone_iff (P : MultiobjectiveProblem H q m p) {x v : H} :
    v ∈ P.criticalCone x ↔
      (∀ l : Fin q, ⟪gradient (P.obj l) x, v⟫_ℝ ≤ 0) ∧
      (∃ l : Fin q, ⟪gradient (P.obj l) x, v⟫_ℝ = 0) ∧
      (∀ i ∈ P.activeIndexSet x, ⟪gradient (P.ineqCon i) x, v⟫_ℝ ≤ 0) ∧
      (∀ j : Fin p, ⟪gradient (P.eqCon j) x, v⟫_ℝ = 0) := Iff.rfl

/-- **Definition 5.1**: The set of Lagrange multipliers $A(\bar{x})$ of `(MP)` at $\bar{x} \in X$:
tuples $(\bar{\alpha}, \bar{\lambda}, \bar{\mu}) \in (\mathbb{R}^q_+ \setminus \{0\}) \times
\mathbb{R}^m_+ \times \mathbb{R}^p$ satisfying
$\nabla_x \mathcal{L}(\bar{x}, \bar{\alpha}, \bar{\lambda}, \bar{\mu}) = 0$ and
$\bar{\lambda}_i g_i(\bar{x}) = 0$ for all $i \in I$. -/
def lagrangeMultipliers (P : MultiobjectiveProblem H q m p) (xBar : H) :
    Set ((Fin q → ℝ) × (Fin m → ℝ) × (Fin p → ℝ)) :=
  {t | (∀ l : Fin q, 0 ≤ t.1 l) ∧ t.1 ≠ 0 ∧
    (∀ i : Fin m, 0 ≤ t.2.1 i) ∧
    gradient (fun x ↦ P.lagrangian x t.1 t.2.1 t.2.2) xBar = 0 ∧
    (∀ i : Fin m, t.2.1 i * P.ineqCon i xBar = 0)}

/-- Definitional unfolding of `MultiobjectiveProblem.lagrangeMultipliers`. -/
theorem lagrangeMultipliers_def (P : MultiobjectiveProblem H q m p) (xBar : H) :
    P.lagrangeMultipliers xBar =
      {t | (∀ l : Fin q, 0 ≤ t.1 l) ∧ t.1 ≠ 0 ∧
        (∀ i : Fin m, 0 ≤ t.2.1 i) ∧
        gradient (fun x ↦ P.lagrangian x t.1 t.2.1 t.2.2) xBar = 0 ∧
        (∀ i : Fin m, t.2.1 i * P.ineqCon i xBar = 0)} := rfl

/-- Membership characterization for `MultiobjectiveProblem.lagrangeMultipliers`. -/
@[simp, grind =]
theorem mem_lagrangeMultipliers_iff (P : MultiobjectiveProblem H q m p) {xBar : H}
    {alpha : Fin q → ℝ} {lam : Fin m → ℝ} {mu : Fin p → ℝ} :
    (alpha, lam, mu) ∈ P.lagrangeMultipliers xBar ↔
      (∀ l : Fin q, 0 ≤ alpha l) ∧ alpha ≠ 0 ∧
      (∀ i : Fin m, 0 ≤ lam i) ∧
      gradient (fun x ↦ P.lagrangian x alpha lam mu) xBar = 0 ∧
      (∀ i : Fin m, lam i * P.ineqCon i xBar = 0) := Iff.rfl

/-- Any multiobjective multiplier `(alpha, lam, mu) ∈ A(xBar)` induces a multiplier `(lam, mu)`
for the scalarized problem `P.scalarize alpha`. -/
theorem mem_scalarize_lagrangeMultipliers_of_mem (P : MultiobjectiveProblem H q m p) {xBar : H}
    {alpha : Fin q → ℝ} {lam : Fin m → ℝ} {mu : Fin p → ℝ}
    (hmult : (alpha, lam, mu) ∈ P.lagrangeMultipliers xBar) :
    (lam, mu) ∈ (P.scalarize alpha).lagrangeMultipliers xBar :=
  ⟨hmult.2.2.1, hmult.2.2.2.1, hmult.2.2.2.2⟩

/-- A feasible point $\bar{x} \in X$ is *stationary* for `(MP)` if $A(\bar{x}) \neq \emptyset$. -/
def IsStationaryPoint (P : MultiobjectiveProblem H q m p) (xBar : H) : Prop :=
  xBar ∈ P.feasibleSet ∧ (P.lagrangeMultipliers xBar).Nonempty

/-- Definitional unfolding of `MultiobjectiveProblem.IsStationaryPoint`. -/
theorem isStationaryPoint_def (P : MultiobjectiveProblem H q m p) (xBar : H) :
    P.IsStationaryPoint xBar = (xBar ∈ P.feasibleSet ∧ (P.lagrangeMultipliers xBar).Nonempty) :=
  rfl

/-- Logical characterization of `MultiobjectiveProblem.IsStationaryPoint`. -/
@[simp, grind =]
theorem isStationaryPoint_iff (P : MultiobjectiveProblem H q m p) {xBar : H} :
    P.IsStationaryPoint xBar ↔ xBar ∈ P.feasibleSet ∧ (P.lagrangeMultipliers xBar).Nonempty :=
  Iff.rfl

/-! ### 3. Proposition 5.3 and Theorem 5.4 -/

private lemma tendsto_slope_at_zero {φ : H → ℝ} {xBar v : H}
    (hφ : DifferentiableAt ℝ φ xBar) {t : ℕ → ℝ} {vSeq : ℕ → H}
    (ht_pos : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0)) (hv : Tendsto vSeq atTop (𝓝 v)) :
    Tendsto (fun k ↦ (φ (xBar + t k • vSeq k) - φ xBar) / t k) atTop
      (𝓝 ⟪gradient φ xBar, v⟫_ℝ) := by
  have hgrad := hφ.hasGradientAt
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL, hasFDerivAt_iff_tendsto] at hgrad
  have hstep_tendsto : Tendsto (fun k ↦ xBar + t k • vSeq k) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (ht0.smul hv)
  have hcomp := hgrad.comp hstep_tendsto
  rw [tendsto_zero_iff_norm_tendsto_zero] at hcomp
  have hquot_zero : Tendsto (fun k ↦
      (φ (xBar + t k • vSeq k) - φ xBar - ⟪gradient φ xBar, t k • vSeq k⟫_ℝ) / t k)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero
      (g := fun k ↦ ‖xBar + t k • vSeq k - xBar‖⁻¹ *
        ‖φ (xBar + t k • vSeq k) - φ xBar -
          (innerSL ℝ (gradient φ xBar)) (xBar + t k • vSeq k - xBar)‖ *
        ‖vSeq k‖)
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht_pos k)]
      have hdiff : xBar + t k • vSeq k - xBar = t k • vSeq k := add_sub_cancel_left xBar _
      have h1 : ‖xBar + t k • vSeq k - xBar‖⁻¹ *
          ‖φ (xBar + t k • vSeq k) - φ xBar -
            (innerSL ℝ (gradient φ xBar)) (xBar + t k • vSeq k - xBar)‖ *
          ‖vSeq k‖ =
          |φ (xBar + t k • vSeq k) - φ xBar - ⟪gradient φ xBar, t k • vSeq k⟫_ℝ| / t k := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (ht_pos k).le, innerSL_apply_apply,
          Real.norm_eq_abs]
        by_cases hvk : ‖vSeq k‖ = 0
        · have hvk0 : vSeq k = 0 := norm_eq_zero.mp hvk
          simp [hvk0]
        · rw [mul_inv, mul_comm (t k)⁻¹ (‖vSeq k‖)⁻¹]
          field_simp [hvk, (ht_pos k).ne']
      rw [← h1]
    · simpa using hcomp.mul hv.norm
  have hlin : Tendsto (fun k ↦ ⟪gradient φ xBar, vSeq k⟫_ℝ) atTop (𝓝 ⟪gradient φ xBar, v⟫_ℝ) :=
    tendsto_const_nhds.inner hv
  have hsum := hquot_zero.add hlin
  rw [zero_add] at hsum
  refine hsum.congr fun k ↦ ?_
  rw [inner_smul_right]
  field_simp [(ht_pos k).ne']
  ring

/-- **Proposition 5.3 (First part)**: If $\bar{x} \in X$ is a local weak efficient solution of
`(MP)`, then for every tangent direction $v \in T(\bar{x}, X)$, there exists $l \in L$ such that
$\langle \nabla \varphi_l(\bar{x}), v \rangle \ge 0$. -/
theorem exists_obj_gradient_inner_nonneg_of_isLocalWeakEfficient
    (P : MultiobjectiveProblem H q m p) {xBar : H}
    (hweak : P.IsLocalWeakEfficient xBar)
    (hφ : ∀ l : Fin q, DifferentiableAt ℝ (P.obj l) xBar)
    {v : H} (hv : v ∈ posTangentConeAt P.feasibleSet xBar) :
    ∃ l : Fin q, 0 ≤ ⟪gradient (P.obj l) xBar, v⟫_ℝ := by
  by_contra hall
  push Not at hall
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos] at hv
  rcases hv with ⟨t, vSeq, ht_pos, ht0, hv_lim, hmemX⟩
  have hx_tendsto : Tendsto (fun k ↦ xBar + t k • vSeq k) atTop (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add (ht0.smul hv_lim)
  rcases hweak with ⟨_, U, hU, hmin⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hx_tendsto.eventually hU)
  have hev_lt : ∀ l : Fin q, ∀ᶠ k in atTop, P.obj l (xBar + t k • vSeq k) < P.obj l xBar := by
    intro l
    have hslope := tendsto_slope_at_zero (hφ l) ht_pos ht0 hv_lim
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hslope.eventually (Iio_mem_nhds (hall l)))
    rw [eventually_atTop]
    refine ⟨N₁, fun k hk ↦ ?_⟩
    have hdiv := hN₁ k hk
    rw [div_lt_iff₀ (ht_pos k), zero_mul, sub_lt_zero] at hdiv
    exact hdiv
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (eventually_all.mpr hev_lt)
  let k := max N₀ N₁
  have hmemU : xBar + t k • vSeq k ∈ P.feasibleSet ∩ U :=
    ⟨hmemX k, hN₀ k (le_max_left N₀ N₁)⟩
  obtain ⟨l₀, hl₀⟩ := hmin (xBar + t k • vSeq k) hmemU
  exact not_lt_of_ge hl₀ (hN₁ k (le_max_right N₀ N₁) l₀)

/-- **Proposition 5.3 (Supremum form)**: Under the hypotheses of Proposition 5.3 with $q \ge 1$,
$\max\{\langle \nabla \varphi_l(\bar{x}), v \rangle \mid l \in L\} \ge 0$ for every
$v \in T(\bar{x}, X)$. -/
theorem sup'_obj_gradient_inner_nonneg_of_isLocalWeakEfficient [NeZero q]
    (P : MultiobjectiveProblem H q m p) {xBar : H}
    (hweak : P.IsLocalWeakEfficient xBar)
    (hφ : ∀ l : Fin q, DifferentiableAt ℝ (P.obj l) xBar)
    {v : H} (hv : v ∈ posTangentConeAt P.feasibleSet xBar) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty fun l : Fin q ↦ ⟪gradient (P.obj l) xBar, v⟫_ℝ := by
  rw [Finset.le_sup'_iff]
  obtain ⟨l, hl⟩ := P.exists_obj_gradient_inner_nonneg_of_isLocalWeakEfficient hweak hφ hv
  exact ⟨l, Finset.mem_univ l, hl⟩

/-- **Proposition 5.3 (Multiplier existence)**: If $\bar{x} \in X$ is a local weak efficient
solution of `(MP)` and MSCQ holds at $\bar{x}$, then $A(\bar{x})$ is nonempty. -/
theorem lagrangeMultipliers_nonempty_of_isLocalWeakEfficient_of_mscq
    (P : MultiobjectiveProblem H q m p) {xBar : H}
    (hweak : P.IsLocalWeakEfficient xBar)
    (hφ : ∀ l : Fin q, DifferentiableAt ℝ (P.obj l) xBar)
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (P.ineqCon i) xBar)
    (hh : ∀ j : Fin p, DifferentiableAt ℝ (P.eqCon j) xBar)
    (hmscq : P.HasMSCQ xBar) :
    (P.lagrangeMultipliers xBar).Nonempty := by
  have hacq : posTangentConeAt P.feasibleSet xBar = P.linearizedCone xBar :=
    P.toConstraintProblem.posTangentConeAt_eq_linearizedCone_of_mscq hg hh hmscq
  let κ := Fin q ⊕ ({i : Fin m // i ∈ P.activeIndexSet xBar} ⊕ (Fin p ⊕ Fin p))
  let a : κ → H := fun s ↦ match s with
    | Sum.inl l => gradient (P.obj l) xBar
    | Sum.inr (Sum.inl i) => gradient (P.ineqCon i.1) xBar
    | Sum.inr (Sum.inr (Sum.inl j)) => gradient (P.eqCon j) xBar
    | Sum.inr (Sum.inr (Sum.inr j)) => -gradient (P.eqCon j) xBar
  obtain ⟨c, y, hc_nonneg, hc_sum, hy_nonneg, hcy_pos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_forall_coeff_add_dual_pos (K := ℝ) a
  classical
  let alpha : Fin q → ℝ := fun l ↦ c (Sum.inl l)
  let lam : Fin m → ℝ := fun i ↦
    if hi : i ∈ P.activeIndexSet xBar then c (Sum.inr (Sum.inl ⟨i, hi⟩)) else 0
  let mu : Fin p → ℝ := fun j ↦
    c (Sum.inr (Sum.inr (Sum.inl j))) - c (Sum.inr (Sum.inr (Sum.inr j)))
  have halpha_ne : alpha ≠ 0 := by
    intro halpha0
    let W : Submodule ℝ H := Submodule.span ℝ (Set.range a)
    have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range a)
    have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
    let yW : StrongDual ℝ W :=
      ⟨y.comp W.subtype, (y.comp W.subtype).continuous_of_finiteDimensional⟩
    let w₀ : W := (InnerProductSpace.toDual ℝ W).symm yW
    have hy_inner : ∀ s : κ, ⟪a s, (w₀ : H)⟫_ℝ = y (a s) := fun s ↦ by
      let asW : W := ⟨a s, Submodule.subset_span ⟨s, rfl⟩⟩
      rw [real_inner_comm]
      change ⟪w₀, asW⟫_ℝ = yW asW
      exact InnerProductSpace.toDual_symm_apply
    let v : H := -(w₀ : H)
    have hv_lin : v ∈ P.linearizedCone xBar := by
      refine ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩
      · have h1 := hy_nonneg (Sum.inr (Sum.inl ⟨i, hi⟩))
        have h2 := hy_inner (Sum.inr (Sum.inl ⟨i, hi⟩))
        dsimp only [a, v] at h1 h2 ⊢
        rw [inner_neg_right, h2]
        linarith
      · have h1 := hy_nonneg (Sum.inr (Sum.inr (Sum.inl j)))
        have h2 := hy_nonneg (Sum.inr (Sum.inr (Sum.inr j)))
        have h3 := hy_inner (Sum.inr (Sum.inr (Sum.inl j)))
        dsimp only [a, v] at h1 h2 h3 ⊢
        rw [map_neg] at h2
        rw [inner_neg_right, h3]
        linarith
    rw [← hacq] at hv_lin
    obtain ⟨l₁, hl₁⟩ := P.exists_obj_gradient_inner_nonneg_of_isLocalWeakEfficient hweak hφ hv_lin
    have hpos_l₁ := hcy_pos (Sum.inl l₁)
    have hcl₁ : c (Sum.inl l₁) = 0 := congrFun halpha0 l₁
    have hyl₁ := hy_inner (Sum.inl l₁)
    dsimp only [a, v] at hpos_l₁ hyl₁
    rw [inner_neg_right, hyl₁] at hl₁
    linarith
  refine ⟨(alpha, lam, mu), fun l ↦ hc_nonneg (Sum.inl l), halpha_ne, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · dsimp only [lam]
    split_ifs with hi
    · exact hc_nonneg (Sum.inr (Sum.inl ⟨i, hi⟩))
    · exact le_rfl
  · rw [P.gradient_lagrangian alpha lam mu hφ hg hh]
    have hsum_ineq : (∑ i : Fin m, lam i • gradient (P.ineqCon i) xBar) =
        ∑ i : {i : Fin m // i ∈ P.activeIndexSet xBar},
          c (Sum.inr (Sum.inl i)) • a (Sum.inr (Sum.inl i)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin m ↦ i ∈ P.activeIndexSet xBar)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ∉ P.activeIndexSet xBar),
          lam i • gradient (P.ineqCon i) xBar = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          dsimp only [lam]
          split_ifs
          exact zero_smul _ _
      have hfilter : Finset.univ.filter (fun i : Fin m ↦ i ∈ P.activeIndexSet xBar) =
          P.activeIndexSet xBar := by ext i; simp
      rw [h0, add_zero, hfilter, ← Finset.sum_coe_sort (P.activeIndexSet xBar)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hlam_i : lam i.1 = c (Sum.inr (Sum.inl i)) := by
        dsimp only [lam]
        split_ifs with h
        · rfl
        · exact False.elim (h i.2)
      rw [hlam_i]
    have hsum_eq : (∑ j : Fin p, mu j • gradient (P.eqCon j) xBar) =
        (∑ j : Fin p, c (Sum.inr (Sum.inr (Sum.inl j))) • a (Sum.inr (Sum.inr (Sum.inl j)))) +
          (∑ j : Fin p, c (Sum.inr (Sum.inr (Sum.inr j))) • a (Sum.inr (Sum.inr (Sum.inr j)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [mu, a, sub_smul, smul_neg]
      abel
    rw [hsum_ineq, hsum_eq, ← hc_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    dsimp only [alpha, a]
    rw [add_assoc]
  · dsimp only [lam]
    split_ifs with hi
    · simp only [mem_activeIndexSet_iff] at hi
      rw [hi, mul_zero]
    · rw [zero_mul]

/-- **Proposition 5.3 (Full statement)**: If $\bar{x} \in X$ is a local weak efficient solution
of `(MP)` and MSCQ holds at $\bar{x}$, then for every $v \in T(\bar{x}, X)$ there exists
$l \in L$ with $\langle \nabla \varphi_l(\bar{x}), v \rangle \ge 0$, and $A(\bar{x})$ is
nonempty. -/
theorem proposition_5_3 (P : MultiobjectiveProblem H q m p) {xBar : H}
    (hweak : P.IsLocalWeakEfficient xBar)
    (hφ : ∀ l : Fin q, DifferentiableAt ℝ (P.obj l) xBar)
    (hg : ∀ i : Fin m, DifferentiableAt ℝ (P.ineqCon i) xBar)
    (hh : ∀ j : Fin p, DifferentiableAt ℝ (P.eqCon j) xBar)
    (hmscq : P.HasMSCQ xBar) :
    (∀ v ∈ posTangentConeAt P.feasibleSet xBar,
      ∃ l : Fin q, 0 ≤ ⟪gradient (P.obj l) xBar, v⟫_ℝ) ∧
    (P.lagrangeMultipliers xBar).Nonempty :=
  ⟨fun _ hv ↦ P.exists_obj_gradient_inner_nonneg_of_isLocalWeakEfficient hweak hφ hv,
   P.lagrangeMultipliers_nonempty_of_isLocalWeakEfficient_of_mscq hweak hφ hg hh hmscq⟩

/-- **Theorem 5.4**: Suppose that $\bar{x}$ is a stationary point of `(MP)`
with $(\bar{\alpha}, \bar{\lambda}, \bar{\mu}) \in A(\bar{x})$. Assume that for every
$v \in [T(\bar{x}, X) \cap K(\bar{x})] \setminus \{0\}$ and for any
$z \in \partial^2 \mathcal{L}(\bar{x}, \bar{\alpha}, \bar{\lambda}, \bar{\mu})(v)$, one has
$\langle z, v \rangle > 0$. Then $\bar{x}$ is an isolated local solution of order $2$ of `(MP)`. -/
theorem secondOrder_sufficient [FiniteDimensional ℝ H]
    (P : MultiobjectiveProblem H q m p) (hP : P.IsC11Problem) {xBar : H}
    (hxBar : xBar ∈ P.feasibleSet) {alpha : Fin q → ℝ} {lam : Fin m → ℝ} {mu : Fin p → ℝ}
    (hmult : (alpha, lam, mu) ∈ P.lagrangeMultipliers xBar)
    (hpos : ∀ v ∈ posTangentConeAt P.feasibleSet xBar ∩ P.criticalCone xBar, v ≠ 0 →
      ∀ z ∈ secondOrderSubdiff (fun x ↦ P.lagrangian x alpha lam mu) xBar v, 0 < ⟪z, v⟫_ℝ) :
    P.IsIsolatedLocalSolOrder2 xBar := by
  by_contra hnot
  rw [P.isIsolatedLocalSolOrder2_iff] at hnot
  push Not at hnot
  have hex : ∀ k : ℕ, ∃ x ∈ P.feasibleSet ∩ Metric.ball xBar (1 / ((k : ℝ) + 1)),
      ∀ l : Fin q, P.obj l x - P.obj l xBar < (1 / ((k : ℝ) + 1)) * ‖x - xBar‖ ^ 2 := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact hnot hxBar (1 / ((k : ℝ) + 1)) hk_pos
      (Metric.ball xBar (1 / ((k : ℝ) + 1))) (Metric.ball_mem_nhds xBar hk_pos)
  choose xSeq hxSeq_mem hxSeq_lt using hex
  have hnonempty_q : Nonempty (Fin q) := by
    by_contra hq_empty
    apply hmult.2.1
    ext l
    exact False.elim (hq_empty ⟨l⟩)
  obtain ⟨l₀⟩ := hnonempty_q
  have hxSeq_ne : ∀ k : ℕ, xSeq k ≠ xBar := fun k hxeq ↦ by
    have hlt := hxSeq_lt k l₀
    rw [hxeq] at hlt
    simp at hlt
  let t : ℕ → ℝ := fun k ↦ ‖xSeq k - xBar‖
  have ht_pos : ∀ k, 0 < t k := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hxSeq_ne k))
  have ht_tendsto : Tendsto t atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    dsimp only [t]
    rw [Real.norm_of_nonneg (norm_nonneg _), ← dist_eq_norm]
    exact (Metric.mem_ball.mp (hxSeq_mem k).2).le
  let vSeq : ℕ → H := fun k ↦ (t k)⁻¹ • (xSeq k - xBar)
  have hv_norm : ∀ k, ‖vSeq k‖ = 1 := fun k ↦ by
    dsimp only [vSeq, t]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hxSeq_ne k)))]
  have hv_bdd : Bornology.IsBounded (Set.range vSeq) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hv_norm k).le
  obtain ⟨v, _, φ, hφ_mono, hφ_lim⟩ :=
    tendsto_subseq_of_bounded hv_bdd fun k ↦ Set.mem_range_self k
  have hv_ne : v ≠ 0 := by
    have hnorm1 : ‖v‖ = 1 := by
      have hlim : Tendsto (fun k ↦ ‖vSeq (φ k)‖) atTop (𝓝 ‖v‖) := hφ_lim.norm
      simp only [hv_norm] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    exact norm_ne_zero_iff.mp (by rw [hnorm1]; exact one_ne_zero)
  have hv_tan : v ∈ posTangentConeAt P.feasibleSet xBar := by
    rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos]
    refine ⟨fun k ↦ t (φ k), fun k ↦ vSeq (φ k), fun k ↦ ht_pos (φ k),
      ht_tendsto.comp hφ_mono.tendsto_atTop, hφ_lim, fun k ↦ ?_⟩
    have hstep : xBar + t (φ k) • vSeq (φ k) = xSeq (φ k) := by
      dsimp only [vSeq]
      rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul, add_sub_cancel]
    rw [hstep]
    exact (hxSeq_mem (φ k)).1
  have hv_lin : v ∈ P.linearizedCone xBar :=
    P.toConstraintProblem.posTangentConeAt_subset_linearizedCone hxBar
      (fun i ↦ (hP.2.1 i).1.differentiable one_ne_zero xBar)
      (fun j ↦ (hP.2.2 j).1.differentiable one_ne_zero xBar) hv_tan
  have hv_obj_le : ∀ l : Fin q, ⟪gradient (P.obj l) xBar, v⟫_ℝ ≤ 0 := by
    intro l
    have hslope := tendsto_slope_at_zero (hφ := (hP.1 l).1.differentiable one_ne_zero xBar)
      (fun k ↦ ht_pos (φ k)) (ht_tendsto.comp hφ_mono.tendsto_atTop) hφ_lim
    have hstep : ∀ k, xBar + t (φ k) • vSeq (φ k) = xSeq (φ k) := fun k ↦ by
      dsimp only [vSeq]
      rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul, add_sub_cancel]
    have hslope' : Tendsto (fun k ↦ (P.obj l (xSeq (φ k)) - P.obj l xBar) / t (φ k)) atTop
        (𝓝 ⟪gradient (P.obj l) xBar, v⟫_ℝ) := by
      simpa only [Function.comp_apply, hstep] using hslope
    have hrhs_lim : Tendsto (fun k ↦ (1 / (((φ k : ℝ)) + 1)) * t (φ k)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).mul
        (ht_tendsto.comp hφ_mono.tendsto_atTop)
    refine le_of_tendsto_of_tendsto hslope' hrhs_lim (Eventually.of_forall fun k ↦ ?_)
    rw [div_le_iff₀ (ht_pos (φ k))]
    have hlt := (hxSeq_lt (φ k) l).le
    have hsq : ‖xSeq (φ k) - xBar‖ ^ 2 = t (φ k) * t (φ k) := by dsimp only [t]; ring
    rw [hsq] at hlt
    linarith
  have hv_obj_eq : ∃ l : Fin q, ⟪gradient (P.obj l) xBar, v⟫_ℝ = 0 := by
    by_contra hno_zero
    push Not at hno_zero
    have hlt_all : ∀ l : Fin q, ⟪gradient (P.obj l) xBar, v⟫_ℝ < 0 := fun l ↦
      lt_of_le_of_ne (hv_obj_le l) (hno_zero l)
    have hL0 := congrArg (fun u ↦ ⟪u, v⟫_ℝ) hmult.2.2.2.1
    rw [P.gradient_lagrangian alpha lam mu
      (fun l ↦ (hP.1 l).1.differentiable one_ne_zero xBar)
      (fun i ↦ (hP.2.1 i).1.differentiable one_ne_zero xBar)
      (fun j ↦ (hP.2.2 j).1.differentiable one_ne_zero xBar),
      inner_add_left, inner_add_left, inner_zero_left] at hL0
    simp only [sum_inner, inner_smul_left, RCLike.conj_to_real] at hL0
    have hsum_obj_neg : ∑ l : Fin q, alpha l * ⟪gradient (P.obj l) xBar, v⟫_ℝ < 0 := by
      have hex_pos : ∃ l₁ : Fin q, 0 < alpha l₁ := by
        by_contra hall0
        push Not at hall0
        apply hmult.2.1
        ext l
        exact le_antisymm (hall0 l) (hmult.1 l)
      obtain ⟨l₁, hl₁⟩ := hex_pos
      have hpos_neg : 0 < -(∑ l : Fin q, alpha l * ⟪gradient (P.obj l) xBar, v⟫_ℝ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_pos'
          (fun l _ ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hmult.1 l) (hv_obj_le l)))
          ⟨l₁, Finset.mem_univ l₁, neg_pos.mpr (mul_neg_of_pos_of_neg hl₁ (hlt_all l₁))⟩
      linarith
    have hsum_ineq : ∑ i : Fin m, lam i * ⟪gradient (P.ineqCon i) xBar, v⟫_ℝ ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      by_cases hi : i ∈ P.activeIndexSet xBar
      · exact mul_nonpos_of_nonneg_of_nonpos (hmult.2.2.1 i) (hv_lin.1 i hi)
      · have hne : P.ineqCon i xBar ≠ 0 := by simpa [mem_activeIndexSet_iff] using hi
        have hlam0 : lam i = 0 := (mul_eq_zero.mp (hmult.2.2.2.2 i)).resolve_right hne
        simp [hlam0]
    have hsum_eq : ∑ j : Fin p, mu j * ⟪gradient (P.eqCon j) xBar, v⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hv_lin.2 j]
    linarith
  have hv_crit : v ∈ P.criticalCone xBar := ⟨hv_obj_le, hv_obj_eq, hv_lin.1, hv_lin.2⟩
  let L : H → ℝ := fun x ↦ P.lagrangian x alpha lam mu
  have hL_c11 : IsC11 L := hP.lagrangian alpha lam mu
  have hclaim : ∀ k : ℕ, ∃ z' ∈ secondOrderSubdiff L
      (Classical.choose (secondOrder_taylor_c11 isOpen_univ (hL_c11.isC11On Set.univ)
        (Set.subset_univ (segment ℝ xBar (xSeq (φ k))))).2) (vSeq (φ k)),
      (1 / 2 : ℝ) * ⟪z', vSeq (φ k)⟫_ℝ ≤
        (1 / (((φ k : ℝ)) + 1)) * (∑ l : Fin q, alpha l) := by
    intro k
    have h2 := (secondOrder_taylor_c11 isOpen_univ (hL_c11.isC11On Set.univ)
      (Set.subset_univ (segment ℝ xBar (xSeq (φ k))))).2
    set ξk := Classical.choose h2
    obtain ⟨_, z, hz, hineq⟩ := Classical.choose_spec h2
    rw [hmult.2.2.2.1, inner_zero_left, sub_zero] at hineq
    have hx_eq : xSeq (φ k) - xBar = t (φ k) • vSeq (φ k) := by
      dsimp only [vSeq]
      rw [smul_smul, mul_inv_cancel₀ (ht_pos (φ k)).ne', one_smul]
    rw [hx_eq] at hineq
    have hz_t : z ∈ secondOrderSubdiff L (Classical.choose h2) (t (φ k) • vSeq (φ k)) := by
      simpa only [hx_eq] using hz
    change z ∈ secondOrderSubdiff L ξk (t (φ k) • vSeq (φ k)) at hz_t
    have hz_smul : z ∈ (fun w ↦ t (φ k) • w) '' secondOrderSubdiff L ξk (vSeq (φ k)) := by
      rwa [← secondOrderSubdiff_smul_nonneg isOpen_univ (hL_c11.isC11On Set.univ)
        (Set.mem_univ ξk) (ht_pos (φ k)).le (vSeq (φ k))]
    rcases hz_smul with ⟨z', hz', rfl⟩
    refine ⟨z', hz', ?_⟩
    rw [inner_smul_left, inner_smul_right] at hineq
    simp only [RCLike.conj_to_real] at hineq
    have hL_diff : L (xSeq (φ k)) - L xBar ≤
        (1 / (((φ k : ℝ)) + 1)) * (∑ l : Fin q, alpha l) * (t (φ k)) ^ 2 := by
      have hsum_obj : ∑ l : Fin q, alpha l * (P.obj l (xSeq (φ k)) - P.obj l xBar) ≤
          ∑ l : Fin q, alpha l * ((1 / (((φ k : ℝ)) + 1)) * (t (φ k)) ^ 2) :=
        Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_left (hxSeq_lt (φ k) l).le (hmult.1 l)
      have hsum_lam_x : ∑ i : Fin m, lam i * P.ineqCon i (xSeq (φ k)) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦
          mul_nonpos_of_nonneg_of_nonpos (hmult.2.2.1 i) ((hxSeq_mem (φ k)).1.1 i)
      have hsum_lam_xBar : ∑ i : Fin m, lam i * P.ineqCon i xBar = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hmult.2.2.2.2 i
      have hsum_mu_x : ∑ j : Fin p, mu j * P.eqCon j (xSeq (φ k)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [(hxSeq_mem (φ k)).1.2 j]
      have hsum_mu_xBar : ∑ j : Fin p, mu j * P.eqCon j xBar = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hxBar.2 j]
      have hobj_expand : (∑ l : Fin q, alpha l * P.obj l (xSeq (φ k))) -
          (∑ l : Fin q, alpha l * P.obj l xBar) =
          ∑ l : Fin q, alpha l * (P.obj l (xSeq (φ k)) - P.obj l xBar) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      have hfactor : ∑ l : Fin q, alpha l * ((1 / (((φ k : ℝ)) + 1)) * (t (φ k)) ^ 2) =
          (1 / (((φ k : ℝ)) + 1)) * (∑ l : Fin q, alpha l) * (t (φ k)) ^ 2 := by
        rw [← Finset.sum_mul]
        ring
      dsimp only [L, lagrangian, t] at hsum_obj hfactor ⊢
      linarith
    have htsq : 0 < (t (φ k)) ^ 2 := sq_pos_of_pos (ht_pos (φ k))
    have hcomb : (1 / 2 : ℝ) * (t (φ k)) ^ 2 * ⟪z', vSeq (φ k)⟫_ℝ ≤
        (1 / (((φ k : ℝ)) + 1)) * (∑ l : Fin q, alpha l) * (t (φ k)) ^ 2 := by linarith
    exact le_of_mul_le_mul_right (by linarith) htsq
  choose z'Seq hz'_mem hz'_le using hclaim
  set ξSeq : ℕ → H := fun k ↦ Classical.choose (secondOrder_taylor_c11 isOpen_univ
    (hL_c11.isC11On Set.univ) (Set.subset_univ (segment ℝ xBar (xSeq (φ k))))).2
  have hξ_tendsto : Tendsto ξSeq atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (ht_tendsto.comp hφ_mono.tendsto_atTop)
    have hξ_seg := (Classical.choose_spec (secondOrder_taylor_c11 isOpen_univ
      (hL_c11.isC11On Set.univ) (Set.subset_univ (segment ℝ xBar (xSeq (φ k))))).2).1
    rcases (segment_eq_image' ℝ xBar (xSeq (φ k))).subset hξ_seg with ⟨s, hs, hs_eq⟩
    have hsub : ξSeq k - xBar = s • (xSeq (φ k) - xBar) := by
      dsimp only [ξSeq]
      rw [← hs_eq, add_sub_cancel_left]
    rw [hsub, norm_smul, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  obtain ⟨U, hU, K, hK⟩ := secondOrderSubdiff_locally_bounded isOpen_univ (hL_c11.isC11On Set.univ)
    (Set.mem_univ xBar)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hξ_tendsto.eventually hU)
  have hz'_bdd : Bornology.IsBounded (Set.range (fun k ↦ z'Seq (k + M))) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨(K : ℝ), ?_⟩
    rintro _ ⟨k, rfl⟩
    have hb := hK (ξSeq (k + M)) (hM (k + M) (Nat.le_add_left M k)) (vSeq (φ (k + M)))
      (z'Seq (k + M)) (hz'_mem (k + M))
    rwa [hv_norm, mul_one] at hb
  obtain ⟨zStar, _, ψsub, hψ_mono, hψ_lim⟩ :=
    tendsto_subseq_of_bounded hz'_bdd fun k ↦ Set.mem_range_self k
  have hzStar_mem : zStar ∈ secondOrderSubdiff L xBar v :=
    secondOrderSubdiff_graph_closed isOpen_univ (hL_c11.isC11On Set.univ) (Set.mem_univ xBar)
      ((hξ_tendsto.comp (tendsto_add_atTop_nat M)).comp hψ_mono.tendsto_atTop)
      ((hφ_lim.comp (tendsto_add_atTop_nat M)).comp hψ_mono.tendsto_atTop)
      hψ_lim fun k ↦ hz'_mem (ψsub k + M)
  have hzStar_le : ⟪zStar, v⟫_ℝ ≤ 0 := by
    have hlim_lhs : Tendsto (fun k ↦ (1 / 2 : ℝ) * ⟪z'Seq (ψsub k + M), vSeq (φ (ψsub k + M))⟫_ℝ)
        atTop (𝓝 ((1 / 2 : ℝ) * ⟪zStar, v⟫_ℝ)) :=
      tendsto_const_nhds.mul
        (hψ_lim.inner ((hφ_lim.comp (tendsto_add_atTop_nat M)).comp hψ_mono.tendsto_atTop))
    have hlim_rhs : Tendsto
        (fun k ↦ (1 / (((φ (ψsub k + M) : ℝ)) + 1)) * (∑ l : Fin q, alpha l)) atTop (𝓝 0) := by
      simpa using
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).comp
          ((tendsto_add_atTop_nat M).comp hψ_mono.tendsto_atTop)).mul_const
            (∑ l : Fin q, alpha l)
    have hhalf := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (Eventually.of_forall fun k ↦ hz'_le (ψsub k + M))
    linarith
  linarith [hpos v ⟨hv_tan, hv_crit⟩ hv_ne zStar hzStar_mem]

end ConesAndMultipliers

end MultiobjectiveProblem

/-! ### 4. Concrete Illustration (Example 5.5) -/

section Example55

private lemma hasDerivAt_half_mul_abs_real (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s * |s|) |t| t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * s * |s|) =ᶠ[𝓝 t] fun s ↦ -(1 / 2 : ℝ) * s ^ 2 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [abs_of_neg hs]
      ring
    rw [abs_of_neg ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    simpa using ((hasDerivAt_pow 2 t).const_mul (-(1 / 2 : ℝ)))
  · rw [abs_zero, hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [nhdsWithin_le_nhds
      (Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < 2 * ε))] with s hs
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_zero, mul_zero, zero_add,
      smul_eq_mul] at hs ⊢
    by_cases hs0 : s = 0
    · simp [hs0, hε]
    · have habs : |s⁻¹ * ((1 / 2 : ℝ) * s * |s|)| = (1 / 2 : ℝ) * |s| := by
        rw [abs_mul, abs_inv, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_abs]
        field_simp [abs_ne_zero.mpr hs0]
      rw [habs]
      linarith
  · have hev : (fun s : ℝ ↦ (1 / 2 : ℝ) * s * |s|) =ᶠ[𝓝 t] fun s ↦ (1 / 2 : ℝ) * s ^ 2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [abs_of_pos hs]
      ring
    rw [abs_of_pos ht]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    simpa using ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ))

/-- Multiobjective optimization problem `(MP)` from Example 5.5 on $\mathbb{R}$:
$\varphi_1(x) = x^2$, $\varphi_2(x) = \int_0^x |t|\,dt = \frac{1}{2}x|x|$, $g(x) = -x$. -/
noncomputable def example55Problem : MultiobjectiveProblem ℝ 2 1 0 where
  obj := ![fun x ↦ x ^ 2, fun x ↦ (1 / 2 : ℝ) * x * |x|]
  ineqCon := ![fun x ↦ -x]
  eqCon := ![]

/-- Integral identity $\varphi_2(x) = \int_0^x |t|\,dt$ in Example 5.5. -/
theorem example55Obj2_eq_integral (x : ℝ) :
    example55Problem.obj 1 x = ∫ t in (0 : ℝ)..x, |t| := by
  rw [intervalIntegral_abs_zero_left]
  rfl

/-- Objective multiplier $\bar{\alpha} = (1, 0)$ in Example 5.5. -/
def example55AlphaBar : Fin 2 → ℝ := ![1, 0]

/-- Constraint multiplier $\bar{\lambda} = (0)$ in Example 5.5. -/
def example55LamBar : Fin 1 → ℝ := ![0]

private lemma example55Problem_isC11 : example55Problem.IsC11Problem := by
  refine ⟨fun l ↦ ?_, fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩
  · fin_cases l
    · exact isC11_of_contDiff_two ((contDiff_id).pow 2)
    · rw [isC11_iff_isC11On_univ]
      refine isC11On_of_differentiableAt_locallyLipschitzOn isOpen_univ
        (fun x _ ↦ (hasDerivAt_half_mul_abs_real x).differentiableAt) ?_
      have hgrad : gradient (fun x : ℝ ↦ (1 / 2 : ℝ) * x * |x|) = fun x ↦ |x| := by
        ext x
        exact (hasDerivAt_half_mul_abs_real x).hasGradientAt.gradient
      change LocallyLipschitzOn Set.univ (gradient (fun x : ℝ ↦ (1 / 2 : ℝ) * x * |x|))
      rw [hgrad]
      refine fun x _ ↦ ⟨1, Set.univ, Filter.univ_mem, fun y _ z _ ↦ ?_⟩
      rw [edist_dist, edist_dist]
      simp only [ENNReal.coe_one, one_mul, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub y z)
  · fin_cases i
    exact isC11_of_contDiff_two contDiff_neg

private lemma example55_lagrangian_eq :
    (fun x : ℝ ↦ example55Problem.lagrangian x example55AlphaBar example55LamBar ![]) =
      fun x ↦ x ^ 2 := by
  ext x
  rw [MultiobjectiveProblem.lagrangian_def]
  simp [example55Problem, example55AlphaBar, example55LamBar, Fin.sum_univ_two]

/-- **Example 5.5 (Stationarity)**: $\bar{x} = 0$ is a stationary point of `example55Problem`
with multipliers $\bar{\alpha} = (1, 0)$ and $\bar{\lambda} = 0$. -/
theorem example55_stationary :
    (0 : ℝ) ∈ example55Problem.feasibleSet ∧
      (example55AlphaBar, example55LamBar, ![]) ∈ example55Problem.lagrangeMultipliers 0 := by
  refine ⟨⟨fun i ↦ ?_, fun j ↦ Fin.elim0 j⟩, fun l ↦ ?_, ?_, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · fin_cases i; simp [example55Problem]
  · fin_cases l <;> simp [example55AlphaBar]
  · intro h0
    have h := congrFun h0 0
    simp [example55AlphaBar] at h
  · fin_cases i; simp [example55LamBar]
  · rw [example55_lagrangian_eq]
    have hder : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa using hder.hasGradientAt.gradient
  · fin_cases i; simp [example55LamBar]

/-- **Example 5.5 (Tangent cone $T(0, X) = \mathbb{R}_+$)**. -/
theorem example55_tangentCone_eq :
    posTangentConeAt example55Problem.feasibleSet (0 : ℝ) = Set.Ici 0 := by
  have hfeas : example55Problem.feasibleSet = Set.Ici (0 : ℝ) := by
    ext x
    rw [MultiobjectiveProblem.mem_feasibleSet_iff, MultiobjectiveProblem.isFeasible_iff]
    simp [example55Problem]
  rw [hfeas]
  ext v
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos, Set.mem_Ici]
  constructor
  · rintro ⟨t, vSeq, ht_pos, _, hv_lim, hmem⟩
    exact ge_of_tendsto' (f := vSeq) (a := v) (b := 0) hv_lim fun k ↦ by
      have hk := hmem k
      rw [Set.mem_Ici, zero_add, smul_eq_mul] at hk
      exact nonneg_of_mul_nonneg_right hk (ht_pos k)
  · intro hv
    refine ⟨fun k ↦ 1 / ((k : ℝ) + 1), fun _ ↦ v, fun _ ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun k ↦ ?_⟩
    rw [Set.mem_Ici, zero_add, smul_eq_mul]
    exact mul_nonneg (by positivity) hv

/-- **Example 5.5 (Critical cone $K(0) = \mathbb{R}_+$)**. -/
theorem example55_criticalCone_eq :
    example55Problem.criticalCone (0 : ℝ) = Set.Ici 0 := by
  have hgrad0 : gradient (example55Problem.obj 0) 0 = 0 := by
    have h : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa [example55Problem] using h.hasGradientAt.gradient
  have hgrad1 : gradient (example55Problem.obj 1) 0 = 0 := by
    have h : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x * |x|) |(0 : ℝ)| 0 :=
      hasDerivAt_half_mul_abs_real 0
    simpa [example55Problem] using h.hasGradientAt.gradient
  have hg_grad : gradient (example55Problem.ineqCon 0) 0 = -1 := by
    have h : HasDerivAt (fun x : ℝ ↦ -x) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
    simpa [example55Problem] using h.hasGradientAt.gradient
  ext v
  rw [MultiobjectiveProblem.mem_criticalCone_iff, Set.mem_Ici]
  constructor
  · rintro ⟨_, _, hineq, _⟩
    have hact : (0 : Fin 1) ∈ example55Problem.activeIndexSet 0 := by
      rw [MultiobjectiveProblem.activeIndexSet_def]
      simp [example55Problem]
    have h1 := hineq 0 hact
    rw [hg_grad] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    linarith
  · intro hv
    refine ⟨fun l ↦ ?_, ⟨0, by simp [hgrad0]⟩, fun i _ ↦ ?_, fun j ↦ Fin.elim0 j⟩
    · fin_cases l <;> simp [hgrad0, hgrad1]
    · fin_cases i
      change ⟪gradient (example55Problem.ineqCon 0) 0, v⟫_ℝ ≤ 0
      rw [hg_grad]
      simp only [RCLike.inner_apply, conj_trivial]
      linarith

/-- **Example 5.5 (Second-order subdifferential of the Lagrangian)**:
$\partial^2 \mathcal{L}(0, \bar{\alpha}, \bar{\lambda})(v) = \{2v\}$. -/
theorem example55_secondOrderSubdiff_lagrangian (v : ℝ) :
    secondOrderSubdiff
      (fun x : ℝ ↦ example55Problem.lagrangian x example55AlphaBar example55LamBar ![])
      0 v = {2 * v} := by
  rw [example55_lagrangian_eq]
  have hc2 : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) := (contDiff_id).pow 2
  rw [secondOrderSubdiff_eq_singleton_hessian (hc2.contDiffAt) v]
  congr 1
  have hgrad_fn : gradient (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by
    ext x
    have h : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact h.hasGradientAt.gradient
  rw [hgrad_fn]
  have hlin : (fun x : ℝ ↦ 2 * x) = (2 : ℝ) • (id : ℝ → ℝ) := by
    ext x
    simp [mul_comm]
  rw [hlin, fderiv_const_smul differentiableAt_id, fderiv_id]
  simp [mul_comm]

/-- **Example 5.5 (Application of Theorem 5.4)**: $\bar{x} = 0$ is an isolated local solution of
order $2$ of `example55Problem`. -/
theorem example55_isolated_local_sol_order2 :
    example55Problem.IsIsolatedLocalSolOrder2 0 := by
  obtain ⟨hxBar, hmult⟩ := example55_stationary
  refine example55Problem.secondOrder_sufficient example55Problem_isC11 hxBar hmult ?_
  intro v ⟨hv_tan, _⟩ hv_ne z hz
  rw [example55_tangentCone_eq, Set.mem_Ici] at hv_tan
  have hv_pos : 0 < v := lt_of_le_of_ne hv_tan (Ne.symm hv_ne)
  rw [example55_secondOrderSubdiff_lagrangian, Set.mem_singleton_iff] at hz
  rw [hz]
  simp only [RCLike.inner_apply, conj_trivial]
  nlinarith [sq_pos_of_pos hv_pos]

end Example55

end Papers.arxiv_2412_19557
