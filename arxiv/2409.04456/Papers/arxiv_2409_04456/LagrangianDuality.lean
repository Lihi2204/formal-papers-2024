module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huayan Zhang, Ruibin Bai, Tie-Yan Liu, Jiawei Li, Bingchen Lin, and Jianfeng Ren,
"Pattern based learning and optimisation through pricing for bin packing problem",
arXiv:2409.04456, https://arxiv.org/abs/2409.04456.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical formulations, algorithms, and results formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.Convex.FenchelRockafellar

/-!
# Constrained Optimization and Lagrangian Duality (`arXiv:2409.04456`, Section 2.3)

Formalization of the primal constrained optimization problem, Lagrangian, Lagrangian dual problem,
weak duality, zero-duality-gap optimality, and Lagrangian saddle-point sufficiency from Section 2.3
of Zhang, Bai, Liu, Li, Lin, and Ren (`arXiv:2409.04456`), together with the bridge to
`TauCeti.ineqLagrangian` and `TauCeti.IsLagrangianSaddleOn`, an analysis of the stated sufficiency
claim (see `README.md` Formalization Notes), and concrete linear-programming instantiations.

## Main declarations

* `Papers.«arxiv_2409_04456».ConstrainedProgram`: primal optimization program `(domain, obj,
  ineqCon,
  eqCon)` over an arbitrary domain `E`, inequality constraints `u_i(x) ≤ 0`, and equality
  constraints `v_j(x) = 0`.
* `Papers.«arxiv_2409_04456».ConstrainedProgram.IsFeasible`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.feasibleSet`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.IsOptimal`: feasibility, feasible region, and primal
  optimality.
* `Papers.«arxiv_2409_04456».ConstrainedProgram.splitConstraints`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.splitMultipliers`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.lagrangian`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.lagrangian_eq_ineqLagrangian`: splitting equality
  constraints into symmetric inequalities to bridge `ConstrainedProgram.lagrangian` with
  `TauCeti.ineqLagrangian`.
* `Papers.«arxiv_2409_04456».ConstrainedProgram.IsSaddlePoint`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.isSaddlePoint_iff_isLagrangianSaddleOn`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.isSaddlePoint_iff_feasible_compl`: Lagrangian saddle
  points and their equivalence with feasibility, dual nonnegativity, complementarity, and domain
  minimization.
* `Papers.«arxiv_2409_04456».ConstrainedProgram.dualObj`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.primalVal`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.dualFeasibleSet`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.dualVal`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.dualObj_le_obj_of_feasible`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.sSup_dualObj_le_sInf_primalObj`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.isOptimal_of_duality_gap_zero`: dual objective, weak
  duality, and optimality from zero duality gap.
* `Papers.«arxiv_2409_04456».ConstrainedProgram.isOptimal_of_lagrangian_min_feasible_compl`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.dualObj_le_of_lagrangian_min_feasible_compl`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.lagrangian_min_feasible_compl_duality`: repaired
  Lagrange sufficiency theorem via `TauCeti.isMinOn_of_isLagrangianSaddleOn`.
* `Papers.«arxiv_2409_04456».primalEx`,
  `Papers.«arxiv_2409_04456».erratum1_lagrangian_min_not_optimal`,
  `Papers.«arxiv_2409_04456».erratum1_feasible_lagrangian_min_not_optimal`: concrete 1D LP
  counterexample to the unguarded sufficiency statement in Section 2.3.
* `Papers.«arxiv_2409_04456».twoVarLP`, `Papers.«arxiv_2409_04456».twoVarLP_isOptimal`,
  `Papers.«arxiv_2409_04456».mixedTwoVarLP`, `Papers.«arxiv_2409_04456».mixedTwoVarLP_isOptimal`:
  concrete two-variable linear programming instantiations verified via
  `isOptimal_of_lagrangian_min_feasible_compl`.

## Source correspondence

Read against `main.tex` (`arXiv:2409.04456`, Section 2.3, lines
402–429):

* `\label{eqn:primal_obj}`, `\label{eqn:primal_inequation_const}`, `\label{eqn:primal_equal_const}`
  (Eqs. 4–6): `Papers.«arxiv_2409_04456».ConstrainedProgram`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.IsFeasible`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.IsOptimal`.
* Lagrange function `L(x, λ, η)` (line 414):
  `Papers.«arxiv_2409_04456».ConstrainedProgram.lagrangian`.
* Dual function `g(λ, η) = inf_x L(x, λ, η)` and dual maximization / weak duality (lines 417–428):
  `Papers.«arxiv_2409_04456».ConstrainedProgram.dualObj`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.dualObj_le_obj_of_feasible`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.sSup_dualObj_le_sInf_primalObj`,
  `Papers.«arxiv_2409_04456».ConstrainedProgram.isOptimal_of_duality_gap_zero`.
* Repaired Lagrangian sufficiency claim (line 416):
  `Papers.«arxiv_2409_04456».ConstrainedProgram.isOptimal_of_lagrangian_min_feasible_compl`,
  `Papers.«arxiv_2409_04456».erratum1_lagrangian_min_not_optimal`.
-/

@[expose] public section
noncomputable section

open Set Finset BigOperators

namespace Papers.«arxiv_2409_04456»

/-- A constrained optimization problem on carrier `E` with domain `domain`, objective `obj`,
inequality constraints `ineqCon i x ≤ 0`, and equality constraints `eqCon j x = 0`. -/
@[ext]
structure ConstrainedProgram (E ιIneq ιEq : Type*) where
  /-- Ambient constraint domain of decision variables. -/
  domain : Set E
  /-- Real-valued objective function to be minimized. -/
  obj : E → ℝ
  /-- Inequality constraint functions `u_i(x) ≤ 0`. -/
  ineqCon : ιIneq → E → ℝ
  /-- Equality constraint functions `v_j(x) = 0`. -/
  eqCon : ιEq → E → ℝ

namespace ConstrainedProgram

section FeasibilityAndOptimality

variable {E ιIneq ιEq : Type*}

/-- A point `x : E` is *feasible* for `P` if `x ∈ P.domain`, `P.ineqCon i x ≤ 0` for all `i`,
and `P.eqCon j x = 0` for all `j`. -/
def IsFeasible (P : ConstrainedProgram E ιIneq ιEq) (x : E) : Prop :=
  x ∈ P.domain ∧ (∀ i, P.ineqCon i x ≤ 0) ∧ ∀ j, P.eqCon j x = 0

/-- Defining characterization of `ConstrainedProgram.IsFeasible`. -/
theorem isFeasible_def (P : ConstrainedProgram E ιIneq ιEq) (x : E) :
    P.IsFeasible x ↔ x ∈ P.domain ∧ (∀ i, P.ineqCon i x ≤ 0) ∧ ∀ j, P.eqCon j x = 0 :=
  Iff.rfl

/-- Unfolding equivalence for `ConstrainedProgram.IsFeasible`. -/
@[simp, grind =]
theorem isFeasible_iff {P : ConstrainedProgram E ιIneq ιEq} {x : E} :
    P.IsFeasible x ↔ x ∈ P.domain ∧ (∀ i, P.ineqCon i x ≤ 0) ∧ ∀ j, P.eqCon j x = 0 :=
  Iff.rfl

/-- The feasible region `{x | P.IsFeasible x}` of `P`. -/
def feasibleSet (P : ConstrainedProgram E ιIneq ιEq) : Set E :=
  {x ∈ P.domain | (∀ i, P.ineqCon i x ≤ 0) ∧ ∀ j, P.eqCon j x = 0}

/-- Defining set-comprehension of `ConstrainedProgram.feasibleSet`. -/
theorem feasibleSet_def (P : ConstrainedProgram E ιIneq ιEq) :
    P.feasibleSet = {x ∈ P.domain | (∀ i, P.ineqCon i x ≤ 0) ∧ ∀ j, P.eqCon j x = 0} :=
  rfl

/-- Membership characterization of `ConstrainedProgram.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {P : ConstrainedProgram E ιIneq ιEq} {x : E} :
    x ∈ P.feasibleSet ↔ x ∈ P.domain ∧ (∀ i, P.ineqCon i x ≤ 0) ∧ ∀ j, P.eqCon j x = 0 :=
  Iff.rfl

/-- Equivalence between `x ∈ P.feasibleSet` and `P.IsFeasible x`. -/
theorem mem_feasibleSet_iff_isFeasible {P : ConstrainedProgram E ιIneq ιEq} {x : E} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x :=
  Iff.rfl

/-- Every feasible point belongs to `P.domain`. -/
theorem feasibleSet_subset_domain (P : ConstrainedProgram E ιIneq ιEq) :
    P.feasibleSet ⊆ P.domain :=
  fun _ hx ↦ hx.1

/-- A point `x : E` is *optimal* for `P` if it is feasible and minimizes `P.obj` over all feasible
points. -/
def IsOptimal (P : ConstrainedProgram E ιIneq ιEq) (x : E) : Prop :=
  P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x ≤ P.obj x'

/-- Defining characterization of `ConstrainedProgram.IsOptimal`. -/
theorem isOptimal_def (P : ConstrainedProgram E ιIneq ιEq) (x : E) :
    P.IsOptimal x ↔ P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x ≤ P.obj x' :=
  Iff.rfl

/-- Unfolding equivalence for `ConstrainedProgram.IsOptimal`. -/
@[simp, grind =]
theorem isOptimal_iff {P : ConstrainedProgram E ιIneq ιEq} {x : E} :
    P.IsOptimal x ↔ P.IsFeasible x ∧ ∀ x', P.IsFeasible x' → P.obj x ≤ P.obj x' :=
  Iff.rfl

/-- Optimality in terms of `IsMinOn` over `P.feasibleSet`. -/
theorem isOptimal_iff_isMinOn {P : ConstrainedProgram E ιIneq ιEq} {x : E} :
    P.IsOptimal x ↔ P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x := by
  simp [isOptimal_iff, isMinOn_iff]

/-- Combined inequality constraint family obtained by splitting each equality `v_j(x) = 0` into
`v_j(x) ≤ 0` and `-v_j(x) ≤ 0`. -/
def splitConstraints (P : ConstrainedProgram E ιIneq ιEq) : ιIneq ⊕ (ιEq ⊕ ιEq) → E → ℝ :=
  Sum.elim P.ineqCon (Sum.elim P.eqCon fun j x ↦ -P.eqCon j x)

/-- Defining formula for `ConstrainedProgram.splitConstraints`. -/
theorem splitConstraints_def (P : ConstrainedProgram E ιIneq ιEq) :
    P.splitConstraints = Sum.elim P.ineqCon (Sum.elim P.eqCon fun j x ↦ -P.eqCon j x) :=
  rfl

/-- Evaluation of `splitConstraints` on an inequality index `Sum.inl i`. -/
@[simp, grind =]
theorem splitConstraints_inl (P : ConstrainedProgram E ιIneq ιEq) (i : ιIneq) (x : E) :
    P.splitConstraints (Sum.inl i) x = P.ineqCon i x :=
  rfl

/-- Evaluation of `splitConstraints` on a positive equality index `Sum.inr (Sum.inl j)`. -/
@[simp, grind =]
theorem splitConstraints_inr_inl (P : ConstrainedProgram E ιIneq ιEq) (j : ιEq) (x : E) :
    P.splitConstraints (Sum.inr (Sum.inl j)) x = P.eqCon j x :=
  rfl

/-- Evaluation of `splitConstraints` on a negated equality index `Sum.inr (Sum.inr j)`. -/
@[simp, grind =]
theorem splitConstraints_inr_inr (P : ConstrainedProgram E ιIneq ιEq) (j : ιEq) (x : E) :
    P.splitConstraints (Sum.inr (Sum.inr j)) x = -P.eqCon j x :=
  rfl

/-- Exact identity between `P.feasibleSet` and
`TauCeti.ineqFeasibleSet P.domain P.splitConstraints`. -/
theorem feasibleSet_eq_ineqFeasibleSet (P : ConstrainedProgram E ιIneq ιEq) :
    P.feasibleSet = TauCeti.ineqFeasibleSet P.domain P.splitConstraints := by
  ext x
  simp only [mem_feasibleSet_iff, TauCeti.mem_ineqFeasibleSet_iff, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨hineq, heq⟩ (i | j | j)
    · exact hineq i
    · simp [heq j]
    · simp [heq j]
  · intro hall
    refine ⟨fun i ↦ hall (Sum.inl i), fun j ↦ ?_⟩
    have hpos : P.eqCon j x ≤ 0 := hall (Sum.inr (Sum.inl j))
    have hneg : -P.eqCon j x ≤ 0 := hall (Sum.inr (Sum.inr j))
    linarith

/-- Characterization of `P.IsFeasible x` via `TauCeti.ineqFeasibleSet`. -/
theorem isFeasible_iff_mem_ineqFeasibleSet (P : ConstrainedProgram E ιIneq ιEq) (x : E) :
    P.IsFeasible x ↔ x ∈ TauCeti.ineqFeasibleSet P.domain P.splitConstraints := by
  rw [← mem_feasibleSet_iff_isFeasible, feasibleSet_eq_ineqFeasibleSet]

/-- Nonnegative split multiplier vector on `ιIneq ⊕ (ιEq ⊕ ιEq)` associated with `(lam, eta)`
via `eta_j = max eta_j 0 - max (-eta_j) 0`. -/
def splitMultipliers (lam : ιIneq → ℝ) (eta : ιEq → ℝ) : ιIneq ⊕ (ιEq ⊕ ιEq) → ℝ :=
  Sum.elim lam (Sum.elim (fun j ↦ max (eta j) 0) fun j ↦ max (-eta j) 0)

/-- Defining formula for `ConstrainedProgram.splitMultipliers`. -/
theorem splitMultipliers_def (lam : ιIneq → ℝ) (eta : ιEq → ℝ) :
    splitMultipliers lam eta =
      Sum.elim lam (Sum.elim (fun j ↦ max (eta j) 0) fun j ↦ max (-eta j) 0) :=
  rfl

/-- Evaluation of `splitMultipliers` at `Sum.inl i`. -/
@[simp, grind =]
theorem splitMultipliers_inl (lam : ιIneq → ℝ) (eta : ιEq → ℝ) (i : ιIneq) :
    splitMultipliers lam eta (Sum.inl i) = lam i :=
  rfl

/-- Evaluation of `splitMultipliers` at `Sum.inr (Sum.inl j)`. -/
@[simp, grind =]
theorem splitMultipliers_inr_inl (lam : ιIneq → ℝ) (eta : ιEq → ℝ) (j : ιEq) :
    splitMultipliers lam eta (Sum.inr (Sum.inl j)) = max (eta j) 0 :=
  rfl

/-- Evaluation of `splitMultipliers` at `Sum.inr (Sum.inr j)`. -/
@[simp, grind =]
theorem splitMultipliers_inr_inr (lam : ιIneq → ℝ) (eta : ιEq → ℝ) (j : ιEq) :
    splitMultipliers lam eta (Sum.inr (Sum.inr j)) = max (-eta j) 0 :=
  rfl

/-- When `lam ≥ 0`, every entry of `splitMultipliers lam eta` is nonnegative. -/
theorem splitMultipliers_nonneg {lam : ιIneq → ℝ} (hlam : ∀ i, 0 ≤ lam i) (eta : ιEq → ℝ) :
    ∀ k, 0 ≤ splitMultipliers lam eta k := by
  rintro (i | j | j)
  · exact hlam i
  · exact le_max_right _ _
  · exact le_max_right _ _

/-- The primal optimal value `inf_{x ∈ P.feasibleSet} P.obj x` in `ℝ` (guarded by
`P.feasibleSet.Nonempty` and `BddBelow`). -/
def primalVal (P : ConstrainedProgram E ιIneq ιEq) : ℝ :=
  sInf (P.obj '' P.feasibleSet)

/-- Defining formula for `ConstrainedProgram.primalVal`. -/
theorem primalVal_def (P : ConstrainedProgram E ιIneq ιEq) :
    P.primalVal = sInf (P.obj '' P.feasibleSet) :=
  rfl

end FeasibilityAndOptimality

section LagrangianAndDuality

variable {E ιIneq ιEq : Type*} [Fintype ιIneq] [Fintype ιEq]

/-- The *Lagrangian* `P.obj x + ∑ i, lam i * P.ineqCon i x + ∑ j, eta j * P.eqCon j x` of `P`. -/
def lagrangian (P : ConstrainedProgram E ιIneq ιEq) (x : E)
    (lam : ιIneq → ℝ) (eta : ιEq → ℝ) : ℝ :=
  P.obj x + ∑ i, lam i * P.ineqCon i x + ∑ j, eta j * P.eqCon j x

/-- Defining formula for `ConstrainedProgram.lagrangian`. -/
theorem lagrangian_def (P : ConstrainedProgram E ιIneq ιEq) (x : E)
    (lam : ιIneq → ℝ) (eta : ιEq → ℝ) :
    P.lagrangian x lam eta = P.obj x + ∑ i, lam i * P.ineqCon i x + ∑ j, eta j * P.eqCon j x :=
  rfl

/-- With zero multipliers, `P.lagrangian x 0 0` reduces to `P.obj x`. -/
@[simp, grind =]
theorem lagrangian_zero_multipliers (P : ConstrainedProgram E ιIneq ιEq) (x : E) :
    P.lagrangian x 0 0 = P.obj x := by
  simp [lagrangian_def]

/-- With empty constraint index types, `P.lagrangian x lam eta` reduces to `P.obj x`. -/
@[simp, grind =]
theorem lagrangian_of_isEmpty [IsEmpty ιIneq] [IsEmpty ιEq]
    (P : ConstrainedProgram E ιIneq ιEq) (x : E) (lam : ιIneq → ℝ) (eta : ιEq → ℝ) :
    P.lagrangian x lam eta = P.obj x := by
  simp [lagrangian_def]

/-- Exact equality between `ConstrainedProgram.lagrangian` and `TauCeti.ineqLagrangian` under
constraint splitting `splitConstraints` and `splitMultipliers`. -/
theorem lagrangian_eq_ineqLagrangian (P : ConstrainedProgram E ιIneq ιEq) (x : E)
    (lam : ιIneq → ℝ) (eta : ιEq → ℝ) :
    P.lagrangian x lam eta =
      TauCeti.ineqLagrangian P.obj P.splitConstraints x (splitMultipliers lam eta) := by
  rw [lagrangian_def, TauCeti.ineqLagrangian_def]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have heq : (∑ j : ιEq, max (eta j) 0 * P.eqCon j x +
      ∑ j : ιEq, max (-eta j) 0 * (-P.eqCon j x)) = ∑ j : ιEq, eta j * P.eqCon j x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsplit : max (eta j) 0 - max (-eta j) 0 = eta j := by
      rcases le_total (eta j) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
    calc
      max (eta j) 0 * P.eqCon j x + max (-eta j) 0 * (-P.eqCon j x)
          = (max (eta j) 0 - max (-eta j) 0) * P.eqCon j x := by ring
      _ = eta j * P.eqCon j x := by rw [hsplit]
  simp only [splitMultipliers_inl, splitConstraints_inl, splitMultipliers_inr_inl,
    splitConstraints_inr_inl, splitMultipliers_inr_inr, splitConstraints_inr_inr]
  rw [heq, add_assoc]

/-- For feasible `x` and `lam ≥ 0`, `P.lagrangian x lam eta ≤ P.obj x`. -/
theorem lagrangian_le_obj_of_feasible {P : ConstrainedProgram E ιIneq ιEq} {x : E}
    (hx : P.IsFeasible x) {lam : ιIneq → ℝ} (hlam : ∀ i, 0 ≤ lam i) (eta : ιEq → ℝ) :
    P.lagrangian x lam eta ≤ P.obj x := by
  rw [lagrangian_def]
  have hineq : ∑ i, lam i * P.ineqCon i x ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam i) (hx.2.1 i)
  have heq : ∑ j, eta j * P.eqCon j x = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hx.2.2 j, mul_zero]
  linarith

/-- For feasible `x` satisfying complementary slackness `lam i * P.ineqCon i x = 0`,
`P.lagrangian x lam eta = P.obj x`. -/
theorem lagrangian_eq_obj_of_feasible_compl {P : ConstrainedProgram E ιIneq ιEq} {x : E}
    (hx : P.IsFeasible x) {lam : ιIneq → ℝ}
    (hcompl : ∀ i, lam i * P.ineqCon i x = 0) (eta : ιEq → ℝ) :
    P.lagrangian x lam eta = P.obj x := by
  rw [lagrangian_def]
  have hineq : ∑ i, lam i * P.ineqCon i x = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hcompl i
  have heq : ∑ j, eta j * P.eqCon j x = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hx.2.2 j, mul_zero]
  rw [hineq, heq, add_zero, add_zero]

/-- `(xStar, lamStar, etaStar)` is a *Lagrangian saddle point* for `P` if `xStar ∈ P.domain`,
`lamStar ≥ 0`, `(lamStar, etaStar)` maximizes `P.lagrangian xStar · ·` over `{lam ≥ 0} × Univ`,
and `xStar` minimizes `P.lagrangian · lamStar etaStar` over `P.domain`. -/
def IsSaddlePoint (P : ConstrainedProgram E ιIneq ιEq) (xStar : E)
    (lamStar : ιIneq → ℝ) (etaStar : ιEq → ℝ) : Prop :=
  xStar ∈ P.domain ∧ (∀ i, 0 ≤ lamStar i) ∧
    (∀ (lam : ιIneq → ℝ) (eta : ιEq → ℝ), (∀ i, 0 ≤ lam i) →
      P.lagrangian xStar lam eta ≤ P.lagrangian xStar lamStar etaStar) ∧
    ∀ x ∈ P.domain, P.lagrangian xStar lamStar etaStar ≤ P.lagrangian x lamStar etaStar

/-- Defining condition for `ConstrainedProgram.IsSaddlePoint`. -/
theorem isSaddlePoint_def (P : ConstrainedProgram E ιIneq ιEq) (xStar : E)
    (lamStar : ιIneq → ℝ) (etaStar : ιEq → ℝ) :
    P.IsSaddlePoint xStar lamStar etaStar ↔
      xStar ∈ P.domain ∧ (∀ i, 0 ≤ lamStar i) ∧
        (∀ (lam : ιIneq → ℝ) (eta : ιEq → ℝ), (∀ i, 0 ≤ lam i) →
          P.lagrangian xStar lam eta ≤ P.lagrangian xStar lamStar etaStar) ∧
        ∀ x ∈ P.domain, P.lagrangian xStar lamStar etaStar ≤ P.lagrangian x lamStar etaStar :=
  Iff.rfl

/-- Unfolding equivalence for `ConstrainedProgram.IsSaddlePoint`. -/
@[simp, grind =]
theorem isSaddlePoint_iff {P : ConstrainedProgram E ιIneq ιEq} {xStar : E}
    {lamStar : ιIneq → ℝ} {etaStar : ιEq → ℝ} :
    P.IsSaddlePoint xStar lamStar etaStar ↔
      xStar ∈ P.domain ∧ (∀ i, 0 ≤ lamStar i) ∧
        (∀ (lam : ιIneq → ℝ) (eta : ιEq → ℝ), (∀ i, 0 ≤ lam i) →
          P.lagrangian xStar lam eta ≤ P.lagrangian xStar lamStar etaStar) ∧
        ∀ x ∈ P.domain, P.lagrangian xStar lamStar etaStar ≤ P.lagrangian x lamStar etaStar :=
  Iff.rfl

private lemma eq_zero_of_nonpos_of_sum_ge_zero {ι : Type*} [Fintype ι] {u : ι → ℝ}
    (hnp : ∀ i, u i ≤ 0) (hge : 0 ≤ ∑ i, u i) (i : ι) : u i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonpos fun j _ ↦ hnp j).1
    (le_antisymm (Finset.sum_nonpos fun j _ ↦ hnp j) hge) i (Finset.mem_univ i)

/-- **Saddle-point complementarity equivalence**: `(xStar, lamStar, etaStar)` is a saddle point
for `P` iff `xStar` is feasible, `lamStar ≥ 0`, complementary slackness holds, and `xStar`
minimizes `P.lagrangian · lamStar etaStar` on `P.domain`. -/
theorem isSaddlePoint_iff_feasible_compl {P : ConstrainedProgram E ιIneq ιEq} {xStar : E}
    {lamStar : ιIneq → ℝ} {etaStar : ιEq → ℝ} :
    P.IsSaddlePoint xStar lamStar etaStar ↔
      P.IsFeasible xStar ∧ (∀ i, 0 ≤ lamStar i) ∧
        (∀ i, lamStar i * P.ineqCon i xStar = 0) ∧
        ∀ x ∈ P.domain, P.lagrangian xStar lamStar etaStar ≤ P.lagrangian x lamStar etaStar := by
  classical
  constructor
  · rintro ⟨hxD, hlam_nn, hmax, hmin⟩
    have hineq : ∀ j, P.ineqCon j xStar ≤ 0 := fun j ↦ by
      let lam : ιIneq → ℝ := Function.update lamStar j (lamStar j + 1)
      have hle := hmax lam etaStar fun i ↦ by
        by_cases hij : i = j
        · subst hij; simp [lam]; linarith [hlam_nn i]
        · simp [lam, hij, hlam_nn i]
      have hdiff : ∑ i, lam i * P.ineqCon i xStar =
          (∑ i, lamStar i * P.ineqCon i xStar) + P.ineqCon j xStar := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
          ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        have heq : ∑ i ∈ Finset.univ.erase j, lam i * P.ineqCon i xStar =
            ∑ i ∈ Finset.univ.erase j, lamStar i * P.ineqCon i xStar :=
          Finset.sum_congr rfl fun i hi ↦ by simp [lam, Finset.ne_of_mem_erase hi]
        rw [heq]; simp [lam]; ring
      simp only [lagrangian_def, hdiff] at hle
      linarith
    have heq : ∀ j, P.eqCon j xStar = 0 := fun j ↦ by
      have hpos : P.eqCon j xStar ≤ 0 := by
        let eta : ιEq → ℝ := Function.update etaStar j (etaStar j + 1)
        have hle := hmax lamStar eta hlam_nn
        have hdiff : ∑ k, eta k * P.eqCon k xStar =
            (∑ k, etaStar k * P.eqCon k xStar) + P.eqCon j xStar := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
            ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
          have hs : ∑ k ∈ Finset.univ.erase j, eta k * P.eqCon k xStar =
              ∑ k ∈ Finset.univ.erase j, etaStar k * P.eqCon k xStar :=
            Finset.sum_congr rfl fun k hk ↦ by simp [eta, Finset.ne_of_mem_erase hk]
          rw [hs]; simp [eta]; ring
        simp only [lagrangian_def, hdiff] at hle
        linarith
      have hneg : -P.eqCon j xStar ≤ 0 := by
        let eta : ιEq → ℝ := Function.update etaStar j (etaStar j - 1)
        have hle := hmax lamStar eta hlam_nn
        have hdiff : ∑ k, eta k * P.eqCon k xStar =
            (∑ k, etaStar k * P.eqCon k xStar) - P.eqCon j xStar := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
            ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
          have hs : ∑ k ∈ Finset.univ.erase j, eta k * P.eqCon k xStar =
              ∑ k ∈ Finset.univ.erase j, etaStar k * P.eqCon k xStar :=
            Finset.sum_congr rfl fun k hk ↦ by simp [eta, Finset.ne_of_mem_erase hk]
          rw [hs]; simp [eta]; ring
        simp only [lagrangian_def, hdiff] at hle
        linarith
      linarith
    have h0 := hmax 0 0 (fun _ ↦ le_rfl)
    rw [lagrangian_zero_multipliers, lagrangian_def] at h0
    have heq_sum : ∑ j, etaStar j * P.eqCon j xStar = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [heq j, mul_zero]
    rw [heq_sum, add_zero] at h0
    have hcompl : ∀ i, lamStar i * P.ineqCon i xStar = 0 := fun i ↦
      eq_zero_of_nonpos_of_sum_ge_zero
        (fun j ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (hineq j)) (by linarith) i
    exact ⟨⟨hxD, hineq, heq⟩, hlam_nn, hcompl, hmin⟩
  · rintro ⟨hx, hlam_nn, hcompl, hmin⟩
    refine ⟨hx.1, hlam_nn, fun lam eta hlam ↦ ?_, hmin⟩
    calc
      P.lagrangian xStar lam eta ≤ P.obj xStar := lagrangian_le_obj_of_feasible hx hlam eta
      _ = P.lagrangian xStar lamStar etaStar :=
        (lagrangian_eq_obj_of_feasible_compl hx hcompl etaStar).symm

/-- Bridge equating `ConstrainedProgram.IsSaddlePoint` with `TauCeti.IsLagrangianSaddleOn` on
split constraints. -/
theorem isSaddlePoint_iff_isLagrangianSaddleOn {P : ConstrainedProgram E ιIneq ιEq} {xStar : E}
    {lamStar : ιIneq → ℝ} {etaStar : ιEq → ℝ} :
    P.IsSaddlePoint xStar lamStar etaStar ↔
      TauCeti.IsLagrangianSaddleOn P.domain P.obj P.splitConstraints xStar
        (splitMultipliers lamStar etaStar) := by
  rw [isSaddlePoint_iff_feasible_compl, TauCeti.isLagrangianSaddleOn_iff_feasible_compl]
  simp only [← isFeasible_iff_mem_ineqFeasibleSet, ← lagrangian_eq_ineqLagrangian]
  constructor
  · rintro ⟨hx, hlam_nn, hcompl, hmin⟩
    refine ⟨hx, splitMultipliers_nonneg hlam_nn etaStar, ?_, hmin⟩
    rintro (i | j | j)
    · exact hcompl i
    · simp [hx.2.2 j]
    · simp [hx.2.2 j]
  · rintro ⟨hx, hlam_nn, hcompl, hmin⟩
    exact ⟨hx, fun i ↦ hlam_nn (Sum.inl i), fun i ↦ hcompl (Sum.inl i), hmin⟩

/-- Every Lagrangian saddle point of `P` is primal optimal, proved via
`TauCeti.isMinOn_of_isLagrangianSaddleOn`. -/
theorem isOptimal_of_isSaddlePoint {P : ConstrainedProgram E ιIneq ιEq} {xStar : E}
    {lamStar : ιIneq → ℝ} {etaStar : ιEq → ℝ}
    (hsad : P.IsSaddlePoint xStar lamStar etaStar) :
    P.IsOptimal xStar := by
  have htau : TauCeti.IsLagrangianSaddleOn P.domain P.obj P.splitConstraints xStar
      (splitMultipliers lamStar etaStar) :=
    isSaddlePoint_iff_isLagrangianSaddleOn.1 hsad
  have hmin : IsMinOn P.obj (TauCeti.ineqFeasibleSet P.domain P.splitConstraints) xStar :=
    TauCeti.isMinOn_of_isLagrangianSaddleOn htau
  rw [← feasibleSet_eq_ineqFeasibleSet] at hmin
  exact isOptimal_iff_isMinOn.2 ⟨(isSaddlePoint_iff_feasible_compl.1 hsad).1, hmin⟩

/-- The *Lagrangian dual objective* `g(λ, η) = inf_{x ∈ P.domain} L(x, λ, η)` in `ℝ`. Theorems
consuming `dualObj` explicitly guard against `ℝ`'s totalized `sInf ∅ = 0` via `P.domain.Nonempty`
and `BddBelow`. -/
def dualObj (P : ConstrainedProgram E ιIneq ιEq) (lam : ιIneq → ℝ) (eta : ιEq → ℝ) : ℝ :=
  sInf (Set.range fun x : P.domain ↦ P.lagrangian x.1 lam eta)

/-- Defining formula for `ConstrainedProgram.dualObj`. -/
theorem dualObj_def (P : ConstrainedProgram E ιIneq ιEq) (lam : ιIneq → ℝ) (eta : ιEq → ℝ) :
    P.dualObj lam eta = sInf (Set.range fun x : P.domain ↦ P.lagrangian x.1 lam eta) :=
  rfl

/-- Expression of `ConstrainedProgram.dualObj` as `sInf` of the image over `P.domain`. -/
theorem dualObj_eq_sInf_image (P : ConstrainedProgram E ιIneq ιEq)
    (lam : ιIneq → ℝ) (eta : ιEq → ℝ) :
    P.dualObj lam eta = sInf ((fun x ↦ P.lagrangian x lam eta) '' P.domain) := by
  rw [dualObj_def, Set.image_eq_range]

/-- Every domain point upper-bounds `P.dualObj` when the Lagrangian is bounded below on
`P.domain`. -/
theorem dualObj_le_lagrangian {P : ConstrainedProgram E ιIneq ιEq} {x : E} (hx : x ∈ P.domain)
    {lam : ιIneq → ℝ} {eta : ιEq → ℝ}
    (hbdd : BddBelow (Set.range fun y : P.domain ↦ P.lagrangian y.1 lam eta)) :
    P.dualObj lam eta ≤ P.lagrangian x lam eta :=
  csInf_le hbdd ⟨⟨x, hx⟩, rfl⟩

/-- Every lower bound of `P.lagrangian · lam eta` on a nonempty domain lower-bounds
`P.dualObj lam eta`. -/
theorem le_dualObj {P : ConstrainedProgram E ιIneq ιEq} (hne : P.domain.Nonempty)
    {lam : ιIneq → ℝ} {eta : ιEq → ℝ} {c : ℝ}
    (hc : ∀ x ∈ P.domain, c ≤ P.lagrangian x lam eta) :
    c ≤ P.dualObj lam eta := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact le_csInf ⟨P.lagrangian x₀ lam eta, ⟨x₀, hx₀⟩, rfl⟩ fun _ ⟨y, hy⟩ ↦
    hy ▸ hc y.1 y.2

/-- **Weak Duality (pointwise)**: for any feasible `x`, nonnegative inequality multipliers `lam`,
and bounded-below Lagrangian on `P.domain`, `P.dualObj lam eta ≤ P.obj x`. -/
theorem dualObj_le_obj_of_feasible {P : ConstrainedProgram E ιIneq ιEq} {x : E}
    (hx : P.IsFeasible x) {lam : ιIneq → ℝ} (hlam : ∀ i, 0 ≤ lam i) {eta : ιEq → ℝ}
    (hbdd : BddBelow (Set.range fun y : P.domain ↦ P.lagrangian y.1 lam eta)) :
    P.dualObj lam eta ≤ P.obj x :=
  (dualObj_le_lagrangian hx.1 hbdd).trans (lagrangian_le_obj_of_feasible hx hlam eta)

/-- Effective dual-feasible multiplier pairs `(lam, eta)` with `lam ≥ 0` and bounded-below
Lagrangian on `P.domain`. -/
def dualFeasibleSet (P : ConstrainedProgram E ιIneq ιEq) :
    Set ((ιIneq → ℝ) × (ιEq → ℝ)) :=
  {p | (∀ i, 0 ≤ p.1 i) ∧ BddBelow (Set.range fun x : P.domain ↦ P.lagrangian x.1 p.1 p.2)}

/-- Defining set-comprehension of `ConstrainedProgram.dualFeasibleSet`. -/
theorem dualFeasibleSet_def (P : ConstrainedProgram E ιIneq ιEq) :
    P.dualFeasibleSet =
      {p | (∀ i, 0 ≤ p.1 i) ∧ BddBelow (Set.range fun x : P.domain ↦ P.lagrangian x.1 p.1 p.2)} :=
  rfl

/-- Membership characterization of `ConstrainedProgram.dualFeasibleSet`. -/
@[simp, grind =]
theorem mem_dualFeasibleSet_iff {P : ConstrainedProgram E ιIneq ιEq}
    {p : (ιIneq → ℝ) × (ιEq → ℝ)} :
    p ∈ P.dualFeasibleSet ↔
      (∀ i, 0 ≤ p.1 i) ∧ BddBelow (Set.range fun x : P.domain ↦ P.lagrangian x.1 p.1 p.2) :=
  Iff.rfl

/-- The dual optimal value `sup_{(λ, η) ∈ dualFeasibleSet} P.dualObj λ η` in `ℝ`. -/
def dualVal (P : ConstrainedProgram E ιIneq ιEq) : ℝ :=
  sSup ((fun p : (ιIneq → ℝ) × (ιEq → ℝ) ↦ P.dualObj p.1 p.2) '' P.dualFeasibleSet)

/-- Defining formula for `ConstrainedProgram.dualVal`. -/
theorem dualVal_def (P : ConstrainedProgram E ιIneq ιEq) :
    P.dualVal =
      sSup ((fun p : (ιIneq → ℝ) × (ιEq → ℝ) ↦ P.dualObj p.1 p.2) '' P.dualFeasibleSet) :=
  rfl

/-- **Weak Duality (supremum-infimum)**: whenever both primal and dual feasible sets are nonempty,
the supremum of the dual objective over `P.dualFeasibleSet` is at most the infimum of `P.obj` over
`P.feasibleSet`. -/
theorem sSup_dualObj_le_sInf_primalObj (P : ConstrainedProgram E ιIneq ιEq)
    (hfeas : P.feasibleSet.Nonempty) (hdual : P.dualFeasibleSet.Nonempty) :
    sSup ((fun p : (ιIneq → ℝ) × (ιEq → ℝ) ↦ P.dualObj p.1 p.2) '' P.dualFeasibleSet) ≤
      sInf (P.obj '' P.feasibleSet) := by
  refine csSup_le (hdual.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  refine le_csInf (hfeas.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact dualObj_le_obj_of_feasible hx hp.1 hp.2

/-- Weak duality written in terms of `P.dualVal` and `P.primalVal`. -/
theorem dualVal_le_primalVal (P : ConstrainedProgram E ιIneq ιEq)
    (hfeas : P.feasibleSet.Nonempty) (hdual : P.dualFeasibleSet.Nonempty) :
    P.dualVal ≤ P.primalVal :=
  sSup_dualObj_le_sInf_primalObj P hfeas hdual

/-- **Zero-duality-gap optimality**: any pair `(xStar, lamStar, etaStar)` with `P.IsFeasible xStar`,
`lamStar ≥ 0`, bounded-below Lagrangian on `P.domain`, and `P.obj xStar = P.dualObj lamStar etaStar`
is both primal optimal and dual optimal. -/
theorem isOptimal_of_duality_gap_zero {P : ConstrainedProgram E ιIneq ιEq} {xStar : E}
    {lamStar : ιIneq → ℝ} {etaStar : ιEq → ℝ}
    (hx : P.IsFeasible xStar) (hlam : ∀ i, 0 ≤ lamStar i)
    (hbdd : BddBelow (Set.range fun x : P.domain ↦ P.lagrangian x.1 lamStar etaStar))
    (hgap : P.obj xStar = P.dualObj lamStar etaStar) :
    P.IsOptimal xStar ∧
      ∀ (lam : ιIneq → ℝ) (eta : ιEq → ℝ), (∀ i, 0 ≤ lam i) →
        BddBelow (Set.range fun x : P.domain ↦ P.lagrangian x.1 lam eta) →
          P.dualObj lam eta ≤ P.dualObj lamStar etaStar := by
  refine ⟨⟨hx, fun x' hx' ↦ ?_⟩, fun lam eta hlam' hbdd' ↦ ?_⟩
  · rw [hgap]
    exact dualObj_le_obj_of_feasible hx' hlam hbdd
  · rw [← hgap]
    exact dualObj_le_obj_of_feasible hx hlam' hbdd'

/-- A feasible primal point `xStar` and dual-feasible `(lamStar, etaStar)` satisfy zero duality gap
if and only if `(xStar, lamStar, etaStar)` is a Lagrangian saddle point. -/
theorem duality_gap_zero_iff_isSaddlePoint {P : ConstrainedProgram E ιIneq ιEq} {xStar : E}
    {lamStar : ιIneq → ℝ} {etaStar : ιEq → ℝ} :
    (P.IsFeasible xStar ∧ (∀ i, 0 ≤ lamStar i) ∧
        BddBelow (Set.range fun x : P.domain ↦ P.lagrangian x.1 lamStar etaStar) ∧
        P.obj xStar = P.dualObj lamStar etaStar) ↔
      P.IsSaddlePoint xStar lamStar etaStar := by
  rw [isSaddlePoint_iff_feasible_compl]
  constructor
  · rintro ⟨hx, hlam, hbdd, hgap⟩
    have hle_lag : P.obj xStar ≤ P.lagrangian xStar lamStar etaStar := by
      rw [hgap]
      exact dualObj_le_lagrangian hx.1 hbdd
    have hlag_eq : P.lagrangian xStar lamStar etaStar = P.obj xStar :=
      le_antisymm (lagrangian_le_obj_of_feasible hx hlam etaStar) hle_lag
    have heq_sum : ∑ j, etaStar j * P.eqCon j xStar = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hx.2.2 j, mul_zero]
    rw [lagrangian_def, heq_sum, add_zero] at hlag_eq
    have hcompl : ∀ i, lamStar i * P.ineqCon i xStar = 0 := fun i ↦
      eq_zero_of_nonpos_of_sum_ge_zero
        (fun j ↦ mul_nonpos_of_nonneg_of_nonpos (hlam j) (hx.2.1 j)) (by linarith) i
    refine ⟨hx, hlam, hcompl, fun x hxD ↦ ?_⟩
    calc
      P.lagrangian xStar lamStar etaStar = P.obj xStar :=
        lagrangian_eq_obj_of_feasible_compl hx hcompl etaStar
      _ = P.dualObj lamStar etaStar := hgap
      _ ≤ P.lagrangian x lamStar etaStar := dualObj_le_lagrangian hxD hbdd
  · rintro ⟨hx, hlam, hcompl, hmin⟩
    have hlag_eq : P.lagrangian xStar lamStar etaStar = P.obj xStar :=
      lagrangian_eq_obj_of_feasible_compl hx hcompl etaStar
    have hbdd : BddBelow (Set.range fun x : P.domain ↦ P.lagrangian x.1 lamStar etaStar) :=
      ⟨P.obj xStar, by rintro _ ⟨y, rfl⟩; rw [← hlag_eq]; exact hmin y.1 y.2⟩
    refine ⟨hx, hlam, hbdd, le_antisymm ?_ ?_⟩
    · exact le_dualObj ⟨xStar, hx.1⟩ fun x hxD ↦ hlag_eq ▸ hmin x hxD
    · exact dualObj_le_obj_of_feasible hx hlam hbdd

/-- **Repaired Lagrange Sufficiency Theorem**: if `lam ≥ 0`, `xStar` is primal feasible,
complementary slackness `∀ i, lam i * P.ineqCon i xStar = 0` holds, and `xStar` minimizes
`P.lagrangian · lam eta` on `P.domain`, then `P.IsOptimal xStar`. Proved by bridging to
`TauCeti.isLagrangianSaddleOn_iff_feasible_compl` and `TauCeti.isMinOn_of_isLagrangianSaddleOn`. -/
theorem isOptimal_of_lagrangian_min_feasible_compl {P : ConstrainedProgram E ιIneq ιEq}
    {xStar : E} {lam : ιIneq → ℝ} {eta : ιEq → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hx : P.IsFeasible xStar)
    (hcompl : ∀ i, lam i * P.ineqCon i xStar = 0)
    (hmin : ∀ x ∈ P.domain, P.lagrangian xStar lam eta ≤ P.lagrangian x lam eta) :
    P.IsOptimal xStar := by
  have hsad : P.IsSaddlePoint xStar lam eta :=
    isSaddlePoint_iff_feasible_compl.2 ⟨hx, hlam, hcompl, hmin⟩
  exact isOptimal_of_isSaddlePoint hsad

/-- Under the hypotheses of `isOptimal_of_lagrangian_min_feasible_compl`, `(lam, eta)` belongs to
`P.dualFeasibleSet`, achieves `P.dualObj lam eta = P.obj xStar`, and maximizes `P.dualObj` over
all dual-feasible `(lam', eta')`. -/
theorem dualObj_le_of_lagrangian_min_feasible_compl {P : ConstrainedProgram E ιIneq ιEq}
    {xStar : E} {lam : ιIneq → ℝ} {eta : ιEq → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hx : P.IsFeasible xStar)
    (hcompl : ∀ i, lam i * P.ineqCon i xStar = 0)
    (hmin : ∀ x ∈ P.domain, P.lagrangian xStar lam eta ≤ P.lagrangian x lam eta) :
    BddBelow (Set.range fun x : P.domain ↦ P.lagrangian x.1 lam eta) ∧
      P.dualObj lam eta = P.obj xStar ∧
      ∀ (lam' : ιIneq → ℝ) (eta' : ιEq → ℝ), (∀ i, 0 ≤ lam' i) →
        BddBelow (Set.range fun x : P.domain ↦ P.lagrangian x.1 lam' eta') →
          P.dualObj lam' eta' ≤ P.dualObj lam eta := by
  have hsad : P.IsSaddlePoint xStar lam eta :=
    isSaddlePoint_iff_feasible_compl.2 ⟨hx, hlam, hcompl, hmin⟩
  obtain ⟨_, _, hbdd, hgap⟩ := duality_gap_zero_iff_isSaddlePoint.2 hsad
  exact ⟨hbdd, hgap.symm, (isOptimal_of_duality_gap_zero hx hlam hbdd hgap).2⟩

/-- Combined primal-dual optimality and zero duality gap from the repaired Lagrange sufficiency
hypotheses. -/
theorem lagrangian_min_feasible_compl_duality {P : ConstrainedProgram E ιIneq ιEq}
    {xStar : E} {lam : ιIneq → ℝ} {eta : ιEq → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hx : P.IsFeasible xStar)
    (hcompl : ∀ i, lam i * P.ineqCon i xStar = 0)
    (hmin : ∀ x ∈ P.domain, P.lagrangian xStar lam eta ≤ P.lagrangian x lam eta) :
    P.IsOptimal xStar ∧
      BddBelow (Set.range fun x : P.domain ↦ P.lagrangian x.1 lam eta) ∧
      P.dualObj lam eta = P.obj xStar ∧
      P.primalVal = P.obj xStar ∧
      P.dualVal = P.dualObj lam eta ∧
      ∀ (lam' : ιIneq → ℝ) (eta' : ιEq → ℝ), (∀ i, 0 ≤ lam' i) →
        BddBelow (Set.range fun x : P.domain ↦ P.lagrangian x.1 lam' eta') →
          P.dualObj lam' eta' ≤ P.dualObj lam eta := by
  have hopt := isOptimal_of_lagrangian_min_feasible_compl hlam hx hcompl hmin
  obtain ⟨hbdd, hd_eq, hd_max⟩ :=
    dualObj_le_of_lagrangian_min_feasible_compl hlam hx hcompl hmin
  have hpval : P.primalVal = P.obj xStar := by
    refine le_antisymm (csInf_le ⟨P.obj xStar, ?_⟩ ⟨xStar, hx, rfl⟩) ?_
    · rintro _ ⟨x, hx', rfl⟩
      exact hopt.2 x hx'
    · refine le_csInf ⟨P.obj xStar, xStar, hx, rfl⟩ ?_
      rintro _ ⟨x, hx', rfl⟩
      exact hopt.2 x hx'
  have hdval : P.dualVal = P.dualObj lam eta := by
    refine le_antisymm (csSup_le ⟨P.dualObj lam eta, ⟨lam, eta⟩, ⟨hlam, hbdd⟩, rfl⟩ ?_) ?_
    · rintro _ ⟨⟨lam', eta'⟩, ⟨hlam', hbdd'⟩, rfl⟩
      exact hd_max lam' eta' hlam' hbdd'
    · exact le_csSup ⟨P.dualObj lam eta, by
        rintro _ ⟨⟨lam', eta'⟩, ⟨hlam', hbdd'⟩, rfl⟩
        exact hd_max lam' eta' hlam' hbdd'⟩ ⟨⟨lam, eta⟩, ⟨hlam, hbdd⟩, rfl⟩
  exact ⟨hopt, hbdd, hd_eq, hpval, hdval, hd_max⟩

end LagrangianAndDuality

end ConstrainedProgram

/-! ### Lagrangian Sufficiency Counterexample and Concrete Linear Program Instantiations -/

section CounterexampleAndInstantiations

/-- Concrete 1D linear program `Min x` subject to `1 - x ≤ 0` on `domain = {x : ℝ | 0 ≤ x}`, used
to witness the unguarded sufficiency claim of Section 2.3. -/
def primalEx : ConstrainedProgram ℝ Unit Empty where
  domain := {x : ℝ | 0 ≤ x}
  obj := fun x ↦ x
  ineqCon := fun _ x ↦ 1 - x
  eqCon := Empty.elim

/-- Feasibility characterization for `primalEx`: `1 ≤ x`. -/
theorem primalEx_isFeasible_iff {x : ℝ} : primalEx.IsFeasible x ↔ 1 ≤ x := by
  simp only [ConstrainedProgram.isFeasible_iff, primalEx, mem_ofPred_eq, IsEmpty.forall_iff,
    and_true]
  exact ⟨fun ⟨_, h1⟩ ↦ by linarith [h1 ()], fun hx ↦ ⟨by linarith, fun _ ↦ by linarith⟩⟩

/-- `x = 1` is primal optimal for `primalEx`, with optimal objective `1`. -/
theorem primalEx_isOptimal_one : primalEx.IsOptimal 1 ∧ primalEx.obj 1 = 1 := by
  refine ⟨⟨primalEx_isFeasible_iff.2 le_rfl, fun x hx ↦ ?_⟩, rfl⟩
  exact primalEx_isFeasible_iff.1 hx

/-- Evaluation of the Lagrangian of `primalEx` at multiplier `lamStar = fun _ ↦ 1` is identically
`1`. -/
theorem primalEx_lagrangian_one (x : ℝ) :
    primalEx.lagrangian x (fun _ ↦ 1) Empty.elim = 1 := by
  simp [ConstrainedProgram.lagrangian_def, primalEx]

/-- **Counterexample (infeasibility of Lagrangian minimizer)**: in `primalEx`, `x = 1`
is primal optimal with value `1` and `lamStar = fun _ ↦ 1` is dual optimal achieving strong
duality `dualObj = 1`, yet `x* = 0 ∈ primalEx.domain` minimizes `primalEx.lagrangian · lamStar
etaStar` on `primalEx.domain` while failing feasibility and optimality. -/
theorem erratum1_lagrangian_min_not_optimal :
    let lamStar : Unit → ℝ := fun _ ↦ 1
    let etaStar : Empty → ℝ := Empty.elim
    primalEx.IsOptimal 1 ∧ primalEx.obj 1 = 1 ∧
      (∀ i, 0 ≤ lamStar i) ∧
      BddBelow (Set.range fun x : primalEx.domain ↦ primalEx.lagrangian x.1 lamStar etaStar) ∧
      primalEx.dualObj lamStar etaStar = primalEx.obj 1 ∧
      (∀ (lam : Unit → ℝ) (eta : Empty → ℝ), (∀ i, 0 ≤ lam i) →
        BddBelow (Set.range fun x : primalEx.domain ↦ primalEx.lagrangian x.1 lam eta) →
          primalEx.dualObj lam eta ≤ primalEx.dualObj lamStar etaStar) ∧
      (0 : ℝ) ∈ primalEx.domain ∧
      (∀ x ∈ primalEx.domain,
        primalEx.lagrangian 0 lamStar etaStar ≤ primalEx.lagrangian x lamStar etaStar) ∧
      ¬ primalEx.IsFeasible 0 ∧ ¬ primalEx.IsOptimal 0 := by
  dsimp only
  have hopt1 := primalEx_isOptimal_one
  have hbdd : BddBelow
      (Set.range fun x : primalEx.domain ↦ primalEx.lagrangian x.1 (fun _ ↦ 1) Empty.elim) :=
    ⟨1, by rintro _ ⟨y, rfl⟩; dsimp only; rw [primalEx_lagrangian_one]⟩
  have hd_eq : primalEx.dualObj (fun _ ↦ 1) Empty.elim = primalEx.obj 1 := by
    refine le_antisymm ?_ ?_
    · exact (ConstrainedProgram.dualObj_le_lagrangian (show (1 : ℝ) ∈ primalEx.domain by
        simp [primalEx]) hbdd).trans (by rw [primalEx_lagrangian_one]; rfl)
    · exact ConstrainedProgram.le_dualObj ⟨0, by simp [primalEx]⟩ fun x _ ↦ by
        rw [primalEx_lagrangian_one]; rfl
  have hd_max : ∀ (lam : Unit → ℝ) (eta : Empty → ℝ), (∀ i, 0 ≤ lam i) →
      BddBelow (Set.range fun x : primalEx.domain ↦ primalEx.lagrangian x.1 lam eta) →
        primalEx.dualObj lam eta ≤ primalEx.dualObj (fun _ ↦ 1) Empty.elim :=
    (ConstrainedProgram.isOptimal_of_duality_gap_zero hopt1.1.1 (fun _ ↦ zero_le_one) hbdd
      hd_eq.symm).2
  have h0_mem : (0 : ℝ) ∈ primalEx.domain := by simp [primalEx]
  have h0_min : ∀ x ∈ primalEx.domain,
      primalEx.lagrangian 0 (fun _ ↦ 1) Empty.elim ≤
        primalEx.lagrangian x (fun _ ↦ 1) Empty.elim := fun x _ ↦ by
    rw [primalEx_lagrangian_one, primalEx_lagrangian_one]
  have h0_nfeas : ¬ primalEx.IsFeasible 0 := by
    rw [primalEx_isFeasible_iff]; norm_num
  exact ⟨hopt1.1, hopt1.2, fun _ ↦ zero_le_one, hbdd, hd_eq, hd_max, h0_mem, h0_min,
    h0_nfeas, fun h ↦ h0_nfeas h.1⟩

/-- **Counterexample (failure of complementary slackness at a feasible point)**: even
for a primal-feasible point `x* = 2` that minimizes `primalEx.lagrangian · lamStar etaStar` on
`primalEx.domain` at the dual-optimal multiplier `lamStar = 1`, `x* = 2` is not primal optimal. -/
theorem erratum1_feasible_lagrangian_min_not_optimal :
    let lamStar : Unit → ℝ := fun _ ↦ 1
    let etaStar : Empty → ℝ := Empty.elim
    primalEx.IsFeasible 2 ∧
      (∀ x ∈ primalEx.domain,
        primalEx.lagrangian 2 lamStar etaStar ≤ primalEx.lagrangian x lamStar etaStar) ∧
      lamStar () * primalEx.ineqCon () 2 ≠ 0 ∧
      ¬ primalEx.IsOptimal 2 := by
  dsimp only
  refine ⟨primalEx_isFeasible_iff.2 (by norm_num), fun x _ ↦ ?_, ?_, fun hopt ↦ ?_⟩
  · rw [primalEx_lagrangian_one, primalEx_lagrangian_one]
  · simp [primalEx]; norm_num
  · have hle := hopt.2 1 (primalEx_isFeasible_iff.2 le_rfl)
    simp [primalEx] at hle

/-- Concrete two-variable linear program `Min 2 * x₀ + 3 * x₁` subject to `x₀ + x₁ ≥ 1` and
`x₀, x₁ ≥ 0`. -/
def twoVarLP : ConstrainedProgram (Fin 2 → ℝ) Unit Empty where
  domain := {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}
  obj := fun x ↦ 2 * x 0 + 3 * x 1
  ineqCon := fun _ x ↦ 1 - (x 0 + x 1)
  eqCon := Empty.elim

/-- Feasibility characterization for `twoVarLP`. -/
theorem twoVarLP_isFeasible_iff {x : Fin 2 → ℝ} :
    twoVarLP.IsFeasible x ↔ 1 ≤ x 0 + x 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  simp only [ConstrainedProgram.isFeasible_iff, twoVarLP, mem_ofPred_eq, IsEmpty.forall_iff,
    and_true]
  exact ⟨fun ⟨⟨h0, h1⟩, hineq⟩ ↦ ⟨by linarith [hineq ()], h0, h1⟩,
    fun ⟨hsum, h0, h1⟩ ↦ ⟨⟨h0, h1⟩, fun _ ↦ by linarith⟩⟩

/-- Optimality of `(1, 0)` (objective value `2`) for `twoVarLP`, verified directly via
`ConstrainedProgram.isOptimal_of_lagrangian_min_feasible_compl` with `lam = 2`. -/
theorem twoVarLP_isOptimal :
    let xStar : Fin 2 → ℝ := ![1, 0]
    let lamStar : Unit → ℝ := fun _ ↦ 2
    twoVarLP.IsOptimal xStar ∧ twoVarLP.obj xStar = 2 ∧
      twoVarLP.dualObj lamStar Empty.elim = 2 := by
  dsimp only
  have hfeas : twoVarLP.IsFeasible ![1, 0] :=
    twoVarLP_isFeasible_iff.2 ⟨by norm_num, by norm_num, by norm_num⟩
  have hlam : ∀ i : Unit, 0 ≤ (fun _ : Unit ↦ (2 : ℝ)) i := fun _ ↦ by norm_num
  have hcompl : ∀ i : Unit, (2 : ℝ) * twoVarLP.ineqCon i ![1, 0] = 0 := fun _ ↦ by
    simp [twoVarLP]
  have hmin : ∀ x ∈ twoVarLP.domain,
      twoVarLP.lagrangian ![1, 0] (fun _ ↦ 2) Empty.elim ≤
        twoVarLP.lagrangian x (fun _ ↦ 2) Empty.elim := by
    intro x hx
    simp only [twoVarLP, mem_ofPred_eq] at hx
    simp only [ConstrainedProgram.lagrangian_def, twoVarLP, Fintype.sum_unique,
      Fintype.sum_empty, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hx.2]
  have hdual :=
    ConstrainedProgram.dualObj_le_of_lagrangian_min_feasible_compl hlam hfeas hcompl hmin
  refine ⟨ConstrainedProgram.isOptimal_of_lagrangian_min_feasible_compl hlam hfeas hcompl hmin,
    by simp [twoVarLP], ?_⟩
  rw [hdual.2.1]
  simp [twoVarLP]

/-- Mixed inequality-and-equality two-variable linear program `Min 3 * x₀ + 2 * x₁` subject to
`x₀ + x₁ ≥ 1`, `x₀ - x₁ = 0`, and `x₀, x₁ ≥ 0`, witnessing nonzero equality multipliers. -/
def mixedTwoVarLP : ConstrainedProgram (Fin 2 → ℝ) Unit Unit where
  domain := {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}
  obj := fun x ↦ 3 * x 0 + 2 * x 1
  ineqCon := fun _ x ↦ 1 - (x 0 + x 1)
  eqCon := fun _ x ↦ x 0 - x 1

/-- Optimality of `(1 / 2, 1 / 2)` (objective value `5 / 2`) for `mixedTwoVarLP`, verified via
`ConstrainedProgram.isOptimal_of_lagrangian_min_feasible_compl` with `lam = 5 / 2` and
`eta = -1 / 2`. -/
theorem mixedTwoVarLP_isOptimal :
    let xStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let lamStar : Unit → ℝ := fun _ ↦ 5 / 2
    let etaStar : Unit → ℝ := fun _ ↦ -1 / 2
    mixedTwoVarLP.IsOptimal xStar ∧ mixedTwoVarLP.obj xStar = 5 / 2 ∧
      mixedTwoVarLP.dualObj lamStar etaStar = 5 / 2 := by
  dsimp only
  have hfeas : mixedTwoVarLP.IsFeasible ![1 / 2, 1 / 2] := by
    simp only [ConstrainedProgram.isFeasible_iff, mixedTwoVarLP, mem_ofPred_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hlam : ∀ i : Unit, 0 ≤ (fun _ : Unit ↦ (5 / 2 : ℝ)) i := fun _ ↦ by norm_num
  have hcompl : ∀ i : Unit, (5 / 2 : ℝ) * mixedTwoVarLP.ineqCon i ![1 / 2, 1 / 2] = 0 :=
    fun _ ↦ by simp [mixedTwoVarLP]; norm_num
  have hmin : ∀ x ∈ mixedTwoVarLP.domain,
      mixedTwoVarLP.lagrangian ![1 / 2, 1 / 2] (fun _ ↦ 5 / 2) (fun _ ↦ -1 / 2) ≤
        mixedTwoVarLP.lagrangian x (fun _ ↦ 5 / 2) (fun _ ↦ -1 / 2) := by
    intro x _
    simp only [ConstrainedProgram.lagrangian_def, mixedTwoVarLP, Fintype.sum_unique,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hdual :=
    ConstrainedProgram.dualObj_le_of_lagrangian_min_feasible_compl hlam hfeas hcompl hmin
  refine ⟨ConstrainedProgram.isOptimal_of_lagrangian_min_feasible_compl hlam hfeas hcompl hmin,
    by simp [mixedTwoVarLP]; ring, ?_⟩
  rw [hdual.2.1]
  simp [mixedTwoVarLP]
  ring

end CounterexampleAndInstantiations

end Papers.«arxiv_2409_04456»
end
end

