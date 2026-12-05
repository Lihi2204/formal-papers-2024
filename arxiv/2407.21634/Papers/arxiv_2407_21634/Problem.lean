module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Brilli, Ana L. Custódio, Giampaolo
   Liuzzi, Everton J. Silva, "Nonlinear Derivative-free Constrained Optimization with a
   Penalty-Interior Point Method and Direct Search", arXiv:2407.21634,
   https://arxiv.org/abs/2407.21634. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Operations
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Problem Setup, Merit Function, Tangent Cones, and Compactness

Formalizes the optimization problem setup, interior-exterior constraint partition, penalty-barrier
merit function, forcing functions, polyhedral active sets and `ε`-tangent cones, poll-direction
geometry assumption, and compactness of merit sublevel sets for the LOG-DS method.

## Main declarations

- **Problem setup & constraint partition**: `ProblemP`, `ProblemP.polyhedron`,
  `ProblemP.convex_polyhedron`, `ProblemP.isClosed_polyhedron`, `ProblemP.Gint`, `ProblemP.Gext`,
  `ProblemP.Gint_union_Gext`, `ProblemP.Gint_disjoint_Gext`, `ProblemP.omegaInt`,
  `ProblemP.strictOmegaInt`, `ProblemP.omegaExt`, `ProblemP.IsFeasible`, `ProblemP.feasibleSet`,
  `ProblemP.feasibleSet_eq_inter`.
- **Penalty-barrier merit function & sublevel sets**: `ProblemP.meritReal`,
  `ProblemP.meritFunction`, `ProblemP.scaledMeritReal`, `ProblemP.scaledMeritFunction`,
  `ProblemP.scaledMeritFunction_one_eq`, `ProblemP.sublevelSet`, `ProblemP.scaledSublevelSet`.
- **Forcing functions**: `IsForcingFunction`, `IsForcingFunction.zero_eq`,
  `IsForcingFunction.pos_of_pos`, `isForcingFunction_const_mul_sq`.
- **Active sets, tangent cones & geometry assumption**: `ProblemP.activeSet`,
  `ProblemP.tangentCone`, `ProblemP.epsActiveSet`, `ProblemP.epsTangentCone`,
  `ProblemP.sub_mem_tangentCone_of_mem_polyhedron`,
  `ProblemP.mem_polyhedron_add_smul_of_mem_tangentCone`,
  `ProblemP.exists_pos_forall_mem_polyhedron_add_smul_of_mem_tangentCone`,
  `ProblemP.mem_polyhedron_add_smul_of_mem_epsTangentCone`, `ProblemP.prop_epsaccurate_estimate`,
  `ProblemP.IsGeometryAssumption`, `ProblemP.IsGeometryAssumption.exists_nonneg_comb`.
- **Regularity, compactness & barrier coercivity**: `ProblemP.IsCompactAssumption`,
  `ProblemP.IsRegularProblem`, `ProblemP.isCompact_scaledSublevelSet`,
  `ProblemP.lemma_compactness`, `ProblemP.bddBelow_meritReal_on_inter`,
  `ProblemP.exists_delta_meritReal_ge`, `ProblemP.tendsto_meritReal_atTop_of_tendsto_zero_min_abs`,
  `ProblemP.tendsto_meritFunction_top_of_tendsto_zero_min_abs`.

## Source correspondence

Anchored to `Brilli_Custodio_Liuzzi_Silva_2025.tex`:
- Section 1 (`\eqref{P}`): `ProblemP`, `ProblemP.polyhedron`, `ProblemP.IsFeasible`,
  `ProblemP.feasibleSet`, `ProblemP.IsRegularProblem`.
- Section 2.1 (`\eqref{merit_function}`, `def:forcing_function`): `ProblemP.Gint`,
  `ProblemP.Gext`, `ProblemP.omegaInt`, `ProblemP.strictOmegaInt`, `ProblemP.omegaExt`,
  `ProblemP.feasibleSet_eq_inter`, `ProblemP.meritReal`, `ProblemP.meritFunction`,
  `IsForcingFunction`, `isForcingFunction_const_mul_sq`.
- Section 2.2 (`active_set`, `eps_active_set`, `prop:epsaccurate_estimate`,
  `condition:geometry_ass`): `ProblemP.activeSet`, `ProblemP.tangentCone`,
  `ProblemP.epsActiveSet`, `ProblemP.epsTangentCone`, `ProblemP.prop_epsaccurate_estimate`,
  `ProblemP.IsGeometryAssumption`.
- Section 2.3 (`ass:assumption1`, `lemma_compactness`): `ProblemP.IsCompactAssumption`,
  `ProblemP.sublevelSet`, `ProblemP.lemma_compactness`, and barrier lower-bound/divergence helpers
  used in Theorem `convergence_eps`.
- Section 4.2 (`c_{\tt ext}`): `ProblemP.scaledMeritReal`, `ProblemP.scaledMeritFunction`,
  `ProblemP.scaledSublevelSet`, `ProblemP.scaledMeritFunction_one_eq`.

## Formalization Notes

None for the definitions and results in this module.
-/

@[expose] public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace

noncomputable section

namespace Papers.arxiv_2407_21634

/-! ### 1. Optimization Problem Setup and Constraint Partition -/

/-- Nonlinear derivative-free optimization problem with `n` variables, `m` nonlinear inequality
constraints `ineq l x ≤ 0`, `p` nonlinear equality constraints `eqCon j x = 0`, and `q` linear
inequality constraints `⟪linA i, x⟫_ℝ ≤ linB i`. -/
@[ext]
structure ProblemP (n m p q : ℕ) where
  /-- Objective function `f`. -/
  obj : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonlinear inequality constraint functions `g_l`. -/
  ineq : Fin m → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Nonlinear equality constraint functions `h_j`. -/
  eqCon : Fin p → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Row vectors `a_i` of the linear inequality matrix `A`. -/
  linA : Fin q → EuclideanSpace ℝ (Fin n)
  /-- Right-hand side entries `b_i` of the linear inequalities `A x ≤ b`. -/
  linB : Fin q → ℝ

namespace ProblemP

section Setup

variable {n m p q : ℕ}

/-- Linearly constrained polyhedron `{x | ∀ i, ⟪P.linA i, x⟫_ℝ ≤ P.linB i}`. -/
def polyhedron (P : ProblemP n m p q) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, ⟪P.linA i, x⟫_ℝ ≤ P.linB i}

/-- Definitional unfolding of `ProblemP.polyhedron`. -/
theorem polyhedron_def (P : ProblemP n m p q) :
    P.polyhedron = {x | ∀ i, ⟪P.linA i, x⟫_ℝ ≤ P.linB i} :=
  rfl

/-- Membership characterization for `ProblemP.polyhedron`. -/
@[simp, grind =]
theorem mem_polyhedron_iff (P : ProblemP n m p q) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.polyhedron ↔ ∀ i, ⟪P.linA i, x⟫_ℝ ≤ P.linB i :=
  Iff.rfl

/-- The polyhedron `P.polyhedron` is convex. -/
theorem convex_polyhedron (P : ProblemP n m p q) : Convex ℝ P.polyhedron := by
  have hEq : P.polyhedron = ⋂ i : Fin q, {x | ⟪P.linA i, x⟫_ℝ ≤ P.linB i} := by
    ext x; simp
  rw [hEq]
  refine convex_iInter fun i ↦ ?_
  exact (convex_Iic (P.linB i)).linear_preimage (innerSL ℝ (P.linA i)).toLinearMap

/-- The polyhedron `P.polyhedron` is closed. -/
theorem isClosed_polyhedron (P : ProblemP n m p q) : IsClosed P.polyhedron := by
  have hEq : P.polyhedron = ⋂ i : Fin q, {x | ⟪P.linA i, x⟫_ℝ ≤ P.linB i} := by
    ext x; simp
  rw [hEq]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_const.inner continuous_id) continuous_const

/-- Index set of nonlinear inequality constraints strictly satisfied at `x₀`. -/
def Gint (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun l ↦ P.ineq l x₀ < 0

/-- Definitional unfolding of `ProblemP.Gint`. -/
theorem Gint_def (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    P.Gint x₀ = Finset.univ.filter fun l ↦ P.ineq l x₀ < 0 := rfl

/-- Membership characterization for `ProblemP.Gint`. -/
@[simp, grind =]
theorem mem_Gint_iff (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) {l : Fin m} :
    l ∈ P.Gint x₀ ↔ P.ineq l x₀ < 0 := by simp [Gint]

/-- Index set of nonlinear inequality constraints active or violated at `x₀`. -/
def Gext (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun l ↦ 0 ≤ P.ineq l x₀

/-- Definitional unfolding of `ProblemP.Gext`. -/
theorem Gext_def (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    P.Gext x₀ = Finset.univ.filter fun l ↦ 0 ≤ P.ineq l x₀ := rfl

/-- Membership characterization for `ProblemP.Gext`. -/
@[simp, grind =]
theorem mem_Gext_iff (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) {l : Fin m} :
    l ∈ P.Gext x₀ ↔ 0 ≤ P.ineq l x₀ := by simp [Gext]

/-- The barrier and exterior inequality index sets cover all inequality indices. -/
@[simp]
theorem Gint_union_Gext (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    P.Gint x₀ ∪ P.Gext x₀ = Finset.univ := by
  ext l
  simp only [Finset.mem_union, mem_Gint_iff, mem_Gext_iff, Finset.mem_univ, iff_true]
  exact lt_or_ge (P.ineq l x₀) 0

/-- The barrier and exterior inequality index sets are disjoint. -/
theorem Gint_disjoint_Gext (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Disjoint (P.Gint x₀) (P.Gext x₀) := by
  rw [Finset.disjoint_left]
  intro l hl1 hl2
  rw [mem_Gint_iff] at hl1; rw [mem_Gext_iff] at hl2
  linarith

/-- Negated membership in `Gint` is equivalent to membership in `Gext`. -/
theorem not_mem_Gint_iff_mem_Gext (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    {l : Fin m} : l ∉ P.Gint x₀ ↔ l ∈ P.Gext x₀ := by simp [not_lt]

/-- Negated membership in `Gext` is equivalent to membership in `Gint`. -/
theorem not_mem_Gext_iff_mem_Gint (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    {l : Fin m} : l ∉ P.Gext x₀ ↔ l ∈ P.Gint x₀ := by simp [not_le]

/-- Closed interior-inequality feasible region associated with `Gint x₀`. -/
def omegaInt (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ l ∈ P.Gint x₀, P.ineq l x ≤ 0}

/-- Definitional unfolding of `ProblemP.omegaInt`. -/
theorem omegaInt_def (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    P.omegaInt x₀ = {x | ∀ l ∈ P.Gint x₀, P.ineq l x ≤ 0} := rfl

/-- Membership characterization for `ProblemP.omegaInt`. -/
@[simp, grind =]
theorem mem_omegaInt_iff (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.omegaInt x₀ ↔ ∀ l ∈ P.Gint x₀, P.ineq l x ≤ 0 := Iff.rfl

/-- Strict interior-inequality region associated with `Gint x₀`. -/
def strictOmegaInt (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ l ∈ P.Gint x₀, P.ineq l x < 0}

/-- Definitional unfolding of `ProblemP.strictOmegaInt`. -/
theorem strictOmegaInt_def (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    P.strictOmegaInt x₀ = {x | ∀ l ∈ P.Gint x₀, P.ineq l x < 0} := rfl

/-- Membership characterization for `ProblemP.strictOmegaInt`. -/
@[simp, grind =]
theorem mem_strictOmegaInt_iff (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.strictOmegaInt x₀ ↔ ∀ l ∈ P.Gint x₀, P.ineq l x < 0 := Iff.rfl

/-- The strict barrier domain is a subset of `P.omegaInt x₀`. -/
theorem strictOmegaInt_subset_omegaInt (P : ProblemP n m p q)
    (x₀ : EuclideanSpace ℝ (Fin n)) : P.strictOmegaInt x₀ ⊆ P.omegaInt x₀ :=
  fun _ hx l hl ↦ (hx l hl).le

/-- Every point `x₀` belongs to its own strict barrier domain `P.strictOmegaInt x₀`. -/
theorem self_mem_strictOmegaInt (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    x₀ ∈ P.strictOmegaInt x₀ := fun _ hl ↦ (mem_Gint_iff P x₀).1 hl

/-- Every point `x₀` belongs to `P.omegaInt x₀`. -/
theorem self_mem_omegaInt (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    x₀ ∈ P.omegaInt x₀ := P.strictOmegaInt_subset_omegaInt x₀ (P.self_mem_strictOmegaInt x₀)

/-- `P.omegaInt x₀` is closed when all inequality constraints are continuous. -/
theorem isClosed_omegaInt (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (hIneq : ∀ l, Continuous (P.ineq l)) : IsClosed (P.omegaInt x₀) := by
  have hEq : P.omegaInt x₀ = ⋂ l ∈ P.Gint x₀, {x | P.ineq l x ≤ 0} := by
    ext x; simp
  rw [hEq]
  exact isClosed_biInter fun l _ ↦ isClosed_le (hIneq l) continuous_const

/-- `P.strictOmegaInt x₀` is open when all inequality constraints are continuous. -/
theorem isOpen_strictOmegaInt (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (hIneq : ∀ l, Continuous (P.ineq l)) : IsOpen (P.strictOmegaInt x₀) := by
  have hEq : P.strictOmegaInt x₀ = ⋂ l ∈ P.Gint x₀, {x | P.ineq l x < 0} := by
    ext x; simp
  rw [hEq]
  exact (P.Gint x₀).finite_toSet.isOpen_biInter fun l _ ↦ isOpen_lt (hIneq l) continuous_const

/-- Exterior-constraint feasible region associated with `Gext x₀` and `eqCon`. -/
def omegaExt (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ l ∈ P.Gext x₀, P.ineq l x ≤ 0) ∧ (∀ j, P.eqCon j x = 0)}

/-- Definitional unfolding of `ProblemP.omegaExt`. -/
theorem omegaExt_def (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    P.omegaExt x₀ = {x | (∀ l ∈ P.Gext x₀, P.ineq l x ≤ 0) ∧ (∀ j, P.eqCon j x = 0)} :=
  rfl

/-- Membership characterization for `ProblemP.omegaExt`. -/
@[simp, grind =]
theorem mem_omegaExt_iff (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.omegaExt x₀ ↔ (∀ l ∈ P.Gext x₀, P.ineq l x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) :=
  Iff.rfl

/-- `P.omegaExt x₀` is closed when all inequality and equality constraints are continuous. -/
theorem isClosed_omegaExt (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (hIneq : ∀ l, Continuous (P.ineq l)) (hEq : ∀ j, Continuous (P.eqCon j)) :
    IsClosed (P.omegaExt x₀) := by
  have hSet : P.omegaExt x₀ =
      (⋂ l ∈ P.Gext x₀, {x | P.ineq l x ≤ 0}) ∩ (⋂ j : Fin p, {x | P.eqCon j x = 0}) := by
    ext x; simp
  rw [hSet]
  refine (isClosed_biInter fun l _ ↦ isClosed_le (hIneq l) continuous_const).inter ?_
  exact isClosed_iInter fun j ↦ isClosed_eq (hEq j) continuous_const

/-- Feasibility predicate for `ProblemP`. -/
def IsFeasible (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ P.polyhedron ∧ (∀ l, P.ineq l x ≤ 0) ∧ (∀ j, P.eqCon j x = 0)

/-- Definitional unfolding of `ProblemP.IsFeasible`. -/
theorem isFeasible_def (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x = (x ∈ P.polyhedron ∧ (∀ l, P.ineq l x ≤ 0) ∧ (∀ j, P.eqCon j x = 0)) :=
  rfl

/-- Logical equivalence unfolding `ProblemP.IsFeasible`. -/
@[simp, grind =]
theorem isFeasible_iff (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x ↔ x ∈ P.polyhedron ∧ (∀ l, P.ineq l x ≤ 0) ∧ (∀ j, P.eqCon j x = 0) :=
  Iff.rfl

/-- Feasible region of `ProblemP`. -/
def feasibleSet (P : ProblemP n m p q) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.IsFeasible x}

/-- Definitional unfolding of `ProblemP.feasibleSet`. -/
theorem feasibleSet_def (P : ProblemP n m p q) : P.feasibleSet = {x | P.IsFeasible x} :=
  rfl

/-- Membership characterization for `ProblemP.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff (P : ProblemP n m p q) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x :=
  Iff.rfl

/-- Decomposition of `P.feasibleSet` as `polyhedron ∩ omegaInt x₀ ∩ omegaExt x₀`. -/
theorem feasibleSet_eq_inter (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    P.feasibleSet = P.polyhedron ∩ P.omegaInt x₀ ∩ P.omegaExt x₀ := by
  ext x
  simp only [mem_feasibleSet_iff, isFeasible_iff, Set.mem_inter_iff, mem_omegaInt_iff,
    mem_omegaExt_iff]
  refine ⟨fun ⟨hxP, hxI, hxE⟩ ↦ ⟨⟨hxP, fun l _ ↦ hxI l⟩, fun l _ ↦ hxI l, hxE⟩, ?_⟩
  rintro ⟨⟨hxP, hxInt⟩, hxExt, hxE⟩
  refine ⟨hxP, fun l ↦ ?_, hxE⟩
  rcases lt_or_ge (P.ineq l x₀) 0 with hl | hl
  · exact hxInt l ((mem_Gint_iff P x₀).2 hl)
  · exact hxExt l ((mem_Gext_iff P x₀).2 hl)

/-- `P.feasibleSet` is closed when all inequality and equality constraints are continuous. -/
theorem isClosed_feasibleSet (P : ProblemP n m p q)
    (hIneq : ∀ l, Continuous (P.ineq l)) (hEq : ∀ j, Continuous (P.eqCon j)) :
    IsClosed P.feasibleSet := by
  rw [P.feasibleSet_eq_inter 0]
  exact (P.isClosed_polyhedron.inter (P.isClosed_omegaInt 0 hIneq)).inter
    (P.isClosed_omegaExt 0 hIneq hEq)

end Setup

/-! ### 2. Mixed Penalty-Logarithmic Barrier Merit Function and Sublevel Sets -/

section MeritFunction

variable {n m p q : ℕ}

/-- Real-valued mixed penalty-logarithmic barrier merit function with unit exterior weight. -/
def meritReal (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.obj x - ρ * ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l x) +
    (1 / ρ ^ (ν - 1)) * ∑ l ∈ P.Gext x₀, (max (P.ineq l x) 0) ^ ν +
    (1 / ρ ^ (ν - 1)) * ∑ j : Fin p, |P.eqCon j x| ^ ν

/-- Definitional unfolding of `ProblemP.meritReal`. -/
theorem meritReal_def (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.meritReal x₀ ρ ν x =
      P.obj x - ρ * ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l x) +
        (1 / ρ ^ (ν - 1)) * ∑ l ∈ P.Gext x₀, (max (P.ineq l x) 0) ^ ν +
        (1 / ρ ^ (ν - 1)) * ∑ j : Fin p, |P.eqCon j x| ^ ν :=
  rfl

/-- Extended-real mixed penalty-logarithmic barrier merit function (`+∞` outside
`P.polyhedron ∩ P.strictOmegaInt x₀`). -/
def meritFunction (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal := by
  classical
  exact if x ∈ P.polyhedron ∧ ∀ l ∈ P.Gint x₀, P.ineq l x < 0 then
    (P.meritReal x₀ ρ ν x : EReal)
  else ⊤

/-- Definitional unfolding of `ProblemP.meritFunction`. -/
theorem meritFunction_def (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.meritFunction x₀ ρ ν x =
      (by classical exact if x ∈ P.polyhedron ∧ ∀ l ∈ P.Gint x₀, P.ineq l x < 0 then
        (P.meritReal x₀ ρ ν x : EReal)
      else ⊤) :=
  rfl

/-- Real-valued scaled mixed penalty-logarithmic barrier merit function with exterior weight
`cExt`. -/
def scaledMeritReal (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν cExt : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.obj x - ρ * ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l x) +
    cExt * (1 / ρ ^ (ν - 1)) * ∑ l ∈ P.Gext x₀, (max (P.ineq l x) 0) ^ ν +
    cExt * (1 / ρ ^ (ν - 1)) * ∑ j : Fin p, |P.eqCon j x| ^ ν

/-- Definitional unfolding of `ProblemP.scaledMeritReal`. -/
theorem scaledMeritReal_def (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν cExt : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.scaledMeritReal x₀ ρ ν cExt x =
      P.obj x - ρ * ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l x) +
        cExt * (1 / ρ ^ (ν - 1)) * ∑ l ∈ P.Gext x₀, (max (P.ineq l x) 0) ^ ν +
        cExt * (1 / ρ ^ (ν - 1)) * ∑ j : Fin p, |P.eqCon j x| ^ ν :=
  rfl

/-- Extended-real scaled mixed penalty-logarithmic barrier merit function with exterior weight
`cExt`. -/
def scaledMeritFunction (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν cExt : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EReal := by
  classical
  exact if x ∈ P.polyhedron ∧ ∀ l ∈ P.Gint x₀, P.ineq l x < 0 then
    (P.scaledMeritReal x₀ ρ ν cExt x : EReal)
  else ⊤

/-- Definitional unfolding of `ProblemP.scaledMeritFunction`. -/
theorem scaledMeritFunction_def (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν cExt : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.scaledMeritFunction x₀ ρ ν cExt x =
      (by classical exact if x ∈ P.polyhedron ∧ ∀ l ∈ P.Gint x₀, P.ineq l x < 0 then
        (P.scaledMeritReal x₀ ρ ν cExt x : EReal)
      else ⊤) :=
  rfl

/-- With exterior weight `cExt = 1`, `scaledMeritReal` coincides with `meritReal`. -/
@[simp]
theorem scaledMeritReal_one_eq (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν : ℝ) : P.scaledMeritReal x₀ ρ ν 1 = P.meritReal x₀ ρ ν := by
  ext x
  simp [scaledMeritReal, meritReal]

/-- With exterior weight `cExt = 1`, `scaledMeritFunction` coincides with `meritFunction`. -/
@[simp]
theorem scaledMeritFunction_one_eq (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν : ℝ) : P.scaledMeritFunction x₀ ρ ν 1 = P.meritFunction x₀ ρ ν := by
  ext x
  classical
  simp [scaledMeritFunction, meritFunction]

/-- Evaluation of `scaledMeritFunction` on `P.polyhedron ∩ P.strictOmegaInt x₀`. -/
theorem scaledMeritFunction_of_mem (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν cExt : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hxP : x ∈ P.polyhedron)
    (hxI : x ∈ P.strictOmegaInt x₀) :
    P.scaledMeritFunction x₀ ρ ν cExt x = (P.scaledMeritReal x₀ ρ ν cExt x : EReal) := by
  classical
  unfold scaledMeritFunction
  exact ite_eq_left ⟨hxP, hxI⟩

/-- Evaluation of `meritFunction` on `P.polyhedron ∩ P.strictOmegaInt x₀`. -/
theorem meritFunction_of_mem (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hxP : x ∈ P.polyhedron)
    (hxI : x ∈ P.strictOmegaInt x₀) :
    P.meritFunction x₀ ρ ν x = (P.meritReal x₀ ρ ν x : EReal) := by
  classical
  unfold meritFunction
  exact ite_eq_left ⟨hxP, hxI⟩

/-- Outside `P.polyhedron ∩ P.strictOmegaInt x₀`, `scaledMeritFunction` evaluates to `⊤`. -/
theorem scaledMeritFunction_eq_top_of_not_mem (P : ProblemP n m p q)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν cExt : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ¬ (x ∈ P.polyhedron ∧ x ∈ P.strictOmegaInt x₀)) :
    P.scaledMeritFunction x₀ ρ ν cExt x = ⊤ := by
  classical
  unfold scaledMeritFunction
  exact ite_eq_right hx

/-- Outside `P.polyhedron ∩ P.strictOmegaInt x₀`, `meritFunction` evaluates to `⊤`. -/
theorem meritFunction_eq_top_of_not_mem (P : ProblemP n m p q)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : ¬ (x ∈ P.polyhedron ∧ x ∈ P.strictOmegaInt x₀)) :
    P.meritFunction x₀ ρ ν x = ⊤ := by
  classical
  unfold meritFunction
  exact ite_eq_right hx

/-- `scaledMeritFunction` never takes the value `⊥`. -/
@[simp]
theorem scaledMeritFunction_ne_bot (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν cExt : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    P.scaledMeritFunction x₀ ρ ν cExt x ≠ ⊥ := by
  classical
  unfold scaledMeritFunction
  split_ifs <;> simp

/-- `meritFunction` never takes the value `⊥`. -/
@[simp]
theorem meritFunction_ne_bot (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν : ℝ) (x : EuclideanSpace ℝ (Fin n)) : P.meritFunction x₀ ρ ν x ≠ ⊥ := by
  simpa using P.scaledMeritFunction_ne_bot x₀ ρ ν 1 x

/-- Finiteness characterization for `scaledMeritFunction`. -/
@[simp, grind =]
theorem scaledMeritFunction_lt_top_iff (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν cExt : ℝ) {x : EuclideanSpace ℝ (Fin n)} :
    P.scaledMeritFunction x₀ ρ ν cExt x < ⊤ ↔ x ∈ P.polyhedron ∧ x ∈ P.strictOmegaInt x₀ := by
  classical
  unfold scaledMeritFunction
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ EReal.coe_lt_top _⟩
  · exact ⟨fun hlt ↦ absurd hlt (lt_irrefl _), fun hx ↦ absurd hx h⟩

/-- Finiteness characterization for `meritFunction`. -/
@[simp, grind =]
theorem meritFunction_lt_top_iff (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν : ℝ) {x : EuclideanSpace ℝ (Fin n)} :
    P.meritFunction x₀ ρ ν x < ⊤ ↔ x ∈ P.polyhedron ∧ x ∈ P.strictOmegaInt x₀ := by
  simpa using P.scaledMeritFunction_lt_top_iff x₀ ρ ν 1 (x := x)

/-- Upper-bound characterization for `scaledMeritFunction` against a real threshold. -/
@[simp, grind =]
theorem scaledMeritFunction_le_coe_iff (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν cExt α : ℝ) {x : EuclideanSpace ℝ (Fin n)} :
    P.scaledMeritFunction x₀ ρ ν cExt x ≤ (α : EReal) ↔
      x ∈ P.polyhedron ∧ x ∈ P.strictOmegaInt x₀ ∧ P.scaledMeritReal x₀ ρ ν cExt x ≤ α := by
  classical
  unfold scaledMeritFunction
  split_ifs with h
  · rw [EReal.coe_le_coe_iff]
    exact ⟨fun hle ↦ ⟨h.1, h.2, hle⟩, fun ⟨_, _, hle⟩ ↦ hle⟩
  · simp only [top_le_iff, EReal.coe_ne_top, false_iff, not_and]
    exact fun hxP hxI _ ↦ h ⟨hxP, hxI⟩

/-- Upper-bound characterization for `meritFunction` against a real threshold. -/
@[simp, grind =]
theorem meritFunction_le_coe_iff (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν α : ℝ) {x : EuclideanSpace ℝ (Fin n)} :
    P.meritFunction x₀ ρ ν x ≤ (α : EReal) ↔
      x ∈ P.polyhedron ∧ x ∈ P.strictOmegaInt x₀ ∧ P.meritReal x₀ ρ ν x ≤ α := by
  simpa using P.scaledMeritFunction_le_coe_iff x₀ ρ ν 1 α (x := x)

/-- Lower-level set `{x ∈ P.polyhedron | P.meritFunction x₀ ρ ν x ≤ α}`. -/
def sublevelSet (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν α : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ P.polyhedron | P.meritFunction x₀ ρ ν x ≤ (α : EReal)}

/-- Definitional unfolding of `ProblemP.sublevelSet`. -/
theorem sublevelSet_def (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν α : ℝ) :
    P.sublevelSet x₀ ρ ν α = {x ∈ P.polyhedron | P.meritFunction x₀ ρ ν x ≤ (α : EReal)} :=
  rfl

/-- Membership characterization for `ProblemP.sublevelSet`. -/
@[simp, grind =]
theorem mem_sublevelSet_iff (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν α : ℝ) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.sublevelSet x₀ ρ ν α ↔ x ∈ P.polyhedron ∧ P.meritFunction x₀ ρ ν x ≤ (α : EReal) :=
  Iff.rfl

/-- Real-valued membership characterization for `ProblemP.sublevelSet`. -/
theorem mem_sublevelSet_iff_meritReal (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν α : ℝ) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.sublevelSet x₀ ρ ν α ↔
      x ∈ P.polyhedron ∧ x ∈ P.strictOmegaInt x₀ ∧ P.meritReal x₀ ρ ν x ≤ α := by
  simp only [mem_sublevelSet_iff, meritFunction_le_coe_iff]
  exact ⟨fun ⟨hxP, _, hxI, hle⟩ ↦ ⟨hxP, hxI, hle⟩, fun ⟨hxP, hxI, hle⟩ ↦ ⟨hxP, hxP, hxI, hle⟩⟩

/-- Scaled lower-level set `{x ∈ P.polyhedron | P.scaledMeritFunction x₀ ρ ν cExt x ≤ α}`. -/
def scaledSublevelSet (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν cExt α : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ P.polyhedron | P.scaledMeritFunction x₀ ρ ν cExt x ≤ (α : EReal)}

/-- Definitional unfolding of `ProblemP.scaledSublevelSet`. -/
theorem scaledSublevelSet_def (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν cExt α : ℝ) :
    P.scaledSublevelSet x₀ ρ ν cExt α =
      {x ∈ P.polyhedron | P.scaledMeritFunction x₀ ρ ν cExt x ≤ (α : EReal)} :=
  rfl

/-- With exterior weight `cExt = 1`, `scaledSublevelSet` coincides with `sublevelSet`. -/
@[simp]
theorem scaledSublevelSet_one_eq (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν α : ℝ) : P.scaledSublevelSet x₀ ρ ν 1 α = P.sublevelSet x₀ ρ ν α := by
  ext x
  simp [scaledSublevelSet, sublevelSet]

/-- Membership characterization for `ProblemP.scaledSublevelSet`. -/
@[simp, grind =]
theorem mem_scaledSublevelSet_iff (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν cExt α : ℝ) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.scaledSublevelSet x₀ ρ ν cExt α ↔
      x ∈ P.polyhedron ∧ P.scaledMeritFunction x₀ ρ ν cExt x ≤ (α : EReal) :=
  Iff.rfl

/-- Real-valued membership characterization for `ProblemP.scaledSublevelSet`. -/
theorem mem_scaledSublevelSet_iff_scaledMeritReal (P : ProblemP n m p q)
    (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν cExt α : ℝ) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.scaledSublevelSet x₀ ρ ν cExt α ↔
      x ∈ P.polyhedron ∧ x ∈ P.strictOmegaInt x₀ ∧ P.scaledMeritReal x₀ ρ ν cExt x ≤ α := by
  simp only [mem_scaledSublevelSet_iff, scaledMeritFunction_le_coe_iff]
  exact ⟨fun ⟨hxP, _, hxI, hle⟩ ↦ ⟨hxP, hxI, hle⟩, fun ⟨hxP, hxI, hle⟩ ↦ ⟨hxP, hxP, hxI, hle⟩⟩

/-- Every scaled sublevel set is contained in `P.polyhedron ∩ P.omegaInt x₀`. -/
theorem scaledSublevelSet_subset_inter (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν cExt α : ℝ) : P.scaledSublevelSet x₀ ρ ν cExt α ⊆ P.polyhedron ∩ P.omegaInt x₀ := by
  intro x hx
  rw [mem_scaledSublevelSet_iff_scaledMeritReal] at hx
  exact ⟨hx.1, P.strictOmegaInt_subset_omegaInt x₀ hx.2.1⟩

/-- Every sublevel set is contained in `P.polyhedron ∩ P.omegaInt x₀`. -/
theorem sublevelSet_subset_inter (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν α : ℝ) : P.sublevelSet x₀ ρ ν α ⊆ P.polyhedron ∩ P.omegaInt x₀ := by
  simpa using P.scaledSublevelSet_subset_inter x₀ ρ ν 1 α

/-- Monotonicity of `scaledSublevelSet` in the level parameter `α`. -/
theorem scaledSublevelSet_mono (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ ν cExt : ℝ) {α β : ℝ} (hαβ : α ≤ β) :
    P.scaledSublevelSet x₀ ρ ν cExt α ⊆ P.scaledSublevelSet x₀ ρ ν cExt β := by
  intro x hx
  exact ⟨hx.1, hx.2.trans (EReal.coe_le_coe_iff.2 hαβ)⟩

/-- Monotonicity of `sublevelSet` in the level parameter `α`. -/
theorem sublevelSet_mono (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) (ρ ν : ℝ)
    {α β : ℝ} (hαβ : α ≤ β) : P.sublevelSet x₀ ρ ν α ⊆ P.sublevelSet x₀ ρ ν β := by
  simpa using P.scaledSublevelSet_mono x₀ ρ ν 1 hαβ

/-- Continuity of `scaledMeritReal` on `P.strictOmegaInt x₀` when all problem functions are
continuous and `0 < ν`. -/
theorem continuousOn_scaledMeritReal (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) {ν : ℝ} (hν : 0 < ν) (cExt : ℝ) (hObj : Continuous P.obj)
    (hIneq : ∀ l, Continuous (P.ineq l)) (hEq : ∀ j, Continuous (P.eqCon j)) :
    ContinuousOn (P.scaledMeritReal x₀ ρ ν cExt) (P.strictOmegaInt x₀) := by
  unfold scaledMeritReal
  have hlog : ContinuousOn (fun x ↦ ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l x))
      (P.strictOmegaInt x₀) := fun x hx ↦
    tendsto_finsetSum _ fun l hl ↦
      ((hIneq l).continuousAt.neg.continuousWithinAt).log (neg_ne_zero.2 (hx l hl).ne)
  have hcI : ∀ l : Fin m, Continuous (fun x ↦ (max (P.ineq l x) 0) ^ ν) := fun l ↦
    ((hIneq l).max continuous_const).rpow_const fun _ ↦ Or.inr hν.le
  have hcE : ∀ j : Fin p, Continuous (fun x ↦ |P.eqCon j x| ^ ν) := fun j ↦
    (hEq j).abs.rpow_const fun _ ↦ Or.inr hν.le
  have hextI : ContinuousOn (fun x ↦ ∑ l ∈ P.Gext x₀, (max (P.ineq l x) 0) ^ ν)
      (P.strictOmegaInt x₀) := fun _ _ ↦
    tendsto_finsetSum _ fun l _ ↦ (hcI l).continuousWithinAt
  have hextE : ContinuousOn (fun x ↦ ∑ j : Fin p, |P.eqCon j x| ^ ν)
      (P.strictOmegaInt x₀) := fun _ _ ↦
    tendsto_finsetSum _ fun j _ ↦ (hcE j).continuousWithinAt
  exact ((hObj.continuousOn.sub (continuousOn_const.mul hlog)).add
    (continuousOn_const.mul hextI)).add (continuousOn_const.mul hextE)

/-- Continuity of `meritReal` on `P.strictOmegaInt x₀`. -/
theorem continuousOn_meritReal (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) {ν : ℝ} (hν : 0 < ν) (hObj : Continuous P.obj)
    (hIneq : ∀ l, Continuous (P.ineq l)) (hEq : ∀ j, Continuous (P.eqCon j)) :
    ContinuousOn (P.meritReal x₀ ρ ν) (P.strictOmegaInt x₀) := by
  rw [← P.scaledMeritReal_one_eq x₀ ρ ν]
  exact P.continuousOn_scaledMeritReal x₀ ρ hν 1 hObj hIneq hEq

end MeritFunction

end ProblemP

/-! ### 3. Forcing Functions -/

section ForcingFunction

/-- Forcing function predicate `ξ : ℝ → ℝ`: nonnegative, continuous, and nondecreasing on
`[0, +∞)`, with `ξ(t) / t → 0` as `t ↓ 0` and `ξ(u_k) → 0` implying `u_k → 0` for any
nonnegative sequence `u`. -/
def IsForcingFunction (ξ : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → 0 ≤ ξ t) ∧
  ContinuousOn ξ (Set.Ici 0) ∧
  MonotoneOn ξ (Set.Ici 0) ∧
  Filter.Tendsto (fun t ↦ ξ t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
  (∀ {u : ℕ → ℝ}, (∀ k, 0 ≤ u k) →
    Filter.Tendsto (fun k ↦ ξ (u k)) Filter.atTop (nhds 0) →
    Filter.Tendsto u Filter.atTop (nhds 0))

/-- Definitional unfolding of `IsForcingFunction`. -/
theorem isForcingFunction_def (ξ : ℝ → ℝ) :
    IsForcingFunction ξ =
      ((∀ t, 0 ≤ t → 0 ≤ ξ t) ∧
      ContinuousOn ξ (Set.Ici 0) ∧
      MonotoneOn ξ (Set.Ici 0) ∧
      Filter.Tendsto (fun t ↦ ξ t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ {u : ℕ → ℝ}, (∀ k, 0 ≤ u k) →
        Filter.Tendsto (fun k ↦ ξ (u k)) Filter.atTop (nhds 0) →
        Filter.Tendsto u Filter.atTop (nhds 0))) :=
  rfl

namespace IsForcingFunction

/-- Nonnegativity of a forcing function on `[0, +∞)`. -/
theorem nonneg {ξ : ℝ → ℝ} (hξ : IsForcingFunction ξ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ξ t :=
  hξ.1 t ht

/-- Continuity of a forcing function on `[0, +∞)`. -/
theorem continuousOn {ξ : ℝ → ℝ} (hξ : IsForcingFunction ξ) : ContinuousOn ξ (Set.Ici 0) :=
  hξ.2.1

/-- Monotonicity of a forcing function on `[0, +∞)`. -/
theorem monotoneOn {ξ : ℝ → ℝ} (hξ : IsForcingFunction ξ) : MonotoneOn ξ (Set.Ici 0) :=
  hξ.2.2.1

/-- Small-step limit `ξ(t) / t → 0` as `t → 0⁺`. -/
theorem tendsto_div_self {ξ : ℝ → ℝ} (hξ : IsForcingFunction ξ) :
    Filter.Tendsto (fun t ↦ ξ t / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  hξ.2.2.2.1

/-- Sequential coercivity at zero: if `u k ≥ 0` and `ξ (u k) → 0`, then `u k → 0`. -/
theorem tendsto_zero_of_tendsto_comp {ξ : ℝ → ℝ} (hξ : IsForcingFunction ξ) {u : ℕ → ℝ}
    (hu : ∀ k, 0 ≤ u k) (hcomp : Filter.Tendsto (fun k ↦ ξ (u k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) :=
  hξ.2.2.2.2 hu hcomp

/-- Any forcing function vanishes at `0`. -/
theorem zero_eq {ξ : ℝ → ℝ} (hξ : IsForcingFunction ξ) : ξ 0 = 0 := by
  have h1 : Tendsto (fun t ↦ (ξ t / t) * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * 0)) :=
    hξ.tendsto_div_self.mul continuousWithinAt_id.tendsto
  rw [zero_mul] at h1
  have h2 : Tendsto ξ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ (ξ t) (Set.mem_Ioi.1 ht).ne'
  have h3 : Tendsto ξ (nhdsWithin 0 (Set.Ioi 0)) (nhds (ξ 0)) :=
    (hξ.continuousOn 0 (Set.mem_Ici.2 le_rfl)).mono_left
      (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  exact tendsto_nhds_unique h3 h2

/-- Any forcing function is strictly positive on `(0, +∞)`. -/
theorem pos_of_pos {ξ : ℝ → ℝ} (hξ : IsForcingFunction ξ) {t : ℝ} (ht : 0 < t) : 0 < ξ t := by
  by_contra hle
  have hzero : ξ t = 0 := le_antisymm (not_lt.1 hle) (hξ.nonneg ht.le)
  have ht0 : Tendsto (fun _ : ℕ ↦ t) Filter.atTop (nhds 0) :=
    hξ.tendsto_zero_of_tendsto_comp (fun _ ↦ ht.le) (by simp [hzero])
  exact ht.ne' (tendsto_nhds_unique tendsto_const_nhds ht0)

end IsForcingFunction

/-- The quadratic function `t ↦ γ * t ^ 2` with `γ > 0` is a forcing function. -/
theorem isForcingFunction_const_mul_sq {γ : ℝ} (hγ : 0 < γ) :
    IsForcingFunction (fun t ↦ γ * t ^ 2) := by
  refine ⟨fun t _ ↦ mul_nonneg hγ.le (sq_nonneg t),
    (continuous_const.mul (continuous_pow 2)).continuousOn, ?_, ?_, ?_⟩
  · intro a ha b _ hab
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) hγ.le
  · have hlim : Tendsto (fun t : ℝ ↦ γ * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (γ * 0)) :=
      (continuous_const.mul continuous_id).continuousWithinAt.tendsto
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := (Set.mem_Ioi.1 ht).ne'
    field_simp [htne]
  · intro u hu hcomp
    have hsq : Tendsto (fun k ↦ (u k) ^ 2) Filter.atTop (nhds 0) := by
      have hdiv := hcomp.const_mul γ⁻¹
      rw [mul_zero] at hdiv
      refine hdiv.congr fun k ↦ ?_
      simp [← mul_assoc, inv_mul_cancel₀ hγ.ne']
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (hu k)

end ForcingFunction

/-! ### 4. Active Sets, Tangent Cones, and Geometry Assumption -/

namespace ProblemP

section TangentCones

variable {n m p q : ℕ}

/-- Index set of linear inequality constraints active at `x`. -/
def activeSet (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin q) :=
  Finset.univ.filter fun i ↦ ⟪P.linA i, x⟫_ℝ = P.linB i

/-- Definitional unfolding of `ProblemP.activeSet`. -/
theorem activeSet_def (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) :
    P.activeSet x = Finset.univ.filter fun i ↦ ⟪P.linA i, x⟫_ℝ = P.linB i :=
  rfl

/-- Membership characterization for `ProblemP.activeSet`. -/
@[simp, grind =]
theorem mem_activeSet_iff (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) {i : Fin q} :
    i ∈ P.activeSet x ↔ ⟪P.linA i, x⟫_ℝ = P.linB i := by
  simp [activeSet]

/-- Tangent cone `T_X(x)` to `P.polyhedron` at `x`. -/
def tangentCone (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {d | ∀ i ∈ P.activeSet x, ⟪P.linA i, d⟫_ℝ ≤ 0}

/-- Definitional unfolding of `ProblemP.tangentCone`. -/
theorem tangentCone_def (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) :
    P.tangentCone x = {d | ∀ i ∈ P.activeSet x, ⟪P.linA i, d⟫_ℝ ≤ 0} :=
  rfl

/-- Membership characterization for `ProblemP.tangentCone`. -/
@[simp, grind =]
theorem mem_tangentCone_iff (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n))
    {d : EuclideanSpace ℝ (Fin n)} :
    d ∈ P.tangentCone x ↔ ∀ i ∈ P.activeSet x, ⟪P.linA i, d⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- Zero belongs to `P.tangentCone x`. -/
theorem zero_mem_tangentCone (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ P.tangentCone x := by
  simp

/-- `P.tangentCone x` is closed under vector addition. -/
theorem add_mem_tangentCone (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n))
    {d₁ d₂ : EuclideanSpace ℝ (Fin n)} (h₁ : d₁ ∈ P.tangentCone x)
    (h₂ : d₂ ∈ P.tangentCone x) : d₁ + d₂ ∈ P.tangentCone x := by
  intro i hi
  rw [inner_add_right]
  exact add_nonpos (h₁ i hi) (h₂ i hi)

/-- `P.tangentCone x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_tangentCone (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n))
    {c : ℝ} (hc : 0 ≤ c) {d : EuclideanSpace ℝ (Fin n)} (hd : d ∈ P.tangentCone x) :
    c • d ∈ P.tangentCone x := by
  intro i hi
  rw [real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hd i hi)

/-- Index set of `ε`-active linear inequality constraints at `x`. -/
def epsActiveSet (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    Finset (Fin q) :=
  Finset.univ.filter fun i ↦ P.linB i - ε ≤ ⟪P.linA i, x⟫_ℝ

/-- Definitional unfolding of `ProblemP.epsActiveSet`. -/
theorem epsActiveSet_def (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    P.epsActiveSet x ε = Finset.univ.filter fun i ↦ P.linB i - ε ≤ ⟪P.linA i, x⟫_ℝ :=
  rfl

/-- Membership characterization for `ProblemP.epsActiveSet`. -/
@[simp, grind =]
theorem mem_epsActiveSet_iff (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    {i : Fin q} : i ∈ P.epsActiveSet x ε ↔ P.linB i - ε ≤ ⟪P.linA i, x⟫_ℝ := by
  simp [epsActiveSet]

/-- `ε`-tangent cone `T_X(x, ε)` to `P.polyhedron` at `x`. -/
def epsTangentCone (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {d | ∀ i ∈ P.epsActiveSet x ε, ⟪P.linA i, d⟫_ℝ ≤ 0}

/-- Definitional unfolding of `ProblemP.epsTangentCone`. -/
theorem epsTangentCone_def (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) :
    P.epsTangentCone x ε = {d | ∀ i ∈ P.epsActiveSet x ε, ⟪P.linA i, d⟫_ℝ ≤ 0} :=
  rfl

/-- Membership characterization for `ProblemP.epsTangentCone`. -/
@[simp, grind =]
theorem mem_epsTangentCone_iff (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    {d : EuclideanSpace ℝ (Fin n)} :
    d ∈ P.epsTangentCone x ε ↔ ∀ i ∈ P.epsActiveSet x ε, ⟪P.linA i, d⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- Zero belongs to `P.epsTangentCone x ε`. -/
theorem zero_mem_epsTangentCone (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n))
    (ε : ℝ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ P.epsTangentCone x ε := by
  simp

/-- `P.epsTangentCone x ε` is closed under vector addition. -/
theorem add_mem_epsTangentCone (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n))
    (ε : ℝ) {d₁ d₂ : EuclideanSpace ℝ (Fin n)} (h₁ : d₁ ∈ P.epsTangentCone x ε)
    (h₂ : d₂ ∈ P.epsTangentCone x ε) : d₁ + d₂ ∈ P.epsTangentCone x ε := by
  intro i hi
  rw [inner_add_right]
  exact add_nonpos (h₁ i hi) (h₂ i hi)

/-- `P.epsTangentCone x ε` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_epsTangentCone (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n))
    (ε : ℝ) {c : ℝ} (hc : 0 ≤ c) {d : EuclideanSpace ℝ (Fin n)}
    (hd : d ∈ P.epsTangentCone x ε) : c • d ∈ P.epsTangentCone x ε := by
  intro i hi
  rw [real_inner_smul_right]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hd i hi)

/-- For `ε ≥ 0`, every active constraint is `ε`-active. -/
theorem activeSet_subset_epsActiveSet (P : ProblemP n m p q) (x : EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 ≤ ε) : P.activeSet x ⊆ P.epsActiveSet x ε := by
  intro i hi
  rw [mem_activeSet_iff] at hi
  rw [mem_epsActiveSet_iff, hi]
  linarith

/-- For `ε ≥ 0`, the `ε`-tangent cone is contained in the tangent cone. -/
theorem epsTangentCone_subset_tangentCone (P : ProblemP n m p q)
    (x : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    P.epsTangentCone x ε ⊆ P.tangentCone x :=
  fun _ hd i hi ↦ hd i (P.activeSet_subset_epsActiveSet x hε hi)

/-- For any `y ∈ P.polyhedron`, the displacement `y - x` belongs to `P.tangentCone x`. -/
theorem sub_mem_tangentCone_of_mem_polyhedron (P : ProblemP n m p q)
    {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ P.polyhedron) : y - x ∈ P.tangentCone x := by
  intro i hi
  rw [mem_activeSet_iff] at hi
  rw [inner_sub_right, hi]
  exact sub_nonpos.2 (hy i)

/-- Every tangent direction `d ∈ P.tangentCone x` at `x ∈ P.polyhedron` remains feasible in
`P.polyhedron` for sufficiently small steps `t ∈ [0, t₀]`. -/
theorem mem_polyhedron_add_smul_of_mem_tangentCone (P : ProblemP n m p q)
    {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.polyhedron) (hd : d ∈ P.tangentCone x) :
    ∃ t₀ > 0, ∀ t ∈ Set.Icc (0 : ℝ) t₀, x + t • d ∈ P.polyhedron := by
  let S : Finset (Fin q) := Finset.univ \ P.activeSet x
  by_cases hS : S.Nonempty
  · let gap : Fin q → ℝ := fun i ↦ (P.linB i - ⟪P.linA i, x⟫_ℝ) / max ⟪P.linA i, d⟫_ℝ 1
    let t₀ : ℝ := S.inf' hS gap
    have hgap_pos : ∀ i ∈ S, 0 < gap i := by
      intro i hi
      have hnot : i ∉ P.activeSet x := (Finset.mem_sdiff.1 hi).2
      have hlt : ⟪P.linA i, x⟫_ℝ < P.linB i :=
        lt_of_le_of_ne (hx i) fun hEq ↦ hnot ((mem_activeSet_iff P x).2 hEq)
      exact div_pos (sub_pos.2 hlt) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    refine ⟨t₀, (Finset.lt_inf'_iff hS).2 hgap_pos, fun t ht i ↦ ?_⟩
    rw [inner_add_right, real_inner_smul_right]
    by_cases hi : i ∈ P.activeSet x
    · have ha : ⟪P.linA i, x⟫_ℝ = P.linB i := (mem_activeSet_iff P x).1 hi
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.1 (hd i hi)]
    · have hiS : i ∈ S := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩
      have ht_le : t ≤ gap i := ht.2.trans (Finset.inf'_le gap hiS)
      have hmax_pos : 0 < max ⟪P.linA i, d⟫_ℝ 1 :=
        lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hmul_le : t * max ⟪P.linA i, d⟫_ℝ 1 ≤ P.linB i - ⟪P.linA i, x⟫_ℝ :=
        (le_div_iff₀ hmax_pos).1 ht_le
      have hstep : t * ⟪P.linA i, d⟫_ℝ ≤ t * max ⟪P.linA i, d⟫_ℝ 1 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) ht.1
      linarith
  · refine ⟨1, one_pos, fun t ht i ↦ ?_⟩
    have hi : i ∈ P.activeSet x := by
      by_contra hnot
      exact hS ⟨i, Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hnot⟩⟩
    have ha : ⟪P.linA i, x⟫_ℝ = P.linB i := (mem_activeSet_iff P x).1 hi
    rw [inner_add_right, real_inner_smul_right, ha]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.1 (hd i hi)]

/-- Uniform small-step polyhedral feasibility for finitely many tangent directions at
`x ∈ P.polyhedron`. -/
theorem exists_pos_forall_mem_polyhedron_add_smul_of_mem_tangentCone (P : ProblemP n m p q)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.polyhedron)
    (S : Finset (EuclideanSpace ℝ (Fin n))) (hS : ∀ d ∈ S, d ∈ P.tangentCone x) :
    ∃ t₀ > 0, ∀ d ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) t₀, x + t • d ∈ P.polyhedron := by
  by_cases hne : S.Nonempty
  · have hex : ∀ d : EuclideanSpace ℝ (Fin n),
        ∃ t₀ > 0, d ∈ S → ∀ t ∈ Set.Icc (0 : ℝ) t₀, x + t • d ∈ P.polyhedron := by
      intro d
      by_cases hd : d ∈ S
      · obtain ⟨t₀, ht₀, hmem⟩ := P.mem_polyhedron_add_smul_of_mem_tangentCone hx (hS d hd)
        exact ⟨t₀, ht₀, fun _ ↦ hmem⟩
      · exact ⟨1, one_pos, fun h ↦ absurd h hd⟩
    choose tFun htPos hMem using hex
    refine ⟨S.inf' hne tFun, (Finset.lt_inf'_iff hne).2 fun d _ ↦ htPos d, fun d hd t ht ↦ ?_⟩
    exact hMem d hd t ⟨ht.1, ht.2.trans (Finset.inf'_le tFun hd)⟩
  · refine ⟨1, one_pos, fun d hd ↦ absurd ⟨d, hd⟩ hne⟩

/-- Quantitative polyhedral feasibility for `ε`-tangent directions: if `x ∈ P.polyhedron`,
`d ∈ P.epsTangentCone x ε`, `0 ≤ α`, and `∀ i, α * ‖P.linA i‖ * ‖d‖ ≤ ε`, then
`x + α • d ∈ P.polyhedron`. -/
theorem mem_polyhedron_add_smul_of_mem_epsTangentCone (P : ProblemP n m p q)
    {x d : EuclideanSpace ℝ (Fin n)} {ε α : ℝ} (hx : x ∈ P.polyhedron)
    (hd : d ∈ P.epsTangentCone x ε) (hα : 0 ≤ α)
    (hstep : ∀ i, α * ‖P.linA i‖ * ‖d‖ ≤ ε) : x + α • d ∈ P.polyhedron := by
  intro i
  rw [inner_add_right, real_inner_smul_right]
  by_cases hi : i ∈ P.epsActiveSet x ε
  · exact add_le_of_le_of_nonpos (hx i) (mul_nonpos_of_nonneg_of_nonpos hα (hd i hi))
  · have hlt : ⟪P.linA i, x⟫_ℝ < P.linB i - ε := by
      rw [mem_epsActiveSet_iff] at hi
      exact lt_of_not_ge hi
    have hinner : ⟪P.linA i, d⟫_ℝ ≤ ‖P.linA i‖ * ‖d‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm (P.linA i) d)
    have hmul : α * ⟪P.linA i, d⟫_ℝ ≤ ε :=
      (mul_le_mul_of_nonneg_left hinner hα).trans (by simpa [mul_assoc] using hstep i)
    linarith

/-- For any sequence `x k` converging to `xStar ∈ P.polyhedron`, there exists a threshold
`εStar > 0` (depending only on `P` and `xStar`) such that for every `ε ∈ (0, εStar]`, the
`ε`-active sets and `ε`-tangent cones at `x k` eventually stabilize to those at `xStar`. -/
theorem prop_epsaccurate_estimate (P : ProblemP n m p q)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ P.polyhedron)
    (htend : Filter.Tendsto x Filter.atTop (nhds xStar)) :
    ∃ εStar > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) εStar, ∃ kEps : ℕ, ∀ k ≥ kEps,
      P.activeSet xStar = P.epsActiveSet (x k) ε ∧
      P.tangentCone xStar = P.epsTangentCone (x k) ε := by
  let inactive : Finset (Fin q) := Finset.univ \ P.activeSet xStar
  have hinact_pos : ∀ i ∈ inactive, 0 < P.linB i - ⟪P.linA i, xStar⟫_ℝ := by
    intro i hi
    have hnot : i ∉ P.activeSet xStar := (Finset.mem_sdiff.1 hi).2
    exact sub_pos.2 <| lt_of_le_of_ne (hxStar i) fun hEq ↦ hnot ((mem_activeSet_iff P xStar).2 hEq)
  let εStar : ℝ :=
    if hne : inactive.Nonempty then
      (inactive.inf' hne fun i ↦ P.linB i - ⟪P.linA i, xStar⟫_ℝ) / 2
    else 1
  have hεStar_pos : 0 < εStar := by
    dsimp [εStar]
    split_ifs with hne
    · exact half_pos ((Finset.lt_inf'_iff hne).2 hinact_pos)
    · exact one_pos
  have hεStar_bound : ∀ i ∉ P.activeSet xStar, 2 * εStar ≤ P.linB i - ⟪P.linA i, xStar⟫_ℝ := by
    intro i hi
    have hi_in : i ∈ inactive := Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩
    have hne : inactive.Nonempty := ⟨i, hi_in⟩
    dsimp [εStar]
    rw [dite_eq_left hne]
    have hinf := Finset.inf'_le (fun j ↦ P.linB j - ⟪P.linA j, xStar⟫_ℝ) hi_in
    linarith
  refine ⟨εStar, hεStar_pos, fun ε hε ↦ ?_⟩
  have hcont_inner : ∀ i : Fin q,
      Tendsto (fun k ↦ |⟪P.linA i, x k⟫_ℝ - ⟪P.linA i, xStar⟫_ℝ|) Filter.atTop (nhds 0) := by
    intro i
    have hi : Tendsto (fun k ↦ ⟪P.linA i, x k⟫_ℝ) Filter.atTop (nhds ⟪P.linA i, xStar⟫_ℝ) :=
      ((continuous_const.inner continuous_id).tendsto xStar).comp htend
    simpa using (hi.sub_const ⟪P.linA i, xStar⟫_ℝ).abs
  have hev_all : ∀ᶠ k in Filter.atTop,
      ∀ i : Fin q, |⟪P.linA i, x k⟫_ℝ - ⟪P.linA i, xStar⟫_ℝ| < ε :=
    Filter.eventually_all.2 fun i ↦ (hcont_inner i).eventually (Iio_mem_nhds hε.1)
  obtain ⟨kEps, hkEps⟩ := Filter.eventually_atTop.1 hev_all
  refine ⟨kEps, fun k hk ↦ ?_⟩
  have hact : P.activeSet xStar = P.epsActiveSet (x k) ε := by
    ext i
    rw [mem_activeSet_iff, mem_epsActiveSet_iff]
    obtain ⟨hlow, hhigh⟩ := abs_lt.1 (hkEps k hk i)
    refine ⟨fun hEq ↦ ?_, fun hle ↦ ?_⟩
    · linarith
    · by_contra hne
      have hgap := hεStar_bound i (by simpa [mem_activeSet_iff] using hne)
      have hε_le : ε ≤ εStar := hε.2
      linarith
  refine ⟨hact, ?_⟩
  ext d
  simp only [mem_tangentCone_iff, mem_epsTangentCone_iff, hact]

/-- Poll-direction geometry assumption: directions are unit vectors whose `ε`-tangent-cone
intersections positively span `P.epsTangentCone (xSeq k) ε` for all `ε ∈ (0, epsBar]`, are drawn
from a common finite pool `DUnion`, and have uniformly bounded cardinality. -/
def IsGeometryAssumption (P : ProblemP n m p q)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (D : ℕ → Finset (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ k, ∀ d ∈ D k, ‖d‖ = 1) ∧
  ∃ epsBar > 0,
    (∀ ε ∈ Set.Ioc (0 : ℝ) epsBar, ∀ k,
      (PointedCone.hull ℝ ((D k : Set (EuclideanSpace ℝ (Fin n))) ∩
        P.epsTangentCone (xSeq k) ε) : Set (EuclideanSpace ℝ (Fin n))) =
      P.epsTangentCone (xSeq k) ε) ∧
    (∃ DUnion : Finset (EuclideanSpace ℝ (Fin n)), ∀ k, D k ⊆ DUnion) ∧
    (∃ M : ℕ, ∀ k, (D k).card ≤ M)

/-- Definitional unfolding of `ProblemP.IsGeometryAssumption`. -/
theorem isGeometryAssumption_def (P : ProblemP n m p q)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin n))
    (D : ℕ → Finset (EuclideanSpace ℝ (Fin n))) :
    P.IsGeometryAssumption xSeq D =
      ((∀ k, ∀ d ∈ D k, ‖d‖ = 1) ∧
      ∃ epsBar > 0,
        (∀ ε ∈ Set.Ioc (0 : ℝ) epsBar, ∀ k,
          (PointedCone.hull ℝ ((D k : Set (EuclideanSpace ℝ (Fin n))) ∩
            P.epsTangentCone (xSeq k) ε) : Set (EuclideanSpace ℝ (Fin n))) =
          P.epsTangentCone (xSeq k) ε) ∧
        (∃ DUnion : Finset (EuclideanSpace ℝ (Fin n)), ∀ k, D k ⊆ DUnion) ∧
        (∃ M : ℕ, ∀ k, (D k).card ≤ M)) :=
  rfl

namespace IsGeometryAssumption

/-- Every poll direction under `IsGeometryAssumption` has Euclidean norm `1`. -/
theorem norm_eq_one {P : ProblemP n m p q} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {D : ℕ → Finset (EuclideanSpace ℝ (Fin n))} (h : P.IsGeometryAssumption xSeq D)
    {k : ℕ} {d : EuclideanSpace ℝ (Fin n)} (hd : d ∈ D k) : ‖d‖ = 1 :=
  h.1 k d hd

/-- Extraction of the threshold `epsBar > 0` and `ε`-tangent cone spanning equality. -/
theorem exists_epsBar_cone_eq {P : ProblemP n m p q} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {D : ℕ → Finset (EuclideanSpace ℝ (Fin n))} (h : P.IsGeometryAssumption xSeq D) :
    ∃ epsBar > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) epsBar, ∀ k,
      (PointedCone.hull ℝ ((D k : Set (EuclideanSpace ℝ (Fin n))) ∩
        P.epsTangentCone (xSeq k) ε) : Set (EuclideanSpace ℝ (Fin n))) =
      P.epsTangentCone (xSeq k) ε :=
  let ⟨epsBar, hpos, hcone, _⟩ := h.2
  ⟨epsBar, hpos, hcone⟩

/-- Extraction of the finite enveloping set `DUnion` for `{D k}`. -/
theorem exists_finset_subset {P : ProblemP n m p q} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {D : ℕ → Finset (EuclideanSpace ℝ (Fin n))} (h : P.IsGeometryAssumption xSeq D) :
    ∃ DUnion : Finset (EuclideanSpace ℝ (Fin n)), ∀ k, D k ⊆ DUnion :=
  h.2.choose_spec.2.2.1

/-- Extraction of the uniform cardinality bound on `{D k}`. -/
theorem exists_card_le {P : ProblemP n m p q} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    {D : ℕ → Finset (EuclideanSpace ℝ (Fin n))} (h : P.IsGeometryAssumption xSeq D) :
    ∃ M : ℕ, ∀ k, (D k).card ≤ M :=
  h.2.choose_spec.2.2.2

end IsGeometryAssumption

/-- Any conic combination of directions in `S ∩ P.epsTangentCone x ε` lies in
`P.epsTangentCone x ε`. -/
theorem pointedCone_hull_subset_epsTangentCone (P : ProblemP n m p q)
    (x : EuclideanSpace ℝ (Fin n)) (ε : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    (PointedCone.hull ℝ (S ∩ P.epsTangentCone x ε) : Set (EuclideanSpace ℝ (Fin n))) ⊆
      P.epsTangentCone x ε := by
  let C : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) :=
    PointedCone.ofConeComb (P.epsTangentCone x ε) ⟨0, P.zero_mem_epsTangentCone x ε⟩
      (fun u hu v hv a ha b hb ↦ P.add_mem_epsTangentCone x ε
        (P.smul_mem_epsTangentCone x ε ha hu) (P.smul_mem_epsTangentCone x ε hb hv))
  change (PointedCone.hull ℝ (S ∩ P.epsTangentCone x ε) : Set (EuclideanSpace ℝ (Fin n))) ⊆
    (C : Set (EuclideanSpace ℝ (Fin n)))
  rw [SetLike.coe_subset_coe]
  exact Submodule.span_le.2 Set.inter_subset_right

/-- Explicit nonnegative finite-sum characterization of the pointed-cone hull of `S ∩ T` for a
`Finset` `S`. -/
theorem mem_pointedCone_hull_finset_inter_iff (S : Finset (EuclideanSpace ℝ (Fin n)))
    (T : Set (EuclideanSpace ℝ (Fin n))) {d : EuclideanSpace ℝ (Fin n)} :
    d ∈ PointedCone.hull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) ∩ T) ↔
      ∃ c : EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ v, 0 ≤ c v) ∧ (∀ v, c v ≠ 0 → v ∈ T) ∧ d = ∑ v ∈ S, c v • v := by
  classical
  rw [PointedCone.mem_hull_set]
  constructor
  · rintro ⟨c, hsupp, hc0, rfl⟩
    refine ⟨c, hc0, fun v hv ↦ (hsupp (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hv))).2, ?_⟩
    rw [Finsupp.sum]
    refine Finset.sum_subset (f := fun v ↦ c v • v)
      (Finset.coe_subset.1 (hsupp.trans Set.inter_subset_left)) fun v _ hvNot ↦ ?_
    simp [Finsupp.notMem_support_iff.1 hvNot]
  · rintro ⟨c, hc0, hcT, rfl⟩
    let S' : Finset (EuclideanSpace ℝ (Fin n)) := S.filter fun v ↦ c v ≠ 0
    refine ⟨⟨S', fun v ↦ if v ∈ S' then c v else 0, ?_⟩, ?_, ?_, ?_⟩
    · intro v
      by_cases hv : v ∈ S'
      · simp [hv, (Finset.mem_filter.1 hv).2]
      · simp [hv]
    · intro v hv
      have hv' := Finset.mem_filter.1 (Finset.mem_coe.1 hv)
      exact ⟨Finset.mem_coe.2 hv'.1, hcT v hv'.2⟩
    · intro v
      by_cases hv : v ∈ S' <;> simp [hv, hc0 v]
    · simp only [Finsupp.sum, Finsupp.coe_mk]
      calc
        ∑ v ∈ S', (if v ∈ S' then c v else 0) • v = ∑ v ∈ S', c v • v :=
          Finset.sum_congr rfl fun v hv ↦ by simp [hv]
        _ = ∑ v ∈ S, if c v ≠ 0 then c v • v else 0 := by
          dsimp only [S']
          exact Finset.sum_filter (fun v ↦ c v ≠ 0) (fun v ↦ c v • v)
        _ = ∑ v ∈ S, c v • v :=
          Finset.sum_congr rfl fun v _ ↦ by by_cases h : c v = 0 <;> simp [h]

/-- Under `IsGeometryAssumption`, every direction in `P.epsTangentCone (xSeq k) ε` (for
`ε ∈ (0, epsBar]`) is a finite nonnegative linear combination of directions in
`D k ∩ P.epsTangentCone (xSeq k) ε`. -/
theorem IsGeometryAssumption.exists_nonneg_comb {P : ProblemP n m p q}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {D : ℕ → Finset (EuclideanSpace ℝ (Fin n))}
    (h : P.IsGeometryAssumption xSeq D) :
    ∃ epsBar > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) epsBar, ∀ k,
      ∀ d ∈ P.epsTangentCone (xSeq k) ε, ∃ c : EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ v, 0 ≤ c v) ∧ (∀ v, c v ≠ 0 → v ∈ P.epsTangentCone (xSeq k) ε) ∧
          d = ∑ v ∈ D k, c v • v := by
  obtain ⟨epsBar, hpos, hcone⟩ := h.exists_epsBar_cone_eq
  refine ⟨epsBar, hpos, fun ε hε k d hd ↦ ?_⟩
  have hd_hull : d ∈ PointedCone.hull ℝ
      ((D k : Set (EuclideanSpace ℝ (Fin n))) ∩ P.epsTangentCone (xSeq k) ε) := by
    change d ∈ (PointedCone.hull ℝ ((D k : Set (EuclideanSpace ℝ (Fin n))) ∩
      P.epsTangentCone (xSeq k) ε) : Set (EuclideanSpace ℝ (Fin n)))
    rw [hcone ε hε k]
    exact hd
  exact (mem_pointedCone_hull_finset_inter_iff (D k) (P.epsTangentCone (xSeq k) ε)).1 hd_hull

end TangentCones

/-! ### 5. Regularity, Compactness Assumption, and Sublevel Compactness -/

section Compactness

variable {n m p q : ℕ}

/-- Compactness assumption: `P.polyhedron ∩ P.omegaInt x₀` is nonempty and compact. -/
def IsCompactAssumption (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  (P.polyhedron ∩ P.omegaInt x₀).Nonempty ∧ IsCompact (P.polyhedron ∩ P.omegaInt x₀)

/-- Definitional unfolding of `ProblemP.IsCompactAssumption`. -/
theorem isCompactAssumption_def (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n)) :
    P.IsCompactAssumption x₀ =
      ((P.polyhedron ∩ P.omegaInt x₀).Nonempty ∧ IsCompact (P.polyhedron ∩ P.omegaInt x₀)) :=
  rfl

/-- Continuous differentiability (`C¹`) of the objective and all nonlinear constraint functions. -/
def IsRegularProblem (P : ProblemP n m p q) : Prop :=
  ContDiff ℝ 1 P.obj ∧ (∀ l, ContDiff ℝ 1 (P.ineq l)) ∧ (∀ j, ContDiff ℝ 1 (P.eqCon j))

/-- Definitional unfolding of `ProblemP.IsRegularProblem`. -/
theorem isRegularProblem_def (P : ProblemP n m p q) :
    P.IsRegularProblem =
      (ContDiff ℝ 1 P.obj ∧ (∀ l, ContDiff ℝ 1 (P.ineq l)) ∧ (∀ j, ContDiff ℝ 1 (P.eqCon j))) :=
  rfl

namespace IsRegularProblem

/-- Continuity of the objective function of a `C¹` problem. -/
theorem continuous_obj {P : ProblemP n m p q} (h : P.IsRegularProblem) :
    Continuous P.obj := h.1.continuous

/-- Continuity of each nonlinear inequality constraint of a `C¹` problem. -/
theorem continuous_ineq {P : ProblemP n m p q} (h : P.IsRegularProblem) (l : Fin m) :
    Continuous (P.ineq l) := (h.2.1 l).continuous

/-- Continuity of each nonlinear equality constraint of a `C¹` problem. -/
theorem continuous_eqCon {P : ProblemP n m p q} (h : P.IsRegularProblem) (j : Fin p) :
    Continuous (P.eqCon j) := (h.2.2 j).continuous

/-- Differentiability of the objective function of a `C¹` problem. -/
theorem differentiable_obj {P : ProblemP n m p q} (h : P.IsRegularProblem) :
    Differentiable ℝ P.obj := h.1.differentiable one_ne_zero

/-- Differentiability of each nonlinear inequality constraint of a `C¹` problem. -/
theorem differentiable_ineq {P : ProblemP n m p q} (h : P.IsRegularProblem) (l : Fin m) :
    Differentiable ℝ (P.ineq l) := (h.2.1 l).differentiable one_ne_zero

/-- Differentiability of each nonlinear equality constraint of a `C¹` problem. -/
theorem differentiable_eqCon {P : ProblemP n m p q} (h : P.IsRegularProblem) (j : Fin p) :
    Differentiable ℝ (P.eqCon j) := (h.2.2 j).differentiable one_ne_zero

/-- Continuity of the Fréchet derivative of the objective function of a `C¹` problem. -/
theorem continuous_fderiv_obj {P : ProblemP n m p q} (h : P.IsRegularProblem) :
    Continuous (fderiv ℝ P.obj) := h.1.continuous_fderiv one_ne_zero

/-- Continuity of the Fréchet derivative of each inequality constraint of a `C¹` problem. -/
theorem continuous_fderiv_ineq {P : ProblemP n m p q} (h : P.IsRegularProblem) (l : Fin m) :
    Continuous (fderiv ℝ (P.ineq l)) := (h.2.1 l).continuous_fderiv one_ne_zero

/-- Continuity of the Fréchet derivative of each equality constraint of a `C¹` problem. -/
theorem continuous_fderiv_eqCon {P : ProblemP n m p q} (h : P.IsRegularProblem) (j : Fin p) :
    Continuous (fderiv ℝ (P.eqCon j)) := (h.2.2 j).continuous_fderiv one_ne_zero

/-- Continuity of the gradient of the objective function of a `C¹` problem. -/
theorem continuous_gradient_obj {P : ProblemP n m p q} (h : P.IsRegularProblem) :
    Continuous (gradient P.obj) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous).comp
    h.continuous_fderiv_obj

/-- Continuity of the gradient of each inequality constraint of a `C¹` problem. -/
theorem continuous_gradient_ineq {P : ProblemP n m p q} (h : P.IsRegularProblem) (l : Fin m) :
    Continuous (gradient (P.ineq l)) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous).comp
    (h.continuous_fderiv_ineq l)

/-- Continuity of the gradient of each equality constraint of a `C¹` problem. -/
theorem continuous_gradient_eqCon {P : ProblemP n m p q} (h : P.IsRegularProblem) (j : Fin p) :
    Continuous (gradient (P.eqCon j)) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous).comp
    (h.continuous_fderiv_eqCon j)

end IsRegularProblem

/-- Under continuity of the problem functions and `IsCompactAssumption`, every scaled merit
sublevel set is compact for `ρ > 0`, `ν ∈ (1, 2]`, `cExt ≥ 0`, and `α : ℝ`. -/
theorem isCompact_scaledSublevelSet (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (hObj : Continuous P.obj) (hIneq : ∀ l, Continuous (P.ineq l))
    (hEq : ∀ j, Continuous (P.eqCon j)) (hComp : P.IsCompactAssumption x₀) {ρ ν cExt : ℝ}
    (hρ : 0 < ρ) (hν : ν ∈ Set.Ioc 1 2) (hcExt : 0 ≤ cExt) (α : ℝ) :
    IsCompact (P.scaledSublevelSet x₀ ρ ν cExt α) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := P.scaledSublevelSet x₀ ρ ν cExt α
  have hS_sub : S ⊆ P.polyhedron ∩ P.omegaInt x₀ := P.scaledSublevelSet_subset_inter x₀ ρ ν cExt α
  have hS_seqClosed : IsSeqClosed S := by
    intro u xBar hu htend
    have hK_closed : IsClosed (P.polyhedron ∩ P.omegaInt x₀) :=
      P.isClosed_polyhedron.inter (P.isClosed_omegaInt x₀ hIneq)
    have hxBar_K : xBar ∈ P.polyhedron ∩ P.omegaInt x₀ :=
      hK_closed.mem_of_tendsto htend (Eventually.of_forall fun k ↦ hS_sub (hu k))
    have hxBar_P : xBar ∈ P.polyhedron := hxBar_K.1
    have hxBar_omegaInt : xBar ∈ P.omegaInt x₀ := hxBar_K.2
    have hxBar_strict : xBar ∈ P.strictOmegaInt x₀ := by
      intro l₀ hl₀
      by_contra hnot
      have hl₀_eq : P.ineq l₀ xBar = 0 := le_antisymm (hxBar_omegaInt l₀ hl₀) (not_lt.1 hnot)
      obtain ⟨Bf, hBf⟩ := ((hObj.tendsto xBar).comp htend).bddBelow_range
      have hl_bdd : ∀ l : Fin m, ∃ Mg : ℝ, 0 < Mg ∧ ∀ k, -P.ineq l (u k) ≤ Mg := by
        intro l
        obtain ⟨M0, hM0⟩ := (((hIneq l).neg.tendsto xBar).comp htend).bddAbove_range
        refine ⟨max M0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun k ↦ ?_⟩
        exact (hM0 (Set.mem_range_self k)).trans (le_max_left _ _)
      choose Mg hMg_pos hMg_le using hl_bdd
      let C0 : ℝ := Bf - ρ * ∑ l ∈ (P.Gint x₀).erase l₀, Real.log (Mg l)
      have hl₀_tend : Tendsto (fun k ↦ -P.ineq l₀ (u k)) Filter.atTop (nhds 0) := by
        have h : Tendsto (fun k ↦ -P.ineq l₀ (u k)) Filter.atTop (nhds (-P.ineq l₀ xBar)) :=
          ((hIneq l₀).neg.tendsto xBar).comp htend
        simpa [hl₀_eq] using h
      let ε : ℝ := Real.exp ((C0 - (α + 1)) / ρ)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hl₀_tend) ε (Real.exp_pos _)
      have huN := (P.mem_scaledSublevelSet_iff_scaledMeritReal x₀ ρ ν cExt α).1 (hu N)
      have hpos_l₀ : 0 < -P.ineq l₀ (u N) := neg_pos.2 (huN.2.1 l₀ hl₀)
      have hlt_ε : -P.ineq l₀ (u N) < ε := by
        have hd := hN N le_rfl
        rwa [Real.dist_eq, sub_zero, abs_of_pos hpos_l₀] at hd
      have hlog_l₀ : Real.log (-P.ineq l₀ (u N)) ≤ (C0 - (α + 1)) / ρ :=
        (Real.log_le_iff_le_exp hpos_l₀).2 hlt_ε.le
      have hlog_erase : ∑ l ∈ (P.Gint x₀).erase l₀, Real.log (-P.ineq l (u N)) ≤
          ∑ l ∈ (P.Gint x₀).erase l₀, Real.log (Mg l) :=
        Finset.sum_le_sum fun l hl ↦
          Real.log_le_log (neg_pos.2 (huN.2.1 l (Finset.mem_of_mem_erase hl))) (hMg_le l N)
      have hlog_sum : ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l (u N)) ≤
          (C0 - (α + 1)) / ρ + ∑ l ∈ (P.Gint x₀).erase l₀, Real.log (Mg l) := by
        rw [← Finset.add_sum_erase (P.Gint x₀) (fun l ↦ Real.log (-P.ineq l (u N))) hl₀]
        exact add_le_add hlog_l₀ hlog_erase
      have hc_nonneg : 0 ≤ cExt * (1 / ρ ^ (ν - 1)) :=
        mul_nonneg hcExt (div_nonneg zero_le_one (Real.rpow_nonneg hρ.le _))
      have hext1 : 0 ≤ cExt * (1 / ρ ^ (ν - 1)) *
          ∑ l ∈ P.Gext x₀, (max (P.ineq l (u N)) 0) ^ ν :=
        mul_nonneg hc_nonneg (Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (le_max_right _ _) _)
      have hext2 : 0 ≤ cExt * (1 / ρ ^ (ν - 1)) * ∑ j : Fin p, |P.eqCon j (u N)| ^ ν :=
        mul_nonneg hc_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      have hBfN : Bf ≤ P.obj (u N) := hBf (Set.mem_range_self N)
      have hmul : ρ * ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l (u N)) ≤
          C0 - (α + 1) + ρ * ∑ l ∈ (P.Gint x₀).erase l₀, Real.log (Mg l) := by
        have := mul_le_mul_of_nonneg_left hlog_sum hρ.le
        rw [mul_add, mul_div_cancel₀ _ hρ.ne'] at this
        exact this
      have hval_ge : α + 1 ≤ P.scaledMeritReal x₀ ρ ν cExt (u N) := by
        unfold scaledMeritReal
        dsimp only [C0] at hmul
        linarith
      linarith [huN.2.2]
    have hcont : ContinuousOn (P.scaledMeritReal x₀ ρ ν cExt) (P.strictOmegaInt x₀) :=
      P.continuousOn_scaledMeritReal x₀ ρ (lt_trans zero_lt_one hν.1) cExt hObj hIneq hEq
    have htend_val : Tendsto (fun k ↦ P.scaledMeritReal x₀ ρ ν cExt (u k)) Filter.atTop
        (nhds (P.scaledMeritReal x₀ ρ ν cExt xBar)) :=
      ((hcont.continuousAt ((P.isOpen_strictOmegaInt x₀ hIneq).mem_nhds hxBar_strict)).tendsto).comp
        htend
    have hle_val : P.scaledMeritReal x₀ ρ ν cExt xBar ≤ α := by
      refine le_of_tendsto htend_val (Eventually.of_forall fun k ↦ ?_)
      exact ((P.mem_scaledSublevelSet_iff_scaledMeritReal x₀ ρ ν cExt α).1 (hu k)).2.2
    exact (P.mem_scaledSublevelSet_iff_scaledMeritReal x₀ ρ ν cExt α).2
      ⟨hxBar_P, hxBar_strict, hle_val⟩
  exact hComp.2.of_isClosed_subset hS_seqClosed.isClosed hS_sub

/-- Compactness of lower-level sets of the merit function: under `IsRegularProblem` and
`IsCompactAssumption`, for all `ρ > 0`, `ν ∈ (1, 2]`, and `α : ℝ`, `P.sublevelSet x₀ ρ ν α` is
compact. -/
theorem lemma_compactness (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (hReg : P.IsRegularProblem) (hComp : P.IsCompactAssumption x₀) {ρ ν : ℝ} (hρ : 0 < ρ)
    (hν : ν ∈ Set.Ioc 1 2) (α : ℝ) : IsCompact (P.sublevelSet x₀ ρ ν α) := by
  rw [← P.scaledSublevelSet_one_eq x₀ ρ ν α]
  exact P.isCompact_scaledSublevelSet x₀ hReg.continuous_obj hReg.continuous_ineq
    hReg.continuous_eqCon hComp hρ hν zero_le_one α

/-- Under continuity and `IsCompactAssumption`, `scaledMeritReal` is uniformly bounded below on
`P.polyhedron ∩ P.strictOmegaInt x₀` for `ρ > 0` and `cExt ≥ 0`. -/
theorem bddBelow_scaledMeritReal_on_inter (P : ProblemP n m p q)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hObj : Continuous P.obj)
    (hIneq : ∀ l, Continuous (P.ineq l)) (hComp : P.IsCompactAssumption x₀) {ρ ν cExt : ℝ}
    (hρ : 0 < ρ) (hcExt : 0 ≤ cExt) :
    ∃ B : ℝ, ∀ x ∈ P.polyhedron ∩ P.strictOmegaInt x₀,
      B ≤ P.scaledMeritReal x₀ ρ ν cExt x := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := P.polyhedron ∩ P.omegaInt x₀
  obtain ⟨Bf, hBf⟩ := (hComp.2.image hObj).bddBelow
  have hMg_ex : ∀ l : Fin m, ∃ Mg : ℝ, 0 < Mg ∧ ∀ x ∈ K, -P.ineq l x ≤ Mg := by
    intro l
    obtain ⟨M0, hM0⟩ := (hComp.2.image (hIneq l).neg).bddAbove
    refine ⟨max M0 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx ↦ ?_⟩
    exact (hM0 (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
  choose Mg hMg_pos hMg_le using hMg_ex
  refine ⟨Bf - ρ * ∑ l ∈ P.Gint x₀, Real.log (Mg l), fun x ⟨hxP, hxI⟩ ↦ ?_⟩
  have hxK : x ∈ K := ⟨hxP, P.strictOmegaInt_subset_omegaInt x₀ hxI⟩
  have hobj_ge : Bf ≤ P.obj x := hBf (Set.mem_image_of_mem _ hxK)
  have hlog_le : ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l x) ≤
      ∑ l ∈ P.Gint x₀, Real.log (Mg l) :=
    Finset.sum_le_sum fun l hl ↦ Real.log_le_log (neg_pos.2 (hxI l hl)) (hMg_le l x hxK)
  have hc_nonneg : 0 ≤ cExt * (1 / ρ ^ (ν - 1)) :=
    mul_nonneg hcExt (div_nonneg zero_le_one (Real.rpow_nonneg hρ.le _))
  have hext1 : 0 ≤ cExt * (1 / ρ ^ (ν - 1)) * ∑ l ∈ P.Gext x₀, (max (P.ineq l x) 0) ^ ν :=
    mul_nonneg hc_nonneg (Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (le_max_right _ _) _)
  have hext2 : 0 ≤ cExt * (1 / ρ ^ (ν - 1)) * ∑ j : Fin p, |P.eqCon j x| ^ ν :=
    mul_nonneg hc_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  unfold scaledMeritReal
  have hmul : ρ * ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l x) ≤
      ρ * ∑ l ∈ P.Gint x₀, Real.log (Mg l) :=
    mul_le_mul_of_nonneg_left hlog_le hρ.le
  linarith

/-- Under continuity and `IsCompactAssumption`, `meritReal` is uniformly bounded below on
`P.polyhedron ∩ P.strictOmegaInt x₀`, and hence `meritFunction` is uniformly bounded below by a
finite real constant. -/
theorem bddBelow_meritReal_on_inter (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (hObj : Continuous P.obj) (hIneq : ∀ l, Continuous (P.ineq l))
    (hComp : P.IsCompactAssumption x₀) {ρ ν : ℝ} (hρ : 0 < ρ) :
    ∃ B : ℝ, (∀ x ∈ P.polyhedron ∩ P.strictOmegaInt x₀, B ≤ P.meritReal x₀ ρ ν x) ∧
      (∀ x, (B : EReal) ≤ P.meritFunction x₀ ρ ν x) := by
  obtain ⟨B, hB⟩ := P.bddBelow_scaledMeritReal_on_inter x₀ hObj hIneq hComp hρ zero_le_one
  refine ⟨B, fun x hx ↦ by simpa using hB x hx, fun x ↦ ?_⟩
  by_cases hx : x ∈ P.polyhedron ∧ x ∈ P.strictOmegaInt x₀
  · rw [P.meritFunction_of_mem x₀ ρ ν hx.1 hx.2, EReal.coe_le_coe_iff]
    simpa using hB x hx
  · rw [P.meritFunction_eq_top_of_not_mem x₀ ρ ν hx]
    exact le_top

/-- Quantitative barrier lower bound: under continuity and `IsCompactAssumption`, for any
`M : ℝ` there exists `δ > 0` such that any `x ∈ P.polyhedron ∩ P.strictOmegaInt x₀` with
`∃ l ∈ P.Gint x₀, |P.ineq l x| < δ` satisfies `M ≤ P.meritReal x₀ ρ ν x`. -/
theorem exists_delta_meritReal_ge (P : ProblemP n m p q) (x₀ : EuclideanSpace ℝ (Fin n))
    (hObj : Continuous P.obj) (hIneq : ∀ l, Continuous (P.ineq l))
    (hComp : P.IsCompactAssumption x₀) {ρ ν : ℝ} (hρ : 0 < ρ) (M : ℝ) :
    ∃ δ > 0, ∀ x ∈ P.polyhedron ∩ P.strictOmegaInt x₀,
      (∃ l ∈ P.Gint x₀, |P.ineq l x| < δ) → M ≤ P.meritReal x₀ ρ ν x := by
  let K : Set (EuclideanSpace ℝ (Fin n)) := P.polyhedron ∩ P.omegaInt x₀
  obtain ⟨Bf, hBf⟩ := (hComp.2.image hObj).bddBelow
  have hMg_ex : ∀ l : Fin m, ∃ Mg : ℝ, 1 ≤ Mg ∧ ∀ x ∈ K, -P.ineq l x ≤ Mg := by
    intro l
    obtain ⟨M0, hM0⟩ := (hComp.2.image (hIneq l).neg).bddAbove
    refine ⟨max M0 1, le_max_right _ _, fun x hx ↦ ?_⟩
    exact (hM0 (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
  choose Mg hMg_ge hMg_le using hMg_ex
  let Mlog : ℝ := ∑ l ∈ P.Gint x₀, Real.log (Mg l)
  have hlog_nonneg : ∀ l, 0 ≤ Real.log (Mg l) := fun l ↦ Real.log_nonneg (hMg_ge l)
  refine ⟨Real.exp ((Bf - ρ * Mlog - M) / ρ), Real.exp_pos _, ?_⟩
  rintro x ⟨hxP, hxI⟩ ⟨l₀, hl₀, hlt⟩
  have hxK : x ∈ K := ⟨hxP, P.strictOmegaInt_subset_omegaInt x₀ hxI⟩
  have hpos_l₀ : 0 < -P.ineq l₀ x := neg_pos.2 (hxI l₀ hl₀)
  have hlt_neg : -P.ineq l₀ x < Real.exp ((Bf - ρ * Mlog - M) / ρ) := by
    rwa [← abs_of_pos hpos_l₀, abs_neg]
  have hlog_l₀ : Real.log (-P.ineq l₀ x) ≤ (Bf - ρ * Mlog - M) / ρ :=
    (Real.log_le_iff_le_exp hpos_l₀).2 hlt_neg.le
  have hlog_erase : ∑ l ∈ (P.Gint x₀).erase l₀, Real.log (-P.ineq l x) ≤ Mlog := by
    have h1 : ∑ l ∈ (P.Gint x₀).erase l₀, Real.log (-P.ineq l x) ≤
        ∑ l ∈ (P.Gint x₀).erase l₀, Real.log (Mg l) :=
      Finset.sum_le_sum fun l hl ↦
        Real.log_le_log (neg_pos.2 (hxI l (Finset.mem_of_mem_erase hl))) (hMg_le l x hxK)
    exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun l _ _ ↦ hlog_nonneg l)
  have hlog_sum : ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l x) ≤
      (Bf - ρ * Mlog - M) / ρ + Mlog := by
    rw [← Finset.add_sum_erase (P.Gint x₀) (fun l ↦ Real.log (-P.ineq l x)) hl₀]
    exact add_le_add hlog_l₀ hlog_erase
  have hBf_x : Bf ≤ P.obj x := hBf (Set.mem_image_of_mem _ hxK)
  have hinv_nonneg : 0 ≤ 1 / ρ ^ (ν - 1) :=
    div_nonneg zero_le_one (Real.rpow_nonneg hρ.le _)
  have hext1 : 0 ≤ (1 / ρ ^ (ν - 1)) * ∑ l ∈ P.Gext x₀, (max (P.ineq l x) 0) ^ ν :=
    mul_nonneg hinv_nonneg (Finset.sum_nonneg fun l _ ↦ Real.rpow_nonneg (le_max_right _ _) _)
  have hext2 : 0 ≤ (1 / ρ ^ (ν - 1)) * ∑ j : Fin p, |P.eqCon j x| ^ ν :=
    mul_nonneg hinv_nonneg (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hmul : ρ * ∑ l ∈ P.Gint x₀, Real.log (-P.ineq l x) ≤ Bf - M := by
    have := mul_le_mul_of_nonneg_left hlog_sum hρ.le
    rw [mul_add, mul_div_cancel₀ _ hρ.ne'] at this
    linarith
  unfold meritReal
  linarith

/-- Barrier blow-up for `meritReal`: under continuity and `IsCompactAssumption`, if a sequence
`u k ∈ P.polyhedron ∩ P.strictOmegaInt x₀` satisfies `∃ l ∈ P.Gint x₀, |P.ineq l (u k)| ≤ δ k`
with `δ k → 0`, then `P.meritReal x₀ ρ ν (u k) → +∞`. -/
theorem tendsto_meritReal_atTop_of_tendsto_zero_min_abs (P : ProblemP n m p q)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hObj : Continuous P.obj)
    (hIneq : ∀ l, Continuous (P.ineq l)) (hComp : P.IsCompactAssumption x₀) {ρ ν : ℝ}
    (hρ : 0 < ρ) {u : ℕ → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ k, u k ∈ P.polyhedron ∩ P.strictOmegaInt x₀) {δ : ℕ → ℝ}
    (hδ_bound : ∀ k, ∃ l ∈ P.Gint x₀, |P.ineq l (u k)| ≤ δ k)
    (hδ_tend : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ P.meritReal x₀ ρ ν (u k)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨ε, hε_pos, hge⟩ := P.exists_delta_meritReal_ge x₀ hObj hIneq hComp hρ M
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hδ_tend) ε hε_pos
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨l₀, hl₀, hle⟩ := hδ_bound k
  have hδ_lt : δ k < ε := by
    have hd := hN k hk
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self (δ k)).trans_lt hd
  exact hge (u k) (hu k) ⟨l₀, hl₀, hle.trans_lt hδ_lt⟩

/-- Barrier blow-up for `meritFunction`: under continuity and `IsCompactAssumption`, if a sequence
`u k` satisfies `∃ l ∈ P.Gint x₀, |P.ineq l (u k)| ≤ δ k` with `δ k → 0`, then
`P.meritFunction x₀ ρ ν (u k)` eventually exceeds every real constant `M`. -/
theorem tendsto_meritFunction_top_of_tendsto_zero_min_abs (P : ProblemP n m p q)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hObj : Continuous P.obj)
    (hIneq : ∀ l, Continuous (P.ineq l)) (hComp : P.IsCompactAssumption x₀) {ρ ν : ℝ}
    (hρ : 0 < ρ) {u : ℕ → EuclideanSpace ℝ (Fin n)} {δ : ℕ → ℝ}
    (hδ_bound : ∀ k, ∃ l ∈ P.Gint x₀, |P.ineq l (u k)| ≤ δ k)
    (hδ_tend : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    ∀ M : ℝ, ∀ᶠ k in Filter.atTop, (M : EReal) ≤ P.meritFunction x₀ ρ ν (u k) := by
  intro M
  obtain ⟨ε, hε_pos, hge⟩ := P.exists_delta_meritReal_ge x₀ hObj hIneq hComp hρ M
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hδ_tend) ε hε_pos
  refine Filter.eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
  by_cases hdom : u k ∈ P.polyhedron ∧ u k ∈ P.strictOmegaInt x₀
  · rw [P.meritFunction_of_mem x₀ ρ ν hdom.1 hdom.2, EReal.coe_le_coe_iff]
    obtain ⟨l₀, hl₀, hle⟩ := hδ_bound k
    have hδ_lt : δ k < ε := by
      have hd := hN k hk
      rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self (δ k)).trans_lt hd
    exact hge (u k) hdom ⟨l₀, hl₀, hle.trans_lt hδ_lt⟩
  · rw [P.meritFunction_eq_top_of_not_mem x₀ ρ ν hdom]
    exact le_top

end Compactness

end ProblemP

end Papers.arxiv_2407_21634
