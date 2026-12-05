module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Suresh Bolusani, Gioni Mexi, Mathieu Besançon, and Mark Turner,
"A Multi-Reference Relaxation Enforced Neighborhood Search Heuristic in SCIP",
arXiv:2408.00718 (2024-08-01), https://arxiv.org/abs/2408.00718.
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by or affiliation with
the original authors is implied. See README.md. -/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import TauCeti.Analysis.Convex.Polyhedron.Pi.Basic

/-!
# General Mixed-Integer Linear Programs and LP Relaxations

Formalization of the general mixed-integer linear programming (MILP) formulation and its linear
programming (LP) relaxation from Suresh Bolusani, Gioni Mexi, Mathieu Besançon, and Mark Turner,
*A Multi-Reference Relaxation Enforced Neighborhood Search Heuristic in SCIP*
(`arXiv:2408.00718`, 2024-08-01, Section 1), together with polyhedral convexity/closedness
properties, bound restrictions for sub-MILP neighborhoods, pure-binary specialization, and strong
LP duality attainment of LP relaxation optima.

## Main declarations

- **MILP instances and bound restrictions**: `MILPInstance`, `MILPInstance.IsPureBinary`,
  `MILPInstance.HasUnitSpanIntBounds`, `MILPInstance.IsPureBinary.hasUnitSpanIntBounds`,
  `MILPInstance.restrictBounds`.
- **LP relaxation**: `MILPInstance.IsLPFeasible`, `MILPInstance.lpFeasibleSet`,
  `MILPInstance.mem_lpFeasibleSet_iff`, `MILPInstance.convex_lpFeasibleSet`,
  `MILPInstance.isClosed_lpFeasibleSet`, `MILPInstance.isConvexPolyhedron_lpFeasibleSet`,
  `MILPInstance.lpFeasibleSet_restrictBounds_eq`,
  `MILPInstance.lpFeasibleSet_restrictBounds_subset`.
- **MILP feasibility and mixed-integer hulls**: `MILPInstance.IsFeasible`,
  `MILPInstance.feasibleSet`, `MILPInstance.mem_feasibleSet_iff`,
  `MILPInstance.feasibleSet_subset_lpFeasibleSet`, `MILPInstance.IsFeasible.isLPFeasible`,
  `MILPInstance.convexHull_feasibleSet_eq_mixedIntegerHull`,
  `MILPInstance.feasibleSet_restrictBounds_eq`, `MILPInstance.feasibleSet_restrictBounds_subset`,
  `MILPInstance.isPureBinary_lpFeasibleSet_eq`, `MILPInstance.isPureBinary_feasibleSet_eq`.
- **Objective and optimality**: `MILPInstance.obj`, `MILPInstance.IsLPOptimal`,
  `MILPInstance.IsOptimal`, `MILPInstance.lp_obj_le_milp_obj`,
  `MILPInstance.isOptimal_of_isLPOptimal_of_mem_mixedIntPoints`.
- **Strong LP duality attainment**: `MILPInstance.shiftedIneqMatrix`,
  `MILPInstance.shiftedIneqRhs`, `MILPInstance.isLPFeasible_iff_isIneqPrimalFeasible`,
  `MILPInstance.exists_isIneqDualFeasible_shiftedIneqMatrix`,
  `MILPInstance.exists_isLPOptimal_of_lpFeasibleSet_nonempty`,
  `MILPInstance.exists_isLPOptimal_of_feasibleSet_nonempty`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2408.00718`, 2024-08-01):
- `\label{sec:intro}`: general MILP problem formulation and LP relaxation.
- `\label{eq:milp}`: `MILPInstance`, `MILPInstance.IsFeasible`, `MILPInstance.feasibleSet`,
  `MILPInstance.obj`, `MILPInstance.IsOptimal`.
- `\label{eq:lpr}`: `MILPInstance.IsLPFeasible`, `MILPInstance.lpFeasibleSet`,
  `MILPInstance.IsLPOptimal`, `MILPInstance.lp_obj_le_milp_obj`,
  `MILPInstance.exists_isLPOptimal_of_lpFeasibleSet_nonempty`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2408_00718

/-! ### General MILP instances and bound restrictions -/

/-- A general mixed-integer linear program (MILP) in inequality form:
minimize $c^\top x$ subject to $A x \ge b$, $l \le x \le u$, and integrality of variables
indexed by `intVars`. -/
@[ext]
structure MILPInstance (m n : Type*) where
  /-- Constraint coefficient matrix $A$. -/
  A : Matrix m n ℝ
  /-- Constraint right-hand side vector $b$ for $A x \ge b$. -/
  b : m → ℝ
  /-- Linear objective cost vector $c$ for minimizing $c^\top x$. -/
  c : n → ℝ
  /-- Coordinatewise variable lower bounds $l$. -/
  l : n → ℝ
  /-- Coordinatewise variable upper bounds $u$. -/
  u : n → ℝ
  /-- Subset of coordinates constrained to take integer values. -/
  intVars : Finset n

namespace MILPInstance

/-- An MILP instance is pure binary if every variable is constrained to be integral with bounds
`0 ≤ x ≤ 1`. -/
def IsPureBinary {m n : Type*} (P : MILPInstance m n) [Fintype n] : Prop :=
  P.intVars = Finset.univ ∧ P.l = 0 ∧ P.u = 1

/-- Definitional equality for `MILPInstance.IsPureBinary`. -/
lemma isPureBinary_def {m n : Type*} (P : MILPInstance m n) [Fintype n] :
    P.IsPureBinary = (P.intVars = Finset.univ ∧ P.l = 0 ∧ P.u = 1) :=
  rfl

/-- Characterization of `MILPInstance.IsPureBinary`. -/
@[simp, grind =]
lemma isPureBinary_iff {m n : Type*} {P : MILPInstance m n} [Fintype n] :
    P.IsPureBinary ↔ P.intVars = Finset.univ ∧ P.l = 0 ∧ P.u = 1 :=
  Iff.rfl

/-- All variables of a pure-binary MILP lie in `intVars`. -/
theorem IsPureBinary.intVars_eq {m n : Type*} {P : MILPInstance m n} [Fintype n]
    (h : P.IsPureBinary) : P.intVars = Finset.univ :=
  h.1

/-- Lower bounds of a pure-binary MILP are identically `0`. -/
theorem IsPureBinary.l_eq {m n : Type*} {P : MILPInstance m n} [Fintype n]
    (h : P.IsPureBinary) : P.l = 0 :=
  h.2.1

/-- Upper bounds of a pure-binary MILP are identically `1`. -/
theorem IsPureBinary.u_eq {m n : Type*} {P : MILPInstance m n} [Fintype n]
    (h : P.IsPureBinary) : P.u = 1 :=
  h.2.2

/-- An MILP instance has unit-span integer bounds if `P.u j - P.l j ≤ 1` for every
`j ∈ P.intVars`. -/
def HasUnitSpanIntBounds {m n : Type*} (P : MILPInstance m n) : Prop :=
  ∀ j ∈ P.intVars, P.u j - P.l j ≤ 1

/-- Definitional equality for `MILPInstance.HasUnitSpanIntBounds`. -/
lemma hasUnitSpanIntBounds_def {m n : Type*} (P : MILPInstance m n) :
    P.HasUnitSpanIntBounds = (∀ j ∈ P.intVars, P.u j - P.l j ≤ 1) :=
  rfl

/-- Characterization of `MILPInstance.HasUnitSpanIntBounds`. -/
@[simp, grind =]
lemma hasUnitSpanIntBounds_iff {m n : Type*} {P : MILPInstance m n} :
    P.HasUnitSpanIntBounds ↔ ∀ j ∈ P.intVars, P.u j - P.l j ≤ 1 :=
  Iff.rfl

/-- Every pure-binary MILP has unit-span integer bounds. -/
theorem IsPureBinary.hasUnitSpanIntBounds {m n : Type*} {P : MILPInstance m n} [Fintype n]
    (h : P.IsPureBinary) : P.HasUnitSpanIntBounds := by
  intro j _
  rw [h.l_eq, h.u_eq]
  simp

/-- Restrict variable bounds of `P` to `[max (P.l j) (l' j), min (P.u j) (u' j)]` while keeping
`A`, `b`, `c`, and `intVars` unchanged. -/
def restrictBounds {m n : Type*} (P : MILPInstance m n) (l' u' : n → ℝ) : MILPInstance m n where
  A := P.A
  b := P.b
  c := P.c
  l := fun j ↦ max (P.l j) (l' j)
  u := fun j ↦ min (P.u j) (u' j)
  intVars := P.intVars

/-- Definitional equality for `MILPInstance.restrictBounds`. -/
lemma restrictBounds_def {m n : Type*} (P : MILPInstance m n) (l' u' : n → ℝ) :
    P.restrictBounds l' u' =
      { A := P.A
        b := P.b
        c := P.c
        l := fun j ↦ max (P.l j) (l' j)
        u := fun j ↦ min (P.u j) (u' j)
        intVars := P.intVars } :=
  rfl

/-- Constraint matrix of `P.restrictBounds l' u'`. -/
@[simp, grind =]
lemma restrictBounds_A {m n : Type*} (P : MILPInstance m n) (l' u' : n → ℝ) :
    (P.restrictBounds l' u').A = P.A :=
  rfl

/-- Right-hand side of `P.restrictBounds l' u'`. -/
@[simp, grind =]
lemma restrictBounds_b {m n : Type*} (P : MILPInstance m n) (l' u' : n → ℝ) :
    (P.restrictBounds l' u').b = P.b :=
  rfl

/-- Objective vector of `P.restrictBounds l' u'`. -/
@[simp, grind =]
lemma restrictBounds_c {m n : Type*} (P : MILPInstance m n) (l' u' : n → ℝ) :
    (P.restrictBounds l' u').c = P.c :=
  rfl

/-- Lower bound vector of `P.restrictBounds l' u'`. -/
@[simp, grind =]
lemma restrictBounds_l {m n : Type*} (P : MILPInstance m n) (l' u' : n → ℝ) :
    (P.restrictBounds l' u').l = fun j ↦ max (P.l j) (l' j) :=
  rfl

/-- Upper bound vector of `P.restrictBounds l' u'`. -/
@[simp, grind =]
lemma restrictBounds_u {m n : Type*} (P : MILPInstance m n) (l' u' : n → ℝ) :
    (P.restrictBounds l' u').u = fun j ↦ min (P.u j) (u' j) :=
  rfl

/-- Integer variable set of `P.restrictBounds l' u'`. -/
@[simp, grind =]
lemma restrictBounds_intVars {m n : Type*} (P : MILPInstance m n) (l' u' : n → ℝ) :
    (P.restrictBounds l' u').intVars = P.intVars :=
  rfl

/-- Restricting bounds preserves `HasUnitSpanIntBounds`. -/
theorem HasUnitSpanIntBounds.restrictBounds {m n : Type*} {P : MILPInstance m n}
    (h : P.HasUnitSpanIntBounds) (l' u' : n → ℝ) :
    (P.restrictBounds l' u').HasUnitSpanIntBounds := by
  intro j hj
  simp only [restrictBounds_intVars] at hj
  simp only [restrictBounds_u, restrictBounds_l]
  exact le_trans (sub_le_sub (min_le_left _ _) (le_max_left _ _)) (h j hj)

/-! ### LP relaxation feasibility and polyhedral properties -/

/-- LP relaxation feasibility for `P`: `P.b ≤ P.A *ᵥ x` and `P.l ≤ x ≤ P.u`. -/
def IsLPFeasible {m n : Type*} (P : MILPInstance m n) [Fintype n] (x : n → ℝ) : Prop :=
  P.b ≤ P.A *ᵥ x ∧ P.l ≤ x ∧ x ≤ P.u

/-- Definitional equality for `MILPInstance.IsLPFeasible`. -/
lemma isLPFeasible_def {m n : Type*} (P : MILPInstance m n) [Fintype n] (x : n → ℝ) :
    P.IsLPFeasible x = (P.b ≤ P.A *ᵥ x ∧ P.l ≤ x ∧ x ≤ P.u) :=
  rfl

/-- Characterization of `MILPInstance.IsLPFeasible`. -/
@[simp, grind =]
lemma isLPFeasible_iff {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ} :
    P.IsLPFeasible x ↔ P.b ≤ P.A *ᵥ x ∧ P.l ≤ x ∧ x ≤ P.u :=
  Iff.rfl

/-- An LP-feasible point satisfies `P.b ≤ P.A *ᵥ x`. -/
theorem IsLPFeasible.b_le_mulVec {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ}
    (hx : P.IsLPFeasible x) : P.b ≤ P.A *ᵥ x :=
  hx.1

/-- An LP-feasible point satisfies the lower bounds `P.l ≤ x`. -/
theorem IsLPFeasible.lower_le {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ}
    (hx : P.IsLPFeasible x) : P.l ≤ x :=
  hx.2.1

/-- An LP-feasible point satisfies the upper bounds `x ≤ P.u`. -/
theorem IsLPFeasible.le_upper {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ}
    (hx : P.IsLPFeasible x) : x ≤ P.u :=
  hx.2.2

/-- The LP relaxation feasible set `{x | P.b ≤ P.A *ᵥ x ∧ P.l ≤ x ∧ x ≤ P.u}` represented as the
intersection of `(-P.A).halfspacePolyhedron (-P.b)` and the box `Set.Icc P.l P.u`. -/
def lpFeasibleSet {m n : Type*} (P : MILPInstance m n) [Fintype n] : Set (n → ℝ) :=
  (-P.A).halfspacePolyhedron (-P.b) ∩ Set.Icc P.l P.u

/-- Definitional equality for `MILPInstance.lpFeasibleSet`. -/
lemma lpFeasibleSet_def {m n : Type*} (P : MILPInstance m n) [Fintype n] :
    P.lpFeasibleSet = (-P.A).halfspacePolyhedron (-P.b) ∩ Set.Icc P.l P.u :=
  rfl

/-- Membership in `P.lpFeasibleSet` coincides with `P.IsLPFeasible`. -/
@[simp, grind =]
lemma mem_lpFeasibleSet_iff {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ} :
    x ∈ P.lpFeasibleSet ↔ P.IsLPFeasible x := by
  rw [lpFeasibleSet_def, Set.mem_inter_iff, Matrix.mem_halfspacePolyhedron_iff,
    Matrix.neg_mulVec, neg_le_neg_iff, Set.mem_Icc, isLPFeasible_iff]

/-- The LP relaxation feasible set `P.lpFeasibleSet` is convex. -/
theorem convex_lpFeasibleSet {m n : Type*} (P : MILPInstance m n) [Fintype n] :
    Convex ℝ P.lpFeasibleSet :=
  ((-P.A).convex_halfspacePolyhedron (-P.b)).inter (convex_Icc P.l P.u)

/-- The LP relaxation feasible set `P.lpFeasibleSet` is closed in `n → ℝ`. -/
theorem isClosed_lpFeasibleSet {m n : Type*} (P : MILPInstance m n) [Fintype n] :
    IsClosed P.lpFeasibleSet :=
  ((-P.A).isClosed_halfspacePolyhedron (-P.b)).inter isClosed_Icc

/-- For finite constraint and variable index types, `P.lpFeasibleSet` is a convex polyhedron. -/
theorem isConvexPolyhedron_lpFeasibleSet {m n : Type*} [Finite m] [Fintype n]
    (P : MILPInstance m n) : TauCeti.IsConvexPolyhedron P.lpFeasibleSet := by
  let ℓ (i : m) : (n → ℝ) →L[ℝ] ℝ := ∑ j : n, (-P.A i j) • ContinuousLinearMap.proj j
  let g (i : m) : (n → ℝ) →ᴬ[ℝ] ℝ :=
    (ℓ i).toContinuousAffineMap - ContinuousAffineMap.const ℝ (n → ℝ) (-P.b i)
  have hHalf : (-P.A).halfspacePolyhedron (-P.b) = {x : n → ℝ | ∀ i : m, g i x ≤ 0} := by
    ext x
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    refine forall_congr' fun i ↦ ?_
    simp [g, ℓ, Matrix.mulVec, dotProduct]
  have hBox : Set.Icc P.l P.u = Set.pi Set.univ fun j ↦ Set.Icc (P.l j) (P.u j) := by
    ext x
    simp [Set.mem_Icc, Pi.le_def]
  rw [lpFeasibleSet_def, hHalf, hBox]
  exact (TauCeti.isConvexPolyhedron_setOf_forall g).inter
    (TauCeti.isConvexPolyhedron_pi_Icc P.l P.u)

/-- Restricting the variable bounds of `P` to `[l', u']` intersects `P.lpFeasibleSet` with
`Set.Icc l' u'`. -/
theorem lpFeasibleSet_restrictBounds_eq {m n : Type*} (P : MILPInstance m n) [Fintype n]
    (l' u' : n → ℝ) :
    (P.restrictBounds l' u').lpFeasibleSet = P.lpFeasibleSet ∩ Set.Icc l' u' := by
  ext x
  simp only [mem_lpFeasibleSet_iff, isLPFeasible_iff, restrictBounds_A, restrictBounds_b,
    restrictBounds_l, restrictBounds_u, Set.mem_inter_iff, Set.mem_Icc, Pi.le_def,
    max_le_iff, le_min_iff]
  constructor
  · rintro ⟨hA, hL, hU⟩
    exact ⟨⟨hA, fun j ↦ (hL j).1, fun j ↦ (hU j).1⟩, fun j ↦ (hL j).2, fun j ↦ (hU j).2⟩
  · rintro ⟨⟨hA, hL, hU⟩, hL', hU'⟩
    exact ⟨hA, fun j ↦ ⟨hL j, hL' j⟩, fun j ↦ ⟨hU j, hU' j⟩⟩

/-- Restricting variable bounds shrinks `lpFeasibleSet`. -/
theorem lpFeasibleSet_restrictBounds_subset {m n : Type*} (P : MILPInstance m n) [Fintype n]
    (l' u' : n → ℝ) :
    (P.restrictBounds l' u').lpFeasibleSet ⊆ P.lpFeasibleSet := by
  rw [lpFeasibleSet_restrictBounds_eq]
  exact Set.inter_subset_left

/-! ### MILP feasibility, mixed-integer hulls, and pure-binary specialization -/

/-- MILP feasibility for `P`: `x` is LP-feasible and integral on every coordinate in
`P.intVars`. -/
def IsFeasible {m n : Type*} (P : MILPInstance m n) [Fintype n] (x : n → ℝ) : Prop :=
  P.IsLPFeasible x ∧ x ∈ mixedIntPoints (P.intVars : Set n)

/-- Definitional equality for `MILPInstance.IsFeasible`. -/
lemma isFeasible_def {m n : Type*} (P : MILPInstance m n) [Fintype n] (x : n → ℝ) :
    P.IsFeasible x = (P.IsLPFeasible x ∧ x ∈ mixedIntPoints (P.intVars : Set n)) :=
  rfl

/-- Characterization of `MILPInstance.IsFeasible`. -/
@[simp, grind =]
lemma isFeasible_iff {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ} :
    P.IsFeasible x ↔ P.IsLPFeasible x ∧ x ∈ mixedIntPoints (P.intVars : Set n) :=
  Iff.rfl

/-- Every MILP-feasible vector is LP-feasible. -/
theorem IsFeasible.isLPFeasible {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ}
    (hx : P.IsFeasible x) : P.IsLPFeasible x :=
  hx.1

/-- Every MILP-feasible vector belongs to `mixedIntPoints (P.intVars : Set n)`. -/
theorem IsFeasible.mem_mixedIntPoints {m n : Type*} {P : MILPInstance m n} [Fintype n]
    {x : n → ℝ} (hx : P.IsFeasible x) : x ∈ mixedIntPoints (P.intVars : Set n) :=
  hx.2

/-- The MILP feasible set `P.lpFeasibleSet ∩ mixedIntPoints (P.intVars : Set n)`. -/
def feasibleSet {m n : Type*} (P : MILPInstance m n) [Fintype n] : Set (n → ℝ) :=
  P.lpFeasibleSet ∩ mixedIntPoints (P.intVars : Set n)

/-- Definitional equality for `MILPInstance.feasibleSet`. -/
lemma feasibleSet_def {m n : Type*} (P : MILPInstance m n) [Fintype n] :
    P.feasibleSet = P.lpFeasibleSet ∩ mixedIntPoints (P.intVars : Set n) :=
  rfl

/-- Membership in `P.feasibleSet` coincides with `P.IsFeasible`. -/
@[simp, grind =]
lemma mem_feasibleSet_iff {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := by
  rw [feasibleSet_def, Set.mem_inter_iff, mem_lpFeasibleSet_iff, isFeasible_iff]

/-- The MILP feasible set is contained in the LP relaxation feasible set. -/
theorem feasibleSet_subset_lpFeasibleSet {m n : Type*} (P : MILPInstance m n) [Fintype n] :
    P.feasibleSet ⊆ P.lpFeasibleSet :=
  Set.inter_subset_left

/-- The convex hull of `P.feasibleSet` equals
`mixedIntegerHull (P.intVars : Set n) P.lpFeasibleSet`. -/
theorem convexHull_feasibleSet_eq_mixedIntegerHull {m n : Type*} (P : MILPInstance m n)
    [Fintype n] :
    convexHull ℝ P.feasibleSet = mixedIntegerHull (P.intVars : Set n) P.lpFeasibleSet := by
  rw [feasibleSet_def, mixedIntegerHull_def]

/-- Restricting the variable bounds of `P` to `[l', u']` intersects `P.feasibleSet` with
`Set.Icc l' u'`. -/
theorem feasibleSet_restrictBounds_eq {m n : Type*} (P : MILPInstance m n) [Fintype n]
    (l' u' : n → ℝ) :
    (P.restrictBounds l' u').feasibleSet = P.feasibleSet ∩ Set.Icc l' u' := by
  rw [feasibleSet_def, feasibleSet_def, restrictBounds_intVars, lpFeasibleSet_restrictBounds_eq]
  exact Set.inter_right_comm _ _ _

/-- Restricting variable bounds shrinks `feasibleSet`. -/
theorem feasibleSet_restrictBounds_subset {m n : Type*} (P : MILPInstance m n) [Fintype n]
    (l' u' : n → ℝ) :
    (P.restrictBounds l' u').feasibleSet ⊆ P.feasibleSet := by
  rw [feasibleSet_restrictBounds_eq]
  exact Set.inter_subset_left

/-- For a pure-binary MILP, `P.lpFeasibleSet` is the intersection of
`(-P.A).halfspacePolyhedron (-P.b)` with `{x | Optimization.IsUnitIntervalVec x}`. -/
theorem isPureBinary_lpFeasibleSet_eq {m n : Type*} {P : MILPInstance m n} [Fintype n]
    (hbin : P.IsPureBinary) :
    P.lpFeasibleSet =
      (-P.A).halfspacePolyhedron (-P.b) ∩ {x | Optimization.IsUnitIntervalVec x} := by
  ext x
  simp only [lpFeasibleSet_def, hbin.l_eq, hbin.u_eq, Set.mem_inter_iff, Set.mem_Icc,
    Set.mem_ofPred_eq, Optimization.isUnitIntervalVec_iff, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  exact and_congr_right' ⟨fun ⟨h0, h1⟩ j ↦ ⟨h0 j, h1 j⟩,
    fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩⟩

/-- For a pure-binary MILP, `P.feasibleSet` is the intersection of
`(-P.A).halfspacePolyhedron (-P.b)` with `{x | Optimization.IsBinaryVec x}`. -/
theorem isPureBinary_feasibleSet_eq {m n : Type*} {P : MILPInstance m n} [Fintype n]
    (hbin : P.IsPureBinary) :
    P.feasibleSet =
      (-P.A).halfspacePolyhedron (-P.b) ∩ {x | Optimization.IsBinaryVec x} := by
  ext x
  rw [feasibleSet_def, isPureBinary_lpFeasibleSet_eq hbin, hbin.intVars_eq]
  simp only [Finset.coe_univ, mixedIntPoints_univ, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Optimization.isBinaryVec_iff, Optimization.isUnitIntervalVec_iff, mem_intPoints_iff]
  constructor
  · rintro ⟨⟨hA, hBox⟩, hInt⟩
    refine ⟨hA, fun j ↦ ?_⟩
    obtain ⟨z, hz⟩ := hInt j
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast (hz.symm ▸ (hBox j).1)
    have hz1 : z ≤ 1 := by exact_mod_cast (hz.symm ▸ (hBox j).2)
    have hz01 : z = 0 ∨ z = 1 := by omega
    rcases hz01 with rfl | rfl
    · exact Or.inl (by simpa using hz.symm)
    · exact Or.inr (by simpa using hz.symm)
  · rintro ⟨hA, hBin⟩
    refine ⟨⟨hA, fun j ↦ (hBin j).mem_Icc⟩, fun j ↦ ?_⟩
    rcases hBin j with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [h1]⟩

/-! ### Objective function and optimality -/

/-- Linear objective functional `P.c ⬝ᵥ x` of an MILP instance `P`. -/
def obj {m n : Type*} (P : MILPInstance m n) [Fintype n] (x : n → ℝ) : ℝ :=
  P.c ⬝ᵥ x

/-- Definitional equality for `MILPInstance.obj`. -/
lemma obj_def {m n : Type*} (P : MILPInstance m n) [Fintype n] (x : n → ℝ) :
    P.obj x = P.c ⬝ᵥ x :=
  rfl

/-- Evaluation of `MILPInstance.obj`. -/
@[simp, grind =]
lemma obj_apply {m n : Type*} (P : MILPInstance m n) [Fintype n] (x : n → ℝ) :
    P.obj x = P.c ⬝ᵥ x :=
  rfl

/-- LP relaxation optimality: `x` is LP-feasible and minimizes `P.obj` over `P.lpFeasibleSet`. -/
def IsLPOptimal {m n : Type*} (P : MILPInstance m n) [Fintype n] (x : n → ℝ) : Prop :=
  P.IsLPFeasible x ∧ IsMinOn P.obj P.lpFeasibleSet x

/-- Definitional equality for `MILPInstance.IsLPOptimal`. -/
lemma isLPOptimal_def {m n : Type*} (P : MILPInstance m n) [Fintype n] (x : n → ℝ) :
    P.IsLPOptimal x = (P.IsLPFeasible x ∧ IsMinOn P.obj P.lpFeasibleSet x) :=
  rfl

/-- Characterization of `MILPInstance.IsLPOptimal`. -/
@[simp, grind =]
lemma isLPOptimal_iff {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ} :
    P.IsLPOptimal x ↔ P.IsLPFeasible x ∧ IsMinOn P.obj P.lpFeasibleSet x :=
  Iff.rfl

/-- An LP-optimal solution is LP-feasible. -/
theorem IsLPOptimal.isLPFeasible {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ}
    (hx : P.IsLPOptimal x) : P.IsLPFeasible x :=
  hx.1

/-- An LP-optimal solution minimizes `P.obj` on `P.lpFeasibleSet`. -/
theorem IsLPOptimal.isMinOn {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ}
    (hx : P.IsLPOptimal x) : IsMinOn P.obj P.lpFeasibleSet x :=
  hx.2

/-- An LP-optimal solution has objective at most that of any LP-feasible point. -/
theorem IsLPOptimal.obj_le {m n : Type*} {P : MILPInstance m n} [Fintype n] {x y : n → ℝ}
    (hx : P.IsLPOptimal x) (hy : P.IsLPFeasible y) : P.obj x ≤ P.obj y :=
  hx.2 (mem_lpFeasibleSet_iff.mpr hy)

/-- MILP optimality: `x` is MILP-feasible and minimizes `P.obj` over `P.feasibleSet`. -/
def IsOptimal {m n : Type*} (P : MILPInstance m n) [Fintype n] (x : n → ℝ) : Prop :=
  P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x

/-- Definitional equality for `MILPInstance.IsOptimal`. -/
lemma isOptimal_def {m n : Type*} (P : MILPInstance m n) [Fintype n] (x : n → ℝ) :
    P.IsOptimal x = (P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x) :=
  rfl

/-- Characterization of `MILPInstance.IsOptimal`. -/
@[simp, grind =]
lemma isOptimal_iff {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ} :
    P.IsOptimal x ↔ P.IsFeasible x ∧ IsMinOn P.obj P.feasibleSet x :=
  Iff.rfl

/-- An MILP-optimal solution is MILP-feasible. -/
theorem IsOptimal.isFeasible {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ}
    (hx : P.IsOptimal x) : P.IsFeasible x :=
  hx.1

/-- An MILP-optimal solution is LP-feasible. -/
theorem IsOptimal.isLPFeasible {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ}
    (hx : P.IsOptimal x) : P.IsLPFeasible x :=
  hx.1.isLPFeasible

/-- An MILP-optimal solution minimizes `P.obj` on `P.feasibleSet`. -/
theorem IsOptimal.isMinOn {m n : Type*} {P : MILPInstance m n} [Fintype n] {x : n → ℝ}
    (hx : P.IsOptimal x) : IsMinOn P.obj P.feasibleSet x :=
  hx.2

/-- An MILP-optimal solution has objective at most that of any MILP-feasible point. -/
theorem IsOptimal.obj_le {m n : Type*} {P : MILPInstance m n} [Fintype n] {x y : n → ℝ}
    (hx : P.IsOptimal x) (hy : P.IsFeasible y) : P.obj x ≤ P.obj y :=
  hx.2 (mem_feasibleSet_iff.mpr hy)

/-- LP relaxation lower bound: the objective of any LP-optimal solution is at most the objective of
any MILP-feasible point. -/
theorem lp_obj_le_milp_obj {m n : Type*} {P : MILPInstance m n} [Fintype n] {xLP xIP : n → ℝ}
    (hLP : P.IsLPOptimal xLP) (hIP : P.IsFeasible xIP) : P.obj xLP ≤ P.obj xIP :=
  hLP.obj_le hIP.isLPFeasible

/-- An LP-optimal solution that satisfies the MILP integrality constraints is optimal for the MILP.
-/
theorem isOptimal_of_isLPOptimal_of_mem_mixedIntPoints {m n : Type*} {P : MILPInstance m n}
    [Fintype n] {x : n → ℝ} (hLP : P.IsLPOptimal x)
    (hxInt : x ∈ mixedIntPoints (P.intVars : Set n)) : P.IsOptimal x :=
  ⟨⟨hLP.isLPFeasible, hxInt⟩, fun _ hy ↦ hLP.obj_le (mem_feasibleSet_iff.mp hy).isLPFeasible⟩

/-! ### Strong LP duality bridge and attainment of LP relaxation optima -/

/-- Constraint matrix for the shifted inequality-form LP `y = x - P.l ≥ 0`:
rows `Sum.inl i` encode `P.A *ᵥ y`, and rows `Sum.inr j'` encode `-y j'`. -/
def shiftedIneqMatrix {m n : Type*} (P : MILPInstance m n) [DecidableEq n] :
    Matrix (m ⊕ n) n ℝ :=
  Matrix.of fun r j ↦ match r with
    | .inl i => P.A i j
    | .inr j' => if j' = j then -1 else 0

/-- Definitional equality for `MILPInstance.shiftedIneqMatrix`. -/
lemma shiftedIneqMatrix_def {m n : Type*} (P : MILPInstance m n) [DecidableEq n] :
    P.shiftedIneqMatrix = Matrix.of fun r j ↦ match r with
      | .inl i => P.A i j
      | .inr j' => if j' = j then -1 else 0 :=
  rfl

/-- Evaluation of `MILPInstance.shiftedIneqMatrix` on a constraint row `Sum.inl i`. -/
@[simp, grind =]
lemma shiftedIneqMatrix_inl_apply {m n : Type*} (P : MILPInstance m n) [DecidableEq n]
    (i : m) (j : n) :
    P.shiftedIneqMatrix (Sum.inl i) j = P.A i j :=
  rfl

/-- Evaluation of `MILPInstance.shiftedIneqMatrix` on an upper-bound row `Sum.inr j'`. -/
@[simp, grind =]
lemma shiftedIneqMatrix_inr_apply {m n : Type*} (P : MILPInstance m n) [DecidableEq n]
    (j' j : n) :
    P.shiftedIneqMatrix (Sum.inr j') j = if j' = j then -1 else 0 :=
  rfl

/-- Right-hand side vector for the shifted inequality-form LP `y = x - P.l ≥ 0`:
`P.b - P.A *ᵥ P.l` on `Sum.inl` and `P.l - P.u` on `Sum.inr`. -/
def shiftedIneqRhs {m n : Type*} (P : MILPInstance m n) [Fintype n] : m ⊕ n → ℝ :=
  Sum.elim (P.b - P.A *ᵥ P.l) (P.l - P.u)

/-- Definitional equality for `MILPInstance.shiftedIneqRhs`. -/
lemma shiftedIneqRhs_def {m n : Type*} (P : MILPInstance m n) [Fintype n] :
    P.shiftedIneqRhs = Sum.elim (P.b - P.A *ᵥ P.l) (P.l - P.u) :=
  rfl

/-- Evaluation of `MILPInstance.shiftedIneqRhs` on a constraint row `Sum.inl i`. -/
@[simp, grind =]
lemma shiftedIneqRhs_inl_apply {m n : Type*} (P : MILPInstance m n) [Fintype n] (i : m) :
    P.shiftedIneqRhs (Sum.inl i) = P.b i - (P.A *ᵥ P.l) i :=
  rfl

/-- Evaluation of `MILPInstance.shiftedIneqRhs` on an upper-bound row `Sum.inr j`. -/
@[simp, grind =]
lemma shiftedIneqRhs_inr_apply {m n : Type*} (P : MILPInstance m n) [Fintype n] (j : n) :
    P.shiftedIneqRhs (Sum.inr j) = P.l j - P.u j :=
  rfl

private lemma shiftedIneqMatrix_mulVec_inl {m n : Type*} (P : MILPInstance m n)
    [Fintype n] [DecidableEq n] (y : n → ℝ) (i : m) :
    (P.shiftedIneqMatrix *ᵥ y) (Sum.inl i) = (P.A *ᵥ y) i := by
  simp [Matrix.mulVec, dotProduct]

private lemma shiftedIneqMatrix_mulVec_inr {m n : Type*} (P : MILPInstance m n)
    [Fintype n] [DecidableEq n] (y : n → ℝ) (j : n) :
    (P.shiftedIneqMatrix *ᵥ y) (Sum.inr j) = -y j := by
  simp [Matrix.mulVec, dotProduct]

/-- LP feasibility of `x` is equivalent to inequality-form primal feasibility of `x - P.l` for
`(P.shiftedIneqMatrix, P.shiftedIneqRhs)`. -/
theorem isLPFeasible_iff_isIneqPrimalFeasible {m n : Type*} {P : MILPInstance m n}
    [Fintype n] [DecidableEq n] (x : n → ℝ) :
    P.IsLPFeasible x ↔
      LinearProgramming.IsIneqPrimalFeasible P.shiftedIneqMatrix P.shiftedIneqRhs (x - P.l) := by
  rw [isLPFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff, Sum.forall]
  simp only [shiftedIneqMatrix_mulVec_inl, shiftedIneqMatrix_mulVec_inr, shiftedIneqRhs_inl_apply,
    shiftedIneqRhs_inr_apply, Pi.sub_apply, Matrix.mulVec_sub, Pi.le_def]
  constructor
  · rintro ⟨hA, hl, hu⟩
    refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun j ↦ sub_nonneg.mpr (hl j)⟩
    · have hi := hA i
      linarith
    · have hj := hu j
      linarith
  · rintro ⟨⟨hA, hu⟩, hl⟩
    refine ⟨fun i ↦ ?_, fun j ↦ sub_nonneg.mp (hl j), fun j ↦ ?_⟩
    · have hi := hA i
      linarith
    · have hj := hu j
      linarith

/-- Because box upper bounds are built into `shiftedIneqMatrix`, the shifted inequality-form dual
LP is always feasible for any objective vector `P.c`. -/
theorem exists_isIneqDualFeasible_shiftedIneqMatrix {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (P : MILPInstance m n) :
    ∃ z : m ⊕ n → ℝ, LinearProgramming.IsIneqDualFeasible P.shiftedIneqMatrix P.c z := by
  let z : m ⊕ n → ℝ := Sum.elim 0 fun j ↦ max 0 (-P.c j)
  refine ⟨z, ?_⟩
  rw [LinearProgramming.isIneqDualFeasible_iff]
  refine ⟨fun j ↦ ?_, fun r ↦ ?_⟩
  · have hmul : (P.shiftedIneqMatrixᵀ *ᵥ z) j = -max 0 (-P.c j) := by
      simp [z, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type]
    rw [hmul]
    linarith [le_max_right (0 : ℝ) (-P.c j)]
  · cases r with
    | inl i => simp [z]
    | inr j => exact le_max_left 0 (-P.c j)

/-- Unconditional attainment of LP relaxation optima: whenever `P.lpFeasibleSet` is nonempty on
finite index types `m` and `n`, there exists an LP-optimal solution `x` of `P`. -/
theorem exists_isLPOptimal_of_lpFeasibleSet_nonempty {m n : Type*} [Finite m] [Fintype n]
    {P : MILPInstance m n} (hne : P.lpFeasibleSet.Nonempty) :
    ∃ x : n → ℝ, P.IsLPOptimal x := by
  classical
  let _ := Fintype.ofFinite m
  obtain ⟨x₀, hx₀⟩ := hne
  have hP : ∃ y : n → ℝ,
      LinearProgramming.IsIneqPrimalFeasible P.shiftedIneqMatrix P.shiftedIneqRhs y :=
    ⟨x₀ - P.l, (isLPFeasible_iff_isIneqPrimalFeasible x₀).mp (mem_lpFeasibleSet_iff.mp hx₀)⟩
  obtain ⟨y, z, hyOpt, -, -⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP
      (exists_isIneqDualFeasible_shiftedIneqMatrix P)
  refine ⟨P.l + y, ?_, ?_⟩
  · refine (isLPFeasible_iff_isIneqPrimalFeasible (P.l + y)).mpr ?_
    simpa [add_sub_cancel_left] using hyOpt.isIneqPrimalFeasible
  · rw [isMinOn_iff]
    intro x' hx'
    have hy' :
        LinearProgramming.IsIneqPrimalFeasible P.shiftedIneqMatrix P.shiftedIneqRhs (x' - P.l) :=
      (isLPFeasible_iff_isIneqPrimalFeasible x').mp (mem_lpFeasibleSet_iff.mp hx')
    have hdot := hyOpt.le_dotProduct hy'
    simp only [obj_apply, dotProduct_add, dotProduct_sub] at hdot ⊢
    linarith

/-- Whenever `P.feasibleSet` is nonempty on finite index types `m` and `n`, the LP relaxation of
`P` attains an optimal solution. -/
theorem exists_isLPOptimal_of_feasibleSet_nonempty {m n : Type*} [Finite m] [Fintype n]
    {P : MILPInstance m n} (hne : P.feasibleSet.Nonempty) :
    ∃ x : n → ℝ, P.IsLPOptimal x :=
  exists_isLPOptimal_of_lpFeasibleSet_nonempty (hne.mono P.feasibleSet_subset_lpFeasibleSet)

end MILPInstance

end Papers.arxiv_2408_00718
