module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, Yilun Cai, "Insights into
   Weighted Sum Sampling Approaches for Multi-Criteria Decision Making Problems",
   arXiv:2410.03931, https://arxiv.org/abs/2410.03931. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Mul

import PaperLib.Optimization.Multiobjective.ProperEfficiency
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multi-Criteria Decision Making, Pareto Efficiency, and Weighted Sum Scalarisation

This module formalizes Section 1 of Aled Williams and Yilun Cai, *Insights into Weighted Sum
Sampling Approaches for Multi-Criteria Decision Making Problems* (`arXiv:2410.03931`), under
standard Lean axioms:

- **Linear multi-criteria objective maps and image sets**: `linearObj` representing the vector of
  linear criteria `x ↦ (c_1^T x, ..., c_p^T x)` via `dotProduct`, algebraic linearity, coordinate
  convexity `convexOn_linearObj_coord`, the objective image `linearObjImage` (`Y := c(X)`), and
  image convexity `convex_linearObjImage`.
- **Pareto efficiency, weak efficiency, and nondominance**: `IsLinearEfficient`,
  `IsNondominatedPoint`, `IsLinearWeaklyEfficient`, and `IsWeaklyNondominatedPoint` built on
  `Multiobjective.IsEfficient`, `Multiobjective.paretoFront`, `Multiobjective.IsWeaklyEfficient`,
  and `Multiobjective.weakParetoFront`, together with explicit coordinate dominance equivalences,
  distinct-decision (`x ≠ xStar`) characterizations, objective-space order characterizations, and
  the inclusion chains `X_E ⊆ X_{wE} ⊆ X` and `Y_N ⊆ Y_{wN} ⊆ Y`.
- **Weighted-sum scalarisation (WSM) and convex necessity**: `linearWeightedSum` over standard
  simplex weights `Multiobjective.stdSimplexSet p`, unconditional WSM sufficiency for weak
  efficiency (on `stdSimplexSet p`), Pareto efficiency (on `posStdSimplexSet p` or under unique
  minimization), the convex weak-efficiency equivalences, and WSM necessity for Pareto-efficient
  solutions of general convex and linear convex multi-criteria problems.
- **Intended-domain polyhedral continuum and non-convex sharpness witnesses**: a two-decision,
  two-objective convex polyhedral linear MCDM problem whose Pareto set and Pareto front equal the
  continuum segment `{![t, 1 - t] | t ∈ [0, 1]}`, and a three-point non-convex linear MCDM problem
  on `{![1, 5], ![5, 1], ![4, 4]}` demonstrating that `![4, 4]` is Pareto efficient yet fails to
  minimize `linearWeightedSum w c` for every `w ∈ Multiobjective.stdSimplexSet 2`.

## Main declarations

- `Papers.arxiv_2410_03931.linearObj`, `Papers.arxiv_2410_03931.linearObjImage`,
  `Papers.arxiv_2410_03931.convexOn_linearObj_coord`,
  `Papers.arxiv_2410_03931.convex_linearObjImage`.
- `Papers.arxiv_2410_03931.IsLinearEfficient`,
  `Papers.arxiv_2410_03931.IsNondominatedPoint`,
  `Papers.arxiv_2410_03931.IsLinearWeaklyEfficient`,
  `Papers.arxiv_2410_03931.IsWeaklyNondominatedPoint`,
  `Papers.arxiv_2410_03931.IsLinearEfficient.isLinearWeaklyEfficient`,
  `Papers.arxiv_2410_03931.IsNondominatedPoint.isWeaklyNondominatedPoint`.
- `Papers.arxiv_2410_03931.linearWeightedSum`,
  `Papers.arxiv_2410_03931.posStdSimplexSet`,
  `Papers.arxiv_2410_03931.isWeaklyEfficient_of_isMinOn_stdSimplexSet`,
  `Papers.arxiv_2410_03931.isLinearWeaklyEfficient_of_isMinOn_stdSimplexSet`,
  `Papers.arxiv_2410_03931.isEfficient_of_isMinOn_pos_stdSimplexSet`,
  `Papers.arxiv_2410_03931.isLinearEfficient_of_isMinOn_pos_stdSimplexSet`,
  `Papers.arxiv_2410_03931.isLinearEfficient_of_unique_isMinOn_stdSimplexSet`,
  `Papers.arxiv_2410_03931.exists_stdSimplexSet_isMinOn_weightedObj_of_isEfficient`,
  `Papers.arxiv_2410_03931.isWeaklyEfficient_iff_exists_stdSimplexSet_isMinOn`,
  `Papers.arxiv_2410_03931.isLinearWeaklyEfficient_iff_exists_stdSimplexSet_isMinOn`,
  `Papers.arxiv_2410_03931.exists_stdSimplexSet_isMinOn_linearWeightedSum_of_isLinearEfficient`.
- `Papers.arxiv_2410_03931.paretoSet_polyhedralFeasibleSet_eq`,
  `Papers.arxiv_2410_03931.paretoFront_polyhedralFeasibleSet_eq`,
  `Papers.arxiv_2410_03931.exists_convex_linear_mcdm_continuum_witness`,
  `Papers.arxiv_2410_03931.isLinearEfficient_nonconvexFeasibleSet`,
  `Papers.arxiv_2410_03931.not_isMinOn_linearWeightedSum_nonconvexFeasibleSet`,
  `Papers.arxiv_2410_03931.exists_nonconvex_isLinearEfficient_not_stdSimplexSet_isMinOn`.

## Source correspondence

Anchored to `main.tex` (Section 1, lines 69–140):

- Section 1.1 (`\label{multi_problem}`, lines 71–79) and Section 1.2 (`Y := c(X)`, lines 80–82):
  `linearObj`, `linearObj_def`, `linearObj_apply`, `linearObj_zero`, `linearObj_add`,
  `linearObj_sub`, `linearObj_smul`, `convexOn_linearObj_coord`, `linearObjImage`,
  `linearObjImage_def`, `mem_linearObjImage_iff`, `convex_linearObjImage`.
- Section 1.2, Definition 1.1 (lines 83–95): `IsLinearEfficient`, `isLinearEfficient_def`,
  `isLinearEfficient_iff`, `isLinearEfficient_iff_not_exists_le_and_lt`,
  `isLinearEfficient_iff_not_exists_ne_le_and_lt`, `IsNondominatedPoint`,
  `isNondominatedPoint_def`, `isNondominatedPoint_iff`, `IsLinearEfficient.isNondominatedPoint`,
  `isNondominatedPoint_iff_mem_image_and_forall_not_lt`.
- Section 1.2, Definition 1.2 (lines 97–100): `IsLinearWeaklyEfficient`,
  `isLinearWeaklyEfficient_def`, `isLinearWeaklyEfficient_iff`,
  `isLinearWeaklyEfficient_iff_not_exists_forall_lt`,
  `isLinearWeaklyEfficient_iff_not_exists_ne_forall_lt`, `IsWeaklyNondominatedPoint`,
  `isWeaklyNondominatedPoint_def`, `isWeaklyNondominatedPoint_iff`,
  `IsLinearWeaklyEfficient.isWeaklyNondominatedPoint`,
  `isWeaklyNondominatedPoint_iff_mem_image_and_forall_not_stronglyDominates`,
  `isWeaklyNondominatedPoint_iff_mem_image_and_not_exists_forall_lt`.
- Section 1.2, set inclusions (lines 101–110): `IsLinearEfficient.isLinearWeaklyEfficient`,
  `IsNondominatedPoint.isWeaklyNondominatedPoint`, `paretoSet_linearObj_subset_weakParetoSet`,
  `weakParetoSet_linearObj_subset`, `paretoSet_linearObj_subset`,
  `paretoFront_linearObj_subset_weakParetoFront`,
  `weakParetoFront_linearObj_subset_linearObjImage`,
  `paretoFront_linearObj_subset_linearObjImage`.
- Section 1.3 (`\label{WSM_Definition}` and Theorem 1, lines 122–134): `linearWeightedSum`,
  `linearWeightedSum_apply`, `linearWeightedSum_eq_dotProduct_sum`, `linearWeightedSum_fin_two`,
  `pos_of_mem_stdSimplexSet`, `exists_pos_of_mem_stdSimplexSet`,
  `isWeaklyEfficient_of_isMinOn_stdSimplexSet`,
  `isLinearWeaklyEfficient_of_isMinOn_stdSimplexSet`,
  `isEfficient_of_isMinOn_pos_stdSimplexSet`,
  `isLinearEfficient_of_isMinOn_pos_stdSimplexSet`,
  `isLinearEfficient_of_unique_isMinOn_stdSimplexSet`,
  `exists_stdSimplexSet_isMinOn_weightedObj_of_isEfficient`,
  `isWeaklyEfficient_iff_exists_stdSimplexSet_isMinOn`,
  `isLinearWeaklyEfficient_iff_exists_stdSimplexSet_isMinOn`,
  `exists_stdSimplexSet_isMinOn_linearWeightedSum_of_isLinearEfficient`, and non-convex WSM
  incompleteness on `nonconvexFeasibleSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_03931

/-! ### Linear multi-criteria objective mapping and objective image -/

/-- Linear multi-criteria objective map sending a decision vector `x : Fin n → ℝ` to the vector
`i ↦ c i ⬝ᵥ x` of `p` linear criterion values. -/
def linearObj {n p : ℕ} (c : Fin p → Fin n → ℝ) (x : Fin n → ℝ) : Fin p → ℝ :=
  fun i ↦ c i ⬝ᵥ x

/-- Definitional unfolding of `linearObj`. -/
theorem linearObj_def {n p : ℕ} (c : Fin p → Fin n → ℝ) (x : Fin n → ℝ) :
    linearObj c x = fun i ↦ c i ⬝ᵥ x := by rfl

/-- Coordinatewise evaluation of `linearObj c x` at criterion `i : Fin p`. -/
@[simp, grind =]
theorem linearObj_apply {n p : ℕ} (c : Fin p → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin p) :
    linearObj c x i = c i ⬝ᵥ x := by rfl

/-- `linearObj c` maps the zero decision vector to the zero objective vector. -/
@[simp]
theorem linearObj_zero {n p : ℕ} (c : Fin p → Fin n → ℝ) :
    linearObj c 0 = 0 := by
  ext i
  simp only [linearObj_apply, dotProduct_zero, Pi.zero_apply]

/-- Additivity of `linearObj c` in the decision vector. -/
theorem linearObj_add {n p : ℕ} (c : Fin p → Fin n → ℝ) (x y : Fin n → ℝ) :
    linearObj c (x + y) = linearObj c x + linearObj c y := by
  ext i
  simp only [linearObj_apply, dotProduct_add, Pi.add_apply]

/-- Subtraction linearity of `linearObj c` in the decision vector. -/
theorem linearObj_sub {n p : ℕ} (c : Fin p → Fin n → ℝ) (x y : Fin n → ℝ) :
    linearObj c (x - y) = linearObj c x - linearObj c y := by
  ext i
  simp only [linearObj_apply, dotProduct_sub, Pi.sub_apply]

/-- Real scalar homogeneity of `linearObj c` in the decision vector. -/
theorem linearObj_smul {n p : ℕ} (c : Fin p → Fin n → ℝ) (a : ℝ) (x : Fin n → ℝ) :
    linearObj c (a • x) = a • linearObj c x := by
  ext i
  simp only [linearObj_apply, dotProduct_smul, Pi.smul_apply]

/-- Each coordinate `x ↦ linearObj c x i` is convex on any convex feasible set `X ⊆ ℝ^n`. -/
theorem convexOn_linearObj_coord {n p : ℕ} {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ}
    (hX : Convex ℝ X) (i : Fin p) :
    ConvexOn ℝ X (fun x ↦ linearObj c x i) := by
  refine ⟨hX, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [linearObj_apply, dotProduct_add, dotProduct_smul, smul_eq_mul, le_rfl]

/-- Objective image `c(X) ⊆ ℝ^p` of a feasible set `X ⊆ ℝ^n` under `linearObj c`. -/
def linearObjImage {n p : ℕ} (X : Set (Fin n → ℝ)) (c : Fin p → Fin n → ℝ) :
    Set (Fin p → ℝ) :=
  linearObj c '' X

/-- Definitional unfolding of `linearObjImage`. -/
theorem linearObjImage_def {n p : ℕ} (X : Set (Fin n → ℝ)) (c : Fin p → Fin n → ℝ) :
    linearObjImage X c = linearObj c '' X := by rfl

/-- Membership characterization for the objective image `linearObjImage X c`. -/
@[simp, grind =]
theorem mem_linearObjImage_iff {n p : ℕ} {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ}
    {y : Fin p → ℝ} :
    y ∈ linearObjImage X c ↔ ∃ x ∈ X, linearObj c x = y := Iff.rfl

/-- Every feasible decision `x ∈ X` maps into `linearObjImage X c`. -/
theorem mem_linearObjImage_of_mem {n p : ℕ} {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ X) :
    linearObj c x ∈ linearObjImage X c :=
  ⟨x, hx, rfl⟩

/-- If the feasible set `X ⊆ ℝ^n` is convex, its linear objective image `linearObjImage X c` is
convex in `ℝ^p`. -/
theorem convex_linearObjImage {n p : ℕ} {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ}
    (hX : Convex ℝ X) :
    Convex ℝ (linearObjImage X c) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨a • x + b • y, hX hx hy ha hb hab, by simp only [linearObj_add, linearObj_smul]⟩

/-! ### Efficiency, weak efficiency, nondominated points, and set inclusions -/

/-- A decision vector `xStar ∈ ℝ^n` is Pareto efficient for the linear multi-criteria problem on
`X` with objective rows `c` if it is Pareto efficient for `linearObj c` on `X`. -/
def IsLinearEfficient {n p : ℕ} (X : Set (Fin n → ℝ)) (c : Fin p → Fin n → ℝ)
    (xStar : Fin n → ℝ) : Prop :=
  Multiobjective.IsEfficient X (linearObj c) xStar

/-- Definitional unfolding of `IsLinearEfficient`. -/
theorem isLinearEfficient_def {n p : ℕ} (X : Set (Fin n → ℝ)) (c : Fin p → Fin n → ℝ)
    (xStar : Fin n → ℝ) :
    IsLinearEfficient X c xStar = Multiobjective.IsEfficient X (linearObj c) xStar := by rfl

/-- Logical equivalence between `IsLinearEfficient` and `Multiobjective.IsEfficient`. -/
@[simp, grind =]
theorem isLinearEfficient_iff {n p : ℕ} {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ}
    {xStar : Fin n → ℝ} :
    IsLinearEfficient X c xStar ↔ Multiobjective.IsEfficient X (linearObj c) xStar :=
  Iff.rfl

/-- Every linear Pareto-efficient decision `xStar` belongs to the feasible set `X`. -/
theorem IsLinearEfficient.mem {n p : ℕ} {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ}
    {xStar : Fin n → ℝ} (h : IsLinearEfficient X c xStar) : xStar ∈ X :=
  (isLinearEfficient_iff.mp h).mem

/-- Explicit coordinatewise dominance characterization of `IsLinearEfficient`: `xStar ∈ X` and no
feasible `x ∈ X` satisfies `c i ⬝ᵥ x ≤ c i ⬝ᵥ xStar` for all `i` with strict inequality in some
coordinate `j`. -/
theorem isLinearEfficient_iff_not_exists_le_and_lt {n p : ℕ} {X : Set (Fin n → ℝ)}
    {c : Fin p → Fin n → ℝ} {xStar : Fin n → ℝ} :
    IsLinearEfficient X c xStar ↔
      xStar ∈ X ∧ ¬ ∃ x ∈ X,
        (∀ i, c i ⬝ᵥ x ≤ c i ⬝ᵥ xStar) ∧ ∃ j, c j ⬝ᵥ x < c j ⬝ᵥ xStar := by
  rw [isLinearEfficient_iff, Multiobjective.isEfficient_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Pi.lt_def, Pi.le_def, linearObj_apply, not_exists, not_and]

/-- Distinct-decision characterization of `IsLinearEfficient`: `xStar ∈ X` and no other feasible
`x ∈ X` (`x ≠ xStar`) improves at least one objective without degrading any objective. -/
theorem isLinearEfficient_iff_not_exists_ne_le_and_lt {n p : ℕ} {X : Set (Fin n → ℝ)}
    {c : Fin p → Fin n → ℝ} {xStar : Fin n → ℝ} :
    IsLinearEfficient X c xStar ↔
      xStar ∈ X ∧ ¬ ∃ x ∈ X, x ≠ xStar ∧
        (∀ i, c i ⬝ᵥ x ≤ c i ⬝ᵥ xStar) ∧ ∃ j, c j ⬝ᵥ x < c j ⬝ᵥ xStar := by
  rw [isLinearEfficient_iff_not_exists_le_and_lt]
  refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨x, hx, hle, j, hlt⟩
    refine ⟨x, hx, ?_, hle, j, hlt⟩
    rintro rfl
    exact lt_irrefl _ hlt
  · rintro ⟨x, hx, -, hle, j, hlt⟩
    exact ⟨x, hx, hle, j, hlt⟩

/-- An objective vector `y ∈ ℝ^p` is a nondominated point of the linear multi-criteria problem on
`X` with objective rows `c` if it belongs to `Multiobjective.paretoFront X (linearObj c)`. -/
def IsNondominatedPoint {n p : ℕ} (X : Set (Fin n → ℝ)) (c : Fin p → Fin n → ℝ)
    (y : Fin p → ℝ) : Prop :=
  y ∈ Multiobjective.paretoFront X (linearObj c)

/-- Definitional unfolding of `IsNondominatedPoint`. -/
theorem isNondominatedPoint_def {n p : ℕ} (X : Set (Fin n → ℝ)) (c : Fin p → Fin n → ℝ)
    (y : Fin p → ℝ) :
    IsNondominatedPoint X c y = (y ∈ Multiobjective.paretoFront X (linearObj c)) := by rfl

/-- Logical equivalence between `IsNondominatedPoint` and membership in `paretoFront`. -/
@[simp, grind =]
theorem isNondominatedPoint_iff {n p : ℕ} {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ}
    {y : Fin p → ℝ} :
    IsNondominatedPoint X c y ↔ y ∈ Multiobjective.paretoFront X (linearObj c) := Iff.rfl

/-- Characterization of `IsNondominatedPoint` as the image of a linear Pareto-efficient decision. -/
theorem isNondominatedPoint_iff_exists_isLinearEfficient {n p : ℕ} {X : Set (Fin n → ℝ)}
    {c : Fin p → Fin n → ℝ} {y : Fin p → ℝ} :
    IsNondominatedPoint X c y ↔ ∃ xStar, IsLinearEfficient X c xStar ∧ linearObj c xStar = y := by
  rw [isNondominatedPoint_iff, Multiobjective.mem_paretoFront_iff]
  simp only [isLinearEfficient_iff]

/-- If `xStar` is linear Pareto efficient on `X`, its objective vector `linearObj c xStar` is a
nondominated point. -/
theorem IsLinearEfficient.isNondominatedPoint {n p : ℕ} {X : Set (Fin n → ℝ)}
    {c : Fin p → Fin n → ℝ} {xStar : Fin n → ℝ}
    (h : IsLinearEfficient X c xStar) :
    IsNondominatedPoint X c (linearObj c xStar) :=
  isNondominatedPoint_iff_exists_isLinearEfficient.mpr ⟨xStar, h, rfl⟩

/-- Objective-space order characterization of `IsNondominatedPoint`: `y` belongs to the objective
image `linearObjImage X c` and no `y' ∈ linearObjImage X c` satisfies `y' < y`. -/
theorem isNondominatedPoint_iff_mem_image_and_forall_not_lt {n p : ℕ} {X : Set (Fin n → ℝ)}
    {c : Fin p → Fin n → ℝ} {y : Fin p → ℝ} :
    IsNondominatedPoint X c y ↔
      y ∈ linearObjImage X c ∧ ∀ y' ∈ linearObjImage X c, ¬ y' < y := by
  rw [isNondominatedPoint_iff, Multiobjective.mem_paretoFront_iff]
  constructor
  · rintro ⟨xStar, heff, rfl⟩
    refine ⟨mem_linearObjImage_of_mem heff.mem, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact heff.not_lt hx
  · rintro ⟨⟨xStar, hxStar, rfl⟩, hmin⟩
    refine ⟨xStar, Multiobjective.isEfficient_iff.mpr ⟨hxStar, fun x hx ↦ ?_⟩, rfl⟩
    exact hmin (linearObj c x) (mem_linearObjImage_of_mem hx)

/-- A decision vector `xStar ∈ ℝ^n` is weakly Pareto efficient for the linear multi-criteria
problem on `X` with objective rows `c` if it is weakly Pareto efficient for `linearObj c` on `X`. -/
def IsLinearWeaklyEfficient {n p : ℕ} (X : Set (Fin n → ℝ)) (c : Fin p → Fin n → ℝ)
    (xStar : Fin n → ℝ) : Prop :=
  Multiobjective.IsWeaklyEfficient X (linearObj c) xStar

/-- Definitional unfolding of `IsLinearWeaklyEfficient`. -/
theorem isLinearWeaklyEfficient_def {n p : ℕ} (X : Set (Fin n → ℝ)) (c : Fin p → Fin n → ℝ)
    (xStar : Fin n → ℝ) :
    IsLinearWeaklyEfficient X c xStar =
      Multiobjective.IsWeaklyEfficient X (linearObj c) xStar := by rfl

/-- Logical equivalence between `IsLinearWeaklyEfficient` and `Multiobjective.IsWeaklyEfficient`. -/
@[simp, grind =]
theorem isLinearWeaklyEfficient_iff {n p : ℕ} {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ}
    {xStar : Fin n → ℝ} :
    IsLinearWeaklyEfficient X c xStar ↔
      Multiobjective.IsWeaklyEfficient X (linearObj c) xStar := Iff.rfl

/-- Every linear weakly Pareto-efficient decision `xStar` belongs to the feasible set `X`. -/
theorem IsLinearWeaklyEfficient.mem {n p : ℕ} {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ}
    {xStar : Fin n → ℝ} (h : IsLinearWeaklyEfficient X c xStar) : xStar ∈ X :=
  (isLinearWeaklyEfficient_iff.mp h).mem

/-- Explicit coordinatewise strict-dominance characterization of `IsLinearWeaklyEfficient`:
`xStar ∈ X` and no feasible `x ∈ X` satisfies `c i ⬝ᵥ x < c i ⬝ᵥ xStar` in every criterion `i`. -/
theorem isLinearWeaklyEfficient_iff_not_exists_forall_lt {n p : ℕ} {X : Set (Fin n → ℝ)}
    {c : Fin p → Fin n → ℝ} {xStar : Fin n → ℝ} :
    IsLinearWeaklyEfficient X c xStar ↔
      xStar ∈ X ∧ ¬ ∃ x ∈ X, ∀ i, c i ⬝ᵥ x < c i ⬝ᵥ xStar := by
  rw [isLinearWeaklyEfficient_iff, Multiobjective.isWeaklyEfficient_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Multiobjective.stronglyDominates_iff, linearObj_apply, not_exists, not_and]

/-- Distinct-decision characterization of `IsLinearWeaklyEfficient` when `0 < p`: `xStar ∈ X` and
no other feasible `x ∈ X` (`x ≠ xStar`) strictly improves all `p` objectives simultaneously. -/
theorem isLinearWeaklyEfficient_iff_not_exists_ne_forall_lt {n p : ℕ} (hp : 0 < p)
    {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ} {xStar : Fin n → ℝ} :
    IsLinearWeaklyEfficient X c xStar ↔
      xStar ∈ X ∧ ¬ ∃ x ∈ X, x ≠ xStar ∧ ∀ i, c i ⬝ᵥ x < c i ⬝ᵥ xStar := by
  rw [isLinearWeaklyEfficient_iff_not_exists_forall_lt]
  refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨x, hx, hlt⟩
    refine ⟨x, hx, ?_, hlt⟩
    rintro rfl
    exact lt_irrefl _ (hlt ⟨0, hp⟩)
  · rintro ⟨x, hx, -, hlt⟩
    exact ⟨x, hx, hlt⟩

/-- An objective vector `y ∈ ℝ^p` is a weakly nondominated point of the linear multi-criteria
problem on `X` with objective rows `c` if it belongs to
`Multiobjective.weakParetoFront X (linearObj c)`. -/
def IsWeaklyNondominatedPoint {n p : ℕ} (X : Set (Fin n → ℝ)) (c : Fin p → Fin n → ℝ)
    (y : Fin p → ℝ) : Prop :=
  y ∈ Multiobjective.weakParetoFront X (linearObj c)

/-- Definitional unfolding of `IsWeaklyNondominatedPoint`. -/
theorem isWeaklyNondominatedPoint_def {n p : ℕ} (X : Set (Fin n → ℝ)) (c : Fin p → Fin n → ℝ)
    (y : Fin p → ℝ) :
    IsWeaklyNondominatedPoint X c y =
      (y ∈ Multiobjective.weakParetoFront X (linearObj c)) := by rfl

/-- Logical equivalence between `IsWeaklyNondominatedPoint` and membership in `weakParetoFront`. -/
@[simp, grind =]
theorem isWeaklyNondominatedPoint_iff {n p : ℕ} {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ}
    {y : Fin p → ℝ} :
    IsWeaklyNondominatedPoint X c y ↔
      y ∈ Multiobjective.weakParetoFront X (linearObj c) := Iff.rfl

/-- Characterization of `IsWeaklyNondominatedPoint` as the image of a linear weakly
Pareto-efficient decision. -/
theorem isWeaklyNondominatedPoint_iff_exists_isLinearWeaklyEfficient {n p : ℕ}
    {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ} {y : Fin p → ℝ} :
    IsWeaklyNondominatedPoint X c y ↔
      ∃ xStar, IsLinearWeaklyEfficient X c xStar ∧ linearObj c xStar = y := by
  rw [isWeaklyNondominatedPoint_iff, Multiobjective.mem_weakParetoFront_iff]
  simp only [isLinearWeaklyEfficient_iff]

/-- If `xStar` is linear weakly Pareto efficient on `X`, its objective vector `linearObj c xStar`
is weakly nondominated. -/
theorem IsLinearWeaklyEfficient.isWeaklyNondominatedPoint {n p : ℕ} {X : Set (Fin n → ℝ)}
    {c : Fin p → Fin n → ℝ} {xStar : Fin n → ℝ}
    (h : IsLinearWeaklyEfficient X c xStar) :
    IsWeaklyNondominatedPoint X c (linearObj c xStar) :=
  isWeaklyNondominatedPoint_iff_exists_isLinearWeaklyEfficient.mpr ⟨xStar, h, rfl⟩

/-- Objective-space strong-dominance characterization of `IsWeaklyNondominatedPoint` over
`linearObjImage X c`. -/
theorem isWeaklyNondominatedPoint_iff_mem_image_and_forall_not_stronglyDominates {n p : ℕ}
    {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ} {y : Fin p → ℝ} :
    IsWeaklyNondominatedPoint X c y ↔
      y ∈ linearObjImage X c ∧
        ∀ y' ∈ linearObjImage X c, ¬ Multiobjective.StronglyDominates y' y := by
  rw [isWeaklyNondominatedPoint_iff, Multiobjective.mem_weakParetoFront_iff]
  constructor
  · rintro ⟨xStar, hweak, rfl⟩
    refine ⟨mem_linearObjImage_of_mem hweak.mem, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hweak.not_stronglyDominates hx
  · rintro ⟨⟨xStar, hxStar, rfl⟩, hmin⟩
    refine ⟨xStar, Multiobjective.isWeaklyEfficient_iff.mpr ⟨hxStar, fun x hx ↦ ?_⟩, rfl⟩
    exact hmin (linearObj c x) (mem_linearObjImage_of_mem hx)

/-- Coordinatewise objective-image characterization of `IsWeaklyNondominatedPoint`. -/
theorem isWeaklyNondominatedPoint_iff_mem_image_and_not_exists_forall_lt {n p : ℕ}
    {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ} {y : Fin p → ℝ} :
    IsWeaklyNondominatedPoint X c y ↔
      y ∈ linearObjImage X c ∧ ¬ ∃ y' ∈ linearObjImage X c, ∀ i, y' i < y i := by
  rw [isWeaklyNondominatedPoint_iff_mem_image_and_forall_not_stronglyDominates]
  refine and_congr_right fun _ ↦ ?_
  simp only [Multiobjective.stronglyDominates_iff, not_exists, not_and]

/-- For `0 < p`, every linear Pareto-efficient decision is linear weakly Pareto efficient. -/
theorem IsLinearEfficient.isLinearWeaklyEfficient {n p : ℕ} (hp : 0 < p)
    {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ} {xStar : Fin n → ℝ}
    (h : IsLinearEfficient X c xStar) : IsLinearWeaklyEfficient X c xStar := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact isLinearWeaklyEfficient_iff.mpr (isLinearEfficient_iff.mp h).isWeaklyEfficient

/-- For `0 < p`, every nondominated point is weakly nondominated. -/
theorem IsNondominatedPoint.isWeaklyNondominatedPoint {n p : ℕ} (hp : 0 < p)
    {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ} {y : Fin p → ℝ}
    (h : IsNondominatedPoint X c y) : IsWeaklyNondominatedPoint X c y := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact isWeaklyNondominatedPoint_iff.mpr
    (Multiobjective.paretoFront_subset_weakParetoFront X (linearObj c)
      (isNondominatedPoint_iff.mp h))

/-- Decision-space inclusion `X_E ⊆ X_{wE}` when `0 < p`. -/
theorem paretoSet_linearObj_subset_weakParetoSet {n p : ℕ} (hp : 0 < p)
    (X : Set (Fin n → ℝ)) (c : Fin p → Fin n → ℝ) :
    Multiobjective.paretoSet X (linearObj c) ⊆
      Multiobjective.weakParetoSet X (linearObj c) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact Multiobjective.paretoSet_subset_weakParetoSet X (linearObj c)

/-- Decision-space inclusion `X_{wE} ⊆ X` of weakly efficient solutions in the feasible set. -/
theorem weakParetoSet_linearObj_subset {n p : ℕ} (X : Set (Fin n → ℝ))
    (c : Fin p → Fin n → ℝ) :
    Multiobjective.weakParetoSet X (linearObj c) ⊆ X :=
  Multiobjective.weakParetoSet_subset X (linearObj c)

/-- Decision-space inclusion `X_E ⊆ X` of efficient solutions in the feasible set. -/
theorem paretoSet_linearObj_subset {n p : ℕ} (X : Set (Fin n → ℝ))
    (c : Fin p → Fin n → ℝ) :
    Multiobjective.paretoSet X (linearObj c) ⊆ X :=
  Multiobjective.paretoSet_subset X (linearObj c)

/-- Objective-space inclusion `Y_N ⊆ Y_{wN}` of the Pareto frontier in the weak Pareto frontier
when `0 < p`. -/
theorem paretoFront_linearObj_subset_weakParetoFront {n p : ℕ} (hp : 0 < p)
    (X : Set (Fin n → ℝ)) (c : Fin p → Fin n → ℝ) :
    Multiobjective.paretoFront X (linearObj c) ⊆
      Multiobjective.weakParetoFront X (linearObj c) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact Multiobjective.paretoFront_subset_weakParetoFront X (linearObj c)

/-- Objective-space inclusion `Y_{wN} ⊆ Y` of the weak Pareto frontier in `linearObjImage X c`. -/
theorem weakParetoFront_linearObj_subset_linearObjImage {n p : ℕ} (X : Set (Fin n → ℝ))
    (c : Fin p → Fin n → ℝ) :
    Multiobjective.weakParetoFront X (linearObj c) ⊆ linearObjImage X c := by
  rw [linearObjImage_def]
  exact Multiobjective.weakParetoFront_subset_image X (linearObj c)

/-- Objective-space inclusion `Y_N ⊆ Y` of the Pareto frontier in `linearObjImage X c`. -/
theorem paretoFront_linearObj_subset_linearObjImage {n p : ℕ} (X : Set (Fin n → ℝ))
    (c : Fin p → Fin n → ℝ) :
    Multiobjective.paretoFront X (linearObj c) ⊆ linearObjImage X c := by
  rw [linearObjImage_def]
  exact Multiobjective.paretoFront_subset_image X (linearObj c)

/-! ### Weighted-sum scalarisation (WSM) and convex necessity -/

/-- Weighted-sum scalar objective `x ↦ ∑ i, w i * (c i ⬝ᵥ x)` aggregating the `p` linear criteria
`c` with weight vector `w : Fin p → ℝ`. -/
def linearWeightedSum {n p : ℕ} (w : Fin p → ℝ) (c : Fin p → Fin n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  Multiobjective.weightedObj w (linearObj c) x

/-- Definitional unfolding of `linearWeightedSum` at `x`. -/
theorem linearWeightedSum_def {n p : ℕ} (w : Fin p → ℝ) (c : Fin p → Fin n → ℝ)
    (x : Fin n → ℝ) :
    linearWeightedSum w c x = Multiobjective.weightedObj w (linearObj c) x := by rfl

/-- Function-level equality identifying `linearWeightedSum w c` with
`Multiobjective.weightedObj w (linearObj c)`. -/
theorem linearWeightedSum_eq_weightedObj {n p : ℕ} (w : Fin p → ℝ) (c : Fin p → Fin n → ℝ) :
    linearWeightedSum w c = Multiobjective.weightedObj w (linearObj c) := by rfl

/-- Explicit sum expansion `∑ i, w i * (c i ⬝ᵥ x)` for `linearWeightedSum w c x`. -/
@[simp, grind =]
theorem linearWeightedSum_apply {n p : ℕ} (w : Fin p → ℝ) (c : Fin p → Fin n → ℝ)
    (x : Fin n → ℝ) :
    linearWeightedSum w c x = ∑ i, w i * (c i ⬝ᵥ x) := by
  rw [linearWeightedSum_def, Multiobjective.weightedObj_apply]
  simp only [linearObj_apply]

/-- Single-vector dot-product representation `(∑ i, w i • c i) ⬝ᵥ x` of `linearWeightedSum w c x`.
-/
theorem linearWeightedSum_eq_dotProduct_sum {n p : ℕ} (w : Fin p → ℝ)
    (c : Fin p → Fin n → ℝ) (x : Fin n → ℝ) :
    linearWeightedSum w c x = (∑ i, w i • c i) ⬝ᵥ x := by
  simp only [linearWeightedSum_apply, sum_dotProduct, smul_dotProduct, smul_eq_mul]

/-- Two-objective expansion `w 0 * (c 0 ⬝ᵥ x) + w 1 * (c 1 ⬝ᵥ x)` of `linearWeightedSum`. -/
theorem linearWeightedSum_fin_two {n : ℕ} (w : Fin 2 → ℝ) (c : Fin 2 → Fin n → ℝ)
    (x : Fin n → ℝ) :
    linearWeightedSum w c x = w 0 * (c 0 ⬝ᵥ x) + w 1 * (c 1 ⬝ᵥ x) := by
  rw [linearWeightedSum_def, Multiobjective.weightedObj_fin_two]
  simp only [linearObj_apply]

/-- Membership in `Multiobjective.stdSimplexSet p` forces `0 < p`, since an empty sum cannot equal
`1`. -/
theorem pos_of_mem_stdSimplexSet {p : ℕ} {w : Fin p → ℝ}
    (hw : w ∈ Multiobjective.stdSimplexSet p) : 0 < p :=
  Multiobjective.stdSimplexSet_nonempty_iff.mp ⟨w, hw⟩

/-- Every weight vector `w ∈ Multiobjective.stdSimplexSet p` has at least one strictly positive
coordinate `0 < w i`. -/
theorem exists_pos_of_mem_stdSimplexSet {p : ℕ} {w : Fin p → ℝ}
    (hw : w ∈ Multiobjective.stdSimplexSet p) : ∃ i, 0 < w i := by
  obtain ⟨hw_nn, hw_sum⟩ := Multiobjective.mem_stdSimplexSet_iff.mp hw
  by_contra hall
  push Not at hall
  have hzero : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (hw_nn i)
  linarith

/-- Interior weight simplex `{w ∈ stdSimplexSet p | ∀ i, 0 < w i}` consisting of strictly positive
weights summing to `1`. -/
def posStdSimplexSet (p : ℕ) : Set (Fin p → ℝ) :=
  {w ∈ Multiobjective.stdSimplexSet p | ∀ i, 0 < w i}

/-- Definitional unfolding of `posStdSimplexSet`. -/
theorem posStdSimplexSet_def (p : ℕ) :
    posStdSimplexSet p = {w ∈ Multiobjective.stdSimplexSet p | ∀ i, 0 < w i} := by rfl

/-- Membership characterization for `posStdSimplexSet p`. -/
@[simp, grind =]
theorem mem_posStdSimplexSet_iff {p : ℕ} {w : Fin p → ℝ} :
    w ∈ posStdSimplexSet p ↔ w ∈ Multiobjective.stdSimplexSet p ∧ ∀ i, 0 < w i := Iff.rfl

/-- Every strictly positive simplex weight vector belongs to `Multiobjective.stdSimplexSet p`. -/
theorem posStdSimplexSet_subset_stdSimplexSet (p : ℕ) :
    posStdSimplexSet p ⊆ Multiobjective.stdSimplexSet p :=
  fun _ hw ↦ (mem_posStdSimplexSet_iff.mp hw).1

/-- `posStdSimplexSet p` is nonempty if and only if `0 < p` (witnessed by uniform weights `1 / p`).
-/
theorem posStdSimplexSet_nonempty_iff {p : ℕ} :
    (posStdSimplexSet p).Nonempty ↔ 0 < p := by
  constructor
  · rintro ⟨w, hw⟩
    exact pos_of_mem_stdSimplexSet (posStdSimplexSet_subset_stdSimplexSet p hw)
  · intro hp
    have hp_real : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    refine ⟨fun _ ↦ (p : ℝ)⁻¹, mem_posStdSimplexSet_iff.mpr ⟨?_, fun _ ↦ inv_pos.mpr hp_real⟩⟩
    rw [Multiobjective.mem_stdSimplexSet_iff]
    refine ⟨fun _ ↦ inv_nonneg.mpr hp_real.le, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hp_real.ne']

/-- Unconditional WSM sufficiency for weak Pareto efficiency: for any feasible set `X`, any
`w ∈ Multiobjective.stdSimplexSet p`, and any `xStar ∈ X` minimizing
`Multiobjective.weightedObj w f` on `X`, `xStar` is weakly Pareto efficient. -/
theorem isWeaklyEfficient_of_isMinOn_stdSimplexSet {U : Type*} {p : ℕ} {X : Set U}
    {f : U → Fin p → ℝ} {w : Fin p → ℝ} {xStar : U}
    (hxStar : xStar ∈ X) (hw : w ∈ Multiobjective.stdSimplexSet p)
    (hmin : IsMinOn (Multiobjective.weightedObj w f) X xStar) :
    Multiobjective.IsWeaklyEfficient X f xStar :=
  Multiobjective.isWeaklyEfficient_of_isMinOn_weightedObj hxStar
    (Multiobjective.mem_stdSimplexSet_iff.mp hw).1 (exists_pos_of_mem_stdSimplexSet hw) hmin

/-- Unconditional WSM sufficiency for linear weak Pareto efficiency on any feasible set `X ⊆ ℝ^n`
and weight vector `w ∈ Multiobjective.stdSimplexSet p`. -/
theorem isLinearWeaklyEfficient_of_isMinOn_stdSimplexSet {n p : ℕ} {X : Set (Fin n → ℝ)}
    {c : Fin p → Fin n → ℝ} {w : Fin p → ℝ} {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ X) (hw : w ∈ Multiobjective.stdSimplexSet p)
    (hmin : IsMinOn (linearWeightedSum w c) X xStar) :
    IsLinearWeaklyEfficient X c xStar :=
  isLinearWeaklyEfficient_iff.mpr
    (isWeaklyEfficient_of_isMinOn_stdSimplexSet hxStar hw
      (linearWeightedSum_eq_weightedObj w c ▸ hmin))

/-- Unconditional WSM sufficiency for Pareto efficiency under strictly positive simplex weights
`w ∈ posStdSimplexSet p`. -/
theorem isEfficient_of_isMinOn_pos_stdSimplexSet {U : Type*} {p : ℕ} {X : Set U}
    {f : U → Fin p → ℝ} {w : Fin p → ℝ} {xStar : U}
    (hxStar : xStar ∈ X) (hw : w ∈ posStdSimplexSet p)
    (hmin : IsMinOn (Multiobjective.weightedObj w f) X xStar) :
    Multiobjective.IsEfficient X f xStar :=
  Multiobjective.isEfficient_of_isMinOn_weightedObj hxStar
    (mem_posStdSimplexSet_iff.mp hw).2 hmin

/-- Unconditional WSM sufficiency for linear Pareto efficiency under strictly positive simplex
weights `w ∈ posStdSimplexSet p`. -/
theorem isLinearEfficient_of_isMinOn_pos_stdSimplexSet {n p : ℕ} {X : Set (Fin n → ℝ)}
    {c : Fin p → Fin n → ℝ} {w : Fin p → ℝ} {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ X) (hw : w ∈ posStdSimplexSet p)
    (hmin : IsMinOn (linearWeightedSum w c) X xStar) :
    IsLinearEfficient X c xStar :=
  isLinearEfficient_iff.mpr
    (isEfficient_of_isMinOn_pos_stdSimplexSet hxStar hw
      (linearWeightedSum_eq_weightedObj w c ▸ hmin))

/-- Unconditional WSM sufficiency for linear Pareto efficiency under arbitrary strictly positive
weights `∀ i, 0 < w i` (without requiring normalization). -/
theorem isLinearEfficient_of_isMinOn_pos_weights {n p : ℕ} {X : Set (Fin n → ℝ)}
    {c : Fin p → Fin n → ℝ} {w : Fin p → ℝ} {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ X) (hw : ∀ i, 0 < w i)
    (hmin : IsMinOn (linearWeightedSum w c) X xStar) :
    IsLinearEfficient X c xStar :=
  isLinearEfficient_iff.mpr
    (Multiobjective.isEfficient_of_isMinOn_weightedObj hxStar hw
      (linearWeightedSum_eq_weightedObj w c ▸ hmin))

/-- Unique-minimizer WSM sufficiency for linear Pareto efficiency on
`Multiobjective.stdSimplexSet p`: if `xStar ∈ X` uniquely minimizes `linearWeightedSum w c` over
`X`, then `xStar` is linear Pareto efficient even when some weights vanish. -/
theorem isLinearEfficient_of_unique_isMinOn_stdSimplexSet {n p : ℕ} {X : Set (Fin n → ℝ)}
    {c : Fin p → Fin n → ℝ} {w : Fin p → ℝ} {xStar : Fin n → ℝ}
    (hxStar : xStar ∈ X) (hw : w ∈ Multiobjective.stdSimplexSet p)
    (hmin : IsMinOn (linearWeightedSum w c) X xStar)
    (huniq : ∀ x ∈ X, IsMinOn (linearWeightedSum w c) X x → x = xStar) :
    IsLinearEfficient X c xStar :=
  isLinearEfficient_iff.mpr
    (Multiobjective.isEfficient_of_unique_isMinOn_weightedObj hxStar
      (Multiobjective.mem_stdSimplexSet_iff.mp hw).1
      (linearWeightedSum_eq_weightedObj w c ▸ hmin)
      (linearWeightedSum_eq_weightedObj w c ▸ huniq))

/-- Convex weak-efficiency scalarisation equivalence: for `0 < p`, a convex feasible set `X ⊆ ℝ^n`,
and componentwise convex objectives `f`, `xStar` is weakly Pareto efficient if and only if
`xStar ∈ X` and `xStar` minimizes `Multiobjective.weightedObj w f` on `X` for some weight vector
`w ∈ Multiobjective.stdSimplexSet p`. -/
theorem isWeaklyEfficient_iff_exists_stdSimplexSet_isMinOn
    {n p : ℕ} (hp : 0 < p) {X : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → Fin p → ℝ}
    {xStar : Fin n → ℝ} (hX : Convex ℝ X) (hf : ∀ i, ConvexOn ℝ X (fun x ↦ f x i)) :
    Multiobjective.IsWeaklyEfficient X f xStar ↔
      xStar ∈ X ∧ ∃ w ∈ Multiobjective.stdSimplexSet p,
        IsMinOn (Multiobjective.weightedObj w f) X xStar := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [Multiobjective.isWeaklyEfficient_iff_exists_nonneg_sum_one_isMinOn hX hf]
  refine and_congr_right fun _ ↦ exists_congr fun w ↦ ?_
  rw [Multiobjective.mem_stdSimplexSet_iff, and_assoc]

/-- Convex linear weak-efficiency scalarisation equivalence: for `0 < p` and convex `X ⊆ ℝ^n`,
`xStar` is linear weakly Pareto efficient if and only if `xStar ∈ X` and `xStar` minimizes
`linearWeightedSum w c` on `X` for some `w ∈ Multiobjective.stdSimplexSet p`. -/
theorem isLinearWeaklyEfficient_iff_exists_stdSimplexSet_isMinOn
    {n p : ℕ} (hp : 0 < p) {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ}
    {xStar : Fin n → ℝ} (hX : Convex ℝ X) :
    IsLinearWeaklyEfficient X c xStar ↔
      xStar ∈ X ∧ ∃ w ∈ Multiobjective.stdSimplexSet p,
        IsMinOn (linearWeightedSum w c) X xStar := by
  rw [isLinearWeaklyEfficient_iff,
    isWeaklyEfficient_iff_exists_stdSimplexSet_isMinOn hp hX (convexOn_linearObj_coord hX)]
  rfl

/-- Weighted-sum scalarisation necessity for convex multi-criteria problems: if `0 < p`, `X ⊆ ℝ^n`
is convex, every coordinate objective `x ↦ f x i` is convex on `X`, and `xStar` is Pareto efficient
on `X`, then there exists a weight vector `w ∈ Multiobjective.stdSimplexSet p` such that `xStar`
minimizes `Multiobjective.weightedObj w f` over `X`. -/
theorem exists_stdSimplexSet_isMinOn_weightedObj_of_isEfficient
    {n p : ℕ} (hp : 0 < p) {X : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → Fin p → ℝ}
    {xStar : Fin n → ℝ} (hX : Convex ℝ X) (hf : ∀ i, ConvexOn ℝ X (fun x ↦ f x i))
    (heff : Multiobjective.IsEfficient X f xStar) :
    ∃ w ∈ Multiobjective.stdSimplexSet p,
      IsMinOn (Multiobjective.weightedObj w f) X xStar := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact ((isWeaklyEfficient_iff_exists_stdSimplexSet_isMinOn hp hX hf).mp
    heff.isWeaklyEfficient).2

/-- Weighted-sum scalarisation necessity for convex linear multi-criteria problems: if `0 < p`,
`X ⊆ ℝ^n` is convex, and `xStar` is linear Pareto efficient for `c` on `X`, then there exists a
weight vector `w ∈ Multiobjective.stdSimplexSet p` such that `xStar` minimizes
`linearWeightedSum w c` over `X`. -/
theorem exists_stdSimplexSet_isMinOn_linearWeightedSum_of_isLinearEfficient
    {n p : ℕ} (hp : 0 < p) {X : Set (Fin n → ℝ)} {c : Fin p → Fin n → ℝ}
    {xStar : Fin n → ℝ} (hX : Convex ℝ X) (heff : IsLinearEfficient X c xStar) :
    ∃ w ∈ Multiobjective.stdSimplexSet p,
      IsMinOn (linearWeightedSum w c) X xStar :=
  exists_stdSimplexSet_isMinOn_weightedObj_of_isEfficient hp hX
    (convexOn_linearObj_coord hX) (isLinearEfficient_iff.mp heff)

/-! ### Intended-domain polyhedral continuum and non-convex sharpness witnesses -/

/-- Standard coordinate linear objective rows `c_0 = (1, 0)` and `c_1 = (0, 1)` on `ℝ^2`. -/
def stdCoordRows : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

/-- `linearObj stdCoordRows` coincides with the identity map on `Fin 2 → ℝ`. -/
@[simp]
theorem linearObj_stdCoordRows : linearObj stdCoordRows = id := by
  ext x i
  fin_cases i <;>
    simp [stdCoordRows, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_dotProduct] <;>
    rfl

/-- Two-dimensional convex polyhedral feasible region
`{x ∈ ℝ^2 | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1}` with non-degenerate Pareto frontier. -/
def polyhedralFeasibleSet : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1}

/-- Membership characterization for `polyhedralFeasibleSet`. -/
@[simp, grind =]
theorem mem_polyhedralFeasibleSet_iff {x : Fin 2 → ℝ} :
    x ∈ polyhedralFeasibleSet ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 + x 1 := Iff.rfl

/-- `polyhedralFeasibleSet` is a convex subset of `ℝ^2`. -/
theorem convex_polyhedralFeasibleSet : Convex ℝ polyhedralFeasibleSet := by
  rintro x hx y hy a b ha hb hab
  rw [mem_polyhedralFeasibleSet_iff] at hx hy ⊢
  obtain ⟨hx0, hx1, hxsum⟩ := hx
  obtain ⟨hy0, hy1, hysum⟩ := hy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨by positivity, by positivity, ?_⟩
  nlinarith

/-- Every boundary segment point `![t, 1 - t]` with `t ∈ [0, 1]` lies in `polyhedralFeasibleSet`. -/
theorem mem_polyhedralFeasibleSet_segment {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ![t, 1 - t] ∈ polyhedralFeasibleSet := by
  rw [mem_polyhedralFeasibleSet_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨ht.1, sub_nonneg.mpr ht.2, by linarith⟩

/-- Every boundary segment point `![t, 1 - t]` (`t ∈ [0, 1]`) is linear Pareto efficient for
`stdCoordRows` on `polyhedralFeasibleSet`. -/
theorem isLinearEfficient_polyhedralFeasibleSet_segment {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsLinearEfficient polyhedralFeasibleSet stdCoordRows ![t, 1 - t] := by
  rw [isLinearEfficient_iff, linearObj_stdCoordRows, Multiobjective.isEfficient_iff_eq_of_le]
  refine ⟨mem_polyhedralFeasibleSet_segment ht, fun x hx hle ↦ ?_⟩
  rw [mem_polyhedralFeasibleSet_iff] at hx
  have h0 : x 0 ≤ t := by simpa only [id_eq, Matrix.cons_val_zero] using hle 0
  have h1 : x 1 ≤ 1 - t := by
    simpa only [id_eq, Matrix.cons_val_one, Matrix.cons_val_zero] using hle 1
  have hx0 : x 0 = t := by linarith [hx.2.2]
  have hx1 : x 1 = 1 - t := by linarith [hx.2.2]
  ext i
  fin_cases i <;> simp [hx0, hx1]

/-- Complete characterization of the Pareto set of `(polyhedralFeasibleSet, stdCoordRows)` as the
continuum segment `(fun t : ℝ ↦ ![t, 1 - t]) '' Set.Icc 0 1`. -/
theorem paretoSet_polyhedralFeasibleSet_eq :
    Multiobjective.paretoSet polyhedralFeasibleSet (linearObj stdCoordRows) =
      (fun t : ℝ ↦ ![t, 1 - t]) '' Set.Icc 0 1 := by
  ext x
  rw [Multiobjective.mem_paretoSet_iff, ← isLinearEfficient_iff]
  constructor
  · intro heff
    rw [isLinearEfficient_iff, linearObj_stdCoordRows,
      Multiobjective.isEfficient_iff_eq_of_le] at heff
    obtain ⟨hx, hmin⟩ := heff
    rw [mem_polyhedralFeasibleSet_iff] at hx
    rcases le_or_gt 1 (x 0) with hx0_ge | hx0_lt
    · have hz : (![1, 0] : Fin 2 → ℝ) ∈ polyhedralFeasibleSet := by
        rw [mem_polyhedralFeasibleSet_iff]; norm_num
      have hle : (id ![1, 0] : Fin 2 → ℝ) ≤ id x :=
        Fin.forall_fin_two.mpr ⟨by simpa using hx0_ge, by simpa using hx.2.1⟩
      have heq : (![1, 0] : Fin 2 → ℝ) = x := hmin ![1, 0] hz hle
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, by dsimp only; rw [sub_self, heq]⟩
    · have ht : x 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx0_lt.le⟩
      have hz : ![x 0, 1 - x 0] ∈ polyhedralFeasibleSet := mem_polyhedralFeasibleSet_segment ht
      have hle : (id ![x 0, 1 - x 0] : Fin 2 → ℝ) ≤ id x :=
        Fin.forall_fin_two.mpr ⟨by simp, by
          simp only [id_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
          linarith [hx.2.2]⟩
      exact ⟨x 0, ht, hmin ![x 0, 1 - x 0] hz hle⟩
  · rintro ⟨t, ht, rfl⟩
    exact isLinearEfficient_polyhedralFeasibleSet_segment ht

/-- Complete characterization of the Pareto frontier of `(polyhedralFeasibleSet, stdCoordRows)` as
the continuum segment `(fun t : ℝ ↦ ![t, 1 - t]) '' Set.Icc 0 1`. -/
theorem paretoFront_polyhedralFeasibleSet_eq :
    Multiobjective.paretoFront polyhedralFeasibleSet (linearObj stdCoordRows) =
      (fun t : ℝ ↦ ![t, 1 - t]) '' Set.Icc 0 1 := by
  rw [Multiobjective.paretoFront_def, paretoSet_polyhedralFeasibleSet_eq, linearObj_stdCoordRows,
    Set.image_id]

/-- Every affine line point `![t, 1 - t]` (`t : ℝ`) minimizes the equal-weight WSM scalarisation
`linearWeightedSum ![1 / 2, 1 / 2] stdCoordRows` over `polyhedralFeasibleSet`. -/
theorem isMinOn_linearWeightedSum_polyhedralFeasibleSet_segment (t : ℝ) :
    IsMinOn (linearWeightedSum ![1 / 2, 1 / 2] stdCoordRows)
      polyhedralFeasibleSet ![t, 1 - t] := by
  intro x hx
  rw [mem_polyhedralFeasibleSet_iff] at hx
  change Multiobjective.weightedObj ![1 / 2, 1 / 2] (linearObj stdCoordRows) ![t, 1 - t] ≤
    Multiobjective.weightedObj ![1 / 2, 1 / 2] (linearObj stdCoordRows) x
  rw [linearObj_stdCoordRows]
  simp only [Multiobjective.weightedObj_fin_two, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith [hx.2.2]

/-- On `polyhedralFeasibleSet`, `![0, 2]` is linear weakly Pareto efficient (minimizing `x ↦ x 0`,
i.e., `linearWeightedSum ![1, 0] stdCoordRows`) yet not linear Pareto efficient. -/
theorem isLinearWeaklyEfficient_not_isLinearEfficient_polyhedralFeasibleSet :
    IsLinearWeaklyEfficient polyhedralFeasibleSet stdCoordRows ![0, 2] ∧
      ¬ IsLinearEfficient polyhedralFeasibleSet stdCoordRows ![0, 2] := by
  have hmem : (![0, 2] : Fin 2 → ℝ) ∈ polyhedralFeasibleSet := by
    rw [mem_polyhedralFeasibleSet_iff]; norm_num
  have hw : (![1, 0] : Fin 2 → ℝ) ∈ Multiobjective.stdSimplexSet 2 := by
    rw [Multiobjective.mem_stdSimplexSet_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    simp [Fin.sum_univ_two]
  refine ⟨isLinearWeaklyEfficient_of_isMinOn_stdSimplexSet hmem hw fun x hx ↦ ?_, fun heff ↦ ?_⟩
  · rw [mem_polyhedralFeasibleSet_iff] at hx
    change Multiobjective.weightedObj ![1, 0] (linearObj stdCoordRows) ![0, 2] ≤
      Multiobjective.weightedObj ![1, 0] (linearObj stdCoordRows) x
    rw [linearObj_stdCoordRows]
    simp only [Multiobjective.weightedObj_fin_two, id_eq, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith [hx.1]
  · have hmem_pareto : (![0, 2] : Fin 2 → ℝ) ∈
        Multiobjective.paretoSet polyhedralFeasibleSet (linearObj stdCoordRows) :=
      Multiobjective.mem_paretoSet_iff.mpr (isLinearEfficient_iff.mp heff)
    rw [paretoSet_polyhedralFeasibleSet_eq] at hmem_pareto
    obtain ⟨t, -, ht_eq⟩ := hmem_pareto
    have ht0 : t = 0 := by simpa using congrFun ht_eq 0
    have ht1 : 1 - t = 2 := by simpa using congrFun ht_eq 1
    linarith

/-- Intended-domain joint non-vacuity witness for WSM necessity on a two-decision, two-objective
convex polyhedral linear MCDM problem with a continuum of distinct Pareto-efficient solutions. -/
theorem exists_convex_linear_mcdm_continuum_witness :
    ∃ (X : Set (Fin 2 → ℝ)) (c : Fin 2 → Fin 2 → ℝ),
      Convex ℝ X ∧
        Set.InjOn (fun t : ℝ ↦ (![t, 1 - t] : Fin 2 → ℝ)) (Set.Icc 0 1) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          IsLinearEfficient X c ![t, 1 - t] ∧
            ∃ w ∈ Multiobjective.stdSimplexSet 2,
              IsMinOn (linearWeightedSum w c) X ![t, 1 - t] := by
  refine ⟨polyhedralFeasibleSet, stdCoordRows, convex_polyhedralFeasibleSet, ?_, fun t ht ↦ ?_⟩
  · intro t₁ _ t₂ _ heq
    simpa using congrFun heq 0
  · have heff := isLinearEfficient_polyhedralFeasibleSet_segment ht
    exact ⟨heff, exists_stdSimplexSet_isMinOn_linearWeightedSum_of_isLinearEfficient
      (by decide : 0 < 2) convex_polyhedralFeasibleSet heff⟩

/-- Three-point non-convex feasible set `{![1, 5], ![5, 1], ![4, 4]} ⊆ ℝ^2` witnessing WSM
incompleteness without convexity. -/
def nonconvexFeasibleSet : Set (Fin 2 → ℝ) := {![1, 5], ![5, 1], ![4, 4]}

/-- `nonconvexFeasibleSet` is not convex in `ℝ^2` (the midpoint `![3, 3]` of `![1, 5]` and
`![5, 1]` lies outside `nonconvexFeasibleSet`). -/
theorem not_convex_nonconvexFeasibleSet : ¬ Convex ℝ nonconvexFeasibleSet := by
  intro hconv
  have h15 : (![1, 5] : Fin 2 → ℝ) ∈ nonconvexFeasibleSet := by simp [nonconvexFeasibleSet]
  have h51 : (![5, 1] : Fin 2 → ℝ) ∈ nonconvexFeasibleSet := by simp [nonconvexFeasibleSet]
  have hmid := hconv h15 h51 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [nonconvexFeasibleSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
  rcases hmid with h | h | h <;>
    { have h0 := congrFun h 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
      norm_num at h0 }

/-- On `nonconvexFeasibleSet`, `![4, 4]` is linear Pareto efficient for `stdCoordRows`. -/
theorem isLinearEfficient_nonconvexFeasibleSet :
    IsLinearEfficient nonconvexFeasibleSet stdCoordRows ![4, 4] := by
  rw [isLinearEfficient_iff, linearObj_stdCoordRows]
  exact Multiobjective.isEfficient_nonscalarizable_fin_two

/-- On `nonconvexFeasibleSet`, `![4, 4]` fails to minimize `linearWeightedSum w stdCoordRows` for
every weight vector `w ∈ Multiobjective.stdSimplexSet 2`. -/
theorem not_isMinOn_linearWeightedSum_nonconvexFeasibleSet :
    ∀ w ∈ Multiobjective.stdSimplexSet 2,
      ¬ IsMinOn (linearWeightedSum w stdCoordRows) nonconvexFeasibleSet ![4, 4] := by
  intro w hw
  rw [linearWeightedSum_eq_weightedObj, linearObj_stdCoordRows]
  exact Multiobjective.not_isMinOn_weightedObj_nonscalarizable_fin_two
    (Multiobjective.mem_stdSimplexSet_iff.mp hw).1 (exists_pos_of_mem_stdSimplexSet hw)

/-- Sharpness witness showing that convexity in WSM necessity cannot be dropped: there exists a
non-convex linear multi-criteria problem on `ℝ^2` with a Pareto-efficient solution minimizing no
simplex-weighted sum. -/
theorem exists_nonconvex_isLinearEfficient_not_stdSimplexSet_isMinOn :
    ∃ (X : Set (Fin 2 → ℝ)) (c : Fin 2 → Fin 2 → ℝ) (xStar : Fin 2 → ℝ),
      ¬ Convex ℝ X ∧ IsLinearEfficient X c xStar ∧
        ∀ w ∈ Multiobjective.stdSimplexSet 2, ¬ IsMinOn (linearWeightedSum w c) X xStar :=
  ⟨nonconvexFeasibleSet, stdCoordRows, ![4, 4], not_convex_nonconvexFeasibleSet,
    isLinearEfficient_nonconvexFeasibleSet, not_isMinOn_linearWeightedSum_nonconvexFeasibleSet⟩

end Papers.arxiv_2410_03931
