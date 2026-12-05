module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Yang, Trevor Hastie, "A Fast
   Coordinate Descent Method for High-Dimensional Non-Negative Least Squares using a Unified
   Sparse Regression Framework", arXiv:2410.03014 (v1), https://arxiv.org/abs/2410.03014.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.PolyhedralRegression.Basic
public import Mathlib.Analysis.Normed.Lp.WithLp

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Definitions for Unified Sparse Polyhedral Regression (arXiv:2410.03014v1)

Canonical definitions and `@[simp]`/`_def` APIs for James Yang and Trevor Hastie, *A Fast
Coordinate Descent Method for High-Dimensional Non-Negative Least Squares using a Unified Sparse
Regression Framework* (`arXiv:2410.03014v1`), stated on `Matrix`, `Set`, `Finset`, and `WithLp 2`:

- **Polyhedra, binding constraints, dimension, and hulls**: `polyhedronSet`, `BindsConstraint`,
  `BindsKConstraints`, `maxAffineSet`, `polyhedronDim`, `polyhedronHull`,
  `IsPolyhedronCombination`, `IsConvexCombinationCols`, `IsConicalCombinationCols`.
- **Least-squares objective and sparse regression models**: `l2NormSq`, `l1Norm`,
  `leastSquaresLoss`, `IsPolyhedralRegSol`, `IsNNLSSol`, `posSupport`, `IsBVLSSol`,
  `bvlsInteriorSupport`, `IsISLSSol`, `IsSLSSol`, `lassoLoss`, `IsLassoSol`, `nonzeroSupport`,
  `IsBoxLassoSol`, `boxLassoInteriorSupport`.
- **Coordinate descent and KKT quantities**: `bvlsGrad`, `bvlsViolation`, `bvlsInit`,
  `bvlsCoordUpdate`.

## Main declarations

- `Papers.arxiv_2410_03014.polyhedronSet`, `Papers.arxiv_2410_03014.BindsConstraint`,
  `Papers.arxiv_2410_03014.BindsKConstraints`, `Papers.arxiv_2410_03014.maxAffineSet`,
  `Papers.arxiv_2410_03014.polyhedronDim`, `Papers.arxiv_2410_03014.polyhedronHull`.
- `Papers.arxiv_2410_03014.leastSquaresLoss`, `Papers.arxiv_2410_03014.IsPolyhedralRegSol`,
  `Papers.arxiv_2410_03014.IsNNLSSol`, `Papers.arxiv_2410_03014.IsBVLSSol`,
  `Papers.arxiv_2410_03014.IsISLSSol`, `Papers.arxiv_2410_03014.IsSLSSol`,
  `Papers.arxiv_2410_03014.IsLassoSol`, `Papers.arxiv_2410_03014.IsBoxLassoSol`.
- `Papers.arxiv_2410_03014.bvlsGrad`, `Papers.arxiv_2410_03014.bvlsViolation`,
  `Papers.arxiv_2410_03014.bvlsInit`, `Papers.arxiv_2410_03014.bvlsCoordUpdate`.

## Source correspondence

- `theoretical.tex`, `\label{def:polyhedron}`: `polyhedronSet`, `BindsConstraint`,
  `BindsKConstraints`.
- `theoretical.tex`, `\label{def:polyhedron-dimension}`: `maxAffineSet`, `polyhedronDim`.
- `theoretical.tex`, `\label{def:hull}`: `polyhedronHull`, `IsPolyhedronCombination`.
- `theoretical.tex`, `\label{eq:polyhedral-regression}` and `\label{sec:theoretical:applications}`:
  `leastSquaresLoss`, `IsPolyhedralRegSol`, `IsNNLSSol`, `IsBVLSSol`, `IsISLSSol`, `IsSLSSol`,
  `lassoLoss`, `IsLassoSol`, `IsBoxLassoSol`.
- `algorithm.tex`, `\label{eq:violations}`:
  `bvlsGrad`, `bvlsViolation`, `bvlsInit`, `bvlsCoordUpdate`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Matrix
export PaperLib.Matrix (
  polyhedronBindingSet polyhedronBindingSet_def mem_polyhedronBindingSet_iff
  polyhedronMaxAffineSet polyhedronMaxAffineSet_def mem_polyhedronMaxAffineSet_iff
  polyhedronMaxAffineSet_subset_polyhedronBindingSet
  polyhedronDim polyhedronDim_def
  polyhedronHull polyhedronHull_def mem_polyhedronHull_iff
  polyhedronHull_of_nonempty mem_polyhedronHull_iff_of_nonempty polyhedronHull_of_empty
  convex_polyhedronHull isConvexPolyhedron_polyhedronHull isClosed_polyhedronHull
  exists_halfspacePolyhedron_eq_polyhedronHull
)
end Matrix

namespace Papers.arxiv_2410_03014

/-! ### Polyhedra, binding constraints, dimension, and hulls -/

section Polyhedra

/-- Half-space polyhedron `{x : p → ℝ | A *ᵥ x ≤ b}` represented by `A` and `b`. -/
def polyhedronSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ) : Set (p → ℝ) :=
  A.halfspacePolyhedron b

/-- Definitional equality for `polyhedronSet`. -/
lemma polyhedronSet_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ) :
    polyhedronSet A b = A.halfspacePolyhedron b :=
  rfl

/-- Membership characterization for `polyhedronSet`. -/
@[simp, grind =]
lemma mem_polyhedronSet_iff {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ}
    {x : p → ℝ} :
    x ∈ polyhedronSet A b ↔ A *ᵥ x ≤ b :=
  Iff.rfl

/-- Predicate asserting that `x` binds the `i`-th constraint `(A *ᵥ x) i = b i`. -/
def BindsConstraint {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ)
    (x : p → ℝ) (i : m) : Prop :=
  i ∈ A.polyhedronBindingSet b x

/-- Definitional equality for `BindsConstraint`. -/
lemma bindsConstraint_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ)
    (x : p → ℝ) (i : m) :
    BindsConstraint A b x i = (i ∈ A.polyhedronBindingSet b x) :=
  rfl

/-- Equivalence characterization for `BindsConstraint`. -/
@[simp, grind =]
lemma bindsConstraint_iff {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ}
    {x : p → ℝ} {i : m} :
    BindsConstraint A b x i ↔ (A *ᵥ x) i = b i :=
  Iff.rfl

/-- Predicate asserting that `x` binds at least `k` constraints of `(A, b)`, i.e. there exists
a `Finset m` of cardinality `k` whose elements are bound by `x`. -/
def BindsKConstraints {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ)
    (x : p → ℝ) (k : ℕ) : Prop :=
  ∃ S : Finset m, S.card = k ∧ ∀ i ∈ S, BindsConstraint A b x i

/-- Definitional equality for `BindsKConstraints`. -/
lemma bindsKConstraints_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ)
    (x : p → ℝ) (k : ℕ) :
    BindsKConstraints A b x k = (∃ S : Finset m, S.card = k ∧ ∀ i ∈ S, BindsConstraint A b x i) :=
  rfl

/-- Equivalence characterization for `BindsKConstraints`. -/
@[simp, grind =]
lemma bindsKConstraints_iff {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ}
    {x : p → ℝ} {k : ℕ} :
    BindsKConstraints A b x k ↔ ∃ S : Finset m, S.card = k ∧ ∀ i ∈ S, (A *ᵥ x) i = b i :=
  Iff.rfl

/-- Maximal affine constraint set `S(A, b) = {i | ∀ x ∈ polyhedronSet A b, (A *ᵥ x) i = b i}`. -/
def maxAffineSet {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ) : Set m :=
  A.polyhedronMaxAffineSet b

/-- Definitional equality for `maxAffineSet`. -/
lemma maxAffineSet_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ) :
    maxAffineSet A b = A.polyhedronMaxAffineSet b :=
  rfl

/-- Membership characterization for `maxAffineSet`. -/
@[simp, grind =]
lemma mem_maxAffineSet_iff {m p : Type*} [Fintype p] {A : Matrix m p ℝ} {b : m → ℝ} {i : m} :
    i ∈ maxAffineSet A b ↔ ∀ x ∈ polyhedronSet A b, (A *ᵥ x) i = b i :=
  Iff.rfl

/-- Polyhedral dimension `Fintype.card p - rank A_S` of `(A, b)`. -/
noncomputable def polyhedronDim {m p : Type*} [Fintype p]
    (A : Matrix m p ℝ) (b : m → ℝ) : ℕ :=
  A.polyhedronDim b

/-- Definitional equality for `polyhedronDim`. -/
lemma polyhedronDim_def {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ) :
    polyhedronDim A b = A.polyhedronDim b :=
  rfl

/-- Unfolding formula for `polyhedronDim` in terms of `Fintype.card p` and the rank of the
maximal affine row submatrix. -/
lemma polyhedronDim_eq {m p : Type*} [Fintype p] (A : Matrix m p ℝ) (b : m → ℝ) :
    polyhedronDim A b =
      Fintype.card p - (A.submatrix (Subtype.val : maxAffineSet A b → m) id).rank :=
  rfl

/-- The `P`-hull of `Q`: `{Q *ᵥ w | w ∈ polyhedronSet A b}` when `polyhedronSet A b` is nonempty,
and `Set.univ` when `polyhedronSet A b` is empty. -/
noncomputable def polyhedronHull {m n p : Type*} [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ) : Set (n → ℝ) :=
  Matrix.polyhedronHull Q A b

/-- Definitional equality for `polyhedronHull`. -/
lemma polyhedronHull_def {m n p : Type*} [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ) :
    polyhedronHull Q A b = Matrix.polyhedronHull Q A b :=
  rfl

/-- Membership characterization for `polyhedronHull`. -/
@[simp, grind =]
lemma mem_polyhedronHull_iff {m n p : Type*} [Fintype p]
    {Q : Matrix n p ℝ} {A : Matrix m p ℝ} {b : m → ℝ} {x : n → ℝ} :
    x ∈ polyhedronHull Q A b ↔
      ((polyhedronSet A b).Nonempty → ∃ w ∈ polyhedronSet A b, Q *ᵥ w = x) :=
  Matrix.mem_polyhedronHull_iff

/-- Membership characterization for `polyhedronHull` when `polyhedronSet A b` is nonempty. -/
lemma mem_polyhedronHull_iff_of_nonempty {m n p : Type*} [Fintype p]
    {Q : Matrix n p ℝ} {A : Matrix m p ℝ} {b : m → ℝ}
    (hne : (polyhedronSet A b).Nonempty) {x : n → ℝ} :
    x ∈ polyhedronHull Q A b ↔ ∃ w ∈ polyhedronSet A b, Q *ᵥ w = x :=
  Matrix.mem_polyhedronHull_iff_of_nonempty hne

/-- Set equality for `polyhedronHull` when `polyhedronSet A b` is nonempty. -/
lemma polyhedronHull_of_nonempty {m n p : Type*} [Fintype p]
    (Q : Matrix n p ℝ) {A : Matrix m p ℝ} {b : m → ℝ}
    (hne : (polyhedronSet A b).Nonempty) :
    polyhedronHull Q A b = {x | ∃ w ∈ polyhedronSet A b, Q *ᵥ w = x} :=
  Matrix.polyhedronHull_of_nonempty Q hne

/-- Set equality for `polyhedronHull` when `polyhedronSet A b` is empty. -/
@[simp]
lemma polyhedronHull_of_empty {m n p : Type*} [Fintype p]
    (Q : Matrix n p ℝ) {A : Matrix m p ℝ} {b : m → ℝ}
    (hempty : polyhedronSet A b = ∅) :
    polyhedronHull Q A b = Set.univ :=
  Matrix.polyhedronHull_of_empty Q hempty

/-- Predicate asserting that `x` is a `P`-combination of `Q` with witness
`w ∈ polyhedronSet A b`. -/
def IsPolyhedronCombination {m n p : Type*} [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ) (x : n → ℝ) (w : p → ℝ) : Prop :=
  w ∈ polyhedronSet A b ∧ Q *ᵥ w = x

/-- Definitional equality for `IsPolyhedronCombination`. -/
lemma isPolyhedronCombination_def {m n p : Type*} [Fintype p]
    (Q : Matrix n p ℝ) (A : Matrix m p ℝ) (b : m → ℝ) (x : n → ℝ) (w : p → ℝ) :
    IsPolyhedronCombination Q A b x w = (w ∈ polyhedronSet A b ∧ Q *ᵥ w = x) :=
  rfl

/-- Equivalence characterization for `IsPolyhedronCombination`. -/
@[simp, grind =]
lemma isPolyhedronCombination_iff {m n p : Type*} [Fintype p]
    {Q : Matrix n p ℝ} {A : Matrix m p ℝ} {b : m → ℝ} {x : n → ℝ} {w : p → ℝ} :
    IsPolyhedronCombination Q A b x w ↔ w ∈ polyhedronSet A b ∧ Q *ᵥ w = x :=
  Iff.rfl

/-- Predicate asserting that `x` is a convex combination of the columns of `Q`. -/
def IsConvexCombinationCols {n p : Type*} [Fintype p] (Q : Matrix n p ℝ) (x : n → ℝ) : Prop :=
  ∃ w : p → ℝ, 0 ≤ w ∧ (∑ j : p, w j = 1) ∧ Q *ᵥ w = x

/-- Definitional equality for `IsConvexCombinationCols`. -/
lemma isConvexCombinationCols_def {n p : Type*} [Fintype p] (Q : Matrix n p ℝ) (x : n → ℝ) :
    IsConvexCombinationCols Q x = (∃ w : p → ℝ, 0 ≤ w ∧ (∑ j : p, w j = 1) ∧ Q *ᵥ w = x) :=
  rfl

/-- Equivalence characterization for `IsConvexCombinationCols`. -/
@[simp, grind =]
lemma isConvexCombinationCols_iff {n p : Type*} [Fintype p] {Q : Matrix n p ℝ} {x : n → ℝ} :
    IsConvexCombinationCols Q x ↔ ∃ w : p → ℝ, 0 ≤ w ∧ (∑ j : p, w j = 1) ∧ Q *ᵥ w = x :=
  Iff.rfl

/-- Predicate asserting that `x` is a conical combination of the columns of `Q`. -/
def IsConicalCombinationCols {n p : Type*} [Fintype p] (Q : Matrix n p ℝ) (x : n → ℝ) : Prop :=
  ∃ w : p → ℝ, 0 ≤ w ∧ Q *ᵥ w = x

/-- Definitional equality for `IsConicalCombinationCols`. -/
lemma isConicalCombinationCols_def {n p : Type*} [Fintype p] (Q : Matrix n p ℝ) (x : n → ℝ) :
    IsConicalCombinationCols Q x = (∃ w : p → ℝ, 0 ≤ w ∧ Q *ᵥ w = x) :=
  rfl

/-- Equivalence characterization for `IsConicalCombinationCols`. -/
@[simp, grind =]
lemma isConicalCombinationCols_iff {n p : Type*} [Fintype p] {Q : Matrix n p ℝ} {x : n → ℝ} :
    IsConicalCombinationCols Q x ↔ ∃ w : p → ℝ, 0 ≤ w ∧ Q *ᵥ w = x :=
  Iff.rfl

end Polyhedra

/-! ### Least-squares objectives and sparse regression models -/

section SparseModels

/-- Squared Euclidean $\ell_2$ norm `‖WithLp.toLp 2 v‖ ^ 2` of `v : n → ℝ`. -/
noncomputable def l2NormSq {n : Type*} [Fintype n] (v : n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 v‖ ^ 2

/-- Definitional equality for `l2NormSq`. -/
lemma l2NormSq_def {n : Type*} [Fintype n] (v : n → ℝ) :
    l2NormSq v = ‖WithLp.toLp 2 v‖ ^ 2 :=
  rfl

/-- Expansion of `l2NormSq v` as the coordinate sum `∑ i : n, v i ^ 2`. -/
@[simp, grind =]
lemma l2NormSq_eq_sum {n : Type*} [Fintype n] (v : n → ℝ) :
    l2NormSq v = ∑ i : n, v i ^ 2 := by
  rw [l2NormSq, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]

/-- Coordinate $\ell_1$ norm `∑ j : p, |v j|` of `v : p → ℝ`. -/
def l1Norm {p : Type*} [Fintype p] (v : p → ℝ) : ℝ :=
  ∑ j : p, |v j|

/-- Definitional equality for `l1Norm`. -/
lemma l1Norm_def {p : Type*} [Fintype p] (v : p → ℝ) :
    l1Norm v = ∑ j : p, |v j| :=
  rfl

/-- Evaluation of `l1Norm` as a finite sum of absolute values. -/
@[simp, grind =]
lemma l1Norm_apply {p : Type*} [Fintype p] (v : p → ℝ) :
    l1Norm v = ∑ j : p, |v j| :=
  rfl

/-- Half squared-error least-squares loss `(1 / 2) * ‖y - X *ᵥ β‖₂^2`. -/
noncomputable def leastSquaresLoss {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) : ℝ :=
  (1 / 2 : ℝ) * l2NormSq (y - X *ᵥ β)

/-- Definitional equality for `leastSquaresLoss`. -/
lemma leastSquaresLoss_def {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) :
    leastSquaresLoss X y β = (1 / 2 : ℝ) * l2NormSq (y - X *ᵥ β) :=
  rfl

/-- Coordinatewise sum expansion of `leastSquaresLoss X y β`. -/
@[simp, grind =]
lemma leastSquaresLoss_apply {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) :
    leastSquaresLoss X y β = (1 / 2 : ℝ) * ∑ i : n, (y i - (X *ᵥ β) i) ^ 2 := by
  rw [leastSquaresLoss, l2NormSq_eq_sum]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rfl

/-- Bridge lemma expressing `leastSquaresLoss X y β` via `WithLp.toLp 2`. -/
lemma leastSquaresLoss_eq_withLp {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) :
    leastSquaresLoss X y β = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - X *ᵥ β)‖ ^ 2 :=
  rfl

/-- Optimal solution predicate for polyhedron-constrained least squares over
`polyhedronSet A b`. -/
def IsPolyhedralRegSol {m n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (A : Matrix m p ℝ) (b : m → ℝ) (βhat : p → ℝ) : Prop :=
  βhat ∈ polyhedronSet A b ∧
    ∀ β ∈ polyhedronSet A b, leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β

/-- Definitional equality for `IsPolyhedralRegSol`. -/
lemma isPolyhedralRegSol_def {m n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (A : Matrix m p ℝ) (b : m → ℝ) (βhat : p → ℝ) :
    IsPolyhedralRegSol X y A b βhat =
      (βhat ∈ polyhedronSet A b ∧
        ∀ β ∈ polyhedronSet A b, leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β) :=
  rfl

/-- Equivalence characterization for `IsPolyhedralRegSol`. -/
@[simp, grind =]
lemma isPolyhedralRegSol_iff {m n p : Type*} [Fintype n] [Fintype p]
    {X : Matrix n p ℝ} {y : n → ℝ} {A : Matrix m p ℝ} {b : m → ℝ} {βhat : p → ℝ} :
    IsPolyhedralRegSol X y A b βhat ↔
      βhat ∈ polyhedronSet A b ∧
        ∀ β ∈ polyhedronSet A b, leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β :=
  Iff.rfl

/-- Optimal solution predicate for non-negative least squares (NNLS). -/
def IsNNLSSol {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (βhat : p → ℝ) : Prop :=
  0 ≤ βhat ∧ ∀ β : p → ℝ, 0 ≤ β → leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β

/-- Definitional equality for `IsNNLSSol`. -/
lemma isNNLSSol_def {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (βhat : p → ℝ) :
    IsNNLSSol X y βhat =
      (0 ≤ βhat ∧ ∀ β : p → ℝ, 0 ≤ β → leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β) :=
  rfl

/-- Equivalence characterization for `IsNNLSSol`. -/
@[simp, grind =]
lemma isNNLSSol_iff {n p : Type*} [Fintype n] [Fintype p]
    {X : Matrix n p ℝ} {y : n → ℝ} {βhat : p → ℝ} :
    IsNNLSSol X y βhat ↔
      0 ≤ βhat ∧ ∀ β : p → ℝ, 0 ≤ β → leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β :=
  Iff.rfl

/-- Finset of strictly positive coordinates `{j | 0 < β j}`. -/
noncomputable def posSupport {p : Type*} [Fintype p] (β : p → ℝ) : Finset p :=
  let _ := Classical.propDecidable
  Finset.univ.filter (fun j ↦ 0 < β j)

/-- Definitional equality for `posSupport`. -/
lemma posSupport_def {p : Type*} [Fintype p] (β : p → ℝ) :
    posSupport β =
      let _ := Classical.propDecidable
      Finset.univ.filter (fun j ↦ 0 < β j) :=
  rfl

/-- Membership characterization for `posSupport`. -/
@[simp, grind =]
lemma mem_posSupport_iff {p : Type*} [Fintype p] {β : p → ℝ} {j : p} :
    j ∈ posSupport β ↔ 0 < β j := by
  classical
  simp [posSupport]

/-- Optimal solution predicate for bounded-variable least squares (BVLS) on `[ℓ, u]`. -/
def IsBVLSSol {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u βhat : p → ℝ) : Prop :=
  (ℓ ≤ βhat ∧ βhat ≤ u) ∧
    ∀ β : p → ℝ, ℓ ≤ β → β ≤ u → leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β

/-- Definitional equality for `IsBVLSSol`. -/
lemma isBVLSSol_def {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u βhat : p → ℝ) :
    IsBVLSSol X y ℓ u βhat =
      ((ℓ ≤ βhat ∧ βhat ≤ u) ∧
        ∀ β : p → ℝ, ℓ ≤ β → β ≤ u → leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β) :=
  rfl

/-- Equivalence characterization for `IsBVLSSol`. -/
@[simp, grind =]
lemma isBVLSSol_iff {n p : Type*} [Fintype n] [Fintype p]
    {X : Matrix n p ℝ} {y : n → ℝ} {ℓ u βhat : p → ℝ} :
    IsBVLSSol X y ℓ u βhat ↔
      (ℓ ≤ βhat ∧ βhat ≤ u) ∧
        ∀ β : p → ℝ, ℓ ≤ β → β ≤ u → leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β :=
  Iff.rfl

/-- Finset of coordinates strictly between lower and upper bounds `{j | ℓ j < β j ∧ β j < u j}`. -/
noncomputable def bvlsInteriorSupport {p : Type*} [Fintype p] (ℓ u β : p → ℝ) : Finset p :=
  let _ := Classical.propDecidable
  Finset.univ.filter (fun j ↦ ℓ j < β j ∧ β j < u j)

/-- Definitional equality for `bvlsInteriorSupport`. -/
lemma bvlsInteriorSupport_def {p : Type*} [Fintype p] (ℓ u β : p → ℝ) :
    bvlsInteriorSupport ℓ u β =
      let _ := Classical.propDecidable
      Finset.univ.filter (fun j ↦ ℓ j < β j ∧ β j < u j) :=
  rfl

/-- Membership characterization for `bvlsInteriorSupport`. -/
@[simp, grind =]
lemma mem_bvlsInteriorSupport_iff {p : Type*} [Fintype p] {ℓ u β : p → ℝ} {j : p} :
    j ∈ bvlsInteriorSupport ℓ u β ↔ ℓ j < β j ∧ β j < u j := by
  classical
  simp [bvlsInteriorSupport]

/-- Optimal solution predicate for inequality-simplex constrained least squares (ISLS). -/
def IsISLSSol {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (C : ℝ) (βhat : p → ℝ) : Prop :=
  (0 ≤ βhat ∧ ∑ j : p, βhat j ≤ C) ∧
    ∀ β : p → ℝ, 0 ≤ β → ∑ j : p, β j ≤ C → leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β

/-- Definitional equality for `IsISLSSol`. -/
lemma isISLSSol_def {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (C : ℝ) (βhat : p → ℝ) :
    IsISLSSol X y C βhat =
      ((0 ≤ βhat ∧ ∑ j : p, βhat j ≤ C) ∧
        ∀ β : p → ℝ, 0 ≤ β → ∑ j : p, β j ≤ C →
          leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β) :=
  rfl

/-- Equivalence characterization for `IsISLSSol`. -/
@[simp, grind =]
lemma isISLSSol_iff {n p : Type*} [Fintype n] [Fintype p]
    {X : Matrix n p ℝ} {y : n → ℝ} {C : ℝ} {βhat : p → ℝ} :
    IsISLSSol X y C βhat ↔
      (0 ≤ βhat ∧ ∑ j : p, βhat j ≤ C) ∧
        ∀ β : p → ℝ, 0 ≤ β → ∑ j : p, β j ≤ C →
          leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β :=
  Iff.rfl

/-- Optimal solution predicate for simplex constrained least squares (SLS). -/
def IsSLSSol {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (C : ℝ) (βhat : p → ℝ) : Prop :=
  (0 ≤ βhat ∧ ∑ j : p, βhat j = C) ∧
    ∀ β : p → ℝ, 0 ≤ β → ∑ j : p, β j = C → leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β

/-- Definitional equality for `IsSLSSol`. -/
lemma isSLSSol_def {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (C : ℝ) (βhat : p → ℝ) :
    IsSLSSol X y C βhat =
      ((0 ≤ βhat ∧ ∑ j : p, βhat j = C) ∧
        ∀ β : p → ℝ, 0 ≤ β → ∑ j : p, β j = C →
          leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β) :=
  rfl

/-- Equivalence characterization for `IsSLSSol`. -/
@[simp, grind =]
lemma isSLSSol_iff {n p : Type*} [Fintype n] [Fintype p]
    {X : Matrix n p ℝ} {y : n → ℝ} {C : ℝ} {βhat : p → ℝ} :
    IsSLSSol X y C βhat ↔
      (0 ≤ βhat ∧ ∑ j : p, βhat j = C) ∧
        ∀ β : p → ℝ, 0 ≤ β → ∑ j : p, β j = C →
          leastSquaresLoss X y βhat ≤ leastSquaresLoss X y β :=
  Iff.rfl

/-- Penalized lasso objective `(1 / 2) * ‖y - X *ᵥ β‖₂^2 + lam * ‖β‖₁`. -/
noncomputable def lassoLoss {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (lam : ℝ) (β : p → ℝ) : ℝ :=
  leastSquaresLoss X y β + lam * l1Norm β

/-- Definitional equality for `lassoLoss`. -/
lemma lassoLoss_def {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (lam : ℝ) (β : p → ℝ) :
    lassoLoss X y lam β = leastSquaresLoss X y β + lam * l1Norm β :=
  rfl

/-- Evaluation of `lassoLoss`. -/
@[simp, grind =]
lemma lassoLoss_apply {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (lam : ℝ) (β : p → ℝ) :
    lassoLoss X y lam β = leastSquaresLoss X y β + lam * ∑ j : p, |β j| :=
  rfl

/-- Optimal solution predicate for unconstrained $\ell_1$-penalized lasso. -/
def IsLassoSol {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (lam : ℝ) (βhat : p → ℝ) : Prop :=
  ∀ β : p → ℝ, lassoLoss X y lam βhat ≤ lassoLoss X y lam β

/-- Definitional equality for `IsLassoSol`. -/
lemma isLassoSol_def {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (lam : ℝ) (βhat : p → ℝ) :
    IsLassoSol X y lam βhat = (∀ β : p → ℝ, lassoLoss X y lam βhat ≤ lassoLoss X y lam β) :=
  rfl

/-- Equivalence characterization for `IsLassoSol`. -/
@[simp, grind =]
lemma isLassoSol_iff {n p : Type*} [Fintype n] [Fintype p]
    {X : Matrix n p ℝ} {y : n → ℝ} {lam : ℝ} {βhat : p → ℝ} :
    IsLassoSol X y lam βhat ↔ ∀ β : p → ℝ, lassoLoss X y lam βhat ≤ lassoLoss X y lam β :=
  Iff.rfl

/-- Finset of nonzero coordinates `{j | β j ≠ 0}`. -/
noncomputable def nonzeroSupport {p : Type*} [Fintype p] (β : p → ℝ) : Finset p :=
  let _ := Classical.propDecidable
  Finset.univ.filter (fun j ↦ β j ≠ 0)

/-- Definitional equality for `nonzeroSupport`. -/
lemma nonzeroSupport_def {p : Type*} [Fintype p] (β : p → ℝ) :
    nonzeroSupport β =
      let _ := Classical.propDecidable
      Finset.univ.filter (fun j ↦ β j ≠ 0) :=
  rfl

/-- Membership characterization for `nonzeroSupport`. -/
@[simp, grind =]
lemma mem_nonzeroSupport_iff {p : Type*} [Fintype p] {β : p → ℝ} {j : p} :
    j ∈ nonzeroSupport β ↔ β j ≠ 0 := by
  classical
  simp [nonzeroSupport]

/-- Optimal solution predicate for box-constrained lasso on `[ℓ, u]`. -/
def IsBoxLassoSol {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u : p → ℝ) (lam : ℝ) (βhat : p → ℝ) : Prop :=
  (ℓ ≤ βhat ∧ βhat ≤ u) ∧ ∀ β : p → ℝ, ℓ ≤ β → β ≤ u → lassoLoss X y lam βhat ≤ lassoLoss X y lam β

/-- Definitional equality for `IsBoxLassoSol`. -/
lemma isBoxLassoSol_def {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u : p → ℝ) (lam : ℝ) (βhat : p → ℝ) :
    IsBoxLassoSol X y ℓ u lam βhat =
      ((ℓ ≤ βhat ∧ βhat ≤ u) ∧
        ∀ β : p → ℝ, ℓ ≤ β → β ≤ u → lassoLoss X y lam βhat ≤ lassoLoss X y lam β) :=
  rfl

/-- Equivalence characterization for `IsBoxLassoSol`. -/
@[simp, grind =]
lemma isBoxLassoSol_iff {n p : Type*} [Fintype n] [Fintype p]
    {X : Matrix n p ℝ} {y : n → ℝ} {ℓ u : p → ℝ} {lam : ℝ} {βhat : p → ℝ} :
    IsBoxLassoSol X y ℓ u lam βhat ↔
      (ℓ ≤ βhat ∧ βhat ≤ u) ∧
        ∀ β : p → ℝ, ℓ ≤ β → β ≤ u → lassoLoss X y lam βhat ≤ lassoLoss X y lam β :=
  Iff.rfl

/-- Finset of nonzero, strictly interior coordinates `{j | β j ≠ 0 ∧ ℓ j < β j ∧ β j < u j}`. -/
noncomputable def boxLassoInteriorSupport {p : Type*} [Fintype p]
    (ℓ u β : p → ℝ) : Finset p :=
  let _ := Classical.propDecidable
  Finset.univ.filter (fun j ↦ β j ≠ 0 ∧ ℓ j < β j ∧ β j < u j)

/-- Definitional equality for `boxLassoInteriorSupport`. -/
lemma boxLassoInteriorSupport_def {p : Type*} [Fintype p] (ℓ u β : p → ℝ) :
    boxLassoInteriorSupport ℓ u β =
      let _ := Classical.propDecidable
      Finset.univ.filter (fun j ↦ β j ≠ 0 ∧ ℓ j < β j ∧ β j < u j) :=
  rfl

/-- Membership characterization for `boxLassoInteriorSupport`. -/
@[simp, grind =]
lemma mem_boxLassoInteriorSupport_iff {p : Type*} [Fintype p] {ℓ u β : p → ℝ} {j : p} :
    j ∈ boxLassoInteriorSupport ℓ u β ↔ β j ≠ 0 ∧ ℓ j < β j ∧ β j < u j := by
  classical
  simp [boxLassoInteriorSupport]

end SparseModels

/-! ### Coordinate descent and KKT quantities -/

section CoordinateDescent

/-- Gradient `-Xᵀ *ᵥ (y - X *ᵥ β)` of `leastSquaresLoss X y` at `β`. -/
def bvlsGrad {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) : p → ℝ :=
  -(Xᵀ *ᵥ (y - X *ᵥ β))

/-- Definitional equality for `bvlsGrad`. -/
lemma bvlsGrad_def {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) :
    bvlsGrad X y β = -(Xᵀ *ᵥ (y - X *ᵥ β)) :=
  rfl

/-- Coordinate evaluation of `bvlsGrad X y β`. -/
@[simp, grind =]
lemma bvlsGrad_apply {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (β : p → ℝ) (i : p) :
    bvlsGrad X y β i = -∑ j : n, X j i * (y j - (X *ᵥ β) j) := by
  simp [bvlsGrad, Matrix.mulVec, dotProduct]

/-- KKT violation `(∂ᵢ f(β))₋ 𝟙_{βᵢ < uᵢ} + (∂ᵢ f(β))₊ 𝟙_{βᵢ > ℓᵢ}` for coordinate `i`. -/
noncomputable def bvlsViolation {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u β : p → ℝ) (i : p) : ℝ :=
  let _ := Classical.propDecidable
  (if β i < u i then max (-bvlsGrad X y β i) 0 else 0) +
    (if ℓ i < β i then max (bvlsGrad X y β i) 0 else 0)

/-- Definitional equality for `bvlsViolation`. -/
lemma bvlsViolation_def {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u β : p → ℝ) (i : p) :
    bvlsViolation X y ℓ u β i =
      let _ := Classical.propDecidable
      (if β i < u i then max (-bvlsGrad X y β i) 0 else 0) +
        (if ℓ i < β i then max (bvlsGrad X y β i) 0 else 0) :=
  rfl

/-- Every coordinate KKT violation `bvlsViolation X y ℓ u β i` is nonnegative. -/
lemma bvlsViolation_nonneg {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u β : p → ℝ) (i : p) :
    0 ≤ bvlsViolation X y ℓ u β i := by
  classical
  dsimp only [bvlsViolation]
  split_ifs <;> positivity

/-- Vanishing of `bvlsViolation X y ℓ u β i` is equivalent to the directional dual-feasibility
conditions at coordinate `i`. -/
@[simp, grind =]
lemma bvlsViolation_eq_zero_iff {n p : Type*} [Fintype n] [Fintype p]
    {X : Matrix n p ℝ} {y : n → ℝ} {ℓ u β : p → ℝ} {i : p} :
    bvlsViolation X y ℓ u β i = 0 ↔
      (β i < u i → 0 ≤ bvlsGrad X y β i) ∧ (ℓ i < β i → bvlsGrad X y β i ≤ 0) := by
  classical
  rw [bvlsViolation_def, add_eq_zero_iff_of_nonneg (by split_ifs <;> positivity)
    (by split_ifs <;> positivity)]
  by_cases h1 : β i < u i <;> by_cases h2 : ℓ i < β i <;>
    simp [h1, h2]

/-- Vertex initialization `β₀ i = if |ℓ i| < |u i| then ℓ i else u i` for BVLS. -/
noncomputable def bvlsInit {p : Type*} (ℓ u : p → ℝ) : p → ℝ :=
  fun i ↦ if |ℓ i| < |u i| then ℓ i else u i

/-- Definitional equality for `bvlsInit`. -/
lemma bvlsInit_def {p : Type*} (ℓ u : p → ℝ) :
    bvlsInit ℓ u = fun i ↦ if |ℓ i| < |u i| then ℓ i else u i :=
  rfl

/-- Coordinate evaluation of `bvlsInit`. -/
@[simp, grind =]
lemma bvlsInit_apply {p : Type*} (ℓ u : p → ℝ) (i : p) :
    bvlsInit ℓ u i = if |ℓ i| < |u i| then ℓ i else u i :=
  rfl

/-- Exact single-coordinate BVLS update minimizing
`t ↦ leastSquaresLoss X y (Function.update β k t)` over `t ∈ [ℓ k, u k]`. -/
noncomputable def bvlsCoordUpdate {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u β : p → ℝ) (k : p) : ℝ :=
  let d := ∑ i : n, X i k ^ 2
  if d = 0 then ℓ k else max (ℓ k) (min (u k) (β k - bvlsGrad X y β k / d))

/-- Definitional equality for `bvlsCoordUpdate`. -/
lemma bvlsCoordUpdate_def {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u β : p → ℝ) (k : p) :
    bvlsCoordUpdate X y ℓ u β k =
      let d := ∑ i : n, X i k ^ 2
      if d = 0 then ℓ k else max (ℓ k) (min (u k) (β k - bvlsGrad X y β k / d)) :=
  rfl

/-- Evaluation lemma for `bvlsCoordUpdate`. -/
@[simp, grind =]
lemma bvlsCoordUpdate_apply {n p : Type*} [Fintype n] [Fintype p]
    (X : Matrix n p ℝ) (y : n → ℝ) (ℓ u β : p → ℝ) (k : p) :
    bvlsCoordUpdate X y ℓ u β k =
      let d := ∑ i : n, X i k ^ 2
      if d = 0 then ℓ k else max (ℓ k) (min (u k) (β k - bvlsGrad X y β k / d)) :=
  rfl

end CoordinateDescent

end Papers.arxiv_2410_03014
