/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hoon Hong and Ezra Nance, "Almost Bijective Parametrization of 3 x 3 Copositive Matrices",
arXiv:2401.06023v2 (2024-01-11), https://arxiv.org/abs/2401.06023. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Copositive Matrix Carriers and Symmetric Matrix Constructors

Canonical definitions and geometric carriers from Hoon Hong and Ezra Nance,
*Almost Bijective Parametrization of $3 \times 3$ Copositive Matrices* (`arXiv:2401.06023v2`,
2024-01-11):

* General matrix copositivity `IsCopositive` and the copositive matrix cone
  `copositiveMatrices` ($\mathcal{CF}_n$).
* The $3 \times 3$ unit-diagonal copositive slice `unitDiagCopositiveMatrices3`
  ($\widehat{\mathcal{CF}}_3$) and its curved relative-boundary pieces `curvedBoundary3` and
  `curvedBoundaryOpen3`.
* The standard $2$-simplex `stdSimplex3` ($\Delta_3$), the pairwise-sum cone `pairwiseSumCone3`
  ($\mathrm{cone}\{e_1+e_2, e_1+e_3, e_2+e_3\}$), and the pairwise-sum simplex
  `pairwiseSumSimplex3`.
* Explicit $2 \times 2$ and $3 \times 3$ symmetric matrix constructors `symmMatrix2`, `symmMatrix3`,
  and `unitDiagSymm3`.

## Main declarations

* `Papers.arxiv_2401_06023.IsCopositive`,
  `Papers.arxiv_2401_06023.copositiveMatrices`,
  `Papers.arxiv_2401_06023.unitDiagCopositiveMatrices3`,
  `Papers.arxiv_2401_06023.curvedBoundary3`,
  `Papers.arxiv_2401_06023.curvedBoundaryOpen3`.
* `Papers.arxiv_2401_06023.stdSimplex3`,
  `Papers.arxiv_2401_06023.pairwiseSumBasis`,
  `Papers.arxiv_2401_06023.pairwiseSumCone3`,
  `Papers.arxiv_2401_06023.pairwiseSumConeBoundarySpans3`,
  `Papers.arxiv_2401_06023.pairwiseSumSimplex3`.
* `Papers.arxiv_2401_06023.symmMatrix2`, `Papers.arxiv_2401_06023.symmMatrix3`,
  `Papers.arxiv_2401_06023.unitDiagSymm3`,
  `Papers.arxiv_2401_06023.dotProduct_symmMatrix3_mulVec`.

## Source correspondence

Read against `paper.tex` (`arXiv:2401.06023v2`, 2024-01-11):

* Section 1, Definition 1–2 (`paper.tex:59-67`): `IsCopositive`, `copositiveMatrices`.
* Section 2, Definition 3 (`paper.tex:119-130`): `unitDiagCopositiveMatrices3`.
* Section 3 (`paper.tex:215-217`, `383-386`, `438-464`):
  `curvedBoundary3`, `curvedBoundaryOpen3`, `pairwiseSumCone3`, `pairwiseSumConeBoundarySpans3`.
* Section 4 (`paper.tex:587-595`, `650-661`): `stdSimplex3`, `pairwiseSumSimplex3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_06023

open scoped Matrix

/-! ### Copositive matrix predicates and slices -/

/-- A square real matrix `A` is *copositive* if it is symmetric (`Aᵀ = A`) and satisfies
`0 ≤ x ⬝ᵥ (A *ᵥ x)` for every coordinatewise nonnegative vector `x`. -/
def IsCopositive {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : Prop :=
  A.IsSymm ∧ ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ dotProduct x (A *ᵥ x)

/-- Definitional formula for `IsCopositive`. -/
theorem isCopositive_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    IsCopositive A ↔ A.IsSymm ∧ ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ dotProduct x (A *ᵥ x) :=
  Iff.rfl

/-- Characterization of `IsCopositive`. -/
@[simp, grind =] theorem isCopositive_iff {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} :
    IsCopositive A ↔ A.IsSymm ∧ ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ dotProduct x (A *ᵥ x) :=
  Iff.rfl

/-- Symmetry extracted from `IsCopositive`. -/
theorem IsCopositive.isSymm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsCopositive A) : A.IsSymm := hA.1

/-- Nonnegativity of the quadratic form on the nonnegative orthant. -/
theorem IsCopositive.dotProduct_mulVec_nonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : IsCopositive A) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ dotProduct x (A *ᵥ x) :=
  hA.2 x hx

/-- Positive semidefinite real matrices are copositive. -/
theorem isCopositive_of_posSemidef {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) : IsCopositive A :=
  ⟨Matrix.isHermitian_iff_isSymm.mp hA.isHermitian,
    fun x _ ↦ by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg x⟩

/-- The cone $\mathcal{CF}_n$ of $n \times n$ real copositive matrices. -/
def copositiveMatrices (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | IsCopositive A}

/-- Definitional formula for `copositiveMatrices`. -/
theorem copositiveMatrices_def (n : ℕ) :
    copositiveMatrices n = {A : Matrix (Fin n) (Fin n) ℝ | IsCopositive A} := by rfl

/-- Membership characterization for `copositiveMatrices`. -/
@[simp, grind =] theorem mem_copositiveMatrices_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ copositiveMatrices n ↔ IsCopositive A := Iff.rfl

/-- The unit-diagonal $3 \times 3$ copositive slice $\widehat{\mathcal{CF}}_3$. -/
def unitDiagCopositiveMatrices3 : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {A ∈ copositiveMatrices 3 | ∀ i, A i i = 1}

/-- Definitional formula for `unitDiagCopositiveMatrices3`. -/
theorem unitDiagCopositiveMatrices3_def :
    unitDiagCopositiveMatrices3 = {A ∈ copositiveMatrices 3 | ∀ i, A i i = 1} := by rfl

/-- Membership characterization for `unitDiagCopositiveMatrices3`. -/
@[simp, grind =] theorem mem_unitDiagCopositiveMatrices3_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A ∈ unitDiagCopositiveMatrices3 ↔ IsCopositive A ∧ ∀ i, A i i = 1 := Iff.rfl

/-- The curved relative-boundary piece $\{A \in \partial\widehat{\mathcal{CF}}_3 :
a_{12}+a_{13}+a_{23} \le -1\}$ inside the $3$-dimensional unit-diagonal symmetric subspace. -/
def curvedBoundary3 : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {A ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 | A 0 1 + A 0 2 + A 1 2 ≤ -1}

/-- Definitional formula for `curvedBoundary3`. -/
theorem curvedBoundary3_def :
    curvedBoundary3 =
      {A ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 | A 0 1 + A 0 2 + A 1 2 ≤ -1} := by rfl

/-- Membership characterization for `curvedBoundary3`. -/
@[simp, grind =] theorem mem_curvedBoundary3_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A ∈ curvedBoundary3 ↔
      A ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 ∧ A 0 1 + A 0 2 + A 1 2 ≤ -1 :=
  Iff.rfl

/-- The open curved relative-boundary piece $\{A \in \partial\widehat{\mathcal{CF}}_3 :
a_{12}+a_{13}+a_{23} < -1\}$. -/
def curvedBoundaryOpen3 : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {A ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 | A 0 1 + A 0 2 + A 1 2 < -1}

/-- Definitional formula for `curvedBoundaryOpen3`. -/
theorem curvedBoundaryOpen3_def :
    curvedBoundaryOpen3 =
      {A ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 | A 0 1 + A 0 2 + A 1 2 < -1} := by rfl

/-- Membership characterization for `curvedBoundaryOpen3`. -/
@[simp, grind =] theorem mem_curvedBoundaryOpen3_iff {A : Matrix (Fin 3) (Fin 3) ℝ} :
    A ∈ curvedBoundaryOpen3 ↔
      A ∈ intrinsicFrontier ℝ unitDiagCopositiveMatrices3 ∧ A 0 1 + A 0 2 + A 1 2 < -1 :=
  Iff.rfl

/-- Every point of `curvedBoundaryOpen3` lies in `curvedBoundary3`. -/
theorem curvedBoundaryOpen3_subset_curvedBoundary3 :
    curvedBoundaryOpen3 ⊆ curvedBoundary3 :=
  fun _ hA ↦ ⟨hA.1, hA.2.le⟩

/-! ### Standard simplex and pairwise-sum cone/simplex in `ℝ³` -/

/-- The standard $2$-simplex $\Delta_3 \subset \mathbb{R}^3$ defined via `Convexity.StdSimplex`. -/
def stdSimplex3 : Set (Fin 3 → ℝ) :=
  Set.range fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ (t.weights : Fin 3 → ℝ)

/-- Definitional formula for `stdSimplex3`. -/
theorem stdSimplex3_def :
    stdSimplex3 = Set.range fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ (t.weights : Fin 3 → ℝ) := by
  rfl

/-- Coordinate characterization of `stdSimplex3`. -/
@[simp, grind =] theorem mem_stdSimplex3_iff {t : Fin 3 → ℝ} :
    t ∈ stdSimplex3 ↔ (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- The three pairwise-sum generators $e_2 + e_3$, $e_1 + e_3$, $e_1 + e_2$ in `Fin 3 → ℝ`,
indexed so that `pairwiseSumBasis i` vanishes at coordinate `i` and equals `1` elsewhere. -/
def pairwiseSumBasis (i : Fin 3) : Fin 3 → ℝ :=
  fun j ↦ if j = i then 0 else 1

/-- Definitional formula for `pairwiseSumBasis`. -/
theorem pairwiseSumBasis_def (i : Fin 3) :
    pairwiseSumBasis i = fun j ↦ if j = i then 0 else 1 := by rfl

/-- Evaluation of `pairwiseSumBasis`. -/
@[simp, grind =] theorem pairwiseSumBasis_apply (i j : Fin 3) :
    pairwiseSumBasis i j = if j = i then 0 else 1 := by rfl

/-- The pointed cone $\mathrm{cone}\{e_1+e_2, e_1+e_3, e_2+e_3\}$ in `Fin 3 → ℝ`. -/
def pairwiseSumCone3 : PointedCone ℝ (Fin 3 → ℝ) :=
  PointedCone.hull ℝ (Set.range pairwiseSumBasis)

/-- Definitional formula for `pairwiseSumCone3`. -/
theorem pairwiseSumCone3_def :
    pairwiseSumCone3 = PointedCone.hull ℝ (Set.range pairwiseSumBasis) := by rfl

/-- Union of the three generating ray lines
$\mathrm{span}\{e_1+e_2\} \cup \mathrm{span}\{e_1+e_3\} \cup \mathrm{span}\{e_2+e_3\}$. -/
def pairwiseSumConeBoundarySpans3 : Set (Fin 3 → ℝ) :=
  ⋃ i : Fin 3, (Submodule.span ℝ {pairwiseSumBasis i} : Set (Fin 3 → ℝ))

/-- Definitional formula for `pairwiseSumConeBoundarySpans3`. -/
theorem pairwiseSumConeBoundarySpans3_def :
    pairwiseSumConeBoundarySpans3 =
      ⋃ i : Fin 3, (Submodule.span ℝ {pairwiseSumBasis i} : Set (Fin 3 → ℝ)) := by rfl

/-- Membership characterization for `pairwiseSumConeBoundarySpans3`. -/
@[simp, grind =] theorem mem_pairwiseSumConeBoundarySpans3_iff {p : Fin 3 → ℝ} :
    p ∈ pairwiseSumConeBoundarySpans3 ↔ ∃ i : Fin 3, p ∈ Submodule.span ℝ {pairwiseSumBasis i} :=
  Set.mem_iUnion

/-- The simplex $\mathrm{conv}\{e_1+e_2, e_1+e_3, e_2+e_3\}$ in `Fin 3 → ℝ`. -/
def pairwiseSumSimplex3 : Set (Fin 3 → ℝ) :=
  convexHull ℝ (Set.range pairwiseSumBasis)

/-- Definitional formula for `pairwiseSumSimplex3`. -/
theorem pairwiseSumSimplex3_def :
    pairwiseSumSimplex3 = convexHull ℝ (Set.range pairwiseSumBasis) := by rfl

/-! ### Explicit symmetric matrix constructors -/

/-- Explicit $2 \times 2$ real symmetric matrix constructor. -/
def symmMatrix2 (d₀ d₁ a₀₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => d₀
  | 1, 1 => d₁
  | 0, 1 | 1, 0 => a₀₁

/-- Definitional entry formula for `symmMatrix2`. -/
theorem symmMatrix2_def (d₀ d₁ a₀₁ : ℝ) (i j : Fin 2) :
    symmMatrix2 d₀ d₁ a₀₁ i j = match i, j with
    | 0, 0 => d₀
    | 1, 1 => d₁
    | 0, 1 | 1, 0 => a₀₁ := by rfl

/-- Entry `(0, 0)` of `symmMatrix2`. -/
@[simp, grind =] theorem symmMatrix2_apply_zero_zero (d₀ d₁ a₀₁ : ℝ) :
    symmMatrix2 d₀ d₁ a₀₁ 0 0 = d₀ := by rfl

/-- Entry `(0, 1)` of `symmMatrix2`. -/
@[simp, grind =] theorem symmMatrix2_apply_zero_one (d₀ d₁ a₀₁ : ℝ) :
    symmMatrix2 d₀ d₁ a₀₁ 0 1 = a₀₁ := by rfl

/-- Entry `(1, 0)` of `symmMatrix2`. -/
@[simp, grind =] theorem symmMatrix2_apply_one_zero (d₀ d₁ a₀₁ : ℝ) :
    symmMatrix2 d₀ d₁ a₀₁ 1 0 = a₀₁ := by rfl

/-- Entry `(1, 1)` of `symmMatrix2`. -/
@[simp, grind =] theorem symmMatrix2_apply_one_one (d₀ d₁ a₀₁ : ℝ) :
    symmMatrix2 d₀ d₁ a₀₁ 1 1 = d₁ := by rfl

/-- Every `symmMatrix2` is symmetric. -/
@[simp] theorem isSymm_symmMatrix2 (d₀ d₁ a₀₁ : ℝ) :
    (symmMatrix2 d₀ d₁ a₀₁).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit $3 \times 3$ real symmetric matrix constructor with prescribed diagonal and
off-diagonal entries. -/
def symmMatrix3 (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
  | 0, 0 => d₀
  | 1, 1 => d₁
  | 2, 2 => d₂
  | 0, 1 | 1, 0 => a₀₁
  | 0, 2 | 2, 0 => a₀₂
  | 1, 2 | 2, 1 => a₁₂

/-- Definitional entry formula for `symmMatrix3`. -/
theorem symmMatrix3_def (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) (i j : Fin 3) :
    symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ i j = match i, j with
    | 0, 0 => d₀
    | 1, 1 => d₁
    | 2, 2 => d₂
    | 0, 1 | 1, 0 => a₀₁
    | 0, 2 | 2, 0 => a₀₂
    | 1, 2 | 2, 1 => a₁₂ := by rfl

/-- Entry `(0, 0)` of `symmMatrix3`. -/
@[simp, grind =] theorem symmMatrix3_apply_zero_zero (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) :
    symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ 0 0 = d₀ := by rfl

/-- Entry `(1, 1)` of `symmMatrix3`. -/
@[simp, grind =] theorem symmMatrix3_apply_one_one (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) :
    symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ 1 1 = d₁ := by rfl

/-- Entry `(2, 2)` of `symmMatrix3`. -/
@[simp, grind =] theorem symmMatrix3_apply_two_two (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) :
    symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ 2 2 = d₂ := by rfl

/-- Entry `(0, 1)` of `symmMatrix3`. -/
@[simp, grind =] theorem symmMatrix3_apply_zero_one (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) :
    symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ 0 1 = a₀₁ := by rfl

/-- Entry `(1, 0)` of `symmMatrix3`. -/
@[simp, grind =] theorem symmMatrix3_apply_one_zero (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) :
    symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ 1 0 = a₀₁ := by rfl

/-- Entry `(0, 2)` of `symmMatrix3`. -/
@[simp, grind =] theorem symmMatrix3_apply_zero_two (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) :
    symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ 0 2 = a₀₂ := by rfl

/-- Entry `(2, 0)` of `symmMatrix3`. -/
@[simp, grind =] theorem symmMatrix3_apply_two_zero (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) :
    symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ 2 0 = a₀₂ := by rfl

/-- Entry `(1, 2)` of `symmMatrix3`. -/
@[simp, grind =] theorem symmMatrix3_apply_one_two (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) :
    symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ 1 2 = a₁₂ := by rfl

/-- Entry `(2, 1)` of `symmMatrix3`. -/
@[simp, grind =] theorem symmMatrix3_apply_two_one (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) :
    symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ 2 1 = a₁₂ := by rfl

/-- Every `symmMatrix3` is symmetric. -/
@[simp] theorem isSymm_symmMatrix3 (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) :
    (symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Every symmetric $3 \times 3$ matrix equals `symmMatrix3` of its diagonal and upper-triangular
entries. -/
theorem eq_symmMatrix3 {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    A = symmMatrix3 (A 0 0) (A 1 1) (A 2 2) (A 0 1) (A 0 2) (A 1 2) := by
  have h10 : A 1 0 = A 0 1 := congrFun (congrFun hA 0) 1
  have h20 : A 2 0 = A 0 2 := congrFun (congrFun hA 0) 2
  have h21 : A 2 1 = A 1 2 := congrFun (congrFun hA 1) 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h10, h20, h21]

/-- Unit-diagonal $3 \times 3$ symmetric matrix with off-diagonal entries `a₀₁, a₀₂, a₁₂`. -/
def unitDiagSymm3 (a₀₁ a₀₂ a₁₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  symmMatrix3 1 1 1 a₀₁ a₀₂ a₁₂

/-- Definitional formula for `unitDiagSymm3`. -/
theorem unitDiagSymm3_def (a₀₁ a₀₂ a₁₂ : ℝ) :
    unitDiagSymm3 a₀₁ a₀₂ a₁₂ = symmMatrix3 1 1 1 a₀₁ a₀₂ a₁₂ := by rfl

/-- Diagonal entries of `unitDiagSymm3` equal `1`. -/
@[simp] theorem unitDiagSymm3_diag (a₀₁ a₀₂ a₁₂ : ℝ) (i : Fin 3) :
    unitDiagSymm3 a₀₁ a₀₂ a₁₂ i i = 1 := by
  fin_cases i <;> rfl

/-- Entry `(0, 1)` of `unitDiagSymm3`. -/
@[simp, grind =] theorem unitDiagSymm3_apply_zero_one (a₀₁ a₀₂ a₁₂ : ℝ) :
    unitDiagSymm3 a₀₁ a₀₂ a₁₂ 0 1 = a₀₁ := by rfl

/-- Entry `(1, 0)` of `unitDiagSymm3`. -/
@[simp, grind =] theorem unitDiagSymm3_apply_one_zero (a₀₁ a₀₂ a₁₂ : ℝ) :
    unitDiagSymm3 a₀₁ a₀₂ a₁₂ 1 0 = a₀₁ := by rfl

/-- Entry `(0, 2)` of `unitDiagSymm3`. -/
@[simp, grind =] theorem unitDiagSymm3_apply_zero_two (a₀₁ a₀₂ a₁₂ : ℝ) :
    unitDiagSymm3 a₀₁ a₀₂ a₁₂ 0 2 = a₀₂ := by rfl

/-- Entry `(2, 0)` of `unitDiagSymm3`. -/
@[simp, grind =] theorem unitDiagSymm3_apply_two_zero (a₀₁ a₀₂ a₁₂ : ℝ) :
    unitDiagSymm3 a₀₁ a₀₂ a₁₂ 2 0 = a₀₂ := by rfl

/-- Entry `(1, 2)` of `unitDiagSymm3`. -/
@[simp, grind =] theorem unitDiagSymm3_apply_one_two (a₀₁ a₀₂ a₁₂ : ℝ) :
    unitDiagSymm3 a₀₁ a₀₂ a₁₂ 1 2 = a₁₂ := by rfl

/-- Entry `(2, 1)` of `unitDiagSymm3`. -/
@[simp, grind =] theorem unitDiagSymm3_apply_two_one (a₀₁ a₀₂ a₁₂ : ℝ) :
    unitDiagSymm3 a₀₁ a₀₂ a₁₂ 2 1 = a₁₂ := by rfl

/-- Every `unitDiagSymm3` is symmetric. -/
@[simp] theorem isSymm_unitDiagSymm3 (a₀₁ a₀₂ a₁₂ : ℝ) :
    (unitDiagSymm3 a₀₁ a₀₂ a₁₂).IsSymm :=
  isSymm_symmMatrix3 1 1 1 a₀₁ a₀₂ a₁₂

/-- Every unit-diagonal symmetric $3 \times 3$ matrix equals `unitDiagSymm3` of its upper-triangular
entries. -/
theorem eq_unitDiagSymm3 {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsSymm) (hdiag : ∀ i, A i i = 1) :
    A = unitDiagSymm3 (A 0 1) (A 0 2) (A 1 2) := by
  conv_lhs => rw [eq_symmMatrix3 hA, hdiag 0, hdiag 1, hdiag 2]
  rfl

/-- Quadratic form expansion for `symmMatrix3`. -/
theorem dotProduct_symmMatrix3_mulVec (d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ : ℝ) (x : Fin 3 → ℝ) :
    dotProduct x (symmMatrix3 d₀ d₁ d₂ a₀₁ a₀₂ a₁₂ *ᵥ x) =
      d₀ * x 0 ^ 2 + d₁ * x 1 ^ 2 + d₂ * x 2 ^ 2 +
        2 * a₀₁ * x 0 * x 1 + 2 * a₀₂ * x 0 * x 2 + 2 * a₁₂ * x 1 * x 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    symmMatrix3_apply_zero_zero, symmMatrix3_apply_one_one, symmMatrix3_apply_two_two,
    symmMatrix3_apply_zero_one, symmMatrix3_apply_one_zero,
    symmMatrix3_apply_zero_two, symmMatrix3_apply_two_zero,
    symmMatrix3_apply_one_two, symmMatrix3_apply_two_one]
  ring

end Papers.arxiv_2401_06023
