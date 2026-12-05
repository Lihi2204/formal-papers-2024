module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nabil Bennenni and André Leroy,
"Scalar products and Left LCD codes", arXiv:2411.09829 (v1),
https://arxiv.org/abs/2411.09829. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Star.Pi
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import TauCeti.FieldTheory.Finite.Four
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# General Twisted Scalar Products and Orthogonality over Rings

Over an arbitrary associative ring `R` and finite coordinate type `ι`, additive automorphisms
`φ_{1,n}` of the row space `R^n = M_{1,n}(R)`, `φ_{n,1}` of the column space `^n R = M_{n,1}(R)`,
and `φ_{1,1}` of `M_{1,1}(R) ≃+ R` induce two biadditive pairings on `ι → R`:

* the `∘`-pairing `Matrix.genCircDot`:
  `a ∘ b^t = φ_{1,1}⁻¹(φ_{1,n}(a) · φ_{n,1}(b^t))`, and
* the `*`-pairing `Matrix.genStarDot`:
  `a * b^t = φ_{1,1}(φ_{1,n}⁻¹(a) · φ_{n,1}⁻¹(b^t))`.

Each pairing defines a left orthogonal and a right orthogonal of any subset `C ⊆ (ι → R)`:
`Matrix.genLeftStarOrth` (`^{⊥*} C`), `Matrix.genRightStarOrth` (`C^{*⊥}`),
`Matrix.genLeftCircOrth` (`^{⊥∘} C`), and `Matrix.genRightCircOrth` (`C^{∘⊥}`).

This module unifies the coordinate-vector `(ι → R)` model with the `1 × n` / `n × 1` matrix
transpose model, develops classical left and right dot-product orthogonals over non-commutative
rings (connecting to `Submodule.euclideanDual` over commutative rings), establishes left and right
linearity criteria, standard and Hermitian specializations, and concrete non-symmetry and
non-linearity witnesses. Transport formulas, self-duality characterizations, and the length-`3`
example over `𝔽₄` are developed in `Papers.«arxiv-2411.09829».OrthogonalTransport`.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2411.09829»`:

* Row/column matrix identifications and classical dot orthogonals (`namespace Matrix`):
  `Matrix.rowVecAddEquiv`, `Matrix.colVecAddEquiv`, `Matrix.scalarMatAddEquiv`,
  `Matrix.rowVecAddEquiv_eq_replicateRow`, `Matrix.colVecAddEquiv_eq_replicateCol`,
  `Matrix.rowVecAddEquiv_mul_colVecAddEquiv`, `Matrix.rowVecAddEquiv_mul_colVecAddEquiv_zero_zero`,
  `Matrix.leftDotOrth`, `Matrix.rightDotOrth`, `Matrix.leftDotOrthSubmodule`,
  `Matrix.rightDotOrthAddSubgroup`, `Matrix.leftDotOrth_eq_rightDotOrth`,
  `Matrix.coe_euclideanDual_eq_rightDotOrth`, `Matrix.coe_euclideanDual_eq_leftDotOrth`,
  `Matrix.exists_leftDotOrth_ne_rightDotOrth`, `Matrix.rowRightOrth`, `Matrix.colLeftOrth`,
  `Matrix.rowToColSet`, `Matrix.colToRowSet`, `Matrix.rowRightOrth_image_rowVecAddEquiv`,
  `Matrix.colLeftOrth_image_colVecAddEquiv`.
* General twisted scalar products and their four orthogonals (`namespace Matrix`):
  `Matrix.genCircDot`, `Matrix.genStarDot`, `Matrix.genCircDot_symm`,
  `Matrix.rowMatLiftAddEquiv`, `Matrix.colMatLiftAddEquiv`, `Matrix.scalarMatLiftAddEquiv`,
  `Matrix.matrix_genCircDot_eq`, `Matrix.matrix_genStarDot_eq`,
  `Matrix.transported_matrix_genCircDot_eq`, `Matrix.transported_matrix_genStarDot_eq`,
  `Matrix.genLeftStarOrth`, `Matrix.genRightStarOrth`, `Matrix.genLeftCircOrth`,
  `Matrix.genRightCircOrth`, `Matrix.genLeftStarOrth_eq_refl`, `Matrix.genRightStarOrth_eq_refl`,
  `Matrix.genLeftCircOrth_eq_refl`, `Matrix.genRightCircOrth_eq_refl`.
* Linearity, specializations, and non-symmetry / non-linearity witnesses (`namespace Matrix`):
  `Matrix.genCircDot_smul_left`, `Matrix.genStarDot_smul_left`,
  `Matrix.genLeftStarOrthSubmodule`, `Matrix.genLeftCircOrthSubmodule`,
  `Matrix.genCircDot_mul_right`, `Matrix.genStarDot_mul_right`,
  `Matrix.genCircDot_smul_right`, `Matrix.genStarDot_smul_right`, `Matrix.genStarDot_refl`,
  `Matrix.genCircDot_refl`, `Matrix.genStarDot_refl_starAddEquiv`,
  `Matrix.genCircDot_refl_starAddEquiv`, `Matrix.genStarDot_refl_starAddEquiv_eq_sum`,
  `Matrix.genCircDot_refl_starAddEquiv_eq_sum`, `Matrix.exists_genStarDot_ne_comm`,
  `Matrix.exists_genCircDot_ne_comm`, `Matrix.exists_genStarDot_not_smul_right`,
  `Matrix.exists_genCircDot_not_smul_right`, `Matrix.exists_genLeftStarOrth_not_smul_mem`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2411.09829v1`, Section 2,
lines 475–499 and line 626):
* Row/column spaces `R^n = M_{1,n}(R)`, `^n R = M_{n,1}(R)`, biadditive pairings `∘` and `*`,
  non-symmetry / non-linearity remarks, and four orthogonals (`lines 475–490`):
  `Matrix.rowVecAddEquiv`, `Matrix.colVecAddEquiv`, `Matrix.scalarMatAddEquiv`,
  `Matrix.genCircDot`, `Matrix.genStarDot`, `Matrix.genLeftStarOrth`, `Matrix.genRightStarOrth`,
  `Matrix.genLeftCircOrth`, `Matrix.genRightCircOrth`, `Matrix.exists_genStarDot_ne_comm`,
  `Matrix.exists_genCircDot_ne_comm`, `Matrix.exists_genStarDot_not_smul_right`,
  `Matrix.exists_genCircDot_not_smul_right`.
* Remarks 2.9 (`lines 491–499`, items 1–4):
  `Matrix.genCircDot_smul_left`, `Matrix.genStarDot_smul_left`,
  `Matrix.genLeftStarOrthSubmodule`, `Matrix.genLeftCircOrthSubmodule`,
  `Matrix.genCircDot_mul_right`, `Matrix.genStarDot_mul_right`, `Matrix.genStarDot_refl`,
  `Matrix.genCircDot_refl`, `Matrix.genStarDot_refl_starAddEquiv`,
  `Matrix.genCircDot_refl_starAddEquiv`.
* General validity remark after Proposition 2.13 (`line 626`):
  `Matrix.exists_genLeftStarOrth_not_smul_mem`.

-/

@[expose] public section

namespace Papers.arxiv_2411_09829

namespace Matrix

open _root_.Matrix

/-! ### Row/column matrix identifications and set transpose -/

section TransposeSet

variable {R ι : Type*}

/-- Transpose image `S^t ⊆ M_{ι,1}(R)` of a set of `1 × ι` row matrices. -/
def rowToColSet (S : Set (Matrix (Fin 1) ι R)) : Set (Matrix ι (Fin 1) R) :=
  Matrix.transpose '' S

/-- Definitional unfolding of `Matrix.rowToColSet`. -/
theorem rowToColSet_def (S : Set (Matrix (Fin 1) ι R)) :
    rowToColSet S = Matrix.transpose '' S := by rfl

@[simp, grind =] theorem mem_rowToColSet {S : Set (Matrix (Fin 1) ι R)} {y : Matrix ι (Fin 1) R} :
    y ∈ rowToColSet S ↔ yᵀ ∈ S := by
  simp only [rowToColSet, Set.mem_image]
  exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨yᵀ, hy, transpose_transpose y⟩⟩

/-- Transpose image `D^t ⊆ M_{1,ι}(R)` of a set of `ι × 1` column matrices. -/
def colToRowSet (D : Set (Matrix ι (Fin 1) R)) : Set (Matrix (Fin 1) ι R) :=
  Matrix.transpose '' D

/-- Definitional unfolding of `Matrix.colToRowSet`. -/
theorem colToRowSet_def (D : Set (Matrix ι (Fin 1) R)) :
    colToRowSet D = Matrix.transpose '' D := by rfl

@[simp, grind =] theorem mem_colToRowSet {D : Set (Matrix ι (Fin 1) R)} {x : Matrix (Fin 1) ι R} :
    x ∈ colToRowSet D ↔ xᵀ ∈ D := by
  simp only [colToRowSet, Set.mem_image]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun hx ↦ ⟨xᵀ, hx, transpose_transpose x⟩⟩

@[simp, grind =] theorem colToRowSet_rowToColSet (S : Set (Matrix (Fin 1) ι R)) :
    colToRowSet (rowToColSet S) = S := by ext x; simp

@[simp, grind =] theorem rowToColSet_colToRowSet (D : Set (Matrix ι (Fin 1) R)) :
    rowToColSet (colToRowSet D) = D := by ext y; simp

end TransposeSet

section RowColAddEquiv

variable {R ι : Type*} [Add R]

/-- Additive equivalence identifying coordinate vectors `ι → R` with `1 × ι` row matrices
`Matrix (Fin 1) ι R`. -/
def rowVecAddEquiv : (ι → R) ≃+ Matrix (Fin 1) ι R where
  toFun x := Matrix.of fun _ j ↦ x j
  invFun M j := M 0 j
  left_inv _ := rfl
  right_inv M := by ext i j; rw [Fin.eq_zero i]; rfl
  map_add' _ _ := by ext _ _; rfl

/-- Explicit matrix formula for `Matrix.rowVecAddEquiv`. -/
theorem rowVecAddEquiv_def (x : ι → R) : rowVecAddEquiv x = Matrix.of fun _ j ↦ x j := by rfl

/-- `Matrix.rowVecAddEquiv` agrees with `Matrix.replicateRow (Fin 1)`. -/
theorem rowVecAddEquiv_eq_replicateRow (x : ι → R) :
    rowVecAddEquiv x = replicateRow (Fin 1) x := by rfl

@[simp, grind =] theorem rowVecAddEquiv_apply (x : ι → R) (i : Fin 1) (j : ι) :
    rowVecAddEquiv x i j = x j := by rfl
@[simp, grind =] theorem rowVecAddEquiv_symm_apply (M : Matrix (Fin 1) ι R) (j : ι) :
    rowVecAddEquiv.symm M j = M 0 j := by rfl

/-- Additive equivalence identifying coordinate vectors `ι → R` with `ι × 1` column matrices
`Matrix ι (Fin 1) R`. -/
def colVecAddEquiv : (ι → R) ≃+ Matrix ι (Fin 1) R where
  toFun x := Matrix.of fun i _ ↦ x i
  invFun M i := M i 0
  left_inv _ := rfl
  right_inv M := by ext i j; rw [Fin.eq_zero j]; rfl
  map_add' _ _ := by ext _ _; rfl

/-- Explicit matrix formula for `Matrix.colVecAddEquiv`. -/
theorem colVecAddEquiv_def (x : ι → R) : colVecAddEquiv x = Matrix.of fun i _ ↦ x i := by rfl

/-- `Matrix.colVecAddEquiv` agrees with `Matrix.replicateCol (Fin 1)`. -/
theorem colVecAddEquiv_eq_replicateCol (x : ι → R) :
    colVecAddEquiv x = replicateCol (Fin 1) x := by rfl

@[simp, grind =] theorem colVecAddEquiv_apply (x : ι → R) (i : ι) (j : Fin 1) :
    colVecAddEquiv x i j = x i := by rfl
@[simp, grind =] theorem colVecAddEquiv_symm_apply (M : Matrix ι (Fin 1) R) (i : ι) :
    colVecAddEquiv.symm M i = M i 0 := by rfl

/-- Additive equivalence identifying scalars `R` with `1 × 1` matrices
`Matrix (Fin 1) (Fin 1) R`. -/
def scalarMatAddEquiv : R ≃+ Matrix (Fin 1) (Fin 1) R where
  toFun r := Matrix.of fun _ _ ↦ r
  invFun M := M 0 0
  left_inv _ := rfl
  right_inv M := by ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; rfl
  map_add' _ _ := by ext _ _; rfl

/-- Explicit matrix formula for `Matrix.scalarMatAddEquiv`. -/
theorem scalarMatAddEquiv_def (r : R) : scalarMatAddEquiv r = Matrix.of fun _ _ ↦ r := by rfl

@[simp, grind =] theorem scalarMatAddEquiv_apply (r : R) (i j : Fin 1) :
    scalarMatAddEquiv r i j = r := by rfl
@[simp, grind =] theorem scalarMatAddEquiv_symm_apply (M : Matrix (Fin 1) (Fin 1) R) :
    scalarMatAddEquiv.symm M = M 0 0 := by rfl
@[simp, grind =] theorem transpose_rowVecAddEquiv (x : ι → R) :
    (rowVecAddEquiv x)ᵀ = colVecAddEquiv x := by ext _ _; rfl
@[simp, grind =] theorem transpose_colVecAddEquiv (x : ι → R) :
    (colVecAddEquiv x)ᵀ = rowVecAddEquiv x := by ext _ _; rfl
@[simp, grind =] theorem rowVecAddEquiv_symm_transpose (M : Matrix ι (Fin 1) R) :
    rowVecAddEquiv.symm Mᵀ = colVecAddEquiv.symm M := by rfl
@[simp, grind =] theorem colVecAddEquiv_symm_transpose (M : Matrix (Fin 1) ι R) :
    colVecAddEquiv.symm Mᵀ = rowVecAddEquiv.symm M := by rfl

/-- Transposing a row-vector set yields the corresponding column-vector set. -/
theorem rowToColSet_image_rowVecAddEquiv (C : Set (ι → R)) :
    rowToColSet (rowVecAddEquiv '' C) = colVecAddEquiv '' C := by
  ext y; obtain ⟨v, rfl⟩ := colVecAddEquiv.surjective y
  simp [rowVecAddEquiv.injective.eq_iff, colVecAddEquiv.injective.eq_iff]

/-- Transposing a column-vector set yields the corresponding row-vector set. -/
theorem colToRowSet_image_colVecAddEquiv (C : Set (ι → R)) :
    colToRowSet (colVecAddEquiv '' C) = rowVecAddEquiv '' C := by
  ext x; obtain ⟨v, rfl⟩ := rowVecAddEquiv.surjective x
  simp [rowVecAddEquiv.injective.eq_iff, colVecAddEquiv.injective.eq_iff]

/-- Transport an additive automorphism of `ι → R` to `1 × ι` row matrices. -/
def rowMatLiftAddEquiv (φRow : (ι → R) ≃+ (ι → R)) :
    Matrix (Fin 1) ι R ≃+ Matrix (Fin 1) ι R :=
  rowVecAddEquiv.symm.trans (φRow.trans rowVecAddEquiv)

@[simp, grind =] theorem rowMatLiftAddEquiv_rowVecAddEquiv (φRow : (ι → R) ≃+ (ι → R)) (x : ι → R) :
    rowMatLiftAddEquiv φRow (rowVecAddEquiv x) = rowVecAddEquiv (φRow x) := by
  simp [rowMatLiftAddEquiv]

@[simp, grind =] theorem rowMatLiftAddEquiv_symm (φRow : (ι → R) ≃+ (ι → R)) :
    (rowMatLiftAddEquiv φRow).symm = rowMatLiftAddEquiv φRow.symm := by rfl

private lemma rowMatLiftAddEquiv_image_rowVecAddEquiv (φ : (ι → R) ≃+ (ι → R)) (S : Set (ι → R)) :
    rowMatLiftAddEquiv φ '' (rowVecAddEquiv '' S) = rowVecAddEquiv '' (φ '' S) := by
  ext M; simp [Set.mem_image]

/-- Transport an additive automorphism of `ι → R` to `ι × 1` column matrices. -/
def colMatLiftAddEquiv (φCol : (ι → R) ≃+ (ι → R)) :
    Matrix ι (Fin 1) R ≃+ Matrix ι (Fin 1) R :=
  colVecAddEquiv.symm.trans (φCol.trans colVecAddEquiv)

@[simp, grind =] theorem colMatLiftAddEquiv_colVecAddEquiv (φCol : (ι → R) ≃+ (ι → R)) (x : ι → R) :
    colMatLiftAddEquiv φCol (colVecAddEquiv x) = colVecAddEquiv (φCol x) := by
  simp [colMatLiftAddEquiv]

@[simp, grind =] theorem colMatLiftAddEquiv_symm (φCol : (ι → R) ≃+ (ι → R)) :
    (colMatLiftAddEquiv φCol).symm = colMatLiftAddEquiv φCol.symm := by rfl

private lemma colMatLiftAddEquiv_image_colVecAddEquiv (φ : (ι → R) ≃+ (ι → R)) (S : Set (ι → R)) :
    colMatLiftAddEquiv φ '' (colVecAddEquiv '' S) = colVecAddEquiv '' (φ '' S) := by
  ext M; simp [Set.mem_image]

/-- Transport an additive automorphism of `R` to `1 × 1` scalar matrices. -/
def scalarMatLiftAddEquiv (φScalar : R ≃+ R) :
    Matrix (Fin 1) (Fin 1) R ≃+ Matrix (Fin 1) (Fin 1) R :=
  scalarMatAddEquiv.symm.trans (φScalar.trans scalarMatAddEquiv)

@[simp, grind =]
theorem scalarMatLiftAddEquiv_scalarMatAddEquiv (φScalar : R ≃+ R) (r : R) :
    scalarMatLiftAddEquiv φScalar (scalarMatAddEquiv r) = scalarMatAddEquiv (φScalar r) := by
  simp [scalarMatLiftAddEquiv]

@[simp, grind =] theorem scalarMatLiftAddEquiv_symm (φScalar : R ≃+ R) :
    (scalarMatLiftAddEquiv φScalar).symm = scalarMatLiftAddEquiv φScalar.symm := by rfl

end RowColAddEquiv

/-! ### Classical left and right dot-product orthogonals -/

section ClassicalDotOrth

variable {R ι : Type*} [Ring R] [Fintype ι]

omit [Fintype ι] in
theorem scalarMatAddEquiv_eq_zero_iff {r : R} :
    scalarMatAddEquiv r = 0 ↔ r = 0 :=
  ⟨fun h ↦ by simpa using congrFun (congrFun h 0) 0, by rintro rfl; ext _ _; rfl⟩

/-- Multiplying a `1 × ι` row matrix by an `ι × 1` column matrix produces the `1 × 1` scalar
matrix of their dot product. -/
@[simp, grind =]
theorem rowVecAddEquiv_mul_colVecAddEquiv (a b : ι → R) :
    rowVecAddEquiv a * colVecAddEquiv b = scalarMatAddEquiv (a ⬝ᵥ b) := by rfl

/-- Entry `(0, 0)` of the matrix product of a row vector and a column vector equals `a ⬝ᵥ b`. -/
theorem rowVecAddEquiv_mul_colVecAddEquiv_zero_zero (a b : ι → R) :
    (rowVecAddEquiv a * colVecAddEquiv b) 0 0 = a ⬝ᵥ b := by rfl

/-- Classical left dot-product orthogonal `{x | ∀ c ∈ C, x ⬝ᵥ c = 0}` of a subset `C ⊆ (ι → R)`. -/
def leftDotOrth (C : Set (ι → R)) : Set (ι → R) := {x | ∀ c ∈ C, x ⬝ᵥ c = 0}
/-- Definitional unfolding of `Matrix.leftDotOrth`. -/
theorem leftDotOrth_def (C : Set (ι → R)) : leftDotOrth C = {x | ∀ c ∈ C, x ⬝ᵥ c = 0} := by rfl
@[simp, grind =] theorem mem_leftDotOrth {C : Set (ι → R)} {x : ι → R} :
    x ∈ leftDotOrth C ↔ ∀ c ∈ C, x ⬝ᵥ c = 0 := by rfl

/-- Classical right dot-product orthogonal `{x | ∀ c ∈ C, c ⬝ᵥ x = 0}` of a subset `C ⊆ (ι → R)`. -/
def rightDotOrth (C : Set (ι → R)) : Set (ι → R) := {x | ∀ c ∈ C, c ⬝ᵥ x = 0}
/-- Definitional unfolding of `Matrix.rightDotOrth`. -/
theorem rightDotOrth_def (C : Set (ι → R)) : rightDotOrth C = {x | ∀ c ∈ C, c ⬝ᵥ x = 0} := by rfl
@[simp, grind =] theorem mem_rightDotOrth {C : Set (ι → R)} {x : ι → R} :
    x ∈ rightDotOrth C ↔ ∀ c ∈ C, c ⬝ᵥ x = 0 := by rfl

/-- Left `R`-submodule structure on `Matrix.leftDotOrth C` over any ring `R`. -/
def leftDotOrthSubmodule (C : Set (ι → R)) : Submodule R (ι → R) where
  carrier := leftDotOrth C
  zero_mem' _ _ := zero_dotProduct _
  add_mem' {x y} hx hy c hc := by rw [add_dotProduct, hx c hc, hy c hc, add_zero]
  smul_mem' r {x} hx c hc := by rw [smul_dotProduct, hx c hc, smul_zero]

@[simp, grind =] theorem coe_leftDotOrthSubmodule (C : Set (ι → R)) :
    (leftDotOrthSubmodule C : Set (ι → R)) = leftDotOrth C := by rfl
@[simp, grind =] theorem mem_leftDotOrthSubmodule {C : Set (ι → R)} {x : ι → R} :
    x ∈ leftDotOrthSubmodule C ↔ ∀ c ∈ C, x ⬝ᵥ c = 0 := by rfl

/-- Additive subgroup structure on `Matrix.rightDotOrth C` over any ring `R`. -/
def rightDotOrthAddSubgroup (C : Set (ι → R)) : AddSubgroup (ι → R) where
  carrier := rightDotOrth C
  zero_mem' _ _ := dotProduct_zero _
  add_mem' {x y} hx hy c hc := by rw [dotProduct_add, hx c hc, hy c hc, add_zero]
  neg_mem' {x} hx c hc := by rw [dotProduct_neg, hx c hc, neg_zero]

@[simp, grind =] theorem coe_rightDotOrthAddSubgroup (C : Set (ι → R)) :
    (rightDotOrthAddSubgroup C : Set (ι → R)) = rightDotOrth C := by rfl
@[simp, grind =] theorem mem_rightDotOrthAddSubgroup {C : Set (ι → R)} {x : ι → R} :
    x ∈ rightDotOrthAddSubgroup C ↔ ∀ c ∈ C, c ⬝ᵥ x = 0 := by rfl

/-- Right matrix orthogonal `{y ∈ M_{ι,1}(R) | ∀ x ∈ S, x * y = 0}` of a set of row matrices. -/
def rowRightOrth (S : Set (Matrix (Fin 1) ι R)) : Set (Matrix ι (Fin 1) R) :=
  {y | ∀ x ∈ S, x * y = (0 : Matrix (Fin 1) (Fin 1) R)}
/-- Definitional unfolding of `Matrix.rowRightOrth`. -/
theorem rowRightOrth_def (S : Set (Matrix (Fin 1) ι R)) :
    rowRightOrth S = {y | ∀ x ∈ S, x * y = (0 : Matrix (Fin 1) (Fin 1) R)} := by rfl
@[simp, grind =] theorem mem_rowRightOrth {S : Set (Matrix (Fin 1) ι R)} {y : Matrix ι (Fin 1) R} :
    y ∈ rowRightOrth S ↔ ∀ x ∈ S, x * y = (0 : Matrix (Fin 1) (Fin 1) R) := by rfl

/-- Left matrix orthogonal `{x ∈ M_{1,ι}(R) | ∀ y ∈ D, x * y = 0}` of a set of column matrices. -/
def colLeftOrth (D : Set (Matrix ι (Fin 1) R)) : Set (Matrix (Fin 1) ι R) :=
  {x | ∀ y ∈ D, x * y = (0 : Matrix (Fin 1) (Fin 1) R)}
/-- Definitional unfolding of `Matrix.colLeftOrth`. -/
theorem colLeftOrth_def (D : Set (Matrix ι (Fin 1) R)) :
    colLeftOrth D = {x | ∀ y ∈ D, x * y = (0 : Matrix (Fin 1) (Fin 1) R)} := by rfl
@[simp, grind =] theorem mem_colLeftOrth {D : Set (Matrix ι (Fin 1) R)} {x : Matrix (Fin 1) ι R} :
    x ∈ colLeftOrth D ↔ ∀ y ∈ D, x * y = (0 : Matrix (Fin 1) (Fin 1) R) := by rfl

/-- The matrix right orthogonal of `rowVecAddEquiv '' C` corresponds to `rightDotOrth C` via
`colVecAddEquiv`. -/
theorem rowRightOrth_image_rowVecAddEquiv (C : Set (ι → R)) :
    rowRightOrth (rowVecAddEquiv '' C) = colVecAddEquiv '' rightDotOrth C := by
  ext y; obtain ⟨v, rfl⟩ := colVecAddEquiv.surjective y; simp [colVecAddEquiv.injective.eq_iff]

/-- The matrix left orthogonal of `colVecAddEquiv '' C` corresponds to `leftDotOrth C` via
`rowVecAddEquiv`. -/
theorem colLeftOrth_image_colVecAddEquiv (C : Set (ι → R)) :
    colLeftOrth (colVecAddEquiv '' C) = rowVecAddEquiv '' leftDotOrth C := by
  ext x; obtain ⟨v, rfl⟩ := rowVecAddEquiv.surjective x; simp [rowVecAddEquiv.injective.eq_iff]

end ClassicalDotOrth

section CommClassicalDotOrth

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Over a commutative ring, the left and right classical dot-product orthogonals coincide. -/
theorem leftDotOrth_eq_rightDotOrth (C : Set (ι → R)) :
    leftDotOrth C = rightDotOrth C := by
  ext x; simp [dotProduct_comm]

/-- Over a commutative ring, the underlying set of `Submodule.euclideanDual C` equals
`Matrix.rightDotOrth C`. -/
theorem coe_euclideanDual_eq_rightDotOrth (C : Submodule R (ι → R)) :
    (C.euclideanDual : Set (ι → R)) = rightDotOrth (C : Set (ι → R)) := by
  ext x; simp

/-- Over a commutative ring, the underlying set of `Submodule.euclideanDual C` equals
`Matrix.leftDotOrth C`. -/
theorem coe_euclideanDual_eq_leftDotOrth (C : Submodule R (ι → R)) :
    (C.euclideanDual : Set (ι → R)) = leftDotOrth (C : Set (ι → R)) := by
  rw [leftDotOrth_eq_rightDotOrth, coe_euclideanDual_eq_rightDotOrth]

end CommClassicalDotOrth

/-- Over a non-commutative matrix ring `M_2(ℤ/2ℤ)`, classical left and right dot-product
orthogonals genuinely differ (`leftDotOrth C ≠ rightDotOrth C`). -/
theorem exists_leftDotOrth_ne_rightDotOrth :
    ∃ C : Set (Fin 1 → Matrix (Fin 2) (Fin 2) (ZMod 2)),
      leftDotOrth C ≠ rightDotOrth C := by
  let e00 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![1, 0], ![0, 0]]
  let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of ![![0, 1], ![0, 0]]
  refine ⟨{fun _ ↦ e00}, fun h ↦ ?_⟩
  have hmem : (fun _ : Fin 1 ↦ e01) ∈ leftDotOrth {fun _ ↦ e00} := by
    simp only [mem_leftDotOrth, Set.mem_singleton_iff, forall_eq]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  rw [h, mem_rightDotOrth] at hmem
  have hdot := hmem (fun _ ↦ e00) (Set.mem_singleton _)
  have h01 : (e00 * e01) 0 1 = 0 := by
    simpa [dotProduct] using congrFun (congrFun hdot 0) 1
  revert h01
  decide

/-! ### General twisted scalar products `∘` and `*` and their four orthogonals -/

section GenScalarProducts

variable {R ι : Type*} [Ring R] [Fintype ι]

/-- The general `∘`-scalar product `a ∘ b^t = φScalar⁻¹(φRow a ⬝ᵥ φCol b)` induced by additive
automorphisms of rows, columns, and scalars. -/
def genCircDot (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R) (a b : ι → R) : R :=
  φScalar.symm (φRow a ⬝ᵥ φCol b)

/-- Definitional unfolding of `Matrix.genCircDot`. -/
theorem genCircDot_def (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R) (a b : ι → R) :
    genCircDot φRow φCol φScalar a b = φScalar.symm (φRow a ⬝ᵥ φCol b) := by rfl

/-- The general `*`-scalar product `a * b^t = φScalar(φRow⁻¹ a ⬝ᵥ φCol⁻¹ b)` induced by additive
automorphisms of rows, columns, and scalars. -/
def genStarDot (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R) (a b : ι → R) : R :=
  φScalar (φRow.symm a ⬝ᵥ φCol.symm b)

/-- Definitional unfolding of `Matrix.genStarDot`. -/
theorem genStarDot_def (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R) (a b : ι → R) :
    genStarDot φRow φCol φScalar a b = φScalar (φRow.symm a ⬝ᵥ φCol.symm b) := by rfl

section Biadditivity

variable (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R)

@[simp, grind =] theorem genCircDot_add_left (a₁ a₂ b : ι → R) :
    genCircDot φRow φCol φScalar (a₁ + a₂) b =
      genCircDot φRow φCol φScalar a₁ b + genCircDot φRow φCol φScalar a₂ b := by
  simp [genCircDot, add_dotProduct]
@[simp, grind =] theorem genCircDot_add_right (a b₁ b₂ : ι → R) :
    genCircDot φRow φCol φScalar a (b₁ + b₂) =
      genCircDot φRow φCol φScalar a b₁ + genCircDot φRow φCol φScalar a b₂ := by
  simp [genCircDot, dotProduct_add]
@[simp, grind =] theorem genCircDot_zero_left (b : ι → R) :
    genCircDot φRow φCol φScalar 0 b = 0 := by simp [genCircDot]
@[simp, grind =] theorem genCircDot_zero_right (a : ι → R) :
    genCircDot φRow φCol φScalar a 0 = 0 := by simp [genCircDot]
@[simp, grind =] theorem genCircDot_neg_left (a b : ι → R) :
    genCircDot φRow φCol φScalar (-a) b = -genCircDot φRow φCol φScalar a b := by simp [genCircDot]
@[simp, grind =] theorem genCircDot_neg_right (a b : ι → R) :
    genCircDot φRow φCol φScalar a (-b) = -genCircDot φRow φCol φScalar a b := by simp [genCircDot]
@[simp, grind =] theorem genCircDot_sub_left (a₁ a₂ b : ι → R) :
    genCircDot φRow φCol φScalar (a₁ - a₂) b =
      genCircDot φRow φCol φScalar a₁ b - genCircDot φRow φCol φScalar a₂ b := by
  simp [sub_eq_add_neg]
@[simp, grind =] theorem genCircDot_sub_right (a b₁ b₂ : ι → R) :
    genCircDot φRow φCol φScalar a (b₁ - b₂) =
      genCircDot φRow φCol φScalar a b₁ - genCircDot φRow φCol φScalar a b₂ := by
  simp [sub_eq_add_neg]

@[simp, grind =] theorem genStarDot_add_left (a₁ a₂ b : ι → R) :
    genStarDot φRow φCol φScalar (a₁ + a₂) b =
      genStarDot φRow φCol φScalar a₁ b + genStarDot φRow φCol φScalar a₂ b := by
  simp [genStarDot, add_dotProduct]
@[simp, grind =] theorem genStarDot_add_right (a b₁ b₂ : ι → R) :
    genStarDot φRow φCol φScalar a (b₁ + b₂) =
      genStarDot φRow φCol φScalar a b₁ + genStarDot φRow φCol φScalar a b₂ := by
  simp [genStarDot, dotProduct_add]
@[simp, grind =] theorem genStarDot_zero_left (b : ι → R) :
    genStarDot φRow φCol φScalar 0 b = 0 := by simp [genStarDot]
@[simp, grind =] theorem genStarDot_zero_right (a : ι → R) :
    genStarDot φRow φCol φScalar a 0 = 0 := by simp [genStarDot]
@[simp, grind =] theorem genStarDot_neg_left (a b : ι → R) :
    genStarDot φRow φCol φScalar (-a) b = -genStarDot φRow φCol φScalar a b := by simp [genStarDot]
@[simp, grind =] theorem genStarDot_neg_right (a b : ι → R) :
    genStarDot φRow φCol φScalar a (-b) = -genStarDot φRow φCol φScalar a b := by simp [genStarDot]
@[simp, grind =] theorem genStarDot_sub_left (a₁ a₂ b : ι → R) :
    genStarDot φRow φCol φScalar (a₁ - a₂) b =
      genStarDot φRow φCol φScalar a₁ b - genStarDot φRow φCol φScalar a₂ b := by
  simp [sub_eq_add_neg]
@[simp, grind =] theorem genStarDot_sub_right (a b₁ b₂ : ι → R) :
    genStarDot φRow φCol φScalar a (b₁ - b₂) =
      genStarDot φRow φCol φScalar a b₁ - genStarDot φRow φCol φScalar a b₂ := by
  simp [sub_eq_add_neg]

/-- Inverting all three additive automorphisms exchanges `Matrix.genCircDot` and
`Matrix.genStarDot`. -/
theorem genCircDot_symm :
    genCircDot φRow.symm φCol.symm φScalar.symm = genStarDot φRow φCol φScalar := by rfl

@[simp, grind =] theorem genCircDot_symm_apply (a b : ι → R) :
    genCircDot φRow.symm φCol.symm φScalar.symm a b = genStarDot φRow φCol φScalar a b := by rfl
@[simp, grind =] theorem genStarDot_symm_apply (a b : ι → R) :
    genStarDot φRow.symm φCol.symm φScalar.symm a b = genCircDot φRow φCol φScalar a b := by rfl
@[simp, grind =] theorem genCircDot_eq_zero_iff {a b : ι → R} :
    genCircDot φRow φCol φScalar a b = 0 ↔ φRow a ⬝ᵥ φCol b = 0 := φScalar.symm.map_eq_zero_iff
@[simp, grind =] theorem genStarDot_eq_zero_iff {a b : ι → R} :
    genStarDot φRow φCol φScalar a b = 0 ↔ φRow.symm a ⬝ᵥ φCol.symm b = 0 :=
  φScalar.map_eq_zero_iff

/-- Matrix-level realization of `Matrix.genCircDot` via `1 × ι`, `ι × 1`, and `1 × 1` matrices. -/
theorem matrix_genCircDot_eq (a b : ι → R) :
    (scalarMatLiftAddEquiv φScalar).symm
        (rowMatLiftAddEquiv φRow (rowVecAddEquiv a) *
          colMatLiftAddEquiv φCol (rowVecAddEquiv b)ᵀ) =
      scalarMatAddEquiv (genCircDot φRow φCol φScalar a b) := by
  simp [genCircDot]

/-- Matrix-level realization of `Matrix.genStarDot` via `1 × ι`, `ι × 1`, and `1 × 1` matrices. -/
theorem matrix_genStarDot_eq (a b : ι → R) :
    scalarMatLiftAddEquiv φScalar
        ((rowMatLiftAddEquiv φRow).symm (rowVecAddEquiv a) *
          (colMatLiftAddEquiv φCol).symm (rowVecAddEquiv b)ᵀ) =
      scalarMatAddEquiv (genStarDot φRow φCol φScalar a b) := by
  simp [genStarDot]

end Biadditivity

/-- Compatibility of `Matrix.genCircDot` with arbitrary additive automorphisms `Φ₁ₙ`, `Φₙ₁`,
`Φ₁₁` on `M_{1,ι}(R)`, `M_{ι,1}(R)`, and `M_{1,1}(R)` transported along `rowVecAddEquiv`,
`colVecAddEquiv`, and `scalarMatAddEquiv`. -/
theorem transported_matrix_genCircDot_eq
    (Φ₁ₙ : Matrix (Fin 1) ι R ≃+ Matrix (Fin 1) ι R)
    (Φₙ₁ : Matrix ι (Fin 1) R ≃+ Matrix ι (Fin 1) R)
    (Φ₁₁ : Matrix (Fin 1) (Fin 1) R ≃+ Matrix (Fin 1) (Fin 1) R) (a b : ι → R) :
    Φ₁₁.symm (Φ₁ₙ (rowVecAddEquiv a) * Φₙ₁ (rowVecAddEquiv b)ᵀ) =
      scalarMatAddEquiv
        (genCircDot
          (rowVecAddEquiv.trans (Φ₁ₙ.trans rowVecAddEquiv.symm))
          (colVecAddEquiv.trans (Φₙ₁.trans colVecAddEquiv.symm))
          (scalarMatAddEquiv.trans (Φ₁₁.trans scalarMatAddEquiv.symm)) a b) := by
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  have hmul :
      Φ₁ₙ (rowVecAddEquiv a) * Φₙ₁ (colVecAddEquiv b) =
        scalarMatAddEquiv
          (rowVecAddEquiv.symm (Φ₁ₙ (rowVecAddEquiv a)) ⬝ᵥ
            colVecAddEquiv.symm (Φₙ₁ (colVecAddEquiv b))) := by
    rw [← rowVecAddEquiv_mul_colVecAddEquiv, rowVecAddEquiv.apply_symm_apply,
      colVecAddEquiv.apply_symm_apply]
  simp [genCircDot, hmul]

/-- Compatibility of `Matrix.genStarDot` with arbitrary additive automorphisms `Φ₁ₙ`, `Φₙ₁`,
`Φ₁₁` on `M_{1,ι}(R)`, `M_{ι,1}(R)`, and `M_{1,1}(R)` transported along `rowVecAddEquiv`,
`colVecAddEquiv`, and `scalarMatAddEquiv`. -/
theorem transported_matrix_genStarDot_eq
    (Φ₁ₙ : Matrix (Fin 1) ι R ≃+ Matrix (Fin 1) ι R)
    (Φₙ₁ : Matrix ι (Fin 1) R ≃+ Matrix ι (Fin 1) R)
    (Φ₁₁ : Matrix (Fin 1) (Fin 1) R ≃+ Matrix (Fin 1) (Fin 1) R) (a b : ι → R) :
    Φ₁₁ (Φ₁ₙ.symm (rowVecAddEquiv a) * Φₙ₁.symm (rowVecAddEquiv b)ᵀ) =
      scalarMatAddEquiv
        (genStarDot
          (rowVecAddEquiv.trans (Φ₁ₙ.trans rowVecAddEquiv.symm))
          (colVecAddEquiv.trans (Φₙ₁.trans colVecAddEquiv.symm))
          (scalarMatAddEquiv.trans (Φ₁₁.trans scalarMatAddEquiv.symm)) a b) :=
  transported_matrix_genCircDot_eq Φ₁ₙ.symm Φₙ₁.symm Φ₁₁.symm a b

/-- Left `*`-orthogonal `^{⊥*} C = {x | ∀ c ∈ C, genStarDot φRow φCol φScalar x c = 0}`. -/
def genLeftStarOrth (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R) (C : Set (ι → R)) :
    Set (ι → R) := {x | ∀ c ∈ C, genStarDot φRow φCol φScalar x c = 0}
/-- Definitional unfolding of `Matrix.genLeftStarOrth`. -/
theorem genLeftStarOrth_def (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R) (C : Set (ι → R)) :
    genLeftStarOrth φRow φCol φScalar C = {x | ∀ c ∈ C, genStarDot φRow φCol φScalar x c = 0} := by
  rfl
@[simp, grind =] theorem mem_genLeftStarOrth {φRow φCol : (ι → R) ≃+ (ι → R)} {φScalar : R ≃+ R}
    {C : Set (ι → R)} {x : ι → R} :
    x ∈ genLeftStarOrth φRow φCol φScalar C ↔ ∀ c ∈ C, genStarDot φRow φCol φScalar x c = 0 := by
  rfl

/-- Right `*`-orthogonal `C^{*⊥} = {x | ∀ c ∈ C, genStarDot φRow φCol φScalar c x = 0}`. -/
def genRightStarOrth (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R) (C : Set (ι → R)) :
    Set (ι → R) := {x | ∀ c ∈ C, genStarDot φRow φCol φScalar c x = 0}
/-- Definitional unfolding of `Matrix.genRightStarOrth`. -/
theorem genRightStarOrth_def (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R) (C : Set (ι → R)) :
    genRightStarOrth φRow φCol φScalar C = {x | ∀ c ∈ C, genStarDot φRow φCol φScalar c x = 0} := by
  rfl
@[simp, grind =] theorem mem_genRightStarOrth {φRow φCol : (ι → R) ≃+ (ι → R)} {φScalar : R ≃+ R}
    {C : Set (ι → R)} {x : ι → R} :
    x ∈ genRightStarOrth φRow φCol φScalar C ↔ ∀ c ∈ C, genStarDot φRow φCol φScalar c x = 0 := by
  rfl

/-- Left `∘`-orthogonal `^{⊥∘} C = {x | ∀ c ∈ C, genCircDot φRow φCol φScalar x c = 0}`. -/
def genLeftCircOrth (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R) (C : Set (ι → R)) :
    Set (ι → R) := {x | ∀ c ∈ C, genCircDot φRow φCol φScalar x c = 0}
/-- Definitional unfolding of `Matrix.genLeftCircOrth`. -/
theorem genLeftCircOrth_def (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R) (C : Set (ι → R)) :
    genLeftCircOrth φRow φCol φScalar C = {x | ∀ c ∈ C, genCircDot φRow φCol φScalar x c = 0} := by
  rfl
@[simp, grind =] theorem mem_genLeftCircOrth {φRow φCol : (ι → R) ≃+ (ι → R)} {φScalar : R ≃+ R}
    {C : Set (ι → R)} {x : ι → R} :
    x ∈ genLeftCircOrth φRow φCol φScalar C ↔ ∀ c ∈ C, genCircDot φRow φCol φScalar x c = 0 := by
  rfl

/-- Right `∘`-orthogonal `C^{∘⊥} = {x | ∀ c ∈ C, genCircDot φRow φCol φScalar c x = 0}`. -/
def genRightCircOrth (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R) (C : Set (ι → R)) :
    Set (ι → R) := {x | ∀ c ∈ C, genCircDot φRow φCol φScalar c x = 0}
/-- Definitional unfolding of `Matrix.genRightCircOrth`. -/
theorem genRightCircOrth_def (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R) (C : Set (ι → R)) :
    genRightCircOrth φRow φCol φScalar C = {x | ∀ c ∈ C, genCircDot φRow φCol φScalar c x = 0} := by
  rfl
@[simp, grind =] theorem mem_genRightCircOrth {φRow φCol : (ι → R) ≃+ (ι → R)} {φScalar : R ≃+ R}
    {C : Set (ι → R)} {x : ι → R} :
    x ∈ genRightCircOrth φRow φCol φScalar C ↔ ∀ c ∈ C, genCircDot φRow φCol φScalar c x = 0 := by
  rfl

/-- Since `φScalar` is an additive isomorphism, `genLeftStarOrth` is independent of `φScalar`. -/
@[grind =] theorem genLeftStarOrth_eq_refl (φRow φCol : (ι → R) ≃+ (ι → R))
    (φScalar : R ≃+ R) (C : Set (ι → R)) :
    genLeftStarOrth φRow φCol φScalar C = genLeftStarOrth φRow φCol (AddEquiv.refl R) C := by
  ext x; simp
/-- Since `φScalar` is an additive isomorphism, `genRightStarOrth` is independent of `φScalar`. -/
@[grind =] theorem genRightStarOrth_eq_refl (φRow φCol : (ι → R) ≃+ (ι → R))
    (φScalar : R ≃+ R) (C : Set (ι → R)) :
    genRightStarOrth φRow φCol φScalar C = genRightStarOrth φRow φCol (AddEquiv.refl R) C := by
  ext x; simp
/-- Since `φScalar` is an additive isomorphism, `genLeftCircOrth` is independent of `φScalar`. -/
@[grind =] theorem genLeftCircOrth_eq_refl (φRow φCol : (ι → R) ≃+ (ι → R))
    (φScalar : R ≃+ R) (C : Set (ι → R)) :
    genLeftCircOrth φRow φCol φScalar C = genLeftCircOrth φRow φCol (AddEquiv.refl R) C := by
  ext x; simp
/-- Since `φScalar` is an additive isomorphism, `genRightCircOrth` is independent of `φScalar`. -/
@[grind =] theorem genRightCircOrth_eq_refl (φRow φCol : (ι → R) ≃+ (ι → R))
    (φScalar : R ≃+ R) (C : Set (ι → R)) :
    genRightCircOrth φRow φCol φScalar C = genRightCircOrth φRow φCol (AddEquiv.refl R) C := by
  ext x; simp

@[simp, grind =] theorem genLeftCircOrth_symm (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R)
    (C : Set (ι → R)) :
    genLeftCircOrth φRow.symm φCol.symm φScalar.symm C = genLeftStarOrth φRow φCol φScalar C := by
  rfl
@[simp, grind =] theorem genRightCircOrth_symm (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R)
    (C : Set (ι → R)) :
    genRightCircOrth φRow.symm φCol.symm φScalar.symm C =
      genRightStarOrth φRow φCol φScalar C := by rfl

end GenScalarProducts

/-! ### Linearity, classical/Hermitian specializations, and sharpness witnesses -/

section LinearityAndSpecializations

variable {R ι : Type*} [Ring R]

private lemma symm_map_smul_of_map_smul {φ : (ι → R) ≃+ (ι → R)}
    (hφ : ∀ (r : R) (x : ι → R), φ (r • x) = r • φ x) (r : R) (x : ι → R) :
    φ.symm (r • x) = r • φ.symm x :=
  φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])

private lemma symm_map_mul_right_of_map_mul_right {φ : (ι → R) ≃+ (ι → R)}
    (hφ : ∀ (r : R) (b : ι → R), φ (fun i ↦ b i * r) = fun i ↦ φ b i * r) (r : R) (b : ι → R) :
    φ.symm (fun i ↦ b i * r) = fun i ↦ φ.symm b i * r :=
  φ.injective (by rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply])

variable [Fintype ι]

private lemma dotProduct_mul_right (a b : ι → R) (r : R) :
    (a ⬝ᵥ fun i ↦ b i * r) = (a ⬝ᵥ b) * r := by
  simp only [dotProduct, Finset.sum_mul, mul_assoc]

/-- Left `R`-linearity of `Matrix.genCircDot` when `φScalar = AddEquiv.refl R` and `φRow`
commutes with left scalar multiplication. -/
theorem genCircDot_smul_left {φRow φCol : (ι → R) ≃+ (ι → R)}
    (hφRow : ∀ (r : R) (x : ι → R), φRow (r • x) = r • φRow x) (r : R) (a b : ι → R) :
    genCircDot φRow φCol (AddEquiv.refl R) (r • a) b =
      r * genCircDot φRow φCol (AddEquiv.refl R) a b := by
  simp [genCircDot, hφRow]

/-- Left `R`-linearity of `Matrix.genStarDot` when `φScalar = AddEquiv.refl R` and `φRow`
commutes with left scalar multiplication. -/
theorem genStarDot_smul_left {φRow φCol : (ι → R) ≃+ (ι → R)}
    (hφRow : ∀ (r : R) (x : ι → R), φRow (r • x) = r • φRow x) (r : R) (a b : ι → R) :
    genStarDot φRow φCol (AddEquiv.refl R) (r • a) b =
      r * genStarDot φRow φCol (AddEquiv.refl R) a b := by
  simp [genStarDot, symm_map_smul_of_map_smul hφRow]

@[simp, grind =] theorem genCircDot_linearEquiv_smul_left (φRow : (ι → R) ≃ₗ[R] (ι → R))
    (φCol : (ι → R) ≃+ (ι → R)) (r : R) (a b : ι → R) :
    genCircDot φRow.toAddEquiv φCol (AddEquiv.refl R) (r • a) b =
      r * genCircDot φRow.toAddEquiv φCol (AddEquiv.refl R) a b :=
  genCircDot_smul_left φRow.map_smul r a b

@[simp, grind =] theorem genStarDot_linearEquiv_smul_left (φRow : (ι → R) ≃ₗ[R] (ι → R))
    (φCol : (ι → R) ≃+ (ι → R)) (r : R) (a b : ι → R) :
    genStarDot φRow.toAddEquiv φCol (AddEquiv.refl R) (r • a) b =
      r * genStarDot φRow.toAddEquiv φCol (AddEquiv.refl R) a b :=
  genStarDot_smul_left φRow.map_smul r a b

/-- When `φRow` is left `R`-linear, `Matrix.genLeftStarOrth` forms a left `R`-submodule. -/
def genLeftStarOrthSubmodule (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R)
    (hφRow : ∀ (r : R) (x : ι → R), φRow (r • x) = r • φRow x)
    (C : Set (ι → R)) : Submodule R (ι → R) where
  carrier := genLeftStarOrth φRow φCol φScalar C
  zero_mem' c _ := genStarDot_zero_left φRow φCol φScalar c
  add_mem' {x y} hx hy c hc := by rw [genStarDot_add_left, hx c hc, hy c hc, add_zero]
  smul_mem' r {x} hx c hc := by
    rw [mem_genLeftStarOrth] at hx; simp only [genStarDot_eq_zero_iff] at hx ⊢
    rw [symm_map_smul_of_map_smul hφRow, smul_dotProduct, hx c hc, smul_zero]

@[simp, grind =] theorem coe_genLeftStarOrthSubmodule (φRow φCol : (ι → R) ≃+ (ι → R))
    (φScalar : R ≃+ R) (hφRow : ∀ (r : R) (x : ι → R), φRow (r • x) = r • φRow x)
    (C : Set (ι → R)) :
    (genLeftStarOrthSubmodule φRow φCol φScalar hφRow C : Set (ι → R)) =
      genLeftStarOrth φRow φCol φScalar C := by rfl

@[simp, grind =] theorem mem_genLeftStarOrthSubmodule {φRow φCol : (ι → R) ≃+ (ι → R)}
    {φScalar : R ≃+ R} {hφRow : ∀ (r : R) (x : ι → R), φRow (r • x) = r • φRow x}
    {C : Set (ι → R)} {x : ι → R} :
    x ∈ genLeftStarOrthSubmodule φRow φCol φScalar hφRow C ↔
      ∀ c ∈ C, genStarDot φRow φCol φScalar x c = 0 := by rfl

/-- When `φRow` is left `R`-linear, `Matrix.genLeftCircOrth` forms a left `R`-submodule. -/
def genLeftCircOrthSubmodule (φRow φCol : (ι → R) ≃+ (ι → R)) (φScalar : R ≃+ R)
    (hφRow : ∀ (r : R) (x : ι → R), φRow (r • x) = r • φRow x)
    (C : Set (ι → R)) : Submodule R (ι → R) where
  carrier := genLeftCircOrth φRow φCol φScalar C
  zero_mem' c _ := genCircDot_zero_left φRow φCol φScalar c
  add_mem' {x y} hx hy c hc := by rw [genCircDot_add_left, hx c hc, hy c hc, add_zero]
  smul_mem' r {x} hx c hc := by
    rw [mem_genLeftCircOrth] at hx; simp only [genCircDot_eq_zero_iff] at hx ⊢
    rw [hφRow, smul_dotProduct, hx c hc, smul_zero]

@[simp, grind =] theorem coe_genLeftCircOrthSubmodule (φRow φCol : (ι → R) ≃+ (ι → R))
    (φScalar : R ≃+ R) (hφRow : ∀ (r : R) (x : ι → R), φRow (r • x) = r • φRow x)
    (C : Set (ι → R)) :
    (genLeftCircOrthSubmodule φRow φCol φScalar hφRow C : Set (ι → R)) =
      genLeftCircOrth φRow φCol φScalar C := by rfl

@[simp, grind =] theorem mem_genLeftCircOrthSubmodule {φRow φCol : (ι → R) ≃+ (ι → R)}
    {φScalar : R ≃+ R} {hφRow : ∀ (r : R) (x : ι → R), φRow (r • x) = r • φRow x}
    {C : Set (ι → R)} {x : ι → R} :
    x ∈ genLeftCircOrthSubmodule φRow φCol φScalar hφRow C ↔
      ∀ c ∈ C, genCircDot φRow φCol φScalar x c = 0 := by rfl

/-- Right `R`-linearity of `Matrix.genCircDot` when `φScalar = AddEquiv.refl R` and `φCol`
commutes with coordinatewise right multiplication. -/
theorem genCircDot_mul_right {φRow φCol : (ι → R) ≃+ (ι → R)}
    (hφCol : ∀ (r : R) (b : ι → R), φCol (fun i ↦ b i * r) = fun i ↦ φCol b i * r)
    (r : R) (a b : ι → R) :
    genCircDot φRow φCol (AddEquiv.refl R) a (fun i ↦ b i * r) =
      genCircDot φRow φCol (AddEquiv.refl R) a b * r := by
  simp [genCircDot, hφCol, dotProduct_mul_right]

/-- Right `R`-linearity of `Matrix.genStarDot` when `φScalar = AddEquiv.refl R` and `φCol`
commutes with coordinatewise right multiplication. -/
theorem genStarDot_mul_right {φRow φCol : (ι → R) ≃+ (ι → R)}
    (hφCol : ∀ (r : R) (b : ι → R), φCol (fun i ↦ b i * r) = fun i ↦ φCol b i * r)
    (r : R) (a b : ι → R) :
    genStarDot φRow φCol (AddEquiv.refl R) a (fun i ↦ b i * r) =
      genStarDot φRow φCol (AddEquiv.refl R) a b * r := by
  simp [genStarDot, symm_map_mul_right_of_map_mul_right hφCol, dotProduct_mul_right]

/-- When all three additive automorphisms are the identity, `Matrix.genStarDot` reduces to the
usual dot product. -/
@[simp, grind =] theorem genStarDot_refl (a b : ι → R) :
    genStarDot (AddEquiv.refl (ι → R)) (AddEquiv.refl (ι → R)) (AddEquiv.refl R) a b =
      a ⬝ᵥ b := by rfl

/-- When all three additive automorphisms are the identity, `Matrix.genCircDot` reduces to the
usual dot product. -/
@[simp, grind =] theorem genCircDot_refl (a b : ι → R) :
    genCircDot (AddEquiv.refl (ι → R)) (AddEquiv.refl (ι → R)) (AddEquiv.refl R) a b =
      a ⬝ᵥ b := by rfl

@[simp, grind =] theorem genLeftStarOrth_refl (φScalar : R ≃+ R) (C : Set (ι → R)) :
    genLeftStarOrth (AddEquiv.refl (ι → R)) (AddEquiv.refl (ι → R)) φScalar C = leftDotOrth C := by
  ext x; simp

@[simp, grind =] theorem genRightStarOrth_refl (φScalar : R ≃+ R) (C : Set (ι → R)) :
    genRightStarOrth (AddEquiv.refl (ι → R)) (AddEquiv.refl (ι → R)) φScalar C =
      rightDotOrth C := by ext x; simp

@[simp, grind =] theorem genLeftCircOrth_refl (φScalar : R ≃+ R) (C : Set (ι → R)) :
    genLeftCircOrth (AddEquiv.refl (ι → R)) (AddEquiv.refl (ι → R)) φScalar C = leftDotOrth C := by
  ext x; simp

@[simp, grind =] theorem genRightCircOrth_refl (φScalar : R ≃+ R) (C : Set (ι → R)) :
    genRightCircOrth (AddEquiv.refl (ι → R)) (AddEquiv.refl (ι → R)) φScalar C =
      rightDotOrth C := by ext x; simp

end LinearityAndSpecializations

section CommRightLinearity

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Over a commutative ring, if `φCol` is `R`-linear and `φScalar = AddEquiv.refl R`, then
`Matrix.genCircDot` is `R`-linear in its right argument. -/
theorem genCircDot_smul_right {φRow φCol : (ι → R) ≃+ (ι → R)}
    (hφCol : ∀ (r : R) (b : ι → R), φCol (r • b) = r • φCol b) (r : R) (a b : ι → R) :
    genCircDot φRow φCol (AddEquiv.refl R) a (r • b) =
      r * genCircDot φRow φCol (AddEquiv.refl R) a b := by simp [genCircDot, hφCol]

/-- Over a commutative ring, if `φCol` is `R`-linear and `φScalar = AddEquiv.refl R`, then
`Matrix.genStarDot` is `R`-linear in its right argument. -/
theorem genStarDot_smul_right {φRow φCol : (ι → R) ≃+ (ι → R)}
    (hφCol : ∀ (r : R) (b : ι → R), φCol (r • b) = r • φCol b) (r : R) (a b : ι → R) :
    genStarDot φRow φCol (AddEquiv.refl R) a (r • b) =
      r * genStarDot φRow φCol (AddEquiv.refl R) a b := by
  simp [genStarDot, symm_map_smul_of_map_smul hφCol]

end CommRightLinearity

section HermitianSpecialization

variable {R ι : Type*} [Ring R] [StarRing R] [Fintype ι]

/-- Over a `*`-ring, choosing `φRow = AddEquiv.refl _` and `φCol = starAddEquiv` turns
`Matrix.genStarDot` into the Hermitian scalar product `a ⬝ᵥ star b`. -/
@[simp, grind =] theorem genStarDot_refl_starAddEquiv (a b : ι → R) :
    genStarDot (AddEquiv.refl (ι → R)) starAddEquiv (AddEquiv.refl R) a b = a ⬝ᵥ star b := by rfl

/-- Over a `*`-ring, choosing `φRow = AddEquiv.refl _` and `φCol = starAddEquiv` turns
`Matrix.genCircDot` into the Hermitian scalar product `a ⬝ᵥ star b`. -/
@[simp, grind =] theorem genCircDot_refl_starAddEquiv (a b : ι → R) :
    genCircDot (AddEquiv.refl (ι → R)) starAddEquiv (AddEquiv.refl R) a b = a ⬝ᵥ star b := by rfl

/-- Coordinatewise sum formula `∑ i, a i * star (b i)` for the Hermitian specialization of
`Matrix.genStarDot`. -/
theorem genStarDot_refl_starAddEquiv_eq_sum (a b : ι → R) :
    genStarDot (AddEquiv.refl (ι → R)) starAddEquiv (AddEquiv.refl R) a b =
      ∑ i, a i * star (b i) := by rfl

/-- Coordinatewise sum formula `∑ i, a i * star (b i)` for the Hermitian specialization of
`Matrix.genCircDot`. -/
theorem genCircDot_refl_starAddEquiv_eq_sum (a b : ι → R) :
    genCircDot (AddEquiv.refl (ι → R)) starAddEquiv (AddEquiv.refl R) a b =
      ∑ i, a i * star (b i) := by rfl

end HermitianSpecialization

section NonSymmetryAndNonLinearityWitnesses

private def finThreeCycleAddEquiv (R : Type*) [Add R] : (Fin 3 → R) ≃+ (Fin 3 → R) where
  toFun b := ![b 1, b 2, b 0]
  invFun b := ![b 2, b 0, b 1]
  left_inv b := by ext i; fin_cases i <;> rfl
  right_inv b := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl

/-- Witness showing that `Matrix.genStarDot` is not symmetric in general, even over `ℤ/2ℤ`. -/
theorem exists_genStarDot_ne_comm :
    ∃ (φRow φCol : (Fin 3 → ZMod 2) ≃+ (Fin 3 → ZMod 2)) (a b : Fin 3 → ZMod 2),
      genStarDot φRow φCol (AddEquiv.refl (ZMod 2)) a b ≠
        genStarDot φRow φCol (AddEquiv.refl (ZMod 2)) b a :=
  ⟨AddEquiv.refl _, finThreeCycleAddEquiv (ZMod 2), ![1, 0, 0], ![0, 0, 1], by decide⟩

/-- Witness showing that `Matrix.genCircDot` is not symmetric in general, even over `ℤ/2ℤ`. -/
theorem exists_genCircDot_ne_comm :
    ∃ (φRow φCol : (Fin 3 → ZMod 2) ≃+ (Fin 3 → ZMod 2)) (a b : Fin 3 → ZMod 2),
      genCircDot φRow φCol (AddEquiv.refl (ZMod 2)) a b ≠
        genCircDot φRow φCol (AddEquiv.refl (ZMod 2)) b a :=
  ⟨AddEquiv.refl _, finThreeCycleAddEquiv (ZMod 2), ![1, 0, 0], ![0, 1, 0], by decide⟩

private noncomputable def frobZeroFourAddEquiv :
    (Fin 2 → GaloisField 2 2) ≃+ (Fin 2 → GaloisField 2 2) := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  have h2 : (2 : GaloisField 2 2) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hcard
  have hinv : Function.Involutive (fun x : Fin 2 → GaloisField 2 2 ↦ ![(x 0) ^ 2, x 1]) := by
    intro x
    obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
    have h3 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
    ext i; fin_cases i
    · obtain ⟨k, hk⟩ := (TauCeti.finFourEquiv hcard hω).surjective (x 0)
      simp only [Fin.zero_eta, cons_val_zero]; rw [← hk, TauCeti.finFourEquiv_apply]
      fin_cases k
      · simp
      · simp
      · simp only [Fin.reduceFinMk, cons_val]; linear_combination ω * h3
      · simp only [Fin.reduceFinMk, cons_val]; linear_combination (ω ^ 5 + ω ^ 2) * h3
    · rfl
  exact
    { toFun := fun x ↦ ![(x 0) ^ 2, x 1]
      invFun := fun x ↦ ![(x 0) ^ 2, x 1]
      left_inv := hinv
      right_inv := hinv
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Pi.add_apply, cons_val_zero]
          linear_combination x 0 * y 0 * h2
        · rfl }

@[simp] private theorem frobZeroFourAddEquiv_apply (x : Fin 2 → GaloisField 2 2) :
    frobZeroFourAddEquiv x = ![(x 0) ^ 2, x 1] := by rfl

@[simp] private theorem frobZeroFourAddEquiv_symm_apply (x : Fin 2 → GaloisField 2 2) :
    frobZeroFourAddEquiv.symm x = ![(x 0) ^ 2, x 1] := by rfl

/-- Witness over `𝔽₄` where `φRow = AddEquiv.refl _` is `𝔽₄`-linear, so `Matrix.genStarDot` is
left `𝔽₄`-linear, yet `Matrix.genStarDot` is not right `𝔽₄`-linear. -/
theorem exists_genStarDot_not_smul_right :
    ∃ (φCol : (Fin 2 → GaloisField 2 2) ≃+ (Fin 2 → GaloisField 2 2))
      (r : GaloisField 2 2) (a b : Fin 2 → GaloisField 2 2),
      genStarDot (AddEquiv.refl _) φCol (AddEquiv.refl _) a (r • b) ≠
        r * genStarDot (AddEquiv.refl _) φCol (AddEquiv.refl _) a b := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  refine ⟨frobZeroFourAddEquiv, ω, ![1, 0], ![1, 0], fun h ↦ ?_⟩
  have heq : ω ^ 2 = ω := by simpa [genStarDot, Fin.sum_univ_two, dotProduct] using h
  have h2 : (2 : GaloisField 2 2) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hcard
  exact one_ne_zero (α := GaloisField 2 2) (by linear_combination hω - heq - ω * h2)

/-- Witness over `𝔽₄` where `φRow = AddEquiv.refl _` is `𝔽₄`-linear, so `Matrix.genCircDot` is
left `𝔽₄`-linear, yet `Matrix.genCircDot` is not right `𝔽₄`-linear. -/
theorem exists_genCircDot_not_smul_right :
    ∃ (φCol : (Fin 2 → GaloisField 2 2) ≃+ (Fin 2 → GaloisField 2 2))
      (r : GaloisField 2 2) (a b : Fin 2 → GaloisField 2 2),
      genCircDot (AddEquiv.refl _) φCol (AddEquiv.refl _) a (r • b) ≠
        r * genCircDot (AddEquiv.refl _) φCol (AddEquiv.refl _) a b := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  refine ⟨frobZeroFourAddEquiv, ω, ![1, 0], ![1, 0], fun h ↦ ?_⟩
  have heq : ω ^ 2 = ω := by simpa [genCircDot, Fin.sum_univ_two, dotProduct] using h
  have h2 : (2 : GaloisField 2 2) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hcard
  exact one_ne_zero (α := GaloisField 2 2) (by linear_combination hω - heq - ω * h2)

/-- Witness over `𝔽₄` showing that when `φRow` is only an additive automorphism (not left
`𝔽₄`-linear), `Matrix.genLeftStarOrth` need not be closed under scalar multiplication. -/
theorem exists_genLeftStarOrth_not_smul_mem :
    ∃ (φRow φCol : (Fin 2 → GaloisField 2 2) ≃+ (Fin 2 → GaloisField 2 2))
      (C : Set (Fin 2 → GaloisField 2 2)) (r : GaloisField 2 2) (x : Fin 2 → GaloisField 2 2),
      x ∈ genLeftStarOrth φRow φCol (AddEquiv.refl _) C ∧
        r • x ∉ genLeftStarOrth φRow φCol (AddEquiv.refl _) C := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  refine ⟨frobZeroFourAddEquiv, AddEquiv.refl _, {![1, 1]}, ω, ![1, 1], ?_, ?_⟩
  · simp only [mem_genLeftStarOrth, Set.mem_singleton_iff, forall_eq, genStarDot_eq_zero_iff,
      AddEquiv.refl_symm, AddEquiv.refl_apply, frobZeroFourAddEquiv_symm_apply, dotProduct,
      Fin.sum_univ_two, Fin.isValue, cons_val_zero, cons_val_one, one_pow, mul_one]
    exact CharTwo.add_self_eq_zero 1
  · simp only [mem_genLeftStarOrth, Set.mem_singleton_iff, forall_eq, genStarDot_eq_zero_iff,
      AddEquiv.refl_symm, AddEquiv.refl_apply, frobZeroFourAddEquiv_symm_apply, dotProduct,
      Fin.sum_univ_two]
    intro h
    have hsum : ω ^ 2 + ω = 0 := by simpa using h
    exact one_ne_zero (α := GaloisField 2 2) (by linear_combination hω - hsum)

end NonSymmetryAndNonLinearityWitnesses

end Matrix

end Papers.arxiv_2411_09829
