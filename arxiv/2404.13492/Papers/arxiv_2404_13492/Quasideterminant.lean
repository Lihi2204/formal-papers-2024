module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Wang, Shi-Hao Li, Kang-Ya Lu,
   Jian-Qing Sun, "Discrete non-commutative hungry Toda lattice and its application in matrix
   computation", arXiv:2404.13492, https://arxiv.org/abs/2404.13492. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.13492/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.LinearAlgebra.NoncommMatrix.DivisionRingRank

/-!
# Quasi-Determinants over Associative Rings and Skew Fields

This module formalizes the theory of Gelfand–Retakh quasi-determinants over arbitrary associative
unital rings and division rings (skew fields), together with block-transpose compatibility,
Cramer-type linear-system characterization, the non-commutative Jacobi (Sylvester) identity, and
row/column homological relations.

Working over an arbitrary associative ring `R` without commutativity hypotheses allows downstream
applications simultaneously over skew fields `D`, matrix algebras `Matrix (Fin p) (Fin p) ℝ`, and
matrix polynomial rings `Polynomial (Matrix (Fin p) (Fin p) ℝ)`.

## Main declarations

- `deletedIdxEquiv`, `deletedSubmatrix`, `deletedRow`, `deletedCol`:
  deleted `(i, j)` submatrix and border row/column vectors of a square matrix `A : Matrix n n R`.
- `quasiDet`: the `(i, j)` quasi-determinant
  `A i j - (deletedRow A i j * Ring.inverse (deletedSubmatrix A i j) * deletedCol A i j) () ()`,
  with `quasiDet_unique`, `quasiDet_reindex`, `quasiDet_map_ringHom`,
  `quasiDet_fromBlocks_inr_inr`, `quasiDet_fin_last`, and
  `isUnit_deletedSubmatrix_fin_last_iff`.
- `blockTranspose`: block-level transpose `(M j i)ᵀ` on `Matrix m n (Matrix p q S)`, with
  functoriality over `[CommSemiring S]` (`blockTranspose_mul`) and quasi-determinant
  compatibility over `[CommRing S]` (`quasiDet_blockTranspose`).
- `isUnit_and_ringInverse_apply_eq_quasiDet`, `ringInverse_apply_eq_inv_quasiDet`:
  block-Schur invertibility and inverse-entry formula `(A⁻¹)_{i,j} = |A|_{j,i}⁻¹`.
- `quasiDet_linear_system_iff`, `quasiDet_linear_system_divRing_iff`: solution
  characterization `A x = ξ ↔ ∀ i, x i = ∑ j, |A|_{j,i}⁻¹ * ξ j` for non-commutative linear
  systems.
- `quasiDet_jacobi_block3`, `quasiDet_jacobi_indexed`,
  `quasiDet_jacobi_fin_zero_last`: non-commutative Jacobi / Sylvester identity in `3 × 3`
  bordered block form, general indexed form, and `Fin (n + 2)` bordered form.
- `quasiDet_homological_row_block3`, `quasiDet_homological_col_block3`,
  `borderLastCol`, `ringInverse_quasiDet_mul_quasiDet_col_shift`: row and column
  homological relations and pivot-row invariance for last-column bordered matrices.
- `benchmarkBlockMatrix`, `quasiDet_benchmarkBlockMatrix_one_one`,
  `quasiDet_benchmarkBlockMatrix_ne_reversed`: concrete `2 × 2` non-vacuity benchmark over
  `Matrix (Fin 2) (Fin 2) ℝ` with non-commuting matrix blocks.

## Source correspondence

- Zheng Wang, Shi-Hao Li, Kang-Ya Lu, and Jian-Qing Sun, *Discrete non-commutative hungry Toda
  lattice and its application in matrix computation* (`arXiv:2404.13492v1`), Appendix A
  ("Quasi-determinants", lines 1110–1191):
  - Definition of `|A|_{i,j}` and inverse formula `A⁻¹ = (|A|_{j,i}⁻¹)` (lines 1113–1121):
    `deletedSubmatrix`, `deletedRow`, `deletedCol`, `quasiDet`,
    `isUnit_and_ringInverse_apply_eq_quasiDet`, `ringInverse_apply_eq_inv_quasiDet`.
  - Proposition A.1 (`\label{e}`, lines 1124–1137): `quasiDet_linear_system_iff`,
    `quasiDet_linear_system_divRing_iff`.
  - Non-commutative Jacobi / Sylvester identity (`\label{51}`, lines 1140–1158):
    `quasiDet_jacobi_block3`, `quasiDet_jacobi_indexed`,
    `quasiDet_jacobi_fin_zero_last`.
  - Homological relations (`\label{qq}`, lines 1160–1189):
    `quasiDet_homological_row_block3`, `quasiDet_homological_col_block3`,
    `ringInverse_quasiDet_mul_quasiDet_col_shift`.
-/

@[expose] public section

namespace Papers.arxiv_2404_13492

open Matrix
open scoped Matrix

/-! ### Core quasi-determinant definitions and reindexing invariance -/

section CoreDefs

variable {n R : Type*}

/-- Canonical bijection `{a : n // a ≠ i} ≃ {b : n // b ≠ j}` induced by `Equiv.swap i j`,
aligning the row and column index sets of the `(i, j)` deleted submatrix into a single square
index type without altering any quasi-determinant or invertibility predicate. -/
def deletedIdxEquiv [DecidableEq n] (i j : n) : {a : n // a ≠ i} ≃ {b : n // b ≠ j} where
  toFun a := ⟨Equiv.swap i j a.1, fun h ↦
    a.2 (by simpa [Equiv.swap_apply_self] using congrArg (Equiv.swap i j) h)⟩
  invFun b := ⟨Equiv.swap i j b.1, fun h ↦
    b.2 (by simpa [Equiv.swap_apply_self] using congrArg (Equiv.swap i j) h)⟩
  left_inv a := Subtype.ext (Equiv.swap_apply_self i j a.1)
  right_inv b := Subtype.ext (Equiv.swap_apply_self i j b.1)

/-- Underlying value of `deletedIdxEquiv i j a` via `Equiv.swap i j`. -/
@[simp, grind =]
theorem coe_deletedIdxEquiv_apply [DecidableEq n] (i j : n) (a : {a : n // a ≠ i}) :
    (deletedIdxEquiv i j a : n) = Equiv.swap i j a.1 := rfl

/-- Underlying value of `(deletedIdxEquiv i j).symm b` via `Equiv.swap i j`. -/
@[simp, grind =]
theorem coe_deletedIdxEquiv_symm_apply [DecidableEq n] (i j : n) (b : {b : n // b ≠ j}) :
    ((deletedIdxEquiv i j).symm b : n) = Equiv.swap i j b.1 := rfl

/-- At equal indices `i = j`, `deletedIdxEquiv i i` is the identity equivalence. -/
@[simp, grind =]
theorem deletedIdxEquiv_self [DecidableEq n] (i : n) :
    deletedIdxEquiv i i = Equiv.refl {a : n // a ≠ i} := by ext a; simp

/-- The square `(i, j)` deleted submatrix `A^{i,j}` of `A : Matrix n n R`, indexed by
`{a : n // a ≠ i}` with columns aligned via `deletedIdxEquiv i j`. -/
def deletedSubmatrix [DecidableEq n] (A : Matrix n n R) (i j : n) :
    Matrix {a : n // a ≠ i} {a : n // a ≠ i} R :=
  A.submatrix Subtype.val (Subtype.val ∘ deletedIdxEquiv i j)

/-- Definitional expansion of `deletedSubmatrix`. -/
theorem deletedSubmatrix_def [DecidableEq n] (A : Matrix n n R) (i j : n) :
    deletedSubmatrix A i j = A.submatrix Subtype.val (Subtype.val ∘ deletedIdxEquiv i j) := rfl

/-- Entrywise evaluation of `deletedSubmatrix`. -/
@[simp, grind =]
theorem deletedSubmatrix_apply [DecidableEq n] (A : Matrix n n R) (i j : n)
    (a b : {a : n // a ≠ i}) :
    deletedSubmatrix A i j a b = A a.1 (Equiv.swap i j b.1) := rfl

/-- The `i`-th row of `A : Matrix n n R` with its `j`-th entry removed, aligned with the column
indexing `{a : n // a ≠ i}` of `deletedSubmatrix A i j`. -/
def deletedRow [DecidableEq n] (A : Matrix n n R) (i j : n) :
    Matrix Unit {a : n // a ≠ i} R :=
  Matrix.of fun _ b ↦ A i (deletedIdxEquiv i j b).1

/-- Definitional expansion of `deletedRow`. -/
theorem deletedRow_def [DecidableEq n] (A : Matrix n n R) (i j : n) :
    deletedRow A i j = Matrix.of fun _ b ↦ A i (deletedIdxEquiv i j b).1 := rfl

/-- Entrywise evaluation of `deletedRow`. -/
@[simp, grind =]
theorem deletedRow_apply [DecidableEq n] (A : Matrix n n R) (i j : n)
    (u : Unit) (b : {a : n // a ≠ i}) :
    deletedRow A i j u b = A i (Equiv.swap i j b.1) := rfl

/-- The `j`-th column of `A : Matrix n n R` with its `i`-th entry removed, indexed by
`{a : n // a ≠ i}`. -/
def deletedCol (A : Matrix n n R) (i j : n) :
    Matrix {a : n // a ≠ i} Unit R :=
  Matrix.of fun a _ ↦ A a.1 j

/-- Definitional expansion of `deletedCol`. -/
theorem deletedCol_def (A : Matrix n n R) (i j : n) :
    deletedCol A i j = Matrix.of fun a _ ↦ A a.1 j := rfl

/-- Entrywise evaluation of `deletedCol`. -/
@[simp, grind =]
theorem deletedCol_apply (A : Matrix n n R) (i j : n) (a : {a : n // a ≠ i}) (u : Unit) :
    deletedCol A i j a u = A a.1 j := rfl

/-- The `(i, j)` Gelfand–Retakh quasi-determinant `|A|_{i,j}` of a square matrix
`A : Matrix n n R` over an arbitrary associative ring `R`, defined as the Schur complement
`A i j - r_i^j * (A^{i,j})⁻¹ * c_j^i` using `Ring.inverse`. -/
noncomputable def quasiDet [Fintype n] [DecidableEq n] [Ring R] (A : Matrix n n R) (i j : n) : R :=
  A i j - (deletedRow A i j * Ring.inverse (deletedSubmatrix A i j) * deletedCol A i j) () ()

/-- Definitional expansion of `quasiDet`. -/
theorem quasiDet_def [Fintype n] [DecidableEq n] [Ring R] (A : Matrix n n R) (i j : n) :
    quasiDet A i j = A i j -
      (deletedRow A i j * Ring.inverse (deletedSubmatrix A i j) * deletedCol A i j) () () := rfl

end CoreDefs

section SubmatrixEquiv

variable {k m n R S : Type*} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Ring R] [Ring S]

private lemma submatrix_mul_submatrix_symm_eq_one (A : Matrix n n R) (B : Matrix k k R)
    (er ec : k ≃ n) (hAB : A.submatrix er ec * B = 1) :
    A * B.submatrix ec.symm er.symm = 1 := by
  ext x y
  rw [Matrix.mul_apply, ← ec.sum_comp]
  have h := congrFun (congrFun hAB (er.symm x)) (er.symm y)
  rw [Matrix.mul_apply] at h
  simpa only [submatrix_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply, Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq] using h

private lemma submatrix_symm_mul_submatrix_eq_one (A : Matrix n n R) (B : Matrix k k R)
    (er ec : k ≃ n) (hBA : B * A.submatrix er ec = 1) :
    B.submatrix ec.symm er.symm * A = 1 := by
  ext x y
  rw [Matrix.mul_apply, ← er.sum_comp]
  have h := congrFun (congrFun hBA (ec.symm x)) (ec.symm y)
  rw [Matrix.mul_apply] at h
  simpa only [submatrix_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply, Matrix.one_apply,
    EmbeddingLike.apply_eq_iff_eq] using h

private lemma isUnit_submatrix_equiv_iff (A : Matrix n n R) (er ec : k ≃ n) :
    IsUnit (A.submatrix er ec) ↔ IsUnit A := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨⟨A, u.inv.submatrix ec.symm er.symm,
      submatrix_mul_submatrix_symm_eq_one A u.inv er ec (hu ▸ u.val_inv),
      submatrix_symm_mul_submatrix_eq_one A u.inv er ec (hu ▸ u.inv_val)⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have hA : (A.submatrix er ec).submatrix er.symm ec.symm = A := by ext x y; simp
    have hR₁ := submatrix_mul_submatrix_symm_eq_one _ u.inv er.symm ec.symm
      (hA.symm ▸ hu ▸ u.val_inv)
    have hR₂ := submatrix_symm_mul_submatrix_eq_one _ u.inv er.symm ec.symm
      (hA.symm ▸ hu ▸ u.inv_val)
    simp only [Equiv.symm_symm] at hR₁ hR₂
    exact ⟨⟨A.submatrix er ec, u.inv.submatrix ec er, hR₁, hR₂⟩, rfl⟩

private lemma ringInverse_submatrix_equiv (A : Matrix n n R) (er ec : k ≃ n) :
    Ring.inverse (A.submatrix er ec) = (Ring.inverse A).submatrix ec er := by
  by_cases hA : IsUnit A
  · rcases hA with ⟨u, rfl⟩
    have hSubEq : (u.val.submatrix er ec).submatrix er.symm ec.symm = u.val := by ext; simp
    have hR₁ := submatrix_mul_submatrix_symm_eq_one _ u.inv er.symm ec.symm
      (hSubEq.symm ▸ u.val_inv)
    have hR₂ := submatrix_symm_mul_submatrix_eq_one _ u.inv er.symm ec.symm
      (hSubEq.symm ▸ u.inv_val)
    simp only [Equiv.symm_symm] at hR₁ hR₂
    let u' : (Matrix k k R)ˣ := ⟨u.val.submatrix er ec, u.inv.submatrix ec er, hR₁, hR₂⟩
    change Ring.inverse u'.val = (Ring.inverse u.val).submatrix ec er
    rw [Ring.inverse_unit u', Ring.inverse_unit u]; rfl
  · have hSub : ¬ IsUnit (A.submatrix er ec) := mt (isUnit_submatrix_equiv_iff A er ec).mp hA
    rw [Ring.inverse_non_unit _ hSub, Ring.inverse_non_unit _ hA]; rfl

/-- Invertibility of `deletedSubmatrix A i j` is invariant under arbitrary equivalences
identifying `{a : n // a ≠ i}` and `{b : n // b ≠ j}` with a common finite index type `k`. -/
theorem isUnit_deletedSubmatrix_iff_of_equiv (A : Matrix n n R) (i j : n)
    (e₁ : k ≃ {a : n // a ≠ i}) (e₂ : k ≃ {b : n // b ≠ j}) :
    IsUnit (deletedSubmatrix A i j) ↔
      IsUnit (A.submatrix (Subtype.val ∘ e₁) (Subtype.val ∘ e₂)) := by
  have hEq : A.submatrix (Subtype.val ∘ e₁) (Subtype.val ∘ e₂) =
      (deletedSubmatrix A i j).submatrix e₁ (e₂.trans (deletedIdxEquiv i j).symm) := by
    ext x y; simp [deletedSubmatrix_def]
  rw [hEq, isUnit_submatrix_equiv_iff]

/-- Representation of `quasiDet A i j` under arbitrary equivalences `e₁ : k ≃ {a : n // a ≠ i}`
and `e₂ : k ≃ {b : n // b ≠ j}`, showing independence of the auxiliary index identification. -/
theorem quasiDet_eq_of_equiv (A : Matrix n n R) (i j : n)
    (e₁ : k ≃ {a : n // a ≠ i}) (e₂ : k ≃ {b : n // b ≠ j}) :
    quasiDet A i j = A i j -
      (Matrix.of (fun _ : Unit ↦ fun b : k ↦ A i (e₂ b).1) *
        Ring.inverse (A.submatrix (Subtype.val ∘ e₁) (Subtype.val ∘ e₂)) *
        Matrix.of (fun a : k ↦ fun _ : Unit ↦ A (e₁ a).1 j)) () () := by
  have hEq : A.submatrix (Subtype.val ∘ e₁) (Subtype.val ∘ e₂) =
      (deletedSubmatrix A i j).submatrix e₁ (e₂.trans (deletedIdxEquiv i j).symm) := by
    ext x y; simp [deletedSubmatrix_def]
  rw [quasiDet_def, hEq, ringInverse_submatrix_equiv]
  congr 1
  simp only [Matrix.mul_apply, Finset.sum_mul, of_apply, submatrix_apply, Equiv.trans_apply]
  rw [← e₁.sum_comp]
  refine Fintype.sum_congr _ _ fun b ↦ ?_
  rw [← (e₂.trans (deletedIdxEquiv i j).symm).sum_comp]
  refine Fintype.sum_congr _ _ fun a ↦ ?_
  simp [Equiv.swap_apply_self]

/-- On a singleton index type `[Unique n]`, the quasi-determinant `quasiDet A i i` equals the
single matrix entry `A i i`. -/
@[simp, grind =]
theorem quasiDet_unique [Unique n] (A : Matrix n n R) (i : n) :
    quasiDet A i i = A i i := by
  have : IsEmpty {a : n // a ≠ i} := ⟨fun a ↦ a.2 (Subsingleton.elim a.1 i)⟩
  rw [quasiDet_def, Matrix.mul_apply]
  simp

/-- Reindexing rows by `e₁` and columns by `e₂` transports quasi-determinants via
`quasiDet (Matrix.reindex e₁ e₂ A) (e₁ i) (e₂ j) = quasiDet A i j`. -/
@[grind =]
theorem quasiDet_reindex (e₁ e₂ : m ≃ n) (A : Matrix m m R) (i j : m) :
    quasiDet (Matrix.reindex e₁ e₂ A) (e₁ i) (e₂ j) = quasiDet A i j := by
  let er : {a : m // a ≠ i} ≃ {x : n // x ≠ e₁ i} :=
    ⟨fun a ↦ ⟨e₁ a.1, fun h ↦ a.2 (e₁.injective h)⟩,
      fun x ↦ ⟨e₁.symm x.1, fun h ↦ x.2 (by simpa using congrArg e₁ h)⟩,
      fun a ↦ Subtype.ext (e₁.symm_apply_apply a.1),
      fun x ↦ Subtype.ext (e₁.apply_symm_apply x.1)⟩
  let ec : {a : m // a ≠ i} ≃ {y : n // y ≠ e₂ j} :=
    (deletedIdxEquiv i j).trans
      ⟨fun b ↦ ⟨e₂ b.1, fun h ↦ b.2 (e₂.injective h)⟩,
        fun y ↦ ⟨e₂.symm y.1, fun h ↦ y.2 (by simpa using congrArg e₂ h)⟩,
        fun b ↦ Subtype.ext (e₂.symm_apply_apply b.1),
        fun y ↦ Subtype.ext (e₂.apply_symm_apply y.1)⟩
  have hSub : (Matrix.reindex e₁ e₂ A).submatrix (Subtype.val ∘ er) (Subtype.val ∘ ec) =
      deletedSubmatrix A i j := by ext a b; simp [er, ec]
  have hRow : Matrix.of (fun _ : Unit ↦ fun b : {a : m // a ≠ i} ↦
      (Matrix.reindex e₁ e₂ A) (e₁ i) (ec b).1) = deletedRow A i j := by ext u b; simp [ec]
  have hCol : Matrix.of (fun a : {a : m // a ≠ i} ↦ fun _ : Unit ↦
      (Matrix.reindex e₁ e₂ A) (er a).1 (e₂ j)) = deletedCol A i j := by ext a u; simp [er]
  rw [quasiDet_eq_of_equiv (Matrix.reindex e₁ e₂ A) (e₁ i) (e₂ j) er ec, hSub, hRow, hCol,
    quasiDet_def]
  simp

private lemma map_ringHom_ringInverse (φ : R →+* S) {M : Matrix k k R} (hM : IsUnit M) :
    Ring.inverse (M.map φ) = (Ring.inverse M).map φ := by
  rcases hM with ⟨u, rfl⟩
  have h₁ : u.val.map φ * u.inv.map φ = 1 := by
    rw [← Matrix.map_mul, u.val_inv, Matrix.map_one φ (map_zero φ) (map_one φ)]
  have h₂ : u.inv.map φ * u.val.map φ = 1 := by
    rw [← Matrix.map_mul, u.inv_val, Matrix.map_one φ (map_zero φ) (map_one φ)]
  let uφ : (Matrix k k S)ˣ := ⟨u.val.map φ, u.inv.map φ, h₁, h₂⟩
  change Ring.inverse uφ.val = (Ring.inverse u.val).map φ
  rw [Ring.inverse_unit uφ, Ring.inverse_unit u]; rfl

/-- Any ring homomorphism `φ : R →+* S` preserves the `(i, j)` quasi-determinant whenever the
deleted submatrix `deletedSubmatrix A i j` is a unit. -/
theorem quasiDet_map_ringHom (φ : R →+* S) (A : Matrix n n R) (i j : n)
    (h : IsUnit (deletedSubmatrix A i j)) :
    quasiDet (A.map φ) i j = φ (quasiDet A i j) := by
  have hSub : deletedSubmatrix (A.map φ) i j = (deletedSubmatrix A i j).map φ := by ext a b; simp
  have hRow : deletedRow (A.map φ) i j = (deletedRow A i j).map φ := by ext u b; simp
  have hCol : deletedCol (A.map φ) i j = (deletedCol A i j).map φ := by ext a u; simp
  rw [quasiDet_def, quasiDet_def, hSub, hRow, hCol, map_ringHom_ringInverse φ h,
    ← Matrix.map_mul, ← Matrix.map_mul, map_sub]; rfl

end SubmatrixEquiv

/-! ### Block transpose and quasi-determinant transpose compatibility -/

section BlockTransposeBasic

variable {l m n p q S : Type*}

/-- Block-level transpose of a block matrix `M : Matrix m n (Matrix p q S)`, transposing both
the outer `m × n` block grid and each individual `p × q` block entry `(M j i)ᵀ`. -/
def blockTranspose (M : Matrix m n (Matrix p q S)) : Matrix n m (Matrix q p S) :=
  Matrix.of fun i j ↦ (M j i)ᵀ

/-- Definitional expansion of `blockTranspose`. -/
theorem blockTranspose_def (M : Matrix m n (Matrix p q S)) :
    blockTranspose M = Matrix.of fun i j ↦ (M j i)ᵀ := rfl

/-- Block-entry evaluation of `blockTranspose`. -/
@[simp, grind =]
theorem blockTranspose_apply (M : Matrix m n (Matrix p q S)) (i : n) (j : m) :
    blockTranspose M i j = (M j i)ᵀ := rfl

/-- Applying `blockTranspose` twice recovers the original block matrix. -/
@[simp, grind =]
theorem blockTranspose_blockTranspose (M : Matrix m n (Matrix p q S)) :
    blockTranspose (blockTranspose M) = M := by ext i j a b; rfl

/-- `blockTranspose` distributes over matrix addition. -/
@[simp, grind =]
theorem blockTranspose_add [Add S] (M N : Matrix m n (Matrix p q S)) :
    blockTranspose (M + N) = blockTranspose M + (blockTranspose N) := by ext i j a b; rfl

/-- `blockTranspose` distributes over matrix subtraction. -/
@[simp, grind =]
theorem blockTranspose_sub [Sub S] (M N : Matrix m n (Matrix p q S)) :
    blockTranspose (M - N) = blockTranspose M - (blockTranspose N) := by ext i j a b; rfl

/-- `blockTranspose` preserves the identity block matrix. -/
@[simp, grind =]
theorem blockTranspose_one [DecidableEq n] [DecidableEq p] [Zero S] [One S] :
    blockTranspose (1 : Matrix n n (Matrix p p S)) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Over a commutative semiring `S`, `blockTranspose` reverses block-matrix products:
`(blockTranspose (M * N)) = blockTranspose N * (blockTranspose M)`. -/
theorem blockTranspose_mul [Fintype m] [Fintype p] [CommSemiring S]
    (M : Matrix l m (Matrix p p S)) (N : Matrix m n (Matrix p p S)) :
    blockTranspose (M * N) = blockTranspose N * (blockTranspose M) := by
  ext i k a c
  simp only [blockTranspose_apply, Matrix.mul_apply, transpose_sum, transpose_mul]

end BlockTransposeBasic

section BlockTransposeCommRing

variable {n p S : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] [CommRing S]

/-- Over a commutative ring `S`, a square block matrix `M` is a unit if and only if
`(blockTranspose M)` is a unit. -/
theorem isUnit_blockTranspose_iff (M : Matrix n n (Matrix p p S)) :
    IsUnit (blockTranspose M) ↔ IsUnit M := by
  constructor
  · rintro ⟨u, hu⟩
    have h₁ : M * (blockTranspose u.inv) = 1 := by
      rw [← blockTranspose_blockTranspose M, ← blockTranspose_mul, ← hu, u.inv_val]
      exact blockTranspose_one
    have h₂ : (blockTranspose u.inv) * M = 1 := by
      rw [← blockTranspose_blockTranspose M, ← blockTranspose_mul, ← hu, u.val_inv]
      exact blockTranspose_one
    exact ⟨⟨M, (blockTranspose u.inv), h₁, h₂⟩, rfl⟩
  · rintro ⟨u, hu⟩
    have h₁ : (blockTranspose M) * (blockTranspose u.inv) = 1 := by
      rw [← blockTranspose_mul, ← hu, u.inv_val]; exact blockTranspose_one
    have h₂ : (blockTranspose u.inv) * (blockTranspose M) = 1 := by
      rw [← blockTranspose_mul, ← hu, u.val_inv]; exact blockTranspose_one
    exact ⟨⟨(blockTranspose M), (blockTranspose u.inv), h₁, h₂⟩, rfl⟩

/-- Over a commutative ring `S`, `Ring.inverse` commutes with `blockTranspose`. -/
theorem ringInverse_blockTranspose (M : Matrix n n (Matrix p p S)) :
    Ring.inverse (blockTranspose M) = blockTranspose (Ring.inverse M) := by
  by_cases hM : IsUnit M
  · rcases hM with ⟨u, rfl⟩
    let uT : (Matrix n n (Matrix p p S))ˣ :=
      ⟨(blockTranspose u.val), (blockTranspose u.inv),
        by rw [← blockTranspose_mul, u.inv_val]; exact blockTranspose_one,
        by rw [← blockTranspose_mul, u.val_inv]; exact blockTranspose_one⟩
    change Ring.inverse uT.val = blockTranspose (Ring.inverse u.val)
    rw [Ring.inverse_unit uT, Ring.inverse_unit u]; rfl
  · have hMT : ¬ IsUnit (blockTranspose M) := mt (isUnit_blockTranspose_iff M).mp hM
    rw [Ring.inverse_non_unit _ hMT, Ring.inverse_non_unit _ hM]
    ext i j a b; rfl

/-- Over a commutative ring `S`, the `(j, i)` quasi-determinant of `(blockTranspose M)` equals the
matrix transpose `(quasiDet M i j)ᵀ` of the `(i, j)` quasi-determinant of `M`. -/
theorem quasiDet_blockTranspose (M : Matrix n n (Matrix p p S)) (i j : n) :
    quasiDet (blockTranspose M) j i = (quasiDet M i j)ᵀ := by
  rw [quasiDet_eq_of_equiv (blockTranspose M) j i (deletedIdxEquiv i j) (Equiv.refl _)]
  have hSub : (blockTranspose M).submatrix (Subtype.val ∘ deletedIdxEquiv i j)
      (Subtype.val ∘ Equiv.refl {a : n // a ≠ i}) = blockTranspose (deletedSubmatrix M i j) := by
    ext a b; simp
  have hRow : Matrix.of (fun _ : Unit ↦ fun b : {a : n // a ≠ i} ↦
      blockTranspose M j ((Equiv.refl _) b).1) = blockTranspose (deletedCol M i j) := by
    ext u b; rfl
  have hCol : Matrix.of (fun a : {a : n // a ≠ i} ↦ fun _ : Unit ↦
      blockTranspose M (deletedIdxEquiv i j a).1 i) = blockTranspose (deletedRow M i j) := by
    ext a u; rfl
  rw [hSub, hRow, hCol, ringInverse_blockTranspose, ← blockTranspose_mul, ← blockTranspose_mul,
    ← Matrix.mul_assoc, blockTranspose_apply, blockTranspose_apply, ← transpose_sub, quasiDet_def]

end BlockTransposeCommRing

/-! ### Bordered `2 × 2` block and `Fin (n + 1)` evaluation formulas -/

section BorderedFormulas

variable {k R : Type*} [Fintype k] [DecidableEq k] [Ring R]

/-- The `(Sum.inr (), Sum.inr ())` quasi-determinant of a `2 × 2` bordered block matrix
`fromBlocks A c r d` equals `d () () - (r * Ring.inverse A * c) () ()`. -/
@[simp, grind =]
theorem quasiDet_fromBlocks_inr_inr (A : Matrix k k R) (c : Matrix k Unit R)
    (r : Matrix Unit k R) (d : Matrix Unit Unit R) :
    quasiDet (fromBlocks A c r d) (Sum.inr ()) (Sum.inr ()) =
      d () () - (r * Ring.inverse A * c) () () := by
  let e : k ≃ {x : k ⊕ Unit // x ≠ Sum.inr ()} :=
    { toFun := fun x ↦ ⟨Sum.inl x, Sum.inl_ne_inr⟩
      invFun := fun x ↦ match x with
        | ⟨Sum.inl a, _⟩ => a
        | ⟨Sum.inr (), hx⟩ => (hx rfl).elim
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ match x with
        | ⟨Sum.inl _, _⟩ => rfl
        | ⟨Sum.inr (), hx⟩ => (hx rfl).elim }
  rw [quasiDet_eq_of_equiv (fromBlocks A c r d) (Sum.inr ()) (Sum.inr ()) e e]; rfl

private def finSuccAboveEquiv {n : ℕ} (p : Fin (n + 1)) :
    Fin n ≃ {x : Fin (n + 1) // x ≠ p} where
  toFun i := ⟨p.succAbove i, Fin.succAbove_ne p i⟩
  invFun x :=
    if h : x.1 < p then ⟨x.1.1, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ p.2)⟩
    else ⟨x.1.1 - 1, by
      have hgt : p < x.1 := lt_of_le_of_ne (not_lt.mp h) x.2.symm
      omega⟩
  left_inv i := by
    by_cases hi : i.castSucc < p
    · ext; simp only [Fin.succAbove_of_castSucc_lt p i hi, hi, ↓reduceDIte, Fin.val_castSucc]
    · have hle : p ≤ i.castSucc := not_lt.mp hi
      have hnlt : ¬ i.succ < p := not_lt.mpr (le_trans hle (Fin.castSucc_le_succ i))
      ext
      simp only [Fin.succAbove_of_le_castSucc p i hle, hnlt, ↓reduceDIte, Fin.val_succ,
        Nat.add_sub_cancel]
  right_inv x := by
    rcases x with ⟨x, hx⟩
    ext
    by_cases hlt : x < p
    · have hc : (⟨x.1, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ p.2)⟩ : Fin n).castSucc < p :=
        hlt
      simp only [hlt, ↓reduceDIte, Fin.succAbove_of_castSucc_lt _ _ hc, Fin.val_castSucc]
    · have hgt : p < x := lt_of_le_of_ne (not_lt.mp hlt) hx.symm
      have hle : p ≤ (⟨x.1 - 1, by omega⟩ : Fin n).castSucc := by
        rw [Fin.le_def]; change p.1 ≤ x.1 - 1; omega
      simp only [hlt, ↓reduceDIte, Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]
      omega

/-- On `Fin (n + 1)`, the `(r, c)` deleted submatrix of `M` is a unit if and only if the
order-preserving `Fin n × Fin n` submatrix `M.submatrix r.succAbove c.succAbove` is a unit. -/
theorem isUnit_deletedSubmatrix_fin_iff {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (r c : Fin (n + 1)) :
    IsUnit (deletedSubmatrix M r c) ↔ IsUnit (M.submatrix r.succAbove c.succAbove) :=
  isUnit_deletedSubmatrix_iff_of_equiv M r c (finSuccAboveEquiv r) (finSuccAboveEquiv c)

/-- On `Fin (n + 1)`, the `(Fin.last n, Fin.last n)` deleted submatrix of `M` is a unit if and
only if the leading `Fin n × Fin n` principal submatrix `M.submatrix Fin.castSucc Fin.castSucc`
is a unit. -/
theorem isUnit_deletedSubmatrix_fin_last_iff {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    IsUnit (deletedSubmatrix M (Fin.last n) (Fin.last n)) ↔
      IsUnit (M.submatrix Fin.castSucc Fin.castSucc) := by
  simpa only [Fin.succAbove_last] using
    isUnit_deletedSubmatrix_fin_iff M (Fin.last n) (Fin.last n)

/-- General `Fin (n + 1)` evaluation formula for `quasiDet M r c` in terms of `Fin.succAbove`. -/
theorem quasiDet_fin_succAbove {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (r c : Fin (n + 1)) :
    quasiDet M r c = M r c -
      (Matrix.of (fun _ : Unit ↦ fun j : Fin n ↦ M r (c.succAbove j)) *
        Ring.inverse (M.submatrix r.succAbove c.succAbove) *
        Matrix.of (fun i : Fin n ↦ fun _ : Unit ↦ M (r.succAbove i) c)) () () :=
  quasiDet_eq_of_equiv M r c (finSuccAboveEquiv r) (finSuccAboveEquiv c)

/-- Explicit evaluation formula for the bottom-right `(Fin.last n, Fin.last n)` quasi-determinant
of `M : Matrix (Fin (n + 1)) (Fin (n + 1)) R` in terms of its leading `Fin n × Fin n` principal
submatrix `M.submatrix Fin.castSucc Fin.castSucc`. -/
theorem quasiDet_fin_last {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    quasiDet M (Fin.last n) (Fin.last n) = M (Fin.last n) (Fin.last n) -
      (Matrix.of (fun _ : Unit ↦ fun j : Fin n ↦ M (Fin.last n) j.castSucc) *
        Ring.inverse (M.submatrix Fin.castSucc Fin.castSucc) *
        Matrix.of (fun i : Fin n ↦ fun _ : Unit ↦ M i.castSucc (Fin.last n))) () () := by
  simpa only [Fin.succAbove_last] using quasiDet_fin_succAbove M (Fin.last n) (Fin.last n)

end BorderedFormulas

/-! ### Inverse entry formula and non-commutative linear systems -/

section InverseAndLinearSystemRing

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]

private def pivotSumEquiv (i : n) : ({a : n // a ≠ i} ⊕ Unit) ≃ n where
  toFun := Sum.elim Subtype.val (fun _ ↦ i)
  invFun x := if hx : x = i then Sum.inr () else Sum.inl ⟨x, hx⟩
  left_inv
    | Sum.inl a => by simp [a.2]
    | Sum.inr () => by simp
  right_inv x := by by_cases hx : x = i <;> simp [hx]

private lemma unit1x1_mul_ringInverse {s : R} (hs : IsUnit s) :
    (Matrix.of fun _ _ : Unit ↦ s) * (Matrix.of fun _ _ : Unit ↦ Ring.inverse s) = 1 := by
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply, Ring.mul_inverse_cancel s hs]

private lemma ringInverse_mul_unit1x1 {s : R} (hs : IsUnit s) :
    (Matrix.of fun _ _ : Unit ↦ Ring.inverse s) * (Matrix.of fun _ _ : Unit ↦ s) = 1 := by
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply, Ring.inverse_mul_cancel s hs]

/-- If both the `(j, i)` deleted submatrix `deletedSubmatrix A j i` and the `(j, i)`
quasi-determinant `quasiDet A j i` are units, then `A` is a unit and the `(i, j)` entry of
`Ring.inverse A` equals `Ring.inverse (quasiDet A j i)`. -/
theorem isUnit_and_ringInverse_apply_eq_quasiDet (A : Matrix n n R) {i j : n}
    (hSub : IsUnit (deletedSubmatrix A j i)) (hQ : IsUnit (quasiDet A j i)) :
    IsUnit A ∧ Ring.inverse A i j = Ring.inverse (quasiDet A j i) := by
  let er : ({a : n // a ≠ j} ⊕ Unit) ≃ n := pivotSumEquiv j
  let ec : ({a : n // a ≠ j} ⊕ Unit) ≃ n :=
    (Equiv.sumCongr (deletedIdxEquiv j i) (Equiv.refl Unit)).trans (pivotSumEquiv i)
  have hBlock : A.submatrix er ec =
      fromBlocks (deletedSubmatrix A j i) (deletedCol A j i) (deletedRow A j i)
        (Matrix.of fun _ _ ↦ A j i) := by
    ext x y; rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩ <;> rfl
  have hSchur : (Matrix.of fun _ _ : Unit ↦ A j i) -
      deletedRow A j i * Ring.inverse (deletedSubmatrix A j i) * deletedCol A j i =
      Matrix.of fun _ _ : Unit ↦ quasiDet A j i := by ext ⟨⟩ ⟨⟩; rfl
  have hS₁ := hSchur ▸ unit1x1_mul_ringInverse hQ
  have hS₂ := hSchur ▸ ringInverse_mul_unit1x1 hQ
  have hW₁ := Ring.mul_inverse_cancel _ hSub
  have hW₂ := Ring.inverse_mul_cancel _ hSub
  have hUnitB : IsUnit (A.submatrix er ec) :=
    hBlock ▸ isUnit_fromBlocks_of_schur _ _ _ _ _ _ hW₁ hW₂ hS₁ hS₂
  refine ⟨(isUnit_submatrix_equiv_iff A er ec).mp hUnitB, ?_⟩
  have hInvEq : Ring.inverse (A.submatrix er ec) (Sum.inr ()) (Sum.inr ()) =
      Ring.inverse A i j :=
    congrFun (congrFun (ringInverse_submatrix_equiv A er ec) (Sum.inr ())) (Sum.inr ())
  rw [← hInvEq, hBlock, ringInverse_fromBlocks_eq_noncommBlockInv _ _ _ _ _ _ hW₁ hW₂ hS₁ hS₂]; rfl

/-- Cramer-type characterization of solutions to a non-commutative linear system `A x = ξ` over an
associative ring `R`: when all deleted submatrices `deletedSubmatrix A i j` and quasi-determinants
`quasiDet A i j` are units, `∀ i, ∑ k, A i k * x k = ξ i` holds if and only if
`∀ i, x i = ∑ j, Ring.inverse (quasiDet A j i) * ξ j`. -/
theorem quasiDet_linear_system_iff (A : Matrix n n R)
    (hSub : ∀ i j, IsUnit (deletedSubmatrix A i j))
    (hQuasi : ∀ i j, IsUnit (quasiDet A i j)) (x ξ : n → R) :
    (∀ i, ∑ k, A i k * x k = ξ i) ↔
      (∀ i, x i = ∑ j, Ring.inverse (quasiDet A j i) * ξ j) := by
  by_cases hn : Nonempty n
  · rcases hn with ⟨i₀⟩
    have hUnitA : IsUnit A :=
      (isUnit_and_ringInverse_apply_eq_quasiDet A (hSub i₀ i₀) (hQuasi i₀ i₀)).1
    have hEntry : ∀ i j, Ring.inverse (quasiDet A j i) = Ring.inverse A i j := fun i j ↦
      (isUnit_and_ringInverse_apply_eq_quasiDet A (hSub j i) (hQuasi j i)).2.symm
    simp_rw [hEntry]
    have hL : (∀ i, ∑ k, A i k * x k = ξ i) ↔ A *ᵥ x = ξ := by simp [funext_iff, mulVec, dotProduct]
    have hR : (∀ i, x i = ∑ j, Ring.inverse A i j * ξ j) ↔ x = Ring.inverse A *ᵥ ξ := by
      simp [funext_iff, mulVec, dotProduct]
    rw [hL, hR]
    exact ⟨fun h ↦ by rw [← h, mulVec_mulVec, Ring.inverse_mul_cancel A hUnitA, one_mulVec],
      fun h ↦ by rw [h, mulVec_mulVec, Ring.mul_inverse_cancel A hUnitA, one_mulVec]⟩
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact ⟨fun _ i ↦ IsEmpty.elim ‹IsEmpty n› i, fun _ i ↦ IsEmpty.elim ‹IsEmpty n› i⟩

end InverseAndLinearSystemRing

section InverseAndLinearSystemDivRing

variable {n D : Type*} [Fintype n] [DecidableEq n] [DivisionRing D]

/-- Over a division ring `D`, if `deletedSubmatrix A j i` is a unit and `quasiDet A j i ≠ 0`, then
`A` is a unit and `Ring.inverse A i j = (quasiDet A j i)⁻¹`. -/
theorem ringInverse_apply_eq_inv_quasiDet (A : Matrix n n D) {i j : n}
    (hSub : IsUnit (deletedSubmatrix A j i)) (hQ : quasiDet A j i ≠ 0) :
    IsUnit A ∧ Ring.inverse A i j = (quasiDet A j i)⁻¹ := by
  simpa only [Ring.inverse_eq_inv] using
    isUnit_and_ringInverse_apply_eq_quasiDet A hSub (Ne.isUnit hQ)

/-- Over a division ring `D`, when all deleted submatrices `deletedSubmatrix A i j` are units and
all quasi-determinants `quasiDet A i j` are nonzero, a vector `x : n → D` solves
`∀ i, ∑ k, A i k * x k = ξ i` if and only if `∀ i, x i = ∑ j, (quasiDet A j i)⁻¹ * ξ j`. -/
theorem quasiDet_linear_system_divRing_iff (A : Matrix n n D)
    (hSub : ∀ i j, IsUnit (deletedSubmatrix A i j))
    (hQuasi : ∀ i j, quasiDet A i j ≠ 0) (x ξ : n → D) :
    (∀ i, ∑ k, A i k * x k = ξ i) ↔
      (∀ i, x i = ∑ j, (quasiDet A j i)⁻¹ * ξ j) := by
  simpa only [Ring.inverse_eq_inv] using
    quasiDet_linear_system_iff A hSub (fun i j ↦ Ne.isUnit (hQuasi i j)) x ξ

end InverseAndLinearSystemDivRing

/-! ### Non-commutative Jacobi / Sylvester identity -/

section JacobiIdentity

variable {k m R : Type*} [Fintype k] [DecidableEq k] [Fintype m] [DecidableEq m] [Ring R]

/-- Non-commutative Jacobi (Sylvester) identity on a `3 × 3` bordered block matrix indexed by
`(k ⊕ Unit) ⊕ Unit` over an arbitrary associative ring `R`. -/
theorem quasiDet_jacobi_block3 (A : Matrix k k R) (B C : Matrix k Unit R)
    (D E : Matrix Unit k R) (f g h i : R)
    (hA : IsUnit A)
    (hF : IsUnit (quasiDet (fromBlocks A B D (Matrix.of fun _ _ ↦ f)) (Sum.inr ()) (Sum.inr ()))) :
    quasiDet (fromBlocks (fromBlocks A B D (Matrix.of fun _ _ ↦ f))
        (fromRows C (Matrix.of fun _ _ ↦ g)) (fromCols E (Matrix.of fun _ _ ↦ h))
        (Matrix.of fun _ _ ↦ i)) (Sum.inr ()) (Sum.inr ()) =
      quasiDet (fromBlocks A C E (Matrix.of fun _ _ ↦ i)) (Sum.inr ()) (Sum.inr ()) -
        quasiDet (fromBlocks A B E (Matrix.of fun _ _ ↦ h)) (Sum.inr ()) (Sum.inr ()) *
          Ring.inverse
            (quasiDet (fromBlocks A B D (Matrix.of fun _ _ ↦ f)) (Sum.inr ()) (Sum.inr ())) *
          quasiDet (fromBlocks A C D (Matrix.of fun _ _ ↦ g)) (Sum.inr ()) (Sum.inr ()) := by
  set qF := quasiDet (fromBlocks A B D (Matrix.of fun _ _ ↦ f)) (Sum.inr ()) (Sum.inr ())
  have hSchur : (Matrix.of fun _ _ : Unit ↦ f) - D * Ring.inverse A * B =
      Matrix.of fun _ _ : Unit ↦ qF := by ext ⟨⟩ ⟨⟩; simp [qF]
  have hW₁ := Ring.mul_inverse_cancel A hA
  have hW₂ := Ring.inverse_mul_cancel A hA
  have hS₁ := hSchur ▸ unit1x1_mul_ringInverse hF
  have hS₂ := hSchur ▸ ringInverse_mul_unit1x1 hF
  rw [quasiDet_fromBlocks_inr_inr,
    ringInverse_fromBlocks_eq_noncommBlockInv A (Ring.inverse A) B D
      (Matrix.of fun _ _ ↦ f) (Matrix.of fun _ _ ↦ Ring.inverse qF) hW₁ hW₂ hS₁ hS₂,
    fromCols_mul_noncommBlockInv_mul_fromRows]
  simp only [quasiDet_fromBlocks_inr_inr, Matrix.add_apply, of_apply]
  have hProd :
      (((Matrix.of (fun _ _ : Unit ↦ h) - E * Ring.inverse A * B) *
        Matrix.of (fun _ _ : Unit ↦ Ring.inverse qF)) *
        (Matrix.of (fun _ _ : Unit ↦ g) - D * Ring.inverse A * C)) () () =
      (h - (E * Ring.inverse A * B) () ()) * Ring.inverse qF *
        (g - (D * Ring.inverse A * C) () ()) := by
    simp [Matrix.mul_apply, Matrix.sub_apply]
  rw [hProd, sub_add_eq_sub_sub]

private def twoPivotEquiv {i₁ i₂ : m} (hi : i₁ ≠ i₂) :
    (({a : m // a ≠ i₁ ∧ a ≠ i₂} ⊕ Unit) ⊕ Unit) ≃ m where
  toFun := Sum.elim (Sum.elim Subtype.val (fun _ ↦ i₁)) (fun _ ↦ i₂)
  invFun x :=
    if hx₂ : x = i₂ then Sum.inr ()
    else if hx₁ : x = i₁ then Sum.inl (Sum.inr ())
    else Sum.inl (Sum.inl ⟨x, hx₁, hx₂⟩)
  left_inv
    | Sum.inl (Sum.inl a) => by simp [a.2.1, a.2.2]
    | Sum.inl (Sum.inr ()) => by simp [hi]
    | Sum.inr () => by simp
  right_inv x := by
    by_cases hx₂ : x = i₂
    · simp [hx₂]
    · by_cases hx₁ : x = i₁ <;> simp [hx₂, hx₁, hi]

private def delSecondEquiv {p q : m} (hpq : p ≠ q) :
    ({a : m // a ≠ p ∧ a ≠ q} ⊕ Unit) ≃ {a : m // a ≠ q} where
  toFun := Sum.elim (fun a ↦ ⟨a.1, a.2.2⟩) (fun _ ↦ ⟨p, hpq⟩)
  invFun x := if hx : x.1 = p then Sum.inr () else Sum.inl ⟨x.1, hx, x.2⟩
  left_inv
    | Sum.inl a => by simp [a.2.1]
    | Sum.inr () => by simp
  right_inv x := by by_cases hx : x.1 = p <;> ext <;> simp [hx]

private noncomputable def doubleDeletedEquiv {i₁ i₂ j₁ j₂ : m}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    {a : m // a ≠ i₁ ∧ a ≠ i₂} ≃ {b : m // b ≠ j₁ ∧ b ≠ j₂} := by
  have h₁ := Fintype.card_congr ((delSecondEquiv hi).trans
    ((deletedIdxEquiv i₂ j₂).trans (delSecondEquiv hj).symm))
  simp only [Fintype.card_sum, Fintype.card_unique, Nat.add_right_cancel_iff] at h₁
  exact Fintype.equivOfCardEq h₁

private lemma quasiDet_deletedSubmatrix_eq_fromBlocks (M : Matrix m m R)
    {rDel cDel rPiv cPiv : m} (hr : rPiv ≠ rDel) (hc : cPiv ≠ cDel)
    (e₀ : k ≃ {b : m // b ≠ cPiv ∧ b ≠ cDel})
    (er₀ : k ≃ {a : m // a ≠ rPiv ∧ a ≠ rDel}) :
    quasiDet (deletedSubmatrix M rDel cDel)
        ⟨rPiv, hr⟩ ((deletedIdxEquiv rDel cDel).symm ⟨cPiv, hc⟩) =
      quasiDet (fromBlocks
        (Matrix.of fun a b : k ↦ M (er₀ a).1 (e₀ b).1)
        (Matrix.of fun a : k ↦ fun _ : Unit ↦ M (er₀ a).1 cPiv)
        (Matrix.of fun _ : Unit ↦ fun b : k ↦ M rPiv (e₀ b).1)
        (Matrix.of fun _ _ : Unit ↦ M rPiv cPiv)) (Sum.inr ()) (Sum.inr ()) := by
  let er : (k ⊕ Unit) ≃ {a : m // a ≠ rDel} :=
    (Equiv.sumCongr er₀ (Equiv.refl Unit)).trans (delSecondEquiv hr)
  let ec : (k ⊕ Unit) ≃ {a : m // a ≠ rDel} :=
    ((Equiv.sumCongr e₀ (Equiv.refl Unit)).trans (delSecondEquiv hc)).trans
      (deletedIdxEquiv rDel cDel).symm
  let B := fromBlocks
    (Matrix.of fun a b : k ↦ M (er₀ a).1 (e₀ b).1)
    (Matrix.of fun a : k ↦ fun _ : Unit ↦ M (er₀ a).1 cPiv)
    (Matrix.of fun _ : Unit ↦ fun b : k ↦ M rPiv (e₀ b).1)
    (Matrix.of fun _ _ : Unit ↦ M rPiv cPiv)
  have hReindex : Matrix.reindex er ec B = deletedSubmatrix M rDel cDel := by
    ext x y
    obtain ⟨xr, rfl⟩ := er.surjective x
    obtain ⟨yc, rfl⟩ := ec.surjective y
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    rcases xr with xr | ⟨⟩ <;> rcases yc with yc | ⟨⟩ <;>
      simp [er, ec, B, delSecondEquiv, Equiv.swap_apply_self]
  have hQ := quasiDet_reindex er ec B (Sum.inr ()) (Sum.inr ())
  rw [hReindex] at hQ
  exact hQ

/-- Indexed non-commutative Jacobi (Sylvester) identity for an arbitrary square matrix
`M : Matrix m m R` at distinct row pivots `i₁ ≠ i₂` and distinct column pivots `j₁ ≠ j₂`. -/
theorem quasiDet_jacobi_indexed (M : Matrix m m R) {i₁ i₂ j₁ j₂ : m}
    (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂)
    (hCore : IsUnit (deletedSubmatrix (deletedSubmatrix M i₂ j₂)
      ⟨i₁, hi⟩ ((deletedIdxEquiv i₂ j₂).symm ⟨j₁, hj⟩)))
    (hPivot : IsUnit (quasiDet (deletedSubmatrix M i₂ j₂)
      ⟨i₁, hi⟩ ((deletedIdxEquiv i₂ j₂).symm ⟨j₁, hj⟩))) :
    quasiDet M i₂ j₂ =
      quasiDet (deletedSubmatrix M i₁ j₁)
          ⟨i₂, hi.symm⟩ ((deletedIdxEquiv i₁ j₁).symm ⟨j₂, hj.symm⟩) -
        quasiDet (deletedSubmatrix M i₁ j₂)
            ⟨i₂, hi.symm⟩ ((deletedIdxEquiv i₁ j₂).symm ⟨j₁, hj⟩) *
          Ring.inverse (quasiDet (deletedSubmatrix M i₂ j₂)
            ⟨i₁, hi⟩ ((deletedIdxEquiv i₂ j₂).symm ⟨j₁, hj⟩)) *
          quasiDet (deletedSubmatrix M i₂ j₁)
            ⟨i₁, hi⟩ ((deletedIdxEquiv i₂ j₁).symm ⟨j₂, hj.symm⟩) := by
  let e₀ := doubleDeletedEquiv hi hj
  let er := twoPivotEquiv hi
  let ec := (Equiv.sumCongr (Equiv.sumCongr e₀ (Equiv.refl Unit)) (Equiv.refl Unit)).trans
    (twoPivotEquiv hj)
  let A : Matrix {a : m // a ≠ i₁ ∧ a ≠ i₂} {a : m // a ≠ i₁ ∧ a ≠ i₂} R :=
    Matrix.of fun a b ↦ M a.1 (e₀ b).1
  let B : Matrix {a : m // a ≠ i₁ ∧ a ≠ i₂} Unit R := Matrix.of fun a _ ↦ M a.1 j₁
  let C : Matrix {a : m // a ≠ i₁ ∧ a ≠ i₂} Unit R := Matrix.of fun a _ ↦ M a.1 j₂
  let D : Matrix Unit {a : m // a ≠ i₁ ∧ a ≠ i₂} R := Matrix.of fun _ b ↦ M i₁ (e₀ b).1
  let E : Matrix Unit {a : m // a ≠ i₁ ∧ a ≠ i₂} R := Matrix.of fun _ b ↦ M i₂ (e₀ b).1
  let Big := fromBlocks (fromBlocks A B D (Matrix.of fun _ _ ↦ M i₁ j₁))
    (fromRows C (Matrix.of fun _ _ ↦ M i₁ j₂)) (fromCols E (Matrix.of fun _ _ ↦ M i₂ j₁))
    (Matrix.of fun _ _ ↦ M i₂ j₂)
  have hReindex : Matrix.reindex er ec Big = M := by
    ext x y
    obtain ⟨xr, rfl⟩ := er.surjective x
    obtain ⟨yc, rfl⟩ := ec.surjective y
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    rcases xr with (xr | ⟨⟩) | ⟨⟩ <;> rcases yc with (yc | ⟨⟩) | ⟨⟩ <;> rfl
  have hLHS : quasiDet M i₂ j₂ = quasiDet Big (Sum.inr ()) (Sum.inr ()) := by
    rw [← hReindex]; exact quasiDet_reindex er ec Big (Sum.inr ()) (Sum.inr ())
  let swapRow : {a : m // a ≠ i₁ ∧ a ≠ i₂} ≃ {a : m // a ≠ i₂ ∧ a ≠ i₁} :=
    ⟨fun a ↦ ⟨a.1, a.2.2, a.2.1⟩, fun a ↦ ⟨a.1, a.2.2, a.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let swapCol : {b : m // b ≠ j₁ ∧ b ≠ j₂} ≃ {b : m // b ≠ j₂ ∧ b ≠ j₁} :=
    ⟨fun b ↦ ⟨b.1, b.2.2, b.2.1⟩, fun b ↦ ⟨b.1, b.2.2, b.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hT₁ := quasiDet_deletedSubmatrix_eq_fromBlocks M hi.symm hj.symm (e₀.trans swapCol) swapRow
  have hT₂ := quasiDet_deletedSubmatrix_eq_fromBlocks M hi.symm hj e₀ swapRow
  have hT₃ : quasiDet (deletedSubmatrix M i₂ j₂) ⟨i₁, hi⟩ ((deletedIdxEquiv i₂ j₂).symm ⟨j₁, hj⟩) =
      quasiDet (fromBlocks A B D (Matrix.of fun _ _ ↦ M i₁ j₁)) (Sum.inr ()) (Sum.inr ()) :=
    quasiDet_deletedSubmatrix_eq_fromBlocks M hi hj e₀ (Equiv.refl _)
  have hT₄ : quasiDet (deletedSubmatrix M i₂ j₁) ⟨i₁, hi⟩
      ((deletedIdxEquiv i₂ j₁).symm ⟨j₂, hj.symm⟩) =
      quasiDet (fromBlocks A C D (Matrix.of fun _ _ ↦ M i₁ j₂)) (Sum.inr ()) (Sum.inr ()) :=
    quasiDet_deletedSubmatrix_eq_fromBlocks M hi hj.symm (e₀.trans swapCol) (Equiv.refl _)
  have hUnitA : IsUnit A := by
    let eCoreR : {a : m // a ≠ i₁ ∧ a ≠ i₂} ≃ {x : {a : m // a ≠ i₂} // x ≠ ⟨i₁, hi⟩} :=
      ⟨fun a ↦ ⟨⟨a.1, a.2.2⟩, fun h ↦ a.2.1 (congrArg Subtype.val h)⟩,
        fun x ↦ ⟨x.1.1, fun h ↦ x.2 (Subtype.ext h), x.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let eCoreC : {a : m // a ≠ i₁ ∧ a ≠ i₂} ≃
        {y : {a : m // a ≠ i₂} // y ≠ (deletedIdxEquiv i₂ j₂).symm ⟨j₁, hj⟩} :=
      { toFun := fun b ↦
          ⟨(deletedIdxEquiv i₂ j₂).symm ⟨(e₀ b).1, (e₀ b).2.2⟩, fun h ↦ by
            have := congrArg (fun z ↦ (deletedIdxEquiv i₂ j₂ z).1) h
            exact (e₀ b).2.1 (by simpa [Equiv.swap_apply_self] using this)⟩
        invFun := fun y ↦
          e₀.symm ⟨(deletedIdxEquiv i₂ j₂ y.1).1,
            fun h ↦ y.2 (Subtype.ext (by
              simpa [Equiv.swap_apply_self] using congrArg (Equiv.swap i₂ j₂) h)),
            (deletedIdxEquiv i₂ j₂ y.1).2⟩
        left_inv := fun b ↦ by apply e₀.injective; ext; simp
        right_inv := fun y ↦ by ext; simp [Equiv.swap_apply_self] }
    have hCoreEq : (deletedSubmatrix M i₂ j₂).submatrix
        (Subtype.val ∘ eCoreR) (Subtype.val ∘ eCoreC) = A := by
      ext a b; simp [A, eCoreR, eCoreC, Equiv.swap_apply_self]
    rwa [isUnit_deletedSubmatrix_iff_of_equiv _ _ _ eCoreR eCoreC, hCoreEq] at hCore
  have hUnitF : IsUnit (quasiDet (fromBlocks A B D (Matrix.of fun _ _ ↦ M i₁ j₁))
      (Sum.inr ()) (Sum.inr ())) := hT₃ ▸ hPivot
  rw [hLHS, hT₁, hT₂, hT₃, hT₄]
  exact quasiDet_jacobi_block3 A B C D E (M i₁ j₁) (M i₁ j₂) (M i₂ j₁) (M i₂ j₂) hUnitA hUnitF

private lemma quasiDet_submatrix_succAbove_eq {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    {rDel cDel rPiv cPiv : Fin (n + 2)} {rIdx cIdx : Fin (n + 1)}
    (hr : rDel.succAbove rIdx = rPiv) (hc : cDel.succAbove cIdx = cPiv) :
    quasiDet (M.submatrix rDel.succAbove cDel.succAbove) rIdx cIdx =
      quasiDet (deletedSubmatrix M rDel cDel)
        ⟨rPiv, hr ▸ Fin.succAbove_ne rDel rIdx⟩
        ((deletedIdxEquiv rDel cDel).symm ⟨cPiv, hc ▸ Fin.succAbove_ne cDel cIdx⟩) := by
  let er : Fin (n + 1) ≃ {a : Fin (n + 2) // a ≠ rDel} := finSuccAboveEquiv rDel
  let ec : Fin (n + 1) ≃ {a : Fin (n + 2) // a ≠ rDel} :=
    (finSuccAboveEquiv cDel).trans (deletedIdxEquiv rDel cDel).symm
  have hMat : Matrix.reindex er ec (M.submatrix rDel.succAbove cDel.succAbove) =
      deletedSubmatrix M rDel cDel := by
    ext a b
    obtain ⟨xr, rfl⟩ := er.surjective a
    obtain ⟨yc, rfl⟩ := ec.surjective b
    simp only [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, deletedSubmatrix_apply]
    simp only [er, ec, Equiv.trans_apply, coe_deletedIdxEquiv_symm_apply, Equiv.swap_apply_self]
    rfl
  have hQ := quasiDet_reindex er ec (M.submatrix rDel.succAbove cDel.succAbove) rIdx cIdx
  rw [hMat] at hQ
  have hr' : er rIdx = ⟨rPiv, hr ▸ Fin.succAbove_ne rDel rIdx⟩ := Subtype.ext hr
  have hc' : ec cIdx =
      (deletedIdxEquiv rDel cDel).symm ⟨cPiv, hc ▸ Fin.succAbove_ne cDel cIdx⟩ :=
    congrArg (deletedIdxEquiv rDel cDel).symm (Subtype.ext hc)
  rw [hr', hc'] at hQ
  exact hQ.symm

/-- `Fin (n + 2)` specialization of the non-commutative Jacobi identity at row pivots
`i₁ = 0`, `i₂ = Fin.last (n + 1)` and column pivots `j₁ = (Fin.last n).castSucc`,
`j₂ = Fin.last (n + 1)`. -/
theorem quasiDet_jacobi_fin_zero_last {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (hCore : IsUnit (M.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc)))
    (hPivot : IsUnit (quasiDet (M.submatrix Fin.castSucc Fin.castSucc) 0 (Fin.last n))) :
    quasiDet M (Fin.last (n + 1)) (Fin.last (n + 1)) =
      quasiDet (M.submatrix Fin.succ ((Fin.last n).castSucc).succAbove)
          (Fin.last n) (Fin.last n) -
        quasiDet (M.submatrix Fin.succ Fin.castSucc) (Fin.last n) (Fin.last n) *
          Ring.inverse (quasiDet (M.submatrix Fin.castSucc Fin.castSucc) 0 (Fin.last n)) *
          quasiDet (M.submatrix Fin.castSucc ((Fin.last n).castSucc).succAbove) 0 (Fin.last n) := by
  have hi : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by simp [Fin.ext_iff]
  have hj : (Fin.last n).castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last (Fin.last n)
  have hCastLast : ((Fin.last n).castSucc).succAbove (Fin.last n) = Fin.last (n + 1) := by
    rw [Fin.succAbove_of_le_castSucc _ _ (le_refl _), Fin.succ_last]
  have hZeroLast : (0 : Fin (n + 2)).succAbove (Fin.last n) = Fin.last (n + 1) := by
    rw [Fin.succAbove_zero, Fin.succ_last]
  have hLastLast : (Fin.last (n + 1)).succAbove (Fin.last n) = (Fin.last n).castSucc := by
    rw [Fin.succAbove_last]
  have hLastZero : (Fin.last (n + 1)).succAbove 0 = 0 := by rw [Fin.succAbove_last]; rfl
  have h₁ := quasiDet_submatrix_succAbove_eq M hZeroLast hCastLast
  have h₂ := quasiDet_submatrix_succAbove_eq M hZeroLast hLastLast
  have h₃ := quasiDet_submatrix_succAbove_eq M hLastZero hLastLast
  have h₄ := quasiDet_submatrix_succAbove_eq M hLastZero hCastLast
  have hCore' : IsUnit (deletedSubmatrix (deletedSubmatrix M (Fin.last (n + 1)) (Fin.last (n + 1)))
      ⟨0, hi⟩ ((deletedIdxEquiv (Fin.last (n + 1)) (Fin.last (n + 1))).symm
        ⟨(Fin.last n).castSucc, hj⟩)) := by
    let eR : Fin n ≃ {x : {a : Fin (n + 2) // a ≠ Fin.last (n + 1)} // x ≠ ⟨0, hi⟩} :=
      { toFun := fun i ↦ ⟨⟨i.succ.castSucc, Fin.castSucc_ne_last i.succ⟩,
          fun h ↦ by simpa [Fin.ext_iff] using congrArg (fun z ↦ z.1.1) h⟩
        invFun := fun x ↦
          let y : Fin (n + 1) := ⟨x.1.1.1, Nat.lt_of_le_of_ne (Fin.le_last x.1.1)
            (Fin.val_ne_of_ne x.1.2)⟩
          y.pred (fun h ↦ x.2 (Subtype.ext (Fin.ext (by simpa [y] using congrArg Fin.val h))))
        left_inv := fun i ↦ by ext; simp
        right_inv := fun x ↦ by
          ext
          have hx0 : x.1.1.1 ≠ 0 := fun h ↦ x.2 (Subtype.ext (Fin.ext h))
          simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_pred]; omega }
    let eC : Fin n ≃ {y : {b : Fin (n + 2) // b ≠ Fin.last (n + 1)} //
        y ≠ (deletedIdxEquiv (Fin.last (n + 1)) (Fin.last (n + 1))).symm
          ⟨(Fin.last n).castSucc, hj⟩} :=
      { toFun := fun j ↦ ⟨⟨j.castSucc.castSucc, Fin.castSucc_ne_last j.castSucc⟩, fun h ↦ by
          have := congrArg (fun z ↦ z.1.1) h
          simp only [coe_deletedIdxEquiv_symm_apply, Equiv.swap_self, Equiv.refl_apply,
            Fin.val_castSucc, Fin.val_last] at this
          exact Nat.ne_of_lt j.2 this⟩
        invFun := fun y ↦ ⟨y.1.1.1, by
          have hlt₁ : y.1.1.1 < n + 1 :=
            Nat.lt_of_le_of_ne (Fin.le_last y.1.1) (Fin.val_ne_of_ne y.1.2)
          have hne : y.1.1.1 ≠ n := fun h ↦ y.2 (by ext; simpa [Equiv.swap_self] using h)
          omega⟩
        left_inv := fun j ↦ by ext; simp
        right_inv := fun y ↦ by ext; simp }
    rw [isUnit_deletedSubmatrix_iff_of_equiv _ _ _ eR eC]
    convert hCore using 1
    ext i j; simp [eR, eC]
  have h₁' : quasiDet (M.submatrix Fin.succ ((Fin.last n).castSucc).succAbove)
      (Fin.last n) (Fin.last n) = _ :=
    (congrArg (fun f ↦ quasiDet (M.submatrix f _) _ _) Fin.succAbove_zero).symm.trans h₁
  have h₂' : quasiDet (M.submatrix Fin.succ Fin.castSucc) (Fin.last n) (Fin.last n) = _ :=
    (show quasiDet (M.submatrix Fin.succ Fin.castSucc) (Fin.last n) (Fin.last n) =
        quasiDet (M.submatrix (0 : Fin (n + 2)).succAbove (Fin.last (n + 1)).succAbove)
          (Fin.last n) (Fin.last n) by
      rw [Fin.succAbove_zero, Fin.succAbove_last]).trans h₂
  have h₃' : quasiDet (M.submatrix Fin.castSucc Fin.castSucc) 0 (Fin.last n) = _ :=
    (show quasiDet (M.submatrix Fin.castSucc Fin.castSucc) 0 (Fin.last n) =
        quasiDet (M.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove)
          0 (Fin.last n) by
      rw [Fin.succAbove_last]).trans h₃
  have h₄' : quasiDet (M.submatrix Fin.castSucc ((Fin.last n).castSucc).succAbove)
      0 (Fin.last n) = _ :=
    (congrArg (fun f ↦ quasiDet (M.submatrix f _) _ _) Fin.succAbove_last).symm.trans h₄
  have hPivot' : IsUnit (quasiDet (deletedSubmatrix M (Fin.last (n + 1)) (Fin.last (n + 1)))
      ⟨0, hi⟩ ((deletedIdxEquiv (Fin.last (n + 1)) (Fin.last (n + 1))).symm
        ⟨(Fin.last n).castSucc, hj⟩)) := h₃' ▸ hPivot
  rw [h₁', h₂', h₃', h₄']
  exact quasiDet_jacobi_indexed M hi hj hCore' hPivot'

end JacobiIdentity

/-! ### Homological relations and last-column pivot shift -/

section HomologicalRelations

variable {k R S : Type*} [Fintype k] [DecidableEq k] [Ring R] [Ring S]

private def swapMidLastEquiv : ((k ⊕ Unit) ⊕ Unit) ≃ ((k ⊕ Unit) ⊕ Unit) where
  toFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ ↦ Sum.inr ()))
    (fun _ ↦ Sum.inl (Sum.inr ()))
  invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (fun _ ↦ Sum.inr ()))
    (fun _ ↦ Sum.inl (Sum.inr ()))
  left_inv x := by rcases x with (x | ⟨⟩) | ⟨⟩ <;> rfl
  right_inv x := by rcases x with (x | ⟨⟩) | ⟨⟩ <;> rfl

private lemma quasiDet_block3_swap_col (A : Matrix k k R) (B C : Matrix k Unit R)
    (D E : Matrix Unit k R) (f g h i : R) :
    quasiDet (fromBlocks (fromBlocks A B D (Matrix.of fun _ _ ↦ f))
        (fromRows C (Matrix.of fun _ _ ↦ g)) (fromCols E (Matrix.of fun _ _ ↦ h))
        (Matrix.of fun _ _ ↦ i)) (Sum.inr ()) (Sum.inl (Sum.inr ())) =
      quasiDet (fromBlocks (fromBlocks A C D (Matrix.of fun _ _ ↦ g))
        (fromRows B (Matrix.of fun _ _ ↦ f)) (fromCols E (Matrix.of fun _ _ ↦ i))
        (Matrix.of fun _ _ ↦ h)) (Sum.inr ()) (Sum.inr ()) := by
  let M' := fromBlocks (fromBlocks A C D (Matrix.of fun _ _ ↦ g))
    (fromRows B (Matrix.of fun _ _ ↦ f)) (fromCols E (Matrix.of fun _ _ ↦ i))
    (Matrix.of fun _ _ ↦ h)
  have hEq : Matrix.reindex (Equiv.refl _) (swapMidLastEquiv (k := k)) M' =
      fromBlocks (fromBlocks A B D (Matrix.of fun _ _ ↦ f))
        (fromRows C (Matrix.of fun _ _ ↦ g)) (fromCols E (Matrix.of fun _ _ ↦ h))
        (Matrix.of fun _ _ ↦ i) := by
    ext x y; rcases x with (x | ⟨⟩) | ⟨⟩ <;> rcases y with (y | ⟨⟩) | ⟨⟩ <;> rfl
  rw [← hEq]
  exact quasiDet_reindex (Equiv.refl _) (swapMidLastEquiv (k := k)) M' (Sum.inr ()) (Sum.inr ())

private lemma quasiDet_block3_swap_row (A : Matrix k k R) (B C : Matrix k Unit R)
    (D E : Matrix Unit k R) (f g h i : R) :
    quasiDet (fromBlocks (fromBlocks A B D (Matrix.of fun _ _ ↦ f))
        (fromRows C (Matrix.of fun _ _ ↦ g)) (fromCols E (Matrix.of fun _ _ ↦ h))
        (Matrix.of fun _ _ ↦ i)) (Sum.inl (Sum.inr ())) (Sum.inr ()) =
      quasiDet (fromBlocks (fromBlocks A B E (Matrix.of fun _ _ ↦ h))
        (fromRows C (Matrix.of fun _ _ ↦ i)) (fromCols D (Matrix.of fun _ _ ↦ f))
        (Matrix.of fun _ _ ↦ g)) (Sum.inr ()) (Sum.inr ()) := by
  let M' := fromBlocks (fromBlocks A B E (Matrix.of fun _ _ ↦ h))
    (fromRows C (Matrix.of fun _ _ ↦ i)) (fromCols D (Matrix.of fun _ _ ↦ f))
    (Matrix.of fun _ _ ↦ g)
  have hEq : Matrix.reindex (swapMidLastEquiv (k := k)) (Equiv.refl _) M' =
      fromBlocks (fromBlocks A B D (Matrix.of fun _ _ ↦ f))
        (fromRows C (Matrix.of fun _ _ ↦ g)) (fromCols E (Matrix.of fun _ _ ↦ h))
        (Matrix.of fun _ _ ↦ i) := by
    ext x y; rcases x with (x | ⟨⟩) | ⟨⟩ <;> rcases y with (y | ⟨⟩) | ⟨⟩ <;> rfl
  rw [← hEq]
  exact quasiDet_reindex (swapMidLastEquiv (k := k)) (Equiv.refl _) M' (Sum.inr ()) (Sum.inr ())

/-- Row homological relation on a `3 × 3` bordered block matrix indexed by `(k ⊕ Unit) ⊕ Unit`
over an arbitrary associative ring `R`, relating pivots `(Sum.inr (), Sum.inl (Sum.inr ()))` and
`(Sum.inr (), Sum.inr ())`. -/
theorem quasiDet_homological_row_block3 (A : Matrix k k R) (B C : Matrix k Unit R)
    (D E : Matrix Unit k R) (f g h i : R)
    (hA : IsUnit A)
    (hF : IsUnit (quasiDet (fromBlocks A B D (Matrix.of fun _ _ ↦ f)) (Sum.inr ()) (Sum.inr ())))
    (hG : IsUnit (quasiDet (fromBlocks A C D (Matrix.of fun _ _ ↦ g)) (Sum.inr ()) (Sum.inr ()))) :
    quasiDet (fromBlocks (fromBlocks A B D (Matrix.of fun _ _ ↦ f))
        (fromRows C (Matrix.of fun _ _ ↦ g)) (fromCols E (Matrix.of fun _ _ ↦ h))
        (Matrix.of fun _ _ ↦ i)) (Sum.inr ()) (Sum.inl (Sum.inr ())) =
      quasiDet (fromBlocks (fromBlocks A B D (Matrix.of fun _ _ ↦ f))
          (fromRows C (Matrix.of fun _ _ ↦ g)) (fromCols E (Matrix.of fun _ _ ↦ h))
          (Matrix.of fun _ _ ↦ i)) (Sum.inr ()) (Sum.inr ()) *
        quasiDet (fromBlocks (fromBlocks A B D (Matrix.of fun _ _ ↦ f))
          (fromRows C (Matrix.of fun _ _ ↦ g))
          (fromCols (0 : Matrix Unit k R) (Matrix.of fun _ _ ↦ (0 : R)))
          (Matrix.of fun _ _ ↦ (1 : R))) (Sum.inr ()) (Sum.inl (Sum.inr ())) := by
  rw [quasiDet_block3_swap_col A B C D E f g h i,
    quasiDet_block3_swap_col A B C D 0 f g 0 1,
    quasiDet_jacobi_block3 A C B D E g f i h hA hG,
    quasiDet_jacobi_block3 A B C D E f g h i hA hF,
    quasiDet_jacobi_block3 A C B D 0 g f 1 0 hA hG]
  set qF := quasiDet (fromBlocks A B D (Matrix.of fun _ _ ↦ f)) (Sum.inr ()) (Sum.inr ())
  set qG := quasiDet (fromBlocks A C D (Matrix.of fun _ _ ↦ g)) (Sum.inr ()) (Sum.inr ())
  set qH := quasiDet (fromBlocks A B E (Matrix.of fun _ _ ↦ h)) (Sum.inr ()) (Sum.inr ())
  set qI := quasiDet (fromBlocks A C E (Matrix.of fun _ _ ↦ i)) (Sum.inr ()) (Sum.inr ())
  have hZ₀ : quasiDet (fromBlocks A B (0 : Matrix Unit k R) (Matrix.of fun _ _ ↦ (0 : R)))
      (Sum.inr ()) (Sum.inr ()) = 0 := by simp
  have hZ₁ : quasiDet (fromBlocks A C (0 : Matrix Unit k R) (Matrix.of fun _ _ ↦ (1 : R)))
      (Sum.inr ()) (Sum.inr ()) = 1 := by simp
  rw [hZ₀, hZ₁]
  simp only [zero_sub, one_mul, sub_mul, mul_neg]
  have hCancel : qH * Ring.inverse qF * qG * (Ring.inverse qG * qF) = qH := by
    calc qH * Ring.inverse qF * qG * (Ring.inverse qG * qF)
      _ = qH * Ring.inverse qF * (qG * Ring.inverse qG) * qF := by simp only [mul_assoc]
      _ = qH * (Ring.inverse qF * qF) := by
        rw [Ring.mul_inverse_cancel qG hG, mul_one, mul_assoc]
      _ = qH := by rw [Ring.inverse_mul_cancel qF hF, mul_one]
  rw [hCancel]
  simp only [mul_assoc]
  abel

/-- Column homological relation on a `3 × 3` bordered block matrix indexed by `(k ⊕ Unit) ⊕ Unit`
over an arbitrary associative ring `R`, relating pivots `(Sum.inl (Sum.inr ()), Sum.inr ())` and
`(Sum.inr (), Sum.inr ())`. -/
theorem quasiDet_homological_col_block3 (A : Matrix k k R) (B C : Matrix k Unit R)
    (D E : Matrix Unit k R) (f g h i : R)
    (hA : IsUnit A)
    (hF : IsUnit (quasiDet (fromBlocks A B D (Matrix.of fun _ _ ↦ f)) (Sum.inr ()) (Sum.inr ())))
    (hH : IsUnit (quasiDet (fromBlocks A B E (Matrix.of fun _ _ ↦ h)) (Sum.inr ()) (Sum.inr ()))) :
    quasiDet (fromBlocks (fromBlocks A B D (Matrix.of fun _ _ ↦ f))
        (fromRows C (Matrix.of fun _ _ ↦ g)) (fromCols E (Matrix.of fun _ _ ↦ h))
        (Matrix.of fun _ _ ↦ i)) (Sum.inl (Sum.inr ())) (Sum.inr ()) =
      quasiDet (fromBlocks (fromBlocks A B D (Matrix.of fun _ _ ↦ f))
          (fromRows (0 : Matrix k Unit R) (Matrix.of fun _ _ ↦ (0 : R)))
          (fromCols E (Matrix.of fun _ _ ↦ h))
          (Matrix.of fun _ _ ↦ (1 : R))) (Sum.inl (Sum.inr ())) (Sum.inr ()) *
        quasiDet (fromBlocks (fromBlocks A B D (Matrix.of fun _ _ ↦ f))
          (fromRows C (Matrix.of fun _ _ ↦ g)) (fromCols E (Matrix.of fun _ _ ↦ h))
          (Matrix.of fun _ _ ↦ i)) (Sum.inr ()) (Sum.inr ()) := by
  rw [quasiDet_block3_swap_row A B C D E f g h i,
    quasiDet_block3_swap_row A B 0 D E f 0 h 1,
    quasiDet_jacobi_block3 A B C E D h i f g hA hH,
    quasiDet_jacobi_block3 A B 0 E D h 1 f 0 hA hH,
    quasiDet_jacobi_block3 A B C D E f g h i hA hF]
  set qF := quasiDet (fromBlocks A B D (Matrix.of fun _ _ ↦ f)) (Sum.inr ()) (Sum.inr ())
  set qG := quasiDet (fromBlocks A C D (Matrix.of fun _ _ ↦ g)) (Sum.inr ()) (Sum.inr ())
  set qH := quasiDet (fromBlocks A B E (Matrix.of fun _ _ ↦ h)) (Sum.inr ()) (Sum.inr ())
  set qI := quasiDet (fromBlocks A C E (Matrix.of fun _ _ ↦ i)) (Sum.inr ()) (Sum.inr ())
  have hZ₀ : quasiDet (fromBlocks A (0 : Matrix k Unit R) D (Matrix.of fun _ _ ↦ (0 : R)))
      (Sum.inr ()) (Sum.inr ()) = 0 := by simp
  have hZ₁ : quasiDet (fromBlocks A (0 : Matrix k Unit R) E (Matrix.of fun _ _ ↦ (1 : R)))
      (Sum.inr ()) (Sum.inr ()) = 1 := by simp
  rw [hZ₀, hZ₁]
  simp only [zero_sub, mul_one, mul_sub, neg_mul]
  have hCancel : qF * Ring.inverse qH * (qH * Ring.inverse qF * qG) = qG := by
    calc qF * Ring.inverse qH * (qH * Ring.inverse qF * qG)
      _ = qF * (Ring.inverse qH * qH) * Ring.inverse qF * qG := by simp only [mul_assoc]
      _ = (qF * Ring.inverse qF) * qG := by
        rw [Ring.inverse_mul_cancel qH hH, mul_one, mul_assoc]
      _ = qG := by rw [Ring.mul_inverse_cancel qF hF, one_mul]
  rw [hCancel]
  abel

/-- Square `(n + 1) × (n + 1)` matrix formed by appending a last column `u : Fin (n + 1) → α`
to a rectangular `(n + 1) × n` matrix `K` via `Fin.snoc`. -/
def borderLastCol {n : ℕ} {α : Type*} (K : Matrix (Fin (n + 1)) (Fin n) α)
    (u : Fin (n + 1) → α) : Matrix (Fin (n + 1)) (Fin (n + 1)) α :=
  Matrix.of fun i ↦ Fin.snoc (α := fun _ ↦ α) (K i) (u i)

/-- Definitional expansion of `borderLastCol`. -/
theorem borderLastCol_def {n : ℕ} {α : Type*} (K : Matrix (Fin (n + 1)) (Fin n) α)
    (u : Fin (n + 1) → α) :
    borderLastCol K u = Matrix.of fun i ↦ Fin.snoc (α := fun _ ↦ α) (K i) (u i) := rfl

/-- Entrywise evaluation of `borderLastCol` via `Fin.snoc`. -/
@[simp, grind =]
theorem borderLastCol_apply {n : ℕ} {α : Type*} (K : Matrix (Fin (n + 1)) (Fin n) α)
    (u : Fin (n + 1) → α) (i j : Fin (n + 1)) :
    borderLastCol K u i j = Fin.snoc (α := fun _ ↦ α) (K i) (u i) j := rfl

/-- Evaluating `borderLastCol K u` at column `j.castSucc` recovers `K i j`. -/
@[grind =]
theorem borderLastCol_apply_castSucc {n : ℕ} {α : Type*} (K : Matrix (Fin (n + 1)) (Fin n) α)
    (u : Fin (n + 1) → α) (i : Fin (n + 1)) (j : Fin n) :
    borderLastCol K u i j.castSucc = K i j := by
  rw [borderLastCol_apply, Fin.snoc_castSucc]

/-- Evaluating `borderLastCol K u` at the last column `Fin.last n` recovers `u i`. -/
@[grind =]
theorem borderLastCol_apply_last {n : ℕ} {α : Type*} (K : Matrix (Fin (n + 1)) (Fin n) α)
    (u : Fin (n + 1) → α) (i : Fin (n + 1)) :
    borderLastCol K u i (Fin.last n) = u i := by
  rw [borderLastCol_apply, Fin.snoc_last]

/-- For `borderLastCol K u`, invertibility of the `(r, Fin.last n)` deleted submatrix depends
only on `K` and is equivalent to invertibility of `K.submatrix r.succAbove id`. -/
theorem isUnit_deletedSubmatrix_borderLastCol_iff {n : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin n) R) (u : Fin (n + 1) → R) (r : Fin (n + 1)) :
    IsUnit (deletedSubmatrix (borderLastCol K u) r (Fin.last n)) ↔
      IsUnit (K.submatrix r.succAbove id) := by
  rw [isUnit_deletedSubmatrix_fin_iff, Fin.succAbove_last]
  have hSub : (borderLastCol K u).submatrix r.succAbove Fin.castSucc =
      K.submatrix r.succAbove id := by ext i j; simp
  rw [hSub]

private def finSuccAboveSumEquiv {n : ℕ} (r : Fin (n + 1)) :
    (Fin n ⊕ Unit) ≃ Fin (n + 1) :=
  (Equiv.sumCongr (finSuccAboveEquiv r) (Equiv.refl Unit)).trans (pivotSumEquiv r)

private lemma map_ringInverse_quasiDet_mul_quasiDet_borderLastCol {n : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin n) R) (u : Fin (n + 1) → R)
    (φ : R →+* S) (v : Fin (n + 1) → S) (r : Fin (n + 1))
    (hSub : IsUnit (deletedSubmatrix (borderLastCol K u) r (Fin.last n)))
    (hQ : IsUnit (quasiDet (borderLastCol K u) r (Fin.last n))) :
    φ (Ring.inverse (quasiDet (borderLastCol K u) r (Fin.last n))) *
        quasiDet (borderLastCol (K.map φ) v) r (Fin.last n) =
      (((Ring.inverse (borderLastCol K u)).map φ) *ᵥ v) (Fin.last n) := by
  set U := borderLastCol K u
  set V := borderLastCol (K.map φ) v
  let er := finSuccAboveSumEquiv r
  let ec := finSuccAboveSumEquiv (Fin.last n)
  let W := K.submatrix r.succAbove id
  let pU : Matrix (Fin n) Unit R := Matrix.of fun i _ ↦ u (r.succAbove i)
  let qU : Matrix Unit (Fin n) R := Matrix.of fun _ j ↦ K r j
  have hW : IsUnit W := (isUnit_deletedSubmatrix_borderLastCol_iff K u r).mp hSub
  have hUBlock : U.submatrix er ec = fromBlocks W pU qU (Matrix.of fun _ _ ↦ u r) := by
    ext x y
    rcases x with i | ⟨⟩ <;> rcases y with j | ⟨⟩ <;>
      simp [U, W, pU, qU, er, ec, finSuccAboveSumEquiv, finSuccAboveEquiv, pivotSumEquiv]
  have hUSub : U.submatrix r.succAbove Fin.castSucc = W := by ext i j; simp [U, W]
  have hVSub : V.submatrix r.succAbove Fin.castSucc = W.map φ := by ext i j; simp [V, W]
  have hURow : Matrix.of (fun _ : Unit ↦ fun j : Fin n ↦ U r j.castSucc) = qU := by
    ext ⟨⟩ j; simp [U, qU]
  have hUCol : Matrix.of (fun i : Fin n ↦ fun _ : Unit ↦ U (r.succAbove i) (Fin.last n)) = pU := by
    ext i ⟨⟩; simp [U, pU]
  have hVRow : Matrix.of (fun _ : Unit ↦ fun j : Fin n ↦ V r j.castSucc) = qU.map φ := by
    ext ⟨⟩ j; simp [V, qU]
  have hVCol : Matrix.of (fun i : Fin n ↦ fun _ : Unit ↦ V (r.succAbove i) (Fin.last n)) =
      Matrix.of (fun i : Fin n ↦ fun _ : Unit ↦ v (r.succAbove i)) := by ext i ⟨⟩; simp [V]
  have hQuasiU : quasiDet U r (Fin.last n) = u r - (qU * Ring.inverse W * pU) () () := by
    rw [quasiDet_fin_succAbove, Fin.succAbove_last, hUSub, hURow, hUCol]; simp [U]
  have hQuasiV : quasiDet V r (Fin.last n) =
      v r - (qU.map φ * (Ring.inverse W).map φ * Matrix.of fun i _ ↦ v (r.succAbove i)) () () := by
    rw [quasiDet_fin_succAbove, Fin.succAbove_last, hVSub, hVRow, hVCol,
      map_ringHom_ringInverse φ hW]
    simp [V]
  have hSchur : (Matrix.of fun _ _ : Unit ↦ u r) - qU * Ring.inverse W * pU =
      Matrix.of fun _ _ : Unit ↦ quasiDet U r (Fin.last n) := by ext ⟨⟩ ⟨⟩; simp [hQuasiU]
  have hW₁ := Ring.mul_inverse_cancel W hW
  have hW₂ := Ring.inverse_mul_cancel W hW
  have hS₁ := hSchur ▸ unit1x1_mul_ringInverse hQ
  have hS₂ := hSchur ▸ ringInverse_mul_unit1x1 hQ
  have hInvUBlock : Ring.inverse (U.submatrix er ec) =
      noncommBlockInv (Ring.inverse W) pU qU
        (Matrix.of fun _ _ ↦ Ring.inverse (quasiDet U r (Fin.last n))) := by
    rw [hUBlock]; exact ringInverse_fromBlocks_eq_noncommBlockInv _ _ _ _ _ _ hW₁ hW₂ hS₁ hS₂
  have hRowEntry : ∀ x : Fin n ⊕ Unit,
      Ring.inverse U (Fin.last n) (er x) = Ring.inverse (U.submatrix er ec) (Sum.inr ()) x :=
    fun x ↦ (congrFun (congrFun (ringInverse_submatrix_equiv U er ec) (Sum.inr ())) x).symm
  have hVec : (((Ring.inverse U).map φ) *ᵥ v) (Fin.last n) =
      (∑ i : Fin n, φ (Ring.inverse (U.submatrix er ec) (Sum.inr ()) (Sum.inl i)) *
        v (r.succAbove i)) +
      φ (Ring.inverse (U.submatrix er ec) (Sum.inr ()) (Sum.inr ())) * v r := by
    simp only [mulVec, dotProduct, map_apply]
    rw [← er.sum_comp, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    congr 1
    · refine Fintype.sum_congr _ _ fun i ↦ ?_
      rw [hRowEntry (Sum.inl i)]; rfl
    · rw [PUnit.default_eq_unit, hRowEntry (Sum.inr ())]; rfl
  rw [hVec, hInvUBlock, hQuasiV]
  set sInv := φ (Ring.inverse (quasiDet U r (Fin.last n)))
  have hInl : ∀ i : Fin n,
      φ ((noncommBlockInv (Ring.inverse W) pU qU
        (Matrix.of fun _ _ ↦ Ring.inverse (quasiDet U r (Fin.last n))))
          (Sum.inr ()) (Sum.inl i)) =
      -(sInv * ((qU.map φ * (Ring.inverse W).map φ) () i)) := by
    intro i
    change φ ((toBlocks₂₁ (noncommBlockInv (Ring.inverse W) pU qU
      (Matrix.of fun _ _ ↦ Ring.inverse (quasiDet U r (Fin.last n))))) () i) = _
    rw [toBlocks₂₁_noncommBlockInv, Matrix.neg_apply, map_neg, neg_inj, Matrix.mul_assoc,
      Matrix.mul_apply, Fintype.sum_unique (ι := Unit), PUnit.default_eq_unit, of_apply, map_mul,
      ← Matrix.map_mul, map_apply]
  have hInr :
      φ ((noncommBlockInv (Ring.inverse W) pU qU
        (Matrix.of fun _ _ ↦ Ring.inverse (quasiDet U r (Fin.last n))))
          (Sum.inr ()) (Sum.inr ())) = sInv := rfl
  simp_rw [hInl, hInr, neg_mul]
  rw [Finset.sum_neg_distrib, mul_sub]
  have hSum :
      sInv * ((qU.map φ * (Ring.inverse W).map φ *
        Matrix.of fun i _ ↦ v (r.succAbove i)) () ()) =
      ∑ i : Fin n, sInv * (qU.map φ * (Ring.inverse W).map φ) () i * v (r.succAbove i) := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun i ↦ by simp [mul_assoc]
  rw [hSum, sub_eq_add_neg, add_comm]

/-- Pivot-row shift invariance for bordered `(n + 1) × (n + 1)` matrices sharing their first `n`
columns up to a ring homomorphism `φ : R →+* S`: whenever the deleted submatrices and
quasi-determinants of `borderLastCol K u` at `(r₁, Fin.last n)` and `(r₂, Fin.last n)` are units,
`φ (|borderLastCol K u|_{r₁, last}⁻¹) * |borderLastCol (K.map φ) v|_{r₁, last}` equals the
corresponding product at `r₂`. -/
theorem ringInverse_quasiDet_mul_quasiDet_col_shift {n : ℕ}
    (K : Matrix (Fin (n + 1)) (Fin n) R) (u : Fin (n + 1) → R)
    (φ : R →+* S) (v : Fin (n + 1) → S) (r₁ r₂ : Fin (n + 1))
    (hSub₁ : IsUnit (deletedSubmatrix (borderLastCol K u) r₁ (Fin.last n)))
    (hSub₂ : IsUnit (deletedSubmatrix (borderLastCol K u) r₂ (Fin.last n)))
    (hQ₁ : IsUnit (quasiDet (borderLastCol K u) r₁ (Fin.last n)))
    (hQ₂ : IsUnit (quasiDet (borderLastCol K u) r₂ (Fin.last n))) :
    φ (Ring.inverse (quasiDet (borderLastCol K u) r₁ (Fin.last n))) *
        quasiDet (borderLastCol (K.map φ) v) r₁ (Fin.last n) =
      φ (Ring.inverse (quasiDet (borderLastCol K u) r₂ (Fin.last n))) *
        quasiDet (borderLastCol (K.map φ) v) r₂ (Fin.last n) :=
  (map_ringInverse_quasiDet_mul_quasiDet_borderLastCol K u φ v r₁ hSub₁ hQ₁).trans
    (map_ringInverse_quasiDet_mul_quasiDet_borderLastCol K u φ v r₂ hSub₂ hQ₂).symm

end HomologicalRelations

/-! ### Concrete non-vacuity benchmark over `Matrix (Fin 2) (Fin 2) ℝ` -/

section NonVacuityBenchmark

/-- Top-left `(0, 0)` block `[[1, 1], [0, 1]]` of `benchmarkBlockMatrix`. -/
def benchmarkBlockA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = j then 1 else 0

/-- Top-right `(0, 1)` block `[[0, 1], [1, 0]]` of `benchmarkBlockMatrix`. -/
def benchmarkBlockB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

/-- Bottom-left `(1, 0)` block `[[2, 0], [0, 1]]` of `benchmarkBlockMatrix`. -/
def benchmarkBlockC : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0

/-- Bottom-right `(1, 1)` block `[[3, 0], [0, 5]]` of `benchmarkBlockMatrix`. -/
def benchmarkBlockD : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 3 else if i = 1 ∧ j = 1 then 5 else 0

/-- Explicit `2 × 2` block matrix over the non-commutative ring `Matrix (Fin 2) (Fin 2) ℝ` whose
constituent blocks do not commute. -/
def benchmarkBlockMatrix : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℝ) :=
  Matrix.of fun r c ↦
    if r = 0 then (if c = 0 then benchmarkBlockA else benchmarkBlockB)
    else (if c = 0 then benchmarkBlockC else benchmarkBlockD)

/-- Non-commutativity witness for the off-diagonal blocks of `benchmarkBlockMatrix`. -/
theorem benchmarkBlockC_mul_benchmarkBlockB_ne_comm :
    benchmarkBlockC * benchmarkBlockB ≠ benchmarkBlockB * benchmarkBlockC := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [benchmarkBlockB, benchmarkBlockC, Matrix.mul_apply, of_apply, Fin.sum_univ_two] at h01
  norm_num at h01

private lemma ringInverse_benchmarkBlockA :
    IsUnit benchmarkBlockA ∧
      Ring.inverse benchmarkBlockA =
        Matrix.of (fun i j : Fin 2 ↦
          if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = j then 1 else 0) := by
  let AInv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then (-1 : ℝ) else if i = j then 1 else 0
  have h₁ : benchmarkBlockA * AInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [benchmarkBlockA, AInv, Matrix.mul_apply, of_apply, Matrix.one_apply,
          Fin.sum_univ_two]
        norm_num
  have h₂ : AInv * benchmarkBlockA = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp only [benchmarkBlockA, AInv, Matrix.mul_apply, of_apply, Matrix.one_apply,
          Fin.sum_univ_two]
        norm_num
  let uA : (Matrix (Fin 2) (Fin 2) ℝ)ˣ := ⟨benchmarkBlockA, AInv, h₁, h₂⟩
  exact ⟨uA.isUnit, Ring.inverse_unit uA⟩

/-- Explicit evaluation of `quasiDet benchmarkBlockMatrix 1 1` in `Matrix (Fin 2) (Fin 2) ℝ`,
yielding `[[5, -2], [-1, 5]]`. -/
theorem quasiDet_benchmarkBlockMatrix_one_one :
    quasiDet benchmarkBlockMatrix 1 1 =
      Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (5 : ℝ) else -2)
        else (if j = 0 then -1 else 5)) := by
  have hLast : (1 : Fin 2) = Fin.last 1 := rfl
  rw [hLast, quasiDet_fin_last (n := 1)]
  have hSub : benchmarkBlockMatrix.submatrix Fin.castSucc Fin.castSucc =
      Matrix.of (fun _ _ : Fin 1 ↦ benchmarkBlockA) := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j; rfl
  obtain ⟨hUA, hInvA⟩ := ringInverse_benchmarkBlockA
  rcases hUA with ⟨uA, huA⟩
  let uSub : (Matrix (Fin 1) (Fin 1) (Matrix (Fin 2) (Fin 2) ℝ))ˣ :=
    { val := Matrix.of fun _ _ ↦ benchmarkBlockA
      inv := Matrix.of fun _ _ ↦ uA.inv
      val_inv := by
        refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, ← huA]
      inv_val := by
        refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, ← huA] }
  have hInvSub : Ring.inverse (Matrix.of fun _ _ : Fin 1 ↦ benchmarkBlockA) =
      Matrix.of (fun _ _ : Fin 1 ↦ Ring.inverse benchmarkBlockA) := by
    change Ring.inverse uSub.val = _
    rw [Ring.inverse_unit uSub, ← huA, Ring.inverse_unit uA]; rfl
  rw [hSub, hInvSub, hInvA]
  ext a b
  fin_cases a <;> fin_cases b <;>
    · simp only [benchmarkBlockMatrix, benchmarkBlockB, benchmarkBlockC, benchmarkBlockD,
        Matrix.mul_apply, Matrix.sub_apply, of_apply, Fin.sum_univ_one, Fin.sum_univ_two]
      norm_num

/-- Non-commutativity sensitivity of `quasiDet`: reversing the non-commutative product
`C * A⁻¹ * B` to `B * A⁻¹ * C` yields a strictly distinct `2 × 2` real matrix. -/
theorem quasiDet_benchmarkBlockMatrix_ne_reversed :
    quasiDet benchmarkBlockMatrix 1 1 ≠
      benchmarkBlockD - benchmarkBlockB * Ring.inverse benchmarkBlockA * benchmarkBlockC := by
  rw [quasiDet_benchmarkBlockMatrix_one_one, ringInverse_benchmarkBlockA.2]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [benchmarkBlockB, benchmarkBlockC, benchmarkBlockD, Matrix.mul_apply, Matrix.sub_apply,
    of_apply, Fin.sum_univ_two] at h00
  norm_num at h00

end NonVacuityBenchmark

end Papers.arxiv_2404_13492
