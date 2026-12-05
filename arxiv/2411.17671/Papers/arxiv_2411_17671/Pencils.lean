module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Camps, Thomas Mach, Raf Vandebril,
   David S. Watkins, "The RQR algorithm", arXiv:2411.17671, https://arxiv.org/abs/2411.17671.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Hessenberg.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Matrix Pencils, Subdiagonal Poles, Pole Pencils, and Deflation

This module formalizes under standard Lean axioms the matrix-pencil foundations for the rational
QR (RQR) pole-swapping eigenvalue algorithm of Camps, Mach, Vandebril, and Watkins:

1. **Linear matrix pencils and generalized eigenvalues**: evaluation `evalPencil A B μ = A - μ • B`,
   finite generalized eigenvalues `IsGenEigenvalue`, homogeneous/projective generalized eigenvalues
   `IsHomogEigenvalue` (capturing both finite eigenvalues `(μ, 1)` and infinite eigenvalues
   `(1, 0)`), equivalence with nonzero generalized eigenvectors `A *ᵥ v = μ • (B *ᵥ v)`, and
   reduction of the standard eigenvalue problem `A - μ • 1` to unitary pencils `A - μ • U`.
2. **Strict and unitary pencil equivalence**: `AreEquivPencils` and `AreUnitarilyEquiv`, their
   equivalence-relation structure, invariance of finite and projective spectra, determinant scaling
   by unit-modulus factors, and preservation of unitarity of the second pencil matrix.
3. **Hessenberg pencils, subdiagonal poles, and the pole pencil**: `IsHessenbergPencil`,
   `IsHessenbergTriangularPencil`, and the RQR state space `IsUnitaryHessenbergPencil`; finite
   subdiagonal ratios `subdiagPole`, projective poles `projPole` in `WithTop 𝔽` (equal to `⊤` for
   all subdiagonal positions of Hessenberg-triangular pencils), and the `(n - 1) × (n - 1)` pole
   submatrix `poleMatrix` obtained by deleting the first row and last column, together with the
   exact equivalence `(poleMatrix M).IsUpperTriangular ↔ M.IsUpperHessenberg` and the theorem that
   generalized eigenvalues of `(poleMatrix A, poleMatrix B)` are precisely the poles of `(A, B)`.
4. **Triangular convergence limits, diagonal unitary normalization, deflation, and test matrices**:
   diagonal eigenvalue extraction for upper-triangular pencils, the theorem
   `isDiag_of_isUpperTriangular_of_mem_unitaryGroup` that every upper-triangular unitary matrix is
   diagonal with unit-norm diagonal entries, left phase normalization reducing unitary
   Hessenberg-triangular equivalences of `(A, 1)` to pure unitary similarities `Zᴴ * A * Z`,
   bottom subdiagonal deflation splitting the spectrum and preserving `IsUnitaryHessenbergPencil`
   on the leading principal submatrix, and the deterministic `i + j` upper Hessenberg benchmark
   family `watkinsTestMatrix`.

## Main definitions

- `Papers.arxiv_2411_17671.evalPencil`: the pencil evaluation `A - μ • B`.
- `Papers.arxiv_2411_17671.IsGenEigenvalue`: finite generalized eigenvalue predicate
  `(evalPencil A B μ).det = 0`.
- `Papers.arxiv_2411_17671.IsHomogEigenvalue`: homogeneous generalized eigenvalue predicate
  `(α ≠ 0 ∨ β ≠ 0) ∧ (β • A - α • B).det = 0`.
- `Papers.arxiv_2411_17671.AreEquivPencils`, `Papers.arxiv_2411_17671.AreUnitarilyEquiv`:
  invertible and unitary equivalence of matrix pencils.
- `Papers.arxiv_2411_17671.IsHessenbergPencil`,
  `Papers.arxiv_2411_17671.IsHessenbergTriangularPencil`,
  `Papers.arxiv_2411_17671.IsUnitaryHessenbergPencil`: structural pencil classes for RQZ, QZ,
  and RQR.
- `Papers.arxiv_2411_17671.subdiagPole`, `Papers.arxiv_2411_17671.projPole`,
  `Papers.arxiv_2411_17671.HasRegularSubdiag`, `Papers.arxiv_2411_17671.HasHomogPole`:
  finite, projective, and homogeneous subdiagonal poles of an `(n + 1) × (n + 1)` pencil.
- `Papers.arxiv_2411_17671.poleMatrix`: the `n × n` matrix obtained from an `(n + 1) × (n + 1)`
  matrix by deleting row `0` and column `Fin.last n`.
- `Papers.arxiv_2411_17671.watkinsTestMatrix`: the deterministic `n × n` upper Hessenberg test
  matrix with 1-based entries `a_{i,j} = i + j` for `i ≤ j + 1`.

## Main results

- `Papers.arxiv_2411_17671.isGenEigenvalue_iff_exists_mulVec`: finite generalized eigenvalues
  coincide with nonzero generalized eigenvectors `A *ᵥ v = μ • (B *ᵥ v)`.
- `Papers.arxiv_2411_17671.isGenEigenvalue_one_iff_hasEigenvalue`: generalized eigenvalues of
  `A - μ • 1` coincide with standard eigenvalues `Module.End.HasEigenvalue (Matrix.toLin' A) μ`.
- `Papers.arxiv_2411_17671.AreUnitarilyEquiv.isGenEigenvalue_iff`,
  `Papers.arxiv_2411_17671.AreUnitarilyEquiv.isHomogEigenvalue_iff`,
  `Papers.arxiv_2411_17671.AreUnitarilyEquiv.mem_unitaryGroup_iff`: unitary equivalence preserves
  finite and projective generalized eigenvalues and unitarity of the second pencil matrix.
- `Papers.arxiv_2411_17671.isUpperTriangular_poleMatrix_iff`: `poleMatrix M` is upper triangular
  if and only if `M` is upper Hessenberg.
- `Papers.arxiv_2411_17671.IsHessenbergPencil.isGenEigenvalue_poleMatrix_iff`,
  `Papers.arxiv_2411_17671.IsHessenbergPencil.isGenEigenvalue_poleMatrix_iff_projPole`,
  `Papers.arxiv_2411_17671.isHomogEigenvalue_poleMatrix_zero_iff_projPole`: the eigenvalues of the
  pole pencil `poleMatrix A - λ poleMatrix B` are exactly the subdiagonal poles of `A - λ B`.
- `Papers.arxiv_2411_17671.isDiag_of_isUpperTriangular_of_mem_unitaryGroup`,
  `Papers.arxiv_2411_17671.isUpperHessenberg_diagonal_mul`,
  `Papers.arxiv_2411_17671.AreUnitarilyEquiv.unitarySimilarity_of_one_right_of_isUpperTriangular`:
  every upper-triangular unitary matrix is diagonal, and left normalization by `Uᴴ` reduces any
  unitary Hessenberg-triangular transform of `(A, 1)` to a pure unitary similarity `Zᴴ * A * Z`.
- `Papers.arxiv_2411_17671.IsHessenbergPencil.det_evalPencil_deflate_last`,
  `Papers.arxiv_2411_17671.IsUnitaryHessenbergPencil.deflate_last_isGenEigenvalue_iff`,
  `Papers.arxiv_2411_17671.IsUnitaryHessenbergPencil.deflate_last_submatrix`: vanishing bottom
  subdiagonal entries `a_{n,n-1} = 0` and `u_{n,n-1} = 0` deflate the eigenvalue `a_{n,n} / u_{n,n}`
  and preserve `IsUnitaryHessenbergPencil` on the leading `(n - 1) × (n - 1)` subpencil.

## Source correspondence

- Abstract and Section 1 (`rqr.tex`, lines 95–101, 119–135): generalized eigenvalue problem for a
  pencil `A - λ B` and adaptation to the standard problem `A - λ I` -> `evalPencil`,
  `IsGenEigenvalue`, `isGenEigenvalue_one_iff_hasEigenvalue`.
- Section 2 (`rqr.tex`, lines 153–180): Hessenberg pencils, subdiagonal poles
  `σ_k = a_{k+1,k} / b_{k+1,k}`, pole pencil `A_π - λ B_π` obtained by deleting the first row and
  last column, upper triangularity of `A_π - λ B_π`, equality of its eigenvalues with the poles of
  `A - λ B`, and transition from `A - λ I` to unitary Hessenberg pencils `A - λ U` under unitary
  equivalence -> `IsHessenbergPencil`, `subdiagPole`, `projPole`, `poleMatrix`,
  `isUpperTriangular_poleMatrix_iff`, `IsHessenbergPencil.isGenEigenvalue_poleMatrix_iff`,
  `AreUnitarilyEquiv`, `IsUnitaryHessenbergPencil`.
- Section 3 (`rqr.tex`, lines 563–568): convergence to upper-triangular form revealing diagonal
  eigenvalue ratios, and bottom deflation when `a_{n,n-1} = 0` and `u_{n,n-1} = 0` ->
  `isGenEigenvalue_of_isUpperTriangular_iff`,
  `IsUnitaryHessenbergPencil.deflate_last_isGenEigenvalue_iff`,
  `IsUnitaryHessenbergPencil.deflate_last_submatrix`.
- Section 4 (`rqr.tex`, lines 598–608): Hessenberg-triangular pencils as Hessenberg pencils with all
  infinite poles, diagonal structure of upper-triangular unitary matrices `U`, and normalization
  restoring `U = I` -> `IsHessenbergTriangularPencil`,
  `IsHessenbergTriangularPencil.projPole_eq_top`,
  `isDiag_of_isUpperTriangular_of_mem_unitaryGroup`,
  `AreUnitarilyEquiv.unitarySimilarity_of_one_right_of_isUpperTriangular`.
- Section 5 (`rqr.tex`, line 633): upper Hessenberg test matrices with 1-based entries
  `a_{i,j} = i + j` (`i < j + 2`) -> `watkinsTestMatrix`, `isUpperHessenberg_watkinsTestMatrix`,
  `watkinsTestMatrix_subdiag`.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2411_17671

/-! ### 1. Matrix Pencils, Generalized Eigenvalues, and Unitary Equivalence -/

section EvalPencil

variable {l m n p R : Type*}

section Ring

variable [Ring R]

/-- Evaluation of the linear matrix pencil `A - μ B` at a scalar `μ`. -/
def evalPencil (A B : Matrix m n R) (μ : R) : Matrix m n R :=
  A - μ • B

theorem evalPencil_def (A B : Matrix m n R) (μ : R) : evalPencil A B μ = A - μ • B := by
  rfl

@[simp, grind =]
theorem evalPencil_apply (A B : Matrix m n R) (μ : R) (i : m) (j : n) :
    evalPencil A B μ i j = A i j - μ * B i j := by
  simp [evalPencil]

@[simp, grind =]
theorem evalPencil_zero (A B : Matrix m n R) : evalPencil A B 0 = A := by
  simp [evalPencil]

@[simp, grind =]
theorem evalPencil_zero_right (A : Matrix m n R) (μ : R) : evalPencil A 0 μ = A := by
  simp [evalPencil]

/-- Evaluating `A - μ • 1` at `μ` gives the characteristic matrix `A - μ • 1`. -/
theorem evalPencil_one_right [DecidableEq n] (A : Matrix n n R) (μ : R) :
    evalPencil A 1 μ = A - μ • 1 := by
  rfl

/-- Right matrix multiplication distributes over `evalPencil`. -/
theorem evalPencil_mul [Fintype n] (A B : Matrix m n R) (C : Matrix n p R) (μ : R) :
    evalPencil A B μ * C = evalPencil (A * C) (B * C) μ := by
  rw [evalPencil, evalPencil, Matrix.sub_mul, Matrix.smul_mul]

@[simp, grind =]
theorem submatrix_evalPencil {m' n' : Type*} (A B : Matrix m n R) (μ : R)
    (r : m' → m) (c : n' → n) :
    (evalPencil A B μ).submatrix r c = evalPencil (A.submatrix r c) (B.submatrix r c) μ := by
  ext i j; simp

end Ring

section CommRing

variable [CommRing R]

/-- Left matrix multiplication distributes over `evalPencil` over a commutative ring. -/
theorem mul_evalPencil [Fintype m] (C : Matrix l m R) (A B : Matrix m n R) (μ : R) :
    C * evalPencil A B μ = evalPencil (C * A) (C * B) μ := by
  rw [evalPencil, evalPencil, Matrix.mul_sub, Matrix.mul_smul]

/-- Scalar-multiplied left matrix multiplication distributes over `evalPencil`. -/
theorem evalPencil_smul_mul [Fintype m] (c : R) (C : Matrix l m R) (A B : Matrix m n R) (μ : R) :
    (c • C) * evalPencil A B μ = c • evalPencil (C * A) (C * B) μ := by
  rw [Matrix.smul_mul, mul_evalPencil]

/-- Matrix-vector multiplication by `evalPencil A B μ`. -/
theorem evalPencil_mulVec [Fintype n] (A B : Matrix m n R) (μ : R) (v : n → R) :
    evalPencil A B μ *ᵥ v = A *ᵥ v - μ • (B *ᵥ v) := by
  rw [evalPencil, sub_mulVec, smul_mulVec]

/-- Simultaneous left multiplication by `Qᴴ` and right multiplication by `Z` commutes with
`evalPencil`. -/
theorem conjTranspose_mul_evalPencil_mul [StarRing R] [Fintype m] [Fintype n]
    (Q : Matrix m l R) (A B : Matrix m n R) (Z : Matrix n p R) (μ : R) :
    Qᴴ * evalPencil A B μ * Z = evalPencil (Qᴴ * A * Z) (Qᴴ * B * Z) μ := by
  rw [mul_evalPencil, evalPencil_mul]

end CommRing

end EvalPencil

section GeneralizedEigenvalues

variable {ι 𝔽 : Type*} [Fintype ι] [DecidableEq ι] [Field 𝔽]

/-- A scalar `μ` is a finite generalized eigenvalue of the pencil `A - λ B` when
`det (A - μ • B) = 0`. -/
def IsGenEigenvalue (A B : Matrix ι ι 𝔽) (μ : 𝔽) : Prop :=
  (evalPencil A B μ).det = 0

theorem isGenEigenvalue_def (A B : Matrix ι ι 𝔽) (μ : 𝔽) :
    IsGenEigenvalue A B μ ↔ (evalPencil A B μ).det = 0 := Iff.rfl

/-- A nonzero homogeneous pair `(α, β)` is a projective generalized eigenvalue of `A - λ B` when
`det (β • A - α • B) = 0`. Finite eigenvalues correspond to `(μ, 1)` and infinite eigenvalues to
`(1, 0)`. -/
def IsHomogEigenvalue (A B : Matrix ι ι 𝔽) (α β : 𝔽) : Prop :=
  (α ≠ 0 ∨ β ≠ 0) ∧ (β • A - α • B).det = 0

theorem isHomogEigenvalue_def (A B : Matrix ι ι 𝔽) (α β : 𝔽) :
    IsHomogEigenvalue A B α β ↔ (α ≠ 0 ∨ β ≠ 0) ∧ (β • A - α • B).det = 0 := Iff.rfl

/-- A scalar `μ` is a finite generalized eigenvalue of `A - λ B` if and only if there exists a
nonzero vector `v` satisfying `A *ᵥ v = μ • (B *ᵥ v)`. -/
theorem isGenEigenvalue_iff_exists_mulVec {A B : Matrix ι ι 𝔽} {μ : 𝔽} :
    IsGenEigenvalue A B μ ↔ ∃ v : ι → 𝔽, v ≠ 0 ∧ A *ᵥ v = μ • (B *ᵥ v) := by
  rw [IsGenEigenvalue, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [evalPencil_mulVec, sub_eq_zero]

/-- Finite homogeneous pairs `(μ, 1)` correspond to finite generalized eigenvalues `μ`. -/
@[simp, grind =]
theorem isHomogEigenvalue_one_iff {A B : Matrix ι ι 𝔽} {μ : 𝔽} :
    IsHomogEigenvalue A B μ 1 ↔ IsGenEigenvalue A B μ := by
  simp [IsHomogEigenvalue, IsGenEigenvalue, evalPencil]

/-- Homogeneous pairs `(α, 0)` correspond to `α ≠ 0` and singularity of `B` (an infinite
eigenvalue of `A - λ B`). -/
theorem isHomogEigenvalue_zero_right_iff {A B : Matrix ι ι 𝔽} {α : 𝔽} :
    IsHomogEigenvalue A B α 0 ↔ α ≠ 0 ∧ B.det = 0 := by
  rw [IsHomogEigenvalue]
  constructor
  · rintro ⟨hα, hdet⟩
    have hα' : α ≠ 0 := hα.resolve_right (by simp)
    rw [zero_smul, zero_sub, ← neg_smul, det_smul, mul_eq_zero] at hdet
    exact ⟨hα', hdet.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr hα'))⟩
  · rintro ⟨hα, hB⟩
    refine ⟨Or.inl hα, ?_⟩
    rw [zero_smul, zero_sub, ← neg_smul, det_smul, hB, mul_zero]

/-- The canonical infinite homogeneous pair `(1, 0)` is a projective eigenvalue of `A - λ B` if and
only if `det B = 0`. -/
@[simp, grind =]
theorem isHomogEigenvalue_zero_iff {A B : Matrix ι ι 𝔽} :
    IsHomogEigenvalue A B 1 0 ↔ B.det = 0 := by
  simp [isHomogEigenvalue_zero_right_iff]

/-- Nonzero homogeneous pairs `(α, β)` with `β ≠ 0` correspond to the finite generalized eigenvalue
`α / β`. -/
theorem isHomogEigenvalue_iff_of_ne_zero {A B : Matrix ι ι 𝔽} {α β : 𝔽} (hβ : β ≠ 0) :
    IsHomogEigenvalue A B α β ↔ IsGenEigenvalue A B (α / β) := by
  have hpen : β • A - α • B = β • evalPencil A B (α / β) := by
    rw [evalPencil, smul_sub, smul_smul, mul_div_cancel₀ _ hβ]
  rw [IsHomogEigenvalue, IsGenEigenvalue, hpen, det_smul, mul_eq_zero]
  exact ⟨fun h ↦ h.2.resolve_left (pow_ne_zero _ hβ), fun h ↦ ⟨Or.inr hβ, Or.inr h⟩⟩

/-- Homogeneous eigenvalues are invariant under nonzero projective rescaling. -/
theorem isHomogEigenvalue_smul_iff {A B : Matrix ι ι 𝔽} {α β c : 𝔽} (hc : c ≠ 0) :
    IsHomogEigenvalue A B (c * α) (c * β) ↔ IsHomogEigenvalue A B α β := by
  have hpen : (c * β) • A - (c * α) • B = c • (β • A - α • B) := by
    rw [smul_sub, smul_smul, smul_smul]
  simp [IsHomogEigenvalue, hpen, hc, pow_ne_zero _ hc]

/-- Generalized eigenvalues of `A - λ 1` are roots of `det (A - μ • 1) = 0`. -/
theorem isGenEigenvalue_one_iff {A : Matrix ι ι 𝔽} {μ : 𝔽} :
    IsGenEigenvalue A 1 μ ↔ (A - μ • 1).det = 0 := Iff.rfl

/-- Generalized eigenvalues of the identity-right pencil `A - λ 1` coincide with standard
eigenvalues of the linear endomorphism `Matrix.toLin' A`. -/
theorem isGenEigenvalue_one_iff_hasEigenvalue {A : Matrix ι ι 𝔽} {μ : 𝔽} :
    IsGenEigenvalue A 1 μ ↔ Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
  rw [isGenEigenvalue_iff_exists_mulVec]
  constructor
  · rintro ⟨v, hv, hAv⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    simpa using hAv
  · intro h
    obtain ⟨v, hv_mem, hv_ne⟩ := h.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_mem
    exact ⟨v, hv_ne, by simpa using hv_mem⟩

/-- When `B` is invertible (`IsUnit B`), the pencil `A - λ B` has no infinite projective
eigenvalues. -/
theorem not_isHomogEigenvalue_zero_of_isUnit {A B : Matrix ι ι 𝔽} (hB : IsUnit B) (α : 𝔽) :
    ¬ IsHomogEigenvalue A B α 0 := by
  rw [isHomogEigenvalue_zero_right_iff]
  rintro ⟨-, hdet⟩
  exact ((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero hdet

/-- When `B` is invertible (`IsUnit B`), the generalized eigenvalues of `A - λ B` coincide with the
standard eigenvalues of `B⁻¹ * A - λ 1`. -/
theorem isGenEigenvalue_iff_inv_mul_one {A B : Matrix ι ι 𝔽} (hB : IsUnit B) {μ : 𝔽} :
    IsGenEigenvalue A B μ ↔ IsGenEigenvalue (B⁻¹ * A) 1 μ := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hpen : evalPencil (B⁻¹ * A) 1 μ = B⁻¹ * evalPencil A B μ := by
    rw [mul_evalPencil, Matrix.nonsing_inv_mul B hdet]
  have hinv_ne : B⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hdet.ne_zero
  rw [IsGenEigenvalue, IsGenEigenvalue, hpen, det_mul, mul_eq_zero]
  exact ⟨Or.inr, fun h ↦ h.resolve_left hinv_ne⟩

end GeneralizedEigenvalues

section PencilEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Strict equivalence of square matrix pencils `A - λ B` and `A' - λ B'` via invertible left and
right multipliers `P, Q : (Matrix ι ι R)ˣ`. -/
def AreEquivPencils {R : Type*} [CommRing R] (A B A' B' : Matrix ι ι R) : Prop :=
  ∃ P Q : (Matrix ι ι R)ˣ,
    A' = (P : Matrix ι ι R) * A * (Q : Matrix ι ι R) ∧
    B' = (P : Matrix ι ι R) * B * (Q : Matrix ι ι R)

theorem areEquivPencils_def {R : Type*} [CommRing R] (A B A' B' : Matrix ι ι R) :
    AreEquivPencils A B A' B' ↔
      ∃ P Q : (Matrix ι ι R)ˣ,
        A' = (P : Matrix ι ι R) * A * (Q : Matrix ι ι R) ∧
        B' = (P : Matrix ι ι R) * B * (Q : Matrix ι ι R) := Iff.rfl

/-- Strict pencil equivalence is reflexive. -/
theorem areEquivPencils_refl {R : Type*} [CommRing R] (A B : Matrix ι ι R) :
    AreEquivPencils A B A B :=
  ⟨1, 1, by simp, by simp⟩

/-- Strict pencil equivalence is symmetric. -/
theorem AreEquivPencils.symm {R : Type*} [CommRing R] {A B A' B' : Matrix ι ι R}
    (h : AreEquivPencils A B A' B') : AreEquivPencils A' B' A B := by
  rcases h with ⟨P, Q, rfl, rfl⟩
  refine ⟨P⁻¹, Q⁻¹, ?_, ?_⟩
  · calc
      A = ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) * (P : Matrix ι ι R) * A *
            ((Q : Matrix ι ι R) * ((Q⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) := by
          rw [Units.inv_mul, Units.mul_inv, one_mul, mul_one]
      _ = ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) *
            ((P : Matrix ι ι R) * A * (Q : Matrix ι ι R)) *
            ((Q⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) := by simp [Matrix.mul_assoc]
  · calc
      B = ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) * (P : Matrix ι ι R) * B *
            ((Q : Matrix ι ι R) * ((Q⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) := by
          rw [Units.inv_mul, Units.mul_inv, one_mul, mul_one]
      _ = ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) *
            ((P : Matrix ι ι R) * B * (Q : Matrix ι ι R)) *
            ((Q⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) := by simp [Matrix.mul_assoc]

/-- Strict pencil equivalence is transitive. -/
theorem AreEquivPencils.trans {R : Type*} [CommRing R] {A B A₁ B₁ A₂ B₂ : Matrix ι ι R}
    (h₁ : AreEquivPencils A B A₁ B₁) (h₂ : AreEquivPencils A₁ B₁ A₂ B₂) :
    AreEquivPencils A B A₂ B₂ := by
  rcases h₁ with ⟨P₁, Q₁, rfl, rfl⟩
  rcases h₂ with ⟨P₂, Q₂, rfl, rfl⟩
  refine ⟨P₂ * P₁, Q₁ * Q₂, ?_, ?_⟩ <;> simp [Units.val_mul, Matrix.mul_assoc]

/-- Strict pencil equivalence preserves finite generalized eigenvalues over any field. -/
theorem AreEquivPencils.isGenEigenvalue_iff {𝔽 : Type*} [Field 𝔽] {A B A' B' : Matrix ι ι 𝔽}
    (h : AreEquivPencils A B A' B') {μ : 𝔽} :
    IsGenEigenvalue A B μ ↔ IsGenEigenvalue A' B' μ := by
  rcases h with ⟨P, Q, rfl, rfl⟩
  have hP : (P : Matrix ι ι 𝔽).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit |>.ne_zero
  have hQ : (Q : Matrix ι ι 𝔽).det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit |>.ne_zero
  have hpen : evalPencil ((P : Matrix ι ι 𝔽) * A * (Q : Matrix ι ι 𝔽))
      ((P : Matrix ι ι 𝔽) * B * (Q : Matrix ι ι 𝔽)) μ =
      (P : Matrix ι ι 𝔽) * evalPencil A B μ * (Q : Matrix ι ι 𝔽) := by
    rw [mul_evalPencil, evalPencil_mul]
  rw [IsGenEigenvalue, IsGenEigenvalue, hpen, det_mul, det_mul]
  exact ⟨fun h0 ↦ by simp [h0], fun h0 ↦
    ((mul_eq_zero.mp h0).resolve_right hQ |> mul_eq_zero.mp).resolve_left hP⟩

/-- Unitary equivalence of square matrix pencils `A - λ B` and `A' - λ B'`: there exist unitary
matrices `Q, Z ∈ unitaryGroup ι 𝕜` such that `A' = Qᴴ * A * Z` and `B' = Qᴴ * B * Z`. -/
def AreUnitarilyEquiv {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A B A' B' : Matrix ι ι 𝕜) : Prop :=
  ∃ Q Z : unitaryGroup ι 𝕜,
    A' = (Q : Matrix ι ι 𝕜)ᴴ * A * (Z : Matrix ι ι 𝕜) ∧
    B' = (Q : Matrix ι ι 𝕜)ᴴ * B * (Z : Matrix ι ι 𝕜)

theorem areUnitarilyEquiv_def {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A B A' B' : Matrix ι ι 𝕜) :
    AreUnitarilyEquiv A B A' B' ↔
      ∃ Q Z : unitaryGroup ι 𝕜,
        A' = (Q : Matrix ι ι 𝕜)ᴴ * A * (Z : Matrix ι ι 𝕜) ∧
        B' = (Q : Matrix ι ι 𝕜)ᴴ * B * (Z : Matrix ι ι 𝕜) := Iff.rfl

/-- Unitary pencil equivalence is reflexive. -/
theorem areUnitarilyEquiv_refl {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] (A B : Matrix ι ι 𝕜) :
    AreUnitarilyEquiv A B A B :=
  ⟨1, 1, by simp, by simp⟩

/-- Unitary pencil equivalence is symmetric. -/
theorem AreUnitarilyEquiv.symm {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {A B A' B' : Matrix ι ι 𝕜} (h : AreUnitarilyEquiv A B A' B') :
    AreUnitarilyEquiv A' B' A B := by
  rcases h with ⟨Q, Z, rfl, rfl⟩
  refine ⟨Q⁻¹, Z⁻¹, ?_, ?_⟩
  · calc
      A = ((Q : Matrix ι ι 𝕜) * (Q : Matrix ι ι 𝕜)ᴴ) * A *
            ((Z : Matrix ι ι 𝕜) * (Z : Matrix ι ι 𝕜)ᴴ) := by
          rw [← star_eq_conjTranspose, ← star_eq_conjTranspose, Q.2.2, Z.2.2, one_mul, mul_one]
      _ = ((Q⁻¹ : unitaryGroup ι 𝕜) : Matrix ι ι 𝕜)ᴴ *
            ((Q : Matrix ι ι 𝕜)ᴴ * A * (Z : Matrix ι ι 𝕜)) *
            ((Z⁻¹ : unitaryGroup ι 𝕜) : Matrix ι ι 𝕜) := by
          simp [star_eq_conjTranspose, Matrix.mul_assoc]
  · calc
      B = ((Q : Matrix ι ι 𝕜) * (Q : Matrix ι ι 𝕜)ᴴ) * B *
            ((Z : Matrix ι ι 𝕜) * (Z : Matrix ι ι 𝕜)ᴴ) := by
          rw [← star_eq_conjTranspose, ← star_eq_conjTranspose, Q.2.2, Z.2.2, one_mul, mul_one]
      _ = ((Q⁻¹ : unitaryGroup ι 𝕜) : Matrix ι ι 𝕜)ᴴ *
            ((Q : Matrix ι ι 𝕜)ᴴ * B * (Z : Matrix ι ι 𝕜)) *
            ((Z⁻¹ : unitaryGroup ι 𝕜) : Matrix ι ι 𝕜) := by
          simp [star_eq_conjTranspose, Matrix.mul_assoc]

/-- Unitary pencil equivalence is transitive, so multi-step pole-swapping moves compose. -/
theorem AreUnitarilyEquiv.trans {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {A B A₁ B₁ A₂ B₂ : Matrix ι ι 𝕜}
    (h₁ : AreUnitarilyEquiv A B A₁ B₁) (h₂ : AreUnitarilyEquiv A₁ B₁ A₂ B₂) :
    AreUnitarilyEquiv A B A₂ B₂ := by
  rcases h₁ with ⟨Q₁, Z₁, rfl, rfl⟩
  rcases h₂ with ⟨Q₂, Z₂, rfl, rfl⟩
  refine ⟨Q₁ * Q₂, Z₁ * Z₂, ?_, ?_⟩ <;> simp [conjTranspose_mul, Matrix.mul_assoc]

/-- Every unitary pencil equivalence is a strict invertible pencil equivalence. -/
theorem AreUnitarilyEquiv.areEquivPencils {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {A B A' B' : Matrix ι ι 𝕜} (h : AreUnitarilyEquiv A B A' B') :
    AreEquivPencils A B A' B' := by
  rcases h with ⟨Q, Z, rfl, rfl⟩
  exact ⟨Unitary.toUnits Q⁻¹, Unitary.toUnits Z, rfl, rfl⟩

/-- Left multiplication of `(A, B)` by `Qᴴ` for unitary `Q` is a unitary pencil equivalence. -/
theorem areUnitarilyEquiv_conjTranspose_mul_left {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A B : Matrix ι ι 𝕜) {Q : Matrix ι ι 𝕜} (hQ : Q ∈ unitaryGroup ι 𝕜) :
    AreUnitarilyEquiv A B (Qᴴ * A) (Qᴴ * B) :=
  ⟨⟨Q, hQ⟩, 1, by simp, by simp⟩

/-- Right multiplication of `(A, B)` by unitary `Z` is a unitary pencil equivalence. -/
theorem areUnitarilyEquiv_mul_right {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A B : Matrix ι ι 𝕜) {Z : Matrix ι ι 𝕜} (hZ : Z ∈ unitaryGroup ι 𝕜) :
    AreUnitarilyEquiv A B (A * Z) (B * Z) :=
  ⟨1, ⟨Z, hZ⟩, by simp, by simp⟩

/-- Simultaneous multiplication `Qᴴ * · * Z` by unitary `Q, Z` is a unitary pencil equivalence. -/
theorem areUnitarilyEquiv_conjTranspose_mul_mul {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A B : Matrix ι ι 𝕜) {Q Z : Matrix ι ι 𝕜}
    (hQ : Q ∈ unitaryGroup ι 𝕜) (hZ : Z ∈ unitaryGroup ι 𝕜) :
    AreUnitarilyEquiv A B (Qᴴ * A * Z) (Qᴴ * B * Z) :=
  ⟨⟨Q, hQ⟩, ⟨Z, hZ⟩, rfl, rfl⟩

/-- Unitary similarity `Qᴴ * A * Q` induces unitary equivalence between `(A, 1)` and
`(Qᴴ * A * Q, 1)`. -/
theorem areUnitarilyEquiv_conj_one_right {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A : Matrix ι ι 𝕜) {Q : Matrix ι ι 𝕜} (hQ : Q ∈ unitaryGroup ι 𝕜) :
    AreUnitarilyEquiv A 1 (Qᴴ * A * Q) 1 :=
  ⟨⟨Q, hQ⟩, ⟨Q, hQ⟩, rfl, by simp [← star_eq_conjTranspose, (mem_unitaryGroup_iff'.mp hQ)]⟩

/-- Determinant transformation formula for `Qᴴ * evalPencil A B μ * Z`. -/
theorem det_conjTranspose_mul_evalPencil_mul {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (Q A B Z : Matrix ι ι 𝕜) (μ : 𝕜) :
    (evalPencil (Qᴴ * A * Z) (Qᴴ * B * Z) μ).det =
      star Q.det * Z.det * (evalPencil A B μ).det := by
  rw [← conjTranspose_mul_evalPencil_mul, det_mul, det_mul, det_conjTranspose]
  ring

private lemma norm_eq_one_of_mem_unitary {𝕜 : Type*} [RCLike 𝕜] {u : 𝕜} (hu : u ∈ unitary 𝕜) :
    ‖u‖ = 1 := by
  have h1 : ‖star u * u‖ = ‖(1 : 𝕜)‖ := congrArg norm (Unitary.mem_iff.mp hu).1
  rw [norm_mul, norm_star, norm_one] at h1
  nlinarith [norm_nonneg u]

/-- Over an `RCLike` scalar field (`ℝ` or `ℂ`), unitary pencil equivalence scales the pencil
determinant by a factor `star Q.det * Z.det` of norm `1`. -/
theorem AreUnitarilyEquiv.exists_unit_norm_det_evalPencil {𝕜 : Type*} [RCLike 𝕜]
    {A B A' B' : Matrix ι ι 𝕜} (h : AreUnitarilyEquiv A B A' B') :
    ∃ c : 𝕜, ‖c‖ = 1 ∧ ∀ μ : 𝕜, (evalPencil A' B' μ).det = c * (evalPencil A B μ).det := by
  rcases h with ⟨Q, Z, rfl, rfl⟩
  refine ⟨star (Q : Matrix ι ι 𝕜).det * (Z : Matrix ι ι 𝕜).det, ?_, fun μ ↦
    det_conjTranspose_mul_evalPencil_mul _ A B _ μ⟩
  rw [norm_mul, norm_star, norm_eq_one_of_mem_unitary (det_of_mem_unitary Q.2),
    norm_eq_one_of_mem_unitary (det_of_mem_unitary Z.2), mul_one]

/-- Unitary pencil equivalence preserves finite generalized eigenvalues. -/
theorem AreUnitarilyEquiv.isGenEigenvalue_iff {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    {A B A' B' : Matrix ι ι 𝕜} (h : AreUnitarilyEquiv A B A' B') {μ : 𝕜} :
    IsGenEigenvalue A B μ ↔ IsGenEigenvalue A' B' μ :=
  h.areEquivPencils.isGenEigenvalue_iff

/-- Unitary pencil equivalence preserves homogeneous/projective generalized eigenvalues. -/
theorem AreUnitarilyEquiv.isHomogEigenvalue_iff {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    {A B A' B' : Matrix ι ι 𝕜} (h : AreUnitarilyEquiv A B A' B') {α β : 𝕜} :
    IsHomogEigenvalue A B α β ↔ IsHomogEigenvalue A' B' α β := by
  rcases h with ⟨Q, Z, rfl, rfl⟩
  have hQ : (star (Q : Matrix ι ι 𝕜).det) ≠ 0 :=
    star_ne_zero.mpr (UnitaryGroup.det_isUnit Q).ne_zero
  have hZ : (Z : Matrix ι ι 𝕜).det ≠ 0 := (UnitaryGroup.det_isUnit Z).ne_zero
  have hpen : β • ((Q : Matrix ι ι 𝕜)ᴴ * A * (Z : Matrix ι ι 𝕜)) -
      α • ((Q : Matrix ι ι 𝕜)ᴴ * B * (Z : Matrix ι ι 𝕜)) =
      (Q : Matrix ι ι 𝕜)ᴴ * (β • A - α • B) * (Z : Matrix ι ι 𝕜) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [IsHomogEigenvalue, IsHomogEigenvalue, hpen, det_mul, det_mul, det_conjTranspose]
  refine and_congr_right fun _ ↦ ⟨fun h0 ↦ by simp [h0], fun h0 ↦ ?_⟩
  exact ((mul_eq_zero.mp h0).resolve_right hZ |> mul_eq_zero.mp).resolve_left hQ

private lemma mem_unitaryGroup_conjTranspose_mul_mul {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {B : Matrix ι ι 𝕜} (hB : B ∈ unitaryGroup ι 𝕜) (Q Z : unitaryGroup ι 𝕜) :
    (Q : Matrix ι ι 𝕜)ᴴ * B * (Z : Matrix ι ι 𝕜) ∈ unitaryGroup ι 𝕜 := by
  rw [mem_unitaryGroup_iff]
  have hBB : B * Bᴴ = 1 := by simpa [star_eq_conjTranspose] using hB.2
  have hZZ : (Z : Matrix ι ι 𝕜) * (Z : Matrix ι ι 𝕜)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Z.2.2
  have hQQ : (Q : Matrix ι ι 𝕜)ᴴ * (Q : Matrix ι ι 𝕜) = 1 := by
    simpa [star_eq_conjTranspose] using Q.2.1
  calc
    ((Q : Matrix ι ι 𝕜)ᴴ * B * (Z : Matrix ι ι 𝕜)) *
        star ((Q : Matrix ι ι 𝕜)ᴴ * B * (Z : Matrix ι ι 𝕜)) =
        (Q : Matrix ι ι 𝕜)ᴴ * (B * ((Z : Matrix ι ι 𝕜) * (Z : Matrix ι ι 𝕜)ᴴ) * Bᴴ) *
          (Q : Matrix ι ι 𝕜) := by
        simp [star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hZZ, mul_one, hBB, mul_one, hQQ]

/-- Unitary pencil equivalence preserves unitarity of the second matrix `B`. -/
theorem AreUnitarilyEquiv.mem_unitaryGroup_iff {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {A B A' B' : Matrix ι ι 𝕜} (h : AreUnitarilyEquiv A B A' B') :
    B ∈ unitaryGroup ι 𝕜 ↔ B' ∈ unitaryGroup ι 𝕜 := by
  refine ⟨fun hB ↦ ?_, fun hB' ↦ ?_⟩
  · rcases h with ⟨Q, Z, -, rfl⟩
    exact mem_unitaryGroup_conjTranspose_mul_mul hB Q Z
  · rcases h.symm with ⟨Q, Z, -, rfl⟩
    exact mem_unitaryGroup_conjTranspose_mul_mul hB' Q Z

/-- For a unitary matrix `U`, the pencil `A - λ U` has no infinite projective eigenvalues. -/
theorem not_isHomogEigenvalue_zero_of_mem_unitaryGroup {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    (A : Matrix ι ι 𝕜) {U : Matrix ι ι 𝕜} (hU : U ∈ unitaryGroup ι 𝕜) (α : 𝕜) :
    ¬ IsHomogEigenvalue A U α 0 :=
  not_isHomogEigenvalue_zero_of_isUnit (Unitary.toUnits ⟨U, hU⟩).isUnit α

/-- For a unitary matrix `U`, the generalized eigenvalues of `A - λ U` coincide with those of
`Uᴴ * A - λ 1`. -/
theorem isGenEigenvalue_unitary_iff {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    {A U : Matrix ι ι 𝕜} (hU : U ∈ unitaryGroup ι 𝕜) {μ : 𝕜} :
    IsGenEigenvalue A U μ ↔ IsGenEigenvalue (Uᴴ * A) 1 μ := by
  have heq : AreUnitarilyEquiv A U (Uᴴ * A) 1 := by
    convert areUnitarilyEquiv_conjTranspose_mul_left A U hU
    exact (mem_unitaryGroup_iff'.mp hU).symm
  exact heq.isGenEigenvalue_iff

/-- Any pencil `(A', U)` unitarily equivalent to `(A, 1)` has `U ∈ unitaryGroup ι 𝕜`. -/
theorem AreUnitarilyEquiv.mem_unitaryGroup_of_one_right {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {A A' U : Matrix ι ι 𝕜} (h : AreUnitarilyEquiv A 1 A' U) :
    U ∈ unitaryGroup ι 𝕜 :=
  h.mem_unitaryGroup_iff.mp (OneMemClass.one_mem _)

/-- Any pencil `(A', U)` unitarily equivalent to `(A, 1)` has the exact same finite generalized
eigenvalues as `A - λ 1` (and hence the same standard eigenvalues as `A`). -/
theorem AreUnitarilyEquiv.isGenEigenvalue_of_one_right_iff {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    {A A' U : Matrix ι ι 𝕜} (h : AreUnitarilyEquiv A 1 A' U) {μ : 𝕜} :
    IsGenEigenvalue A' U μ ↔ IsGenEigenvalue A 1 μ :=
  h.symm.isGenEigenvalue_iff

/-- Any pencil `(A', U)` unitarily equivalent to `(A, 1)` characterizes standard eigenvalues of
`Matrix.toLin' A`. -/
theorem AreUnitarilyEquiv.hasEigenvalue_iff_of_one_right {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    {A A' U : Matrix ι ι 𝕜} (h : AreUnitarilyEquiv A 1 A' U) {μ : 𝕜} :
    IsGenEigenvalue A' U μ ↔ Module.End.HasEigenvalue (Matrix.toLin' A) μ :=
  h.isGenEigenvalue_of_one_right_iff.trans isGenEigenvalue_one_iff_hasEigenvalue

end PencilEquivalence

/-! ### 2. Hessenberg Pencils, Subdiagonal Poles, and the Pole Pencil -/

section HessenbergPencils

/-- A square pencil `A - λ B` on `Fin n` is a Hessenberg pencil when both `A` and `B` are upper
Hessenberg. -/
def IsHessenbergPencil {n : ℕ} {R : Type*} [Zero R] (A B : Matrix (Fin n) (Fin n) R) : Prop :=
  A.IsUpperHessenberg ∧ B.IsUpperHessenberg

theorem isHessenbergPencil_def {n : ℕ} {R : Type*} [Zero R] (A B : Matrix (Fin n) (Fin n) R) :
    IsHessenbergPencil A B ↔ A.IsUpperHessenberg ∧ B.IsUpperHessenberg := Iff.rfl

@[simp, grind =]
theorem isHessenbergPencil_iff {n : ℕ} {R : Type*} [Zero R] {A B : Matrix (Fin n) (Fin n) R} :
    IsHessenbergPencil A B ↔ A.IsUpperHessenberg ∧ B.IsUpperHessenberg := Iff.rfl

/-- Evaluating a Hessenberg pencil at any scalar preserves upper Hessenberg form. -/
theorem IsHessenbergPencil.evalPencil_isUpperHessenberg {n : ℕ} {R : Type*} [Ring R]
    {A B : Matrix (Fin n) (Fin n) R} (h : IsHessenbergPencil A B) (μ : R) :
    (evalPencil A B μ).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_iff]
  intro i j hij
  simp [Matrix.isUpperHessenberg_iff.mp h.1 hij, Matrix.isUpperHessenberg_iff.mp h.2 hij]

/-- A square pencil `A - λ B` on `Fin n` is Hessenberg-triangular when `A` is upper Hessenberg and
`B` is upper triangular. -/
def IsHessenbergTriangularPencil {n : ℕ} {R : Type*} [Zero R]
    (A B : Matrix (Fin n) (Fin n) R) : Prop :=
  A.IsUpperHessenberg ∧ B.IsUpperTriangular

theorem isHessenbergTriangularPencil_def {n : ℕ} {R : Type*} [Zero R]
    (A B : Matrix (Fin n) (Fin n) R) :
    IsHessenbergTriangularPencil A B ↔ A.IsUpperHessenberg ∧ B.IsUpperTriangular := Iff.rfl

@[simp, grind =]
theorem isHessenbergTriangularPencil_iff {n : ℕ} {R : Type*} [Zero R]
    {A B : Matrix (Fin n) (Fin n) R} :
    IsHessenbergTriangularPencil A B ↔ A.IsUpperHessenberg ∧ B.IsUpperTriangular := Iff.rfl

/-- Every Hessenberg-triangular pencil is a Hessenberg pencil. -/
theorem IsHessenbergTriangularPencil.isHessenbergPencil {n : ℕ} {R : Type*} [Zero R]
    {A B : Matrix (Fin n) (Fin n) R} (h : IsHessenbergTriangularPencil A B) :
    IsHessenbergPencil A B :=
  ⟨h.1, h.2.isUpperHessenberg⟩

/-- For any upper Hessenberg matrix `A`, the pencil `A - λ 1` is Hessenberg-triangular. -/
theorem isHessenbergTriangularPencil_one_right {n : ℕ} {R : Type*} [Zero R] [One R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsUpperHessenberg) :
    IsHessenbergTriangularPencil A 1 :=
  ⟨hA, blockTriangular_one⟩

/-- A square pencil `A - λ U` on `Fin n` is a unitary Hessenberg pencil (the state space of the RQR
algorithm) when `A` and `U` are upper Hessenberg and `U` is unitary. -/
def IsUnitaryHessenbergPencil {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A U : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  A.IsUpperHessenberg ∧ U.IsUpperHessenberg ∧ U ∈ unitaryGroup (Fin n) 𝕜

theorem isUnitaryHessenbergPencil_def {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (A U : Matrix (Fin n) (Fin n) 𝕜) :
    IsUnitaryHessenbergPencil A U ↔
      A.IsUpperHessenberg ∧ U.IsUpperHessenberg ∧ U ∈ unitaryGroup (Fin n) 𝕜 := Iff.rfl

@[simp, grind =]
theorem isUnitaryHessenbergPencil_iff {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {A U : Matrix (Fin n) (Fin n) 𝕜} :
    IsUnitaryHessenbergPencil A U ↔
      A.IsUpperHessenberg ∧ U.IsUpperHessenberg ∧ U ∈ unitaryGroup (Fin n) 𝕜 := Iff.rfl

/-- Every unitary Hessenberg pencil is a Hessenberg pencil. -/
theorem IsUnitaryHessenbergPencil.isHessenbergPencil {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {A U : Matrix (Fin n) (Fin n) 𝕜} (h : IsUnitaryHessenbergPencil A U) :
    IsHessenbergPencil A U :=
  ⟨h.1, h.2.1⟩

/-- For any upper Hessenberg matrix `A`, the initial pencil `A - λ 1` is a unitary Hessenberg
pencil. -/
theorem isUnitaryHessenbergPencil_one_right {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsUpperHessenberg) :
    IsUnitaryHessenbergPencil A 1 :=
  ⟨hA, Matrix.IsUpperTriangular.isUpperHessenberg blockTriangular_one, OneMemClass.one_mem _⟩

end HessenbergPencils

section SubdiagPolesAndPolePencil

/-- The `k`-th subdiagonal pair `(A k.succ k.castSucc, B k.succ k.castSucc)` of an
`(n + 1) × (n + 1)` pencil is regular when at least one of the two entries is nonzero. -/
def HasRegularSubdiag {n : ℕ} {R : Type*} [Zero R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : Fin n) : Prop :=
  A k.succ k.castSucc ≠ 0 ∨ B k.succ k.castSucc ≠ 0

theorem hasRegularSubdiag_def {n : ℕ} {R : Type*} [Zero R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : Fin n) :
    HasRegularSubdiag A B k ↔ A k.succ k.castSucc ≠ 0 ∨ B k.succ k.castSucc ≠ 0 := Iff.rfl

@[simp, grind =]
theorem hasRegularSubdiag_iff {n : ℕ} {R : Type*} [Zero R]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {k : Fin n} :
    HasRegularSubdiag A B k ↔ A k.succ k.castSucc ≠ 0 ∨ B k.succ k.castSucc ≠ 0 := Iff.rfl

/-- Homogeneous pole relation `β * A k.succ k.castSucc = α * B k.succ k.castSucc` at the `k`-th
subdiagonal position. -/
def HasHomogPole {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : Fin n) (α β : R) : Prop :=
  β * A k.succ k.castSucc = α * B k.succ k.castSucc

theorem hasHomogPole_def {n : ℕ} {R : Type*} [CommRing R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : Fin n) (α β : R) :
    HasHomogPole A B k α β ↔ β * A k.succ k.castSucc = α * B k.succ k.castSucc := Iff.rfl

@[simp, grind =]
theorem hasHomogPole_iff {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {k : Fin n} {α β : R} :
    HasHomogPole A B k α β ↔ β * A k.succ k.castSucc = α * B k.succ k.castSucc := Iff.rfl

/-- The `k`-th finite subdiagonal pole `A k.succ k.castSucc / B k.succ k.castSucc` of an
`(n + 1) × (n + 1)` pencil `A - λ B` (meaningful when `B k.succ k.castSucc ≠ 0`). -/
def subdiagPole {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽) (k : Fin n) : 𝔽 :=
  A k.succ k.castSucc / B k.succ k.castSucc

theorem subdiagPole_def {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽) (k : Fin n) :
    subdiagPole A B k = A k.succ k.castSucc / B k.succ k.castSucc := by rfl

/-- When `B k.succ k.castSucc ≠ 0`, `subdiagPole A B k = μ` iff
`A k.succ k.castSucc = μ * B k.succ k.castSucc`. -/
theorem subdiagPole_eq_iff {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽} {k : Fin n}
    (hb : B k.succ k.castSucc ≠ 0) {μ : 𝔽} :
    subdiagPole A B k = μ ↔ A k.succ k.castSucc = μ * B k.succ k.castSucc :=
  div_eq_iff hb

/-- When `B k.succ k.castSucc ≠ 0`, the homogeneous pole `(μ, 1)` matches `μ = subdiagPole A B k`.
-/
theorem hasHomogPole_one_iff {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽} {k : Fin n}
    (hb : B k.succ k.castSucc ≠ 0) {μ : 𝔽} :
    HasHomogPole A B k μ 1 ↔ μ = subdiagPole A B k := by
  rw [hasHomogPole_iff, one_mul, ← subdiagPole_eq_iff hb, eq_comm]

/-- The homogeneous pole `(1, 0)` holds at `k` if and only if `B k.succ k.castSucc = 0`. -/
@[grind =]
theorem hasHomogPole_zero_iff {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} {k : Fin n} :
    HasHomogPole A B k 1 0 ↔ B k.succ k.castSucc = 0 := by
  simp [HasHomogPole, eq_comm]

/-- Projective `k`-th subdiagonal pole of an `(n + 1) × (n + 1)` pencil `A - λ B` in `WithTop 𝔽`:
equal to `⊤` (`∞`) when `B k.succ k.castSucc = 0`, and `↑(subdiagPole A B k)` when
`B k.succ k.castSucc ≠ 0`. -/
noncomputable def projPole {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽) (k : Fin n) : WithTop 𝔽 := by
  classical
  exact if B k.succ k.castSucc = 0 then ⊤ else ↑(subdiagPole A B k)

theorem projPole_of_eq_zero {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽} {k : Fin n}
    (hb : B k.succ k.castSucc = 0) :
    projPole A B k = ⊤ := by
  simp [projPole, hb]

theorem projPole_of_ne_zero {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽} {k : Fin n}
    (hb : B k.succ k.castSucc ≠ 0) :
    projPole A B k = ↑(subdiagPole A B k) := by
  simp [projPole, hb]

@[simp, grind =]
theorem projPole_eq_top_iff {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽} {k : Fin n} :
    projPole A B k = ⊤ ↔ B k.succ k.castSucc = 0 := by
  classical
  rw [projPole]
  split_ifs with hb <;> simp [hb]

@[simp, grind =]
theorem projPole_eq_coe_iff {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽} {k : Fin n} (μ : 𝔽) :
    projPole A B k = ↑μ ↔ B k.succ k.castSucc ≠ 0 ∧ subdiagPole A B k = μ := by
  classical
  rw [projPole]
  split_ifs with hb <;> simp [hb]

/-- Every subdiagonal pole of a Hessenberg-triangular pencil is infinite (`⊤`). -/
theorem IsHessenbergTriangularPencil.projPole_eq_top {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽} (h : IsHessenbergTriangularPencil A B)
    (k : Fin n) :
    projPole A B k = ⊤ :=
  projPole_of_eq_zero (h.2 Fin.castSucc_lt_succ)

@[simp, grind =]
theorem projPole_one_right {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽) (k : Fin n) :
    projPole A 1 k = ⊤ :=
  projPole_of_eq_zero (Matrix.one_apply_ne (ne_of_gt Fin.castSucc_lt_succ))

/-- The `n × n` pole matrix `M_π` associated with an `(n + 1) × (n + 1)` matrix `M`, obtained by
deleting the first row (`0`) and last column (`Fin.last n`). -/
def poleMatrix {n : ℕ} {R : Type*} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    Matrix (Fin n) (Fin n) R :=
  M.submatrix Fin.succ Fin.castSucc

theorem poleMatrix_def {n : ℕ} {R : Type*} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    poleMatrix M = M.submatrix Fin.succ Fin.castSucc := by rfl

@[simp, grind =]
theorem poleMatrix_apply {n : ℕ} {R : Type*} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin n) :
    poleMatrix M i j = M i.succ j.castSucc := by rfl

theorem poleMatrix_diag {n : ℕ} {R : Type*} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (k : Fin n) :
    (poleMatrix M).diag k = M k.succ k.castSucc := by rfl

/-- Forming `poleMatrix` commutes with `evalPencil`. -/
@[simp, grind =]
theorem poleMatrix_evalPencil {n : ℕ} {R : Type*} [Ring R]
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (μ : R) :
    poleMatrix (evalPencil A B μ) = evalPencil (poleMatrix A) (poleMatrix B) μ :=
  submatrix_evalPencil A B μ Fin.succ Fin.castSucc

/-- The pole matrix `poleMatrix M` is upper triangular if and only if `M` is upper Hessenberg. -/
theorem isUpperTriangular_poleMatrix_iff {n : ℕ} {R : Type*} [Zero R]
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) R} :
    (poleMatrix M).IsUpperTriangular ↔ M.IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]
  constructor
  · intro h r c hrc
    let i : Fin n := ⟨(r : ℕ) - 1, by omega⟩
    let j : Fin n := ⟨(c : ℕ), by omega⟩
    have hi : i.succ = r := Fin.ext (by simp [i]; omega)
    have hj : j.castSucc = c := Fin.ext (by simp [j])
    have hij : j < i := by change (j : ℕ) < (i : ℕ); simp [i, j]; omega
    rw [← hi, ← hj]
    exact h hij
  · intro h i j hij
    exact h i.succ j.castSucc (by simpa [Fin.val_castSucc] using Nat.add_lt_add_right hij 1)

/-- For any Hessenberg pencil `(A, B)`, the evaluated pole pencil `poleMatrix A - μ • poleMatrix B`
is upper triangular. -/
theorem IsHessenbergPencil.isUpperTriangular_poleMatrix_evalPencil {n : ℕ} {R : Type*} [Ring R]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : IsHessenbergPencil A B) (μ : R) :
    (evalPencil (poleMatrix A) (poleMatrix B) μ).IsUpperTriangular := by
  rw [← poleMatrix_evalPencil, isUpperTriangular_poleMatrix_iff]
  exact h.evalPencil_isUpperHessenberg μ

/-- Determinant of the pole pencil of a Hessenberg pencil `(A, B)` at `μ`: product of the
subdiagonal pencil entries `A k.succ k.castSucc - μ * B k.succ k.castSucc`. -/
theorem IsHessenbergPencil.det_poleMatrix_evalPencil {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : IsHessenbergPencil A B) (μ : R) :
    (evalPencil (poleMatrix A) (poleMatrix B) μ).det =
      ∏ k : Fin n, (A k.succ k.castSucc - μ * B k.succ k.castSucc) := by
  rw [Matrix.det_of_isUpperTriangular (h.isUpperTriangular_poleMatrix_evalPencil μ)]
  simp

/-- Homogeneous determinant of the pole pencil of a Hessenberg pencil `(A, B)`. -/
theorem IsHessenbergPencil.det_homog_poleMatrix {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : IsHessenbergPencil A B) (α β : R) :
    (β • poleMatrix A - α • poleMatrix B).det =
      ∏ k : Fin n, (β * A k.succ k.castSucc - α * B k.succ k.castSucc) := by
  have htri : (β • poleMatrix A - α • poleMatrix B).IsUpperTriangular := by
    have hA : (β • poleMatrix A).IsUpperTriangular := fun i j hij ↦ by
      have h0 : A i.succ j.castSucc = 0 := (isUpperTriangular_poleMatrix_iff.mpr h.1) hij
      simp [h0]
    have hB : (α • poleMatrix B).IsUpperTriangular := fun i j hij ↦ by
      have h0 : B i.succ j.castSucc = 0 := (isUpperTriangular_poleMatrix_iff.mpr h.2) hij
      simp [h0]
    exact hA.sub hB
  rw [Matrix.det_of_isUpperTriangular htri]
  simp

/-- Unconditional characterization of finite generalized eigenvalues of the pole pencil of a
Hessenberg pencil `(A, B)`. -/
theorem IsHessenbergPencil.isGenEigenvalue_poleMatrix_iff_exists_eq {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽} (h : IsHessenbergPencil A B) {μ : 𝔽} :
    IsGenEigenvalue (poleMatrix A) (poleMatrix B) μ ↔
      ∃ k : Fin n, A k.succ k.castSucc = μ * B k.succ k.castSucc := by
  rw [IsGenEigenvalue, h.det_poleMatrix_evalPencil, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- Homogeneous generalized eigenvalues of the pole pencil of a Hessenberg pencil `(A, B)` are
precisely the homogeneous subdiagonal poles of `(A, B)`. -/
theorem IsHessenbergPencil.isHomogEigenvalue_poleMatrix_iff {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽} (h : IsHessenbergPencil A B) {α β : 𝔽} :
    IsHomogEigenvalue (poleMatrix A) (poleMatrix B) α β ↔
      (α ≠ 0 ∨ β ≠ 0) ∧ ∃ k : Fin n, HasHomogPole A B k α β := by
  rw [IsHomogEigenvalue, h.det_homog_poleMatrix, Finset.prod_eq_zero_iff]
  simp [HasHomogPole, sub_eq_zero]

/-- When all subdiagonal pairs of a Hessenberg pencil `(A, B)` are regular (`(a, b) ≠ (0, 0)`),
finite generalized eigenvalues of the pole pencil are precisely the finite subdiagonal poles
`subdiagPole A B k` at positions with `B k.succ k.castSucc ≠ 0`. -/
theorem IsHessenbergPencil.isGenEigenvalue_poleMatrix_iff_of_regular {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽} (h : IsHessenbergPencil A B)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A B k) {μ : 𝔽} :
    IsGenEigenvalue (poleMatrix A) (poleMatrix B) μ ↔
      ∃ k : Fin n, B k.succ k.castSucc ≠ 0 ∧ μ = subdiagPole A B k := by
  rw [h.isGenEigenvalue_poleMatrix_iff_exists_eq]
  refine exists_congr fun k ↦ ⟨fun hk ↦ ?_, fun ⟨hb, hμ⟩ ↦ ?_⟩
  · have hb : B k.succ k.castSucc ≠ 0 := by
      intro hb0
      rcases hreg k with ha | hb'
      · exact ha (by simpa [hb0] using hk)
      · exact hb' hb0
    exact ⟨hb, ((subdiagPole_eq_iff hb).mpr hk).symm⟩
  · exact (subdiagPole_eq_iff hb).mp hμ.symm

/-- When all subdiagonal pairs of a Hessenberg pencil `(A, B)` are regular, `μ` is a finite
generalized eigenvalue of the pole pencil if and only if `↑μ` is one of the projective poles
`projPole A B k`. -/
theorem IsHessenbergPencil.isGenEigenvalue_poleMatrix_iff_projPole {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽} (h : IsHessenbergPencil A B)
    (hreg : ∀ k : Fin n, HasRegularSubdiag A B k) {μ : 𝔽} :
    IsGenEigenvalue (poleMatrix A) (poleMatrix B) μ ↔
      ∃ k : Fin n, projPole A B k = ↑μ := by
  rw [h.isGenEigenvalue_poleMatrix_iff_of_regular hreg]
  refine exists_congr fun k ↦ ?_
  rw [projPole_eq_coe_iff, eq_comm]

/-- When all subdiagonal entries of `B` are nonzero, the generalized eigenvalues of the pole pencil
`poleMatrix A - λ poleMatrix B` are exactly the subdiagonal poles `subdiagPole A B k`. -/
theorem IsHessenbergPencil.isGenEigenvalue_poleMatrix_iff {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽} (h : IsHessenbergPencil A B)
    (hb : ∀ k : Fin n, B k.succ k.castSucc ≠ 0) {μ : 𝔽} :
    IsGenEigenvalue (poleMatrix A) (poleMatrix B) μ ↔
      ∃ k : Fin n, μ = subdiagPole A B k := by
  rw [h.isGenEigenvalue_poleMatrix_iff_of_regular (fun k ↦ Or.inr (hb k))]
  exact exists_congr fun k ↦ and_iff_right (hb k)

/-- For upper Hessenberg `B`, the pole pencil `poleMatrix A - λ poleMatrix B` has an infinite
projective eigenvalue `(1, 0)` if and only if at least one projective pole `projPole A B k` is
`⊤`. -/
theorem isHomogEigenvalue_poleMatrix_zero_iff_projPole {n : ℕ} {𝔽 : Type*} [Field 𝔽]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽) {B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝔽}
    (hB : B.IsUpperHessenberg) :
    IsHomogEigenvalue (poleMatrix A) (poleMatrix B) 1 0 ↔
      ∃ k : Fin n, projPole A B k = ⊤ := by
  rw [isHomogEigenvalue_zero_iff,
    Matrix.det_of_isUpperTriangular (isUpperTriangular_poleMatrix_iff.mpr hB),
    Finset.prod_eq_zero_iff]
  simp

end SubdiagPolesAndPolePencil

/-! ### 3. Triangular Limit, Diagonal Unitary Normalization, and Deflation -/

section TriangularAndDiagonalUnitary

/-- Determinant of an upper-triangular matrix pencil `A - μ • B`. -/
theorem det_evalPencil_of_isUpperTriangular {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [CommRing R] {A B : Matrix ι ι R}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (μ : R) :
    (evalPencil A B μ).det = ∏ i : ι, (A i i - μ * B i i) := by
  have htri : (evalPencil A B μ).IsUpperTriangular := by
    refine hA.sub fun i j hij ↦ ?_
    simp [hB hij]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp

/-- In an upper-triangular pencil `(A, B)` with nonzero diagonal entries on `B`, the finite
generalized eigenvalues are precisely the diagonal ratios `A i i / B i i`. -/
theorem isGenEigenvalue_of_isUpperTriangular_iff {ι 𝔽 : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [Field 𝔽] {A B : Matrix ι ι 𝔽}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) (hB_diag : ∀ i : ι, B i i ≠ 0) {μ : 𝔽} :
    IsGenEigenvalue A B μ ↔ ∃ i : ι, μ = A i i / B i i := by
  rw [IsGenEigenvalue, det_evalPencil_of_isUpperTriangular hA hB μ, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, ((eq_div_iff (hB_diag i)).mpr (sub_eq_zero.mp hi).symm)⟩,
    fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, sub_eq_zero.mpr ((eq_div_iff (hB_diag i)).mp hi).symm⟩⟩

/-- Every upper-triangular unitary matrix is diagonal. -/
theorem isDiag_of_isUpperTriangular_of_mem_unitaryGroup {ι 𝕜 : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [CommRing 𝕜] [StarRing 𝕜]
    {U : Matrix ι ι 𝕜} (hT : U.IsUpperTriangular) (hU : U ∈ unitaryGroup ι 𝕜) :
    U.IsDiag := by
  let _ : Invertible U := ⟨star U, hU.1, hU.2⟩
  have hInv : U⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hT
  rw [← invOf_eq_nonsing_inv] at hInv
  change (Uᴴ).IsUpperTriangular at hInv
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hstar : star (U i j) = 0 := hInv hlt
    exact star_eq_zero.mp hstar
  · exact hT hgt

/-- Diagonal entries of an upper-triangular unitary matrix satisfy `U i i * star (U i i) = 1`. -/
theorem diag_mul_star_of_isUpperTriangular_of_mem_unitaryGroup {ι 𝕜 : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [CommRing 𝕜] [StarRing 𝕜]
    {U : Matrix ι ι 𝕜} (hT : U.IsUpperTriangular) (hU : U ∈ unitaryGroup ι 𝕜) (i : ι) :
    U i i * star (U i i) = 1 := by
  have hD : U.IsDiag := isDiag_of_isUpperTriangular_of_mem_unitaryGroup hT hU
  have hdiag : U.diag ∈ unitary (ι → 𝕜) := by
    rw [← diagonal_mem_unitary]
    simpa [hD.diagonal_diag] using hU
  exact congrFun hdiag.2 i

/-- Over an `RCLike` field, diagonal entries of an upper-triangular unitary matrix have norm `1`. -/
theorem norm_diag_of_isUpperTriangular_of_mem_unitaryGroup {ι 𝕜 : Type*}
    [Fintype ι] [DecidableEq ι] [LinearOrder ι] [RCLike 𝕜]
    {U : Matrix ι ι 𝕜} (hT : U.IsUpperTriangular) (hU : U ∈ unitaryGroup ι 𝕜) (i : ι) :
    ‖U i i‖ = 1 := by
  have h1 := diag_mul_star_of_isUpperTriangular_of_mem_unitaryGroup hT hU i
  refine norm_eq_one_of_mem_unitary ⟨?_, h1⟩
  rwa [mul_comm]

/-- Left multiplication by a diagonal matrix preserves upper Hessenberg form. -/
theorem isUpperHessenberg_diagonal_mul {m R : Type*} [Semiring R] [Fintype m] [DecidableEq m]
    [Preorder m] [SuccOrder m] (d : m → R) {A : Matrix m m R} (hA : A.IsUpperHessenberg) :
    (diagonal d * A).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_iff] at hA ⊢
  intro i j hij
  rw [diagonal_mul, hA hij, mul_zero]

/-- Right multiplication by a diagonal matrix preserves upper Hessenberg form. -/
theorem isUpperHessenberg_mul_diagonal {m R : Type*} [Semiring R] [Fintype m] [DecidableEq m]
    [Preorder m] [SuccOrder m] {A : Matrix m m R} (hA : A.IsUpperHessenberg) (d : m → R) :
    (A * diagonal d).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_iff] at hA ⊢
  intro i j hij
  rw [mul_diagonal, hA hij, zero_mul]

/-- Left multiplication by any diagonal matrix `D` (`D.IsDiag`) preserves upper Hessenberg form. -/
theorem IsUpperHessenberg.mul_left_of_isDiag {m R : Type*} [Semiring R] [Fintype m]
    [Preorder m] [SuccOrder m] {D A : Matrix m m R} (hD : D.IsDiag) (hA : A.IsUpperHessenberg) :
    (D * A).IsUpperHessenberg := by
  classical
  rw [← hD.diagonal_diag]
  exact isUpperHessenberg_diagonal_mul _ hA

/-- If `(A, U)` is a unitary Hessenberg pencil in which `U` is also upper triangular, then left
normalization by `Uᴴ` produces the unitarily equivalent standard-form pencil `(Uᴴ * A, 1)`, which
remains a unitary Hessenberg pencil. -/
theorem IsUnitaryHessenbergPencil.normalize_one_right_of_isUpperTriangular {n : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] {A U : Matrix (Fin n) (Fin n) 𝕜}
    (h : IsUnitaryHessenbergPencil A U) (hT : U.IsUpperTriangular) :
    AreUnitarilyEquiv A U (Uᴴ * A) 1 ∧ IsUnitaryHessenbergPencil (Uᴴ * A) 1 := by
  have hD : U.IsDiag := isDiag_of_isUpperTriangular_of_mem_unitaryGroup hT h.2.2
  have heq : AreUnitarilyEquiv A U (Uᴴ * A) 1 := by
    convert areUnitarilyEquiv_conjTranspose_mul_left A U h.2.2
    exact (mem_unitaryGroup_iff'.mp h.2.2).symm
  exact ⟨heq, isUnitaryHessenbergPencil_one_right (IsUpperHessenberg.mul_left_of_isDiag
    hD.conjTranspose h.1)⟩

/-- If `(A', U)` is unitarily equivalent to `(A, 1)`, then normalizing `(A', U)` on the left by
`Uᴴ` yields a pure unitary similarity `Zᴴ * A * Z` of `A`; when `A'` is upper Hessenberg and `U`
is upper triangular, `Uᴴ * A'` remains upper Hessenberg. -/
theorem AreUnitarilyEquiv.unitarySimilarity_of_one_right_of_isUpperTriangular {n : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] {A A' U : Matrix (Fin n) (Fin n) 𝕜}
    (h : AreUnitarilyEquiv A 1 A' U) (hA' : A'.IsUpperHessenberg) (hT : U.IsUpperTriangular) :
    (Uᴴ * A').IsUpperHessenberg ∧ ∃ Z : unitaryGroup (Fin n) 𝕜,
      Uᴴ * A' = (Z : Matrix (Fin n) (Fin n) 𝕜)ᴴ * A * (Z : Matrix (Fin n) (Fin n) 𝕜) := by
  have hU : U ∈ unitaryGroup (Fin n) 𝕜 := h.mem_unitaryGroup_of_one_right
  have hD : U.IsDiag := isDiag_of_isUpperTriangular_of_mem_unitaryGroup hT hU
  refine ⟨IsUpperHessenberg.mul_left_of_isDiag hD.conjTranspose hA', ?_⟩
  rcases h with ⟨Q, Z, rfl, hU_eq⟩
  refine ⟨Z, ?_⟩
  have hQU : (Q : Matrix (Fin n) (Fin n) 𝕜) * U = (Z : Matrix (Fin n) (Fin n) 𝕜) := by
    rw [hU_eq, mul_one, ← Matrix.mul_assoc, ← star_eq_conjTranspose, Q.2.2, one_mul]
  calc
    Uᴴ * ((Q : Matrix (Fin n) (Fin n) 𝕜)ᴴ * A * (Z : Matrix (Fin n) (Fin n) 𝕜)) =
        ((Q : Matrix (Fin n) (Fin n) 𝕜) * U)ᴴ * A * (Z : Matrix (Fin n) (Fin n) 𝕜) := by
        simp [conjTranspose_mul, Matrix.mul_assoc]
    _ = (Z : Matrix (Fin n) (Fin n) 𝕜)ᴴ * A * (Z : Matrix (Fin n) (Fin n) 𝕜) := by
        rw [hQU]

end TriangularAndDiagonalUnitary

section Deflation

/-- In an `(m + 2) × (m + 2)` upper Hessenberg matrix `M`, if the bottom subdiagonal entry
`M (Fin.last (m + 1)) (Fin.last m).castSucc` vanishes, then every entry of the last row before the
last column vanishes. -/
theorem row_last_castSucc_eq_zero_of_isUpperHessenberg {m : ℕ} {R : Type*} [Zero R]
    {M : Matrix (Fin (m + 2)) (Fin (m + 2)) R} (hM : M.IsUpperHessenberg)
    (hsub : M (Fin.last (m + 1)) (Fin.last m).castSucc = 0) (j : Fin (m + 1)) :
    M (Fin.last (m + 1)) j.castSucc = 0 := by
  rcases eq_or_ne j (Fin.last m) with rfl | hj
  · exact hsub
  · have hlt : (j : ℕ) < m := lt_of_le_of_ne (Fin.is_le j) (by simpa [Fin.ext_iff] using hj)
    exact (Matrix.isUpperHessenberg_fin_iff.mp hM) (Fin.last (m + 1)) j.castSucc
      (by simp [Fin.val_castSucc]; omega)

/-- Determinant cofactor splitting when the last row of a `(k + 1) × (k + 1)` matrix vanishes
before the last column. -/
theorem det_eq_det_submatrix_castSucc_mul_last {k : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (k + 1)) (Fin (k + 1)) R)
    (hrow : ∀ j : Fin k, M (Fin.last k) j.castSucc = 0) :
    M.det = (M.submatrix Fin.castSucc Fin.castSucc).det * M (Fin.last k) (Fin.last k) := by
  rw [Matrix.det_succ_row M (Fin.last k), Fin.sum_univ_castSucc]
  have hsum : (∑ j : Fin k, (-1 : R) ^ ((Fin.last k : ℕ) + (j.castSucc : ℕ)) *
      M (Fin.last k) j.castSucc *
      (M.submatrix (Fin.last k).succAbove j.castSucc.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hrow j, mul_zero, zero_mul]
  have hsign : (-1 : R) ^ ((Fin.last k : ℕ) + (Fin.last k : ℕ)) = 1 := by
    have heven : (Fin.last k : ℕ) + (Fin.last k : ℕ) = 2 * k := by simp; omega
    rw [heven, pow_mul]
    norm_num
  rw [hsum, zero_add, hsign, one_mul, Fin.succAbove_last, mul_comm]

/-- If a unitary `(k + 1) × (k + 1)` matrix `U` has vanishing last row before the last column, then:
1. its bottom-right entry `u = U (Fin.last k) (Fin.last k)` satisfies `u * star u = 1`;
2. its last column also vanishes above the last row;
3. its leading `k × k` principal submatrix `U.submatrix Fin.castSucc Fin.castSucc` is unitary. -/
theorem mem_unitaryGroup_submatrix_castSucc_of_row_last_eq_zero {k : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] {U : Matrix (Fin (k + 1)) (Fin (k + 1)) 𝕜}
    (hU : U ∈ unitaryGroup (Fin (k + 1)) 𝕜)
    (hrow : ∀ j : Fin k, U (Fin.last k) j.castSucc = 0) :
    U (Fin.last k) (Fin.last k) * star (U (Fin.last k) (Fin.last k)) = 1 ∧
      (∀ i : Fin k, U i.castSucc (Fin.last k) = 0) ∧
      U.submatrix Fin.castSucc Fin.castSucc ∈ unitaryGroup (Fin k) 𝕜 := by
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using hU.2
  have hlast : U (Fin.last k) (Fin.last k) * star (U (Fin.last k) (Fin.last k)) = 1 := by
    have h1 : (U * Uᴴ) (Fin.last k) (Fin.last k) = 1 := by rw [hUU, one_apply_eq]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at h1
    have hsum : (∑ j : Fin k, U (Fin.last k) j.castSucc * Uᴴ j.castSucc (Fin.last k)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hrow j, zero_mul]
    rw [hsum, zero_add, conjTranspose_apply] at h1
    exact h1
  have hcol : ∀ i : Fin k, U i.castSucc (Fin.last k) = 0 := by
    intro i
    have h0 : (U * Uᴴ) i.castSucc (Fin.last k) = 0 := by
      rw [hUU, one_apply_ne (Fin.castSucc_ne_last i)]
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at h0
    have hsum : (∑ j : Fin k, U i.castSucc j.castSucc * Uᴴ j.castSucc (Fin.last k)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [conjTranspose_apply, hrow j, star_zero, mul_zero]
    rw [hsum, zero_add, conjTranspose_apply] at h0
    calc
      U i.castSucc (Fin.last k) =
          U i.castSucc (Fin.last k) *
            (star (U (Fin.last k) (Fin.last k)) * U (Fin.last k) (Fin.last k)) := by
          rw [mul_comm (star _), hlast, mul_one]
      _ = (U i.castSucc (Fin.last k) * star (U (Fin.last k) (Fin.last k))) *
            U (Fin.last k) (Fin.last k) := (mul_assoc _ _ _).symm
      _ = 0 := by rw [h0, zero_mul]
  refine ⟨hlast, hcol, mem_unitaryGroup_iff.mpr ?_⟩
  ext i j
  change (U.submatrix Fin.castSucc Fin.castSucc *
    (U.submatrix Fin.castSucc Fin.castSucc)ᴴ) i j = (1 : Matrix (Fin k) (Fin k) 𝕜) i j
  have hij : (U * Uᴴ) i.castSucc j.castSucc = (1 : Matrix (Fin k) (Fin k) 𝕜) i j := by
    rw [hUU]
    by_cases h_eq : i = j
    · subst h_eq; simp
    · rw [one_apply_ne (Fin.castSucc_inj.not.mpr h_eq), one_apply_ne h_eq]
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, hcol i, zero_mul, add_zero] at hij
  simpa [Matrix.mul_apply] using hij

/-- Leading principal submatrix of an upper Hessenberg matrix remains upper Hessenberg. -/
theorem isUpperHessenberg_submatrix_castSucc {k : ℕ} {R : Type*} [Zero R]
    {M : Matrix (Fin (k + 1)) (Fin (k + 1)) R} (hM : M.IsUpperHessenberg) :
    (M.submatrix Fin.castSucc Fin.castSucc).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff] at hM ⊢
  intro i j hij
  exact hM i.castSucc j.castSucc (by simpa [Fin.val_castSucc] using hij)

/-- Determinant splitting at a deflated bottom subdiagonal of a Hessenberg pencil `(A, B)`: when
`A (Fin.last (m + 1)) (Fin.last m).castSucc = 0` and
`B (Fin.last (m + 1)) (Fin.last m).castSucc = 0`, `det (A - μ • B)` factors into the leading
`(m + 1) × (m + 1)` pencil determinant times the bottom-right linear factor. -/
theorem IsHessenbergPencil.det_evalPencil_deflate_last {m : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin (m + 2)) (Fin (m + 2)) R} (h : IsHessenbergPencil A B)
    (hA0 : A (Fin.last (m + 1)) (Fin.last m).castSucc = 0)
    (hB0 : B (Fin.last (m + 1)) (Fin.last m).castSucc = 0) (μ : R) :
    (evalPencil A B μ).det =
      (evalPencil (A.submatrix Fin.castSucc Fin.castSucc)
        (B.submatrix Fin.castSucc Fin.castSucc) μ).det *
        (A (Fin.last (m + 1)) (Fin.last (m + 1)) -
          μ * B (Fin.last (m + 1)) (Fin.last (m + 1))) := by
  have hrow : ∀ j : Fin (m + 1), evalPencil A B μ (Fin.last (m + 1)) j.castSucc = 0 := by
    intro j
    rw [evalPencil_apply, row_last_castSucc_eq_zero_of_isUpperHessenberg h.1 hA0 j,
      row_last_castSucc_eq_zero_of_isUpperHessenberg h.2 hB0 j, mul_zero, sub_zero]
  simpa using det_eq_det_submatrix_castSucc_mul_last (evalPencil A B μ) hrow

/-- Eigenvalue deflation at the bottom of a Hessenberg pencil `(A, B)` when the bottom subdiagonal
entries vanish and `B (Fin.last (m + 1)) (Fin.last (m + 1)) ≠ 0`. -/
theorem IsHessenbergPencil.deflate_last_isGenEigenvalue_iff {m : ℕ} {𝔽 : Type*} [Field 𝔽]
    {A B : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝔽} (h : IsHessenbergPencil A B)
    (hA0 : A (Fin.last (m + 1)) (Fin.last m).castSucc = 0)
    (hB0 : B (Fin.last (m + 1)) (Fin.last m).castSucc = 0)
    (hB_last : B (Fin.last (m + 1)) (Fin.last (m + 1)) ≠ 0) {μ : 𝔽} :
    IsGenEigenvalue A B μ ↔
      IsGenEigenvalue (A.submatrix Fin.castSucc Fin.castSucc)
        (B.submatrix Fin.castSucc Fin.castSucc) μ ∨
        μ = A (Fin.last (m + 1)) (Fin.last (m + 1)) /
          B (Fin.last (m + 1)) (Fin.last (m + 1)) := by
  rw [IsGenEigenvalue, IsGenEigenvalue, h.det_evalPencil_deflate_last hA0 hB0 μ, mul_eq_zero,
    sub_eq_zero, eq_comm, ← div_eq_iff hB_last, eq_comm (b := μ)]

/-- When `u_{n,n-1} = 0` in a unitary Hessenberg pencil `(A, U)` on `Fin (m + 2)`, the bottom-right
entry `U (Fin.last (m + 1)) (Fin.last (m + 1))` has unit modulus (`u * star u = 1`), and the
deflated `(m + 1) × (m + 1)` leading subpencil remains a unitary Hessenberg pencil. -/
theorem IsUnitaryHessenbergPencil.deflate_last_submatrix {m : ℕ} {𝕜 : Type*}
    [CommRing 𝕜] [StarRing 𝕜] {A U : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜}
    (h : IsUnitaryHessenbergPencil A U)
    (hU0 : U (Fin.last (m + 1)) (Fin.last m).castSucc = 0) :
    U (Fin.last (m + 1)) (Fin.last (m + 1)) *
        star (U (Fin.last (m + 1)) (Fin.last (m + 1))) = 1 ∧
      IsUnitaryHessenbergPencil (A.submatrix Fin.castSucc Fin.castSucc)
        (U.submatrix Fin.castSucc Fin.castSucc) := by
  have hrowU : ∀ j : Fin (m + 1), U (Fin.last (m + 1)) j.castSucc = 0 :=
    row_last_castSucc_eq_zero_of_isUpperHessenberg h.2.1 hU0
  obtain ⟨hlast, -, hU_sub⟩ := mem_unitaryGroup_submatrix_castSucc_of_row_last_eq_zero h.2.2 hrowU
  exact ⟨hlast, isUpperHessenberg_submatrix_castSucc h.1,
    isUpperHessenberg_submatrix_castSucc h.2.1, hU_sub⟩

/-- Over an `RCLike` scalar field, the bottom-right entry of a deflated unitary Hessenberg matrix
has norm `1`. -/
theorem IsUnitaryHessenbergPencil.norm_last_of_deflate {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A U : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜}
    (h : IsUnitaryHessenbergPencil A U)
    (hU0 : U (Fin.last (m + 1)) (Fin.last m).castSucc = 0) :
    ‖U (Fin.last (m + 1)) (Fin.last (m + 1))‖ = 1 := by
  have h1 := (h.deflate_last_submatrix hU0).1
  refine norm_eq_one_of_mem_unitary ⟨?_, h1⟩
  rwa [mul_comm]

/-- Complete RQR bottom-deflation theorem: if `(A, U)` is a unitary Hessenberg pencil on
`Fin (m + 2)` with `A (Fin.last (m + 1)) (Fin.last m).castSucc = 0` and
`U (Fin.last (m + 1)) (Fin.last m).castSucc = 0`, then `U (Fin.last (m + 1)) (Fin.last (m + 1)) ≠ 0`
automatically and the generalized spectrum splits into the deflated `(m + 1) × (m + 1)` unitary
Hessenberg pencil together with the deflated Rayleigh quotient `a_{n,n} / u_{n,n}`. -/
theorem IsUnitaryHessenbergPencil.deflate_last_isGenEigenvalue_iff {m : ℕ} {𝕜 : Type*}
    [Field 𝕜] [StarRing 𝕜] {A U : Matrix (Fin (m + 2)) (Fin (m + 2)) 𝕜}
    (h : IsUnitaryHessenbergPencil A U)
    (hA0 : A (Fin.last (m + 1)) (Fin.last m).castSucc = 0)
    (hU0 : U (Fin.last (m + 1)) (Fin.last m).castSucc = 0) {μ : 𝕜} :
    IsGenEigenvalue A U μ ↔
      IsGenEigenvalue (A.submatrix Fin.castSucc Fin.castSucc)
        (U.submatrix Fin.castSucc Fin.castSucc) μ ∨
        μ = A (Fin.last (m + 1)) (Fin.last (m + 1)) /
          U (Fin.last (m + 1)) (Fin.last (m + 1)) := by
  have hU_ne : U (Fin.last (m + 1)) (Fin.last (m + 1)) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (h.deflate_last_submatrix hU0).1
  exact h.isHessenbergPencil.deflate_last_isGenEigenvalue_iff hA0 hU0 hU_ne

end Deflation

/-! ### 4. Deterministic Upper Hessenberg Benchmark Family -/

section BenchmarkPencil

/-- Deterministic `n × n` upper Hessenberg benchmark matrix with 1-based entries
`a_{i,j} = i + j` on and above the first subdiagonal (`i ≤ j + 1`) and `0` strictly below. -/
def watkinsTestMatrix (n : ℕ) (R : Type*) [Semiring R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) ≤ (j : ℕ) + 1 then (((i : ℕ) + 1 + ((j : ℕ) + 1) : ℕ) : R) else 0

theorem watkinsTestMatrix_def (n : ℕ) (R : Type*) [Semiring R] :
    watkinsTestMatrix n R = Matrix.of fun (i j : Fin n) ↦
      if (i : ℕ) ≤ (j : ℕ) + 1 then (((i : ℕ) + 1 + ((j : ℕ) + 1) : ℕ) : R) else 0 := by rfl

@[simp, grind =]
theorem watkinsTestMatrix_apply (n : ℕ) (R : Type*) [Semiring R] (i j : Fin n) :
    watkinsTestMatrix n R i j =
      if (i : ℕ) ≤ (j : ℕ) + 1 then (((i : ℕ) + 1 + ((j : ℕ) + 1) : ℕ) : R) else 0 := by rfl

/-- Every `watkinsTestMatrix n R` is upper Hessenberg. -/
theorem isUpperHessenberg_watkinsTestMatrix (n : ℕ) (R : Type*) [Semiring R] :
    (watkinsTestMatrix n R).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]
  intro i j hij
  simp [Nat.not_le_of_gt hij]

/-- The initial pencil `(watkinsTestMatrix n R, 1)` is Hessenberg-triangular. -/
theorem isHessenbergTriangularPencil_watkinsTestMatrix (n : ℕ) (R : Type*) [Semiring R] :
    IsHessenbergTriangularPencil (watkinsTestMatrix n R) 1 :=
  isHessenbergTriangularPencil_one_right (isUpperHessenberg_watkinsTestMatrix n R)

/-- The initial pencil `(watkinsTestMatrix n 𝕜, 1)` is a unitary Hessenberg pencil. -/
theorem isUnitaryHessenbergPencil_watkinsTestMatrix (n : ℕ) (𝕜 : Type*)
    [CommRing 𝕜] [StarRing 𝕜] :
    IsUnitaryHessenbergPencil (watkinsTestMatrix n 𝕜) 1 :=
  isUnitaryHessenbergPencil_one_right (isUpperHessenberg_watkinsTestMatrix n 𝕜)

/-- The `k`-th subdiagonal entry of `watkinsTestMatrix (n + 1) R` equals `2 * k + 3`. -/
@[grind =]
theorem watkinsTestMatrix_subdiag (n : ℕ) (R : Type*) [Semiring R] (k : Fin n) :
    watkinsTestMatrix (n + 1) R k.succ k.castSucc = ((2 * (k : ℕ) + 3 : ℕ) : R) := by
  simp only [watkinsTestMatrix_apply, Fin.val_succ, Fin.val_castSucc, le_refl, ↓reduceIte]
  congr 1
  omega

/-- Over a characteristic-zero ring, every subdiagonal pair of `(watkinsTestMatrix (n + 1) R, 1)`
is regular (`2 * k + 3 ≠ 0`). -/
theorem hasRegularSubdiag_watkinsTestMatrix (n : ℕ) (R : Type*) [Semiring R] [CharZero R]
    (k : Fin n) :
    HasRegularSubdiag (watkinsTestMatrix (n + 1) R) 1 k := by
  refine Or.inl ?_
  rw [watkinsTestMatrix_subdiag]
  exact Nat.cast_ne_zero.mpr (by omega)

end BenchmarkPencil

end Papers.arxiv_2411_17671
