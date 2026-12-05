module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Miniguano-Trujillo, John W.
   Pearson, Benjamin D. Goddard, "Efficient nonlocal linear image denoising: Bilevel
   optimization with Nonequispaced Fast Fourier Transform and matrix-free preconditioning",
   arXiv:2407.06834 (v2), https://arxiv.org/abs/2407.06834v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Preconditioning Under a Change of Basis: Explicit Hermitian Deflation

This module formalizes under standard Lean axioms the change-of-basis deflation theory and
explicit sparse Hermitian basis construction from Section 4.1 of Miniguano-Trujillo, Pearson, and
Goddard (`arXiv:2407.06834v2`), uniformly over `[RCLike 𝕜]` (covering both `ℝ` and `ℂ` on
`Fin (m + 1)`):

1. **General similarity transformations and eigenpair deflation**:
   `similarityTransform X A := X⁻¹ * A * X`, its algebraic functoriality and invariance of
   determinant, trace, characteristic polynomial, and spectrum, block projections
   `lowerRightBlock` (`π₂`) and `upperRightRow` (`b₁`), `blockDiagScalar`, automatic invertibility
   of basis-extension matrices with first column `v ≠ 0` and orthogonal complement columns,
   first-row formula `(Q⁻¹) 0 = (‖v‖²)⁻¹ • star v`, upper-triangular and Hermitian block-diagonal
   deflation, characteristic-polynomial and spectrum splitting, decoupled linear-system equivalence,
   and unitary spectral condition-number identities.
2. **Explicit Hermitian change-of-basis matrix `Q(v)`**:
   `hermitianBasisMatrix v`, phase normalization `star (v 0) • v`, Hermitian symmetry, Schur and
   Euclidean-norm determinant formulas, invertibility, compact rank-one-minus-diagonal inverse
   formula, and `O(n)` matrix-vector multiplication formulas for `Q` and `Q⁻¹`.

## Main declarations

* `Papers.arxiv_2407_06834.similarityTransform`
* `Papers.arxiv_2407_06834.lowerRightBlock`, `Papers.arxiv_2407_06834.upperRightRow`,
  `Papers.arxiv_2407_06834.blockDiagScalar`
* `Papers.arxiv_2407_06834.sortedEigenvalueModuli`,
  `Papers.arxiv_2407_06834.minAbsEigenvalue`,
  `Papers.arxiv_2407_06834.secondMinAbsEigenvalue`,
  `Papers.arxiv_2407_06834.maxAbsEigenvalue`,
  `Papers.arxiv_2407_06834.spectralCondNumber`
* `Papers.arxiv_2407_06834.hermitianBasisMatrix`

## Source correspondence

* `\label{sec:change_of_basis}` (`ex_article.tex:471–526`): `similarityTransform`,
  `isUnit_of_col_zero_and_orth_linearIndependent`, `inv_row_zero_eq_inv_norm_sq_smul_star`,
  `inv_row_zero_ne_inv_norm_smul_witness`, `mulVec_mul_eq_iff_decoupled`,
  `decoupled_original_tail_ne_witness`, `isHermitian_similarityTransform_unitary`,
  `spectralCondNumber_deflated_of_min`, `spectralCondNumber_deflated_of_max`.
* `\label{eq:FirstRowOfTransformedSystem}` (`ex_article.tex:478–488`):
  `similarityTransform_zero_zero`, `similarityTransform_zero_succ_eq`,
  `similarityTransform_zero_succ_of_isHermitian`.
* `\label{eq:GeneralChangeOfBasisOfA}` (`ex_article.tex:491–503`):
  `similarityTransform_succ_zero`, `similarityTransform_eq_blockDiagScalar_of_isHermitian`,
  `charpoly_eq_mul_deflated_charpoly`, `spectrum_deflated_eq_diff_of_rootMultiplicity_eq_one`,
  `splits_and_spectrum_of_isHermitian_charpoly_factor`,
  `spectrum_eq_diff_of_isHermitian_charpoly_factor`.
* `\label{eq:Hermitian_Q_Construction}`, `\label{eq:Q_blocks_structure}`
  (`ex_article.tex:534–586`): `hermitianBasisMatrix`, `hermitianBasisMatrix_col_succ`,
  `isHermitian_hermitianBasisMatrix`, `isUnit_hermitianBasisMatrix`.
* `\label{eq:detQ}` (`ex_article.tex:578–585`): `det_hermitianBasisMatrix_schur`,
  `det_hermitianBasisMatrix`.
* `\label{eq:Q_Inverse}`, `\label{eq:Q_inverse_compact}` (`ex_article.tex:594–739`):
  `inv_hermitianBasisMatrix`, `hermitianBasisMatrix_mulVec_zero`,
  `hermitianBasisMatrix_mulVec_succ`, `inv_hermitianBasisMatrix_mulVec`.

## Formalization Notes

* In `ex_article.tex:507`, the derivation of `b₁ = 0` writes
  `r₁ = ‖v‖⁻¹ v†` for the first row of `Q⁻¹` after stating `⟨v, r₁†⟩ = 1`; the exact normalization
  is `r₁ = ‖v‖⁻² v†` (`inv_row_zero_eq_inv_norm_sq_smul_star`, with concrete `Fin 2` witness
  `inv_row_zero_ne_inv_norm_smul_witness`), while `b₁ = 0` still holds unchanged. In
  `ex_article.tex:504`, `u_{2:n} = B₂⁻¹ g_{2:n}` refers to the transformed coordinate
  `x_{2:n} = B₂⁻¹ g_{2:n}` where `u = Q x` (`mulVec_mul_eq_iff_decoupled`,
  `decoupled_original_tail_ne_witness`).
-/

public section

open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2407_06834

/-! ### 1. General similarity transformation and block projections -/

section SimilarityTransform

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Similarity transformation `X⁻¹ * A * X` of a square matrix `A` under a basis matrix `X`. -/
noncomputable def similarityTransform (X A : Matrix ι ι R) : Matrix ι ι R :=
  X⁻¹ * A * X

/-- Definitional unfolding of `similarityTransform`. -/
theorem similarityTransform_def (X A : Matrix ι ι R) :
    similarityTransform X A = X⁻¹ * A * X := by
  rfl

@[simp, grind =]
theorem similarityTransform_zero (X : Matrix ι ι R) :
    similarityTransform X (0 : Matrix ι ι R) = 0 := by
  simp [similarityTransform]

@[simp, grind =]
theorem similarityTransform_add (X A B : Matrix ι ι R) :
    similarityTransform X (A + B) = similarityTransform X A + similarityTransform X B := by
  simp [similarityTransform, Matrix.mul_add, Matrix.add_mul]

@[simp, grind =]
theorem similarityTransform_sub (X A B : Matrix ι ι R) :
    similarityTransform X (A - B) = similarityTransform X A - similarityTransform X B := by
  simp [similarityTransform, Matrix.mul_sub, Matrix.sub_mul]

@[simp, grind =]
theorem similarityTransform_neg (X A : Matrix ι ι R) :
    similarityTransform X (-A) = -similarityTransform X A := by
  simp [similarityTransform]

@[simp, grind =]
theorem similarityTransform_smul {S : Type*} [Monoid S] [DistribMulAction S R]
    [SMulCommClass S R R] [IsScalarTower S R R] (X : Matrix ι ι R) (c : S) (A : Matrix ι ι R) :
    similarityTransform X (c • A) = c • similarityTransform X A := by
  simp [similarityTransform]

@[simp, grind =]
theorem similarityTransform_one_left (A : Matrix ι ι R) :
    similarityTransform 1 A = A := by
  simp [similarityTransform]

/-- Conjugating the identity matrix by an invertible matrix `X` yields `1`. -/
theorem similarityTransform_one {X : Matrix ι ι R} (hX : IsUnit X) :
    similarityTransform X 1 = 1 := by
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  rw [similarityTransform_def, Matrix.mul_one, Matrix.nonsing_inv_mul _ hdet]

/-- Similarity transformation by an invertible matrix `X` is multiplicative. -/
theorem similarityTransform_mul {X : Matrix ι ι R} (hX : IsUnit X) (A B : Matrix ι ι R) :
    similarityTransform X (A * B) = similarityTransform X A * similarityTransform X B := by
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  calc
    X⁻¹ * (A * B) * X = X⁻¹ * A * (X * X⁻¹) * B * X := by
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = (X⁻¹ * A * X) * (X⁻¹ * B * X) := by
      simp only [Matrix.mul_assoc]

/-- Similarity transformation by an invertible matrix `X` commutes with matrix inversion. -/
theorem similarityTransform_inv {X : Matrix ι ι R} (hX : IsUnit X) (A : Matrix ι ι R) :
    (similarityTransform X A)⁻¹ = similarityTransform X A⁻¹ := by
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hXinv2 : X⁻¹⁻¹ = X := Matrix.inv_eq_right_inv (Matrix.nonsing_inv_mul X hdet)
  rw [similarityTransform_def, similarityTransform_def, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    hXinv2, Matrix.mul_assoc]

/-- Preconditioning equivalence `(D_X)⁻¹ * A_X = (D⁻¹ * A)_X` for invertible `X`. -/
theorem similarityTransform_inv_mul {X : Matrix ι ι R} (hX : IsUnit X) (D A : Matrix ι ι R) :
    (similarityTransform X D)⁻¹ * similarityTransform X A = similarityTransform X (D⁻¹ * A) := by
  rw [similarityTransform_inv hX, ← similarityTransform_mul hX]

/-- Recovering `A` from `similarityTransform X A` via outer conjugation by `X`. -/
theorem conj_similarityTransform {X : Matrix ι ι R} (hX : IsUnit X) (A : Matrix ι ι R) :
    X * similarityTransform X A * X⁻¹ = A := by
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  calc
    X * (X⁻¹ * A * X) * X⁻¹ = (X * X⁻¹) * A * (X * X⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_one]

/-- Determinant invariance under similarity transformation by an invertible matrix. -/
theorem det_similarityTransform {X : Matrix ι ι R} (hX : IsUnit X) (A : Matrix ι ι R) :
    (similarityTransform X A).det = A.det := by
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  calc
    (X⁻¹ * A * X).det = (X * (X⁻¹ * A)).det := Matrix.det_mul_comm (X⁻¹ * A) X
    _ = ((X * X⁻¹) * A).det := by rw [← Matrix.mul_assoc]
    _ = A.det := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Trace invariance under similarity transformation by an invertible matrix. -/
theorem trace_similarityTransform {X : Matrix ι ι R} (hX : IsUnit X) (A : Matrix ι ι R) :
    (similarityTransform X A).trace = A.trace := by
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  calc
    (X⁻¹ * A * X).trace = (X * (X⁻¹ * A)).trace := Matrix.trace_mul_comm (X⁻¹ * A) X
    _ = ((X * X⁻¹) * A).trace := by rw [← Matrix.mul_assoc]
    _ = A.trace := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Characteristic-polynomial invariance under similarity transformation by an invertible matrix. -/
theorem charpoly_similarityTransform {X : Matrix ι ι R} (hX : IsUnit X) (A : Matrix ι ι R) :
    (similarityTransform X A).charpoly = A.charpoly := by
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  calc
    (X⁻¹ * A * X).charpoly = (X * (X⁻¹ * A)).charpoly := Matrix.charpoly_mul_comm (X⁻¹ * A) X
    _ = ((X * X⁻¹) * A).charpoly := by rw [← Matrix.mul_assoc]
    _ = A.charpoly := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Spectrum invariance under similarity transformation over any commutative base ring `S`. -/
theorem spectrum_similarityTransform {S : Type*} [CommRing S] [Algebra S R]
    {X : Matrix ι ι R} (hX : IsUnit X) (A : Matrix ι ι R) :
    spectrum S (similarityTransform X A) = spectrum S A := by
  ext μ
  simp only [spectrum.mem_iff, not_iff_not]
  have hdet : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  have hXinv : IsUnit X⁻¹ := IsUnit.of_mul_eq_one X (Matrix.nonsing_inv_mul X hdet)
  have hshift :
      algebraMap S (Matrix ι ι R) μ - similarityTransform X A =
        X⁻¹ * (algebraMap S (Matrix ι ι R) μ - A) * X := by
    simp only [Algebra.algebraMap_eq_smul_one, similarityTransform_def, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hdet]
  rw [hshift]
  refine ⟨fun h ↦ ?_, fun h ↦ (hXinv.mul h).mul hX⟩
  have h1 := (hX.mul h).mul hXinv
  have h2 :
      X * (X⁻¹ * (algebraMap S (Matrix ι ι R) μ - A) * X) * X⁻¹ =
        algebraMap S (Matrix ι ι R) μ - A :=
    conj_similarityTransform hX (algebraMap S (Matrix ι ι R) μ - A)
  rwa [h2] at h1

end SimilarityTransform

section BlockProjections

variable {R : Type*} {m : ℕ}

/-- Lower-right `m × m` subblock `M_{2:n, 2:n}` of a matrix on `Fin (m + 1)`. -/
def lowerRightBlock (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Matrix (Fin m) (Fin m) R :=
  M.submatrix Fin.succ Fin.succ

theorem lowerRightBlock_def (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    lowerRightBlock M = M.submatrix Fin.succ Fin.succ := by
  rfl

@[simp, grind =]
theorem lowerRightBlock_apply (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (i j : Fin m) :
    lowerRightBlock M i j = M i.succ j.succ := by
  rfl

/-- Upper-right `m`-vector `M_{1, 2:n}` of a matrix on `Fin (m + 1)`. -/
def upperRightRow (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : Fin m → R :=
  fun j ↦ M 0 j.succ

theorem upperRightRow_def (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    upperRightRow M = fun j ↦ M 0 j.succ := by
  rfl

@[simp, grind =]
theorem upperRightRow_apply (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (j : Fin m) :
    upperRightRow M j = M 0 j.succ := by
  rfl

/-- Block-diagonal `(m + 1) × (m + 1)` matrix `diag(c, B)` with scalar `(0, 0)` entry `c` and
lower-right `m × m` block `B`. -/
def blockDiagScalar [Zero R] (c : R) (B : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (Fin.cases c (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ B i' j') j) i

theorem blockDiagScalar_def [Zero R] (c : R) (B : Matrix (Fin m) (Fin m) R) :
    blockDiagScalar c B =
      Matrix.of fun i j ↦
        Fin.cases (Fin.cases c (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ B i' j') j) i := by
  rfl

@[simp, grind =]
theorem blockDiagScalar_zero_zero [Zero R] (c : R) (B : Matrix (Fin m) (Fin m) R) :
    blockDiagScalar c B 0 0 = c := by
  rfl

@[simp, grind =]
theorem blockDiagScalar_zero_succ [Zero R] (c : R) (B : Matrix (Fin m) (Fin m) R) (j : Fin m) :
    blockDiagScalar c B 0 j.succ = 0 := by
  rfl

@[simp, grind =]
theorem blockDiagScalar_succ_zero [Zero R] (c : R) (B : Matrix (Fin m) (Fin m) R) (i : Fin m) :
    blockDiagScalar c B i.succ 0 = 0 := by
  rfl

@[simp, grind =]
theorem blockDiagScalar_succ_succ [Zero R] (c : R) (B : Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    blockDiagScalar c B i.succ j.succ = B i j := by
  rfl

@[simp, grind =]
theorem lowerRightBlock_blockDiagScalar [Zero R] (c : R) (B : Matrix (Fin m) (Fin m) R) :
    lowerRightBlock (blockDiagScalar c B) = B := by
  ext i j
  simp

@[simp, grind =]
theorem upperRightRow_blockDiagScalar [Zero R] (c : R) (B : Matrix (Fin m) (Fin m) R) :
    upperRightRow (blockDiagScalar c B) = 0 := by
  ext j
  simp

@[simp, grind =]
theorem blockDiagScalar_mul [Semiring R] (c₁ c₂ : R) (B₁ B₂ : Matrix (Fin m) (Fin m) R) :
    blockDiagScalar c₁ B₁ * blockDiagScalar c₂ B₂ = blockDiagScalar (c₁ * c₂) (B₁ * B₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · simp
  · simp
  · simp [Matrix.mul_apply]

/-- When the upper-right row of `M₂` vanishes, `lowerRightBlock` distributes over `M₁ * M₂`. -/
theorem lowerRightBlock_mul_of_zero_succ [Semiring R]
    (M₁ M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hM₂ : ∀ j : Fin m, M₂ 0 j.succ = 0) :
    lowerRightBlock (M₁ * M₂) = lowerRightBlock M₁ * lowerRightBlock M₂ := by
  ext i j
  rw [lowerRightBlock_apply, Matrix.mul_apply, Fin.sum_univ_succ, hM₂ j, mul_zero, zero_add]
  rfl

/-- When the lower-left column of `M₁` vanishes, `lowerRightBlock` distributes over `M₁ * M₂`. -/
theorem lowerRightBlock_mul_of_succ_zero_left [Semiring R]
    (M₁ M₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hM₁ : ∀ i : Fin m, M₁ i.succ 0 = 0) :
    lowerRightBlock (M₁ * M₂) = lowerRightBlock M₁ * lowerRightBlock M₂ := by
  ext i j
  rw [lowerRightBlock_apply, Matrix.mul_apply, Fin.sum_univ_succ, hM₁ i, zero_mul, zero_add]
  rfl

/-- Determinant of a matrix whose first column vanishes below `(0, 0)`. -/
theorem det_eq_zero_zero_mul_det_lowerRightBlock [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hM : ∀ i : Fin m, M i.succ 0 = 0) :
    M.det = M 0 0 * (lowerRightBlock M).det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have hsum :
      ∑ i : Fin m, (-1 : R) ^ (i.succ : ℕ) * M i.succ 0 *
        (M.submatrix i.succ.succAbove Fin.succ).det = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hM i]
  rw [hsum, add_zero, Fin.val_zero, pow_zero, one_mul]
  rfl

@[simp, grind =]
theorem det_blockDiagScalar [CommRing R] (c : R) (B : Matrix (Fin m) (Fin m) R) :
    (blockDiagScalar c B).det = c * B.det :=
  det_eq_zero_zero_mul_det_lowerRightBlock _ fun _ ↦ blockDiagScalar_succ_zero c B _

/-- Characteristic polynomial of a matrix whose first column vanishes below `(0, 0)`. -/
theorem charpoly_eq_mul_charpoly_lowerRightBlock [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hM : ∀ i : Fin m, M i.succ 0 = 0) :
    M.charpoly = (Polynomial.X - Polynomial.C (M 0 0)) * (lowerRightBlock M).charpoly := by
  rw [Matrix.charpoly, det_eq_zero_zero_mul_det_lowerRightBlock]
  · rw [Matrix.charmatrix_apply_eq, Matrix.charpoly]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.charmatrix_apply_eq]
    · have hne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
      simp [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hne]
  · intro i
    simp [hM i]

@[simp, grind =]
theorem charpoly_blockDiagScalar [CommRing R] (c : R) (B : Matrix (Fin m) (Fin m) R) :
    (blockDiagScalar c B).charpoly = (Polynomial.X - Polynomial.C c) * B.charpoly :=
  charpoly_eq_mul_charpoly_lowerRightBlock _ fun _ ↦ blockDiagScalar_succ_zero c B _

theorem isHermitian_lowerRightBlock [Star R] {M : Matrix (Fin (m + 1)) (Fin (m + 1)) R}
    (hM : M.IsHermitian) : (lowerRightBlock M).IsHermitian := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.eq i.succ) j.succ

@[simp]
theorem isHermitian_blockDiagScalar_iff [AddMonoid R] [StarAddMonoid R]
    (c : R) (B : Matrix (Fin m) (Fin m) R) :
    (blockDiagScalar c B).IsHermitian ↔ star c = c ∧ B.IsHermitian := by
  refine ⟨fun h ↦ ⟨?_, isHermitian_lowerRightBlock h⟩, fun ⟨hc, hB⟩ ↦ ?_⟩
  · simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h.eq 0) 0
  · ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simpa [Matrix.conjTranspose_apply] using hc
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply]
    · simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hB.eq i') j'

end BlockProjections

/-! ### 2. Basis-extension block deflation and unitary condition-number theory -/

section Deflation

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

private lemma star_dotProduct_self_eq_norm_sq (v : Fin (m + 1) → 𝕜) :
    star v ⬝ᵥ v = (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) := by
  rw [← RCLike.ofReal_pow, PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_sum,
    RCLike.ofReal_pow]

private lemma norm_sq_cast_ne_zero {v : Fin (m + 1) → 𝕜} (hv : v ≠ 0) :
    (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) ≠ 0 := by
  have hv_lp : WithLp.toLp 2 v ≠ 0 :=
    fun h ↦ hv (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h) i)
  exact pow_ne_zero 2 (by exact_mod_cast norm_ne_zero_iff.mpr hv_lp)

private lemma col_zero_ne_zero_of_isUnit {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    {v : Fin (m + 1) → 𝕜} (hq₀ : ∀ i, Q i 0 = v i) (hQ : IsUnit Q) : v ≠ 0 := by
  intro hv
  have hdet : Q.det = 0 := by
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [hq₀ i, hv, Pi.zero_apply, mul_zero, zero_mul]
  exact ((Matrix.isUnit_iff_isUnit_det Q).mp hQ).ne_zero hdet

/-- A matrix on `Fin (m + 1)` whose first column is a nonzero vector `v` and whose remaining `m`
columns are linearly independent and orthogonal to `v` is automatically invertible. -/
theorem isUnit_of_col_zero_and_orth_linearIndependent
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜}
    (hv : v ≠ 0) (hq₀ : ∀ i, Q i 0 = v i)
    (hq_orth : ∀ j : Fin m, star v ⬝ᵥ (fun i ↦ Q i j.succ) = 0)
    (hli : LinearIndependent 𝕜 (fun j : Fin m ↦ fun i ↦ Q i j.succ)) :
    IsUnit Q := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨c, hc_ne, hQc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hexpand : Q *ᵥ c = c 0 • v + ∑ j : Fin m, c j.succ • (fun i ↦ Q i j.succ) := by
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hq₀ i, mul_comm]
  have hdot : star v ⬝ᵥ (Q *ᵥ c) = 0 := by rw [hQc, dotProduct_zero]
  rw [hexpand, dotProduct_add, dotProduct_smul, dotProduct_sum] at hdot
  have hsum0 : ∑ j : Fin m, star v ⬝ᵥ (c j.succ • fun i ↦ Q i j.succ) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [dotProduct_smul, hq_orth j, smul_zero]
  rw [hsum0, add_zero, star_dotProduct_self_eq_norm_sq, smul_eq_mul] at hdot
  have hc0 : c 0 = 0 := (mul_eq_zero.mp hdot).resolve_right (norm_sq_cast_ne_zero hv)
  rw [hc0, zero_smul, zero_add] at hexpand
  rw [hQc] at hexpand
  have hc_succ : ∀ j : Fin m, c j.succ = 0 :=
    Fintype.linearIndependent_iff.mp hli (fun j ↦ c j.succ) hexpand.symm
  exact hc_ne (funext fun i ↦ Fin.cases hc0 hc_succ i)

/-- If column `0` of an invertible matrix `Q` is `v`, then `Q⁻¹ *ᵥ v = e₀`. -/
theorem inv_mulVec_col_zero {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜}
    (hq₀ : ∀ i, Q i 0 = v i) (hQ : IsUnit Q) :
    Q⁻¹ *ᵥ v = Pi.single 0 1 := by
  have hQ0 : Q *ᵥ Pi.single 0 1 = v := funext fun i ↦ by simp [hq₀ i]
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  rw [← hQ0, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- First row of `Q⁻¹` for a basis-extension matrix `Q` with first column `v` and remaining columns
orthogonal to `v`: `(Q⁻¹) 0 = (‖v‖²)⁻¹ • star v`. -/
theorem inv_row_zero_eq_inv_norm_sq_smul_star {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    {v : Fin (m + 1) → 𝕜} (hq₀ : ∀ i, Q i 0 = v i)
    (hq_orth : ∀ j : Fin m, star v ⬝ᵥ (fun i ↦ Q i j.succ) = 0) (hQ : IsUnit Q) :
    Q⁻¹ 0 = (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜)⁻¹ • star v := by
  have hv : v ≠ 0 := col_zero_ne_zero_of_isUnit hq₀ hQ
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  let r : Fin (m + 1) → 𝕜 := (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜)⁻¹ • star v
  have hrQ : r ᵥ* Q = Pi.single 0 1 := by
    ext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · change r ⬝ᵥ (fun i ↦ Q i 0) = _
      have hcol : (fun i ↦ Q i 0) = v := funext hq₀
      rw [hcol, Pi.single_eq_same]
      simp [r, smul_dotProduct, star_dotProduct_self_eq_norm_sq,
        inv_mul_cancel₀ (norm_sq_cast_ne_zero hv)]
    · change r ⬝ᵥ (fun i ↦ Q i j.succ) = _
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
      simp [r, smul_dotProduct, hq_orth j]
  have hQinv0 : Q⁻¹ 0 ᵥ* Q = Pi.single 0 1 := by
    ext k
    have hk := congr_fun (congr_fun (Matrix.nonsing_inv_mul Q hdet) 0) k
    rw [Matrix.mul_apply, Matrix.one_apply, eq_comm] at hk
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply, eq_comm] using hk.symm
  calc
    Q⁻¹ 0 = (Q⁻¹ 0 ᵥ* Q) ᵥ* Q⁻¹ := by
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
    _ = (r ᵥ* Q) ᵥ* Q⁻¹ := by rw [hQinv0, hrQ]
    _ = r := by rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]

/-- Concrete `Fin 2` witness on genuine carriers confirming that the first row of `Q⁻¹` equals
`(‖v‖²)⁻¹ • star v` rather than `‖v‖⁻¹ • star v` whenever `‖v‖ ≠ 1`. -/
theorem inv_row_zero_ne_inv_norm_smul_witness :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      v = ![1, 1] ∧ (∀ i, Q i 0 = v i) ∧
      (∀ j : Fin 1, star v ⬝ᵥ (fun i ↦ Q i j.succ) = 0) ∧ IsUnit Q ∧
      Q⁻¹ 0 = (‖WithLp.toLp 2 v‖ ^ 2)⁻¹ • star v ∧
      Q⁻¹ 0 ≠ (‖WithLp.toLp 2 v‖)⁻¹ • star v := by
  let v : Fin 2 → ℝ := ![1, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then 1 else -1
  have hq₀ : ∀ i, Q i 0 = v i := fun i ↦ by fin_cases i <;> rfl
  have hq_orth : ∀ j : Fin 1, star v ⬝ᵥ (fun i ↦ Q i j.succ) = 0 := fun j ↦ by
    fin_cases j
    rw [dotProduct, Fin.sum_univ_two]
    norm_num [Q, v]
  have hdet : Q.det = -2 := by
    rw [Matrix.det_fin_two]
    norm_num [Q]
  have hQ : IsUnit Q := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  refine ⟨Q, v, rfl, hq₀, hq_orth, hQ, inv_row_zero_eq_inv_norm_sq_smul_star hq₀ hq_orth hQ, ?_⟩
  rw [inv_row_zero_eq_inv_norm_sq_smul_star hq₀ hq_orth hQ]
  intro hEq
  have h0 := congr_fun hEq 0
  have hnsq : ‖WithLp.toLp 2 v‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    norm_num [v]
  simp only [Pi.smul_apply, star_trivial, smul_eq_mul, v, Matrix.cons_val_zero, mul_one] at h0
  change (‖WithLp.toLp 2 v‖ ^ 2)⁻¹ = (‖WithLp.toLp 2 v‖)⁻¹ at h0
  rw [hnsq] at h0
  have hn : ‖WithLp.toLp 2 v‖ = 2 := (inv_injective h0).symm
  nlinarith [hnsq, hn]

/-- First column of `similarityTransform Q A` when `A *ᵥ v = lam • v`. -/
theorem similarityTransform_mulVec_single_zero
    {Q A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : 𝕜}
    (hq₀ : ∀ i, Q i 0 = v i) (hQ : IsUnit Q) (hAv : A *ᵥ v = lam • v) :
    similarityTransform Q A *ᵥ Pi.single 0 1 = Pi.single 0 lam := by
  have hQ0 : Q *ᵥ Pi.single 0 1 = v := funext fun i ↦ by simp [hq₀ i]
  rw [similarityTransform_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hQ0, hAv, Matrix.mulVec_smul, inv_mulVec_col_zero hq₀ hQ]
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Fin.succ_ne_zero]

/-- Entry `(0, 0)` of `similarityTransform Q A` equals the eigenvalue `lam`. -/
theorem similarityTransform_zero_zero
    {Q A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : 𝕜}
    (hq₀ : ∀ i, Q i 0 = v i) (hQ : IsUnit Q) (hAv : A *ᵥ v = lam • v) :
    similarityTransform Q A 0 0 = lam := by
  simpa using congr_fun (similarityTransform_mulVec_single_zero hq₀ hQ hAv) 0

/-- Below `(0, 0)`, the first column of `similarityTransform Q A` vanishes. -/
theorem similarityTransform_succ_zero
    {Q A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : 𝕜}
    (hq₀ : ∀ i, Q i 0 = v i) (hQ : IsUnit Q) (hAv : A *ᵥ v = lam • v) (i : Fin m) :
    similarityTransform Q A i.succ 0 = 0 := by
  have hi := congr_fun (similarityTransform_mulVec_single_zero hq₀ hQ hAv) i.succ
  simpa [Pi.single_eq_of_ne (Fin.succ_ne_zero i)] using hi

/-- Explicit formula for the upper-right row `b₁` of `similarityTransform Q A`. -/
theorem similarityTransform_zero_succ_eq
    {Q A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜}
    (hq₀ : ∀ i, Q i 0 = v i)
    (hq_orth : ∀ j : Fin m, star v ⬝ᵥ (fun i ↦ Q i j.succ) = 0) (hQ : IsUnit Q) (j : Fin m) :
    similarityTransform Q A 0 j.succ =
      (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜)⁻¹ * (star v ⬝ᵥ (A *ᵥ fun i ↦ Q i j.succ)) := by
  have hrow := inv_row_zero_eq_inv_norm_sq_smul_star hq₀ hq_orth hQ
  calc
    (Q⁻¹ * A * Q) 0 j.succ = (Q⁻¹ * (A * Q)) 0 j.succ := by rw [Matrix.mul_assoc]
    _ = Q⁻¹ 0 ⬝ᵥ (A *ᵥ fun i ↦ Q i j.succ) := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    _ = (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜)⁻¹ * (star v ⬝ᵥ (A *ᵥ fun i ↦ Q i j.succ)) := by
      rw [hrow, smul_dotProduct, smul_eq_mul]

/-- When `A` is Hermitian, the upper-right row `b₁` of `similarityTransform Q A` vanishes. -/
theorem similarityTransform_zero_succ_of_isHermitian
    {Q A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : 𝕜}
    (hA : A.IsHermitian) (hq₀ : ∀ i, Q i 0 = v i)
    (hq_orth : ∀ j : Fin m, star v ⬝ᵥ (fun i ↦ Q i j.succ) = 0)
    (hQ : IsUnit Q) (hAv : A *ᵥ v = lam • v) (j : Fin m) :
    similarityTransform Q A 0 j.succ = 0 := by
  rw [similarityTransform_zero_succ_eq hq₀ hq_orth hQ j]
  have hip : star v ⬝ᵥ (A *ᵥ fun i ↦ Q i j.succ) = 0 := by
    calc
      star v ⬝ᵥ (A *ᵥ fun i ↦ Q i j.succ)
          = (star v ᵥ* A) ⬝ᵥ fun i ↦ Q i j.succ := Matrix.dotProduct_mulVec (star v) A _
      _ = (star v ᵥ* Aᴴ) ⬝ᵥ fun i ↦ Q i j.succ := by rw [hA.eq]
      _ = star (A *ᵥ v) ⬝ᵥ fun i ↦ Q i j.succ := by rw [← Matrix.star_mulVec]
      _ = star (lam • v) ⬝ᵥ fun i ↦ Q i j.succ := by rw [hAv]
      _ = star lam * (star v ⬝ᵥ fun i ↦ Q i j.succ) := by simp [star_smul, smul_dotProduct]
      _ = 0 := by rw [hq_orth j, mul_zero]
  rw [hip, mul_zero]

/-- Exact block-diagonal form `similarityTransform Q A = diag(lam, B₂)` when `A` is Hermitian. -/
theorem similarityTransform_eq_blockDiagScalar_of_isHermitian
    {Q A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : 𝕜}
    (hA : A.IsHermitian) (hq₀ : ∀ i, Q i 0 = v i)
    (hq_orth : ∀ j : Fin m, star v ⬝ᵥ (fun i ↦ Q i j.succ) = 0)
    (hQ : IsUnit Q) (hAv : A *ᵥ v = lam • v) :
    similarityTransform Q A =
      blockDiagScalar lam (lowerRightBlock (similarityTransform Q A)) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · exact similarityTransform_zero_zero hq₀ hQ hAv
  · exact similarityTransform_zero_succ_of_isHermitian hA hq₀ hq_orth hQ hAv j'
  · exact similarityTransform_succ_zero hq₀ hQ hAv i'
  · simp

/-- Rank-one projection deflation: conjugating `vecMulVec v (star v)` by `Q` yields
`blockDiagScalar (‖v‖²) 0`. -/
theorem similarityTransform_vecMulVec_self
    {Q : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜}
    (hq₀ : ∀ i, Q i 0 = v i)
    (hq_orth : ∀ j : Fin m, star v ⬝ᵥ (fun i ↦ Q i j.succ) = 0) (hQ : IsUnit Q) :
    similarityTransform Q (Matrix.vecMulVec v (star v)) =
      blockDiagScalar (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) 0 := by
  have hHerm : (Matrix.vecMulVec v (star v)).IsHermitian := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  have hEig : Matrix.vecMulVec v (star v) *ᵥ v = (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) • v := by
    rw [Matrix.vecMulVec_mulVec, star_dotProduct_self_eq_norm_sq, op_smul_eq_smul]
  rw [similarityTransform_eq_blockDiagScalar_of_isHermitian hHerm hq₀ hq_orth hQ hEig]
  congr 1
  ext i j
  have hcol : Matrix.vecMulVec v (star v) *ᵥ (fun k ↦ Q k j.succ) = 0 := by
    rw [Matrix.vecMulVec_mulVec, hq_orth j, MulOpposite.op_zero, zero_smul]
  calc
    lowerRightBlock (similarityTransform Q (Matrix.vecMulVec v (star v))) i j
        = (Q⁻¹ * (Matrix.vecMulVec v (star v) * Q)) i.succ j.succ := by
          rw [lowerRightBlock_apply, similarityTransform_def, Matrix.mul_assoc]
    _ = (Q⁻¹ *ᵥ (Matrix.vecMulVec v (star v) *ᵥ fun k ↦ Q k j.succ)) i.succ := by
          simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    _ = 0 := by simp [hcol]

/-- Characteristic-polynomial splitting `A.charpoly = (X - C lam) * B₂.charpoly` under basis
deflation. -/
theorem charpoly_eq_mul_deflated_charpoly
    {Q A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : 𝕜}
    (hq₀ : ∀ i, Q i 0 = v i) (hQ : IsUnit Q) (hAv : A *ᵥ v = lam • v) :
    A.charpoly =
      (Polynomial.X - Polynomial.C lam) *
        (lowerRightBlock (similarityTransform Q A)).charpoly := by
  rw [← charpoly_similarityTransform hQ A,
    charpoly_eq_mul_charpoly_lowerRightBlock _ (similarityTransform_succ_zero hq₀ hQ hAv),
    similarityTransform_zero_zero hq₀ hQ hAv]

/-- Spectrum decomposition `spectrum 𝕜 A = insert lam (spectrum 𝕜 B₂)` under basis deflation. -/
theorem spectrum_eq_insert_deflated
    {Q A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : 𝕜}
    (hq₀ : ∀ i, Q i 0 = v i) (hQ : IsUnit Q) (hAv : A *ᵥ v = lam • v) :
    spectrum 𝕜 A = insert lam (spectrum 𝕜 (lowerRightBlock (similarityTransform Q A))) := by
  ext μ
  rw [← spectrum_similarityTransform hQ A]
  simp only [spectrum.mem_iff, Set.mem_insert_iff, Algebra.algebraMap_eq_smul_one,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have hcol : ∀ i : Fin m, (μ • 1 - similarityTransform Q A) i.succ 0 = 0 := fun i ↦ by
    simp [Matrix.one_apply_ne (Fin.succ_ne_zero i), similarityTransform_succ_zero hq₀ hQ hAv i]
  rw [det_eq_zero_zero_mul_det_lowerRightBlock _ hcol]
  have h00 : (μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) - similarityTransform Q A) 0 0 =
      μ - lam := by
    simp [similarityTransform_zero_zero hq₀ hQ hAv]
  have hsub :
      lowerRightBlock (μ • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) - similarityTransform Q A) =
        μ • 1 - lowerRightBlock (similarityTransform Q A) := by
    ext i j
    simp [lowerRightBlock_apply, Matrix.one_apply]
  rw [h00, hsub, mul_eq_zero, sub_eq_zero]

/-- Real spectrum decomposition `spectrum ℝ A = insert lam (spectrum ℝ B₂)` when `lam : ℝ`. -/
theorem spectrum_real_eq_insert_deflated
    {Q A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : ℝ}
    (hq₀ : ∀ i, Q i 0 = v i) (hQ : IsUnit Q) (hAv : A *ᵥ v = (lam : 𝕜) • v) :
    spectrum ℝ A = insert lam (spectrum ℝ (lowerRightBlock (similarityTransform Q A))) := by
  ext μ
  rw [← spectrum.algebraMap_mem_iff 𝕜, ← spectrum.algebraMap_mem_iff 𝕜, Set.mem_insert_iff,
    spectrum_eq_insert_deflated hq₀ hQ hAv, Set.mem_insert_iff]
  exact or_congr (FaithfulSMul.algebraMap_injective ℝ 𝕜).eq_iff Iff.rfl

/-- When `lam` is a simple root of `A.charpoly`, `spectrum 𝕜 B₂ = spectrum 𝕜 A \ {lam}`. -/
theorem spectrum_deflated_eq_diff_of_rootMultiplicity_eq_one
    {Q A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : 𝕜}
    (hq₀ : ∀ i, Q i 0 = v i) (hQ : IsUnit Q) (hAv : A *ᵥ v = lam • v)
    (hsimple : Polynomial.rootMultiplicity lam A.charpoly = 1) :
    spectrum 𝕜 (lowerRightBlock (similarityTransform Q A)) = spectrum 𝕜 A \ {lam} := by
  let B₂ := lowerRightBlock (similarityTransform Q A)
  have hchar : A.charpoly = (Polynomial.X - Polynomial.C lam) * B₂.charpoly :=
    charpoly_eq_mul_deflated_charpoly hq₀ hQ hAv
  have hprod_ne : (Polynomial.X - Polynomial.C lam) * B₂.charpoly ≠ 0 :=
    hchar ▸ A.charpoly_monic.ne_zero
  have hmul_rm :
      Polynomial.rootMultiplicity lam A.charpoly =
        1 + Polynomial.rootMultiplicity lam B₂.charpoly := by
    rw [hchar, Polynomial.rootMultiplicity_mul hprod_ne, Polynomial.rootMultiplicity_X_sub_C_self]
  have hrm : Polynomial.rootMultiplicity lam B₂.charpoly = 0 := by omega
  have hnot_mem : lam ∉ spectrum 𝕜 B₂ := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Polynomial.rootMultiplicity_pos B₂.charpoly_monic.ne_zero]
    omega
  rw [spectrum_eq_insert_deflated hq₀ hQ hAv]
  ext μ
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ ⟨Or.inr h, fun hμ ↦ hnot_mem (hμ ▸ h)⟩,
    fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩

/-- Real spectrum identity `spectrum ℝ B₂ = spectrum ℝ A \ {lam}` when `lam : ℝ` is simple. -/
theorem spectrum_real_deflated_eq_diff_of_rootMultiplicity_eq_one
    {Q A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : ℝ}
    (hq₀ : ∀ i, Q i 0 = v i) (hQ : IsUnit Q) (hAv : A *ᵥ v = (lam : 𝕜) • v)
    (hsimple : Polynomial.rootMultiplicity (lam : 𝕜) A.charpoly = 1) :
    spectrum ℝ (lowerRightBlock (similarityTransform Q A)) = spectrum ℝ A \ {lam} := by
  ext μ
  rw [← spectrum.algebraMap_mem_iff 𝕜, Set.mem_sdiff, ← spectrum.algebraMap_mem_iff 𝕜,
    Set.mem_singleton_iff, spectrum_deflated_eq_diff_of_rootMultiplicity_eq_one hq₀ hQ hAv hsimple,
    Set.mem_sdiff, Set.mem_singleton_iff]
  have hinj : (algebraMap ℝ 𝕜 μ = (lam : 𝕜)) ↔ μ = lam :=
    (FaithfulSMul.algebraMap_injective ℝ 𝕜).eq_iff
  exact and_congr_right' (not_congr hinj)

/-- Decoupling of the linear system `A *ᵥ (Q *ᵥ x) = f` into a scalar equation for `x 0` and the
`(n - 1) × (n - 1)` reduced system `B₂ *ᵥ (x ∘ Fin.succ) = (Q⁻¹ *ᵥ f) ∘ Fin.succ`. -/
theorem mulVec_mul_eq_iff_decoupled
    {Q A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v f x : Fin (m + 1) → 𝕜} {lam : 𝕜}
    (hq₀ : ∀ i, Q i 0 = v i) (hQ : IsUnit Q) (hAv : A *ᵥ v = lam • v) :
    A *ᵥ (Q *ᵥ x) = f ↔
      lam * x 0 + upperRightRow (similarityTransform Q A) ⬝ᵥ (x ∘ Fin.succ) = (Q⁻¹ *ᵥ f) 0 ∧
        lowerRightBlock (similarityTransform Q A) *ᵥ (x ∘ Fin.succ) =
          (Q⁻¹ *ᵥ f) ∘ Fin.succ := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have heq : A *ᵥ (Q *ᵥ x) = f ↔ similarityTransform Q A *ᵥ x = Q⁻¹ *ᵥ f := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [similarityTransform_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, h]
    · calc
        A *ᵥ (Q *ᵥ x) = (Q * Q⁻¹) *ᵥ (A *ᵥ (Q *ᵥ x)) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
        _ = Q *ᵥ (similarityTransform Q A *ᵥ x) := by
          rw [similarityTransform_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = f := by rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [heq]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, hs⟩ ↦ funext fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i⟩
  · have h0 := congr_fun h 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      similarityTransform_zero_zero hq₀ hQ hAv] at h0
    exact h0
  · ext j
    have hj := congr_fun h j.succ
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      similarityTransform_succ_zero hq₀ hQ hAv j, zero_mul, zero_add] at hj
    exact hj
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, similarityTransform_zero_zero hq₀ hQ hAv]
    exact h0
  · have hj := congr_fun hs j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      similarityTransform_succ_zero hq₀ hQ hAv j, zero_mul, zero_add]
    exact hj

/-- Diagonal linear-system decoupling when `A` is Hermitian (`b₁ = 0`). -/
theorem mulVec_mul_eq_iff_decoupled_of_isHermitian
    {Q A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v f x : Fin (m + 1) → 𝕜} {lam : 𝕜}
    (hA : A.IsHermitian) (hq₀ : ∀ i, Q i 0 = v i)
    (hq_orth : ∀ j : Fin m, star v ⬝ᵥ (fun i ↦ Q i j.succ) = 0)
    (hQ : IsUnit Q) (hAv : A *ᵥ v = lam • v) :
    A *ᵥ (Q *ᵥ x) = f ↔
      lam * x 0 = (Q⁻¹ *ᵥ f) 0 ∧
        lowerRightBlock (similarityTransform Q A) *ᵥ (x ∘ Fin.succ) =
          (Q⁻¹ *ᵥ f) ∘ Fin.succ := by
  rw [mulVec_mul_eq_iff_decoupled hq₀ hQ hAv]
  have hb : upperRightRow (similarityTransform Q A) = 0 :=
    funext fun j ↦ similarityTransform_zero_succ_of_isHermitian hA hq₀ hq_orth hQ hAv j
  simp [hb]

/-- Every unitary matrix `U ∈ unitaryGroup ι 𝕜` is invertible with `U⁻¹ = Uᴴ`. -/
theorem inv_eq_conjTranspose_of_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι 𝕜} (hU : U ∈ Matrix.unitaryGroup ι 𝕜) :
    IsUnit U ∧ U⁻¹ = Uᴴ := by
  have hmul : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hmul' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  exact ⟨IsUnit.of_mul_eq_one Uᴴ hmul, Matrix.inv_eq_left_inv hmul'⟩

/-- Columns `j.succ` of any unitary matrix `U` on `Fin (m + 1)` are orthogonal to column `0`. -/
theorem unitary_col_zero_orth_succ {U : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    {v : Fin (m + 1) → 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin (m + 1)) 𝕜)
    (hu₀ : ∀ i, U i 0 = v i) (j : Fin m) :
    star v ⬝ᵥ (fun i ↦ U i j.succ) = 0 := by
  have hmul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h0j := congr_fun (congr_fun hmul 0) j.succ
  rw [Matrix.mul_apply, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm] at h0j
  simpa [dotProduct, Matrix.conjTranspose_apply, hu₀] using h0j

/-- Conjugating a Hermitian matrix `A` by a unitary matrix `U` preserves `IsHermitian`. -/
theorem isHermitian_similarityTransform_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U A : Matrix ι ι 𝕜} (hU : U ∈ Matrix.unitaryGroup ι 𝕜) (hA : A.IsHermitian) :
    (similarityTransform U A).IsHermitian := by
  rw [similarityTransform_def, (inv_eq_conjTranspose_of_mem_unitaryGroup hU).2]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

/-- Under unitary similarity transformation of a Hermitian matrix `A`, the deflated block `B₂` is
also Hermitian. -/
theorem isHermitian_lowerRightBlock_similarityTransform_unitary
    {U A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin (m + 1)) 𝕜) (hA : A.IsHermitian) :
    (lowerRightBlock (similarityTransform U A)).IsHermitian :=
  isHermitian_lowerRightBlock (isHermitian_similarityTransform_unitary hU hA)

/-- Sorted list of eigenvalue moduli (with algebraic multiplicity) of a square matrix over `𝕜`. -/
noncomputable def sortedEigenvalueModuli {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) : List ℝ :=
  (M.charpoly.roots.map fun z ↦ ‖z‖).sort (· ≤ ·)

/-- Smallest eigenvalue modulus `min |Σ(M)|` of a matrix `M`. -/
noncomputable def minAbsEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) : ℝ :=
  (sortedEigenvalueModuli M).headD 0

/-- Second smallest eigenvalue modulus `|a(M)|` (counting multiplicity) of a matrix `M`. -/
noncomputable def secondMinAbsEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) : ℝ :=
  (sortedEigenvalueModuli M).getD 1 0

/-- Largest eigenvalue modulus `|ρ(M)| = max |Σ(M)|` of a matrix `M`. -/
noncomputable def maxAbsEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) : ℝ :=
  (sortedEigenvalueModuli M).getLastD 0

/-- Spectral condition number `κ(M) = max |Σ(M)| / min |Σ(M)|`. -/
noncomputable def spectralCondNumber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι 𝕜) : ℝ :=
  maxAbsEigenvalue M / minAbsEigenvalue M

private lemma sortedEigenvalueModuli_length_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) :
    (sortedEigenvalueModuli M).length = Fintype.card ι := by
  simp [sortedEigenvalueModuli, hM.roots_charpoly_eq_eigenvalues]

private lemma mem_sortedEigenvalueModuli_iff_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) (r : ℝ) :
    r ∈ sortedEigenvalueModuli M ↔ r ∈ abs '' spectrum ℝ M := by
  rw [sortedEigenvalueModuli, Multiset.mem_sort, hM.roots_charpoly_eq_eigenvalues,
    hM.spectrum_real_eq_range_eigenvalues]
  simp

/-- For a Hermitian matrix on a nonempty index type, `minAbsEigenvalue M` is the least element of
`abs '' spectrum ℝ M`. -/
theorem isLeast_minAbsEigenvalue_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) :
    IsLeast (abs '' spectrum ℝ M) (minAbsEigenvalue M) := by
  have hlen : 0 < (sortedEigenvalueModuli M).length := by
    rw [sortedEigenvalueModuli_length_of_isHermitian hM]
    exact Fintype.card_pos
  have hne : sortedEigenvalueModuli M ≠ [] := List.ne_nil_of_length_pos hlen
  have hsort : (sortedEigenvalueModuli M).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort _ (· ≤ ·)
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have hhead : minAbsEigenvalue M = a := by simp [minAbsEigenvalue, hl]
  rw [hhead]
  refine ⟨(mem_sortedEigenvalueModuli_iff_of_isHermitian hM a).mp (by simp [hl]), ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have hmem : |μ| ∈ a :: l := by
    rw [← hl, mem_sortedEigenvalueModuli_iff_of_isHermitian hM]
    exact ⟨μ, hμ, rfl⟩
  rw [hl, List.pairwise_cons] at hsort
  rcases List.mem_cons.mp hmem with rfl | htl
  · exact le_rfl
  · exact hsort.1 _ htl

/-- For a Hermitian matrix on a nonempty index type, `maxAbsEigenvalue M` is the greatest element
of `abs '' spectrum ℝ M`. -/
theorem isGreatest_maxAbsEigenvalue_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι 𝕜} (hM : M.IsHermitian) :
    IsGreatest (abs '' spectrum ℝ M) (maxAbsEigenvalue M) := by
  have hlen : 0 < (sortedEigenvalueModuli M).length := by
    rw [sortedEigenvalueModuli_length_of_isHermitian hM]
    exact Fintype.card_pos
  have hne : sortedEigenvalueModuli M ≠ [] := List.ne_nil_of_length_pos hlen
  have hsort : (sortedEigenvalueModuli M).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort _ (· ≤ ·)
  have hl' : sortedEigenvalueModuli M =
      (sortedEigenvalueModuli M).dropLast ++ [(sortedEigenvalueModuli M).getLast hne] :=
    (List.dropLast_append_getLast hne).symm
  have hlast : maxAbsEigenvalue M = (sortedEigenvalueModuli M).getLast hne := by
    rw [maxAbsEigenvalue]
    conv_lhs => rw [hl']
    simp
  rw [hlast]
  refine ⟨(mem_sortedEigenvalueModuli_iff_of_isHermitian hM _).mp (List.getLast_mem hne), ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have hmem : |μ| ∈ sortedEigenvalueModuli M :=
    (mem_sortedEigenvalueModuli_iff_of_isHermitian hM |μ|).mpr ⟨μ, hμ, rfl⟩
  rw [hl'] at hmem hsort
  rcases List.mem_append.mp hmem with hmem' | hmem'
  · exact (List.pairwise_append.mp hsort).2.2 _ hmem' _ (List.mem_singleton_self _)
  · rw [List.mem_singleton.mp hmem']

/-- Unitary deflation at an eigenvalue achieving `min |Σ(A)|` yields
`min |Σ(B₂)| = |a(A)|`, `max |Σ(B₂)| = |ρ(A)|`, and `κ(B₂) = |ρ(A)| / |a(A)|`. -/
theorem spectralCondNumber_deflated_of_min [NeZero m]
    {U A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (m + 1)) 𝕜) (hA : A.IsHermitian)
    (hu₀ : ∀ i, U i 0 = v i) (hAv : A *ᵥ v = (lam : 𝕜) • v)
    (hmin : ∀ μ ∈ spectrum ℝ A, |lam| ≤ |μ|) :
    minAbsEigenvalue (lowerRightBlock (similarityTransform U A)) = secondMinAbsEigenvalue A ∧
      maxAbsEigenvalue (lowerRightBlock (similarityTransform U A)) = maxAbsEigenvalue A ∧
      spectralCondNumber (lowerRightBlock (similarityTransform U A)) =
        maxAbsEigenvalue A / secondMinAbsEigenvalue A := by
  let B₂ := lowerRightBlock (similarityTransform U A)
  have hU_unit := (inv_eq_conjTranspose_of_mem_unitaryGroup hU).1
  have hB₂ : B₂.IsHermitian := isHermitian_lowerRightBlock_similarityTransform_unitary hU hA
  have hchar := charpoly_eq_mul_deflated_charpoly hu₀ hU_unit hAv
  have hroots :
      A.charpoly.roots.map (fun z ↦ ‖z‖) =
        |lam| ::ₘ B₂.charpoly.roots.map (fun z ↦ ‖z‖) := by
    rw [hchar, Polynomial.roots_mul (by rw [← hchar]; exact A.charpoly_monic.ne_zero),
      Polynomial.roots_X_sub_C, Multiset.map_add, Multiset.map_singleton, RCLike.norm_ofReal,
      Multiset.singleton_add]
  have hsortL : (sortedEigenvalueModuli B₂).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort _ (· ≤ ·)
  have hleL : ∀ r ∈ sortedEigenvalueModuli B₂, |lam| ≤ r := by
    intro r hr
    obtain ⟨μ, hμ, rfl⟩ := (mem_sortedEigenvalueModuli_iff_of_isHermitian hB₂ r).mp hr
    exact hmin μ (by rw [spectrum_real_eq_insert_deflated hu₀ hU_unit hAv]; exact Or.inr hμ)
  have hcons_sort : (|lam| :: sortedEigenvalueModuli B₂).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨hleL, hsortL⟩
  have hperm : (sortedEigenvalueModuli A).Perm (|lam| :: sortedEigenvalueModuli B₂) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.cons_coe, sortedEigenvalueModuli, sortedEigenvalueModuli,
      Multiset.sort_eq, Multiset.sort_eq, hroots]
  have hEq : sortedEigenvalueModuli A = |lam| :: sortedEigenvalueModuli B₂ :=
    hperm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) (Multiset.pairwise_sort _ (· ≤ ·)) hcons_sort
  have hne : sortedEigenvalueModuli B₂ ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [sortedEigenvalueModuli_length_of_isHermitian hB₂, Fintype.card_fin]
    exact NeZero.pos m
  obtain ⟨b, tl, hbtl⟩ := List.exists_cons_of_ne_nil hne
  have hmin_eq : minAbsEigenvalue B₂ = secondMinAbsEigenvalue A := by
    simp [minAbsEigenvalue, secondMinAbsEigenvalue, hEq, hbtl]
  have hmax_eq : maxAbsEigenvalue B₂ = maxAbsEigenvalue A := by
    simp [maxAbsEigenvalue, hEq, hbtl]
  refine ⟨hmin_eq, hmax_eq, ?_⟩
  change spectralCondNumber B₂ = maxAbsEigenvalue A / secondMinAbsEigenvalue A
  rw [spectralCondNumber, hmin_eq, hmax_eq]

/-- Unitary deflation at an eigenvalue achieving `max |Σ(A)|` yields
`min |Σ(B₂)| = min |Σ(A)|` and `κ(B₂) = max |Σ(B₂)| / min |Σ(A)|`. -/
theorem spectralCondNumber_deflated_of_max [NeZero m]
    {U A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin (m + 1)) 𝕜) (hA : A.IsHermitian)
    (hu₀ : ∀ i, U i 0 = v i) (hAv : A *ᵥ v = (lam : 𝕜) • v)
    (hmax : ∀ μ ∈ spectrum ℝ A, |μ| ≤ |lam|) :
    minAbsEigenvalue (lowerRightBlock (similarityTransform U A)) = minAbsEigenvalue A ∧
      spectralCondNumber (lowerRightBlock (similarityTransform U A)) =
        maxAbsEigenvalue (lowerRightBlock (similarityTransform U A)) / minAbsEigenvalue A := by
  let B₂ := lowerRightBlock (similarityTransform U A)
  have hU_unit := (inv_eq_conjTranspose_of_mem_unitaryGroup hU).1
  have hB₂ : B₂.IsHermitian := isHermitian_lowerRightBlock_similarityTransform_unitary hU hA
  have hchar := charpoly_eq_mul_deflated_charpoly hu₀ hU_unit hAv
  have hroots :
      A.charpoly.roots.map (fun z ↦ ‖z‖) =
        |lam| ::ₘ B₂.charpoly.roots.map (fun z ↦ ‖z‖) := by
    rw [hchar, Polynomial.roots_mul (by rw [← hchar]; exact A.charpoly_monic.ne_zero),
      Polynomial.roots_X_sub_C, Multiset.map_add, Multiset.map_singleton, RCLike.norm_ofReal,
      Multiset.singleton_add]
  have hsortL : (sortedEigenvalueModuli B₂).Pairwise (· ≤ ·) :=
    Multiset.pairwise_sort _ (· ≤ ·)
  have hleL : ∀ r ∈ sortedEigenvalueModuli B₂, r ≤ |lam| := by
    intro r hr
    obtain ⟨μ, hμ, rfl⟩ := (mem_sortedEigenvalueModuli_iff_of_isHermitian hB₂ r).mp hr
    exact hmax μ (by rw [spectrum_real_eq_insert_deflated hu₀ hU_unit hAv]; exact Or.inr hμ)
  have happ_sort : (sortedEigenvalueModuli B₂ ++ [|lam|]).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨hsortL, List.pairwise_singleton _ _,
      fun r hr _ hs ↦ List.mem_singleton.mp hs ▸ hleL r hr⟩
  have hperm : (sortedEigenvalueModuli A).Perm (sortedEigenvalueModuli B₂ ++ [|lam|]) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, sortedEigenvalueModuli, sortedEigenvalueModuli,
      Multiset.sort_eq, Multiset.sort_eq, hroots, Multiset.coe_singleton, ← Multiset.singleton_add,
      add_comm]
  have hEq : sortedEigenvalueModuli A = sortedEigenvalueModuli B₂ ++ [|lam|] :=
    hperm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm) (Multiset.pairwise_sort _ (· ≤ ·)) happ_sort
  have hne : sortedEigenvalueModuli B₂ ≠ [] := by
    apply List.ne_nil_of_length_pos
    rw [sortedEigenvalueModuli_length_of_isHermitian hB₂, Fintype.card_fin]
    exact NeZero.pos m
  obtain ⟨b, tl, hbtl⟩ := List.exists_cons_of_ne_nil hne
  have hmin_eq : minAbsEigenvalue B₂ = minAbsEigenvalue A := by
    simp [minAbsEigenvalue, hEq, hbtl]
  refine ⟨hmin_eq, ?_⟩
  change spectralCondNumber B₂ = maxAbsEigenvalue B₂ / minAbsEigenvalue A
  rw [spectralCondNumber, hmin_eq]

/-- For any square matrix `M` over a field `K`, `HasEigenvalue (Matrix.toLin' M) μ` coincides with
membership in `spectrum K M`. -/
theorem hasEigenvalue_toLin'_iff_mem_spectrum {K : Type*} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (μ : K) :
    Module.End.HasEigenvalue (Matrix.toLin' M) μ ↔ μ ∈ spectrum K M := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum]
  exact Set.ext_iff.mp (AlgEquiv.spectrum_eq Matrix.toLinAlgEquiv' M) μ

/-- If a real Hermitian `(m + 1) × (m + 1)` matrix `H` has characteristic polynomial
`H.charpoly = (X - C c) * B₂.charpoly`, then `B₂.charpoly` splits into linear factors over `ℝ`,
every complex eigenvalue of `B₂` is real, and `spectrum ℝ H = insert c (spectrum ℝ B₂)`. -/
theorem splits_and_spectrum_of_isHermitian_charpoly_factor
    {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hH : H.IsHermitian) {c : ℝ} {B₂ : Matrix (Fin m) (Fin m) ℝ}
    (hchar : H.charpoly = (Polynomial.X - Polynomial.C c) * B₂.charpoly) :
    B₂.charpoly.Splits ∧
      spectrum ℂ (B₂.map (algebraMap ℝ ℂ)) = algebraMap ℝ ℂ '' spectrum ℝ B₂ ∧
      spectrum ℝ H = insert c (spectrum ℝ B₂) := by
  have hprod_ne : (Polynomial.X - Polynomial.C c) * B₂.charpoly ≠ 0 :=
    hchar ▸ H.charpoly_monic.ne_zero
  have hroots_eq : H.charpoly.roots = {c} + B₂.charpoly.roots := by
    rw [hchar, Polynomial.roots_mul hprod_ne, Polynomial.roots_X_sub_C]
  have hH_card : H.charpoly.roots.card = m + 1 := by
    rw [hH.roots_charpoly_eq_eigenvalues, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_fin]
  have hB₂_card : B₂.charpoly.roots.card = m := by
    have hc : H.charpoly.roots.card = 1 + B₂.charpoly.roots.card := by
      rw [hroots_eq, Multiset.card_add, Multiset.card_singleton]
    omega
  have hSplits : B₂.charpoly.Splits := by
    rw [Polynomial.splits_iff_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact hB₂_card
  refine ⟨hSplits, ?_, ?_⟩
  · ext z
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Polynomial.mem_roots (B₂.map (algebraMap ℝ ℂ)).charpoly_monic.ne_zero,
      Matrix.charpoly_map, hSplits.roots_map (algebraMap ℝ ℂ), Multiset.mem_map]
    simp only [Set.mem_image, Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Polynomial.mem_roots B₂.charpoly_monic.ne_zero]
  · ext μ
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Polynomial.mem_roots H.charpoly_monic.ne_zero, hroots_eq, Multiset.mem_add,
      Multiset.mem_singleton, Set.mem_insert_iff, Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Polynomial.mem_roots B₂.charpoly_monic.ne_zero]

/-- Under the hypotheses of `splits_and_spectrum_of_isHermitian_charpoly_factor`, if `c` is a
simple root of `H.charpoly`, then `spectrum ℝ B₂ = spectrum ℝ H \ {c}`. -/
theorem spectrum_eq_diff_of_isHermitian_charpoly_factor
    {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hH : H.IsHermitian) {c : ℝ} {B₂ : Matrix (Fin m) (Fin m) ℝ}
    (hchar : H.charpoly = (Polynomial.X - Polynomial.C c) * B₂.charpoly)
    (hsimple : Polynomial.rootMultiplicity c H.charpoly = 1) :
    spectrum ℝ B₂ = spectrum ℝ H \ {c} := by
  have hprod_ne : (Polynomial.X - Polynomial.C c) * B₂.charpoly ≠ 0 :=
    hchar ▸ H.charpoly_monic.ne_zero
  have hmul_rm :
      Polynomial.rootMultiplicity c H.charpoly =
        1 + Polynomial.rootMultiplicity c B₂.charpoly := by
    rw [hchar, Polynomial.rootMultiplicity_mul hprod_ne, Polynomial.rootMultiplicity_X_sub_C_self]
  have hrm : Polynomial.rootMultiplicity c B₂.charpoly = 0 := by omega
  have hnot_mem : c ∉ spectrum ℝ B₂ := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
      ← Polynomial.rootMultiplicity_pos B₂.charpoly_monic.ne_zero]
    omega
  rw [(splits_and_spectrum_of_isHermitian_charpoly_factor hH hchar).2.2]
  ext μ
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ ⟨Or.inr h, fun hμ ↦ hnot_mem (hμ ▸ h)⟩,
    fun ⟨h1, h2⟩ ↦ h1.resolve_left h2⟩

/-- Concrete `2 × 2` witness confirming that in the decoupled linear system `A u = f` (`u = Q x`,
`g = Q⁻¹ f`), `B₂⁻¹ g_{2:n}` equals the transformed tail `x_{2:n}` rather than the original
coordinate tail `u_{2:n}`. -/
theorem decoupled_original_tail_ne_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
    let Q : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then 1 else -1
    let v : Fin 2 → ℝ := ![1, 1]
    let u : Fin 2 → ℝ := ![1, 1]
    let f : Fin 2 → ℝ := ![1, 1]
    A.IsHermitian ∧ (∀ i, Q i 0 = v i) ∧
      (∀ j : Fin 1, star v ⬝ᵥ (fun i ↦ Q i j.succ) = 0) ∧
      IsUnit Q ∧ A *ᵥ v = (1 : ℝ) • v ∧ A *ᵥ u = f ∧
      IsUnit (lowerRightBlock (similarityTransform Q A)) ∧
      u ∘ Fin.succ ≠
        (lowerRightBlock (similarityTransform Q A))⁻¹ *ᵥ ((Q⁻¹ *ᵥ f) ∘ Fin.succ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
  let Q : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then 1 else if i = 0 then 1 else -1
  let Qinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if j = 0 then 1 / 2 else if i = 0 then 1 / 2 else -(1 / 2)
  have hQQinv : Q * Qinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hQinvQ : Qinv * Q = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ_unit : IsUnit Q := IsUnit.of_mul_eq_one Qinv hQQinv
  have hQ_inv_eq : Q⁻¹ = Qinv := Matrix.inv_eq_left_inv hQinvQ
  have hB₂_eq : lowerRightBlock (similarityTransform Q A) = Matrix.of fun _ _ ↦ (3 : ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    rw [lowerRightBlock_apply, similarityTransform_def, hQ_inv_eq]
    simp [Q, Qinv, A, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨?_, ?_, ?_, hQ_unit, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [A]
  · intro i; fin_cases i <;> rfl
  · intro j; fin_cases j; norm_num [Q, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [hB₂_eq]
    exact IsUnit.of_mul_eq_one (Matrix.of fun _ _ ↦ (1 / 3 : ℝ))
      (by ext i j; fin_cases i; fin_cases j; norm_num [Matrix.mul_apply])
  · intro h
    have h0 := congr_fun h 0
    have hgf : ((Q⁻¹ *ᵥ ![1, 1]) ∘ Fin.succ) = 0 := by
      ext j
      fin_cases j
      rw [Function.comp_apply, Pi.zero_apply, hQ_inv_eq, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
      simp [Qinv]
    rw [hgf, Matrix.mulVec_zero] at h0
    simp at h0

end Deflation

/-! ### 3. Explicit sparse Hermitian change-of-basis matrix `Q(v)` -/

section HermitianBasisMatrix

/-- Explicit sparse bordered change-of-basis matrix `Q(v)` on `Fin (m + 1)` with first column `v`,
first row `star v` (when `star (v 0) = v 0`), and lower-right diagonal block `-v 0 • 1`. -/
def hermitianBasisMatrix {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (v : Fin (m + 1) → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    Fin.cases (v i)
      (fun j' ↦ Fin.cases (star (v j'.succ))
        (fun i' ↦ if i' = j' then -v 0 else 0) i) j

theorem hermitianBasisMatrix_def {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (v : Fin (m + 1) → R) :
    hermitianBasisMatrix v =
      Matrix.of fun i j ↦
        Fin.cases (v i)
          (fun j' ↦ Fin.cases (star (v j'.succ))
            (fun i' ↦ if i' = j' then -v 0 else 0) i) j := by
  rfl

@[simp, grind =]
theorem hermitianBasisMatrix_col_zero {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (v : Fin (m + 1) → R) (i : Fin (m + 1)) :
    hermitianBasisMatrix v i 0 = v i := by
  rfl

@[simp, grind =]
theorem hermitianBasisMatrix_zero_succ {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (v : Fin (m + 1) → R) (j : Fin m) :
    hermitianBasisMatrix v 0 j.succ = star (v j.succ) := by
  rfl

@[simp, grind =]
theorem hermitianBasisMatrix_succ_succ {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (v : Fin (m + 1) → R) (i j : Fin m) :
    hermitianBasisMatrix v i.succ j.succ = if i = j then -v 0 else 0 := by
  rfl

/-- Column `j.succ` of `hermitianBasisMatrix v` equals `star (v j.succ) • e₀ - v 0 • e_{j.succ}`. -/
theorem hermitianBasisMatrix_col_succ {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (v : Fin (m + 1) → R) (j : Fin m) :
    (fun i ↦ hermitianBasisMatrix v i j.succ) =
      star (v j.succ) • Pi.single 0 1 - v 0 • Pi.single j.succ 1 := by
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp
  · by_cases hij : i' = j
    · subst hij
      simp
    · have hne : i'.succ ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
      simp [hij, hne]

@[simp, grind =]
theorem lowerRightBlock_hermitianBasisMatrix {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    (v : Fin (m + 1) → R) :
    lowerRightBlock (hermitianBasisMatrix v) = -(v 0 • (1 : Matrix (Fin m) (Fin m) R)) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- When `star (v 0) = v 0`, every column `j.succ` of `hermitianBasisMatrix v` is orthogonal to
`v`. -/
theorem hermitianBasisMatrix_orth_col_succ {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {v : Fin (m + 1) → R} (hv_real : star (v 0) = v 0) (j : Fin m) :
    star v ⬝ᵥ (fun i ↦ hermitianBasisMatrix v i j.succ) = 0 := by
  rw [hermitianBasisMatrix_col_succ, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_single_one, dotProduct_single_one, Pi.star_apply, Pi.star_apply, hv_real]
  simp only [smul_eq_mul]
  ring

/-- Phase-normalization helper: if `v 0 ≠ 0` has nonzero imaginary part, rescaling `v` by
`star (v 0)` yields a nonzero real first entry while preserving eigenpair equations. -/
theorem phase_rescale_first_entry {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : 𝕜}
    (hv₀ : v 0 ≠ 0) (hAv : A *ᵥ v = lam • v) :
    (star (v 0) • v) 0 ≠ 0 ∧ star ((star (v 0) • v) 0) = (star (v 0) • v) 0 ∧
      A *ᵥ (star (v 0) • v) = lam • (star (v 0) • v) := by
  refine ⟨mul_ne_zero (star_ne_zero.mpr hv₀) hv₀, ?_, ?_⟩
  · simp [mul_comm]
  · rw [Matrix.mulVec_smul, hAv, smul_comm]

/-- `hermitianBasisMatrix v` is Hermitian whenever `v 0` is self-adjoint (`star (v 0) = v 0`). -/
theorem isHermitian_hermitianBasisMatrix {R : Type*} [Ring R] [StarRing R] {m : ℕ}
    {v : Fin (m + 1) → R} (hv_real : star (v 0) = v 0) :
    (hermitianBasisMatrix v).IsHermitian := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simpa [Matrix.conjTranspose_apply] using hv_real
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · by_cases hij : i' = j'
    · subst hij
      simp [Matrix.conjTranspose_apply, hv_real]
    · have hji : j' ≠ i' := Ne.symm hij
      simp [Matrix.conjTranspose_apply, hij, hji]

/-- Schur-complement determinant formula for `hermitianBasisMatrix v`. -/
theorem det_hermitianBasisMatrix_schur {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) :
    (hermitianBasisMatrix v).det =
      (v 0 + (v 0)⁻¹ * ∑ j : Fin m, (‖v j.succ‖ ^ 2 : 𝕜)) * (-v 0) ^ m := by
  let E : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜 :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases ((v 0)⁻¹ * v i'.succ) (fun j' ↦ if i' = j' then 1 else 0) j) i
  have hE_tri : E.IsLowerTriangular := by
    intro i j hij
    have hlt : i.1 < j.1 := hij
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hlt (lt_irrefl 0)
      · rfl
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp at hlt
      · have hne : i' ≠ j' := fun h ↦ by
          subst h
          exact absurd hlt (lt_irrefl _)
        simp [E, hne]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular E hE_tri]
    refine Finset.prod_eq_one fun i _ ↦ Fin.cases rfl (fun i' ↦ ?_) i
    simp [E]
  have hQE_col : ∀ i : Fin m, (hermitianBasisMatrix v * E) i.succ 0 = 0 := fun i ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hsum :
        ∑ k : Fin m, hermitianBasisMatrix v i.succ k.succ * E k.succ 0 =
          (-v 0) * ((v 0)⁻¹ * v i.succ) := by
      rw [Finset.sum_eq_single i]
      · simp [E]
      · intro k _ hki
        simp [Ne.symm hki]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    simp [E, neg_mul, mul_inv_cancel_left₀ hv₀]
  have hQE_00 :
      (hermitianBasisMatrix v * E) 0 0 =
        v 0 + (v 0)⁻¹ * ∑ j : Fin m, (‖v j.succ‖ ^ 2 : 𝕜) := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [hermitianBasisMatrix_col_zero, E, Matrix.of_apply, Fin.cases_zero, mul_one,
      hermitianBasisMatrix_zero_succ, Fin.cases_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul]
  have hQE_sub :
      lowerRightBlock (hermitianBasisMatrix v * E) = Matrix.diagonal fun _ : Fin m ↦ -v 0 := by
    ext i j
    rw [lowerRightBlock_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [hermitianBasisMatrix_col_zero, E, Matrix.of_apply, Fin.cases_zero, mul_zero,
      zero_add, hermitianBasisMatrix_succ_succ, Fin.cases_succ, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hki
      simp [Ne.symm hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  calc
    (hermitianBasisMatrix v).det = (hermitianBasisMatrix v * E).det := by
      rw [Matrix.det_mul, hE_det, mul_one]
    _ = (v 0 + (v 0)⁻¹ * ∑ j : Fin m, (‖v j.succ‖ ^ 2 : 𝕜)) * (-v 0) ^ m := by
      rw [det_eq_zero_zero_mul_det_lowerRightBlock _ hQE_col, hQE_00, hQE_sub,
        Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Compact Euclidean-norm determinant formula for `hermitianBasisMatrix v` when `v 0` is real
and nonzero. -/
theorem det_hermitianBasisMatrix {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (hv_real : star (v 0) = v 0) :
    (hermitianBasisMatrix v).det =
      (-v 0) ^ m * (v 0)⁻¹ * (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) := by
  rw [det_hermitianBasisMatrix_schur hv₀]
  have hv0_sq : v 0 * v 0 = (‖v 0‖ ^ 2 : 𝕜) := by
    calc
      v 0 * v 0 = star (v 0) * v 0 := by rw [hv_real]
      _ = (‖v 0‖ ^ 2 : 𝕜) := by rw [RCLike.star_def, RCLike.conj_mul]
  have hnorm :
      (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) =
        (‖v 0‖ ^ 2 : 𝕜) + ∑ j : Fin m, (‖v j.succ‖ ^ 2 : 𝕜) := by
    rw [← RCLike.ofReal_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp [RCLike.ofReal_pow]
  rw [hnorm, ← hv0_sq]
  calc
    (v 0 + (v 0)⁻¹ * ∑ j : Fin m, (‖v j.succ‖ ^ 2 : 𝕜)) * (-v 0) ^ m
        = (v 0)⁻¹ * (v 0 * v 0 + ∑ j : Fin m, (‖v j.succ‖ ^ 2 : 𝕜)) * (-v 0) ^ m := by
          rw [mul_add, inv_mul_cancel_left₀ hv₀]
    _ = (-v 0) ^ m * (v 0)⁻¹ * (v 0 * v 0 + ∑ j : Fin m, (‖v j.succ‖ ^ 2 : 𝕜)) := by ring

/-- `hermitianBasisMatrix v` is invertible whenever `v 0 ≠ 0` and `star (v 0) = v 0`. -/
theorem isUnit_hermitianBasisMatrix {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (hv_real : star (v 0) = v 0) :
    IsUnit (hermitianBasisMatrix v) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_hermitianBasisMatrix hv₀ hv_real]
  have hv_ne : v ≠ 0 := fun h ↦ hv₀ (by simp [h])
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr hv₀)) (inv_ne_zero hv₀))
    (norm_sq_cast_ne_zero hv_ne)

/-- Fast `O(n)` formula for entry `0` of `hermitianBasisMatrix v *ᵥ u`. -/
@[simp, grind =]
theorem hermitianBasisMatrix_mulVec_zero_of_star_eq {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    {v : Fin (m + 1) → R} (hv_real : star (v 0) = v 0) (u : Fin (m + 1) → R) :
    (hermitianBasisMatrix v *ᵥ u) 0 = star v ⬝ᵥ u := by
  rw [Matrix.mulVec, dotProduct, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [hv_real]

/-- Inner-product formula `(Q *ᵥ u) 0 = star v ⬝ᵥ u` over `RCLike`. -/
theorem hermitianBasisMatrix_mulVec_zero {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv_real : star (v 0) = v 0) (u : Fin (m + 1) → 𝕜) :
    (hermitianBasisMatrix v *ᵥ u) 0 = star v ⬝ᵥ u :=
  hermitianBasisMatrix_mulVec_zero_of_star_eq hv_real u

/-- Fast `O(n)` formula for entry `j.succ` of `hermitianBasisMatrix v *ᵥ u`. -/
@[simp, grind =]
theorem hermitianBasisMatrix_mulVec_succ {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    (v u : Fin (m + 1) → R) (j : Fin m) :
    (hermitianBasisMatrix v *ᵥ u) j.succ = u 0 * v j.succ - v 0 * u j.succ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hsum :
      ∑ k : Fin m, hermitianBasisMatrix v j.succ k.succ * u k.succ = -v 0 * u j.succ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Ne.symm hkj]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum, hermitianBasisMatrix_col_zero]
  ring

/-- Right-inverse verification for the compact inverse formula of `hermitianBasisMatrix v`. -/
theorem hermitianBasisMatrix_mul_compact_inv {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (hv_real : star (v 0) = v 0) :
    hermitianBasisMatrix v *
      (((v 0 * (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜))⁻¹ • Matrix.vecMulVec v (star v)) -
        Matrix.diagonal (Fin.cases 0 fun _ : Fin m ↦ (v 0)⁻¹)) = 1 := by
  have hv_ne : v ≠ 0 := fun h ↦ hv₀ (by simp [h])
  have hnsq_ne : (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) ≠ 0 := norm_sq_cast_ne_zero hv_ne
  have hprod_ne : v 0 * (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) ≠ 0 := mul_ne_zero hv₀ hnsq_ne
  have hQv : hermitianBasisMatrix v *ᵥ v = (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) • Pi.single 0 1 := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [hermitianBasisMatrix_mulVec_zero hv_real, star_dotProduct_self_eq_norm_sq]
    · simp [hermitianBasisMatrix_mulVec_succ]
  rw [Matrix.mul_sub, Matrix.mul_smul]
  have hmul_rank1 :
      hermitianBasisMatrix v * Matrix.vecMulVec v (star v) =
        Matrix.vecMulVec (hermitianBasisMatrix v *ᵥ v) (star v) := by
    ext i k
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
      mul_assoc]
  rw [hmul_rank1, hQv]
  ext i k
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.mul_diagonal]
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) k
  · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.star_apply, hv_real,
      Fin.cases_zero, mul_zero, sub_zero, Matrix.one_apply_eq]
    rw [mul_comm ((‖WithLp.toLp 2 v‖ ^ 2 : 𝕜)) (v 0), inv_mul_cancel₀ hprod_ne]
  · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.star_apply,
      hermitianBasisMatrix_zero_succ, Fin.cases_succ,
      Matrix.one_apply_ne (Fin.succ_ne_zero j').symm]
    rw [mul_inv_rev]
    calc
      (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜)⁻¹ * (v 0)⁻¹ * ((‖WithLp.toLp 2 v‖ ^ 2 : 𝕜) * star (v j'.succ)) -
          star (v j'.succ) * (v 0)⁻¹
          = ((‖WithLp.toLp 2 v‖ ^ 2 : 𝕜)⁻¹ * (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜)) *
              (star (v j'.succ) * (v 0)⁻¹) - star (v j'.succ) * (v 0)⁻¹ := by ring
      _ = 0 := by rw [inv_mul_cancel₀ hnsq_ne, one_mul, sub_self]
  · simp [Matrix.one_apply_ne (Fin.succ_ne_zero i')]
  · by_cases hij : i' = j'
    · subst hij
      simp [mul_inv_cancel₀ hv₀]
    · have hne : i'.succ ≠ j'.succ := fun h ↦ hij (Fin.succ_inj.mp h)
      simp [hij, Matrix.one_apply_ne hne]

/-- Left-inverse verification for the compact inverse formula of `hermitianBasisMatrix v`. -/
theorem compact_inv_mul_hermitianBasisMatrix {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (hv_real : star (v 0) = v 0) :
    (((v 0 * (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜))⁻¹ • Matrix.vecMulVec v (star v)) -
        Matrix.diagonal (Fin.cases 0 fun _ : Fin m ↦ (v 0)⁻¹)) *
      hermitianBasisMatrix v = 1 :=
  mul_eq_one_comm.mp (hermitianBasisMatrix_mul_compact_inv hv₀ hv_real)

/-- Exact compact inverse formula `(Q(v))⁻¹ = (v 0 * ‖v‖²)⁻¹ • (v ⊗ v†) - diag(0, (v 0)⁻¹)`. -/
theorem inv_hermitianBasisMatrix {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (hv_real : star (v 0) = v 0) :
    (hermitianBasisMatrix v)⁻¹ =
      ((v 0 * (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜))⁻¹ • Matrix.vecMulVec v (star v)) -
        Matrix.diagonal (Fin.cases 0 fun _ : Fin m ↦ (v 0)⁻¹) :=
  Matrix.inv_eq_right_inv (hermitianBasisMatrix_mul_compact_inv hv₀ hv_real)

/-- Fast `O(n)` matrix-vector action of `(hermitianBasisMatrix v)⁻¹`. -/
theorem inv_hermitianBasisMatrix_mulVec {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {v : Fin (m + 1) → 𝕜} (hv₀ : v 0 ≠ 0) (hv_real : star (v 0) = v 0)
    (u : Fin (m + 1) → 𝕜) :
    (hermitianBasisMatrix v)⁻¹ *ᵥ u =
      (v 0)⁻¹ • (((star v ⬝ᵥ u) / (‖WithLp.toLp 2 v‖ ^ 2 : 𝕜)) • v -
        Fin.cases 0 (u ∘ Fin.succ)) := by
  rw [inv_hermitianBasisMatrix hv₀ hv_real, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  ext i
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Matrix.mulVec_diagonal]
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp [div_eq_mul_inv, mul_inv_rev]
    ring

/-- Index-swap and phase-normalization theorem covering arbitrary nonzero eigenvectors `v`
(including `v 0 = 0` and complex `v 0`): choosing `i₀` with `v i₀ ≠ 0`, the transposition
`σ = Equiv.swap 0 i₀` and rescaled permuted eigenvector `w = star (v i₀) • (v ∘ σ)` satisfy
`w 0 ≠ 0`, `star (w 0) = w 0`, and Hermitian invertible block-diagonalization of
`A.submatrix σ σ` by `hermitianBasisMatrix w`. -/
theorem exists_swap_hermitianBasisMatrix_deflation {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜} {v : Fin (m + 1) → 𝕜} {lam : 𝕜}
    (hA : A.IsHermitian) (hv : v ≠ 0) (hAv : A *ᵥ v = lam • v) :
    ∃ (σ : Equiv.Perm (Fin (m + 1))) (w : Fin (m + 1) → 𝕜),
      w 0 ≠ 0 ∧ star (w 0) = w 0 ∧
      (hermitianBasisMatrix w).IsHermitian ∧ IsUnit (hermitianBasisMatrix w) ∧
      (A.submatrix σ σ).IsHermitian ∧ (A.submatrix σ σ) *ᵥ w = lam • w ∧
      similarityTransform (hermitianBasisMatrix w) (A.submatrix σ σ) =
        blockDiagScalar lam (lowerRightBlock (similarityTransform (hermitianBasisMatrix w)
          (A.submatrix σ σ))) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hi₀' : v i₀ ≠ 0 := hi₀
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  let w : Fin (m + 1) → 𝕜 := star (v i₀) • (v ∘ σ)
  have hw_eq : w = star ((v ∘ σ) 0) • (v ∘ σ) := by simp [w, σ]
  have hAσ : (A.submatrix σ σ).IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hA.eq (σ i)) (σ j)
  have hAvσ : (A.submatrix σ σ) *ᵥ (v ∘ σ) = lam • (v ∘ σ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Equiv.sum_comp σ fun j ↦ A (σ i) j * v j]
    simpa [Matrix.mulVec, dotProduct] using congr_fun hAv (σ i)
  have hpr := phase_rescale_first_entry (by simpa [σ] using hi₀') hAvσ
  have hw0 : w 0 ≠ 0 := by rw [hw_eq]; exact hpr.1
  have hw_real : star (w 0) = w 0 := by rw [hw_eq]; exact hpr.2.1
  have hw_eig : (A.submatrix σ σ) *ᵥ w = lam • w := by rw [hw_eq]; exact hpr.2.2
  have hQ_herm : (hermitianBasisMatrix w).IsHermitian := isHermitian_hermitianBasisMatrix hw_real
  have hQ_unit : IsUnit (hermitianBasisMatrix w) := isUnit_hermitianBasisMatrix hw0 hw_real
  refine ⟨σ, w, hw0, hw_real, hQ_herm, hQ_unit, hAσ, hw_eig, ?_⟩
  exact similarityTransform_eq_blockDiagScalar_of_isHermitian hAσ
    (hermitianBasisMatrix_col_zero w) (fun j ↦ hermitianBasisMatrix_orth_col_succ hw_real j)
    hQ_unit hw_eig

end HermitianBasisMatrix

end Papers.arxiv_2407_06834
