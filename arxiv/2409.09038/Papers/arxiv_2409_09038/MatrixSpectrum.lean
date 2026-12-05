module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Rane, "Joint spectrum of matrix and
   operator tuples on spaces over bi complex numbers", arXiv:2409.09038 (v1),
   https://arxiv.org/abs/2409.09038v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Multicomplex.Conjugation
public import PaperLib.Algebra.Multicomplex.Defs
public import PaperLib.Algebra.Multicomplex.Idempotent
public import PaperLib.Algebra.Multicomplex.Perplex
public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.RingTheory.Artinian.Module
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Joint Eigenvalues and Spectral Radius of Bicomplex Matrix Tuples

This module formalizes Section 2 of Akshay Rane, "Joint spectrum of matrix and operator tuples
on spaces over bi complex numbers" (`arXiv:2409.09038v1`), covering the idempotent decomposition of
bicomplex matrices, the characterization and nonemptiness/unboundedness of the joint point
spectrum of commuting bicomplex matrix tuples, the restricted spectrum, simultaneous bicomplex
unitary upper-triangularization, and the $\ell^p$ geometric spectral radius inequality.

## Main declarations

- `Papers.arxiv_2409_09038.projMatrix₀`, `Papers.arxiv_2409_09038.projMatrix₁`,
  `Papers.arxiv_2409_09038.liftMatrix`, `Papers.arxiv_2409_09038.bcConjTranspose`,
  `Papers.arxiv_2409_09038.IsBicomplexUnitary`: canonical idempotent matrix projections,
  reconstruction, total-conjugate transpose, and bicomplex unitarity.
- `Papers.arxiv_2409_09038.projVec₀`, `Papers.arxiv_2409_09038.projVec₁`,
  `Papers.arxiv_2409_09038.liftVec`: canonical idempotent vector and tuple projections and
  reconstruction.
- `Papers.arxiv_2409_09038.complexMatrixJointPointSpectrum`,
  `Papers.arxiv_2409_09038.bcMatrixJointPointSpectrum`: joint point spectrum of complex and
  bicomplex matrix tuples.
- `Papers.arxiv_2409_09038.bcMatrixJointPointSpectrum_eq_union`,
  `Papers.arxiv_2409_09038.bcMatrixJointPointSpectrum_eq_idem_union`: idempotent union
  characterization of the bicomplex joint point spectrum.
- `Papers.arxiv_2409_09038.commute_tuple_iff_projMatrix`,
  `Papers.arxiv_2409_09038.complexMatrixJointPointSpectrum_nonempty_of_commute`,
  `Papers.arxiv_2409_09038.bcMatrixJointPointSpectrum_nonempty_of_commute`,
  `Papers.arxiv_2409_09038.bcMatrixJointPointSpectrum_unbounded`: commutativity splitting,
  nonemptiness, and unboundedness of the joint point spectrum.
- `Papers.arxiv_2409_09038.bcMatrixRestrictedSpectrum`,
  `Papers.arxiv_2409_09038.exists_isBicomplexUnitary_forall_isUpperTriangular_of_commute`,
  `Papers.arxiv_2409_09038.bcMatrixRestrictedSpectrum_eq_range_diag_pair`,
  `Papers.arxiv_2409_09038.exists_not_bcMatrixRestrictedSpectrum_eq_range_diag`: restricted
  spectrum, simultaneous bicomplex unitary upper-triangularization, and the diagonal-set inclusion.
- `Papers.arxiv_2409_09038.vecLpNorm`, `Papers.arxiv_2409_09038.bcTupleNorm`,
  `Papers.arxiv_2409_09038.tupleOpNorm`, `Papers.arxiv_2409_09038.bcTupleOpNorm`,
  `Papers.arxiv_2409_09038.complexTupleSpectralRadius`,
  `Papers.arxiv_2409_09038.bcSpectralRadius`,
  `Papers.arxiv_2409_09038.bcSpectralRadius_le_bcTupleOpNorm`: $\ell^p$ norms, geometric
  spectral radius, and the spectral radius inequality.

## Source correspondence

Formalizes Section 2 ("Joint Eigenvalue of matrices") of `main.tex`
(`arXiv:2409.09038v1`):

- Joint point spectrum and Theorem 2.1: `bcMatrixJointPointSpectrum`,
  `bcMatrixJointPointSpectrum_eq_union`, `bcMatrixJointPointSpectrum_eq_idem_union`.
- Remark 2.2: `commute_tuple_iff_projMatrix`.
- Theorem 2.3: `bcMatrixJointPointSpectrum_nonempty_of_commute`.
- Remark 2.4: `bcMatrixJointPointSpectrum_unbounded`,
  `bcMatrixJointPointSpectrum_unbounded_euclid`.
- Definition 2.5: `bcMatrixRestrictedSpectrum`, `bcMatrixRestrictedSpectrum_eq_idem_sum`.
- Simultaneous bicomplex unitary triangularization:
  `exists_isBicomplexUnitary_forall_isUpperTriangular_of_commute`,
  `diag_mem_bcMatrixRestrictedSpectrum_of_isUpperTriangular`,
  `bcMatrixRestrictedSpectrum_eq_range_diag_pair`.
- $\ell^p$ tuple norms, geometric spectral radius, and inequality: `vecLpNorm`, `bcTupleNorm`,
  `tupleOpNorm`, `bcTupleOpNorm`, `complexTupleSpectralRadius`, `bcSpectralRadius`,
  `bcSpectralRadius_mem_image`, `bcSpectralRadius_le_bcTupleOpNorm`.

## Formalization Notes

1. Simultaneous triangularization diagonal vs. restricted spectrum: the paper asserts that for a
   commuting tuple and bicomplex unitary `V = e₁ U' + e₂ U''`, the diagonal tuples of
   `V A_j V^*` equal `σ_{r,p}(A₁, …, A_m)`. Every diagonal tuple lies in `σ_{r,p}`, but for
   `d ≥ 2` the diagonal has at most `d` tuples whereas `σ_{r,p}` equals the Cartesian pairing of
   all diagonal tuples of the two complex components and can contain up to `d²` elements
   (`exists_not_bcMatrixRestrictedSpectrum_eq_range_diag`).
2. Missing exponent in the complex tuple operator norm: the paper's expressions for `‖T₁‖_p`
   and `‖T₂‖_p` omit the `p`-th power inside `∑ j, ‖A_j' x‖_p` (and `bcTupleNorm` /
   `bcTupleOpNorm` scale as `t^{1/2}` rather than `t`). Without the inner `p`-th power,
   `r_p(T) ≤ ‖T‖_p` fails for `1 × 1` scalar `4` at `p = 2` (`2 > √2`, witnessed by
   `exists_not_bcSpectralRadius_le_literal_opNorm`); with the repaired `‖A_j' x‖_p ^ p`,
   `bcSpectralRadius p A ≤ bcTupleOpNorm p A` holds for all `1 ≤ p`, `0 < d`, and commuting
   tuples (`bcSpectralRadius_le_bcTupleOpNorm`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2409_09038

open Matrix

/-! ### Idempotent Decomposition of Bicomplex Matrices and Vectors -/

section IdempotentDecomposition

/-- First complex idempotent component matrix `A'` via `Multicomplex.projℂ 1 0`. -/
def projMatrix₀ {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    Matrix (Fin d) (Fin d) ℂ :=
  A.map (Multicomplex.projℂ 1 0)

/-- Second complex idempotent component matrix `A''` via `Multicomplex.projℂ 1 1`. -/
def projMatrix₁ {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    Matrix (Fin d) (Fin d) ℂ :=
  A.map (Multicomplex.projℂ 1 1)

/-- Reconstruction of a bicomplex matrix `e₁ • C₀ + e₂ • C₁` from two complex matrices. -/
def liftMatrix {d : ℕ} (C₀ C₁ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) (Multicomplex ℝ 2) :=
  Multicomplex.canonIdem ℝ 1 0 • C₀.map (Multicomplex.complexToMulticomplex 1) +
    Multicomplex.canonIdem ℝ 1 1 • C₁.map (Multicomplex.complexToMulticomplex 1)

/-- Bicomplex conjugate transpose `A^*` formed by transposing `A` and applying `totalConj ℝ 2`. -/
def bcConjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    Matrix (Fin d) (Fin d) (Multicomplex ℝ 2) :=
  Aᵀ.map (Multicomplex.totalConj ℝ 2)

/-- First complex idempotent projection of a bicomplex vector or tuple. -/
def projVec₀ {d : ℕ} (x : Fin d → Multicomplex ℝ 2) : Fin d → ℂ :=
  fun i ↦ Multicomplex.projℂ 1 0 (x i)

/-- Second complex idempotent projection of a bicomplex vector or tuple. -/
def projVec₁ {d : ℕ} (x : Fin d → Multicomplex ℝ 2) : Fin d → ℂ :=
  fun i ↦ Multicomplex.projℂ 1 1 (x i)

/-- Reconstruction `x₀ e₁ + x₁ e₂` of a bicomplex vector or tuple from two complex vectors. -/
def liftVec {d : ℕ} (x₀ x₁ : Fin d → ℂ) : Fin d → Multicomplex ℝ 2 :=
  fun i ↦ x₀ i • Multicomplex.canonIdem ℝ 1 0 + x₁ i • Multicomplex.canonIdem ℝ 1 1

/-- Definitional expansion of `projMatrix₀`. -/
theorem projMatrix₀_def {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₀ A = A.map (Multicomplex.projℂ 1 0) := rfl

/-- Definitional expansion of `projMatrix₁`. -/
theorem projMatrix₁_def {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₁ A = A.map (Multicomplex.projℂ 1 1) := rfl

/-- Definitional expansion of `liftMatrix`. -/
theorem liftMatrix_def {d : ℕ} (C₀ C₁ : Matrix (Fin d) (Fin d) ℂ) :
    liftMatrix C₀ C₁ =
      Multicomplex.canonIdem ℝ 1 0 • C₀.map (Multicomplex.complexToMulticomplex 1) +
        Multicomplex.canonIdem ℝ 1 1 • C₁.map (Multicomplex.complexToMulticomplex 1) := rfl

/-- Definitional expansion of `bcConjTranspose`. -/
theorem bcConjTranspose_def {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    bcConjTranspose A = Aᵀ.map (Multicomplex.totalConj ℝ 2) := rfl

/-- Definitional expansion of `projVec₀`. -/
theorem projVec₀_def {d : ℕ} (x : Fin d → Multicomplex ℝ 2) :
    projVec₀ x = fun i ↦ Multicomplex.projℂ 1 0 (x i) := rfl

/-- Definitional expansion of `projVec₁`. -/
theorem projVec₁_def {d : ℕ} (x : Fin d → Multicomplex ℝ 2) :
    projVec₁ x = fun i ↦ Multicomplex.projℂ 1 1 (x i) := rfl

/-- Definitional expansion of `liftVec`. -/
theorem liftVec_def {d : ℕ} (x₀ x₁ : Fin d → ℂ) :
    liftVec x₀ x₁ =
      fun i ↦ x₀ i • Multicomplex.canonIdem ℝ 1 0 + x₁ i • Multicomplex.canonIdem ℝ 1 1 := rfl

@[simp, grind =]
theorem projMatrix₀_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) (i j : Fin d) :
    projMatrix₀ A i j = Multicomplex.projℂ 1 0 (A i j) := rfl

@[simp, grind =]
theorem projMatrix₁_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) (i j : Fin d) :
    projMatrix₁ A i j = Multicomplex.projℂ 1 1 (A i j) := rfl

@[simp, grind =]
theorem projVec₀_apply {d : ℕ} (x : Fin d → Multicomplex ℝ 2) (i : Fin d) :
    projVec₀ x i = Multicomplex.projℂ 1 0 (x i) := rfl

@[simp, grind =]
theorem projVec₁_apply {d : ℕ} (x : Fin d → Multicomplex ℝ 2) (i : Fin d) :
    projVec₁ x i = Multicomplex.projℂ 1 1 (x i) := rfl

@[simp, grind =]
theorem liftVec_apply {d : ℕ} (x₀ x₁ : Fin d → ℂ) (i : Fin d) :
    liftVec x₀ x₁ i =
      x₀ i • Multicomplex.canonIdem ℝ 1 0 + x₁ i • Multicomplex.canonIdem ℝ 1 1 := rfl

@[simp, grind =]
theorem bcConjTranspose_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (i j : Fin d) :
    bcConjTranspose A i j = Multicomplex.totalConj ℝ 2 (A j i) := rfl

@[simp] theorem projMatrix₀_zero {d : ℕ} :
    projMatrix₀ (0 : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) = 0 := by ext i j; simp

@[simp] theorem projMatrix₁_zero {d : ℕ} :
    projMatrix₁ (0 : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) = 0 := by ext i j; simp

@[simp] theorem projMatrix₀_one {d : ℕ} :
    projMatrix₀ (1 : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

@[simp] theorem projMatrix₁_one {d : ℕ} :
    projMatrix₁ (1 : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]

@[simp] theorem projMatrix₀_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₀ (A + B) = projMatrix₀ A + projMatrix₀ B := by ext i j; simp

@[simp] theorem projMatrix₁_add {d : ℕ} (A B : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₁ (A + B) = projMatrix₁ A + projMatrix₁ B := by ext i j; simp

@[simp] theorem projMatrix₀_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₀ (A - B) = projMatrix₀ A - projMatrix₀ B := by ext i j; simp

@[simp] theorem projMatrix₁_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₁ (A - B) = projMatrix₁ A - projMatrix₁ B := by ext i j; simp

@[simp] theorem projMatrix₀_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₀ (-A) = -projMatrix₀ A := by ext i j; simp

@[simp] theorem projMatrix₁_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₁ (-A) = -projMatrix₁ A := by ext i j; simp

@[simp] theorem projMatrix₀_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₀ (A * B) = projMatrix₀ A * projMatrix₀ B := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

@[simp] theorem projMatrix₁_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₁ (A * B) = projMatrix₁ A * projMatrix₁ B := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

@[simp] theorem projMatrix₀_smul {d : ℕ} (c : Multicomplex ℝ 2)
    (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₀ (c • A) = Multicomplex.projℂ 1 0 c • projMatrix₀ A := by
  ext i j; simp [smul_eq_mul]

@[simp] theorem projMatrix₁_smul {d : ℕ} (c : Multicomplex ℝ 2)
    (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₁ (c • A) = Multicomplex.projℂ 1 1 c • projMatrix₁ A := by
  ext i j; simp [smul_eq_mul]

@[simp] theorem projMatrix₀_bcConjTranspose {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₀ (bcConjTranspose A) = (projMatrix₀ A)ᴴ := by
  ext i j; simp [Multicomplex.projℂ_totalConj]

@[simp] theorem projMatrix₁_bcConjTranspose {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₁ (bcConjTranspose A) = (projMatrix₁ A)ᴴ := by
  ext i j; simp [Multicomplex.projℂ_totalConj]

@[simp] theorem projMatrix₀_liftMatrix {d : ℕ} (C₀ C₁ : Matrix (Fin d) (Fin d) ℂ) :
    projMatrix₀ (liftMatrix C₀ C₁) = C₀ := by
  ext i j; simp [liftMatrix_def, smul_eq_mul]

@[simp] theorem projMatrix₁_liftMatrix {d : ℕ} (C₀ C₁ : Matrix (Fin d) (Fin d) ℂ) :
    projMatrix₁ (liftMatrix C₀ C₁) = C₁ := by
  ext i j; simp [liftMatrix_def, smul_eq_mul]

/-- Canonical idempotent decomposition of any bicomplex matrix
`A = e₁ • A' + e₂ • A''`. -/
theorem matrix_eq_liftMatrix_proj {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    A =
      Multicomplex.canonIdem ℝ 1 0 •
          (projMatrix₀ A).map (Multicomplex.complexToMulticomplex 1) +
        Multicomplex.canonIdem ℝ 1 1 •
          (projMatrix₁ A).map (Multicomplex.complexToMulticomplex 1) := by
  refine Matrix.ext fun i j ↦ ?_
  have hrepr : A i j =
      Multicomplex.projℂ 1 0 (A i j) • Multicomplex.canonIdem ℝ 1 0 +
        Multicomplex.projℂ 1 1 (A i j) • Multicomplex.canonIdem ℝ 1 1 := by
    simpa [Fin.sum_univ_two] using Multicomplex.canonIdem_repr 1 (A i j)
  rw [hrepr, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.map_apply]
  simp only [smul_eq_mul, projMatrix₀_apply, projMatrix₁_apply, Algebra.smul_def]
  change Multicomplex.complexToMulticomplex 1 (Multicomplex.projℂ 1 0 (A i j)) *
      Multicomplex.canonIdem ℝ 1 0 +
    Multicomplex.complexToMulticomplex 1 (Multicomplex.projℂ 1 1 (A i j)) *
      Multicomplex.canonIdem ℝ 1 1 =
    Multicomplex.canonIdem ℝ 1 0 *
      Multicomplex.complexToMulticomplex 1 (Multicomplex.projℂ 1 0 (A i j)) +
    Multicomplex.canonIdem ℝ 1 1 *
      Multicomplex.complexToMulticomplex 1 (Multicomplex.projℂ 1 1 (A i j))
  ring

/-- Two bicomplex matrices are equal iff both complex idempotent components agree. -/
theorem matrix_ext_proj {d : ℕ} {A B : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)} :
    A = B ↔ projMatrix₀ A = projMatrix₀ B ∧ projMatrix₁ A = projMatrix₁ B := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h₀, h₁⟩ ↦ ?_⟩
  rw [matrix_eq_liftMatrix_proj A, matrix_eq_liftMatrix_proj B, h₀, h₁]

/-- Idempotent matrix reconstruction commutes with matrix multiplication. -/
theorem liftMatrix_mul {d : ℕ} (C₀ C₁ D₀ D₁ : Matrix (Fin d) (Fin d) ℂ) :
    liftMatrix C₀ C₁ * liftMatrix D₀ D₁ = liftMatrix (C₀ * D₀) (C₁ * D₁) := by
  rw [matrix_ext_proj]; simp

/-- Idempotent matrix reconstruction maps `(1, 1)` to `1`. -/
@[simp]
theorem liftMatrix_one {d : ℕ} :
    liftMatrix (1 : Matrix (Fin d) (Fin d) ℂ) (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  rw [matrix_ext_proj]; simp

/-- Idempotent matrix reconstruction intertwines `bcConjTranspose` with complex conjugate
transpose. -/
@[simp]
theorem bcConjTranspose_liftMatrix {d : ℕ} (C₀ C₁ : Matrix (Fin d) (Fin d) ℂ) :
    bcConjTranspose (liftMatrix C₀ C₁) = liftMatrix C₀ᴴ C₁ᴴ := by
  rw [matrix_ext_proj]; simp

/-- `bcConjTranspose` is involutive. -/
@[simp]
theorem bcConjTranspose_bcConjTranspose {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    bcConjTranspose (bcConjTranspose A) = A := by
  rw [matrix_ext_proj]; simp

/-- `bcConjTranspose` reverses matrix multiplication. -/
@[simp]
theorem bcConjTranspose_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    bcConjTranspose (A * B) = bcConjTranspose B * bcConjTranspose A := by
  rw [matrix_ext_proj]; simp [Matrix.conjTranspose_mul]

/-- `bcConjTranspose` fixes the identity matrix. -/
@[simp]
theorem bcConjTranspose_one {d : ℕ} :
    bcConjTranspose (1 : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) = 1 := by
  rw [matrix_ext_proj]; simp

/-- Two bicomplex matrices commute iff both complex idempotent components commute. -/
theorem commute_iff_projMatrix {d : ℕ} {A B : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)} :
    Commute A B ↔
      Commute (projMatrix₀ A) (projMatrix₀ B) ∧ Commute (projMatrix₁ A) (projMatrix₁ B) := by
  simp only [Commute, SemiconjBy]
  refine ⟨fun h ↦ ⟨by rw [← projMatrix₀_mul, h, projMatrix₀_mul],
      by rw [← projMatrix₁_mul, h, projMatrix₁_mul]⟩, fun ⟨h₀, h₁⟩ ↦ ?_⟩
  rw [matrix_ext_proj, projMatrix₀_mul, projMatrix₀_mul, projMatrix₁_mul, projMatrix₁_mul]
  exact ⟨h₀, h₁⟩

/-- A bicomplex matrix is upper triangular iff both complex idempotent components are upper
triangular. -/
theorem isUpperTriangular_iff_projMatrix {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    A.IsUpperTriangular ↔
      (projMatrix₀ A).IsUpperTriangular ∧ (projMatrix₁ A).IsUpperTriangular := by
  constructor
  · intro h; exact ⟨fun i j hji ↦ by simp [h hji], fun i j hji ↦ by simp [h hji]⟩
  · rintro ⟨h₀, h₁⟩ i j hji
    have hij := congrFun (congrFun (matrix_eq_liftMatrix_proj A) i) j
    have hz₀ : Multicomplex.projℂ 1 0 (A i j) = 0 := h₀ hji
    have hz₁ : Multicomplex.projℂ 1 1 (A i j) = 0 := h₁ hji
    rw [hij]
    simp [hz₀, hz₁]

@[simp]
theorem projVec₀_liftVec {d : ℕ} (x₀ x₁ : Fin d → ℂ) :
    projVec₀ (liftVec x₀ x₁) = x₀ := by ext i; simp

@[simp]
theorem projVec₁_liftVec {d : ℕ} (x₀ x₁ : Fin d → ℂ) :
    projVec₁ (liftVec x₀ x₁) = x₁ := by ext i; simp

/-- Canonical idempotent reconstruction of any bicomplex vector or tuple. -/
theorem vec_eq_liftVec_proj {d : ℕ} (x : Fin d → Multicomplex ℝ 2) :
    x = liftVec (projVec₀ x) (projVec₁ x) := by
  funext i
  simpa [Fin.sum_univ_two, liftVec] using Multicomplex.canonIdem_repr 1 (x i)

/-- A bicomplex vector vanishes iff both complex idempotent projections vanish. -/
theorem vec_eq_zero_iff_proj {d : ℕ} {x : Fin d → Multicomplex ℝ 2} :
    x = 0 ↔ projVec₀ x = 0 ∧ projVec₁ x = 0 := by
  constructor
  · rintro rfl; exact ⟨funext fun _ ↦ by simp, funext fun _ ↦ by simp⟩
  · rintro ⟨h₀, h₁⟩
    rw [vec_eq_liftVec_proj x, h₀, h₁]
    funext i; simp

/-- A bicomplex vector is nonzero iff at least one complex idempotent projection is nonzero. -/
theorem vec_ne_zero_iff_proj {d : ℕ} {x : Fin d → Multicomplex ℝ 2} :
    x ≠ 0 ↔ projVec₀ x ≠ 0 ∨ projVec₁ x ≠ 0 := by
  rw [ne_eq, vec_eq_zero_iff_proj, not_and_or]

@[simp]
theorem projVec₀_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (x : Fin d → Multicomplex ℝ 2) :
    projVec₀ (A *ᵥ x) = projMatrix₀ A *ᵥ projVec₀ x := by
  ext i; simp [mulVec, dotProduct, map_sum, map_mul]

@[simp]
theorem projVec₁_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (x : Fin d → Multicomplex ℝ 2) :
    projVec₁ (A *ᵥ x) = projMatrix₁ A *ᵥ projVec₁ x := by
  ext i; simp [mulVec, dotProduct, map_sum, map_mul]

@[simp]
theorem projVec₀_smul {d : ℕ} (c : Multicomplex ℝ 2) (x : Fin d → Multicomplex ℝ 2) :
    projVec₀ (c • x) = Multicomplex.projℂ 1 0 c • projVec₀ x := by
  ext i; simp [smul_eq_mul]

@[simp]
theorem projVec₁_smul {d : ℕ} (c : Multicomplex ℝ 2) (x : Fin d → Multicomplex ℝ 2) :
    projVec₁ (c • x) = Multicomplex.projℂ 1 1 c • projVec₁ x := by
  ext i; simp [smul_eq_mul]

/-- Bicomplex eigenvector equation splits into two independent complex eigenvector equations. -/
theorem mulVec_eq_smul_iff_proj {d : ℕ} (A : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (c : Multicomplex ℝ 2) (x : Fin d → Multicomplex ℝ 2) :
    A *ᵥ x = c • x ↔
      projMatrix₀ A *ᵥ projVec₀ x = Multicomplex.projℂ 1 0 c • projVec₀ x ∧
        projMatrix₁ A *ᵥ projVec₁ x = Multicomplex.projℂ 1 1 c • projVec₁ x := by
  constructor
  · intro h
    exact ⟨by rw [← projVec₀_mulVec, h, projVec₀_smul],
      by rw [← projVec₁_mulVec, h, projVec₁_smul]⟩
  · rintro ⟨h₀, h₁⟩
    rw [vec_eq_liftVec_proj (A *ᵥ x), vec_eq_liftVec_proj (c • x), projVec₀_mulVec,
      projVec₁_mulVec, projVec₀_smul, projVec₁_smul, h₀, h₁]

end IdempotentDecomposition

/-! ### Joint Point Spectrum of Complex and Bicomplex Matrix Tuples -/

section JointPointSpectrum

/-- The joint point spectrum `σ_p(C₁, …, C_m)` of a tuple of complex square matrices. -/
def complexMatrixJointPointSpectrum {m d : ℕ}
    (C : Fin m → Matrix (Fin d) (Fin d) ℂ) : Set (Fin m → ℂ) :=
  { μ | ∃ x : Fin d → ℂ, x ≠ 0 ∧ ∀ i, C i *ᵥ x = μ i • x }

/-- Membership characterization for `complexMatrixJointPointSpectrum`. -/
theorem mem_complexMatrixJointPointSpectrum_iff {m d : ℕ}
    (C : Fin m → Matrix (Fin d) (Fin d) ℂ) (μ : Fin m → ℂ) :
    μ ∈ complexMatrixJointPointSpectrum C ↔
      ∃ x : Fin d → ℂ, x ≠ 0 ∧ ∀ i, C i *ᵥ x = μ i • x := Iff.rfl

/-- The joint point spectrum `σ_p(A₁, …, A_m)` of a tuple of bicomplex square matrices. -/
def bcMatrixJointPointSpectrum {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    Set (Fin m → Multicomplex ℝ 2) :=
  { lam | ∃ x : Fin d → Multicomplex ℝ 2, x ≠ 0 ∧ ∀ i, A i *ᵥ x = lam i • x }

/-- Membership characterization for `bcMatrixJointPointSpectrum`. -/
theorem mem_bcMatrixJointPointSpectrum_iff {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (lam : Fin m → Multicomplex ℝ 2) :
    lam ∈ bcMatrixJointPointSpectrum A ↔
      ∃ x : Fin d → Multicomplex ℝ 2, x ≠ 0 ∧ ∀ i, A i *ᵥ x = lam i • x := Iff.rfl

/-- Characterization of the bicomplex joint point spectrum as the union of cylinders over the
complex joint point spectra of the two idempotent component tuples. -/
theorem bcMatrixJointPointSpectrum_eq_union {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    bcMatrixJointPointSpectrum A =
      { lam | (fun i ↦ Multicomplex.projℂ 1 0 (lam i)) ∈
          complexMatrixJointPointSpectrum (projMatrix₀ ∘ A) } ∪
        { lam | (fun i ↦ Multicomplex.projℂ 1 1 (lam i)) ∈
          complexMatrixJointPointSpectrum (projMatrix₁ ∘ A) } := by
  ext lam
  simp only [mem_bcMatrixJointPointSpectrum_iff, Set.mem_union, Set.mem_ofPred_eq,
    mem_complexMatrixJointPointSpectrum_iff, Function.comp_apply]
  constructor
  · rintro ⟨x, hx0, heig⟩
    rcases vec_ne_zero_iff_proj.mp hx0 with hx₀ | hx₁
    · exact Or.inl ⟨projVec₀ x, hx₀,
        fun i ↦ ((mulVec_eq_smul_iff_proj (A i) (lam i) x).mp (heig i)).1⟩
    · exact Or.inr ⟨projVec₁ x, hx₁,
        fun i ↦ ((mulVec_eq_smul_iff_proj (A i) (lam i) x).mp (heig i)).2⟩
  · rintro (⟨x₀, hx₀, heig₀⟩ | ⟨x₁, hx₁, heig₁⟩)
    · refine ⟨liftVec x₀ 0, by rw [vec_ne_zero_iff_proj, projVec₀_liftVec]; exact Or.inl hx₀,
        fun i ↦ (mulVec_eq_smul_iff_proj (A i) (lam i) (liftVec x₀ 0)).mpr
          ⟨by simpa using heig₀ i, by simp⟩⟩
    · refine ⟨liftVec 0 x₁, by rw [vec_ne_zero_iff_proj, projVec₁_liftVec]; exact Or.inr hx₁,
        fun i ↦ (mulVec_eq_smul_iff_proj (A i) (lam i) (liftVec 0 x₁)).mpr
          ⟨by simp, by simpa using heig₁ i⟩⟩

/-- Idempotent sum form of the union decomposition of `bcMatrixJointPointSpectrum A`:
`σ_p(A) = (σ_p(A') e₁ + ℂ^m e₂) ∪ (ℂ^m e₁ + σ_p(A'') e₂)`. -/
theorem bcMatrixJointPointSpectrum_eq_idem_union {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    bcMatrixJointPointSpectrum A =
      { lam | ∃ mu ∈ complexMatrixJointPointSpectrum (projMatrix₀ ∘ A),
          ∃ gam : Fin m → ℂ,
            lam = fun i ↦ mu i • Multicomplex.canonIdem ℝ 1 0 +
              gam i • Multicomplex.canonIdem ℝ 1 1 } ∪
        { lam | ∃ mu : Fin m → ℂ,
          ∃ gam ∈ complexMatrixJointPointSpectrum (projMatrix₁ ∘ A),
            lam = fun i ↦ mu i • Multicomplex.canonIdem ℝ 1 0 +
              gam i • Multicomplex.canonIdem ℝ 1 1 } := by
  rw [bcMatrixJointPointSpectrum_eq_union]
  ext lam
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro (h₀ | h₁)
    · exact Or.inl ⟨_, h₀, _, vec_eq_liftVec_proj lam⟩
    · exact Or.inr ⟨_, _, h₁, vec_eq_liftVec_proj lam⟩
  · rintro (⟨mu, hmu, gam, rfl⟩ | ⟨mu, gam, hgam, rfl⟩)
    · left; convert hmu using 1; ext i; simp
    · right; convert hgam using 1; ext i; simp

/-- A tuple of bicomplex matrices commutes pairwise iff both complex idempotent component tuples
commute pairwise. -/
theorem commute_tuple_iff_projMatrix {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    (∀ i j, Commute (A i) (A j)) ↔
      (∀ i j, Commute (projMatrix₀ (A i)) (projMatrix₀ (A j))) ∧
        (∀ i j, Commute (projMatrix₁ (A i)) (projMatrix₁ (A j))) := by
  simp only [commute_iff_projMatrix]
  exact ⟨fun h ↦ ⟨fun i j ↦ (h i j).1, fun i j ↦ (h i j).2⟩,
    fun ⟨h₀, h₁⟩ i j ↦ ⟨h₀ i j, h₁ i j⟩⟩

/-- Simultaneous unitary upper-triangularization of a commuting complex matrix tuple in the
left-multiplication form `U * C j * star U`. -/
theorem exists_unitaryGroup_forall_isUpperTriangular_of_commute {m d : ℕ}
    (C : Fin m → Matrix (Fin d) (Fin d) ℂ) (hcomm : ∀ i j, Commute (C i) (C j)) :
    ∃ U ∈ unitaryGroup (Fin d) ℂ, ∀ j : Fin m, (U * C j * star U).IsUpperTriangular := by
  obtain ⟨Q, hQ, htri⟩ := exists_mem_unitaryGroup_forall_isUpperTriangular_of_pairwise_commute C
    fun i j _ ↦ hcomm i j
  refine ⟨star Q, Unitary.star_mem hQ, fun j ↦ ?_⟩
  simpa only [star_star] using htri j

/-- Under simultaneous unitary upper-triangularization `T j = U * C j * star U`, every joint
eigenvalue tuple of `C` appears as the `k`-th diagonal tuple `(T 0 k k, …, T (m-1) k k)`. -/
theorem complexMatrixJointPointSpectrum_subset_range_diag {m d : ℕ}
    {C : Fin m → Matrix (Fin d) (Fin d) ℂ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ)
    (htri : ∀ j : Fin m, (U * C j * star U).IsUpperTriangular) :
    complexMatrixJointPointSpectrum C ⊆
      Set.range (fun k : Fin d ↦ fun j : Fin m ↦ (U * C j * star U) k k) := by
  intro mu hmu
  obtain ⟨x, hx0, heig⟩ := hmu
  let y : Fin d → ℂ := U *ᵥ x
  have hy0 : y ≠ 0 := fun hy ↦ hx0 <| by
    calc
      x = (star U * U) *ᵥ x := by rw [mem_unitaryGroup_iff'.mp hU, one_mulVec]
      _ = star U *ᵥ y := by rw [mulVec_mulVec]
      _ = 0 := by rw [hy, mulVec_zero]
  let s := Finset.univ.filter fun k : Fin d ↦ y k ≠ 0
  have hs : s.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact hy0 (funext fun l ↦ by_contra fun hyl ↦ by
      have hl : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hyl⟩
      rw [hne] at hl; exact Finset.notMem_empty l hl)
  let k : Fin d := s.max' hs
  have hyk : y k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hzero_gt : ∀ l : Fin d, k < l → y l = 0 := fun l hkl ↦ by_contra fun hyl ↦
    absurd (Finset.le_max' s l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hyl⟩))
      (not_le_of_gt hkl)
  refine ⟨k, funext fun j ↦ ?_⟩
  have hTeig : (U * C j * star U) *ᵥ y = mu j • y := by
    calc
      (U * C j * star U) *ᵥ y = (U * C j) *ᵥ ((star U * U) *ᵥ x) := by
        simp only [y, mulVec_mulVec, Matrix.mul_assoc]
      _ = U *ᵥ (C j *ᵥ x) := by rw [mem_unitaryGroup_iff'.mp hU, one_mulVec, mulVec_mulVec]
      _ = mu j • y := by rw [heig j, mulVec_smul]
  have hk_eq := congrFun hTeig k
  have hsum : ((U * C j * star U) *ᵥ y) k = (U * C j * star U) k k * y k := by
    rw [mulVec, dotProduct, Finset.sum_eq_single k]
    · intro l _ hlk
      rcases lt_or_gt_of_ne hlk with hlt | hgt
      · have h0 : (U * C j * star U) k l = 0 := htri j hlt
        rw [h0, zero_mul]
      · rw [hzero_gt l hgt, mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  rw [hsum, Pi.smul_apply, smul_eq_mul] at hk_eq
  exact mul_right_cancel₀ hyk hk_eq

private lemma diag_mem_complexMatrixJointPointSpectrum_of_upperTriangular {m d : ℕ}
    (T : Fin m → Matrix (Fin d) (Fin d) ℂ) (hcomm : ∀ i j, Commute (T i) (T j))
    (htri : ∀ j : Fin m, (T j).IsUpperTriangular) (k : Fin d) :
    (fun j : Fin m ↦ T j k k) ∈ complexMatrixJointPointSpectrum T := by
  classical
  let N : Fin m → Module.End ℂ (Fin d → ℂ) := fun j ↦ (T j - T j k k • 1).mulVecLin
  have hN_comm : ∀ i j, N i * N j = N j * N i := by
    intro i j
    refine LinearMap.ext fun v ↦ ?_
    have hmat : (T i - T i k k • 1) * (T j - T j k k • 1) =
        (T j - T j k k • 1) * (T i - T i k k • 1) := by
      have hij : T i * T j = T j * T i := (hcomm i j).eq
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_sub, hij]
      rw [smul_smul, smul_smul, mul_comm (T i k k) (T j k k)]
      abel_nf
    change (T i - T i k k • 1) *ᵥ ((T j - T j k k • 1) *ᵥ v) =
      (T j - T j k k • 1) *ᵥ ((T i - T i k k • 1) *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, hmat]
  have hcomm_pow : ∀ i j (r : ℕ), N i * N j ^ r = N j ^ r * N i := by
    intro i j r
    induction r with
    | zero => simp
    | succ r ihr =>
      calc
        N i * N j ^ (r + 1) = (N i * N j) * N j ^ r := by rw [pow_succ', ← mul_assoc]
        _ = (N j * N i) * N j ^ r := by rw [hN_comm i j]
        _ = N j * (N i * N j ^ r) := by rw [mul_assoc]
        _ = N j * (N j ^ r * N i) := by rw [ihr]
        _ = N j ^ (r + 1) * N i := by rw [← mul_assoc, ← pow_succ']
  let Ek : Submodule ℂ (Fin d → ℂ) :=
    { carrier := { v | ∀ l : Fin d, k < l → v l = 0 }
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun ha hb l hl ↦ by simp [ha l hl, hb l hl]
      smul_mem' := fun c _ hx l hl ↦ by simp [hx l hl] }
  have hN_maps_lt : ∀ j : Fin m, ∀ v ∈ Ek, ∀ l : Fin d, k ≤ l → (N j v) l = 0 := by
    intro j v hv l hkl
    change ((T j - T j k k • 1) *ᵥ v) l = 0
    rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rcases lt_or_eq_of_le hkl with hlt | rfl
    · by_cases hrl : r ≤ l
      · rcases lt_or_eq_of_le hrl with hr_lt | rfl
        · simp [Matrix.sub_apply, htri j hr_lt, Matrix.one_apply_ne hr_lt.ne']
        · simp [hv r hlt]
      · simp [hv r (hlt.trans (lt_of_not_ge hrl))]
    · by_cases hrk : r ≤ k
      · rcases lt_or_eq_of_le hrk with hr_lt | rfl
        · simp [Matrix.sub_apply, htri j hr_lt, Matrix.one_apply_ne hr_lt.ne']
        · simp [Matrix.sub_apply]
      · simp [hv r (lt_of_not_ge hrk)]
  have hstep : ∀ s : Finset (Fin m),
      ∃ W : Submodule ℂ (Fin d → ℂ),
        W ≤ Ek ∧ (∀ i : Fin m, ∀ v ∈ W, N i v ∈ W) ∧ (∃ w ∈ W, w k ≠ 0) ∧
          (∀ j ∈ s, ∀ v ∈ W, ∃ n : ℕ, (N j ^ n) v = 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Ek, le_rfl, fun j v hv l hl ↦ hN_maps_lt j v hv l hl.le,
        ⟨Pi.single k 1, fun l hl ↦ by simp [hl.ne'], by simp⟩,
        fun j hj ↦ absurd hj (Finset.notMem_empty j)⟩
    | @insert j s hj ih =>
      obtain ⟨W, hWEk, hW_inv, ⟨w, hwW, hwk⟩, hW_nil⟩ := ih
      let phi : Module.End ℂ W := (N j).restrict (hW_inv j)
      have hpow_coe : ∀ r : ℕ, ∀ u : W, ((phi ^ r) u : Fin d → ℂ) = (N j ^ r) (u : Fin d → ℂ) := by
        intro r u
        induction r with
        | zero => rfl
        | succ r ihr =>
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
          exact congrArg (N j) ihr
      obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
        (LinearMap.eventually_isCompl_ker_pow_range_pow phi)
      let n := max n₀ 1
      have hcompl := hn₀ n (le_max_left n₀ 1)
      let W' : Submodule ℂ (Fin d → ℂ) := (LinearMap.ker (phi ^ n)).map W.subtype
      have hW'le : W' ≤ W := Submodule.map_subtype_le W _
      refine ⟨W', hW'le.trans hWEk, ?_, ?_, ?_⟩
      · intro i v hv
        rcases Submodule.mem_map.mp hv with ⟨⟨v₀, hv₀W⟩, hv₀_ker, rfl⟩
        refine Submodule.mem_map.mpr ⟨⟨N i v₀, hW_inv i v₀ hv₀W⟩, ?_, rfl⟩
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        have hv0 : (N j ^ n) v₀ = 0 := by
          simpa [hpow_coe] using congrArg Subtype.val (LinearMap.mem_ker.mp hv₀_ker)
        have h0 : (N i * N j ^ n) v₀ = 0 := by rw [mul_apply_eq_comp, hv0, map_zero]
        have h1 : (N j ^ n * N i) v₀ = 0 := by rwa [hcomm_pow i j n] at h0
        simpa [hpow_coe, mul_apply_eq_comp] using h1
      · have htop : (⟨w, hwW⟩ : W) ∈ LinearMap.ker (phi ^ n) ⊔ LinearMap.range (phi ^ n) := by
          rw [hcompl.sup_eq_top]; exact Submodule.mem_top
        rcases Submodule.mem_sup.mp htop with ⟨w₁, hw₁, w₂, hw₂, hw_eq⟩
        rcases LinearMap.mem_range.mp hw₂ with ⟨u, hu⟩
        have hsub : n = 1 + (n - 1) := by have := le_max_right n₀ 1; omega
        have hw₂_eq : (w₂ : Fin d → ℂ) = N j (((phi ^ (n - 1)) u : W) : Fin d → ℂ) := by
          have hpow1 : phi ^ n = phi * phi ^ (n - 1) := by conv_lhs => rw [hsub, pow_add, pow_one]
          have hfu := congrArg Subtype.val hu
          rw [hpow1, mul_apply_eq_comp] at hfu
          exact hfu.symm
        have hw₂k : (w₂ : Fin d → ℂ) k = 0 := by
          rw [hw₂_eq]; exact hN_maps_lt j _ (hWEk ((phi ^ (n - 1)) u).2) k le_rfl
        have hw_val := congrFun (congrArg Subtype.val hw_eq) k
        simp only [Submodule.coe_add, Pi.add_apply, hw₂k, add_zero] at hw_val
        refine ⟨(w₁ : Fin d → ℂ), Submodule.mem_map.mpr ⟨w₁, hw₁, rfl⟩, ?_⟩
        simpa [hw_val] using hwk
      · intro i hi v hv
        rcases Finset.mem_insert.mp hi with rfl | his
        · rcases Submodule.mem_map.mp hv with ⟨⟨v₀, hv₀W⟩, hv₀_ker, rfl⟩
          exact ⟨n, by simpa [hpow_coe] using congrArg Subtype.val (LinearMap.mem_ker.mp hv₀_ker)⟩
        · exact hW_nil i his v (hW'le hv)
  obtain ⟨W, _, hW_inv, ⟨w, hwW, hwk⟩, hW_nil⟩ := hstep Finset.univ
  have hker : ∀ s : Finset (Fin m), ∃ x ∈ W, x ≠ 0 ∧ ∀ j ∈ s, N j x = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨w, hwW, fun h0 ↦ hwk (congrFun h0 k), fun j hj ↦ absurd hj (Finset.notMem_empty j)⟩
    | @insert j s hj ih =>
      obtain ⟨v, hvW, hv0, hvs⟩ := ih
      obtain ⟨n, hn⟩ := hW_nil j (Finset.mem_univ j) v hvW
      let P : ℕ → Prop := fun r ↦ (N j ^ r) v = 0
      have hP : ∃ r, P r := ⟨n, hn⟩
      let r₀ := Nat.find hP
      have hr₀ : (N j ^ r₀) v = 0 := Nat.find_spec hP
      have hr₀_pos : 0 < r₀ := by
        by_contra h0
        have hz : r₀ = 0 := by omega
        rw [hz, pow_zero, one_apply_eq_self] at hr₀
        exact hv0 hr₀
      let r₁ := r₀ - 1
      have hx_ne : (N j ^ r₁) v ≠ 0 := Nat.find_min hP (by omega)
      have hW_pow : ∀ r : ℕ, ∀ u ∈ W, (N j ^ r) u ∈ W := fun r u hu ↦ by
        induction r with
        | zero => simpa using hu
        | succ r ihr => rw [pow_succ', mul_apply_eq_comp]; exact hW_inv j _ ihr
      refine ⟨(N j ^ r₁) v, hW_pow r₁ v hvW, hx_ne, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · have hsucc : r₁ + 1 = r₀ := by omega
        calc
          N i ((N i ^ r₁) v) = (N i ^ (r₁ + 1)) v := by rw [pow_succ', mul_apply_eq_comp]
          _ = 0 := by rw [hsucc, hr₀]
      · have heq := congrArg (fun f : Module.End ℂ (Fin d → ℂ) ↦ f v) (hcomm_pow i j r₁)
        simp only [mul_apply_eq_comp, hvs i his, map_zero] at heq
        exact heq
  obtain ⟨x, _, hx0, hxker⟩ := hker Finset.univ
  refine ⟨x, hx0, fun j ↦ ?_⟩
  have h0 := hxker j (Finset.mem_univ j)
  change (T j - T j k k • 1) *ᵥ x = 0 at h0
  rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at h0

/-- Under simultaneous unitary upper-triangularization `T j = U * C j * star U` of a commuting
complex matrix tuple `C`, every diagonal tuple `(T 0 k k, …, T (m-1) k k)` lies in `σ_p(C)`. -/
theorem diag_mem_complexMatrixJointPointSpectrum_of_isUpperTriangular {m d : ℕ}
    {C : Fin m → Matrix (Fin d) (Fin d) ℂ} (hcomm : ∀ i j, Commute (C i) (C j))
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ)
    (htri : ∀ j : Fin m, (U * C j * star U).IsUpperTriangular) (k : Fin d) :
    (fun j : Fin m ↦ (U * C j * star U) k k) ∈ complexMatrixJointPointSpectrum C := by
  let T : Fin m → Matrix (Fin d) (Fin d) ℂ := fun j ↦ U * C j * star U
  have hTcomm : ∀ i j, Commute (T i) (T j) := fun i j ↦ by
    rw [Commute, SemiconjBy]
    have hmul : ∀ X Y : Matrix (Fin d) (Fin d) ℂ,
        (U * X * star U) * (U * Y * star U) = U * (X * Y) * star U := fun X Y ↦ by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, mem_unitaryGroup_iff'.mp hU, Matrix.one_mul]
    simp only [T, hmul, (hcomm i j).eq]
  obtain ⟨y, hy0, heig⟩ :=
    diag_mem_complexMatrixJointPointSpectrum_of_upperTriangular T hTcomm htri k
  let x : Fin d → ℂ := star U *ᵥ y
  have hx0 : x ≠ 0 := fun hx ↦ hy0 <| by
    calc
      y = (U * star U) *ᵥ y := by rw [mem_unitaryGroup_iff.mp hU, one_mulVec]
      _ = U *ᵥ x := by rw [mulVec_mulVec]
      _ = 0 := by rw [hx, mulVec_zero]
  refine ⟨x, hx0, fun j ↦ ?_⟩
  calc
    C j *ᵥ x = (star U * U) *ᵥ (C j *ᵥ (star U *ᵥ y)) := by
      rw [mem_unitaryGroup_iff'.mp hU, one_mulVec]
    _ = star U *ᵥ (T j *ᵥ y) := by simp only [T, mulVec_mulVec, Matrix.mul_assoc]
    _ = T j k k • x := by rw [heig j, mulVec_smul]

/-- Exact diagonal-tuple description of the joint point spectrum of a commuting complex matrix
tuple under simultaneous unitary upper-triangularization. -/
theorem complexMatrixJointPointSpectrum_eq_range_diag {m d : ℕ}
    {C : Fin m → Matrix (Fin d) (Fin d) ℂ} (hcomm : ∀ i j, Commute (C i) (C j))
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ)
    (htri : ∀ j : Fin m, (U * C j * star U).IsUpperTriangular) :
    complexMatrixJointPointSpectrum C =
      Set.range (fun k : Fin d ↦ fun j : Fin m ↦ (U * C j * star U) k k) := by
  refine Set.Subset.antisymm (complexMatrixJointPointSpectrum_subset_range_diag hU htri) ?_
  rintro _ ⟨k, rfl⟩
  exact diag_mem_complexMatrixJointPointSpectrum_of_isUpperTriangular hcomm hU htri k

/-- The joint point spectrum of any commuting complex matrix tuple is finite. -/
theorem complexMatrixJointPointSpectrum_finite_of_commute {m d : ℕ}
    (C : Fin m → Matrix (Fin d) (Fin d) ℂ) (hcomm : ∀ i j, Commute (C i) (C j)) :
    (complexMatrixJointPointSpectrum C).Finite := by
  obtain ⟨U, hU, htri⟩ := exists_unitaryGroup_forall_isUpperTriangular_of_commute C hcomm
  rw [complexMatrixJointPointSpectrum_eq_range_diag hcomm hU htri]
  exact Set.finite_range _

/-- A commuting tuple of `d × d` complex matrices with `0 < d` has nonempty joint point
spectrum. -/
theorem complexMatrixJointPointSpectrum_nonempty_of_commute {m d : ℕ} (hd : 0 < d)
    (C : Fin m → Matrix (Fin d) (Fin d) ℂ) (hcomm : ∀ i j, Commute (C i) (C j)) :
    (complexMatrixJointPointSpectrum C).Nonempty := by
  obtain ⟨U, hU, htri⟩ := exists_unitaryGroup_forall_isUpperTriangular_of_commute C hcomm
  exact ⟨fun j ↦ (U * C j * star U) ⟨0, hd⟩ ⟨0, hd⟩,
    diag_mem_complexMatrixJointPointSpectrum_of_isUpperTriangular hcomm hU htri ⟨0, hd⟩⟩

/-- A commuting tuple of `d × d` bicomplex matrices with `0 < d` has nonempty joint point
spectrum. -/
theorem bcMatrixJointPointSpectrum_nonempty_of_commute {m d : ℕ} (hd : 0 < d)
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (hcomm : ∀ i j, Commute (A i) (A j)) :
    (bcMatrixJointPointSpectrum A).Nonempty := by
  have hcomm₀ := ((commute_tuple_iff_projMatrix A).mp hcomm).1
  obtain ⟨mu, hmu⟩ :=
    complexMatrixJointPointSpectrum_nonempty_of_commute hd (projMatrix₀ ∘ A) hcomm₀
  refine ⟨liftVec mu 0, ?_⟩
  rw [bcMatrixJointPointSpectrum_eq_idem_union]
  exact Or.inl ⟨mu, hmu, 0, rfl⟩

/-- Whenever `0 < d` and `0 < m`, the joint point spectrum of a commuting bicomplex matrix tuple
is unbounded. -/
theorem bcMatrixJointPointSpectrum_unbounded {m d : ℕ} (hd : 0 < d) (hm : 0 < m)
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (hcomm : ∀ i j, Commute (A i) (A j)) (R : ℝ) :
    ∃ lam ∈ bcMatrixJointPointSpectrum A,
      R < ∑ i : Fin m, (‖Multicomplex.projℂ 1 0 (lam i)‖ + ‖Multicomplex.projℂ 1 1 (lam i)‖) := by
  have hcomm₀ := ((commute_tuple_iff_projMatrix A).mp hcomm).1
  obtain ⟨mu, hmu⟩ :=
    complexMatrixJointPointSpectrum_nonempty_of_commute hd (projMatrix₀ ∘ A) hcomm₀
  let gam : Fin m → ℂ := fun _ ↦ ((|R| + 1 : ℝ) : ℂ)
  let lam : Fin m → Multicomplex ℝ 2 := liftVec mu gam
  refine ⟨lam, ?_, ?_⟩
  · rw [bcMatrixJointPointSpectrum_eq_idem_union]
    exact Or.inl ⟨mu, hmu, gam, rfl⟩
  · have hterm :
        R < ‖Multicomplex.projℂ 1 0 (lam ⟨0, hm⟩)‖ + ‖Multicomplex.projℂ 1 1 (lam ⟨0, hm⟩)‖ := by
      have hproj1 : Multicomplex.projℂ 1 1 (lam ⟨0, hm⟩) = ((|R| + 1 : ℝ) : ℂ) := by
        simp [lam, gam]
      rw [hproj1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [norm_nonneg (Multicomplex.projℂ 1 0 (lam ⟨0, hm⟩)), le_abs_self R]
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun i : Fin m ↦
        ‖Multicomplex.projℂ 1 0 (lam i)‖ + ‖Multicomplex.projℂ 1 1 (lam i)‖)
      (fun i _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
      (Finset.mem_univ (⟨0, hm⟩ : Fin m)))

/-- Unboundedness of the joint point spectrum with respect to the Euclidean bicomplex tuple
norm `√(∑ i, (‖projℂ 1 0 (λ i)‖² + ‖projℂ 1 1 (λ i)‖²) / 2)`. -/
theorem bcMatrixJointPointSpectrum_unbounded_euclid {m d : ℕ} (hd : 0 < d) (hm : 0 < m)
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (hcomm : ∀ i j, Commute (A i) (A j)) (R : ℝ) :
    ∃ lam ∈ bcMatrixJointPointSpectrum A,
      R < Real.sqrt (∑ i : Fin m,
        (‖Multicomplex.projℂ 1 0 (lam i)‖ ^ 2 + ‖Multicomplex.projℂ 1 1 (lam i)‖ ^ 2) / 2) := by
  have hcomm₀ := ((commute_tuple_iff_projMatrix A).mp hcomm).1
  obtain ⟨mu, hmu⟩ :=
    complexMatrixJointPointSpectrum_nonempty_of_commute hd (projMatrix₀ ∘ A) hcomm₀
  let C : ℝ := 2 * max R 0 + 2
  let gam : Fin m → ℂ := fun _ ↦ (C : ℂ)
  let lam : Fin m → Multicomplex ℝ 2 := liftVec mu gam
  refine ⟨lam, ?_, ?_⟩
  · rw [bcMatrixJointPointSpectrum_eq_idem_union]
    exact Or.inl ⟨mu, hmu, gam, rfl⟩
  · have hCpos : 0 < C := by positivity
    have hterm : (max R 0 + 1) ^ 2 ≤
        (‖Multicomplex.projℂ 1 0 (lam ⟨0, hm⟩)‖ ^ 2 +
          ‖Multicomplex.projℂ 1 1 (lam ⟨0, hm⟩)‖ ^ 2) / 2 := by
      have hproj1 : Multicomplex.projℂ 1 1 (lam ⟨0, hm⟩) = (C : ℂ) := by
        simp only [lam, gam, liftVec_apply, map_add, map_smul, Multicomplex.projℂ_canonIdem]
        simp
      rw [hproj1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hCpos]
      have h1 : C = 2 * (max R 0 + 1) := by dsimp [C]; ring
      rw [h1]
      nlinarith [sq_nonneg (‖Multicomplex.projℂ 1 0 (lam ⟨0, hm⟩)‖), le_max_right R 0]
    have hsum := hterm.trans (Finset.single_le_sum
      (f := fun i : Fin m ↦
        (‖Multicomplex.projℂ 1 0 (lam i)‖ ^ 2 + ‖Multicomplex.projℂ 1 1 (lam i)‖ ^ 2) / 2)
      (fun i _ ↦ div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
      (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
    have hsqrt : max R 0 + 1 ≤ Real.sqrt (∑ i : Fin m,
        (‖Multicomplex.projℂ 1 0 (lam i)‖ ^ 2 + ‖Multicomplex.projℂ 1 1 (lam i)‖ ^ 2) / 2) := by
      rw [← Real.sqrt_sq (show 0 ≤ max R 0 + 1 by positivity)]
      exact Real.sqrt_le_sqrt hsum
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)) hsqrt

end JointPointSpectrum

/-! ### Restricted Spectrum and Simultaneous Bicomplex Unitary Triangularization -/

section RestrictedSpectrum

/-- The restricted joint point spectrum `σ_{r,p}(A₁, …, A_m) = σ_p(A') e₁ + σ_p(A'') e₂`. -/
def bcMatrixRestrictedSpectrum {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    Set (Fin m → Multicomplex ℝ 2) :=
  { lam | (fun i ↦ Multicomplex.projℂ 1 0 (lam i)) ∈
      complexMatrixJointPointSpectrum (projMatrix₀ ∘ A) ∧
    (fun i ↦ Multicomplex.projℂ 1 1 (lam i)) ∈
      complexMatrixJointPointSpectrum (projMatrix₁ ∘ A) }

/-- Membership characterization for `bcMatrixRestrictedSpectrum`. -/
theorem mem_bcMatrixRestrictedSpectrum_iff {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (lam : Fin m → Multicomplex ℝ 2) :
    lam ∈ bcMatrixRestrictedSpectrum A ↔
      (fun i ↦ Multicomplex.projℂ 1 0 (lam i)) ∈
          complexMatrixJointPointSpectrum (projMatrix₀ ∘ A) ∧
        (fun i ↦ Multicomplex.projℂ 1 1 (lam i)) ∈
          complexMatrixJointPointSpectrum (projMatrix₁ ∘ A) := Iff.rfl

/-- Idempotent sum representation `σ_{r,p}(A) = σ_p(A') e₁ + σ_p(A'') e₂`. -/
theorem bcMatrixRestrictedSpectrum_eq_idem_sum {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    bcMatrixRestrictedSpectrum A =
      { lam | ∃ mu ∈ complexMatrixJointPointSpectrum (projMatrix₀ ∘ A),
          ∃ gam ∈ complexMatrixJointPointSpectrum (projMatrix₁ ∘ A),
            lam = fun i ↦ mu i • Multicomplex.canonIdem ℝ 1 0 +
              gam i • Multicomplex.canonIdem ℝ 1 1 } := by
  ext lam
  simp only [mem_bcMatrixRestrictedSpectrum_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h₀, h₁⟩; exact ⟨_, h₀, _, h₁, vec_eq_liftVec_proj lam⟩
  · rintro ⟨mu, hmu, gam, hgam, rfl⟩
    refine ⟨?_, ?_⟩
    · convert hmu using 1; ext i; simp
    · convert hgam using 1; ext i; simp

/-- The restricted spectrum is contained in the full bicomplex joint point spectrum. -/
theorem bcMatrixRestrictedSpectrum_subset_jointPointSpectrum {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    bcMatrixRestrictedSpectrum A ⊆ bcMatrixJointPointSpectrum A := by
  intro lam hlam
  rw [bcMatrixJointPointSpectrum_eq_union]
  exact Or.inl hlam.1

/-- The restricted spectrum of a commuting bicomplex matrix tuple is finite. -/
theorem bcMatrixRestrictedSpectrum_finite_of_commute {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (hcomm : ∀ i j, Commute (A i) (A j)) :
    (bcMatrixRestrictedSpectrum A).Finite := by
  have hcomm_proj := (commute_tuple_iff_projMatrix A).mp hcomm
  have hfin₀ := complexMatrixJointPointSpectrum_finite_of_commute (projMatrix₀ ∘ A) hcomm_proj.1
  have hfin₁ := complexMatrixJointPointSpectrum_finite_of_commute (projMatrix₁ ∘ A) hcomm_proj.2
  have hsub : bcMatrixRestrictedSpectrum A ⊆
      (fun p : (Fin m → ℂ) × (Fin m → ℂ) ↦ liftVec p.1 p.2) ''
        (complexMatrixJointPointSpectrum (projMatrix₀ ∘ A) ×ˢ
          complexMatrixJointPointSpectrum (projMatrix₁ ∘ A)) := by
    intro lam hlam
    exact ⟨(projVec₀ lam, projVec₁ lam), ⟨hlam.1, hlam.2⟩, (vec_eq_liftVec_proj lam).symm⟩
  exact ((hfin₀.prod hfin₁).image _).subset hsub

/-- A commuting tuple of `d × d` bicomplex matrices with `0 < d` has nonempty restricted
spectrum. -/
theorem bcMatrixRestrictedSpectrum_nonempty_of_commute {m d : ℕ} (hd : 0 < d)
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (hcomm : ∀ i j, Commute (A i) (A j)) :
    (bcMatrixRestrictedSpectrum A).Nonempty := by
  have hcomm_proj := (commute_tuple_iff_projMatrix A).mp hcomm
  obtain ⟨mu, hmu⟩ :=
    complexMatrixJointPointSpectrum_nonempty_of_commute hd (projMatrix₀ ∘ A) hcomm_proj.1
  obtain ⟨gam, hgam⟩ :=
    complexMatrixJointPointSpectrum_nonempty_of_commute hd (projMatrix₁ ∘ A) hcomm_proj.2
  exact ⟨liftVec mu gam,
    by rw [bcMatrixRestrictedSpectrum_eq_idem_sum]; exact ⟨mu, hmu, gam, hgam, rfl⟩⟩

/-- Predicate asserting that a bicomplex matrix `V` is unitary with respect to `bcConjTranspose`:
`V * V^* = 1` and `V^* * V = 1`. -/
def IsBicomplexUnitary {d : ℕ} (V : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) : Prop :=
  V * bcConjTranspose V = 1 ∧ bcConjTranspose V * V = 1

/-- Definitional characterization of `IsBicomplexUnitary`. -/
theorem isBicomplexUnitary_def {d : ℕ} (V : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    IsBicomplexUnitary V ↔ V * bcConjTranspose V = 1 ∧ bcConjTranspose V * V = 1 := Iff.rfl

/-- A bicomplex matrix `V` is bicomplex unitary iff both complex idempotent components lie in
`Matrix.unitaryGroup (Fin d) ℂ`. -/
theorem isBicomplexUnitary_iff_projMatrix {d : ℕ}
    (V : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    IsBicomplexUnitary V ↔
      projMatrix₀ V ∈ unitaryGroup (Fin d) ℂ ∧ projMatrix₁ V ∈ unitaryGroup (Fin d) ℂ := by
  rw [isBicomplexUnitary_def, matrix_ext_proj, matrix_ext_proj]
  simp only [projMatrix₀_mul, projMatrix₁_mul, projMatrix₀_bcConjTranspose,
    projMatrix₁_bcConjTranspose, projMatrix₀_one, projMatrix₁_one]
  have h₀ : projMatrix₀ V ∈ unitaryGroup (Fin d) ℂ ↔
      projMatrix₀ V * (projMatrix₀ V)ᴴ = 1 ∧ (projMatrix₀ V)ᴴ * projMatrix₀ V = 1 :=
    ⟨fun h ↦ ⟨by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp h,
        by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp h⟩,
      fun h ↦ mem_unitaryGroup_iff.mpr (by simpa [star_eq_conjTranspose] using h.1)⟩
  have h₁ : projMatrix₁ V ∈ unitaryGroup (Fin d) ℂ ↔
      projMatrix₁ V * (projMatrix₁ V)ᴴ = 1 ∧ (projMatrix₁ V)ᴴ * projMatrix₁ V = 1 :=
    ⟨fun h ↦ ⟨by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp h,
        by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp h⟩,
      fun h ↦ mem_unitaryGroup_iff.mpr (by simpa [star_eq_conjTranspose] using h.1)⟩
  tauto

/-- **Simultaneous bicomplex unitary upper-triangularization**: every commuting tuple of
bicomplex matrices is simultaneously unitarily upper-triangularizable by a bicomplex unitary
matrix `V = e₁ U₀ + e₂ U₁` constructed from complex unitary matrices `U₀, U₁`. -/
theorem exists_isBicomplexUnitary_forall_isUpperTriangular_of_commute {m d : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (hcomm : ∀ i j, Commute (A i) (A j)) :
    ∃ U₀ ∈ unitaryGroup (Fin d) ℂ, ∃ U₁ ∈ unitaryGroup (Fin d) ℂ,
      let V := liftMatrix U₀ U₁
      IsBicomplexUnitary V ∧ ∀ j : Fin m, (V * A j * bcConjTranspose V).IsUpperTriangular := by
  have hcomm_proj := (commute_tuple_iff_projMatrix A).mp hcomm
  obtain ⟨U₀, hU₀, htri₀⟩ :=
    exists_unitaryGroup_forall_isUpperTriangular_of_commute (projMatrix₀ ∘ A) hcomm_proj.1
  obtain ⟨U₁, hU₁, htri₁⟩ :=
    exists_unitaryGroup_forall_isUpperTriangular_of_commute (projMatrix₁ ∘ A) hcomm_proj.2
  refine ⟨U₀, hU₀, U₁, hU₁, ?_, fun j ↦ ?_⟩
  · rw [isBicomplexUnitary_iff_projMatrix]; simp [hU₀, hU₁]
  · rw [isUpperTriangular_iff_projMatrix]
    refine ⟨?_, ?_⟩
    · simpa [star_eq_conjTranspose] using htri₀ j
    · simpa [star_eq_conjTranspose] using htri₁ j

private lemma projMatrix₀_conj {d : ℕ} (V X : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₀ (V * X * bcConjTranspose V) =
      projMatrix₀ V * projMatrix₀ X * star (projMatrix₀ V) := by
  simp [star_eq_conjTranspose]

private lemma projMatrix₁_conj {d : ℕ} (V X : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    projMatrix₁ (V * X * bcConjTranspose V) =
      projMatrix₁ V * projMatrix₁ X * star (projMatrix₁ V) := by
  simp [star_eq_conjTranspose]

private lemma isUpperTriangular_projMatrix₀_conj {m d : ℕ}
    {A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)}
    {V : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)}
    (htri : ∀ j : Fin m, (V * A j * bcConjTranspose V).IsUpperTriangular) (j : Fin m) :
    (projMatrix₀ V * (projMatrix₀ ∘ A) j * star (projMatrix₀ V)).IsUpperTriangular := by
  dsimp only [Function.comp_apply]
  rw [← projMatrix₀_conj V (A j)]
  exact ((isUpperTriangular_iff_projMatrix _).mp (htri j)).1

private lemma isUpperTriangular_projMatrix₁_conj {m d : ℕ}
    {A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)}
    {V : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)}
    (htri : ∀ j : Fin m, (V * A j * bcConjTranspose V).IsUpperTriangular) (j : Fin m) :
    (projMatrix₁ V * (projMatrix₁ ∘ A) j * star (projMatrix₁ V)).IsUpperTriangular := by
  dsimp only [Function.comp_apply]
  rw [← projMatrix₁_conj V (A j)]
  exact ((isUpperTriangular_iff_projMatrix _).mp (htri j)).2

/-- Every diagonal tuple `( (V A₁ V^*)_{k,k}, …, (V A_m V^*)_{k,k} )` of a simultaneous
bicomplex unitary upper-triangularization lies in `σ_{r,p}(A)`. -/
theorem diag_mem_bcMatrixRestrictedSpectrum_of_isUpperTriangular {m d : ℕ}
    {A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)}
    (hcomm : ∀ i j, Commute (A i) (A j))
    {V : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)} (hV : IsBicomplexUnitary V)
    (htri : ∀ j : Fin m, (V * A j * bcConjTranspose V).IsUpperTriangular) (k : Fin d) :
    (fun j : Fin m ↦ (V * A j * bcConjTranspose V) k k) ∈ bcMatrixRestrictedSpectrum A := by
  have hcomm_proj := (commute_tuple_iff_projMatrix A).mp hcomm
  have hV_proj := (isBicomplexUnitary_iff_projMatrix V).mp hV
  have h₀ := diag_mem_complexMatrixJointPointSpectrum_of_isUpperTriangular
    (C := projMatrix₀ ∘ A) hcomm_proj.1 hV_proj.1 (isUpperTriangular_projMatrix₀_conj htri) k
  have h₁ := diag_mem_complexMatrixJointPointSpectrum_of_isUpperTriangular
    (C := projMatrix₁ ∘ A) hcomm_proj.2 hV_proj.2 (isUpperTriangular_projMatrix₁_conj htri) k
  have heq₀ : (fun j : Fin m ↦ Multicomplex.projℂ 1 0 ((V * A j * bcConjTranspose V) k k)) =
      fun j : Fin m ↦ (projMatrix₀ V * (projMatrix₀ ∘ A) j * star (projMatrix₀ V)) k k :=
    funext fun j ↦ by rw [← projMatrix₀_apply, projMatrix₀_conj V (A j)]; rfl
  have heq₁ : (fun j : Fin m ↦ Multicomplex.projℂ 1 1 ((V * A j * bcConjTranspose V) k k)) =
      fun j : Fin m ↦ (projMatrix₁ V * (projMatrix₁ ∘ A) j * star (projMatrix₁ V)) k k :=
    funext fun j ↦ by rw [← projMatrix₁_apply, projMatrix₁_conj V (A j)]; rfl
  exact ⟨heq₀ ▸ h₀, heq₁ ▸ h₁⟩

/-- Exact Cartesian diagonal-pair characterization of `σ_{r,p}(A)` under simultaneous bicomplex
unitary upper-triangularization. -/
theorem bcMatrixRestrictedSpectrum_eq_range_diag_pair {m d : ℕ}
    {A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)}
    (hcomm : ∀ i j, Commute (A i) (A j))
    {V : Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)} (hV : IsBicomplexUnitary V)
    (htri : ∀ j : Fin m, (V * A j * bcConjTranspose V).IsUpperTriangular) :
    bcMatrixRestrictedSpectrum A =
      Set.range (fun p : Fin d × Fin d ↦
        fun j : Fin m ↦
          projMatrix₀ (V * A j * bcConjTranspose V) p.1 p.1 • Multicomplex.canonIdem ℝ 1 0 +
            projMatrix₁ (V * A j * bcConjTranspose V) p.2 p.2 • Multicomplex.canonIdem ℝ 1 1) := by
  have hcomm_proj := (commute_tuple_iff_projMatrix A).mp hcomm
  have hV_proj := (isBicomplexUnitary_iff_projMatrix V).mp hV
  have hr₀ := complexMatrixJointPointSpectrum_eq_range_diag
    (C := projMatrix₀ ∘ A) hcomm_proj.1 hV_proj.1 (isUpperTriangular_projMatrix₀_conj htri)
  have hr₁ := complexMatrixJointPointSpectrum_eq_range_diag
    (C := projMatrix₁ ∘ A) hcomm_proj.2 hV_proj.2 (isUpperTriangular_projMatrix₁_conj htri)
  rw [bcMatrixRestrictedSpectrum_eq_idem_sum]
  ext lam
  constructor
  · rintro ⟨mu, hmu, gam, hgam, rfl⟩
    rw [hr₀] at hmu; rw [hr₁] at hgam
    obtain ⟨k, rfl⟩ := hmu; obtain ⟨l, rfl⟩ := hgam
    exact ⟨(k, l), funext fun j ↦ by
      dsimp only; rw [projMatrix₀_conj V (A j), projMatrix₁_conj V (A j)]; rfl⟩
  · rintro ⟨⟨k, l⟩, rfl⟩
    refine ⟨fun j ↦ (projMatrix₀ V * (projMatrix₀ ∘ A) j * star (projMatrix₀ V)) k k, ?_,
      fun j ↦ (projMatrix₁ V * (projMatrix₁ ∘ A) j * star (projMatrix₁ V)) l l, ?_, ?_⟩
    · rw [hr₀]; exact ⟨k, rfl⟩
    · rw [hr₁]; exact ⟨l, rfl⟩
    · funext j; dsimp only; rw [projMatrix₀_conj V (A j), projMatrix₁_conj V (A j)]; rfl

/-- Counterexample showing that for `d = 2, m = 1`, no simultaneous bicomplex unitary
upper-triangularization can realize all elements of `σ_{r,p}(A)` as the `d` diagonal tuples
`{ (V A_j V^*)_{i,i} | i : Fin 2 }`. -/
theorem exists_not_bcMatrixRestrictedSpectrum_eq_range_diag :
    ∃ A : Fin 1 → Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2),
      (∀ i j, Commute (A i) (A j)) ∧
      ∀ V : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2),
        IsBicomplexUnitary V →
        (∀ j, (V * A j * bcConjTranspose V).IsUpperTriangular) →
        bcMatrixRestrictedSpectrum A ≠
          Set.range (fun i : Fin 2 ↦ fun j : Fin 1 ↦ (V * A j * bcConjTranspose V) i i) := by
  let D : Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2) := diagonal ![0, 1]
  let A : Fin 1 → Matrix (Fin 2) (Fin 2) (Multicomplex ℝ 2) := fun _ ↦ D
  refine ⟨A, fun _ _ ↦ rfl, fun V _ _ heq ↦ ?_⟩
  let f : Fin 2 × Fin 2 → Fin 1 → Multicomplex ℝ 2 :=
    fun p _ ↦
      ((p.1 : ℕ) : ℂ) • Multicomplex.canonIdem ℝ 1 0 +
        ((p.2 : ℕ) : ℂ) • Multicomplex.canonIdem ℝ 1 1
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hpq
    have h0 := congrFun hpq 0
    have h1 := congrArg (Multicomplex.projℂ 1 0) h0
    have h2 := congrArg (Multicomplex.projℂ 1 1) h0
    simp only [f, map_add, map_smul, Multicomplex.projℂ_canonIdem, Fin.isValue, ↓reduceIte,
      smul_eq_mul, mul_one, zero_ne_one, mul_zero, add_zero, one_ne_zero, zero_add] at h1 h2
    exact Prod.ext (Fin.ext (Nat.cast_injective (R := ℂ) h1))
      (Fin.ext (Nat.cast_injective (R := ℂ) h2))
  have hf_mem : ∀ p : Fin 2 × Fin 2, f p ∈ bcMatrixRestrictedSpectrum A := by
    rintro ⟨a, b⟩
    have ha_eig : (fun _ : Fin 1 ↦ ((a : ℕ) : ℂ)) ∈
        complexMatrixJointPointSpectrum (projMatrix₀ ∘ A) := by
      refine ⟨Pi.single a 1, fun h ↦ by simpa using congrFun h a, fun _ ↦ ?_⟩
      ext r; fin_cases a <;> fin_cases r <;>
        simp [A, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hb_eig : (fun _ : Fin 1 ↦ ((b : ℕ) : ℂ)) ∈
        complexMatrixJointPointSpectrum (projMatrix₁ ∘ A) := by
      refine ⟨Pi.single b 1, fun h ↦ by simpa using congrFun h b, fun _ ↦ ?_⟩
      ext r; fin_cases b <;> fin_cases r <;>
        simp [A, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [bcMatrixRestrictedSpectrum_eq_idem_sum]
    exact ⟨_, ha_eig, _, hb_eig, rfl⟩
  let g : Fin 2 → Fin 1 → Multicomplex ℝ 2 := fun i j ↦ (V * A j * bcConjTranspose V) i i
  have hsub : Set.range f ⊆ Set.range g := by
    rintro _ ⟨p, rfl⟩; rw [← heq]; exact hf_mem p
  have hcard : Nat.card (Set.range f) ≤ Nat.card (Set.range g) :=
    Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hf_card : Nat.card (Set.range f) = 4 := by
    rw [Nat.card_congr (Equiv.ofInjective f hf_inj).symm, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin]
  have hg_card : Nat.card (Set.range g) ≤ 2 :=
    (Finite.card_range_le g).trans_eq (by simp)
  omega

end RestrictedSpectrum

/-! ### $\ell^p$ Norms, Geometric Spectral Radius, and Spectral Radius Inequality -/

section SpectralRadius

/-- Vector $\ell^p$ norm `‖x‖_p = (∑ i, ‖x i‖ ^ p) ^ (1 / p)` on `Fin d → ℂ`. -/
def vecLpNorm {d : ℕ} (p : ℝ) (x : Fin d → ℂ) : ℝ :=
  (∑ i : Fin d, ‖x i‖ ^ p) ^ (1 / p)

/-- Definitional expansion of `vecLpNorm`. -/
theorem vecLpNorm_def {d : ℕ} (p : ℝ) (x : Fin d → ℂ) :
    vecLpNorm p x = (∑ i : Fin d, ‖x i‖ ^ p) ^ (1 / p) := rfl

/-- `vecLpNorm p x` is always nonnegative. -/
theorem vecLpNorm_nonneg {d : ℕ} (p : ℝ) (x : Fin d → ℂ) : 0 ≤ vecLpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _

/-- `vecLpNorm p 0 = 0` for `p ≠ 0`. -/
@[simp]
theorem vecLpNorm_zero {d : ℕ} {p : ℝ} (hp : p ≠ 0) :
    vecLpNorm p (0 : Fin d → ℂ) = 0 := by
  rw [vecLpNorm_def, one_div]
  simp [Real.zero_rpow hp, Real.zero_rpow (inv_ne_zero hp)]

/-- Scaling homogeneity of `vecLpNorm` for `0 < p`: `‖c • x‖_p = ‖c‖ * ‖x‖_p`. -/
theorem vecLpNorm_smul {d : ℕ} {p : ℝ} (hp : 0 < p) (c : ℂ) (x : Fin d → ℂ) :
    vecLpNorm p (c • x) = ‖c‖ * vecLpNorm p x := by
  rw [vecLpNorm_def, vecLpNorm_def, one_div]
  have hsum : ∑ i : Fin d, ‖(c • x) i‖ ^ p = ‖c‖ ^ p * ∑ i : Fin d, ‖x i‖ ^ p := by
    calc
      ∑ i : Fin d, ‖(c • x) i‖ ^ p = ∑ i : Fin d, (‖c‖ * ‖x i‖) ^ p :=
        Finset.sum_congr rfl fun i _ ↦ by rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      _ = ∑ i : Fin d, ‖c‖ ^ p * ‖x i‖ ^ p :=
        Finset.sum_congr rfl fun i _ ↦ Real.mul_rpow (norm_nonneg c) (norm_nonneg (x i))
      _ = ‖c‖ ^ p * ∑ i : Fin d, ‖x i‖ ^ p := (Finset.mul_sum _ _ _).symm
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
    Real.rpow_rpow_inv (norm_nonneg c) hp.ne']

/-- Raising `vecLpNorm p x` to the `p`-th power recovers `∑ i, ‖x i‖ ^ p`. -/
theorem vecLpNorm_rpow {d : ℕ} {p : ℝ} (hp : p ≠ 0) (x : Fin d → ℂ) :
    vecLpNorm p x ^ p = ∑ i : Fin d, ‖x i‖ ^ p := by
  rw [vecLpNorm_def, one_div]
  exact Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hp

/-- Every nonzero vector has strictly positive `vecLpNorm`. -/
theorem vecLpNorm_pos_of_ne_zero {d : ℕ} (p : ℝ) {x : Fin d → ℂ} (hx : x ≠ 0) :
    0 < vecLpNorm p x := by
  have hex : ∃ i : Fin d, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  obtain ⟨i, hi⟩ := hex
  have hterm : 0 < ‖x i‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hi) p
  exact Real.rpow_pos_of_pos (lt_of_lt_of_le hterm (Finset.single_le_sum
    (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ i))) _

/-- Normalizing a nonzero vector by `(vecLpNorm p x)⁻¹` yields unit `ℓ^p` norm. -/
theorem vecLpNorm_normalize {d : ℕ} {p : ℝ} (hp : 0 < p) {x : Fin d → ℂ} (hx : x ≠ 0) :
    vecLpNorm p (((vecLpNorm p x)⁻¹ : ℂ) • x) = 1 := by
  have hpos : 0 < vecLpNorm p x := vecLpNorm_pos_of_ne_zero p hx
  rw [vecLpNorm_smul hp, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    inv_mul_cancel₀ hpos.ne']

/-- Every coordinate of a `vecLpNorm`-unit vector has modulus at most `1`. -/
theorem norm_apply_le_one_of_vecLpNorm_eq_one {d : ℕ} {p : ℝ} (hp : 0 < p)
    {x : Fin d → ℂ} (hx : vecLpNorm p x = 1) (k : Fin d) :
    ‖x k‖ ≤ 1 := by
  have hpow : ‖x k‖ ^ p ≤ 1 := by
    calc
      ‖x k‖ ^ p ≤ ∑ i : Fin d, ‖x i‖ ^ p :=
        Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ k)
      _ = vecLpNorm p x ^ p := (vecLpNorm_rpow hp.ne' x).symm
      _ = 1 := by rw [hx, Real.one_rpow]
  by_contra hgt; push Not at hgt
  linarith [Real.one_lt_rpow hgt hp]

/-- Bicomplex tuple $\ell^p$ gauge `‖λ‖_p = √((‖μ‖_p + ‖γ‖_p) / 2)`. -/
def bcTupleNorm {m : ℕ} (p : ℝ) (lam : Fin m → Multicomplex ℝ 2) : ℝ :=
  Real.sqrt ((vecLpNorm p (projVec₀ lam) + vecLpNorm p (projVec₁ lam)) / 2)

/-- Definitional expansion of `bcTupleNorm`. -/
theorem bcTupleNorm_def {m : ℕ} (p : ℝ) (lam : Fin m → Multicomplex ℝ 2) :
    bcTupleNorm p lam =
      Real.sqrt (((∑ k : Fin m, ‖Multicomplex.projℂ 1 0 (lam k)‖ ^ p) ^ (1 / p) +
        (∑ k : Fin m, ‖Multicomplex.projℂ 1 1 (lam k)‖ ^ p) ^ (1 / p)) / 2) := rfl

/-- Squared formula `‖λ‖_p ^ 2 = (‖μ‖_p + ‖γ‖_p) / 2`. -/
theorem bcTupleNorm_sq {m : ℕ} (p : ℝ) (lam : Fin m → Multicomplex ℝ 2) :
    bcTupleNorm p lam ^ 2 = (vecLpNorm p (projVec₀ lam) + vecLpNorm p (projVec₁ lam)) / 2 :=
  Real.sq_sqrt (div_nonneg (add_nonneg (vecLpNorm_nonneg p _) (vecLpNorm_nonneg p _)) (by norm_num))

/-- `bcTupleNorm p lam` is nonnegative. -/
theorem bcTupleNorm_nonneg {m : ℕ} (p : ℝ) (lam : Fin m → Multicomplex ℝ 2) :
    0 ≤ bcTupleNorm p lam := Real.sqrt_nonneg _

/-- Complex tuple $\ell^p$ operator norm
`‖C‖_p = sup_{‖x‖_p = 1} (∑ j, ‖C j *ᵥ x‖_p ^ p) ^ (1 / p)`. -/
def tupleOpNorm {m d : ℕ} (p : ℝ) (C : Fin m → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup { (∑ j : Fin m, vecLpNorm p (C j *ᵥ x) ^ p) ^ (1 / p) |
    (x : Fin d → ℂ) (_ : vecLpNorm p x = 1) }

/-- Definitional expansion of `tupleOpNorm`. -/
theorem tupleOpNorm_def {m d : ℕ} (p : ℝ) (C : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    tupleOpNorm p C =
      sSup { (∑ j : Fin m, vecLpNorm p (C j *ᵥ x) ^ p) ^ (1 / p) |
        (x : Fin d → ℂ) (_ : vecLpNorm p x = 1) } := rfl

/-- Bicomplex tuple $\ell^p$ operator gauge `‖T‖_p = √((‖T₁‖_p + ‖T₂‖_p) / 2)`. -/
def bcTupleOpNorm {m d : ℕ} (p : ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) : ℝ :=
  Real.sqrt ((tupleOpNorm p (projMatrix₀ ∘ A) + tupleOpNorm p (projMatrix₁ ∘ A)) / 2)

/-- Definitional expansion of `bcTupleOpNorm`. -/
theorem bcTupleOpNorm_def {m d : ℕ} (p : ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    bcTupleOpNorm p A =
      Real.sqrt ((tupleOpNorm p (projMatrix₀ ∘ A) + tupleOpNorm p (projMatrix₁ ∘ A)) / 2) := rfl

/-- Complex tuple geometric spectral radius `r_p(C) = sup { ‖μ‖_p | μ ∈ σ_p(C) }`. -/
def complexTupleSpectralRadius {m d : ℕ} (p : ℝ)
    (C : Fin m → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup (vecLpNorm p '' complexMatrixJointPointSpectrum C)

/-- Definitional expansion of `complexTupleSpectralRadius`. -/
theorem complexTupleSpectralRadius_def {m d : ℕ} (p : ℝ)
    (C : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    complexTupleSpectralRadius p C =
      sSup (vecLpNorm p '' complexMatrixJointPointSpectrum C) := rfl

/-- Bicomplex tuple geometric spectral radius
`r_p(A) = sup { ‖λ‖_p | λ ∈ σ_{r,p}(A) }`. -/
def bcSpectralRadius {m d : ℕ} (p : ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) : ℝ :=
  sSup (bcTupleNorm p '' bcMatrixRestrictedSpectrum A)

/-- Definitional expansion of `bcSpectralRadius`. -/
theorem bcSpectralRadius_def {m d : ℕ} (p : ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2)) :
    bcSpectralRadius p A = sSup (bcTupleNorm p '' bcMatrixRestrictedSpectrum A) := rfl

/-- The set defining `tupleOpNorm p C` is bounded above for every `0 < p`. -/
theorem bddAbove_tupleOpNorm_set {m d : ℕ} {p : ℝ} (hp : 0 < p)
    (C : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    BddAbove { (∑ j : Fin m, vecLpNorm p (C j *ᵥ x) ^ p) ^ (1 / p) |
      (x : Fin d → ℂ) (_ : vecLpNorm p x = 1) } := by
  refine ⟨(∑ j : Fin m, ∑ i : Fin d, (∑ k : Fin d, ‖C j i k‖) ^ p) ^ (1 / p), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hinner : ∑ j : Fin m, vecLpNorm p (C j *ᵥ x) ^ p ≤
      ∑ j : Fin m, ∑ i : Fin d, (∑ k : Fin d, ‖C j i k‖) ^ p := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [vecLpNorm_rpow hp.ne']
    refine Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
    rw [mulVec, dotProduct]
    calc
      ‖∑ k : Fin d, C j i k * x k‖ ≤ ∑ k : Fin d, ‖C j i k * x k‖ := norm_sum_le _ _
      _ = ∑ k : Fin d, ‖C j i k‖ * ‖x k‖ := Finset.sum_congr rfl fun k _ ↦ norm_mul _ _
      _ ≤ ∑ k : Fin d, ‖C j i k‖ := Finset.sum_le_sum fun k _ ↦
        mul_le_of_le_one_right (norm_nonneg _) (norm_apply_le_one_of_vecLpNorm_eq_one hp hx k)
  exact Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (vecLpNorm_nonneg p _) p)
    hinner (one_div_nonneg.mpr hp.le)

/-- `tupleOpNorm p C` is nonnegative for every `0 < p`. -/
theorem tupleOpNorm_nonneg {m d : ℕ} {p : ℝ} (hp : 0 < p)
    (C : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ tupleOpNorm p C := by
  by_cases hd : 0 < d
  · let x₀ : Fin d → ℂ := Pi.single ⟨0, hd⟩ 1
    have hx₀ : vecLpNorm p x₀ = 1 := by
      rw [vecLpNorm_def]
      have hsum : ∑ i : Fin d, ‖x₀ i‖ ^ p = 1 := by
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp [x₀]
        · intro i _ hi; simp [x₀, hi, Real.zero_rpow hp.ne']
        · exact fun h ↦ absurd (Finset.mem_univ _) h
      rw [hsum, Real.one_rpow]
    have hnn : 0 ≤ (∑ j : Fin m, vecLpNorm p (C j *ᵥ x₀) ^ p) ^ (1 / p) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (vecLpNorm_nonneg p _) p) _
    exact hnn.trans (le_csSup (bddAbove_tupleOpNorm_set hp C) ⟨x₀, hx₀, rfl⟩)
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have hempty : { (∑ j : Fin m, vecLpNorm p (C j *ᵥ x) ^ p) ^ (1 / p) |
        (x : Fin 0 → ℂ) (_ : vecLpNorm p x = 1) } = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro x hx
      rw [Subsingleton.elim x 0, vecLpNorm_zero hp.ne'] at hx
      norm_num at hx
    rw [tupleOpNorm_def, hempty, Real.sSup_empty]

/-- For every `0 < p` and every joint eigenvalue `μ ∈ σ_p(C)`, `‖μ‖_p ≤ ‖C‖_p`. -/
theorem vecLpNorm_le_tupleOpNorm_of_mem {m d : ℕ} {p : ℝ} (hp : 0 < p)
    {C : Fin m → Matrix (Fin d) (Fin d) ℂ} {mu : Fin m → ℂ}
    (hmu : mu ∈ complexMatrixJointPointSpectrum C) :
    vecLpNorm p mu ≤ tupleOpNorm p C := by
  obtain ⟨x, hx0, heig⟩ := hmu
  let u : Fin d → ℂ := ((vecLpNorm p x)⁻¹ : ℂ) • x
  have hu_norm : vecLpNorm p u = 1 := vecLpNorm_normalize hp hx0
  have heig_u : ∀ j : Fin m, C j *ᵥ u = mu j • u := fun j ↦ by
    calc
      C j *ᵥ u = ((vecLpNorm p x)⁻¹ : ℂ) • (C j *ᵥ x) := mulVec_smul (C j) _ x
      _ = mu j • u := by rw [heig j, smul_comm]
  have heq : vecLpNorm p mu = (∑ j : Fin m, vecLpNorm p (C j *ᵥ u) ^ p) ^ (1 / p) := by
    rw [vecLpNorm_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [heig_u j, vecLpNorm_smul hp, hu_norm, mul_one]
  rw [heq]
  exact le_csSup (bddAbove_tupleOpNorm_set hp C) ⟨u, hu_norm, rfl⟩

/-- Complex spectral radius inequality `r_p(C) ≤ ‖C‖_p` for `1 ≤ p` and commuting complex matrix
tuples. -/
theorem complexTupleSpectralRadius_le_tupleOpNorm {m d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (C : Fin m → Matrix (Fin d) (Fin d) ℂ) (hcomm : ∀ i j, Commute (C i) (C j)) :
    complexTupleSpectralRadius p C ≤ tupleOpNorm p C := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  by_cases hd : 0 < d
  · obtain ⟨mu₀, hmu₀⟩ := complexMatrixJointPointSpectrum_nonempty_of_commute hd C hcomm
    refine csSup_le ⟨vecLpNorm p mu₀, mu₀, hmu₀, rfl⟩ ?_
    rintro _ ⟨mu, hmu, rfl⟩
    exact vecLpNorm_le_tupleOpNorm_of_mem hp_pos hmu
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst hd0
    have hempty : complexMatrixJointPointSpectrum C = ∅ := by
      ext mu
      simp only [mem_complexMatrixJointPointSpectrum_iff, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]
      intro x hx; exact absurd (Subsingleton.elim x 0) hx
    rw [complexTupleSpectralRadius_def, hempty, Set.image_empty, Real.sSup_empty]
    exact tupleOpNorm_nonneg hp_pos C

/-- When `0 < d` and `A` commutes pairwise, `r_p(A)` is attained at some `λ ∈ σ_{r,p}(A)`. -/
theorem bcSpectralRadius_mem_image {m d : ℕ} (hd : 0 < d) (p : ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (hcomm : ∀ i j, Commute (A i) (A j)) :
    bcSpectralRadius p A ∈ bcTupleNorm p '' bcMatrixRestrictedSpectrum A := by
  have hfin := (bcMatrixRestrictedSpectrum_finite_of_commute A hcomm).image (bcTupleNorm p)
  obtain ⟨lam, hlam⟩ := bcMatrixRestrictedSpectrum_nonempty_of_commute hd A hcomm
  exact Set.Nonempty.csSup_mem ⟨bcTupleNorm p lam, lam, hlam, rfl⟩ hfin

/-- Intermediate bound `r_p(A) ≤ √((r_p(A') + r_p(A'')) / 2)` for `0 < d` and commuting `A`. -/
theorem bcSpectralRadius_le_sqrt_complexTupleSpectralRadius {m d : ℕ} (hd : 0 < d) (p : ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (hcomm : ∀ i j, Commute (A i) (A j)) :
    bcSpectralRadius p A ≤
      Real.sqrt ((complexTupleSpectralRadius p (projMatrix₀ ∘ A) +
        complexTupleSpectralRadius p (projMatrix₁ ∘ A)) / 2) := by
  have hcomm_proj := (commute_tuple_iff_projMatrix A).mp hcomm
  have hbdd₀ := ((complexMatrixJointPointSpectrum_finite_of_commute _ hcomm_proj.1).image
    (vecLpNorm p)).bddAbove
  have hbdd₁ := ((complexMatrixJointPointSpectrum_finite_of_commute _ hcomm_proj.2).image
    (vecLpNorm p)).bddAbove
  obtain ⟨lam₀, hlam₀⟩ := bcMatrixRestrictedSpectrum_nonempty_of_commute hd A hcomm
  refine csSup_le ⟨bcTupleNorm p lam₀, lam₀, hlam₀, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  have h₀ : vecLpNorm p (projVec₀ lam) ≤ complexTupleSpectralRadius p (projMatrix₀ ∘ A) :=
    le_csSup hbdd₀ ⟨projVec₀ lam, hlam.1, rfl⟩
  have h₁ : vecLpNorm p (projVec₁ lam) ≤ complexTupleSpectralRadius p (projMatrix₁ ∘ A) :=
    le_csSup hbdd₁ ⟨projVec₁ lam, hlam.2, rfl⟩
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (by norm_num))

/-- **Bicomplex geometric spectral radius inequality**: for all `1 ≤ p`, `0 < d`, and commuting
bicomplex matrix tuples `A`, `r_p(A) ≤ ‖A‖_p`. -/
theorem bcSpectralRadius_le_bcTupleOpNorm {m d : ℕ} {p : ℝ} (hp : 1 ≤ p) (hd : 0 < d)
    (A : Fin m → Matrix (Fin d) (Fin d) (Multicomplex ℝ 2))
    (hcomm : ∀ i j, Commute (A i) (A j)) :
    bcSpectralRadius p A ≤ bcTupleOpNorm p A := by
  have hcomm_proj := (commute_tuple_iff_projMatrix A).mp hcomm
  have hr₀ := complexTupleSpectralRadius_le_tupleOpNorm hp (projMatrix₀ ∘ A) hcomm_proj.1
  have hr₁ := complexTupleSpectralRadius_le_tupleOpNorm hp (projMatrix₁ ∘ A) hcomm_proj.2
  exact (bcSpectralRadius_le_sqrt_complexTupleSpectralRadius hd p A hcomm).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (add_le_add hr₀ hr₁) (by norm_num)))

/-- Witness showing that omitting the exponent `p` inside `∑ j, ‖A_j' x‖_p` in the complex tuple
operator norm violates `r_p(T) ≤ ‖T‖_p` already for the `1 × 1` scalar matrix `A₁ = 4` at
`p = 2` (`r_2(A) = 2 > √2`). -/
theorem exists_not_bcSpectralRadius_le_literal_opNorm :
    ∃ A : Fin 1 → Matrix (Fin 1) (Fin 1) (Multicomplex ℝ 2),
      (∀ i j, Commute (A i) (A j)) ∧
      let opLit := fun C : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ ↦
        sSup { (∑ j : Fin 1, vecLpNorm 2 (C j *ᵥ x)) ^ (1 / 2 : ℝ) |
          (x : Fin 1 → ℂ) (_ : vecLpNorm 2 x = 1) }
      let bcOpLit := Real.sqrt ((opLit (projMatrix₀ ∘ A) + opLit (projMatrix₁ ∘ A)) / 2)
      bcOpLit < bcSpectralRadius 2 A := by
  let A : Fin 1 → Matrix (Fin 1) (Fin 1) (Multicomplex ℝ 2) :=
    fun _ ↦ Matrix.of fun _ _ ↦ (4 : Multicomplex ℝ 2)
  refine ⟨A, fun _ _ ↦ rfl, ?_⟩
  dsimp only
  let lam : Fin 1 → Multicomplex ℝ 2 := fun _ ↦ (4 : Multicomplex ℝ 2)
  have hproj4 : ∀ k : Fin 2, Multicomplex.projℂ 1 k (4 : Multicomplex ℝ 2) = 4 := fun k ↦
    map_ofNat (Multicomplex.projℂ 1 k) 4
  have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlam : lam ∈ bcMatrixRestrictedSpectrum A := by
    have h4C : ∀ C : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ, C 0 0 0 = 4 →
        (fun _ : Fin 1 ↦ (4 : ℂ)) ∈ complexMatrixJointPointSpectrum C := by
      intro C hC
      refine ⟨fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0, fun j ↦ ?_⟩
      fin_cases j; ext i; fin_cases i; simp [Matrix.mulVec, dotProduct, hC]
    have h0 : (fun i ↦ Multicomplex.projℂ 1 0 (lam i)) = fun _ ↦ (4 : ℂ) :=
      funext fun _ ↦ hproj4 0
    have h1 : (fun i ↦ Multicomplex.projℂ 1 1 (lam i)) = fun _ ↦ (4 : ℂ) :=
      funext fun _ ↦ hproj4 1
    rw [mem_bcMatrixRestrictedSpectrum_iff, h0, h1]
    exact ⟨h4C _ (by simp [A, hproj4 0]), h4C _ (by simp [A, hproj4 1])⟩
  have hlam_norm : bcTupleNorm 2 lam = 2 := by
    have hv : ∀ k : Fin 2, (∑ i : Fin 1, ‖Multicomplex.projℂ 1 k (lam i)‖ ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) = 4 := fun k ↦ by
      simp only [Fin.sum_univ_one, lam, hproj4 k]
      rw [show ‖(4 : ℂ)‖ = 4 by norm_num, Real.rpow_two]
      norm_num [h16]
    rw [bcTupleNorm_def, hv 0, hv 1, show (4 + 4 : ℝ) / 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hr_ge : 2 ≤ bcSpectralRadius 2 A := by
    have hbdd : BddAbove (bcTupleNorm 2 '' bcMatrixRestrictedSpectrum A) :=
      ((bcMatrixRestrictedSpectrum_finite_of_commute A fun _ _ ↦ rfl).image _).bddAbove
    calc
      (2 : ℝ) = bcTupleNorm 2 lam := hlam_norm.symm
      _ ≤ bcSpectralRadius 2 A := le_csSup hbdd ⟨lam, hlam, rfl⟩
  have hop_val : ∀ C : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ, C 0 0 0 = 4 →
      sSup { (∑ j : Fin 1, vecLpNorm 2 (C j *ᵥ x)) ^ (1 / 2 : ℝ) |
        (x : Fin 1 → ℂ) (_ : vecLpNorm 2 x = 1) } ≤ 2 := by
    intro C hC
    refine csSup_le ⟨_, ⟨fun _ ↦ 1, by simp [vecLpNorm_def], rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x 0‖ = 1 := by
      have hsq : ‖x 0‖ ^ (2 : ℝ) = 1 := by
        simpa [hx] using (vecLpNorm_rpow (d := 1) (p := 2) (by norm_num) x).symm
      rw [Real.rpow_two] at hsq
      nlinarith [norm_nonneg (x 0)]
    have hvec : vecLpNorm 2 (C 0 *ᵥ x) = 4 := by
      rw [vecLpNorm_def, Fin.sum_univ_one]
      have hentry : (C 0 *ᵥ x) 0 = 4 * x 0 := by simp [Matrix.mulVec, dotProduct, hC]
      rw [hentry, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num, hx_norm, mul_one, Real.rpow_two]
      norm_num [h16]
    simp only [Fin.sum_univ_one, hvec, h4half, le_refl]
  have h0_le := hop_val (projMatrix₀ ∘ A) (by simp [A, hproj4 0])
  have h1_le := hop_val (projMatrix₁ ∘ A) (by simp [A, hproj4 1])
  have hsqrt : Real.sqrt ((sSup { (∑ j : Fin 1, vecLpNorm 2 ((projMatrix₀ ∘ A) j *ᵥ x)) ^
        (1 / 2 : ℝ) | (x : Fin 1 → ℂ) (_ : vecLpNorm 2 x = 1) } +
      sSup { (∑ j : Fin 1, vecLpNorm 2 ((projMatrix₁ ∘ A) j *ᵥ x)) ^ (1 / 2 : ℝ) |
        (x : Fin 1 → ℂ) (_ : vecLpNorm 2 x = 1) }) / 2) ≤ Real.sqrt 2 :=
    Real.sqrt_le_sqrt (by linarith)
  have hlt : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact lt_of_le_of_lt hsqrt (lt_of_lt_of_le hlt hr_ge)

end SpectralRadius

end Papers.arxiv_2409_09038

end
