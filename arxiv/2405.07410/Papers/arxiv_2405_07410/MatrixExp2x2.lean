module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Ni, Yihao Zhao, Zhonghan Hu,
   "Non-unique Hamiltonians for Discrete Symplectic Dynamics", arXiv:2405.07410,
   https://arxiv.org/abs/2405.07410, DOI: https://doi.org/10.1063/5.0221014. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Two-by-Two Symplectic Matrices, Cayley-Hamilton Reduction, and Traceless Matrix Exponentials

Foundational `2 × 2` linear algebra and matrix exponential identities for discrete symplectic
dynamics (`arXiv:2405.07410`):

1. **Symplectic condition (`Matrix.symplecticGroup Unit R`)**: equivalence between membership in
   Mathlib's canonical symplectic group `Matrix.symplecticGroup Unit R` (via the canonical block
   equivalence `Fin 2 ≃ Unit ⊕ Unit`) and the unit determinant condition `R₁ R₄ - R₂ R₃ = 1`.
2. **Cayley-Hamilton reduction**: for any `Z : Matrix (Fin 2) (Fin 2) ℂ`, `NormedSpace.exp Z`
   lies in the `ℂ`-linear span of `1` and `Z`, yielding `a • Z + b • 1 = NormedSpace.exp Z`.
3. **Closed-form traceless matrix exponential**: for traceless `Z = mat2 z₁ z₂ z₃ (-z₁)` over
   `ℂ` with `z₁ ^ 2 + z₂ * z₃ = ω ^ 2`,
   `NormedSpace.exp Z = Complex.cosh ω • 1 + (Complex.sinh ω / ω) • Z` (and `1 + Z` when
   `z₁ ^ 2 + z₂ * z₃ = 0`), together with `det (NormedSpace.exp Z) = 1`.
4. **Jordan normal form similarity**: any `2 × 2` matrix `R` over a field with `det R = 1`,
   `trace R = ±2`, and `R ≠ ±1` is conjugate to `mat2 (±1) 1 0 (±1)`.

## Main declarations

* `Papers.arxiv_2405_07410.mat2`, `Papers.arxiv_2405_07410.finTwoSumUnitEquiv`: explicit
  `2 × 2` matrix constructor and canonical `Fin 2 ≃ Unit ⊕ Unit` reindexing.
* `Papers.arxiv_2405_07410.mem_symplecticGroup_iff_det_eq_one`,
  `Papers.arxiv_2405_07410.mat2_mem_symplecticGroup_iff`: equivalence between
  `Matrix.symplecticGroup Unit R` and `det R = 1`.
* `Papers.arxiv_2405_07410.mat2_cayley_hamilton`,
  `Papers.arxiv_2405_07410.traceless_sq`,
  `Papers.arxiv_2405_07410.exists_smul_add_smul_one_eq_exp`: Cayley-Hamilton identity and
  linear span representation `a • Z + b • 1 = NormedSpace.exp Z`.
* `Papers.arxiv_2405_07410.exists_complex_sq_eq`,
  `Papers.arxiv_2405_07410.exp_traceless_eq_one_add`,
  `Papers.arxiv_2405_07410.exp_traceless_eq_cosh_sinh`,
  `Papers.arxiv_2405_07410.det_exp_of_trace_eq_zero`: closed-form exponential and unit
  determinant for traceless `2 × 2` complex matrices.
* `Papers.arxiv_2405_07410.exists_jordan_conj_of_trace_eq_two`,
  `Papers.arxiv_2405_07410.exists_jordan_conj_of_trace_eq_neg_two`: Jordan normal form
  similarity for parabolic/anti-parabolic `2 × 2` matrices.

## Source correspondence

* `nonunique.tex`:
  * Symplectic condition `R₁ R₄ - R₂ R₃ = 1` (line 54): `mem_symplecticGroup_iff_det_eq_one`,
    `mat2_mem_symplecticGroup_iff`.
  * `\label{eq:jordan}` (line 76): `exists_jordan_conj_of_trace_eq_two`,
    `exists_jordan_conj_of_trace_eq_neg_two`.
  * `\label{eq:ez}` and Cayley-Hamilton identity (lines 87–91): `mat2_cayley_hamilton`,
    `traceless_sq`.
  * `\label{eq:coeff}` (line 94): `exists_smul_add_smul_one_eq_exp`.
  * Exponential trace-determinant identity (line 102): `det_exp_of_trace_eq_zero`.

## Formalization Notes

None.
-/

public section

open Matrix NormedSpace

namespace Papers.arxiv_2405_07410

section MatrixBasics

variable {R : Type*}

/-- Construct an explicit `2 × 2` matrix with entries `r₁, r₂, r₃, r₄` over `R`. -/
def mat2 (r₁ r₂ r₃ r₄ : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => r₁
    | 0, 1 => r₂
    | 1, 0 => r₃
    | 1, 1 => r₄

/-- Definitional unfolding of `mat2`. -/
theorem mat2_def (r₁ r₂ r₃ r₄ : R) :
    mat2 r₁ r₂ r₃ r₄ =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => r₁
        | 0, 1 => r₂
        | 1, 0 => r₃
        | 1, 1 => r₄ := by rfl

@[simp] theorem mat2_apply_zero_zero (r₁ r₂ r₃ r₄ : R) :
    mat2 r₁ r₂ r₃ r₄ 0 0 = r₁ := by rfl

@[simp] theorem mat2_apply_zero_one (r₁ r₂ r₃ r₄ : R) :
    mat2 r₁ r₂ r₃ r₄ 0 1 = r₂ := by rfl

@[simp] theorem mat2_apply_one_zero (r₁ r₂ r₃ r₄ : R) :
    mat2 r₁ r₂ r₃ r₄ 1 0 = r₃ := by rfl

@[simp] theorem mat2_apply_one_one (r₁ r₂ r₃ r₄ : R) :
    mat2 r₁ r₂ r₃ r₄ 1 1 = r₄ := by rfl

/-- Eta expansion of any `2 × 2` matrix in terms of its four entries. -/
theorem mat2_eta (A : Matrix (Fin 2) (Fin 2) R) :
    mat2 (A 0 0) (A 0 1) (A 1 0) (A 1 1) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Injective entrywise equality criterion for `mat2`. -/
theorem mat2_inj {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : R}
    (h : mat2 a₁ a₂ a₃ a₄ = mat2 b₁ b₂ b₃ b₄) :
    a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ ∧ a₄ = b₄ :=
  ⟨congr_fun (congr_fun h 0) 0, congr_fun (congr_fun h 0) 1,
   congr_fun (congr_fun h 1) 0, congr_fun (congr_fun h 1) 1⟩

@[simp] theorem mat2_zero [Zero R] :
    mat2 (0 : R) 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem mat2_one [Zero R] [One R] :
    mat2 (1 : R) 0 0 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem mat2_add [Add R] (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : R) :
    mat2 a₁ a₂ a₃ a₄ + mat2 b₁ b₂ b₃ b₄ =
      mat2 (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (a₄ + b₄) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem mat2_sub [Sub R] (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : R) :
    mat2 a₁ a₂ a₃ a₄ - mat2 b₁ b₂ b₃ b₄ =
      mat2 (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) (a₄ - b₄) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem mat2_neg [Neg R] (a₁ a₂ a₃ a₄ : R) :
    -mat2 a₁ a₂ a₃ a₄ = mat2 (-a₁) (-a₂) (-a₃) (-a₄) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem mat2_smul {S : Type*} [SMul S R] (c : S) (a₁ a₂ a₃ a₄ : R) :
    c • mat2 a₁ a₂ a₃ a₄ = mat2 (c • a₁) (c • a₂) (c • a₃) (c • a₄) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem mat2_mul [NonUnitalNonAssocSemiring R] (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : R) :
    mat2 a₁ a₂ a₃ a₄ * mat2 b₁ b₂ b₃ b₄ =
      mat2 (a₁ * b₁ + a₂ * b₃) (a₁ * b₂ + a₂ * b₄)
           (a₃ * b₁ + a₄ * b₃) (a₃ * b₂ + a₄ * b₄) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem mat2_trace [AddCommMonoid R] (a₁ a₂ a₃ a₄ : R) :
    Matrix.trace (mat2 a₁ a₂ a₃ a₄) = a₁ + a₄ := by
  simp [Matrix.trace, Fin.sum_univ_two]

@[simp] theorem mat2_det [CommRing R] (a₁ a₂ a₃ a₄ : R) :
    Matrix.det (mat2 a₁ a₂ a₃ a₄) = a₁ * a₄ - a₂ * a₃ := by
  simp [Matrix.det_fin_two]

/-- Canonical equivalence between `Fin 2` and `Unit ⊕ Unit` identifying `Matrix (Fin 2) (Fin 2) R`
with `Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) R` used by `Matrix.symplecticGroup Unit R`. -/
def finTwoSumUnitEquiv : Fin 2 ≃ Unit ⊕ Unit where
  toFun
    | 0 => Sum.inl ()
    | 1 => Sum.inr ()
  invFun
    | Sum.inl () => 0
    | Sum.inr () => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl

/-- Definitional unfolding of `finTwoSumUnitEquiv`. -/
theorem finTwoSumUnitEquiv_def :
    finTwoSumUnitEquiv =
      { toFun := fun
          | 0 => Sum.inl ()
          | 1 => Sum.inr ()
        invFun := fun
          | Sum.inl () => 0
          | Sum.inr () => 1
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ <;> rfl } := by rfl

@[simp] theorem finTwoSumUnitEquiv_zero : finTwoSumUnitEquiv 0 = Sum.inl () := by rfl

@[simp] theorem finTwoSumUnitEquiv_one : finTwoSumUnitEquiv 1 = Sum.inr () := by rfl

@[simp] theorem finTwoSumUnitEquiv_symm_inl (u : Unit) :
    finTwoSumUnitEquiv.symm (Sum.inl u) = 0 := by
  cases u; rfl

@[simp] theorem finTwoSumUnitEquiv_symm_inr (u : Unit) :
    finTwoSumUnitEquiv.symm (Sum.inr u) = 1 := by
  cases u; rfl

private lemma unit_default_eq : (default : Unit) = () := rfl

/-- A `2 × 2` matrix over a commutative ring lies in Mathlib's canonical symplectic group
`Matrix.symplecticGroup Unit R` (after reindexing via `finTwoSumUnitEquiv`) if and only if its
determinant equals `1`. -/
theorem mem_symplecticGroup_iff_det_eq_one [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.reindex finTwoSumUnitEquiv finTwoSumUnitEquiv A ∈ Matrix.symplecticGroup Unit R ↔
      A.det = 1 := by
  rw [SymplecticGroup.mem_iff]
  constructor
  · intro h
    have h01 := congr_fun (congr_fun h (Sum.inl ())) (Sum.inr ())
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      finTwoSumUnitEquiv_symm_inl, finTwoSumUnitEquiv_symm_inr, Matrix.J,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply, Matrix.neg_apply,
      ↓reduceIte, unit_default_eq, mul_zero, add_zero, zero_add, mul_neg, mul_one] at h01
    rw [Matrix.det_fin_two]
    linear_combination -h01
  · intro hdet
    rw [Matrix.det_fin_two] at hdet
    ext x y
    obtain ⟨⟩ | ⟨⟩ := x <;> obtain ⟨⟩ | ⟨⟩ := y <;>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.transpose_apply, finTwoSumUnitEquiv_symm_inl, finTwoSumUnitEquiv_symm_inr,
        Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.one_apply, Matrix.neg_apply, ↓reduceIte, unit_default_eq, mul_zero, add_zero,
        zero_add, mul_neg, mul_one] <;>
      (try rw [← hdet]) <;> ring

/-- Explicit entrywise characterization of symplecticity for `mat2 r₁ r₂ r₃ r₄`. -/
theorem mat2_mem_symplecticGroup_iff [CommRing R] (r₁ r₂ r₃ r₄ : R) :
    Matrix.reindex finTwoSumUnitEquiv finTwoSumUnitEquiv (mat2 r₁ r₂ r₃ r₄) ∈
      Matrix.symplecticGroup Unit R ↔ r₁ * r₄ - r₂ * r₃ = 1 := by
  rw [mem_symplecticGroup_iff_det_eq_one, mat2_det]

/-- Cayley-Hamilton identity for `2 × 2` matrices over a commutative ring:
`Z ^ 2 - (trace Z) • Z + (det Z) • 1 = 0`. -/
theorem mat2_cayley_hamilton [CommRing R] (Z : Matrix (Fin 2) (Fin 2) R) :
    Z ^ 2 - Matrix.trace Z • Z + Matrix.det Z • 1 = 0 := by
  rw [← mat2_eta Z, sq]
  simp only [mat2_mul, mat2_trace, mat2_det, mat2_smul, mat2_sub, smul_eq_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- For a traceless `2 × 2` matrix `Z = mat2 z₁ z₂ z₃ (-z₁)` over a commutative ring,
`Z ^ 2 = (z₁ ^ 2 + z₂ * z₃) • 1`. -/
theorem traceless_sq [CommRing R] (z₁ z₂ z₃ : R) :
    mat2 z₁ z₂ z₃ (-z₁) ^ 2 = (z₁ ^ 2 + z₂ * z₃) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [sq]
  simp only [mat2_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

end MatrixBasics

section ComplexMatrixExp

/-- Every complex number `z` admits a square root `ω : ℂ` with `ω ^ 2 = z`. -/
theorem exists_complex_sq_eq (z : ℂ) : ∃ ω : ℂ, ω ^ 2 = z := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  · refine ⟨Complex.exp (Complex.log z / 2), ?_⟩
    rw [← Complex.exp_nat_mul]
    have hmul : (2 : ℕ) * (Complex.log z / 2) = Complex.log z := by push_cast; ring
    rw [hmul, Complex.exp_log hz]

private lemma eq_mat2_of_trace_eq_zero {R : Type*} [AddCommGroup R]
    {Z : Matrix (Fin 2) (Fin 2) R} (htr : Matrix.trace Z = 0) :
    Z = mat2 (Z 0 0) (Z 0 1) (Z 1 0) (-(Z 0 0)) := by
  have htr' : Z 0 0 + Z 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
  have h11 : Z 1 1 = -(Z 0 0) := eq_neg_of_add_eq_zero_right htr'
  conv_lhs => rw [← mat2_eta Z]
  rw [h11]

/-- Closed-form exponential of a nilpotent traceless `2 × 2` matrix (`z₁ ^ 2 + z₂ * z₃ = 0`):
all higher powers `Z ^ k` (`k ≥ 2`) vanish and `exp Z = 1 + Z`. -/
theorem exp_traceless_eq_one_add {z₁ z₂ z₃ : ℂ} (h0 : z₁ ^ 2 + z₂ * z₃ = 0) :
    NormedSpace.exp (mat2 z₁ z₂ z₃ (-z₁)) = 1 + mat2 z₁ z₂ z₃ (-z₁) := by
  set Z := mat2 z₁ z₂ z₃ (-z₁)
  have hZ2 : Z ^ 2 = 0 := by rw [traceless_sq, h0, zero_smul]
  have hZk : ∀ k : ℕ, 2 ≤ k → Z ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, pow_add, hZ2, mul_zero]
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [hZk k hk, smul_zero]

private lemma exp_diag2 (d₁ d₂ : ℂ) :
    NormedSpace.exp (mat2 d₁ 0 0 d₂) = mat2 (Complex.exp d₁) 0 0 (Complex.exp d₂) := by
  have hdiag : mat2 d₁ 0 0 d₂ =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then d₁ else d₂) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  rw [hdiag, Matrix.exp_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, Complex.exp_eq_exp_ℂ]

/-- Closed-form exponential of a traceless `2 × 2` complex matrix `Z = mat2 z₁ z₂ z₃ (-z₁)` with
`z₁ ^ 2 + z₂ * z₃ = ω ^ 2` and `ω ≠ 0`:
`exp Z = Complex.cosh ω • 1 + (Complex.sinh ω / ω) • Z`. -/
theorem exp_traceless_eq_cosh_sinh {z₁ z₂ z₃ ω : ℂ} (hω : ω ≠ 0)
    (hsq : z₁ ^ 2 + z₂ * z₃ = ω ^ 2) :
    NormedSpace.exp (mat2 z₁ z₂ z₃ (-z₁)) =
      Complex.cosh ω • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.sinh ω / ω) • mat2 z₁ z₂ z₃ (-z₁) := by
  by_cases hz2 : z₂ = 0
  · have h1sq : z₁ ^ 2 = ω ^ 2 := by simpa [hz2] using hsq
    have hz1 : z₁ ≠ 0 := fun h0 ↦ hω (sq_eq_zero_iff.mp (by rw [← h1sq, h0, sq, zero_mul]))
    let P := mat2 (2 * z₁) 0 z₃ 1
    let Pinv := mat2 ((2 * z₁)⁻¹) 0 (-z₃ * (2 * z₁)⁻¹) 1
    have hPP1 : P * Pinv = 1 := by
      dsimp only [P, Pinv]
      simp only [mat2_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp; field_simp [hz1]
    have hPP2 : Pinv * P = 1 := by
      dsimp only [P, Pinv]
      simp only [mat2_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hz1]; ring
    have hZ_conj : mat2 z₁ z₂ z₃ (-z₁) = P * mat2 z₁ 0 0 (-z₁) * P⁻¹ := by
      rw [Matrix.inv_eq_right_inv hPP1]
      dsimp only [P, Pinv]
      simp only [mat2_mul, hz2]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hz1]; ring
    have hu : IsUnit P := ⟨⟨P, Pinv, hPP1, hPP2⟩, rfl⟩
    rw [hZ_conj, Matrix.exp_conj _ _ hu, exp_diag2, Matrix.inv_eq_right_inv hPP1, ← mat2_one]
    dsimp only [P, Pinv]
    simp only [mat2_mul, mat2_smul, mat2_add, smul_eq_mul, Complex.cosh, Complex.sinh]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1sq with rfl | rfl
    · ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hω] <;> ring
    · have hneg : -ω ≠ 0 := neg_ne_zero.mpr hω
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [hω, hneg] <;> ring
  · let P := mat2 z₂ z₂ (ω - z₁) (-ω - z₁)
    let c := (2 * ω * z₂)⁻¹
    let Pinv := mat2 (c * (ω + z₁)) (c * z₂) (c * (ω - z₁)) (-c * z₂)
    have h2ωz2 : 2 * ω * z₂ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hω) hz2
    have hz3 : z₃ = (ω ^ 2 - z₁ ^ 2) / z₂ :=
      eq_div_of_mul_eq hz2 (by linear_combination hsq)
    have hPP1 : P * Pinv = 1 := by
      dsimp only [P, Pinv, c]
      simp only [mat2_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [h2ωz2] <;> ring
    have hPP2 : Pinv * P = 1 := by
      dsimp only [P, Pinv, c]
      simp only [mat2_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [h2ωz2] <;> ring
    have hZ_conj : mat2 z₁ z₂ z₃ (-z₁) = P * mat2 ω 0 0 (-ω) * P⁻¹ := by
      rw [Matrix.inv_eq_right_inv hPP1]
      dsimp only [P, Pinv, c]
      simp only [mat2_mul, hz3]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [h2ωz2, hz2] <;> ring
    have hu : IsUnit P := ⟨⟨P, Pinv, hPP1, hPP2⟩, rfl⟩
    rw [hZ_conj, Matrix.exp_conj _ _ hu, exp_diag2, Matrix.inv_eq_right_inv hPP1, ← mat2_one]
    dsimp only [P, Pinv, c]
    simp only [mat2_mul, mat2_smul, mat2_add, smul_eq_mul, Complex.cosh, Complex.sinh]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp [h2ωz2, hz2, hω] <;> ring

/-- Cayley-Hamilton reduction for the matrix exponential: for every
`Z : Matrix (Fin 2) (Fin 2) ℂ`, there exist scalars `a, b : ℂ` such that
`a • Z + b • 1 = NormedSpace.exp Z`. -/
theorem exists_smul_add_smul_one_eq_exp (Z : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ a b : ℂ, a • Z + b • (1 : Matrix (Fin 2) (Fin 2) ℂ) = NormedSpace.exp Z := by
  let μ : ℂ := Matrix.trace Z / 2
  let Z₀ : Matrix (Fin 2) (Fin 2) ℂ := Z - μ • 1
  have htr0 : Matrix.trace Z₀ = 0 := by
    simp only [Z₀, μ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul]
    ring
  have hZ_decomp : Z = μ • 1 + Z₀ := (add_sub_cancel (μ • 1) Z).symm
  have hcomm : Commute (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) Z₀ :=
    (Commute.one_left Z₀).smul_left μ
  have hexp_μ : NormedSpace.exp (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = Complex.exp μ • 1 := by
    have hmat : μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) = mat2 μ 0 0 μ := by
      simp only [← mat2_one, mat2_smul, smul_eq_mul, mul_one, mul_zero]
    rw [hmat, exp_diag2]
    simp only [← mat2_one, mat2_smul, smul_eq_mul, mul_one, mul_zero]
  have hexp : NormedSpace.exp Z = Complex.exp μ • NormedSpace.exp Z₀ := by
    conv_lhs => rw [hZ_decomp]
    rw [Matrix.exp_add_of_commute _ _ hcomm, hexp_μ, smul_mul_assoc, one_mul]
  have hZ₀_mat : Z₀ = mat2 (Z₀ 0 0) (Z₀ 0 1) (Z₀ 1 0) (-(Z₀ 0 0)) :=
    eq_mat2_of_trace_eq_zero htr0
  set z₁ := Z₀ 0 0
  set z₂ := Z₀ 0 1
  set z₃ := Z₀ 1 0
  obtain ⟨ω, hω⟩ := exists_complex_sq_eq (z₁ ^ 2 + z₂ * z₃)
  by_cases hω0 : ω = 0
  · have h0 : z₁ ^ 2 + z₂ * z₃ = 0 := by rw [← hω, hω0, sq, zero_mul]
    have hexp0 : NormedSpace.exp Z₀ = 1 + Z₀ := by
      rw [hZ₀_mat]
      exact exp_traceless_eq_one_add h0
    refine ⟨Complex.exp μ, Complex.exp μ * (1 - μ), ?_⟩
    rw [hexp, hexp0]
    simp only [Z₀, smul_add, smul_sub, smul_smul, mul_sub, mul_one, sub_smul]
    abel
  · have hexp0 : NormedSpace.exp Z₀ =
        Complex.cosh ω • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Complex.sinh ω / ω) • Z₀ := by
      rw [hZ₀_mat]
      exact exp_traceless_eq_cosh_sinh hω0 hω.symm
    refine ⟨Complex.exp μ * (Complex.sinh ω / ω),
      Complex.exp μ * (Complex.cosh ω - μ * (Complex.sinh ω / ω)), ?_⟩
    rw [hexp, hexp0]
    have hcoeff : Complex.exp μ * (Complex.cosh ω - μ * (Complex.sinh ω / ω)) =
        Complex.exp μ * Complex.cosh ω - Complex.exp μ * ((Complex.sinh ω / ω) * μ) := by ring
    rw [hcoeff, sub_smul]
    simp only [Z₀, smul_add, smul_sub, smul_smul]
    abel

/-- Every traceless `2 × 2` complex matrix exponentiates to a matrix of determinant `1`. -/
theorem det_exp_of_trace_eq_zero {Z : Matrix (Fin 2) (Fin 2) ℂ} (htr : Matrix.trace Z = 0) :
    Matrix.det (NormedSpace.exp Z) = 1 := by
  have hZ : Z = mat2 (Z 0 0) (Z 0 1) (Z 1 0) (-(Z 0 0)) := eq_mat2_of_trace_eq_zero htr
  rw [hZ]
  set z₁ := Z 0 0
  set z₂ := Z 0 1
  set z₃ := Z 1 0
  obtain ⟨ω, hω⟩ := exists_complex_sq_eq (z₁ ^ 2 + z₂ * z₃)
  by_cases hω0 : ω = 0
  · have h0 : z₁ ^ 2 + z₂ * z₃ = 0 := by rw [← hω, hω0, sq, zero_mul]
    rw [exp_traceless_eq_one_add h0, ← mat2_one]
    simp only [mat2_add, mat2_det]
    linear_combination -h0
  · rw [exp_traceless_eq_cosh_sinh hω0 hω.symm, ← mat2_one]
    simp only [mat2_smul, mat2_add, mat2_det, smul_eq_mul]
    have hcs := Complex.cosh_sq_sub_sinh_sq ω
    have hsimp : (Complex.cosh ω * 1 + Complex.sinh ω / ω * z₁) *
          (Complex.cosh ω * 1 + Complex.sinh ω / ω * -z₁) -
        (Complex.cosh ω * 0 + Complex.sinh ω / ω * z₂) *
          (Complex.cosh ω * 0 + Complex.sinh ω / ω * z₃) =
        Complex.cosh ω ^ 2 - (Complex.sinh ω / ω) ^ 2 * (z₁ ^ 2 + z₂ * z₃) := by ring
    rw [hsimp, ← hω]
    have hdiv : (Complex.sinh ω / ω) ^ 2 * ω ^ 2 = Complex.sinh ω ^ 2 := by
      field_simp [hω0]
    rw [hdiv]
    exact hcs

end ComplexMatrixExp

section JordanForm

/-- Jordan normal form similarity for a `2 × 2` matrix over a field with `det R = 1`,
`trace R = 2`, and `R ≠ 1`, conjugating `mat2 1 1 0 1` to `R`. -/
theorem exists_jordan_conj_of_trace_eq_two {K : Type*} [Field K]
    {R : Matrix (Fin 2) (Fin 2) K} (hdet : R.det = 1) (htr : Matrix.trace R = 2)
    (hne : R ≠ 1) :
    ∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ,
      (P : Matrix (Fin 2) (Fin 2) K) * mat2 1 1 0 1 * (P⁻¹ : Matrix (Fin 2) (Fin 2) K) = R := by
  set r₁ := R 0 0
  set r₂ := R 0 1
  set r₃ := R 1 0
  set r₄ := R 1 1
  have hR : R = mat2 r₁ r₂ r₃ r₄ := (mat2_eta R).symm
  have htr' : r₁ + r₄ = 2 := by simpa [hR] using htr
  have hdet' : r₁ * r₄ - r₂ * r₃ = 1 := by simpa [hR] using hdet
  have hnilp : (r₁ - 1) ^ 2 + r₂ * r₃ = 0 := by
    have hr4 : r₄ = 2 - r₁ := eq_sub_of_add_eq' htr'
    rw [hr4] at hdet'
    linear_combination -hdet'
  by_cases hr2 : r₂ = 0
  · have hr1 : r₁ = 1 := by
      have hsq : (r₁ - 1) ^ 2 = 0 := by simpa [hr2] using hnilp
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hr4 : r₄ = 1 := by linear_combination htr' - hr1
    have hr3 : r₃ ≠ 0 := by
      intro h3
      apply hne
      rw [hR, hr1, hr2, h3, hr4, mat2_one]
    let Pmat : Matrix (Fin 2) (Fin 2) K := mat2 0 (r₃⁻¹) 1 0
    let Pinv : Matrix (Fin 2) (Fin 2) K := mat2 0 1 r₃ 0
    have hPP1 : Pmat * Pinv = 1 := by simp [Pmat, Pinv, hr3]
    have hPP2 : Pinv * Pmat = 1 := by simp [Pmat, Pinv, hr3]
    have hconj : Pmat * mat2 1 1 0 1 * Pinv = R := by
      simp only [Pmat, Pinv, mat2_mul, hR, hr1, hr2, hr4]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hr3]
    refine ⟨⟨Pmat, Pinv, hPP1, hPP2⟩, ?_⟩
    change Pmat * mat2 1 1 0 1 * Pmat⁻¹ = R
    rw [Matrix.inv_eq_right_inv hPP1]
    exact hconj
  · let Pmat : Matrix (Fin 2) (Fin 2) K := mat2 r₂ 0 (1 - r₁) 1
    let Pinv : Matrix (Fin 2) (Fin 2) K := mat2 (r₂⁻¹) 0 ((r₁ - 1) * r₂⁻¹) 1
    have hPP1 : Pmat * Pinv = 1 := by
      simp only [Pmat, Pinv, mat2_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hr2] ; field_simp [hr2] ; ring
    have hPP2 : Pinv * Pmat = 1 := by
      simp only [Pmat, Pinv, mat2_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hr2]
    have hconj : Pmat * mat2 1 1 0 1 * Pinv = R := by
      have hr4 : r₄ = 2 - r₁ := eq_sub_of_add_eq' htr'
      simp only [Pmat, Pinv, mat2_mul, hR, hr4]
      ext i j; fin_cases i <;> fin_cases j <;> simp
      · field_simp [hr2]; ring
      · field_simp [hr2]
        have h3 : r₂ * r₃ = -(r₁ - 1) ^ 2 := eq_neg_of_add_eq_zero_right hnilp
        linear_combination -h3
      · ring
    refine ⟨⟨Pmat, Pinv, hPP1, hPP2⟩, ?_⟩
    change Pmat * mat2 1 1 0 1 * Pmat⁻¹ = R
    rw [Matrix.inv_eq_right_inv hPP1]
    exact hconj

/-- Jordan normal form similarity for a `2 × 2` matrix over a field with `det R = 1`,
`trace R = -2`, and `R ≠ -1`, conjugating `mat2 (-1) 1 0 (-1)` to `R`. -/
theorem exists_jordan_conj_of_trace_eq_neg_two {K : Type*} [Field K]
    {R : Matrix (Fin 2) (Fin 2) K} (hdet : R.det = 1) (htr : Matrix.trace R = -2)
    (hne : R ≠ -1) :
    ∃ P : (Matrix (Fin 2) (Fin 2) K)ˣ,
      (P : Matrix (Fin 2) (Fin 2) K) * mat2 (-1) 1 0 (-1) *
        (P⁻¹ : Matrix (Fin 2) (Fin 2) K) = R := by
  have hdet' : (-R).det = 1 := by
    rw [Matrix.det_neg, Fintype.card_fin]
    simpa using hdet
  have htr' : Matrix.trace (-R) = 2 := by
    rw [Matrix.trace_neg, htr]
    ring
  have hne' : -R ≠ 1 := fun h ↦ hne (neg_eq_iff_eq_neg.mp h)
  obtain ⟨P, hP⟩ := exists_jordan_conj_of_trace_eq_two hdet' htr' hne'
  let D : (Matrix (Fin 2) (Fin 2) K)ˣ :=
    ⟨mat2 (-1) 0 0 1, mat2 (-1) 0 0 1, by simp, by simp⟩
  have hD_conj : (D : Matrix (Fin 2) (Fin 2) K) * mat2 (-1) 1 0 (-1) *
      ((D : Matrix (Fin 2) (Fin 2) K))⁻¹ = -(mat2 1 1 0 1 : Matrix (Fin 2) (Fin 2) K) := by
    have hDinv : ((D : Matrix (Fin 2) (Fin 2) K))⁻¹ = mat2 (-1) 0 0 1 :=
      Matrix.inv_eq_right_inv (by simp [D])
    rw [hDinv]
    simp [D]
  refine ⟨P * D, ?_⟩
  simp only [Units.val_mul, Matrix.mul_inv_rev]
  calc
    (P : Matrix (Fin 2) (Fin 2) K) * (D : Matrix (Fin 2) (Fin 2) K) *
        mat2 (-1) 1 0 (-1) *
        (((D : Matrix (Fin 2) (Fin 2) K))⁻¹ * ((P : Matrix (Fin 2) (Fin 2) K))⁻¹)
      = (P : Matrix (Fin 2) (Fin 2) K) *
          ((D : Matrix (Fin 2) (Fin 2) K) * mat2 (-1) 1 0 (-1) *
            ((D : Matrix (Fin 2) (Fin 2) K))⁻¹) *
          ((P : Matrix (Fin 2) (Fin 2) K))⁻¹ := by
        simp only [mul_assoc]
    _ = (P : Matrix (Fin 2) (Fin 2) K) * -(mat2 1 1 0 1 : Matrix (Fin 2) (Fin 2) K) *
          ((P : Matrix (Fin 2) (Fin 2) K))⁻¹ := by
        rw [hD_conj]
    _ = -((P : Matrix (Fin 2) (Fin 2) K) * mat2 1 1 0 1 *
          ((P : Matrix (Fin 2) (Fin 2) K))⁻¹) := by
        simp only [mul_neg, neg_mul]
    _ = R := by
        rw [hP, neg_neg]

end JordanForm

end Papers.arxiv_2405_07410
