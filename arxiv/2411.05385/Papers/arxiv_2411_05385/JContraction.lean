module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gilbert J. Groenewald, Sanne ter Horst,
   Hugo J. Woerdeman, "Indefinite determinantal representations versus nonsingularities on the
   noncommutative d-torus", arXiv:2411.05385, https://arxiv.org/abs/2411.05385v1, DOI:
   https://doi.org/10.1016/j.laa.2025.04.024. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2411_05385.HermitianSubspace

/-!
# Signature Matrices, Strict $J$-Contractions, and Block-Diagonal Structural Similarity

Algebraic and quadratic-form theory of signature matrices $J^* = J = J^{-1}$, diagonal signature
matrices, contractions, strict contractions, strict $J$-contractions $J - K J K^* > 0$, and
block-diagonal structural similarity $K \mapsto S^{-1} K S$ along an ordered partition
$N = \sum_{j=1}^d n_j$.

## Main declarations

- `IsSignatureMatrix`, `IsSignatureMatrix.isHermitian`, `IsSignatureMatrix.mul_self`,
  `IsSignatureMatrix.isUnit`, `IsSignatureMatrix.inv_eq_self`,
  `isSignatureMatrix_iff_isUnit_and_inv_eq`, `IsSignatureMatrix.blockDiagMatrix`,
  `isSignatureMatrix_blockDiagMatrix_iff`: signature matrices $J^* = J = J^{-1}$ and multi-block
  diagonal closure.
- `IsDiagSignature`, `IsDiagSignature.isDiag`, `IsDiagSignature.isSignatureMatrix`,
  `IsDiagSignature.blockDiagMatrix`, `isDiagSignature_blockDiagMatrix_iff`,
  `isDiagSignature_diagonal_iff`: diagonal signature matrices and their $\pm 1$ diagonal entry
  characterization over $\mathbb{C}$.
- `IsContraction`, `IsStrictContraction`, `IsStrictJContraction`, `isStrictJContraction_one_iff`,
  `IsStrictContraction.isContraction`, `posSemidef_one_sub_mul_conjTranspose_iff`,
  `posDef_one_sub_mul_conjTranspose_iff`, `IsContraction.posSemidef_one_sub_conjTranspose_mul`,
  `IsContraction.re_dotProduct_mulVec_le`, `IsStrictContraction.posDef_one_sub_conjTranspose_mul`,
  `IsStrictContraction.re_dotProduct_mulVec_lt`, `IsStrictJContraction.re_dotProduct_mulVec_lt`:
  contractions, strict contractions, strict $J$-contractions, adjoint symmetry, and Euclidean
  quadratic-form bounds.
- `isUnit_blockDiagMatrix_iff`, `IsStructurallySimilar`, `IsStructurallySimilar.refl`,
  `IsStructurallySimilar.symm`, `IsStructurallySimilar.trans`,
  `isStructurallySimilar_iff_exists_mul_inv`, `isStructurallySimilar_iff_exists_isUnit`: blockwise
  invertibility and structural similarity equivalence relation along an ordered partition.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.05385`), Sections 1–2:
- Lines 115–118 (contractions, strict contractions, signature matrices, strict $J$-contractions):
  `IsSignatureMatrix`, `isSignatureMatrix_iff_isUnit_and_inv_eq`, `IsContraction`,
  `IsStrictContraction`, `IsStrictJContraction`.
- Lines 125, 142–144, 200 (structural similarity): `isUnit_blockDiagMatrix_iff`,
  `IsStructurallySimilar`, `isStructurallySimilar_iff_exists_mul_inv`,
  `isStructurallySimilar_iff_exists_isUnit`.
- Line 147 (diagonal $\pm 1$ entries of diagonal signature matrices): `IsDiagSignature`,
  `isDiagSignature_diagonal_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2411_05385

open Matrix

/-! ### 1. Signature Matrices and Diagonal Signature Matrices -/

section SignatureDefs

variable {n R : Type*} [Fintype n] [DecidableEq n] [Mul R] [AddCommMonoid R] [One R] [Star R]

/-- A square matrix `J` is a *signature matrix* if it is Hermitian (`Jᴴ = J`) and involutive
(`J * J = 1`). -/
def IsSignatureMatrix (J : Matrix n n R) : Prop :=
  Jᴴ = J ∧ J * J = 1

theorem isSignatureMatrix_def (J : Matrix n n R) :
    IsSignatureMatrix J = (Jᴴ = J ∧ J * J = 1) := rfl

@[grind =]
theorem isSignatureMatrix_iff {J : Matrix n n R} :
    IsSignatureMatrix J ↔ Jᴴ = J ∧ J * J = 1 := .rfl

/-- Every signature matrix is Hermitian. -/
theorem IsSignatureMatrix.isHermitian {J : Matrix n n R} (hJ : IsSignatureMatrix J) :
    J.IsHermitian := hJ.1

/-- Every signature matrix squares to the identity matrix. -/
theorem IsSignatureMatrix.mul_self {J : Matrix n n R} (hJ : IsSignatureMatrix J) :
    J * J = 1 := hJ.2

/-- A square matrix `J` is a *diagonal signature matrix* if it is diagonal and a signature matrix.
-/
def IsDiagSignature (J : Matrix n n R) : Prop :=
  J.IsDiag ∧ IsSignatureMatrix J

theorem isDiagSignature_def (J : Matrix n n R) :
    IsDiagSignature J = (J.IsDiag ∧ IsSignatureMatrix J) := rfl

@[grind =]
theorem isDiagSignature_iff {J : Matrix n n R} :
    IsDiagSignature J ↔ J.IsDiag ∧ IsSignatureMatrix J := .rfl

/-- Every diagonal signature matrix is diagonal. -/
theorem IsDiagSignature.isDiag {J : Matrix n n R} (hJ : IsDiagSignature J) :
    J.IsDiag := hJ.1

/-- Every diagonal signature matrix is a signature matrix. -/
theorem IsDiagSignature.isSignatureMatrix {J : Matrix n n R} (hJ : IsDiagSignature J) :
    IsSignatureMatrix J := hJ.2

end SignatureDefs

section SignatureSemiring

@[simp]
theorem isSignatureMatrix_one {n R : Type*} [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    [StarRing R] : IsSignatureMatrix (1 : Matrix n n R) :=
  ⟨Matrix.conjTranspose_one, Matrix.mul_one 1⟩

@[simp]
theorem isDiagSignature_one {n R : Type*} [Fintype n] [DecidableEq n] [NonAssocSemiring R]
    [StarRing R] : IsDiagSignature (1 : Matrix n n R) :=
  ⟨Matrix.isDiag_one, isSignatureMatrix_one⟩

/-- Negating a signature matrix yields a signature matrix. -/
theorem IsSignatureMatrix.neg {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [StarRing R]
    {J : Matrix n n R} (hJ : IsSignatureMatrix J) : IsSignatureMatrix (-J) :=
  ⟨by rw [Matrix.conjTranspose_neg, hJ.1], by rw [neg_mul_neg, hJ.2]⟩

/-- Negating a diagonal signature matrix yields a diagonal signature matrix. -/
theorem IsDiagSignature.neg {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [StarRing R]
    {J : Matrix n n R} (hJ : IsDiagSignature J) : IsDiagSignature (-J) :=
  ⟨hJ.1.neg, IsSignatureMatrix.neg hJ.2⟩

/-- Over a commutative ring, every signature matrix is invertible (`IsUnit`). -/
theorem IsSignatureMatrix.isUnit {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Star R]
    {J : Matrix n n R} (hJ : IsSignatureMatrix J) : IsUnit J :=
  ⟨⟨J, J, IsSignatureMatrix.mul_self hJ, IsSignatureMatrix.mul_self hJ⟩, rfl⟩

/-- Over a commutative ring, every signature matrix equals its nonsingular inverse (`J⁻¹ = J`). -/
theorem IsSignatureMatrix.inv_eq_self {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [Star R] {J : Matrix n n R} (hJ : IsSignatureMatrix J) : J⁻¹ = J :=
  Matrix.inv_eq_right_inv (IsSignatureMatrix.mul_self hJ)

/-- Characterization of signature matrices matching $J^* = J = J^{-1}$: `J` is a signature matrix
if and only if `J` is invertible, Hermitian, and equal to its inverse. -/
theorem isSignatureMatrix_iff_isUnit_and_inv_eq {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [Star R] {J : Matrix n n R} :
    IsSignatureMatrix J ↔ IsUnit J ∧ Jᴴ = J ∧ J⁻¹ = J := by
  refine ⟨fun hJ ↦ ⟨IsSignatureMatrix.isUnit hJ, hJ.1, IsSignatureMatrix.inv_eq_self hJ⟩,
    fun ⟨hu, hH, hinv⟩ ↦ ⟨hH, ?_⟩⟩
  have hmul : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J ((Matrix.isUnit_iff_isUnit_det J).mp hu)
  rwa [hinv] at hmul

@[simp, grind =]
theorem isSignatureMatrix_blockDiagMatrix_iff {d N : ℕ} {n : Fin d → ℕ} {R : Type*}
    [Semiring R] [StarAddMonoid R] (e : (Σ j : Fin d, Fin (n j)) ≃ Fin N)
    {J : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) R} :
    IsSignatureMatrix (BlockScalar.blockDiagMatrix e J) ↔
      ∀ j : Fin d, IsSignatureMatrix (J j) := by
  rw [isSignatureMatrix_iff, BlockScalar.blockDiagMatrix_conjTranspose,
    ← BlockScalar.blockDiagMatrix_mul, ← BlockScalar.blockDiagMatrix_one e,
    (BlockScalar.blockDiagMatrix_injective e).eq_iff,
    (BlockScalar.blockDiagMatrix_injective e).eq_iff, funext_iff, funext_iff, ← forall_and]
  exact forall_congr' fun _ ↦ .rfl

/-- A multi-block diagonal matrix assembled from signature blocks is a signature matrix. -/
theorem IsSignatureMatrix.blockDiagMatrix {d N : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    [StarAddMonoid R] (e : (Σ j : Fin d, Fin (n j)) ≃ Fin N)
    {J : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) R}
    (hJ : ∀ j : Fin d, IsSignatureMatrix (J j)) :
    IsSignatureMatrix (BlockScalar.blockDiagMatrix e J) :=
  (isSignatureMatrix_blockDiagMatrix_iff e).mpr hJ

@[simp, grind =]
theorem isDiag_blockDiagMatrix_iff {d N : ℕ} {n : Fin d → ℕ} {R : Type*} [Zero R]
    (e : (Σ j : Fin d, Fin (n j)) ≃ Fin N)
    {J : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) R} :
    (BlockScalar.blockDiagMatrix e J).IsDiag ↔ ∀ j : Fin d, (J j).IsDiag := by
  refine ⟨fun h j a b hab ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have hne : e ⟨j, a⟩ ≠ e ⟨j, b⟩ :=
      fun heq ↦ hab (eq_of_heq (Sigma.mk.inj (e.injective heq)).2)
    simpa only [BlockScalar.blockDiagMatrix_apply_eq] using h hne
  · obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective y
    by_cases hij : i = j
    · subst hij
      have hab : a ≠ b := fun hab ↦ hxy (by rw [hab])
      rw [BlockScalar.blockDiagMatrix_apply_eq]
      exact h i hab
    · exact BlockScalar.blockDiagMatrix_apply_ne e J hij a b

@[simp, grind =]
theorem isDiagSignature_blockDiagMatrix_iff {d N : ℕ} {n : Fin d → ℕ} {R : Type*}
    [Semiring R] [StarAddMonoid R] (e : (Σ j : Fin d, Fin (n j)) ≃ Fin N)
    {J : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) R} :
    IsDiagSignature (BlockScalar.blockDiagMatrix e J) ↔
      ∀ j : Fin d, IsDiagSignature (J j) := by
  rw [isDiagSignature_iff, isDiag_blockDiagMatrix_iff,
    isSignatureMatrix_blockDiagMatrix_iff, ← forall_and]
  exact forall_congr' fun _ ↦ .rfl

/-- A multi-block diagonal matrix assembled from diagonal signature blocks is a diagonal signature
matrix. -/
theorem IsDiagSignature.blockDiagMatrix {d N : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    [StarAddMonoid R] (e : (Σ j : Fin d, Fin (n j)) ≃ Fin N)
    {J : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) R}
    (hJ : ∀ j : Fin d, IsDiagSignature (J j)) :
    IsDiagSignature (BlockScalar.blockDiagMatrix e J) :=
  (isDiagSignature_blockDiagMatrix_iff e).mpr hJ

/-- Over `ℂ`, a diagonal matrix `Matrix.diagonal d` is a diagonal signature matrix if and only if
every diagonal entry `d i` equals `1` or `-1`. -/
@[simp, grind =]
theorem isDiagSignature_diagonal_iff {n : Type*} [Fintype n] [DecidableEq n] {d : n → ℂ} :
    IsDiagSignature (Matrix.diagonal d) ↔ ∀ i : n, d i = 1 ∨ d i = -1 := by
  rw [isDiagSignature_iff, and_iff_right (Matrix.isDiag_diagonal d), isSignatureMatrix_iff,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
    Matrix.diagonal_eq_diagonal_iff, Matrix.diagonal_eq_diagonal_iff]
  refine ⟨fun ⟨_, hsq⟩ i ↦ mul_self_eq_one_iff.mp (hsq i), fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · rcases h i with hi | hi <;> simp [hi]
  · exact mul_self_eq_one_iff.mpr (h i)

end SignatureSemiring

/-! ### 2. Contractions, Strict Contractions, and Strict $J$-Contractions -/

section Contractions

/-- A complex `n × n` matrix `K` is a *contraction* if `1 - K * Kᴴ` is positive semidefinite. -/
def IsContraction {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) : Prop :=
  (1 - K * Kᴴ).PosSemidef

theorem isContraction_def {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) :
    IsContraction K = (1 - K * Kᴴ).PosSemidef := rfl

@[grind =]
theorem isContraction_iff {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} :
    IsContraction K ↔ (1 - K * Kᴴ).PosSemidef := .rfl

/-- A complex `n × n` matrix `K` is a *strict contraction* if `1 - K * Kᴴ` is positive definite. -/
def IsStrictContraction {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) : Prop :=
  (1 - K * Kᴴ).PosDef

theorem isStrictContraction_def {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℂ) :
    IsStrictContraction K = (1 - K * Kᴴ).PosDef := rfl

@[grind =]
theorem isStrictContraction_iff {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} :
    IsStrictContraction K ↔ (1 - K * Kᴴ).PosDef := .rfl

/-- A complex `n × n` matrix `K` is a *strict `J`-contraction* with respect to `J` if
`J - K * J * Kᴴ` is positive definite. -/
def IsStrictJContraction {n : Type*} [Fintype n] (J K : Matrix n n ℂ) : Prop :=
  (J - K * J * Kᴴ).PosDef

theorem isStrictJContraction_def {n : Type*} [Fintype n] (J K : Matrix n n ℂ) :
    IsStrictJContraction J K = (J - K * J * Kᴴ).PosDef := rfl

@[grind =]
theorem isStrictJContraction_iff {n : Type*} [Fintype n] {J K : Matrix n n ℂ} :
    IsStrictJContraction J K ↔ (J - K * J * Kᴴ).PosDef := .rfl

@[simp]
theorem isStrictJContraction_one_iff {n : Type*} [Fintype n] [DecidableEq n] {K : Matrix n n ℂ} :
    IsStrictJContraction 1 K ↔ IsStrictContraction K := by
  simp [isStrictJContraction_iff, isStrictContraction_iff]

/-- Every strict contraction is a contraction. -/
theorem IsStrictContraction.isContraction {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : IsStrictContraction K) : IsContraction K :=
  hK.posSemidef

/-- Schur-complement symmetry for rectangular complex contractions: `1 - K * Kᴴ` is positive
semidefinite if and only if `1 - Kᴴ * K` is positive semidefinite. -/
theorem posSemidef_one_sub_mul_conjTranspose_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {K : Matrix m n ℂ} :
    (1 - K * Kᴴ).PosSemidef ↔ (1 - Kᴴ * K).PosSemidef := by
  let _ : Invertible (1 : Matrix n n ℂ) := invertibleOne
  let _ : Invertible (1 : Matrix m m ℂ) := invertibleOne
  have h₁ := Matrix.PosDef.fromBlocks₂₂ (1 : Matrix m m ℂ) K (Matrix.PosDef.one (n := n) (R := ℂ))
  have h₂ := Matrix.PosDef.fromBlocks₁₁ K (1 : Matrix n n ℂ) (Matrix.PosDef.one (n := m) (R := ℂ))
  rw [inv_one, Matrix.mul_one] at h₁ h₂
  exact h₁.symm.trans h₂

private lemma posDef_one_sub_conjTranspose_mul_of_posDef {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {K : Matrix m n ℂ} (hK : (1 - K * Kᴴ).PosDef) :
    (1 - Kᴴ * K).PosDef := by
  have hpsd : (1 - Kᴴ * K).PosSemidef :=
    posSemidef_one_sub_mul_conjTranspose_iff.mp hK.posSemidef
  rw [hpsd.posDef_iff_det_ne_zero, Matrix.det_one_sub_mul_comm]
  exact hK.posSemidef.posDef_iff_det_ne_zero.mp hK

/-- Schur–Weinstein–Aronszajn symmetry for rectangular strict contractions: `1 - K * Kᴴ` is
positive definite if and only if `1 - Kᴴ * K` is positive definite. -/
theorem posDef_one_sub_mul_conjTranspose_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {K : Matrix m n ℂ} :
    (1 - K * Kᴴ).PosDef ↔ (1 - Kᴴ * K).PosDef := by
  refine ⟨posDef_one_sub_conjTranspose_mul_of_posDef, fun h ↦ ?_⟩
  have h' : (1 - Kᴴ * (Kᴴ)ᴴ).PosDef := by rwa [Matrix.conjTranspose_conjTranspose]
  have h'' := posDef_one_sub_conjTranspose_mul_of_posDef h'
  rwa [Matrix.conjTranspose_conjTranspose] at h''

/-- If `K` is a contraction, then `1 - Kᴴ * K` is also positive semidefinite. -/
theorem IsContraction.posSemidef_one_sub_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : IsContraction K) : (1 - Kᴴ * K).PosSemidef :=
  posSemidef_one_sub_mul_conjTranspose_iff.mp hK

@[simp]
theorem isContraction_conjTranspose_iff {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} : IsContraction Kᴴ ↔ IsContraction K := by
  rw [isContraction_iff, isContraction_iff, Matrix.conjTranspose_conjTranspose,
    posSemidef_one_sub_mul_conjTranspose_iff]

/-- If `K` is a strict contraction, then `1 - Kᴴ * K` is also positive definite. -/
theorem IsStrictContraction.posDef_one_sub_conjTranspose_mul {n : Type*} [Fintype n]
    [DecidableEq n] {K : Matrix n n ℂ} (hK : IsStrictContraction K) : (1 - Kᴴ * K).PosDef :=
  posDef_one_sub_mul_conjTranspose_iff.mp hK

@[simp]
theorem isStrictContraction_conjTranspose_iff {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} : IsStrictContraction Kᴴ ↔ IsStrictContraction K := by
  rw [isStrictContraction_iff, isStrictContraction_iff, Matrix.conjTranspose_conjTranspose,
    posDef_one_sub_mul_conjTranspose_iff]

private lemma re_dotProduct_one_sub_conjTranspose_mul {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℂ) (v : n → ℂ) :
    (star v ⬝ᵥ ((1 - Kᴴ * K) *ᵥ v)).re =
      (star v ⬝ᵥ v).re - (star (K *ᵥ v) ⬝ᵥ (K *ᵥ v)).re := by
  have hdot : star v ⬝ᵥ ((1 - Kᴴ * K) *ᵥ v) = star v ⬝ᵥ v - star (K *ᵥ v) ⬝ᵥ (K *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec]
  rw [hdot, Complex.sub_re]

/-- Euclidean quadratic-form inequality for a contraction:
`Re ⟨K v, K v⟩ ≤ Re ⟨v, v⟩` for every vector `v : n → ℂ`. -/
theorem IsContraction.re_dotProduct_mulVec_le {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : IsContraction K) (v : n → ℂ) :
    (star (K *ᵥ v) ⬝ᵥ (K *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  have hnn : 0 ≤ (star v ⬝ᵥ ((1 - Kᴴ * K) *ᵥ v)).re :=
    (IsContraction.posSemidef_one_sub_conjTranspose_mul hK).re_dotProduct_nonneg v
  rw [re_dotProduct_one_sub_conjTranspose_mul] at hnn
  linarith

/-- Strict Euclidean quadratic-form inequality for a strict contraction:
`Re ⟨K v, K v⟩ < Re ⟨v, v⟩` for every nonzero vector `v : n → ℂ`. -/
theorem IsStrictContraction.re_dotProduct_mulVec_lt {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : IsStrictContraction K) {v : n → ℂ} (hv : v ≠ 0) :
    (star (K *ᵥ v) ⬝ᵥ (K *ᵥ v)).re < (star v ⬝ᵥ v).re := by
  have hpos : 0 < (star v ⬝ᵥ ((1 - Kᴴ * K) *ᵥ v)).re :=
    (IsStrictContraction.posDef_one_sub_conjTranspose_mul hK).re_dotProduct_pos hv
  rw [re_dotProduct_one_sub_conjTranspose_mul] at hpos
  linarith

/-- Strict indefinite quadratic-form inequality for a strict `J`-contraction: for every nonzero
`v : n → ℂ`, `Re ((Kᴴ v)* J (Kᴴ v)) < Re (v* J v)`. -/
theorem IsStrictJContraction.re_dotProduct_mulVec_lt {n : Type*} [Fintype n]
    {J K : Matrix n n ℂ} (hK : IsStrictJContraction J K) {v : n → ℂ} (hv : v ≠ 0) :
    (star (Kᴴ *ᵥ v) ⬝ᵥ (J *ᵥ (Kᴴ *ᵥ v))).re < (star v ⬝ᵥ (J *ᵥ v)).re := by
  have hpos : 0 < (star v ⬝ᵥ ((J - K * J * Kᴴ) *ᵥ v)).re := hK.re_dotProduct_pos hv
  have hkv : star v ᵥ* K = star (Kᴴ *ᵥ v) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have h2 : star v ⬝ᵥ ((K * J * Kᴴ) *ᵥ v) = star (Kᴴ *ᵥ v) ⬝ᵥ (J *ᵥ (Kᴴ *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hkv]
  have hdot : star v ⬝ᵥ ((J - K * J * Kᴴ) *ᵥ v) =
      star v ⬝ᵥ (J *ᵥ v) - star (Kᴴ *ᵥ v) ⬝ᵥ (J *ᵥ (Kᴴ *ᵥ v)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, h2]
  rw [hdot, Complex.sub_re] at hpos
  linarith

end Contractions

/-! ### 3. Block-Diagonal Invertibility and Structural Similarity -/

section StructuralSimilarity

/-- A multi-block diagonal matrix is invertible (`IsUnit`) if and only if every diagonal block is
invertible. -/
@[simp, grind =]
theorem isUnit_blockDiagMatrix_iff {d N : ℕ} {n : Fin d → ℕ} {R : Type*} [Semiring R]
    (e : (Σ j : Fin d, Fin (n j)) ≃ Fin N)
    {S : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) R} :
    IsUnit (BlockScalar.blockDiagMatrix e S) ↔ ∀ j : Fin d, IsUnit (S j) := by
  refine ⟨fun ⟨u, hu⟩ j ↦ ?_, fun h ↦ ?_⟩
  · let T : Matrix (Fin (n j)) (Fin (n j)) R :=
      fun a b ↦ ((u⁻¹ : (Matrix (Fin N) (Fin N) R)ˣ) : Matrix (Fin N) (Fin N) R)
        (e ⟨j, a⟩) (e ⟨j, b⟩)
    have hST : S j * T = 1 := by
      ext a b
      have h1 : (BlockScalar.blockDiagMatrix e S *
          ((u⁻¹ : (Matrix (Fin N) (Fin N) R)ˣ) : Matrix (Fin N) (Fin N) R))
            (e ⟨j, a⟩) (e ⟨j, b⟩) =
          (1 : Matrix (Fin N) (Fin N) R) (e ⟨j, a⟩) (e ⟨j, b⟩) := by
        rw [← hu, Units.mul_inv]
      rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single j] at h1
      · simp only [BlockScalar.blockDiagMatrix_apply_eq] at h1
        rw [Matrix.mul_apply, h1]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : e ⟨j, a⟩ ≠ e ⟨j, b⟩ :=
            fun heq ↦ hab (eq_of_heq (Sigma.mk.inj (e.injective heq)).2)
          simp [hab, hne]
      · intro i _ hij
        exact Finset.sum_eq_zero fun c _ ↦ by
          rw [BlockScalar.blockDiagMatrix_apply_ne e S hij.symm, zero_mul]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hTS : T * S j = 1 := by
      ext a b
      have h1 : (((u⁻¹ : (Matrix (Fin N) (Fin N) R)ˣ) : Matrix (Fin N) (Fin N) R) *
          BlockScalar.blockDiagMatrix e S) (e ⟨j, a⟩) (e ⟨j, b⟩) =
          (1 : Matrix (Fin N) (Fin N) R) (e ⟨j, a⟩) (e ⟨j, b⟩) := by
        rw [← hu, Units.inv_mul]
      rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single j] at h1
      · simp only [BlockScalar.blockDiagMatrix_apply_eq] at h1
        rw [Matrix.mul_apply, h1]
        by_cases hab : a = b
        · subst hab; simp
        · have hne : e ⟨j, a⟩ ≠ e ⟨j, b⟩ :=
            fun heq ↦ hab (eq_of_heq (Sigma.mk.inj (e.injective heq)).2)
          simp [hab, hne]
      · intro i _ hij
        exact Finset.sum_eq_zero fun c _ ↦ by
          rw [BlockScalar.blockDiagMatrix_apply_ne e S hij, mul_zero]
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    exact ⟨⟨S j, T, hST, hTS⟩, rfl⟩
  · choose v hv using h
    refine ⟨⟨BlockScalar.blockDiagMatrix e S,
      BlockScalar.blockDiagMatrix e (fun j ↦ ((v j)⁻¹ : (Matrix _ _ R)ˣ)), ?_, ?_⟩, rfl⟩
    · rw [← BlockScalar.blockDiagMatrix_mul]
      have hmul : (fun j ↦ S j * (((v j)⁻¹ : (Matrix _ _ R)ˣ) : Matrix _ _ R)) = 1 := by
        funext j; rw [← hv j]; exact Units.mul_inv (v j)
      rw [hmul, BlockScalar.blockDiagMatrix_one]
    · rw [← BlockScalar.blockDiagMatrix_mul]
      have hmul : (fun j ↦ (((v j)⁻¹ : (Matrix _ _ R)ˣ) : Matrix _ _ R) * S j) = 1 := by
        funext j; rw [← hv j]; exact Units.inv_mul (v j)
      rw [hmul, BlockScalar.blockDiagMatrix_one]

/-- Two `N × N` complex matrices `K₁` and `K₂` are *structurally similar* with respect to an
ordered partition `hn : N = ∑ j : Fin d, n j` if `K₂ = S⁻¹ K₁ S` for some invertible block-diagonal
matrix $S = \bigoplus_{j=1}^d S_j$ with $S_j \in \mathrm{GL}_{n_j}(\mathbb{C})$. -/
def IsStructurallySimilar {d N : ℕ} {n : Fin d → ℕ} (hn : N = ∑ j : Fin d, n j)
    (K₁ K₂ : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∃ S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ,
    K₂ = (((BlockScalar.blockDiagGLHom (partEquiv hn) S)⁻¹ :
        Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K₁ *
      (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ)

theorem isStructurallySimilar_def {d N : ℕ} {n : Fin d → ℕ} (hn : N = ∑ j : Fin d, n j)
    (K₁ K₂ : Matrix (Fin N) (Fin N) ℂ) :
    IsStructurallySimilar hn K₁ K₂ =
      ∃ S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ,
        K₂ = (((BlockScalar.blockDiagGLHom (partEquiv hn) S)⁻¹ :
            Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K₁ *
          (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ) := rfl

@[simp, grind =]
theorem isStructurallySimilar_iff {d N : ℕ} {n : Fin d → ℕ} (hn : N = ∑ j : Fin d, n j)
    {K₁ K₂ : Matrix (Fin N) (Fin N) ℂ} :
    IsStructurallySimilar hn K₁ K₂ ↔
      ∃ S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ,
        K₂ = (((BlockScalar.blockDiagGLHom (partEquiv hn) S)⁻¹ :
            Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) * K₁ *
          (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ) := .rfl

/-- Structural similarity is reflexive. -/
theorem IsStructurallySimilar.refl {d N : ℕ} {n : Fin d → ℕ} (hn : N = ∑ j : Fin d, n j)
    (K : Matrix (Fin N) (Fin N) ℂ) : IsStructurallySimilar hn K K :=
  ⟨1, by simp⟩

/-- Structural similarity is symmetric. -/
theorem IsStructurallySimilar.symm {d N : ℕ} {n : Fin d → ℕ} {hn : N = ∑ j : Fin d, n j}
    {K₁ K₂ : Matrix (Fin N) (Fin N) ℂ} (h : IsStructurallySimilar hn K₁ K₂) :
    IsStructurallySimilar hn K₂ K₁ := by
  rcases h with ⟨S, rfl⟩
  let G := BlockScalar.blockDiagGLHom (partEquiv hn) S
  refine ⟨S⁻¹, ?_⟩
  simp only [map_inv, inv_inv]
  calc (K₁ : Matrix (Fin N) (Fin N) ℂ)
      = 1 * K₁ * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = ((G : Matrix _ _ ℂ) * ((G⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix _ _ ℂ)) * K₁ *
          ((G : Matrix _ _ ℂ) * ((G⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix _ _ ℂ)) := by
          rw [Units.mul_inv]
    _ = (G : Matrix _ _ ℂ) * (((G⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix _ _ ℂ) * K₁ *
          (G : Matrix _ _ ℂ)) * ((G⁻¹ : Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix _ _ ℂ) := by
          simp only [Matrix.mul_assoc]

/-- Structural similarity is transitive. -/
theorem IsStructurallySimilar.trans {d N : ℕ} {n : Fin d → ℕ} {hn : N = ∑ j : Fin d, n j}
    {K₁ K₂ K₃ : Matrix (Fin N) (Fin N) ℂ} (h₁₂ : IsStructurallySimilar hn K₁ K₂)
    (h₂₃ : IsStructurallySimilar hn K₂ K₃) : IsStructurallySimilar hn K₁ K₃ := by
  rcases h₁₂ with ⟨S₁, rfl⟩
  rcases h₂₃ with ⟨S₂, rfl⟩
  refine ⟨S₁ * S₂, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

/-- Left-conjugation form of structural similarity (`K₂ = S K₁ S⁻¹`), reconciling the two
conjugation conventions `S K S⁻¹` and `S⁻¹ K S` for invertible block-diagonal `S`. -/
theorem isStructurallySimilar_iff_exists_mul_inv {d N : ℕ} {n : Fin d → ℕ}
    (hn : N = ∑ j : Fin d, n j) {K₁ K₂ : Matrix (Fin N) (Fin N) ℂ} :
    IsStructurallySimilar hn K₁ K₂ ↔
      ∃ S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ,
        K₂ = (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ) * K₁ *
          (((BlockScalar.blockDiagGLHom (partEquiv hn) S)⁻¹ :
            Matrix.GeneralLinearGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) := by
  rw [isStructurallySimilar_iff]
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S⁻¹, ?_⟩, fun ⟨S, hS⟩ ↦ ⟨S⁻¹, ?_⟩⟩
  · simp only [map_inv, inv_inv]; exact hS
  · simp only [map_inv, inv_inv]; exact hS

/-- Bare-matrix characterization of `IsStructurallySimilar` via matrix tuples
`S : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) ℂ` whose block-diagonal assembly is invertible. -/
theorem isStructurallySimilar_iff_exists_isUnit {d N : ℕ} {n : Fin d → ℕ}
    (hn : N = ∑ j : Fin d, n j) {K₁ K₂ : Matrix (Fin N) (Fin N) ℂ} :
    IsStructurallySimilar hn K₁ K₂ ↔
      ∃ S : ∀ j : Fin d, Matrix (Fin (n j)) (Fin (n j)) ℂ,
        IsUnit (BlockScalar.blockDiagMatrix (partEquiv hn) S) ∧
          K₂ = (BlockScalar.blockDiagMatrix (partEquiv hn) S)⁻¹ * K₁ *
            BlockScalar.blockDiagMatrix (partEquiv hn) S := by
  rw [isStructurallySimilar_iff]
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun ⟨M, hu, hM⟩ ↦ ?_⟩
  · let G := BlockScalar.blockDiagGLHom (partEquiv hn) S
    refine ⟨fun j ↦ (S j : Matrix (Fin (n j)) (Fin (n j)) ℂ), ?_, ?_⟩
    · rw [← BlockScalar.coe_blockDiagGLHom]; exact G.isUnit
    · rw [← BlockScalar.coe_blockDiagGLHom, ← Matrix.coe_units_inv]; exact hS
  · have hu_blk := (isUnit_blockDiagMatrix_iff (partEquiv hn)).mp hu
    let S : ∀ j : Fin d, Matrix.GeneralLinearGroup (Fin (n j)) ℂ := fun j ↦ (hu_blk j).unit
    have hcoe : (BlockScalar.blockDiagGLHom (partEquiv hn) S : Matrix (Fin N) (Fin N) ℂ) =
        BlockScalar.blockDiagMatrix (partEquiv hn) M := rfl
    refine ⟨S, ?_⟩
    rw [← hcoe, ← Matrix.coe_units_inv] at hM
    exact hM

end StructuralSimilarity

end Papers.arxiv_2411_05385
