module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, Kyle A. Gallivan, "The
   eigenvalue decomposition of normal matrices by the skew-symmetric part", arXiv:2410.12421v1,
   https://arxiv.org/abs/2410.12421v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Papers.arxiv_2410_12421.SkewHamiltonian

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Symplectic Krylov Orthogonality and Symplectic Lanczos Tridiagonalization

Krylov-subspace and Lanczos tridiagonalization theory for real `2m × 2m` symmetric
skew-Hamiltonian matrices: order-`k` Krylov column matrices and their bridge to
`Module.End.krylovSubspace`, universal Krylov symplectic orthogonality and biorthogonality, exact
symplectic column-doubling `[Y₁ | J Y₁]`, three-term symplectic Lanczos invariant-subspace and
columnwise recurrence relations, `m`-step symplectic Lanczos tridiagonalization, ortho-symplectic
eigenvector recovery, and a coupled `4 × 4` rational non-vacuity witness, proved under standard
Lean axioms.

## Main declarations

* `krylovCols`, `range_mulVecLin_krylovCols`,
  `IsSymmSkewHamiltonian.krylov_symplectic_orthogonality`,
  `IsSymmSkewHamiltonian.krylov_symplectic_biorthogonality`,
  `IsSymmSkewHamiltonian.transpose_krylovCols_mul_symplectic_mul`,
  `IsSymmSkewHamiltonian.transpose_krylovCols_mul_self_mul_symplectic_mul`: Krylov column matrix
  `[b, A b, …, A^{k-1} b]`, `krylovSubspace` bridge, and symplectic orthogonality.
* `symplecticPairCols`, `symplectic_mul_symplecticPairCols`,
  `transpose_symplecticPairCols_mul_self`, `transpose_symplecticPairCols_mul_self_eq_one_iff`,
  `symplecticPairCols_mem_orthogonalGroup_and_symplectic`,
  `symplecticPairCols_mem_orthogonalGroup_and_mem_symplecticGroup`,
  `IsSymmSkewHamiltonian.transpose_symplecticPairCols_mul_mul`: symplectic column-doubling
  `[Y₁ | J Y₁]`, commutation with `J`, `symplecticGroup` membership, and block Rayleigh quotient.
* `mul_blocks_of_symplecticPairCols_block_decomp`, `transpose_mul_mul_apply_dotProduct`,
  `lanczos_three_term_recurrence_of_mul_tridiag`: Lanczos invariant-subspace equations
  `A * Y₁ = Y₁ * T_m` and `A * (J * Y₁) = (J * Y₁) * T_m` and columnwise three-term recurrence.
* `existsUnique_thin_qr_sum_fin`, `IsSymmSkewHamiltonian.exists_krylovCols_mulVec_rank_eq`,
  `IsSymmSkewHamiltonian.lanczos_tridiag_of_thin_qr_krylovCols`,
  `IsSymmSkewHamiltonian.existsUnique_lanczos_qr_of_krylovCols_rank_eq`,
  `exists_orthoSymplectic_lanczos_tridiag`, `orthoSymplectic_evd_of_tridiag_evd`,
  `exists_orthoSymplectic_evd_of_block_tridiag`,
  `exists_symmSkewHamiltonian_lanczos_witness_fin_two`: starting-vector existence, `m`-step
  Lanczos tridiagonalization, ortho-symplectic EVD recovery, and `4 × 4` rational witness.

## Source correspondence

- `ELA9957.tex`, Section `\label{app:sym_skew_hamiltonian}` and
  Equation `\label{eq:skew_hamiltonian}` (`arXiv:2410.12421v1`):
  - `\label{eq:symplectic_orthogonality}`, `\label{eq:biorthogonality}`: `krylovCols`,
    `krylovCols_def`, `krylovCols_apply`, `krylovCols_zero_right`, `range_mulVecLin_krylovCols`,
    `IsSymmSkewHamiltonian.krylov_symplectic_orthogonality`,
    `IsSymmSkewHamiltonian.krylov_symplectic_biorthogonality`,
    `IsSymmSkewHamiltonian.transpose_krylovCols_mul_symplectic_mul`,
    `IsSymmSkewHamiltonian.transpose_krylovCols_mul_self_mul_symplectic_mul`.
  - `\label{alg:symplectic_lanczos}`: `symplecticPairCols`, `symplecticPairCols_def`,
    `symplecticPairCols_apply_inl`, `symplecticPairCols_apply_inr`,
    `symplectic_mul_symplecticPairCols`, `transpose_symplecticPairCols_mul_self`,
    `transpose_symplecticPairCols_mul_self_eq_one_iff`,
    `symplecticPairCols_mem_orthogonalGroup_and_symplectic`,
    `symplecticPairCols_mem_orthogonalGroup_and_mem_symplecticGroup`,
    `IsSymmSkewHamiltonian.transpose_symplecticPairCols_mul_mul`,
    `mul_blocks_of_symplecticPairCols_block_decomp`, `transpose_mul_mul_apply_dotProduct`,
    `lanczos_three_term_recurrence_of_mul_tridiag`.
  - `\label{thm:symplectic_tridiag}`, `\label{eq:skew_hamiltonian}`:
    `existsUnique_thin_qr_sum_fin`, `IsSymmSkewHamiltonian.exists_krylovCols_mulVec_rank_eq`,
    `IsSymmSkewHamiltonian.lanczos_tridiag_of_thin_qr_krylovCols`,
    `IsSymmSkewHamiltonian.existsUnique_lanczos_qr_of_krylovCols_rank_eq`,
    `exists_orthoSymplectic_lanczos_tridiag`, `orthoSymplectic_evd_of_tridiag_evd`,
    `exists_orthoSymplectic_evd_of_block_tridiag`,
    `exists_symmSkewHamiltonian_lanczos_witness_fin_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_12421

open Matrix Polynomial
open scoped Matrix

private lemma mul_transpose_of_mem_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) : Q * Qᵀ = 1 := by
  rwa [mem_orthogonalGroup_iff] at hQ

private lemma transpose_mul_of_mem_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) : Qᵀ * Q = 1 := by
  rwa [mem_orthogonalGroup_iff'] at hQ

/-! ### 1. Order-`k` Krylov Column Matrices -/

section KrylovCols
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The order-`k` Krylov column matrix `K_k(A, b) = [b, A b, …, A^{k-1} b] : Matrix n (Fin k) ℝ`. -/
def krylovCols (A : Matrix n n ℝ) (b : n → ℝ) (k : ℕ) : Matrix n (Fin k) ℝ :=
  Matrix.of fun r j ↦ ((A ^ j.1) *ᵥ b) r

/-- Definitional expansion of `krylovCols`. -/
theorem krylovCols_def (A : Matrix n n ℝ) (b : n → ℝ) (k : ℕ) :
    krylovCols A b k = Matrix.of fun r j ↦ ((A ^ j.1) *ᵥ b) r := by rfl

/-- Entrywise evaluation of `krylovCols`. -/
@[simp, grind =] theorem krylovCols_apply (A : Matrix n n ℝ) (b : n → ℝ) (k : ℕ)
    (r : n) (j : Fin k) : krylovCols A b k r j = ((A ^ j.1) *ᵥ b) r := by rfl

/-- The Krylov column matrix generated by the zero starting vector is zero. -/
@[simp, grind =] theorem krylovCols_zero_right (A : Matrix n n ℝ) (k : ℕ) :
    krylovCols A 0 k = 0 := by ext r j; simp

private lemma mulVecLin_pow_apply_vec (A : Matrix n n ℝ) (b : n → ℝ) (j : ℕ) :
    ((A.mulVecLin : Module.End ℝ (n → ℝ)) ^ j) b = (A ^ j) *ᵥ b := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']; change A.mulVecLin (((A.mulVecLin : Module.End ℝ (n → ℝ)) ^ j) b) = _
    rw [ih, mulVecLin_apply, mulVec_mulVec, ← pow_succ']

/-- The column space of `krylovCols A b k` equals `Module.End.krylovSubspace A.mulVecLin b k`. -/
theorem range_mulVecLin_krylovCols (A : Matrix n n ℝ) (b : n → ℝ) (k : ℕ) :
    LinearMap.range (krylovCols A b k).mulVecLin =
      Module.End.krylovSubspace A.mulVecLin b k := by
  rw [Matrix.range_mulVecLin, Module.End.krylovSubspace_def]
  congr 1; ext x; simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, j.2, by rw [mulVecLin_pow_apply_vec, ← hj]; rfl⟩,
    fun ⟨j, hj, hx⟩ ↦ ⟨⟨j, hj⟩, by rw [← hx, mulVecLin_pow_apply_vec]; rfl⟩⟩
end KrylovCols

/-! ### 2. Krylov Symplectic Orthogonality and Symplectic Column-Doubling -/

section SymplecticKrylovAndPairCols
variable {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype m] in
private lemma symplectic_transpose :
    (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ)ᵀ =
      -(fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) := J_transpose m ℝ

private lemma symplectic_mul_self :
    (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * fromBlocks 0 (-1) 1 0 = -1 :=
  J_squared m ℝ

private lemma symplectic_transpose_mul_self :
    (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ)ᵀ * fromBlocks 0 (-1) 1 0 = 1 := by
  rw [symplectic_transpose, Matrix.neg_mul, symplectic_mul_self, neg_neg]

private lemma dotProduct_mulVec_eq_zero_of_skewSymm {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : Mᵀ = -M) (x : n → ℝ) : x ⬝ᵥ (M *ᵥ x) = 0 := by
  have h1 : x ⬝ᵥ (M *ᵥ x) = -(x ⬝ᵥ (M *ᵥ x)) := by
    calc x ⬝ᵥ (M *ᵥ x) = (Mᵀ *ᵥ x) ⬝ᵥ x := by rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = -(x ⬝ᵥ (M *ᵥ x)) := by rw [hM, neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

private lemma pow_commute_symplectic {A : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hA : IsSymmSkewHamiltonian A) (r : ℕ) :
    A ^ r * fromBlocks 0 (-1) 1 0 = fromBlocks 0 (-1) 1 0 * A ^ r :=
  Commute.pow_left (isSymmSkewHamiltonian_iff.mp hA).2 r

private lemma pow_isSymm_of_ssh {A : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hA : IsSymmSkewHamiltonian A) (r : ℕ) : (A ^ r)ᵀ = A ^ r := by
  have hSymm := (isSymmSkewHamiltonian_iff.mp hA).1
  induction r with
  | zero => simp
  | succ r ih =>
    calc (A ^ (r + 1))ᵀ = Aᵀ * (A ^ r)ᵀ := by rw [pow_succ, transpose_mul]
      _ = A ^ (r + 1) := by rw [hSymm.eq, ih, ← pow_succ']

/-- **Universal Krylov symplectic orthogonality**: for any symmetric skew-Hamiltonian matrix `A`,
any `b : m ⊕ m → ℝ`, and any `i, j : ℕ`, `A^i b` and `A^j b` are symplectically orthogonal. -/
theorem IsSymmSkewHamiltonian.krylov_symplectic_orthogonality {A : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hA : IsSymmSkewHamiltonian A) (b : m ⊕ m → ℝ) (i j : ℕ) :
    ((A ^ i) *ᵥ b) ⬝ᵥ
      ((fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) *ᵥ ((A ^ j) *ᵥ b)) = 0 := by
  let J₀ : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks 0 (-1) 1 0
  have hskew : (A ^ (i + j) * J₀)ᵀ = -(A ^ (i + j) * J₀) := by
    rw [transpose_mul, symplectic_transpose, pow_isSymm_of_ssh hA (i + j), Matrix.neg_mul,
      ← pow_commute_symplectic hA (i + j)]
  have hprod : A ^ i * J₀ * A ^ j = A ^ (i + j) * J₀ := by
    rw [Matrix.mul_assoc, ← pow_commute_symplectic hA j, ← Matrix.mul_assoc, ← pow_add]
  calc ((A ^ i) *ᵥ b) ⬝ᵥ (J₀ *ᵥ ((A ^ j) *ᵥ b))
      = ((A ^ i)ᵀ *ᵥ b) ⬝ᵥ (J₀ *ᵥ ((A ^ j) *ᵥ b)) := by rw [pow_isSymm_of_ssh hA i]
    _ = (b ᵥ* (A ^ i)) ⬝ᵥ (J₀ *ᵥ ((A ^ j) *ᵥ b)) := by rw [mulVec_transpose]
    _ = b ⬝ᵥ ((A ^ i) *ᵥ (J₀ *ᵥ ((A ^ j) *ᵥ b))) := by rw [dotProduct_mulVec b (A ^ i)]
    _ = b ⬝ᵥ ((A ^ (i + j) * J₀) *ᵥ b) := by rw [mulVec_mulVec, mulVec_mulVec, hprod]
    _ = 0 := dotProduct_mulVec_eq_zero_of_skewSymm hskew b

/-- **Universal Krylov symplectic biorthogonality**: for any symmetric skew-Hamiltonian matrix `A`,
any `b : m ⊕ m → ℝ`, and any `i, j : ℕ`, `((A ^ i) *ᵥ b) ⬝ᵥ ((A * J) *ᵥ ((A ^ j) *ᵥ b)) = 0`. -/
theorem IsSymmSkewHamiltonian.krylov_symplectic_biorthogonality {A : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hA : IsSymmSkewHamiltonian A) (b : m ⊕ m → ℝ) (i j : ℕ) :
    ((A ^ i) *ᵥ b) ⬝ᵥ
      ((A * (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ)) *ᵥ ((A ^ j) *ᵥ b)) = 0 := by
  let J₀ : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks 0 (-1) 1 0
  have hSymm := (isSymmSkewHamiltonian_iff.mp hA).1
  calc ((A ^ i) *ᵥ b) ⬝ᵥ ((A * J₀) *ᵥ ((A ^ j) *ᵥ b))
      = ((A ^ (i + 1)) *ᵥ b) ⬝ᵥ (J₀ *ᵥ ((A ^ j) *ᵥ b)) := by
        rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hSymm.eq, mulVec_mulVec,
          ← pow_succ']
    _ = 0 := hA.krylov_symplectic_orthogonality b (i + 1) j

/-- Matrix-form Krylov symplectic orthogonality `(krylovCols A b k)ᵀ * J * krylovCols A b k = 0`. -/
theorem IsSymmSkewHamiltonian.transpose_krylovCols_mul_symplectic_mul
    {A : Matrix (m ⊕ m) (m ⊕ m) ℝ} (hA : IsSymmSkewHamiltonian A) (b : m ⊕ m → ℝ) (k : ℕ) :
    (krylovCols A b k)ᵀ * (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) *
      krylovCols A b k = 0 := by
  ext p q; rw [Matrix.mul_assoc, Matrix.mul_apply]
  simpa [mulVec, dotProduct, Matrix.mul_apply, transpose_apply] using
    hA.krylov_symplectic_orthogonality b p.1 q.1

/-- Matrix-form Krylov symplectic biorthogonality
`(krylovCols A b k)ᵀ * A * J * krylovCols A b k = 0`. -/
theorem IsSymmSkewHamiltonian.transpose_krylovCols_mul_self_mul_symplectic_mul
    {A : Matrix (m ⊕ m) (m ⊕ m) ℝ} (hA : IsSymmSkewHamiltonian A) (b : m ⊕ m → ℝ) (k : ℕ) :
    (krylovCols A b k)ᵀ * A * (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) *
      krylovCols A b k = 0 := by
  let J₀ : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks 0 (-1) 1 0
  ext p q
  have hassoc : (krylovCols A b k)ᵀ * A * J₀ * krylovCols A b k =
      (krylovCols A b k)ᵀ * ((A * J₀) * krylovCols A b k) := by simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply]
  simpa [J₀, mulVec, dotProduct, Matrix.mul_apply, transpose_apply] using
    hA.krylov_symplectic_biorthogonality b p.1 q.1

/-- Symplectic column-doubling constructor `[Y₁ | J Y₁] : Matrix (m ⊕ m) (k ⊕ k) ℝ`. -/
def symplecticPairCols {k : Type*} (Y₁ : Matrix (m ⊕ m) k ℝ) : Matrix (m ⊕ m) (k ⊕ k) ℝ :=
  Matrix.of fun r c ↦ match c with
    | Sum.inl j => Y₁ r j
    | Sum.inr j => ((fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁) r j

/-- Definitional expansion of `symplecticPairCols`. -/
theorem symplecticPairCols_def {k : Type*} (Y₁ : Matrix (m ⊕ m) k ℝ) :
    symplecticPairCols Y₁ = Matrix.of fun r c ↦ match c with
      | Sum.inl j => Y₁ r j
      | Sum.inr j => ((fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁) r j := by rfl

/-- Left-block column evaluation of `symplecticPairCols`. -/
@[simp, grind =] theorem symplecticPairCols_apply_inl {k : Type*} (Y₁ : Matrix (m ⊕ m) k ℝ)
    (r : m ⊕ m) (j : k) : symplecticPairCols Y₁ r (Sum.inl j) = Y₁ r j := by rfl

/-- Right-block column evaluation of `symplecticPairCols`. -/
@[simp, grind =] theorem symplecticPairCols_apply_inr {k : Type*} (Y₁ : Matrix (m ⊕ m) k ℝ)
    (r : m ⊕ m) (j : k) : symplecticPairCols Y₁ r (Sum.inr j) =
      ((fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁) r j := by rfl

/-- **Exact symplectic commutation of `symplecticPairCols`**: unconditionally for any `Y₁`,
`J * symplecticPairCols Y₁ = symplecticPairCols Y₁ * J`. -/
theorem symplectic_mul_symplecticPairCols {k : Type*} [Fintype k] [DecidableEq k]
    (Y₁ : Matrix (m ⊕ m) k ℝ) :
    fromBlocks 0 (-1) 1 0 * symplecticPairCols Y₁ =
      symplecticPairCols Y₁ * fromBlocks 0 (-1) 1 0 := by
  let Jm : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks 0 (-1) 1 0
  let Jk : Matrix (k ⊕ k) (k ⊕ k) ℝ := fromBlocks 0 (-1) 1 0
  change Jm * symplecticPairCols Y₁ = symplecticPairCols Y₁ * Jk
  ext r (j | j)
  · simp [Jm, Jk, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · have hlhs : (Jm * symplecticPairCols Y₁) r (Sum.inr j) = -Y₁ r j := by
      calc (Jm * symplecticPairCols Y₁) r (Sum.inr j)
          = (Jm * (Jm * Y₁)) r j := by simp [Jm, Matrix.mul_apply]
        _ = ((Jm * Jm) * Y₁) r j := by rw [Matrix.mul_assoc]
        _ = -Y₁ r j := by rw [show Jm * Jm = -1 from symplectic_mul_self, Matrix.neg_mul,
            Matrix.one_mul, Matrix.neg_apply]
    have hrhs : (symplecticPairCols Y₁ * Jk) r (Sum.inr j) = -Y₁ r j := by
      simp [Jk, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    rw [hlhs, hrhs]

private lemma transpose_symplecticPairCols_mul_gen {k : Type*}
    (M : Matrix (m ⊕ m) (m ⊕ m) ℝ) (Y₁ : Matrix (m ⊕ m) k ℝ) :
    (symplecticPairCols Y₁)ᵀ * M * symplecticPairCols Y₁ =
      fromBlocks (Y₁ᵀ * M * Y₁)
        (Y₁ᵀ * M * (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁)
        (((fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁)ᵀ * M * Y₁)
        (((fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁)ᵀ * M *
          ((fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁)) := by
  let J₀ : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks 0 (-1) 1 0
  have hcol_inl : ∀ r j, (M * symplecticPairCols Y₁) r (Sum.inl j) = (M * Y₁) r j := fun r j ↦ by
    simp [Matrix.mul_apply]
  have hcol_inr : ∀ r j, (M * symplecticPairCols Y₁) r (Sum.inr j) = (M * (J₀ * Y₁)) r j :=
    fun r j ↦ by simp [J₀, Matrix.mul_apply]
  ext (i | i) (j | j) <;> rw [Matrix.mul_assoc, Matrix.mul_apply]
  · rw [fromBlocks_apply₁₁]; simp_rw [hcol_inl, transpose_apply, symplecticPairCols_apply_inl]
    rw [Matrix.mul_assoc]; rfl
  · rw [fromBlocks_apply₁₂]; simp_rw [hcol_inr, transpose_apply, symplecticPairCols_apply_inl]
    simp only [J₀, Matrix.mul_assoc]; rfl
  · rw [fromBlocks_apply₂₁]; simp_rw [hcol_inl, transpose_apply, symplecticPairCols_apply_inr]
    rw [Matrix.mul_assoc]; rfl
  · rw [fromBlocks_apply₂₂]; simp_rw [hcol_inr, transpose_apply, symplecticPairCols_apply_inr]
    rw [Matrix.mul_assoc]; rfl

/-- Explicit `2 × 2` block Gram matrix of `symplecticPairCols Y₁`. -/
theorem transpose_symplecticPairCols_mul_self {k : Type*} (Y₁ : Matrix (m ⊕ m) k ℝ) :
    (symplecticPairCols Y₁)ᵀ * symplecticPairCols Y₁ =
      fromBlocks (Y₁ᵀ * Y₁)
        (Y₁ᵀ * (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁)
        (-(Y₁ᵀ * (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁))
        (Y₁ᵀ * Y₁) := by
  let J₀ : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks 0 (-1) 1 0
  have h1 := transpose_symplecticPairCols_mul_gen 1 Y₁
  simp only [Matrix.mul_one] at h1; rw [h1]; congr 1
  · rw [transpose_mul, show J₀ᵀ = -J₀ from symplectic_transpose, Matrix.mul_neg, Matrix.neg_mul]
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc J₀ᵀ J₀ Y₁,
      show J₀ᵀ * J₀ = 1 from symplectic_transpose_mul_self, Matrix.one_mul]

/-- Orthonormality characterization: `(symplecticPairCols Y₁)ᵀ * symplecticPairCols Y₁ = 1` iff
`Y₁ᵀ * Y₁ = 1` and `Y₁ᵀ * J * Y₁ = 0`. -/
theorem transpose_symplecticPairCols_mul_self_eq_one_iff {k : Type*} [DecidableEq k]
    (Y₁ : Matrix (m ⊕ m) k ℝ) :
    (symplecticPairCols Y₁)ᵀ * symplecticPairCols Y₁ = 1 ↔
      Y₁ᵀ * Y₁ = 1 ∧
        Y₁ᵀ * (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁ = 0 := by
  rw [transpose_symplecticPairCols_mul_self, ← fromBlocks_one, fromBlocks_inj]
  exact ⟨fun ⟨h1, h2, _, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, by simp [h2], h1⟩⟩

/-- When `Y₁ : Matrix (m ⊕ m) m ℝ` satisfies `Y₁ᵀ * Y₁ = 1` and `Y₁ᵀ * J * Y₁ = 0`,
`symplecticPairCols Y₁` is ortho-symplectic. -/
theorem symplecticPairCols_mem_orthogonalGroup_and_symplectic
    {Y₁ : Matrix (m ⊕ m) m ℝ} (horth : Y₁ᵀ * Y₁ = 1)
    (hiso : Y₁ᵀ * (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁ = 0) :
    symplecticPairCols Y₁ ∈ orthogonalGroup (m ⊕ m) ℝ ∧
      symplecticPairCols Y₁ * fromBlocks 0 (-1) 1 0 * (symplecticPairCols Y₁)ᵀ =
        fromBlocks 0 (-1) 1 0 := by
  have hY : symplecticPairCols Y₁ ∈ orthogonalGroup (m ⊕ m) ℝ :=
    (mem_orthogonalGroup_iff' _ _).mpr
      ((transpose_symplecticPairCols_mul_self_eq_one_iff Y₁).mpr ⟨horth, hiso⟩)
  exact ⟨hY, by rw [← symplectic_mul_symplecticPairCols Y₁, Matrix.mul_assoc,
    mul_transpose_of_mem_orthogonal hY, Matrix.mul_one]⟩

/-- Canonical `Matrix.symplecticGroup m ℝ` formulation of ortho-symplecticity of
`symplecticPairCols Y₁`. -/
theorem symplecticPairCols_mem_orthogonalGroup_and_mem_symplecticGroup
    {Y₁ : Matrix (m ⊕ m) m ℝ} (horth : Y₁ᵀ * Y₁ = 1)
    (hiso : Y₁ᵀ * (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁ = 0) :
    symplecticPairCols Y₁ ∈ orthogonalGroup (m ⊕ m) ℝ ∧
      symplecticPairCols Y₁ ∈ symplecticGroup m ℝ :=
  mem_orthogonalGroup_and_conj_symplectic_iff_mem_symplecticGroup.mp
    (symplecticPairCols_mem_orthogonalGroup_and_symplectic horth hiso)

/-- Explicit `2 × 2` block Rayleigh quotient of symmetric skew-Hamiltonian `A` under
`symplecticPairCols Y₁`. -/
theorem IsSymmSkewHamiltonian.transpose_symplecticPairCols_mul_mul {k : Type*}
    {A : Matrix (m ⊕ m) (m ⊕ m) ℝ} (hA : IsSymmSkewHamiltonian A) (Y₁ : Matrix (m ⊕ m) k ℝ) :
    (symplecticPairCols Y₁)ᵀ * A * symplecticPairCols Y₁ =
      fromBlocks (Y₁ᵀ * A * Y₁)
        (Y₁ᵀ * A * (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁)
        (-(Y₁ᵀ * A * (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁))
        (Y₁ᵀ * A * Y₁) := by
  let J₀ : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks 0 (-1) 1 0
  have hComm := (isSymmSkewHamiltonian_iff.mp hA).2
  rw [transpose_symplecticPairCols_mul_gen A Y₁]; congr 1
  · calc (J₀ * Y₁)ᵀ * A * Y₁ = -(Y₁ᵀ * (J₀ * A) * Y₁) := by
          rw [transpose_mul, show J₀ᵀ = -J₀ from symplectic_transpose]
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(Y₁ᵀ * A * J₀ * Y₁) := by rw [← hComm, Matrix.mul_assoc Y₁ᵀ A J₀]
  · calc (J₀ * Y₁)ᵀ * A * (J₀ * Y₁) = Y₁ᵀ * (J₀ᵀ * A * J₀) * Y₁ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Y₁ᵀ * A * Y₁ := by rw [hA.conj_symplectic]

/-! ### 3. Symplectic Lanczos Invariant-Subspace and Three-Term Recurrence Relations -/

/-- **Symplectic Lanczos invariant-subspace relations**: when
`Y = symplecticPairCols Y₁ ∈ orthogonalGroup (m ⊕ m) ℝ` satisfies
`A = Y * fromBlocks T_m 0 0 T_m * Yᵀ`, both `Y₁` and `J * Y₁` satisfy `A * Y₁ = Y₁ * T_m` and
`A * (J * Y₁) = (J * Y₁) * T_m`. -/
theorem mul_blocks_of_symplecticPairCols_block_decomp
    {A : Matrix (m ⊕ m) (m ⊕ m) ℝ} {Y₁ : Matrix (m ⊕ m) m ℝ} {T_m : Matrix m m ℝ}
    (hY : symplecticPairCols Y₁ ∈ orthogonalGroup (m ⊕ m) ℝ)
    (hA : A = symplecticPairCols Y₁ * fromBlocks T_m 0 0 T_m * (symplecticPairCols Y₁)ᵀ) :
    A * Y₁ = Y₁ * T_m ∧
      A * ((fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁) =
        ((fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ) * Y₁) * T_m := by
  let Y := symplecticPairCols Y₁
  let J₀ : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks 0 (-1) 1 0
  have hAY : A * Y = Y * fromBlocks T_m 0 0 T_m := by
    rw [hA, Matrix.mul_assoc, transpose_mul_of_mem_orthogonal hY, Matrix.mul_one]
  refine ⟨by ext r j; simpa [Y, Matrix.mul_apply, Fintype.sum_sum_type] using
      congrFun (congrFun hAY r) (Sum.inl j),
    by ext r j; simpa [Y, J₀, Matrix.mul_apply, Fintype.sum_sum_type] using
      congrFun (congrFun hAY r) (Sum.inr j)⟩
end SymplecticKrylovAndPairCols

section LanczosThreeTermRecurrence

/-- Entrywise Rayleigh-quotient formula `(Y₁ᵀ * A * Y₁) i j = y_i ⬝ᵥ (A *ᵥ y_j)`. -/
theorem transpose_mul_mul_apply_dotProduct {n k : Type*} [Fintype n]
    (A : Matrix n n ℝ) (Y₁ : Matrix n k ℝ) (i j : k) :
    (Y₁ᵀ * A * Y₁) i j = (fun r ↦ Y₁ r i) ⬝ᵥ (A *ᵥ fun r ↦ Y₁ r j) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]; simp [mulVec, dotProduct, Matrix.mul_apply]

/-- **Columnwise three-term Lanczos recurrence**: whenever `A * Y₁ = Y₁ * T_m` with tridiagonal
`T_m : Matrix (Fin m) (Fin m) ℝ`, the `i`-th column `y_i = fun r ↦ Y₁ r i` satisfies
`A *ᵥ y_i = T_m (i - 1) i • y_{i-1} + T_m i i • y_i + T_m (i + 1) i • y_{i+1}`. -/
theorem lanczos_three_term_recurrence_of_mul_tridiag {n : Type*} [Fintype n] {m : ℕ}
    {A : Matrix n n ℝ} {Y₁ : Matrix n (Fin m) ℝ} {T_m : Matrix (Fin m) (Fin m) ℝ}
    (hAY : A * Y₁ = Y₁ * T_m) (hT : T_m.IsTridiagonal) (i : Fin m) :
    A *ᵥ (fun r ↦ Y₁ r i) =
      (if hi0 : 0 < (i : ℕ) then
        T_m ⟨(i : ℕ) - 1, by omega⟩ i • fun r ↦ Y₁ r ⟨(i : ℕ) - 1, by omega⟩ else 0) +
      T_m i i • (fun r ↦ Y₁ r i) +
      (if hi1 : (i : ℕ) + 1 < m then
        T_m ⟨(i : ℕ) + 1, hi1⟩ i • fun r ↦ Y₁ r ⟨(i : ℕ) + 1, hi1⟩ else 0) := by
  ext r
  have hlhs : (A *ᵥ fun s ↦ Y₁ s i) r = ∑ k : Fin m, T_m k i * Y₁ r k := by
    have hmul : (A *ᵥ fun s ↦ Y₁ s i) r = (A * Y₁) r i := by
      simp [mulVec, dotProduct, Matrix.mul_apply]
    rw [hmul, hAY, Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  let f : Fin m → ℝ := fun k ↦ T_m k i * Y₁ r k
  have hprev : (if hi0 : 0 < (i : ℕ) then
      T_m ⟨(i : ℕ) - 1, by omega⟩ i • fun s ↦ Y₁ s ⟨(i : ℕ) - 1, by omega⟩ else 0) r =
      ∑ k : Fin m, if (k : ℕ) + 1 = (i : ℕ) then f k else 0 := by
    split_ifs with hi0
    · let k₀ : Fin m := ⟨(i : ℕ) - 1, by omega⟩
      have hiff : ∀ k : Fin m, ((k : ℕ) + 1 = (i : ℕ)) ↔ k = k₀ := fun k ↦
        ⟨fun hk ↦ Fin.ext (by dsimp [k₀]; omega), fun hk ↦ by subst hk; dsimp [k₀]; omega⟩
      simp_rw [hiff]; simp [f, k₀]
    · exact (Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hk ↦ by omega).symm
  have hdiag : (T_m i i • fun s ↦ Y₁ s i) r = ∑ k : Fin m, if k = i then f k else 0 := by simp [f]
  have hnext : (if hi1 : (i : ℕ) + 1 < m then
      T_m ⟨(i : ℕ) + 1, hi1⟩ i • fun s ↦ Y₁ s ⟨(i : ℕ) + 1, hi1⟩ else 0) r =
      ∑ k : Fin m, if (k : ℕ) = (i : ℕ) + 1 then f k else 0 := by
    split_ifs with hi1
    · let k₁ : Fin m := ⟨(i : ℕ) + 1, hi1⟩
      have hiff : ∀ k : Fin m, ((k : ℕ) = (i : ℕ) + 1) ↔ k = k₁ := fun k ↦
        ⟨fun hk ↦ Fin.ext hk, fun hk ↦ by subst hk; rfl⟩
      simp_rw [hiff]; simp [f, k₁]
    · exact (Finset.sum_eq_zero fun k _ ↦
        ite_eq_right_iff.mpr fun hk ↦ by have := k.isLt; omega).symm
  simp only [Pi.add_apply]
  rw [hlhs, hprev, hdiag, hnext, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htri := isTridiagonal_iff.mp hT k i
  have hk_eq : k = i ↔ (k : ℕ) = (i : ℕ) := ⟨congrArg Fin.val, Fin.ext⟩
  rw [if_congr hk_eq rfl rfl]
  split_ifs
  all_goals try omega
  all_goals simp only [add_zero, zero_add]
  all_goals try rfl
  simp [htri (by omega)]
end LanczosThreeTermRecurrence

/-! ### 4. `m`-Step Symplectic Lanczos Tridiagonalization and Ortho-Symplectic EVD Recovery -/

section LanczosTridiagonalization

private lemma isUnitaryCols_submatrix_equiv {p q r : Type*} [Fintype p] [Fintype q] [DecidableEq r]
    {Q : Matrix q r ℝ} (hQ : Q.IsUnitaryCols) (e : p ≃ q) : (Q.submatrix e id).IsUnitaryCols := by
  rw [isUnitaryCols_iff]; ext i j
  simpa only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, ← e.sum_comp]
    using congrFun (congrFun (isUnitaryCols_iff.mp hQ) i) j

/-- **Existence and uniqueness of positive-diagonal thin QR on `(Fin m ⊕ Fin m) × Fin m`**. -/
theorem existsUnique_thin_qr_sum_fin {m : ℕ} {K : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ}
    (hK : K.rank = m) :
    ∃ Y₁ : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ, ∃ R : Matrix (Fin m) (Fin m) ℝ,
      Y₁.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin m, 0 < R j j) ∧ K = Y₁ * R ∧
      ∀ (Y₂ : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ) (R₂ : Matrix (Fin m) (Fin m) ℝ),
        Y₂.IsUnitaryCols → R₂.IsUpperTriangular → (∀ j : Fin m, 0 < R₂ j j) → K = Y₂ * R₂ →
        Y₂ = Y₁ ∧ R₂ = R := by
  let e : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
  let K' : Matrix (Fin (m + m)) (Fin m) ℝ := K.submatrix e.symm id
  have hK'_rank : K'.rank = m := by
    have hre : K'.mulVecLin =
        (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap ∘ₗ K.mulVecLin :=
      LinearMap.ext fun x ↦ funext fun r ↦ by simp [K', mulVec, dotProduct]
    rw [Matrix.rank, hre, LinearMap.range_comp, LinearEquiv.finrank_map_eq]; exact hK
  obtain ⟨Q₁, R, hQ₁, hR_tri, -, hK'_eq, hR_pos_imp⟩ :=
    exists_thin_qr_factorization (Nat.le_add_left m m) K'
  have hR_pos : ∀ j : Fin m, 0 < R j j := hR_pos_imp hK'_rank
  let Y₁ : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ := Q₁.submatrix e id
  have hK_eq : K = Y₁ * R := by
    ext r j; simpa [K', Y₁, Matrix.mul_apply] using congrFun (congrFun hK'_eq (e r)) j
  refine ⟨Y₁, R, isUnitaryCols_submatrix_equiv hQ₁ e, hR_tri, hR_pos, hK_eq,
    fun Y₂ R₂ hY₂ hR₂_tri hR₂_pos hK₂ ↦ ?_⟩
  let Q₂ : Matrix (Fin (m + m)) (Fin m) ℝ := Y₂.submatrix e.symm id
  have hK'_eq₂ : K' = Q₂ * R₂ := by
    ext r j; simpa [K', Q₂, Matrix.mul_apply] using congrFun (congrFun hK₂ (e.symm r)) j
  rcases thin_qr_unique (isUnitaryCols_submatrix_equiv hY₂ e.symm) hR₂_tri hR₂_pos hK'_eq₂ hQ₁
    hR_tri hR_pos hK'_eq with ⟨hQ_eq, hR_eq⟩
  exact ⟨by ext r j; simpa [Q₂, Y₁] using congrFun (congrFun hQ_eq (e r)) j, hR_eq⟩

private lemma conj_fromBlocks_diagonal_pow {m : Type*} [Fintype m] [DecidableEq m]
    {Q : Matrix (m ⊕ m) (m ⊕ m) ℝ} (hQ : Q ∈ orthogonalGroup (m ⊕ m) ℝ) (lam : m → ℝ) (r : ℕ) :
    (Q * fromBlocks (diagonal lam) 0 0 (diagonal lam) * Qᵀ) ^ r =
      Q * fromBlocks (diagonal fun i ↦ lam i ^ r) 0 0 (diagonal fun i ↦ lam i ^ r) * Qᵀ := by
  induction r with
  | zero => simp [diagonal_one, fromBlocks_one, mul_transpose_of_mem_orthogonal hQ]
  | succ r ih =>
    rw [pow_succ, ih]
    have hmid : Q * fromBlocks (diagonal fun i ↦ lam i ^ r) 0 0 (diagonal fun i ↦ lam i ^ r) * Qᵀ *
        (Q * fromBlocks (diagonal lam) 0 0 (diagonal lam) * Qᵀ) =
        Q * (fromBlocks (diagonal fun i ↦ lam i ^ r) 0 0 (diagonal fun i ↦ lam i ^ r) *
          (Qᵀ * Q) * fromBlocks (diagonal lam) 0 0 (diagonal lam)) * Qᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hmid, transpose_mul_of_mem_orthogonal hQ, Matrix.mul_one, fromBlocks_multiply]
    simp [diagonal_mul_diagonal, pow_succ]

/-- **Existence of a full-rank Krylov starting vector**: for symmetric skew-Hamiltonian `A` on
`Fin m ⊕ Fin m` of rank `2 * m` whose eigenvalues all have algebraic multiplicity `2`, some `v`
satisfies `(0 < m → A *ᵥ v ≠ 0)` and `(krylovCols A (A *ᵥ v) m).rank = m`. -/
theorem IsSymmSkewHamiltonian.exists_krylovCols_mulVec_rank_eq {m : ℕ}
    {A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ}
    (hA : IsSymmSkewHamiltonian A) (hrank : A.rank = 2 * m)
    (hmult : ∀ μ ∈ A.charpoly.roots, A.charpoly.roots.count μ = 2) :
    ∃ v : Fin m ⊕ Fin m → ℝ,
      (0 < m → A *ᵥ v ≠ 0) ∧ (krylovCols A (A *ᵥ v) m).rank = m := by
  rcases isSymmSkewHamiltonian_iff_exists_orthoSymplectic_evd.mp hA with ⟨Q, hQ, -, lam, hA_eq⟩
  have hQTQ : Qᵀ * Q = 1 := transpose_mul_of_mem_orthogonal hQ
  have hcnt := charpoly_roots_count_of_orthoSymplectic_evd hQ lam hA_eq
  have hlam_inj : Function.Injective lam := by
    intro i j hij
    have hi_mem : i ∈ Finset.univ.filter (fun k : Fin m ↦ lam k = lam i) := by simp
    have hj_mem : j ∈ Finset.univ.filter (fun k : Fin m ↦ lam k = lam i) := by simp [hij.symm]
    have hpos : 0 < (Finset.univ.filter fun k : Fin m ↦ lam k = lam i).card :=
      Finset.card_pos.mpr ⟨i, hi_mem⟩
    have hroot : lam i ∈ A.charpoly.roots := by rw [← Multiset.count_pos, hcnt (lam i)]; omega
    have hcard_one : (Finset.univ.filter fun k : Fin m ↦ lam k = lam i).card = 1 := by
      have hm2 := hmult (lam i) hroot; rw [hcnt (lam i)] at hm2; omega
    exact Finset.card_le_one.mp hcard_one.le i hi_mem j hj_mem
  have hA_det_ne : A.det ≠ 0 := by
    have hcard : A.rank = Fintype.card (Fin m ⊕ Fin m) := by
      rw [hrank, Fintype.card_sum, Fintype.card_fin, two_mul]
    exact ((isUnit_iff_isUnit_det A).mp
      (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr hcard))).ne_zero
  have hlam_ne : ∀ i : Fin m, lam i ≠ 0 := by
    have hdet_eq : A.det = Q.det * ((∏ i : Fin m, lam i) * (∏ i : Fin m, lam i)) * Qᵀ.det := by
      rw [hA_eq, det_mul, det_mul, det_fromBlocks_zero₂₁, det_diagonal]
    rw [hdet_eq] at hA_det_ne
    have hprod_ne : (∏ i : Fin m, lam i) ≠ 0 :=
      left_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul hA_det_ne))
    exact fun i ↦ (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  let u : Fin m ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ 1) 0
  let v : Fin m ⊕ Fin m → ℝ := Q *ᵥ u
  have hpow_v : ∀ r : ℕ, (A ^ r) *ᵥ v = Q *ᵥ Sum.elim (fun i ↦ lam i ^ r) 0 := fun r ↦ by
    rw [hA_eq, conj_fromBlocks_diagonal_pow hQ lam r, ← mulVec_mulVec, ← mulVec_mulVec]
    have hQTu : Qᵀ *ᵥ v = u := by rw [mulVec_mulVec, hQTQ, one_mulVec]
    rw [hQTu]; congr 1; ext (i | i) <;> simp [u, mulVec_diagonal]
  refine ⟨v, fun hm hAv ↦ ?_, ?_⟩
  · have h1 := hpow_v 1; rw [pow_one, hAv] at h1
    have h0 : Sum.elim (fun i ↦ lam i) (0 : Fin m → ℝ) = 0 := by
      simpa [mulVec_mulVec, hQTQ] using congrArg (Qᵀ *ᵥ ·) h1.symm
    exact hlam_ne ⟨0, hm⟩ (by simpa using congrFun h0 (Sum.inl ⟨0, hm⟩))
  · let P : Matrix (Fin m) (Fin m ⊕ Fin m) ℝ :=
      Matrix.of fun i c ↦ match c with
        | Sum.inl i' => if i = i' then 1 else 0
        | Sum.inr _ => 0
    have hproj : (P * Qᵀ) * krylovCols A (A *ᵥ v) m = diagonal lam * vandermonde lam := by
      ext i j
      have hcol : (Qᵀ * krylovCols A (A *ᵥ v) m) (Sum.inl i) j = lam i ^ (j.1 + 1) := by
        have hvec : (fun r ↦ krylovCols A (A *ᵥ v) m r j) = (A ^ (j.1 + 1)) *ᵥ v := by
          ext r; rw [krylovCols_apply, pow_succ, ← mulVec_mulVec]
        change (Qᵀ *ᵥ fun r ↦ krylovCols A (A *ᵥ v) m r j) (Sum.inl i) = _
        rw [hvec, hpow_v (j.1 + 1), mulVec_mulVec, hQTQ, one_mulVec]; rfl
      have hlhs : ((P * Qᵀ) * krylovCols A (A *ᵥ v) m) i j =
          (Qᵀ * krylovCols A (A *ᵥ v) m) (Sum.inl i) j := by
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_sum_type]; simp [P]
      rw [hlhs, hcol, pow_succ', diagonal_mul, vandermonde_apply]
    have hDV_det : IsUnit (diagonal lam * vandermonde lam).det := by
      rw [det_mul, det_diagonal, isUnit_iff_ne_zero]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlam_ne i)
        (det_vandermonde_ne_zero_iff.mpr hlam_inj)
    have hDV_rank : (diagonal lam * vandermonde lam).rank = m := by
      have hsurj := mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hDV_det)
      exact (mulVec_surjective_iff_rank_eq_card.mp hsurj).trans (Fintype.card_fin m)
    have hle1 : m ≤ (krylovCols A (A *ᵥ v) m).rank := by
      calc m = (diagonal lam * vandermonde lam).rank := hDV_rank.symm
        _ = ((P * Qᵀ) * krylovCols A (A *ᵥ v) m).rank := by rw [← hproj]
        _ ≤ (krylovCols A (A *ᵥ v) m).rank := rank_mul_le_right (P * Qᵀ) _
    have hle2 : (krylovCols A (A *ᵥ v) m).rank ≤ m := by
      simpa using (krylovCols A (A *ᵥ v) m).rank_le_card_width
    omega

private lemma isUpperHessenberg_mul_isUpperTriangular {m : ℕ}
    {M U : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsUpperHessenberg) (hU : U.IsUpperTriangular) :
    (M * U).IsUpperHessenberg := by
  rw [isUpperHessenberg_fin_iff]; intro i j hji; rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hjk : (j : ℕ) < (k : ℕ)
  · rw [hU hjk, mul_zero]
  · rw [(isUpperHessenberg_fin_iff.mp hM) i k (by omega), zero_mul]

/-- **`m`-step symplectic Lanczos tridiagonalization from a positive-diagonal Krylov QR**: given
`krylovCols A b m = Y₁ * R` (`Y₁.IsUnitaryCols`, `R.IsUpperTriangular`, `∀ j, 0 < R j j`),
`Y := symplecticPairCols Y₁` is ortho-symplectic, `T_m := Y₁ᵀ * A * Y₁` is symmetric tridiagonal,
and `A = Y * fromBlocks T_m 0 0 T_m * Yᵀ`. -/
theorem IsSymmSkewHamiltonian.lanczos_tridiag_of_thin_qr_krylovCols {m : ℕ}
    {A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ} (hA : IsSymmSkewHamiltonian A)
    {b : Fin m ⊕ Fin m → ℝ} {Y₁ : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hY₁ : Y₁.IsUnitaryCols) (hR_tri : R.IsUpperTriangular) (hR_pos : ∀ j : Fin m, 0 < R j j)
    (hQR : krylovCols A b m = Y₁ * R) :
    let Y := symplecticPairCols Y₁
    let T_m := Y₁ᵀ * A * Y₁
    Y ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ ∧
      Y * fromBlocks 0 (-1) 1 0 * Yᵀ = fromBlocks 0 (-1) 1 0 ∧
      (T_m.IsSymm ∧ T_m.IsTridiagonal) ∧ A = Y * fromBlocks T_m 0 0 T_m * Yᵀ := by
  dsimp only
  let K := krylovCols A b m
  let J₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := fromBlocks 0 (-1) 1 0
  have hSymm := (isSymmSkewHamiltonian_iff.mp hA).1
  have hR_det : IsUnit R.det := by
    rw [det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hR_pos j).ne'
  let _ : Invertible R := invertibleOfIsUnitDet R hR_det
  have hY₁_eq : Y₁ = K * R⁻¹ := by
    calc Y₁ = Y₁ * (R * R⁻¹) := by rw [mul_nonsing_inv R hR_det, Matrix.mul_one]
      _ = K * R⁻¹ := by rw [← Matrix.mul_assoc, ← hQR]
  have hY₁_orth : Y₁ᵀ * Y₁ = 1 := by
    simpa [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hY₁
  have hY₁_iso : Y₁ᵀ * J₀ * Y₁ = 0 := by
    rw [hY₁_eq, transpose_mul]
    calc (R⁻¹)ᵀ * Kᵀ * J₀ * (K * R⁻¹)
        = (R⁻¹)ᵀ * (Kᵀ * J₀ * K) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hA.transpose_krylovCols_mul_symplectic_mul b m]; simp
  have hY₁_biorth : Y₁ᵀ * A * J₀ * Y₁ = 0 := by
    rw [hY₁_eq, transpose_mul]
    calc (R⁻¹)ᵀ * Kᵀ * A * J₀ * (K * R⁻¹)
        = (R⁻¹)ᵀ * (Kᵀ * A * J₀ * K) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hA.transpose_krylovCols_mul_self_mul_symplectic_mul b m]; simp
  rcases symplecticPairCols_mem_orthogonalGroup_and_symplectic hY₁_orth hY₁_iso with
    ⟨hY_orth, hY_symp⟩
  let Y := symplecticPairCols Y₁
  let T_m := Y₁ᵀ * A * Y₁
  have hYTAY : Yᵀ * A * Y = fromBlocks T_m 0 0 T_m := by
    rw [hA.transpose_symplecticPairCols_mul_mul Y₁, hY₁_biorth, neg_zero]
  have hA_decomp : A = Y * fromBlocks T_m 0 0 T_m * Yᵀ := by
    rw [← hYTAY]
    calc A = (Y * Yᵀ) * A * (Y * Yᵀ) := by
          rw [mul_transpose_of_mem_orthogonal hY_orth, Matrix.one_mul, Matrix.mul_one]
      _ = Y * (Yᵀ * A * Y) * Yᵀ := by simp only [Matrix.mul_assoc]
  have hT_symm : T_m.IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hSymm.eq, ← Matrix.mul_assoc]
  have hM_hess : (Y₁ᵀ * A * K).IsUpperHessenberg := by
    rw [isUpperHessenberg_fin_iff]; intro i j hji
    let j' : Fin m := ⟨(j : ℕ) + 1, lt_trans hji i.isLt⟩
    have hAK : ∀ r, (A * K) r j = K r j' := fun r ↦ by
      have hmul : (A * K) r j = (A *ᵥ fun s ↦ K s j) r := by
        simp [Matrix.mul_apply, mulVec, dotProduct]
      rw [hmul]; change (A *ᵥ ((A ^ j.1) *ᵥ b)) r = ((A ^ (j.1 + 1)) *ᵥ b) r
      rw [mulVec_mulVec, ← pow_succ']
    have hentry : (Y₁ᵀ * A * K) i j = (Y₁ᵀ * K) i j' := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hAK r]
    have hYTK : Y₁ᵀ * K = R := by
      rw [show K = Y₁ * R from hQR, ← Matrix.mul_assoc, hY₁_orth, Matrix.one_mul]
    rw [hentry, hYTK]; exact hR_tri hji
  have hT_hess : T_m.IsUpperHessenberg := by
    have hT_eq : T_m = (Y₁ᵀ * A * K) * R⁻¹ := by
      calc T_m = Y₁ᵀ * A * (K * R⁻¹) := by rw [← hY₁_eq]
        _ = (Y₁ᵀ * A * K) * R⁻¹ := by simp only [Matrix.mul_assoc]
    rw [hT_eq]
    exact isUpperHessenberg_mul_isUpperTriangular hM_hess
      (blockTriangular_inv_of_blockTriangular hR_tri)
  have hT_herm : T_m.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact ⟨hY_orth, hY_symp,
    ⟨hT_symm, isTridiagonal_of_isHermitian_of_isUpperHessenberg hT_herm hT_hess⟩, hA_decomp⟩

/-- For any `b` with `(krylovCols A b m).rank = m`, the unique positive-diagonal thin QR
`krylovCols A b m = Y₁ * R` produces an ortho-symplectic `Y = symplecticPairCols Y₁` and symmetric
tridiagonal `T_m = Y₁ᵀ * A * Y₁` with `A = Y * fromBlocks T_m 0 0 T_m * Yᵀ`. -/
theorem IsSymmSkewHamiltonian.existsUnique_lanczos_qr_of_krylovCols_rank_eq {m : ℕ}
    {A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ} (hA : IsSymmSkewHamiltonian A)
    {b : Fin m ⊕ Fin m → ℝ} (hb : (krylovCols A b m).rank = m) :
    ∃ Y₁ : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ, ∃ R : Matrix (Fin m) (Fin m) ℝ,
      Y₁.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin m, 0 < R j j) ∧
      krylovCols A b m = Y₁ * R ∧
      (∀ Y₂ R₂, Y₂.IsUnitaryCols → R₂.IsUpperTriangular → (∀ j, 0 < R₂ j j) →
        krylovCols A b m = Y₂ * R₂ → Y₂ = Y₁ ∧ R₂ = R) ∧
      symplecticPairCols Y₁ ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ ∧
      symplecticPairCols Y₁ * fromBlocks 0 (-1) 1 0 * (symplecticPairCols Y₁)ᵀ =
        fromBlocks 0 (-1) 1 0 ∧
      ((Y₁ᵀ * A * Y₁).IsSymm ∧ (Y₁ᵀ * A * Y₁).IsTridiagonal) ∧
      A = symplecticPairCols Y₁ * fromBlocks (Y₁ᵀ * A * Y₁) 0 0 (Y₁ᵀ * A * Y₁) *
        (symplecticPairCols Y₁)ᵀ := by
  obtain ⟨Y₁, R, hY₁, hR_tri, hR_pos, hQR, huniq⟩ := existsUnique_thin_qr_sum_fin hb
  rcases hA.lanczos_tridiag_of_thin_qr_krylovCols hY₁ hR_tri hR_pos hQR with
    ⟨hY_orth, hY_symp, hT_tri, hA_eq⟩
  exact ⟨Y₁, R, hY₁, hR_tri, hR_pos, hQR, huniq, hY_orth, hY_symp, hT_tri, hA_eq⟩

/-- **`m`-step symplectic Lanczos tridiagonalization**: for every symmetric skew-Hamiltonian matrix
`A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ` of full rank `2 * m` whose eigenvalues all have
algebraic multiplicity `2`, `m` steps of Krylov QR orthogonalization from `b = A *ᵥ v` build an
ortho-symplectic `Y = symplecticPairCols Y₁` and symmetric tridiagonal `T_m = Y₁ᵀ * A * Y₁` with
`A = Y * fromBlocks T_m 0 0 T_m * Yᵀ`. -/
theorem exists_orthoSymplectic_lanczos_tridiag {m : ℕ}
    {A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ}
    (hA : IsSymmSkewHamiltonian A) (hrank : A.rank = 2 * m)
    (hmult : ∀ μ ∈ A.charpoly.roots, A.charpoly.roots.count μ = 2) :
    ∃ (v : Fin m ⊕ Fin m → ℝ) (Y₁ : Matrix (Fin m ⊕ Fin m) (Fin m) ℝ)
      (R : Matrix (Fin m) (Fin m) ℝ),
      (0 < m → A *ᵥ v ≠ 0) ∧ (krylovCols A (A *ᵥ v) m).rank = m ∧
      Y₁.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin m, 0 < R j j) ∧
      krylovCols A (A *ᵥ v) m = Y₁ * R ∧
      symplecticPairCols Y₁ ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ ∧
      symplecticPairCols Y₁ * fromBlocks 0 (-1) 1 0 * (symplecticPairCols Y₁)ᵀ =
        fromBlocks 0 (-1) 1 0 ∧
      ((Y₁ᵀ * A * Y₁).IsSymm ∧ (Y₁ᵀ * A * Y₁).IsTridiagonal) ∧
      A = symplecticPairCols Y₁ * fromBlocks (Y₁ᵀ * A * Y₁) 0 0 (Y₁ᵀ * A * Y₁) *
        (symplecticPairCols Y₁)ᵀ := by
  obtain ⟨v, hv_ne, hv_rank⟩ := hA.exists_krylovCols_mulVec_rank_eq hrank hmult
  obtain ⟨Y₁, R, hY₁, hR_tri, hR_pos, hQR, -, hY_orth, hY_symp, hT, hA_eq⟩ :=
    hA.existsUnique_lanczos_qr_of_krylovCols_rank_eq hv_rank
  exact ⟨v, Y₁, R, hv_ne, hv_rank, hY₁, hR_tri, hR_pos, hQR, hY_orth, hY_symp, hT, hA_eq⟩

/-- **Ortho-symplectic eigenvector recovery**: diagonalizing `T_m = Z * diagonal d * Zᵀ` with
`Z ∈ orthogonalGroup m ℝ` produces `R := Y * fromBlocks Z 0 0 Z` ortho-symplectically diagonalizing
`A`. -/
theorem orthoSymplectic_evd_of_tridiag_evd {m : Type*} [Fintype m] [DecidableEq m]
    {A Y : Matrix (m ⊕ m) (m ⊕ m) ℝ} {T_m Z : Matrix m m ℝ} {d : m → ℝ}
    (hY_orth : Y ∈ orthogonalGroup (m ⊕ m) ℝ)
    (hY_symp : Y * fromBlocks 0 (-1) 1 0 * Yᵀ = fromBlocks 0 (-1) 1 0)
    (hA : A = Y * fromBlocks T_m 0 0 T_m * Yᵀ)
    (hZ : Z ∈ orthogonalGroup m ℝ) (hT : T_m = Z * diagonal d * Zᵀ) :
    let R := Y * fromBlocks Z 0 0 Z
    R ∈ orthogonalGroup (m ⊕ m) ℝ ∧
      R * fromBlocks 0 (-1) 1 0 * Rᵀ = fromBlocks 0 (-1) 1 0 ∧
      A = R * fromBlocks (diagonal d) 0 0 (diagonal d) * Rᵀ := by
  dsimp only
  have hZ_blk_orth : fromBlocks Z 0 0 Z ∈ orthogonalGroup (m ⊕ m) ℝ := by
    rw [mem_orthogonalGroup_iff', fromBlocks_transpose, fromBlocks_multiply]
    simp [transpose_mul_of_mem_orthogonal hZ]
  have hZ_blk_symp : fromBlocks Z 0 0 Z * fromBlocks 0 (-1) 1 0 * (fromBlocks Z 0 0 Z)ᵀ =
      fromBlocks 0 (-1) 1 0 := by
    rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp [mul_transpose_of_mem_orthogonal hZ]
  refine ⟨Submonoid.mul_mem _ hY_orth hZ_blk_orth, ?_, ?_⟩
  · calc Y * fromBlocks Z 0 0 Z * fromBlocks 0 (-1) 1 0 * (Y * fromBlocks Z 0 0 Z)ᵀ
        = Y * (fromBlocks Z 0 0 Z * fromBlocks 0 (-1) 1 0 * (fromBlocks Z 0 0 Z)ᵀ) * Yᵀ := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = fromBlocks 0 (-1) 1 0 := by rw [hZ_blk_symp, hY_symp]
  · have hblk_mul : fromBlocks Z 0 0 Z * fromBlocks (diagonal d) 0 0 (diagonal d) *
        (fromBlocks Z 0 0 Z)ᵀ = fromBlocks (Z * diagonal d * Zᵀ) 0 0 (Z * diagonal d * Zᵀ) := by
      rw [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]; simp [Matrix.mul_assoc]
    calc A = Y * fromBlocks (Z * diagonal d * Zᵀ) 0 0 (Z * diagonal d * Zᵀ) * Yᵀ := by rw [hA, hT]
      _ = (Y * fromBlocks Z 0 0 Z) * fromBlocks (diagonal d) 0 0 (diagonal d) *
            (Y * fromBlocks Z 0 0 Z)ᵀ := by
          rw [← hblk_mul]; simp only [transpose_mul, Matrix.mul_assoc]

/-- Every symmetric block reduction `A = Y * fromBlocks T_m 0 0 T_m * Yᵀ` with ortho-symplectic `Y`
admits an ortho-symplectic eigenvalue decomposition `R = Y * fromBlocks Z 0 0 Z`. -/
theorem exists_orthoSymplectic_evd_of_block_tridiag {m : Type*} [Fintype m] [DecidableEq m]
    {A Y : Matrix (m ⊕ m) (m ⊕ m) ℝ} {T_m : Matrix m m ℝ}
    (hY_orth : Y ∈ orthogonalGroup (m ⊕ m) ℝ)
    (hY_symp : Y * fromBlocks 0 (-1) 1 0 * Yᵀ = fromBlocks 0 (-1) 1 0)
    (hT_symm : T_m.IsSymm) (hA : A = Y * fromBlocks T_m 0 0 T_m * Yᵀ) :
    ∃ Z ∈ orthogonalGroup m ℝ, ∃ d : m → ℝ,
      T_m = Z * diagonal d * Zᵀ ∧
      (Y * fromBlocks Z 0 0 Z) ∈ orthogonalGroup (m ⊕ m) ℝ ∧
      (Y * fromBlocks Z 0 0 Z) * fromBlocks 0 (-1) 1 0 * (Y * fromBlocks Z 0 0 Z)ᵀ =
        fromBlocks 0 (-1) 1 0 ∧
      A = (Y * fromBlocks Z 0 0 Z) * fromBlocks (diagonal d) 0 0 (diagonal d) *
        (Y * fromBlocks Z 0 0 Z)ᵀ := by
  have hT_herm : T_m.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  let Z : Matrix m m ℝ := hT_herm.eigenvectorUnitary
  have hZ_orth : Z ∈ orthogonalGroup m ℝ := hT_herm.eigenvectorUnitary.prop
  let d : m → ℝ := hT_herm.eigenvalues
  have hT_evd : T_m = Z * diagonal d * Zᵀ := by
    have hs := hT_herm.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at hs
  rcases orthoSymplectic_evd_of_tridiag_evd hY_orth hY_symp hA hZ_orth hT_evd with
    ⟨hR_orth, hR_symp, hA_evd⟩
  exact ⟨Z, hZ_orth, d, hT_evd, hR_orth, hR_symp, hA_evd⟩
end LanczosTridiagonalization

/-! ### 5. Concrete Coupled `4 × 4` (`m = 2`) Non-Vacuity Witness -/

section WitnessFinTwo

/-- Concrete coupled `4 × 4` (`m = 2`) non-vacuity witness with `A.toBlocks₂₁ ≠ 0`, rank `4`, and
distinct nonzero eigenvalues `1` and `2` each of algebraic multiplicity `2`. -/
theorem exists_symmSkewHamiltonian_lanczos_witness_fin_two :
    ∃ A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
      IsSymmSkewHamiltonian A ∧ A.toBlocks₂₁ ≠ 0 ∧ A.rank = 2 * 2 ∧
      (1 : ℝ) ∈ A.charpoly.roots ∧ (2 : ℝ) ∈ A.charpoly.roots ∧
      (∀ μ ∈ A.charpoly.roots, A.charpoly.roots.count μ = 2) := by
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (3 / 5 : ℝ) else 0
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else (4 / 5 : ℝ)
  let Q₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks E (-F) F E
  have hQ₀_orth : Q₀ ∈ orthogonalGroup (Fin 2 ⊕ Fin 2) ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp [Q₀, E, F, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> norm_num
  have hQ₀_symp : Q₀ * fromBlocks 0 (-1) 1 0 * Q₀ᵀ = fromBlocks 0 (-1) 1 0 :=
    (mul_symplectic_mul_transpose_eq_iff_blocks_of_mem_orthogonalGroup hQ₀_orth).mpr
      ⟨rfl, by simp [Q₀]⟩
  let lam₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Q₀ * fromBlocks (diagonal lam₂) 0 0 (diagonal lam₂) * Q₀ᵀ
  have hA_ssh : IsSymmSkewHamiltonian A :=
    isSymmSkewHamiltonian_iff_exists_orthoSymplectic_evd.mpr ⟨Q₀, hQ₀_orth, hQ₀_symp, lam₂, rfl⟩
  have hΩ_ne : A.toBlocks₂₁ ≠ 0 := by
    intro h0
    have h01 : A (Sum.inr 0) (Sum.inl 1) = 0 := congrFun (congrFun h0 0) 1
    have hval : A (Sum.inr 0) (Sum.inl 1) = 12 / 25 := by
      simp [A, Q₀, E, F, lam₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        diagonal_apply]
      norm_num
    linarith
  have hchar : A.charpoly = ((X - C (1 : ℝ)) * (X - C (2 : ℝ))) ^ 2 := by
    rw [charpoly_eq_sq_of_orthoSymplectic_evd hQ₀_orth lam₂ rfl, Fin.prod_univ_two]; simp [lam₂]
  have hroots : A.charpoly.roots = {1, 2, 1, 2} := by
    have h12 : (X - C (1 : ℝ)) * (X - C (2 : ℝ)) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero 2)
    rw [hchar, sq, roots_mul (mul_ne_zero h12 h12), roots_mul h12, roots_X_sub_C, roots_X_sub_C]
    rfl
  have hrank : A.rank = 2 * 2 := by
    have hQdet : IsUnit Q₀.det := (isUnit_iff_isUnit_det Q₀).mp
      ⟨⟨Q₀, Q₀ᵀ, mul_transpose_of_mem_orthogonal hQ₀_orth,
        transpose_mul_of_mem_orthogonal hQ₀_orth⟩, rfl⟩
    have hdet : IsUnit A.det := by
      rw [isUnit_iff_ne_zero,
        show A = Q₀ * fromBlocks (diagonal lam₂) 0 0 (diagonal lam₂) * Q₀ᵀ from rfl,
        det_mul, det_mul, det_transpose, det_fromBlocks_zero₂₁, det_diagonal, Fin.prod_univ_two]
      refine mul_ne_zero (mul_ne_zero hQdet.ne_zero ?_) hQdet.ne_zero; simp [lam₂]
    have hsurj := mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det A).mpr hdet)
    simpa [Fintype.card_sum, Fintype.card_fin] using mulVec_surjective_iff_rank_eq_card.mp hsurj
  refine ⟨A, hA_ssh, hΩ_ne, hrank, by rw [hroots]; simp, by rw [hroots]; simp, fun μ hμ ↦ ?_⟩
  rw [hroots] at hμ ⊢
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hμ
  rcases hμ with rfl | rfl | rfl | rfl <;> norm_num
end WitnessFinTwo

end Papers.arxiv_2410_12421
