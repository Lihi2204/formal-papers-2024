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

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.LinearAlgebra.SymplecticGroup

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Realify

/-!
# Symmetric Skew-Hamiltonian Matrices and Ortho-Symplectic Eigenvalue Decomposition

Spectral and block-structural theory of real `2m × 2m` symmetric skew-Hamiltonian matrices
`A = [H, -Ω; Ω, H]` (`H` symmetric, `Ω` skew-symmetric): characterization via block decomposition
and commutation with `Matrix.J m ℝ = fromBlocks 0 (-1) 1 0`, bridge between ortho-symplecticity
and `Matrix.orthogonalGroup (m ⊕ m) ℝ` intersected with `Matrix.symplecticGroup m ℝ`, symplectic
eigenvector pairing, ortho-symplectic eigenvalue decomposition, squared characteristic polynomial,
and even algebraic multiplicity `≥ 2`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_12421.IsSymmSkewHamiltonian`,
  `Papers.arxiv_2410_12421.isSymmSkewHamiltonian_iff`,
  `Papers.arxiv_2410_12421.isSymmSkewHamiltonian_iff_mul_J`,
  `Papers.arxiv_2410_12421.isSymmSkewHamiltonian_iff_commute_J`,
  `Papers.arxiv_2410_12421.isSymmSkewHamiltonian_fromBlocks`,
  `Papers.arxiv_2410_12421.isSymmSkewHamiltonian_iff_exists_blocks`,
  `Papers.arxiv_2410_12421.IsSymmSkewHamiltonian.conj_symplectic`,
  `Papers.arxiv_2410_12421.IsSymmSkewHamiltonian.conj_J`: symmetric skew-Hamiltonian structure,
  bridges to `Matrix.J m ℝ`, `2 × 2` block characterization, and symplectic congruence invariance.
* `Papers.arxiv_2410_12421.fromBlocks_skew_mulVec_sumElim_eq_smul_iff`,
  `Papers.arxiv_2410_12421.IsSymmSkewHamiltonian.mulVec_sumElim_eq_smul_iff`,
  `Papers.arxiv_2410_12421.mem_orthogonalGroup_and_conj_symplectic_iff_mem_symplecticGroup`,
  `Papers.arxiv_2410_12421.mem_orthogonalGroup_and_mem_symplecticGroup_iff_commute_J`,
  `Papers.arxiv_2410_12421.mul_symplectic_mul_transpose_eq_iff_blocks_of_mem_orthogonalGroup`,
  `Papers.arxiv_2410_12421.mem_symplecticGroup_iff_blocks_of_mem_orthogonalGroup`: eigenvector
  pairing and bridges to `Matrix.symplecticGroup m ℝ` and `[E, -F; F, E]` block structure.
* `Papers.arxiv_2410_12421.isSymmSkewHamiltonian_iff_exists_orthoSymplectic_evd`,
  `Papers.arxiv_2410_12421.isSymmSkewHamiltonian_iff_exists_mem_symplecticGroup_evd`,
  `Papers.arxiv_2410_12421.charpoly_eq_sq_of_orthoSymplectic_evd`,
  `Papers.arxiv_2410_12421.charpoly_roots_count_of_orthoSymplectic_evd`,
  `Papers.arxiv_2410_12421.IsSymmSkewHamiltonian.exists_charpoly_eq_sq`,
  `Papers.arxiv_2410_12421.IsSymmSkewHamiltonian.even_roots_count_and_two_le`: ortho-symplectic
  eigenvalue decomposition, squared characteristic polynomial, and even root multiplicity `≥ 2`.

## Source correspondence

- `ELA9957.tex`, Section `\label{app:sym_skew_hamiltonian}`
  (`arXiv:2410.12421v1`):
  - `\label{eq:even_multiplicity}`: `fromBlocks_skew_mulVec_sumElim_eq_smul_iff`,
    `IsSymmSkewHamiltonian.mulVec_sumElim_eq_smul_iff`, `charpoly_eq_sq_of_orthoSymplectic_evd`,
    `charpoly_roots_count_of_orthoSymplectic_evd`, `IsSymmSkewHamiltonian.exists_charpoly_eq_sq`,
    `IsSymmSkewHamiltonian.even_roots_count_and_two_le`.
  - `\label{lem:symplectic_vectors}`: `IsSymmSkewHamiltonian`, `isSymmSkewHamiltonian_def`,
    `isSymmSkewHamiltonian_iff`, `isSymmSkewHamiltonian_iff_mul_J`,
    `isSymmSkewHamiltonian_iff_commute_J`, `isSymmSkewHamiltonian_fromBlocks`,
    `isSymmSkewHamiltonian_iff_exists_blocks`, `IsSymmSkewHamiltonian.conj_symplectic`,
    `IsSymmSkewHamiltonian.conj_J`,
    `mem_orthogonalGroup_and_conj_symplectic_iff_mem_symplecticGroup`,
    `mem_orthogonalGroup_and_mem_symplecticGroup_iff_commute_J`,
    `mul_symplectic_mul_transpose_eq_iff_blocks_of_mem_orthogonalGroup`,
    `mem_symplecticGroup_iff_blocks_of_mem_orthogonalGroup`,
    `isSymmSkewHamiltonian_iff_exists_orthoSymplectic_evd`,
    `isSymmSkewHamiltonian_iff_exists_mem_symplecticGroup_evd`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_12421

open Matrix Polynomial
open scoped Matrix

/-! ### 1. Symplectic Eigenvector Pairing for Block Skew-Hamiltonian Matrices -/

section EigenvectorPairing
variable {m : Type*} [Fintype m]

/-- Eigenvector pairing equivalence for skew-Hamiltonian block matrices `fromBlocks H (-Ω) Ω H`:
`Sum.elim v₁ v₂` is an eigenvector for `μ` if and only if `Sum.elim (-v₂) v₁` is an eigenvector
for `μ`. -/
theorem fromBlocks_skew_mulVec_sumElim_eq_smul_iff (H Ω : Matrix m m ℝ) (μ : ℝ) (v₁ v₂ : m → ℝ) :
    fromBlocks H (-Ω) Ω H *ᵥ Sum.elim v₁ v₂ = μ • Sum.elim v₁ v₂ ↔
      fromBlocks H (-Ω) Ω H *ᵥ Sum.elim (-v₂) v₁ = μ • Sum.elim (-v₂) v₁ := by
  have hsmul₁ : μ • Sum.elim v₁ v₂ = Sum.elim (μ • v₁) (μ • v₂) := by ext (i | i) <;> rfl
  have hsmul₂ : μ • Sum.elim (-v₂) v₁ = Sum.elim (-(μ • v₂)) (μ • v₁) := by ext (i | i) <;> simp
  rw [fromBlocks_mulVec, fromBlocks_mulVec, hsmul₁, hsmul₂, Sum.elim_eq_iff, Sum.elim_eq_iff]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec, mulVec_neg]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨?_, ?_⟩⟩
  · ext i; have hi := congrFun h2 i; simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
  · ext i; have hi := congrFun h1 i; simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
  · ext i; have hi := congrFun h2 i; simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
  · ext i; have hi := congrFun h1 i; simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith

end EigenvectorPairing

/-! ### 2. Symmetric Skew-Hamiltonian Structure and Symplectic Group Bridges -/

section SymmSkewHamiltonian
variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma mul_transpose_of_mem_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) : Q * Qᵀ = 1 := by
  rwa [mem_orthogonalGroup_iff] at hQ

private lemma transpose_mul_of_mem_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) : Qᵀ * Q = 1 := by
  rwa [mem_orthogonalGroup_iff'] at hQ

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

/-- A real `(m ⊕ m) × (m ⊕ m)` matrix `A` is *symmetric skew-Hamiltonian* if `A` is symmetric and
commutes with `fromBlocks 0 (-1) 1 0`. -/
def IsSymmSkewHamiltonian (A : Matrix (m ⊕ m) (m ⊕ m) ℝ) : Prop :=
  A.IsSymm ∧ A * fromBlocks 0 (-1) 1 0 = fromBlocks 0 (-1) 1 0 * A

/-- Definitional expansion of `IsSymmSkewHamiltonian`. -/
theorem isSymmSkewHamiltonian_def (A : Matrix (m ⊕ m) (m ⊕ m) ℝ) :
    IsSymmSkewHamiltonian A ↔
      A.IsSymm ∧ A * fromBlocks 0 (-1) 1 0 = fromBlocks 0 (-1) 1 0 * A := Iff.rfl

/-- Characterization of `IsSymmSkewHamiltonian` via symmetry and commutation with
`fromBlocks 0 (-1) 1 0`. -/
@[simp, grind =]
theorem isSymmSkewHamiltonian_iff {A : Matrix (m ⊕ m) (m ⊕ m) ℝ} :
    IsSymmSkewHamiltonian A ↔
      A.IsSymm ∧ A * fromBlocks 0 (-1) 1 0 = fromBlocks 0 (-1) 1 0 * A := Iff.rfl

/-- Characterization of `IsSymmSkewHamiltonian` in terms of `Matrix.J m ℝ`. -/
theorem isSymmSkewHamiltonian_iff_mul_J {A : Matrix (m ⊕ m) (m ⊕ m) ℝ} :
    IsSymmSkewHamiltonian A ↔ A.IsSymm ∧ A * J m ℝ = J m ℝ * A := Iff.rfl

/-- Characterization of `IsSymmSkewHamiltonian` via `Commute A (Matrix.J m ℝ)`. -/
theorem isSymmSkewHamiltonian_iff_commute_J {A : Matrix (m ⊕ m) (m ⊕ m) ℝ} :
    IsSymmSkewHamiltonian A ↔ A.IsSymm ∧ Commute A (J m ℝ) := Iff.rfl

/-- For symmetric `H` and skew-symmetric `Ω`, `fromBlocks H (-Ω) Ω H` is symmetric
skew-Hamiltonian. -/
theorem isSymmSkewHamiltonian_fromBlocks {H Ω : Matrix m m ℝ}
    (hH : H.IsSymm) (hΩ : Ωᵀ = -Ω) :
    IsSymmSkewHamiltonian (fromBlocks H (-Ω) Ω H) :=
  ⟨by rw [IsSymm, fromBlocks_transpose, hH.eq, transpose_neg, hΩ, neg_neg],
   by simp [fromBlocks_multiply]⟩

/-- Block characterization of symmetric skew-Hamiltonian matrices as `fromBlocks H (-Ω) Ω H` with
`H` symmetric and `Ω` skew-symmetric. -/
theorem isSymmSkewHamiltonian_iff_exists_blocks {A : Matrix (m ⊕ m) (m ⊕ m) ℝ} :
    IsSymmSkewHamiltonian A ↔
      ∃ H Ω : Matrix m m ℝ, H.IsSymm ∧ Ωᵀ = -Ω ∧ A = fromBlocks H (-Ω) Ω H := by
  refine ⟨fun ⟨hSymm, hComm⟩ ↦ ?_,
    fun ⟨H, Ω, hH, hΩ, hA⟩ ↦ hA ▸ isSymmSkewHamiltonian_fromBlocks hH hΩ⟩
  have hblk : A = fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ :=
    A.fromBlocks_toBlocks.symm
  have hmul : fromBlocks A.toBlocks₁₂ (-A.toBlocks₁₁) A.toBlocks₂₂ (-A.toBlocks₂₁) =
      fromBlocks (-A.toBlocks₂₁) (-A.toBlocks₂₂) A.toBlocks₁₁ A.toBlocks₁₂ := by
    simpa [fromBlocks_multiply] using (congrArg (· * fromBlocks 0 (-1) 1 0) hblk).symm.trans
      (hComm.trans (congrArg (fromBlocks 0 (-1) 1 0 * ·) hblk))
  rcases fromBlocks_inj.mp hmul with ⟨h12, -, h22_eq, -⟩
  have htr : fromBlocks A.toBlocks₁₁ᵀ A.toBlocks₂₁ᵀ A.toBlocks₁₂ᵀ A.toBlocks₂₂ᵀ =
      fromBlocks A.toBlocks₁₁ A.toBlocks₁₂ A.toBlocks₂₁ A.toBlocks₂₂ := by
    simpa [fromBlocks_transpose] using (congrArg transpose hblk).symm.trans (hSymm.eq.trans hblk)
  rcases fromBlocks_inj.mp htr with ⟨hH, hΩ, -, -⟩
  refine ⟨A.toBlocks₁₁, A.toBlocks₂₁, hH, hΩ.trans h12, ?_⟩
  conv_lhs => rw [hblk]
  rw [h12, h22_eq]

/-- Symplectic congruence invariance `Jᵀ * A * J = A` for symmetric skew-Hamiltonian `A`. -/
theorem IsSymmSkewHamiltonian.conj_symplectic {A : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hA : IsSymmSkewHamiltonian A) :
    (fromBlocks 0 (-1) 1 0 : Matrix (m ⊕ m) (m ⊕ m) ℝ)ᵀ * A * fromBlocks 0 (-1) 1 0 = A := by
  let J₀ : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks 0 (-1) 1 0
  calc J₀ᵀ * A * J₀ = (J₀ᵀ * J₀) * A := by rw [Matrix.mul_assoc, hA.2, Matrix.mul_assoc]
    _ = A := by rw [symplectic_transpose_mul_self, Matrix.one_mul]

/-- Symplectic congruence invariance `(Matrix.J m ℝ)ᵀ * A * Matrix.J m ℝ = A` for symmetric
skew-Hamiltonian `A`. -/
theorem IsSymmSkewHamiltonian.conj_J {A : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hA : IsSymmSkewHamiltonian A) : (J m ℝ)ᵀ * A * J m ℝ = A := hA.conj_symplectic

/-- Eigenvector pairing equivalence for any symmetric skew-Hamiltonian matrix `A`. -/
theorem IsSymmSkewHamiltonian.mulVec_sumElim_eq_smul_iff {A : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hA : IsSymmSkewHamiltonian A) (μ : ℝ) (v₁ v₂ : m → ℝ) :
    A *ᵥ Sum.elim v₁ v₂ = μ • Sum.elim v₁ v₂ ↔
      A *ᵥ Sum.elim (-v₂) v₁ = μ • Sum.elim (-v₂) v₁ := by
  rcases isSymmSkewHamiltonian_iff_exists_blocks.mp hA with ⟨H, Ω, -, -, rfl⟩
  exact fromBlocks_skew_mulVec_sumElim_eq_smul_iff H Ω μ v₁ v₂

/-- Ortho-symplecticity via `Matrix.symplecticGroup m ℝ` is equivalent to orthogonality together
with `Commute (Matrix.J m ℝ) Q`. -/
theorem mem_orthogonalGroup_and_mem_symplecticGroup_iff_commute_J
    {Q : Matrix (m ⊕ m) (m ⊕ m) ℝ} :
    Q ∈ orthogonalGroup (m ⊕ m) ℝ ∧ Q ∈ symplecticGroup m ℝ ↔
      Q ∈ orthogonalGroup (m ⊕ m) ℝ ∧ Commute (J m ℝ) Q :=
  ⟨fun ⟨hO, hS⟩ ↦ ⟨hO, SymplecticGroup.commute_J_of_mem_orthogonalGroup hS hO⟩,
   fun ⟨hO, hC⟩ ↦ ⟨hO, (SymplecticGroup.mem_iff_mem_orthogonalGroup_of_commute hC).mpr hO⟩⟩

/-- Bridge between explicit ortho-symplectic congruence `Q * fromBlocks 0 (-1) 1 0 * Qᵀ =
fromBlocks 0 (-1) 1 0` and membership in `Matrix.symplecticGroup m ℝ`. -/
theorem mem_orthogonalGroup_and_conj_symplectic_iff_mem_symplecticGroup
    {Q : Matrix (m ⊕ m) (m ⊕ m) ℝ} :
    Q ∈ orthogonalGroup (m ⊕ m) ℝ ∧
        Q * fromBlocks 0 (-1) 1 0 * Qᵀ = fromBlocks 0 (-1) 1 0 ↔
      Q ∈ orthogonalGroup (m ⊕ m) ℝ ∧ Q ∈ symplecticGroup m ℝ := by
  rw [mem_orthogonalGroup_and_mem_symplecticGroup_iff_commute_J]
  refine and_congr_right fun hQ ↦ ⟨fun hconj ↦ ?_, fun hcomm ↦ ?_⟩
  · have hconj' : Q * J m ℝ * Qᵀ = J m ℝ := hconj
    calc J m ℝ * Q = (Q * J m ℝ * Qᵀ) * Q := by rw [hconj']
      _ = Q * J m ℝ := by
          rw [Matrix.mul_assoc, transpose_mul_of_mem_orthogonal hQ, Matrix.mul_one]
  · change Q * J m ℝ * Qᵀ = J m ℝ
    rw [← hcomm.eq, Matrix.mul_assoc, mul_transpose_of_mem_orthogonal hQ, Matrix.mul_one]

/-- For `Q ∈ orthogonalGroup (m ⊕ m) ℝ`, `Q * J * Qᵀ = J` if and only if
`Q.toBlocks₁₁ = Q.toBlocks₂₂` and `Q.toBlocks₂₁ = -Q.toBlocks₁₂`. -/
theorem mul_symplectic_mul_transpose_eq_iff_blocks_of_mem_orthogonalGroup
    {Q : Matrix (m ⊕ m) (m ⊕ m) ℝ} (hQ : Q ∈ orthogonalGroup (m ⊕ m) ℝ) :
    Q * fromBlocks 0 (-1) 1 0 * Qᵀ = fromBlocks 0 (-1) 1 0 ↔
      Q.toBlocks₁₁ = Q.toBlocks₂₂ ∧ Q.toBlocks₂₁ = -Q.toBlocks₁₂ := by
  let J₀ : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks 0 (-1) 1 0
  have hcomm : Q * J₀ * Qᵀ = J₀ ↔ Q * J₀ = J₀ * Q := by
    refine ⟨fun h ↦ ?_, fun h ↦ by
      rw [h, Matrix.mul_assoc, mul_transpose_of_mem_orthogonal hQ, Matrix.mul_one]⟩
    calc Q * J₀ = (Q * J₀ * Qᵀ) * Q := by
          rw [Matrix.mul_assoc _ Qᵀ Q, transpose_mul_of_mem_orthogonal hQ, Matrix.mul_one]
      _ = J₀ * Q := by rw [h]
  change Q * J₀ * Qᵀ = J₀ ↔ _; rw [hcomm]; conv_lhs => rw [Q.fromBlocks_toBlocks.symm]
  simp only [J₀, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, add_zero,
    zero_add, Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, fromBlocks_inj]
  exact ⟨fun ⟨h1, h2, _, _⟩ ↦ ⟨neg_inj.mp h2, neg_eq_iff_eq_neg.mp h1.symm⟩,
    fun ⟨h11, h21⟩ ↦ ⟨by rw [h21, neg_neg], by rw [h11], h11.symm, by rw [h21, neg_neg]⟩⟩

/-- For `Q ∈ orthogonalGroup (m ⊕ m) ℝ`, `Q ∈ symplecticGroup m ℝ` if and only if
`Q.toBlocks₁₁ = Q.toBlocks₂₂` and `Q.toBlocks₂₁ = -Q.toBlocks₁₂`. -/
theorem mem_symplecticGroup_iff_blocks_of_mem_orthogonalGroup
    {Q : Matrix (m ⊕ m) (m ⊕ m) ℝ} (hQ : Q ∈ orthogonalGroup (m ⊕ m) ℝ) :
    Q ∈ symplecticGroup m ℝ ↔ Q.toBlocks₁₁ = Q.toBlocks₂₂ ∧ Q.toBlocks₂₁ = -Q.toBlocks₁₂ := by
  rw [SymplecticGroup.mem_iff]
  exact mul_symplectic_mul_transpose_eq_iff_blocks_of_mem_orthogonalGroup hQ

/-! ### 3. Ortho-Symplectic Eigenvalue Decomposition and Even Root Multiplicities -/

/-- **Ortho-symplectic eigenvalue decomposition**: `A` is symmetric skew-Hamiltonian if and only
if `A = Q * fromBlocks (diagonal lam) 0 0 (diagonal lam) * Qᵀ` for some ortho-symplectic `Q` and
`lam : m → ℝ`. -/
theorem isSymmSkewHamiltonian_iff_exists_orthoSymplectic_evd {A : Matrix (m ⊕ m) (m ⊕ m) ℝ} :
    IsSymmSkewHamiltonian A ↔
      ∃ Q ∈ orthogonalGroup (m ⊕ m) ℝ,
        Q * fromBlocks 0 (-1) 1 0 * Qᵀ = fromBlocks 0 (-1) 1 0 ∧
        ∃ lam : m → ℝ, A = Q * fromBlocks (diagonal lam) 0 0 (diagonal lam) * Qᵀ := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · rcases isSymmSkewHamiltonian_iff_exists_blocks.mp hA with ⟨H, Ω, hH, hΩ, rfl⟩
    let C : Matrix m m ℂ := H.map Complex.ofReal + Complex.I • Ω.map Complex.ofReal
    have hC_herm : C.IsHermitian := by
      ext i j
      have hHij : H j i = H i j := by simpa [transpose_apply] using congrFun (congrFun hH.eq i) j
      have hΩij : Ω j i = -Ω i j := by simpa [transpose_apply] using congrFun (congrFun hΩ i) j
      simp [C, conjTranspose_apply, hHij, hΩij]
    have hC_realify : C.realify = fromBlocks H (-Ω) Ω H := by ext (i | i) (j | j) <;> simp [C]
    let U : Matrix m m ℂ := hC_herm.eigenvectorUnitary
    have hU_mem : U ∈ unitaryGroup m ℂ := hC_herm.eigenvectorUnitary.prop
    let lam : m → ℝ := hC_herm.eigenvalues
    have hdiag : diagonal (RCLike.ofReal ∘ hC_herm.eigenvalues) =
        (diagonal lam).map (algebraMap ℝ ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij, lam]
    have hspec : C = U * (diagonal lam).map (algebraMap ℝ ℂ) * Uᴴ := by
      have hs := hC_herm.spectral_theorem
      rwa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, hdiag] at hs
    refine ⟨U.realify, realify_mem_orthogonalGroup_iff.mpr hU_mem,
      SymplecticGroup.mem_iff.mp (realify_mem_symplecticGroup_iff.mpr hU_mem), lam, ?_⟩
    have hreal := congrArg Matrix.realify hspec
    rwa [hC_realify, realify_mul, realify_mul, realify_map_ofReal, realify_conjTranspose] at hreal
  · rintro ⟨Q, hQ_orth, hQ_symp, lam, rfl⟩
    let D : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks (diagonal lam) 0 0 (diagonal lam)
    let J₀ : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks 0 (-1) 1 0
    have hQTQ : Qᵀ * Q = 1 := transpose_mul_of_mem_orthogonal hQ_orth
    have hD_symm : D.IsSymm := by
      rw [IsSymm, fromBlocks_transpose, diagonal_transpose, transpose_zero]
    have hDJ : D * J₀ = J₀ * D := by
      simp only [D, J₀, fromBlocks_multiply, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one,
        add_zero, zero_add, Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, neg_zero]
    have hQJ : Q * J₀ = J₀ * Q := by
      calc Q * J₀ = (Q * J₀ * Qᵀ) * Q := by rw [Matrix.mul_assoc _ Qᵀ Q, hQTQ, Matrix.mul_one]
        _ = J₀ * Q := by rw [hQ_symp]
    have hQTJ : Qᵀ * J₀ = J₀ * Qᵀ := by
      calc Qᵀ * J₀ = Qᵀ * (Q * J₀ * Qᵀ) := by rw [hQ_symp]
        _ = J₀ * Qᵀ := by simp only [← Matrix.mul_assoc, hQTQ, Matrix.one_mul]
    refine ⟨by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hD_symm.eq,
      Matrix.mul_assoc], ?_⟩
    change Q * D * Qᵀ * J₀ = J₀ * (Q * D * Qᵀ)
    calc Q * D * Qᵀ * J₀ = Q * D * (Qᵀ * J₀) := by rw [Matrix.mul_assoc]
      _ = Q * (D * J₀) * Qᵀ := by rw [hQTJ]; simp only [Matrix.mul_assoc]
      _ = (Q * J₀) * D * Qᵀ := by rw [hDJ]; simp only [Matrix.mul_assoc]
      _ = J₀ * (Q * D * Qᵀ) := by rw [hQJ]; simp only [Matrix.mul_assoc]

/-- Ortho-symplectic eigenvalue decomposition stated directly with `Matrix.symplecticGroup m ℝ`. -/
theorem isSymmSkewHamiltonian_iff_exists_mem_symplecticGroup_evd {A : Matrix (m ⊕ m) (m ⊕ m) ℝ} :
    IsSymmSkewHamiltonian A ↔
      ∃ Q ∈ orthogonalGroup (m ⊕ m) ℝ, Q ∈ symplecticGroup m ℝ ∧
        ∃ lam : m → ℝ, A = Q * fromBlocks (diagonal lam) 0 0 (diagonal lam) * Qᵀ := by
  rw [isSymmSkewHamiltonian_iff_exists_orthoSymplectic_evd]
  exact ⟨fun ⟨Q, hO, hJ, lam, hA⟩ ↦
    ⟨Q, hO, (mem_orthogonalGroup_and_conj_symplectic_iff_mem_symplecticGroup.mp ⟨hO, hJ⟩).2,
      lam, hA⟩,
    fun ⟨Q, hO, hS, lam, hA⟩ ↦
    ⟨Q, hO, (mem_orthogonalGroup_and_conj_symplectic_iff_mem_symplecticGroup.mpr ⟨hO, hS⟩).2,
      lam, hA⟩⟩

/-- Characteristic polynomial of `A = Q * fromBlocks (diagonal lam) 0 0 (diagonal lam) * Qᵀ` for
`Q ∈ orthogonalGroup (m ⊕ m) ℝ`: `A.charpoly = (∏ i, (X - C (lam i))) ^ 2`. -/
theorem charpoly_eq_sq_of_orthoSymplectic_evd {A Q : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hQ : Q ∈ orthogonalGroup (m ⊕ m) ℝ) (lam : m → ℝ)
    (hA : A = Q * fromBlocks (diagonal lam) 0 0 (diagonal lam) * Qᵀ) :
    A.charpoly = (∏ i : m, (X - C (lam i))) ^ 2 := by
  let D : Matrix (m ⊕ m) (m ⊕ m) ℝ := fromBlocks (diagonal lam) 0 0 (diagonal lam)
  have hchar_sim : A.charpoly = D.charpoly := by
    rw [hA, charpoly_mul_comm, ← Matrix.mul_assoc, transpose_mul_of_mem_orthogonal hQ,
      Matrix.one_mul]
  have hcharmat : charmatrix D =
      fromBlocks (charmatrix (diagonal lam)) 0 0 (charmatrix (diagonal lam)) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [D, charmatrix, hij]
  rw [hchar_sim, Matrix.charpoly, hcharmat, det_fromBlocks_zero₂₁, ← Matrix.charpoly,
    charpoly_diagonal, sq]

private lemma prod_X_sub_C_ne_zero_and_roots_count {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, (X - C (f i)) : ℝ[X]) ≠ 0 ∧
      ∀ μ : ℝ, (∏ i ∈ s, (X - C (f i)) : ℝ[X]).roots.count μ =
        (s.filter fun i ↦ f i = μ).card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rcases ih with ⟨hs_ne, hs_cnt⟩
    have hmul_ne : ((X - C (f a)) * ∏ i ∈ s, (X - C (f i)) : ℝ[X]) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero (f a)) hs_ne
    rw [Finset.prod_insert ha]; refine ⟨hmul_ne, fun μ ↦ ?_⟩
    rw [roots_mul hmul_ne, Multiset.count_add, roots_X_sub_C, Multiset.count_singleton,
      hs_cnt μ, Finset.filter_insert]
    by_cases hμ : f a = μ <;> [simp [hμ, ha, add_comm]; simp [hμ, Ne.symm hμ]]

/-- Root multiplicity formula for `A = Q * fromBlocks (diagonal lam) 0 0 (diagonal lam) * Qᵀ` with
`Q ∈ orthogonalGroup (m ⊕ m) ℝ`. -/
theorem charpoly_roots_count_of_orthoSymplectic_evd {A Q : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hQ : Q ∈ orthogonalGroup (m ⊕ m) ℝ) (lam : m → ℝ)
    (hA : A = Q * fromBlocks (diagonal lam) 0 0 (diagonal lam) * Qᵀ) (μ : ℝ) :
    A.charpoly.roots.count μ = 2 * (Finset.univ.filter fun i : m ↦ lam i = μ).card := by
  have hchar := charpoly_eq_sq_of_orthoSymplectic_evd hQ lam hA
  rcases prod_X_sub_C_ne_zero_and_roots_count Finset.univ lam with ⟨hq_ne, hq_cnt⟩
  rw [hchar, sq, roots_mul (mul_ne_zero hq_ne hq_ne), Multiset.count_add, hq_cnt μ, two_mul]

/-- Every symmetric skew-Hamiltonian matrix has characteristic polynomial
`(∏ i, (X - C (lam i))) ^ 2` for some `lam : m → ℝ`. -/
theorem IsSymmSkewHamiltonian.exists_charpoly_eq_sq {A : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hA : IsSymmSkewHamiltonian A) :
    ∃ lam : m → ℝ, A.charpoly = (∏ i : m, (X - C (lam i))) ^ 2 := by
  rcases isSymmSkewHamiltonian_iff_exists_orthoSymplectic_evd.mp hA with ⟨Q, hQ, -, lam, hEq⟩
  exact ⟨lam, charpoly_eq_sq_of_orthoSymplectic_evd hQ lam hEq⟩

/-- Every root of the characteristic polynomial of a symmetric skew-Hamiltonian matrix has even
algebraic multiplicity at least `2`. -/
theorem IsSymmSkewHamiltonian.even_roots_count_and_two_le {A : Matrix (m ⊕ m) (m ⊕ m) ℝ}
    (hA : IsSymmSkewHamiltonian A) {μ : ℝ} (hμ : μ ∈ A.charpoly.roots) :
    Even (A.charpoly.roots.count μ) ∧ 2 ≤ A.charpoly.roots.count μ := by
  rcases isSymmSkewHamiltonian_iff_exists_orthoSymplectic_evd.mp hA with ⟨Q, hQ, -, lam, hEq⟩
  have hcnt := charpoly_roots_count_of_orthoSymplectic_evd hQ lam hEq μ
  have hpos : 0 < A.charpoly.roots.count μ := Multiset.count_pos.mpr hμ
  exact ⟨⟨(Finset.univ.filter fun i ↦ lam i = μ).card, by rw [hcnt, two_mul]⟩, by omega⟩

end SymmSkewHamiltonian

end Papers.arxiv_2410_12421
