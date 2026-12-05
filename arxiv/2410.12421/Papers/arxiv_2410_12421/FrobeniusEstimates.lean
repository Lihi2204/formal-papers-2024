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

public import Papers.arxiv_2410_12421.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# Shared Frobenius, Stiefel, Procrustes, and Skew-Schur Estimates (`§4.1–§4.5`)

Shared Frobenius-norm, orthogonal/Stiefel invariance, block-splitting, SVD Procrustes,
`2 × 2` and `2 × 1` skew-Sylvester, and skew-Schur Hoffman–Wielandt estimates for the numerical
stability analysis of Mataigne and Gallivan (`arXiv:2410.12421v1`), proved under standard Lean
axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

* Frobenius norm identities, submultiplicativity, `skewPart` contraction, orthogonal and Stiefel
  invariance/contraction, row-split and block-diagonal/skew norms, `evenOddPerm` invariance, and
  `skewPart_conj_orth`.
* SVD Procrustes bound `svd_procrustes_sub_one_le`, skew-Sylvester inequalities
  `two_by_two_skew_sylvester_sq` and `two_by_one_skew_sylvester_sq`, and matrix-vector Frobenius
  bound `euclidean_sq_mulVec_le_frobenius`.
* Skew-Schur Hoffman–Wielandt inequality `frobenius_norm_skewDiagBlock_sub_le` and even-dimension
  skew-Schur reduction `exists_skewDiagBlock_of_skewSymm`.

## Source correspondence

- `ELA9957.tex`, Sections `§4.1–§4.5`, `Appendix C`:
  - `§4.1–§4.2`: `frobenius_norm_sq_eq_sum_sq`,
    `frobenius_norm_transpose`, `frobenius_norm_mul_le`, `frobenius_norm_skewPart_le`,
    `frobenius_norm_fromBlocks_diag`, `frobenius_norm_fromBlocks_skew`,
    `frobenius_norm_evenOddPerm_mul`, `frobenius_norm_mul_evenOddPerm_transpose`,
    `frobenius_norm_mul_evenOddPerm`, `skewPart_conj_orth`,
    `frobenius_norm_skewDiagBlock_sub_le`, `exists_skewDiagBlock_of_skewSymm`.
  - `§4.3–§4.5`, `Appendix C`: `frobenius_norm_orthogonal_mul`, `frobenius_norm_mul_orthogonal`,
    `frobenius_norm_stiefel_mul`, `frobenius_norm_stiefel_transpose_mul`,
    `frobenius_norm_mul_stiefel`, `frobenius_norm_split_rows`, `transpose_mul_self_split_rows`,
    `symplecticJ_mem_orthogonalGroup`, `svd_procrustes_sub_one_le`,
    `two_by_two_skew_sylvester_sq`, `two_by_one_skew_sylvester_sq`,
    `euclidean_sq_mulVec_le_frobenius`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12421

open Matrix
open scoped Matrix.Norms.Frobenius

section FrobeniusAndStiefel

/-- Squared Frobenius norm as the sum of squared entries. -/
theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, transpose_apply, sq]
  rw [Finset.sum_comm]

/-- Frobenius norm invariance under matrix transpose. -/
theorem frobenius_norm_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_transpose, trace_mul_comm]

/-- Submultiplicativity of the real Frobenius norm. -/
theorem frobenius_norm_mul_le {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq]
  calc ∑ i : m, ∑ j : k, (A * B) i j ^ 2
      = ∑ i : m, ∑ j : k, (∑ p : n, A i p * B p j) ^ 2 := by
        simp only [Matrix.mul_apply]
    _ ≤ ∑ i : m, ∑ j : k, (∑ p : n, A i p ^ 2) * (∑ p : n, B p j ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p ↦ A i p) (fun p ↦ B p j)
    _ = (∑ i : m, ∑ p : n, A i p ^ 2) * (∑ j : k, ∑ p : n, B p j ^ 2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum ..).symm
    _ = (∑ i : m, ∑ p : n, A i p ^ 2) * (∑ p : n, ∑ j : k, B p j ^ 2) := by
        congr 1; exact Finset.sum_comm

/-- The skew-symmetric part has Frobenius norm at most that of the matrix. -/
theorem frobenius_norm_skewPart_le {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    ‖skewPart A‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_symPart_add_skewPart A]
  linarith [sq_nonneg ‖symPart A‖]

/-- Left multiplication by an orthogonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_orthogonal_mul {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    {U : Matrix m m ℝ} (hU : U ∈ orthogonalGroup m ℝ) (A : Matrix m n ℝ) :
    ‖U * A‖ = ‖A‖ :=
  frobenius_norm_unitary_mul (𝕜 := ℝ) ⟨U, hU⟩ A

/-- Right multiplication by an orthogonal matrix preserves the Frobenius norm. -/
theorem frobenius_norm_mul_orthogonal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {V : Matrix n n ℝ} (hV : V ∈ orthogonalGroup n ℝ) :
    ‖A * V‖ = ‖A‖ :=
  frobenius_norm_mul_unitary (𝕜 := ℝ) A ⟨V, hV⟩

/-- Left multiplication by an orthonormal-column (Stiefel) matrix preserves the Frobenius norm. -/
theorem frobenius_norm_stiefel_mul {d m k : Type*} [Fintype d] [Fintype m]
    [DecidableEq m] [Fintype k] {V : Matrix d m ℝ} (hV : Vᵀ * V = 1) (Y : Matrix m k ℝ) :
    ‖V * Y‖ = ‖Y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᵀ V Y, hV, Matrix.one_mul]

/-- Left multiplication by the transpose of a Stiefel matrix contracts the Frobenius norm. -/
theorem frobenius_norm_stiefel_transpose_mul {d m k : Type*} [Fintype d]
    [Fintype m] [DecidableEq m] [Fintype k] {V : Matrix d m ℝ} (hV : Vᵀ * V = 1)
    (Y : Matrix d k ℝ) :
    ‖Vᵀ * Y‖ ≤ ‖Y‖ := by
  classical
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  let P : Matrix d d ℝ := 1 - V * Vᵀ
  have hPT : Pᵀ = P := by simp [P, transpose_sub, transpose_mul]
  have hPP : P * P = P := by
    calc (1 - V * Vᵀ) * (1 - V * Vᵀ)
        = 1 - V * Vᵀ - V * Vᵀ + V * (Vᵀ * V) * Vᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      _ = 1 - V * Vᵀ := by rw [hV, Matrix.mul_one]; abel
  have htr : ‖P * Y‖ ^ 2 = ‖Y‖ ^ 2 - ‖Vᵀ * Y‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
      frobenius_norm_sq_eq_trace_transpose_mul_self,
      frobenius_norm_sq_eq_trace_transpose_mul_self]
    have hprod : (P * Y)ᵀ * (P * Y) = Yᵀ * Y - (Vᵀ * Y)ᵀ * (Vᵀ * Y) := by
      calc (P * Y)ᵀ * (P * Y)
          = Yᵀ * (Pᵀ * P) * Y := by simp only [transpose_mul, Matrix.mul_assoc]
        _ = Yᵀ * (1 - V * Vᵀ) * Y := by rw [hPT, hPP]
        _ = Yᵀ * Y - (Vᵀ * Y)ᵀ * (Vᵀ * Y) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, transpose_mul,
              transpose_transpose, Matrix.mul_assoc]
    rw [hprod, Matrix.trace_sub]
  linarith [sq_nonneg ‖P * Y‖]

/-- Right multiplication by a Stiefel matrix contracts the Frobenius norm. -/
theorem frobenius_norm_mul_stiefel {d m k : Type*} [Fintype d]
    [Fintype m] [DecidableEq m] [Fintype k] (Y : Matrix k d ℝ) {V : Matrix d m ℝ}
    (hV : Vᵀ * V = 1) :
    ‖Y * V‖ ≤ ‖Y‖ := by
  rw [← frobenius_norm_transpose (Y * V), transpose_mul, ← frobenius_norm_transpose Y]
  exact frobenius_norm_stiefel_transpose_mul hV Yᵀ

/-- Squared Frobenius norm of a row-split block matrix equals the sum of squared block norms. -/
theorem frobenius_norm_split_rows {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (M : Matrix (α ⊕ β) γ ℝ) :
    ‖M‖ ^ 2 = ‖M.submatrix Sum.inl id‖ ^ 2 + ‖M.submatrix Sum.inr id‖ ^ 2 := by
  simp only [frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type, submatrix_apply, id_eq]

/-- Gram matrix decomposition `Mᵀ * M` for a row-split block matrix. -/
theorem transpose_mul_self_split_rows {α β γ : Type*} [Fintype α] [Fintype β]
    (M : Matrix (α ⊕ β) γ ℝ) :
    Mᵀ * M = (M.submatrix Sum.inl id)ᵀ * M.submatrix Sum.inl id +
      (M.submatrix Sum.inr id)ᵀ * M.submatrix Sum.inr id := by
  ext c₁ c₂
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq,
    Fintype.sum_sum_type]

/-- Frobenius norm of a block-diagonal matrix `fromBlocks A 0 0 B`. -/
theorem frobenius_norm_fromBlocks_diag {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁]
    [Fintype m₂] [Fintype n₂] (A : Matrix m₁ n₁ ℝ) (B : Matrix m₂ n₂ ℝ) :
    ‖fromBlocks A (0 : Matrix m₁ n₂ ℝ) 0 B‖ = Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq,
    frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type]
  simp [Fintype.sum_sum_type]

/-- Frobenius norm of a skew block `fromBlocks 0 (-Xᵀ) X 0`. -/
theorem frobenius_norm_fromBlocks_skew {α β : Type*} [Fintype α] [Fintype β]
    (X : Matrix α β ℝ) :
    ‖fromBlocks (0 : Matrix β β ℝ) (-Xᵀ) X 0‖ = Real.sqrt 2 * ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num), frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, add_zero, zero_add, Matrix.neg_apply, neg_sq,
    transpose_apply]
  rw [show ∑ i : β, ∑ j : α, X j i ^ 2 = ∑ i : α, ∑ j : β, X i j ^ 2 from Finset.sum_comm,
    ← frobenius_norm_sq_eq_sum_sq X]
  ring

/-- Left multiplication by `evenOddPerm n` preserves the Frobenius norm. -/
theorem frobenius_norm_evenOddPerm_mul {n : ℕ} {k : Type*} [Fintype k]
    (X : Matrix (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) k ℝ) : ‖evenOddPerm n * X‖ = ‖X‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (evenOddPerm n)ᵀ, transpose_evenOddPerm_mul_self, Matrix.one_mul]

/-- Right multiplication by `(evenOddPerm n)ᵀ` preserves the Frobenius norm. -/
theorem frobenius_norm_mul_evenOddPerm_transpose {n : ℕ} {k : Type*} [Fintype k]
    (X : Matrix k (Fin ((n + 1) / 2) ⊕ Fin (n / 2)) ℝ) : ‖X * (evenOddPerm n)ᵀ‖ = ‖X‖ := by
  rw [← frobenius_norm_transpose, transpose_mul, transpose_transpose,
    frobenius_norm_evenOddPerm_mul, frobenius_norm_transpose]

/-- Right multiplication by `evenOddPerm n` preserves the Frobenius norm. -/
theorem frobenius_norm_mul_evenOddPerm {n : ℕ} {k : Type*} [Fintype k]
    (A : Matrix k (Fin n) ℝ) : ‖A * evenOddPerm n‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_trace_transpose_mul_self,
    frobenius_norm_sq_eq_trace_transpose_mul_self,
    trace_mul_comm (A * evenOddPerm n)ᵀ, trace_mul_comm Aᵀ, transpose_mul,
    Matrix.mul_assoc A, ← Matrix.mul_assoc (evenOddPerm n), evenOddPerm_mul_transpose,
    Matrix.one_mul]

/-- Skew-symmetric part commutes with orthogonal/congruence conjugation `Q * S * Qᵀ`. -/
theorem skewPart_conj_orth {n : Type*} [Fintype n] (Q S : Matrix n n ℝ) :
    skewPart (Q * S * Qᵀ) = Q * skewPart S * Qᵀ := by
  have h1 : ∀ M : Matrix n n ℝ, skewPart M = (2⁻¹ : ℝ) • (M - Mᵀ) := fun M ↦ by
    ext i j; simp [skewPart_apply]
  have hT : (Q * S * Qᵀ)ᵀ = Q * Sᵀ * Qᵀ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [h1, h1, hT, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]

/-- The standard `2m × 2m` symplectic matrix `J_{2m} = [[0, -1], [1, 0]]` is orthogonal. -/
theorem symplecticJ_mem_orthogonalGroup (m : ℕ) :
    fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) (-1) 1 0 ∈ orthogonalGroup (Fin m ⊕ Fin m) ℝ := by
  rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
  simp [fromBlocks_one]

end FrobeniusAndStiefel

section ProcrustesAndSylvester

/-- SVD Procrustes rotation `R = V * Uᵀ ∈ O(n)` for `B` when `Aᵀ * A + Bᵀ * B = 1`, satisfying
`‖B * R - 1‖ ≤ ‖Bᵀ * B - 1‖` and `‖B * R - 1‖ ≤ ‖A‖ ^ 2`. -/
theorem svd_procrustes_sub_one_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix n n ℝ) (hAB : Aᵀ * A + Bᵀ * B = 1) :
    ∃ R ∈ orthogonalGroup n ℝ, ‖B * R - 1‖ ≤ ‖Bᵀ * B - 1‖ ∧ ‖B * R - 1‖ ≤ ‖A‖ ^ 2 := by
  obtain ⟨U, V, σ, hU, hV, hσ, hB⟩ := exists_real_svd B
  have hU_mem : U ∈ orthogonalGroup n ℝ := (mem_orthogonalGroup_iff' _ _).mpr hU
  have hV_mem : V ∈ orthogonalGroup n ℝ := (mem_orthogonalGroup_iff' _ _).mpr hV
  have hUT_mem : Uᵀ ∈ orthogonalGroup n ℝ := (mem_orthogonalGroup_iff _ _).mpr <| by
    rw [transpose_transpose]; exact hU
  have hVT_mem : Vᵀ ∈ orthogonalGroup n ℝ := (mem_orthogonalGroup_iff _ _).mpr <| by
    rw [transpose_transpose]; exact hV
  have hUUT : U * Uᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hU_mem
  have hVVT : V * Vᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hV_mem
  let R : Matrix n n ℝ := V * Uᵀ
  have hR_mem : R ∈ orthogonalGroup n ℝ := mul_mem hV_mem hUT_mem
  have hBR : B * R - 1 = U * diagonal (fun i ↦ σ i - 1) * Uᵀ := by
    calc B * R - 1
        = U * diagonal σ * (Vᵀ * V) * Uᵀ - U * (1 : Matrix n n ℝ) * Uᵀ := by
          simp only [R, hB, Matrix.mul_assoc, Matrix.mul_one, hUUT]
      _ = U * (diagonal σ - 1) * Uᵀ := by
          rw [hV, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]
      _ = U * diagonal (fun i ↦ σ i - 1) * Uᵀ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hBB : Bᵀ * B - 1 = V * diagonal (fun i ↦ σ i ^ 2 - 1) * Vᵀ := by
    calc Bᵀ * B - 1
        = V * diagonal σ * (Uᵀ * U) * diagonal σ * Vᵀ - V * (1 : Matrix n n ℝ) * Vᵀ := by
          simp only [hB, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc,
            Matrix.mul_one, hVVT]
      _ = V * (diagonal σ * diagonal σ - 1) * Vᵀ := by
          rw [hU, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun i ↦ σ i ^ 2 - 1) * Vᵀ := by
          congr 2; ext i j; by_cases hij : i = j <;> simp [hij, sq]
  have hn1 : ‖B * R - 1‖ ^ 2 = ∑ i : n, (σ i - 1) ^ 2 := by
    rw [hBR, frobenius_norm_mul_orthogonal _ hUT_mem, frobenius_norm_orthogonal_mul hU_mem,
      frobenius_norm_sq_eq_trace_transpose_mul_self, diagonal_transpose, diagonal_mul_diagonal,
      Matrix.trace]
    simp [sq]
  have hn2 : ‖Bᵀ * B - 1‖ ^ 2 = ∑ i : n, (σ i ^ 2 - 1) ^ 2 := by
    rw [hBB, frobenius_norm_mul_orthogonal _ hVT_mem, frobenius_norm_orthogonal_mul hV_mem,
      frobenius_norm_sq_eq_trace_transpose_mul_self, diagonal_transpose, diagonal_mul_diagonal,
      Matrix.trace]
    simp [sq]
  have hle1 : ‖B * R - 1‖ ≤ ‖Bᵀ * B - 1‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hn1, hn2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : 0 ≤ σ i := hσ i
    have hdiff : (σ i ^ 2 - 1) ^ 2 - (σ i - 1) ^ 2 = (σ i - 1) ^ 2 * σ i * (σ i + 2) := by ring
    have hnonneg : 0 ≤ (σ i - 1) ^ 2 * σ i * (σ i + 2) := by positivity
    linarith
  have hBB_eq : Bᵀ * B - 1 = -(Aᵀ * A) := by
    have h1 : Bᵀ * B - 1 = (Aᵀ * A + Bᵀ * B) - 1 - Aᵀ * A := by abel
    rw [h1, hAB, sub_self, zero_sub]
  have hle2 : ‖Bᵀ * B - 1‖ ≤ ‖A‖ ^ 2 := by
    rw [hBB_eq, norm_neg]
    calc ‖Aᵀ * A‖ ≤ ‖Aᵀ‖ * ‖A‖ := frobenius_norm_mul_le Aᵀ A
      _ = ‖A‖ ^ 2 := by rw [frobenius_norm_transpose, sq]
  exact ⟨R, hR_mem, hle1, hle1.trans hle2⟩

/-- Entrywise `2 × 2` skew-Sylvester lower bound for nonnegative `b₁, b₂`. -/
theorem two_by_two_skew_sylvester_sq {b₁ b₂ x₁₁ x₁₂ x₂₁ x₂₂ : ℝ}
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    (b₁ - b₂) ^ 2 * (x₁₁ ^ 2 + x₁₂ ^ 2 + x₂₁ ^ 2 + x₂₂ ^ 2) ≤
      (-b₁ * x₂₁ - x₁₂ * b₂) ^ 2 + (-b₁ * x₂₂ + x₁₁ * b₂) ^ 2 +
      (b₁ * x₁₁ - x₂₂ * b₂) ^ 2 + (b₁ * x₁₂ + x₂₁ * b₂) ^ 2 := by
  have hid : (-b₁ * x₂₁ - x₁₂ * b₂) ^ 2 + (-b₁ * x₂₂ + x₁₁ * b₂) ^ 2 +
      (b₁ * x₁₁ - x₂₂ * b₂) ^ 2 + (b₁ * x₁₂ + x₂₁ * b₂) ^ 2 -
      (b₁ - b₂) ^ 2 * (x₁₁ ^ 2 + x₁₂ ^ 2 + x₂₁ ^ 2 + x₂₂ ^ 2) =
      2 * b₁ * b₂ * ((x₁₁ - x₂₂) ^ 2 + (x₁₂ + x₂₁) ^ 2) := by ring
  have hnonneg : 0 ≤ 2 * b₁ * b₂ * ((x₁₁ - x₂₂) ^ 2 + (x₁₂ + x₂₁) ^ 2) := by positivity
  linarith

/-- Entrywise `2 × 1` skew-Sylvester quadratic identity. -/
theorem two_by_one_skew_sylvester_sq {b x₁ x₂ : ℝ} :
    b ^ 2 * (x₁ ^ 2 + x₂ ^ 2) = (-b * x₂) ^ 2 + (b * x₁) ^ 2 := by ring

/-- Euclidean norm squared of `M *ᵥ v` is bounded by `‖M‖_F ^ 2 * ∑ j, v j ^ 2`. -/
theorem euclidean_sq_mulVec_le_frobenius {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : n → ℝ) :
    ∑ i : m, (M *ᵥ v) i ^ 2 ≤ ‖M‖ ^ 2 * ∑ j : n, v j ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) v

end ProcrustesAndSylvester

section SkewSchurHoffmanWielandt

private def signedSort {p : ℕ} (b : Fin p → ℝ)
    (k : Fin (Fintype.card (Fin p ⊕ Fin p))) : ℝ :=
  if hk : k.1 < p then b ⟨k.1, hk⟩
  else -b ⟨2 * p - 1 - k.1, by
    have hk' : k.1 < 2 * p := by simpa [Fintype.card_sum, two_mul] using k.2
    omega⟩

private lemma list_eq_of_pairwise_ge_perm :
    ∀ {l₁ l₂ : List ℝ}, l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁.Perm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: t₁, b :: t₂, hp₁, hp₂, h => by
    have hab : a = b := by
      rcases List.mem_cons.mp (h.subset List.mem_cons_self) with rfl | ha
      · rfl
      · rcases List.mem_cons.mp (h.symm.subset List.mem_cons_self) with rfl | hb
        · rfl
        · exact le_antisymm
            (List.rel_of_pairwise_cons hp₂ ha) (List.rel_of_pairwise_cons hp₁ hb)
    subst hab; congr 1
    exact list_eq_of_pairwise_ge_perm hp₁.tail hp₂.tail ((List.perm_cons a).mp h)

private lemma antitone_signedSort {p : ℕ} {b : Fin p → ℝ} (hb0 : ∀ j, 0 ≤ b j)
    (hb : Antitone b) : Antitone (signedSort b) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  simp only [Fintype.card_sum, Fintype.card_fin] at hi hj
  simp only [Fin.le_def] at hij
  dsimp only [signedSort]
  split_ifs with hj_lt hi_lt hi_lt
  · exact hb (Fin.mk_le_mk.mpr hij)
  · omega
  · exact le_trans (neg_nonpos.mpr (hb0 _)) (hb0 _)
  · exact neg_le_neg (hb (Fin.mk_le_mk.mpr (by omega)))

private lemma signedSort_coe_multiset {p : ℕ} (b : Fin p → ℝ) :
    (↑(List.ofFn (signedSort b)) : Multiset ℝ) =
      Multiset.map b Finset.univ.val + Multiset.map (-b) Finset.univ.val := by
  have hcard : Fintype.card (Fin p ⊕ Fin p) = p + p := by simp [Fintype.card_sum]
  let f₁ : Fin (p + p) → ℝ := signedSort b ∘ Fin.cast hcard.symm
  have hcast : List.ofFn (signedSort b) = List.ofFn f₁ :=
    List.ext_getElem (by simp [hcard]) fun i hi1 hi2 ↦ by simp [f₁]
  have hsplit : List.ofFn f₁ =
      List.ofFn b ++ (List.ofFn (fun j : Fin p ↦ -b j)).reverse := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp only [List.getElem_ofFn, f₁, Function.comp_apply, Fin.val_cast, signedSort]
    by_cases hip : i < p
    · simp [hip, List.getElem_append_left]
    · have hlen : (List.ofFn b).length ≤ i := by simpa using Nat.le_of_not_lt hip
      rw [List.getElem_append_right hlen, List.getElem_reverse]
      simp only [List.length_ofFn, List.getElem_ofFn, hip, ↓reduceDIte]
      congr 2; ext; simp only [List.length_ofFn] at hlen ⊢; omega
  have hfn : ∀ g : Fin p → ℝ, (↑(List.ofFn g) : Multiset ℝ) = Multiset.map g Finset.univ.val :=
    fun g ↦ by
      rw [show (Finset.univ : Finset (Fin p)).val = ↑(List.finRange p) from rfl,
        Multiset.map_coe, List.ofFn_eq_map]
  rw [hcast, hsplit, ← Multiset.coe_add, Multiset.coe_reverse, hfn b,
    show (fun j : Fin p ↦ -b j) = -b from rfl, hfn (-b)]

private lemma skewDiagBlock_transpose {ι : Type*} [DecidableEq ι] (b : ι → ℝ) :
    (skewDiagBlock b)ᵀ = -skewDiagBlock b := by
  rw [skewDiagBlock_def, fromBlocks_transpose, transpose_zero, transpose_neg, diagonal_transpose]
  ext (i | i) (j | j) <;> simp [diagonal_apply] <;> split_ifs <;> simp

private lemma skewDiagBlock_hermitian {ι : Type*} [DecidableEq ι] (b : ι → ℝ) :
    (Complex.I • (skewDiagBlock b).map Complex.ofReal).IsHermitian := by
  ext (i | i) (j | j) <;>
    simp [Matrix.conjTranspose_apply, skewDiagBlock_def, diagonal_apply, eq_comm] <;>
    split_ifs with h <;> simp [h]

private lemma skewDiagBlock_hermitian_charpoly {p : ℕ} (b : Fin p → ℝ) :
    (Complex.I • (skewDiagBlock b).map Complex.ofReal).charpoly =
      (∏ j : Fin p, (Polynomial.X - Polynomial.C (b j : ℂ))) *
        ∏ j : Fin p, (Polynomial.X - Polynomial.C (-(b j : ℂ))) := by
  let K : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ :=
    Complex.I • (skewDiagBlock b).map Complex.ofReal
  let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  let U : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℂ :=
    c • fromBlocks 1 (Complex.I • 1) (Complex.I • 1) 1
  have hc2 : c * star c = (2⁻¹ : ℂ) := by
    rw [show star c = c from Complex.conj_ofReal _]
    dsimp [c]; rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hconj : Uᴴ = star c • fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) (-Complex.I • 1)
      (-Complex.I • 1) 1 := by
    ext (i | i) (j | j) <;>
      simp [U, conjTranspose_apply, Matrix.one_apply, eq_comm] <;> split_ifs <;> simp
  have hUUH : U * Uᴴ = 1 := by
    rw [hconj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc2, fromBlocks_multiply]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [Matrix.one_apply, hij] <;> ring_nf
  have hUKU : Uᴴ * K * U =
      diagonal (Sum.elim (fun j ↦ (b j : ℂ)) (fun j ↦ -(b j : ℂ))) := by
    let D : Matrix (Fin p) (Fin p) ℂ := diagonal (fun j ↦ (b j : ℂ))
    have hK_blk : K = fromBlocks 0 (-Complex.I • D) (Complex.I • D) 0 := by
      ext (i | i) (j | j) <;>
        simp [K, D, skewDiagBlock_def, diagonal_apply] <;> split_ifs <;> simp
    have hsc : star c * c = (2⁻¹ : ℂ) := by rw [mul_comm, hc2]
    have hmul : Uᴴ * K * U = (star c * c) •
        (fromBlocks (1 : Matrix (Fin p) (Fin p) ℂ) (-Complex.I • 1) (-Complex.I • 1) 1 *
          fromBlocks 0 (-Complex.I • D) (Complex.I • D) 0 *
          fromBlocks 1 (Complex.I • 1) (Complex.I • 1) 1) := by
      rw [hconj, hK_blk]; dsimp only [U]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c (star c)]
    rw [hmul, hsc, fromBlocks_multiply, fromBlocks_multiply]
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [D, hij] <;> ring_nf <;> simp [Complex.I_sq]
  have hpoly : K.charpoly = (Uᴴ * K * U).charpoly := by
    rw [Matrix.charpoly_mul_comm (Uᴴ * K) U, ← Matrix.mul_assoc, hUUH, Matrix.one_mul]
  rw [hpoly, hUKU, Matrix.charpoly_diagonal, Fintype.prod_sum_type]; simp

private lemma skewDiagBlock_hermitian_eigenvalues₀ {p : ℕ} {b : Fin p → ℝ}
    (hb0 : ∀ j, 0 ≤ b j) (hb : Antitone b) :
    (skewDiagBlock_hermitian b).eigenvalues₀ = signedSort b := by
  have hsort := (skewDiagBlock_hermitian b).sort_roots_charpoly_eq_eigenvalues₀
  have hprod_ne : ∀ f : Fin p → ℂ, (∏ j : Fin p, (Polynomial.X - Polynomial.C (f j))) ≠ 0 :=
    fun f ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hroots : (Complex.I • (skewDiagBlock b).map Complex.ofReal).charpoly.roots =
      Multiset.map (fun j ↦ (b j : ℂ)) Finset.univ.val +
        Multiset.map (fun j ↦ (-(b j : ℂ))) Finset.univ.val := by
    rw [skewDiagBlock_hermitian_charpoly,
      Polynomial.roots_mul (mul_ne_zero (hprod_ne _) (hprod_ne _)),
      Polynomial.roots_prod _ _ (hprod_ne _), Polynomial.roots_prod _ _ (hprod_ne _)]
    simp [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hmap : Multiset.map RCLike.re
      (Complex.I • (skewDiagBlock b).map Complex.ofReal).charpoly.roots =
      ↑(List.ofFn (signedSort b)) := by
    rw [hroots, Multiset.map_add, Multiset.map_map, Multiset.map_map, signedSort_coe_multiset]
    congr 1
  rw [hmap] at hsort
  have hp1 : (List.ofFn (signedSort b)).Pairwise (· ≥ ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [List.getElem_ofFn, ge_iff_le]
      exact antitone_signedSort hb0 hb (Fin.mk_le_mk.mpr (Nat.le_of_lt hij))
  have hp2 : ((↑(List.ofFn (signedSort b)) : Multiset ℝ).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ _
  have hperm : ((↑(List.ofFn (signedSort b)) : Multiset ℝ).sort (· ≥ ·)).Perm
      (List.ofFn (signedSort b)) := by rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
  exact List.ofFn_inj.mp (hsort ▸ list_eq_of_pairwise_ge_perm hp2 hp1 hperm)

private lemma conj_skewDiagBlock_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (e : Fin p ⊕ Fin p ≃ n) {Q M : Matrix n n ℝ} (_hQ : Q ∈ orthogonalGroup n ℝ)
    (b : Fin p → ℝ) (hM : M = Q * (skewDiagBlock b).submatrix e.symm e.symm * Qᵀ) :
    (Complex.I • M.map Complex.ofReal).IsHermitian := by
  have hMT : Mᵀ = -M := by
    rw [hM, transpose_mul, transpose_mul, transpose_transpose, transpose_submatrix,
      skewDiagBlock_transpose b, show (-skewDiagBlock b).submatrix e.symm e.symm =
        -(skewDiagBlock b).submatrix e.symm e.symm from rfl]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  ext i j
  have hji := congrFun (congrFun hMT j) i
  simp only [transpose_apply, Matrix.neg_apply] at hji
  simp [Matrix.conjTranspose_apply, hji]

private lemma conj_skewDiagBlock_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (e : Fin p ⊕ Fin p ≃ n) {Q M : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ)
    {b : Fin p → ℝ} (hb0 : ∀ j, 0 ≤ b j) (hb : Antitone b)
    (hM : M = Q * (skewDiagBlock b).submatrix e.symm e.symm * Qᵀ) :
    let hHM := conj_skewDiagBlock_hermitian e hQ b hM
    List.ofFn hHM.eigenvalues₀ = List.ofFn (signedSort b) := by
  intro hHM
  let QC := Q.map Complex.ofRealHom
  let KB := Complex.I • (skewDiagBlock b).map Complex.ofReal
  have hQC : QCᴴ = Qᵀ.map Complex.ofRealHom := by ext i j; simp [QC]
  have hQTQ : QCᴴ * QC = 1 := by
    rw [hQC, ← Matrix.map_mul, (mem_orthogonalGroup_iff' _ _).mp hQ, Matrix.map_one] <;> simp
  have hHM_eq : Complex.I • M.map Complex.ofReal = QC * Matrix.reindex e e KB * QCᴴ := by
    have h1 : (Q * (skewDiagBlock b).submatrix e.symm e.symm * Qᵀ).map Complex.ofRealHom =
        QC * Matrix.reindex e e ((skewDiagBlock b).map Complex.ofReal) * QCᴴ := by
      rw [hQC, Matrix.map_mul, Matrix.map_mul, Matrix.reindex_apply]; rfl
    have hre : Matrix.reindex e e KB =
        Complex.I • Matrix.reindex e e ((skewDiagBlock b).map Complex.ofReal) := by
      ext i j; simp [KB, Matrix.reindex_apply]
    change Complex.I • M.map Complex.ofRealHom = _
    rw [hM, h1, hre, Matrix.mul_smul, Matrix.smul_mul]
  have hpoly : (Complex.I • M.map Complex.ofReal).charpoly = KB.charpoly := by
    rw [hHM_eq, Matrix.charpoly_mul_comm (QC * Matrix.reindex e e KB) QCᴴ, ← Matrix.mul_assoc,
      hQTQ, Matrix.one_mul, Matrix.charpoly_reindex]
  rw [← hHM.sort_roots_charpoly_eq_eigenvalues₀, hpoly,
    (skewDiagBlock_hermitian b).sort_roots_charpoly_eq_eigenvalues₀,
    skewDiagBlock_hermitian_eigenvalues₀ hb0 hb]

/-- Hoffman–Wielandt inequality for real skew-symmetric matrices in sorted skew-Schur form
(`lem:approx_backward`). -/
theorem frobenius_norm_skewDiagBlock_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (e₁ e₂ : Fin p ⊕ Fin p ≃ n) {Q₁ Q₂ M₁ M₂ : Matrix n n ℝ}
    (hQ₁ : Q₁ ∈ orthogonalGroup n ℝ) (hQ₂ : Q₂ ∈ orthogonalGroup n ℝ)
    {b₁ b₂ : Fin p → ℝ} (hb₁0 : ∀ j, 0 ≤ b₁ j) (hb₁ : Antitone b₁)
    (hb₂0 : ∀ j, 0 ≤ b₂ j) (hb₂ : Antitone b₂)
    (hM₁ : M₁ = Q₁ * (skewDiagBlock b₁).submatrix e₁.symm e₁.symm * Q₁ᵀ)
    (hM₂ : M₂ = Q₂ * (skewDiagBlock b₂).submatrix e₂.symm e₂.symm * Q₂ᵀ) :
    ‖skewDiagBlock b₁ - skewDiagBlock b₂‖ ≤ ‖M₁ - M₂‖ := by
  let hH₁ := conj_skewDiagBlock_hermitian e₁ hQ₁ b₁ hM₁
  let hH₂ := conj_skewDiagBlock_hermitian e₂ hQ₂ b₂ hM₂
  have hcard : Fintype.card n = Fintype.card (Fin p ⊕ Fin p) := Fintype.card_congr e₁.symm
  have heig1 := conj_skewDiagBlock_eigenvalues₀ e₁ hQ₁ hb₁0 hb₁ hM₁
  have heig2 := conj_skewDiagBlock_eigenvalues₀ e₂ hQ₂ hb₂0 hb₂ hM₂
  have hsum_eig : ∑ k : Fin (Fintype.card n), (hH₁.eigenvalues₀ k - hH₂.eigenvalues₀ k) ^ 2 =
      ∑ k : Fin (Fintype.card (Fin p ⊕ Fin p)), (signedSort b₁ k - signedSort b₂ k) ^ 2 := by
    refine Fintype.sum_equiv (finCongr hcard) _ _ fun k ↦ ?_
    have hk_lt : k.1 < Fintype.card (Fin p ⊕ Fin p) := hcard ▸ k.2
    have hk1 := congrArg (fun l : List ℝ ↦ l[k.1]?) heig1
    have hk2 := congrArg (fun l : List ℝ ↦ l[k.1]?) heig2
    simp only [List.getElem?_ofFn, k.2, hk_lt, ↓reduceDIte, Option.some.injEq] at hk1 hk2
    rw [show hH₁.eigenvalues₀ k = signedSort b₁ (finCongr hcard k) from hk1,
      show hH₂.eigenvalues₀ k = signedSort b₂ (finCongr hcard k) from hk2]
  have hsum_sort : ∑ k : Fin (Fintype.card (Fin p ⊕ Fin p)),
      (signedSort b₁ k - signedSort b₂ k) ^ 2 = 2 * ∑ j : Fin p, (b₁ j - b₂ j) ^ 2 := by
    have hcard' : Fintype.card (Fin p ⊕ Fin p) = p + p := by simp [Fintype.card_sum]
    rw [← (finCongr hcard').symm.sum_comp (fun k ↦ (signedSort b₁ k - signedSort b₂ k) ^ 2),
      Fin.sum_univ_add]
    have hs1 : ∑ i : Fin p, (signedSort b₁ ((finCongr hcard').symm (Fin.castAdd p i)) -
        signedSort b₂ ((finCongr hcard').symm (Fin.castAdd p i))) ^ 2 =
        ∑ i : Fin p, (b₁ i - b₂ i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [signedSort, i.2]
    have hs2 : ∑ i : Fin p, (signedSort b₁ ((finCongr hcard').symm (Fin.natAdd p i)) -
        signedSort b₂ ((finCongr hcard').symm (Fin.natAdd p i))) ^ 2 =
        ∑ i : Fin p, (b₁ i - b₂ i) ^ 2 := by
      have hrev : ∑ i : Fin p,
          (b₁ ⟨p - 1 - i.1, by omega⟩ - b₂ ⟨p - 1 - i.1, by omega⟩) ^ 2 =
          ∑ i : Fin p, (b₁ i - b₂ i) ^ 2 := by
        simp_rw [show ∀ i : Fin p, (⟨p - 1 - i.1, by omega⟩ : Fin p) = Fin.rev i from
          fun i ↦ Fin.ext (by simp [Fin.val_rev]; omega)]
        exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl
      rw [← hrev]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hval : ((finCongr hcard').symm (Fin.natAdd p i)).1 = p + i.1 := by simp [Nat.add_comm]
      simp only [signedSort, hval, show ¬p + i.1 < p by omega, ↓reduceDIte]
      simp_rw [show 2 * p - 1 - (p + i.1) = p - 1 - i.1 by omega]; ring
    rw [hs1, hs2]; ring
  have hnorm_skew : ‖skewDiagBlock b₁ - skewDiagBlock b₂‖ ^ 2 =
      2 * ∑ j : Fin p, (b₁ j - b₂ j) ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type]
    have hdiag : ∑ i : Fin p, ∑ j : Fin p, (diagonal b₁ i j - diagonal b₂ i j) ^ 2 =
        ∑ j : Fin p, (b₁ j - b₂ j) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [diagonal_apply_ne _ hji.symm])
          (by simp)]
        simp [diagonal_apply_eq]
    simp only [Fintype.sum_sum_type, Matrix.sub_apply, skewDiagBlock_inl_inl,
      skewDiagBlock_inl_inr, skewDiagBlock_inr_inl, skewDiagBlock_inr_inr, sub_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, zero_add]
    rw [show (∑ i : Fin p, ∑ j : Fin p, (-diagonal b₁ i j - -diagonal b₂ i j) ^ 2) =
      ∑ i : Fin p, ∑ j : Fin p, (diagonal b₁ i j - diagonal b₂ i j) ^ 2 from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring, hdiag]; ring
  have hHW := hH₁.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hH₂
  have hsq : ‖skewDiagBlock b₁ - skewDiagBlock b₂‖ ^ 2 ≤ ‖M₁ - M₂‖ ^ 2 := by
    calc ‖skewDiagBlock b₁ - skewDiagBlock b₂‖ ^ 2
        = ∑ k, (hH₁.eigenvalues₀ k - hH₂.eigenvalues₀ k) ^ 2 := by
          rw [hnorm_skew, ← hsum_sort, ← hsum_eig]
      _ ≤ ‖(Complex.I • M₁.map Complex.ofReal) - (Complex.I • M₂.map Complex.ofReal)‖ ^ 2 := hHW
      _ = ‖M₁ - M₂‖ ^ 2 := by
          rw [frobenius_norm_sq_eq_sum_normSq, frobenius_norm_sq_eq_sum_sq]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          change Complex.normSq (Complex.I * ↑(M₁ i j) - Complex.I * ↑(M₂ i j)) = _
          rw [← mul_sub, ← Complex.ofReal_sub, Complex.normSq_mul, Complex.normSq_I,
            Complex.normSq_ofReal, one_mul, sq, Matrix.sub_apply]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Even-dimensional real skew-symmetric matrices admit a padded `skewDiagBlock` normal form. -/
theorem exists_skewDiagBlock_of_skewSymm {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} (hp : Fintype.card n = 2 * p) {Ω : Matrix n n ℝ} (hΩ : Ωᵀ = -Ω) :
    ∃ (e : Fin p ⊕ Fin p ≃ n) (Q : Matrix n n ℝ) (b : Fin p → ℝ),
      Q ∈ orthogonalGroup n ℝ ∧ (∀ j, 0 ≤ b j) ∧ Antitone b ∧
      Ω = Q * (skewDiagBlock b).submatrix e.symm e.symm * Qᵀ := by
  obtain ⟨p₂, r₂, hpr₂, e₂, Q₂, σ₂, hQ₂, hσ₂_pos, hσ₂_anti, hΩ_eq⟩ :=
    exists_mem_orthogonalGroup_skewSymmetric_schurBlock Ω hΩ
  have hp₂_le : p₂ ≤ p := by omega
  have hr₂_eq : r₂ = (p - p₂) + (p - p₂) := by omega
  let b₂ : Fin p → ℝ := fun j ↦ if hj : j.1 < p₂ then σ₂ ⟨j.1, hj⟩ else 0
  have hb₂0 : ∀ j, 0 ≤ b₂ j := fun j ↦ by
    dsimp [b₂]; split_ifs with hj
    · exact (hσ₂_pos _).le
    · exact le_rfl
  have hb₂_anti : Antitone b₂ := fun i j hij ↦ by
    have hij' : i.1 ≤ j.1 := hij
    dsimp [b₂]; split_ifs with hj hi hi
    · exact hσ₂_anti (Fin.mk_le_mk.mpr hij')
    · omega
    · exact (hσ₂_pos _).le
    · exact le_rfl
  let split : Fin p ≃ Fin p₂ ⊕ Fin (p - p₂) :=
    { toFun := fun j ↦ if hj : j.1 < p₂ then Sum.inl ⟨j.1, hj⟩ else Sum.inr ⟨j.1 - p₂, by omega⟩
      invFun := Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun k ↦ ⟨p₂ + k.1, by omega⟩)
      left_inv := fun ⟨j, hj⟩ ↦ by dsimp; split_ifs <;> ext <;> simp; omega
      right_inv := by
        rintro (⟨j, hj⟩ | ⟨k, hk⟩)
        · simp [hj]
        · simp [show ¬p₂ + k < p₂ by omega] }
  let e_rem : Fin (p - p₂) ⊕ Fin (p - p₂) ≃ Fin r₂ := finSumFinEquiv.trans (finCongr hr₂_eq.symm)
  let e_mid : Fin p ⊕ Fin p ≃ Fin p₂ ⊕ Fin r₂ ⊕ Fin p₂ :=
    { toFun := Sum.elim
        (fun j ↦ Sum.elim Sum.inl (fun l ↦ Sum.inr (Sum.inl (e_rem (Sum.inl l)))) (split j))
        (fun j ↦ Sum.elim (Sum.inr ∘ Sum.inr)
          (fun l ↦ Sum.inr (Sum.inl (e_rem (Sum.inr l)))) (split j))
      invFun := Sum.elim (fun k ↦ Sum.inl (split.symm (Sum.inl k)))
        (Sum.elim (fun m ↦ Sum.elim (fun l ↦ Sum.inl (split.symm (Sum.inr l)))
            (fun l ↦ Sum.inr (split.symm (Sum.inr l))) (e_rem.symm m))
          (fun k ↦ Sum.inr (split.symm (Sum.inl k))))
      left_inv := by
        rintro (j | j)
        · cases h : split j <;> simp [h, split.symm_apply_eq.mpr h.symm]
        · cases h : split j <;> simp [h, split.symm_apply_eq.mpr h.symm]
      right_inv := by
        rintro (k | m | k)
        · simp
        · cases h : e_rem.symm m <;> simp [e_rem.symm_apply_eq.mp h]
        · simp }
  refine ⟨e_mid.trans e₂, Q₂, b₂, hQ₂, hb₂0, hb₂_anti, ?_⟩
  rw [hΩ_eq]; congr 2
  have hb_l : ∀ k : Fin p₂, b₂ (split.symm (Sum.inl k)) = σ₂ k := fun k ↦ by simp [split, b₂, k.2]
  have hb_r : ∀ l : Fin (p - p₂), b₂ (split.symm (Sum.inr l)) = 0 := fun l ↦ by simp [split, b₂]
  have hsub : (skewDiagBlock b₂).submatrix e_mid.symm e_mid.symm =
      realNormalSchurBlock 0 σ₂ (0 : Fin r₂ → ℝ) := by
    ext (i | m | i) (j | m' | j)
    · simp [e_mid, skewDiagBlock_def]
    · cases h : e_rem.symm m' <;> simp [e_mid, h, skewDiagBlock_def]
    · simp only [submatrix_apply, e_mid, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr,
        skewDiagBlock_inl_inr, realNormalSchurBlock_inl_inr_inr]
      by_cases hij : i = j
      · subst hij; simp [diagonal_apply_eq, hb_l]
      · simp [diagonal_apply_ne _ hij, show split.symm (Sum.inl i) ≠ split.symm (Sum.inl j) from
          fun h ↦ hij (Sum.inl.inj (split.symm.injective h))]
    · cases h : e_rem.symm m <;> simp [e_mid, h, skewDiagBlock_def]
    · cases h : e_rem.symm m <;> cases h' : e_rem.symm m' <;>
        simp [e_mid, h, h', skewDiagBlock_def, diagonal_apply, hb_r]
    · cases h : e_rem.symm m <;> simp [e_mid, h, skewDiagBlock_def]
    · simp only [submatrix_apply, e_mid, Equiv.coe_fn_symm_mk, Sum.elim_inl, Sum.elim_inr,
        skewDiagBlock_inr_inl, realNormalSchurBlock_inr_inr_inl]
      by_cases hij : i = j
      · subst hij; simp [diagonal_apply_eq, hb_l]
      · simp [diagonal_apply_ne _ hij, show split.symm (Sum.inl i) ≠ split.symm (Sum.inl j) from
          fun h ↦ hij (Sum.inl.inj (split.symm.injective h))]
    · cases h : e_rem.symm m' <;> simp [e_mid, h, skewDiagBlock_def]
    · simp [e_mid, skewDiagBlock_def]
  rw [← hsub]; rfl

end SkewSchurHoffmanWielandt

end Papers.arxiv_2410_12421
