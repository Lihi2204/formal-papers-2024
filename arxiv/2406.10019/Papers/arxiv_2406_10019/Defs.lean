module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Gorbunov, Nikolay Yudin, Vera
   Soboleva, Aibek Alanov, Alexey Naumov, Maxim Rakhuba, "Group and Shuffle: Efficient
   Structured Orthogonal Parametrization", arXiv:2406.10019 (v1),
   https://arxiv.org/abs/2406.10019. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Group-and-Shuffle ($\mathcal{GS}$) Matrices

This module establishes the foundational types, block-matrix embeddings, permutation-matrix
conventions, Frobenius-norm block decompositions, the $\mathcal{GS}(P_L, P, P_R)$ matrix class,
and the transpose and paired transpose permutations for `arXiv:2406.10019v1`.

## Main declarations

- `Papers.«arxiv-2406.10019».blockProdEquiv`: equivalence `Fin b × Fin k ≃ Fin (k * b)` mapping
  `(loc, blk) ↦ blk * b + loc`.
- `Papers.«arxiv-2406.10019».blockDiagMatrix`: block-diagonal embedding of
  `Fin k → Matrix (Fin b₁) (Fin b₂) ℝ` into `Matrix (Fin (k * b₁)) (Fin (k * b₂)) ℝ` built from
  `Matrix.blockDiagonal`.
- `Papers.«arxiv-2406.10019».extractBlock`: `(i, j)`-th `b₁ × b₂` block of a
  `(k₁ * b₁) × (k₂ * b₂)` matrix.
- `Papers.«arxiv-2406.10019».permMat`: column-push permutation matrix `(σ.permMatrix ℝ)ᵀ`
  satisfying `permMat σ (σ j) j = 1`.
- `Papers.«arxiv-2406.10019».InGSClass`, `Papers.«arxiv-2406.10019».InGSClassDim`:
  membership in the $\mathcal{GS}(P_L, P, P_R)$ class.
- `Papers.«arxiv-2406.10019».transposePerm`, `Papers.«arxiv-2406.10019».transposePermMatrix`:
  the transpose permutation $P_{(k, n)}$ on $\{0, \dots, n - 1\}$.
- `Papers.«arxiv-2406.10019».pairedPerm`, `Papers.«arxiv-2406.10019».pairedPermMatrix`:
  the paired channel-shuffle permutation $\sigma^{\mathrm{paired}}_{(k, n)}$.

## Source correspondence

- Section 3 (`\label{sec:gs}`), Definition (`arxiv.tex:191-197`): `InGSClass`, `InGSClassDim`.
- Section 5.1, Definition (`\label{def:perm}`, `arxiv.tex:372-377`): `transposePerm`,
  `transposePermMatrix`.
- Appendix F (`\label{appendix:gs_soc}`, `arxiv.tex:831-833`): `pairedPerm`, `pairedPermMatrix`.
-/

public section

namespace Papers.arxiv_2406_10019

open scoped Matrix

/-! ### Block-Index Equivalence and Block-Diagonal / Extraction Operations -/

section BlockIndexing

/-- Equivalence between `(Fin b × Fin k)` (local offset `loc`, block index `blk`) and
`Fin (k * b)` in row-major block order `blk * b + loc`. -/
def blockProdEquiv (k b : ℕ) : Fin b × Fin k ≃ Fin (k * b) :=
  (Equiv.prodComm (Fin b) (Fin k)).trans finProdFinEquiv

theorem blockProdEquiv_def (k b : ℕ) :
    blockProdEquiv k b = (Equiv.prodComm (Fin b) (Fin k)).trans finProdFinEquiv := by rfl

@[simp]
theorem blockProdEquiv_apply_val (k b : ℕ) (p : Fin b × Fin k) :
    (blockProdEquiv k b p).1 = p.2.1 * b + p.1.1 := by
  simp [blockProdEquiv, finProdFinEquiv]
  ring

@[simp]
theorem blockProdEquiv_symm_fst_val (k b : ℕ) (idx : Fin (k * b)) :
    ((blockProdEquiv k b).symm idx).1.1 = idx.1 % b := by rfl

@[simp]
theorem blockProdEquiv_symm_snd_val (k b : ℕ) (idx : Fin (k * b)) :
    ((blockProdEquiv k b).symm idx).2.1 = idx.1 / b := by rfl

theorem blockProdEquiv_symm_apply {k b : ℕ} (idx : Fin (k * b)) (hb : 0 < b) :
    (blockProdEquiv k b).symm idx =
      (⟨idx.1 % b, Nat.mod_lt _ hb⟩,
        ⟨idx.1 / b, Nat.div_lt_of_lt_mul (mul_comm k b ▸ idx.2)⟩) := by
  ext <;> simp

/-- Embeds `k` blocks `B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ` along the diagonal of a
`(k * b₁) × (k * b₂)` real matrix, using `Matrix.blockDiagonal` reindexed by `blockProdEquiv`. -/
def blockDiagMatrix {k b₁ b₂ : ℕ} (B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ) :
    Matrix (Fin (k * b₁)) (Fin (k * b₂)) ℝ :=
  (Matrix.blockDiagonal B).reindex (blockProdEquiv k b₁) (blockProdEquiv k b₂)

theorem blockDiagMatrix_def {k b₁ b₂ : ℕ} (B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ) :
    blockDiagMatrix B =
      (Matrix.blockDiagonal B).reindex (blockProdEquiv k b₁) (blockProdEquiv k b₂) := by rfl

@[simp]
theorem blockDiagMatrix_apply {k b₁ b₂ : ℕ} (B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ)
    (i : Fin (k * b₁)) (j : Fin (k * b₂)) :
    blockDiagMatrix B i j =
      if ((blockProdEquiv k b₁).symm i).2 = ((blockProdEquiv k b₂).symm j).2 then
        B ((blockProdEquiv k b₁).symm i).2
          ((blockProdEquiv k b₁).symm i).1 ((blockProdEquiv k b₂).symm j).1
      else 0 := by
  simp [blockDiagMatrix, Matrix.blockDiagonal_apply]

theorem blockDiagMatrix_apply_eq {k b₁ b₂ : ℕ} (B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ)
    (blk : Fin k) (r : Fin b₁) (c : Fin b₂) :
    blockDiagMatrix B (blockProdEquiv k b₁ (r, blk)) (blockProdEquiv k b₂ (c, blk)) =
      B blk r c := by
  simp [blockDiagMatrix]

theorem blockDiagMatrix_apply_ne {k b₁ b₂ : ℕ} (B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ)
    (blk₁ blk₂ : Fin k) (r : Fin b₁) (c : Fin b₂) (h : blk₁ ≠ blk₂) :
    blockDiagMatrix B (blockProdEquiv k b₁ (r, blk₁)) (blockProdEquiv k b₂ (c, blk₂)) = 0 := by
  rw [blockDiagMatrix_apply]
  simp [h]

@[simp]
theorem blockDiagMatrix_transpose {k b₁ b₂ : ℕ} (B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ) :
    (blockDiagMatrix B)ᵀ = blockDiagMatrix fun i ↦ (B i)ᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, blockDiagMatrix_apply]
  split_ifs with h₁ h₂ h₂
  · simp [h₁]
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · rfl

@[simp]
theorem blockDiagMatrix_one {k b : ℕ} :
    blockDiagMatrix (fun _ : Fin k ↦ (1 : Matrix (Fin b) (Fin b) ℝ)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · rw [Matrix.one_apply_ne hij, blockDiagMatrix_apply]
    split_ifs with hblk
    · have hfst : ((blockProdEquiv k b).symm i).1 ≠ ((blockProdEquiv k b).symm j).1 := by
        intro h1
        exact hij ((blockProdEquiv k b).symm.injective (Prod.ext h1 hblk))
      simp [Matrix.one_apply_ne hfst]
    · rfl

theorem blockDiagMatrix_mul {k b₁ b₂ b₃ : ℕ}
    (B₁ : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ)
    (B₂ : Fin k → Matrix (Fin b₂) (Fin b₃) ℝ) :
    blockDiagMatrix B₁ * blockDiagMatrix B₂ = blockDiagMatrix fun i ↦ B₁ i * B₂ i := by
  rw [blockDiagMatrix_def, blockDiagMatrix_def, blockDiagMatrix_def]
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv (M := Matrix.blockDiagonal B₁) (N := Matrix.blockDiagonal B₂)
    (e₂ := (blockProdEquiv k b₂).symm)]
  rw [← Matrix.blockDiagonal_mul]

/-- If every square block `B i` lies in `Matrix.orthogonalGroup (Fin b) ℝ`, then
`blockDiagMatrix B` lies in `Matrix.orthogonalGroup (Fin (k * b)) ℝ`. -/
theorem blockDiagMatrix_mem_orthogonalGroup {k b : ℕ}
    {B : Fin k → Matrix (Fin b) (Fin b) ℝ}
    (hB : ∀ i : Fin k, B i ∈ Matrix.orthogonalGroup (Fin b) ℝ) :
    blockDiagMatrix B ∈ Matrix.orthogonalGroup (Fin (k * b)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, blockDiagMatrix_transpose, blockDiagMatrix_mul]
  have h1 : (fun i : Fin k ↦ B i * (B i)ᵀ) = fun _ ↦ 1 := by
    funext i
    exact (Matrix.mem_orthogonalGroup_iff _ ℝ).mp (hB i)
  rw [h1, blockDiagMatrix_one]

/-- Extracts the `(i, j)`-th `b₁ × b₂` block of a `(k₁ * b₁) × (k₂ * b₂)` matrix. -/
def extractBlock {k₁ k₂ b₁ b₂ : ℕ} (A : Matrix (Fin (k₁ * b₁)) (Fin (k₂ * b₂)) ℝ)
    (i : Fin k₁) (j : Fin k₂) : Matrix (Fin b₁) (Fin b₂) ℝ :=
  Matrix.of fun r c ↦ A (blockProdEquiv k₁ b₁ (r, i)) (blockProdEquiv k₂ b₂ (c, j))

theorem extractBlock_def {k₁ k₂ b₁ b₂ : ℕ} (A : Matrix (Fin (k₁ * b₁)) (Fin (k₂ * b₂)) ℝ)
    (i : Fin k₁) (j : Fin k₂) :
    extractBlock A i j =
      Matrix.of fun r c ↦ A (blockProdEquiv k₁ b₁ (r, i)) (blockProdEquiv k₂ b₂ (c, j)) := by rfl

@[simp]
theorem extractBlock_apply {k₁ k₂ b₁ b₂ : ℕ} (A : Matrix (Fin (k₁ * b₁)) (Fin (k₂ * b₂)) ℝ)
    (i : Fin k₁) (j : Fin k₂) (r : Fin b₁) (c : Fin b₂) :
    extractBlock A i j r c =
      A (blockProdEquiv k₁ b₁ (r, i)) (blockProdEquiv k₂ b₂ (c, j)) := by rfl

theorem extractBlock_ext_iff {k₁ k₂ b₁ b₂ : ℕ}
    {A B : Matrix (Fin (k₁ * b₁)) (Fin (k₂ * b₂)) ℝ} :
    A = B ↔ ∀ i j, extractBlock A i j = extractBlock B i j := by
  constructor
  · rintro rfl _ _; rfl
  · intro h
    ext p q
    have h1 := congrFun (congrFun (h ((blockProdEquiv k₁ b₁).symm p).2
      ((blockProdEquiv k₂ b₂).symm q).2) ((blockProdEquiv k₁ b₁).symm p).1)
      ((blockProdEquiv k₂ b₂).symm q).1
    simpa [extractBlock_apply] using h1

@[simp]
theorem extractBlock_zero {k₁ k₂ b₁ b₂ : ℕ} (i : Fin k₁) (j : Fin k₂) :
    extractBlock (0 : Matrix (Fin (k₁ * b₁)) (Fin (k₂ * b₂)) ℝ) i j = 0 := by rfl

@[simp]
theorem extractBlock_add {k₁ k₂ b₁ b₂ : ℕ}
    (A B : Matrix (Fin (k₁ * b₁)) (Fin (k₂ * b₂)) ℝ) (i : Fin k₁) (j : Fin k₂) :
    extractBlock (A + B) i j = extractBlock A i j + extractBlock B i j := by rfl

@[simp]
theorem extractBlock_sub {k₁ k₂ b₁ b₂ : ℕ}
    (A B : Matrix (Fin (k₁ * b₁)) (Fin (k₂ * b₂)) ℝ) (i : Fin k₁) (j : Fin k₂) :
    extractBlock (A - B) i j = extractBlock A i j - extractBlock B i j := by rfl

@[simp]
theorem extractBlock_smul {k₁ k₂ b₁ b₂ : ℕ} (c : ℝ)
    (A : Matrix (Fin (k₁ * b₁)) (Fin (k₂ * b₂)) ℝ) (i : Fin k₁) (j : Fin k₂) :
    extractBlock (c • A) i j = c • extractBlock A i j := by rfl

@[simp]
theorem extractBlock_transpose {k₁ k₂ b₁ b₂ : ℕ}
    (A : Matrix (Fin (k₁ * b₁)) (Fin (k₂ * b₂)) ℝ) (j : Fin k₂) (i : Fin k₁) :
    extractBlock Aᵀ j i = (extractBlock A i j)ᵀ := by rfl

@[simp]
theorem extractBlock_blockDiagMatrix_eq {k b₁ b₂ : ℕ}
    (B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ) (i : Fin k) :
    extractBlock (blockDiagMatrix B) i i = B i := by
  ext r c
  simp [extractBlock_apply]

theorem extractBlock_blockDiagMatrix_ne {k b₁ b₂ : ℕ}
    (B : Fin k → Matrix (Fin b₁) (Fin b₂) ℝ) {i j : Fin k} (hij : i ≠ j) :
    extractBlock (blockDiagMatrix B) i j = 0 := by
  ext r c
  rw [extractBlock_apply, blockDiagMatrix_apply_ne B i j r c hij, Matrix.zero_apply]

theorem extractBlock_mul {k₁ k₂ k₃ b₁ b₂ b₃ : ℕ}
    (A : Matrix (Fin (k₁ * b₁)) (Fin (k₂ * b₂)) ℝ)
    (B : Matrix (Fin (k₂ * b₂)) (Fin (k₃ * b₃)) ℝ)
    (i : Fin k₁) (j : Fin k₃) :
    extractBlock (A * B) i j = ∑ m : Fin k₂, extractBlock A i m * extractBlock B m j := by
  ext r c
  simp only [extractBlock_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [← (blockProdEquiv k₂ b₂).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]

theorem extractBlock_one_eq {k b : ℕ} (i : Fin k) :
    extractBlock (1 : Matrix (Fin (k * b)) (Fin (k * b)) ℝ) i i = 1 := by
  ext r c
  simp [extractBlock_apply, Matrix.one_apply]

theorem extractBlock_one_ne {k b : ℕ} {i j : Fin k} (hij : i ≠ j) :
    extractBlock (1 : Matrix (Fin (k * b)) (Fin (k * b)) ℝ) i j = 0 := by
  ext r c
  have hne : blockProdEquiv k b (r, i) ≠ blockProdEquiv k b (c, j) := by
    intro h
    exact hij (congrArg Prod.snd ((blockProdEquiv k b).injective h))
  rw [extractBlock_apply, Matrix.one_apply_ne hne, Matrix.zero_apply]

end BlockIndexing

/-! ### Permutation Matrices (`permMat`) -/

section PermMat

/-- Permutation matrix `permMat σ` sending basis vector `e_j` to `e_{σ j}`, i.e. having `1` at
entry `(σ j, j)` and `0` elsewhere. Equal to `(σ.permMatrix ℝ)ᵀ`. -/
def permMat {s : ℕ} (σ : Equiv.Perm (Fin s)) : Matrix (Fin s) (Fin s) ℝ :=
  (σ.permMatrix ℝ)ᵀ

theorem permMat_def {s : ℕ} (σ : Equiv.Perm (Fin s)) :
    permMat σ = (σ.permMatrix ℝ)ᵀ := by rfl

private lemma permMatrix_apply_eq {s : ℕ} (σ : Equiv.Perm (Fin s)) (j i : Fin s) :
    Equiv.Perm.permMatrix ℝ σ j i = if σ j = i then 1 else 0 := by
  have h := congrFun (Matrix.permMatrix_mulVec (R := ℝ) σ (v := Pi.single i (1 : ℝ))) j
  rw [Matrix.mulVec_single, Function.comp_apply, Pi.single_apply] at h
  simpa only [MulOpposite.op_one, one_smul, Matrix.col_apply] using h

@[simp]
theorem permMat_apply {s : ℕ} (σ : Equiv.Perm (Fin s)) (i j : Fin s) :
    permMat σ i j = if i = σ j then 1 else 0 := by
  rw [permMat_def, Matrix.transpose_apply, permMatrix_apply_eq]
  simp only [eq_comm]

@[simp]
theorem permMat_one {s : ℕ} : permMat (1 : Equiv.Perm (Fin s)) = 1 := by
  ext i j
  rw [permMat_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

@[simp]
theorem permMat_refl {s : ℕ} : permMat (Equiv.refl (Fin s)) = 1 :=
  permMat_one

@[simp]
theorem permMat_transpose {s : ℕ} (σ : Equiv.Perm (Fin s)) :
    (permMat σ)ᵀ = permMat σ⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, permMat_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso; apply h₂; rw [h₁]; simp
  · exfalso; apply h₁; rw [h₂]; simp
  · rfl

@[simp]
theorem permMat_mul {s : ℕ} (σ τ : Equiv.Perm (Fin s)) :
    permMat (σ * τ) = permMat σ * permMat τ := by
  ext i j
  rw [permMat_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single (τ j)]
  · by_cases hi : i = σ (τ j) <;> simp [hi]
  · intro k _ hk
    by_cases hk2 : k = τ j
    · exact absurd hk2 hk
    · simp [permMat_apply, hk2]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permMat_mulVec {s : ℕ} (σ : Equiv.Perm (Fin s)) (v : Fin s → ℝ) (i : Fin s) :
    (permMat σ *ᵥ v) i = v (σ⁻¹ i) := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · simp
  · intro j _ hj
    have hne : i ≠ σ j := fun h ↦ hj (by rw [h]; simp)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permMat_mul_eq {s n : ℕ} (σ : Equiv.Perm (Fin s)) (A : Matrix (Fin s) (Fin n) ℝ) :
    permMat σ * A = Matrix.of fun i j ↦ A (σ⁻¹ i) j := by
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ⁻¹ i)]
  · simp
  · intro k _ hk
    have hne : i ≠ σ k := fun h ↦ hk (by rw [h]; simp)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul_permMat_eq {m s : ℕ} (A : Matrix (Fin m) (Fin s) ℝ) (σ : Equiv.Perm (Fin s)) :
    A * permMat σ = Matrix.of fun i j ↦ A i (σ j) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem permMat_mem_orthogonalGroup {s : ℕ} (σ : Equiv.Perm (Fin s)) :
    permMat σ ∈ Matrix.orthogonalGroup (Fin s) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, permMat_transpose, ← permMat_mul, mul_inv_cancel,
    permMat_one]

theorem permMat_isPermutationMatrix {s : ℕ} (σ : Equiv.Perm (Fin s)) :
    (permMat σ).IsPermutationMatrix := by
  rw [Matrix.isPermutationMatrix_def]
  refine ⟨σ⁻¹, ?_⟩
  ext i j
  rw [permMat_apply, permMatrix_apply_eq]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exfalso; apply h₂; rw [h₁]; simp
  · exfalso; apply h₁; rw [← h₂]; simp
  · rfl

theorem isPermutationMatrix_iff_exists_permMat {s : ℕ} (P : Matrix (Fin s) (Fin s) ℝ) :
    P.IsPermutationMatrix ↔ ∃ σ : Equiv.Perm (Fin s), P = permMat σ := by
  rw [Matrix.isPermutationMatrix_def]
  constructor
  · rintro ⟨τ, rfl⟩
    refine ⟨τ⁻¹, ?_⟩
    ext i j
    rw [permMat_apply, permMatrix_apply_eq]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exfalso; apply h₂; rw [← h₁]; simp
    · exfalso; apply h₁; rw [h₂]; simp
    · rfl
  · rintro ⟨σ, rfl⟩
    exact ((Matrix.isPermutationMatrix_def _).mp (permMat_isPermutationMatrix σ))

end PermMat

/-! ### Frobenius Norm Invariance and Block Decomposition -/

section FrobeniusHelpers

open scoped Matrix.Norms.Frobenius

theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  have hdef := Matrix.frobenius_norm_def A
  have hnonneg : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [hdef, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
  norm_num [Real.norm_eq_abs, sq_abs]

private lemma isOrthonormalCols_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U ∈ Matrix.orthogonalGroup n ℝ) :
    U.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU)

theorem frobenius_norm_mul_of_mem_orthogonalGroup_left {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n]
    {U : Matrix m m ℝ} (hU : U ∈ Matrix.orthogonalGroup m ℝ) (A : Matrix m n ℝ) :
    ‖U * A‖ = ‖A‖ :=
  (isOrthonormalCols_of_mem_orthogonalGroup hU).frobenius_norm_mul_left_eq A

theorem frobenius_norm_mul_of_mem_orthogonalGroup_right {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {V : Matrix n n ℝ} (hV : V ∈ Matrix.orthogonalGroup n ℝ) :
    ‖A * V‖ = ‖A‖ := by
  have hVt : Vᵀ ∈ Matrix.orthogonalGroup n ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hV
  simpa only [Matrix.transpose_transpose] using
    (isOrthonormalCols_of_mem_orthogonalGroup hVt).frobenius_norm_mul_transpose_right A

theorem frobenius_norm_sq_eq_sum_extractBlock {k₁ k₂ b₁ b₂ : ℕ}
    (A : Matrix (Fin (k₁ * b₁)) (Fin (k₂ * b₂)) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin k₁, ∑ j : Fin k₂, ‖extractBlock A i j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  rw [← (blockProdEquiv k₁ b₁).sum_comp]
  simp_rw [← (blockProdEquiv k₂ b₂).sum_comp]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc ∑ r : Fin b₁, ∑ c : Fin b₂, ∑ j : Fin k₂,
        A (blockProdEquiv k₁ b₁ (r, i)) (blockProdEquiv k₂ b₂ (c, j)) ^ 2
      = ∑ r : Fin b₁, ∑ j : Fin k₂, ∑ c : Fin b₂,
          A (blockProdEquiv k₁ b₁ (r, i)) (blockProdEquiv k₂ b₂ (c, j)) ^ 2 := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ j : Fin k₂, ∑ r : Fin b₁, ∑ c : Fin b₂,
          A (blockProdEquiv k₁ b₁ (r, i)) (blockProdEquiv k₂ b₂ (c, j)) ^ 2 := by
        rw [Finset.sum_comm]
    _ = ∑ j : Fin k₂, ‖extractBlock A i j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [frobenius_norm_sq_eq_sum_sq]
        rfl

end FrobeniusHelpers

/-! ### The Group-and-Shuffle Matrix Class $\mathcal{GS}(P_L, P, P_R)$ -/

section GSClass

/-- Dimension-indexed predicate asserting that `A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ`
belongs to the Group-and-Shuffle class $\mathcal{GS}(P_L, P, P_R)$ with `kL` left blocks of size
`bL₁ × bL₂` and `kR` right blocks of size `bR₁ × bR₂` satisfying `kL * bL₂ = kR * bR₁`. -/
def InGSClass (kL kR bL₁ bL₂ bR₁ bR₂ : ℕ) (hs : kL * bL₂ = kR * bR₁)
    (P_L : Matrix (Fin (kL * bL₁)) (Fin (kL * bL₁)) ℝ)
    (P : Matrix (Fin (kL * bL₂)) (Fin (kL * bL₂)) ℝ)
    (P_R : Matrix (Fin (kR * bR₂)) (Fin (kR * bR₂)) ℝ)
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ) : Prop :=
  P_L.IsPermutationMatrix ∧ P.IsPermutationMatrix ∧ P_R.IsPermutationMatrix ∧
  ∃ (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
    (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ),
    A = P_L * (blockDiagMatrix L * P * (blockDiagMatrix R).submatrix (Fin.cast hs) id) * P_R

theorem inGSClass_def (kL kR bL₁ bL₂ bR₁ bR₂ : ℕ) (hs : kL * bL₂ = kR * bR₁)
    (P_L : Matrix (Fin (kL * bL₁)) (Fin (kL * bL₁)) ℝ)
    (P : Matrix (Fin (kL * bL₂)) (Fin (kL * bL₂)) ℝ)
    (P_R : Matrix (Fin (kR * bR₂)) (Fin (kR * bR₂)) ℝ)
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ) :
    InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs P_L P P_R A ↔
      P_L.IsPermutationMatrix ∧ P.IsPermutationMatrix ∧ P_R.IsPermutationMatrix ∧
      ∃ (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
        (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ),
        A = P_L * (blockDiagMatrix L * P * (blockDiagMatrix R).submatrix (Fin.cast hs) id) *
          P_R := by
  rfl

/-- General `m × n` matrix predicate matching Definition 3.1 (`arxiv.tex:191-197`) with explicit
dimension identities `bL₂ * kL = s = bR₁ * kR`, `bL₁ * kL = m`, `bR₂ * kR = n`. -/
def InGSClassDim (m n s kL kR bL₁ bL₂ bR₁ bR₂ : ℕ)
    (hm : bL₁ * kL = m) (hsL : bL₂ * kL = s) (hsR : bR₁ * kR = s) (hn : bR₂ * kR = n)
    (P_L : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin s) (Fin s) ℝ)
    (P_R : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  let hm' : m = kL * bL₁ := by rw [← hm, mul_comm]
  let hs' : s = kL * bL₂ := by rw [← hsL, mul_comm]
  let hn' : n = kR * bR₂ := by rw [← hn, mul_comm]
  let hs : kL * bL₂ = kR * bR₁ := by rw [mul_comm kL bL₂, hsL, ← hsR, mul_comm]
  InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs
    (P_L.reindex (finCongr hm') (finCongr hm'))
    (P.reindex (finCongr hs') (finCongr hs'))
    (P_R.reindex (finCongr hn') (finCongr hn'))
    (A.reindex (finCongr hm') (finCongr hn'))

theorem inGSClassDim_def (m n s kL kR bL₁ bL₂ bR₁ bR₂ : ℕ)
    (hm : bL₁ * kL = m) (hsL : bL₂ * kL = s) (hsR : bR₁ * kR = s) (hn : bR₂ * kR = n)
    (P_L : Matrix (Fin m) (Fin m) ℝ)
    (P : Matrix (Fin s) (Fin s) ℝ)
    (P_R : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    InGSClassDim m n s kL kR bL₁ bL₂ bR₁ bR₂ hm hsL hsR hn P_L P P_R A ↔
      let hm' : m = kL * bL₁ := by rw [← hm, mul_comm]
      let hs' : s = kL * bL₂ := by rw [← hsL, mul_comm]
      let hn' : n = kR * bR₂ := by rw [← hn, mul_comm]
      let hs : kL * bL₂ = kR * bR₁ := by rw [mul_comm kL bL₂, hsL, ← hsR, mul_comm]
      InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs
        (P_L.reindex (finCongr hm') (finCongr hm'))
        (P.reindex (finCongr hs') (finCongr hs'))
        (P_R.reindex (finCongr hn') (finCongr hn'))
        (A.reindex (finCongr hm') (finCongr hn')) := by rfl

/-- Evaluates a Group-and-Shuffle matrix given outer/inner permutations `σL, σ, σR` and block
families `L, R`. -/
def gsMatrix {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σL : Equiv.Perm (Fin (kL * bL₁)))
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (σR : Equiv.Perm (Fin (kR * bR₂)))
    (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
    (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ) :
    Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ :=
  permMat σL * (blockDiagMatrix L * permMat σ * (blockDiagMatrix R).submatrix (Fin.cast hs) id) *
    permMat σR

theorem gsMatrix_def {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σL : Equiv.Perm (Fin (kL * bL₁)))
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (σR : Equiv.Perm (Fin (kR * bR₂)))
    (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
    (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ) :
    gsMatrix hs σL σ σR L R =
      permMat σL *
        (blockDiagMatrix L * permMat σ * (blockDiagMatrix R).submatrix (Fin.cast hs) id) *
        permMat σR := by rfl

theorem gsMatrix_mem_inGSClass {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σL : Equiv.Perm (Fin (kL * bL₁)))
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (σR : Equiv.Perm (Fin (kR * bR₂)))
    (L : Fin kL → Matrix (Fin bL₁) (Fin bL₂) ℝ)
    (R : Fin kR → Matrix (Fin bR₁) (Fin bR₂) ℝ) :
    InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs (permMat σL) (permMat σ) (permMat σR)
      (gsMatrix hs σL σ σR L R) :=
  ⟨permMat_isPermutationMatrix σL, permMat_isPermutationMatrix σ,
    permMat_isPermutationMatrix σR, L, R, rfl⟩

theorem inGSClass_iff_exists_gsMatrix {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σL : Equiv.Perm (Fin (kL * bL₁)))
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (σR : Equiv.Perm (Fin (kR * bR₂)))
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ) :
    InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs (permMat σL) (permMat σ) (permMat σR) A ↔
      ∃ L R, A = gsMatrix hs σL σ σR L R := by
  rw [inGSClass_def]
  exact ⟨fun ⟨_, _, _, L, R, hA⟩ ↦ ⟨L, R, hA⟩,
    fun ⟨L, R, hA⟩ ↦ ⟨permMat_isPermutationMatrix σL, permMat_isPermutationMatrix σ,
      permMat_isPermutationMatrix σR, L, R, hA⟩⟩

theorem inGSClass_perm_reduction {kL kR bL₁ bL₂ bR₁ bR₂ : ℕ} (hs : kL * bL₂ = kR * bR₁)
    (σL : Equiv.Perm (Fin (kL * bL₁)))
    (σ : Equiv.Perm (Fin (kL * bL₂)))
    (σR : Equiv.Perm (Fin (kR * bR₂)))
    (A : Matrix (Fin (kL * bL₁)) (Fin (kR * bR₂)) ℝ) :
    InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs (permMat σL) (permMat σ) (permMat σR) A ↔
      InGSClass kL kR bL₁ bL₂ bR₁ bR₂ hs 1 (permMat σ) 1
        ((permMat σL)ᵀ * A * (permMat σR)ᵀ) := by
  rw [inGSClass_iff_exists_gsMatrix, ← permMat_one, ← permMat_one,
    inGSClass_iff_exists_gsMatrix]
  constructor
  · rintro ⟨L, R, rfl⟩
    refine ⟨L, R, ?_⟩
    simp only [gsMatrix_def, permMat_one, Matrix.one_mul, Matrix.mul_one, permMat_transpose]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← permMat_mul, inv_mul_cancel, permMat_one,
      Matrix.one_mul, Matrix.mul_assoc, ← permMat_mul, mul_inv_cancel, permMat_one, Matrix.mul_one]
  · rintro ⟨L, R, hA⟩
    refine ⟨L, R, ?_⟩
    simp only [gsMatrix_def, permMat_one, Matrix.one_mul, Matrix.mul_one] at hA
    calc A = permMat σL * ((permMat σL)ᵀ * A * (permMat σR)ᵀ) * permMat σR := by
            simp only [permMat_transpose, ← Matrix.mul_assoc, ← permMat_mul, mul_inv_cancel,
              permMat_one, Matrix.one_mul]
            rw [Matrix.mul_assoc A, ← permMat_mul, inv_mul_cancel, permMat_one, Matrix.mul_one]
      _ = permMat σL *
            (blockDiagMatrix L * permMat σ * (blockDiagMatrix R).submatrix (Fin.cast hs) id) *
            permMat σR := by rw [hA]

end GSClass

/-! ### Transpose Permutation $P_{(k, n)}$ and Paired Permutation -/

section TransposeAndPairedPerm

private lemma transposePerm_lt {k q : ℕ} (hk : 0 < k) (i : Fin (k * q)) :
    i.1 % k * (k * q / k) + i.1 / k < k * q := by
  have hdiv : i.1 / k < q := Nat.div_lt_of_lt_mul i.2
  have hmod : i.1 % k < k := Nat.mod_lt _ hk
  have hq_eq : k * q / k = q := Nat.mul_div_right q hk
  rw [hq_eq]
  nlinarith

private lemma transposePerm_inv_fn {k q : ℕ} (i : Fin (k * q)) :
    let j := i.1 % k * q + i.1 / k
    j % q * k + j / q = i.1 := by
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq0' : q = 0 := by omega
    subst hq0'
    exact Fin.elim0 i
  have hdiv : i.1 / k < q := Nat.div_lt_of_lt_mul i.2
  dsimp only
  have hdiv_j : (i.1 % k * q + i.1 / k) / q = i.1 % k := by
    rw [mul_comm, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt hdiv, add_zero]
  have hmod_j : (i.1 % k * q + i.1 / k) % q = i.1 / k := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hdiv]
  rw [hmod_j, hdiv_j, mul_comm, Nat.div_add_mod]

/-- Transpose permutation $\sigma_{(k, n)}(i) = (i \bmod k) \cdot (n / k) + \lfloor i / k \rfloor$
on `Fin n` (Definition `def:perm`, `arxiv.tex:372-377`). -/
def transposePerm (k n : ℕ) (hk : 0 < k) (hdvd : k ∣ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨i.1 % k * (n / k) + i.1 / k, by
    rcases hdvd with ⟨q, hq⟩
    subst hq
    exact transposePerm_lt hk i⟩
  invFun j := ⟨j.1 % (n / k) * k + j.1 / (n / k), by
    rcases hdvd with ⟨q, hq⟩
    subst hq
    have hq_eq : k * q / k = q := Nat.mul_div_right q hk
    rw [hq_eq]
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq0' : q = 0 := by omega
      subst hq0'
      exact Fin.elim0 j
    have hj : j.1 < q * k := mul_comm k q ▸ j.2
    have hdiv : j.1 / q < k := Nat.div_lt_of_lt_mul hj
    have hmod : j.1 % q < q := Nat.mod_lt _ hq_pos
    nlinarith⟩
  left_inv i := by
    rcases hdvd with ⟨q, hq⟩
    subst hq
    apply Fin.ext
    dsimp only
    rw [Nat.mul_div_right q hk]
    exact transposePerm_inv_fn i
  right_inv j := by
    rcases hdvd with ⟨q, hq⟩
    subst hq
    apply Fin.ext
    dsimp only
    rw [Nat.mul_div_right q hk]
    exact transposePerm_inv_fn (⟨j.1, mul_comm k q ▸ j.2⟩ : Fin (q * k))

@[simp]
theorem transposePerm_apply_val {k n : ℕ} (hk : 0 < k) (hdvd : k ∣ n) (i : Fin n) :
    (transposePerm k n hk hdvd i).1 = i.1 % k * (n / k) + i.1 / k := by
  simp [transposePerm]

theorem transposePerm_symm_apply_val {k n : ℕ} (hk : 0 < k) (hdvd : k ∣ n) (j : Fin n) :
    ((transposePerm k n hk hdvd).symm j).1 = j.1 % (n / k) * k + j.1 / (n / k) := by
  simp [transposePerm]

theorem transposePerm_div_block {b r : ℕ} (hb : 0 < b) (hr : 0 < r) (i : Fin (b * r)) :
    (transposePerm r (b * r) hr ⟨b, mul_comm b r⟩ i).1 / b = i.1 % r := by
  rw [transposePerm_apply_val]
  have hbr : b * r / r = b := Nat.mul_div_left b hr
  rw [hbr]
  have hi : i.1 < r * b := mul_comm b r ▸ i.2
  have hdiv : i.1 / r < b := Nat.div_lt_of_lt_mul hi
  rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hdiv, add_zero]

/-- Transpose permutation matrix $P_{(k, n)}$ corresponding to `transposePerm`. -/
def transposePermMatrix (k n : ℕ) (hk : 0 < k) (hdvd : k ∣ n) :
    Matrix (Fin n) (Fin n) ℝ :=
  permMat (transposePerm k n hk hdvd)

theorem transposePermMatrix_def (k n : ℕ) (hk : 0 < k) (hdvd : k ∣ n) :
    transposePermMatrix k n hk hdvd = permMat (transposePerm k n hk hdvd) := by rfl

theorem transposePermMatrix_isPermutationMatrix (k n : ℕ) (hk : 0 < k) (hdvd : k ∣ n) :
    (transposePermMatrix k n hk hdvd).IsPermutationMatrix :=
  permMat_isPermutationMatrix _

theorem transposePermMatrix_mem_orthogonalGroup (k n : ℕ) (hk : 0 < k) (hdvd : k ∣ n) :
    transposePermMatrix k n hk hdvd ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  permMat_mem_orthogonalGroup _

/-- Concrete verification of Figure 3 (`fig:perm_example`, `arxiv.tex:381-395`) for
$P_{(k, 12)}$, $k \in \{3, 4, 6, 2\}$. -/
theorem perm_example_twelve :
    (∀ i : Fin 12,
      (transposePerm 3 12 (by decide) ⟨4, by decide⟩ i).1 = i.1 % 3 * 4 + i.1 / 3) ∧
    (∀ i : Fin 12,
      (transposePerm 4 12 (by decide) ⟨3, by decide⟩ i).1 = i.1 % 4 * 3 + i.1 / 4) ∧
    (∀ i : Fin 12,
      (transposePerm 6 12 (by decide) ⟨2, by decide⟩ i).1 = i.1 % 6 * 2 + i.1 / 6) ∧
    (∀ i : Fin 12,
      (transposePerm 2 12 (by decide) ⟨6, by decide⟩ i).1 = i.1 % 2 * 6 + i.1 / 2) :=
  ⟨fun i ↦ by simp, fun i ↦ by simp, fun i ↦ by simp, fun i ↦ by simp⟩

private lemma pairedPerm_lt {k q : ℕ} (hk : 0 < k) (i : Fin (2 * k * q)) :
    (i.1 / 2 % k) * (2 * q) + 2 * (i.1 / (2 * k)) + i.1 % 2 < 2 * k * q := by
  have hmod : i.1 / 2 % k < k := Nat.mod_lt _ hk
  have hq : i.1 / (2 * k) < q := Nat.div_lt_of_lt_mul i.2
  have h2 : i.1 % 2 < 2 := Nat.mod_lt _ (by decide)
  nlinarith

private lemma pairedPerm_inv_fn {k q : ℕ} (i : Fin (2 * k * q)) :
    let j := (i.1 / 2 % k) * (2 * q) + 2 * (i.1 / (2 * k)) + i.1 % 2
    2 * k * (j % (2 * q) / 2) + 2 * (j / (2 * q)) + j % 2 = i.1 := by
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq0' : q = 0 := by omega
    subst hq0'
    exact Fin.elim0 i
  dsimp only
  set r := i.1 / 2 % k
  set m := i.1 / (2 * k)
  set p := i.1 % 2
  have hm : m < q := Nat.div_lt_of_lt_mul i.2
  have hp : p < 2 := Nat.mod_lt _ (by decide)
  have hinner : 2 * m + p < 2 * q := by omega
  have hdiv : (r * (2 * q) + 2 * m + p) / (2 * q) = r := by
    rw [add_assoc, mul_comm r (2 * q), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hinner,
      add_zero]
  have hmod : (r * (2 * q) + 2 * m + p) % (2 * q) = 2 * m + p := by
    rw [add_assoc, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hinner]
  have hpar : (r * (2 * q) + 2 * m + p) % 2 = p := by
    rw [show r * (2 * q) + 2 * m + p = 2 * (r * q + m) + p by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  have hhalf : (2 * m + p) / 2 = m := by
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hp, add_zero]
  rw [hmod, hhalf, hdiv, hpar]
  have hi2 : i.1 / 2 = k * m + r := by
    have hdiv2 : i.1 / 2 / k = m := Nat.div_div_eq_div_mul _ _ _
    have hdm := (Nat.div_add_mod (i.1 / 2) k).symm
    rwa [hdiv2] at hdm
  have hi' : i.1 = 2 * (i.1 / 2) + p := (Nat.div_add_mod i.1 2).symm
  rw [hi2] at hi'
  linarith

private lemma pairedPerm_right_inv_fn {k q : ℕ} (hk : 0 < k) (j : Fin (2 * k * q)) :
    let i := 2 * k * (j.1 % (2 * q) / 2) + 2 * (j.1 / (2 * q)) + j.1 % 2
    (i / 2 % k) * (2 * q) + 2 * (i / (2 * k)) + i % 2 = j.1 := by
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq0' : q = 0 := by omega
    subst hq0'
    exact Fin.elim0 j
  dsimp only
  set r := j.1 / (2 * q)
  set m := j.1 % (2 * q) / 2
  set p := j.1 % 2
  have hj_lt : j.1 < (2 * q) * k := by linarith [j.2]
  have hr : r < k := Nat.div_lt_of_lt_mul hj_lt
  have hp : p < 2 := Nat.mod_lt _ (by decide)
  have hdiv2 : (2 * k * m + 2 * r + p) / 2 = k * m + r := by
    rw [show 2 * k * m + 2 * r + p = 2 * (k * m + r) + p by ring,
      Nat.mul_add_div (by decide), Nat.div_eq_of_lt hp, add_zero]
  have hmod2 : (2 * k * m + 2 * r + p) % 2 = p := by
    rw [show 2 * k * m + 2 * r + p = 2 * (k * m + r) + p by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  have hdiv2k : (2 * k * m + 2 * r + p) / (2 * k) = m := by
    have hrem : 2 * r + p < 2 * k := by omega
    rw [add_assoc, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem, add_zero]
  have hmodk : (k * m + r) % k = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [hdiv2, hmodk, hdiv2k, hmod2]
  have hj_rem : j.1 % (2 * q) = 2 * m + p := by
    have hp_eq : j.1 % (2 * q) % 2 = p := by
      have hdiv2q : 2 ∣ 2 * q := ⟨q, rfl⟩
      exact Nat.mod_mod_of_dvd j.1 hdiv2q
    calc j.1 % (2 * q) = 2 * (j.1 % (2 * q) / 2) + j.1 % (2 * q) % 2 :=
          (Nat.div_add_mod _ 2).symm
      _ = 2 * m + p := by rw [hp_eq]
  have hj : j.1 = 2 * q * r + j.1 % (2 * q) := (Nat.div_add_mod j.1 (2 * q)).symm
  rw [hj_rem] at hj
  linarith

/-- Paired channel-shuffle permutation
$\sigma^{\mathrm{paired}}_{(k, n)}(i) = (\lfloor i / 2 \rfloor \bmod k) \cdot (n / k) +
2 \cdot \lfloor i / (2k) \rfloor + (i \bmod 2)$ on `Fin n` when `2 * k ∣ n`
(Appendix F, `arxiv.tex:831-833`). -/
def pairedPerm (k n : ℕ) (hk : 0 < k) (hdvd : 2 * k ∣ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 / 2 % k) * (n / k) + 2 * (i.1 / (2 * k)) + i.1 % 2, by
    rcases hdvd with ⟨q, hq⟩
    subst hq
    have hnk : 2 * k * q / k = 2 * q := by
      rw [show 2 * k * q = k * (2 * q) by ring, Nat.mul_div_right _ hk]
    rw [hnk]
    exact pairedPerm_lt hk i⟩
  invFun j := ⟨2 * k * (j.1 % (n / k) / 2) + 2 * (j.1 / (n / k)) + j.1 % 2, by
    rcases hdvd with ⟨q, hq⟩
    subst hq
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq0' : q = 0 := by omega
      subst hq0'
      exact Fin.elim0 j
    have hnk : 2 * k * q / k = 2 * q := by
      rw [show 2 * k * q = k * (2 * q) by ring, Nat.mul_div_right _ hk]
    rw [hnk]
    have hmod2q : j.1 % (2 * q) < 2 * q := Nat.mod_lt _ (by positivity)
    have hdiv2 : j.1 % (2 * q) / 2 < q := by omega
    have hj_lt : j.1 < (2 * q) * k := by linarith [j.2]
    have hdiv_r : j.1 / (2 * q) < k := Nat.div_lt_of_lt_mul hj_lt
    have hp : j.1 % 2 < 2 := Nat.mod_lt _ (by decide)
    nlinarith⟩
  left_inv i := by
    rcases hdvd with ⟨q, hq⟩
    subst hq
    apply Fin.ext
    dsimp only
    have hnk : 2 * k * q / k = 2 * q := by
      rw [show 2 * k * q = k * (2 * q) by ring, Nat.mul_div_right _ hk]
    rw [hnk]
    exact pairedPerm_inv_fn i
  right_inv j := by
    rcases hdvd with ⟨q, hq⟩
    subst hq
    apply Fin.ext
    dsimp only
    have hnk : 2 * k * q / k = 2 * q := by
      rw [show 2 * k * q = k * (2 * q) by ring, Nat.mul_div_right _ hk]
    rw [hnk]
    exact pairedPerm_right_inv_fn hk j

@[simp]
theorem pairedPerm_apply_val {k n : ℕ} (hk : 0 < k) (hdvd : 2 * k ∣ n) (i : Fin n) :
    (pairedPerm k n hk hdvd i).1 =
      (i.1 / 2 % k) * (n / k) + 2 * (i.1 / (2 * k)) + i.1 % 2 := by
  simp [pairedPerm]

/-- Paired permutation matrix corresponding to `pairedPerm`. -/
def pairedPermMatrix (k n : ℕ) (hk : 0 < k) (hdvd : 2 * k ∣ n) :
    Matrix (Fin n) (Fin n) ℝ :=
  permMat (pairedPerm k n hk hdvd)

theorem pairedPermMatrix_def (k n : ℕ) (hk : 0 < k) (hdvd : 2 * k ∣ n) :
    pairedPermMatrix k n hk hdvd = permMat (pairedPerm k n hk hdvd) := by rfl

theorem pairedPermMatrix_isPermutationMatrix (k n : ℕ) (hk : 0 < k) (hdvd : 2 * k ∣ n) :
    (pairedPermMatrix k n hk hdvd).IsPermutationMatrix :=
  permMat_isPermutationMatrix _

theorem pairedPermMatrix_mem_orthogonalGroup (k n : ℕ) (hk : 0 < k) (hdvd : 2 * k ∣ n) :
    pairedPermMatrix k n hk hdvd ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  permMat_mem_orthogonalGroup _

end TransposeAndPairedPerm

end Papers.arxiv_2406_10019
