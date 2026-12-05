module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Patwardhan, Martin Frank, Jonas
   Kusch, "Asymptotic-preserving and energy stable dynamical low-rank approximation for thermal
   radiative transfer equations", arXiv:2402.16746v1, https://arxiv.org/abs/2402.16746v1, DOI:
   https://doi.org/10.1137/24M1646303. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16746.FixedRankBUG
public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Rank-Adaptive Augmented BUG Integrator: Asymptotic Preservation and Energy Stability

Formalizes the modified rank-adaptive augmented BUG integrator (`arXiv:2402.16746`, Sec. 4.2,
App. B): auxiliary matrix identity, AP diffusion limit, and linear energy stability.

## Main declarations
- `colJoin`, `colLeft`, `colRight`, `blockDiagFin`, `isUnitaryCols_iff_isOrthonormalCols`,
  `exists_augmented_basis_qr`, `exists_angular_augmented_basis_qr`,
  `exists_spatial_augmented_basis_qr`
- `AugmentedBUGTruncation`, `exists_augmentedBUG_truncation`,
  `exists_augmentedBUG_truncation_minimal` (`main.tex:751-801`), `augmentedBugSInit`,
  `augmentedBugSInit_transpose_typo_impossible`, `augmentedBugGridMicro`, `augmentedBugAdvecS`,
  `IsAugmentedBUGStep`, `augmentedBug_aux1`, `AugmentedBUGTruncation.aux1`
- `isUnit_gram_add_smul_one`, `augmentedBug_eq_diffusion_at_zero`,
  `tendsto_augmentedBug_diffusion_limit` (`theorem:APraBUG`),
  `augmentedBug_truncation_norm_le`, `augmentedBug_truncation_ap_dot_eq`,
  `augmentedBug_init_norm_le`, `augmentedBug_linear_energy_stable` (`theorem:raBUGMacMicEnStab`)

## Source correspondence

- `main.tex`: Sec. 4.2 (`eq:raBUGeq1`–`eq:aBUGeq9`,
  `\label{lemma:APraBUGAux1}`, `\label{theorem:APraBUG}`, `\label{theorem:raBUGMacMicEnStab}`),
  App. B (`\label{appendix:ProofAPraBUGAux1}`).

## Source discrepancies

- (`main.tex:747`) `M̂ᵀ Sⁿ N̂ᵀ` with `M̂, N̂ ∈ ℝ^{(2r+1)×r}` is invalid unless `2r+1 = r`;
  valid projection is `augmentedBugSInit = M̂ Sⁿ N̂ᵀ`.
- (`main.tex:753-758`) `K̂^{ap}` is col `0` of `X̂^{n+1} Ŝ^{n+1}`, and `V̂^{ap} = ‖b‖⁻¹ b`
  (agreeing up to `-‖b‖` at `ε = 0`).
-/

public section

namespace Papers.arxiv_2402_16746

open scoped Matrix
open Filter

/-! ### 1. Matrix Column Split/Join, Block-Diagonal Calculus, and Orthonormality -/

/-- Over `ℝ`, unitary columns (`Qᴴ * Q = 1`) coincide with orthonormal columns (`Qᵀ * Q = 1`). -/
theorem isUnitaryCols_iff_isOrthonormalCols {m n : Type*} [Fintype m] [DecidableEq n]
    (Q : Matrix m n ℝ) : Q.IsUnitaryCols ↔ Q.IsOrthonormalCols := by
  rw [Matrix.isUnitaryCols_iff, Matrix.isOrthonormalCols_iff,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Horizontal block concatenation `[A, B]` of a `p × a` matrix and a `p × b` matrix. -/
def colJoin {p a b : ℕ} (A : Matrix (Fin p) (Fin a) ℝ) (B : Matrix (Fin p) (Fin b) ℝ) :
    Matrix (Fin p) (Fin (a + b)) ℝ :=
  Matrix.of fun i j ↦ if h : j.1 < a then A i ⟨j.1, h⟩ else B i ⟨j.1 - a, by omega⟩
/-- Definitional expansion of `colJoin`. -/
theorem colJoin_def {p a b : ℕ} (A : Matrix (Fin p) (Fin a) ℝ) (B : Matrix (Fin p) (Fin b) ℝ) :
    colJoin A B =
      Matrix.of fun i j ↦ if h : j.1 < a then A i ⟨j.1, h⟩ else B i ⟨j.1 - a, by omega⟩ := (rfl)
/-- Entrywise evaluation of `colJoin`. -/
@[simp] theorem colJoin_apply {p a b : ℕ} (A : Matrix (Fin p) (Fin a) ℝ)
    (B : Matrix (Fin p) (Fin b) ℝ) (i : Fin p) (j : Fin (a + b)) :
    colJoin A B i j = if h : j.1 < a then A i ⟨j.1, h⟩ else B i ⟨j.1 - a, by omega⟩ := (rfl)
/-- Leading `a` columns of a `p × (a + b)` matrix. -/
def colLeft {p a b : ℕ} (M : Matrix (Fin p) (Fin (a + b)) ℝ) : Matrix (Fin p) (Fin a) ℝ :=
  Matrix.of fun i j ↦ M i ⟨j.1, by omega⟩
/-- Definitional expansion of `colLeft`. -/
theorem colLeft_def {p a b : ℕ} (M : Matrix (Fin p) (Fin (a + b)) ℝ) :
    colLeft M = Matrix.of fun i j ↦ M i ⟨j.1, by omega⟩ := (rfl)
/-- Entrywise evaluation of `colLeft`. -/
@[simp] theorem colLeft_apply {p a b : ℕ} (M : Matrix (Fin p) (Fin (a + b)) ℝ)
    (i : Fin p) (j : Fin a) : colLeft M i j = M i ⟨j.1, by omega⟩ := (rfl)
/-- Trailing `b` columns of a `p × (a + b)` matrix. -/
def colRight {p a b : ℕ} (M : Matrix (Fin p) (Fin (a + b)) ℝ) : Matrix (Fin p) (Fin b) ℝ :=
  Matrix.of fun i j ↦ M i ⟨a + j.1, by omega⟩
/-- Definitional expansion of `colRight`. -/
theorem colRight_def {p a b : ℕ} (M : Matrix (Fin p) (Fin (a + b)) ℝ) :
    colRight M = Matrix.of fun i j ↦ M i ⟨a + j.1, by omega⟩ := (rfl)
/-- Entrywise evaluation of `colRight`. -/
@[simp] theorem colRight_apply {p a b : ℕ} (M : Matrix (Fin p) (Fin (a + b)) ℝ)
    (i : Fin p) (j : Fin b) : colRight M i j = M i ⟨a + j.1, by omega⟩ := (rfl)
/-- Rectangular block-diagonal matrix `diag(A, B)` of shape `(a₁ + b₁) × (a₂ + b₂)`. -/
def blockDiagFin {a₁ a₂ b₁ b₂ : ℕ} (A : Matrix (Fin a₁) (Fin a₂) ℝ)
    (B : Matrix (Fin b₁) (Fin b₂) ℝ) : Matrix (Fin (a₁ + b₁)) (Fin (a₂ + b₂)) ℝ :=
  Matrix.of fun i j ↦ if hi : i.1 < a₁ then if hj : j.1 < a₂ then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if hj : j.1 < a₂ then 0 else B ⟨i.1 - a₁, by omega⟩ ⟨j.1 - a₂, by omega⟩
/-- Definitional expansion of `blockDiagFin`. -/
theorem blockDiagFin_def {a₁ a₂ b₁ b₂ : ℕ} (A : Matrix (Fin a₁) (Fin a₂) ℝ)
    (B : Matrix (Fin b₁) (Fin b₂) ℝ) : blockDiagFin A B = Matrix.of fun i j ↦
      if hi : i.1 < a₁ then if hj : j.1 < a₂ then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if hj : j.1 < a₂ then 0 else B ⟨i.1 - a₁, by omega⟩ ⟨j.1 - a₂, by omega⟩ := (rfl)
/-- Entrywise evaluation of `blockDiagFin`. -/
@[simp] theorem blockDiagFin_apply {a₁ a₂ b₁ b₂ : ℕ} (A : Matrix (Fin a₁) (Fin a₂) ℝ)
    (B : Matrix (Fin b₁) (Fin b₂) ℝ) (i : Fin (a₁ + b₁)) (j : Fin (a₂ + b₂)) :
    blockDiagFin A B i j =
      if hi : i.1 < a₁ then if hj : j.1 < a₂ then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if hj : j.1 < a₂ then 0 else B ⟨i.1 - a₁, by omega⟩ ⟨j.1 - a₂, by omega⟩ := (rfl)

private lemma fin_not_lt_add (a k : ℕ) : ¬ a + k < a := by omega
private lemma sum_fin_add_split {a b : ℕ} (f : Fin (a + b) → ℝ) : (∑ k : Fin (a + b), f k) =
    (∑ i : Fin a, f ⟨i.1, by omega⟩) + (∑ j : Fin b, f ⟨a + j.1, by omega⟩) := by
  rw [← Equiv.sum_comp finSumFinEquiv f, Fintype.sum_sum_type]; congr 1

/-- Extracting left columns after `colJoin`. -/
@[simp] theorem colLeft_colJoin {p a b : ℕ} (A : Matrix (Fin p) (Fin a) ℝ)
    (B : Matrix (Fin p) (Fin b) ℝ) : colLeft (colJoin A B) = A := by ext i j; simp [j.isLt]
/-- Extracting right columns after `colJoin`. -/
@[simp] theorem colRight_colJoin {p a b : ℕ} (A : Matrix (Fin p) (Fin a) ℝ)
    (B : Matrix (Fin p) (Fin b) ℝ) : colRight (colJoin A B) = B := by
  ext i j; simp [fin_not_lt_add a j.1]
/-- Reconstructing `M` by joining its left and right column blocks. -/
@[simp] theorem colJoin_colLeft_colRight {p a b : ℕ} (M : Matrix (Fin p) (Fin (a + b)) ℝ) :
    colJoin (colLeft M) (colRight M) = M := by
  ext i j; simp only [colJoin_apply]; split_ifs with h
  exacts [rfl, by simp [Nat.add_sub_of_le (Nat.le_of_not_lt h)]]
/-- Left matrix multiplication distributes over `colJoin`. -/
theorem mul_colJoin {p q a b : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) (A : Matrix (Fin q) (Fin a) ℝ)
    (B : Matrix (Fin q) (Fin b) ℝ) : M * colJoin A B = colJoin (M * A) (M * B) := by
  ext i j; by_cases h : j.1 < a <;> simp [Matrix.mul_apply, h]
/-- Right multiplication of `[A, B]` by `diag(P, Q)` yields `[A * P, B * Q]`. -/
theorem colJoin_mul_blockDiagFin {p a₁ a₂ b₁ b₂ : ℕ} (A : Matrix (Fin p) (Fin a₁) ℝ)
    (B : Matrix (Fin p) (Fin b₁) ℝ) (P : Matrix (Fin a₁) (Fin a₂) ℝ)
    (Q : Matrix (Fin b₁) (Fin b₂) ℝ) :
    colJoin A B * blockDiagFin P Q = colJoin (A * P) (B * Q) := by
  ext i j; rw [Matrix.mul_apply, sum_fin_add_split, colJoin_apply]
  by_cases hj : j.1 < a₂ <;> simp [hj, Matrix.mul_apply]
/-- Action of `[A, B]` on a concatenated vector `Fin.append u v`. -/
theorem colJoin_mulVec_append {p a b : ℕ} (A : Matrix (Fin p) (Fin a) ℝ)
    (B : Matrix (Fin p) (Fin b) ℝ) (u : Fin a → ℝ) (v : Fin b → ℝ) :
    colJoin A B *ᵥ Fin.append u v = A *ᵥ u + B *ᵥ v := by
  ext i; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, sum_fin_add_split]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · simp only [colJoin_apply, k.isLt, ↓reduceDIte]; exact congrArg _ (Fin.append_left u v k)
  · simp only [colJoin_apply, fin_not_lt_add a k.1, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact congrArg _ (Fin.append_right u v k)
/-- Outer product identity `[A, B] * [C, D]ᵀ = A * Cᵀ + B * Dᵀ`. -/
theorem colJoin_mul_colJoin_transpose {p q a b : ℕ} (A : Matrix (Fin p) (Fin a) ℝ)
    (B : Matrix (Fin p) (Fin b) ℝ) (C : Matrix (Fin q) (Fin a) ℝ)
    (D : Matrix (Fin q) (Fin b) ℝ) : colJoin A B * (colJoin C D)ᵀ = A * Cᵀ + B * Dᵀ := by
  ext i j; simp [Matrix.mul_apply, Matrix.transpose_apply, sum_fin_add_split]
/-- Block-diagonal matrix multiplication `diag(A, B) * diag(C, D) = diag(A * C, B * D)`. -/
theorem blockDiagFin_mul {a₁ a₂ a₃ b₁ b₂ b₃ : ℕ} (A : Matrix (Fin a₁) (Fin a₂) ℝ)
    (B : Matrix (Fin b₁) (Fin b₂) ℝ) (C : Matrix (Fin a₂) (Fin a₃) ℝ)
    (D : Matrix (Fin b₂) (Fin b₃) ℝ) :
    blockDiagFin A B * blockDiagFin C D = blockDiagFin (A * C) (B * D) := by
  ext i j; rw [Matrix.mul_apply, sum_fin_add_split, blockDiagFin_apply]
  by_cases hi : i.1 < a₁ <;> by_cases hj : j.1 < a₃ <;> simp [hi, hj, Matrix.mul_apply]
/-- Transpose of `blockDiagFin`. -/
@[simp] theorem blockDiagFin_transpose {a₁ a₂ b₁ b₂ : ℕ} (A : Matrix (Fin a₁) (Fin a₂) ℝ)
    (B : Matrix (Fin b₁) (Fin b₂) ℝ) : (blockDiagFin A B)ᵀ = blockDiagFin Aᵀ Bᵀ := by
  ext i j; by_cases hi : i.1 < a₂ <;> by_cases hj : j.1 < a₁ <;> simp [hi, hj]
/-- Identity block-diagonal matrix `diag(1, 1) = 1`. -/
@[simp] theorem blockDiagFin_one {a b : ℕ} :
    blockDiagFin (1 : Matrix (Fin a) (Fin a) ℝ) (1 : Matrix (Fin b) (Fin b) ℝ) = 1 := by
  ext i j; simp only [blockDiagFin_apply, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

private lemma blockDiagFin_isUnit_inv {a b : ℕ} {A : Matrix (Fin a) (Fin a) ℝ}
    {B : Matrix (Fin b) (Fin b) ℝ} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (blockDiagFin A B) ∧ (blockDiagFin A B)⁻¹ = blockDiagFin A⁻¹ B⁻¹ := by
  have hAd := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBd := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hmul : blockDiagFin A B * blockDiagFin A⁻¹ B⁻¹ = 1 := by
    simp [blockDiagFin_mul, Matrix.mul_nonsing_inv _ hAd, Matrix.mul_nonsing_inv _ hBd]
  have hU : IsUnit (blockDiagFin A B) := ⟨⟨blockDiagFin A B, blockDiagFin A⁻¹ B⁻¹, hmul, by
    simp [blockDiagFin_mul, Matrix.nonsing_inv_mul _ hAd, Matrix.nonsing_inv_mul _ hBd]⟩, rfl⟩
  let _ := hU.invertible; exact ⟨hU, Matrix.inv_eq_right_inv hmul⟩

/-- Left column block of an orthonormal-column matrix has orthonormal columns. -/
theorem isOrthonormalCols_colLeft {p a b : ℕ} {M : Matrix (Fin p) (Fin (a + b)) ℝ}
    (hM : M.IsOrthonormalCols) : (colLeft M).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hM ⊢; ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
    congrFun (congrFun hM ⟨i.1, by omega⟩) ⟨j.1, by omega⟩
/-- Right column block of an orthonormal-column matrix has orthonormal columns. -/
theorem isOrthonormalCols_colRight {p a b : ℕ} {M : Matrix (Fin p) (Fin (a + b)) ℝ}
    (hM : M.IsOrthonormalCols) : (colRight M).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hM ⊢; ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
    congrFun (congrFun hM ⟨a + i.1, by omega⟩) ⟨a + j.1, by omega⟩
/-- Left and right column blocks of an orthonormal-column matrix are mutually orthogonal. -/
theorem colLeft_transpose_mul_colRight {p a b : ℕ} {M : Matrix (Fin p) (Fin (a + b)) ℝ}
    (hM : M.IsOrthonormalCols) : (colLeft M)ᵀ * colRight M = 0 := by
  rw [Matrix.isOrthonormalCols_iff] at hM; ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, show i.1 ≠ a + j.1 by omega] using
    congrFun (congrFun hM ⟨i.1, by omega⟩) ⟨a + j.1, by omega⟩
/-- Joining two mutually orthogonal orthonormal-column matrices yields orthonormal columns. -/
theorem isOrthonormalCols_colJoin {p a b : ℕ} {A : Matrix (Fin p) (Fin a) ℝ}
    {B : Matrix (Fin p) (Fin b) ℝ} (hA : A.IsOrthonormalCols) (hB : B.IsOrthonormalCols)
    (horth : Aᵀ * B = 0) : (colJoin A B).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hA hB ⊢
  have horth' : Bᵀ * A = 0 := by rw [← Matrix.transpose_zero, ← horth]; simp
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, colJoin_apply]
  by_cases hi : i.1 < a <;> by_cases hj : j.1 < a
  · simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, hi, hj] using
      congrFun (congrFun hA ⟨i.1, hi⟩) ⟨j.1, hj⟩
  · simpa [Matrix.mul_apply, show i ≠ j from fun h ↦ hj (h ▸ hi), hi, hj] using
      congrFun (congrFun horth ⟨i.1, hi⟩) ⟨j.1 - a, by omega⟩
  · simpa [Matrix.mul_apply, show i ≠ j from fun h ↦ hi (h ▸ hj), hi, hj] using
      congrFun (congrFun horth' ⟨i.1 - a, by omega⟩) ⟨j.1, hj⟩
  · simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, hi, hj,
      show i.1 - a = j.1 - a ↔ i = j from by rw [Fin.ext_iff]; omega] using
      congrFun (congrFun hB ⟨i.1 - a, by omega⟩) ⟨j.1 - a, by omega⟩
/-- Selecting a leading prefix of columns preserves `IsOrthonormalCols`. -/
theorem isOrthonormalCols_submatrix_castLE {m n k : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (hkn : k ≤ n) :
    (Q.submatrix id (Fin.castLE hkn)).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hQ ⊢; ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hkn).eq_iff] using
    congrFun (congrFun hQ (Fin.castLE hkn i)) (Fin.castLE hkn j)
/-- Replacing `colRight Vhat` by `colRight Vhat * What` preserves `IsOrthonormalCols`. -/
theorem isOrthonormalCols_colJoin_trunc {N a b c : ℕ} {Vhat : Matrix (Fin N) (Fin (a + b)) ℝ}
    {What : Matrix (Fin b) (Fin c) ℝ} (hVhat : Vhat.IsOrthonormalCols)
    (hWhat : What.IsOrthonormalCols) :
    (colJoin (colLeft Vhat) (colRight Vhat * What)).IsOrthonormalCols :=
  isOrthonormalCols_colJoin (isOrthonormalCols_colLeft hVhat)
    ((isOrthonormalCols_colRight hVhat).mul hWhat)
    (by rw [← Matrix.mul_assoc, colLeft_transpose_mul_colRight hVhat, Matrix.zero_mul])

private lemma trace_transpose_mul_eq_sum {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * B).trace = ∑ i : Fin m, ∑ j : Fin n, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm
private lemma sum_sq_mul_of_isOrthonormalCols_left {m r n : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (M : Matrix (Fin r) (Fin n) ℝ) :
    ∑ i : Fin m, ∑ j : Fin n, (U * M) i j ^ 2 = ∑ a : Fin r, ∑ j : Fin n, M a j ^ 2 := by
  simpa only [trace_transpose_mul_eq_sum, ← sq] using congrArg Matrix.trace
    (hU.transpose_mul_self_mul M)
private lemma sum_sq_mul_transpose_of_isOrthonormalCols_right {m n r : ℕ}
    (M : Matrix (Fin m) (Fin r) ℝ) {V : Matrix (Fin n) (Fin r) ℝ} (hV : V.IsOrthonormalCols) :
    ∑ i : Fin m, ∑ j : Fin n, (M * Vᵀ) i j ^ 2 = ∑ i : Fin m, ∑ a : Fin r, M i a ^ 2 := by
  simpa only [trace_transpose_mul_eq_sum, ← sq] using show ((M * Vᵀ)ᵀ * (M * Vᵀ)).trace =
      (Mᵀ * M).trace by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.trace_mul_comm
      V, Matrix.mul_assoc, Matrix.mul_assoc M, Matrix.isOrthonormalCols_iff.mp hV, Matrix.mul_one]
private lemma sum_sq_colJoin {p a b : ℕ} (A : Matrix (Fin p) (Fin a) ℝ)
    (B : Matrix (Fin p) (Fin b) ℝ) : ∑ i : Fin p, ∑ j : Fin (a + b), (colJoin A B) i j ^ 2 =
      (∑ i : Fin p, ∑ j : Fin a, A i j ^ 2) + (∑ i : Fin p, ∑ j : Fin b, B i j ^ 2) := by
  simp [sum_fin_add_split, Finset.sum_add_distrib]
private lemma abs_entry_le_one_of_isOrthonormalCols {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (i : Fin m) (j : Fin n) : |Q i j| ≤ 1 := by
  have hsum : ∑ l : Fin m, Q l j ^ 2 = 1 := by simpa only [Matrix.mul_apply,
    Matrix.transpose_apply, ← sq] using (by rw [Matrix.isOrthonormalCols_iff.mp hQ,
      Matrix.one_apply_eq] : (Qᵀ * Q) j j = 1)
  exact abs_le_of_sq_le_sq ((Finset.single_le_sum (fun l _ ↦ sq_nonneg (Q l j))
    (Finset.mem_univ i)).trans_eq (hsum.trans (one_pow 2).symm)) zero_le_one

/-! ### 2. Basis Augmentation via Thin QR and Conservative AP Truncation (`L734-808`) -/

/-- **Angular basis augmentation via thin QR**: for `1 + 2 r ≤ N`, `b ≠ 0`, and trailing columns
`M_rest`, thin QR on `[b, M_rest]` produces orthonormal `Vhat` spanning `b` and `M_rest` with
column `0` equal to `(√(b ⬝ᵥ b))⁻¹ • b` and `(colRight Vhat)ᵀ *ᵥ b = 0`. -/
theorem exists_augmented_basis_qr {N r : ℕ} (hN : 1 + 2 * r ≤ N)
    {b : Fin N → ℝ} (hb : b ≠ 0) (M_rest : Matrix (Fin N) (Fin (2 * r)) ℝ) :
    ∃ Vhat : Matrix (Fin N) (Fin (1 + 2 * r)) ℝ, Vhat.IsOrthonormalCols ∧
      Vhat * Vhatᵀ * colJoin (Matrix.of fun i (_ : Fin 1) ↦ b i) M_rest =
        colJoin (Matrix.of fun i (_ : Fin 1) ↦ b i) M_rest ∧
      (fun i ↦ colLeft Vhat i 0) = (Real.sqrt (b ⬝ᵥ b))⁻¹ • b ∧
      (∃ α : ℝ, α ≠ 0 ∧ (fun i ↦ colLeft Vhat i 0) = α • b) ∧ (colRight Vhat)ᵀ *ᵥ b = 0 := by
  let A := colJoin (Matrix.of fun i (_ : Fin 1) ↦ b i) M_rest
  obtain ⟨Vhat, R₁, hVhat_u, hR₁_tri, hR₁_nn, hA, -⟩ := Matrix.exists_thin_qr_factorization hN A
  have hVhat := (isUnitaryCols_iff_isOrthonormalCols Vhat).mp hVhat_u
  have hV_id := Matrix.isOrthonormalCols_iff.mp hVhat
  have hcol0 : b = R₁ 0 0 • (fun i ↦ colLeft Vhat i 0) := funext fun i ↦ by
    have hi := congrFun (congrFun hA i) 0
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) fun k _ hk ↦ by
      rw [hR₁_tri (Fin.pos_iff_ne_zero.mpr hk), mul_zero]] at hi
    simpa [A, mul_comm] using hi
  have hR00_pos : 0 < R₁ 0 0 :=
    lt_of_le_of_ne (hR₁_nn 0) (Ne.symm fun h0 ↦ hb (by rw [hcol0, h0, zero_smul]))
  have hR00_sqrt : R₁ 0 0 = Real.sqrt (b ⬝ᵥ b) := by
    rw [show b ⬝ᵥ b = R₁ 0 0 ^ 2 by
      have hq0 : (fun i ↦ colLeft Vhat i 0) ⬝ᵥ (fun i ↦ colLeft Vhat i 0) = 1 := by
        simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hV_id 0) 0
      rw [hcol0, dotProduct_smul, smul_dotProduct, hq0]; ring, Real.sqrt_sq hR00_pos.le]
  have hunit : (fun i ↦ colLeft Vhat i 0) = (Real.sqrt (b ⬝ᵥ b))⁻¹ • b := funext fun i ↦ by
    rw [← hR00_sqrt]; simp [congrFun hcol0 i, inv_mul_cancel_left₀ hR00_pos.ne']
  refine ⟨Vhat, hVhat, by change Vhat * Vhatᵀ * A = A; rw [hA, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vhatᵀ, hV_id, Matrix.one_mul], hunit,
    ⟨_, hR00_sqrt ▸ inv_ne_zero hR00_pos.ne', hunit⟩, by
      rw [hcol0, Matrix.mulVec_smul]; refine smul_eq_zero_of_right _ (funext fun j ↦ ?_)
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using
        congrFun (congrFun (colLeft_transpose_mul_colRight hVhat) 0) j⟩

/-- **Angular basis augmentation on `[b, L₁, V₀]`**: for `1 + 2 r ≤ N` and `b ≠ 0`, thin QR
produces orthonormal `Vhat` whose column space contains `b`, `L₁`, and `V₀`, with column `0`
equal to `(√(b ⬝ᵥ b))⁻¹ • b` and `(colRight Vhat)ᵀ *ᵥ b = 0`. -/
theorem exists_angular_augmented_basis_qr {N r : ℕ} (hN : 1 + 2 * r ≤ N) {b : Fin N → ℝ}
    (hb : b ≠ 0) (L₁ V₀ : Matrix (Fin N) (Fin r) ℝ) :
    ∃ Vhat : Matrix (Fin N) (Fin (1 + 2 * r)) ℝ, Vhat.IsOrthonormalCols ∧
      (Vhat * Vhatᵀ) *ᵥ b = b ∧ Vhat * Vhatᵀ * L₁ = L₁ ∧ Vhat * Vhatᵀ * V₀ = V₀ ∧
      (fun i ↦ colLeft Vhat i 0) = (Real.sqrt (b ⬝ᵥ b))⁻¹ • b ∧
      (colRight Vhat)ᵀ *ᵥ b = 0 := by
  let M_rest := (colJoin L₁ V₀).submatrix id (finCongr (two_mul r))
  obtain ⟨Vhat, hVhat, hproj, hunit, -, horth⟩ := exists_augmented_basis_qr hN hb M_rest
  have hcol (k : Fin (1 + 2 * r)) (v : Fin N → ℝ)
      (hv : ∀ l, colJoin (Matrix.of fun i (_ : Fin 1) ↦ b i) M_rest l k = v l) :
      (Vhat * Vhatᵀ) *ᵥ v = v := funext fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, hv] using
      congrFun (congrFun hproj i) k
  refine ⟨Vhat, hVhat, hcol 0 b fun l ↦ by simp, Matrix.ext fun i j ↦ congrFun (hcol
      ⟨1 + j.1, by omega⟩ _ fun l ↦ by simp [M_rest, show ¬ 1 + j.1 < 1 by omega, j.isLt]) i,
    Matrix.ext fun i j ↦ congrFun (hcol ⟨1 + (r + j.1), by omega⟩ _ fun l ↦ by
      simp [M_rest, show ¬ 1 + (r + j.1) < 1 by omega, fin_not_lt_add r j.1]) i,
    hunit, horth⟩

/-- **Spatial basis augmentation via thin QR**: for `1 + 2 r ≤ Nx`, thin QR on `[u_ap, K₁, X₀]`
produces orthonormal `Xhat` whose column space contains `u_ap`, `K₁`, and `X₀`. -/
theorem exists_spatial_augmented_basis_qr {Nx r : ℕ} (hNx : 1 + 2 * r ≤ Nx)
    (u_ap : Fin Nx → ℝ) (K₁ X₀ : Matrix (Fin Nx) (Fin r) ℝ) :
    ∃ Xhat : Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ, Xhat.IsOrthonormalCols ∧
      (Xhat * Xhatᵀ) *ᵥ u_ap = u_ap ∧ Xhat * Xhatᵀ * K₁ = K₁ ∧ Xhat * Xhatᵀ * X₀ = X₀ := by
  let A := colJoin (Matrix.of fun i (_ : Fin 1) ↦ u_ap i)
    ((colJoin K₁ X₀).submatrix id (finCongr (two_mul r)))
  obtain ⟨Xhat, R₁, hXhat_u, -, -, hA, -⟩ := Matrix.exists_thin_qr_factorization hNx A
  have hXhat := (isUnitaryCols_iff_isOrthonormalCols Xhat).mp hXhat_u
  have hproj : Xhat * Xhatᵀ * A = A := by
    rw [hA, Matrix.mul_assoc, ← Matrix.mul_assoc Xhatᵀ, Matrix.isOrthonormalCols_iff.mp hXhat,
      Matrix.one_mul]
  have hcol (k : Fin (1 + 2 * r)) (v : Fin Nx → ℝ) (hv : ∀ l, A l k = v l) :
      (Xhat * Xhatᵀ) *ᵥ v = v := funext fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, hv] using
      congrFun (congrFun hproj i) k
  refine ⟨Xhat, hXhat, hcol 0 u_ap fun l ↦ by simp [A], Matrix.ext fun i j ↦ congrFun (hcol
      ⟨1 + j.1, by omega⟩ _ fun l ↦ by simp [A, show ¬ 1 + j.1 < 1 by omega, j.isLt]) i,
    Matrix.ext fun i j ↦ congrFun (hcol ⟨1 + (r + j.1), by omega⟩ _ fun l ↦ by
      simp [A, show ¬ 1 + (r + j.1) < 1 by omega, fin_not_lt_add r j.1]) i⟩

/-- Conservative AP splitting and QR/SVD truncation data for Step 3 (`main.tex:751-801`). -/
structure AugmentedBUGTruncation (Nx N r rStar : ℕ) where
  /-- Positive truncation rank bound `1 ≤ r*` (`main.tex:769`). -/
  hrStar_pos : 1 ≤ rStar
  /-- Truncation rank bound `r* ≤ 2 r` (`main.tex:769`). -/
  hrStar : rStar ≤ 2 * r
  /-- Augmented spatial basis `X̂ ∈ ℝ^{Nx × (1 + 2 r)}`. -/
  Xhat : Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ
  hXhat : Xhat.IsOrthonormalCols
  /-- Augmented angular basis `V̂ ∈ ℝ^{N × (1 + 2 r)}`. -/
  Vhat : Matrix (Fin N) (Fin (1 + 2 * r)) ℝ
  hVhat : Vhat.IsOrthonormalCols
  /-- Augmented coefficient matrix `Ŝ₁` after the Galerkin step. -/
  Shat₁ : Matrix (Fin (1 + 2 * r)) (Fin (1 + 2 * r)) ℝ
  /-- Leading asymptotic-preserving column `K̂^{ap}` of `X̂ * Ŝ₁`. -/
  Khat_ap : Matrix (Fin Nx) (Fin 1) ℝ
  /-- Remaining columns `K̂^{rem}` of `X̂ * Ŝ₁` for SVD truncation. -/
  Khat_rem : Matrix (Fin Nx) (Fin (2 * r)) ℝ
  hSplit : Xhat * Shat₁ = colJoin Khat_ap Khat_rem
  /-- QR orthonormal spatial factor `X̂^{rem}` of `K̂^{rem}`. -/
  Xhat_rem : Matrix (Fin Nx) (Fin (2 * r)) ℝ
  hXhat_rem : Xhat_rem.IsOrthonormalCols
  /-- QR upper-triangular factor `Ŝ^{rem}` of `K̂^{rem}`. -/
  Shat_rem : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ
  hQR_rem : Khat_rem = Xhat_rem * Shat_rem
  /-- Compact SVD factors `(U, s, V)` of `Ŝ^{rem}`. -/
  svd : Matrix.CompactSVD (2 * r) (2 * r) (2 * r)
  hSvd : svd.IsCompactSVD Shat_rem
  /-- Nonincreasing singular-value ordering `σ̂₁ ≥ ⋯ ≥ σ̂_{2r}`. -/
  hSvd_ordered : Antitone svd.s
  /-- User-specified singular-value truncation tolerance `ϑ` (`main.tex:770-771`). -/
  ϑ : ℝ
  /-- Repaired SVD truncation tail bound `√(∑_{i ≥ r*} σ̂_i²) ≤ ϑ` (`main.tex:771, 311`). -/
  hTail : Real.sqrt (∑ i : Fin (2 * r), if rStar ≤ i.1 then svd.s i ^ 2 else 0) ≤ ϑ
  /-- QR orthonormal spatial factor `X^{ap}` of `K̂^{ap}`. -/
  X_ap : Matrix (Fin Nx) (Fin 1) ℝ
  hX_ap : X_ap.IsOrthonormalCols
  /-- `1 × 1` scalar factor `S^{ap}` in `K̂^{ap} = X^{ap} * S^{ap}`. -/
  S_ap : Matrix (Fin 1) (Fin 1) ℝ
  hQR_ap : Khat_ap = X_ap * S_ap
  /-- Final orthonormal spatial basis `X₁` from QR of `[X^{ap}, X^{rem}]`. -/
  X₁ : Matrix (Fin Nx) (Fin (1 + rStar)) ℝ
  hX₁ : X₁.IsOrthonormalCols
  /-- Upper-triangular QR factor `R₂` in `X₁ * R₂ = [X^{ap}, X^{rem}]`. -/
  R₂ : Matrix (Fin (1 + rStar)) (Fin (1 + rStar)) ℝ
  hQR₂ : X₁ * R₂ = colJoin X_ap (Xhat_rem * (svd.U.submatrix id (Fin.castLE hrStar)))

section
namespace AugmentedBUGTruncation
variable {Nx N r rStar : ℕ} (T : AugmentedBUGTruncation Nx N r rStar)
/-- Leading `rStar` left singular vectors `Uhat` of `Shat_rem` (`main.tex:773`). -/
def Uhat : Matrix (Fin (2 * r)) (Fin rStar) ℝ := T.svd.U.submatrix id (Fin.castLE T.hrStar)
/-- Definitional expansion of `AugmentedBUGTruncation.Uhat`. -/
theorem Uhat_def : T.Uhat = T.svd.U.submatrix id (Fin.castLE T.hrStar) := (rfl)
/-- Leading `rStar` right singular vectors `What` of `Shat_rem` (`main.tex:773`). -/
def What : Matrix (Fin (2 * r)) (Fin rStar) ℝ := T.svd.V.submatrix id (Fin.castLE T.hrStar)
/-- Definitional expansion of `AugmentedBUGTruncation.What`. -/
theorem What_def : T.What = T.svd.V.submatrix id (Fin.castLE T.hrStar) := (rfl)
/-- Truncated diagonal singular value matrix `S_rem` (`main.tex:775`). -/
def S_rem : Matrix (Fin rStar) (Fin rStar) ℝ := Matrix.diagonal (T.svd.s ∘ Fin.castLE T.hrStar)
/-- Definitional expansion of `AugmentedBUGTruncation.S_rem`. -/
theorem S_rem_def : T.S_rem = Matrix.diagonal (T.svd.s ∘ Fin.castLE T.hrStar) := (rfl)
/-- Truncated spatial remainder basis `X_rem = Xhat_rem * Uhat` (`main.tex:775`). -/
def X_rem : Matrix (Fin Nx) (Fin rStar) ℝ := T.Xhat_rem * T.Uhat
/-- Definitional expansion of `AugmentedBUGTruncation.X_rem`. -/
theorem X_rem_def : T.X_rem = T.Xhat_rem * T.Uhat := (rfl)
/-- Truncated angular remainder basis `W₁ = colRight Vhat * What` (`main.tex:775`). -/
def W₁ : Matrix (Fin N) (Fin rStar) ℝ := colRight T.Vhat * T.What
/-- Definitional expansion of `AugmentedBUGTruncation.W₁`. -/
theorem W₁_def : T.W₁ = colRight T.Vhat * T.What := (rfl)
/-- Final angular basis `V₁ = colJoin (colLeft Vhat) W₁` (`eq:raBUGeq4`, `main.tex:779`). -/
def V₁ : Matrix (Fin N) (Fin (1 + rStar)) ℝ := colJoin (colLeft T.Vhat) T.W₁
/-- Definitional expansion of `AugmentedBUGTruncation.V₁`. -/
theorem V₁_def : T.V₁ = colJoin (colLeft T.Vhat) T.W₁ := (rfl)
/-- Final coefficient matrix `S₁ = R₂ * blockDiagFin S_ap S_rem` (`eq:raBUGeq7`). -/
def S₁ : Matrix (Fin (1 + rStar)) (Fin (1 + rStar)) ℝ := T.R₂ * blockDiagFin T.S_ap T.S_rem
/-- Definitional expansion of `AugmentedBUGTruncation.S₁`. -/
theorem S₁_def : T.S₁ = T.R₂ * blockDiagFin T.S_ap T.S_rem := (rfl)
/-- Column orthonormality of `T.Uhat`. -/
theorem isOrthonormalCols_Uhat : T.Uhat.IsOrthonormalCols :=
  isOrthonormalCols_submatrix_castLE T.hSvd.1 T.hrStar
/-- Column orthonormality of `T.What`. -/
theorem isOrthonormalCols_What : T.What.IsOrthonormalCols :=
  isOrthonormalCols_submatrix_castLE T.hSvd.2.1 T.hrStar
/-- Ordered thin SVD certificate for `T.Shat_rem`. -/
theorem isOrderedThinSVD : (T.svd.castRank (min_self (2 * r)).symm).IsOrderedThinSVD T.Shat_rem :=
  ⟨T.hSvd.castRank _, fun _ _ h ↦ T.hSvd_ordered h⟩
/-- Column orthonormality of `T.X_rem`. -/
theorem isOrthonormalCols_X_rem : T.X_rem.IsOrthonormalCols :=
  T.hXhat_rem.mul T.isOrthonormalCols_Uhat
/-- Column orthonormality of `T.W₁`. -/
theorem isOrthonormalCols_W₁ : T.W₁.IsOrthonormalCols :=
  (isOrthonormalCols_colRight T.hVhat).mul T.isOrthonormalCols_What
/-- Column orthonormality of the updated angular basis `T.V₁` (`eq:raBUGeq4`). -/
theorem isOrthonormalCols_V₁ : T.V₁.IsOrthonormalCols :=
  isOrthonormalCols_colJoin_trunc T.hVhat T.isOrthonormalCols_What
/-- Truncated splitting `X₁ S₁ V₁ᵀ = Khat_ap (colLeft Vhat)ᵀ + X_rem S_rem W₁ᵀ`. -/
theorem reconstruct_eq :
    T.X₁ * T.S₁ * T.V₁ᵀ = T.Khat_ap * (colLeft T.Vhat)ᵀ + (T.X_rem * T.S_rem) * T.W₁ᵀ := by
  rw [S₁_def, V₁_def, ← Matrix.mul_assoc T.X₁ T.R₂, T.hQR₂, ← Uhat_def, ← X_rem_def,
    colJoin_mul_blockDiagFin, ← T.hQR_ap, colJoin_mul_colJoin_transpose]
end AugmentedBUGTruncation
end

private noncomputable def svdTail {k : ℕ} (s : Fin k → ℝ) (rStar : ℕ) : ℝ :=
  Real.sqrt (∑ i : Fin k, if rStar ≤ i.1 then s i ^ 2 else 0)

private lemma exists_augmentedBUG_truncation_of_bound {Nx N r rStar : ℕ}
    {Xhat : Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ} {Vhat : Matrix (Fin N) (Fin (1 + 2 * r)) ℝ}
    (hXhat : Xhat.IsOrthonormalCols) (hVhat : Vhat.IsOrthonormalCols)
    (Shat₁ : Matrix (Fin (1 + 2 * r)) (Fin (1 + 2 * r)) ℝ) (hrStar_pos : 1 ≤ rStar)
    (hrStar : rStar ≤ 2 * r) (hNrank : 1 + rStar ≤ Nx)
    {Xhat_rem : Matrix (Fin Nx) (Fin (2 * r)) ℝ} (hXrem : Xhat_rem.IsOrthonormalCols)
    {Shat_rem : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ}
    (hQR_rem : colRight (Xhat * Shat₁) = Xhat_rem * Shat_rem)
    {svd : Matrix.CompactSVD (2 * r) (2 * r) (2 * r)} (hSvd : svd.IsCompactSVD Shat_rem)
    (hOrd : Antitone svd.s) (ϑ : ℝ) (hTail : svdTail svd.s rStar ≤ ϑ) :
    ∃ T : AugmentedBUGTruncation Nx N r rStar, T.Xhat = Xhat ∧ T.Vhat = Vhat ∧
      T.Shat₁ = Shat₁ ∧ T.svd = svd ∧ T.ϑ = ϑ := by
  obtain ⟨X_ap, S_ap, hXap_u, -, -, hQR_ap, -⟩ :=
    Matrix.exists_thin_qr_factorization (by omega : 1 ≤ Nx) (colLeft (Xhat * Shat₁))
  obtain ⟨X₁, R₂, hX₁_u, -, -, hQR₂, -⟩ := Matrix.exists_thin_qr_factorization hNrank
    (colJoin X_ap (Xhat_rem * (svd.U.submatrix id (Fin.castLE hrStar))))
  exact ⟨⟨hrStar_pos, hrStar, Xhat, hXhat, Vhat, hVhat, Shat₁, colLeft _, colRight _,
    (colJoin_colLeft_colRight _).symm, Xhat_rem, hXrem, Shat_rem, hQR_rem, svd, hSvd, hOrd, ϑ,
    hTail, X_ap, (isUnitaryCols_iff_isOrthonormalCols _).mp hXap_u, S_ap, hQR_ap, X₁,
    (isUnitaryCols_iff_isOrthonormalCols _).mp hX₁_u, R₂, hQR₂.symm⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- **Existence of conservative AP truncation** (`main.tex:751-801`). -/
theorem exists_augmentedBUG_truncation {Nx N r rStar : ℕ}
    {Xhat : Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ} {Vhat : Matrix (Fin N) (Fin (1 + 2 * r)) ℝ}
    (hXhat : Xhat.IsOrthonormalCols) (hVhat : Vhat.IsOrthonormalCols)
    (Shat₁ : Matrix (Fin (1 + 2 * r)) (Fin (1 + 2 * r)) ℝ) (hr2 : 2 * r ≤ Nx)
    (hrStar_pos : 1 ≤ rStar) (hrStar : rStar ≤ 2 * r) (hNrank : 1 + rStar ≤ Nx) :
    ∃ T : AugmentedBUGTruncation Nx N r rStar,
      T.Xhat = Xhat ∧ T.Vhat = Vhat ∧ T.Shat₁ = Shat₁ := by
  obtain ⟨Xhat_rem, Shat_rem, hXrem_u, -, -, hQR_rem, -⟩ :=
    Matrix.exists_thin_qr_factorization hr2 (colRight (Xhat * Shat₁))
  obtain ⟨D0, hD0⟩ := Matrix.exists_orderedThinSVD Shat_rem
  let svd := D0.castRank (min_self (2 * r))
  obtain ⟨T, hTX, hTV, hTS, -, -⟩ := exists_augmentedBUG_truncation_of_bound hXhat hVhat Shat₁
    hrStar_pos hrStar hNrank ((isUnitaryCols_iff_isOrthonormalCols _).mp hXrem_u) hQR_rem
    (hD0.1.castRank _) (fun _ _ h ↦ hD0.2 h) (svdTail svd.s rStar) le_rfl
  exact ⟨T, hTX, hTV, hTS⟩

/-- **Adaptive rank selection for any user tolerance `ϑ ≥ 0`** (`main.tex:769-772`): selects
the minimal `1 ≤ r* ≤ 2 r` satisfying `√(∑_{i ≥ r*} σ̂_i²) ≤ ϑ`. -/
theorem exists_augmentedBUG_truncation_minimal {Nx N r : ℕ}
    {Xhat : Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ} {Vhat : Matrix (Fin N) (Fin (1 + 2 * r)) ℝ}
    (hXhat : Xhat.IsOrthonormalCols) (hVhat : Vhat.IsOrthonormalCols)
    (Shat₁ : Matrix (Fin (1 + 2 * r)) (Fin (1 + 2 * r)) ℝ)
    (hr : 1 ≤ r) (hr2 : 2 * r ≤ Nx) (hNrank : 1 + 2 * r ≤ Nx) {ϑ : ℝ} (hϑ : 0 ≤ ϑ) :
    ∃ rStar : ℕ, ∃ T : AugmentedBUGTruncation Nx N r rStar,
      T.Xhat = Xhat ∧ T.Vhat = Vhat ∧ T.Shat₁ = Shat₁ ∧ T.ϑ = ϑ ∧
      (∀ r' : ℕ, 1 ≤ r' → r' < rStar →
        ϑ < Real.sqrt (∑ i : Fin (2 * r), if r' ≤ i.1 then T.svd.s i ^ 2 else 0)) := by
  classical
  obtain ⟨Xhat_rem, Shat_rem, hXrem_u, -, -, hQR_rem, -⟩ :=
    Matrix.exists_thin_qr_factorization hr2 (colRight (Xhat * Shat₁))
  obtain ⟨D0, hD0⟩ := Matrix.exists_orderedThinSVD Shat_rem
  let svd := D0.castRank (min_self (2 * r))
  let S := (Finset.Icc 1 (2 * r)).filter fun k ↦ svdTail svd.s k ≤ ϑ
  have hmem : 2 * r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by
    simpa [svdTail, show ∀ i : Fin (2 * r), ¬ 2 * r ≤ i.1 from fun i ↦ by omega] using hϑ⟩
  let rStar := S.min' ⟨2 * r, hmem⟩
  have hr_mem := Finset.mem_filter.mp (Finset.min'_mem S ⟨2 * r, hmem⟩)
  have hIcc := Finset.mem_Icc.mp hr_mem.1
  obtain ⟨T, hTX, hTV, hTS, hTsvd, hTϑ⟩ := exists_augmentedBUG_truncation_of_bound hXhat hVhat
    Shat₁ hIcc.1 hIcc.2 (by omega) ((isUnitaryCols_iff_isOrthonormalCols _).mp hXrem_u) hQR_rem
    (hD0.1.castRank _) (fun _ _ h ↦ hD0.2 h) ϑ hr_mem.2
  refine ⟨rStar, T, hTX, hTV, hTS, hTϑ, fun r' hr1 hrlt ↦ ?_⟩
  have hnmem : r' ∉ S := fun h ↦ absurd (Finset.min'_le S r' h) (not_le_of_gt hrlt)
  rw [Finset.mem_filter, Finset.mem_Icc] at hnmem
  exact lt_of_not_ge fun hle ↦ hnmem ⟨⟨hr1, by omega⟩, by
    dsimp only [svdTail]; rw [hTsvd] at hle; exact hle⟩

/-! ### 3. Repaired Augmented BUG Step Predicate (`IsAugmentedBUGStep`) -/

section
variable {Nx N r : ℕ} (X₀ : Matrix (Fin Nx) (Fin r) ℝ) (V₀ : Matrix (Fin N) (Fin r) ℝ)
  (S₀ : Matrix (Fin r) (Fin r) ℝ) (Xhat : Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ)
  (Vhat : Matrix (Fin N) (Fin (1 + 2 * r)) ℝ)
/-- Repaired Galerkin `S`-step initial condition `S̃ = (Xhatᵀ * X₀) * S₀ * (Vhatᵀ * V₀)ᵀ`. -/
def augmentedBugSInit : Matrix (Fin (1 + 2 * r)) (Fin (1 + 2 * r)) ℝ :=
  (Xhatᵀ * X₀) * S₀ * (Vhatᵀ * V₀)ᵀ
/-- Definitional expansion of `augmentedBugSInit`. -/
theorem augmentedBugSInit_def :
    augmentedBugSInit X₀ V₀ S₀ Xhat Vhat = (Xhatᵀ * X₀) * S₀ * (Vhatᵀ * V₀)ᵀ := (rfl)
/-- Entrywise evaluation of `augmentedBugSInit`. -/
@[simp] theorem augmentedBugSInit_apply (p q : Fin (1 + 2 * r)) :
    augmentedBugSInit X₀ V₀ S₀ Xhat Vhat p q = ((Xhatᵀ * X₀) * S₀ * (Vhatᵀ * V₀)ᵀ) p q := (rfl)
end
/-- **Erratum witness (`main.tex:747`)**: `M̂ᵀ * S₀ * N̂ᵀ` requires `1 + 2 r = r`, impossible. -/
theorem augmentedBugSInit_transpose_typo_impossible (r : ℕ) : 1 + 2 * r ≠ r := by omega

section
variable {Nx N R : ℕ} (X : Matrix (Fin Nx) (Fin R) ℝ) (S : Matrix (Fin R) (Fin R) ℝ)
  (V : Matrix (Fin N) (Fin R) ℝ)
/-- Reconstructed spatial-angular microscopic vector `g_i = (X * S * Vᵀ)_i` on `Fin Nx`. -/
def augmentedBugGridMicro (i : Fin Nx) : Fin N → ℝ := (X * S * Vᵀ) i
/-- Definitional expansion of `augmentedBugGridMicro`. -/
theorem augmentedBugGridMicro_def : augmentedBugGridMicro X S V = fun i ↦ (X * S * Vᵀ) i := (rfl)
/-- Entrywise evaluation of `augmentedBugGridMicro`. -/
@[simp] theorem augmentedBugGridMicro_apply (i : Fin Nx) :
    augmentedBugGridMicro X S V i = (X * S * Vᵀ) i := (rfl)
end

section
variable {N Nx R : ℕ} [NeZero Nx] (dx : ℝ) (X : Matrix (Fin Nx) (Fin R) ℝ)
  (V : Matrix (Fin N) (Fin R) ℝ) (S : Matrix (Fin R) (Fin R) ℝ)
/-- Galerkin upwind advection operator `L_S` on low-rank coefficient matrices (`main.tex:537`). -/
noncomputable def augmentedBugAdvecS : Matrix (Fin R) (Fin R) ℝ :=
  (Xᵀ * Matrix.of (fun i ↦ diffMinus dx X i)) * S * (Vᵀ * fluxMatrixPos N * V) +
    (Xᵀ * Matrix.of (fun i ↦ diffPlus dx X i)) * S * (Vᵀ * fluxMatrixNeg N * V)
/-- Definitional expansion of `augmentedBugAdvecS`. -/
theorem augmentedBugAdvecS_def : augmentedBugAdvecS dx X V S =
    (Xᵀ * Matrix.of (fun i ↦ diffMinus dx X i)) * S * (Vᵀ * fluxMatrixPos N * V) +
      (Xᵀ * Matrix.of (fun i ↦ diffPlus dx X i)) * S * (Vᵀ * fluxMatrixNeg N * V) := (rfl)
/-- Entrywise evaluation of `augmentedBugAdvecS`. -/
@[simp] theorem augmentedBugAdvecS_apply (p q : Fin R) : augmentedBugAdvecS dx X V S p q =
    ((Xᵀ * Matrix.of (fun i ↦ diffMinus dx X i)) * S * (Vᵀ * fluxMatrixPos N * V) +
      (Xᵀ * Matrix.of (fun i ↦ diffPlus dx X i)) * S * (Vᵀ * fluxMatrixNeg N * V)) p q := (rfl)
end

/-- Equivalence of `augmentedBugAdvecS` with projecting `advecOp` onto `(X, V)`. -/
theorem augmentedBugAdvecS_eq_advecOp {N Nx R : ℕ} [NeZero Nx] (dx : ℝ)
    (X : Matrix (Fin Nx) (Fin R) ℝ) (V : Matrix (Fin N) (Fin R) ℝ)
    (S : Matrix (Fin R) (Fin R) ℝ) : augmentedBugAdvecS dx X V S =
      Xᵀ * Matrix.of (fun i ↦ advecOp N dx (augmentedBugGridMicro X S V) i) * V := by
  have hpair (f g : Fin Nx → Fin Nx) (dN : (Fin Nx → Fin N → ℝ) → Fin Nx → Fin N → ℝ)
      (dR : (Fin Nx → Fin R → ℝ) → Fin Nx → Fin R → ℝ)
      (h1 : ∀ i, dN (augmentedBugGridMicro X S V) i = dx⁻¹ • ((X * S * Vᵀ) (f i) -
        (X * S * Vᵀ) (g i))) (h2 : ∀ i, dR X i = dx⁻¹ • (X (f i) - X (g i))) :
      Matrix.of (fun i ↦ dN (augmentedBugGridMicro X S V) i) =
        Matrix.of (fun i ↦ dR X i) * S * Vᵀ := Matrix.ext fun i k ↦ by
    simp only [Matrix.of_apply, congrFun (h1 i) k, h2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  have hm := hpair id (· - 1) _ _ (diffMinus_apply dx _) (diffMinus_apply dx _)
  have hp := hpair (· + 1) id _ _ (diffPlus_apply dx _) (diffPlus_apply dx _)
  rw [show Matrix.of (fun i ↦ advecOp N dx (augmentedBugGridMicro X S V) i) =
      Matrix.of (fun i ↦ diffMinus dx X i) * S * Vᵀ * fluxMatrixPos N +
        Matrix.of (fun i ↦ diffPlus dx X i) * S * Vᵀ * fluxMatrixNeg N by
    ext i k; simp only [Matrix.of_apply, advecOp_apply, Pi.add_apply, Matrix.add_apply,
      ← hm, ← hp, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ ?_
    · rw [← Matrix.transpose_apply (fluxMatrixPos N) k l, fluxMatrixPos_transpose, mul_comm]
    · rw [← Matrix.transpose_apply (fluxMatrixNeg N) k l, fluxMatrixNeg_transpose, mul_comm],
    Matrix.mul_add, Matrix.add_mul, augmentedBugAdvecS_def]; simp only [Matrix.mul_assoc]

section
variable (N Nx r rStar : ℕ) [NeZero Nx] (a c c_ν ε dx dt : ℝ) (σac σaf T₀ h₀ T₁ h₁ Ψ : Fin Nx → ℝ)
  (X₀ : Matrix (Fin Nx) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ) (V₀ : Matrix (Fin N) (Fin r) ℝ)
  (K₁ : Matrix (Fin Nx) (Fin r) ℝ) (L₁ : Matrix (Fin N) (Fin r) ℝ)
  (Xhat : Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ) (Vhat : Matrix (Fin N) (Fin (1 + 2 * r)) ℝ)
  (Shat₁ : Matrix (Fin (1 + 2 * r)) (Fin (1 + 2 * r)) ℝ)
  (T_trunc : AugmentedBUGTruncation Nx N r rStar)

/-- Repaired fully discrete modified rank-adaptive augmented BUG step (`main.tex:734-808`,
`eq:raBUGeq1`–`eq:aBUGeq9`). -/
def IsAugmentedBUGStep : Prop :=
  (X₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ Xhat.IsOrthonormalCols ∧ Vhat.IsOrthonormalCols ∧
    (∀ i : Fin Nx, (ε ^ 2 / c) • (dt⁻¹ • (K₁ i - (X₀ * S₀) i)) +
      ε • fixedRankBugAdvecK N Nx r dx V₀ (X₀ * S₀) i + (faceAvg Ψ i * deltaZero dx (fun j ↦
      a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i) • (V₀ᵀ *ᵥ momentCouplingVec N) =
      (-σaf i) • K₁ i) ∧
    ((ε ^ 2 / c) • (dt⁻¹ • (L₁ - V₀ * S₀ᵀ)) = (-ε) • fixedRankBugAdvecL N Nx r dx X₀ (V₀ * S₀ᵀ) -
      Matrix.vecMulVec (momentCouplingVec N) (X₀ᵀ *ᵥ fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦
      a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i) - L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀)) ∧
    Xhat * Xhatᵀ * X₀ = X₀ ∧ Xhat * Xhatᵀ * K₁ = K₁ ∧ (Xhat * Xhatᵀ) *ᵥ (fun i ↦
    (faceAvg Ψ i / σaf i) * deltaZero dx (fun j ↦ a * c * T₀ j) i) = (fun i ↦ (faceAvg Ψ i /
    σaf i) * deltaZero dx (fun j ↦ a * c * T₀ j) i) ∧ Vhat * Vhatᵀ * V₀ = V₀ ∧
    Vhat * Vhatᵀ * L₁ = L₁ ∧ (Vhat * Vhatᵀ) *ᵥ momentCouplingVec N = momentCouplingVec N ∧
    (colRight Vhat)ᵀ *ᵥ momentCouplingVec N = 0) ∧
  ((ε ^ 2 / (c * dt)) • (Shat₁ - augmentedBugSInit X₀ V₀ S₀ Xhat Vhat) =
    -(ε • augmentedBugAdvecS dx Xhat Vhat (augmentedBugSInit X₀ V₀ S₀ Xhat Vhat)) -
    Matrix.vecMulVec (Xhatᵀ *ᵥ fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i +
    ε ^ 2 * deltaZero dx h₀ i) (Vhatᵀ *ᵥ momentCouplingVec N) -
    (Xhatᵀ * Matrix.diagonal σaf * Xhat) * Shat₁) ∧
  (T_trunc.Xhat = Xhat ∧ T_trunc.Vhat = Vhat ∧ T_trunc.Shat₁ = Shat₁) ∧
  (∀ i : Fin Nx, (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * Ψ i * h₁ i +
    (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx (augmentedBugGridMicro T_trunc.X₁
    T_trunc.S₁ T_trunc.V₁) i) = -σac i * h₁ i) ∧
  (∀ i : Fin Nx, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i)
/-- Definitional expansion of `IsAugmentedBUGStep`. -/
theorem isAugmentedBUGStep_def : IsAugmentedBUGStep N Nx r rStar a c c_ν ε dx dt σac σaf T₀ h₀
    T₁ h₁ Ψ X₀ S₀ V₀ K₁ L₁ Xhat Vhat Shat₁ T_trunc ↔
  (X₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ Xhat.IsOrthonormalCols ∧ Vhat.IsOrthonormalCols ∧
    (∀ i : Fin Nx, (ε ^ 2 / c) • (dt⁻¹ • (K₁ i - (X₀ * S₀) i)) +
      ε • fixedRankBugAdvecK N Nx r dx V₀ (X₀ * S₀) i + (faceAvg Ψ i * deltaZero dx (fun j ↦
      a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i) • (V₀ᵀ *ᵥ momentCouplingVec N) =
      (-σaf i) • K₁ i) ∧
    ((ε ^ 2 / c) • (dt⁻¹ • (L₁ - V₀ * S₀ᵀ)) = (-ε) • fixedRankBugAdvecL N Nx r dx X₀ (V₀ * S₀ᵀ) -
      Matrix.vecMulVec (momentCouplingVec N) (X₀ᵀ *ᵥ fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦
      a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i) - L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀)) ∧
    Xhat * Xhatᵀ * X₀ = X₀ ∧ Xhat * Xhatᵀ * K₁ = K₁ ∧ (Xhat * Xhatᵀ) *ᵥ (fun i ↦
    (faceAvg Ψ i / σaf i) * deltaZero dx (fun j ↦ a * c * T₀ j) i) = (fun i ↦ (faceAvg Ψ i /
    σaf i) * deltaZero dx (fun j ↦ a * c * T₀ j) i) ∧ Vhat * Vhatᵀ * V₀ = V₀ ∧
    Vhat * Vhatᵀ * L₁ = L₁ ∧ (Vhat * Vhatᵀ) *ᵥ momentCouplingVec N = momentCouplingVec N ∧
    (colRight Vhat)ᵀ *ᵥ momentCouplingVec N = 0) ∧
  ((ε ^ 2 / (c * dt)) • (Shat₁ - augmentedBugSInit X₀ V₀ S₀ Xhat Vhat) =
    -(ε • augmentedBugAdvecS dx Xhat Vhat (augmentedBugSInit X₀ V₀ S₀ Xhat Vhat)) -
    Matrix.vecMulVec (Xhatᵀ *ᵥ fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i +
    ε ^ 2 * deltaZero dx h₀ i) (Vhatᵀ *ᵥ momentCouplingVec N) -
    (Xhatᵀ * Matrix.diagonal σaf * Xhat) * Shat₁) ∧
  (T_trunc.Xhat = Xhat ∧ T_trunc.Vhat = Vhat ∧ T_trunc.Shat₁ = Shat₁) ∧
  (∀ i : Fin Nx, (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * Ψ i * h₁ i +
    (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx (augmentedBugGridMicro T_trunc.X₁
    T_trunc.S₁ T_trunc.V₁) i) = -σac i * h₁ i) ∧
  (∀ i : Fin Nx, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i) := Iff.rfl
/-- Simplification equivalence for `IsAugmentedBUGStep`. -/
@[simp] theorem isAugmentedBUGStep_iff : IsAugmentedBUGStep N Nx r rStar a c c_ν ε dx dt σac σaf
    T₀ h₀ T₁ h₁ Ψ X₀ S₀ V₀ K₁ L₁ Xhat Vhat Shat₁ T_trunc ↔
  (X₀.IsOrthonormalCols ∧ V₀.IsOrthonormalCols ∧ Xhat.IsOrthonormalCols ∧ Vhat.IsOrthonormalCols ∧
    (∀ i : Fin Nx, (ε ^ 2 / c) • (dt⁻¹ • (K₁ i - (X₀ * S₀) i)) +
      ε • fixedRankBugAdvecK N Nx r dx V₀ (X₀ * S₀) i + (faceAvg Ψ i * deltaZero dx (fun j ↦
      a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i) • (V₀ᵀ *ᵥ momentCouplingVec N) =
      (-σaf i) • K₁ i) ∧
    ((ε ^ 2 / c) • (dt⁻¹ • (L₁ - V₀ * S₀ᵀ)) = (-ε) • fixedRankBugAdvecL N Nx r dx X₀ (V₀ * S₀ᵀ) -
      Matrix.vecMulVec (momentCouplingVec N) (X₀ᵀ *ᵥ fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦
      a * c * T₀ j) i + ε ^ 2 * deltaZero dx h₀ i) - L₁ * (X₀ᵀ * Matrix.diagonal σaf * X₀)) ∧
    Xhat * Xhatᵀ * X₀ = X₀ ∧ Xhat * Xhatᵀ * K₁ = K₁ ∧ (Xhat * Xhatᵀ) *ᵥ (fun i ↦
    (faceAvg Ψ i / σaf i) * deltaZero dx (fun j ↦ a * c * T₀ j) i) = (fun i ↦ (faceAvg Ψ i /
    σaf i) * deltaZero dx (fun j ↦ a * c * T₀ j) i) ∧ Vhat * Vhatᵀ * V₀ = V₀ ∧
    Vhat * Vhatᵀ * L₁ = L₁ ∧ (Vhat * Vhatᵀ) *ᵥ momentCouplingVec N = momentCouplingVec N ∧
    (colRight Vhat)ᵀ *ᵥ momentCouplingVec N = 0) ∧
  ((ε ^ 2 / (c * dt)) • (Shat₁ - augmentedBugSInit X₀ V₀ S₀ Xhat Vhat) =
    -(ε • augmentedBugAdvecS dx Xhat Vhat (augmentedBugSInit X₀ V₀ S₀ Xhat Vhat)) -
    Matrix.vecMulVec (Xhatᵀ *ᵥ fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i +
    ε ^ 2 * deltaZero dx h₀ i) (Vhatᵀ *ᵥ momentCouplingVec N) -
    (Xhatᵀ * Matrix.diagonal σaf * Xhat) * Shat₁) ∧
  (T_trunc.Xhat = Xhat ∧ T_trunc.Vhat = Vhat ∧ T_trunc.Shat₁ = Shat₁) ∧
  (∀ i : Fin Nx, (ε ^ 2 / c) * ((h₁ i - h₀ i) / dt) + a * (2 / c_ν) * σac i * Ψ i * h₁ i +
    (1 / 2 : ℝ) * (momentCouplingVec N ⬝ᵥ diffZero dx (augmentedBugGridMicro T_trunc.X₁
    T_trunc.S₁ T_trunc.V₁) i) = -σac i * h₁ i) ∧
  (∀ i : Fin Nx, (T₁ i - T₀ i) / dt = (2 / c_ν) * σac i * h₁ i) := Iff.rfl
end

/-! ### 4. Auxiliary Matrix Identity (`lemma:APraBUGAux1`, Appendix B) -/

/-- **Lemma (`lemma:APraBUGAux1`, App. B `main.tex:814-826, 1328-1454`)**: for AP block size
`m : ℕ` and invertible `R₂`, `S_ap`, `Shat_rem`,
`R₂⁻¹ᵀ * blockDiagFin S_ap⁻¹ᵀ (Uhatᵀ * Shat_rem⁻¹ᵀ) * Shat₁ᵀ * Shat₁ * blockDiagFin 1 What = S₁`.
-/
theorem augmentedBug_aux1 {Nx r rStar m : ℕ} (hrStar : rStar ≤ 2 * r)
    {Xhat : Matrix (Fin Nx) (Fin (m + 2 * r)) ℝ} (hXhat : Xhat.IsOrthonormalCols)
    {Shat₁ : Matrix (Fin (m + 2 * r)) (Fin (m + 2 * r)) ℝ} {Khat_ap : Matrix (Fin Nx) (Fin m) ℝ}
    {Khat_rem : Matrix (Fin Nx) (Fin (2 * r)) ℝ}
    (hSplit : Xhat * Shat₁ = colJoin Khat_ap Khat_rem)
    {Xhat_rem : Matrix (Fin Nx) (Fin (2 * r)) ℝ} {Shat_rem : Matrix (Fin (2 * r)) (Fin (2 * r)) ℝ}
    (hQR_rem : Khat_rem = Xhat_rem * Shat_rem) {svd : Matrix.CompactSVD (2 * r) (2 * r) (2 * r)}
    (hSvd : svd.IsCompactSVD Shat_rem) {X_ap : Matrix (Fin Nx) (Fin m) ℝ}
    {S_ap : Matrix (Fin m) (Fin m) ℝ} (hQR_ap : Khat_ap = X_ap * S_ap)
    {X₁ : Matrix (Fin Nx) (Fin (m + rStar)) ℝ} (hX₁ : X₁.IsOrthonormalCols)
    {R₂ : Matrix (Fin (m + rStar)) (Fin (m + rStar)) ℝ}
    (hQR₂ : X₁ * R₂ = colJoin X_ap (Xhat_rem * (svd.U.submatrix id (Fin.castLE hrStar))))
    (hR₂ : IsUnit R₂) (hSap : IsUnit S_ap) (hSrem : IsUnit Shat_rem) :
    let Uhat := svd.U.submatrix id (Fin.castLE hrStar)
    let What := svd.V.submatrix id (Fin.castLE hrStar)
    let S_rem := Matrix.diagonal (svd.s ∘ Fin.castLE hrStar)
    R₂⁻¹ᵀ * blockDiagFin S_ap⁻¹ᵀ (Uhatᵀ * Shat_rem⁻¹ᵀ) * Shat₁ᵀ * Shat₁ *
      blockDiagFin (1 : Matrix (Fin m) (Fin m) ℝ) What = R₂ * blockDiagFin S_ap S_rem := by
  intro Uhat What S_rem; rcases hSvd with ⟨_, hV, _, hEval⟩
  have hS_rem_unit : IsUnit S_rem := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ hi ↦ ((Matrix.isUnit_iff_isUnit_det _).mp
      hSrem).ne_zero (by simp [hEval, Matrix.CompactSVD.eval_def, Matrix.det_diagonal,
        Finset.prod_eq_zero (Finset.mem_univ (Fin.castLE hrStar i)) hi])
  have hShat_rem_What : Shat_rem * What = Uhat * S_rem := by
    rw [hEval, Matrix.CompactSVD.eval_def]; ext i j
    have hVW : ∀ k, (svd.Vᵀ * What) k j = if k = Fin.castLE hrStar j then 1 else 0 := fun k ↦ by
      simpa only [What, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Matrix.one_apply] using congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hV) k) _
    rw [Matrix.mul_assoc (svd.U * Matrix.diagonal svd.s), Matrix.mul_apply]
    simp only [hVW, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.mul_diagonal]; dsimp only [Uhat, S_rem]; rw [Matrix.mul_diagonal]; rfl
  have hinvT : ∀ {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}, IsUnit M → M⁻¹ᵀ * Mᵀ = 1 := fun hM ↦ by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),
      Matrix.transpose_one]
  let B₁ := blockDiagFin (1 : Matrix (Fin m) (Fin m) ℝ) What; let B₂ := blockDiagFin S_ap S_rem
  have hQuad : B₁ᵀ * (Shat₁ᵀ * (Shat₁ * B₁)) = B₂ᵀ * (R₂ᵀ * (R₂ * B₂)) := by
    have hMid := congrArg (fun M ↦ Mᵀ * M) (show Xhat * (Shat₁ * B₁) = X₁ * (R₂ * B₂) by
      rw [← Matrix.mul_assoc, hSplit, hQR_ap, hQR_rem, show B₁ = blockDiagFin 1 What from rfl,
        colJoin_mul_blockDiagFin, Matrix.mul_one, Matrix.mul_assoc, hShat_rem_What,
        ← Matrix.mul_assoc, ← colJoin_mul_blockDiagFin, ← hQR₂, Matrix.mul_assoc])
    simp only [Matrix.transpose_mul, Matrix.mul_assoc] at hMid
    rwa [← Matrix.mul_assoc Xhatᵀ, Matrix.isOrthonormalCols_iff.mp hXhat, Matrix.one_mul,
      ← Matrix.mul_assoc X₁ᵀ, Matrix.isOrthonormalCols_iff.mp hX₁, Matrix.one_mul] at hMid
  have hB_fac : blockDiagFin S_ap⁻¹ᵀ (Uhatᵀ * Shat_rem⁻¹ᵀ) = B₂⁻¹ᵀ * B₁ᵀ := by
    have ht := congrArg Matrix.transpose hShat_rem_What; simp only [Matrix.transpose_mul] at ht
    rw [show Uhatᵀ * Shat_rem⁻¹ᵀ = S_rem⁻¹ᵀ * Whatᵀ by rw [← Matrix.one_mul (Uhatᵀ * Shat_rem⁻¹ᵀ),
        ← hinvT hS_rem_unit, Matrix.mul_assoc, ← Matrix.mul_assoc S_remᵀ, ← ht, Matrix.mul_assoc
        Whatᵀ, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det
        _).mp hSrem), Matrix.transpose_one, Matrix.mul_one], (blockDiagFin_isUnit_inv hSap
      hS_rem_unit).2, blockDiagFin_transpose, blockDiagFin_transpose, blockDiagFin_mul,
      Matrix.transpose_one, Matrix.mul_one]
  rw [show R₂⁻¹ᵀ * blockDiagFin S_ap⁻¹ᵀ (Uhatᵀ * Shat_rem⁻¹ᵀ) * Shat₁ᵀ * Shat₁ * B₁ =
      R₂⁻¹ᵀ * (B₂⁻¹ᵀ * (B₁ᵀ * (Shat₁ᵀ * (Shat₁ * B₁)))) by
    rw [hB_fac]; simp only [Matrix.mul_assoc], hQuad, ← Matrix.mul_assoc B₂⁻¹ᵀ,
    hinvT (blockDiagFin_isUnit_inv hSap hS_rem_unit).1, Matrix.one_mul, ← Matrix.mul_assoc,
    hinvT hR₂, Matrix.one_mul]

/-- Specialization of `augmentedBug_aux1` to `T : AugmentedBUGTruncation Nx N r rStar` (`m=1`). -/
theorem AugmentedBUGTruncation.aux1 {Nx N r rStar : ℕ} (T : AugmentedBUGTruncation Nx N r rStar)
    (hR₂ : IsUnit T.R₂) (hSap : IsUnit T.S_ap) (hSrem : IsUnit T.Shat_rem) :
    T.R₂⁻¹ᵀ * blockDiagFin T.S_ap⁻¹ᵀ (T.Uhatᵀ * T.Shat_rem⁻¹ᵀ) *
        T.Shat₁ᵀ * T.Shat₁ * blockDiagFin (1 : Matrix (Fin 1) (Fin 1) ℝ) T.What = T.S₁ :=
  augmentedBug_aux1 T.hrStar T.hXhat T.hSplit T.hQR_rem T.hSvd T.hQR_ap T.hX₁ T.hQR₂
    hR₂ hSap hSrem

/-! ### 5. Asymptotic Preservation (`theorem:APraBUG`, Without Inverting `Shat_rem`) -/

private lemma momentCouplingVec_dot_diffZero' {N Nx : ℕ} [NeZero Nx] (dx : ℝ)
    (g : Fin Nx → Fin N → ℝ) (i : Fin Nx) : momentCouplingVec N ⬝ᵥ diffZero dx g i =
      dx⁻¹ * (momentCouplingVec N ⬝ᵥ g i - momentCouplingVec N ⬝ᵥ g (i - 1)) := by
  rw [diffZero_apply, dotProduct_smul, dotProduct_sub, smul_eq_mul]
private lemma augmentedBug_khat_col0_mul {Nx N a : ℕ}
    {Vhat : Matrix (Fin N) (Fin (1 + a)) ℝ} {u_ap : Fin Nx → ℝ} {b : Fin N → ℝ}
    (hVb : (Vhat * Vhatᵀ) *ᵥ b = b) (horth : (colRight Vhat)ᵀ *ᵥ b = 0)
    (i : Fin Nx) (k : Fin N) :
    (-Matrix.vecMulVec u_ap (Vhatᵀ *ᵥ b)) i 0 * colLeft Vhat k 0 = -u_ap i * b k := by
  have h0 : (⟨0, by omega⟩ : Fin (1 + a)) = 0 := rfl
  have hb := Matrix.mulVec_mulVec b Vhat Vhatᵀ ▸ congrFun hVb k
  rw [Matrix.mulVec, dotProduct, sum_fin_add_split, Fin.sum_univ_one, Finset.sum_eq_zero fun j _ ↦
    by change Vhat k ⟨1 + j.1, by omega⟩ * ((colRight Vhat)ᵀ *ᵥ b) j = 0; rw [horth]; simp,
    add_zero] at hb
  simp only [Matrix.neg_apply, Matrix.vecMulVec_apply, colLeft_apply, Fin.val_zero, h0, neg_mul,
    mul_assoc, show (Vhatᵀ *ᵥ b) 0 * Vhat k 0 = b k by simpa [h0, mul_comm] using hb]
private lemma vecMulVec_mulVec_assoc {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : Fin n → ℝ) (v : Fin p → ℝ) : A * Matrix.vecMulVec u v = Matrix.vecMulVec (A *ᵥ u) v := by
  ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]
private lemma augmentedBug_ap_proj_eq {Nx R : ℕ} {σaf f g : Fin Nx → ℝ} (hσaf : ∀ i, σaf i ≠ 0)
    {Xhat : Matrix (Fin Nx) (Fin R) ℝ} (hfg : (Xhat * Xhatᵀ) *ᵥ (fun i ↦ (f i / σaf i) * g i) =
      fun i ↦ (f i / σaf i) * g i) :
    (Xhatᵀ * Matrix.diagonal σaf * Xhat) *ᵥ (Xhatᵀ *ᵥ fun i ↦ (f i / σaf i) * g i) =
      Xhatᵀ *ᵥ fun i ↦ f i * g i := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ Xhat Xhatᵀ, hfg]
  congr 1; ext i; rw [Matrix.mulVec_diagonal, ← mul_assoc, mul_div_cancel₀ _ (hσaf i)]
private lemma dotProduct_diagonal_gram {Nx R : ℕ} (Xhat : Matrix (Fin Nx) (Fin R) ℝ)
    (σaf : Fin Nx → ℝ) (v : Fin R → ℝ) : v ⬝ᵥ ((Xhatᵀ * Matrix.diagonal σaf * Xhat) *ᵥ v) =
      ∑ i : Fin Nx, σaf i * (Xhat *ᵥ v) i ^ 2 := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
  simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
private lemma coercivity_gram_dot_le {Nx R : ℕ} {Xhat : Matrix (Fin Nx) (Fin R) ℝ}
    (hXhat : Xhat.IsOrthonormalCols) {σaf : Fin Nx → ℝ} {σ0 : ℝ} (hσ0 : 0 < σ0)
    (hσaf : ∀ i, σ0 ≤ σaf i) {α : ℝ} (hα : 0 ≤ α) (v : Fin R → ℝ) (p : Fin R) :
    v p ^ 2 ≤ (((α • 1 + Xhatᵀ * Matrix.diagonal σaf * Xhat) *ᵥ v) ⬝ᵥ
      ((α • 1 + Xhatᵀ * Matrix.diagonal σaf * Xhat) *ᵥ v)) / σ0 ^ 2 := by
  let w := (α • (1 : Matrix (Fin R) (Fin R) ℝ) + Xhatᵀ * Matrix.diagonal σaf * Xhat) *ᵥ v
  have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hcoerc : σ0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ w := by
    rw [show v ⬝ᵥ w = α * (v ⬝ᵥ v) + ∑ i, σaf i * (Xhat *ᵥ v) i ^ 2 by
      simp [w, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_diagonal_gram]]
    refine le_add_of_nonneg_of_le (mul_nonneg hα hv_nn) ?_
    rw [show v ⬝ᵥ v = (Xhat *ᵥ v) ⬝ᵥ (Xhat *ᵥ v) by rw [Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, Matrix.isOrthonormalCols_iff.mp hXhat,
      Matrix.one_mulVec], dotProduct, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [← sq]; exact mul_le_mul_of_nonneg_right (hσaf i) (sq_nonneg _)
  have hsq : σ0 ^ 2 * (v ⬝ᵥ v) ≤ w ⬝ᵥ w := by
    rcases eq_or_lt_of_le hv_nn with hv | hv
    · rw [← hv, mul_zero]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    · exact le_of_mul_le_mul_left ((le_of_eq_of_le (by ring) (pow_le_pow_left₀
        (mul_nonneg hσ0.le hv_nn) hcoerc 2)).trans (by
        simpa only [dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w)) hv
  rw [le_div_iff₀ (sq_pos_of_pos hσ0), mul_comm]
  exact (mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun i ↦ v i ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)).trans_eq (by simp [dotProduct, sq]))
    (sq_nonneg σ0)).trans hsq
/-- Invertibility of `α • 1 + Xhatᵀ * diag(σaf) * Xhat` for `α ≥ 0`, orthonormal-column `Xhat`,
and uniformly positive `σaf ≥ σ0 > 0`. -/
theorem isUnit_gram_add_smul_one {Nx R : ℕ} {Xhat : Matrix (Fin Nx) (Fin R) ℝ}
    (hXhat : Xhat.IsOrthonormalCols) {σaf : Fin Nx → ℝ} {σ0 : ℝ} (hσ0 : 0 < σ0)
    (hσaf : ∀ i, σ0 ≤ σaf i) {α : ℝ} (hα : 0 ≤ α) :
    IsUnit (α • (1 : Matrix (Fin R) (Fin R) ℝ) + Xhatᵀ * Matrix.diagonal σaf * Xhat) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have h0 : (α • (1 : Matrix (Fin R) (Fin R) ℝ) + Xhatᵀ * Matrix.diagonal σaf * Xhat) *ᵥ
      (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  exact funext fun p ↦ sub_eq_zero.mp <| sq_eq_zero_iff.mp <| le_antisymm (by
    have hle := coercivity_gram_dot_le hXhat hσ0 hσaf hα (u - v) p
    rwa [h0, dotProduct_zero, zero_div] at hle) (sq_nonneg _)
private lemma tendsto_zero_of_sq_le {f g : ℝ → ℝ} (hbd : ∀ᶠ ε in nhds 0, f ε ^ 2 ≤ g ε)
    (hg : Tendsto g (nhds 0) (nhds 0)) : Tendsto f (nhds 0) (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hbd).sqrt)
private lemma abs_transpose_mulVec_le {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (v : Fin m → ℝ) (p : Fin n) :
    |(Qᵀ *ᵥ v) p| ≤ ∑ i : Fin m, |v i| := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
      (abs_entry_le_one_of_isOrthonormalCols hQ i p))
private lemma abs_sandwich_le {m n r₁ r₂ : ℕ} {P : Matrix (Fin m) (Fin r₁) ℝ}
    {Q : Matrix (Fin n) (Fin r₂) ℝ} (hP : P.IsOrthonormalCols) (hQ : Q.IsOrthonormalCols)
    (M : Matrix (Fin m) (Fin n) ℝ) (p : Fin r₁) (q : Fin r₂) :
    |(Pᵀ * M * Q) p q| ≤ ∑ i : Fin m, ∑ k : Fin n, |M i k| := by
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _)
    (abs_entry_le_one_of_isOrthonormalCols hQ k q)).trans ?_
  rw [Matrix.mul_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
    rw [Matrix.transpose_apply, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_entry_le_one_of_isOrthonormalCols hP i p))
private lemma abs_triple_mul_le {R : ℕ} {A S B : Matrix (Fin R) (Fin R) ℝ}
    {CA CS CB : ℝ} (hCA : 0 ≤ CA) (hCS : 0 ≤ CS)
    (hA : ∀ p a, |A p a| ≤ CA) (hS : ∀ a b, |S a b| ≤ CS) (hB : ∀ b q, |B b q| ≤ CB)
    (p q : Fin R) : |(A * S * B) p q| ≤ (R : ℝ) ^ 2 * (CA * CS * CB) := by
  have hAS : ∀ b : Fin R, |(A * S) p b| ≤ (R : ℝ) * (CA * CS) := fun b ↦ by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin R, |A p a * S a b|
      _ ≤ ∑ _a : Fin R, CA * CS := Finset.sum_le_sum fun a _ ↦ by
            rw [abs_mul]; exact mul_le_mul (hA p a) (hS a b) (abs_nonneg _) hCA
      _ = (R : ℝ) * (CA * CS) := by simp
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ b : Fin R, |(A * S) p b * B b q|
    _ ≤ ∑ _b : Fin R, ((R : ℝ) * (CA * CS)) * CB := Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (hAS b) (hB b q) (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCA hCS))
    _ = (R : ℝ) ^ 2 * (CA * CS * CB) := by simp; ring
private lemma abs_augmentedBugAdvecS_le {N Nx R : ℕ} [NeZero Nx] (dx : ℝ)
    {X : Matrix (Fin Nx) (Fin R) ℝ} (hX : X.IsOrthonormalCols)
    {V : Matrix (Fin N) (Fin R) ℝ} (hV : V.IsOrthonormalCols)
    {S : Matrix (Fin R) (Fin R) ℝ} {CS : ℝ} (hCS : 0 ≤ CS) (hS : ∀ a b, |S a b| ≤ CS)
    (p q : Fin R) : |augmentedBugAdvecS dx X V S p q| ≤ (R : ℝ) ^ 2 * ((Nx : ℝ) * (2 * |dx⁻¹|) *
      CS * ((∑ k : Fin N, ∑ l : Fin N, |fluxMatrixPos N k l|) +
        (∑ k : Fin N, ∑ l : Fin N, |fluxMatrixNeg N k l|))) := by
  have hdiff (d : (Fin Nx → Fin R → ℝ) → Fin Nx → Fin R → ℝ)
      (hd : ∀ i a, |d X i a| ≤ 2 * |dx⁻¹|) (p a : Fin R) :
      |(Xᵀ * Matrix.of (fun i ↦ d X i)) p a| ≤ (Nx : ℝ) * (2 * |dx⁻¹|) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin Nx, |Xᵀ p i * Matrix.of (fun i ↦ d X i) i a|
      _ ≤ ∑ _i : Fin Nx, 2 * |dx⁻¹| := Finset.sum_le_sum fun i _ ↦ by
            rw [Matrix.transpose_apply, Matrix.of_apply, abs_mul]
            exact (mul_le_of_le_one_left (abs_nonneg _)
              (abs_entry_le_one_of_isOrthonormalCols hX i p)).trans (hd i a)
      _ = (Nx : ℝ) * (2 * |dx⁻¹|) := by simp
  have hm := hdiff (diffMinus dx) (fun i a ↦ by
    rw [show diffMinus dx X i a = diffMinus dx (fun j ↦ X j) i a from rfl,
      diffMinus_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
      linarith [abs_entry_le_one_of_isOrthonormalCols hX i a,
        abs_entry_le_one_of_isOrthonormalCols hX (i - 1) a])) (abs_nonneg _))
  have hp := hdiff (diffPlus dx) (fun i a ↦ by
    rw [show diffPlus dx X i a = diffPlus dx (fun j ↦ X j) i a from rfl,
      diffPlus_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, mul_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
      linarith [abs_entry_le_one_of_isOrthonormalCols hX (i + 1) a,
        abs_entry_le_one_of_isOrthonormalCols hX i a])) (abs_nonneg _))
  have hCD : 0 ≤ (Nx : ℝ) * (2 * |dx⁻¹|) := by positivity
  have hP := abs_triple_mul_le hCD hCS hm hS (abs_sandwich_le hV hV (fluxMatrixPos N)) p q
  have hN := abs_triple_mul_le hCD hCS hp hS (abs_sandwich_le hV hV (fluxMatrixNeg N)) p q
  rw [augmentedBugAdvecS_apply, Matrix.add_apply]
  refine (abs_add_le _ _).trans ((add_le_add hP hN).trans_eq (by ring))
private lemma augmentedBug_sStep_tendsto {Nx R : ℕ} {c dt σ0 : ℝ} (hc : 0 < c) (hdt : 0 < dt)
    (hσ0 : 0 < σ0) {σaf : Fin Nx → ℝ} (hσaf : ∀ i, σ0 ≤ σaf i)
    {Xhat : ℝ → Matrix (Fin Nx) (Fin R) ℝ}
    (hXhat : ∀ᶠ ε in nhds (0 : ℝ), (Xhat ε).IsOrthonormalCols)
    {S_tilde adv : ℝ → Matrix (Fin R) (Fin R) ℝ} {CS Cadv : ℝ}
    (hS_bd : ∀ᶠ ε in nhds (0 : ℝ), ∀ p q, |S_tilde ε p q| ≤ CS)
    (hadv_bd : ∀ᶠ ε in nhds (0 : ℝ), ∀ p q, |adv ε p q| ≤ Cadv)
    {x_src x_h v_b u_proj : ℝ → Fin R → ℝ} {Ch Cb Cu : ℝ} (hCh : 0 ≤ Ch) (hCu : 0 ≤ Cu)
    (hx_h_bd : ∀ᶠ ε in nhds (0 : ℝ), ∀ p, |x_h ε p| ≤ Ch)
    (hv_b_bd : ∀ᶠ ε in nhds (0 : ℝ), ∀ q, |v_b ε q| ≤ Cb)
    (hu_bd : ∀ᶠ ε in nhds (0 : ℝ), ∀ p, |u_proj ε p| ≤ Cu)
    (hu_proj : ∀ᶠ ε in nhds (0 : ℝ),
      ((Xhat ε)ᵀ * Matrix.diagonal σaf * Xhat ε) *ᵥ u_proj ε = x_src ε)
    (Shat₁ : ℝ → Matrix (Fin R) (Fin R) ℝ) (hEq : ∀ᶠ ε in nhds (0 : ℝ),
      (ε ^ 2 / (c * dt)) • (Shat₁ ε - S_tilde ε) =
        -(ε • adv ε) - Matrix.vecMulVec (x_src ε) (v_b ε) -
          ε ^ 2 • Matrix.vecMulVec (x_h ε) (v_b ε) -
          ((Xhat ε)ᵀ * Matrix.diagonal σaf * Xhat ε) * Shat₁ ε) :
    ∀ p q : Fin R, Tendsto (fun ε ↦ Shat₁ ε p q - (-Matrix.vecMulVec (u_proj ε) (v_b ε)) p q)
      (nhds 0) (nhds 0) := by
  let S_lim : ℝ → Matrix (Fin R) (Fin R) ℝ := fun ε ↦ -Matrix.vecMulVec (u_proj ε) (v_b ε)
  let E : ℝ → Matrix (Fin R) (Fin R) ℝ := fun ε ↦
    (ε ^ 2 / (c * dt)) • (S_tilde ε - S_lim ε) - ε • adv ε -
      ε ^ 2 • Matrix.vecMulVec (x_h ε) (v_b ε)
  let M_E : ℝ → ℝ := fun ε ↦
    (ε ^ 2 / (c * dt)) * (CS + Cu * Cb) + |ε| * Cadv + ε ^ 2 * (Ch * Cb)
  have hE_eq : ∀ᶠ ε in nhds (0 : ℝ), ((ε ^ 2 / (c * dt)) • (1 : Matrix (Fin R) (Fin R) ℝ) +
      (Xhat ε)ᵀ * Matrix.diagonal σaf * Xhat ε) * (Shat₁ ε - S_lim ε) = E ε :=
    (hEq.and hu_proj).mono fun ε ⟨hε, hup⟩ ↦ by
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, show
          ((Xhat ε)ᵀ * Matrix.diagonal σaf * Xhat ε) * S_lim ε =
            -Matrix.vecMulVec (x_src ε) (v_b ε) by
        dsimp only [S_lim]; rw [Matrix.mul_neg, vecMulVec_mulVec_assoc, hup],
        show (ε ^ 2 / (c * dt)) • (Shat₁ ε - S_lim ε) =
          (ε ^ 2 / (c * dt)) • (Shat₁ ε - S_tilde ε) +
          (ε ^ 2 / (c * dt)) • (S_tilde ε - S_lim ε) by rw [← smul_add]; congr 1; abel, hε]
      dsimp only [E]; abel
  have hE_bd : ∀ᶠ ε in nhds (0 : ℝ), ∀ r q, |E ε r q| ≤ M_E ε :=
    (hS_bd.and (hadv_bd.and (hx_h_bd.and (hv_b_bd.and hu_bd)))).mono
      fun ε ⟨hS, hadv, hx, hv, hu⟩ r q ↦ by
      have hSlim_rq : |S_lim ε r q| ≤ Cu * Cb := by
        dsimp only [S_lim]
        rw [Matrix.neg_apply, abs_neg, Matrix.vecMulVec_apply, abs_mul]
        exact mul_le_mul (hu r) (hv q) (abs_nonneg _) hCu
      have h1 : |(ε ^ 2 / (c * dt)) * (S_tilde ε r q - S_lim ε r q)| ≤
          (ε ^ 2 / (c * dt)) * (CS + Cu * Cb) := by
        rw [abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos hc hdt).le)]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hS r q) hSlim_rq))
          (div_nonneg (sq_nonneg _) (mul_pos hc hdt).le)
      have h2 : |ε * adv ε r q| ≤ |ε| * Cadv := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hadv r q) (abs_nonneg _)
      have h3 : |ε ^ 2 * (x_h ε r * v_b ε q)| ≤ ε ^ 2 * (Ch * Cb) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hx r) (hv q) (abs_nonneg _) hCh) (sq_nonneg _)
      simp only [E, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h1 h2)) h3)
  have hME_lim : Tendsto M_E (nhds 0) (nhds 0) := by
    have hid : Tendsto id (nhds (0 : ℝ)) (nhds 0) := tendsto_id
    simpa [M_E] using ((((hid.pow 2).div_const (c * dt)).mul_const (CS + Cu * Cb)).add
      (hid.abs.mul_const Cadv)).add ((hid.pow 2).mul_const (Ch * Cb))
  intro p q
  have hsq_bd : ∀ᶠ ε in nhds (0 : ℝ),
      (Shat₁ ε p q - S_lim ε p q) ^ 2 ≤ ((R : ℝ) * M_E ε ^ 2) / σ0 ^ 2 :=
    (hXhat.and (hE_eq.and hE_bd)).mono fun ε ⟨hX, hε, hbd⟩ ↦ by
      refine (coercivity_gram_dot_le hX hσ0 hσaf
        (div_nonneg (sq_nonneg ε) (mul_pos hc hdt).le) (fun r ↦ (Shat₁ ε - S_lim ε) r q) p).trans
        (div_le_div_of_nonneg_right ?_ (sq_nonneg σ0))
      rw [show (((ε ^ 2 / (c * dt)) • (1 : Matrix (Fin R) (Fin R) ℝ) +
          (Xhat ε)ᵀ * Matrix.diagonal σaf * Xhat ε) *ᵥ
          (fun r ↦ (Shat₁ ε - S_lim ε) r q)) = fun r ↦ E ε r q by
        ext r; rw [← hε]; simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct]]
      simp only [dotProduct, ← sq]
      calc ∑ r : Fin R, E ε r q ^ 2
        _ ≤ ∑ _r : Fin R, M_E ε ^ 2 := Finset.sum_le_sum fun r _ ↦ by
              rw [← sq_abs (E ε r q)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hbd r q) 2
        _ = (R : ℝ) * M_E ε ^ 2 := by simp
  exact tendsto_zero_of_sq_le hsq_bd (by
    simpa using ((hME_lim.pow 2).const_mul (R : ℝ)).div_const (σ0 ^ 2))
private lemma augmentedBug_truncation_rem_sum_sq_le {Nx N r rStar : ℕ}
    (T : AugmentedBUGTruncation Nx N r rStar) :
    ∑ i : Fin Nx, ∑ a : Fin rStar, (T.X_rem * T.S_rem) i a ^ 2 ≤
      ∑ i : Fin Nx, ∑ j : Fin (2 * r), T.Khat_rem i j ^ 2 := by
  rw [sum_sq_mul_of_isOrthonormalCols_left T.isOrthonormalCols_X_rem, T.hQR_rem,
    sum_sq_mul_of_isOrthonormalCols_left T.hXhat_rem, ← T.hSvd.sum_sq_eq_sum_sq_entries,
    show ∑ a, ∑ b, T.S_rem a b ^ 2 = ∑ a, T.svd.s (Fin.castLE T.hrStar a) ^ 2 by
      simp [AugmentedBUGTruncation.S_rem_def, Matrix.diagonal_apply],
    ← Finset.sum_image (f := fun k ↦ T.svd.s k ^ 2) (Fin.castLE_injective T.hrStar).injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
private lemma trunc_khat_rem_entry {Nx N r rStar : ℕ} (T : AugmentedBUGTruncation Nx N r rStar)
    {Xhat : Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ}
    {Shat₁ : Matrix (Fin (1 + 2 * r)) (Fin (1 + 2 * r)) ℝ} (hTX : T.Xhat = Xhat)
    (hTS : T.Shat₁ = Shat₁) (i : Fin Nx) (j : Fin (2 * r)) :
    T.Khat_rem i j = (Xhat * Shat₁) i ⟨1 + j.1, by omega⟩ := by
  simpa [hTX, hTS, show ¬ 1 + j.1 < 1 by omega] using
    (congrFun (congrFun T.hSplit i) ⟨1 + j.1, by omega⟩).symm
private lemma trunc_kap_colLeft_entry {Nx N r rStar : ℕ} (T : AugmentedBUGTruncation Nx N r rStar)
    {Xhat : Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ} {Vhat : Matrix (Fin N) (Fin (1 + 2 * r)) ℝ}
    {Shat₁ : Matrix (Fin (1 + 2 * r)) (Fin (1 + 2 * r)) ℝ} (hTX : T.Xhat = Xhat)
    (hTV : T.Vhat = Vhat) (hTS : T.Shat₁ = Shat₁) (i : Fin Nx) (k : Fin N) :
    (T.Khat_ap * (colLeft T.Vhat)ᵀ) i k = (Xhat * Shat₁) i 0 * colLeft Vhat k 0 := by
  have hsp := congrFun (congrFun T.hSplit i) 0
  simp only [colJoin_apply, Fin.val_zero, Nat.zero_lt_one, ↓reduceDIte, hTX, hTS] at hsp
  simp [Matrix.mul_apply, hTV, hsp]
private lemma momentCouplingVec_dot_self (N : ℕ) [NeZero N] :
    momentCouplingVec N ⬝ᵥ momentCouplingVec N = 2 / 3 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [dotProduct, Fin.sum_univ_succ]
  simp [momentCouplingVec_apply, ← sq, legendreNorm_sq, legendreNormSq_one]

/-- **Theorem (`theorem:APraBUG`, exact `ε = 0` identity)**: at `ε = 0`, the modified
rank-adaptive augmented BUG scheme reduces identically to the discrete nonlinear diffusion
equation (`main.tex:831-899`), proved via Parseval's identity without inverting `Shat_rem`. -/
theorem augmentedBug_eq_diffusion_at_zero {N Nx r rStar : ℕ} [NeZero N] [NeZero Nx]
    {a c c_ν dx dt : ℝ} (hcν : c_ν ≠ 0) (hdx : dx ≠ 0) (hdt : dt ≠ 0)
    {σac σaf T₀ h₀ T₁ h₁ Ψ : Fin Nx → ℝ}
    (hσaf : ∀ i, 0 < σaf i) {X₀ : Matrix (Fin Nx) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin N) (Fin r) ℝ} {K₁ : Matrix (Fin Nx) (Fin r) ℝ}
    {L₁ : Matrix (Fin N) (Fin r) ℝ} {Xhat : Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ}
    {Vhat : Matrix (Fin N) (Fin (1 + 2 * r)) ℝ}
    {Shat₁ : Matrix (Fin (1 + 2 * r)) (Fin (1 + 2 * r)) ℝ}
    {T_trunc : AugmentedBUGTruncation Nx N r rStar}
    (hstep : IsAugmentedBUGStep N Nx r rStar a c c_ν 0 dx dt σac σaf T₀ h₀ T₁ h₁ Ψ
      X₀ S₀ V₀ K₁ L₁ Xhat Vhat Shat₁ T_trunc) : ∀ i : Fin Nx,
      (1 + 2 * a * Ψ i / c_ν) * ((T₁ i - T₀ i) / dt) = (2 * a * c / (3 * c_ν)) *
        (((faceAvg Ψ i / σaf i) * (T₀ (i + 1) - T₀ i) -
          (faceAvg Ψ (i - 1) / σaf (i - 1)) * (T₀ i - T₀ (i - 1))) / dx ^ 2) := by
  rw [isAugmentedBUGStep_def] at hstep
  rcases hstep with ⟨⟨-, -, hXhat, -, -, -, -, -, hu_ap, -, -, hVb, horth⟩,
    hSstep, ⟨hTX, hTV, hTS⟩, hmes, hmac⟩
  let u_ap := fun i ↦ (faceAvg Ψ i / σaf i) * deltaZero dx (fun j ↦ a * c * T₀ j) i
  let b := momentCouplingVec N
  have hu_proj := augmentedBug_ap_proj_eq (fun i ↦ (hσaf i).ne') hu_ap
  have hShat₁ : Shat₁ = -Matrix.vecMulVec (Xhatᵀ *ᵥ u_ap) (Vhatᵀ *ᵥ b) := by
    have h0 : (Xhatᵀ * Matrix.diagonal σaf * Xhat) *
        (Shat₁ + Matrix.vecMulVec (Xhatᵀ *ᵥ u_ap) (Vhatᵀ *ᵥ b)) = 0 := by
      simp only [zero_pow two_ne_zero, zero_div, zero_smul, zero_mul, add_zero, neg_zero,
        zero_sub] at hSstep
      rw [Matrix.mul_add, vecMulVec_mulVec_assoc, hu_proj, ← sub_eq_zero.mp hSstep.symm,
        neg_add_cancel]
    ext p q; let v := fun r ↦ (Shat₁ + Matrix.vecMulVec (Xhatᵀ *ᵥ u_ap) (Vhatᵀ *ᵥ b)) r q
    have hsum : ∑ i : Fin Nx, σaf i * (Xhat *ᵥ v) i ^ 2 = 0 := by
      rw [← dotProduct_diagonal_gram, show (Xhatᵀ * Matrix.diagonal σaf * Xhat) *ᵥ v = 0 from
        funext fun l ↦ by simpa only [v, Matrix.mulVec, dotProduct, Pi.zero_apply,
          Matrix.mul_apply, Matrix.zero_apply] using congrFun (congrFun h0 l) q, dotProduct_zero]
    have hXv : Xhat *ᵥ v = Xhat *ᵥ 0 := funext fun i ↦ by
      simpa only [Matrix.mulVec_zero, Pi.zero_apply] using sq_eq_zero_iff.mp <| (mul_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hσaf j).le (sq_nonneg _)).mp
          hsum i (Finset.mem_univ _)).resolve_left (hσaf i).ne'
    exact eq_neg_of_add_eq_zero_left (congrFun (hXhat.mulVec_injective hXv) p)
  have hKhat_eq : Xhat * Shat₁ = -Matrix.vecMulVec u_ap (Vhatᵀ *ᵥ b) := by
    rw [hShat₁, Matrix.mul_neg, vecMulVec_mulVec_assoc, Matrix.mulVec_mulVec, hu_ap]
  have hKrem_zero : T_trunc.Khat_rem = 0 := Matrix.ext fun i j ↦ by
    rw [trunc_khat_rem_entry T_trunc hTX hTS, hKhat_eq, Matrix.neg_apply, Matrix.vecMulVec_apply,
      show (Vhatᵀ *ᵥ b) ⟨1 + j.1, by omega⟩ = ((colRight Vhat)ᵀ *ᵥ b) j from rfl, horth]; simp
  have hSrem_zero : T_trunc.S_rem = 0 := by
    have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (by
      rw [T_trunc.hSvd.sum_sq_eq_sum_sq_entries, ← sum_sq_mul_of_isOrthonormalCols_left
        T_trunc.hXhat_rem T_trunc.Shat_rem, ← T_trunc.hQR_rem, hKrem_zero]; simp)
    rw [AugmentedBUGTruncation.S_rem_def, show T_trunc.svd.s ∘ Fin.castLE T_trunc.hrStar =
      fun _ ↦ 0 from funext fun k ↦ sq_eq_zero_iff.mp (hs0 _ (Finset.mem_univ _)),
      Matrix.diagonal_zero]
  have hg_dot : ∀ j : Fin Nx, b ⬝ᵥ augmentedBugGridMicro T_trunc.X₁ T_trunc.S₁ T_trunc.V₁ j =
      -(2 / 3 : ℝ) * (faceAvg Ψ j / σaf j) * (a * c * ((T₀ (j + 1) - T₀ j) / dx)) := fun j ↦ by
    rw [show augmentedBugGridMicro T_trunc.X₁ T_trunc.S₁ T_trunc.V₁ j = fun k ↦ -u_ap j * b k by
        ext k; have hrec := congrFun (congrFun T_trunc.reconstruct_eq j) k
        rwa [hSrem_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, trunc_kap_colLeft_entry
          T_trunc hTX hTV hTS, hKhat_eq, augmentedBug_khat_col0_mul hVb horth j k] at hrec,
      show (fun k ↦ -u_ap j * b k) = (-u_ap j) • b from rfl, dotProduct_smul, smul_eq_mul,
      momentCouplingVec_dot_self]
    simp only [u_ap, deltaZero_apply, smul_eq_mul]; ring
  intro i; have hmes_i := hmes i
  simp only [zero_pow two_ne_zero, zero_div, zero_mul, zero_add] at hmes_i
  have hTdiff : T₁ i - T₀ i = ((2 / c_ν) * σac i * h₁ i) * dt := (div_eq_iff hdt).mp (hmac i)
  rw [show (1 + 2 * a * Ψ i / c_ν) * ((T₁ i - T₀ i) / dt) = -(1 / c_ν) *
      (b ⬝ᵥ diffZero dx (augmentedBugGridMicro T_trunc.X₁ T_trunc.S₁ T_trunc.V₁) i) by
    rw [hTdiff, mul_div_cancel_right₀ _ hdt]; dsimp only [b]; linear_combination (2 / c_ν) * hmes_i,
    momentCouplingVec_dot_diffZero', hg_dot i, hg_dot (i - 1), sub_add_cancel]
  field_simp [hcν, hdx]; ring

/-- **Theorem (`theorem:APraBUG`, `ε → 0` convergence)**: for `0 < c, c_ν, dx, dt, σ0`,
`σ0 ≤ σac`, `σ0 ≤ σaf`, `0 < 1 + 2 a Ψ / c_ν`, the temperature tendency converges as `ε → 0`
for arbitrary `ε`-dependent bases `(K₁ ε, L₁ ε, Xhat ε, Vhat ε)` without inverting
`Shat_rem`, `S_ap`, or `R₂`. -/
theorem tendsto_augmentedBug_diffusion_limit {N Nx r rStar : ℕ} [NeZero N] [NeZero Nx]
    {a c c_ν dx dt σ0 : ℝ} (hc : 0 < c) (hcν : 0 < c_ν) (hdx : 0 < dx) (hdt : 0 < dt)
    (hσ0 : 0 < σ0) {σac σaf T₀ h₀ Ψ : Fin Nx → ℝ} (hσac : ∀ i, σ0 ≤ σac i)
    (hσaf : ∀ i, σ0 ≤ σaf i) (hden : ∀ i, 0 < 1 + 2 * a * Ψ i / c_ν)
    {X₀ : Matrix (Fin Nx) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin N) (Fin r) ℝ} {T₁ h₁ : ℝ → Fin Nx → ℝ}
    {K₁ : ℝ → Matrix (Fin Nx) (Fin r) ℝ} {L₁ : ℝ → Matrix (Fin N) (Fin r) ℝ}
    {Xhat : ℝ → Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ}
    {Vhat : ℝ → Matrix (Fin N) (Fin (1 + 2 * r)) ℝ}
    {Shat₁ : ℝ → Matrix (Fin (1 + 2 * r)) (Fin (1 + 2 * r)) ℝ}
    {T_trunc : ℝ → AugmentedBUGTruncation Nx N r rStar} (hstep : ∀ᶠ ε in nhds (0 : ℝ),
      IsAugmentedBUGStep N Nx r rStar a c c_ν ε dx dt σac σaf T₀ h₀ (T₁ ε) (h₁ ε) Ψ
        X₀ S₀ V₀ (K₁ ε) (L₁ ε) (Xhat ε) (Vhat ε) (Shat₁ ε) (T_trunc ε)) : ∀ i : Fin Nx,
    Tendsto (fun ε ↦ (1 + 2 * a * Ψ i / c_ν) * ((T₁ ε i - T₀ i) / dt)) (nhds 0)
      (nhds ((2 * a * c / (3 * c_ν)) * (((faceAvg Ψ i / σaf i) * (T₀ (i + 1) - T₀ i) -
        (faceAvg Ψ (i - 1) / σaf (i - 1)) * (T₀ i - T₀ (i - 1))) / dx ^ 2))) := by
  let u_ap := fun i ↦ (faceAvg Ψ i / σaf i) * deltaZero dx (fun j ↦ a * c * T₀ j) i
  let f0 : Fin Nx → ℝ := fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i
  let b := momentCouplingVec N; let r0 := fun ε ↦ (T_trunc ε).X_rem * (T_trunc ε).S_rem
  let S_tilde := fun ε ↦ augmentedBugSInit X₀ V₀ S₀ (Xhat ε) (Vhat ε)
  let adv := fun ε ↦ augmentedBugAdvecS dx (Xhat ε) (Vhat ε) (S_tilde ε)
  let u_proj := fun ε ↦ (Xhat ε)ᵀ *ᵥ u_ap
  let v_b := fun ε ↦ (Vhat ε)ᵀ *ᵥ b
  let S_lim := fun ε ↦ -Matrix.vecMulVec (u_proj ε) (v_b ε)
  let g := fun ε ↦ augmentedBugGridMicro (T_trunc ε).X₁ (T_trunc ε).S₁ (T_trunc ε).V₁
  let L : Fin Nx → ℝ := fun j ↦
    -(2 / 3 : ℝ) * (faceAvg Ψ j / σaf j) * (a * c * ((T₀ (j + 1) - T₀ j) / dx))
  have hstep' := hstep.mono fun ε hε ↦ (isAugmentedBUGStep_def ..).mp hε
  have hXhat := hstep'.mono fun _ hε ↦ hε.1.2.2.1
  have hVhat := hstep'.mono fun _ hε ↦ hε.1.2.2.2.1
  let CS : ℝ := ∑ i : Fin Nx, ∑ k : Fin N, |(X₀ * S₀ * V₀ᵀ) i k|
  have hCS : 0 ≤ CS := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let Cadv : ℝ := ((1 + 2 * r : ℕ) : ℝ) ^ 2 * ((Nx : ℝ) * (2 * |dx⁻¹|) * CS *
    ((∑ k : Fin N, ∑ l : Fin N, |fluxMatrixPos N k l|) +
      (∑ k : Fin N, ∑ l : Fin N, |fluxMatrixNeg N k l|)))
  have hS_bd : ∀ᶠ ε in nhds (0 : ℝ), ∀ p q, |S_tilde ε p q| ≤ CS :=
    (hXhat.and hVhat).mono fun ε ⟨hX, hV⟩ p q ↦ by
      rw [show S_tilde ε = (Xhat ε)ᵀ * (X₀ * S₀ * V₀ᵀ) * Vhat ε by
        simp only [S_tilde, augmentedBugSInit_def, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_assoc]]
      exact abs_sandwich_le hX hV (X₀ * S₀ * V₀ᵀ) p q
  have hadv_bd : ∀ᶠ ε in nhds (0 : ℝ), ∀ p q, |adv ε p q| ≤ Cadv :=
    (hXhat.and (hVhat.and hS_bd)).mono fun ε ⟨hX, hV, hS⟩ p q ↦
      abs_augmentedBugAdvecS_le dx hX hV hCS hS p q
  let Cu : ℝ := ∑ i : Fin Nx, |u_ap i|
  let Ch : ℝ := ∑ i : Fin Nx, |deltaZero dx h₀ i|
  let Cb : ℝ := ∑ k : Fin N, |b k|
  have hSdiff := augmentedBug_sStep_tendsto hc hdt hσ0 hσaf hXhat hS_bd hadv_bd
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (hXhat.mono fun _ hX p ↦ abs_transpose_mulVec_le hX (deltaZero dx h₀) p)
    (hVhat.mono fun _ hV q ↦ abs_transpose_mulVec_le hV b q)
    (hXhat.mono fun _ hX p ↦ abs_transpose_mulVec_le hX u_ap p)
    (hstep'.mono fun _ hε ↦ augmentedBug_ap_proj_eq (fun i ↦ (lt_of_lt_of_le hσ0 (hσaf i)).ne')
      hε.1.2.2.2.2.2.2.2.2.1)
    Shat₁ (hstep'.mono fun ε hε ↦ by
      rw [hε.2.1, show (fun i ↦ faceAvg Ψ i * deltaZero dx (fun j ↦ a * c * T₀ j) i +
          ε ^ 2 * deltaZero dx h₀ i) = f0 + ε ^ 2 • deltaZero dx h₀ from rfl,
        Matrix.mulVec_add, Matrix.mulVec_smul]; ext p q
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, adv, S_tilde, b]; ring)
  let Δ : ℝ → Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ := fun ε ↦ Xhat ε * (Shat₁ ε - S_lim ε)
  have hΔ_lim : ∀ i j, Tendsto (fun ε ↦ Δ ε i j) (nhds 0) (nhds 0) := fun i j ↦ by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using tendsto_finsetSum Finset.univ fun k _ ↦
        tendsto_zero_iff_norm_tendsto_zero.mp (hSdiff k j))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (hXhat.mono fun ε hX ↦ by
        rw [Real.norm_eq_abs]; dsimp only [Δ]; rw [Matrix.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, show (Shat₁ ε - S_lim ε) k j = Shat₁ ε k j +
            Matrix.vecMulVec ((Xhat ε)ᵀ *ᵥ u_ap) ((Vhat ε)ᵀ *ᵥ b) k j by
          simp only [S_lim, u_proj, v_b, Matrix.sub_apply, Matrix.neg_apply, sub_neg_eq_add]]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (abs_entry_le_one_of_isOrthonormalCols hX i k)))
  have hKhat_eq : ∀ᶠ ε in nhds (0 : ℝ), ∀ i j,
      (Xhat ε * Shat₁ ε) i j = Δ ε i j - u_ap i * v_b ε j :=
    hstep'.mono fun ε hε i j ↦ by
      have hSlim_mul : Xhat ε * S_lim ε = -Matrix.vecMulVec u_ap (v_b ε) := by
        dsimp only [S_lim, u_proj]
        rw [Matrix.mul_neg, vecMulVec_mulVec_assoc, Matrix.mulVec_mulVec, hε.1.2.2.2.2.2.2.2.2.1]
      have hsub := congrFun (congrFun (Matrix.mul_sub (Xhat ε) (Shat₁ ε) (S_lim ε)) i) j
      rw [hSlim_mul, Matrix.sub_apply, Matrix.neg_apply, Matrix.vecMulVec_apply] at hsub
      dsimp only [Δ]; linarith
  have hKrem_lim : ∀ i j, Tendsto (fun ε ↦ (T_trunc ε).Khat_rem i j) (nhds 0) (nhds 0) :=
    fun i j ↦ (hΔ_lim i ⟨1 + j.1, by omega⟩).congr' ((hstep'.and hKhat_eq).mono fun ε ⟨hε, hKe⟩ ↦ by
      rcases hε with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, horthε⟩, _, ⟨hTXε, _, hTSε⟩, -⟩
      dsimp only
      rw [trunc_khat_rem_entry (T_trunc ε) hTXε hTSε i j, hKe i ⟨1 + j.1, by omega⟩,
        show v_b ε ⟨1 + j.1, by omega⟩ = ((colRight (Vhat ε))ᵀ *ᵥ b) j from rfl,
        horthε, Pi.zero_apply, mul_zero, sub_zero])
  have hXrem_Srem_lim : ∀ i a, Tendsto (fun ε ↦ r0 ε i a) (nhds 0) (nhds 0) := fun i a ↦
    tendsto_zero_of_sq_le (Eventually.of_forall fun ε ↦ le_trans (Finset.single_le_sum
      (f := fun a' ↦ r0 ε i a' ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)) <| le_trans
      (Finset.single_le_sum (f := fun i' ↦ ∑ a', r0 ε i' a' ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ i)) (augmentedBug_truncation_rem_sum_sq_le (T_trunc ε))) (by
      simpa using tendsto_finsetSum Finset.univ fun i' _ ↦
        tendsto_finsetSum Finset.univ fun j' _ ↦ (hKrem_lim i' j').pow 2)
  have hrem_prod_lim : ∀ i k,
      Tendsto (fun ε ↦ (r0 ε * (T_trunc ε).W₁ᵀ) i k) (nhds 0) (nhds 0) := fun i k ↦ by
    refine squeeze_zero_norm (fun ε ↦ ?_) (by
      simpa using tendsto_finsetSum Finset.univ fun a _ ↦
        tendsto_zero_iff_norm_tendsto_zero.mp (hXrem_Srem_lim i a))
    rw [Real.norm_eq_abs, Matrix.mul_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ by
      rw [Matrix.transpose_apply, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_entry_le_one_of_isOrthonormalCols (T_trunc ε).isOrthonormalCols_W₁ k a))
  have hKap_lim : ∀ i k, Tendsto (fun ε ↦ ((T_trunc ε).Khat_ap *
      (colLeft (T_trunc ε).Vhat)ᵀ) i k) (nhds 0) (nhds (-u_ap i * b k)) := fun i k ↦ by
    have hdiff_lim : Tendsto (fun ε ↦
        ((T_trunc ε).Khat_ap * (colLeft (T_trunc ε).Vhat)ᵀ) i k - (-u_ap i * b k)) (nhds 0)
        (nhds 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (tendsto_zero_iff_norm_tendsto_zero.mp (hΔ_lim i 0))
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((hstep'.and hKhat_eq).mono fun ε ⟨hε, hKe⟩ ↦ by
          rcases hε with ⟨⟨_, _, _, hVε, _, _, _, _, _, _, _, hVbε, horthε⟩, _,
            ⟨hTXε, hTVε, hTSε⟩, -⟩
          have hcol : (-Matrix.vecMulVec u_ap (v_b ε)) i 0 * colLeft (Vhat ε) k 0 =
              -u_ap i * b k := augmentedBug_khat_col0_mul hVbε horthε i k
          simp only [Matrix.neg_apply, Matrix.vecMulVec_apply] at hcol
          rw [trunc_kap_colLeft_entry (T_trunc ε) hTXε hTVε hTSε i k, hKe i 0]
          rw [show (Δ ε i 0 - u_ap i * v_b ε 0) * colLeft (Vhat ε) k 0 - (-u_ap i * b k) =
              Δ ε i 0 * colLeft (Vhat ε) k 0 + (-(u_ap i * v_b ε 0) * colLeft (Vhat ε) k 0 -
              (-u_ap i * b k)) by ring, hcol, sub_self, add_zero]
          simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (abs_entry_le_one_of_isOrthonormalCols (isOrthonormalCols_colLeft hVε) k 0)))
    simpa only [sub_add_cancel, zero_add] using hdiff_lim.add_const (-u_ap i * b k)
  have hg_lim : ∀ j : Fin Nx, Tendsto (fun ε ↦ b ⬝ᵥ g ε j) (nhds 0) (nhds (L j)) := fun j ↦
    (tendsto_finsetSum Finset.univ fun k _ ↦ (((hKap_lim j k).add (hrem_prod_lim j k)).congr fun
      ε ↦ (congrFun (congrFun (T_trunc ε).reconstruct_eq j) k).symm).const_mul (b k)).trans_eq
      (congrArg nhds (by
        rw [show (∑ k, b k * (-u_ap j * b k + 0)) = (-u_ap j) * (b ⬝ᵥ b) by simp [dotProduct,
          Finset.mul_sum, mul_left_comm]]
        dsimp only [L, u_ap, b]; rw [momentCouplingVec_dot_self]
        simp only [deltaZero_apply, smul_eq_mul]; ring))
  intro i; have hσac_i : 0 < σac i := lt_of_lt_of_le hσ0 (hσac i)
  have hdz_lim : Tendsto (fun ε ↦ b ⬝ᵥ diffZero dx (g ε) i) (nhds 0)
      (nhds (dx⁻¹ * (L i - L (i - 1)))) := by
    simpa only [b, momentCouplingVec_dot_diffZero'] using
      ((hg_lim i).sub (hg_lim (i - 1))).const_mul dx⁻¹
  have hh_div := ((((tendsto_id.pow 2).div_const (c * dt)).mul_const (h₀ i)).sub
    (hdz_lim.const_mul (1 / 2 : ℝ))).div (((tendsto_id.pow 2).div_const (c * dt * σac i)).add
      tendsto_const_nhds) (by simpa using (hden i).ne')
  simp only [id_eq, zero_pow two_ne_zero, zero_div, zero_mul, zero_sub, zero_add] at hh_div
  have hh_lim : Tendsto (fun ε ↦ σac i * h₁ ε i) (nhds 0) _ :=
    hh_div.congr' (hstep'.mono fun ε hε ↦ (eq_div_iff (add_pos_of_nonneg_of_pos (div_nonneg
      (sq_nonneg _) (mul_pos (mul_pos hc hdt) hσac_i).le) (hden i)).ne').mpr (by
      have hme := hε.2.2.2.1 i; dsimp only [b, g]
      field_simp [hc.ne', hdt.ne', hσac_i.ne', hcν.ne'] at hme ⊢; linarith) |>.symm)
  refine ((hh_lim.const_mul ((1 + 2 * a * Ψ i / c_ν) * (2 / c_ν))).congr' (hstep'.mono
    fun ε hε ↦ by
      show (1 + 2 * a * Ψ i / c_ν) * (2 / c_ν) * (σac i * h₁ ε i) = _; rw [hε.2.2.2.2 i]; ring
    )).trans_eq (congrArg nhds ?_)
  rw [mul_comm _ (2 / c_ν), mul_assoc, mul_div_cancel₀ _ (hden i).ne']
  dsimp only [L]; rw [sub_add_cancel]; field_simp [hcν.ne', hdx.ne']; ring

/-! ### 6. Linearized Energy Stability (`theorem:raBUGMacMicEnStab`, `L901-923`) -/

/-- Frobenius truncation contraction `‖S₁‖_F² ≤ ‖Shat₁‖_F²` via Parseval (`main.tex:920`). -/
theorem augmentedBug_truncation_frobenius_le {Nx N r rStar : ℕ}
    (T : AugmentedBUGTruncation Nx N r rStar) :
    ∑ i : Fin (1 + rStar), ∑ j : Fin (1 + rStar), T.S₁ i j ^ 2 ≤
      ∑ i : Fin (1 + 2 * r), ∑ j : Fin (1 + 2 * r), T.Shat₁ i j ^ 2 := by
  rw [← sum_sq_mul_of_isOrthonormalCols_left T.hX₁ T.S₁, AugmentedBUGTruncation.S₁_def,
    ← Matrix.mul_assoc, T.hQR₂, ← AugmentedBUGTruncation.Uhat_def,
    ← AugmentedBUGTruncation.X_rem_def, colJoin_mul_blockDiagFin, ← T.hQR_ap, sum_sq_colJoin,
    ← sum_sq_mul_of_isOrthonormalCols_left T.hXhat T.Shat₁, T.hSplit, sum_sq_colJoin]
  exact add_le_add le_rfl (augmentedBug_truncation_rem_sum_sq_le T)
/-- Matrix Frobenius norm contraction across truncation (`main.tex:920`). -/
theorem augmentedBug_truncation_matNorm_le {Nx N r rStar : ℕ} {dx : ℝ} (hdx : 0 ≤ dx)
    (T : AugmentedBUGTruncation Nx N r rStar) :
    matGridNormSq dx (T.X₁ * T.S₁ * T.V₁ᵀ) ≤ matGridNormSq dx (T.Xhat * T.Shat₁ * T.Vhatᵀ) := by
  rw [matGridNormSq_def, matGridNormSq_def, sum_sq_mul_transpose_of_isOrthonormalCols_right _
      T.isOrthonormalCols_V₁, sum_sq_mul_of_isOrthonormalCols_left T.hX₁,
    sum_sq_mul_transpose_of_isOrthonormalCols_right _ T.hVhat,
    sum_sq_mul_of_isOrthonormalCols_left T.hXhat]
  exact mul_le_mul_of_nonneg_right (augmentedBug_truncation_frobenius_le T) hdx
/-- Vector grid L² norm contraction across truncation (`main.tex:920`). -/
theorem augmentedBug_truncation_norm_le {Nx N r rStar : ℕ} {dx : ℝ} (hdx : 0 ≤ dx)
    (T : AugmentedBUGTruncation Nx N r rStar) :
    vecGridNormSq dx (augmentedBugGridMicro T.X₁ T.S₁ T.V₁) ≤
      vecGridNormSq dx (augmentedBugGridMicro T.Xhat T.Shat₁ T.Vhat) := by
  rw [augmentedBugGridMicro_def, augmentedBugGridMicro_def, ← matGridNormSq_eq_vecGridNormSq,
    ← matGridNormSq_eq_vecGridNormSq]; exact augmentedBug_truncation_matNorm_le hdx T
/-- Pointwise preservation of `b ⬝ᵥ g_i` across conservative AP truncation. -/
theorem augmentedBug_truncation_ap_dot_eq {Nx N r rStar : ℕ}
    (T : AugmentedBUGTruncation Nx N r rStar) {b : Fin N → ℝ}
    (horth : (colRight T.Vhat)ᵀ *ᵥ b = 0) (i : Fin Nx) :
    b ⬝ᵥ augmentedBugGridMicro T.X₁ T.S₁ T.V₁ i =
      b ⬝ᵥ augmentedBugGridMicro T.Xhat T.Shat₁ T.Vhat i := by
  have hdot {k : ℕ} (M₁ M₂ : Matrix (Fin Nx) (Fin N) ℝ) (R : Matrix (Fin N) (Fin k) ℝ)
      (hR : Rᵀ *ᵥ b = 0) (A : Matrix (Fin Nx) (Fin k) ℝ) (hM : M₁ + A * Rᵀ = M₂) :
      b ⬝ᵥ M₂ i = (M₁ *ᵥ b) i := by
    have ha := congrFun (congrArg (· *ᵥ b) hM) i
    rw [Matrix.add_mulVec, Pi.add_apply, ← Matrix.mulVec_mulVec, hR, Matrix.mulVec_zero,
      Pi.zero_apply, add_zero] at ha; rw [dotProduct_comm]; exact ha.symm
  refine (hdot _ (T.X₁ * T.S₁ * T.V₁ᵀ) T.W₁ (by
      rw [AugmentedBUGTruncation.W₁_def, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, horth,
        Matrix.mulVec_zero]) _ T.reconstruct_eq.symm).trans
    (hdot (T.Khat_ap * (colLeft T.Vhat)ᵀ) (T.Xhat * T.Shat₁ * T.Vhatᵀ) (colRight T.Vhat) horth
      T.Khat_rem (by
        rw [T.hSplit]; conv_rhs => rw [← colJoin_colLeft_colRight T.Vhat]
        exact (colJoin_mul_colJoin_transpose _ _ _ _).symm)).symm
/-- Preservation of `b ⬝ᵥ diffZero dx g_i` across conservative AP truncation. -/
theorem augmentedBug_truncation_ap_diffZero_eq {Nx N r rStar : ℕ} [NeZero Nx] (dx : ℝ)
    (T : AugmentedBUGTruncation Nx N r rStar) {b : Fin N → ℝ}
    (horth : (colRight T.Vhat)ᵀ *ᵥ b = 0) (i : Fin Nx) :
    b ⬝ᵥ diffZero dx (augmentedBugGridMicro T.X₁ T.S₁ T.V₁) i =
      b ⬝ᵥ diffZero dx (augmentedBugGridMicro T.Xhat T.Shat₁ T.Vhat) i := by
  simp only [diffZero_apply, dotProduct_smul, dotProduct_sub, smul_eq_mul,
    augmentedBug_truncation_ap_dot_eq T horth]
/-- Exact reconstruction of `g₀` from `S̃` when `X₀, V₀` lie in the ranges of `Xhat, Vhat`. -/
theorem augmentedBug_init_eq_of_range {Nx N r : ℕ} {X₀ : Matrix (Fin Nx) (Fin r) ℝ}
    {S₀ : Matrix (Fin r) (Fin r) ℝ} {V₀ : Matrix (Fin N) (Fin r) ℝ}
    {Xhat : Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ} {Vhat : Matrix (Fin N) (Fin (1 + 2 * r)) ℝ}
    (hX_range : Xhat * Xhatᵀ * X₀ = X₀) (hV_range : Vhat * Vhatᵀ * V₀ = V₀) :
    augmentedBugGridMicro Xhat (augmentedBugSInit X₀ V₀ S₀ Xhat Vhat) Vhat =
      augmentedBugGridMicro X₀ S₀ V₀ := by
  have hV : V₀ᵀ * (Vhat * Vhatᵀ) = V₀ᵀ := by
    simpa [Matrix.transpose_mul, Matrix.mul_assoc] using congrArg Matrix.transpose hV_range
  simp only [augmentedBugGridMicro_def, augmentedBugSInit_def]
  rw [show Xhat * (Xhatᵀ * X₀ * S₀ * (Vhatᵀ * V₀)ᵀ) * Vhatᵀ = (Xhat * Xhatᵀ * X₀) * S₀ *
      (V₀ᵀ * (Vhat * Vhatᵀ)) by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc], hX_range, hV]
private lemma sum_sq_proj_le_left {m r n : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (M : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin m, ∑ j : Fin n, (U * (Uᵀ * M)) i j ^ 2 ≤
      ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2 := by
  let P := U * (Uᵀ * M)
  have htr : (Mᵀ * M).trace - (Pᵀ * P).trace = ((M - P)ᵀ * (M - P)).trace := by
    have hPM : (Pᵀ * P).trace = (Pᵀ * M).trace := congrArg Matrix.trace (by
      simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᵀ U, Matrix.isOrthonormalCols_iff.mp hU, Matrix.one_mul])
    have hMP : (Mᵀ * P).trace = (Pᵀ * M).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, hMP, hPM]
    ring
  simp only [trace_transpose_mul_eq_sum, ← sq] at htr
  linarith [show 0 ≤ ∑ i : Fin m, ∑ j : Fin n, (M - P) i j ^ 2 by positivity]
/-- Initial projection norm contraction `‖Xhat * S̃ * Vhatᵀ‖ ≤ ‖X₀ * S₀ * V₀ᵀ‖`. -/
theorem augmentedBug_init_norm_le {Nx N r : ℕ} {dx : ℝ} (hdx : 0 ≤ dx)
    (X₀ : Matrix (Fin Nx) (Fin r) ℝ) (S₀ : Matrix (Fin r) (Fin r) ℝ)
    (V₀ : Matrix (Fin N) (Fin r) ℝ) {Xhat : Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ}
    {Vhat : Matrix (Fin N) (Fin (1 + 2 * r)) ℝ} (hXhat : Xhat.IsOrthonormalCols)
    (hVhat : Vhat.IsOrthonormalCols) :
    vecGridNormSq dx (augmentedBugGridMicro Xhat (augmentedBugSInit X₀ V₀ S₀ Xhat Vhat) Vhat) ≤
      vecGridNormSq dx (augmentedBugGridMicro X₀ S₀ V₀) := by
  simp only [augmentedBugGridMicro_def, ← matGridNormSq_eq_vecGridNormSq, matGridNormSq_def]
  let M := X₀ * S₀ * V₀ᵀ; let P := Xhat * (Xhatᵀ * M)
  refine mul_le_mul_of_nonneg_right ((le_of_eq_of_le (by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.transpose_apply (Vhat * (Vhatᵀ * Pᵀ)) i j]
    simp only [P, M, augmentedBugSInit_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]) (sum_sq_proj_le_left hVhat Pᵀ)).trans ?_) hdx
  rw [Finset.sum_comm]; simpa only [Matrix.transpose_apply] using sum_sq_proj_le_left hXhat M
private lemma trace_proj_mat_dot {Nx N R : ℕ} {X : Matrix (Fin Nx) (Fin R) ℝ}
    {V : Matrix (Fin N) (Fin R) ℝ} (A : Matrix (Fin R) (Fin R) ℝ)
    (M : Matrix (Fin Nx) (Fin N) ℝ) :
    (Aᵀ * (Xᵀ * M * V)).trace = ∑ i : Fin Nx, augmentedBugGridMicro X A V i ⬝ᵥ M i := by
  rw [show (Aᵀ * (Xᵀ * M * V)).trace = ((X * A * Vᵀ)ᵀ * M).trace by
    rw [← Matrix.mul_assoc Aᵀ _ V, Matrix.trace_mul_comm]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc],
    trace_transpose_mul_eq_sum]; simp [dotProduct, augmentedBugGridMicro_apply]

/-- **Theorem (`theorem:raBUGMacMicEnStab`, `main.tex:901-923`)**: under `SatisfiesCFL`, the
linearized (`Ψ = 1`) modified rank-adaptive augmented BUG scheme satisfies `e^{n+1} ≤ e^n`. -/
theorem augmentedBug_linear_energy_stable {N Nx r rStar : ℕ} [NeZero Nx]
    {a c c_ν ε dx dt σ0 : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hcν : 0 < c_ν) (hε : 0 ≤ ε)
    (hdx : 0 < dx) (hdt : 0 < dt) (hσ0 : 0 ≤ σ0) (hcfl : SatisfiesCFL N c ε σ0 dx dt)
    {σac σaf T₀ h₀ T₁ h₁ : Fin Nx → ℝ} (hσac : ∀ i, σ0 ≤ σac i) (hσaf : ∀ i, σ0 ≤ σaf i)
    {X₀ : Matrix (Fin Nx) (Fin r) ℝ} {S₀ : Matrix (Fin r) (Fin r) ℝ}
    {V₀ : Matrix (Fin N) (Fin r) ℝ} {K₁ : Matrix (Fin Nx) (Fin r) ℝ}
    {L₁ : Matrix (Fin N) (Fin r) ℝ} {Xhat : Matrix (Fin Nx) (Fin (1 + 2 * r)) ℝ}
    {Vhat : Matrix (Fin N) (Fin (1 + 2 * r)) ℝ}
    {Shat₁ : Matrix (Fin (1 + 2 * r)) (Fin (1 + 2 * r)) ℝ}
    {T_trunc : AugmentedBUGTruncation Nx N r rStar}
    (hstep : IsAugmentedBUGStep N Nx r rStar a c c_ν ε dx dt σac σaf T₀ h₀ T₁ h₁
      (fun _ ↦ 1) X₀ S₀ V₀ K₁ L₁ Xhat Vhat Shat₁ T_trunc) :
    modalEnergy N Nx a c c_ν ε dx T₁ h₁ (augmentedBugGridMicro T_trunc.X₁ T_trunc.S₁ T_trunc.V₁) ≤
      modalEnergy N Nx a c c_ν ε dx T₀ h₀ (augmentedBugGridMicro X₀ S₀ V₀) := by
  rw [isAugmentedBUGStep_def] at hstep
  rcases hstep with ⟨⟨-, -, hXhat, hVhat, -, -, -, -, -, -, -, -, horth⟩,
    hSstep, ⟨hTX, hTV, hTS⟩, hmes, hmac⟩
  let S_tilde := augmentedBugSInit X₀ V₀ S₀ Xhat Vhat
  let g_ref := augmentedBugGridMicro Xhat S_tilde Vhat
  let g_step := augmentedBugGridMicro Xhat Shat₁ Vhat
  refine linearModalEnergy_step_le ha hc hcν hε hdx hdt hσ0 hcfl hσac
    (fun i ↦ by simpa only [mul_one] using hmes i) hmac ?_ (fun i ↦ by
      simpa only [g_step, hTX, hTV, hTS] using augmentedBug_truncation_ap_diffZero_eq dx T_trunc
        (by rw [hTV]; exact horth) i)
    (augmentedBug_init_norm_le hdx.le X₀ S₀ V₀ hXhat hVhat) (by
      rw [← hTX, ← hTV, ← hTS]; exact augmentedBug_truncation_norm_le hdx.le T_trunc)
  have htr (A) : (Shat₁ᵀ * A).trace =
      ∑ i : Fin Nx, g_step i ⬝ᵥ augmentedBugGridMicro Xhat A Vhat i := by
    rw [show (Shat₁ᵀ * A).trace = (Shat₁ᵀ * (Xhatᵀ * (Xhat * A * Vhatᵀ) * Vhat)).trace by
      simp only [Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hVhat, Matrix.mul_one]
      rw [← Matrix.mul_assoc Xhatᵀ, Matrix.isOrthonormalCols_iff.mp hXhat, Matrix.one_mul],
      trace_proj_mat_dot]; rfl
  have hlhs_sc : (dx / (2 * c)) * (Shat₁ᵀ * ((ε ^ 2 / (c * dt)) • (Shat₁ - S_tilde))).trace =
      (1 / (2 * dt)) * (ε ^ 2 / (2 * c ^ 2)) * (vecGridNormSq dx g_step -
        vecGridNormSq dx g_ref + vecGridNormSq dx (g_step - g_ref)) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub, htr,
      htr, sum_of_squares_dotProduct Finset.univ g_step g_ref]
    simp only [vecGridNormSq_def, Pi.sub_apply, ← Finset.sum_mul]
    field_simp [hc.ne', hdt.ne']; ring
  have hadv_sc : (dx / (2 * c)) *
      (Shat₁ᵀ * -(ε • augmentedBugAdvecS dx Xhat Vhat S_tilde)).trace =
      -(ε / (2 * c)) * ∑ i : Fin Nx, (g_step i ⬝ᵥ advecOp N dx g_ref i) * dx := by
    rw [augmentedBugAdvecS_eq_advecOp, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, trace_proj_mat_dot, ← Finset.sum_mul, show (∑ i,
        g_step i ⬝ᵥ Matrix.of (fun i ↦ advecOp N dx g_ref i) i) =
        ∑ i, g_step i ⬝ᵥ advecOp N dx g_ref i from rfl]; ring
  let u_src := fun i ↦ faceAvg (fun _ ↦ (1 : ℝ)) i * deltaZero dx (fun j ↦ a * c * T₀ j) i +
    ε ^ 2 * deltaZero dx h₀ i
  have hsrc_sc : (dx / (2 * c)) * (Shat₁ᵀ *
        Matrix.vecMulVec (Xhatᵀ *ᵥ u_src) (Vhatᵀ *ᵥ momentCouplingVec N)).trace =
      (1 / 2 : ℝ) * ∑ i : Fin Nx, (momentCouplingVec N ⬝ᵥ g_step i) *
        deltaZero dx (fun j ↦ a * T₀ j + (ε ^ 2 / c) * h₀ j) i * dx := by
    rw [show Matrix.vecMulVec (Xhatᵀ *ᵥ u_src) (Vhatᵀ *ᵥ momentCouplingVec N) =
        Xhatᵀ * Matrix.vecMulVec u_src (momentCouplingVec N) * Vhat by
      rw [vecMulVec_mulVec_assoc]; ext p q; simp only [Matrix.vecMulVec_apply, Matrix.mulVec,
        dotProduct, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring, trace_proj_mat_dot, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [dotProduct, Matrix.vecMulVec_apply, u_src, faceAvg_apply, deltaZero_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hc.ne']; ring
  have hdiag_sc : (σ0 / (2 * c)) * vecGridNormSq dx g_step ≤
      (dx / (2 * c)) * (Shat₁ᵀ * (Xhatᵀ * Matrix.diagonal σaf * Xhat * Shat₁)).trace := by
    rw [show (Shat₁ᵀ * (Xhatᵀ * Matrix.diagonal σaf * Xhat * Shat₁)).trace =
        (Shat₁ᵀ * (Xhatᵀ * (Matrix.diagonal σaf * (Xhat * Shat₁ * Vhatᵀ)) * Vhat)).trace by
      congr 2; simp only [Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hVhat,
        Matrix.mul_one], trace_proj_mat_dot, vecGridNormSq_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [show g_step i ⬝ᵥ (Matrix.diagonal σaf * (Xhat * Shat₁ * Vhatᵀ)) i =
        σaf i * (g_step i ⬝ᵥ g_step i) by simp [dotProduct, g_step, Matrix.diagonal_mul,
        Finset.mul_sum, mul_left_comm], show (σ0 / (2 * c)) * ((g_step i ⬝ᵥ g_step i) * dx) =
        (dx / (2 * c)) * (σ0 * (g_step i ⬝ᵥ g_step i)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hσaf i)
      (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)) (by positivity)
  have hscale := congrArg (fun M ↦ (dx / (2 * c)) * (Shat₁ᵀ * M).trace) hSstep
  simp only [Matrix.trace_sub, mul_sub] at hscale; linarith

end Papers.arxiv_2402_16746
