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

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2410_12421.Defs

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix Sensitivity Example and Skew-Eigenvalue Clusters (`§3.8`, `§4`)

Formalization of Sections `§3.8` and `§4` (`def:cluster`) of Mataigne and Gallivan
(`arXiv:2410.12421v1`), proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers:

* `§3.8` (`sec:sensitivity`): `matrixCos`, `matrixSin`, `sensitivityMatrix`, orthogonality,
  normality, and `ℓ²` operator-norm sensitivity separation (`O(τ^2)` on `skewPart A(τ)` vs
  `O(τ)` on `A(τ)`).
* `§4` (`def:cluster`): `clusterImagMultiset`, `IsDeltaCluster`, constant characterization on
  `A = 0`, and singleton clusters for isolated simple nonzero skew-Schur singular values.

## Main declarations

* `Papers.arxiv_2410_12421.matrixCos`, `Papers.arxiv_2410_12421.matrixSin`,
  `Papers.arxiv_2410_12421.sensitivityMatrix`,
  `Papers.arxiv_2410_12421.sensitivityMatrix_mem_orthogonalGroup`,
  `Papers.arxiv_2410_12421.sensitivityMatrix_isStarNormal`,
  `Papers.arxiv_2410_12421.l2_opNorm_skewPart_sensitivityMatrix_sub_zero`,
  `Papers.arxiv_2410_12421.l2_opNorm_sensitivityMatrix_sub_zero_le`,
  `Papers.arxiv_2410_12421.abs_sin_le_l2_opNorm_sensitivityMatrix_sub_zero`.
* `Papers.arxiv_2410_12421.clusterImagMultiset`, `Papers.arxiv_2410_12421.IsDeltaCluster`,
  `Papers.arxiv_2410_12421.isDeltaCluster_zero_matrix_const`,
  `Papers.arxiv_2410_12421.isDeltaCluster_singleton_of_skewSchur`.

## Source correspondence

- `ELA9957.tex`, Sections `§3.8` and `§4`:
  - `\label{sec:sensitivity}`: `matrixCos`, `matrixSin`, `sensitivityMatrix`,
    `sensitivityMatrix_mem_orthogonalGroup`, `sensitivityMatrix_isStarNormal`,
    `skewPart_sensitivityMatrix`, `symPart_sensitivityMatrix`,
    `l2_opNorm_skewPart_sensitivityMatrix_sub_zero`, `l2_opNorm_sensitivityMatrix_sub_zero_le`,
    `abs_sin_le_l2_opNorm_sensitivityMatrix_sub_zero`.
  - `\label{def:cluster}`: `clusterImagMultiset`, `IsDeltaCluster`, `isDeltaCluster_def`,
    `isDeltaCluster_iff`, `isDeltaCluster_zero_matrix_const`,
    `isDeltaCluster_singleton_of_skewSchur`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_12421

open Matrix

/-! ### 1. Sensitivity Example (`§3.8`, `sec:sensitivity`) -/

section SensitivityExample

open scoped Matrix.Norms.L2Operator

/-- Matrix cosine `cos(X)` extracted from `exp [[0, -X], [X, 0]]`. -/
def matrixCos {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (NormedSpace.exp (fromBlocks (0 : Matrix n n ℝ) (-X) X 0)).toBlocks₁₁

/-- Matrix sine `sin(X)` extracted from `exp [[0, -X], [X, 0]]`. -/
def matrixSin {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (NormedSpace.exp (fromBlocks (0 : Matrix n n ℝ) (-X) X 0)).toBlocks₂₁

/-- Definitional expansion of `matrixCos`. -/
theorem matrixCos_def {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) :
    matrixCos X = (NormedSpace.exp (fromBlocks (0 : Matrix n n ℝ) (-X) X 0)).toBlocks₁₁ := by
  rfl

/-- Definitional expansion of `matrixSin`. -/
theorem matrixSin_def {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℝ) :
    matrixSin X = (NormedSpace.exp (fromBlocks (0 : Matrix n n ℝ) (-X) X 0)).toBlocks₂₁ := by
  rfl

@[simp]
theorem matrixCos_zero {n : Type*} [Fintype n] [DecidableEq n] :
    matrixCos (0 : Matrix n n ℝ) = 1 := by
  have hz : (fromBlocks 0 (-0) 0 0 : Matrix (n ⊕ n) (n ⊕ n) ℝ) = 0 := by
    ext (i | i) (j | j) <;> simp
  rw [matrixCos_def, hz, NormedSpace.exp_zero]
  ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]

@[simp]
theorem matrixSin_zero {n : Type*} [Fintype n] [DecidableEq n] :
    matrixSin (0 : Matrix n n ℝ) = 0 := by
  have hz : (fromBlocks 0 (-0) 0 0 : Matrix (n ⊕ n) (n ⊕ n) ℝ) = 0 := by
    ext (i | i) (j | j) <;> simp
  rw [matrixSin_def, hz, NormedSpace.exp_zero]
  ext i j; simp [Matrix.toBlocks₂₁]

private lemma exp_fromBlocks_skew_eq {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) :
    NormedSpace.exp (fromBlocks (0 : Matrix n n ℝ) (-X) X 0) =
      fromBlocks (matrixCos X) (-matrixSin X) (matrixSin X) (matrixCos X) := by
  let B : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 0 (-X) X 0
  let J : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 0 (-1) 1 0
  have hJ1 : J * (-J) = 1 := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [J, fromBlocks_multiply, Matrix.one_apply, hij]
  have hJ2 : (-J) * J = 1 := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [J, fromBlocks_multiply, Matrix.one_apply, hij]
  have hJBJ : J * B * (-J) = B := by ext (i | i) (j | j) <;> simp [J, B, fromBlocks_multiply]
  have hcomm : J * NormedSpace.exp B = NormedSpace.exp B * J := by
    have h1 : J * NormedSpace.exp B * (-J) = NormedSpace.exp B := by
      simpa [hJBJ] using (Matrix.exp_units_conj ⟨J, -J, hJ1, hJ2⟩ B).symm
    calc J * NormedSpace.exp B = (J * NormedSpace.exp B * (-J)) * J := by
          simp only [Matrix.mul_assoc, hJ2, Matrix.mul_one]
      _ = NormedSpace.exp B * J := by rw [h1]
  let M := NormedSpace.exp B
  have hM := M.fromBlocks_toBlocks.symm
  have hblk : J * fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ =
      fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ * J := by
    simpa [← hM] using hcomm
  simp only [J, fromBlocks_multiply, Matrix.zero_mul, Matrix.neg_mul, Matrix.one_mul, zero_add,
    Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one, add_zero, fromBlocks_inj] at hblk
  calc NormedSpace.exp B = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ := hM
    _ = fromBlocks (matrixCos X) (-matrixSin X) (matrixSin X) (matrixCos X) := by
        rw [← hblk.2.2.1, hblk.2.2.2]; rfl

private lemma isSymm_matrixCos_matrixSin {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsSymm) : (matrixCos X).IsSymm ∧ (matrixSin X).IsSymm := by
  let B : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 0 (-X) X 0
  let K : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 1 0 0 (-1)
  have hKK : K * K = 1 := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [K, fromBlocks_multiply, Matrix.one_apply, hij]
  have hKBK : K * B * K = -B := by ext (i | i) (j | j) <;> simp [K, B, fromBlocks_multiply]
  have hBT : Bᵀ = -B := by ext (i | i) (j | j) <;> simp [B, hX.apply]
  have hexp_T : (NormedSpace.exp B)ᵀ = K * NormedSpace.exp B * K := by
    rw [← Matrix.exp_transpose, hBT, ← hKBK]; exact Matrix.exp_units_conj ⟨K, K, hKK, hKK⟩ B
  rw [exp_fromBlocks_skew_eq] at hexp_T
  simp only [K, fromBlocks_transpose, fromBlocks_multiply, transpose_neg, Matrix.one_mul,
    Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_zero, Matrix.mul_one,
    Matrix.mul_neg, neg_neg, fromBlocks_inj] at hexp_T
  exact ⟨hexp_T.1, hexp_T.2.1⟩

private lemma exp_fromBlocks_skew_diagonal {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ) :
    NormedSpace.exp (fromBlocks (0 : Matrix n n ℝ) (-diagonal d) (diagonal d) 0) =
      fromBlocks (diagonal (fun i ↦ Real.cos (d i))) (-diagonal (fun i ↦ Real.sin (d i)))
        (diagonal (fun i ↦ Real.sin (d i))) (diagonal (fun i ↦ Real.cos (d i))) := by
  let e : n ⊕ Empty ⊕ n ≃ n ⊕ n :=
    { toFun := Sum.elim Sum.inl (Sum.elim Empty.elim Sum.inr)
      invFun := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
      left_inv := fun x ↦ match x with
        | Sum.inl _ => rfl
        | Sum.inr (Sum.inl k) => k.elim
        | Sum.inr (Sum.inr _) => rfl
      right_inv := fun x ↦ match x with | Sum.inl _ => rfl | Sum.inr _ => rfl }
  let A₀ : Matrix (n ⊕ Empty ⊕ n) (n ⊕ Empty ⊕ n) ℝ := realNormalSchurBlock 0 d Empty.elim
  have hpow : ∀ k : ℕ, (A₀.submatrix e.symm e.symm) ^ k = (A₀ ^ k).submatrix e.symm e.symm :=
    fun k ↦ by induction k with
      | zero => ext i j; simp [Matrix.one_apply]
      | succ k ih => rw [pow_succ, pow_succ, ih, submatrix_mul_equiv _ A₀ e.symm e.symm e.symm]
  have hsub : A₀.submatrix e.symm e.symm = fromBlocks 0 (-diagonal d) (diagonal d) 0 := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [A₀, e, hij]
  have hexp : (NormedSpace.exp A₀).submatrix e.symm e.symm =
      NormedSpace.exp (A₀.submatrix e.symm e.symm) := by
    ext i j
    have h1 := Matrix.exp_series_hasSum_exp_apply A₀ (e.symm i) (e.symm j)
    have h2 := Matrix.exp_series_hasSum_exp_apply (A₀.submatrix e.symm e.symm) i j
    have ht : (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (A₀ ^ k) (e.symm i) (e.symm j)) =
        fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • ((A₀.submatrix e.symm e.symm) ^ k) i j := by
      ext k; rw [hpow]; rfl
    rw [ht] at h1; exact h1.unique h2
  rw [← hsub, ← hexp]; dsimp only [A₀]; rw [exp_realNormalSchurBlock]
  ext (i | i) (j | j) <;> by_cases hij : i = j <;> simp [e, hij]

private lemma matrixCos_sin_eq_spectral {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hH : E.IsHermitian) (τ : ℝ) :
    let U : Matrix n n ℝ := hH.eigenvectorUnitary
    matrixCos (τ • E) = U * diagonal (fun i ↦ Real.cos (τ * hH.eigenvalues i)) * Uᵀ ∧
    matrixSin (τ • E) = U * diagonal (fun i ↦ Real.sin (τ * hH.eigenvalues i)) * Uᵀ := by
  intro U
  have hU : U ∈ orthogonalGroup n ℝ := hH.eigenvectorUnitary.2
  have hUU : U * Uᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hU
  have hUTU : Uᵀ * U = 1 := (mem_orthogonalGroup_iff' _ _).mp hU
  let μ := hH.eigenvalues
  have hspec : E = U * diagonal μ * Uᵀ := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
  let W : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks U 0 0 U
  have hWW : W * Wᵀ = 1 := by
    simp [W, fromBlocks_transpose, fromBlocks_multiply, hUU, fromBlocks_one]
  have hWTW : Wᵀ * W = 1 := by
    simp [W, fromBlocks_transpose, fromBlocks_multiply, hUTU, fromBlocks_one]
  have hdiag_smul : τ • diagonal μ = diagonal (fun i ↦ τ * μ i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hE_smul : τ • E = U * diagonal (fun i ↦ τ * μ i) * Uᵀ := by
    calc τ • E = τ • (U * diagonal μ * Uᵀ) := by rw [hspec]
      _ = (τ • (U * diagonal μ)) * Uᵀ := (Matrix.smul_mul _ _ _).symm
      _ = (U * (τ • diagonal μ)) * Uᵀ := by rw [← Matrix.mul_smul]
      _ = U * diagonal (fun i ↦ τ * μ i) * Uᵀ := by rw [hdiag_smul]
  have hconj_arg : W * fromBlocks 0 (-diagonal (fun i ↦ τ * μ i))
      (diagonal (fun i ↦ τ * μ i)) 0 * Wᵀ = fromBlocks 0 (-(τ • E)) (τ • E) 0 := by
    simp only [W, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_zero, hE_smul]
  have hexp := Matrix.exp_units_conj ⟨W, Wᵀ, hWW, hWTW⟩
    (fromBlocks 0 (-diagonal (fun i ↦ τ * μ i)) (diagonal (fun i ↦ τ * μ i)) 0)
  change NormedSpace.exp (W * _ * Wᵀ) = W * NormedSpace.exp _ * Wᵀ at hexp
  rw [hconj_arg, exp_fromBlocks_skew_diagonal, exp_fromBlocks_skew_eq] at hexp
  simp only [W, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_zero,
    fromBlocks_inj] at hexp
  exact ⟨hexp.1, hexp.2.2.1⟩

/-- Sensitivity test matrix `A(τ) = [[sin(τ E), -cos(τ E)], [cos(τ E), sin(τ E)]]`
(`§3.8`, `sec:sensitivity`). -/
def sensitivityMatrix {n : Type*} [Fintype n] [DecidableEq n] (E : Matrix n n ℝ) (τ : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks (matrixSin (τ • E)) (-matrixCos (τ • E)) (matrixCos (τ • E)) (matrixSin (τ • E))

/-- Definitional expansion of `sensitivityMatrix`. -/
theorem sensitivityMatrix_def {n : Type*} [Fintype n] [DecidableEq n] (E : Matrix n n ℝ)
    (τ : ℝ) :
    sensitivityMatrix E τ =
      fromBlocks (matrixSin (τ • E)) (-matrixCos (τ • E)) (matrixCos (τ • E))
        (matrixSin (τ • E)) := by rfl

@[simp]
theorem sensitivityMatrix_zero {n : Type*} [Fintype n] [DecidableEq n] (E : Matrix n n ℝ) :
    sensitivityMatrix E 0 = fromBlocks 0 (-1) 1 0 := by simp [sensitivityMatrix_def]

theorem sensitivityMatrix_zero_skewPart {n : Type*} [Fintype n] [DecidableEq n]
    (E : Matrix n n ℝ) :
    skewPart (sensitivityMatrix E 0) = sensitivityMatrix E 0 := by
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    simp [skewPart_apply, hij, eq_comm] <;> ring

/-- For symmetric `E`, `sensitivityMatrix E τ` belongs to `orthogonalGroup (n ⊕ n) ℝ`. -/
theorem sensitivityMatrix_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hE : E.IsSymm) (τ : ℝ) :
    sensitivityMatrix E τ ∈ orthogonalGroup (n ⊕ n) ℝ := by
  let B : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks 0 (-(τ • E)) (τ • E) 0
  have hsym : (τ • E).IsSymm := hE.smul τ
  have hBT : Bᵀ = -B := by ext (i | i) (j | j) <;> simp [B, hsym.apply]
  have hQ : NormedSpace.exp B ∈ orthogonalGroup (n ⊕ n) ℝ := by
    rw [mem_orthogonalGroup_iff, ← Matrix.exp_transpose, hBT,
      ← Matrix.exp_add_of_commute B (-B) (Commute.neg_right rfl), add_neg_cancel,
      NormedSpace.exp_zero]
  have hQT : (NormedSpace.exp B)ᵀ ∈ orthogonalGroup (n ⊕ n) ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_transpose]; exact (mem_orthogonalGroup_iff' _ _).mp hQ
  have hJ : (fromBlocks 0 (-1) 1 0 : Matrix (n ⊕ n) (n ⊕ n) ℝ) ∈ orthogonalGroup (n ⊕ n) ℝ := by
    rw [mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]; simp [fromBlocks_one]
  have hprod : sensitivityMatrix E τ = fromBlocks 0 (-1) 1 0 * (NormedSpace.exp B)ᵀ := by
    rw [exp_fromBlocks_skew_eq, fromBlocks_transpose, fromBlocks_multiply]
    have hcs := isSymm_matrixCos_matrixSin hsym
    simp [sensitivityMatrix_def, hcs.1.eq, hcs.2.eq]
  rw [hprod]; exact mul_mem hJ hQT

/-- For symmetric `E`, `sensitivityMatrix E τ` is normal (`IsStarNormal`). -/
theorem sensitivityMatrix_isStarNormal {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hE : E.IsSymm) (τ : ℝ) :
    IsStarNormal (sensitivityMatrix E τ) := by
  have hO := sensitivityMatrix_mem_orthogonalGroup hE τ
  exact ⟨by rw [Commute, SemiconjBy, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    (mem_orthogonalGroup_iff _ _).mp hO, (mem_orthogonalGroup_iff' _ _).mp hO]⟩

theorem skewPart_sensitivityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hE : E.IsSymm) (τ : ℝ) :
    skewPart (sensitivityMatrix E τ) =
      fromBlocks 0 (-matrixCos (τ • E)) (matrixCos (τ • E)) 0 := by
  have hcs := isSymm_matrixCos_matrixSin (hE.smul τ)
  ext (i | i) (j | j) <;>
    simp [skewPart_apply, sensitivityMatrix_def, hcs.1.apply, hcs.2.apply] <;> ring

theorem symPart_sensitivityMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hE : E.IsSymm) (τ : ℝ) :
    symPart (sensitivityMatrix E τ) =
      fromBlocks (matrixSin (τ • E)) 0 0 (matrixSin (τ • E)) := by
  have hcs := isSymm_matrixCos_matrixSin (hE.smul τ)
  ext (i | i) (j | j) <;>
    simp [symPart_apply, sensitivityMatrix_def, hcs.1.apply, hcs.2.apply] <;> ring

private lemma l2_opNorm_fromBlocks_diag_rot {n : Type*} [Fintype n] [DecidableEq n]
    (s c : n → ℝ) :
    ‖fromBlocks (diagonal s) (-diagonal c) (diagonal c) (diagonal s)‖ =
      ‖fun i ↦ Real.sqrt (s i ^ 2 + c i ^ 2)‖ := by
  let M : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
    fromBlocks (diagonal s) (-diagonal c) (diagonal c) (diagonal s)
  let r : n → ℝ := fun i ↦ Real.sqrt (s i ^ 2 + c i ^ 2)
  have hMTM : Mᵀ * M = diagonal (Sum.elim (fun i ↦ s i ^ 2 + c i ^ 2)
      (fun i ↦ s i ^ 2 + c i ^ 2)) := by
    ext (i | i) (j | j) <;> by_cases hij : i = j <;>
      simp [M, fromBlocks_transpose, fromBlocks_multiply, diagonal_mul_diagonal, hij, sq] <;> ring
  have hnorm_elim : ‖Sum.elim (fun i ↦ s i ^ 2 + c i ^ 2) (fun i ↦ s i ^ 2 + c i ^ 2)‖ =
      ‖fun i ↦ s i ^ 2 + c i ^ 2‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x ↦ by
      rcases x with i | i <;> exact norm_le_pi_norm (fun j ↦ s j ^ 2 + c j ^ 2) i)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
        simpa using norm_le_pi_norm (Sum.elim (fun j ↦ s j ^ 2 + c j ^ 2)
          (fun j ↦ s j ^ 2 + c j ^ 2)) (Sum.inl i))
  have hnorm_sq : ‖r‖ ^ 2 = ‖fun i ↦ s i ^ 2 + c i ^ 2‖ := by
    refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (sq_nonneg _)).2 fun i ↦ ?_)
    · have hr_le : ‖r‖ ≤ Real.sqrt ‖fun i ↦ s i ^ 2 + c i ^ 2‖ :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ by
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
          refine Real.sqrt_le_sqrt ?_
          calc s i ^ 2 + c i ^ 2 = ‖(fun j ↦ s j ^ 2 + c j ^ 2) i‖ :=
                (Real.norm_of_nonneg (by positivity)).symm
            _ ≤ ‖fun j ↦ s j ^ 2 + c j ^ 2‖ :=
                norm_le_pi_norm (fun j ↦ s j ^ 2 + c j ^ 2) i
      exact (pow_le_pow_left₀ (norm_nonneg r) hr_le 2).trans_eq (Real.sq_sqrt (norm_nonneg _))
    · have hi : r i ≤ ‖r‖ := by
        simpa [r, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using norm_le_pi_norm r i
      have hi2 : s i ^ 2 + c i ^ 2 ≤ ‖r‖ ^ 2 := by
        calc s i ^ 2 + c i ^ 2 = r i ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ ≤ ‖r‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hi 2
      rwa [Real.norm_of_nonneg (by positivity)]
  have hsq : ‖M‖ * ‖M‖ = ‖r‖ ^ 2 := by
    rw [← l2_opNorm_conjTranspose_mul_self M, conjTranspose_eq_transpose_of_trivial, hMTM,
      l2_opNorm_diagonal, hnorm_elim, hnorm_sq]
  nlinarith [norm_nonneg M, norm_nonneg r]

private lemma l2_opNorm_isSymm_eq_norm_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hH : E.IsHermitian) :
    ‖E‖ = ‖hH.eigenvalues‖ := by
  have hspec : E = (hH.eigenvectorUnitary : Matrix n n ℝ) * diagonal hH.eigenvalues *
      (hH.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hH.spectral_theorem
  conv_lhs => rw [hspec]
  rw [l2_opNorm_unitary_conj hH.eigenvectorUnitary (diagonal hH.eigenvalues), l2_opNorm_diagonal]

private lemma l2_opNorm_spectral_rot_sub {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hH : E.IsHermitian) (τ : ℝ) (s : n → ℝ)
    (hs : matrixSin (τ • E) = (hH.eigenvectorUnitary : Matrix n n ℝ) * diagonal s *
        (hH.eigenvectorUnitary : Matrix n n ℝ)ᵀ ∨ s = 0)
    (M : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (hM : M = fromBlocks (if s = 0 then 0 else matrixSin (τ • E))
        (-(matrixCos (τ • E) - 1)) (matrixCos (τ • E) - 1)
        (if s = 0 then 0 else matrixSin (τ • E))) :
    ‖M‖ = ‖fun i ↦ Real.sqrt (s i ^ 2 + (Real.cos (τ * hH.eigenvalues i) - 1) ^ 2)‖ := by
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hU : U ∈ orthogonalGroup n ℝ := hH.eigenvectorUnitary.2
  have hUU : U * Uᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp hU
  have hdiff : matrixCos (τ • E) - 1 =
      U * diagonal (fun i ↦ Real.cos (τ * hH.eigenvalues i) - 1) * Uᵀ := by
    rw [(matrixCos_sin_eq_spectral hH τ).1]
    have h1 : (1 : Matrix n n ℝ) = U * 1 * Uᵀ := by rw [Matrix.mul_one, hUU]
    conv_lhs => rhs; rw [h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hs' : (if s = 0 then (0 : Matrix n n ℝ) else matrixSin (τ • E)) = U * diagonal s * Uᵀ := by
    rcases hs with h | rfl
    · split_ifs with h0
      · subst h0; simp
      · exact h
    · simp
  let W : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks U 0 0 U
  have hW : W ∈ unitaryGroup (n ⊕ n) ℝ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      fromBlocks_transpose, fromBlocks_multiply]
    simp [hUU, fromBlocks_one]
  have hblk : M = W * fromBlocks (diagonal s)
      (-diagonal (fun i ↦ Real.cos (τ * hH.eigenvalues i) - 1))
      (diagonal (fun i ↦ Real.cos (τ * hH.eigenvalues i) - 1)) (diagonal s) * Wᵀ := by
    rw [hM, hs', hdiff, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_neg, Matrix.neg_mul, neg_zero]
  have hWT : Wᵀ = (↑(⟨W, hW⟩ : unitaryGroup (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)ᴴ :=
    (conjTranspose_eq_transpose_of_trivial W).symm
  let D : Matrix (n ⊕ n) (n ⊕ n) ℝ := fromBlocks (diagonal s)
    (-diagonal (fun i ↦ Real.cos (τ * hH.eigenvalues i) - 1))
    (diagonal (fun i ↦ Real.cos (τ * hH.eigenvalues i) - 1)) (diagonal s)
  calc ‖M‖ = ‖(↑(⟨W, hW⟩ : unitaryGroup (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) * D *
        (↑(⟨W, hW⟩ : unitaryGroup (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)ᴴ‖ := by
        rw [hblk, hWT]
    _ = ‖D‖ := l2_opNorm_unitary_conj ⟨W, hW⟩ D
    _ = ‖fun i ↦ Real.sqrt (s i ^ 2 + (Real.cos (τ * hH.eigenvalues i) - 1) ^ 2)‖ :=
        l2_opNorm_fromBlocks_diag_rot s _

private lemma l2_opNorm_sensitivityMatrix_sub_zero_eq {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hH : E.IsHermitian) (τ : ℝ) :
    ‖sensitivityMatrix E τ - sensitivityMatrix E 0‖ =
      ‖fun i ↦ 2 * |Real.sin (τ * hH.eigenvalues i / 2)|‖ := by
  have hsin := (matrixCos_sin_eq_spectral hH τ).2
  let s := fun i ↦ Real.sin (τ * hH.eigenvalues i)
  have hM : sensitivityMatrix E τ - sensitivityMatrix E 0 =
      fromBlocks (if s = 0 then 0 else matrixSin (τ • E)) (-(matrixCos (τ • E) - 1))
        (matrixCos (τ • E) - 1) (if s = 0 then 0 else matrixSin (τ • E)) := by
    split_ifs with h0
    · have hs0 : matrixSin (τ • E) = 0 := by
        rw [hsin, show (fun i ↦ Real.sin (τ * hH.eigenvalues i)) = s from rfl, h0]; simp
      ext (i | i) (j | j) <;> simp [sensitivityMatrix_def, hs0, sub_eq_add_neg]; ring
    · ext (i | i) (j | j) <;> simp [sensitivityMatrix_def, sub_eq_add_neg]; ring
  rw [l2_opNorm_spectral_rot_sub hH τ s (Or.inl hsin) _ hM]
  congr 1; ext i
  have h2 := Real.cos_two_mul (τ * hH.eigenvalues i / 2)
  have h1 := Real.cos_sq_add_sin_sq (τ * hH.eigenvalues i / 2)
  have hsc := Real.cos_sq_add_sin_sq (τ * hH.eigenvalues i)
  rw [show 2 * (τ * hH.eigenvalues i / 2) = τ * hH.eigenvalues i by ring] at h2
  have hsq : s i ^ 2 + (Real.cos (τ * hH.eigenvalues i) - 1) ^ 2 =
      (2 * |Real.sin (τ * hH.eigenvalues i / 2)|) ^ 2 := by
    dsimp only [s]; rw [mul_pow, sq_abs]; linarith
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- `§3.8` spectral-norm sensitivity of `Ω(τ) = skew(A(τ))`:
`‖skewPart (A τ) - skewPart (A 0)‖₂ ≤ (1 / 2) * τ ^ 2 * ‖E‖₂ ^ 2` for symmetric `E`. -/
theorem l2_opNorm_skewPart_sensitivityMatrix_sub_zero {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hE : E.IsSymm) (τ : ℝ) :
    ‖skewPart (sensitivityMatrix E τ) - skewPart (sensitivityMatrix E 0)‖ ≤
      (1 / 2 : ℝ) * τ ^ 2 * ‖E‖ ^ 2 := by
  have hH : E.IsHermitian := hE
  have hM : skewPart (sensitivityMatrix E τ) - skewPart (sensitivityMatrix E 0) =
      fromBlocks (if (0 : n → ℝ) = 0 then 0 else matrixSin (τ • E)) (-(matrixCos (τ • E) - 1))
        (matrixCos (τ • E) - 1) (if (0 : n → ℝ) = 0 then 0 else matrixSin (τ • E)) := by
    simp only [↓reduceIte]
    rw [skewPart_sensitivityMatrix hE τ, sensitivityMatrix_zero_skewPart, sensitivityMatrix_zero]
    ext (i | i) (j | j) <;> simp [sub_eq_add_neg]; ring
  rw [l2_opNorm_spectral_rot_sub hH τ 0 (Or.inr rfl) _ hM, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hcos_id : Real.cos (τ * hH.eigenvalues i) - 1 =
      -(2 * Real.sin (τ * hH.eigenvalues i / 2) ^ 2) := by
    have h2 := Real.cos_two_mul (τ * hH.eigenvalues i / 2)
    have h1 := Real.cos_sq_add_sin_sq (τ * hH.eigenvalues i / 2)
    rw [show 2 * (τ * hH.eigenvalues i / 2) = τ * hH.eigenvalues i by ring] at h2; linarith
  simp only [Pi.zero_apply, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, hcos_id, abs_neg]
  rw [Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (by positivity)]
  have hsin2 : Real.sin (τ * hH.eigenvalues i / 2) ^ 2 ≤ (τ * hH.eigenvalues i / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (τ * hH.eigenvalues i / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have heig : |hH.eigenvalues i| ≤ ‖E‖ := by
    rw [l2_opNorm_isSymm_eq_norm_eigenvalues hH]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i
  have heig2 : hH.eigenvalues i ^ 2 ≤ ‖E‖ ^ 2 := by
    rw [← sq_abs (hH.eigenvalues i)]; exact pow_le_pow_left₀ (abs_nonneg _) heig 2
  calc 2 * Real.sin (τ * hH.eigenvalues i / 2) ^ 2 ≤ 2 * (τ * hH.eigenvalues i / 2) ^ 2 := by
        gcongr
    _ = (1 / 2 : ℝ) * τ ^ 2 * hH.eigenvalues i ^ 2 := by ring
    _ ≤ (1 / 2 : ℝ) * τ ^ 2 * ‖E‖ ^ 2 := by gcongr

/-- `§3.8` spectral-norm sensitivity of `A(τ)`: `‖A(τ) - A(0)‖₂ ≤ |τ| * ‖E‖₂`. -/
theorem l2_opNorm_sensitivityMatrix_sub_zero_le {n : Type*} [Fintype n] [DecidableEq n]
    {E : Matrix n n ℝ} (hE : E.IsSymm) (τ : ℝ) :
    ‖sensitivityMatrix E τ - sensitivityMatrix E 0‖ ≤ |τ| * ‖E‖ := by
  have hH : E.IsHermitian := hE
  rw [l2_opNorm_sensitivityMatrix_sub_zero_eq hH τ, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; rw [Real.norm_of_nonneg (by positivity)]
  have heig : |hH.eigenvalues i| ≤ ‖E‖ := by
    rw [l2_opNorm_isSymm_eq_norm_eigenvalues hH]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i
  calc 2 * |Real.sin (τ * hH.eigenvalues i / 2)|
      ≤ 2 * |τ * hH.eigenvalues i / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
    _ = |τ| * |hH.eigenvalues i| := by rw [abs_div, abs_mul, abs_two]; ring
    _ ≤ |τ| * ‖E‖ := by gcongr

/-- When `n` is nonempty and symmetric `E` satisfies `‖E‖₂ = 1`, `‖A(τ) - A(0)‖₂` is pinched
between `|sin τ| ≤ 2 * |sin (τ / 2)|` and `|τ|`, establishing the `O(τ)` vs `O(τ^2)` separation
of `§3.8`. -/
theorem abs_sin_le_l2_opNorm_sensitivityMatrix_sub_zero {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {E : Matrix n n ℝ} (hE : E.IsSymm) (hE_norm : ‖E‖ = 1) (τ : ℝ) :
    |Real.sin τ| ≤ 2 * |Real.sin (τ / 2)| ∧
      2 * |Real.sin (τ / 2)| ≤ ‖sensitivityMatrix E τ - sensitivityMatrix E 0‖ ∧
      ‖sensitivityMatrix E τ - sensitivityMatrix E 0‖ ≤ |τ| := by
  refine ⟨?_, ?_, ?_⟩
  · have hd : Real.sin τ = 2 * Real.sin (τ / 2) * Real.cos (τ / 2) := by
      simpa [show 2 * (τ / 2) = τ by ring] using Real.sin_two_mul (τ / 2)
    rw [hd, abs_mul, abs_mul, abs_two]
    calc 2 * |Real.sin (τ / 2)| * |Real.cos (τ / 2)| ≤ 2 * |Real.sin (τ / 2)| * 1 := by
          gcongr; exact Real.abs_cos_le_one (τ / 2)
      _ = 2 * |Real.sin (τ / 2)| := mul_one _
  · have hH : E.IsHermitian := hE
    obtain ⟨i₀, _, hi₀⟩ := (Finset.univ : Finset n).exists_max_image
      (fun i ↦ |hH.eigenvalues i|) Finset.univ_nonempty
    have hi₀_abs : |hH.eigenvalues i₀| = 1 := by
      have hnorm : ‖hH.eigenvalues‖ = 1 := by
        rw [← l2_opNorm_isSymm_eq_norm_eigenvalues hH, hE_norm]
      have hle : ‖hH.eigenvalues‖ ≤ |hH.eigenvalues i₀| :=
        (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ by
          simpa [Real.norm_eq_abs] using hi₀ i (Finset.mem_univ i)
      have hge : |hH.eigenvalues i₀| ≤ ‖hH.eigenvalues‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm hH.eigenvalues i₀
      linarith
    have hsin_eq : |Real.sin (τ * hH.eigenvalues i₀ / 2)| = |Real.sin (τ / 2)| := by
      rcases abs_eq zero_le_one |>.mp hi₀_abs with h1 | h1
      · rw [h1, mul_one]
      · rw [h1, show τ * (-1 : ℝ) / 2 = -(τ / 2) by ring, Real.sin_neg, abs_neg]
    rw [l2_opNorm_sensitivityMatrix_sub_zero_eq hH τ]
    simpa [hsin_eq, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * |Real.sin _|)] using
      norm_le_pi_norm (fun i ↦ 2 * |Real.sin (τ * hH.eigenvalues i / 2)|) i₀
  · simpa [hE_norm] using l2_opNorm_sensitivityMatrix_sub_zero_le hE τ

end SensitivityExample

/-! ### 2. `δ`-Clusters of Skew-Symmetric Eigenvalues (`§4`, `def:cluster`) -/

section ClusterDefinition

open scoped Matrix.Norms.Frobenius

/-- Multiset of `2m` conjugate imaginary eigenvalues `{± i σ_j}_{j=1}^m` associated with a tuple
`σ : Fin m → ℝ`. -/
def clusterImagMultiset {m : ℕ} (σ : Fin m → ℝ) : Multiset ℂ :=
  ∑ j : Fin m, ({Complex.I * (σ j : ℂ), -(Complex.I * (σ j : ℂ))} : Multiset ℂ)

/-- Definitional expansion of `clusterImagMultiset`. -/
theorem clusterImagMultiset_def {m : ℕ} (σ : Fin m → ℝ) :
    clusterImagMultiset σ =
      ∑ j : Fin m, ({Complex.I * (σ j : ℂ), -(Complex.I * (σ j : ℂ))} : Multiset ℂ) := by rfl

/-- Given `δ > 0`, a sorted tuple `σ : Fin m → ℝ` (`σ₁ ≥ ... ≥ σ_m ≥ 0`, `m > 0`) forms a
`δ`-cluster of `2m` eigenvalues `{± i σ_j}_{j=1}^m` of `Ω = skewPart A` (`def:cluster`,
`ELA9957.tex:863–870`). -/
def IsDeltaCluster {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ) (A : Matrix n n ℝ)
    {m : ℕ} (σ : Fin m → ℝ) : Prop :=
  0 < δ ∧ 0 < m ∧ Antitone σ ∧ (∀ j : Fin m, 0 ≤ σ j) ∧
  clusterImagMultiset σ ≤ ((skewPart A).map Complex.ofRealHom).charpoly.roots ∧
  (∀ j : Fin (m - 1), |σ ⟨j.1, by omega⟩ - σ ⟨j.1 + 1, by omega⟩| ≤ δ * ‖A‖) ∧
  (∀ z ∈ ((skewPart A).map Complex.ofRealHom).charpoly.roots - clusterImagMultiset σ,
    ∃ s : ℝ, z = Complex.I * (s : ℂ) ∧ ∀ k : Fin m, δ * ‖A‖ < |σ k - s|)

/-- Definitional expansion of `IsDeltaCluster`. -/
theorem isDeltaCluster_def {n : Type*} [Fintype n] [DecidableEq n] (δ : ℝ) (A : Matrix n n ℝ)
    {m : ℕ} (σ : Fin m → ℝ) :
    IsDeltaCluster δ A σ =
      (0 < δ ∧ 0 < m ∧ Antitone σ ∧ (∀ j : Fin m, 0 ≤ σ j) ∧
        clusterImagMultiset σ ≤ ((skewPart A).map Complex.ofRealHom).charpoly.roots ∧
        (∀ j : Fin (m - 1), |σ ⟨j.1, by omega⟩ - σ ⟨j.1 + 1, by omega⟩| ≤ δ * ‖A‖) ∧
        (∀ z ∈ ((skewPart A).map Complex.ofRealHom).charpoly.roots - clusterImagMultiset σ,
          ∃ s : ℝ, z = Complex.I * (s : ℂ) ∧ ∀ k : Fin m, δ * ‖A‖ < |σ k - s|)) := by rfl

/-- Characterization equivalence for `IsDeltaCluster`. -/
theorem isDeltaCluster_iff {n : Type*} [Fintype n] [DecidableEq n] {δ : ℝ} {A : Matrix n n ℝ}
    {m : ℕ} {σ : Fin m → ℝ} :
    IsDeltaCluster δ A σ ↔
      0 < δ ∧ 0 < m ∧ Antitone σ ∧ (∀ j : Fin m, 0 ≤ σ j) ∧
        clusterImagMultiset σ ≤ ((skewPart A).map Complex.ofRealHom).charpoly.roots ∧
        (∀ j : Fin (m - 1), |σ ⟨j.1, by omega⟩ - σ ⟨j.1 + 1, by omega⟩| ≤ δ * ‖A‖) ∧
        (∀ z ∈ ((skewPart A).map Complex.ofRealHom).charpoly.roots - clusterImagMultiset σ,
          ∃ s : ℝ, z = Complex.I * (s : ℂ) ∧ ∀ k : Fin m, δ * ‖A‖ < |σ k - s|) := by
  exact Iff.rfl

/-- A `δ`-cluster on `A = 0` is necessarily constant (in fact `σ = 0`). -/
theorem isDeltaCluster_zero_matrix_const {n : Type*} [Fintype n] [DecidableEq n]
    {δ : ℝ} {m : ℕ} {σ : Fin m → ℝ} (h : IsDeltaCluster δ (0 : Matrix n n ℝ) σ) :
    ∀ i j : Fin m, σ i = σ j := by
  have hstep : ∀ k : ℕ, (hk : k + 1 < m) → σ ⟨k, by omega⟩ = σ ⟨k + 1, hk⟩ := fun k hk ↦ by
    have hgap := h.2.2.2.2.2.1 ⟨k, by omega⟩
    simp only [norm_zero, mul_zero] at hgap
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hgap (abs_nonneg _)))
  have h0 : ∀ i : Fin m, σ i = σ ⟨0, h.2.1⟩ := fun ⟨idx, hidx⟩ ↦ by
    induction idx with | zero => rfl | succ k ih => rw [← hstep k hidx, ih (by omega)]
  intro i j; rw [h0 i, h0 j]

private lemma charpoly_map_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    {Q M : Matrix n n ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) :
    ((Q * M * Qᵀ).map Complex.ofRealHom).charpoly = (M.map Complex.ofRealHom).charpoly := by
  let f := Complex.ofRealHom
  have hQTQ : Qᵀ.map f * Q.map f = 1 := by
    rw [← Matrix.map_mul, (mem_orthogonalGroup_iff' _ _).mp hQ, Matrix.map_one] <;> simp [f]
  calc ((Q * M * Qᵀ).map f).charpoly
      = (Q.map f * (M.map f * Qᵀ.map f)).charpoly := by
        simp only [Matrix.map_mul, Matrix.mul_assoc]
    _ = ((M.map f * Qᵀ.map f) * Q.map f).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (M.map f * (Qᵀ.map f * Q.map f)).charpoly := by rw [Matrix.mul_assoc]
    _ = (M.map f).charpoly := by rw [hQTQ, Matrix.mul_one]

private lemma charpoly_map_submatrix_equiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (M : Matrix m m ℝ) :
    ((M.submatrix e.symm e.symm).map Complex.ofRealHom).charpoly =
      (M.map Complex.ofRealHom).charpoly := by
  have hmap : (M.submatrix e.symm e.symm).map Complex.ofRealHom =
      Matrix.reindex e e (M.map Complex.ofRealHom) := by ext i j; rfl
  rw [hmap, Matrix.charpoly_reindex]

private lemma skewSchur_charpoly_roots_eq {p r : ℕ} (b : Fin p → ℝ) :
    ((realNormalSchurBlock (0 : Fin p → ℝ) b (0 : Fin r → ℝ)).map
      Complex.ofRealHom).charpoly.roots =
      Multiset.replicate r (0 : ℂ) +
        ∑ j : Fin p, ({Complex.I * (b j : ℂ), -(Complex.I * (b j : ℂ))} : Multiset ℂ) := by
  have hroots := realNormalSchurBlock_map_ofReal_roots_eq
    (0 : Fin p → ℝ) b (0 : Fin r → ℝ)
  have hmap : (realNormalSchurBlock (0 : Fin p → ℝ) b (0 : Fin r → ℝ)).map Complex.ofRealHom =
      (realNormalSchurBlock (0 : Fin p → ℝ) b (0 : Fin r → ℝ)).map Complex.ofReal := rfl
  rw [hmap, hroots]
  have hzero : Multiset.map (fun k : Fin r ↦ (((0 : Fin r → ℝ) k : ℝ) : ℂ)) Finset.univ.val =
      Multiset.replicate r (0 : ℂ) := by
    simp [Finset.card_univ]
  have hmap_sum : ∀ f : Fin p → ℂ,
      Multiset.map f Finset.univ.val = ∑ j : Fin p, ({f j} : Multiset ℂ) := fun f ↦ by
    clear hroots hmap hzero
    induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.insert_val_of_notMem ha, Finset.sum_insert ha, ih]
  have hpos : Multiset.map (fun j : Fin p ↦ (((0 : Fin p → ℝ) j : ℝ) : ℂ) +
      (b j : ℂ) * Complex.I) Finset.univ.val =
      ∑ j : Fin p, ({Complex.I * (b j : ℂ)} : Multiset ℂ) := by
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  have hneg : Multiset.map (fun j : Fin p ↦ (((0 : Fin p → ℝ) j : ℝ) : ℂ) -
      (b j : ℂ) * Complex.I) Finset.univ.val =
      ∑ j : Fin p, ({-(Complex.I * (b j : ℂ))} : Multiset ℂ) := by
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  have hpair :
      (∑ j : Fin p, ({Complex.I * (b j : ℂ)} : Multiset ℂ)) +
        (∑ j : Fin p, ({-(Complex.I * (b j : ℂ))} : Multiset ℂ)) =
        ∑ j : Fin p, ({Complex.I * (b j : ℂ), -(Complex.I * (b j : ℂ))} : Multiset ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ rfl
  rw [hzero, hpos, hneg, add_assoc, hpair]

/-- An isolated simple nonzero skew-Schur singular value `b j₀` forms a singleton `δ`-cluster. -/
theorem isDeltaCluster_singleton_of_skewSchur {n : Type*} [Fintype n] [DecidableEq n]
    {δ : ℝ} (hδ : 0 < δ) {A Q : Matrix n n ℝ} {p r : ℕ} (e : Fin p ⊕ Fin r ⊕ Fin p ≃ n)
    {b : Fin p → ℝ} (hQ : Q ∈ orthogonalGroup n ℝ) (hb : ∀ j : Fin p, 0 ≤ b j)
    (hΩ : skewPart A = Q * (realNormalSchurBlock (0 : Fin p → ℝ) b (0 : Fin r → ℝ)).submatrix
      e.symm e.symm * Qᵀ)
    (j₀ : Fin p) (hb0 : 0 < b j₀) (huniq : ∀ j : Fin p, b j = b j₀ → j = j₀)
    (hsep : ∀ j : Fin p, b j ≠ b j₀ → δ * ‖A‖ < |b j₀ - b j|)
    (hzero : r ≠ 0 → δ * ‖A‖ < b j₀) :
    IsDeltaCluster δ A ![b j₀] := by
  have hroots : ((skewPart A).map Complex.ofRealHom).charpoly.roots =
      Multiset.replicate r (0 : ℂ) +
        ∑ j : Fin p, ({Complex.I * (b j : ℂ), -(Complex.I * (b j : ℂ))} : Multiset ℂ) := by
    rw [hΩ, charpoly_map_conj_mul hQ, charpoly_map_submatrix_equiv, skewSchur_charpoly_roots_eq]
  have hclust : clusterImagMultiset ![b j₀] =
      ({Complex.I * (b j₀ : ℂ), -(Complex.I * (b j₀ : ℂ))} : Multiset ℂ) := by
    simp [clusterImagMultiset]
  have hsum_split :
      (∑ j : Fin p, ({Complex.I * (b j : ℂ), -(Complex.I * (b j : ℂ))} : Multiset ℂ)) =
        clusterImagMultiset ![b j₀] +
          ∑ j ∈ Finset.univ.erase j₀,
            ({Complex.I * (b j : ℂ), -(Complex.I * (b j : ℂ))} : Multiset ℂ) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), hclust]
  have hle : clusterImagMultiset ![b j₀] ≤
      ((skewPart A).map Complex.ofRealHom).charpoly.roots := by
    rw [hroots, hsum_split, add_left_comm]
    exact le_self_add
  have hsub : ((skewPart A).map Complex.ofRealHom).charpoly.roots -
      clusterImagMultiset ![b j₀] =
      Multiset.replicate r (0 : ℂ) +
        ∑ j ∈ Finset.univ.erase j₀,
          ({Complex.I * (b j : ℂ), -(Complex.I * (b j : ℂ))} : Multiset ℂ) := by
    rw [hroots, hsum_split, add_left_comm, add_tsub_cancel_left]
  refine ⟨hδ, Nat.zero_lt_one, fun i j _ ↦ by fin_cases i; fin_cases j; rfl,
    fun j ↦ by fin_cases j; exact hb j₀, hle, fun j ↦ j.elim0, fun z hz ↦ ?_⟩
  rw [hsub, Multiset.mem_add] at hz
  rcases hz with hz0 | hzsum
  · obtain ⟨hr_ne, rfl⟩ := Multiset.mem_replicate.mp hz0
    refine ⟨0, by simp, fun k ↦ ?_⟩
    fin_cases k
    simpa [abs_of_nonneg (hb j₀)] using hzero hr_ne
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true, Multiset.mem_sum,
      Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hzsum
    obtain ⟨j, hj_ne, hzj⟩ := hzsum
    have hbj_ne : b j ≠ b j₀ := fun h ↦ hj_ne (huniq j h)
    rcases hzj with rfl | rfl
    · refine ⟨b j, rfl, fun k ↦ ?_⟩
      fin_cases k
      exact hsep j hbj_ne
    · refine ⟨-b j, by simp, fun k ↦ ?_⟩
      fin_cases k
      have hgap := hsep j hbj_ne
      refine hgap.trans_le ?_
      change |b j₀ - b j| ≤ |b j₀ - (-b j)|
      rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg (hb j₀) (hb j))]
      rcases le_total (b j₀) (b j) with hle' | hle'
      · rw [abs_of_nonpos (sub_nonpos.mpr hle')]; linarith [hb j₀]
      · rw [abs_of_nonneg (sub_nonneg.mpr hle')]; linarith [hb j]

end ClusterDefinition

end Papers.arxiv_2410_12421
