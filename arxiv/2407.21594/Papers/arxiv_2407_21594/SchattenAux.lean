module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilse C. F. Ipsen, Arvind K. Saibaba,
   "Stable Rank and Intrinsic Dimension of Real and Complex Matrices", arXiv:2407.21594 (v2),
   https://arxiv.org/abs/2407.21594, DOI: https://doi.org/10.1137/24m1681537. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SchattenNorm

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Auxiliary Matrix Norm, Weyl Monotonicity, and Schatten `p`-Norm Results

This module formalizes the auxiliary matrix-analysis results from Sections 1.3 and 5.1 of
Ilse C. F. Ipsen and Arvind K. Saibaba, *Stable Rank and Intrinsic Dimension of Real and Complex
Matrices* (`arXiv:2407.21594v2`), operating on Mathlib's `Matrix`, `Matrix.Norms.Frobenius`,
`Matrix.Norms.L2Operator`, and `Matrix.schattenNorm` over an arbitrary `[RCLike 𝕜]`.

## Main declarations

- **Frobenius, operator, and block-matrix norm bridges (Section 1.3)**:
  - `Papers.«arxiv-2407.21594».frobenius_norm_sq_eq_re_trace_conjTranspose_mul`,
    `Papers.«arxiv-2407.21594».frobenius_norm_sq_eq_re_trace_mul_conjTranspose`,
    `Papers.«arxiv-2407.21594».schattenNorm_two_eq_frobenius`,
    `Papers.«arxiv-2407.21594».frobenius_norm_sq_diagonal`,
    `Papers.«arxiv-2407.21594».frobenius_norm_mul_left_of_conjTranspose_mul_self`,
    `Papers.«arxiv-2407.21594».frobenius_norm_mul_conjTranspose_of_conjTranspose_mul_self`,
    `Papers.«arxiv-2407.21594».frobenius_norm_sq_fromBlocks_zero`.
  - `Papers.«arxiv-2407.21594».l2_opNorm_mul_left_of_conjTranspose_mul_self`,
    `Papers.«arxiv-2407.21594».l2_opNorm_mul_conjTranspose_of_conjTranspose_mul_self`,
    `Papers.«arxiv-2407.21594».l2_opNorm_le_fromBlocks_left`,
    `Papers.«arxiv-2407.21594».l2_opNorm_le_fromBlocks_right`,
    `Papers.«arxiv-2407.21594».l2_opNorm_fromBlocks_zero`.
- **Schatten `p`-norm product and trace bounds (Section 5.1)**:
  - `Papers.«arxiv-2407.21594».schattenNorm_mul_le_l2_opNorm_mul`,
    `Papers.«arxiv-2407.21594».schattenNorm_mul_le_mul_l2_opNorm`,
    `Papers.«arxiv-2407.21594».norm_trace_le_schattenNorm_one`.
- **Positive semidefinite trace and Weyl monotonicity (Section 1.3)**:
  - `Papers.«arxiv-2407.21594».re_trace_nonneg_of_posSemidef`,
    `Papers.«arxiv-2407.21594».re_trace_eq_zero_iff_of_posSemidef`,
    `Papers.«arxiv-2407.21594».schattenNorm_one_eq_re_trace_of_posSemidef`,
    `Papers.«arxiv-2407.21594».eigenvalues₀_le_add_of_posSemidef`,
    `Papers.«arxiv-2407.21594».l2_opNorm_le_add_right_of_posSemidef`,
    `Papers.«arxiv-2407.21594».l2_opNorm_le_add_left_of_posSemidef`,
    `Papers.«arxiv-2407.21594».schattenNorm_le_add_right_of_posSemidef`,
    `Papers.«arxiv-2407.21594».re_trace_mul_le_l2_opNorm_mul_re_trace_of_posSemidef`.
- **Schatten `p`-norm inequalities and identities (Section 5.1)**:
  - `Papers.«arxiv-2407.21594».schattenNorm_le_rank_rpow_mul_l2_opNorm`,
    `Papers.«arxiv-2407.21594».schattenNorm_antitone_chain`,
    `Papers.«arxiv-2407.21594».tauCeti_schatten_antitone`,
    `Papers.«arxiv-2407.21594».schattenNorm_mul_le_mul`,
    `Papers.«arxiv-2407.21594».schattenNorm_mul_mul_le`,
    `Papers.«arxiv-2407.21594».schattenNorm_mul_left_of_conjTranspose_mul_self`,
    `Papers.«arxiv-2407.21594».schattenNorm_mul_conjTranspose_of_conjTranspose_mul_self`,
    `Papers.«arxiv-2407.21594».schattenNorm_isometry_mul_mul_conjTranspose`,
    `Papers.«arxiv-2407.21594».schattenNorm_conjTranspose_mul_self`,
    `Papers.«arxiv-2407.21594».schattenNorm_mul_conjTranspose_self`,
    `Papers.«arxiv-2407.21594».schattenNorm_diagonal`.
- **Counterexamples (Section 5.1)**:
  - `Papers.«arxiv-2407.21594».schattenNorm_mono_counterexample`,
    `Papers.«arxiv-2407.21594».schattenNorm_transpose_isometry_counterexample`.

## Source correspondence

Corresponds to `arXiv:2407.21594v2` (Ipsen and Saibaba):
- Section 1.3 (Notation and auxiliary results): rectangular isometric invariance and Weyl's
  monotonicity inequality (`\label{e_weyl}`):
  `l2_opNorm_mul_left_of_conjTranspose_mul_self`,
  `frobenius_norm_mul_left_of_conjTranspose_mul_self`,
  `eigenvalues₀_le_add_of_posSemidef`, `l2_opNorm_le_add_right_of_posSemidef`.
- Section 5.1 (`\label{l_pnorm}`, `\label{e_rank}`, `\label{e_mono}`, `\label{e_multp}`,
  `\label{e_ssm}`, `\label{e_uni}`): `schattenNorm_mul_le_l2_opNorm_mul`,
  `schattenNorm_mul_le_mul_l2_opNorm`, `norm_trace_le_schattenNorm_one`,
  `schattenNorm_le_rank_rpow_mul_l2_opNorm`, `schattenNorm_antitone_chain`,
  `tauCeti_schatten_antitone`, `schattenNorm_mul_le_mul`, `schattenNorm_mul_mul_le`,
  `schattenNorm_isometry_mul_mul_conjTranspose`, `schattenNorm_mono_counterexample`,
  `schattenNorm_transpose_isometry_counterexample`.

## Formalization notes

Two typographical discrepancies in Section 5.1 Lemma `\label{l_pnorm}` of `arXiv:2407.21594v2`
are corrected in the formalized statements and disproved as printed by explicit counterexamples:
1. Equation `\label{e_mono}` prints the inequalities reversed as
   `‖A‖₁ ≤ ‖A‖_p ≤ ‖A‖_q ≤ ‖A‖_∞` for `1 ≤ p ≤ q ≤ ∞`; the true direction for Schatten norms
   is antitone, `‖A‖_∞ ≤ ‖A‖_q ≤ ‖A‖_p ≤ ‖A‖₁` (`schattenNorm_antitone_chain`,
   `tauCeti_schatten_antitone`), while the printed direction is refuted on the `2 × 2` complex
   identity matrix (`schattenNorm_mono_counterexample`).
2. Equation `\label{e_uni}` writes the real transpose `Q₁ᵀ Q₁ = I_m`, `Q₂ᵀ Q₂ = I_n`, and
   `Q₁ A Q₂ᵀ` for complex matrices `Q₁, Q₂`; over `ℂ` isometric invariance requires the
   conjugate transpose `Q₁ᴴ Q₁ = I_m`, `Q₂ᴴ Q₂ = I_n`, and `Q₁ A Q₂ᴴ`
   (`schattenNorm_isometry_mul_mul_conjTranspose`), while the printed real-transpose identity is
   refuted over `ℂ` for all `p ∈ (0, ∞]` (`schattenNorm_transpose_isometry_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_21594

open Matrix
open scoped ComplexOrder ENNReal InnerProductSpace Matrix

/-! ### Helper Bridges for Frobenius and Operator Norms -/

section FrobeniusOpBridges

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n k l : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype k] [Fintype l]

private lemma frobenius_norm_sq_eq_sum_norm_sq (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp only [Real.rpow_two]

/-- The squared Frobenius norm equals `re Tr(Aᴴ * A)`. -/
theorem frobenius_norm_sq_eq_re_trace_conjTranspose_mul (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = RCLike.re (Aᴴ * A).trace := by
  rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_trace_conjTranspose_mul]

/-- The squared Frobenius norm equals `re Tr(A * Aᴴ)`. -/
theorem frobenius_norm_sq_eq_re_trace_mul_conjTranspose (A : Matrix m n 𝕜) :
    ‖A‖ ^ 2 = RCLike.re (A * Aᴴ).trace := by
  rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul, trace_mul_comm]

/-- The Schatten `2`-norm coincides with the Frobenius norm. -/
theorem schattenNorm_two_eq_frobenius [DecidableEq n] (A : Matrix m n 𝕜) :
    schattenNorm 2 A = ‖A‖ := by
  refine (sq_eq_sq₀ (schattenNorm_nonneg 2 A) (norm_nonneg A)).mp ?_
  rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul,
    frobenius_norm_sq_eq_re_trace_conjTranspose_mul]

/-- The squared Frobenius norm of a diagonal matrix is the sum of squared entry norms. -/
theorem frobenius_norm_sq_diagonal [DecidableEq n] (d : n → 𝕜) :
    ‖diagonal d‖ ^ 2 = ∑ i : n, ‖d i‖ ^ 2 := by
  rw [frobenius_norm_diagonal, PiLp.norm_sq_eq_of_L2]

/-- Left multiplication by a column-isometric matrix (`Qᴴ * Q = 1`) preserves the Frobenius
norm. -/
theorem frobenius_norm_mul_left_of_conjTranspose_mul_self [DecidableEq m]
    {Q : Matrix k m 𝕜} (hQ : Qᴴ * Q = 1) (A : Matrix m n 𝕜) :
    ‖Q * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg (Q * A)) (norm_nonneg A)).mp ?_
  rw [frobenius_norm_sq_eq_re_trace_conjTranspose_mul,
    frobenius_norm_sq_eq_re_trace_conjTranspose_mul,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, hQ, Matrix.one_mul]

/-- Right multiplication by `Qᴴ` for a column-isometric matrix (`Qᴴ * Q = 1`) preserves the
Frobenius norm. -/
theorem frobenius_norm_mul_conjTranspose_of_conjTranspose_mul_self [DecidableEq n]
    {Q : Matrix l n 𝕜} (hQ : Qᴴ * Q = 1) (A : Matrix m n 𝕜) :
    ‖A * Qᴴ‖ = ‖A‖ := by
  rw [← frobenius_norm_conjTranspose (A * Qᴴ), conjTranspose_mul, conjTranspose_conjTranspose,
    frobenius_norm_mul_left_of_conjTranspose_mul_self hQ Aᴴ, frobenius_norm_conjTranspose]

/-- The squared Frobenius norm of a block-diagonal matrix is the sum of the squared Frobenius
norms of its diagonal blocks. -/
theorem frobenius_norm_sq_fromBlocks_zero (A : Matrix m n 𝕜) (B : Matrix k l 𝕜) :
    ‖fromBlocks A 0 0 B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_norm_sq, frobenius_norm_sq_eq_sum_norm_sq,
    frobenius_norm_sq_eq_sum_norm_sq]
  simp [Fintype.sum_sum_type]

end FrobeniusOpBridges

/-! ### Rectangular Isometric Invariance and Block Bounds for `L2Operator` and Schatten Norms -/

section IsometryAndBlockOpNorm

open scoped Matrix.Norms.L2Operator

variable {𝕜 m n k l : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype k] [Fintype l]

private lemma norm_toEuclideanLin_mul_of_conjTranspose_mul_self [DecidableEq m] [DecidableEq n]
    {Q : Matrix k m 𝕜} (hQ : Qᴴ * Q = 1) (A : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n) :
    ‖(Q * A).toEuclideanLin x‖ = ‖A.toEuclideanLin x‖ := by
  classical
  have hQA : ((‖(Q * A).toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) =
      ⟪x, toEuclideanLin ((Q * A)ᴴ * (Q * A)) x⟫_𝕜 := by
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]
    simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using
      (Q * A).inner_toEuclideanLin_toEuclideanLin (1 : Matrix k k 𝕜) x
  have hA : ((‖A.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) = ⟪x, toEuclideanLin (Aᴴ * A) x⟫_𝕜 := by
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]
    simpa only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, Matrix.mul_one] using
      A.inner_toEuclideanLin_toEuclideanLin (1 : Matrix m m 𝕜) x
  have hsq : ‖(Q * A).toEuclideanLin x‖ ^ 2 = ‖A.toEuclideanLin x‖ ^ 2 := by
    exact_mod_cast (show ((‖(Q * A).toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) =
        ((‖A.toEuclideanLin x‖ ^ 2 : ℝ) : 𝕜) by
      rw [hQA, hA, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, hQ,
        Matrix.one_mul])
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Left multiplication by a column-isometric matrix (`Qᴴ * Q = 1`) preserves the Euclidean
operator norm. -/
theorem l2_opNorm_mul_left_of_conjTranspose_mul_self [DecidableEq m] [DecidableEq n]
    {Q : Matrix k m 𝕜} (hQ : Qᴴ * Q = 1) (A : Matrix m n 𝕜) : ‖Q * A‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq, sq, ← l2_opNorm_conjTranspose_mul_self (Q * A), ← l2_opNorm_conjTranspose_mul_self A,
    conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ Q, hQ, Matrix.one_mul]

/-- Right multiplication by `Qᴴ` for a column-isometric matrix (`Qᴴ * Q = 1`) preserves the
Euclidean operator norm. -/
theorem l2_opNorm_mul_conjTranspose_of_conjTranspose_mul_self [DecidableEq n] [DecidableEq l]
    {Q : Matrix l n 𝕜} (hQ : Qᴴ * Q = 1) (A : Matrix m n 𝕜) : ‖A * Qᴴ‖ = ‖A‖ := by
  classical
  rw [← l2_opNorm_conjTranspose (A * Qᴴ), conjTranspose_mul, conjTranspose_conjTranspose,
    l2_opNorm_mul_left_of_conjTranspose_mul_self hQ Aᴴ, l2_opNorm_conjTranspose]

/-- Left multiplication by a column-isometric matrix (`Qᴴ * Q = 1`) preserves every Schatten
`p`-quasinorm. -/
theorem schattenNorm_mul_left_of_conjTranspose_mul_self [DecidableEq m] [DecidableEq n]
    (p : ℝ) {Q : Matrix k m 𝕜} (hQ : Qᴴ * Q = 1) (A : Matrix m n 𝕜) :
    schattenNorm p (Q * A) = schattenNorm p A := by
  have hsv := LinearMap.singularValues_eq_of_norm_apply_eq
    (norm_toEuclideanLin_mul_of_conjTranspose_mul_self hQ A)
  simp only [schattenNorm_def, hsv]

/-- Right multiplication by `Qᴴ` for a column-isometric matrix (`Qᴴ * Q = 1`) preserves every
Schatten `p`-quasinorm (`p > 0`). -/
theorem schattenNorm_mul_conjTranspose_of_conjTranspose_mul_self [DecidableEq n] [DecidableEq l]
    {p : ℝ} (hp : 0 < p) {Q : Matrix l n 𝕜} (hQ : Qᴴ * Q = 1) (A : Matrix m n 𝕜) :
    schattenNorm p (A * Qᴴ) = schattenNorm p A := by
  classical
  rw [← schattenNorm_conjTranspose hp (A * Qᴴ), conjTranspose_mul, conjTranspose_conjTranspose,
    schattenNorm_mul_left_of_conjTranspose_mul_self p hQ Aᴴ, schattenNorm_conjTranspose hp]

/-- **Two-sided isometric invariance of Schatten `p`-quasinorms** (`p > 0`): if `Q₁ᴴ * Q₁ = 1`
and `Q₂ᴴ * Q₂ = 1`, then `schattenNorm p (Q₁ * A * Q₂ᴴ) = schattenNorm p A`. -/
theorem schattenNorm_isometry_mul_mul_conjTranspose [DecidableEq m] [DecidableEq n] [DecidableEq l]
    {p : ℝ} (hp : 0 < p) {Q₁ : Matrix k m 𝕜} {Q₂ : Matrix l n 𝕜}
    (hQ₁ : Q₁ᴴ * Q₁ = 1) (hQ₂ : Q₂ᴴ * Q₂ = 1) (A : Matrix m n 𝕜) :
    schattenNorm p (Q₁ * A * Q₂ᴴ) = schattenNorm p A := by
  rw [schattenNorm_mul_conjTranspose_of_conjTranspose_mul_self hp hQ₂,
    schattenNorm_mul_left_of_conjTranspose_mul_self p hQ₁]

private lemma norm_toEuclideanLin_fromBlocks_apply [DecidableEq n] [DecidableEq l]
    (A₁₁ : Matrix m n 𝕜) (A₁₂ : Matrix m l 𝕜) (A₂₁ : Matrix k n 𝕜) (A₂₂ : Matrix k l 𝕜)
    (x : EuclideanSpace 𝕜 (n ⊕ l)) :
    ‖(fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).toEuclideanLin x‖ ^ 2 =
      ‖A₁₁.toEuclideanLin (WithLp.toLp 2 (x.ofLp ∘ Sum.inl)) +
          A₁₂.toEuclideanLin (WithLp.toLp 2 (x.ofLp ∘ Sum.inr))‖ ^ 2 +
      ‖A₂₁.toEuclideanLin (WithLp.toLp 2 (x.ofLp ∘ Sum.inl)) +
          A₂₂.toEuclideanLin (WithLp.toLp 2 (x.ofLp ∘ Sum.inr))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · congr 1
    simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type]
  · congr 1
    simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type]

private lemma norm_toEuclideanLin_le_l2_opNorm [DecidableEq n] (A : Matrix m n 𝕜)
    (x : EuclideanSpace 𝕜 n) : ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  A.l2_opNorm_mulVec x

/-- The Euclidean operator norm of the upper-left block is bounded by that of the full block
matrix. -/
theorem l2_opNorm_le_fromBlocks_left [DecidableEq n] [DecidableEq l]
    (A₁₁ : Matrix m n 𝕜) (A₁₂ : Matrix m l 𝕜) (A₂₁ : Matrix k n 𝕜) (A₂₂ : Matrix k l 𝕜) :
    ‖A₁₁‖ ≤ ‖fromBlocks A₁₁ A₁₂ A₂₁ A₂₂‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x₁ ↦ ?_
  let x : EuclideanSpace 𝕜 (n ⊕ l) := WithLp.toLp 2 (Sum.elim x₁.ofLp 0)
  have hx : ‖x‖ = ‖x₁‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp [x, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type])
  have hle : ‖A₁₁.toEuclideanLin x₁‖ ≤ ‖(fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).toEuclideanLin x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_toEuclideanLin_fromBlocks_apply]
    have hx1 : WithLp.toLp 2 (x.ofLp ∘ Sum.inl) = x₁ := by ext i; simp [x]
    have hx2 : WithLp.toLp 2 (x.ofLp ∘ Sum.inr) = (0 : EuclideanSpace 𝕜 l) := by ext i; simp [x]
    simp [hx1, hx2]
  exact hle.trans (hx ▸ norm_toEuclideanLin_le_l2_opNorm (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) x)

/-- The Euclidean operator norm of the lower-right block is bounded by that of the full block
matrix. -/
theorem l2_opNorm_le_fromBlocks_right [DecidableEq n] [DecidableEq l]
    (A₁₁ : Matrix m n 𝕜) (A₁₂ : Matrix m l 𝕜) (A₂₁ : Matrix k n 𝕜) (A₂₂ : Matrix k l 𝕜) :
    ‖A₂₂‖ ≤ ‖fromBlocks A₁₁ A₁₂ A₂₁ A₂₂‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x₂ ↦ ?_
  let x : EuclideanSpace 𝕜 (n ⊕ l) := WithLp.toLp 2 (Sum.elim 0 x₂.ofLp)
  have hx : ‖x‖ = ‖x₂‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp [x, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type])
  have hle : ‖A₂₂.toEuclideanLin x₂‖ ≤ ‖(fromBlocks A₁₁ A₁₂ A₂₁ A₂₂).toEuclideanLin x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_toEuclideanLin_fromBlocks_apply]
    have hx1 : WithLp.toLp 2 (x.ofLp ∘ Sum.inl) = (0 : EuclideanSpace 𝕜 n) := by ext i; simp [x]
    have hx2 : WithLp.toLp 2 (x.ofLp ∘ Sum.inr) = x₂ := by ext i; simp [x]
    simp [hx1, hx2]
  exact hle.trans (hx ▸ norm_toEuclideanLin_le_l2_opNorm (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) x)

/-- The Euclidean operator norm of a block-diagonal matrix is the maximum of the Euclidean
operator norms of its diagonal blocks. -/
theorem l2_opNorm_fromBlocks_zero [DecidableEq n] [DecidableEq l]
    (A : Matrix m n 𝕜) (B : Matrix k l 𝕜) :
    ‖fromBlocks A 0 0 B‖ = max ‖A‖ ‖B‖ := by
  refine le_antisymm ?_
    (max_le (l2_opNorm_le_fromBlocks_left A 0 0 B) (l2_opNorm_le_fromBlocks_right A 0 0 B))
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg A)) fun x ↦ ?_
  set x₁ : EuclideanSpace 𝕜 n := WithLp.toLp 2 (x.ofLp ∘ Sum.inl)
  set x₂ : EuclideanSpace 𝕜 l := WithLp.toLp 2 (x.ofLp ∘ Sum.inr)
  have hx : ‖x‖ ^ 2 = ‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 := by
    simp [x₁, x₂, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have hM : 0 ≤ max ‖A‖ ‖B‖ := le_max_of_le_left (norm_nonneg A)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp ?_
  have hT :
      ‖((toEuclideanLin.trans LinearMap.toContinuousLinearMap) (fromBlocks A 0 0 B)) x‖ ^ 2 =
        ‖A.toEuclideanLin x₁‖ ^ 2 + ‖B.toEuclideanLin x₂‖ ^ 2 := by
    change ‖(fromBlocks A 0 0 B).toEuclideanLin x‖ ^ 2 = _
    rw [norm_toEuclideanLin_fromBlocks_apply]; simp [x₁, x₂]
  have hA : ‖A.toEuclideanLin x₁‖ ^ 2 ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖x₁‖ ^ 2 := by
    have h1 : ‖A.toEuclideanLin x₁‖ ≤ max ‖A‖ ‖B‖ * ‖x₁‖ :=
      (norm_toEuclideanLin_le_l2_opNorm A x₁).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hB : ‖B.toEuclideanLin x₂‖ ^ 2 ≤ (max ‖A‖ ‖B‖) ^ 2 * ‖x₂‖ ^ 2 := by
    have h1 : ‖B.toEuclideanLin x₂‖ ≤ max ‖A‖ ‖B‖ * ‖x₂‖ :=
      (norm_toEuclideanLin_le_l2_opNorm B x₂).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [hT, mul_pow, hx]; linarith

end IsometryAndBlockOpNorm

/-! ### Schatten `p`-Norm Product and Trace Bounds -/

section SchattenMulAndTraceBounds

open scoped Matrix.Norms.L2Operator

variable {𝕜 m l n : Type*} [RCLike 𝕜] [Fintype m] [Fintype l] [Fintype n]

private lemma tsum_singularValue_rpow [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix m n 𝕜) :
    (∑' k : ℕ,
        ((LinearMap.toContinuousLinearMap A.toEuclideanLin).singularValue k : ℝ≥0∞) ^ p) ^
        (1 / p) = ENNReal.ofReal (schattenNorm p A) := by
  let T := LinearMap.toContinuousLinearMap A.toEuclideanLin
  have hterm (k : ℕ) : (T.singularValue k : ℝ≥0∞) ^ p =
      ENNReal.ofReal ((A.toEuclideanLin.singularValues k) ^ p) := by
    have hsv : (T.singularValue k : ℝ) = A.toEuclideanLin.singularValues k := by
      simpa [T] using T.singularValue_eq_linearMap_singularValues k
    rw [← hsv, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hp.le]
  have htsum : ∑' k : ℕ, (T.singularValue k : ℝ≥0∞) ^ p =
      ENNReal.ofReal (∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p) := by
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.range (Fintype.card n))]
    · rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
            Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg k) p,
          ← Fin.sum_univ_eq_sum_range]
    · intro k hk
      have hge : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) ≤ k := by
        rw [finrank_euclideanSpace]; exact not_lt.mp (by simpa [Finset.mem_range] using hk)
      rw [A.toEuclideanLin.singularValues_of_finrank_le hge, Real.zero_rpow hp.ne',
        ENNReal.ofReal_zero]
  rw [htsum, schattenNorm_def]
  exact ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun (i : Fin (Fintype.card n)) _ ↦
      Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p)
    (one_div_pos.mpr hp).le

private lemma schattenNorm_le_of_singularValue_le {m₁ n₁ m₂ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] [DecidableEq n₁] [Fintype m₂] [Fintype n₂] [DecidableEq n₂]
    {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (X : Matrix m₁ n₁ 𝕜) (Y : Matrix m₂ n₂ 𝕜)
    (h : ∀ k : ℕ, ((LinearMap.toContinuousLinearMap X.toEuclideanLin).singularValue k : ℝ≥0∞) ≤
      ENNReal.ofReal c * (LinearMap.toContinuousLinearMap Y.toEuclideanLin).singularValue k) :
    schattenNorm p X ≤ c * schattenNorm p Y := by
  have hsum :
      ∑' k : ℕ, ((LinearMap.toContinuousLinearMap X.toEuclideanLin).singularValue k : ℝ≥0∞) ^ p ≤
        ENNReal.ofReal c ^ p * ∑' k : ℕ,
          ((LinearMap.toContinuousLinearMap Y.toEuclideanLin).singularValue k : ℝ≥0∞) ^ p := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun k ↦ (ENNReal.rpow_le_rpow (h k) hp.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg _ _ hp.le)
  have hrpow := ENNReal.rpow_le_rpow hsum (one_div_pos.mpr hp).le
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp).le, ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one, tsum_singularValue_rpow hp X,
    tsum_singularValue_rpow hp Y, ← ENNReal.ofReal_mul hc] at hrpow
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc (schattenNorm_nonneg p Y))).mp hrpow

/-- Left operator-norm ideal inequality for matrix Schatten quasinorms (`p > 0`):
`schattenNorm p (A * B) ≤ ‖A‖ * schattenNorm p B`. -/
theorem schattenNorm_mul_le_l2_opNorm_mul [DecidableEq l] [DecidableEq n] {p : ℝ} (hp : 0 < p)
    (A : Matrix m l 𝕜) (B : Matrix l n 𝕜) :
    schattenNorm p (A * B) ≤ ‖A‖ * schattenNorm p B := by
  refine schattenNorm_le_of_singularValue_le hp (norm_nonneg A) (A * B) B fun k ↦ ?_
  have hmul : LinearMap.toContinuousLinearMap (A * B).toEuclideanLin =
      (LinearMap.toContinuousLinearMap A.toEuclideanLin).comp
        (LinearMap.toContinuousLinearMap B.toEuclideanLin) := by
    ext1 x; change toLpLin 2 2 (A * B) x = (toLpLin 2 2 A ∘ₗ toLpLin 2 2 B) x; rw [toLpLin_mul_same]
  have hA : (‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖A‖ := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, l2_opNorm_def]; rfl
  rw [hmul, ← hA, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.mpr (ContinuousLinearMap.singularValue_comp_le_left _ _ k)

/-- Right operator-norm ideal inequality for matrix Schatten quasinorms (`p > 0`):
`schattenNorm p (A * B) ≤ schattenNorm p A * ‖B‖`. -/
theorem schattenNorm_mul_le_mul_l2_opNorm [DecidableEq l] [DecidableEq n] {p : ℝ} (hp : 0 < p)
    (A : Matrix m l 𝕜) (B : Matrix l n 𝕜) :
    schattenNorm p (A * B) ≤ schattenNorm p A * ‖B‖ := by
  rw [mul_comm]
  refine schattenNorm_le_of_singularValue_le hp (norm_nonneg B) (A * B) A fun k ↦ ?_
  have hmul : LinearMap.toContinuousLinearMap (A * B).toEuclideanLin =
      (LinearMap.toContinuousLinearMap A.toEuclideanLin).comp
        (LinearMap.toContinuousLinearMap B.toEuclideanLin) := by
    ext1 x; change toLpLin 2 2 (A * B) x = (toLpLin 2 2 A ∘ₗ toLpLin 2 2 B) x; rw [toLpLin_mul_same]
  have hB : (‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖B‖ := by
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, l2_opNorm_def]; rfl
  rw [hmul, ← hB, mul_comm, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.mpr (ContinuousLinearMap.singularValue_comp_le_right _ _ k)

/-- Trace–nuclear norm inequality: for every square matrix `A : Matrix n n 𝕜`,
`‖A.trace‖ ≤ schattenNorm 1 A`. -/
theorem norm_trace_le_schattenNorm_one [DecidableEq n] (A : Matrix n n 𝕜) :
    ‖A.trace‖ ≤ schattenNorm 1 A := by
  let T := A.toEuclideanLin
  let b := T.rightSingularBasis
  have htr : A.trace = ∑ i, ⟪b i, T (b i)⟫_𝕜 := by
    have h1 : A.trace = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n) T := by
      have hT : T = Matrix.toLin (EuclideanSpace.basisFun n 𝕜).toBasis
          (EuclideanSpace.basisFun n 𝕜).toBasis A := by
        simp only [T, toEuclideanLin_eq_toLin_orthonormal]
      rw [hT]; exact (Matrix.trace_toLin_eq A (EuclideanSpace.basisFun n 𝕜).toBasis).symm
    rw [h1, LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis T, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  rw [htr, schattenNorm_one]
  calc ‖∑ i, ⟪b i, T (b i)⟫_𝕜‖
      ≤ ∑ i, ‖⟪b i, T (b i)⟫_𝕜‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖b i‖ * ‖T (b i)‖ := Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm _ _
    _ = ∑ i : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)), T.singularValues i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [b.orthonormal.1 i, one_mul, T.norm_apply_rightSingularBasis i]
    _ = ∑ i : Fin (Fintype.card n), T.singularValues i :=
        Fintype.sum_equiv (finCongr finrank_euclideanSpace) _ _ fun i ↦ by simp

end SchattenMulAndTraceBounds

/-! ### Positive Semidefinite Trace and Weyl Monotonicity -/

section PosSemidefAux

open scoped Matrix.Norms.L2Operator

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-- The real part of the trace of a positive semidefinite matrix is nonnegative. -/
theorem re_trace_nonneg_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    0 ≤ RCLike.re A.trace := by
  simpa only [map_zero] using (RCLike.le_iff_re_im.mp hA.trace_nonneg).1

/-- For a positive semidefinite matrix `A`, `re Tr(A) = 0 ↔ A = 0`. -/
theorem re_trace_eq_zero_iff_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef) :
    RCLike.re A.trace = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ hA.trace_eq_zero_iff.mp ?_, fun h ↦ by simp [h]⟩
  have hle := RCLike.le_iff_re_im.mp hA.trace_nonneg
  simp only [map_zero] at hle
  exact RCLike.ext (by simp [h]) (by simp [← hle.2])

/-- For a positive semidefinite matrix `A`, the nuclear norm `schattenNorm 1 A` equals
`re Tr(A)`. -/
theorem schattenNorm_one_eq_re_trace_of_posSemidef [DecidableEq n] {A : Matrix n n 𝕜}
    (hA : A.PosSemidef) : schattenNorm 1 A = RCLike.re A.trace := by
  rw [schattenNorm_one]
  have htr : RCLike.re A.trace = ∑ i : n, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ RCLike.ofReal_re _
  rw [htr]
  refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
    fun k ↦ ?_
  rw [hA.isHermitian.eigenvalues_apply_equivOfCardEq,
    singularValues_toEuclideanLin_of_posSemidef hA]

/-- **Weyl's monotonicity theorem** for positive semidefinite matrices: adding a positive
semidefinite matrix `B` cannot decrease any sorted eigenvalue of `A`. -/
theorem eigenvalues₀_le_add_of_posSemidef [DecidableEq n] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (k : Fin (Fintype.card n)) :
    hA.isHermitian.eigenvalues₀ k ≤ (hA.add hB).isHermitian.eigenvalues₀ k := by
  have hpos : 0 < Fintype.card n := Nat.zero_lt_of_lt k.isLt
  let last : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hweyl := hA.isHermitian.le_eigenvalues₀_add hB.isHermitian (i := k) (j := last) (k := k)
    (by change (k : ℕ) + Fintype.card n ≤ (k : ℕ) + (Fintype.card n - 1) + 1; omega)
  exact (le_add_of_nonneg_right (hB.eigenvalues₀_nonneg last)).trans hweyl

/-- For positive semidefinite matrices `A, B`, Weyl's monotonicity theorem gives
`‖A‖ ≤ ‖A + B‖`. -/
theorem l2_opNorm_le_add_right_of_posSemidef [DecidableEq n] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : ‖A‖ ≤ ‖A + B‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim A 0, norm_zero]; exact norm_nonneg _
  · rw [hA.l2_opNorm_eq_eigenvalues₀_zero, (hA.add hB).l2_opNorm_eq_eigenvalues₀_zero]
    exact eigenvalues₀_le_add_of_posSemidef hA hB ⟨0, Fintype.card_pos⟩

/-- For positive semidefinite matrices `A, B`, Weyl's monotonicity theorem gives
`‖B‖ ≤ ‖A + B‖`. -/
theorem l2_opNorm_le_add_left_of_posSemidef [DecidableEq n] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : ‖B‖ ≤ ‖A + B‖ := by
  simpa only [add_comm] using l2_opNorm_le_add_right_of_posSemidef hB hA

/-- For positive semidefinite matrices `A, B` and `p > 0`,
`schattenNorm p A ≤ schattenNorm p (A + B)`. -/
theorem schattenNorm_le_add_right_of_posSemidef [DecidableEq n] {A B : Matrix n n 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {p : ℝ} (hp : 0 < p) :
    schattenNorm p A ≤ schattenNorm p (A + B) := by
  rw [schattenNorm_def, schattenNorm_def]
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun (i : Fin (Fintype.card n)) _ ↦
      Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p)
    (Finset.sum_le_sum fun i _ ↦ ?_) (one_div_pos.mpr hp).le
  rw [singularValues_toEuclideanLin_of_posSemidef hA,
    singularValues_toEuclideanLin_of_posSemidef (hA.add hB)]
  exact Real.rpow_le_rpow (hA.eigenvalues₀_nonneg i)
    (eigenvalues₀_le_add_of_posSemidef hA hB i) hp.le

/-- Trace-norm bound for a product of a matrix `A` and a positive semidefinite matrix `B`:
`re Tr(A * B) ≤ ‖A‖ * re Tr(B)`. -/
theorem re_trace_mul_le_l2_opNorm_mul_re_trace_of_posSemidef [DecidableEq n] {A B : Matrix n n 𝕜}
    (hB : B.PosSemidef) :
    RCLike.re (A * B).trace ≤ ‖A‖ * RCLike.re B.trace := by
  have h1 : RCLike.re (A * B).trace ≤ ‖(A * B).trace‖ := RCLike.re_le_norm _
  have h2 : ‖(A * B).trace‖ ≤ schattenNorm 1 (A * B) := norm_trace_le_schattenNorm_one (A * B)
  have h3 : schattenNorm 1 (A * B) ≤ ‖A‖ * schattenNorm 1 B :=
    schattenNorm_mul_le_l2_opNorm_mul zero_lt_one A B
  rw [schattenNorm_one_eq_re_trace_of_posSemidef hB] at h3
  exact (h1.trans h2).trans h3

end PosSemidefAux

/-! ### Schatten `p`-Norm Properties and Gram/Diagonal Identities -/

section SchattenNormProps

open scoped Matrix.Norms.L2Operator

variable {𝕜 m n k l : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype k] [Fintype l]

/-- **Rank upper bound for Schatten `p`-quasinorms** (`p > 0`):
`schattenNorm p A ≤ (A.rank : ℝ) ^ (1 / p) * ‖A‖`. -/
theorem schattenNorm_le_rank_rpow_mul_l2_opNorm [DecidableEq n] {p : ℝ} (hp : 0 < p)
    (A : Matrix m n 𝕜) :
    schattenNorm p A ≤ (A.rank : ℝ) ^ (1 / p) * ‖A‖ := by
  have h0 : ‖A‖ = A.toEuclideanLin.singularValues 0 :=
    l2_opNorm_def A ▸ A.toEuclideanLin.norm_toContinuousLinearMap_eq_singularValues_zero
  have hrank : A.rank = Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin) :=
    A.rank_eq_finrank_range_toEuclideanLin
  let S : Finset (Fin (Fintype.card n)) :=
    Finset.univ.filter fun i : Fin (Fintype.card n) ↦ i.val < A.rank
  have hsum :
      ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p ≤
        (A.rank : ℝ) * ‖A‖ ^ p := by
    have hsplit :
        ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p =
          ∑ i ∈ S, (A.toEuclideanLin.singularValues i) ^ p := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (Fintype.card n) ↦ i.val < A.rank)]
      have htail :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card n) ↦ ¬ i.val < A.rank),
              (A.toEuclideanLin.singularValues i) ^ p = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hge : Module.finrank 𝕜 (LinearMap.range A.toEuclideanLin) ≤ i.val := by
          rw [← hrank]; exact not_lt.mp (Finset.mem_filter.mp hi).2
        rw [A.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr hge,
          Real.zero_rpow hp.ne']
      rw [htail, add_zero]
    rw [hsplit]
    have hcard_le : S.card ≤ A.rank := by
      calc S.card
          = (S.image Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range A.rank).card := Finset.card_le_card fun x hx ↦ by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        _ = A.rank := Finset.card_range A.rank
    calc ∑ i ∈ S, (A.toEuclideanLin.singularValues i) ^ p
        ≤ ∑ _i ∈ S, ‖A‖ ^ p := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [h0]
          exact Real.rpow_le_rpow (A.toEuclideanLin.singularValues_nonneg i)
            (A.toEuclideanLin.singularValues_antitone (Nat.zero_le _)) hp.le
      _ = (S.card : ℝ) * ‖A‖ ^ p := by simp
      _ ≤ (A.rank : ℝ) * ‖A‖ ^ p :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le)
            (Real.rpow_nonneg (norm_nonneg A) p)
  rw [schattenNorm_def]
  calc (∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ p) ^ (1 / p)
      ≤ ((A.rank : ℝ) * ‖A‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun (i : Fin (Fintype.card n)) _ ↦
            Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) p)
          hsum (one_div_pos.mpr hp).le
    _ = (A.rank : ℝ) ^ (1 / p) * ‖A‖ := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg A) p),
          ← Real.rpow_mul (norm_nonneg A), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **Monotonicity chain for Schatten norms**: for `1 ≤ p ≤ q`,
`‖A‖ ≤ schattenNorm q A ≤ schattenNorm p A ≤ schattenNorm 1 A`. -/
theorem schattenNorm_antitone_chain [DecidableEq n] {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (A : Matrix m n 𝕜) :
    ‖A‖ ≤ schattenNorm q A ∧ schattenNorm q A ≤ schattenNorm p A ∧
      schattenNorm p A ≤ schattenNorm 1 A :=
  ⟨l2_opNorm_le_schattenNorm (zero_lt_one.trans_le (hp.trans hpq)) A,
    schattenNorm_anti_left (zero_lt_one.trans_le hp) hpq A,
    schattenNorm_anti_left zero_lt_one hp A⟩

/-- **Extended-exponent monotonicity for Schatten seminorms**: for `1 ≤ p ≤ q ≤ ∞`,
the Schatten `q`-seminorm is at most the Schatten `p`-seminorm. -/
theorem tauCeti_schatten_antitone [DecidableEq n] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (A : Matrix m n 𝕜) :
    TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) q
        A.toEuclideanLin ≤
      TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) p
        A.toEuclideanLin := by
  by_cases hq : q = ⊤
  · subst hq
    rw [TauCeti.UnitarilyInvariantSeminorm.schatten_top]
    exact TauCeti.UnitarilyInvariantSeminorm.opNorm_apply_le_schatten_apply p A.toEuclideanLin
  · have hp : p ≠ ⊤ := ne_top_of_le_ne_top hq hpq
    rw [← schattenNorm_eq_tauCeti_schatten hq A, ← schattenNorm_eq_tauCeti_schatten hp A]
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
    exact schattenNorm_anti_left hp_pos (ENNReal.toReal_mono hq hpq) A

/-- **Submultiplicativity of Schatten `p`-quasinorms** (`p > 0`):
`schattenNorm p (A * B) ≤ schattenNorm p A * schattenNorm p B`. -/
theorem schattenNorm_mul_le_mul [DecidableEq k] [DecidableEq n] {p : ℝ} (hp : 0 < p)
    (A : Matrix m k 𝕜) (B : Matrix k n 𝕜) :
    schattenNorm p (A * B) ≤ schattenNorm p A * schattenNorm p B :=
  (schattenNorm_mul_le_l2_opNorm_mul hp A B).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_le_schattenNorm hp A) (schattenNorm_nonneg p B))

/-- **Strong submultiplicativity of Schatten `p`-quasinorms** (`p > 0`):
`schattenNorm p (C * A * B) ≤ ‖C‖ * ‖B‖ * schattenNorm p A`. -/
theorem schattenNorm_mul_mul_le [DecidableEq m] [DecidableEq n] [DecidableEq l] {p : ℝ}
    (hp : 0 < p) (C : Matrix k m 𝕜) (A : Matrix m n 𝕜) (B : Matrix n l 𝕜) :
    schattenNorm p (C * A * B) ≤ ‖C‖ * ‖B‖ * schattenNorm p A := by
  calc schattenNorm p (C * A * B)
      ≤ schattenNorm p (C * A) * ‖B‖ := schattenNorm_mul_le_mul_l2_opNorm hp (C * A) B
    _ ≤ (‖C‖ * schattenNorm p A) * ‖B‖ :=
        mul_le_mul_of_nonneg_right (schattenNorm_mul_le_l2_opNorm_mul hp C A) (norm_nonneg B)
    _ = ‖C‖ * ‖B‖ * schattenNorm p A := by ring

/-- **Gram matrix identity for Schatten `p`-quasinorms** (`p > 0`):
`schattenNorm p (Aᴴ * A) = schattenNorm (2 * p) A ^ 2`. -/
theorem schattenNorm_conjTranspose_mul_self [DecidableEq n] {p : ℝ} (hp : 0 < p)
    (A : Matrix m n 𝕜) :
    schattenNorm p (Aᴴ * A) = schattenNorm (2 * p) A ^ 2 := by
  classical
  have hG : (Aᴴ * A).PosSemidef := posSemidef_conjTranspose_mul_self A
  have hsv (i : Fin (Fintype.card n)) :
      (Aᴴ * A).toEuclideanLin.singularValues i = A.toEuclideanLin.singularValues i ^ 2 := by
    rw [singularValues_toEuclideanLin_of_posSemidef hG]
    have hcomp : (Aᴴ * A).toEuclideanLin =
        LinearMap.adjoint A.toEuclideanLin ∘ₗ A.toEuclideanLin := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint]
      simpa only [toEuclideanLin] using toLpLin_mul_same (p := 2) Aᴴ A
    rw [A.toEuclideanLin.sq_singularValues_fin finrank_euclideanSpace i]
    exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr hcomp
      (isSymmetric_toEuclideanLin_iff.mpr hG.isHermitian)
      A.toEuclideanLin.isSymmetric_adjoint_comp_self finrank_euclideanSpace) i
  have hsum_eq :
      ∑ i : Fin (Fintype.card n), ((Aᴴ * A).toEuclideanLin.singularValues i) ^ p =
        ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ (2 * p) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsv i, ← Real.rpow_natCast, ← Real.rpow_mul (A.toEuclideanLin.singularValues_nonneg i)]
    norm_num
  have hsum_nonneg :
      0 ≤ ∑ i : Fin (Fintype.card n), (A.toEuclideanLin.singularValues i) ^ (2 * p) :=
    Finset.sum_nonneg fun (i : Fin (Fintype.card n)) _ ↦
      Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) (2 * p)
  rw [schattenNorm_def, schattenNorm_def, hsum_eq, ← Real.rpow_natCast,
    ← Real.rpow_mul hsum_nonneg]
  congr 1; push_cast; field_simp [hp.ne']

/-- **Target Gram matrix identity for Schatten `p`-quasinorms** (`p > 0`):
`schattenNorm p (A * Aᴴ) = schattenNorm (2 * p) A ^ 2`. -/
theorem schattenNorm_mul_conjTranspose_self [DecidableEq m] [DecidableEq n] {p : ℝ} (hp : 0 < p)
    (A : Matrix m n 𝕜) :
    schattenNorm p (A * Aᴴ) = schattenNorm (2 * p) A ^ 2 := by
  have h := schattenNorm_conjTranspose_mul_self hp Aᴴ
  rw [conjTranspose_conjTranspose, schattenNorm_conjTranspose (by positivity) A] at h
  exact h

/-- **Schatten `p`-quasinorm of a diagonal matrix**:
`schattenNorm p (diagonal d) = (∑ i, ‖d i‖ ^ p) ^ (1 / p)` for any real exponent `p`. -/
theorem schattenNorm_diagonal [DecidableEq n] (p : ℝ) (d : n → 𝕜) :
    schattenNorm p (diagonal d) = (∑ i : n, ‖d i‖ ^ p) ^ (1 / p) := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let f : Fin (Fintype.card n) → ℝᵒᵈ := fun k ↦ OrderDual.toDual ‖d (e k)‖
  let σ : Equiv.Perm (Fin (Fintype.card n)) := Tuple.sort f
  let π : Fin (Fintype.card n) ≃ n := σ.trans e
  have hanti : Antitone fun k : Fin (Fintype.card n) ↦ ‖d (π k)‖ :=
    fun _ _ hij ↦ Tuple.monotone_sort f hij
  have hdiag (k : Fin (Fintype.card n)) :
      (diagonal d).toEuclideanLin.singularValues k = ‖d (π k)‖ := by
    simpa only [toEuclideanLin_eq_toLin_orthonormal] using
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun n 𝕜) d π hanti k
  rw [schattenNorm_def]
  congr 1
  simp_rw [hdiag]
  exact Fintype.sum_equiv π _ _ fun _ ↦ rfl

end SchattenNormProps

section SchattenNormErrata

open scoped Matrix.Norms.L2Operator

/-- Counterexample disproving increasing monotonicity of Schatten `p`-norms in `p`: on the
`2 × 2` complex identity matrix `A = 1`, `‖A‖ = 1 < √2 = schattenNorm 2 A < 2 = schattenNorm 1 A`,
so neither `schattenNorm 1 A ≤ schattenNorm 2 A` nor `schattenNorm 2 A ≤ ‖A‖` holds. -/
theorem schattenNorm_mono_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    ‖A‖ = 1 ∧ schattenNorm 2 A = √2 ∧ schattenNorm 1 A = 2 ∧
      ‖A‖ < schattenNorm 2 A ∧ schattenNorm 2 A < schattenNorm 1 A ∧
      ¬ schattenNorm 1 A ≤ schattenNorm 2 A ∧ ¬ schattenNorm 2 A ≤ ‖A‖ := by
  intro A
  have hop : ‖A‖ = 1 := by
    rw [show A = diagonal (fun _ : Fin 2 ↦ (1 : ℂ)) from Matrix.diagonal_one.symm,
      l2_opNorm_diagonal]
    simp [Pi.norm_def, Finset.sup_const]
  have hs2 : schattenNorm 2 A = √2 := by
    rw [schattenNorm_one_fin_two, Real.sqrt_eq_rpow]
  have hs1 : schattenNorm 1 A = 2 := by
    rw [schattenNorm_one_fin_two]
    norm_num
  have h12 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h23 : √2 < (2 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨hop, hs2, hs1, ?_, ?_, ?_, ?_⟩
  · rw [hop, hs2]; exact h12
  · rw [hs2, hs1]; exact h23
  · rw [hs1, hs2]; exact not_le_of_gt h23
  · rw [hs2, hop]; exact not_le_of_gt h12

/-- Counterexample disproving real-transpose isometric invariance of Schatten `p`-quasinorms and
the Euclidean operator norm over `ℂ`: for `Q₁ = Matrix.of ![![((√2 : ℝ) : ℂ)], ![Complex.I]]`,
`Q₂ = 1`, and `A = 1`, one has `Q₁ᵀ * Q₁ = 1` and `Q₂ᵀ * Q₂ = 1`, yet
`schattenNorm p (Q₁ * A * Q₂ᵀ) = √3 ≠ 1 = schattenNorm p A` for every `p > 0` and
`‖Q₁ * A * Q₂ᵀ‖ = √3 ≠ 1 = ‖A‖`. -/
theorem schattenNorm_transpose_isometry_counterexample :
    let Q₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![((√2 : ℝ) : ℂ)], ![Complex.I]]
    let Q₂ : Matrix (Fin 1) (Fin 1) ℂ := 1
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    Q₁ᵀ * Q₁ = 1 ∧ Q₂ᵀ * Q₂ = 1 ∧
      (∀ p : ℝ, 0 < p →
        schattenNorm p (Q₁ * A * Q₂ᵀ) = √3 ∧ schattenNorm p A = 1 ∧
          schattenNorm p (Q₁ * A * Q₂ᵀ) ≠ schattenNorm p A) ∧
      ‖Q₁ * A * Q₂ᵀ‖ = √3 ∧ ‖A‖ = 1 ∧ ‖Q₁ * A * Q₂ᵀ‖ ≠ ‖A‖ := by
  intro Q₁ Q₂ A
  have hsq2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = (2 : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hQ1T : Q₁ᵀ * Q₁ = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Q₁, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq, Complex.I_mul_I]
    rw [hsq2]; norm_num
  have hQ2T : Q₂ᵀ * Q₂ = 1 := by simp [Q₂]
  have hprod : Q₁ * A * Q₂ᵀ = Q₁ := by simp [A, Q₂]
  have hgram : Q₁ᴴ * Q₁ = diagonal (fun _ : Fin 1 ↦ (3 : ℂ)) := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Q₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply_eq,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_mul, Complex.I_mul_I]
    rw [hsq2]; norm_num
  have hsqrt3_ne_one : √3 ≠ (1 : ℝ) := by
    intro h
    have hsq : √3 ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
    norm_num at hsq
  have hA_op : ‖A‖ = 1 := by
    rw [show A = diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) from Matrix.diagonal_one.symm,
      l2_opNorm_diagonal]
    simp [Pi.norm_def]
  have hQ1_op : ‖Q₁‖ = √3 := by
    refine (sq_eq_sq₀ (norm_nonneg Q₁) (Real.sqrt_nonneg 3)).mp ?_
    rw [sq, ← l2_opNorm_conjTranspose_mul_self Q₁, hgram, l2_opNorm_diagonal,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    simp [Pi.norm_def]
  refine ⟨hQ1T, hQ2T, fun p hp ↦ ?_, hprod.symm ▸ hQ1_op, hA_op, ?_⟩
  · have hQ1_p : schattenNorm p Q₁ = √3 := by
      refine (sq_eq_sq₀ (schattenNorm_nonneg p Q₁) (Real.sqrt_nonneg 3)).mp ?_
      have h2 : schattenNorm (p / 2) (Q₁ᴴ * Q₁) = schattenNorm p Q₁ ^ 2 := by
        simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using
          schattenNorm_conjTranspose_mul_self (half_pos hp) Q₁
      rw [← h2, hgram, schattenNorm_diagonal, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have h3norm : ‖(3 : ℂ)‖ = (3 : ℝ) := by norm_num
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h3norm]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        mul_one_div_cancel (half_pos hp).ne', Real.rpow_one]
    have hA_p : schattenNorm p A = 1 := by
      rw [show A = diagonal (fun _ : Fin 1 ↦ (1 : ℂ)) from Matrix.diagonal_one.symm,
        schattenNorm_diagonal]
      simp
    rw [hprod, hQ1_p, hA_p]
    exact ⟨rfl, rfl, hsqrt3_ne_one⟩
  · rw [hprod, hQ1_op, hA_op]
    exact hsqrt3_ne_one

end SchattenNormErrata

end Papers.arxiv_2407_21594
