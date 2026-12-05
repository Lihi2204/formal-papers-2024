module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alaeddine Zahir, Khalide Jbilou, Ahmed
   Ratnani, "Higher order multi-dimension reduction methods via Einstein product",
   arXiv:2403.18171v3, https://arxiv.org/abs/2403.18171v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.TensorProduct.Einstein.Spectral
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Shared Graph, Matrix, and Einstein-Tensor Definitions for Multi-Dimension Reduction

This module defines the shared graph-Laplacian, neighborhood-reconstruction, Gaussian,
and repulsion weight matrices together with the matrix and higher-order Einstein-tensor dimension
reduction objective functionals studied in `arXiv:2403.18171v3` under standard Lean axioms, reusing
`Matrix.centeringProj` from `PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh`.

## Main declarations

* `Papers.arxiv_2403_18171.onesVec`, `Papers.arxiv_2403_18171.degreeMatrix`,
  `Papers.arxiv_2403_18171.sqrtDegreeMatrix`, `Papers.arxiv_2403_18171.invSqrtDegreeMatrix`,
  `Papers.arxiv_2403_18171.graphLaplacian`, `Papers.arxiv_2403_18171.normalizedWeightMatrix`,
  `Papers.arxiv_2403_18171.normalizedLaplacian`, `Papers.arxiv_2403_18171.lleMatrix`,
  `Papers.arxiv_2403_18171.lleErrataWeightMatrix`,
  `Papers.arxiv_2403_18171.posSemidef_centeringProj`,
  `Papers.arxiv_2403_18171.centeredGramMatrix`: spectral graph and centering matrices with
  symmetry, kernel, idempotence, and positivity laws.
* `Papers.arxiv_2403_18171.matrixColVec`, `Papers.arxiv_2403_18171.matrixLocalityLoss`,
  `Papers.arxiv_2403_18171.matrixReconstructionLoss`,
  `Papers.arxiv_2403_18171.matrixVarianceLoss`: Euclidean column embeddings and matrix loss
  functions `ϕ₁`, `ϕ₂`, and `Φ₃`.
* `Papers.arxiv_2403_18171.gaussianWeightMatrix`,
  `Papers.arxiv_2403_18171.gaussianThresholdWeightMatrix`,
  `Papers.arxiv_2403_18171.meanTensor`, `Papers.arxiv_2403_18171.pcaObjective`,
  `Papers.arxiv_2403_18171.onppObjective`, `Papers.arxiv_2403_18171.olppObjective`:
  higher-order weight matrices, sample mean tensor, and Einstein-tensor loss objectives.
* `Papers.arxiv_2403_18171.channelDataSlice`,
  `Papers.arxiv_2403_18171.ofChannelProjectors`,
  `Papers.arxiv_2403_18171.multiWeightOnppObjective`,
  `Papers.arxiv_2403_18171.multiWeightOlppObjective`: channel-slice extraction, projector
  concatenation, and multi-weight ONPP/OLPP objectives.
* `Papers.arxiv_2403_18171.repulsionWeightMatrix`,
  `Papers.arxiv_2403_18171.supervisedRepulsionWeightMatrix`: class-label repulsion graph
  weights and combined supervised weight matrices.

## Source correspondence

Corresponds to `Main.tex` (`arXiv:2403.18171v3`):
* Section 2 (, lines 83--105): `onesVec`, `degreeMatrix`, `sqrtDegreeMatrix`,
  `invSqrtDegreeMatrix`, `graphLaplacian`, `normalizedWeightMatrix`, `normalizedLaplacian`,
  `lleMatrix`, `posSemidef_centeringProj` (for `Matrix.centeringProj (Fin n)`), `matrixColVec`,
  `matrixLocalityLoss`, `matrixReconstructionLoss`,
  `matrixVarianceLoss`.
* Section 4 (, lines 460--760): `gaussianWeightMatrix`,
  `gaussianThresholdWeightMatrix`, `meanTensor`, `pcaObjective`,
  `onppObjective`, `olppObjective`,
  `channelDataSlice`, `ofChannelProjectors`, `multiWeightOnppObjective`,
  `multiWeightOlppObjective`, `lleErrataWeightMatrix`.
* Section 5 (, lines 840--1007): `centeredGramMatrix`,
  `repulsionWeightMatrix`, `supervisedRepulsionWeightMatrix`.

## Formalization notes

None in this definitions module; see `Papers/arxiv_2403_18171/README.md` (`## Formalization
Notes`) for downstream statement notes.
-/

public section

namespace Papers.arxiv_2403_18171

open Matrix EinsteinTensor

/-! ### 1. Graph, Laplacian, Neighborhood, and Centering Matrices -/

section GraphAndCentering

/-- All-ones column vector `𝟏 ∈ ℝ^n`. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

/-- Definitional expansion of `onesVec`. -/
theorem onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl

/-- For `0 < n`, `onesVec n` is nonzero. -/
theorem onesVec_ne_zero {n : ℕ} (hn : 0 < n) : onesVec n ≠ 0 := by
  intro h
  have h0 := congr_fun h ⟨0, hn⟩
  simp at h0

/-- Diagonal weighted degree matrix `D = diag(∑_j W_{i,j})`. -/
def degreeMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ ∑ j : Fin n, W i j

/-- Definitional expansion of `degreeMatrix`. -/
theorem degreeMatrix_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    degreeMatrix W = Matrix.diagonal fun i ↦ ∑ j : Fin n, W i j := by rfl

@[simp, grind =]
theorem degreeMatrix_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    degreeMatrix W i j = if i = j then ∑ k : Fin n, W i k else 0 := by
  simp [degreeMatrix_def, Matrix.diagonal_apply]

/-- `degreeMatrix W` is symmetric. -/
theorem isSymm_degreeMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    (degreeMatrix W).IsSymm :=
  Matrix.isSymm_diagonal _

/-- `degreeMatrix W` is positive semidefinite when every row sum of `W` is nonnegative. -/
theorem posSemidef_degreeMatrix_of_nonneg {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, W i j) : (degreeMatrix W).PosSemidef := by
  rw [degreeMatrix_def]
  exact Matrix.PosSemidef.diagonal hnn

/-- `degreeMatrix W` is positive definite when every row sum of `W` is strictly positive. -/
theorem posDef_degreeMatrix_of_pos {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) : (degreeMatrix W).PosDef := by
  rw [degreeMatrix_def]
  exact Matrix.PosDef.diagonal hpos

/-- Diagonal square-root degree matrix `D^{1/2} = diag(√(∑_j W_{i,j}))`. -/
noncomputable def sqrtDegreeMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ Real.sqrt (∑ j : Fin n, W i j)

/-- Definitional expansion of `sqrtDegreeMatrix`. -/
theorem sqrtDegreeMatrix_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    sqrtDegreeMatrix W = Matrix.diagonal fun i ↦ Real.sqrt (∑ j : Fin n, W i j) := by rfl

@[simp, grind =]
theorem sqrtDegreeMatrix_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    sqrtDegreeMatrix W i j = if i = j then Real.sqrt (∑ k : Fin n, W i k) else 0 := by
  simp [sqrtDegreeMatrix_def, Matrix.diagonal_apply]

/-- `sqrtDegreeMatrix W` is symmetric. -/
theorem isSymm_sqrtDegreeMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    (sqrtDegreeMatrix W).IsSymm :=
  Matrix.isSymm_diagonal _

/-- When every row sum of `W` is nonnegative, `D^{1/2} * D^{1/2} = D`. -/
theorem sqrtDegreeMatrix_mul_self_of_nonneg {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, W i j) :
    sqrtDegreeMatrix W * sqrtDegreeMatrix W = degreeMatrix W := by
  rw [sqrtDegreeMatrix_def, degreeMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  exact Real.mul_self_sqrt (hnn i)

/-- Diagonal inverse-square-root degree matrix `D^{-1/2} = diag((√(∑_j W_{i,j}))⁻¹)`. -/
noncomputable def invSqrtDegreeMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ (Real.sqrt (∑ j : Fin n, W i j))⁻¹

/-- Definitional expansion of `invSqrtDegreeMatrix`. -/
theorem invSqrtDegreeMatrix_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    invSqrtDegreeMatrix W =
      Matrix.diagonal fun i ↦ (Real.sqrt (∑ j : Fin n, W i j))⁻¹ := by rfl

@[simp, grind =]
theorem invSqrtDegreeMatrix_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    invSqrtDegreeMatrix W i j =
      if i = j then (Real.sqrt (∑ k : Fin n, W i k))⁻¹ else 0 := by
  simp [invSqrtDegreeMatrix_def, Matrix.diagonal_apply]

/-- `invSqrtDegreeMatrix W` is symmetric. -/
theorem isSymm_invSqrtDegreeMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    (invSqrtDegreeMatrix W).IsSymm :=
  Matrix.isSymm_diagonal _

/-- When every row sum of `W` is strictly positive, `D^{1/2} * D^{-1/2} = I_n`. -/
theorem sqrtDegreeMatrix_mul_invSqrtDegreeMatrix_of_pos {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) :
    sqrtDegreeMatrix W * invSqrtDegreeMatrix W = 1 := by
  rw [sqrtDegreeMatrix_def, invSqrtDegreeMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hpos i)).ne']
  · simp [hij]

/-- When every row sum of `W` is strictly positive, `D^{-1/2} * D^{1/2} = I_n`. -/
theorem invSqrtDegreeMatrix_mul_sqrtDegreeMatrix_of_pos {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) :
    invSqrtDegreeMatrix W * sqrtDegreeMatrix W = 1 := by
  rw [invSqrtDegreeMatrix_def, sqrtDegreeMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hpos i)).ne']
  · simp [hij]

/-- Unnormalized graph Laplacian `L = D - W`. -/
def graphLaplacian {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  degreeMatrix W - W

/-- Definitional expansion of `graphLaplacian`. -/
theorem graphLaplacian_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    graphLaplacian W = degreeMatrix W - W := by rfl

@[simp, grind =]
theorem graphLaplacian_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    graphLaplacian W i j = (if i = j then ∑ k : Fin n, W i k else 0) - W i j := by
  simp [graphLaplacian_def]

/-- `graphLaplacian W` is symmetric whenever `W` is symmetric. -/
theorem isSymm_graphLaplacian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) :
    (graphLaplacian W).IsSymm :=
  (isSymm_degreeMatrix W).sub hW

/-- The all-ones vector `onesVec n` lies in the kernel of `graphLaplacian W`. -/
@[simp, grind =]
theorem graphLaplacian_mulVec_onesVec {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    graphLaplacian W *ᵥ onesVec n = 0 := by
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Quadratic-form identity `xᵀ L x = (1 / 2) ∑_{i,j} W_{i,j} (x_i - x_j)^2` for symmetric `W`. -/
theorem dotProduct_mulVec_graphLaplacian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (graphLaplacian W *ᵥ x) =
      ((1 : ℝ) / 2) * ∑ i : Fin n, ∑ j : Fin n, W i j * (x i - x j) ^ 2 := by
  have hrow : ∀ i : Fin n,
      x i * ((graphLaplacian W *ᵥ x) i) =
        (∑ j : Fin n, W i j * x i ^ 2) - ∑ j : Fin n, W i j * (x i * x j) := fun i ↦ by
    have hmul : (graphLaplacian W *ᵥ x) i =
        (∑ j : Fin n, W i j) * x i - ∑ j : Fin n, W i j * x j := by
      simp only [Matrix.mulVec, dotProduct, graphLaplacian_apply, sub_mul, Finset.sum_sub_distrib,
        ite_mul, MulZeroClass.zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_mul]
    rw [hmul, mul_sub]; congr 1
    · rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hL : x ⬝ᵥ (graphLaplacian W *ᵥ x) =
      (∑ i : Fin n, ∑ j : Fin n, W i j * x i ^ 2) -
        ∑ i : Fin n, ∑ j : Fin n, W i j * (x i * x j) := by
    simp only [dotProduct, hrow, Finset.sum_sub_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, W i j * x j ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, W i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hW.apply j i]
  have hexp : ∑ i : Fin n, ∑ j : Fin n, W i j * (x i - x j) ^ 2 =
      (∑ i : Fin n, ∑ j : Fin n, W i j * x i ^ 2) +
        (∑ i : Fin n, ∑ j : Fin n, W i j * x j ^ 2) -
        2 * ∑ i : Fin n, ∑ j : Fin n, W i j * (x i * x j) := by
    simp_rw [show ∀ i j : Fin n, W i j * (x i - x j) ^ 2 =
        W i j * x i ^ 2 + W i j * x j ^ 2 - 2 * (W i j * (x i * x j)) from fun _ _ ↦ by ring,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hswap, hL]; ring

/-- For symmetric nonnegative weights `0 ≤ W_{i,j}`, `graphLaplacian W` is positive semidefinite. -/
theorem posSemidef_graphLaplacian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hnn : ∀ i j : Fin n, 0 ≤ W i j) : (graphLaplacian W).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_graphLaplacian hW
  · rw [star_trivial, dotProduct_mulVec_graphLaplacian hW]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hnn i j) (sq_nonneg _))

/-- Normalized weight matrix `Ŵ = D^{-1/2} W D^{-1/2}`. -/
noncomputable def normalizedWeightMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  invSqrtDegreeMatrix W * W * invSqrtDegreeMatrix W

/-- Definitional expansion of `normalizedWeightMatrix`. -/
theorem normalizedWeightMatrix_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    normalizedWeightMatrix W = invSqrtDegreeMatrix W * W * invSqrtDegreeMatrix W := by rfl

/-- `normalizedWeightMatrix W` is symmetric whenever `W` is symmetric. -/
theorem isSymm_normalizedWeightMatrix {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) :
    (normalizedWeightMatrix W).IsSymm := by
  rw [Matrix.IsSymm, normalizedWeightMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_invSqrtDegreeMatrix W).eq, hW.eq, Matrix.mul_assoc]

/-- Symmetric normalized graph Laplacian `L_n = D^{-1/2} L D^{-1/2}`. -/
noncomputable def normalizedLaplacian {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  invSqrtDegreeMatrix W * graphLaplacian W * invSqrtDegreeMatrix W

/-- Definitional expansion of `normalizedLaplacian`. -/
theorem normalizedLaplacian_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    normalizedLaplacian W = invSqrtDegreeMatrix W * graphLaplacian W * invSqrtDegreeMatrix W := by
  rfl

/-- When every row sum of `W` is strictly positive, `L_n = I_n - Ŵ`. -/
theorem normalizedLaplacian_eq_one_sub_normalizedWeightMatrix_of_pos {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) :
    normalizedLaplacian W = 1 - normalizedWeightMatrix W := by
  rw [normalizedLaplacian_def, normalizedWeightMatrix_def, graphLaplacian_def, Matrix.mul_sub,
    Matrix.sub_mul]
  congr 1
  have hnn : ∀ i : Fin n, 0 ≤ ∑ j : Fin n, W i j := fun i ↦ (hpos i).le
  calc invSqrtDegreeMatrix W * degreeMatrix W * invSqrtDegreeMatrix W
      = (invSqrtDegreeMatrix W * sqrtDegreeMatrix W) *
          (sqrtDegreeMatrix W * invSqrtDegreeMatrix W) := by
        rw [← sqrtDegreeMatrix_mul_self_of_nonneg hnn]
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [invSqrtDegreeMatrix_mul_sqrtDegreeMatrix_of_pos hpos,
          sqrtDegreeMatrix_mul_invSqrtDegreeMatrix_of_pos hpos, Matrix.mul_one]

/-- `normalizedLaplacian W` is symmetric whenever `W` is symmetric. -/
theorem isSymm_normalizedLaplacian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) :
    (normalizedLaplacian W).IsSymm := by
  rw [Matrix.IsSymm, normalizedLaplacian_def, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_invSqrtDegreeMatrix W).eq, (isSymm_graphLaplacian hW).eq, Matrix.mul_assoc]

/-- For symmetric nonnegative weights, `normalizedLaplacian W` is positive semidefinite. -/
theorem posSemidef_normalizedLaplacian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (hnn : ∀ i j : Fin n, 0 ≤ W i j) : (normalizedLaplacian W).PosSemidef := by
  have h1 := (posSemidef_graphLaplacian hW hnn).conjTranspose_mul_mul_same (invSqrtDegreeMatrix W)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_invSqrtDegreeMatrix W).eq,
    ← normalizedLaplacian_def] at h1
  exact h1

/-- When row sums of `W` are strictly positive, `D^{1/2} *ᵥ 𝟏` lies in `ker(L_n)`. -/
theorem normalizedLaplacian_mulVec_sqrtDegree_onesVec {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hpos : ∀ i : Fin n, 0 < ∑ j : Fin n, W i j) :
    normalizedLaplacian W *ᵥ (sqrtDegreeMatrix W *ᵥ onesVec n) = 0 := by
  have h1 : invSqrtDegreeMatrix W *ᵥ (sqrtDegreeMatrix W *ᵥ onesVec n) = onesVec n := by
    rw [Matrix.mulVec_mulVec, invSqrtDegreeMatrix_mul_sqrtDegreeMatrix_of_pos hpos,
      Matrix.one_mulVec]
  rw [normalizedLaplacian_def, ← Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec,
    graphLaplacian_mulVec_onesVec, Matrix.mulVec_zero]

/-- Neighborhood reconstruction Gram matrix `M = (I_n - Wᵀ) * (I_n - W)`. -/
def lleMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - Wᵀ) * (1 - W)

/-- Definitional expansion of `lleMatrix`. -/
theorem lleMatrix_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    lleMatrix W = (1 - Wᵀ) * (1 - W) := by rfl

/-- Equivalent transpose factorization `lleMatrix W = (1 - W)ᵀ * (1 - W)`. -/
theorem lleMatrix_eq_sub_transpose_mul_sub {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    lleMatrix W = (1 - W)ᵀ * (1 - W) := by
  simp [lleMatrix_def]

/-- `lleMatrix W` is positive semidefinite for every `W : Matrix (Fin n) (Fin n) ℝ`. -/
theorem posSemidef_lleMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    (lleMatrix W).PosSemidef := by
  rw [lleMatrix_eq_sub_transpose_mul_sub,
    ← Matrix.conjTranspose_eq_transpose_of_trivial (1 - W)]
  exact Matrix.posSemidef_conjTranspose_mul_self (1 - W)

/-- `lleMatrix W` is symmetric for every `W`. -/
theorem isSymm_lleMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : (lleMatrix W).IsSymm := by
  rw [Matrix.IsSymm]
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_lleMatrix W).isHermitian

/-- When `W` has unit row sums (`W *ᵥ 𝟏 = 𝟏`), `lleMatrix W *ᵥ 𝟏 = 0`. -/
theorem lleMatrix_mulVec_onesVec_of_rowSum_one {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W *ᵥ onesVec n = onesVec n) : lleMatrix W *ᵥ onesVec n = 0 := by
  have h1 : (1 - W) *ᵥ onesVec n = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hW, sub_self]
  rw [lleMatrix_def, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]

/-- `Matrix.centeringProj (Fin n)` is positive semidefinite. -/
theorem posSemidef_centeringProj (n : ℕ) : (centeringProj (Fin n)).PosSemidef := by
  have hT : (centeringProj (Fin n))ᵀ = centeringProj (Fin n) := isSymm_centeringProj (Fin n)
  have hsq : (centeringProj (Fin n))ᵀ * centeringProj (Fin n) = centeringProj (Fin n) := by
    rw [hT, centeringProj_mul_centeringProj]
  rw [← hsq]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (centeringProj (Fin n))

/-- Centered kernel Gram matrix `K̂ = H K H`. -/
noncomputable def centeredGramMatrix {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  centeringProj (Fin n) * K * centeringProj (Fin n)

/-- Definitional expansion of `centeredGramMatrix`. -/
theorem centeredGramMatrix_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    centeredGramMatrix K = centeringProj (Fin n) * K * centeringProj (Fin n) := by rfl

/-- `centeredGramMatrix K` is symmetric whenever `K` is symmetric. -/
theorem isSymm_centeredGramMatrix {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsSymm) :
    (centeredGramMatrix K).IsSymm := by
  rw [Matrix.IsSymm, centeredGramMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    (isSymm_centeringProj (Fin n)).eq, hK.eq, Matrix.mul_assoc]

/-- `centeredGramMatrix K` is positive semidefinite whenever `K` is positive semidefinite. -/
theorem posSemidef_centeredGramMatrix {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) : (centeredGramMatrix K).PosSemidef := by
  have h1 := hK.conjTranspose_mul_mul_same (centeringProj (Fin n))
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_centeringProj (Fin n)).eq,
    ← centeredGramMatrix_def] at h1
  exact h1

/-- Concrete `3 × 3` zero-diagonal `{0, 1}`-valued row-stochastic nearest-neighbor weight matrix
witnessing the failure of the transposed product `(I_3 - W)(I_3 - Wᵀ)`. -/
def lleErrataWeightMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 then (if j.1 = 1 then 1 else 0) else (if j.1 = 0 then 1 else 0)

/-- Definitional expansion of `lleErrataWeightMatrix`. -/
theorem lleErrataWeightMatrix_def :
    lleErrataWeightMatrix = Matrix.of fun i j ↦
      if i.1 = 0 then (if j.1 = 1 then (1 : ℝ) else 0) else (if j.1 = 0 then 1 else 0) := by rfl

/-- Entrywise evaluation of `lleErrataWeightMatrix`. -/
@[simp, grind =]
theorem lleErrataWeightMatrix_apply (i j : Fin 3) :
    lleErrataWeightMatrix i j =
      if i.1 = 0 then (if j.1 = 1 then 1 else 0) else (if j.1 = 0 then 1 else 0) := by rfl

end GraphAndCentering

/-! ### 2. Matrix Loss Functions and Higher-Order Tensor Objectives -/

section Objectives

/-- Euclidean `L²` column vector `y_i ∈ ℝ^d` of an embedding matrix `Y ∈ ℝ^{d × n}`. -/
def matrixColVec {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ Y k i)

/-- Definitional expansion of `matrixColVec`. -/
theorem matrixColVec_def {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    matrixColVec Y i = WithLp.toLp 2 (fun k ↦ Y k i) := by rfl

@[simp, grind =]
theorem matrixColVec_ofLp {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) (k : Fin d) :
    (matrixColVec Y i).ofLp k = Y k i := by rfl

/-- Matrix locality loss `ϕ₁(Y) = (1 / 2) ∑_{i,j} W_{i,j} ‖y_i - y_j‖₂²`. -/
noncomputable def matrixLocalityLoss {d n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ i : Fin n, ∑ j : Fin n, W i j * ‖matrixColVec Y i - matrixColVec Y j‖ ^ 2

/-- Definitional expansion of `matrixLocalityLoss`. -/
theorem matrixLocalityLoss_def {d n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin d) (Fin n) ℝ) :
    matrixLocalityLoss W Y =
      ((1 : ℝ) / 2) * ∑ i : Fin n, ∑ j : Fin n,
        W i j * ‖matrixColVec Y i - matrixColVec Y j‖ ^ 2 := by rfl

/-- Matrix neighborhood-reconstruction loss `ϕ₂(Y) = ∑_i ‖y_i - ∑_j W_{i,j} y_j‖₂²`. -/
noncomputable def matrixReconstructionLoss {d n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ‖matrixColVec Y i - ∑ j : Fin n, W i j • matrixColVec Y j‖ ^ 2

/-- Definitional expansion of `matrixReconstructionLoss`. -/
theorem matrixReconstructionLoss_def {d n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin d) (Fin n) ℝ) :
    matrixReconstructionLoss W Y =
      ∑ i : Fin n, ‖matrixColVec Y i - ∑ j : Fin n, W i j • matrixColVec Y j‖ ^ 2 := by rfl

/-- Matrix centered-variance objective `Φ₃(Y) = ∑_i ‖y_i - n⁻¹ ∑_j y_j‖₂²`. -/
noncomputable def matrixVarianceLoss {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ‖matrixColVec Y i - (n : ℝ)⁻¹ • ∑ j : Fin n, matrixColVec Y j‖ ^ 2

/-- Definitional expansion of `matrixVarianceLoss`. -/
theorem matrixVarianceLoss_def {d n : ℕ} (Y : Matrix (Fin d) (Fin n) ℝ) :
    matrixVarianceLoss Y =
      ∑ i : Fin n, ‖matrixColVec Y i - (n : ℝ)⁻¹ • ∑ j : Fin n, matrixColVec Y j‖ ^ 2 := by rfl

/-- Gaussian similarity matrix `W_{i,j} = exp(-‖X^{(i)} - X^{(j)}‖_F^2 / σ^2)`. -/
noncomputable def gaussianWeightMatrix {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    Real.exp (-(frobeniusNorm (frontalSlice X i - frontalSlice X j) ^ 2 / σ ^ 2))

/-- Definitional expansion of `gaussianWeightMatrix`. -/
theorem gaussianWeightMatrix_def {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ : ℝ) :
    gaussianWeightMatrix X σ = Matrix.of fun i j ↦
      Real.exp (-(frobeniusNorm (frontalSlice X i - frontalSlice X j) ^ 2 / σ ^ 2)) := by rfl

@[simp, grind =]
theorem gaussianWeightMatrix_apply {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ : ℝ) (i j : Fin n) :
    gaussianWeightMatrix X σ i j =
      Real.exp (-(frobeniusNorm (frontalSlice X i - frontalSlice X j) ^ 2 / σ ^ 2)) := by rfl

/-- Thresholded sparse Gaussian similarity matrix retaining weights above threshold `τ`. -/
noncomputable def gaussianThresholdWeightMatrix {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if τ ≤ gaussianWeightMatrix X σ i j then gaussianWeightMatrix X σ i j else 0

/-- Definitional expansion of `gaussianThresholdWeightMatrix`. -/
theorem gaussianThresholdWeightMatrix_def {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ τ : ℝ) :
    gaussianThresholdWeightMatrix X σ τ = Matrix.of fun i j ↦
      if τ ≤ gaussianWeightMatrix X σ i j then gaussianWeightMatrix X σ i j else 0 := by rfl

@[simp, grind =]
theorem gaussianThresholdWeightMatrix_apply {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (σ τ : ℝ) (i j : Fin n) :
    gaussianThresholdWeightMatrix X σ τ i j =
      if τ ≤ gaussianWeightMatrix X σ i j then gaussianWeightMatrix X σ i j else 0 := by rfl

/-- Sample mean tensor `𝒬` whose `i`-th frontal slice is `n⁻¹ • ∑_j X^{(j)}`. -/
noncomputable def meanTensor {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) : Tensor (Fin.append I (singleDim n)) ℝ :=
  ofFrontalSlices fun _ ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, frontalSlice X j

/-- Definitional expansion of `meanTensor`. -/
theorem meanTensor_def {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) :
    meanTensor X = ofFrontalSlices fun _ ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, frontalSlice X j := by rfl

@[simp, grind =]
theorem frontalSlice_meanTensor {m n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append I (singleDim n)) ℝ) (i : Fin n) :
    frontalSlice (meanTensor X) i = (n : ℝ)⁻¹ • ∑ j : Fin n, frontalSlice X j := by
  simp [meanTensor_def]

/-- Higher-order PCA objective `Φ_{PCA}(Y) = ∑_i ‖Y^{(i)} - n⁻¹ ∑_j Y^{(j)}‖_F^2`. -/
noncomputable def pcaObjective {l n : ℕ} {J : Fin l → ℕ}
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) : ℝ :=
  ∑ i : Fin n, frobeniusNorm (frontalSlice Y i - (n : ℝ)⁻¹ • ∑ j : Fin n, frontalSlice Y j) ^ 2

/-- Definitional expansion of `pcaObjective`. -/
theorem pcaObjective_def {l n : ℕ} {J : Fin l → ℕ}
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    pcaObjective Y = ∑ i : Fin n,
      frobeniusNorm (frontalSlice Y i - (n : ℝ)⁻¹ • ∑ j : Fin n, frontalSlice Y j) ^ 2 := by rfl

/-- Higher-order ONPP / LLE reconstruction objective `∑_i ‖Y^{(i)} - ∑_j W_{i,j} Y^{(j)}‖_F^2`. -/
noncomputable def onppObjective {l n : ℕ} {J : Fin l → ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) : ℝ :=
  ∑ i : Fin n, frobeniusNorm (frontalSlice Y i - ∑ j : Fin n, W i j • frontalSlice Y j) ^ 2

/-- Definitional expansion of `onppObjective`. -/
theorem onppObjective_def {l n : ℕ} {J : Fin l → ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    onppObjective W Y =
      ∑ i : Fin n, frobeniusNorm (frontalSlice Y i - ∑ j : Fin n, W i j • frontalSlice Y j) ^ 2 :=
  by rfl

/-- Higher-order OLPP / LPP / LE locality objective
`(1 / 2) ∑_{i,j} W_{i,j} ‖Y^{(i)} - Y^{(j)}‖_F^2`. -/
noncomputable def olppObjective {l n : ℕ} {J : Fin l → ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ i : Fin n, ∑ j : Fin n,
    W i j * frobeniusNorm (frontalSlice Y i - frontalSlice Y j) ^ 2

/-- Definitional expansion of `olppObjective`. -/
theorem olppObjective_def {l n : ℕ} {J : Fin l → ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (Y : Tensor (Fin.append J (singleDim n)) ℝ) :
    olppObjective W Y = ((1 : ℝ) / 2) * ∑ i : Fin n, ∑ j : Fin n,
      W i j * frobeniusNorm (frontalSlice Y i - frontalSlice Y j) ^ 2 := by rfl

/-- Extract the `r`-th channel data tensor `X_{:,...,:,r,:}` from a channel-indexed dataset. -/
def channelDataSlice {m c n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim n)) ℝ) (r : Fin c) :
    Tensor (Fin.append I (singleDim n)) ℝ :=
  ofFrontalSlices fun i ↦ frontalSlice (frontalSlice X i) r

/-- Definitional expansion of `channelDataSlice`. -/
theorem channelDataSlice_def {m c n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim n)) ℝ) (r : Fin c) :
    channelDataSlice X r = ofFrontalSlices fun i ↦ frontalSlice (frontalSlice X i) r := by rfl

@[simp, grind =]
theorem frontalSlice_channelDataSlice {m c n : ℕ} {I : Fin m → ℕ}
    (X : Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim n)) ℝ) (r : Fin c)
    (i : Fin n) :
    frontalSlice (channelDataSlice X r) i = frontalSlice (frontalSlice X i) r := by
  simp [channelDataSlice_def]

/-- Concatenate `c` per-channel projection tensors `P r : Tensor (Fin.append I (singleDim d)) ℝ`
into a single tensor in `Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim d)) ℝ`. -/
def ofChannelProjectors {m c d : ℕ} {I : Fin m → ℕ}
    (P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ) :
    Tensor (Fin.append (Fin.append I (singleDim c)) (singleDim d)) ℝ :=
  ofFrontalSlices fun k ↦ ofFrontalSlices fun r ↦ frontalSlice (P r) k

/-- Definitional expansion of `ofChannelProjectors`. -/
theorem ofChannelProjectors_def {m c d : ℕ} {I : Fin m → ℕ}
    (P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ) :
    ofChannelProjectors P =
      ofFrontalSlices fun k ↦ ofFrontalSlices fun r ↦ frontalSlice (P r) k := by rfl

@[simp, grind =]
theorem channelDataSlice_ofChannelProjectors {m c d : ℕ} {I : Fin m → ℕ}
    (P : Fin c → Tensor (Fin.append I (singleDim d)) ℝ) (r : Fin c) :
    channelDataSlice (ofChannelProjectors P) r = P r := by
  simp [channelDataSlice_def, ofChannelProjectors_def]

/-- Multi-weight ONPP objective
`Φ_{ONPP_{MW}}(Y) = ∑_{r, i} ‖Y_r^{(i)} - ∑_j W^{(r)}_{i,j} Y_r^{(j)}‖_F^2`. -/
noncomputable def multiWeightOnppObjective {l c n : ℕ} {J : Fin l → ℕ}
    (W : Fin c → Matrix (Fin n) (Fin n) ℝ)
    (Y : Tensor (Fin.append (Fin.append J (singleDim c)) (singleDim n)) ℝ) : ℝ :=
  ∑ r : Fin c, ∑ i : Fin n, frobeniusNorm
    (frontalSlice (frontalSlice Y i) r -
      ∑ j : Fin n, W r i j • frontalSlice (frontalSlice Y j) r) ^ 2

/-- Definitional expansion of `multiWeightOnppObjective`. -/
theorem multiWeightOnppObjective_def {l c n : ℕ} {J : Fin l → ℕ}
    (W : Fin c → Matrix (Fin n) (Fin n) ℝ)
    (Y : Tensor (Fin.append (Fin.append J (singleDim c)) (singleDim n)) ℝ) :
    multiWeightOnppObjective W Y = ∑ r : Fin c, ∑ i : Fin n, frobeniusNorm
      (frontalSlice (frontalSlice Y i) r -
        ∑ j : Fin n, W r i j • frontalSlice (frontalSlice Y j) r) ^ 2 := by rfl

/-- Multi-weight OLPP objective
`Φ_{OLPP_{MW}}(Y) = (1 / 2) ∑_{r, i, j} W^{(r)}_{i,j} ‖Y_r^{(i)} - Y_r^{(j)}‖_F^2`. -/
noncomputable def multiWeightOlppObjective {l c n : ℕ} {J : Fin l → ℕ}
    (W : Fin c → Matrix (Fin n) (Fin n) ℝ)
    (Y : Tensor (Fin.append (Fin.append J (singleDim c)) (singleDim n)) ℝ) : ℝ :=
  ∑ r : Fin c, ((1 : ℝ) / 2) * ∑ i : Fin n, ∑ j : Fin n,
    W r i j * frobeniusNorm
      (frontalSlice (frontalSlice Y i) r - frontalSlice (frontalSlice Y j) r) ^ 2

/-- Definitional expansion of `multiWeightOlppObjective`. -/
theorem multiWeightOlppObjective_def {l c n : ℕ} {J : Fin l → ℕ}
    (W : Fin c → Matrix (Fin n) (Fin n) ℝ)
    (Y : Tensor (Fin.append (Fin.append J (singleDim c)) (singleDim n)) ℝ) :
    multiWeightOlppObjective W Y = ∑ r : Fin c, ((1 : ℝ) / 2) * ∑ i : Fin n, ∑ j : Fin n,
      W r i j * frobeniusNorm
        (frontalSlice (frontalSlice Y i) r - frontalSlice (frontalSlice Y j) r) ^ 2 := by rfl

/-- Repulsion graph weight matrix `W^{(r)}_{i,j} = 1` when `(i, j)` is an edge, `i ≠ j`, and
`labels i ≠ labels j`, and `0` otherwise. -/
def repulsionWeightMatrix {n : ℕ} {κ : Type*} (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (labels : Fin n → κ) [DecidableEq κ] : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if adj i j ∧ i ≠ j ∧ labels i ≠ labels j then 1 else 0

/-- Definitional expansion of `repulsionWeightMatrix`. -/
theorem repulsionWeightMatrix_def {n : ℕ} {κ : Type*} (adj : Fin n → Fin n → Prop)
    [DecidableRel adj] (labels : Fin n → κ) [DecidableEq κ] :
    repulsionWeightMatrix adj labels =
      Matrix.of fun i j ↦ if adj i j ∧ i ≠ j ∧ labels i ≠ labels j then 1 else 0 := by rfl

@[simp, grind =]
theorem repulsionWeightMatrix_apply {n : ℕ} {κ : Type*} (adj : Fin n → Fin n → Prop)
    [DecidableRel adj] (labels : Fin n → κ) [DecidableEq κ] (i j : Fin n) :
    repulsionWeightMatrix adj labels i j =
      if adj i j ∧ i ≠ j ∧ labels i ≠ labels j then 1 else 0 := by rfl

/-- Combined supervised repulsion weight matrix `W_s = W + β • W^{(r)}`. -/
noncomputable def supervisedRepulsionWeightMatrix {n : ℕ} {κ : Type*}
    (W : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (labels : Fin n → κ) [DecidableEq κ] : Matrix (Fin n) (Fin n) ℝ :=
  W + β • repulsionWeightMatrix adj labels

/-- Definitional expansion of `supervisedRepulsionWeightMatrix`. -/
theorem supervisedRepulsionWeightMatrix_def {n : ℕ} {κ : Type*}
    (W : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (labels : Fin n → κ) [DecidableEq κ] :
    supervisedRepulsionWeightMatrix W β adj labels =
      W + β • repulsionWeightMatrix adj labels := by rfl

@[simp, grind =]
theorem supervisedRepulsionWeightMatrix_apply {n : ℕ} {κ : Type*}
    (W : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (labels : Fin n → κ) [DecidableEq κ] (i j : Fin n) :
    supervisedRepulsionWeightMatrix W β adj labels i j =
      W i j + β * repulsionWeightMatrix adj labels i j := by
  simp [supervisedRepulsionWeightMatrix_def]

end Objectives

end Papers.arxiv_2403_18171
