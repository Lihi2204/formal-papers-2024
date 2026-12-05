module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rustem Islamov, Yuan Gao, Sebastian U.
   Stich, "Towards Faster Decentralized Stochastic Optimization with Communication Compression",
   arXiv:2405.20114 (v1), https://arxiv.org/abs/2405.20114. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Matrix–Column Calculus, Problem Setup, Smoothness, and Mixing Matrices

Formalization in Lean with standard Lean axioms of the matrix–column calculus, decentralized
finite-sum optimization problem setup, local `L`-smoothness, Polyak–Łojasiewicz dominance, and
symmetric doubly stochastic mixing matrix contraction bounds from `arXiv:2405.20114v1`.

## Main declarations

* `Papers.arxiv_2405_20114.colVec`, `Papers.arxiv_2405_20114.ofCols`,
  `Papers.arxiv_2405_20114.sumCols`, `Papers.arxiv_2405_20114.avgCol`,
  `Papers.arxiv_2405_20114.replicateCol`: matrix–column operations and Frobenius norm
  orthogonal decompositions on `Matrix (Fin d) (Fin n) ℝ` and `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2405_20114.globalObj`, `Papers.arxiv_2405_20114.globalGrad`,
  `Papers.arxiv_2405_20114.gradMatrix`, `Papers.arxiv_2405_20114.IsLocalSmooth`:
  decentralized finite-sum objective, stacked gradient matrix, local `L`-smoothness, and
  Polyak–Łojasiewicz / strong-convexity bridges.
* `Papers.arxiv_2405_20114.IsMixingMatrix`: symmetric doubly stochastic mixing matrices with
  spectral gap `ρ ∈ (0, 1]` and consensus contraction bounds.

## Source correspondence

* Section 2:
  * Equation (1): `globalObj`, `globalGrad`.
  * Assumption 1: `IsMixingMatrix`.
  * Assumption 2: `IsLocalSmooth`.
  * Assumption 4: `TauCeti.IsPolyakLojasiewicz`,
    `isPolyakLojasiewicz_of_strongConvexOn`, `IsLocalSmooth.mu_le_L_of_isPolyakLojasiewicz`.
* Section 3.1 (Notation): `colVec`, `ofCols`, `sumCols`, `avgCol`, `replicateCol`, `gradMatrix`.
* Appendix B, Lemma 5:
  `IsMixingMatrix.frobenius_norm_mul_sub_replicateCol_avgCol_sq_le`, `IsMixingMatrix.affComb`,
  `IsMixingMatrix.frobenius_norm_mul_affComb_sub_replicateCol_avgCol_sq_le`,
  `IsMixingMatrix.frobenius_norm_mul_sub_one_sq_le_sub_avgCol`,
  `IsMixingMatrix.frobenius_norm_mul_sub_one_sq_le`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2405_20114

/-! ### 1. Matrix–column calculus -/

section MatrixColumnCalculus

variable {d n : ℕ}

/-- The `i`-th column of a parameter matrix `X ∈ ℝ^{d × n}` in `EuclideanSpace ℝ (Fin d)`. -/
def colVec (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ X j i)
/-- Defining formula for `colVec`. -/
theorem colVec_def (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    colVec X i = WithLp.toLp 2 (fun j : Fin d ↦ X j i) := by rfl
/-- Coordinate evaluation of `colVec X i`. -/
@[simp, grind =] theorem colVec_apply (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) (j : Fin d) :
    colVec X i j = X j i := by rfl

/-- Matrix in `ℝ^{d × n}` assembled from columns `x : Fin n → EuclideanSpace ℝ (Fin d)`. -/
def ofCols (x : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin n) ℝ :=
  Matrix.of fun j i ↦ x i j
/-- Defining formula for `ofCols`. -/
theorem ofCols_def (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ofCols x = Matrix.of fun j i ↦ x i j := by rfl
/-- Entry evaluation of `ofCols x`. -/
@[simp, grind =] theorem ofCols_apply (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (i : Fin n) : ofCols x j i = x i j := by rfl
/-- Extracting the `i`-th column of `ofCols x` recovers `x i`. -/
@[simp, grind =] theorem colVec_ofCols (x : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    colVec (ofCols x) i = x i := by ext j; rfl
/-- Assembling the columns of `X` via `ofCols` recovers `X`. -/
@[simp, grind =] theorem ofCols_colVec (X : Matrix (Fin d) (Fin n) ℝ) :
    ofCols (colVec X) = X := by ext j i; rfl
/-- Column extraction distributes over matrix addition. -/
@[simp, grind =] theorem colVec_add (X Y : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    colVec (X + Y) i = colVec X i + colVec Y i := by ext j; rfl
/-- Column extraction distributes over matrix subtraction. -/
@[simp, grind =] theorem colVec_sub (X Y : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    colVec (X - Y) i = colVec X i - colVec Y i := by ext j; rfl
/-- Column extraction commutes with real scalar multiplication. -/
@[simp, grind =] theorem colVec_smul (c : ℝ) (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    colVec (c • X) i = c • colVec X i := by ext j; rfl
/-- Column extraction on the zero matrix yields `0`. -/
@[simp, grind =] theorem colVec_zero (i : Fin n) :
    colVec (0 : Matrix (Fin d) (Fin n) ℝ) i = 0 := by ext j; rfl
/-- Column extraction commutes with negation. -/
@[simp, grind =] theorem colVec_neg (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    colVec (-X) i = -colVec X i := by ext j; rfl
/-- Column of `X * A` is the linear combination `∑ k, A k i • colVec X k`. -/
theorem colVec_mul (X : Matrix (Fin d) (Fin n) ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    colVec (X * A) i = ∑ k : Fin n, A k i • colVec X k := by
  ext j; simp [Matrix.mul_apply, mul_comm]

/-- Sum of the columns of `X ∈ ℝ^{d × n}`, representing `X 1`. -/
def sumCols (X : Matrix (Fin d) (Fin n) ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin n, colVec X i
/-- Defining formula for `sumCols`. -/
theorem sumCols_def (X : Matrix (Fin d) (Fin n) ℝ) :
    sumCols X = ∑ i : Fin n, colVec X i := by rfl
/-- Coordinate evaluation of `sumCols X`. -/
@[simp, grind =] theorem sumCols_apply (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) :
    sumCols X j = ∑ i : Fin n, X j i := by simp [sumCols_def]

/-- Average of the columns of `X ∈ ℝ^{d × n}`, representing `x̄ = n⁻¹ X 1`. -/
def avgCol (X : Matrix (Fin d) (Fin n) ℝ) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • sumCols X
/-- Defining formula for `avgCol`. -/
theorem avgCol_def (X : Matrix (Fin d) (Fin n) ℝ) :
    avgCol X = (n : ℝ)⁻¹ • sumCols X := by rfl

/-- Matrix in `ℝ^{d × n}` obtained by replicating `x ∈ ℝ^d` across all `n` columns (`x 1ᵀ`). -/
def replicateCol (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin n) ℝ :=
  ofCols (fun _ : Fin n ↦ x)
/-- Defining formula for `replicateCol`. -/
theorem replicateCol_def (x : EuclideanSpace ℝ (Fin d)) :
    replicateCol (n := n) x = ofCols (fun _ : Fin n ↦ x) := by rfl
/-- Entry evaluation of `replicateCol x`. -/
@[simp, grind =] theorem replicateCol_apply (x : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (i : Fin n) : replicateCol (n := n) x j i = x j := by rfl
/-- Every column of `replicateCol x` equals `x`. -/
@[simp, grind =] theorem colVec_replicateCol (x : EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    colVec (replicateCol (n := n) x) i = x := by simp [replicateCol_def]
/-- `replicateCol` distributes over vector addition. -/
@[simp, grind =] theorem replicateCol_add (x y : EuclideanSpace ℝ (Fin d)) :
    replicateCol (n := n) (x + y) = replicateCol x + replicateCol y := by ext j i; rfl
/-- `replicateCol` distributes over vector subtraction. -/
@[simp, grind =] theorem replicateCol_sub (x y : EuclideanSpace ℝ (Fin d)) :
    replicateCol (n := n) (x - y) = replicateCol x - replicateCol y := by ext j i; rfl
/-- `replicateCol` commutes with scalar multiplication. -/
@[simp, grind =] theorem replicateCol_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    replicateCol (n := n) (c • x) = c • replicateCol x := by ext j i; rfl
/-- `replicateCol` maps `0` to `0`. -/
@[simp, grind =] theorem replicateCol_zero :
    replicateCol (d := d) (n := n) 0 = 0 := by ext j i; rfl
/-- `replicateCol` commutes with negation. -/
@[simp, grind =] theorem replicateCol_neg (x : EuclideanSpace ℝ (Fin d)) :
    replicateCol (n := n) (-x) = -replicateCol x := by ext j i; rfl
/-- `sumCols` distributes over matrix addition. -/
@[simp, grind =] theorem sumCols_add (X Y : Matrix (Fin d) (Fin n) ℝ) :
    sumCols (X + Y) = sumCols X + sumCols Y := by simp [sumCols_def, Finset.sum_add_distrib]
/-- `sumCols` distributes over matrix subtraction. -/
@[simp, grind =] theorem sumCols_sub (X Y : Matrix (Fin d) (Fin n) ℝ) :
    sumCols (X - Y) = sumCols X - sumCols Y := by simp [sumCols_def, Finset.sum_sub_distrib]
/-- `sumCols` commutes with real scalar multiplication. -/
@[simp, grind =] theorem sumCols_smul (c : ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    sumCols (c • X) = c • sumCols X := by simp [sumCols_def, Finset.smul_sum]
/-- `sumCols` of the zero matrix is `0`. -/
@[simp, grind =] theorem sumCols_zero : sumCols (0 : Matrix (Fin d) (Fin n) ℝ) = 0 := by
  simp [sumCols_def]
/-- `sumCols` commutes with negation. -/
@[simp, grind =] theorem sumCols_neg (X : Matrix (Fin d) (Fin n) ℝ) :
    sumCols (-X) = -sumCols X := by simp [sumCols_def]
/-- The column sum of `replicateCol x` is `(n : ℝ) • x`. -/
@[simp, grind =] theorem sumCols_replicateCol (x : EuclideanSpace ℝ (Fin d)) :
    sumCols (replicateCol (n := n) x) = (n : ℝ) • x := by
  simp [sumCols_def, Nat.cast_smul_eq_nsmul]
/-- `avgCol` distributes over matrix addition. -/
@[simp, grind =] theorem avgCol_add (X Y : Matrix (Fin d) (Fin n) ℝ) :
    avgCol (X + Y) = avgCol X + avgCol Y := by simp [avgCol_def, smul_add]
/-- `avgCol` distributes over matrix subtraction. -/
@[simp, grind =] theorem avgCol_sub (X Y : Matrix (Fin d) (Fin n) ℝ) :
    avgCol (X - Y) = avgCol X - avgCol Y := by simp [avgCol_def, smul_sub]
/-- `avgCol` commutes with real scalar multiplication. -/
@[simp, grind =] theorem avgCol_smul (c : ℝ) (X : Matrix (Fin d) (Fin n) ℝ) :
    avgCol (c • X) = c • avgCol X := by rw [avgCol_def, avgCol_def, sumCols_smul, smul_comm]
/-- `avgCol` of the zero matrix is `0`. -/
@[simp, grind =] theorem avgCol_zero : avgCol (0 : Matrix (Fin d) (Fin n) ℝ) = 0 := by
  simp [avgCol_def]
/-- `avgCol` commutes with negation. -/
@[simp, grind =] theorem avgCol_neg (X : Matrix (Fin d) (Fin n) ℝ) :
    avgCol (-X) = -avgCol X := by simp [avgCol_def]
/-- When `n ≠ 0`, `sumCols X = (n : ℝ) • avgCol X`. -/
theorem sumCols_eq_smul_avgCol [NeZero n] (X : Matrix (Fin d) (Fin n) ℝ) :
    sumCols X = (n : ℝ) • avgCol X := by
  rw [avgCol_def, smul_inv_smul₀ (Nat.cast_ne_zero.2 (NeZero.ne n))]
/-- When `n ≠ 0`, the average column of `replicateCol x` is `x`. -/
@[simp, grind =] theorem avgCol_replicateCol [NeZero n] (x : EuclideanSpace ℝ (Fin d)) :
    avgCol (replicateCol (n := n) x) = x := by
  rw [avgCol_def, sumCols_replicateCol, inv_smul_smul₀ (Nat.cast_ne_zero.2 (NeZero.ne n))]
/-- When `n ≠ 0`, centering `X` by `replicateCol (avgCol X)` yields zero column sum. -/
theorem sumCols_sub_replicateCol_avgCol [NeZero n] (X : Matrix (Fin d) (Fin n) ℝ) :
    sumCols (X - replicateCol (avgCol X)) = 0 := by
  rw [sumCols_sub, sumCols_replicateCol, ← sumCols_eq_smul_avgCol, sub_self]
/-- When `n ≠ 0`, centering `X` by `replicateCol (avgCol X)` yields zero column average. -/
theorem avgCol_sub_replicateCol_avgCol [NeZero n] (X : Matrix (Fin d) (Fin n) ℝ) :
    avgCol (X - replicateCol (avgCol X)) = 0 := by
  rw [avgCol_sub, avgCol_replicateCol, sub_self]

/-- The Frobenius inner product on `Matrix (Fin d) (Fin n) ℝ` is the sum of column inner
products. -/
theorem frobenius_inner_eq_sum_colVec (X Y : Matrix (Fin d) (Fin n) ℝ) :
    ⟪X, Y⟫_ℝ = ∑ i : Fin n, ⟪colVec X i, colVec Y i⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.inner_apply, mul_comm]

/-- The squared Frobenius norm of `X` is the sum of squared Euclidean norms of its columns. -/
theorem frobenius_norm_sq_eq_sum_colVec (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X‖ ^ 2 = ∑ i : Fin n, ‖colVec X i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_sum_colVec]
  exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (colVec X i)

/-- The Frobenius inner product of `X` with `replicateCol y` equals `⟪sumCols X, y⟫_ℝ`. -/
theorem frobenius_inner_replicateCol_right (X : Matrix (Fin d) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ⟪X, replicateCol y⟫_ℝ = ⟪sumCols X, y⟫_ℝ := by
  rw [frobenius_inner_eq_sum_colVec, sumCols_def, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [colVec_replicateCol]

/-- The squared Frobenius norm of `replicateCol x` is `(n : ℝ) * ‖x‖ ^ 2`. -/
@[simp, grind =] theorem frobenius_norm_replicateCol_sq (x : EuclideanSpace ℝ (Fin d)) :
    ‖replicateCol (n := n) x‖ ^ 2 = (n : ℝ) * ‖x‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_colVec]; simp

/-- Centered matrix `X - replicateCol (avgCol X)` is Frobenius-orthogonal to `replicateCol y`. -/
theorem frobenius_inner_sub_replicateCol_avgCol_replicateCol_eq_zero [NeZero n]
    (X : Matrix (Fin d) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ⟪X - replicateCol (avgCol X), replicateCol y⟫_ℝ = 0 := by
  rw [frobenius_inner_replicateCol_right, sumCols_sub_replicateCol_avgCol, inner_zero_left]

/-- Orthogonal variance decomposition `‖X - replicateCol y‖ ^ 2 = ‖X - replicateCol (avgCol X)‖ ^ 2
+ n * ‖avgCol X - y‖ ^ 2`. -/
theorem frobenius_norm_sub_replicateCol_eq [NeZero n]
    (X : Matrix (Fin d) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖X - replicateCol y‖ ^ 2 =
      ‖X - replicateCol (avgCol X)‖ ^ 2 + (n : ℝ) * ‖avgCol X - y‖ ^ 2 := by
  have hsplit : X - replicateCol y =
      (X - replicateCol (avgCol X)) + replicateCol (avgCol X - y) := by
    rw [replicateCol_sub, sub_add_sub_cancel]
  rw [hsplit, @norm_add_sq_real (Matrix (Fin d) (Fin n) ℝ),
    frobenius_inner_sub_replicateCol_avgCol_replicateCol_eq_zero,
    frobenius_norm_replicateCol_sq]
  ring

/-- Mean–variance Frobenius decomposition `‖X‖ ^ 2 = ‖X - replicateCol (avgCol X)‖ ^ 2 +
n * ‖avgCol X‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_sub_avgCol_add [NeZero n] (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X‖ ^ 2 = ‖X - replicateCol (avgCol X)‖ ^ 2 + (n : ℝ) * ‖avgCol X‖ ^ 2 := by
  simpa using frobenius_norm_sub_replicateCol_eq X 0

/-- The column average `avgCol X` minimizes `‖X - replicateCol y‖ ^ 2` over all `y ∈ ℝ^d`. -/
theorem frobenius_norm_sub_replicateCol_avgCol_le [NeZero n]
    (X : Matrix (Fin d) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ‖X - replicateCol (avgCol X)‖ ^ 2 ≤ ‖X - replicateCol y‖ ^ 2 := by
  rw [frobenius_norm_sub_replicateCol_eq X y]
  linarith [show 0 ≤ (n : ℝ) * ‖avgCol X - y‖ ^ 2 by positivity]

/-- Squared norm bound `‖avgCol X‖ ^ 2 ≤ n⁻¹ * ‖X‖ ^ 2` for `n ≠ 0`. -/
theorem norm_avgCol_sq_le [NeZero n] (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖avgCol X‖ ^ 2 ≤ (n : ℝ)⁻¹ * ‖X‖ ^ 2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  rw [inv_mul_eq_div, le_div_iff₀' hn]
  linarith [frobenius_norm_sq_eq_sub_avgCol_add X, sq_nonneg ‖X - replicateCol (avgCol X)‖]

/-- Cauchy–Schwarz column-sum bound `‖sumCols X‖ ^ 2 ≤ n * ‖X‖ ^ 2`. -/
theorem norm_sumCols_sq_le (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖sumCols X‖ ^ 2 ≤ (n : ℝ) * ‖X‖ ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [sumCols_def]
  · have : NeZero n := ⟨hn⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
    have hdecomp := frobenius_norm_sq_eq_sub_avgCol_add X
    have hsum : ‖sumCols X‖ ^ 2 = (n : ℝ) ^ 2 * ‖avgCol X‖ ^ 2 := by
      rw [sumCols_eq_smul_avgCol, norm_smul, Real.norm_of_nonneg hn_pos.le, mul_pow]
    nlinarith [show 0 ≤ (n : ℝ) * ‖X - replicateCol (avgCol X)‖ ^ 2 by positivity]

end MatrixColumnCalculus

/-! ### 2. Problem setup, local smoothness, and Polyak–Łojasiewicz dominance -/

section ProblemSetupAndSmoothness

variable {d n : ℕ}

/-- Global finite-sum objective `f(x) = n⁻¹ ∑_{i=1}^n f_i(x)`. -/
def globalObj (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x
/-- Defining formula for `globalObj`. -/
theorem globalObj_def (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    globalObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := by rfl

/-- Global gradient `∇f(x) = n⁻¹ ∑_{i=1}^n ∇f_i(x)`. -/
def globalGrad (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x
/-- Defining formula for `globalGrad`. -/
theorem globalGrad_def (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    globalGrad gradF x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradF i x := by rfl

/-- Stacked local gradient matrix `∇F(X) = [∇f_1(x_1), …, ∇f_n(x_n)] ∈ ℝ^{d × n}`. -/
def gradMatrix (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Matrix (Fin d) (Fin n) ℝ) : Matrix (Fin d) (Fin n) ℝ :=
  ofCols (fun i ↦ gradF i (colVec X i))
/-- Defining formula for `gradMatrix`. -/
theorem gradMatrix_def (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Matrix (Fin d) (Fin n) ℝ) :
    gradMatrix gradF X = ofCols (fun i ↦ gradF i (colVec X i)) := by rfl
/-- The `i`-th column of `gradMatrix gradF X` is `gradF i (colVec X i)`. -/
@[simp, grind =] theorem colVec_gradMatrix
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (X : Matrix (Fin d) (Fin n) ℝ) (i : Fin n) :
    colVec (gradMatrix gradF X) i = gradF i (colVec X i) := by simp [gradMatrix_def]
/-- Column sum of `gradMatrix` on a consensus matrix `replicateCol x`. -/
@[simp, grind =] theorem sumCols_gradMatrix_replicateCol
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    sumCols (gradMatrix gradF (replicateCol x)) = ∑ i : Fin n, gradF i x := by simp [sumCols_def]
/-- Column average of `gradMatrix` on `replicateCol x` equals `globalGrad gradF x`. -/
@[simp, grind =] theorem avgCol_gradMatrix_replicateCol
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    avgCol (gradMatrix gradF (replicateCol x)) = globalGrad gradF x := by
  rw [avgCol_def, sumCols_gradMatrix_replicateCol, globalGrad_def]

/-- Local `L`-smoothness of client objectives `f_1, …, f_n` with gradients `gradF_1, …, gradF_n`
and positive smoothness constant `L > 0`. -/
def IsLocalSmooth (L : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 < L ∧ ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradF i)
/-- Defining formula for `IsLocalSmooth`. -/
theorem isLocalSmooth_def (L : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsLocalSmooth L f gradF =
      (0 < L ∧ ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradF i)) := by rfl
/-- Unfolding equivalence for `IsLocalSmooth`. -/
@[simp, grind =] theorem isLocalSmooth_iff {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsLocalSmooth L f gradF ↔
      0 < L ∧ ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradF i) := by rfl

namespace IsLocalSmooth

variable {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The smoothness parameter `L` is strictly positive. -/
theorem pos (h : IsLocalSmooth L f gradF) : 0 < L := h.1
/-- The smoothness parameter `L` is nonnegative. -/
theorem nonneg (h : IsLocalSmooth L f gradF) : 0 ≤ L := h.1.le
/-- Each client objective `f i` satisfies `TauCeti.HasLipschitzGrad L (f i) (gradF i)`. -/
theorem hasLipschitzGrad (h : IsLocalSmooth L f gradF) (i : Fin n) :
    TauCeti.HasLipschitzGrad L (f i) (gradF i) := h.2 i
/-- Each client gradient `gradF i` is `L`-Lipschitz. -/
theorem lipschitz (h : IsLocalSmooth L f gradF) (i : Fin n) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradF i x - gradF i y‖ ≤ L * ‖x - y‖ := (h.hasLipschitzGrad i).lipschitz x y

/-- The global objective `globalObj f` is `L`-smooth with gradient `globalGrad gradF`. -/
theorem hasLipschitzGrad_globalObj [NeZero n] (h : IsLocalSmooth L f gradF) :
    TauCeti.HasLipschitzGrad L (globalObj f) (globalGrad gradF) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  refine ⟨h.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin n, f i z)
        (∑ i : Fin n, innerSL ℝ (gradF i x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (h.hasLipschitzGrad i).hasFDerivAt x
    have hsmul : HasFDerivAt (fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i z)
        ((n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (gradF i x)) x := hsum.const_mul (n : ℝ)⁻¹
    have hlin : (n : ℝ)⁻¹ • ∑ i : Fin n, innerSL ℝ (gradF i x) =
        innerSL ℝ (globalGrad gradF x) := by rw [globalGrad_def, map_smul, map_sum]
    rwa [← hlin]
  · rw [globalGrad_def, globalGrad_def, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
    have hle : ‖∑ i : Fin n, (gradF i x - gradF i y)‖ ≤ (n : ℝ) * (L * ‖x - y‖) :=
      (norm_sum_le Finset.univ _).trans (by
        simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ ‖gradF i x - gradF i y‖)
          (L * ‖x - y‖) (fun i _ ↦ h.lipschitz i x y))
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hn_pos.le)).trans_eq
      (inv_mul_cancel_left₀ hn_pos.ne' _)

/-- Frobenius Lipschitz bound for `gradMatrix gradF`. -/
theorem frobenius_norm_gradMatrix_sub_sq_le (h : IsLocalSmooth L f gradF)
    (X Y : Matrix (Fin d) (Fin n) ℝ) :
    ‖gradMatrix gradF X - gradMatrix gradF Y‖ ^ 2 ≤ L ^ 2 * ‖X - Y‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_colVec, frobenius_norm_sq_eq_sum_colVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [colVec_sub, colVec_gradMatrix, colVec_gradMatrix, colVec_sub]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (h.lipschitz i (colVec X i) (colVec Y i)) 2
  linarith [hsq, show (L * ‖colVec X i - colVec Y i‖) ^ 2 =
    L ^ 2 * ‖colVec X i - colVec Y i‖ ^ 2 by ring]

/-- Column-sum gradient difference bound
`‖sumCols (gradMatrix gradF X) - sumCols (gradMatrix gradF Y)‖ ^ 2 ≤ n * L ^ 2 * ‖X - Y‖ ^ 2`. -/
theorem norm_sumCols_gradMatrix_sub_sq_le (h : IsLocalSmooth L f gradF)
    (X Y : Matrix (Fin d) (Fin n) ℝ) :
    ‖sumCols (gradMatrix gradF X) - sumCols (gradMatrix gradF Y)‖ ^ 2 ≤
      (n : ℝ) * L ^ 2 * ‖X - Y‖ ^ 2 := by
  rw [← sumCols_sub]
  have hsum := norm_sumCols_sq_le (gradMatrix gradF X - gradMatrix gradF Y)
  have hgrad := mul_le_mul_of_nonneg_left (h.frobenius_norm_gradMatrix_sub_sq_le X Y)
    (Nat.cast_nonneg n)
  linarith

/-- Consensus-to-average gradient bound
`‖globalGrad gradF (avgCol X) - avgCol (gradMatrix gradF X)‖ ^ 2 ≤
(L ^ 2 / n) * ‖X - replicateCol (avgCol X)‖ ^ 2`. -/
theorem norm_globalGrad_avgCol_sub_avgCol_gradMatrix_sq_le [NeZero n]
    (h : IsLocalSmooth L f gradF) (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖globalGrad gradF (avgCol X) - avgCol (gradMatrix gradF X)‖ ^ 2 ≤
      (L ^ 2 / (n : ℝ)) * ‖X - replicateCol (avgCol X)‖ ^ 2 := by
  rw [← avgCol_gradMatrix_replicateCol gradF (avgCol X), ← avgCol_sub]
  have havg := norm_avgCol_sq_le
    (gradMatrix gradF (replicateCol (avgCol X)) - gradMatrix gradF X)
  have hgrad := h.frobenius_norm_gradMatrix_sub_sq_le (replicateCol (avgCol X)) X
  rw [norm_sub_rev (replicateCol (avgCol X)) X] at hgrad
  have hmul := mul_le_mul_of_nonneg_left hgrad (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
  linarith [show (n : ℝ)⁻¹ * (L ^ 2 * ‖X - replicateCol (avgCol X)‖ ^ 2) =
    (L ^ 2 / (n : ℝ)) * ‖X - replicateCol (avgCol X)‖ ^ 2 by ring]

/-- Under `L`-smoothness of `f` and the `μ`-Polyak–Łojasiewicz condition on `globalObj f`, if
`globalObj f` is not identically equal to `fStar`, then `μ ≤ L`. -/
theorem mu_le_L_of_isPolyakLojasiewicz [NeZero n] (hL : IsLocalSmooth L f gradF)
    {μ fStar : ℝ} (hPL : TauCeti.IsPolyakLojasiewicz μ fStar (globalObj f) (globalGrad gradF))
    (hne : ∃ x : EuclideanSpace ℝ (Fin d), globalObj f x ≠ fStar) : μ ≤ L := by
  obtain ⟨x, hx⟩ := hne
  have hsmooth := hL.hasLipschitzGrad_globalObj
  have hpos_L : 0 < L := hL.pos
  set g := globalGrad gradF x
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x (x - L⁻¹ • g)
  have hsub : x - L⁻¹ • g - x = -(L⁻¹ • g) := sub_right_comm x (L⁻¹ • g) x ▸ by simp
  rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hpos_L.le), mul_pow] at hdesc
  have hlow := hPL.le_apply (x - L⁻¹ • g)
  have hpl_x := hPL.two_mul_sub_le_norm_sq x
  have hgap_pos : 0 < globalObj f x - fStar :=
    lt_of_le_of_ne (hPL.sub_nonneg x) (sub_ne_zero.2 hx).symm
  have h1 : globalObj f x + -(L⁻¹ * ‖g‖ ^ 2) + L / 2 * (L⁻¹ ^ 2 * ‖g‖ ^ 2) =
      globalObj f x - (2 * L)⁻¹ * ‖g‖ ^ 2 := by field_simp [hpos_L.ne']; ring
  have hupper : ‖g‖ ^ 2 ≤ 2 * L * (globalObj f x - fStar) :=
    (inv_mul_le_iff₀ (by positivity : 0 < 2 * L)).1 (by linarith)
  nlinarith [hpl_x.trans hupper]

end IsLocalSmooth

/-- Every differentiable `μ`-strongly convex function (`μ > 0`) attaining a global minimum at
`xStar` satisfies the `μ`-Polyak–Łojasiewicz inequality with optimal value `F xStar`. -/
theorem isPolyakLojasiewicz_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {F : E → ℝ} {G : E → E} {xStar : E}
    (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ F)
    (hderiv : ∀ x : E, HasFDerivAt F (innerSL ℝ (G x)) x) (hmin : IsMinOn F Set.univ xStar) :
    TauCeti.IsPolyakLojasiewicz μ (F xStar) F G := by
  refine ⟨hμ, fun x ↦ ⟨hmin (mem_univ x), ?_⟩⟩
  have hpar := hconv.add_inner_add_half_le_of_hasFDerivAt (hderiv x) xStar
  have hcs : -(‖G x‖ * ‖xStar - x‖) ≤ ⟪G x, xStar - x⟫_ℝ :=
    neg_le_of_abs_le (abs_real_inner_le_norm (G x) (xStar - x))
  have hsq : 0 ≤ (‖G x‖ - μ * ‖xStar - x‖) ^ 2 := sq_nonneg _
  nlinarith [show (‖G x‖ - μ * ‖xStar - x‖) ^ 2 =
    ‖G x‖ ^ 2 - 2 * μ * (‖G x‖ * ‖xStar - x‖) + 2 * μ * (μ / 2 * ‖xStar - x‖ ^ 2) by ring]

end ProblemSetupAndSmoothness

/-! ### 3. Mixing matrix and consensus contraction (Lemma 5) -/

section MixingMatrix

variable {d n : ℕ}

/-- A matrix `W ∈ ℝ^{n × n}` is a mixing matrix with spectral gap `ρ ∈ (0, 1]` if `W` is
symmetric, doubly stochastic, and contracts the zero-sum subspace `1^⊥` by factor `1 - ρ`. -/
def IsMixingMatrix (W : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) : Prop :=
  W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin n) ∧ 0 < ρ ∧ ρ ≤ 1 ∧
    ∀ v : EuclideanSpace ℝ (Fin n), (∑ i : Fin n, v i = 0) →
      ‖WithLp.toLp 2 (W *ᵥ v.ofLp)‖ ≤ (1 - ρ) * ‖v‖
/-- Defining formula for `IsMixingMatrix`. -/
theorem isMixingMatrix_def (W : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    IsMixingMatrix W ρ =
      (W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin n) ∧ 0 < ρ ∧ ρ ≤ 1 ∧
        ∀ v : EuclideanSpace ℝ (Fin n), (∑ i : Fin n, v i = 0) →
          ‖WithLp.toLp 2 (W *ᵥ v.ofLp)‖ ≤ (1 - ρ) * ‖v‖) := by rfl
/-- Unfolding equivalence for `IsMixingMatrix`. -/
@[simp, grind =] theorem isMixingMatrix_iff {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ} :
    IsMixingMatrix W ρ ↔
      W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin n) ∧ 0 < ρ ∧ ρ ≤ 1 ∧
        ∀ v : EuclideanSpace ℝ (Fin n), (∑ i : Fin n, v i = 0) →
          ‖WithLp.toLp 2 (W *ᵥ v.ofLp)‖ ≤ (1 - ρ) * ‖v‖ := by rfl

private lemma euclidean_norm_sq_eq {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ^ 2 = ∑ i : Fin m, (v i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

private def rowVec (X : Matrix (Fin d) (Fin n) ℝ) (j : Fin d) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ X j i)

private lemma frobenius_norm_sq_eq_sum_rowVec (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X‖ ^ 2 = ∑ j : Fin d, ‖rowVec X j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [euclidean_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [rowVec, sq]

private lemma rowVec_mul_of_isSymm (X : Matrix (Fin d) (Fin n) ℝ)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm) (j : Fin d) :
    rowVec (X * W) j = WithLp.toLp 2 (W *ᵥ (rowVec X j).ofLp) := by
  ext i
  simp only [rowVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsymm : W k i = W i k := by simpa [Matrix.transpose_apply] using congrFun (congrFun hW i) k
  rw [hsymm, mul_comm]

namespace IsMixingMatrix

variable {W : Matrix (Fin n) (Fin n) ℝ} {ρ : ℝ}

/-- A mixing matrix is symmetric (`Wᵀ = W`). -/
theorem isSymm (hW : IsMixingMatrix W ρ) : W.IsSymm := hW.1
/-- A mixing matrix is doubly stochastic. -/
theorem mem_doublyStochastic (hW : IsMixingMatrix W ρ) : W ∈ doublyStochastic ℝ (Fin n) := hW.2.1
/-- The spectral gap `ρ` is strictly positive. -/
theorem rho_pos (hW : IsMixingMatrix W ρ) : 0 < ρ := hW.2.2.1
/-- The spectral gap `ρ` is at most `1`. -/
theorem rho_le_one (hW : IsMixingMatrix W ρ) : ρ ≤ 1 := hW.2.2.2.1
/-- The contraction factor `1 - ρ` is nonnegative. -/
theorem one_sub_rho_nonneg (hW : IsMixingMatrix W ρ) : 0 ≤ 1 - ρ := sub_nonneg.2 hW.rho_le_one
/-- Contraction of `W` on `1^⊥`. -/
theorem norm_mulVec_le (hW : IsMixingMatrix W ρ) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∑ i : Fin n, v i = 0) :
    ‖WithLp.toLp 2 (W *ᵥ v.ofLp)‖ ≤ (1 - ρ) * ‖v‖ := hW.2.2.2.2 v hv
/-- Rayleigh contraction bound `|⟪v, W v⟫| ≤ (1 - ρ) * ‖v‖ ^ 2` on `1^⊥`. -/
theorem abs_inner_mulVec_le (hW : IsMixingMatrix W ρ) {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∑ i : Fin n, v i = 0) :
    |⟪v, WithLp.toLp 2 (W *ᵥ v.ofLp)⟫_ℝ| ≤ (1 - ρ) * ‖v‖ ^ 2 := by
  have hcs := abs_real_inner_le_norm v (WithLp.toLp 2 (W *ᵥ v.ofLp))
  have hm := mul_le_mul_of_nonneg_left (hW.norm_mulVec_le hv) (norm_nonneg v)
  linarith [show ‖v‖ * ((1 - ρ) * ‖v‖) = (1 - ρ) * ‖v‖ ^ 2 by ring]
/-- Each row sum of `W` is `1`. -/
theorem sum_row (hW : IsMixingMatrix W ρ) (i : Fin n) : ∑ j : Fin n, W i j = 1 :=
  sum_row_of_mem_doublyStochastic hW.mem_doublyStochastic i
/-- Each column sum of `W` is `1`. -/
theorem sum_col (hW : IsMixingMatrix W ρ) (j : Fin n) : ∑ i : Fin n, W i j = 1 :=
  sum_col_of_mem_doublyStochastic hW.mem_doublyStochastic j

/-- Right multiplication by `W` preserves the column sum `sumCols`. -/
theorem sumCols_mul (hW : IsMixingMatrix W ρ) (X : Matrix (Fin d) (Fin n) ℝ) :
    sumCols (X * W) = sumCols X := by
  ext j
  simp only [sumCols_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, hW.sum_row k, mul_one]

/-- Right multiplication by `W` preserves the column average `avgCol`. -/
theorem avgCol_mul (hW : IsMixingMatrix W ρ) (X : Matrix (Fin d) (Fin n) ℝ) :
    avgCol (X * W) = avgCol X := by rw [avgCol_def, hW.sumCols_mul, ← avgCol_def]
/-- Right multiplication by `W - 1` annihilates `sumCols`. -/
theorem sumCols_mul_sub_one (hW : IsMixingMatrix W ρ) (X : Matrix (Fin d) (Fin n) ℝ) :
    sumCols (X * (W - 1)) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, sumCols_sub, hW.sumCols_mul, sub_self]
/-- Right multiplication by `W - 1` annihilates `avgCol`. -/
theorem avgCol_mul_sub_one (hW : IsMixingMatrix W ρ) (X : Matrix (Fin d) (Fin n) ℝ) :
    avgCol (X * (W - 1)) = 0 := by rw [avgCol_def, hW.sumCols_mul_sub_one, smul_zero]
/-- Right multiplication by `W` fixes every consensus matrix `replicateCol x`. -/
theorem replicateCol_mul (hW : IsMixingMatrix W ρ) (x : EuclideanSpace ℝ (Fin d)) :
    replicateCol (n := n) x * W = replicateCol (n := n) x := by
  ext j i; simp [Matrix.mul_apply, ← Finset.mul_sum, hW.sum_col i]
/-- Right multiplication by `W - 1` annihilates every consensus matrix `replicateCol x`. -/
theorem replicateCol_mul_sub_one (hW : IsMixingMatrix W ρ) (x : EuclideanSpace ℝ (Fin d)) :
    replicateCol (n := n) x * (W - 1) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, hW.replicateCol_mul, sub_self]

/-- Consensus contraction inequality `‖X * W - replicateCol (avgCol X)‖ ^ 2 ≤
(1 - ρ) * ‖X - replicateCol (avgCol X)‖ ^ 2`. -/
theorem frobenius_norm_mul_sub_replicateCol_avgCol_sq_le [NeZero n]
    (hW : IsMixingMatrix W ρ) (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X * W - replicateCol (avgCol X)‖ ^ 2 ≤
      (1 - ρ) * ‖X - replicateCol (avgCol X)‖ ^ 2 := by
  set Y := X - replicateCol (avgCol X)
  have hYW : X * W - replicateCol (avgCol X) = Y * W := by
    simp [Y, Matrix.sub_mul, hW.replicateCol_mul]
  rw [hYW, frobenius_norm_sq_eq_sum_rowVec, frobenius_norm_sq_eq_sum_rowVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [rowVec_mul_of_isSymm Y hW.isSymm j]
  have hsum0 : ∑ i : Fin n, rowVec Y j i = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j)
      (sumCols_sub_replicateCol_avgCol X)
    rwa [sumCols_apply] at h0
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hW.norm_mulVec_le hsum0) 2
  have h1 : (1 - ρ) ^ 2 ≤ 1 - ρ := by nlinarith [hW.rho_pos, hW.rho_le_one]
  exact (hsq.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))

/-- For `γ ∈ (0, 1]`, the damped gossip matrix `1 + γ • (W - 1)` is a mixing matrix with
spectral gap `γ * ρ`. -/
theorem affComb (hW : IsMixingMatrix W ρ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    IsMixingMatrix (1 + γ • (W - 1)) (γ * ρ) := by
  have hcomb : (1 : Matrix (Fin n) (Fin n) ℝ) + γ • (W - 1) = (1 - γ) • 1 + γ • W := by
    ext i j; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
  refine ⟨?_, ?_, mul_pos hγ₀ hW.rho_pos, by nlinarith [hW.rho_pos, hW.rho_le_one], fun v hv ↦ ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      Matrix.transpose_sub, Matrix.transpose_one, hW.isSymm.eq]
  · rw [hcomb]
    exact convex_doublyStochastic (Submonoid.one_mem _) hW.mem_doublyStochastic
      (sub_nonneg.2 hγ₁) hγ₀.le (sub_add_cancel 1 γ)
  · have hvec : WithLp.toLp 2 (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • (W - 1)) *ᵥ v.ofLp) =
        (1 - γ) • v + γ • WithLp.toLp 2 (W *ᵥ v.ofLp) := by
      ext i; rw [hcomb]; simp [Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [hvec]
    have hγ_sub : 0 ≤ 1 - γ := sub_nonneg.2 hγ₁
    have htri : ‖(1 - γ) • v + γ • WithLp.toLp 2 (W *ᵥ v.ofLp)‖ ≤
        (1 - γ) * ‖v‖ + γ * ‖WithLp.toLp 2 (W *ᵥ v.ofLp)‖ :=
      (norm_add_le _ _).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hγ_sub, Real.norm_of_nonneg hγ₀.le])
    linarith [mul_le_mul_of_nonneg_left (hW.norm_mulVec_le hv) hγ₀.le]

/-- Damped gossip consensus contraction `‖X * (1 + γ • (W - 1)) - replicateCol (avgCol X)‖ ^ 2 ≤
(1 - γ * ρ) * ‖X - replicateCol (avgCol X)‖ ^ 2`. -/
theorem frobenius_norm_mul_affComb_sub_replicateCol_avgCol_sq_le [NeZero n]
    (hW : IsMixingMatrix W ρ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1)
    (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X * (1 + γ • (W - 1)) - replicateCol (avgCol X)‖ ^ 2 ≤
      (1 - γ * ρ) * ‖X - replicateCol (avgCol X)‖ ^ 2 :=
  (hW.affComb hγ₀ hγ₁).frobenius_norm_mul_sub_replicateCol_avgCol_sq_le X

/-- Spectral bound `‖X * (W - 1)‖ ^ 2 ≤ 4 * ‖X - replicateCol (avgCol X)‖ ^ 2`. -/
theorem frobenius_norm_mul_sub_one_sq_le_sub_avgCol [NeZero n]
    (hW : IsMixingMatrix W ρ) (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X * (W - 1)‖ ^ 2 ≤ 4 * ‖X - replicateCol (avgCol X)‖ ^ 2 := by
  set Y := X - replicateCol (avgCol X)
  have hY : X * (W - 1) = Y * W - Y := by
    rw [← sub_zero (X * (W - 1)), ← hW.replicateCol_mul_sub_one (avgCol X), ← Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_one]
  have htri : ‖Y * W - Y‖ ≤ ‖Y * W‖ + ‖Y‖ := norm_sub_le _ _
  have hYW_eq : Y * W = X * W - replicateCol (avgCol X) := by
    simp [Y, Matrix.sub_mul, hW.replicateCol_mul]
  have hYW_le : ‖Y * W‖ ^ 2 ≤ ‖Y‖ ^ 2 := by
    rw [hYW_eq]
    refine (hW.frobenius_norm_mul_sub_replicateCol_avgCol_sq_le X).trans ?_
    nlinarith [hW.rho_pos, sq_nonneg ‖Y‖]
  have hle2 : ‖X * (W - 1)‖ ≤ 2 * ‖Y‖ := by
    rw [hY]; nlinarith [hYW_le, norm_nonneg (Y * W), norm_nonneg Y, htri]
  nlinarith [hle2, norm_nonneg (X * (W - 1)), norm_nonneg Y]

/-- Spectral bound `‖X * (W - 1)‖ ^ 2 ≤ 4 * ‖X‖ ^ 2`. -/
theorem frobenius_norm_mul_sub_one_sq_le [NeZero n]
    (hW : IsMixingMatrix W ρ) (X : Matrix (Fin d) (Fin n) ℝ) :
    ‖X * (W - 1)‖ ^ 2 ≤ 4 * ‖X‖ ^ 2 := by
  refine (hW.frobenius_norm_mul_sub_one_sq_le_sub_avgCol X).trans ?_
  have hle := frobenius_norm_sub_replicateCol_avgCol_le X 0
  rw [replicateCol_zero, sub_zero] at hle
  linarith

end IsMixingMatrix

end MixingMatrix

end Papers.arxiv_2405_20114
