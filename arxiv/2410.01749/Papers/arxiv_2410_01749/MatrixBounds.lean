module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Euclidean Matrix Action, Frobenius Norm, Positive-Definite Bounds, and Triple Product Space

Matrix-analytic and Euclidean space primitives supporting the formalization of fully coupled
nonlinear forward-backward stochastic difference equations ($\mathrm{FBS}\Delta\mathrm{Es}$) and
discrete-time linear-quadratic (LQ) optimal control problems (`arXiv:2410.01749`) under standard
Lean axioms:

1. **Euclidean matrix-vector action**: `euclMul` wraps `Matrix.toEuclideanLin` for real matrices
   acting on `EuclideanSpace ℝ (Fin n)`, with algebraic, transpose-adjoint, quadratic-difference,
   continuity, and Borel measurability of matrix inversion (`measurable_matrix_inv`).
2. **Frobenius inner product and norm**: `matrixFrobeniusInner` and `matrixFrobeniusNorm`
   formalize $\langle A, B \rangle = \mathrm{tr}(AB^\top)$ and $|A| = \sqrt{\mathrm{tr}(AA^\top)}$,
   with sum-of-squares identities, triangle and scaling laws, continuity, Euclidean vector
   submultiplicativity, and norm equivalence with Mathlib's entrywise supremum norm.
3. **Positive semidefinite, positive definite, and uniformly coercive matrices**: quadratic
   nonnegativity and symmetry (`isSymm_of_posSemidef`, `isSymm_of_posDef`), invertibility
   (`isUnit_of_posDef`, `posDef_inv_of_posDef`), strict positivity and compactness-based
   coercivity on `EuclideanSpace ℝ (Fin n)`, and uniform lower and inverse-operator bounds for
   matrices satisfying $R - \delta I_m \succeq 0$ with $\delta > 0$.
4. **Triple state-backward-martingale space and driver pairing**: `tripleNorm` and `driverInner`
   model the norm on $\mathbb{R}^{3n}$ and the driver pairing
   $\langle \Gamma(k, \theta), \theta \rangle$, together with component bounds, triangle
   inequality, Cauchy–Schwarz inequality, and bilinearity.

## Main declarations

- `Papers.arxiv_2410_01749.euclMul`, `Papers.arxiv_2410_01749.euclMul_def`,
  `Papers.arxiv_2410_01749.inner_euclMul_left`, `Papers.arxiv_2410_01749.inner_euclMul_right`,
  `Papers.arxiv_2410_01749.inner_euclMul_symm`,
  `Papers.arxiv_2410_01749.inner_euclMul_transpose_mul_self`,
  `Papers.arxiv_2410_01749.inner_self_euclMul_transpose_mul`,
  `Papers.arxiv_2410_01749.inner_euclMul_sub_self`,
  `Papers.arxiv_2410_01749.continuous_euclMul`,
  `Papers.arxiv_2410_01749.measurable_matrix_inv`.
- `Papers.arxiv_2410_01749.matrixFrobeniusInner`,
  `Papers.arxiv_2410_01749.matrixFrobeniusNorm`,
  `Papers.arxiv_2410_01749.matrixFrobeniusNorm_sq`,
  `Papers.arxiv_2410_01749.matrixFrobeniusNorm_add_le`,
  `Papers.arxiv_2410_01749.norm_euclMul_le`,
  `Papers.arxiv_2410_01749.norm_euclMul_transpose_le`.
- `Papers.arxiv_2410_01749.inner_euclMul_nonneg_of_posSemidef`,
  `Papers.arxiv_2410_01749.isSymm_of_posSemidef`,
  `Papers.arxiv_2410_01749.isSymm_of_posDef`,
  `Papers.arxiv_2410_01749.exists_pos_le_inner_euclMul_of_posDef`,
  `Papers.arxiv_2410_01749.posDef_of_sub_smul_one_posSemidef`,
  `Papers.arxiv_2410_01749.norm_euclMul_inv_le_of_sub_smul_one_posSemidef`,
  `Papers.arxiv_2410_01749.le_inner_euclMul_inv_of_sub_smul_one_posSemidef`.
- `Papers.arxiv_2410_01749.tripleNorm`, `Papers.arxiv_2410_01749.tripleNorm_add_le`,
  `Papers.arxiv_2410_01749.driverInner`, `Papers.arxiv_2410_01749.abs_driverInner_le`.

## Source correspondence

- `FBSDE2500801new.tex` (`arXiv:2410.01749`):
  - Driver pairing on $\mathbb{R}^{3n}$ (around `\label{eq:1.1}`): `tripleNorm`, `driverInner`,
    and linearity/Cauchy–Schwarz bounds.
  - Frobenius matrix inner product and norm: `matrixFrobeniusInner`,
    `matrixFrobeniusNorm`.
  - Symmetric, positive definite, and uniformly coercive cost matrices:
    `inner_euclMul_sub_self`, `posDef_of_sub_smul_one_posSemidef`,
    `le_inner_euclMul_inv_of_sub_smul_one_posSemidef`, and `measurable_matrix_inv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix WithLp
open scoped BigOperators

namespace Papers.arxiv_2410_01749

/-! ### 1. Euclidean Matrix-Vector Action -/

section EuclMul

/-- Action of a real `m × n` matrix on `EuclideanSpace ℝ (Fin n)` via `Matrix.toEuclideanLin`. -/
noncomputable def euclMul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanLin M x

/-- Definitional unfolding lemma for `euclMul`. -/
theorem euclMul_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclMul M x = Matrix.toEuclideanLin M x := by rfl

/-- Left zero matrix acts as zero on Euclidean vectors. -/
@[simp, grind =]
theorem euclMul_zero_left {m n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    euclMul (0 : Matrix (Fin m) (Fin n) ℝ) x = 0 := by
  simp [euclMul]

/-- Matrix action sends the zero Euclidean vector to zero. -/
@[simp, grind =]
theorem euclMul_zero_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    euclMul M (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [euclMul]

/-- Left additivity of `euclMul` in the matrix argument. -/
@[simp, grind =]
theorem euclMul_add_left {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclMul (A + B) x = euclMul A x + euclMul B x := by
  simp [euclMul]

/-- Right additivity of `euclMul` in the vector argument. -/
@[simp, grind =]
theorem euclMul_add_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclMul M (x + y) = euclMul M x + euclMul M y := by
  simp [euclMul]

/-- Left subtraction compatibility of `euclMul`. -/
@[simp, grind =]
theorem euclMul_sub_left {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclMul (A - B) x = euclMul A x - euclMul B x := by
  simp [euclMul]

/-- Right subtraction compatibility of `euclMul`. -/
@[simp, grind =]
theorem euclMul_sub_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclMul M (x - y) = euclMul M x - euclMul M y := by
  simp [euclMul]

/-- Left negation compatibility of `euclMul`. -/
@[simp, grind =]
theorem euclMul_neg_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclMul (-M) x = -euclMul M x := by
  simp [euclMul]

/-- Right negation compatibility of `euclMul`. -/
@[simp, grind =]
theorem euclMul_neg_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclMul M (-x) = -euclMul M x := by
  simp [euclMul]

/-- Left scalar multiplication compatibility of `euclMul`. -/
@[simp, grind =]
theorem euclMul_smul_left {m n : ℕ} (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclMul (c • M) x = c • euclMul M x := by
  simp [euclMul]

/-- Right scalar multiplication compatibility of `euclMul`. -/
@[simp, grind =]
theorem euclMul_smul_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclMul M (c • x) = c • euclMul M x := by
  simp [euclMul]

/-- Identity matrix acts as the identity on Euclidean vectors. -/
@[simp, grind =]
theorem euclMul_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    euclMul (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  simp [euclMul]

/-- Associativity of matrix multiplication with Euclidean vector action. -/
@[simp, grind =]
theorem euclMul_mul {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    euclMul (A * B) x = euclMul A (euclMul B x) := by
  simp [euclMul, Matrix.toLpLin_mul_same]

/-- Adjoint identity moving a matrix from the left inner-product slot to its transpose on the
right. -/
theorem inner_euclMul_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ (euclMul M x) y = inner ℝ x (euclMul Mᵀ y) := by
  rw [euclMul_def, euclMul_def, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- Adjoint identity moving a transposed matrix from the right inner-product slot to the left. -/
theorem inner_euclMul_right {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ x (euclMul Mᵀ y) = inner ℝ (euclMul M x) y :=
  (inner_euclMul_left M x y).symm

/-- Symmetry of the bilinear pairing induced by a symmetric square matrix. -/
theorem inner_euclMul_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (euclMul M x) y = inner ℝ x (euclMul M y) := by
  rw [inner_euclMul_left, hM.eq]

/-- Gram quadratic form identity `⟪(Mᵀ * M) x, x⟫ = ‖M x‖ ^ 2`. -/
theorem inner_euclMul_transpose_mul_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (euclMul (Mᵀ * M) x) x = ‖euclMul M x‖ ^ 2 := by
  rw [euclMul_mul, inner_euclMul_left, Matrix.transpose_transpose, real_inner_self_eq_norm_sq]

/-- Gram quadratic form identity `⟪x, (Mᵀ * M) x⟫ = ‖M x‖ ^ 2`. -/
theorem inner_self_euclMul_transpose_mul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (euclMul (Mᵀ * M) x) = ‖euclMul M x‖ ^ 2 := by
  rw [real_inner_comm, inner_euclMul_transpose_mul_self]

/-- Quadratic difference expansion `⟪M x, x⟫ - ⟪M y, y⟫ = ⟪M (x - y), x - y⟫ + 2 ⟪M y, x - y⟫`
for a symmetric matrix `M`. -/
theorem inner_euclMul_sub_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (euclMul M x) x - inner ℝ (euclMul M y) y =
      inner ℝ (euclMul M (x - y)) (x - y) + 2 * inner ℝ (euclMul M y) (x - y) := by
  have hsym : inner ℝ (euclMul M x) y = inner ℝ (euclMul M y) x := by
    rw [inner_euclMul_symm hM x y, real_inner_comm]
  rw [euclMul_sub_right, inner_sub_left, inner_sub_right, inner_sub_right, hsym]
  ring

/-- Joint continuity of the Euclidean matrix-vector action `(M, x) ↦ euclMul M x`. -/
@[continuity, fun_prop]
theorem continuous_euclMul {m n : ℕ} :
    Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      euclMul p.1 p.2) := by
  have hmul : Continuous (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      p.1 *ᵥ p.2.ofLp) :=
    continuous_fst.matrix_mulVec
      ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp continuous_snd)
  have hcomp : (fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      euclMul p.1 p.2) =
      fun p ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm (p.1 *ᵥ p.2.ofLp) := rfl
  rw [hcomp]
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp hmul

/-- Borel measurability of matrix inversion `R ↦ R⁻¹` on `Matrix (Fin m) (Fin m) ℝ`. -/
theorem measurable_matrix_inv {m : ℕ} :
    Measurable (fun R : Matrix (Fin m) (Fin m) ℝ ↦ R⁻¹) := by
  rw [Matrix.measurable_iff]
  intro i j
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact (Continuous.matrix_det continuous_id).measurable.inv.mul
    ((Continuous.matrix_adjugate continuous_id).matrix_elem i j).measurable

end EuclMul

/-! ### 2. Frobenius Matrix Inner Product and Norm -/

section Frobenius

/-- Frobenius inner product `⟪A, B⟫_F = tr (A * Bᵀ)` of two real `m × n` matrices. -/
def matrixFrobeniusInner {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Matrix.trace (A * Bᵀ)

/-- Frobenius norm `|A|_F = √(tr (A * Aᵀ))` of a real `m × n` matrix. -/
noncomputable def matrixFrobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (Matrix.trace (A * Aᵀ))

/-- Definitional unfolding lemma for `matrixFrobeniusInner`. -/
theorem matrixFrobeniusInner_def {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusInner A B = Matrix.trace (A * Bᵀ) := by rfl

/-- Definitional unfolding lemma for `matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm A = Real.sqrt (Matrix.trace (A * Aᵀ)) := by rfl

private lemma trace_mul_transpose_eq_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (A * Aᵀ) = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, sq]

/-- Coordinate sum-of-squares formula for `matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_eq_sqrt_sum_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm A = Real.sqrt (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) := by
  rw [matrixFrobeniusNorm_def, trace_mul_transpose_eq_sum_sq]

/-- Squared Frobenius norm as the double sum of squared entries. -/
theorem matrixFrobeniusNorm_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm A ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [matrixFrobeniusNorm_eq_sqrt_sum_sq]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The Frobenius norm of the zero matrix is zero. -/
@[simp, grind =]
theorem matrixFrobeniusNorm_zero {m n : ℕ} :
    matrixFrobeniusNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [matrixFrobeniusNorm_def]

/-- Negating a matrix preserves its Frobenius norm. -/
@[simp, grind =]
theorem matrixFrobeniusNorm_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm (-A) = matrixFrobeniusNorm A := by
  simp [matrixFrobeniusNorm_def]

/-- Transposing a matrix preserves its Frobenius norm. -/
@[simp, grind =]
theorem matrixFrobeniusNorm_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm Aᵀ = matrixFrobeniusNorm A := by
  rw [matrixFrobeniusNorm_eq_sqrt_sum_sq, matrixFrobeniusNorm_eq_sqrt_sum_sq, Finset.sum_comm]
  simp only [Matrix.transpose_apply]

/-- Nonnegativity of `matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixFrobeniusNorm A :=
  Real.sqrt_nonneg _

/-- Positive homogeneity of `matrixFrobeniusNorm` under scalar multiplication. -/
theorem matrixFrobeniusNorm_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm (c • A) = |c| * matrixFrobeniusNorm A := by
  rw [matrixFrobeniusNorm_eq_sqrt_sum_sq, matrixFrobeniusNorm_eq_sqrt_sum_sq]
  have hsum : (∑ i : Fin m, ∑ j : Fin n, ((c • A) i j) ^ 2) =
      c ^ 2 * ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma frobenius_norm_eq_matrixFrobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    @Norm.norm (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A =
      matrixFrobeniusNorm A := by
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, matrixFrobeniusNorm_eq_sqrt_sum_sq]
  simp [Real.norm_eq_abs]

/-- Triangle inequality for `matrixFrobeniusNorm`. -/
theorem matrixFrobeniusNorm_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm (A + B) ≤ matrixFrobeniusNorm A + matrixFrobeniusNorm B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobenius_norm_eq_matrixFrobeniusNorm] using norm_add_le A B

/-- Continuity of `matrixFrobeniusNorm` on `Matrix (Fin m) (Fin n) ℝ`. -/
@[continuity, fun_prop]
theorem continuous_matrixFrobeniusNorm {m n : ℕ} :
    Continuous (matrixFrobeniusNorm (m := m) (n := n)) := by
  have hfn : matrixFrobeniusNorm (m := m) (n := n) =
      fun A : Matrix (Fin m) (Fin n) ℝ ↦ Real.sqrt (Matrix.trace (A * Aᵀ)) := rfl
  rw [hfn]
  exact ((continuous_id.matrix_mul continuous_id.matrix_transpose).matrix_trace).sqrt

/-- Submultiplicativity of the Frobenius norm on Euclidean vectors: `‖A x‖ ≤ |A|_F * ‖x‖`. -/
theorem norm_euclMul_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖euclMul A x‖ ≤ matrixFrobeniusNorm A * ‖x‖ := by
  have hsq : ‖euclMul A x‖ ^ 2 ≤ (matrixFrobeniusNorm A * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hrow : ∀ i : Fin m,
        (euclMul A x i) ^ 2 ≤ (∑ j : Fin n, (A i j) ^ 2) * ‖x‖ ^ 2 := fun i ↦ by
      have hcoord : euclMul A x i = ∑ j : Fin n, A i j * x j := by
        simp [euclMul_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hcoord, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j ↦ x j)
    calc
      ∑ i : Fin m, (euclMul A x i) ^ 2
        ≤ ∑ i : Fin m, (∑ j : Fin n, (A i j) ^ 2) * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2) * ‖x‖ ^ 2 := by
          rw [← Finset.sum_mul]
      _ = (matrixFrobeniusNorm A * ‖x‖) ^ 2 := by
          rw [← matrixFrobeniusNorm_sq, mul_pow]
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (matrixFrobeniusNorm_nonneg A) (norm_nonneg x))).2

/-- Submultiplicativity of the Frobenius norm on transposed action: `‖Aᵀ y‖ ≤ |A|_F * ‖y‖`. -/
theorem norm_euclMul_transpose_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ‖euclMul Aᵀ y‖ ≤ matrixFrobeniusNorm A * ‖y‖ := by
  simpa [matrixFrobeniusNorm_transpose] using norm_euclMul_le Aᵀ y

open scoped Matrix.Norms.Elementwise in
/-- Mathlib's entrywise supremum norm `‖A‖` is bounded above by `matrixFrobeniusNorm A`. -/
theorem norm_le_matrixFrobeniusNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ≤ matrixFrobeniusNorm A := by
  rw [Matrix.norm_le_iff (matrixFrobeniusNorm_nonneg A)]
  intro i j
  rw [Real.norm_eq_abs, matrixFrobeniusNorm_eq_sqrt_sum_sq]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  have h1 : (A i j) ^ 2 ≤ ∑ b : Fin n, (A i b) ^ 2 :=
    Finset.single_le_sum (fun b _ ↦ sq_nonneg (A i b)) (Finset.mem_univ j)
  have h2 : ∑ b : Fin n, (A i b) ^ 2 ≤ ∑ a : Fin m, ∑ b : Fin n, (A a b) ^ 2 :=
    Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ sq_nonneg (A a b))
      (Finset.mem_univ i)
  exact h1.trans h2

open scoped Matrix.Norms.Elementwise in
/-- `matrixFrobeniusNorm A` is bounded above by `√(m * n) * ‖A‖` in Mathlib's entrywise
supremum norm. -/
theorem matrixFrobeniusNorm_le_sqrt_mul_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobeniusNorm A ≤ Real.sqrt (m * n) * ‖A‖ := by
  have hsq : ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 ≤ (Real.sqrt (m * n) * ‖A‖) ^ 2 := by
    have hentry : ∀ i : Fin m, ∀ j : Fin n, (A i j) ^ 2 ≤ ‖A‖ ^ 2 := fun i j ↦ by
      rw [← sq_abs (A i j), ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_apply_le_norm A) 2
    calc
      ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2
        ≤ ∑ _i : Fin m, ∑ _j : Fin n, ‖A‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (m : ℝ) * (n : ℝ) * ‖A‖ ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ = (Real.sqrt (m * n) * ‖A‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n))]
  rw [matrixFrobeniusNorm_eq_sqrt_sum_sq]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg A), hsq⟩

end Frobenius

/-! ### 3. Positive Semidefinite, Positive Definite, and Uniformly Coercive Matrices -/

section PosDefBounds

private lemma inner_euclMul_eq_dotProduct {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (euclMul M x) x = star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- Positive semidefiniteness gives `0 ≤ ⟪euclMul M x, x⟫`. -/
theorem inner_euclMul_nonneg_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ inner ℝ (euclMul M x) x := by
  rw [inner_euclMul_eq_dotProduct]
  exact hM.dotProduct_mulVec_nonneg x.ofLp

/-- Every real positive semidefinite matrix is symmetric. -/
theorem isSymm_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    M.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hM.isHermitian

/-- Every real positive definite matrix is symmetric. -/
theorem isSymm_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M.IsSymm :=
  isSymm_of_posSemidef hM.posSemidef

/-- Every positive definite real matrix is invertible. -/
theorem isUnit_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    IsUnit M :=
  hM.isUnit

/-- The inverse of a positive definite real matrix is positive definite. -/
theorem posDef_inv_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    M⁻¹.PosDef :=
  hM.inv

/-- Left inverse cancellation `euclMul M⁻¹ (euclMul M x) = x` for positive definite `M`. -/
theorem euclMul_inv_cancel_left {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclMul M⁻¹ (euclMul M x) = x := by
  rw [← euclMul_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
    euclMul_one]

/-- Right inverse cancellation `euclMul M (euclMul M⁻¹ x) = x` for positive definite `M`. -/
theorem euclMul_inv_cancel_right {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ (Fin n)) :
    euclMul M (euclMul M⁻¹ x) = x := by
  rw [← euclMul_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
    euclMul_one]

/-- Strict positivity `0 < ⟪euclMul M x, x⟫` for nonzero `x` when `M` is positive definite. -/
theorem inner_euclMul_pos_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < inner ℝ (euclMul M x) x := by
  rw [inner_euclMul_eq_dotProduct]
  have hof : x.ofLp ≠ 0 := fun h ↦ hx (by ext i; exact congrFun h i)
  exact hM.dotProduct_mulVec_pos hof

/-- A positive definite quadratic form can be nonpositive only at the zero vector. -/
theorem eq_zero_of_inner_euclMul_le_zero_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : inner ℝ (euclMul M x) x ≤ 0) :
    x = 0 := by
  by_contra hne
  exact not_le_of_gt (inner_euclMul_pos_of_posDef hM hne) hx

/-- Every positive definite real matrix satisfies a uniform quadratic coercivity bound
`c * ‖x‖ ^ 2 ≤ ⟪euclMul M x, x⟫` for some `c > 0`. -/
theorem exists_pos_le_inner_euclMul_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    ∃ c > 0, ∀ x : EuclideanSpace ℝ (Fin n), c * ‖x‖ ^ 2 ≤ inner ℝ (euclMul M x) x := by
  cases n with
  | zero =>
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    have hx : x = 0 := Subsingleton.elim x 0
    simp [hx]
  | succ k =>
    let S : Set (EuclideanSpace ℝ (Fin (k + 1))) := Metric.sphere 0 1
    have hSne : S.Nonempty := ⟨EuclideanSpace.single 0 1, by simp [S, PiLp.norm_single]⟩
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin (k + 1)) ↦
        inner ℝ (euclMul M u) u) :=
      (continuous_euclMul.comp (continuous_const.prodMk continuous_id)).inner continuous_id
    obtain ⟨u₀, hu₀, hmin⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).exists_isMinOn
        hSne hcont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0
      have hnorm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀
      simp [h0] at hnorm
    refine ⟨inner ℝ (euclMul M u₀) u₀, inner_euclMul_pos_of_posDef hM hu₀_ne, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hu_mem : (‖x‖⁻¹ • x) ∈ S := by
        simp [S, norm_smul, hnorm_pos.ne']
      have hle : inner ℝ (euclMul M u₀) u₀ ≤
          inner ℝ (euclMul M (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) := hmin hu_mem
      rw [euclMul_smul_right, real_inner_smul_left, real_inner_smul_right] at hle
      have hsq : ‖x‖⁻¹ * (‖x‖⁻¹ * inner ℝ (euclMul M x) x) =
          inner ℝ (euclMul M x) x / ‖x‖ ^ 2 := by
        ring
      rw [hsq, le_div_iff₀ (sq_pos_of_pos hnorm_pos)] at hle
      exact hle

/-- If `R - δ • 1` is positive semidefinite with `0 < δ`, then `R` is positive definite. -/
theorem posDef_of_sub_smul_one_posSemidef {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hR : (R - δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef) :
    R.PosDef := by
  have h1 : (δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := Matrix.PosDef.one.smul hδ
  simpa [sub_add_cancel] using Matrix.PosDef.posSemidef_add hR h1

/-- If `R - δ • 1` is positive semidefinite, then `δ * ‖u‖ ^ 2 ≤ ⟪euclMul R u, u⟫`. -/
theorem le_inner_euclMul_of_sub_smul_one_posSemidef {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    {δ : ℝ} (hR : (R - δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef)
    (u : EuclideanSpace ℝ (Fin m)) :
    δ * ‖u‖ ^ 2 ≤ inner ℝ (euclMul R u) u := by
  have hnn := inner_euclMul_nonneg_of_posSemidef hR u
  rw [euclMul_sub_left, euclMul_smul_left, euclMul_one, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, sub_nonneg] at hnn
  exact hnn

/-- Uniform operator-norm bound `‖euclMul R⁻¹ u‖ ≤ δ⁻¹ * ‖u‖` when `R - δ • 1` is positive
semidefinite with `0 < δ`. -/
theorem norm_euclMul_inv_le_of_sub_smul_one_posSemidef {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hR : (R - δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef)
    (u : EuclideanSpace ℝ (Fin m)) :
    ‖euclMul R⁻¹ u‖ ≤ δ⁻¹ * ‖u‖ := by
  have hRpd : R.PosDef := posDef_of_sub_smul_one_posSemidef hδ hR
  let v : EuclideanSpace ℝ (Fin m) := euclMul R⁻¹ u
  rcases eq_or_ne v 0 with hv0 | hvne
  · change ‖v‖ ≤ δ⁻¹ * ‖u‖
    rw [hv0, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg u)
  · have hcoer := le_inner_euclMul_of_sub_smul_one_posSemidef hR v
    have hRv : euclMul R v = u := euclMul_inv_cancel_right hRpd u
    rw [hRv] at hcoer
    have hcs : inner ℝ u v ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
    have hmul : δ * ‖v‖ ≤ ‖u‖ := by
      nlinarith [hcoer, hcs, hv_pos]
    change ‖v‖ ≤ δ⁻¹ * ‖u‖
    rwa [le_inv_mul_iff₀ hδ]

/-- Coercive lower bound `(δ / C ^ 2) * ‖u‖ ^ 2 ≤ ⟪euclMul R⁻¹ u, u⟫` when `R - δ • 1` is
positive semidefinite with `0 < δ` and `matrixFrobeniusNorm R ≤ C` for `0 < C`. -/
theorem le_inner_euclMul_inv_of_sub_smul_one_posSemidef {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    {δ : ℝ} (hδ : 0 < δ) (hR : (R - δ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef)
    {C : ℝ} (hC : 0 < C) (hRC : matrixFrobeniusNorm R ≤ C)
    (u : EuclideanSpace ℝ (Fin m)) :
    (δ / C ^ 2) * ‖u‖ ^ 2 ≤ inner ℝ (euclMul R⁻¹ u) u := by
  have hRpd : R.PosDef := posDef_of_sub_smul_one_posSemidef hδ hR
  let v : EuclideanSpace ℝ (Fin m) := euclMul R⁻¹ u
  have hRv : euclMul R v = u := euclMul_inv_cancel_right hRpd u
  have hcoer : δ * ‖v‖ ^ 2 ≤ inner ℝ (euclMul R v) v :=
    le_inner_euclMul_of_sub_smul_one_posSemidef hR v
  have hinner : inner ℝ (euclMul R⁻¹ u) u = inner ℝ (euclMul R v) v := by
    change inner ℝ v u = inner ℝ (euclMul R v) v
    rw [← hRv, real_inner_comm]
  have hu_le : ‖u‖ ≤ C * ‖v‖ := by
    calc
      ‖u‖ = ‖euclMul R v‖ := by rw [hRv]
      _ ≤ matrixFrobeniusNorm R * ‖v‖ := norm_euclMul_le R v
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hRC (norm_nonneg v)
  have hu_sq : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 * C ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg u) hu_le 2
    rw [mul_pow, mul_comm (C ^ 2)] at hsq
    exact hsq
  have hdiv : ‖u‖ ^ 2 / C ^ 2 ≤ ‖v‖ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hC)).mpr hu_sq
  calc
    (δ / C ^ 2) * ‖u‖ ^ 2 = δ * (‖u‖ ^ 2 / C ^ 2) := by ring
    _ ≤ δ * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hδ.le
    _ ≤ inner ℝ (euclMul R v) v := hcoer
    _ = inner ℝ (euclMul R⁻¹ u) u := hinner.symm

end PosDefBounds

/-! ### 4. Triple State-Backward-Martingale Space and Driver Pairing -/

section TripleSpace

/-- Euclidean norm on the triple space `(x, y', z') ∈ ℝⁿ × ℝⁿ × ℝⁿ`. -/
noncomputable def tripleNorm {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (‖θ.1‖ ^ 2 + ‖θ.2.1‖ ^ 2 + ‖θ.2.2‖ ^ 2)

/-- Componentwise Euclidean inner product pairing `⟨Γ.1, θ.1⟩ + ⟨Γ.2.1, θ.2.1⟩ + ⟨Γ.2.2, θ.2.2⟩`
on `ℝⁿ × ℝⁿ × ℝⁿ`. -/
noncomputable def driverInner {n : ℕ}
    (Γ θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  inner ℝ Γ.1 θ.1 + inner ℝ Γ.2.1 θ.2.1 + inner ℝ Γ.2.2 θ.2.2

/-- Definitional unfolding lemma for `tripleNorm`. -/
theorem tripleNorm_def {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    tripleNorm θ = Real.sqrt (‖θ.1‖ ^ 2 + ‖θ.2.1‖ ^ 2 + ‖θ.2.2‖ ^ 2) := by rfl

/-- Definitional unfolding lemma for `driverInner`. -/
theorem driverInner_def {n : ℕ}
    (Γ θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    driverInner Γ θ = inner ℝ Γ.1 θ.1 + inner ℝ Γ.2.1 θ.2.1 + inner ℝ Γ.2.2 θ.2.2 := by rfl

/-- The triple norm of the zero element is zero. -/
@[simp, grind =]
theorem tripleNorm_zero {n : ℕ} :
    tripleNorm (0 :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [tripleNorm_def]

/-- Negation invariance of `tripleNorm`. -/
@[simp, grind =]
theorem tripleNorm_neg {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    tripleNorm (-θ) = tripleNorm θ := by
  simp [tripleNorm_def]

/-- Nonnegativity of `tripleNorm`. -/
theorem tripleNorm_nonneg {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    0 ≤ tripleNorm θ :=
  Real.sqrt_nonneg _

/-- Squared triple norm identity `tripleNorm θ ^ 2 = ‖θ.1‖ ^ 2 + ‖θ.2.1‖ ^ 2 + ‖θ.2.2‖ ^ 2`. -/
theorem tripleNorm_sq {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    tripleNorm θ ^ 2 = ‖θ.1‖ ^ 2 + ‖θ.2.1‖ ^ 2 + ‖θ.2.2‖ ^ 2 := by
  rw [tripleNorm_def]
  exact Real.sq_sqrt (by positivity)

/-- First component norm bound `‖θ.1‖ ≤ tripleNorm θ`. -/
theorem norm_fst_le_tripleNorm {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ‖θ.1‖ ≤ tripleNorm θ := by
  rw [tripleNorm_def]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖θ.2.1‖, sq_nonneg ‖θ.2.2‖])

/-- Second component norm bound `‖θ.2.1‖ ≤ tripleNorm θ`. -/
theorem norm_snd_fst_le_tripleNorm {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ‖θ.2.1‖ ≤ tripleNorm θ := by
  rw [tripleNorm_def]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖θ.1‖, sq_nonneg ‖θ.2.2‖])

/-- Third component norm bound `‖θ.2.2‖ ≤ tripleNorm θ`. -/
theorem norm_snd_snd_le_tripleNorm {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    ‖θ.2.2‖ ≤ tripleNorm θ := by
  rw [tripleNorm_def]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖θ.1‖, sq_nonneg ‖θ.2.1‖])

/-- Upper bound `tripleNorm θ ≤ ‖θ.1‖ + ‖θ.2.1‖ + ‖θ.2.2‖`. -/
theorem tripleNorm_le_add_norm {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    tripleNorm θ ≤ ‖θ.1‖ + ‖θ.2.1‖ + ‖θ.2.2‖ := by
  rw [tripleNorm_def]
  exact Real.sqrt_le_iff.mpr
    ⟨by positivity, by nlinarith [norm_nonneg θ.1, norm_nonneg θ.2.1, norm_nonneg θ.2.2]⟩

/-- Cauchy–Schwarz inequality for `driverInner` and `tripleNorm`. -/
theorem abs_driverInner_le {n : ℕ}
    (Γ θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    |driverInner Γ θ| ≤ tripleNorm Γ * tripleNorm θ := by
  have h1 : |driverInner Γ θ| ≤
      ‖Γ.1‖ * ‖θ.1‖ + ‖Γ.2.1‖ * ‖θ.2.1‖ + ‖Γ.2.2‖ * ‖θ.2.2‖ := by
    rw [driverInner_def]
    calc
      |inner ℝ Γ.1 θ.1 + inner ℝ Γ.2.1 θ.2.1 + inner ℝ Γ.2.2 θ.2.2|
        ≤ |inner ℝ Γ.1 θ.1 + inner ℝ Γ.2.1 θ.2.1| + |inner ℝ Γ.2.2 θ.2.2| := abs_add_le _ _
      _ ≤ |inner ℝ Γ.1 θ.1| + |inner ℝ Γ.2.1 θ.2.1| + |inner ℝ Γ.2.2 θ.2.2| := by
          gcongr
          exact abs_add_le _ _
      _ ≤ ‖Γ.1‖ * ‖θ.1‖ + ‖Γ.2.1‖ * ‖θ.2.1‖ + ‖Γ.2.2‖ * ‖θ.2.2‖ := by
          gcongr <;> exact abs_real_inner_le_norm _ _
  have h2 : (‖Γ.1‖ * ‖θ.1‖ + ‖Γ.2.1‖ * ‖θ.2.1‖ + ‖Γ.2.2‖ * ‖θ.2.2‖) ^ 2 ≤
      (tripleNorm Γ * tripleNorm θ) ^ 2 := by
    rw [mul_pow, tripleNorm_sq, tripleNorm_sq]
    nlinarith [sq_nonneg (‖Γ.1‖ * ‖θ.2.1‖ - ‖Γ.2.1‖ * ‖θ.1‖),
      sq_nonneg (‖Γ.1‖ * ‖θ.2.2‖ - ‖Γ.2.2‖ * ‖θ.1‖),
      sq_nonneg (‖Γ.2.1‖ * ‖θ.2.2‖ - ‖Γ.2.2‖ * ‖θ.2.1‖)]
  have h3 := (abs_le_of_sq_le_sq' h2
    (mul_nonneg (tripleNorm_nonneg Γ) (tripleNorm_nonneg θ))).2
  exact h1.trans h3

/-- Left additivity of `driverInner`. -/
theorem driverInner_add_left {n : ℕ}
    (Γ₁ Γ₂ θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    driverInner (Γ₁ + Γ₂) θ = driverInner Γ₁ θ + driverInner Γ₂ θ := by
  simp only [driverInner_def, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

/-- Left subtraction linearity of `driverInner`. -/
theorem driverInner_sub_left {n : ℕ}
    (Γ₁ Γ₂ θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    driverInner (Γ₁ - Γ₂) θ = driverInner Γ₁ θ - driverInner Γ₂ θ := by
  simp only [driverInner_def, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

/-- Left scalar linearity of `driverInner`. -/
theorem driverInner_smul_left {n : ℕ} (c : ℝ)
    (Γ θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    driverInner (c • Γ) θ = c * driverInner Γ θ := by
  simp only [driverInner_def, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left]
  ring

/-- Right additivity of `driverInner`. -/
theorem driverInner_add_right {n : ℕ}
    (Γ θ₁ θ₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    driverInner Γ (θ₁ + θ₂) = driverInner Γ θ₁ + driverInner Γ θ₂ := by
  simp only [driverInner_def, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

/-- Right subtraction linearity of `driverInner`. -/
theorem driverInner_sub_right {n : ℕ}
    (Γ θ₁ θ₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    driverInner Γ (θ₁ - θ₂) = driverInner Γ θ₁ - driverInner Γ θ₂ := by
  simp only [driverInner_def, Prod.fst_sub, Prod.snd_sub, inner_sub_right]
  ring

/-- Right scalar linearity of `driverInner`. -/
theorem driverInner_smul_right {n : ℕ} (c : ℝ)
    (Γ θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    driverInner Γ (c • θ) = c * driverInner Γ θ := by
  simp only [driverInner_def, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right]
  ring

/-- Left negation linearity of `driverInner`. -/
@[simp, grind =]
theorem driverInner_neg_left {n : ℕ}
    (Γ θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    driverInner (-Γ) θ = -driverInner Γ θ := by
  simp only [driverInner_def, Prod.fst_neg, Prod.snd_neg, inner_neg_left]
  ring

/-- Right negation linearity of `driverInner`. -/
@[simp, grind =]
theorem driverInner_neg_right {n : ℕ}
    (Γ θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    driverInner Γ (-θ) = -driverInner Γ θ := by
  simp only [driverInner_def, Prod.fst_neg, Prod.snd_neg, inner_neg_right]
  ring

/-- Self-pairing identity `driverInner θ θ = tripleNorm θ ^ 2`. -/
theorem driverInner_self_eq_tripleNorm_sq {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    driverInner θ θ = tripleNorm θ ^ 2 := by
  rw [driverInner_def, tripleNorm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Triangle inequality for `tripleNorm`. -/
theorem tripleNorm_add_le {n : ℕ}
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    tripleNorm (θ₁ + θ₂) ≤ tripleNorm θ₁ + tripleNorm θ₂ := by
  have hsq : tripleNorm (θ₁ + θ₂) ^ 2 ≤ (tripleNorm θ₁ + tripleNorm θ₂) ^ 2 := by
    rw [← driverInner_self_eq_tripleNorm_sq, driverInner_add_left, driverInner_add_right,
      driverInner_add_right, driverInner_self_eq_tripleNorm_sq,
      driverInner_self_eq_tripleNorm_sq]
    have h12 := (abs_le.mp (abs_driverInner_le θ₁ θ₂)).2
    have h21 := (abs_le.mp (abs_driverInner_le θ₂ θ₁)).2
    nlinarith
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg (tripleNorm_nonneg θ₁) (tripleNorm_nonneg θ₂))).2

/-- Zero in the left argument of `driverInner`. -/
@[simp, grind =]
theorem driverInner_zero_left {n : ℕ}
    (θ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    driverInner 0 θ = 0 := by
  simp [driverInner_def]

/-- Zero in the right argument of `driverInner`. -/
@[simp, grind =]
theorem driverInner_zero_right {n : ℕ}
    (Γ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    driverInner Γ 0 = 0 := by
  simp [driverInner_def]

end TripleSpace

end Papers.arxiv_2410_01749

