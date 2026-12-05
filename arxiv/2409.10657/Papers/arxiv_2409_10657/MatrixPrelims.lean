module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Jun Liu, "Underapproximating
   Safe Domains of Attraction for Discrete-Time Systems Using Implicit Representations of
   Backward Reachable Sets", arXiv:2409.10657, https://arxiv.org/abs/2409.10657. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Mathlib.Analysis.Matrix.Order

/-!
# Matrix Norms, Spectral Bounds, Positive-Definite Square Roots, and Discrete Lyapunov Preliminaries

This module formalizes under standard Lean axioms the Euclidean and operator-norm matrix
preliminaries, Rayleigh quotient eigenvalue bounds, positive-definite matrix square roots,
ellipsoidal coordinate support bounds, and discrete-time algebraic Lyapunov equation bridges used
in Mohamed Serry and Jun Liu, *Underapproximating Safe Domains of Attraction for Discrete-Time
Systems Using Implicit Representations of Backward Reachable Sets* (`arXiv:2409.10657`).

## Main declarations

- **Euclidean matrix-vector action, quadratic forms, and entrywise absolute values**:
  `matVec`, `quadForm`, `vecAbs`, `matAbs`, `inner_matVec_right`, `inner_matVec_left`,
  `quadForm_nonneg`, `quadForm_pos`, `quadForm_add_of_isSymm`, `norm_matVec_le_of_abs_coord_le`.
- **Induced Euclidean (`L²`) and supremum (`ℓ^∞`) matrix operator norms**:
  `l2OpNorm`, `norm_matVec_le`, `l2OpNorm_mul_le`, `l2OpNorm_transpose`,
  `l2OpNorm_eq_norm_toEuclideanCLM`, `l2OpNorm_pos_of_posDef`, `linftyOpNorm`,
  `norm_mulVec_le_linftyOpNorm`, `linftyOpNorm_eq_row_sum`.
- **Extreme eigenvalues, Rayleigh quotient bounds, and positive-definite square roots**:
  `minEigenvalue`, `maxEigenvalue`, `minEigenvalue_pos`, `minEigenvalue_le_maxEigenvalue`,
  `minEigenvalue_mul_norm_sq_le_quadForm`, `quadForm_le_maxEigenvalue_mul_norm_sq`, `posDefSqrt`,
  `posDefInvSqrt`, `posDefSqrt_mul_self`, `posDef_posDefSqrt`, `eq_posDefSqrt_of_posDef_sq`,
  `quadForm_eq_norm_posDefSqrt_sq`, `coord_sq_le_inv_diag_mul_quadForm`.
- **Discrete-time algebraic Lyapunov equation and open-unit-disk spectrum**:
  `HasUnitDiskSpectrum`, `hasUnitDiskSpectrum_iff_isSchurStable`,
  `existsUnique_posDef_discreteLyapunov`, `hasUnitDiskSpectrum_of_posDef_discreteLyapunov`,
  `quadForm_matVec_add_sub_of_discreteLyapunov`.

## Source correspondence

- Notation and Preliminaries (`main.tex`, lines 193–196):
  Euclidean and $\ell^\infty$ induced matrix norms $\|A\|$ and $\|A\|_\infty$, entrywise absolute
  values $|x|$ and $|A|$, minimum and maximum eigenvalues $\underline{\lambda}(A)$ and
  $\overline{\lambda}(A)$ on $\mathcal{S}^n$, unique positive-definite matrix square root
  $A^{1/2}$ and inverse square root $A^{-1/2}$ on $\mathcal{S}_{++}^n$, and Rayleigh identity
  $\underline{\lambda}(A)\|x\|^2 \le x^\intercal A x = \|A^{1/2} x\|^2 \le
  \overline{\lambda}(A)\|x\|^2$.
- Initial Safe Region of Attraction (`main.tex`, lines 420–475):
  open-unit-disk Jacobian spectrum condition, unique positive-definite solvability of
  $A^\intercal P A - P = -Q$, quadratic Lyapunov difference expansion, cubic and quartic remainder
  bounds via $|P^{1/2}|$ and $P^{1/2} A P^{-1/2}$, and hyper-rectangle inclusion via diagonal
  entries $P^{-1}_{i,i}$.

## Formalization Notes

None.
-/

public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2409_10657

/-! ### Euclidean Matrix-Vector Action, Quadratic Forms, and Entrywise Absolute Values -/

/-- Action of an $n \times m$ real matrix `A` on `EuclideanSpace ℝ (Fin m)` producing a vector in
`EuclideanSpace ℝ (Fin n)`. -/
def matVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A *ᵥ x.ofLp)

/-- Definitional unfolding of `matVec`. -/
theorem matVec_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    matVec A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
  rfl

/-- Underlying coordinate tuple of `matVec A x`. -/
@[simp, grind =]
theorem ofLp_matVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (matVec A x).ofLp = A *ᵥ x.ofLp := by
  rfl

/-- `matVec A` maps the zero vector to zero. -/
@[simp]
theorem matVec_zero {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    matVec A 0 = 0 := by
  ext i
  simp [matVec_def]

/-- The zero matrix acts as zero under `matVec`. -/
@[simp]
theorem zero_matVec {n m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    matVec (0 : Matrix (Fin n) (Fin m) ℝ) x = 0 := by
  ext i
  simp [matVec_def]

/-- Linearity of `matVec A` over vector addition. -/
theorem matVec_add {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    matVec A (x + y) = matVec A x + matVec A y := by
  ext i
  simp [matVec_def, Matrix.mulVec_add]

/-- Linearity of `matVec` in the matrix argument over addition. -/
theorem add_matVec {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    matVec (A + B) x = matVec A x + matVec B x := by
  ext i
  simp [matVec_def, Matrix.add_mulVec]

/-- Linearity of `matVec A` over vector subtraction. -/
theorem matVec_sub {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin m)) :
    matVec A (x - y) = matVec A x - matVec A y := by
  ext i
  simp [matVec_def, Matrix.mulVec_sub]

/-- Linearity of `matVec` in the matrix argument over subtraction. -/
theorem sub_matVec {n m : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    matVec (A - B) x = matVec A x - matVec B x := by
  ext i
  simp [matVec_def, Matrix.sub_mulVec]

/-- `matVec A` commutes with negation. -/
theorem matVec_neg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    matVec A (-x) = -matVec A x := by
  ext i
  simp [matVec_def, Matrix.mulVec_neg]

/-- Negating the matrix negates `matVec`. -/
theorem neg_matVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    matVec (-A) x = -matVec A x := by
  ext i
  simp [matVec_def, Matrix.neg_mulVec]

/-- Homogeneity of `matVec A` with respect to real scalar multiplication. -/
theorem matVec_smul {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    matVec A (c • x) = c • matVec A x := by
  ext i
  simp [matVec_def, Matrix.mulVec_smul]

/-- Homogeneity of `matVec` in the matrix argument with respect to real scalar multiplication. -/
theorem smul_matVec {n m : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    matVec (c • A) x = c • matVec A x := by
  ext i
  simp [matVec_def, Matrix.smul_mulVec]

/-- The identity matrix acts as the identity map on `EuclideanSpace ℝ (Fin n)`. -/
@[simp]
theorem matVec_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    matVec (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i
  simp [matVec_def]

/-- Matrix multiplication corresponds to composition of `matVec`. -/
theorem matVec_mul {n m p : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    matVec (A * B) x = matVec A (matVec B x) := by
  ext i
  simp [matVec_def, Matrix.mulVec_mulVec]

/-- `matVec A` is continuous between finite-dimensional Euclidean spaces. -/
@[fun_prop]
theorem continuous_matVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    Continuous (matVec A) :=
  ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin m)).trans
    LinearMap.toContinuousLinearMap A).continuous

/-- Adjointness of `matVec A` and `matVec Aᵀ` in the right slot of the Euclidean inner product. -/
theorem inner_matVec_right {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ x (matVec A y) = inner ℝ (matVec Aᵀ x) y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, ofLp_matVec]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

/-- Adjointness of `matVec A` and `matVec Aᵀ` in the left slot of the Euclidean inner product. -/
theorem inner_matVec_left {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (matVec A x) y = inner ℝ x (matVec Aᵀ y) := by
  rw [real_inner_comm, inner_matVec_right, real_inner_comm]

/-- Real quadratic form $x \mapsto x^\intercal P x = \langle x, P x \rangle$ on
`EuclideanSpace ℝ (Fin n)` associated with an $n \times n$ matrix `P`. -/
noncomputable def quadForm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ x (matVec P x)

/-- Definitional unfolding of `quadForm`. -/
theorem quadForm_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm P x = inner ℝ x (matVec P x) := by
  rfl

/-- Dot-product representation `quadForm P x = x.ofLp ⬝ᵥ (P *ᵥ x.ofLp)`. -/
theorem quadForm_eq_dotProduct {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm P x = x.ofLp ⬝ᵥ (P *ᵥ x.ofLp) := by
  rw [quadForm_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_matVec,
    dotProduct_comm]

/-- Every quadratic form vanishes at the origin. -/
@[simp]
theorem quadForm_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    quadForm P 0 = 0 := by
  simp [quadForm_def]

/-- The quadratic form of the zero matrix vanishes identically. -/
@[simp]
theorem zero_quadForm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (0 : Matrix (Fin n) (Fin n) ℝ) x = 0 := by
  simp [quadForm_def]

/-- Quadratic forms are even: `quadForm P (-x) = quadForm P x`. -/
@[simp]
theorem quadForm_neg {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm P (-x) = quadForm P x := by
  simp [quadForm_def, matVec_neg]

/-- Quadratic homogeneity `quadForm P (c • x) = c ^ 2 * quadForm P x`. -/
theorem quadForm_smul {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm P (c • x) = c ^ 2 * quadForm P x := by
  rw [quadForm_def, quadForm_def, matVec_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Linearity of `quadForm` in the matrix argument under scalar multiplication. -/
theorem smul_quadForm {n : ℕ} (c : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (c • P) x = c * quadForm P x := by
  rw [quadForm_def, quadForm_def, smul_matVec, real_inner_smul_right]

/-- `quadForm P` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop]
theorem continuous_quadForm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (quadForm P) :=
  continuous_id.inner (continuous_matVec P)

/-- Nonnegativity of `quadForm P` when `P` is positive semidefinite. -/
theorem quadForm_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadForm P x := by
  rw [quadForm_eq_dotProduct]
  simpa using hP.dotProduct_mulVec_nonneg x.ofLp

/-- Strict positivity of `quadForm P x` for nonzero `x` when `P` is positive definite. -/
theorem quadForm_pos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < quadForm P x := by
  rw [quadForm_eq_dotProduct]
  have hx_ofLp : x.ofLp ≠ 0 := fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)
  simpa using hP.dotProduct_mulVec_pos hx_ofLp

/-- Polarization expansion `(u + v)ᵀ P (u + v) = uᵀ P u + 2 (P u)ᵀ v + vᵀ P v` for symmetric
matrices `P`. -/
theorem quadForm_add_of_isSymm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    quadForm P (u + v) = quadForm P u + 2 * inner ℝ (matVec P u) v + quadForm P v := by
  rw [quadForm_def, matVec_add, inner_add_left, inner_add_right, inner_add_right]
  have huv : inner ℝ u (matVec P v) = inner ℝ (matVec P u) v := by
    rw [inner_matVec_right, hP.eq]
  have hvu : inner ℝ v (matVec P u) = inner ℝ (matVec P u) v := real_inner_comm _ _
  rw [huv, hvu, ← quadForm_def, ← quadForm_def]
  ring

/-- Componentwise absolute value $|x| \in \mathbb{R}_+^n$ of a Euclidean vector `x`. -/
def vecAbs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ |x.ofLp i|)

/-- Definitional unfolding of `vecAbs`. -/
theorem vecAbs_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    vecAbs x = WithLp.toLp 2 (fun i ↦ |x.ofLp i|) := by
  rfl

/-- Underlying coordinate tuple of `vecAbs x`. -/
@[simp, grind =]
theorem ofLp_vecAbs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (vecAbs x).ofLp = fun i ↦ |x.ofLp i| := by
  rfl

/-- Each coordinate of `vecAbs x` is nonnegative. -/
theorem vecAbs_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ (vecAbs x).ofLp i :=
  abs_nonneg (x.ofLp i)

/-- Taking componentwise absolute values preserves the Euclidean norm. -/
@[simp]
theorem norm_vecAbs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖vecAbs x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simp [sq_abs]

/-- Entrywise absolute value $|A| \in \mathbb{R}_+^{n \times m}$ of a real matrix `A`. -/
def matAbs {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ |A i j|

/-- Definitional unfolding of `matAbs`. -/
theorem matAbs_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    matAbs A = Matrix.of fun i j ↦ |A i j| := by
  rfl

/-- Entrywise evaluation of `matAbs A`. -/
@[simp, grind =]
theorem matAbs_apply {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    matAbs A i j = |A i j| := by
  rfl

/-- Every entry of `matAbs A` is nonnegative. -/
theorem matAbs_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (i : Fin n) (j : Fin m) :
    0 ≤ matAbs A i j :=
  abs_nonneg (A i j)

/-- **Componentwise dominance bound for `matVec`**: if $|z_j| \le c \eta_j$ for every coordinate
$j$ with $c \ge 0$, then $\|A z\| \le c \||A| \eta\|$. -/
theorem norm_matVec_le_of_abs_coord_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {z η : EuclideanSpace ℝ (Fin m)} {c : ℝ} (hc : 0 ≤ c)
    (hz : ∀ j, |z.ofLp j| ≤ c * η.ofLp j) :
    ‖matVec A z‖ ≤ c * ‖matVec (matAbs A) η‖ := by
  have hrow : ∀ i : Fin n,
      |(matVec A z).ofLp i| ≤ c * (matVec (matAbs A) η).ofLp i := fun i ↦ by
    simp only [ofLp_matVec, Matrix.mulVec, dotProduct, matAbs_apply]
    calc |∑ j, A i j * z.ofLp j|
        ≤ ∑ j, |A i j * z.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |A i j| * |z.ofLp j| := by simp_rw [abs_mul]
      _ ≤ ∑ j, |A i j| * (c * η.ofLp j) := by
          gcongr with j
          exact hz j
      _ = c * ∑ j, |A i j| * η.ofLp j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs_nonneg : 0 ≤ c * ‖matVec (matAbs A) η‖ := mul_nonneg hc (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nonneg, mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hci_nonneg : 0 ≤ c * (matVec (matAbs A) η).ofLp i :=
    (abs_nonneg _).trans (hrow i)
  have hsq : ((matVec A z).ofLp i) ^ 2 ≤ (c * (matVec (matAbs A) η).ofLp i) ^ 2 := by
    rw [← sq_abs ((matVec A z).ofLp i)]
    exact sq_le_sq₀ (abs_nonneg _) hci_nonneg |>.mpr (hrow i)
  simpa [mul_pow] using hsq

/-! ### Induced Euclidean (`L²`) and Supremum (`ℓ^∞`) Matrix Operator Norms -/

section OperatorNorms

/-- Induced Euclidean ($L^2$) matrix operator norm $\|A\|$ of an $n \times m$ real matrix `A`,
defined as the continuous linear operator norm on `EuclideanSpace`. -/
noncomputable def l2OpNorm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin m)).trans
    LinearMap.toContinuousLinearMap A‖

/-- Definitional unfolding of `l2OpNorm`. -/
theorem l2OpNorm_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    l2OpNorm A =
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin m)).trans
        LinearMap.toContinuousLinearMap A‖ := by
  rfl

/-- Nonnegativity of the induced Euclidean operator norm `l2OpNorm A`. -/
theorem l2OpNorm_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ l2OpNorm A :=
  norm_nonneg _

/-- The zero matrix has Euclidean operator norm zero. -/
@[simp]
theorem l2OpNorm_zero {n m : ℕ} :
    l2OpNorm (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  simp [l2OpNorm_def]

/-- Fundamental submultiplicative action bound $\|A x\| \le \|A\| \|x\|$ on `EuclideanSpace`. -/
theorem norm_matVec_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖matVec A x‖ ≤ l2OpNorm A * ‖x‖ :=
  ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin m)).trans
    LinearMap.toContinuousLinearMap A).le_opNorm x

/-- Submultiplicativity $\|A B\| \le \|A\| \|B\|$ of the induced Euclidean operator norm. -/
theorem l2OpNorm_mul_le {n m p : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin p) ℝ) :
    l2OpNorm (A * B) ≤ l2OpNorm A * l2OpNorm B := by
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_mul A B

/-- Transpose invariance $\|A^\intercal\| = \|A\|$ of the induced Euclidean operator norm. -/
theorem l2OpNorm_transpose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    l2OpNorm Aᵀ = l2OpNorm A := by
  open scoped Matrix.Norms.L2Operator in
  change ‖Aᵀ‖ = ‖A‖
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- Agreement of `l2OpNorm` on square matrices with `‖Matrix.toEuclideanCLM A‖`. -/
theorem l2OpNorm_eq_norm_toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    l2OpNorm A = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A‖ := by
  rfl

/-- Cauchy-Schwarz operator bound $|\langle x, A y \rangle| \le \|A\| \|x\| \|y\|$. -/
theorem abs_inner_matVec_le {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    |inner ℝ x (matVec A y)| ≤ l2OpNorm A * ‖x‖ * ‖y‖ := by
  calc |inner ℝ x (matVec A y)|
      ≤ ‖x‖ * ‖matVec A y‖ := abs_real_inner_le_norm x (matVec A y)
    _ ≤ ‖x‖ * (l2OpNorm A * ‖y‖) :=
        mul_le_mul_of_nonneg_left (norm_matVec_le A y) (norm_nonneg x)
    _ = l2OpNorm A * ‖x‖ * ‖y‖ := by ring

/-- Quadratic operator-norm bound $x^\intercal P x \le \|P\| \|x\|^2$. -/
theorem quadForm_le_l2OpNorm_mul_norm_sq {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm P x ≤ l2OpNorm P * ‖x‖ ^ 2 := by
  calc quadForm P x
      ≤ |quadForm P x| := le_abs_self _
    _ = |inner ℝ x (matVec P x)| := by rfl
    _ ≤ l2OpNorm P * ‖x‖ * ‖x‖ := abs_inner_matVec_le P x x
    _ = l2OpNorm P * ‖x‖ ^ 2 := by ring

/-- Every positive-definite matrix in positive dimension has strictly positive Euclidean operator
norm. -/
theorem l2OpNorm_pos_of_posDef {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    0 < l2OpNorm P := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he_ne : e ≠ 0 := by
    intro h0
    have h1 : (1 : ℝ) = 0 := by simpa [e] using congr_arg (fun v ↦ v.ofLp 0) h0
    exact one_ne_zero h1
  have he_norm : ‖e‖ = 1 := by
    simp [e]
  have hpos : 0 < quadForm P e := quadForm_pos hP he_ne
  have hle : quadForm P e ≤ l2OpNorm P * ‖e‖ ^ 2 := quadForm_le_l2OpNorm_mul_norm_sq P e
  rw [he_norm, one_pow, mul_one] at hle
  exact hpos.trans_le hle

/-- Induced supremum ($\ell^\infty$) matrix operator norm $\|A\|_\infty$ of an $n \times m$ real
matrix `A`, acting between `(Fin m → ℝ)` and `(Fin n → ℝ)` equipped with the supremum norm. -/
noncomputable def linftyOpNorm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)‖

/-- Definitional unfolding of `linftyOpNorm`. -/
theorem linftyOpNorm_def {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    linftyOpNorm A = ‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)‖ := by
  rfl

/-- Nonnegativity of `linftyOpNorm A`. -/
theorem linftyOpNorm_nonneg {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) :
    0 ≤ linftyOpNorm A :=
  norm_nonneg _

/-- The zero matrix has $\ell^\infty$ operator norm zero. -/
@[simp]
theorem linftyOpNorm_zero {n m : ℕ} :
    linftyOpNorm (0 : Matrix (Fin n) (Fin m) ℝ) = 0 := by
  simp [linftyOpNorm_def]

/-- Supremum-norm bound $\|A v\|_\infty \le \|A\|_\infty \|v\|_\infty$ for `v : Fin m → ℝ`. -/
theorem norm_mulVec_le_linftyOpNorm {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (v : Fin m → ℝ) :
    ‖A *ᵥ v‖ ≤ linftyOpNorm A * ‖v‖ :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)).le_opNorm v

/-- Explicit maximum absolute row-sum formula
$\|A\|_\infty = \max_{i} \sum_{j} |A_{i,j}|$ for nonempty row index `Fin n`. -/
theorem linftyOpNorm_eq_row_sum {n m : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin m) ℝ) :
    linftyOpNorm A = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j, |A i j|) := by
  open scoped Matrix.Norms.Operator NNReal in
  have hclm :
      LinearMap.toContinuousLinearMap (Matrix.mulVecLin A) =
        ContinuousLinearMap.mk (Matrix.mulVecLin A)
          (LinearMap.continuous_of_finiteDimensional _) := by
    ext v
    rfl
  have heq : linftyOpNorm A = ‖A‖ := by
    rw [linftyOpNorm_def, hclm, ← Matrix.linfty_opNorm_eq_opNorm A]
  rw [heq, Matrix.linfty_opNorm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (g := NNReal.toReal) (fun _ _ ↦ rfl)]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  simp [NNReal.coe_sum, Real.norm_eq_abs]

end OperatorNorms

/-! ### Eigenvalue Bounds and Positive-Definite Matrix Square Roots -/

section SpectralAndSqrt

/-- Minimum eigenvalue $\underline{\lambda}(A)$ of a real symmetric $n \times n$ matrix `A`
in positive dimension `n`. -/
noncomputable def minEigenvalue {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues

/-- Definitional unfolding of `minEigenvalue`. -/
theorem minEigenvalue_def {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    minEigenvalue hA =
      Finset.univ.inf' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues := by
  rfl

/-- Maximum eigenvalue $\overline{\lambda}(A)$ of a real symmetric $n \times n$ matrix `A`
in positive dimension `n`. -/
noncomputable def maxEigenvalue {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues

/-- Definitional unfolding of `maxEigenvalue`. -/
theorem maxEigenvalue_def {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    maxEigenvalue hA =
      Finset.univ.sup' Finset.univ_nonempty (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues := by
  rfl

/-- `minEigenvalue hA` bounds every eigenvalue of `A` from below. -/
theorem minEigenvalue_le_eigenvalues {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (i : Fin n) :
    minEigenvalue hA ≤ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- `maxEigenvalue hA` bounds every eigenvalue of `A` from above. -/
theorem eigenvalues_le_maxEigenvalue {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (i : Fin n) :
    (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i ≤ maxEigenvalue hA :=
  Finset.le_sup' _ (Finset.mem_univ i)

/-- Every positive-definite matrix in positive dimension has strictly positive minimum
eigenvalue. -/
theorem minEigenvalue_pos {n : ℕ} [NeZero n] {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    0 < minEigenvalue hP.isHermitian.isSymm := by
  rw [minEigenvalue_def, Finset.lt_inf'_iff]
  intro i _
  exact hP.eigenvalues_pos i

/-- Ordering $\underline{\lambda}(A) \le \overline{\lambda}(A)$ between minimum and maximum
eigenvalues. -/
theorem minEigenvalue_le_maxEigenvalue {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    minEigenvalue hA ≤ maxEigenvalue hA :=
  (minEigenvalue_le_eigenvalues hA 0).trans (eigenvalues_le_maxEigenvalue hA 0)

private lemma quadForm_eq_sum_eigenvalues_mul_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    quadForm A x = ∑ i : Fin n, hH.eigenvalues i * (inner ℝ (hH.eigenvectorBasis i) x) ^ 2 := by
  intro hH
  let b := hH.eigenvectorBasis
  rw [quadForm_def, ← b.sum_inner_mul_inner x (matVec A x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : matVec A (b i) = hH.eigenvalues i • b i := by
    apply WithLp.ofLp_injective 2
    simpa [ofLp_matVec, b] using hH.mulVec_eigenvectorBasis i
  have hr : inner ℝ (b i) (matVec A x) = hH.eigenvalues i * inner ℝ (b i) x := by
    rw [inner_matVec_right, hA.eq, hbi, real_inner_smul_left]
  rw [hr, real_inner_comm x (b i)]
  ring

/-- **Lower Rayleigh quotient bound**: $\underline{\lambda}(A) \|x\|^2 \le x^\intercal A x$ for
every real symmetric matrix `A` and vector `x`. -/
theorem minEigenvalue_mul_norm_sq_le_quadForm {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    minEigenvalue hA * ‖x‖ ^ 2 ≤ quadForm A x := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let b := hH.eigenvectorBasis
  rw [quadForm_eq_sum_eigenvalues_mul_sq hA x, ← b.sum_sq_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (minEigenvalue_le_eigenvalues hA i) (sq_nonneg _)

/-- **Upper Rayleigh quotient bound**: $x^\intercal A x \le \overline{\lambda}(A) \|x\|^2$ for
every real symmetric matrix `A` and vector `x`. -/
theorem quadForm_le_maxEigenvalue_mul_norm_sq {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm A x ≤ maxEigenvalue hA * ‖x‖ ^ 2 := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let b := hH.eigenvectorBasis
  rw [quadForm_eq_sum_eigenvalues_mul_sq hA x, ← b.sum_sq_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (eigenvalues_le_maxEigenvalue hA i) (sq_nonneg _)

/-- Norm-squared upper bound $\|x\|^2 \le (x^\intercal P x) / \underline{\lambda}(P)$ for a
positive-definite matrix `P`. -/
theorem norm_sq_le_quadForm_div_minEigenvalue {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 ≤ quadForm P x / minEigenvalue hP.isHermitian.isSymm := by
  rw [le_div_iff₀' (minEigenvalue_pos hP)]
  exact minEigenvalue_mul_norm_sq_le_quadForm hP.isHermitian.isSymm x

/-- Matrix square root $A^{1/2}$ of a real $n \times n$ matrix `A`, defined via the continuous
functional calculus `CFC.sqrt` with respect to the Loewner partial order. -/
noncomputable def posDefSqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt A

/-- Definitional unfolding of `posDefSqrt`. -/
theorem posDefSqrt_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    posDefSqrt A = CFC.sqrt A := by
  rfl

/-- Inverse matrix square root $A^{-1/2} := (A^{1/2})^{-1}$ of a real $n \times n$ matrix `A`. -/
noncomputable def posDefInvSqrt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (posDefSqrt A)⁻¹

/-- Definitional unfolding of `posDefInvSqrt`. -/
theorem posDefInvSqrt_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    posDefInvSqrt A = (posDefSqrt A)⁻¹ := by
  rfl

/-- Fundamental multiplicative identity $P^{1/2} P^{1/2} = P$ for positive-definite `P`. -/
theorem posDefSqrt_mul_self {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    posDefSqrt P * posDefSqrt P = P :=
  CFC.sqrt_mul_sqrt_self P (Matrix.nonneg_iff_posSemidef.mpr hP.posSemidef)

/-- Square identity $(P^{1/2})^2 = P$ for positive-definite `P`. -/
theorem posDefSqrt_sq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    posDefSqrt P ^ 2 = P := by
  rw [sq, posDefSqrt_mul_self hP]

/-- If `P` is positive definite, then `posDefSqrt P` is positive definite. -/
theorem posDef_posDefSqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (posDefSqrt P).PosDef := by
  have hpsd : (posDefSqrt P).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  rw [hpsd.posDef_iff_mulVec_injective]
  intro x y hxy
  apply hP.mulVec_injective
  rw [← posDefSqrt_mul_self hP, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]

/-- Symmetry of `posDefSqrt P` for positive-definite `P`. -/
theorem isSymm_posDefSqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (posDefSqrt P).IsSymm :=
  (posDef_posDefSqrt hP).isHermitian.isSymm

/-- **Uniqueness of the positive-definite square root**: if $K$ is positive definite and
$K^2 = P$ for positive-definite $P$, then $K = P^{1/2}$. -/
theorem eq_posDefSqrt_of_posDef_sq {n : ℕ} {P K : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hK : K.PosDef) (hsq : K ^ 2 = P) :
    K = posDefSqrt P := by
  symm
  rw [posDefSqrt_def, CFC.sqrt_eq_iff P K
    (Matrix.nonneg_iff_posSemidef.mpr hP.posSemidef)
    (Matrix.nonneg_iff_posSemidef.mpr hK.posSemidef), ← sq]
  exact hsq

/-- If `P` is positive definite, then `posDefInvSqrt P` is positive definite. -/
theorem posDef_posDefInvSqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (posDefInvSqrt P).PosDef :=
  (posDef_posDefSqrt hP).inv

/-- Right-inverse identity $P^{1/2} P^{-1/2} = I_n$ for positive-definite `P`. -/
theorem posDefSqrt_mul_posDefInvSqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    posDefSqrt P * posDefInvSqrt P = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_posDefSqrt hP).isUnit)

/-- Left-inverse identity $P^{-1/2} P^{1/2} = I_n$ for positive-definite `P`. -/
theorem posDefInvSqrt_mul_posDefSqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    posDefInvSqrt P * posDefSqrt P = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_posDefSqrt hP).isUnit)

/-- Symmetry of `posDefInvSqrt P` for positive-definite `P`. -/
theorem isSymm_posDefInvSqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (posDefInvSqrt P).IsSymm :=
  (posDef_posDefInvSqrt hP).isHermitian.isSymm

/-- Square of the inverse square root: $P^{-1/2} P^{-1/2} = P^{-1}$ for positive-definite `P`. -/
theorem posDefInvSqrt_mul_self {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    posDefInvSqrt P * posDefInvSqrt P = P⁻¹ := by
  have hmul : P * (posDefInvSqrt P * posDefInvSqrt P) = 1 := by
    calc P * (posDefInvSqrt P * posDefInvSqrt P)
        = (posDefSqrt P * posDefSqrt P) * (posDefInvSqrt P * posDefInvSqrt P) := by
          rw [posDefSqrt_mul_self hP]
      _ = posDefSqrt P * (posDefSqrt P * posDefInvSqrt P) * posDefInvSqrt P := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [posDefSqrt_mul_posDefInvSqrt hP, Matrix.mul_one,
            posDefSqrt_mul_posDefInvSqrt hP]
  calc posDefInvSqrt P * posDefInvSqrt P
      = (P⁻¹ * P) * (posDefInvSqrt P * posDefInvSqrt P) := by
        symm
        rw [Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit),
          Matrix.one_mul]
    _ = P⁻¹ * (P * (posDefInvSqrt P * posDefInvSqrt P)) := by
        simp only [Matrix.mul_assoc]
    _ = P⁻¹ := by rw [hmul, Matrix.mul_one]

/-- Positive definiteness of the matrix inverse $P^{-1}$ when `P` is positive definite. -/
theorem posDef_inv {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    P⁻¹.PosDef :=
  hP.inv

/-- Strict positivity of every diagonal entry $(P^{-1})_{i,i}$ for positive-definite `P`. -/
theorem inv_diag_pos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (i : Fin n) :
    0 < P⁻¹ i i :=
  (posDef_inv hP).diag_pos

/-- **Quadratic-form square-root norm identity**: $x^\intercal P x = \|P^{1/2} x\|^2$ for
positive-definite `P`. -/
theorem quadForm_eq_norm_posDefSqrt_sq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm P x = ‖matVec (posDefSqrt P) x‖ ^ 2 := by
  calc quadForm P x
      = inner ℝ x (matVec (posDefSqrt P * posDefSqrt P) x) := by
        rw [quadForm_def, posDefSqrt_mul_self hP]
    _ = inner ℝ x (matVec (posDefSqrt P) (matVec (posDefSqrt P) x)) := by
        rw [matVec_mul]
    _ = inner ℝ (matVec (posDefSqrt P)ᵀ x) (matVec (posDefSqrt P) x) :=
        inner_matVec_right _ _ _
    _ = inner ℝ (matVec (posDefSqrt P) x) (matVec (posDefSqrt P) x) := by
        rw [(isSymm_posDefSqrt hP).eq]
    _ = ‖matVec (posDefSqrt P) x‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Square-root form $\sqrt{x^\intercal P x} = \|P^{1/2} x\|$ for positive-definite `P`. -/
theorem sqrt_quadForm_eq_norm_posDefSqrt {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    √(quadForm P x) = ‖matVec (posDefSqrt P) x‖ := by
  rw [quadForm_eq_norm_posDefSqrt_sq hP x, Real.sqrt_sq (norm_nonneg _)]

/-- **Ellipsoidal coordinate support bound**: for any positive-definite $P$, vector $x$, and
coordinate index $i$, $x_i^2 \le (P^{-1})_{i,i} (x^\intercal P x)$. -/
theorem coord_sq_le_inv_diag_mul_quadForm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (x.ofLp i) ^ 2 ≤ P⁻¹ i i * quadForm P x := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hxi : x.ofLp i = inner ℝ (matVec (posDefInvSqrt P) e) (matVec (posDefSqrt P) x) := by
    calc x.ofLp i
        = inner ℝ e x := by
          simpa [e] using (EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 x).symm
      _ = inner ℝ e (matVec (posDefInvSqrt P * posDefSqrt P) x) := by
          rw [posDefInvSqrt_mul_posDefSqrt hP, matVec_one]
      _ = inner ℝ e (matVec (posDefInvSqrt P) (matVec (posDefSqrt P) x)) := by
          rw [matVec_mul]
      _ = inner ℝ (matVec (posDefInvSqrt P)ᵀ e) (matVec (posDefSqrt P) x) :=
          inner_matVec_right _ _ _
      _ = inner ℝ (matVec (posDefInvSqrt P) e) (matVec (posDefSqrt P) x) := by
          rw [(isSymm_posDefInvSqrt hP).eq]
  have hcs : |x.ofLp i| ≤ ‖matVec (posDefInvSqrt P) e‖ * ‖matVec (posDefSqrt P) x‖ := by
    rw [hxi]
    exact abs_real_inner_le_norm _ _
  have he_sq : ‖matVec (posDefInvSqrt P) e‖ ^ 2 = P⁻¹ i i := by
    calc ‖matVec (posDefInvSqrt P) e‖ ^ 2
        = inner ℝ (matVec (posDefInvSqrt P) e) (matVec (posDefInvSqrt P) e) :=
          (real_inner_self_eq_norm_sq _).symm
      _ = inner ℝ e (matVec (posDefInvSqrt P)ᵀ (matVec (posDefInvSqrt P) e)) :=
          inner_matVec_left _ _ _
      _ = inner ℝ e (matVec (posDefInvSqrt P * posDefInvSqrt P) e) := by
          rw [(isSymm_posDefInvSqrt hP).eq, matVec_mul]
      _ = inner ℝ e (matVec P⁻¹ e) := by
          rw [posDefInvSqrt_mul_self hP]
      _ = (P⁻¹ *ᵥ e.ofLp) i := by
          simpa [e] using EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 (matVec P⁻¹ e)
      _ = P⁻¹ i i := by
          simp [e]
  calc (x.ofLp i) ^ 2
      = |x.ofLp i| ^ 2 := (sq_abs _).symm
    _ ≤ (‖matVec (posDefInvSqrt P) e‖ * ‖matVec (posDefSqrt P) x‖) ^ 2 :=
        sq_le_sq₀ (abs_nonneg _) (by positivity) |>.mpr hcs
    _ = ‖matVec (posDefInvSqrt P) e‖ ^ 2 * ‖matVec (posDefSqrt P) x‖ ^ 2 := mul_pow _ _ 2
    _ = P⁻¹ i i * quadForm P x := by
        rw [he_sq, quadForm_eq_norm_posDefSqrt_sq hP x]

/-- Sublevel-to-interval coordinate bound: if $x^\intercal P x \le r^2 / (P^{-1})_{i,i}$ with
$r \ge 0$ and $P$ positive definite, then $|x_i| \le r$. -/
theorem abs_coord_le_of_quadForm_le_div_inv_diag {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} {r : ℝ} (hr : 0 ≤ r)
    (hle : quadForm P x ≤ r ^ 2 / P⁻¹ i i) :
    |x.ofLp i| ≤ r := by
  have hdiag : 0 < P⁻¹ i i := inv_diag_pos hP i
  have hsq : |x.ofLp i| ^ 2 ≤ r ^ 2 := by
    rw [sq_abs]
    calc (x.ofLp i) ^ 2
        ≤ P⁻¹ i i * quadForm P x := coord_sq_le_inv_diag_mul_quadForm hP x i
      _ ≤ P⁻¹ i i * (r ^ 2 / P⁻¹ i i) := mul_le_mul_of_nonneg_left hle hdiag.le
      _ = r ^ 2 := mul_div_cancel₀ _ hdiag.ne'
  exact (sq_le_sq₀ (abs_nonneg _) hr).mp hsq

end SpectralAndSqrt

/-! ### Discrete-Time Algebraic Lyapunov Equation and Open-Unit-Disk Spectrum -/

section DiscreteLyapunov

/-- Spectral stability predicate asserting that all complex eigenvalues of the real $n \times n$
matrix `A` lie strictly inside the open unit disk $\{z \in \mathbb{C} : \|z\| < 1\}$. -/
def HasUnitDiskSpectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1

/-- Definitional unfolding of `HasUnitDiskSpectrum`. -/
theorem hasUnitDiskSpectrum_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasUnitDiskSpectrum A = (∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1) := by
  rfl

/-- Equivalence characterization of `HasUnitDiskSpectrum A`. -/
@[simp, grind =]
theorem hasUnitDiskSpectrum_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    HasUnitDiskSpectrum A ↔ ∀ μ ∈ spectrum ℂ (A.map Complex.ofRealHom), ‖μ‖ < 1 := by
  rfl

/-- `HasUnitDiskSpectrum A` is equivalent to discrete-time Schur stability `A.IsSchurStable`. -/
theorem hasUnitDiskSpectrum_iff_isSchurStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    HasUnitDiskSpectrum A ↔ A.IsSchurStable :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.symm

private lemma discreteLyapunov_eq_iff_steinLinearMap {n : ℕ}
    (A P Q : Matrix (Fin n) (Fin n) ℝ) :
    Aᵀ * P * A - P = -Q ↔ A.steinLinearMap P = Q := by
  rw [Matrix.steinLinearMap_apply, ← neg_sub P (Aᵀ * P * A), neg_inj]

/-- **Existence and uniqueness for the discrete-time algebraic Lyapunov equation**: if every
complex eigenvalue of `A` lies strictly inside the open unit disk and `Q` is positive definite,
then there exists a unique positive-definite matrix `P` solving $A^\intercal P A - P = -Q$. -/
theorem existsUnique_posDef_discreteLyapunov {n : ℕ} {A Q : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasUnitDiskSpectrum A) (hQ : Q.PosDef) :
    ∃! P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧ Aᵀ * P * A - P = -Q := by
  have hstein :=
    Matrix.isSchurStable_iff_forall_posDef_existsUnique_steinLinearMap.mp
      (hasUnitDiskSpectrum_iff_isSchurStable.mp hA) Q hQ
  refine existsUnique_congr (fun P ↦ ?_) |>.mp hstein
  rw [discreteLyapunov_eq_iff_steinLinearMap, and_comm]

/-- **Converse discrete-time Lyapunov stability criterion**: if `P` and $P - A^\intercal P A$ are
positive definite, then every complex eigenvalue of `A` lies strictly inside the open unit disk. -/
theorem hasUnitDiskSpectrum_of_posDef_discreteLyapunov {n : ℕ}
    {A P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) (hQ : (P - Aᵀ * P * A).PosDef) :
    HasUnitDiskSpectrum A := by
  rw [hasUnitDiskSpectrum_iff_isSchurStable, Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
  exact ⟨P, P - Aᵀ * P * A, hP, hQ, Matrix.steinLinearMap_apply A P⟩

/-- Linear discrete-time Lyapunov difference identity
$(A x)^\intercal P (A x) - x^\intercal P x = - x^\intercal Q x$ when
$A^\intercal P A - P = -Q$. -/
theorem quadForm_matVec_sub_of_discreteLyapunov {n : ℕ} {A P Q : Matrix (Fin n) (Fin n) ℝ}
    (hlyap : Aᵀ * P * A - P = -Q) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm P (matVec A x) - quadForm P x = -quadForm Q x := by
  have hAPA : Aᵀ * P * A = P - Q := eq_sub_of_add_eq (by
    calc Aᵀ * P * A + Q
        = (Aᵀ * P * A - P) + Q + P := by abel
      _ = -Q + Q + P := by rw [hlyap]
      _ = P := by abel)
  calc quadForm P (matVec A x) - quadForm P x
      = inner ℝ (matVec A x) (matVec P (matVec A x)) - inner ℝ x (matVec P x) := by rfl
    _ = inner ℝ x (matVec Aᵀ (matVec P (matVec A x))) - inner ℝ x (matVec P x) := by
        rw [inner_matVec_left]
    _ = inner ℝ x (matVec (Aᵀ * P * A) x) - inner ℝ x (matVec P x) := by
        rw [← matVec_mul, ← matVec_mul, Matrix.mul_assoc]
    _ = inner ℝ x (matVec (Aᵀ * P * A - P) x) := by
        rw [sub_matVec, inner_sub_right]
    _ = inner ℝ x (matVec (-Q) x) := by
        rw [hAPA, sub_sub_cancel_left]
    _ = -quadForm Q x := by
        rw [neg_matVec, inner_neg_right, quadForm_def]

/-- Perturbed discrete-time Lyapunov difference identity: for symmetric $P$ solving
$A^\intercal P A - P = -Q$,
$(A x + w)^\intercal P (A x + w) - x^\intercal P x =
  - x^\intercal Q x + 2 x^\intercal A^\intercal P w + w^\intercal P w$. -/
theorem quadForm_matVec_add_sub_of_discreteLyapunov {n : ℕ}
    {A P Q : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) (hlyap : Aᵀ * P * A - P = -Q)
    (x w : EuclideanSpace ℝ (Fin n)) :
    quadForm P (matVec A x + w) - quadForm P x =
      -quadForm Q x + 2 * inner ℝ x (matVec (Aᵀ * P) w) + quadForm P w := by
  rw [quadForm_add_of_isSymm hP (matVec A x) w]
  have hlin := quadForm_matVec_sub_of_discreteLyapunov hlyap x
  have hcross : inner ℝ (matVec P (matVec A x)) w = inner ℝ x (matVec (Aᵀ * P) w) := by
    calc inner ℝ (matVec P (matVec A x)) w
        = inner ℝ (matVec A x) (matVec Pᵀ w) := inner_matVec_left _ _ _
      _ = inner ℝ x (matVec Aᵀ (matVec P w)) := by rw [hP.eq, inner_matVec_left]
      _ = inner ℝ x (matVec (Aᵀ * P) w) := by rw [matVec_mul]
  rw [hcross]
  linarith

/-- Cubic remainder cross-term bound: if $P$ is positive definite and $|w_j| \le \frac{\|x\|^2}{2}
\eta_j$ for all $j$, then
$2 x^\intercal A^\intercal P w \le \sqrt{x^\intercal P x} \, \||P^{1/2}| \eta\| \,
\|P^{1/2} A P^{-1/2}\| \, \|x\|^2$. -/
theorem two_mul_inner_matVec_transpose_mul_le {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {x w η : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ j, |w.ofLp j| ≤ (‖x‖ ^ 2 / 2) * η.ofLp j) :
    2 * inner ℝ x (matVec (Aᵀ * P) w) ≤
      √(quadForm P x) * ‖matVec (matAbs (posDefSqrt P)) η‖ *
        l2OpNorm (posDefSqrt P * A * posDefInvSqrt P) * ‖x‖ ^ 2 := by
  let S := posDefSqrt P
  let Sinv := posDefInvSqrt P
  let M := S * A * Sinv
  have hS_symm : S.IsSymm := isSymm_posDefSqrt hP
  have hSinv_symm : Sinv.IsSymm := isSymm_posDefInvSqrt hP
  have hM_tr : Mᵀ = Sinv * Aᵀ * S := by
    dsimp only [M]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hS_symm.eq, hSinv_symm.eq, Matrix.mul_assoc]
  have hAP : Aᵀ * P = S * Mᵀ * S := by
    rw [hM_tr]
    calc Aᵀ * P
        = (S * Sinv) * Aᵀ * (S * S) := by
          rw [posDefSqrt_mul_posDefInvSqrt hP, Matrix.one_mul, posDefSqrt_mul_self hP]
      _ = S * (Sinv * Aᵀ * S) * S := by simp only [Matrix.mul_assoc]
  have h2w : ∀ j, |((2 : ℝ) • w).ofLp j| ≤ ‖x‖ ^ 2 * η.ofLp j := fun j ↦ by
    have hj := hw j
    have hsmul : ((2 : ℝ) • w).ofLp j = 2 * w.ofLp j := by simp
    rw [hsmul, abs_mul, abs_of_pos zero_lt_two]
    linarith
  have hSw : ‖matVec S ((2 : ℝ) • w)‖ ≤ ‖x‖ ^ 2 * ‖matVec (matAbs S) η‖ :=
    norm_matVec_le_of_abs_coord_le S (sq_nonneg ‖x‖) h2w
  have hid : 2 * inner ℝ x (matVec (Aᵀ * P) w) =
      inner ℝ (matVec S x) (matVec Mᵀ (matVec S ((2 : ℝ) • w))) := by
    rw [hAP, ← real_inner_smul_right, ← matVec_smul, matVec_mul, matVec_mul, inner_matVec_right,
      hS_symm.eq]
  calc 2 * inner ℝ x (matVec (Aᵀ * P) w)
      ≤ |2 * inner ℝ x (matVec (Aᵀ * P) w)| := le_abs_self _
    _ = |inner ℝ (matVec S x) (matVec Mᵀ (matVec S ((2 : ℝ) • w)))| := by rw [hid]
    _ ≤ l2OpNorm Mᵀ * ‖matVec S x‖ * ‖matVec S ((2 : ℝ) • w)‖ :=
        abs_inner_matVec_le Mᵀ (matVec S x) (matVec S ((2 : ℝ) • w))
    _ = l2OpNorm M * √(quadForm P x) * ‖matVec S ((2 : ℝ) • w)‖ := by
        rw [l2OpNorm_transpose, sqrt_quadForm_eq_norm_posDefSqrt hP x]
    _ ≤ l2OpNorm M * √(quadForm P x) * (‖x‖ ^ 2 * ‖matVec (matAbs S) η‖) := by
        have hnonneg : 0 ≤ l2OpNorm M * √(quadForm P x) :=
          mul_nonneg (l2OpNorm_nonneg M) (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_left hSw hnonneg
    _ = √(quadForm P x) * ‖matVec (matAbs S) η‖ * l2OpNorm M * ‖x‖ ^ 2 := by ring

/-- Quartic remainder quadratic bound: in positive dimension, if $P$ is positive definite and
$|w_j| \le \frac{\|x\|^2}{2} \eta_j$ for all $j$, then
$w^\intercal P w \le \|P\| \|\eta\|^2 \frac{\|x\|^2 (x^\intercal P x)}{4 \underline{\lambda}(P)}$.
-/
theorem quadForm_le_of_abs_coord_le_norm_sq_half {n : ℕ} [NeZero n]
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {x w η : EuclideanSpace ℝ (Fin n)}
    (hw : ∀ j, |w.ofLp j| ≤ (‖x‖ ^ 2 / 2) * η.ofLp j) :
    quadForm P w ≤
      l2OpNorm P * ‖η‖ ^ 2 *
        (‖x‖ ^ 2 * quadForm P x / (4 * minEigenvalue hP.isHermitian.isSymm)) := by
  have h1 := norm_matVec_le_of_abs_coord_le (1 : Matrix (Fin n) (Fin n) ℝ)
    (div_nonneg (sq_nonneg ‖x‖) zero_le_two) hw
  have hmatAbs1 : matAbs (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [matVec_one, hmatAbs1, matVec_one] at h1
  have hnorm_w_sq : ‖w‖ ^ 2 ≤ ‖η‖ ^ 2 * (‖x‖ ^ 2 * ‖x‖ ^ 2 / 4) := by
    have hsq := sq_le_sq₀ (norm_nonneg w) (by positivity) |>.mpr h1
    calc ‖w‖ ^ 2
        ≤ (‖x‖ ^ 2 / 2 * ‖η‖) ^ 2 := hsq
      _ = ‖η‖ ^ 2 * (‖x‖ ^ 2 * ‖x‖ ^ 2 / 4) := by ring
  have hlam : ‖x‖ ^ 2 ≤ quadForm P x / minEigenvalue hP.isHermitian.isSymm :=
    norm_sq_le_quadForm_div_minEigenvalue hP x
  have hl2 : 0 ≤ l2OpNorm P := l2OpNorm_nonneg P
  calc quadForm P w
      ≤ l2OpNorm P * ‖w‖ ^ 2 := quadForm_le_l2OpNorm_mul_norm_sq P w
    _ ≤ l2OpNorm P * (‖η‖ ^ 2 * (‖x‖ ^ 2 * ‖x‖ ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left hnorm_w_sq hl2
    _ ≤ l2OpNorm P *
          (‖η‖ ^ 2 * (‖x‖ ^ 2 * (quadForm P x / minEigenvalue hP.isHermitian.isSymm) / 4)) := by
        gcongr
    _ = l2OpNorm P * ‖η‖ ^ 2 *
          (‖x‖ ^ 2 * quadForm P x / (4 * minEigenvalue hP.isHermitian.isSymm)) := by
        ring

end DiscreteLyapunov

end Papers.arxiv_2409_10657
