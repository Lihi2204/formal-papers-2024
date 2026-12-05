module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, P.-A. Absil, Nina Miolane,
   "Bounds on the geodesic distances on the Stiefel manifold for a family of Riemannian
   metrics", arXiv:2408.07072, https://arxiv.org/abs/2408.07072, DOI:
   https://doi.org/10.1016/j.laa.2025.10.003. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Geometry.Riemannian.WeightedStiefelExp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal

/-!
# Matrix-Exponential and Frobenius Identities for Stiefel Geodesic Bounds

Concrete matrix constructions, closed-form matrix exponentials, and Frobenius norm/inner-product
identities for the Stiefel geodesic distance attainment families and appendix computations in
`arXiv:2408.07072v3`: rectangular identities and column concatenations (`rectId`, `appendCols`,
`horizontalConcat`), planar/block-diagonal/symplectic rotations (`rotBlock2`, `skewBlock2`,
`blockRotG`, `blockSkewA`, `symplecticRotK`, `symplecticSkewJ`), column-flip maps (`flipFirstCols`,
`flipColsSet`), explicit $3 \times 3$ and $4 \times 4$ Euclidean exponentials (`breveA`, `breveB`,
`breveM`), and shorter-curve algebra (`branchA`, `branchB`, `branchM`) for $\beta > 1$.

## Main declarations

* `Papers.«arxiv-2408.07072».rectId`, `Papers.«arxiv-2408.07072».appendCols`,
  `Papers.«arxiv-2408.07072».horizontalConcat`
* `Papers.«arxiv-2408.07072».rotBlock2`, `Papers.«arxiv-2408.07072».skewBlock2`,
  `Papers.«arxiv-2408.07072».blockRotG`, `Papers.«arxiv-2408.07072».blockSkewA`,
  `Papers.«arxiv-2408.07072».symplecticRotK`, `Papers.«arxiv-2408.07072».symplecticSkewJ`
* `Papers.«arxiv-2408.07072».flipFirstCols`, `Papers.«arxiv-2408.07072».flipColsSet`
* `Papers.«arxiv-2408.07072».breveA`, `Papers.«arxiv-2408.07072».breveB`,
  `Papers.«arxiv-2408.07072».breveM`
* `Papers.«arxiv-2408.07072».branchA`, `Papers.«arxiv-2408.07072».branchB`,
  `Papers.«arxiv-2408.07072».branchM`

## Source correspondence

* `Bounds_on_Stiefel_SM_PA_NM_V3.tex` (`arXiv:2408.07072v3`):
  Section 1 (`I_{n \times p}`), `\label{eq:G_theta}`, `\label{eq:Atheta}`,
  `\label{thm:lowerboundreached}`, `\label{thm:lowerboundreachedEuclideanetal}`,
  `\label{thm:upperboundonthelowerbound}`, `\label{eq:hole}`, `\label{eq:h_kdefinition}`,
  `\label{thm:reachlinearbound}`, `\label{thm:Euclidean_geodesics_dist}`,
  `\label{app:Euclideanexponential}` (`\label{eq:exp2}`, `\label{eq:exp3}`), `\label{app:branches}`.
-/

public section

namespace Papers.arxiv_2408_07072

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Internal Frobenius, trace, and ODE helpers -/

private lemma hasDerivAt_matrix_mul {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {f : ℝ → Matrix l m ℝ} {g : ℝ → Matrix m n ℝ} {f' : Matrix l m ℝ} {g' : Matrix m n ℝ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t := by
  cases nonempty_fintype l; cases nonempty_fintype n
  let B : Matrix l m ℝ →L[ℝ] Matrix m n ℝ →L[ℝ] Matrix l n ℝ :=
    (mulLinearMap ℝ (l := l) (m := m) (n := n) (A := ℝ)).mkContinuous₂ 1 fun X Y ↦ by
      rw [one_mul]; exact Matrix.frobenius_norm_mul X Y
  exact (B.hasDerivAt_of_bilinear (fun _ ↦ hf) (fun _ ↦ hg)).congr_deriv (add_comm _ _)

private lemma hasDerivAt_matrix_of_entries {m n : Type*} [Finite m] [Finite n]
    {F : ℝ → Matrix m n ℝ} {F' : Matrix m n ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s ↦ F s i j) (F' i j) t) :
    HasDerivAt F F' t := by
  cases nonempty_fintype m; cases nonempty_fintype n; classical
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (h i j).smul_const (Matrix.single i j (1 : ℝ))
  have hbasis (M : Matrix m n ℝ) : (∑ i : m, ∑ j : n, M i j • Matrix.single i j (1 : ℝ)) = M := by
    ext i₀ j₀
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_boole]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi])
      (fun habs ↦ (habs (Finset.mem_univ _)).elim),
      Finset.sum_eq_single j₀ (fun _ _ hj ↦ by simp [hj])
      (fun habs ↦ (habs (Finset.mem_univ _)).elim)]; simp
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ (hbasis (F s)).symm)
    |>.congr_deriv (hbasis F')

private lemma exp_smul_eq_of_hasDerivAt {m : Type*} [Fintype m] [DecidableEq m]
    (X : Matrix m m ℝ) (Y : ℝ → Matrix m m ℝ) (hY0 : Y 0 = 1)
    (hY' : ∀ t : ℝ, HasDerivAt Y (X * Y t) t) (t : ℝ) :
    NormedSpace.exp (t • X) = Y t := by
  have hconst : ∀ s : ℝ, HasDerivAt (fun r ↦ NormedSpace.exp (r • (-X)) * Y r) 0 s := fun s ↦
    (hasDerivAt_matrix_mul (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) s) (hY' s)).congr_deriv
      (by rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel])
  have heq : NormedSpace.exp (t • (-X)) * Y t = 1 := by
    simpa [hY0] using is_const_of_deriv_eq_zero
      (fun s ↦ (hconst s).differentiableAt) (fun s ↦ (hconst s).deriv) t 0
  calc NormedSpace.exp (t • X)
      = (NormedSpace.exp (t • X) * NormedSpace.exp (-(t • X))) * Y t := by
          rw [← smul_neg, Matrix.mul_assoc, heq, Matrix.mul_one]
    _ = Y t := by
          rw [← Matrix.exp_add_of_commute (t • X) (-(t • X)) (Commute.refl (t • X)).neg_right,
            add_neg_cancel, NormedSpace.exp_zero, Matrix.one_mul]

private lemma frobenius_inner_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa using Matrix.frobenius_inner_eq_trace_conjTranspose_mul (𝕜 := ℝ) A B

private lemma frobenius_norm_sq_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, frobenius_inner_eq_trace_transpose_mul]

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp [sq]

private lemma frobenius_norm_sq_mul_left_of_stiefel {m k n : Type*}
    [Fintype m] [Fintype k] [DecidableEq k] [Fintype n]
    {W : Matrix m k ℝ} (hW : Wᵀ * W = 1) (X : Matrix k n ℝ) : ‖W * X‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ Wᵀ W, hW, Matrix.mul_one]

private lemma frobenius_norm_sq_mul_right_of_orth {m k : Type*}
    [Fintype m] [Fintype k] [DecidableEq k]
    (X : Matrix m k ℝ) {Q : Matrix k k ℝ} (hQ : Q * Qᵀ = 1) : ‖X * Q‖ ^ 2 = ‖X‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace,
    Matrix.trace_mul_comm (X * Q)ᵀ (X * Q), Matrix.transpose_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc X Q Qᵀ, hQ, Matrix.mul_one, Matrix.trace_mul_comm]

private lemma frobenius_dist_sq_of_stiefel {m : Type*} [Fintype m] {p : ℕ}
    {A B : Matrix m (Fin p) ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) :
    ‖A - B‖ ^ 2 = 2 * (p : ℝ) - 2 * (Aᵀ * B).trace := by
  have hnormA : ‖A‖ ^ 2 = (p : ℝ) := by rw [frobenius_norm_sq_eq_trace, hA]; simp
  have hnormB : ‖B‖ ^ 2 = (p : ℝ) := by rw [frobenius_norm_sq_eq_trace, hB]; simp
  rw [norm_sub_sq_real, hnormA, hnormB, frobenius_inner_eq_trace_transpose_mul]; ring

private lemma trace_eq_zero_of_transpose_eq_neg {m : Type*} [Fintype m]
    {S : Matrix m m ℝ} (hS : Sᵀ = -S) : S.trace = 0 := by
  have h : S.trace = -S.trace := by conv_lhs => rw [← Matrix.trace_transpose, hS, Matrix.trace_neg]
  linarith

private lemma one_sub_cos_eq_two_sin_half_sq (θ : ℝ) :
    1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith [Real.sin_sq_add_cos_sq (θ / 2)]

private lemma mem_specialOrthogonalGroup_of_exp_skew {m : Type*} [Fintype m] [DecidableEq m]
    {A G : Matrix m m ℝ} (hA : Aᵀ = -A) (hG : NormedSpace.exp A = G) :
    G ∈ Matrix.specialOrthogonalGroup m ℝ :=
  hG ▸ Matrix.exp_mem_specialOrthogonalGroup_of_mem_so A
    ((LieAlgebra.Orthogonal.mem_so m ℝ A).mpr hA)

/-! ### 1. Rectangular identity and column-concatenation matrices -/

/-- The rectangular identity matrix $I_{n \times p} \in \mathbb{R}^{n \times p}$ with ones on the
main diagonal $(i : \mathbb{N}) = (j : \mathbb{N})$ and zeros elsewhere. -/
def rectId (n p : ℕ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

theorem rectId_def (n p : ℕ) :
    rectId n p = Matrix.of fun (i : Fin n) (j : Fin p) ↦
      if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl

@[simp] theorem rectId_apply (n p : ℕ) (i : Fin n) (j : Fin p) :
    rectId n p i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl

/-- The square rectangular identity $I_{n \times n}$ equals the identity matrix $1$. -/
theorem rectId_self (n : ℕ) : rectId n n = 1 := by ext i j; simp [Matrix.one_apply, Fin.ext_iff]

/-- Transposing $I_{n \times p}$ swaps dimensions: $(I_{n \times p})^\top = I_{p \times n}$. -/
theorem transpose_rectId (n p : ℕ) : (rectId n p)ᵀ = rectId p n := by ext i j; simp [eq_comm]

/-- Right multiplication by $I_{n \times p}$ extracts or zero-pads columns. -/
theorem mul_rectId_apply {ι : Type*} {n p : ℕ} (M : Matrix ι (Fin n) ℝ) (i : ι) (j : Fin p) :
    (M * rectId n p) i j = if h : (j : ℕ) < n then M i ⟨j, h⟩ else 0 := by
  rw [Matrix.mul_apply]; split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.1, hj⟩ (fun k _ hk ↦ by simp [show (k : ℕ) ≠ j by
      intro heq; exact hk (Fin.ext heq)]) (fun habs ↦ (habs (Finset.mem_univ _)).elim)]; simp
  · exact Finset.sum_eq_zero fun k _ ↦ by simp [show (k : ℕ) ≠ j by omega]

/-- Left multiplication by $I_{n \times p}$ extracts or zero-pads rows. -/
theorem rectId_mul_apply {ι : Type*} {n p : ℕ} (M : Matrix (Fin p) ι ℝ) (i : Fin n) (j : ι) :
    (rectId n p * M) i j = if h : (i : ℕ) < p then M ⟨i, h⟩ j else 0 := by
  have h := mul_rectId_apply Mᵀ j i
  rwa [← Matrix.transpose_apply (Mᵀ * rectId p n), Matrix.transpose_mul, ← transpose_rectId,
    Matrix.transpose_transpose, Matrix.transpose_transpose] at h

/-- For $p \le n$, the columns of $I_{n \times p}$ are orthonormal:
$(I_{n \times p})^\top I_{n \times p} = I_p$. -/
theorem transpose_rectId_mul_self {n p : ℕ} (h : p ≤ n) : (rectId n p)ᵀ * rectId n p = 1 := by
  ext i j; rw [mul_rectId_apply, transpose_rectId,
    dite_eq_left_of_eq_true (eq_true (lt_of_lt_of_le j.2 h))]; simp [Matrix.one_apply, Fin.ext_iff]

/-- Horizontal concatenation $[U \ V] \in \mathbb{R}^{n \times (p + q)}$ of matrices
$U \in \mathbb{R}^{n \times p}$ and $V \in \mathbb{R}^{n \times q}$. -/
def appendCols {n p q : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) (V : Matrix (Fin n) (Fin q) ℝ) :
    Matrix (Fin n) (Fin (p + q)) ℝ :=
  Matrix.of fun i j ↦ if h : (j : ℕ) < p then U i ⟨j, h⟩ else V i ⟨(j : ℕ) - p, by omega⟩

theorem appendCols_def {n p q : ℕ} (U : Matrix (Fin n) (Fin p) ℝ) (V : Matrix (Fin n) (Fin q) ℝ) :
    appendCols U V = Matrix.of fun (i : Fin n) (j : Fin (p + q)) ↦
      if h : (j : ℕ) < p then U i ⟨j, h⟩ else V i ⟨(j : ℕ) - p, by omega⟩ := by rfl

@[simp] theorem appendCols_apply {n p q : ℕ} (U : Matrix (Fin n) (Fin p) ℝ)
    (V : Matrix (Fin n) (Fin q) ℝ) (i : Fin n) (j : Fin (p + q)) : appendCols U V i j =
      if h : (j : ℕ) < p then U i ⟨j, h⟩ else V i ⟨(j : ℕ) - p, by omega⟩ := by rfl

/-- Selecting the first $p$ columns of $[U \ V]$ via $I_{(p+q) \times p}$ recovers $U$. -/
theorem appendCols_mul_rectId {n p q : ℕ} (U : Matrix (Fin n) (Fin p) ℝ)
    (V : Matrix (Fin n) (Fin q) ℝ) : appendCols U V * rectId (p + q) p = U := by
  ext i j; rw [mul_rectId_apply]; simp [show (j : ℕ) < p + q by omega, j.is_lt]

/-- Horizontal concatenation $[U \ V]$ of mutually orthogonal Stiefel matrices has orthonormal
columns. -/
theorem transpose_appendCols_mul_self {n p q : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} {V : Matrix (Fin n) (Fin q) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (hUV : Vᵀ * U = 0) :
    (appendCols U V)ᵀ * appendCols U V = 1 := by
  have hVU : Uᵀ * V = 0 := by rw [← Matrix.transpose_transpose (Uᵀ * V)]; simp [hUV]
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : (i : ℕ) < p <;> by_cases hj : (j : ℕ) < p
  · simpa [Matrix.mul_apply, Matrix.one_apply, hi, hj, Fin.ext_iff] using
      congr_fun (congr_fun hU ⟨i, hi⟩) ⟨j, hj⟩
  · simpa [Matrix.mul_apply, hi, hj, show i ≠ j from fun heq ↦ hj (heq ▸ hi)] using
      congr_fun (congr_fun hVU ⟨i, hi⟩) ⟨(j : ℕ) - p, by omega⟩
  · simpa [Matrix.mul_apply, hi, hj, show i ≠ j from fun heq ↦ hi (heq ▸ hj)] using
      congr_fun (congr_fun hUV ⟨(i : ℕ) - p, by omega⟩) ⟨j, hj⟩
  · have h := congr_fun (congr_fun hV ⟨(i : ℕ) - p, by omega⟩) ⟨(j : ℕ) - p, by omega⟩
    have heq : (⟨(i : ℕ) - p, by omega⟩ : Fin q) = ⟨(j : ℕ) - p, by omega⟩ ↔ i = j := by
      simp [Fin.ext_iff]; omega
    rw [Matrix.mul_apply, Matrix.one_apply, if_congr heq rfl rfl] at h
    simpa [hi, hj] using h

/-- Horizontal concatenation $[U \ \widehat{U}] \in \mathbb{R}^{n \times 2p}$ of two matrices
$U, \widehat{U} \in \mathbb{R}^{n \times p}$. -/
def horizontalConcat {n p : ℕ} (U Û : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin (2 * p)) ℝ :=
  Matrix.of fun i j ↦ if h : (j : ℕ) < p then U i ⟨j, h⟩ else Û i ⟨(j : ℕ) - p, by omega⟩

theorem horizontalConcat_def {n p : ℕ} (U Û : Matrix (Fin n) (Fin p) ℝ) :
    horizontalConcat U Û = Matrix.of fun (i : Fin n) (j : Fin (2 * p)) ↦
      if h : (j : ℕ) < p then U i ⟨j, h⟩ else Û i ⟨(j : ℕ) - p, by omega⟩ := by rfl

@[simp] theorem horizontalConcat_apply {n p : ℕ} (U Û : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) (j : Fin (2 * p)) : horizontalConcat U Û i j =
      if h : (j : ℕ) < p then U i ⟨j, h⟩ else Û i ⟨(j : ℕ) - p, by omega⟩ := by rfl

/-- Selecting the first $p$ columns of $[U \ \widehat{U}]$ via $I_{2p \times p}$ recovers $U$. -/
theorem horizontalConcat_mul_rectId {n p : ℕ} (U Û : Matrix (Fin n) (Fin p) ℝ) :
    horizontalConcat U Û * rectId (2 * p) p = U := by
  ext i j; rw [mul_rectId_apply]; simp [show (j : ℕ) < 2 * p by omega, j.is_lt]

/-- Horizontal concatenation $[U \ \widehat{U}]$ of mutually orthogonal Stiefel matrices has
orthonormal columns. -/
theorem transpose_horizontalConcat_mul_self {n p : ℕ}
    {U Û : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) (hÛ : Ûᵀ * Û = 1) (hÛU : Ûᵀ * U = 0) :
    (horizontalConcat U Û)ᵀ * horizontalConcat U Û = 1 := by
  let e : Fin (2 * p) ≃ Fin (p + p) := finCongr (two_mul p)
  have h := congr_arg (fun M ↦ M.submatrix e e) (transpose_appendCols_mul_self hU hÛ hÛU)
  ext i j; simpa [e, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.one_apply, appendCols_apply,
    horizontalConcat_apply] using congr_fun (congr_fun h i) j

/-! ### 2. Planar, block-diagonal, and symplectic rotation matrices -/

/-- Planar $2 \times 2$ rotation matrix
$B_\theta = \begin{bmatrix} \cos\theta & \sin\theta \\ -\sin\theta & \cos\theta \end{bmatrix}$. -/
noncomputable def rotBlock2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]]

theorem rotBlock2_def (θ : ℝ) :
    rotBlock2 θ = Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]] := by rfl

@[simp] theorem rotBlock2_apply_zero_zero (θ : ℝ) : rotBlock2 θ 0 0 = Real.cos θ := by rfl
@[simp] theorem rotBlock2_apply_zero_one (θ : ℝ) : rotBlock2 θ 0 1 = Real.sin θ := by rfl
@[simp] theorem rotBlock2_apply_one_zero (θ : ℝ) : rotBlock2 θ 1 0 = -Real.sin θ := by rfl
@[simp] theorem rotBlock2_apply_one_one (θ : ℝ) : rotBlock2 θ 1 1 = Real.cos θ := by rfl

/-- At $\theta = 0$, the planar rotation $B_0$ is the $2 \times 2$ identity matrix. -/
theorem rotBlock2_zero : rotBlock2 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- At $\theta = \pi$, the planar rotation $B_\pi$ is $-I_2$. -/
theorem rotBlock2_pi : rotBlock2 Real.pi = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Planar $2 \times 2$ skew-symmetric generator
$\Omega_\theta = \begin{bmatrix} 0 & \theta \\ -\theta & 0 \end{bmatrix}$. -/
def skewBlock2 (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, θ], ![-θ, 0]]

theorem skewBlock2_def (θ : ℝ) : skewBlock2 θ = Matrix.of ![![0, θ], ![-θ, 0]] := by rfl

@[simp] theorem skewBlock2_apply_zero_zero (θ : ℝ) : skewBlock2 θ 0 0 = 0 := by rfl
@[simp] theorem skewBlock2_apply_zero_one (θ : ℝ) : skewBlock2 θ 0 1 = θ := by rfl
@[simp] theorem skewBlock2_apply_one_zero (θ : ℝ) : skewBlock2 θ 1 0 = -θ := by rfl
@[simp] theorem skewBlock2_apply_one_one (θ : ℝ) : skewBlock2 θ 1 1 = 0 := by rfl

/-- The planar generator $\Omega_\theta$ is skew-symmetric. -/
theorem transpose_skewBlock2 (θ : ℝ) : (skewBlock2 θ)ᵀ = -skewBlock2 θ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Scalar multiplication scales the angle parameter of $\Omega_\theta$. -/
theorem smul_skewBlock2 (c θ : ℝ) : c • skewBlock2 θ = skewBlock2 (c * θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Squared Frobenius norm of the planar skew-symmetric generator $\Omega_\theta$. -/
theorem norm_sq_skewBlock2 (θ : ℝ) : ‖skewBlock2 θ‖ ^ 2 = 2 * θ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two]; simp [Fin.sum_univ_two]; ring

private lemma hasDerivAt_rotBlock2_entry (θ t : ℝ) (a b : Fin 2) :
    HasDerivAt (fun s ↦ rotBlock2 (s * θ) a b) ((skewBlock2 θ * rotBlock2 (t * θ)) a b) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s * θ) θ t := by simpa using (hasDerivAt_id t).mul_const θ
  fin_cases a <;> fin_cases b
  · exact hlin.cos.congr_deriv (by simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
  · exact hlin.sin.congr_deriv (by simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
  · exact hlin.sin.neg.congr_deriv (by simp [Matrix.mul_apply, Fin.sum_univ_two]; ring)
  · exact hlin.cos.congr_deriv (by simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm])

/-- Matrix exponential of the planar skew-symmetric block: $\exp(\Omega_\theta) = B_\theta$. -/
theorem exp_skewBlock2 (θ : ℝ) : NormedSpace.exp (skewBlock2 θ) = rotBlock2 θ := by
  simpa using exp_smul_eq_of_hasDerivAt (skewBlock2 θ) (fun s ↦ rotBlock2 (s * θ))
    (by simp [rotBlock2_zero])
    (fun t ↦ hasDerivAt_matrix_of_entries (hasDerivAt_rotBlock2_entry θ t)) 1

/-- Block-diagonal rotation matrix $G_p(\theta) \in \mathrm{SO}(p)$ placing $2 \times 2$ blocks
$B_\theta$ on consecutive index pairs $(2m, 2m+1)$ with $2m + 1 < p$, and $1$ on the final
diagonal entry when $p$ is odd. -/
noncomputable def blockRotG (p : ℕ) (θ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) / 2 = (j : ℕ) / 2 then
      if 2 * ((i : ℕ) / 2) + 1 < p then
        rotBlock2 θ ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else if i = j then 1 else 0
    else 0

theorem blockRotG_def (p : ℕ) (θ : ℝ) :
    blockRotG p θ = Matrix.of fun (i j : Fin p) ↦ if (i : ℕ) / 2 = (j : ℕ) / 2 then
      if 2 * ((i : ℕ) / 2) + 1 < p then
        rotBlock2 θ ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else if i = j then 1 else 0 else 0 := by rfl

@[simp] theorem blockRotG_apply (p : ℕ) (θ : ℝ) (i j : Fin p) :
    blockRotG p θ i j = if (i : ℕ) / 2 = (j : ℕ) / 2 then
      if 2 * ((i : ℕ) / 2) + 1 < p then
        rotBlock2 θ ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else if i = j then 1 else 0 else 0 := by rfl

/-- Block-diagonal skew-symmetric matrix $A_p(\theta) \in \mathrm{Skew}(p)$ placing $2 \times 2$
blocks $\Omega_\theta$ on consecutive index pairs $(2m, 2m+1)$ with $2m + 1 < p$, and $0$ on the
final diagonal entry when $p$ is odd. -/
def blockSkewA (p : ℕ) (θ : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) / 2 = (j : ℕ) / 2 ∧ 2 * ((i : ℕ) / 2) + 1 < p then
      skewBlock2 θ ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
    else 0

theorem blockSkewA_def (p : ℕ) (θ : ℝ) :
    blockSkewA p θ = Matrix.of fun (i j : Fin p) ↦
      if (i : ℕ) / 2 = (j : ℕ) / 2 ∧ 2 * ((i : ℕ) / 2) + 1 < p then
        skewBlock2 θ ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else 0 := by rfl

@[simp] theorem blockSkewA_apply (p : ℕ) (θ : ℝ) (i j : Fin p) :
    blockSkewA p θ i j = if (i : ℕ) / 2 = (j : ℕ) / 2 ∧ 2 * ((i : ℕ) / 2) + 1 < p then
      skewBlock2 θ ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
    else 0 := by rfl

/-- For all $p$ and $\theta$, $A_p(\theta)$ is skew-symmetric: $A_p(\theta)^\top = -A_p(\theta)$. -/
theorem transpose_blockSkewA (p : ℕ) (θ : ℝ) : (blockSkewA p θ)ᵀ = -blockSkewA p θ := by
  ext i j; rw [Matrix.transpose_apply, Matrix.neg_apply, blockSkewA_apply, blockSkewA_apply]
  by_cases hdiv : (i : ℕ) / 2 = (j : ℕ) / 2; swap; · simp [hdiv, Ne.symm hdiv]
  have hcond : ((j : ℕ) / 2 = (i : ℕ) / 2 ∧ 2 * ((j : ℕ) / 2) + 1 < p) ↔
      ((i : ℕ) / 2 = (j : ℕ) / 2 ∧ 2 * ((i : ℕ) / 2) + 1 < p) := by simp [hdiv]
  rw [if_congr hcond rfl rfl]; split_ifs; swap; · simp
  simpa using congr_fun (congr_fun (transpose_skewBlock2 θ)
    ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩) ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩

/-- Scalar multiplication scales the angle parameter of $A_p(\theta)$. -/
theorem smul_blockSkewA (c : ℝ) (p : ℕ) (θ : ℝ) : c • blockSkewA p θ = blockSkewA p (c * θ) := by
  ext i j; rw [Matrix.smul_apply, blockSkewA_apply, blockSkewA_apply, smul_eq_mul]
  split_ifs; · exact congr_fun (congr_fun (smul_skewBlock2 c θ) _) _
  · ring

/-- At $\theta = 0$, $G_p(0) = I_p$. -/
theorem blockRotG_zero (p : ℕ) : blockRotG p 0 = 1 := by
  ext i j; rw [blockRotG_apply, Matrix.one_apply]
  by_cases hij : i = j; · subst hij; simp [rotBlock2_zero]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hij)]
  by_cases hdiv : (i : ℕ) / 2 = (j : ℕ) / 2; swap; · simp [hdiv]
  have hmod : (⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) ≠
      ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩ := fun heq ↦
    hij (Fin.ext (by have hm := congr_arg Fin.val heq; dsimp at hm; omega))
  split_ifs <;> simp [rotBlock2_zero, hmod]

private lemma blockSkewA_mul_blockRotG_apply (p : ℕ) (θ s : ℝ) (i j : Fin p) :
    (blockSkewA p θ * blockRotG p s) i j =
      if (i : ℕ) / 2 = (j : ℕ) / 2 ∧ 2 * ((i : ℕ) / 2) + 1 < p then
        (skewBlock2 θ * rotBlock2 s)
          ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩
      else 0 := by
  rw [Matrix.mul_apply]; split_ifs with h
  · rcases h with ⟨hdiv, hlt⟩
    let m := (i : ℕ) / 2
    let k₀ : Fin p := ⟨2 * m, by omega⟩
    let k₁ : Fin p := ⟨2 * m + 1, by omega⟩
    have hsub : ∑ k : Fin p, blockSkewA p θ i k * blockRotG p s k j =
        ∑ k ∈ ({k₀, k₁} : Finset (Fin p)), blockSkewA p θ i k * blockRotG p s k j := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hkdiv : (i : ℕ) / 2 ≠ (k : ℕ) / 2 := fun heq ↦ by
        rcases Nat.mod_two_eq_zero_or_one (k : ℕ) with hm0 | hm1
        · exact hk.1 (Fin.ext (by dsimp [k₀, m]; omega))
        · exact hk.2 (Fin.ext (by dsimp [k₁, m]; omega))
      simp [blockSkewA_apply, hkdiv]
    rw [hsub, Finset.sum_pair (by simp [k₀, k₁, Fin.ext_iff]), Matrix.mul_apply, Fin.sum_univ_two]
    have hk0_mod : (⟨(k₀ : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 := by ext; dsimp [k₀]; omega
    have hk1_mod : (⟨(k₁ : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 := by ext; dsimp [k₁]; omega
    simp only [blockSkewA_apply, blockRotG_apply, show (k₀ : ℕ) / 2 = m by dsimp [k₀]; omega,
      show (k₁ : ℕ) / 2 = m by dsimp [k₁]; omega, ← hdiv, m, hlt, and_self, ↓reduceIte,
      hk0_mod, hk1_mod]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : (i : ℕ) / 2 = (k : ℕ) / 2 ∧ 2 * ((i : ℕ) / 2) + 1 < p
    · simp [blockRotG_apply,
        show (k : ℕ) / 2 ≠ (j : ℕ) / 2 from fun hkj ↦ h ⟨hik.1.trans hkj, hik.2⟩]
    · simp [blockSkewA_apply, hik]

/-- Matrix exponential of $A_p(\theta)$ equals $G_p(\theta)$ for all $p$ and $\theta$. -/
theorem exp_blockSkewA (p : ℕ) (θ : ℝ) :
    NormedSpace.exp (blockSkewA p θ) = blockRotG p θ := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ blockRotG p (s * θ))
      (blockSkewA p θ * blockRotG p (t * θ)) t := fun t ↦ by
    refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
    rw [blockSkewA_mul_blockRotG_apply]; split_ifs with h
    · exact (hasDerivAt_rotBlock2_entry θ t ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩
        ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by
          dsimp only; rw [blockRotG_apply, ite_eq_left_of_eq_true _ _ (eq_true h.1),
            ite_eq_left_of_eq_true _ _ (eq_true h.2)])
    · refine (hasDerivAt_const t (blockRotG p 0 i j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ ?_); dsimp only
      by_cases hdiv : (i : ℕ) / 2 = (j : ℕ) / 2
      · have hlt : ¬ (2 * ((i : ℕ) / 2) + 1 < p) := fun hlt ↦ h ⟨hdiv, hlt⟩
        simp only [blockRotG_apply, ite_eq_left_of_eq_true _ _ (eq_true hdiv),
          ite_eq_right_of_eq_false _ _ (eq_false hlt)]
      · simp [blockRotG_apply, hdiv]
  simpa using exp_smul_eq_of_hasDerivAt (blockSkewA p θ) (fun s ↦ blockRotG p (s * θ))
    (by simp [blockRotG_zero]) hderiv 1

/-- Orthogonality $G_p(\theta)^\top G_p(\theta) = I_p$ for all $p$ and $\theta$. -/
theorem transpose_blockRotG_mul_self (p : ℕ) (θ : ℝ) :
    (blockRotG p θ)ᵀ * blockRotG p θ = 1 := by
  simpa [exp_blockSkewA] using
    WeightedStiefel.transpose_exp_smul_mul_exp_smul_of_skew (transpose_blockSkewA p θ) 1

/-- Right orthogonality $G_p(\theta) G_p(\theta)^\top = I_p$ for all $p$ and $\theta$. -/
theorem blockRotG_mul_transpose_self (p : ℕ) (θ : ℝ) :
    blockRotG p θ * (blockRotG p θ)ᵀ = 1 := by
  simpa [exp_blockSkewA] using
    WeightedStiefel.exp_smul_mul_transpose_exp_smul_of_skew (transpose_blockSkewA p θ) 1

/-- Unit determinant $\det G_p(\theta) = 1$ for all $p$ and $\theta$. -/
theorem det_blockRotG (p : ℕ) (θ : ℝ) : (blockRotG p θ).det = 1 := by
  rw [← exp_blockSkewA]
  exact Matrix.det_exp_eq_one_of_transpose_eq_neg _ (transpose_blockSkewA p θ)

/-- Membership $G_p(\theta) \in \mathrm{SO}(p)$ for all $p$ and $\theta$. -/
theorem blockRotG_mem_specialOrthogonalGroup (p : ℕ) (θ : ℝ) :
    blockRotG p θ ∈ Matrix.specialOrthogonalGroup (Fin p) ℝ :=
  mem_specialOrthogonalGroup_of_exp_skew (transpose_blockSkewA p θ) (exp_blockSkewA p θ)

private def finPairEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2 * m) where
  toFun ab := ⟨2 * ab.1.1 + ab.2.1, by omega⟩
  invFun i := (⟨(i : ℕ) / 2, by omega⟩, ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩)
  left_inv ab := by rcases ab with ⟨a, b⟩; ext <;> dsimp <;> omega
  right_inv i := by ext; dsimp; omega

/-- When $p$ is even, $G_p(\pi) = -I_p$. -/
theorem blockRotG_pi_of_even {p : ℕ} (hp : Even p) : blockRotG p Real.pi = -1 := by
  rcases hp with ⟨m, hm⟩; obtain rfl : p = 2 * m := by omega
  ext i j; rw [blockRotG_apply, Matrix.neg_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp [show 2 * ((i : ℕ) / 2) + 1 < 2 * m by omega, rotBlock2_pi]
  · by_cases hdiv : (i : ℕ) / 2 = (j : ℕ) / 2
    · have hmod : (⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) ≠
          ⟨(j : ℕ) % 2, Nat.mod_lt _ two_pos⟩ := fun heq ↦
        hij (Fin.ext (by have hm := congr_arg Fin.val heq; dsimp at hm; omega))
      simp [hij, hdiv, show 2 * ((j : ℕ) / 2) + 1 < 2 * m by omega, rotBlock2_pi, hmod]
    · simp [hij, hdiv]

/-- When $p$ is even, $\|A_p(\theta)\|_{\mathrm{F}}^2 = p \theta^2$. -/
theorem norm_sq_blockSkewA_of_even {p : ℕ} (hp : Even p) (θ : ℝ) :
    ‖blockSkewA p θ‖ ^ 2 = (p : ℝ) * θ ^ 2 := by
  rcases hp with ⟨m, hm⟩; obtain rfl : p = 2 * m := by omega
  rw [frobenius_norm_sq_eq_sum_sq, ← (finPairEquiv m).sum_comp]
  simp_rw [← (finPairEquiv m).sum_comp]; rw [Fintype.sum_prod_type]
  have hterm : ∀ a : Fin m, ∀ b₁ : Fin 2,
      ∑ x : Fin m × Fin 2, (blockSkewA (2 * m) θ (finPairEquiv m (a, b₁)) (finPairEquiv m x)) ^ 2 =
        ∑ b₂ : Fin 2, (skewBlock2 θ b₁ b₂) ^ 2 := fun a b₁ ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
      have hm1 : (⟨(finPairEquiv m (a, b₁) : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = b₁ := by
        ext; dsimp [finPairEquiv]; omega
      have hm2 : (⟨(finPairEquiv m (a, b₂) : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = b₂ := by
        ext; dsimp [finPairEquiv]; omega
      simp [blockSkewA_apply,
        show (finPairEquiv m (a, b₁) : ℕ) / 2 = a.1 by dsimp [finPairEquiv]; omega,
        show (finPairEquiv m (a, b₂) : ℕ) / 2 = a.1 by dsimp [finPairEquiv]; omega,
        show 2 * a.1 + 1 < 2 * m by omega, hm1, hm2]
    · exact fun a' _ ha' ↦ Finset.sum_eq_zero fun b₂ _ ↦ by
        simp [blockSkewA_apply, show (finPairEquiv m (a, b₁) : ℕ) / 2 ≠
          (finPairEquiv m (a', b₂) : ℕ) / 2 from fun heq ↦
          ha' (Fin.ext (by dsimp [finPairEquiv] at heq; omega))]
    · exact fun habs ↦ (habs (Finset.mem_univ _)).elim
  simp_rw [hterm, Fin.sum_univ_two]; simp [Finset.sum_const]; ring

/-- When $p$ is even, $\mathrm{Tr}(G_p(\theta)) = p \cos\theta$. -/
theorem trace_blockRotG_of_even {p : ℕ} (hp : Even p) (θ : ℝ) :
    (blockRotG p θ).trace = (p : ℝ) * Real.cos θ := by
  rcases hp with ⟨m, hm⟩; obtain rfl : p = 2 * m := by omega
  rw [Matrix.trace, ← (finPairEquiv m).sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ a : Fin m,
      ∑ b : Fin 2, Matrix.diag (blockRotG (2 * m) θ) (finPairEquiv m (a, b)) =
        2 * Real.cos θ := fun a ↦ by
    rw [Fin.sum_univ_two]
    have hm0 : (⟨(finPairEquiv m (a, 0) : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 0 := by
      ext; dsimp [finPairEquiv]; omega
    have hm1 : (⟨(finPairEquiv m (a, 1) : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 := by
      ext; dsimp [finPairEquiv]; omega
    simp only [Matrix.diag_apply, blockRotG_apply, ↓reduceIte,
      show 2 * ((finPairEquiv m (a, 0) : ℕ) / 2) + 1 < 2 * m by dsimp [finPairEquiv]; omega,
      show 2 * ((finPairEquiv m (a, 1) : ℕ) / 2) + 1 < 2 * m by dsimp [finPairEquiv]; omega,
      hm0, hm1, rotBlock2_apply_zero_zero, rotBlock2_apply_one_one]; ring
  simp_rw [hterm]; simp [Finset.sum_const]; ring

/-- When $p$ is even, $\|G_p(\theta) - I_p\|_{\mathrm{F}}^2 = 4 p \sin^2(\theta / 2)$. -/
theorem norm_sq_blockRotG_sub_one_of_even {p : ℕ} (hp : Even p) (θ : ℝ) :
    ‖blockRotG p θ - 1‖ ^ 2 = 4 * (p : ℝ) * Real.sin (θ / 2) ^ 2 := by
  rw [frobenius_dist_sq_of_stiefel (transpose_blockRotG_mul_self p θ) (by simp), Matrix.mul_one,
    ← Matrix.trace_transpose, Matrix.transpose_transpose, trace_blockRotG_of_even hp θ]
  linear_combination 2 * (p : ℝ) * one_sub_cos_eq_two_sin_half_sq θ

/-- When $p$ is even, $U^\top U = I_p$, and $Q \in \mathrm{O}(p)$,
$\|U Q G_p(\theta) Q^\top - U\|_{\mathrm{F}}^2 = 4 p \sin^2(\theta / 2)$. -/
theorem norm_sq_mul_conj_blockRotG_sub_self_of_even {n p : ℕ} (hp : Even p)
    {U : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1)
    (Q : Matrix.orthogonalGroup (Fin p) ℝ) (θ : ℝ) :
    ‖U * (Q : Matrix (Fin p) (Fin p) ℝ) * blockRotG p θ *
        (Q : Matrix (Fin p) (Fin p) ℝ)ᵀ - U‖ ^ 2 =
      4 * (p : ℝ) * Real.sin (θ / 2) ^ 2 := by
  let Qm : Matrix (Fin p) (Fin p) ℝ := Q
  have hQ_right : Qm * Qmᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp Q.2
  have hQ_left : Qmᵀ * Qm = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp Q.2
  have hUQ : (U * Qm)ᵀ * (U * Qm) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, hQ_left]
  have hrew : U * Qm * blockRotG p θ * Qmᵀ - U = (U * Qm) * (blockRotG p θ - 1) * Qmᵀ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc, hQ_right]
  rw [hrew, frobenius_norm_sq_mul_right_of_orth _ (by simpa using hQ_left),
    frobenius_norm_sq_mul_left_of_stiefel hUQ, norm_sq_blockRotG_sub_one_of_even hp θ]

/-- When $p$ is odd (so $p + 1$ is even),
$\|I_{(p+1) \times p} - G_{p+1}(\theta) I_{(p+1) \times p}\|_{\mathrm{F}}^2 =
4 p \sin^2(\theta / 2)$. -/
theorem norm_sq_rectId_sub_blockRotG_mul_rectId_of_odd {p : ℕ} (hp : Odd p) (θ : ℝ) :
    ‖rectId (p + 1) p - blockRotG (p + 1) θ * rectId (p + 1) p‖ ^ 2 =
      4 * (p : ℝ) * Real.sin (θ / 2) ^ 2 := by
  have hev : Even (p + 1) := hp.add_odd odd_one
  have hA := transpose_rectId_mul_self (Nat.le_succ p)
  have hB : (blockRotG (p + 1) θ * rectId (p + 1) p)ᵀ *
      (blockRotG (p + 1) θ * rectId (p + 1) p) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (blockRotG (p + 1) θ)ᵀ,
      transpose_blockRotG_mul_self, Matrix.one_mul, hA]
  have htr_sub : ((rectId (p + 1) p)ᵀ * (blockRotG (p + 1) θ * rectId (p + 1) p)).trace =
      ∑ j : Fin p, blockRotG (p + 1) θ j.castSucc j.castSucc := by
    rw [Matrix.trace]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj1 : (j : ℕ) < p + 1 := Nat.lt_succ_of_lt j.is_lt
    rw [Matrix.diag_apply, transpose_rectId, rectId_mul_apply,
      dite_eq_left_of_eq_true (eq_true hj1), mul_rectId_apply,
      dite_eq_left_of_eq_true (eq_true hj1)]; rfl
  have htr_full := trace_blockRotG_of_even hev θ
  rw [Matrix.trace, Fin.sum_univ_castSucc] at htr_full; simp only [Matrix.diag_apply] at htr_full
  have hlast : blockRotG (p + 1) θ (Fin.last p) (Fin.last p) = Real.cos θ := by
    rcases hp with ⟨m, rfl⟩; rw [blockRotG_apply]
    have hmod : (⟨(Fin.last (2 * m + 1) : ℕ) % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = 1 := by
      ext; simp only [Fin.val_last, Fin.val_one]; omega
    simp only [↓reduceIte, show 2 * ((Fin.last (2 * m + 1) : ℕ) / 2) + 1 < 2 * m + 1 + 1 by
      simp only [Fin.val_last]; omega, hmod, rotBlock2_apply_one_one]
  rw [hlast] at htr_full; push_cast at htr_full
  rw [frobenius_dist_sq_of_stiefel hA hB, htr_sub,
    show ∑ j : Fin p, blockRotG (p + 1) θ j.castSucc j.castSucc = (p : ℝ) * Real.cos θ by linarith]
  linear_combination 2 * (p : ℝ) * one_sub_cos_eq_two_sin_half_sq θ

/-- Equivalence $\mathrm{Fin}\, p \oplus \mathrm{Fin}\, p \simeq \mathrm{Fin}(2p)$ used for
$2p \times 2p$ block matrices. -/
def finTwoMulEquiv (p : ℕ) : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
  finSumFinEquiv.trans (finCongr (two_mul p).symm)

theorem finTwoMulEquiv_def (p : ℕ) :
    finTwoMulEquiv p = finSumFinEquiv.trans (finCongr (two_mul p).symm) := by rfl

@[simp] theorem coe_finTwoMulEquiv_inl {p : ℕ} (j : Fin p) :
    ((finTwoMulEquiv p (Sum.inl j)) : ℕ) = j := by simp [finTwoMulEquiv]

@[simp] theorem coe_finTwoMulEquiv_inr {p : ℕ} (j : Fin p) :
    ((finTwoMulEquiv p (Sum.inr j)) : ℕ) = p + j := by simp [finTwoMulEquiv, Nat.add_comm]

/-- Block-symplectic rotation matrix
$K(\theta) = \begin{bmatrix} \cos\theta I_p & \sin\theta I_p \\
-\sin\theta I_p & \cos\theta I_p \end{bmatrix} \in \mathrm{SO}(2p)$. -/
noncomputable def symplecticRotK (p : ℕ) (θ : ℝ) : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ :=
  (Matrix.fromBlocks (Real.cos θ • (1 : Matrix (Fin p) (Fin p) ℝ)) (Real.sin θ • 1)
    (-Real.sin θ • 1) (Real.cos θ • 1)).submatrix (finTwoMulEquiv p).symm (finTwoMulEquiv p).symm

theorem symplecticRotK_def (p : ℕ) (θ : ℝ) :
    symplecticRotK p θ =
      (Matrix.fromBlocks (Real.cos θ • (1 : Matrix (Fin p) (Fin p) ℝ)) (Real.sin θ • 1)
        (-Real.sin θ • 1) (Real.cos θ • 1)).submatrix
        (finTwoMulEquiv p).symm (finTwoMulEquiv p).symm := by rfl

@[simp] theorem symplecticRotK_apply (p : ℕ) (θ : ℝ) (i j : Fin (2 * p)) :
    symplecticRotK p θ i j =
      Matrix.fromBlocks (Real.cos θ • (1 : Matrix (Fin p) (Fin p) ℝ)) (Real.sin θ • 1)
        (-Real.sin θ • 1) (Real.cos θ • 1)
        ((finTwoMulEquiv p).symm i) ((finTwoMulEquiv p).symm j) := by rfl

/-- Skew-symmetric generator
$J(\theta) = \begin{bmatrix} 0 & \theta I_p \\ -\theta I_p & 0 \end{bmatrix} \in
\mathrm{Skew}(2p)$ of $K(\theta)$. -/
def symplecticSkewJ (p : ℕ) (θ : ℝ) : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ :=
  (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) (θ • (1 : Matrix (Fin p) (Fin p) ℝ))
    (-θ • 1) 0).submatrix (finTwoMulEquiv p).symm (finTwoMulEquiv p).symm

theorem symplecticSkewJ_def (p : ℕ) (θ : ℝ) :
    symplecticSkewJ p θ =
      (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) (θ • (1 : Matrix (Fin p) (Fin p) ℝ))
        (-θ • 1) 0).submatrix (finTwoMulEquiv p).symm (finTwoMulEquiv p).symm := by rfl

@[simp] theorem symplecticSkewJ_apply (p : ℕ) (θ : ℝ) (i j : Fin (2 * p)) :
    symplecticSkewJ p θ i j =
      Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℝ) (θ • (1 : Matrix (Fin p) (Fin p) ℝ))
        (-θ • 1) 0 ((finTwoMulEquiv p).symm i) ((finTwoMulEquiv p).symm j) := by rfl

/-- The generator $J(\theta)$ is skew-symmetric: $J(\theta)^\top = -J(\theta)$. -/
theorem transpose_symplecticSkewJ (p : ℕ) (θ : ℝ) :
    (symplecticSkewJ p θ)ᵀ = -symplecticSkewJ p θ := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.neg_apply, symplecticSkewJ_apply, symplecticSkewJ_apply]
  rcases (finTwoMulEquiv p).symm i with a | a <;>
    rcases (finTwoMulEquiv p).symm j with b | b <;> simp [Matrix.one_apply, eq_comm]

private lemma symplecticRotK_eq_cos_smul_add_sin_smul (p : ℕ) (θ : ℝ) :
    symplecticRotK p θ =
      Real.cos θ • (1 : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) +
        Real.sin θ • symplecticSkewJ p 1 := by
  ext i j
  rw [symplecticRotK_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    symplecticSkewJ_apply, Matrix.one_apply,
    if_congr ((finTwoMulEquiv p).symm.injective.eq_iff).symm rfl rfl]
  rcases (finTwoMulEquiv p).symm i with a | a <;>
    rcases (finTwoMulEquiv p).symm j with b | b <;> simp [Matrix.one_apply]

private lemma symplecticSkewJ_mul_symplecticRotK (p : ℕ) (θ s : ℝ) :
    symplecticSkewJ p θ * symplecticRotK p s =
      (-(θ * Real.sin s)) • (1 : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) +
        (θ * Real.cos s) • symplecticSkewJ p 1 := by
  rw [symplecticSkewJ_def, symplecticRotK_def,
    Matrix.submatrix_mul_equiv _ _ _ (finTwoMulEquiv p).symm, Matrix.fromBlocks_multiply]
  ext i j
  rw [Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    symplecticSkewJ_apply, Matrix.one_apply,
    if_congr ((finTwoMulEquiv p).symm.injective.eq_iff).symm rfl rfl]
  rcases (finTwoMulEquiv p).symm i with a | a <;>
    rcases (finTwoMulEquiv p).symm j with b | b <;> by_cases hab : a = b <;>
    simp [hab, smul_smul] <;> ring

/-- Matrix exponential of $J(\theta)$ equals $K(\theta)$ for all $p$ and $\theta$. -/
theorem exp_symplecticSkewJ (p : ℕ) (θ : ℝ) :
    NormedSpace.exp (symplecticSkewJ p θ) = symplecticRotK p θ := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ symplecticRotK p (s * θ))
      (symplecticSkewJ p θ * symplecticRotK p (t * θ)) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ s * θ) θ t := by simpa using (hasDerivAt_id t).mul_const θ
    have hcos := hlin.cos.congr_deriv (show -Real.sin (t * θ) * θ = -(θ * Real.sin (t * θ)) by ring)
    have hsin := hlin.sin.congr_deriv (show Real.cos (t * θ) * θ = θ * Real.cos (t * θ) by ring)
    refine (((hcos.smul_const (1 : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)).fun_add
      (hsin.smul_const (symplecticSkewJ p 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ symplecticRotK_eq_cos_smul_add_sin_smul p (s * θ)))
      |>.congr_deriv (symplecticSkewJ_mul_symplecticRotK p θ (t * θ)).symm
  have h0 : symplecticRotK p (0 * θ) = 1 := by
    rw [zero_mul, symplecticRotK_eq_cos_smul_add_sin_smul]; simp
  simpa using exp_smul_eq_of_hasDerivAt (symplecticSkewJ p θ)
    (fun s ↦ symplecticRotK p (s * θ)) h0 hderiv 1

/-- Orthogonality $K(\theta)^\top K(\theta) = I_{2p}$ for all $p$ and $\theta$. -/
theorem transpose_symplecticRotK_mul_self (p : ℕ) (θ : ℝ) :
    (symplecticRotK p θ)ᵀ * symplecticRotK p θ = 1 := by
  simpa [exp_symplecticSkewJ] using
    WeightedStiefel.transpose_exp_smul_mul_exp_smul_of_skew (transpose_symplecticSkewJ p θ) 1

/-- Membership $K(\theta) \in \mathrm{SO}(2p)$ for all $p$ and $\theta$. -/
theorem symplecticRotK_mem_specialOrthogonalGroup (p : ℕ) (θ : ℝ) :
    symplecticRotK p θ ∈ Matrix.specialOrthogonalGroup (Fin (2 * p)) ℝ :=
  mem_specialOrthogonalGroup_of_exp_skew (transpose_symplecticSkewJ p θ) (exp_symplecticSkewJ p θ)

/-- Squared Frobenius chord identity for $2p \times 2p$ rotated horizontal geodesics:
for mutually orthogonal $U, \widehat{U} \in \mathrm{St}(n, p)$ and any $Q \in \mathrm{O}(2p)$,
$\|U - [U \ \widehat{U}] Q K(\theta) Q^\top I_{2p \times p}\|_{\mathrm{F}}^2 =
4 p \sin^2(\theta / 2)$. -/
theorem norm_sq_sub_horizontalConcat_conj_symplecticRotK {n p : ℕ}
    {U Û : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) (hÛ : Ûᵀ * Û = 1) (hÛU : Ûᵀ * U = 0)
    (Q : Matrix.orthogonalGroup (Fin (2 * p)) ℝ) (θ : ℝ) :
    ‖U - horizontalConcat U Û * (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ) *
        symplecticRotK p θ * (Q : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ)ᵀ *
        rectId (2 * p) p‖ ^ 2 =
      4 * (p : ℝ) * Real.sin (θ / 2) ^ 2 := by
  let W := horizontalConcat U Û
  let Qm : Matrix (Fin (2 * p)) (Fin (2 * p)) ℝ := Q
  let V : Matrix (Fin (2 * p)) (Fin p) ℝ := Qmᵀ * rectId (2 * p) p
  have hW : Wᵀ * W = 1 := transpose_horizontalConcat_mul_self hU hÛ hÛU
  have hQ_right : Qm * Qmᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (2 * p)) ℝ).mp Q.2
  have hQ_left : Qmᵀ * Qm = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (2 * p)) ℝ).mp Q.2
  have hId : (rectId (2 * p) p)ᵀ * rectId (2 * p) p = 1 := transpose_rectId_mul_self (by omega)
  have hV : Vᵀ * V = 1 := by
    calc Vᵀ * V = (rectId (2 * p) p)ᵀ * (Qm * Qmᵀ) * rectId (2 * p) p := by
          dsimp [V]; simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hQ_right, Matrix.mul_one, hId]
  have hKV : (symplecticRotK p θ * V)ᵀ * (symplecticRotK p θ * V) = 1 := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (symplecticRotK p θ)ᵀ,
      transpose_symplecticRotK_mul_self, Matrix.one_mul, hV]
  have hfactor : U - W * Qm * symplecticRotK p θ * Qmᵀ * rectId (2 * p) p =
      W * (Qm * (V - symplecticRotK p θ * V)) := by
    have hUW : U = W * (Qm * V) := by
      dsimp [W, V]
      rw [← Matrix.mul_assoc Qm Qmᵀ, hQ_right, Matrix.one_mul, horizontalConcat_mul_rectId]
    conv_lhs => rw [hUW]
    dsimp [V]; simp only [Matrix.mul_sub, Matrix.mul_assoc]
  have hVJV_skew : (Vᵀ * (symplecticSkewJ p 1 * V))ᵀ = -(Vᵀ * (symplecticSkewJ p 1 * V)) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      transpose_symplecticSkewJ]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  have htr : (Vᵀ * (symplecticRotK p θ * V)).trace = (p : ℝ) * Real.cos θ := by
    rw [symplecticRotK_eq_cos_smul_add_sin_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, hV, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, trace_eq_zero_of_transpose_eq_neg hVJV_skew]
    simp [mul_comm]
  rw [hfactor, frobenius_norm_sq_mul_left_of_stiefel hW,
    frobenius_norm_sq_mul_left_of_stiefel hQ_left, frobenius_dist_sq_of_stiefel hV hKV, htr]
  linear_combination 2 * (p : ℝ) * one_sub_cos_eq_two_sin_half_sq θ

/-! ### 3. Column-flip maps and spherical-cap midpoint bounds -/

/-- Subset column-flip map $h_S(U) = U \mathrm{diag}(s_1, \dots, s_p)$ negating columns
$j \in S$ and preserving columns $j \notin S$. -/
def flipColsSet (n p : ℕ) (S : Finset (Fin p)) (U : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin p) ℝ :=
  U * Matrix.diagonal fun j : Fin p ↦ if j ∈ S then (-1 : ℝ) else 1

theorem flipColsSet_def (n p : ℕ) (S : Finset (Fin p)) (U : Matrix (Fin n) (Fin p) ℝ) :
    flipColsSet n p S U =
      U * Matrix.diagonal fun j : Fin p ↦ if j ∈ S then (-1 : ℝ) else 1 := by rfl

@[simp] theorem flipColsSet_apply (n p : ℕ) (S : Finset (Fin p)) (U : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) (j : Fin p) :
    flipColsSet n p S U i j = if j ∈ S then -U i j else U i j := by
  rw [flipColsSet_def, Matrix.mul_diagonal]; split_ifs <;> ring

/-- Column-flip map $h_k(U) = U \mathrm{diag}(-I_k, I_{p-k})$ negating the first $k$ columns
$(j : \mathbb{N}) < k$ of $U$. -/
def flipFirstCols (n p k : ℕ) (U : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  U * Matrix.diagonal fun j : Fin p ↦ if (j : ℕ) < k then (-1 : ℝ) else 1

theorem flipFirstCols_def (n p k : ℕ) (U : Matrix (Fin n) (Fin p) ℝ) :
    flipFirstCols n p k U =
      U * Matrix.diagonal fun j : Fin p ↦ if (j : ℕ) < k then (-1 : ℝ) else 1 := by rfl

@[simp] theorem flipFirstCols_apply (n p k : ℕ) (U : Matrix (Fin n) (Fin p) ℝ)
    (i : Fin n) (j : Fin p) :
    flipFirstCols n p k U i j = if (j : ℕ) < k then -U i j else U i j := by
  rw [flipFirstCols_def, Matrix.mul_diagonal]; split_ifs <;> ring

/-- Expressing $h_k(U)$ as a special case of $h_S(U)$ for $S = \{j \mid j < k\}$. -/
theorem flipFirstCols_eq_flipColsSet (n p k : ℕ) (U : Matrix (Fin n) (Fin p) ℝ) :
    flipFirstCols n p k U =
      flipColsSet n p (Finset.univ.filter fun j : Fin p ↦ (j : ℕ) < k) U := by ext i j; simp

private lemma card_filter_lt_of_le {p k : ℕ} (hk : k ≤ p) :
    (Finset.univ.filter fun j : Fin p ↦ (j : ℕ) < k).card = k := by
  have hbij : (Finset.univ.filter fun j : Fin p ↦ (j : ℕ) < k) =
      Finset.univ.map ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Flipping any subset $S$ of columns preserves Stiefel orthonormality. -/
theorem transpose_flipColsSet_mul_self {n p : ℕ} (S : Finset (Fin p))
    {U : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) :
    (flipColsSet n p S U)ᵀ * flipColsSet n p S U = 1 := by
  have hassoc : (flipColsSet n p S U)ᵀ * flipColsSet n p S U =
      (Matrix.diagonal fun j : Fin p ↦ if j ∈ S then (-1 : ℝ) else 1) * (Uᵀ * U) *
        Matrix.diagonal fun j : Fin p ↦ if j ∈ S then (-1 : ℝ) else 1 := by
    simp only [flipColsSet_def, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [hassoc, hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  ext i j; rw [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> ring

/-- Frobenius chord distance $\|h_S(U) - U\|_{\mathrm{F}} = 2 \sqrt{|S|}$ for
$U \in \mathrm{St}(n, p)$. -/
theorem norm_flipColsSet_sub_self {n p : ℕ} (S : Finset (Fin p))
    {U : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) :
    ‖flipColsSet n p S U - U‖ = 2 * Real.sqrt (S.card : ℝ) := by
  have hdiff : flipColsSet n p S U - U =
      U * Matrix.diagonal (fun j : Fin p ↦ if j ∈ S then (-2 : ℝ) else 0) := by
    ext i j; rw [Matrix.sub_apply, flipColsSet_apply, Matrix.mul_diagonal]; split_ifs <;> ring
  have hsq : ‖flipColsSet n p S U - U‖ ^ 2 = (2 * Real.sqrt (S.card : ℝ)) ^ 2 := by
    rw [hdiff, frobenius_norm_sq_mul_left_of_stiefel hU, frobenius_norm_sq_eq_trace,
      Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    have hite : ∀ j : Fin p,
        (if j ∈ S then (-2 : ℝ) else 0) * (if j ∈ S then (-2 : ℝ) else 0) =
          if j ∈ S then (4 : ℝ) else 0 := fun j ↦ by split_ifs <;> ring
    simp_rw [hite]
    rw [show (∑ j : Fin p, if j ∈ S then (4 : ℝ) else 0) = 4 * (S.card : ℝ) by simp [mul_comm],
      mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma sum_col_self_of_stiefel {n p : ℕ} {U : Matrix (Fin n) (Fin p) ℝ}
    (hU : Uᵀ * U = 1) (j : Fin p) : ∑ i : Fin n, U i j * U i j = 1 := by
  simpa [Matrix.mul_apply] using congr_fun (congr_fun hU j) j

private lemma sum_col_mul_le_one_of_stiefel {n p : ℕ} {U X : Matrix (Fin n) (Fin p) ℝ}
    (hU : Uᵀ * U = 1) (hX : Xᵀ * X = 1) (j : Fin p) :
    ∑ i : Fin n, X i j * U i j ≤ 1 := by
  have h2 : 2 * ∑ i : Fin n, X i j * U i j ≤
      (∑ i : Fin n, X i j * X i j) + ∑ i : Fin n, U i j * U i j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (X i j - U i j)]
  linarith [sum_col_self_of_stiefel hU j, sum_col_self_of_stiefel hX j]

private lemma sum_ite_notMem_one {p : ℕ} (S : Finset (Fin p)) :
    (∑ j : Fin p, if j ∈ S then (0 : ℝ) else 1) = (p : ℝ) - (S.card : ℝ) := by
  have hrew : ∀ j : Fin p, (if j ∈ S then (0 : ℝ) else 1) =
      (1 : ℝ) - if j ∈ S then 1 else 0 := fun j ↦ by split_ifs <;> ring
  simp_rw [hrew, Finset.sum_sub_distrib]; simp

/-- Frobenius inner product of $U$ with the midpoint $C_S = \frac{1}{2}(U + h_S(U))$ equals
$p - |S|$. -/
theorem inner_self_midpoint_flipColsSet {n p : ℕ} (S : Finset (Fin p))
    {U : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) :
    ⟪U, (1 / 2 : ℝ) • (U + flipColsSet n p S U)⟫_ℝ = (p : ℝ) - (S.card : ℝ) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm, ← sum_ite_notMem_one S]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ S; · simp [hj]
  have hpt (i : Fin n) : U i j * ((1 / 2 : ℝ) • (U + flipColsSet n p S U)) i j = U i j * U i j := by
    simp only [Matrix.smul_apply, Matrix.add_apply, flipColsSet_apply,
      ite_eq_right_of_eq_false _ _ (eq_false hj), smul_eq_mul]; ring
  simp_rw [hpt, sum_col_self_of_stiefel hU j, ite_eq_right_of_eq_false _ _ (eq_false hj)]

/-- Every Stiefel matrix $X \in \mathrm{St}(n, p)$ satisfies
$\langle X, \frac{1}{2}(U + h_S(U)) \rangle_{\mathrm{F}} \le p - |S|$. -/
theorem inner_le_midpoint_flipColsSet {n p : ℕ} (S : Finset (Fin p))
    {U X : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) (hX : Xᵀ * X = 1) :
    ⟪X, (1 / 2 : ℝ) • (U + flipColsSet n p S U)⟫_ℝ ≤ (p : ℝ) - (S.card : ℝ) := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm, ← sum_ite_notMem_one S]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j ∈ S; · simp [hj]
  have hpt (i : Fin n) : X i j * ((1 / 2 : ℝ) • (U + flipColsSet n p S U)) i j = X i j * U i j := by
    simp only [Matrix.smul_apply, Matrix.add_apply, flipColsSet_apply,
      ite_eq_right_of_eq_false _ _ (eq_false hj), smul_eq_mul]; ring
  simp_rw [hpt, ite_eq_right_of_eq_false _ _ (eq_false hj)]
  exact sum_col_mul_le_one_of_stiefel hU hX j

/-- Open spherical-cap exclusion inequality
$\langle X, C_S \rangle_{\mathrm{F}} \le \langle U, C_S \rangle_{\mathrm{F}}$ for all
$X, U \in \mathrm{St}(n, p)$. -/
theorem inner_midpoint_flipColsSet_le_self {n p : ℕ} (S : Finset (Fin p))
    {U X : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) (hX : Xᵀ * X = 1) :
    ⟪X, (1 / 2 : ℝ) • (U + flipColsSet n p S U)⟫_ℝ ≤
      ⟪U, (1 / 2 : ℝ) • (U + flipColsSet n p S U)⟫_ℝ := by
  rw [inner_self_midpoint_flipColsSet S hU]; exact inner_le_midpoint_flipColsSet S hU hX

/-- For $U \in \mathrm{St}(n, p)$, the subset column-flip map $S \mapsto h_S(U)$ is injective. -/
theorem flipColsSet_injective {n p : ℕ} {U : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) :
    Function.Injective (fun S ↦ flipColsSet n p S U) := by
  intro S T hST; ext j; have h1 := sum_col_self_of_stiefel hU j
  have hcol : ∀ i, (if j ∈ S then -U i j else U i j) = if j ∈ T then -U i j else U i j :=
    fun i ↦ by simpa only [flipColsSet_apply] using congr_fun (congr_fun hST i) j
  by_cases hjS : j ∈ S <;> by_cases hjT : j ∈ T <;> simp only [hjS, hjT]
  · exfalso; simp only [hjS, hjT, ↓reduceIte] at hcol
    have h0 : ∀ i, U i j = 0 := fun i ↦ by linarith [hcol i]
    simp [h0] at h1
  · exfalso; simp only [hjS, hjT, ↓reduceIte] at hcol
    have h0 : ∀ i, U i j = 0 := fun i ↦ by linarith [hcol i]
    simp [h0] at h1

/-- For $U \in \mathrm{St}(n, p)$, the family $\{h_S(U) : S \subseteq \mathrm{Fin}\, p\}$ has
cardinality $2^p$ (Remark 6.9). -/
theorem card_image_flipColsSet {n p : ℕ} {U : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) :
    (Finset.univ.image (fun S : Finset (Fin p) ↦ flipColsSet n p S U)).card = 2 ^ p := by
  rw [Finset.card_image_of_injective _ (flipColsSet_injective hU)]; simp

/-- Flipping the first $k$ columns preserves Stiefel orthonormality. -/
theorem transpose_flipFirstCols_mul_self {n p k : ℕ}
    {U : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) :
    (flipFirstCols n p k U)ᵀ * flipFirstCols n p k U = 1 := by
  rw [flipFirstCols_eq_flipColsSet]; exact transpose_flipColsSet_mul_self _ hU

/-- For $k \le p$ and $U \in \mathrm{St}(n, p)$,
$\|h_k(U) - U\|_{\mathrm{F}} = 2 \sqrt{k}$. -/
theorem norm_flipFirstCols_sub_self {n p k : ℕ} (hk : k ≤ p)
    {U : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) :
    ‖flipFirstCols n p k U - U‖ = 2 * Real.sqrt (k : ℝ) := by
  rw [flipFirstCols_eq_flipColsSet, norm_flipColsSet_sub_self _ hU, card_filter_lt_of_le hk]

/-- For $k \le p$ and $U \in \mathrm{St}(n, p)$,
$\langle U, \frac{1}{2}(U + h_k(U)) \rangle_{\mathrm{F}} = p - k$. -/
theorem inner_self_midpoint_flipFirstCols {n p k : ℕ} (hk : k ≤ p)
    {U : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) :
    ⟪U, (1 / 2 : ℝ) • (U + flipFirstCols n p k U)⟫_ℝ = (p - k : ℝ) := by
  rw [flipFirstCols_eq_flipColsSet, inner_self_midpoint_flipColsSet _ hU, card_filter_lt_of_le hk]

/-- For $k \le p$ and $U, X \in \mathrm{St}(n, p)$,
$\langle X, \frac{1}{2}(U + h_k(U)) \rangle_{\mathrm{F}} \le p - k$. -/
theorem inner_le_midpoint_flipFirstCols {n p k : ℕ} (hk : k ≤ p)
    {U X : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) (hX : Xᵀ * X = 1) :
    ⟪X, (1 / 2 : ℝ) • (U + flipFirstCols n p k U)⟫_ℝ ≤ (p - k : ℝ) := by
  rw [flipFirstCols_eq_flipColsSet]
  have h := inner_le_midpoint_flipColsSet
    (Finset.univ.filter fun j : Fin p ↦ (j : ℕ) < k) hU hX
  rwa [card_filter_lt_of_le hk] at h

/-- Open spherical-cap exclusion inequality
$\langle X, \frac{1}{2}(U + h_k(U)) \rangle_{\mathrm{F}} \le
\langle U, \frac{1}{2}(U + h_k(U)) \rangle_{\mathrm{F}}$ for $k \le p$ and
$U, X \in \mathrm{St}(n, p)$. -/
theorem inner_midpoint_flipFirstCols_le_self {n p k : ℕ} (hk : k ≤ p)
    {U X : Matrix (Fin n) (Fin p) ℝ} (hU : Uᵀ * U = 1) (hX : Xᵀ * X = 1) :
    ⟪X, (1 / 2 : ℝ) • (U + flipFirstCols n p k U)⟫_ℝ ≤
      ⟪U, (1 / 2 : ℝ) • (U + flipFirstCols n p k U)⟫_ℝ := by
  rw [inner_self_midpoint_flipFirstCols hk hU]
  exact inner_le_midpoint_flipFirstCols hk hU hX

/-! ### 4. Explicit $3 \times 3$ and $4 \times 4$ Euclidean exponential identities -/

/-- Orthogonal projector $P = \frac{1}{3} \mathbf{1}_{3 \times 3}$ onto the diagonal line
$\mathrm{span}\{(1, 1, 1)^\top\} \subset \mathbb{R}^3$. -/
noncomputable def breveProjP : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 3 : ℝ) • Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1]]

theorem breveProjP_def :
    breveProjP = (1 / 3 : ℝ) • Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1]] := by rfl

@[simp] theorem breveProjP_apply (i j : Fin 3) : breveProjP i j = (1 / 3 : ℝ) := by
  rw [breveProjP_def]; fin_cases i <;> fin_cases j <;> simp

/-- Skew-symmetric $3 \times 3$ generator
$\breve{A} = \frac{\pi \sqrt{3}}{3}
\begin{bmatrix} 0 & 1 & -1 \\ -1 & 0 & 1 \\ 1 & -1 & 0 \end{bmatrix}$. -/
noncomputable def breveA : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.pi * Real.sqrt 3 / 3) • Matrix.of ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]]

theorem breveA_def :
    breveA =
      (Real.pi * Real.sqrt 3 / 3) • Matrix.of ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]] := by rfl

@[simp] theorem breveA_apply (i j : Fin 3) :
    breveA i j = (Real.pi * Real.sqrt 3 / 3) *
      Matrix.of ![![(0 : ℝ), 1, -1], ![-1, 0, 1], ![1, -1, 0]] i j := by rfl

/-- Horizontal $1 \times 3$ block $\breve{B} = \frac{\pi \sqrt{3}}{3} [1 \ 1 \ 1]$. -/
noncomputable def breveB : Matrix (Fin 1) (Fin 3) ℝ :=
  (Real.pi * Real.sqrt 3 / 3) • Matrix.of ![![1, 1, 1]]

theorem breveB_def : breveB = (Real.pi * Real.sqrt 3 / 3) • Matrix.of ![![1, 1, 1]] := by rfl

@[simp] theorem breveB_apply (i : Fin 1) (j : Fin 3) :
    breveB i j = Real.pi * Real.sqrt 3 / 3 := by
  rw [breveB_def]; fin_cases i; fin_cases j <;> simp

/-- Block $4 \times 4$ skew-symmetric generator
$\breve{M} = \begin{bmatrix} 2 \breve{A} & -\breve{B}^\top \\ \breve{B} & 0 \end{bmatrix}$. -/
noncomputable def breveM : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks ((2 : ℝ) • breveA) (-breveBᵀ) breveB 0

theorem breveM_def :
    breveM = Matrix.fromBlocks ((2 : ℝ) • breveA) (-breveBᵀ) breveB 0 := by rfl

@[simp] theorem breveM_apply_inl_inl (i j : Fin 3) :
    breveM (Sum.inl i) (Sum.inl j) = 2 * breveA i j := by simp [breveM_def]

@[simp] theorem breveM_apply_inl_inr (i : Fin 3) (j : Fin 1) :
    breveM (Sum.inl i) (Sum.inr j) = -breveB j i := by simp [breveM_def]

@[simp] theorem breveM_apply_inr_inl (i : Fin 1) (j : Fin 3) :
    breveM (Sum.inr i) (Sum.inl j) = breveB i j := by simp [breveM_def]

@[simp] theorem breveM_apply_inr_inr (i j : Fin 1) :
    breveM (Sum.inr i) (Sum.inr j) = 0 := by simp [breveM_def]

/-- Skew-symmetry $\breve{A}^\top = -\breve{A}$. -/
theorem transpose_breveA : breveAᵀ = -breveA := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Squared Frobenius norm $\|\breve{A}\|_{\mathrm{F}}^2 = 2 \pi^2$. -/
theorem norm_sq_breveA : ‖breveA‖ ^ 2 = 2 * Real.pi ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, breveA_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (2 * Real.pi ^ 2 / 3) * hsq3

/-- Squared Frobenius norm $\|\breve{B}\|_{\mathrm{F}}^2 = \pi^2$. -/
theorem norm_sq_breveB : ‖breveB‖ ^ 2 = Real.pi ^ 2 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_three]
  simp only [breveB_apply]; linear_combination (Real.pi ^ 2 / 3) * hsq3

/-- Skew-symmetry $\breve{M}^\top = -\breve{M}$. -/
theorem transpose_breveM : breveMᵀ = -breveM := by
  rw [breveM_def, Matrix.fromBlocks_transpose, Matrix.transpose_smul, transpose_breveA]
  ext (i | i) (j | j) <;> simp

private lemma breveProjP_mul_self : breveProjP * breveProjP = breveProjP := by
  ext i j; simp [Matrix.mul_apply]

private lemma breveA_mul_breveProjP : breveA * breveProjP = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma breveProjP_mul_breveA : breveProjP * breveA = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma breveA_mul_self : breveA * breveA = -(Real.pi ^ 2) • (1 - breveProjP) := by
  let K₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]]
  have hK : K₀ * K₀ = (-3 : ℝ) • (1 - breveProjP) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [K₀] <;> norm_num
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [breveA_def, show Matrix.of ![![(0 : ℝ), 1, -1], ![-1, 0, 1], ![1, -1, 0]] = K₀ from rfl,
    Matrix.smul_mul, Matrix.mul_smul, hK, smul_smul, smul_smul]
  congr 1; nlinarith [hsq3, Real.pi_pos]

private lemma breveB_mul_breveProjP : breveB * breveProjP = breveB := by
  ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply] <;> ring

private lemma breveB_mul_breveA : breveB * breveA = 0 := by
  ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma breveA_mul_transpose_breveB : breveA * breveBᵀ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma transpose_breveB_mul_breveB : breveBᵀ * breveB = Real.pi ^ 2 • breveProjP := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply, breveB_apply,
      breveProjP_apply, Matrix.smul_apply, smul_eq_mul] <;>
    nlinarith [hsq3, Real.pi_pos]

private lemma breveB_mul_transpose_breveB :
    breveB * breveBᵀ = Real.pi ^ 2 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext i j; fin_cases i; fin_cases j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply, breveB_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte]
  nlinarith [hsq3, Real.pi_pos]

/-- Closed-form matrix exponential $\exp(-t \breve{A})$ for all $t \in \mathbb{R}$. -/
theorem exp_neg_smul_breveA (t : ℝ) :
    NormedSpace.exp (-(t • breveA)) =
      breveProjP + Real.cos (Real.pi * t) • (1 - breveProjP) -
        (Real.sin (Real.pi * t) / Real.pi) • breveA := by
  let Y : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦
    breveProjP + Real.cos (Real.pi * s) • (1 - breveProjP) -
      (Real.sin (Real.pi * s) / Real.pi) • breveA
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hderiv : ∀ s : ℝ, HasDerivAt Y ((-breveA) * Y s) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi s := by
      simpa using (hasDerivAt_id s).const_mul Real.pi
    have hcos := hlin.cos.congr_deriv (show -Real.sin (Real.pi * s) * Real.pi =
      -Real.pi * Real.sin (Real.pi * s) by ring)
    have hsin := (hlin.sin.div_const Real.pi).congr_deriv
      (show Real.cos (Real.pi * s) * Real.pi / Real.pi = Real.cos (Real.pi * s) by field_simp)
    refine (((hasDerivAt_const s breveProjP).fun_add
      (hcos.smul_const (1 - breveProjP))).fun_sub (hsin.smul_const breveA)).congr_deriv ?_
    dsimp [Y]
    rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_add, breveA_mul_breveProjP, zero_add,
      Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, breveA_mul_breveProjP, sub_zero,
      Matrix.mul_smul, breveA_mul_self, smul_smul,
      show Real.sin (Real.pi * s) / Real.pi * -Real.pi ^ 2 = -Real.pi * Real.sin (Real.pi * s) by
        field_simp]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  rw [← smul_neg]; exact exp_smul_eq_of_hasDerivAt (-breveA) Y (by simp [Y]) hderiv t

/-- Explicit evaluation $\exp(-\breve{A}) = \frac{1}{3}
\begin{bmatrix} -1 & 2 & 2 \\ 2 & -1 & 2 \\ 2 & 2 & -1 \end{bmatrix}$. -/
theorem exp_neg_breveA :
    NormedSpace.exp (-breveA) =
      (1 / 3 : ℝ) • Matrix.of ![![-1, 2, 2], ![2, -1, 2], ![2, 2, -1]] := by
  have h := exp_neg_smul_breveA 1
  rw [one_smul, mul_one, Real.cos_pi, Real.sin_pi, zero_div, zero_smul, sub_zero] at h
  rw [h]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Closed-form matrix exponential $\exp(t \breve{M})$ for all $t \in \mathbb{R}$. -/
theorem exp_smul_breveM (t : ℝ) :
    NormedSpace.exp (t • breveM) =
      Matrix.fromBlocks
        (Real.cos (Real.pi * t) • breveProjP + Real.cos (2 * Real.pi * t) • (1 - breveProjP) +
          (Real.sin (2 * Real.pi * t) / Real.pi) • breveA)
        (-(Real.sin (Real.pi * t) / Real.pi) • breveBᵀ)
        ((Real.sin (Real.pi * t) / Real.pi) • breveB)
        (Real.cos (Real.pi * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  let M₁ : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ := Matrix.fromBlocks breveProjP 0 0 1
  let M₂ : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ := Matrix.fromBlocks (1 - breveProjP) 0 0 0
  let M₃ : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ := Matrix.fromBlocks breveA 0 0 0
  let M₄ : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ := Matrix.fromBlocks 0 (-breveBᵀ) breveB 0
  let Y : ℝ → Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℝ := fun s ↦
    Real.cos (Real.pi * s) • M₁ + Real.cos (2 * Real.pi * s) • M₂ +
      (Real.sin (2 * Real.pi * s) / Real.pi) • M₃ + (Real.sin (Real.pi * s) / Real.pi) • M₄
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hY_eq : ∀ s : ℝ, Y s = Matrix.fromBlocks
      (Real.cos (Real.pi * s) • breveProjP + Real.cos (2 * Real.pi * s) • (1 - breveProjP) +
        (Real.sin (2 * Real.pi * s) / Real.pi) • breveA)
      (-(Real.sin (Real.pi * s) / Real.pi) • breveBᵀ)
      ((Real.sin (Real.pi * s) / Real.pi) • breveB)
      (Real.cos (Real.pi * s) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := fun s ↦ by
    ext (i | i) (j | j) <;> simp [Y, M₁, M₂, M₃, M₄]
  have hderiv : ∀ s : ℝ, HasDerivAt Y (breveM * Y s) s := fun s ↦ by
    have hlin1 : HasDerivAt (fun r : ℝ ↦ Real.pi * r) Real.pi s := by
      simpa using (hasDerivAt_id s).const_mul Real.pi
    have hlin2 : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r) (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have hc1 := hlin1.cos.congr_deriv (show -Real.sin (Real.pi * s) * Real.pi =
      -Real.pi * Real.sin (Real.pi * s) by ring)
    have hc2 := hlin2.cos.congr_deriv (show -Real.sin (2 * Real.pi * s) * (2 * Real.pi) =
      -(2 * Real.pi) * Real.sin (2 * Real.pi * s) by ring)
    have hs2 := (hlin2.sin.div_const Real.pi).congr_deriv
      (show Real.cos (2 * Real.pi * s) * (2 * Real.pi) / Real.pi =
        2 * Real.cos (2 * Real.pi * s) by field_simp)
    have hs1 := (hlin1.sin.div_const Real.pi).congr_deriv
      (show Real.cos (Real.pi * s) * Real.pi / Real.pi = Real.cos (Real.pi * s) by field_simp)
    refine ((((hc1.smul_const M₁).fun_add (hc2.smul_const M₂)).fun_add
      (hs2.smul_const M₃)).fun_add (hs1.smul_const M₄)).congr_deriv ?_
    have hM1 : breveM * M₁ = M₄ := by
      simp only [breveM_def, M₁, M₄, Matrix.fromBlocks_multiply, Matrix.smul_mul,
        breveA_mul_breveProjP, smul_zero, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
        breveB_mul_breveProjP]
    have hM2 : breveM * M₂ = (2 : ℝ) • M₃ := by
      simp only [breveM_def, M₂, M₃, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
        Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, breveA_mul_breveProjP,
        breveB_mul_breveProjP, sub_zero, sub_self, Matrix.mul_zero, add_zero, smul_zero]
    have hM3 : breveM * M₃ = -(2 * Real.pi ^ 2) • M₂ := by
      simp only [breveM_def, M₃, M₂, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
        Matrix.smul_mul, breveA_mul_self, breveB_mul_breveA, Matrix.mul_zero, add_zero,
        smul_smul, smul_zero]; ext (i | i) (j | j) <;> simp
    have hM4 : breveM * M₄ = -(Real.pi ^ 2) • M₁ := by
      simp only [breveM_def, M₄, M₁, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
        Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul, breveA_mul_transpose_breveB, neg_zero,
        smul_zero, zero_add, add_zero, transpose_breveB_mul_breveB, breveB_mul_transpose_breveB,
        Matrix.zero_mul]; ext (i | i) (j | j) <;> simp
    dsimp [Y]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, hM1, hM2, hM3, hM4, smul_smul, smul_smul, smul_smul,
      show Real.sin (2 * Real.pi * s) / Real.pi * -(2 * Real.pi ^ 2) =
        -(2 * Real.pi) * Real.sin (2 * Real.pi * s) by field_simp,
      show Real.sin (Real.pi * s) / Real.pi * -Real.pi ^ 2 =
        -Real.pi * Real.sin (Real.pi * s) by field_simp]
    ext (i | i) (j | j) <;> simp [M₁, M₂, M₃, M₄]; ring
  have h0 : Y 0 = 1 := by rw [hY_eq 0]; ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [exp_smul_eq_of_hasDerivAt breveM Y h0 hderiv t, hY_eq t]

/-- Explicit evaluation $\exp(\breve{M}) = \frac{1}{3}
\begin{bmatrix} 1 & -2 & -2 & 0 \\ -2 & 1 & -2 & 0 \\ -2 & -2 & 1 & 0 \\ 0 & 0 & 0 & -3
\end{bmatrix}$. -/
theorem exp_breveM :
    NormedSpace.exp breveM =
      (1 / 3 : ℝ) • Matrix.fromBlocks
        (Matrix.of ![![1, -2, -2], ![-2, 1, -2], ![-2, -2, 1]]) 0 0 (Matrix.of ![![-3]]) := by
  have h := exp_smul_breveM 1
  rw [one_smul, mul_one, show (2 * Real.pi * 1 : ℝ) = 2 * Real.pi by ring,
    Real.cos_pi, Real.sin_pi, Real.cos_two_pi, Real.sin_two_pi] at h
  rw [h]; ext (i | i) (j | j)
  · fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · simp
  · simp
  · fin_cases i; fin_cases j; simp

/-- Reindexed $4 \times 4$ form of $\exp(\breve{M})$ on $\mathrm{Fin}\, 4$. -/
theorem exp_breveM_submatrix_fin4 :
    (NormedSpace.exp breveM).submatrix finSumFinEquiv.symm finSumFinEquiv.symm =
      (1 / 3 : ℝ) • Matrix.of
        ![![1, -2, -2, 0], ![-2, 1, -2, 0], ![-2, -2, 1, 0], ![0, 0, 0, -3]] := by
  rw [exp_breveM]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Fin.zero_eta, Fin.mk_one, (show (⟨2, by omega⟩ : Fin 4) = 2 from rfl),
      (show (⟨3, by omega⟩ : Fin 4) = 3 from rfl),
      (show (finSumFinEquiv.symm (0 : Fin 4) : Fin 3 ⊕ Fin 1) = Sum.inl 0 from rfl),
      (show (finSumFinEquiv.symm (1 : Fin 4) : Fin 3 ⊕ Fin 1) = Sum.inl 1 from rfl),
      (show (finSumFinEquiv.symm (2 : Fin 4) : Fin 3 ⊕ Fin 1) = Sum.inl 2 from rfl),
      (show (finSumFinEquiv.symm (3 : Fin 4) : Fin 3 ⊕ Fin 1) = Sum.inr 0 from rfl)]

/-- Endpoint product identity $\exp(\breve{M}) \begin{bmatrix} I_3 \\ 0 \end{bmatrix}
\exp(-\breve{A}) = -\begin{bmatrix} I_3 \\ 0 \end{bmatrix}$. -/
theorem exp_breveM_mul_fromRows_mul_exp_neg_breveA :
    NormedSpace.exp breveM *
        Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ) *
        NormedSpace.exp (-breveA) =
      -Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ) := by
  rw [exp_breveM, exp_neg_breveA, Matrix.smul_mul, Matrix.fromBlocks_mul_fromRows]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  ext (i | i) j
  · fin_cases i <;> fin_cases j <;> simp <;> norm_num
  · simp

/-- Euclidean Riemannian exponential endpoint identity for $[U \ u_\perp]$:
$[U \ u_\perp] \exp(\breve{M}) \begin{bmatrix} I_3 \\ 0 \end{bmatrix} \exp(-\breve{A}) = -U$. -/
theorem fromCols_mul_exp_breveM_mul_fromRows_mul_exp_neg_breveA {n : ℕ}
    (U : Matrix (Fin n) (Fin 3) ℝ) (u_perp : Matrix (Fin n) (Fin 1) ℝ) :
    Matrix.fromCols U u_perp * NormedSpace.exp breveM *
        Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ) *
        NormedSpace.exp (-breveA) = -U := by
  rw [Matrix.mul_assoc (Matrix.fromCols U u_perp), Matrix.mul_assoc (Matrix.fromCols U u_perp),
    exp_breveM_mul_fromRows_mul_exp_neg_breveA, Matrix.mul_neg, Matrix.fromCols_mul_fromRows,
    Matrix.mul_one, Matrix.mul_zero, add_zero]

private lemma topLeft_exp_smul_breveM_mul_exp_neg_smul_breveA (t : ℝ) :
    (Real.cos (Real.pi * t) • breveProjP + Real.cos (2 * Real.pi * t) • (1 - breveProjP) +
        (Real.sin (2 * Real.pi * t) / Real.pi) • breveA) *
      NormedSpace.exp (-(t • breveA)) =
      Real.cos (Real.pi * t) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (Real.sin (Real.pi * t) / Real.pi) • breveA := by
  rw [exp_neg_smul_breveA]
  have hcd : Real.cos (2 * Real.pi * t) * Real.cos (Real.pi * t) +
      Real.sin (2 * Real.pi * t) * Real.sin (Real.pi * t) = Real.cos (Real.pi * t) := by
    simpa [show 2 * Real.pi * t - Real.pi * t = Real.pi * t by ring] using
      (Real.cos_sub (2 * Real.pi * t) (Real.pi * t)).symm
  have hsd : Real.sin (2 * Real.pi * t) * Real.cos (Real.pi * t) -
      Real.cos (2 * Real.pi * t) * Real.sin (Real.pi * t) = Real.sin (Real.pi * t) := by
    simpa [show 2 * Real.pi * t - Real.pi * t = Real.pi * t by ring] using
      (Real.sin_sub (2 * Real.pi * t) (Real.pi * t)).symm
  have hpi2 : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul,
    breveProjP_mul_self, breveProjP_mul_breveA, breveA_mul_breveProjP, breveA_mul_self,
    smul_zero, add_zero, zero_add, sub_zero, sub_self]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - breveProjP i j) * hcd) +
    ((breveA i j / Real.pi) * hsd) +
    (((1 : Matrix (Fin 3) (Fin 3) ℝ) i j - breveProjP i j) *
      Real.sin (Real.pi * t) * Real.sin (2 * Real.pi * t) * (Real.pi * Real.pi⁻¹ + 1) * hpi2)

/-- Trace identity $\mathrm{Tr}\!\left(I_{3 \times 4} \exp(t \breve{M}) I_{4 \times 3}
\exp(-t \breve{A})\right) = 3 \cos(\pi t)$ for all $t \in \mathbb{R}$. -/
theorem trace_fromRows_transpose_mul_exp_smul_breveM (t : ℝ) :
    ((Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ))ᵀ *
        NormedSpace.exp (t • breveM) *
        Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ) *
        NormedSpace.exp (-(t • breveA))).trace =
      3 * Real.cos (Real.pi * t) := by
  have hproj : (Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ))ᵀ *
      NormedSpace.exp (t • breveM) *
      Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ) =
      Real.cos (Real.pi * t) • breveProjP + Real.cos (2 * Real.pi * t) • (1 - breveProjP) +
        (Real.sin (2 * Real.pi * t) / Real.pi) • breveA := by
    rw [exp_smul_breveM, Matrix.transpose_fromRows, Matrix.transpose_one, Matrix.transpose_zero,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]; simp
  rw [hproj, topLeft_exp_smul_breveM_mul_exp_neg_smul_breveA, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, trace_eq_zero_of_transpose_eq_neg transpose_breveA]
  simp [mul_comm]

/-- Squared Frobenius chord identity $\left\|I_{4 \times 3} - \exp(t \breve{M}) I_{4 \times 3}
\exp(-t \breve{A})\right\|_{\mathrm{F}}^2 = 6 (1 - \cos(\pi t))$ for all $t \in \mathbb{R}$. -/
theorem norm_sq_fromRows_sub_exp_smul_breveM (t : ℝ) :
    ‖Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ) -
        NormedSpace.exp (t • breveM) *
          Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ) *
          NormedSpace.exp (-(t • breveA))‖ ^ 2 =
      6 * (1 - Real.cos (Real.pi * t)) := by
  let I43 := Matrix.fromRows (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 1) (Fin 3) ℝ)
  let Φ := NormedSpace.exp (t • breveM) * I43 * NormedSpace.exp (-(t • breveA))
  have hI43 : I43ᵀ * I43 = 1 := by
    simp [I43, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
  have hEM := WeightedStiefel.transpose_exp_smul_mul_exp_smul_of_skew transpose_breveM t
  have hEA : (NormedSpace.exp (-(t • breveA)))ᵀ * NormedSpace.exp (-(t • breveA)) = 1 := by
    rw [← smul_neg]; exact WeightedStiefel.transpose_exp_smul_mul_exp_smul_of_skew
      (by rw [Matrix.transpose_neg, transpose_breveA]) t
  have hΦ : Φᵀ * Φ = 1 := by
    calc Φᵀ * Φ = (NormedSpace.exp (-(t • breveA)))ᵀ *
          (I43ᵀ * ((NormedSpace.exp (t • breveM))ᵀ * NormedSpace.exp (t • breveM)) * I43) *
          NormedSpace.exp (-(t • breveA)) := by
          dsimp [Φ]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hEM, Matrix.mul_one, hI43, Matrix.mul_one, hEA]
  change ‖I43 - Φ‖ ^ 2 = 6 * (1 - Real.cos (Real.pi * t))
  have htr : (I43ᵀ * Φ).trace = 3 * Real.cos (Real.pi * t) := by
    simpa only [I43, Φ, Matrix.mul_assoc] using trace_fromRows_transpose_mul_exp_smul_breveM t
  rw [frobenius_dist_sq_of_stiefel hI43 hΦ, htr]; norm_num; ring

/-! ### 5. Explicit $3 \times 3$ skew-symmetric exponential and shorter-curve algebra -/

/-- Skew-symmetric $2 \times 2$ block $A(\beta) = \Omega_{\pi / (1 - 2\beta)}$ for $\beta > 1$. -/
noncomputable def branchA (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  skewBlock2 (Real.pi / (1 - 2 * β))

theorem branchA_def (β : ℝ) : branchA β = skewBlock2 (Real.pi / (1 - 2 * β)) := by rfl

@[simp] theorem branchA_apply (β : ℝ) (i j : Fin 2) :
    branchA β i j = skewBlock2 (Real.pi / (1 - 2 * β)) i j := by rfl

/-- Horizontal $1 \times 2$ block
$B(\beta) = \begin{bmatrix} 2 \pi \sqrt{1 - \frac{\beta^2}{(1 - 2\beta)^2}} & 0 \end{bmatrix}$
for $\beta > 1$. -/
noncomputable def branchB (β : ℝ) : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![2 * Real.pi * Real.sqrt (1 - β ^ 2 / (1 - 2 * β) ^ 2), 0]]

theorem branchB_def (β : ℝ) :
    branchB β = Matrix.of ![![2 * Real.pi * Real.sqrt (1 - β ^ 2 / (1 - 2 * β) ^ 2), 0]] := by rfl

@[simp] theorem branchB_apply_zero_zero (β : ℝ) :
    branchB β 0 0 = 2 * Real.pi * Real.sqrt (1 - β ^ 2 / (1 - 2 * β) ^ 2) := by rfl

@[simp] theorem branchB_apply_zero_one (β : ℝ) : branchB β 0 1 = 0 := by rfl

/-- Block $3 \times 3$ skew-symmetric generator
$M(\beta) = \begin{bmatrix} 2\beta A(\beta) & -B(\beta)^\top \\ B(\beta) & 0 \end{bmatrix}$. -/
noncomputable def branchM (β : ℝ) : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks ((2 * β) • branchA β) (-(branchB β)ᵀ) (branchB β) 0

theorem branchM_def (β : ℝ) :
    branchM β = Matrix.fromBlocks ((2 * β) • branchA β) (-(branchB β)ᵀ) (branchB β) 0 := by rfl

@[simp] theorem branchM_apply_inl_inl (β : ℝ) (i j : Fin 2) :
    branchM β (Sum.inl i) (Sum.inl j) = 2 * β * branchA β i j := by simp [branchM_def]

@[simp] theorem branchM_apply_inl_inr (β : ℝ) (i : Fin 2) (j : Fin 1) :
    branchM β (Sum.inl i) (Sum.inr j) = -branchB β j i := by simp [branchM_def]

@[simp] theorem branchM_apply_inr_inl (β : ℝ) (i : Fin 1) (j : Fin 2) :
    branchM β (Sum.inr i) (Sum.inl j) = branchB β i j := by simp [branchM_def]

@[simp] theorem branchM_apply_inr_inr (β : ℝ) (i j : Fin 1) :
    branchM β (Sum.inr i) (Sum.inr j) = 0 := by simp [branchM_def]

/-- Skew-symmetry $A(\beta)^\top = -A(\beta)$. -/
theorem transpose_branchA (β : ℝ) : (branchA β)ᵀ = -branchA β := transpose_skewBlock2 _

/-- Skew-symmetry $M(\beta)^\top = -M(\beta)$. -/
theorem transpose_branchM (β : ℝ) : (branchM β)ᵀ = -branchM β := by
  rw [branchM_def, Matrix.fromBlocks_transpose, Matrix.transpose_smul, transpose_branchA]
  ext (i | i) (j | j) <;> simp

/-- For $\beta > 1$, the radicand $1 - \frac{\beta^2}{(1 - 2\beta)^2}$ in $B(\beta)$ is positive. -/
theorem branch_radicand_pos {β : ℝ} (hβ : 1 < β) : 0 < 1 - β ^ 2 / (1 - 2 * β) ^ 2 := by
  have hden : 0 < (1 - 2 * β) ^ 2 := sq_pos_of_ne_zero (by linarith)
  linarith [(div_lt_one hden).mpr (show β ^ 2 < (1 - 2 * β) ^ 2 by nlinarith)]

/-- Squared Frobenius norm $\|A(\beta)\|_{\mathrm{F}}^2 = \frac{2 \pi^2}{(1 - 2\beta)^2}$. -/
theorem norm_sq_branchA (β : ℝ) :
    ‖branchA β‖ ^ 2 = 2 * (Real.pi / (1 - 2 * β)) ^ 2 := norm_sq_skewBlock2 _

/-- For $\beta > 1$,
$\|B(\beta)\|_{\mathrm{F}}^2 = 4 \pi^2 \left(1 - \frac{\beta^2}{(1 - 2\beta)^2}\right)$. -/
theorem norm_sq_branchB {β : ℝ} (hβ : 1 < β) :
    ‖branchB β‖ ^ 2 = 4 * Real.pi ^ 2 * (1 - β ^ 2 / (1 - 2 * β) ^ 2) := by
  rw [frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [branchB_apply_zero_zero, branchB_apply_zero_one]
  rw [mul_pow, Real.sq_sqrt (branch_radicand_pos hβ).le]; ring

/-- For $\beta > 1$, $\|M(\beta)\|_{\mathrm{F}}^2 = 8 \pi^2$. -/
theorem norm_sq_branchM {β : ℝ} (hβ : 1 < β) : ‖branchM β‖ ^ 2 = 8 * Real.pi ^ 2 := by
  have hne : 1 - 2 * β ≠ 0 := by linarith
  have hrad := Real.sq_sqrt (branch_radicand_pos hβ).le
  rw [frobenius_norm_sq_eq_sum_sq, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, branchM_apply_inl_inl,
    branchM_apply_inl_inr, branchM_apply_inr_inl, branchM_apply_inr_inr, branchA_apply,
    skewBlock2_apply_zero_zero, skewBlock2_apply_zero_one, skewBlock2_apply_one_zero,
    skewBlock2_apply_one_one, branchB_apply_zero_zero, branchB_apply_zero_one]
  have key : (2 * β * (Real.pi / (1 - 2 * β))) ^ 2 +
      (2 * Real.pi * Real.sqrt (1 - β ^ 2 / (1 - 2 * β) ^ 2)) ^ 2 = 4 * Real.pi ^ 2 := by
    rw [mul_pow (2 * Real.pi), hrad]; field_simp; ring
  linarith

/-- Cayley–Hamilton identity $M(\beta)^3 = -(2\pi)^2 M(\beta)$ for $\beta > 1$. -/
theorem branchM_pow_three {β : ℝ} (hβ : 1 < β) :
    branchM β ^ 3 = -(2 * Real.pi) ^ 2 • branchM β := by
  set a : ℝ := Real.pi / (1 - 2 * β) with ha
  set r : ℝ := Real.sqrt (1 - β ^ 2 / (1 - 2 * β) ^ 2) with hr
  have hsum : (2 * β * a) ^ 2 + (2 * Real.pi * r) ^ 2 = (2 * Real.pi) ^ 2 := by
    have hne : 1 - 2 * β ≠ 0 := by linarith
    rw [ha, hr, mul_pow (2 * Real.pi), Real.sq_sqrt (branch_radicand_pos hβ).le]; field_simp; ring
  rw [pow_three]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_one, branchM_apply_inl_inl, branchM_apply_inl_inr, branchM_apply_inr_inl,
      branchM_apply_inr_inr, branchA_apply, skewBlock2_apply_zero_zero, skewBlock2_apply_zero_one,
      skewBlock2_apply_one_zero, skewBlock2_apply_one_one, branchB_apply_zero_zero,
      branchB_apply_zero_one, Matrix.smul_apply, smul_eq_mul, ← ha, ← hr] <;> try ring1
  · linear_combination -(2 * β * a) * hsum
  · linear_combination (2 * β * a) * hsum
  · linear_combination (2 * Real.pi * r) * hsum
  · linear_combination -(2 * Real.pi * r) * hsum

/-- Rodrigues formula for $\exp(t M(\beta))$ when $\beta > 1$. -/
theorem exp_smul_branchM {β : ℝ} (hβ : 1 < β) (t : ℝ) :
    NormedSpace.exp (t • branchM β) =
      1 + (Real.sin (2 * Real.pi * t) / (2 * Real.pi)) • branchM β +
        ((1 - Real.cos (2 * Real.pi * t)) / (2 * Real.pi) ^ 2) • (branchM β ^ 2) := by
  let ω : ℝ := 2 * Real.pi
  have hω : ω ≠ 0 := by positivity
  let Y : ℝ → Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ := fun s ↦
    1 + (Real.sin (ω * s) / ω) • branchM β + ((1 - Real.cos (ω * s)) / ω ^ 2) • (branchM β ^ 2)
  have hderiv : ∀ s : ℝ, HasDerivAt Y (branchM β * Y s) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ ω * r) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    have hs1 := (hlin.sin.div_const ω).congr_deriv
      (show Real.cos (ω * s) * ω / ω = Real.cos (ω * s) by field_simp)
    have hc1 := (((hasDerivAt_const s (1 : ℝ)).sub hlin.cos).div_const (ω ^ 2)).congr_deriv
      (show (0 - -Real.sin (ω * s) * ω) / ω ^ 2 = Real.sin (ω * s) / ω by field_simp; ring)
    refine (((hasDerivAt_const s (1 : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ)).fun_add
      (hs1.smul_const (branchM β))).fun_add (hc1.smul_const (branchM β ^ 2))).congr_deriv ?_
    dsimp [Y]
    have hM3 : branchM β * branchM β ^ 2 = -(ω ^ 2) • branchM β := by
      rw [← pow_succ', branchM_pow_three hβ]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
      ← sq (branchM β), hM3, smul_smul,
      show (1 - Real.cos (ω * s)) / ω ^ 2 * -ω ^ 2 = -(1 - Real.cos (ω * s)) by field_simp,
      zero_add]
    ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  exact exp_smul_eq_of_hasDerivAt (branchM β) Y (by simp [Y]) hderiv t

/-- For $\beta > 1$, $\exp(M(\beta)) = I_3$. -/
theorem exp_branchM {β : ℝ} (hβ : 1 < β) : NormedSpace.exp (branchM β) = 1 := by
  have h := exp_smul_branchM hβ 1
  rw [one_smul, show (2 * Real.pi * 1 : ℝ) = 2 * Real.pi by ring,
    Real.sin_two_pi, Real.cos_two_pi] at h
  simpa using h

/-- For $\beta > 1$, $\exp((1 - 2\beta) A(\beta)) = -I_2$. -/
theorem exp_one_sub_two_mul_smul_branchA {β : ℝ} (hβ : 1 < β) :
    NormedSpace.exp ((1 - 2 * β) • branchA β) = -1 := by
  have hne : 1 - 2 * β ≠ 0 := by linarith
  have hsmul : (1 - 2 * β) • branchA β = skewBlock2 Real.pi := by
    rw [branchA_def, smul_skewBlock2]; congr 1; field_simp
  rw [hsmul, exp_skewBlock2, rotBlock2_pi]

/-- Endpoint evaluation of the shorter curve $\gamma_2(1) = -U$ for $\beta > 1$. -/
theorem fromCols_mul_exp_branchM_endpoint {n : ℕ} {β : ℝ} (hβ : 1 < β)
    (U : Matrix (Fin n) (Fin 2) ℝ) (u_perp : Matrix (Fin n) (Fin 1) ℝ) :
    Matrix.fromCols U u_perp * NormedSpace.exp (branchM β) *
        Matrix.fromRows (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 1) (Fin 2) ℝ) *
        NormedSpace.exp ((1 - 2 * β) • branchA β) = -U := by
  rw [exp_branchM hβ, exp_one_sub_two_mul_smul_branchA hβ, Matrix.mul_one,
    Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero,
    Matrix.mul_neg, Matrix.mul_one]

/-- Strict squared $\beta$-norm comparison
$\beta \|A(\beta)\|_{\mathrm{F}}^2 + \|B(\beta)\|_{\mathrm{F}}^2 < 2 \beta \pi^2$
for $\beta > 1$. -/
theorem branch_weighted_norm_sq_lt {β : ℝ} (hβ : 1 < β) :
    β * ‖branchA β‖ ^ 2 + ‖branchB β‖ ^ 2 < 2 * β * Real.pi ^ 2 := by
  rw [norm_sq_branchA, norm_sq_branchB hβ]
  have hden : 0 < (1 - 2 * β) ^ 2 := sq_pos_of_ne_zero (by linarith)
  have hne : 1 - 2 * β ≠ 0 := by linarith
  suffices hdiff : 0 < (2 * β * Real.pi ^ 2 - (β * (2 * (Real.pi / (1 - 2 * β)) ^ 2) +
      4 * Real.pi ^ 2 * (1 - β ^ 2 / (1 - 2 * β) ^ 2))) * (1 - 2 * β) ^ 2 by nlinarith
  rw [show (2 * β * Real.pi ^ 2 - (β * (2 * (Real.pi / (1 - 2 * β)) ^ 2) +
      4 * Real.pi ^ 2 * (1 - β ^ 2 / (1 - 2 * β) ^ 2))) * (1 - 2 * β) ^ 2 =
      4 * Real.pi ^ 2 * (β - 1) ^ 2 * (2 * β - 1) by field_simp; ring]
  have hβ1 : 0 < (β - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have h2β : 0 < 2 * β - 1 := by linarith
  positivity

/-- Square-root $\beta$-length comparison
$\sqrt{\beta \|A(\beta)\|_{\mathrm{F}}^2 + \|B(\beta)\|_{\mathrm{F}}^2} < \pi \sqrt{2\beta}$ for
$\beta > 1$. -/
theorem sqrt_branch_weighted_norm_sq_lt {β : ℝ} (hβ : 1 < β) :
    Real.sqrt (β * ‖branchA β‖ ^ 2 + ‖branchB β‖ ^ 2) < Real.pi * Real.sqrt (2 * β) := by
  rw [show Real.pi * Real.sqrt (2 * β) = Real.sqrt (2 * β * Real.pi ^ 2) by
    rw [mul_comm (2 * β) (Real.pi ^ 2), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]]
  exact Real.sqrt_lt_sqrt (by positivity) (branch_weighted_norm_sq_lt hβ)

end Papers.arxiv_2408_07072
