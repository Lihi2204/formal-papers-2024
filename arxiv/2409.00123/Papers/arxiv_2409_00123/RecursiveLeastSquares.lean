module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Rezaeizadeh and Silvia Mastellone, "Fast and Efficient Estimation of Resonant Modes: A Case
Study of Mechanical Drivelines", arXiv:2409.00123 (v1), https://arxiv.org/abs/2409.00123v1. Original
paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2409_00123/README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Recursive Least Squares for Online Resonant Mode Estimation

This module formalizes the matrix Recursive Least Squares (RLS) estimation algorithm, covariance
optimality, and parallel multi-mode estimation architecture from Section I of `arXiv:2409.00123v1`.
Finite-step exact recovery and $O(1/N)$ information-filter convergence live in
`Papers.arxiv_2409_00123.RlsConvergence` (`RlsConvergence.lean`).

For a frequency-domain linear measurement model $z(\omega_n) = H(\omega_n) x$, the RLS algorithm
recursively updates the parameter estimate $\hat{x}_n$ and estimate covariance matrix $P_n$ across
discrete Fourier transform (DFT) frequency samples $\omega_n$ in a neighborhood of a resonant
frequency:
$$\hat{x}_{n+1} = \hat{x}_n + K \bigl(z(\omega_n) - H(\omega_n)\hat{x}_n\bigr),$$
$$K = P H^T (H P H^T + R)^{-1},$$
$$P_{n+1} = (I - K H) P (I - K H)^T + K R K^T.$$

We establish the algebraic, optimality, and decoupling properties of the RLS recursion:
1. Exact error propagation $\hat{x}_{n+1} - x = (I - K H)(\hat{x}_n - x)$ and exact fixed-point
   invariance of the true parameter vector $x$ under noiseless observations $z = H x$.
2. Symmetry and `Matrix.PosSemidef` / `Matrix.PosDef` preservation of the innovation covariance
   $S = H P H^T + R$ and the Joseph-form covariance update $P_{n+1}$.
3. Equivalent simplified forms $P_{n+1} = (I - K H) P = P - K H P$ when $K$ satisfies the optimal
   gain relation $K (H P H^T + R) = P H^T$.
4. Completion-of-squares decomposition
   $$P(L) = P(K) + (L - K)(H P H^T + R)(L - K)^T$$
   for any candidate gain matrix $L$, proving that the optimal RLS gain $K$ minimizes the updated
   covariance matrix in the positive-semidefinite quadratic-form order and minimizes
   $\mathrm{tr}(P)$.
5. Finite-step exact recovery and $O(1/N)$ information-filter convergence under repeated sweeps
   are proved in `Papers.arxiv_2409_00123.RlsConvergence`.
6. Unit-consistent relative frequency windows (`FrequencyWindow`, `FrequencyWindow.ofRelativeBand`)
   and decoupled parallel multi-instance estimation (`ParallelRlsBank`,
   `parallelRlsStep_decoupled_of_disjoint`).

## Main declarations

- `Papers.arxiv_2409_00123.rlsInnovation`: measurement innovation vector $z - H \hat{x}$.
- `Papers.arxiv_2409_00123.rlsEstimateUpdate`: RLS parameter estimate update
  $\hat{x} + K(z - H\hat{x})$ (Equation (6)).
- `Papers.arxiv_2409_00123.rlsEstimateUpdate_sub_true`: estimation error transition identity
  $(\hat{x}_{n+1} - x) = (I - K H)(\hat{x}_n - x)$.
- `Papers.arxiv_2409_00123.rlsInnovationCov`: innovation covariance matrix $S = H P H^T + R$.
- `Papers.arxiv_2409_00123.rlsGainMatrix`: optimal RLS gain matrix $K = P H^T (H P H^T + R)^{-1}$
  (Equation (7)).
- `Papers.arxiv_2409_00123.IsOptimalRlsGain`: linear optimality condition
  $K (H P H^T + R) = P H^T$.
- `Papers.arxiv_2409_00123.rlsCovarianceUpdate`: Joseph-form covariance update
  $(I - K H) P (I - K H)^T + K R K^T$ (Equation (8)).
- `Papers.arxiv_2409_00123.rlsCovarianceUpdate_posSemidef`: positive-semidefiniteness
  preservation of the Joseph-form covariance update.
- `Papers.arxiv_2409_00123.rlsCovarianceUpdate_eq_sub_of_isOptimalRlsGain`: reduction of the
  Joseph-form update to $(I - K H) P$ under optimal gain.
- `Papers.arxiv_2409_00123.rlsCovarianceUpdate_sub_optimal`: completion-of-squares identity
  comparing any candidate gain matrix $L$ against an optimal gain matrix $K$.
- `Papers.arxiv_2409_00123.dotProduct_mulVec_rlsCovarianceUpdate_optimal_le`: minimum-variance
  quadratic-form optimality of the RLS gain matrix.
- `Papers.arxiv_2409_00123.trace_rlsCovarianceUpdate_optimal_le`: minimum-trace optimality of
  the RLS gain matrix.
- `Papers.arxiv_2409_00123.RlsState`, `Papers.arxiv_2409_00123.rlsStep`,
  `Papers.arxiv_2409_00123.rlsRun`: RLS state, single-step update, and multi-step frequency sweep.
- `Papers.arxiv_2409_00123.FrequencyWindow`, `Papers.arxiv_2409_00123.ParallelRlsBank`,
  `Papers.arxiv_2409_00123.parallelRlsStep_decoupled_of_disjoint`: unit-consistent windows and
  decoupled parallel multi-mode RLS instances (Figure 1).

## Source correspondence

- Section I, Equation (6) (unlabelled in `main.tex`, line 117): `rlsInnovation`,
  `rlsEstimateUpdate`, `rlsEstimateUpdate_sub_true`, `rlsEstimateUpdate_true`,
  `rlsEstimateUpdate_eq_mulVec_add`.
- Section I, Equation (7) (unlabelled in `main.tex`, line 121): `rlsInnovationCov`,
  `rlsInnovationCov_posSemidef`, `rlsInnovationCov_posDef_of_posDef`, `rlsGainMatrix`,
  `IsOptimalRlsGain`, `isOptimalRlsGain_rlsGainMatrix`, `eq_rlsGainMatrix_of_isOptimalRlsGain`.
- Section I, Equation (8) (unlabelled in `main.tex`, line 125): `rlsCovarianceUpdate`,
  `rlsCovarianceUpdate_expand`, `rlsCovarianceUpdate_isSymm`, `rlsCovarianceUpdate_posSemidef`,
  `rlsCovarianceUpdate_eq_sub_of_isOptimalRlsGain`, `rlsCovarianceUpdate_sub_optimal`,
  `dotProduct_mulVec_rlsCovarianceUpdate_optimal_le`, `trace_rlsCovarianceUpdate_optimal_le`.
- Section I, Figure 1 (`\label{fig:instances}`, `main.tex` lines 115, 129–137): `RlsState`,
  `rlsStep`, `rlsRun`, `FrequencyWindow`, `FrequencyWindow.ofRelativeBand`, `ParallelRlsBank`,
  `parallelRlsStep_other_of_disjoint`, `parallelRlsStep_decoupled_of_disjoint` (finite-step
  recovery and $O(1/N)$ convergence live in `Papers.arxiv_2409_00123.RlsConvergence`).
-/

public section

namespace Papers.arxiv_2409_00123

open Matrix

/-! ### Quadratic-Form Congruence and Trace Dominance -/

section MatrixForms

variable {n m : Type*} [Fintype n]

/-- Congruence identity for the real quadratic form:
$v^T (L M L^T) v = (L^T v)^T M (L^T v)$. -/
private theorem dotProduct_mulVec_mul_transpose [Fintype m]
    (M : Matrix m m ℝ) (L : Matrix n m ℝ) (v : n → ℝ) :
    v ⬝ᵥ ((L * M * Lᵀ) *ᵥ v) = (Lᵀ *ᵥ v) ⬝ᵥ (M *ᵥ (Lᵀ *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]

/-- Pointwise dominance of quadratic forms $v^T A v \le v^T B v$ for all $v \in \mathbb{R}^n$
implies trace dominance $\mathrm{tr}(A) \le \mathrm{tr}(B)$. -/
theorem trace_le_trace_of_dotProduct_mulVec_le {A B : Matrix n n ℝ}
    (h : ∀ v : n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) :
    A.trace ≤ B.trace := by
  classical
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_le_sum (fun i _ ↦ ?_)
  simpa using h (Pi.single i (1 : ℝ))

end MatrixForms

/-! ### Equation (6): RLS Parameter Estimate Update -/

section EstimateUpdate

variable {n m : Type*} [Fintype n]

/-- The measurement residual (innovation) vector $z(\omega_n) - H(\omega_n)\hat{x}_n$ appearing in
Equation (6) of `arXiv:2409.00123v1`. -/
@[expose]
def rlsInnovation (z : m → ℝ) (H : Matrix m n ℝ) (xHat : n → ℝ) : m → ℝ :=
  z - H.mulVec xHat

/-- Componentwise evaluation of `rlsInnovation`. -/
theorem rlsInnovation_apply (z : m → ℝ) (H : Matrix m n ℝ) (xHat : n → ℝ) (i : m) :
    rlsInnovation z H xHat i = z i - H.mulVec xHat i :=
  rfl

/-- When the observation satisfies $z = H x_{\mathrm{true}}$, the innovation equals
$H(x_{\mathrm{true}} - \hat{x})$. -/
theorem rlsInnovation_eq_mulVec_sub (xHat xTrue : n → ℝ) (z : m → ℝ) (H : Matrix m n ℝ)
    (hz : z = H.mulVec xTrue) :
    rlsInnovation z H xHat = H.mulVec (xTrue - xHat) := by
  rw [rlsInnovation, hz, ← mulVec_sub]

/-- Zero innovation at the true parameter vector under a noiseless observation. -/
@[simp]
theorem rlsInnovation_self (xTrue : n → ℝ) (H : Matrix m n ℝ) :
    rlsInnovation (H.mulVec xTrue) H xTrue = 0 := by
  simp [rlsInnovation]

variable [Fintype m]

/-- The Recursive Least Squares (RLS) parameter estimate update
$\hat{x}_{n+1} = \hat{x}_n + K(z(\omega_n) - H(\omega_n)\hat{x}_n)$ (Equation (6) of
`arXiv:2409.00123v1`). -/
@[expose]
def rlsEstimateUpdate (xHat : n → ℝ) (K : Matrix n m ℝ) (z : m → ℝ) (H : Matrix m n ℝ) :
    n → ℝ :=
  xHat + K.mulVec (z - H.mulVec xHat)

/-- The RLS parameter update written in terms of `rlsInnovation`. -/
theorem rlsEstimateUpdate_eq_add_mulVec_innovation (xHat : n → ℝ) (K : Matrix n m ℝ)
    (z : m → ℝ) (H : Matrix m n ℝ) :
    rlsEstimateUpdate xHat K z H = xHat + K.mulVec (rlsInnovation z H xHat) :=
  rfl

/-- True-parameter fixed-point property of Equation (6): if $\hat{x}_n = x$ and $z = H x$, then
$\hat{x}_{n+1} = x$ for any gain matrix $K$. -/
@[simp]
theorem rlsEstimateUpdate_true (xTrue : n → ℝ) (K : Matrix n m ℝ) (H : Matrix m n ℝ) :
    rlsEstimateUpdate xTrue K (H.mulVec xTrue) H = xTrue := by
  simp [rlsEstimateUpdate]

section DecidableEq

variable [DecidableEq n]

/-- Affine combination form of Equation (6):
$\hat{x}_{n+1} = (I - K H)\hat{x}_n + K z$. -/
theorem rlsEstimateUpdate_eq_mulVec_add (xHat : n → ℝ) (K : Matrix n m ℝ) (z : m → ℝ)
    (H : Matrix m n ℝ) :
    rlsEstimateUpdate xHat K z H = (1 - K * H).mulVec xHat + K.mulVec z := by
  rw [rlsEstimateUpdate, mulVec_sub, sub_mulVec, one_mulVec, ← mulVec_mulVec]
  abel

/-- Estimation error propagation under a noiseless linear observation $z = H x$:
$$\hat{x}_{n+1} - x = (I - K H)(\hat{x}_n - x).$$ -/
theorem rlsEstimateUpdate_sub_true (xHat xTrue : n → ℝ) (K : Matrix n m ℝ) (z : m → ℝ)
    (H : Matrix m n ℝ) (hz : z = H.mulVec xTrue) :
    rlsEstimateUpdate xHat K z H - xTrue = (1 - K * H).mulVec (xHat - xTrue) := by
  rw [rlsEstimateUpdate_eq_mulVec_add, hz, mulVec_mulVec, sub_mulVec, sub_mulVec,
    one_mulVec, one_mulVec, mulVec_sub]
  abel

end DecidableEq

end EstimateUpdate

/-! ### Equation (7): RLS Optimal Gain Matrix -/

section GainMatrix

variable {n m : Type*} [Fintype n]

/-- The innovation covariance matrix $S = H P H^T + R$ appearing as the inverted factor in the RLS
gain equation $K = P H^T (H P H^T + R)^{-1}$ (Equation (7) of `arXiv:2409.00123v1`). -/
@[expose]
def rlsInnovationCov (P : Matrix n n ℝ) (H : Matrix m n ℝ) (R : Matrix m m ℝ) :
    Matrix m m ℝ :=
  H * P * H.transpose + R

/-- If the prior covariance $P$ and measurement covariance $R$ are symmetric, then the innovation
covariance $H P H^T + R$ is symmetric. -/
theorem rlsInnovationCov_isSymm {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (H : Matrix m n ℝ) :
    (rlsInnovationCov P H R).IsSymm := by
  unfold rlsInnovationCov Matrix.IsSymm
  rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hP.eq, hR.eq,
    Matrix.mul_assoc]

/-- If $P$ and $R$ are positive semidefinite, then the innovation covariance $H P H^T + R$ is
positive semidefinite. -/
theorem rlsInnovationCov_posSemidef {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.PosSemidef) (hR : R.PosSemidef) (H : Matrix m n ℝ) :
    (rlsInnovationCov P H R).PosSemidef := by
  rw [rlsInnovationCov, ← conjTranspose_eq_transpose_of_trivial H]
  exact (hP.mul_mul_conjTranspose_same H).add hR

/-- If $P$ is positive semidefinite and $R$ is positive definite, then the innovation covariance
$H P H^T + R$ is positive definite. -/
theorem rlsInnovationCov_posDef_of_posDef {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) (H : Matrix m n ℝ) :
    (rlsInnovationCov P H R).PosDef := by
  rw [rlsInnovationCov, ← conjTranspose_eq_transpose_of_trivial H]
  exact hR.posSemidef_add (hP.mul_mul_conjTranspose_same H)

/-- Difference identity for the innovation covariance:
$H P H^T = \mathrm{rlsInnovationCov}(P, H, R) - R$. -/
theorem rlsInnovationCov_sub_right (P : Matrix n n ℝ) (H : Matrix m n ℝ) (R : Matrix m m ℝ) :
    H * P * H.transpose = rlsInnovationCov P H R - R := by
  rw [rlsInnovationCov]
  abel

/-- When the measurement noise covariance vanishes ($R = 0$), the innovation covariance equals
$H P H^T$. -/
@[simp]
theorem rlsInnovationCov_zero (P : Matrix n n ℝ) (H : Matrix m n ℝ) :
    rlsInnovationCov P H 0 = H * P * H.transpose := by
  rw [rlsInnovationCov, add_zero]

variable [Fintype m]

/-- Quadratic-form decomposition of the innovation covariance:
$w^T (H P H^T + R) w = (H^T w)^T P (H^T w) + w^T R w$. -/
theorem dotProduct_mulVec_rlsInnovationCov (P : Matrix n n ℝ) (H : Matrix m n ℝ)
    (R : Matrix m m ℝ) (w : m → ℝ) :
    w ⬝ᵥ (rlsInnovationCov P H R *ᵥ w) =
      (Hᵀ *ᵥ w) ⬝ᵥ (P *ᵥ (Hᵀ *ᵥ w)) + w ⬝ᵥ (R *ᵥ w) := by
  rw [rlsInnovationCov, add_mulVec, dotProduct_add, dotProduct_mulVec_mul_transpose]

/-- When $P$ is positive semidefinite and $R$ is positive definite, the determinant of
`rlsInnovationCov P H R` is a unit. -/
theorem isUnit_det_rlsInnovationCov_of_posDef [DecidableEq m]
    {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) (H : Matrix m n ℝ) :
    IsUnit (rlsInnovationCov P H R).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (rlsInnovationCov_posDef_of_posDef hP hR H).isUnit

/-- Linear optimality relation characterizing the RLS gain matrix $K$:
$K (H P H^T + R) = P H^T$. -/
@[expose]
def IsOptimalRlsGain (P : Matrix n n ℝ) (H : Matrix m n ℝ) (R : Matrix m m ℝ)
    (K : Matrix n m ℝ) : Prop :=
  K * rlsInnovationCov P H R = P * H.transpose

@[simp]
theorem isOptimalRlsGain_iff (P : Matrix n n ℝ) (H : Matrix m n ℝ) (R : Matrix m m ℝ)
    (K : Matrix n m ℝ) :
    IsOptimalRlsGain P H R K ↔ K * rlsInnovationCov P H R = P * H.transpose :=
  Iff.rfl

/-- Transpose consequence of `IsOptimalRlsGain`: when $P$ and $R$ are symmetric and
$K (H P H^T + R) = P H^T$, right-multiplying the innovation covariance by $K^T$ yields $H P$. -/
theorem rlsInnovationCov_mul_transpose_of_isOptimalRlsGain
    {P : Matrix n n ℝ} {H : Matrix m n ℝ} {R : Matrix m m ℝ} {K : Matrix n m ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (hK : IsOptimalRlsGain P H R K) :
    rlsInnovationCov P H R * K.transpose = H * P := by
  have hS : (rlsInnovationCov P H R).IsSymm := rlsInnovationCov_isSymm hP hR H
  calc
    rlsInnovationCov P H R * K.transpose
      = (rlsInnovationCov P H R).transpose * K.transpose := by rw [hS.eq]
    _ = (K * rlsInnovationCov P H R).transpose := (transpose_mul K _).symm
    _ = (P * H.transpose).transpose := by rw [hK]
    _ = H * P.transpose := by rw [transpose_mul, transpose_transpose]
    _ = H * P := by rw [hP.eq]

section DecidableEq

variable [DecidableEq m]

/-- The Recursive Least Squares (RLS) optimal gain matrix
$K = P H^T (H P H^T + R)^{-1}$ (Equation (7) of `arXiv:2409.00123v1`). -/
@[expose]
noncomputable def rlsGainMatrix (P : Matrix n n ℝ) (H : Matrix m n ℝ) (R : Matrix m m ℝ) :
    Matrix n m ℝ :=
  P * H.transpose * (rlsInnovationCov P H R)⁻¹

/-- When the innovation covariance $S = H P H^T + R$ is nonsingular, `rlsGainMatrix P H R`
satisfies the optimal gain relation $K S = P H^T$. -/
theorem isOptimalRlsGain_rlsGainMatrix (P : Matrix n n ℝ) (H : Matrix m n ℝ)
    (R : Matrix m m ℝ) (hInv : IsUnit (rlsInnovationCov P H R).det) :
    IsOptimalRlsGain P H R (rlsGainMatrix P H R) := by
  rw [IsOptimalRlsGain, rlsGainMatrix, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hInv,
    Matrix.mul_one]

/-- When the innovation covariance $S = H P H^T + R$ is nonsingular, `rlsGainMatrix P H R` is the
unique matrix satisfying `IsOptimalRlsGain P H R K`. -/
theorem eq_rlsGainMatrix_of_isOptimalRlsGain
    {P : Matrix n n ℝ} {H : Matrix m n ℝ} {R : Matrix m m ℝ} {K : Matrix n m ℝ}
    (hK : IsOptimalRlsGain P H R K) (hInv : IsUnit (rlsInnovationCov P H R).det) :
    K = rlsGainMatrix P H R := by
  rw [rlsGainMatrix, ← hK, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hInv, Matrix.mul_one]

/-- When $R = 0$ and $H P H^T$ is nonsingular, right-multiplying $H$ by the optimal RLS gain
yields the identity matrix ($H K = I$). -/
theorem mul_rlsGainMatrix_zero_right (P : Matrix n n ℝ) (H : Matrix m n ℝ)
    (hInv : IsUnit (rlsInnovationCov P H 0).det) :
    H * rlsGainMatrix P H 0 = 1 := by
  rw [rlsGainMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← rlsInnovationCov_zero P H, Matrix.mul_nonsing_inv _ hInv]

/-- Orthogonality preservation for the RLS gain matrix: if $H_1 P = 0$, then $H_1 K = 0$. -/
theorem mul_rlsGainMatrix_eq_zero_of_mul_eq_zero
    {P : Matrix n n ℝ} {H₁ H₂ : Matrix m n ℝ} {R : Matrix m m ℝ}
    (hHP : H₁ * P = 0) :
    H₁ * rlsGainMatrix P H₂ R = 0 := by
  rw [rlsGainMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hHP, Matrix.zero_mul, Matrix.zero_mul]

end DecidableEq

end GainMatrix

/-! ### Equation (8): Joseph-Form Covariance Update & Minimum-Variance Optimality -/

section CovarianceUpdate

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The Joseph-form Recursive Least Squares covariance update
$P_{n+1} = (I - K H) P (I - K H)^T + K R K^T$ (Equation (8) of `arXiv:2409.00123v1`). -/
@[expose]
def rlsCovarianceUpdate (P : Matrix n n ℝ) (K : Matrix n m ℝ) (H : Matrix m n ℝ)
    (R : Matrix m m ℝ) : Matrix n n ℝ :=
  (1 - K * H) * P * (1 - K * H).transpose + K * R * K.transpose

/-- Algebraic expansion of the Joseph-form covariance update (Equation (8)) in terms of the
innovation covariance $S = H P H^T + R$:
$$P_{n+1} = P - K H P - P H^T K^T + K (H P H^T + R) K^T.$$ -/
theorem rlsCovarianceUpdate_expand (P : Matrix n n ℝ) (K : Matrix n m ℝ) (H : Matrix m n ℝ)
    (R : Matrix m m ℝ) :
    rlsCovarianceUpdate P K H R =
      P - K * H * P - P * H.transpose * K.transpose + K * rlsInnovationCov P H R * K.transpose := by
  simp only [rlsCovarianceUpdate, rlsInnovationCov, transpose_sub, transpose_mul, transpose_one,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- Symmetry preservation of Equation (8): if $P$ and $R$ are symmetric, then the updated
covariance matrix $(I - K H) P (I - K H)^T + K R K^T$ is symmetric for any gain matrix $K$. -/
theorem rlsCovarianceUpdate_isSymm {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (K : Matrix n m ℝ) (H : Matrix m n ℝ) :
    (rlsCovarianceUpdate P K H R).IsSymm := by
  unfold rlsCovarianceUpdate Matrix.IsSymm
  rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose,
    transpose_mul, transpose_mul, transpose_transpose, hP.eq, hR.eq,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- Quadratic-form decomposition of the Joseph-form covariance update (Equation (8)):
$$v^T P_{n+1} v =
  \bigl((I - K H)^T v\bigr)^T P \bigl((I - K H)^T v\bigr) + (K^T v)^T R (K^T v).$$ -/
theorem dotProduct_mulVec_rlsCovarianceUpdate (P : Matrix n n ℝ) (K : Matrix n m ℝ)
    (H : Matrix m n ℝ) (R : Matrix m m ℝ) (v : n → ℝ) :
    v ⬝ᵥ (rlsCovarianceUpdate P K H R *ᵥ v) =
      ((1 - K * H)ᵀ *ᵥ v) ⬝ᵥ (P *ᵥ ((1 - K * H)ᵀ *ᵥ v)) +
        (Kᵀ *ᵥ v) ⬝ᵥ (R *ᵥ (Kᵀ *ᵥ v)) := by
  rw [rlsCovarianceUpdate, add_mulVec, dotProduct_add,
    dotProduct_mulVec_mul_transpose, dotProduct_mulVec_mul_transpose]

/-- Positive-semidefiniteness preservation of Equation (8): if $P$ and $R$ are positive
semidefinite, then the updated covariance matrix $(I - K H) P (I - K H)^T + K R K^T$ is positive
semidefinite for any gain matrix $K$. -/
theorem rlsCovarianceUpdate_posSemidef {P : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hP : P.PosSemidef) (hR : R.PosSemidef) (K : Matrix n m ℝ) (H : Matrix m n ℝ) :
    (rlsCovarianceUpdate P K H R).PosSemidef := by
  rw [rlsCovarianceUpdate, ← conjTranspose_eq_transpose_of_trivial (1 - K * H),
    ← conjTranspose_eq_transpose_of_trivial K]
  exact (hP.mul_mul_conjTranspose_same (1 - K * H)).add (hR.mul_mul_conjTranspose_same K)

/-- When $K$ satisfies the optimal gain equation $K (H P H^T + R) = P H^T$, the Joseph-form
covariance update (Equation (8)) simplifies to $P - K H P$. -/
theorem rlsCovarianceUpdate_eq_self_sub_of_isOptimalRlsGain
    {P : Matrix n n ℝ} {H : Matrix m n ℝ} {R : Matrix m m ℝ} {K : Matrix n m ℝ}
    (hK : IsOptimalRlsGain P H R K) :
    rlsCovarianceUpdate P K H R = P - K * H * P := by
  rw [rlsCovarianceUpdate_expand, hK, sub_add_cancel]

/-- When $K$ satisfies the optimal gain equation $K (H P H^T + R) = P H^T$, the Joseph-form
covariance update (Equation (8)) simplifies to $(I - K H) P$. -/
theorem rlsCovarianceUpdate_eq_sub_of_isOptimalRlsGain
    {P : Matrix n n ℝ} {H : Matrix m n ℝ} {R : Matrix m m ℝ} {K : Matrix n m ℝ}
    (hK : IsOptimalRlsGain P H R K) :
    rlsCovarianceUpdate P K H R = (1 - K * H) * P := by
  rw [rlsCovarianceUpdate_eq_self_sub_of_isOptimalRlsGain hK, Matrix.sub_mul, Matrix.one_mul]

/-- Completion-of-squares identity for the Joseph-form covariance update: for any symmetric
covariances $P, R$, optimal gain $K$ satisfying $K S = P H^T$, and arbitrary candidate gain matrix
$L$,
$$P_{n+1}(L) = P_{n+1}(K) + (L - K) S (L - K)^T,$$
where $S = H P H^T + R$ is the innovation covariance. -/
theorem rlsCovarianceUpdate_sub_optimal
    {P : Matrix n n ℝ} {H : Matrix m n ℝ} {R : Matrix m m ℝ} {K : Matrix n m ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (hK : IsOptimalRlsGain P H R K) (L : Matrix n m ℝ) :
    rlsCovarianceUpdate P L H R =
      rlsCovarianceUpdate P K H R + (L - K) * rlsInnovationCov P H R * (L - K).transpose := by
  have hSK : rlsInnovationCov P H R * K.transpose = H * P :=
    rlsInnovationCov_mul_transpose_of_isOptimalRlsGain hP hR hK
  have hKS : K * rlsInnovationCov P H R = P * H.transpose := hK
  rw [rlsCovarianceUpdate_expand P L H R,
    rlsCovarianceUpdate_eq_self_sub_of_isOptimalRlsGain hK]
  simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
  rw [Matrix.mul_assoc L (rlsInnovationCov P H R) K.transpose, hSK,
    Matrix.mul_assoc K (rlsInnovationCov P H R) K.transpose, hSK, hKS]
  simp only [Matrix.mul_assoc]
  abel

/-- Quadratic-form completion of squares for any candidate gain matrix $L$ relative to an optimal
gain matrix $K$:
$$v^T P_{n+1}(L) v = v^T P_{n+1}(K) v + \bigl((L - K)^T v\bigr)^T S \bigl((L - K)^T v\bigr).$$ -/
theorem dotProduct_mulVec_rlsCovarianceUpdate_sub_optimal
    {P : Matrix n n ℝ} {H : Matrix m n ℝ} {R : Matrix m m ℝ} {K : Matrix n m ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (hK : IsOptimalRlsGain P H R K)
    (L : Matrix n m ℝ) (v : n → ℝ) :
    v ⬝ᵥ (rlsCovarianceUpdate P L H R *ᵥ v) =
      v ⬝ᵥ (rlsCovarianceUpdate P K H R *ᵥ v) +
        ((L - K)ᵀ *ᵥ v) ⬝ᵥ (rlsInnovationCov P H R *ᵥ ((L - K)ᵀ *ᵥ v)) := by
  rw [rlsCovarianceUpdate_sub_optimal hP hR hK L, add_mulVec, dotProduct_add,
    dotProduct_mulVec_mul_transpose]

/-- Minimum-variance optimality of the RLS gain in the positive-semidefinite (Loewner) quadratic
form ordering: for every vector $v \in \mathbb{R}^n$ and any candidate gain matrix $L$,
$$v^T P_{n+1}(K) v \le v^T P_{n+1}(L) v.$$ -/
theorem dotProduct_mulVec_rlsCovarianceUpdate_optimal_le
    {P : Matrix n n ℝ} {H : Matrix m n ℝ} {R : Matrix m m ℝ} {K : Matrix n m ℝ}
    (hP : P.PosSemidef) (hR : R.PosSemidef) (hK : IsOptimalRlsGain P H R K)
    (L : Matrix n m ℝ) (v : n → ℝ) :
    v ⬝ᵥ (rlsCovarianceUpdate P K H R *ᵥ v) ≤ v ⬝ᵥ (rlsCovarianceUpdate P L H R *ᵥ v) := by
  rw [dotProduct_mulVec_rlsCovarianceUpdate_sub_optimal
    hP.isHermitian.isSymm hR.isHermitian.isSymm hK L v]
  have hS : (rlsInnovationCov P H R).PosSemidef := rlsInnovationCov_posSemidef hP hR H
  have hQuad := hS.dotProduct_mulVec_nonneg ((L - K)ᵀ *ᵥ v)
  rw [star_trivial] at hQuad
  linarith

/-- Minimum-trace (total mean-square error) optimality of the RLS gain: for any candidate gain
matrix $L$,
$$\mathrm{tr}\bigl(P_{n+1}(K)\bigr) \le \mathrm{tr}\bigl(P_{n+1}(L)\bigr).$$ -/
theorem trace_rlsCovarianceUpdate_optimal_le
    {P : Matrix n n ℝ} {H : Matrix m n ℝ} {R : Matrix m m ℝ} {K : Matrix n m ℝ}
    (hP : P.PosSemidef) (hR : R.PosSemidef) (hK : IsOptimalRlsGain P H R K)
    (L : Matrix n m ℝ) :
    (rlsCovarianceUpdate P K H R).trace ≤ (rlsCovarianceUpdate P L H R).trace :=
  trace_le_trace_of_dotProduct_mulVec_le
    (dotProduct_mulVec_rlsCovarianceUpdate_optimal_le hP hR hK L)

section DecidableEqM

variable [DecidableEq m]

/-- Specialization of `rlsCovarianceUpdate_eq_sub_of_isOptimalRlsGain` to the explicit inverse gain
`rlsGainMatrix P H R` when $H P H^T + R$ is nonsingular. -/
theorem rlsCovarianceUpdate_rlsGainMatrix_eq_sub
    (P : Matrix n n ℝ) (H : Matrix m n ℝ) (R : Matrix m m ℝ)
    (hInv : IsUnit (rlsInnovationCov P H R).det) :
    rlsCovarianceUpdate P (rlsGainMatrix P H R) H R =
      (1 - rlsGainMatrix P H R * H) * P :=
  rlsCovarianceUpdate_eq_sub_of_isOptimalRlsGain (isOptimalRlsGain_rlsGainMatrix P H R hInv)

/-- Specialization of `rlsCovarianceUpdate_eq_self_sub_of_isOptimalRlsGain` to the explicit inverse
gain `rlsGainMatrix P H R` when $H P H^T + R$ is nonsingular. -/
theorem rlsCovarianceUpdate_rlsGainMatrix_eq_self_sub
    (P : Matrix n n ℝ) (H : Matrix m n ℝ) (R : Matrix m m ℝ)
    (hInv : IsUnit (rlsInnovationCov P H R).det) :
    rlsCovarianceUpdate P (rlsGainMatrix P H R) H R =
      P - rlsGainMatrix P H R * H * P :=
  rlsCovarianceUpdate_eq_self_sub_of_isOptimalRlsGain (isOptimalRlsGain_rlsGainMatrix P H R hInv)

/-- Explicit inverse-form optimal RLS covariance update: when $H P H^T + R$ is nonsingular,
$P_{n+1} = P - P H^T (H P H^T + R)^{-1} H P$. -/
theorem rlsCovarianceUpdate_rlsGainMatrix_eq_sub_inv
    (P : Matrix n n ℝ) (H : Matrix m n ℝ) (R : Matrix m m ℝ)
    (hInv : IsUnit (rlsInnovationCov P H R).det) :
    rlsCovarianceUpdate P (rlsGainMatrix P H R) H R =
      P - P * H.transpose * (rlsInnovationCov P H R)⁻¹ * H * P := by
  rw [rlsCovarianceUpdate_rlsGainMatrix_eq_self_sub P H R hInv, rlsGainMatrix]

/-- Specialization of `dotProduct_mulVec_rlsCovarianceUpdate_optimal_le` to `rlsGainMatrix P H R`
when $P$ and $R$ are positive semidefinite and $H P H^T + R$ is nonsingular. -/
theorem dotProduct_mulVec_rlsCovarianceUpdate_rlsGainMatrix_le
    {P : Matrix n n ℝ} {H : Matrix m n ℝ} {R : Matrix m m ℝ}
    (hP : P.PosSemidef) (hR : R.PosSemidef)
    (hInv : IsUnit (rlsInnovationCov P H R).det)
    (L : Matrix n m ℝ) (v : n → ℝ) :
    v ⬝ᵥ (rlsCovarianceUpdate P (rlsGainMatrix P H R) H R *ᵥ v) ≤
      v ⬝ᵥ (rlsCovarianceUpdate P L H R *ᵥ v) :=
  dotProduct_mulVec_rlsCovarianceUpdate_optimal_le hP hR
    (isOptimalRlsGain_rlsGainMatrix P H R hInv) L v

/-- Specialization of `trace_rlsCovarianceUpdate_optimal_le` to `rlsGainMatrix P H R` when
$P$ and $R$ are positive semidefinite and $H P H^T + R$ is nonsingular. -/
theorem trace_rlsCovarianceUpdate_rlsGainMatrix_le
    {P : Matrix n n ℝ} {H : Matrix m n ℝ} {R : Matrix m m ℝ}
    (hP : P.PosSemidef) (hR : R.PosSemidef)
    (hInv : IsUnit (rlsInnovationCov P H R).det)
    (L : Matrix n m ℝ) :
    (rlsCovarianceUpdate P (rlsGainMatrix P H R) H R).trace ≤
      (rlsCovarianceUpdate P L H R).trace :=
  trace_rlsCovarianceUpdate_optimal_le hP hR
    (isOptimalRlsGain_rlsGainMatrix P H R hInv) L

end DecidableEqM

end CovarianceUpdate

/-! ### Bundled RLS State and Multi-Step Frequency Sweep -/

section RlsSweep

/-- Bundled state of a Recursive Least Squares estimator over parameter dimension `n`, consisting of
the current parameter estimate vector $\hat{x}_n \in \mathbb{R}^n$ and the estimate covariance
matrix $P_n \in \mathbb{R}^{n \times n}$. -/
@[ext]
structure RlsState (n : Type*) where
  /-- Current parameter estimate vector $\hat{x}_n$. -/
  estimate : n → ℝ
  /-- Current parameter estimate covariance matrix $P_n$. -/
  covariance : Matrix n n ℝ

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Single-step Recursive Least Squares state transition updating both the parameter estimate
(Equation (6)) and covariance matrix (Equation (8)) using the optimal gain matrix (Equation (7)) at
a DFT frequency sample $(z(\omega_n), H(\omega_n))$. -/
@[expose]
noncomputable def rlsStep (s : RlsState n) (z : m → ℝ) (H : Matrix m n ℝ)
    (R : Matrix m m ℝ) : RlsState n where
  estimate := rlsEstimateUpdate s.estimate (rlsGainMatrix s.covariance H R) z H
  covariance := rlsCovarianceUpdate s.covariance (rlsGainMatrix s.covariance H R) H R

/-- Projection of the updated estimate from `rlsStep`. -/
theorem rlsStep_estimate (s : RlsState n) (z : m → ℝ) (H : Matrix m n ℝ)
    (R : Matrix m m ℝ) :
    (rlsStep s z H R).estimate =
      rlsEstimateUpdate s.estimate (rlsGainMatrix s.covariance H R) z H :=
  rfl

/-- Projection of the updated covariance from `rlsStep`. -/
theorem rlsStep_covariance (s : RlsState n) (z : m → ℝ) (H : Matrix m n ℝ)
    (R : Matrix m m ℝ) :
    (rlsStep s z H R).covariance =
      rlsCovarianceUpdate s.covariance (rlsGainMatrix s.covariance H R) H R :=
  rfl

/-- Symmetry of the state covariance matrix is preserved by a single RLS step `rlsStep`. -/
theorem rlsStep_covariance_isSymm {s : RlsState n} {R : Matrix m m ℝ}
    (hP : s.covariance.IsSymm) (hR : R.IsSymm) (z : m → ℝ) (H : Matrix m n ℝ) :
    (rlsStep s z H R).covariance.IsSymm :=
  rlsCovarianceUpdate_isSymm hP hR _ H

/-- Positive-semidefiniteness of the state covariance matrix is preserved by a single RLS step
`rlsStep`. -/
theorem rlsStep_covariance_posSemidef {s : RlsState n} {R : Matrix m m ℝ}
    (hP : s.covariance.PosSemidef) (hR : R.PosSemidef)
    (z : m → ℝ) (H : Matrix m n ℝ) :
    (rlsStep s z H R).covariance.PosSemidef :=
  rlsCovarianceUpdate_posSemidef hP hR _ H

/-- If the current estimate equals the true parameter vector $x$ and the observation satisfies
$z = H x$, then `rlsStep` leaves the parameter estimate unchanged. -/
theorem rlsStep_estimate_of_true (s : RlsState n) (xTrue : n → ℝ) (z : m → ℝ)
    (H : Matrix m n ℝ) (R : Matrix m m ℝ)
    (hx : s.estimate = xTrue) (hz : z = H.mulVec xTrue) :
    (rlsStep s z H R).estimate = xTrue := by
  rw [rlsStep_estimate, hx, hz, rlsEstimateUpdate_true]

/-- Multi-step Recursive Least Squares frequency sweep across a list of DFT frequency samples
$(z(\omega_k), H(\omega_k))$. -/
@[expose]
noncomputable def rlsRun (s₀ : RlsState n) (R : Matrix m m ℝ)
    (samples : List ((m → ℝ) × Matrix m n ℝ)) : RlsState n :=
  samples.foldl (fun s sample ↦ rlsStep s sample.1 sample.2 R) s₀

@[simp]
theorem rlsRun_nil (s₀ : RlsState n) (R : Matrix m m ℝ) :
    rlsRun s₀ R [] = s₀ :=
  rfl

@[simp]
theorem rlsRun_cons (s₀ : RlsState n) (R : Matrix m m ℝ)
    (sample : (m → ℝ) × Matrix m n ℝ) (samples : List ((m → ℝ) × Matrix m n ℝ)) :
    rlsRun s₀ R (sample :: samples) =
      rlsRun (rlsStep s₀ sample.1 sample.2 R) R samples :=
  rfl

@[simp]
theorem rlsRun_append (s₀ : RlsState n) (R : Matrix m m ℝ)
    (samples₁ samples₂ : List ((m → ℝ) × Matrix m n ℝ)) :
    rlsRun s₀ R (samples₁ ++ samples₂) =
      rlsRun (rlsRun s₀ R samples₁) R samples₂ :=
  List.foldl_append

/-- Symmetry of the state covariance matrix is preserved across an entire multi-step RLS frequency
sweep `rlsRun`. -/
theorem rlsRun_covariance_isSymm {R : Matrix m m ℝ} (hR : R.IsSymm)
    (samples : List ((m → ℝ) × Matrix m n ℝ)) :
    ∀ {s₀ : RlsState n}, s₀.covariance.IsSymm → (rlsRun s₀ R samples).covariance.IsSymm := by
  induction samples with
  | nil =>
    intro s₀ hP
    exact hP
  | cons sample rest ih =>
    intro s₀ hP
    rw [rlsRun_cons]
    exact ih (rlsStep_covariance_isSymm hP hR sample.1 sample.2)

/-- Positive-semidefiniteness of the state covariance matrix is preserved across an entire
multi-step RLS frequency sweep `rlsRun`. -/
theorem rlsRun_covariance_posSemidef {R : Matrix m m ℝ} (hR : R.PosSemidef)
    (samples : List ((m → ℝ) × Matrix m n ℝ)) :
    ∀ {s₀ : RlsState n},
      s₀.covariance.PosSemidef → (rlsRun s₀ R samples).covariance.PosSemidef := by
  induction samples with
  | nil =>
    intro s₀ hP
    exact hP
  | cons sample rest ih =>
    intro s₀ hP
    rw [rlsRun_cons]
    exact ih (rlsStep_covariance_posSemidef hP hR sample.1 sample.2)

/-- True-parameter fixed-point invariance across an entire RLS frequency sweep: if the initial
estimate is $x$ and every frequency sample $(z_k, H_k)$ in `samples` satisfies $z_k = H_k x$, then
`rlsRun` returns the exact parameter vector $x$. -/
theorem rlsRun_estimate_of_true (xTrue : n → ℝ) (R : Matrix m m ℝ)
    (samples : List ((m → ℝ) × Matrix m n ℝ))
    (hSamples : ∀ sample ∈ samples, sample.1 = sample.2.mulVec xTrue) :
    ∀ {s₀ : RlsState n}, s₀.estimate = xTrue → (rlsRun s₀ R samples).estimate = xTrue := by
  induction samples with
  | nil =>
    intro s₀ hx
    exact hx
  | cons sample rest ih =>
    intro s₀ hx
    rw [rlsRun_cons]
    have hHead : sample.1 = sample.2.mulVec xTrue :=
      hSamples sample List.mem_cons_self
    have hTail : ∀ s ∈ rest, s.1 = s.2.mulVec xTrue :=
      fun s hs ↦ hSamples s (List.mem_cons_of_mem sample hs)
    exact ih hTail (rlsStep_estimate_of_true s₀ xTrue sample.1 sample.2 R hx hHead)

end RlsSweep

/-! ### Parallel Multi-Instance Estimation over Separated Frequency Windows (Figure 1) -/

section ParallelInstances

/-- A frequency window $[\omega_{\min}, \omega_{\max}]$ (in rad/s) around a candidate resonant
frequency in which an individual RLS instance is active (Section I, lines 115 and 129, Figure 1
`\label{fig:instances}` of `arXiv:2409.00123v1`). -/
structure FrequencyWindow where
  /-- Lower angular-frequency bound $\omega_{\min}$ of the estimation band (rad/s). -/
  ωMin : ℝ
  /-- Upper angular-frequency bound $\omega_{\max}$ of the estimation band (rad/s). -/
  ωMax : ℝ
  /-- The window bounds satisfy $\omega_{\min} \le \omega_{\max}$. -/
  le_max : ωMin ≤ ωMax

/-- Membership of a DFT angular frequency point $\omega$ (in rad/s) in a `FrequencyWindow`. -/
@[expose]
def FrequencyWindow.Contains (w : FrequencyWindow) (ω : ℝ) : Prop :=
  w.ωMin ≤ ω ∧ ω ≤ w.ωMax

/-- Expansion of `FrequencyWindow.Contains`. -/
theorem FrequencyWindow.contains_iff (w : FrequencyWindow) (ω : ℝ) :
    w.Contains ω ↔ w.ωMin ≤ ω ∧ ω ≤ w.ωMax :=
  Iff.rfl

/-- Two frequency windows are disjoint if no frequency $\omega$ belongs to both. -/
@[expose]
def FrequencyWindow.Disjoint (w₁ w₂ : FrequencyWindow) : Prop :=
  ∀ ω : ℝ, ¬(w₁.Contains ω ∧ w₂.Contains ω)

/-- Sufficient condition for two frequency windows to be disjoint: the upper bound of the first
window is strictly below the lower bound of the second window ($\omega_{\max,1} < \omega_{\min,2}$).
-/
theorem FrequencyWindow.disjoint_of_lt {w₁ w₂ : FrequencyWindow}
    (h : w₁.ωMax < w₂.ωMin) : w₁.Disjoint w₂ := by
  intro ω ⟨⟨_, h₁⟩, ⟨h₂, _⟩⟩
  linarith

/-- Constructs a symmetric relative frequency band $[(1 - \delta)\omega_0, (1 + \delta)\omega_0]$
around an initial guess $\omega_0 \ge 0$ for $0 \le \delta \le 1$ (Section I, line 115, e.g.
$\delta = 0.2$ for the 20% bound). -/
@[expose]
def FrequencyWindow.ofRelativeBand (ω₀ δ : ℝ) (hω₀ : 0 ≤ ω₀) (hδ : 0 ≤ δ)
    (_hδ1 : δ ≤ 1) : FrequencyWindow where
  ωMin := (1 - δ) * ω₀
  ωMax := (1 + δ) * ω₀
  le_max := mul_le_mul_of_nonneg_right (by linarith) hω₀

/-- Lower bound of `FrequencyWindow.ofRelativeBand` is nonnegative when $0 \le \delta \le 1$ and
$\omega_0 \ge 0$. -/
theorem FrequencyWindow.ofRelativeBand_ωMin_nonneg (ω₀ δ : ℝ) (hω₀ : 0 ≤ ω₀)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ (FrequencyWindow.ofRelativeBand ω₀ δ hω₀ hδ hδ1).ωMin :=
  mul_nonneg (sub_nonneg.mpr hδ1) hω₀

/-- Architecture for online estimation of multiple resonant modes in parallel RLS instances
(Figure 1 `\label{fig:instances}` of `arXiv:2409.00123v1`), indexed by mode identifier `ι`. -/
structure ParallelRlsBank (ι n m : Type*) where
  /-- Frequency band $[\omega_{\min,i}, \omega_{\max,i}]$ assigned to resonant mode $i$. -/
  window : ι → FrequencyWindow
  /-- Measurement noise covariance matrix $R_i$ for mode instance $i$. -/
  noiseCov : ι → Matrix m m ℝ
  /-- Current RLS estimator state $(\hat{x}_i, P_i)$ for mode instance $i$. -/
  state : ι → RlsState n

variable {ι n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Single frequency-sample update of a `ParallelRlsBank`: at frequency $\omega$, each mode
instance $i$ whose frequency window contains $\omega$ executes an `rlsStep` on its local measurement
model $(z_i, H_i)$, while all other mode instances remain unchanged. -/
@[expose]
noncomputable def parallelRlsStep (bank : ParallelRlsBank ι n m) (ω : ℝ)
    (z : ι → m → ℝ) (H : ι → Matrix m n ℝ) : ParallelRlsBank ι n m where
  window := bank.window
  noiseCov := bank.noiseCov
  state := fun i ↦
    let _ := Classical.propDecidable ((bank.window i).Contains ω)
    if (bank.window i).Contains ω then
      rlsStep (bank.state i) (z i) (H i) (bank.noiseCov i)
    else
      bank.state i

/-- Update of a `ParallelRlsBank` at a frequency $\omega$ inside mode $i$'s window applies
`rlsStep` to mode $i$. -/
theorem parallelRlsStep_state_of_contains (bank : ParallelRlsBank ι n m) (ω : ℝ)
    (z : ι → m → ℝ) (H : ι → Matrix m n ℝ) {i : ι}
    (hi : (bank.window i).Contains ω) :
    (parallelRlsStep bank ω z H).state i =
      rlsStep (bank.state i) (z i) (H i) (bank.noiseCov i) := by
  classical
  rw [parallelRlsStep]
  dsimp only
  split_ifs
  rfl

/-- Update of a `ParallelRlsBank` at a frequency $\omega$ outside mode $i$'s window leaves mode
$i$'s state unchanged. -/
theorem parallelRlsStep_state_of_not_contains (bank : ParallelRlsBank ι n m) (ω : ℝ)
    (z : ι → m → ℝ) (H : ι → Matrix m n ℝ) {i : ι}
    (hi : ¬(bank.window i).Contains ω) :
    (parallelRlsStep bank ω z H).state i = bank.state i := by
  classical
  rw [parallelRlsStep]
  dsimp only
  split_ifs
  rfl

/-- Decoupling of distant resonant modes in parallel RLS estimation (Section I, line 129, Figure 1
`\label{fig:instances}`): when the frequency windows of modes $i$ and $j$ are disjoint and a
frequency sample $\omega$ lies in mode $i$'s window, mode $j$'s estimator state is unaffected. -/
theorem parallelRlsStep_other_of_disjoint (bank : ParallelRlsBank ι n m) (ω : ℝ)
    (z : ι → m → ℝ) (H : ι → Matrix m n ℝ) {i j : ι}
    (hDisj : (bank.window i).Disjoint (bank.window j))
    (hi : (bank.window i).Contains ω) :
    (parallelRlsStep bank ω z H).state j = bank.state j := by
  apply parallelRlsStep_state_of_not_contains
  intro hj
  exact hDisj ω ⟨hi, hj⟩

/-- Simultaneous active-and-inactive decoupling for parallel RLS estimation (Section I, line 129,
Figure 1 `\label{fig:instances}`): when mode $i$ and mode $j$ have disjoint frequency windows and
$\omega$ lies in mode $i$'s window, mode $i$ updates via `rlsStep` while mode $j$ remains
unchanged. -/
theorem parallelRlsStep_decoupled_of_disjoint (bank : ParallelRlsBank ι n m) (ω : ℝ)
    (z : ι → m → ℝ) (H : ι → Matrix m n ℝ) {i j : ι}
    (hDisj : (bank.window i).Disjoint (bank.window j))
    (hi : (bank.window i).Contains ω) :
    (parallelRlsStep bank ω z H).state i =
        rlsStep (bank.state i) (z i) (H i) (bank.noiseCov i) ∧
      (parallelRlsStep bank ω z H).state j = bank.state j :=
  ⟨parallelRlsStep_state_of_contains bank ω z H hi,
    parallelRlsStep_other_of_disjoint bank ω z H hDisj hi⟩

end ParallelInstances

end Papers.arxiv_2409_00123
