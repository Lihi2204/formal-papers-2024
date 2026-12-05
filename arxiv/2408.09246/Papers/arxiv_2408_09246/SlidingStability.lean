module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Byeong-Un Jo, Koki Ho, "Time
   Efficient Rate Feedback Tracking Controller with Slew Rate and Control Constraint",
   arXiv:2408.09246v1, https://arxiv.org/abs/2408.09246v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2408_09246.Kinematics
public import Papers.arxiv_2408_09246.ProfileDefs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Sliding Surface Stability and Proposition 1 (arXiv:2408.09246v1)

Formalization of Section 2.3 (Sliding Surface and Its Stability, Proposition 1, Remark 3, and
Case-1 discrepancy analysis of Eq. 17) of Seungyeop Han, Byeong-Un Jo, and Koki Ho,
*Time Efficient Rate Feedback Tracking Controller with Slew Rate and Control Constraint*
(`arXiv:2408.09246v1`), proved under standard Lean axioms. Includes matrix invertibility helpers
`mul_inv_of_posDef` and `inv_mul_of_posDef`, spectral Rayleigh quotient bounds for symmetric
positive-definite $J$, the Lyapunov chain-rule derivative `hasDerivAt_lyapunovV`, and the
closed-loop finite-time convergence theorem `proposition_1_finite_time_convergence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09246

open Matrix Real Filter Topology Set
open scoped Quaternion

/-! ## Section 2.3: Euclidean Norm Helpers and Spectral Bounds for Inertia Matrix $J$ -/

/-- For $\mathbf{x} \in \mathbb{R}^3$, $\mathbf{x} \cdot \mathbf{x} = 0$ if and only if
$\mathbf{x} = 0$. -/
theorem dotProduct_self_eq_zero (x : Vec3) : x ⬝ᵥ x = 0 ↔ x = 0 :=
  dotProduct_self_eq_zero_iff x

/-- For any non-zero $\mathbf{x} \in \mathbb{R}^3$, $\mathbf{x} \cdot \mathbf{x} > 0$. -/
theorem dotProduct_self_pos {x : Vec3} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (dotProduct_self_nonneg x) (Ne.symm ((dotProduct_self_eq_zero x).not.mpr hx))

/-- Homogeneity of the Euclidean norm: $\|c \mathbf{x}\| = |c| \|\mathbf{x}\|$. -/
theorem vecNorm_smul (c : ℝ) (x : Vec3) : vecNorm (c • x) = |c| * vecNorm x := by
  rw [vecNorm_def, vecNorm_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Dot product of $\mathbf{s}$ with its unit vector $\hat{\mathbf{s}}$ equals $\|\mathbf{s}\|$. -/
theorem dotProduct_unitVec_self (s : Vec3) : s ⬝ᵥ unitVec s = vecNorm s :=
  dot_unitVec_self s

/-- When $\|\mathbf{s}\| > 0$, $\hat{\mathbf{s}} \cdot \hat{\mathbf{s}} = 1$. -/
theorem unitVec_dotProduct_self {s : Vec3} (hs : 0 < vecNorm s) :
    unitVec s ⬝ᵥ unitVec s = 1 :=
  unitVec_dot_self hs

/-- For every $\mathbf{s} \in \mathbb{R}^3$, $\|\hat{\mathbf{s}}\| \le 1$. -/
theorem vecNorm_unitVec_le_one (s : Vec3) : vecNorm (unitVec s) ≤ 1 := by
  by_cases hs : 0 < vecNorm s
  · rw [vecNorm_unitVec hs]
  · rw [unitVec_def, ite_eq_right_iff.mpr (fun h => (hs h).elim), vecNorm_zero]
    norm_num

/-- Cauchy-Schwarz inequality on $\mathbb{R}^3$:
$|\mathbf{x} \cdot \mathbf{y}| \le \|\mathbf{x}\| \|\mathbf{y}\|$. -/
theorem abs_dotProduct_le_vecNorm_mul_vecNorm (x y : Vec3) :
    |x ⬝ᵥ y| ≤ vecNorm x * vecNorm y := by
  have hlagrange : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
      sq_nonneg (x 0 * y 2 - x 2 * y 0),
      sq_nonneg (x 1 * y 2 - x 2 * y 1)]
  rw [← Real.sqrt_sq_eq_abs, vecNorm_def, vecNorm_def,
    ← Real.sqrt_mul (dotProduct_self_nonneg x)]
  exact Real.sqrt_le_sqrt hlagrange

/-- Lower Cauchy-Schwarz bound:
$-\|\mathbf{x}\| \|\mathbf{y}\| \le \mathbf{x} \cdot \mathbf{y}$. -/
theorem neg_vecNorm_mul_vecNorm_le_dotProduct (x y : Vec3) :
    -(vecNorm x * vecNorm y) ≤ x ⬝ᵥ y :=
  (abs_le.mp (abs_dotProduct_le_vecNorm_mul_vecNorm x y)).1

/-- Minimum eigenvalue $\lambda_{\min}(J)$ bounds every eigenvalue of a symmetric matrix $J$
from below. -/
theorem lambdaMin_le_eigenvalues {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian) (i : Fin 3) :
    lambdaMin hJ ≤ hJ.eigenvalues i := by
  rw [lambdaMin_def]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Maximum eigenvalue $\lambda_{\max}(J)$ bounds every eigenvalue of a symmetric matrix $J$
from above. -/
theorem eigenvalues_le_lambdaMax {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian) (i : Fin 3) :
    hJ.eigenvalues i ≤ lambdaMax hJ := by
  rw [lambdaMax_def]
  exact Finset.le_sup' _ (Finset.mem_univ i)

/-- For any symmetric ($3 \times 3$ Hermitian) matrix $J$,
$\lambda_{\min}(J) \le \lambda_{\max}(J)$. -/
theorem lambdaMin_le_lambdaMax {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian) :
    lambdaMin hJ ≤ lambdaMax hJ :=
  (lambdaMin_le_eigenvalues hJ 0).trans (eigenvalues_le_lambdaMax hJ 0)

/-- For a positive-definite inertia matrix $J$, the minimum eigenvalue $\lambda_{\min}(J)$ is
strictly positive. -/
theorem lambdaMin_pos {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) :
    0 < lambdaMin hJ.1 := by
  rw [lambdaMin_def, Finset.lt_inf'_iff]
  intro i _
  exact hJ.eigenvalues_pos i

/-- For a positive-definite inertia matrix $J$, the maximum eigenvalue $\lambda_{\max}(J)$ is
strictly positive. -/
theorem lambdaMax_pos {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) :
    0 < lambdaMax hJ.1 :=
  lt_of_lt_of_le (lambdaMin_pos hJ) (lambdaMin_le_lambdaMax hJ.1)

private theorem spectral_quadratic_form {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    (x : Vec3) :
    let y : Vec3 := star (hJ.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x
    x ⬝ᵥ (J *ᵥ x) = ∑ i : Fin 3, hJ.eigenvalues i * (y i * y i) ∧
      x ⬝ᵥ x = ∑ i : Fin 3, y i * y i := by
  intro y
  let U : Matrix (Fin 3) (Fin 3) ℝ := hJ.eigenvectorUnitary
  have hUstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hy_vecMul : x ᵥ* U = y := by
    change x ᵥ* U = star U *ᵥ x
    rw [hUstar, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
  have hquad : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      x ⬝ᵥ ((U * M * star U) *ᵥ x) = y ⬝ᵥ (M *ᵥ y) := by
    intro M
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hy_vecMul]
  constructor
  · have hJspec : J = U * Matrix.diagonal hJ.eigenvalues * star U := by
      simpa [U, Unitary.conjStarAlgAut_apply] using hJ.spectral_theorem
    calc
      x ⬝ᵥ (J *ᵥ x) = x ⬝ᵥ ((U * Matrix.diagonal hJ.eigenvalues * star U) *ᵥ x) := by
        rw [← hJspec]
      _ = y ⬝ᵥ (Matrix.diagonal hJ.eigenvalues *ᵥ y) := hquad _
      _ = ∑ i : Fin 3, hJ.eigenvalues i * (y i * y i) := by
        simp [dotProduct, Matrix.mulVec_diagonal, mul_left_comm]
  · have hUU : U * (1 : Matrix (Fin 3) (Fin 3) ℝ) * star U = 1 := by
      rw [Matrix.mul_one]
      exact Unitary.coe_mul_star_self hJ.eigenvectorUnitary
    calc
      x ⬝ᵥ x = x ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) := by rw [Matrix.one_mulVec]
      _ = x ⬝ᵥ ((U * 1 * star U) *ᵥ x) := by rw [hUU]
      _ = y ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ y) := hquad 1
      _ = ∑ i : Fin 3, y i * y i := by simp [dotProduct]

/-- Rayleigh quotient lower bound:
$\lambda_{\min}(J) (\mathbf{x} \cdot \mathbf{x}) \le \mathbf{x}^\top J \mathbf{x}$
for any symmetric matrix $J$ and $\mathbf{x} \in \mathbb{R}^3$. -/
theorem rayleigh_lower_bound {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian) (x : Vec3) :
    lambdaMin hJ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (J *ᵥ x) := by
  obtain ⟨hJx, hxx⟩ := spectral_quadratic_form hJ x
  rw [hJx, hxx, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (lambdaMin_le_eigenvalues hJ i) (mul_self_nonneg _)

/-- Rayleigh quotient upper bound:
$\mathbf{x}^\top J \mathbf{x} \le \lambda_{\max}(J) (\mathbf{x} \cdot \mathbf{x})$
for any symmetric matrix $J$ and $\mathbf{x} \in \mathbb{R}^3$. -/
theorem rayleigh_upper_bound {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian) (x : Vec3) :
    x ⬝ᵥ (J *ᵥ x) ≤ lambdaMax hJ * (x ⬝ᵥ x) := by
  obtain ⟨hJx, hxx⟩ := spectral_quadratic_form hJ x
  rw [hJx, hxx, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (eigenvalues_le_lambdaMax hJ i) (mul_self_nonneg _)

/-- Right inverse identity $J J^{-1} = I$ for a positive-definite inertia matrix $J$. -/
theorem mul_inv_of_posDef {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) :
    J * J⁻¹ = 1 :=
  Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr (ne_of_gt hJ.det_pos))

/-- Left inverse identity $J^{-1} J = I$ for a positive-definite inertia matrix $J$. -/
theorem inv_mul_of_posDef {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) :
    J⁻¹ * J = 1 :=
  Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr (ne_of_gt hJ.det_pos))

/-! ## Section 2.3: Closed-Loop Sliding Surface Dynamics (Eqs. 12–15) -/

/-- Premultiplied closed-loop sliding surface derivative $J \dot{\mathbf{s}}$ under the control law
of Eq. (14) (`AAStemplatev2_0_6.tex:193-204,224-227`). -/
theorem mulVec_slidingSurfaceDot_controlLaw {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    (β1 β2 dMax : ℝ) (ωDDot ωRDot ωB s d : Vec3) :
    J *ᵥ slidingSurfaceDot J ωDDot ωRDot ωB (controlLaw J β1 β2 dMax ωDDot ωRDot ωB s) d =
      -(dMax • unitVec s + d) - (β1 * vecNorm s ^ β2) • (J *ᵥ unitVec s) := by
  rw [slidingSurfaceDot_def, omegaBDeriv_def, attitudeDynamicsRhs_def, controlLaw_def,
    Matrix.mulVec_sub, Matrix.mulVec_mulVec, mul_inv_of_posDef hJ, Matrix.one_mulVec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Closed-loop sliding surface time derivative $\dot{\mathbf{s}}$ under the control law of
Eq. (14), corresponding to Eq. (17) line 226 (`AAStemplatev2_0_6.tex:193-204,224-227`). -/
theorem slidingSurfaceDot_controlLaw {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    (β1 β2 dMax : ℝ) (ωDDot ωRDot ωB s d : Vec3) :
    slidingSurfaceDot J ωDDot ωRDot ωB (controlLaw J β1 β2 dMax ωDDot ωRDot ωB s) d =
      -(J⁻¹ *ᵥ (dMax • unitVec s + d) + (β1 * vecNorm s ^ β2) • unitVec s) := by
  have hmul :=
    congrArg (fun v => J⁻¹ *ᵥ v)
      (mulVec_slidingSurfaceDot_controlLaw hJ β1 β2 dMax ωDDot ωRDot ωB s d)
  simp only [Matrix.mulVec_mulVec, inv_mul_of_posDef hJ, Matrix.one_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_neg, Matrix.mulVec_smul] at hmul
  rw [hmul]
  ext i
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply]
  ring

/-! ## Section 2.3: Lyapunov Candidate Function and Eq. (17) Analysis -/

/-- The Lyapunov function $V(\mathbf{s}) = \frac{1}{2}\mathbf{s}^\top J \mathbf{s}$ vanishes at
$\mathbf{s} = 0$, Eq. (16). -/
theorem lyapunovV_zero (J : Matrix (Fin 3) (Fin 3) ℝ) : lyapunovV J 0 = 0 := by
  simp [lyapunovV_def]

/-- Lower bound on the Lyapunov function:
$\frac{1}{2}\lambda_{\min}(J)\|\mathbf{s}\|^2 \le V(\mathbf{s})$, Eq. (16). -/
theorem lyapunovV_lower_bound {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian) (s : Vec3) :
    (1 / 2 : ℝ) * lambdaMin hJ * vecNorm s ^ 2 ≤ lyapunovV J s := by
  rw [lyapunovV_def, vecNorm_sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rayleigh_lower_bound hJ s) (by norm_num)

/-- Upper bound on the Lyapunov function:
$V(\mathbf{s}) \le \frac{1}{2}\lambda_{\max}(J)\|\mathbf{s}\|^2$, Eq. (16). -/
theorem lyapunovV_upper_bound {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian) (s : Vec3) :
    lyapunovV J s ≤ (1 / 2 : ℝ) * lambdaMax hJ * vecNorm s ^ 2 := by
  rw [lyapunovV_def, vecNorm_sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (rayleigh_upper_bound hJ s) (by norm_num)

/-- For positive-definite $J$, the Lyapunov function $V(\mathbf{s})$ is non-negative everywhere. -/
theorem lyapunovV_nonneg {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) (s : Vec3) :
    0 ≤ lyapunovV J s := by
  refine le_trans ?_ (lyapunovV_lower_bound hJ.1 s)
  exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (lambdaMin_pos hJ))) (sq_nonneg _)

/-- For positive-definite $J$, the Lyapunov function $V(\mathbf{s})$ is strictly positive for
$\mathbf{s} \neq 0$, Eq. (16). -/
theorem lyapunovV_pos_of_ne_zero {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) {s : Vec3}
    (hs : s ≠ 0) : 0 < lyapunovV J s := by
  refine lt_of_lt_of_le ?_ (lyapunovV_lower_bound hJ.1 s)
  have hs_pos : 0 < vecNorm s ^ 2 := by
    rw [vecNorm_sq]
    exact dotProduct_self_pos hs
  exact mul_pos (mul_pos (by norm_num) (lambdaMin_pos hJ)) hs_pos

/-- For positive-definite $J$, $V(\mathbf{s}) = 0$ if and only if $\mathbf{s} = 0$, Eq. (16). -/
theorem lyapunovV_eq_zero_iff {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef) (s : Vec3) :
    lyapunovV J s = 0 ↔ s = 0 := by
  constructor
  · intro hV
    by_contra hs
    exact ne_of_gt (lyapunovV_pos_of_ne_zero hJ hs) hV
  · rintro rfl
    exact lyapunovV_zero J

/-- For any $3 \times 3$ matrix $J$, the Lyapunov candidate $V(\mathbf{s}) =
\frac{1}{2}\mathbf{s}^\top J \mathbf{s}$ is continuous on $\mathbb{R}^3$. -/
theorem continuous_lyapunovV (J : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (lyapunovV J) := by
  have hJs : ∀ i : Fin 3, Continuous (fun s : Vec3 => (J *ᵥ s) i) := fun i => by
    have heq : (fun s : Vec3 => (J *ᵥ s) i) =
        fun s => J i 0 * s 0 + J i 1 * s 1 + J i 2 * s 2 := by
      ext s
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [heq]
    exact ((continuous_const.mul (continuous_apply 0)).add
      (continuous_const.mul (continuous_apply 1))).add
      (continuous_const.mul (continuous_apply 2))
  have hfun : lyapunovV J = fun s =>
      (1 / 2 : ℝ) * (s 0 * (J *ᵥ s) 0 + s 1 * (J *ᵥ s) 1 + s 2 * (J *ᵥ s) 2) := by
    ext s
    simp [lyapunovV_def, dotProduct, Fin.sum_univ_three]
  rw [hfun]
  exact continuous_const.mul
    ((((continuous_apply 0).mul (hJs 0)).add ((continuous_apply 1).mul (hJs 1))).add
      ((continuous_apply 2).mul (hJs 2)))

/-- Calculus derivation of the Lyapunov time derivative Eq. (17) line 1
(`AAStemplatev2_0_6.tex:222-223`): for a symmetric inertia matrix $J$ and a sliding trajectory
$\mathbf{s}(t)$ with derivative $\dot{\mathbf{s}}$ at $t$, the composite Lyapunov function
$V(\mathbf{s}(\tau)) = \frac{1}{2}\mathbf{s}(\tau)^\top J \mathbf{s}(\tau)$ has derivative
$\dot{V} = \mathbf{s}(t)^\top J \dot{\mathbf{s}}$ at $t$. -/
theorem hasDerivAt_lyapunovV {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    {s : ℝ → Vec3} {sDot : Vec3} {t : ℝ}
    (hs : HasDerivAt s sDot t) :
    HasDerivAt (fun τ => lyapunovV J (s τ)) (lyapunovVDot J (s t) sDot) t := by
  have hcomp : ∀ i : Fin 3, HasDerivAt (fun τ => s τ i) (sDot i) t := hasDerivAt_pi.mp hs
  have hJs : ∀ i : Fin 3,
      HasDerivAt (fun τ => (J *ᵥ s τ) i) ((J *ᵥ sDot) i) t := by
    intro i
    have heq : (fun τ => (J *ᵥ s τ) i) =
        fun τ => J i 0 * s τ 0 + J i 1 * s τ 1 + J i 2 * s τ 2 := by
      ext τ
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [heq]
    convert (((hcomp 0).const_mul (J i 0)).add ((hcomp 1).const_mul (J i 1))).add
      ((hcomp 2).const_mul (J i 2)) using 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hterm : ∀ i : Fin 3,
      HasDerivAt (fun τ => s τ i * (J *ᵥ s τ) i)
        (sDot i * (J *ᵥ s t) i + s t i * (J *ᵥ sDot) i) t :=
    fun i => (hcomp i).mul (hJs i)
  have hdot :
      HasDerivAt (fun τ => s τ ⬝ᵥ (J *ᵥ s τ))
        (sDot ⬝ᵥ (J *ᵥ s t) + s t ⬝ᵥ (J *ᵥ sDot)) t := by
    convert ((hterm 0).add (hterm 1)).add (hterm 2) using 1
    · ext τ
      simp [dotProduct, Fin.sum_univ_three]
    · simp [dotProduct, Fin.sum_univ_three]
      ring
  have hsymm : sDot ⬝ᵥ (J *ᵥ s t) = s t ⬝ᵥ (J *ᵥ sDot) := by
    have hJsymm : ∀ i j : Fin 3, J i j = J j i := fun i j => by
      simpa using congrFun (congrFun hJ.eq j) i
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    rw [hJsymm 1 0, hJsymm 2 0, hJsymm 2 1]
    ring
  convert hdot.const_mul (1 / 2 : ℝ) using 1
  · ext τ
    exact lyapunovV_def J (s τ)
  · rw [lyapunovVDot_def, hsymm]
    ring

/-- Closed-loop Lyapunov derivative identity, Eq. (17) lines 223–227
(`AAStemplatev2_0_6.tex:222-227`):
$\dot{V} = -\mathbf{s}^\top (d_{\max}\hat{\mathbf{s}} + \mathbf{d}) -
\beta_1 s^{\beta_2} \mathbf{s}^\top J \hat{\mathbf{s}}$. -/
theorem lyapunovVDot_controlLaw_eq {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    (β1 β2 dMax : ℝ) (ωDDot ωRDot ωB s d : Vec3) :
    lyapunovVDot J s
      (slidingSurfaceDot J ωDDot ωRDot ωB (controlLaw J β1 β2 dMax ωDDot ωRDot ωB s) d) =
      -(s ⬝ᵥ (dMax • unitVec s + d)) - (β1 * vecNorm s ^ β2) * (s ⬝ᵥ (J *ᵥ unitVec s)) := by
  rw [lyapunovVDot_def, mulVec_slidingSurfaceDot_controlLaw hJ, dotProduct_sub, dotProduct_neg,
    dotProduct_smul, smul_eq_mul]

/-- When $\|\mathbf{d}\| \le d_{\max}$, the disturbance compensation inner product
$\mathbf{s} \cdot (d_{\max}\hat{\mathbf{s}} + \mathbf{d})$ is non-negative. -/
theorem dotProduct_disturbance_nonneg {s d : Vec3} {dMax : ℝ} (hd : vecNorm d ≤ dMax) :
    0 ≤ s ⬝ᵥ (dMax • unitVec s + d) := by
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_unitVec_self]
  have hcs := neg_vecNorm_mul_vecNorm_le_dotProduct s d
  have hmul : vecNorm s * vecNorm d ≤ dMax * vecNorm s := by
    rw [mul_comm dMax]
    exact mul_le_mul_of_nonneg_left hd (vecNorm_nonneg s)
  linarith

/-- When $\|\mathbf{d}\| < d_{\max}$ and $\mathbf{s} \neq 0$, the disturbance compensation inner
product $\mathbf{s} \cdot (d_{\max}\hat{\mathbf{s}} + \mathbf{d})$ is strictly positive. -/
theorem dotProduct_disturbance_pos {s d : Vec3} {dMax : ℝ} (hd : vecNorm d < dMax) (hs : s ≠ 0) :
    0 < s ⬝ᵥ (dMax • unitVec s + d) := by
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_unitVec_self]
  have hcs := neg_vecNorm_mul_vecNorm_le_dotProduct s d
  have hs_pos : 0 < vecNorm s := (vecNorm_pos_iff s).mpr hs
  have hmul : vecNorm s * vecNorm d < dMax * vecNorm s := by
    rw [mul_comm dMax]
    exact mul_lt_mul_of_pos_left hd hs_pos
  linarith

/-- Non-positivity of the disturbance dissipation term
$-\mathbf{s}^\top (d_{\max}\hat{\mathbf{s}} + \mathbf{d}) \le 0$ when $\|\mathbf{d}\| \le d_{\max}$,
Eq. (17) (`AAStemplatev2_0_6.tex:226-228`). -/
theorem disturbance_dissipation_nonpos {s d : Vec3} {dMax : ℝ} (hd : vecNorm d ≤ dMax) :
    -(s ⬝ᵥ (dMax • unitVec s + d)) ≤ 0 :=
  neg_nonpos.mpr (dotProduct_disturbance_nonneg hd)

/-- Strict negativity of the disturbance dissipation term
$-\mathbf{s}^\top (d_{\max}\hat{\mathbf{s}} + \mathbf{d}) < 0$ when $\|\mathbf{d}\| < d_{\max}$
and $\mathbf{s} \neq 0$, Eq. (17) (`AAStemplatev2_0_6.tex:226-228`). -/
theorem disturbance_dissipation_neg {s d : Vec3} {dMax : ℝ} (hd : vecNorm d < dMax) (hs : s ≠ 0) :
    -(s ⬝ᵥ (dMax • unitVec s + d)) < 0 :=
  neg_lt_zero.mpr (dotProduct_disturbance_pos hd hs)

/-- For $\|\mathbf{s}\| > 0$,
$\mathbf{s}^\top J \hat{\mathbf{s}} = \frac{2 V(\mathbf{s})}{\|\mathbf{s}\|}$. -/
theorem dotProduct_mulVec_unitVec_eq {J : Matrix (Fin 3) (Fin 3) ℝ} {s : Vec3}
    (hs : 0 < vecNorm s) :
    s ⬝ᵥ (J *ᵥ unitVec s) = 2 * lyapunovV J s / vecNorm s := by
  rw [unitVec_of_pos hs, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, lyapunovV_def]
  ring

/-- Spectral lower bound $\lambda_{\min}(J)\|\mathbf{s}\| \le \mathbf{s}^\top J \hat{\mathbf{s}}$
for $\|\mathbf{s}\| > 0$. -/
theorem lambdaMin_mul_vecNorm_le_dotProduct_mulVec_unitVec {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hJ : J.IsHermitian) {s : Vec3} (hs : 0 < vecNorm s) :
    lambdaMin hJ * vecNorm s ≤ s ⬝ᵥ (J *ᵥ unitVec s) := by
  rw [dotProduct_mulVec_unitVec_eq hs, le_div_iff₀ hs]
  have hlow := lyapunovV_lower_bound hJ s
  linarith

/-- First Lyapunov differential inequality of Eq. (17) line 228 (`AAStemplatev2_0_6.tex:228`):
for $\|\mathbf{d}\| \le d_{\max}$ and $\|\mathbf{s}\| > 0$,
$\dot{V} \le -\beta_1 \lambda_{\min}(J) \|\mathbf{s}\|^{\beta_2 + 1}$. -/
theorem lyapunovVDot_le_neg_beta1_lambdaMin_rpow {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {β1 dMax : ℝ} (hβ1 : 0 < β1) (β2 : ℝ) (ωDDot ωRDot ωB : Vec3) {s d : Vec3}
    (hd : vecNorm d ≤ dMax) (hs : 0 < vecNorm s) :
    lyapunovVDot J s
      (slidingSurfaceDot J ωDDot ωRDot ωB (controlLaw J β1 β2 dMax ωDDot ωRDot ωB s) d) ≤
      -β1 * lambdaMin hJ.1 * vecNorm s ^ (β2 + 1) := by
  rw [lyapunovVDot_controlLaw_eq hJ]
  have hdiss := disturbance_dissipation_nonpos (s := s) hd
  have hray := lambdaMin_mul_vecNorm_le_dotProduct_mulVec_unitVec hJ.1 hs
  have hcoeff_nonneg : 0 ≤ β1 * vecNorm s ^ β2 :=
    mul_nonneg (le_of_lt hβ1) (Real.rpow_nonneg (le_of_lt hs) β2)
  have hterm :
      (β1 * vecNorm s ^ β2) * (lambdaMin hJ.1 * vecNorm s) ≤
        (β1 * vecNorm s ^ β2) * (s ⬝ᵥ (J *ᵥ unitVec s)) :=
    mul_le_mul_of_nonneg_left hray hcoeff_nonneg
  have hrpow :
      (β1 * vecNorm s ^ β2) * (lambdaMin hJ.1 * vecNorm s) =
        β1 * lambdaMin hJ.1 * vecNorm s ^ (β2 + 1) := by
    rw [Real.rpow_add_one (ne_of_gt hs) β2]
    ring
  linarith

/-- Strict Lyapunov differential inequality of Eq. (17) line 228 (`AAStemplatev2_0_6.tex:228`):
when $\|\mathbf{d}\| < d_{\max}$ and $\|\mathbf{s}\| > 0$,
$\dot{V} < -\beta_1 \lambda_{\min}(J) \|\mathbf{s}\|^{\beta_2 + 1}$. -/
theorem lyapunovVDot_lt_neg_beta1_lambdaMin_rpow {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {β1 dMax : ℝ} (hβ1 : 0 < β1) (β2 : ℝ) (ωDDot ωRDot ωB : Vec3) {s d : Vec3}
    (hd : vecNorm d < dMax) (hs : 0 < vecNorm s) :
    lyapunovVDot J s
      (slidingSurfaceDot J ωDDot ωRDot ωB (controlLaw J β1 β2 dMax ωDDot ωRDot ωB s) d) <
      -β1 * lambdaMin hJ.1 * vecNorm s ^ (β2 + 1) := by
  rw [lyapunovVDot_controlLaw_eq hJ]
  have hs_ne : s ≠ 0 := (vecNorm_pos_iff s).mp hs
  have hdiss := disturbance_dissipation_neg hd hs_ne
  have hray := lambdaMin_mul_vecNorm_le_dotProduct_mulVec_unitVec hJ.1 hs
  have hcoeff_nonneg : 0 ≤ β1 * vecNorm s ^ β2 :=
    mul_nonneg (le_of_lt hβ1) (Real.rpow_nonneg (le_of_lt hs) β2)
  have hterm :
      (β1 * vecNorm s ^ β2) * (lambdaMin hJ.1 * vecNorm s) ≤
        (β1 * vecNorm s ^ β2) * (s ⬝ᵥ (J *ᵥ unitVec s)) :=
    mul_le_mul_of_nonneg_left hray hcoeff_nonneg
  have hrpow :
      (β1 * vecNorm s ^ β2) * (lambdaMin hJ.1 * vecNorm s) =
        β1 * lambdaMin hJ.1 * vecNorm s ^ (β2 + 1) := by
    rw [Real.rpow_add_one (ne_of_gt hs) β2]
    ring
  linarith

/-- Case-1 discrepancy counterexample to the literal equality
$-\beta_1 \lambda_{\min}(J) s^{\beta_2 + 1} = -\beta_1 \lambda_{\min}(J) V^{(\beta_2 + 1)/2}$
printed on the right-hand side of Eq. (17) line 228 (`AAStemplatev2_0_6.tex:228`):
for $J = \mathrm{diag}(4, 4, 4)$, $\beta_1 = 1$, $\beta_2 = 1/2$, and $\mathbf{s} = [1, 0, 0]^\top$,
$\|\mathbf{s}\| = 1$ whereas $V(\mathbf{s}) = 2$, so the two expressions differ. -/
theorem eq17_rhs_equality_counterexample :
    ∃ (J : Matrix (Fin 3) (Fin 3) ℝ) (hJ : J.PosDef) (β1 β2 : ℝ) (s : Vec3),
      0 < β1 ∧ 0 < β2 ∧ β2 < 1 ∧ 0 < vecNorm s ∧
        -β1 * lambdaMin hJ.1 * vecNorm s ^ (β2 + 1) ≠
          -β1 * lambdaMin hJ.1 * (lyapunovV J s) ^ ((β2 + 1) / 2) := by
  let J : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4, 4, 4]
  have hJ : J.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ (fun x hx => ?_)
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · have hpos : 0 < x ⬝ᵥ x := dotProduct_self_pos hx
      have hJx : star x ⬝ᵥ (J *ᵥ x) = 4 * (x ⬝ᵥ x) := by
        simp only [J, star, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
        norm_num
        ring
      linarith
  let s : Vec3 := ![1, 0, 0]
  refine ⟨J, hJ, 1, 1 / 2, s, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hss : s ⬝ᵥ s = 1 := by
      simp [s, dotProduct, Fin.sum_univ_three]
    rw [vecNorm_def, hss, Real.sqrt_one]
    norm_num
  · have hss : s ⬝ᵥ s = 1 := by
      simp [s, dotProduct, Fin.sum_univ_three]
    have hnorm : vecNorm s = 1 := by
      rw [vecNorm_def, hss, Real.sqrt_one]
    have hV : lyapunovV J s = 2 := by
      simp [lyapunovV_def, J, s, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
      norm_num
    rw [hnorm, hV, Real.one_rpow]
    intro heq
    have hlam_ne : -1 * lambdaMin hJ.1 ≠ 0 := by
      linarith [lambdaMin_pos hJ]
    have hpow_eq : (1 : ℝ) = (2 : ℝ) ^ (((1 / 2 : ℝ) + 1) / 2) :=
      mul_left_cancel₀ hlam_ne heq
    have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ (((1 / 2 : ℝ) + 1) / 2) := by
      exact Real.one_lt_rpow (by norm_num) (by norm_num)
    linarith

/-- First sharp repair of Eq. (17) line 228 (`AAStemplatev2_0_6.tex:228`):
using $V(\mathbf{s}) \le \frac{1}{2}\lambda_{\max}(J)\|\mathbf{s}\|^2$, one obtains
$\dot{V} \le -\beta_1 \lambda_{\min}(J) (2 / \lambda_{\max}(J))^{(\beta_2 + 1)/2}
V^{(\beta_2 + 1)/2}$. -/
theorem lyapunovVDot_le_neg_const_rpow_V {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {β1 β2 dMax : ℝ} (hβ1 : 0 < β1) (hβ2 : -1 < β2) (ωDDot ωRDot ωB : Vec3) {s d : Vec3}
    (hd : vecNorm d ≤ dMax) (hs : 0 < vecNorm s) :
    lyapunovVDot J s
      (slidingSurfaceDot J ωDDot ωRDot ωB (controlLaw J β1 β2 dMax ωDDot ωRDot ωB s) d) ≤
      -β1 * lambdaMin hJ.1 * (2 / lambdaMax hJ.1) ^ ((β2 + 1) / 2) *
        (lyapunovV J s) ^ ((β2 + 1) / 2) := by
  have hstep1 := lyapunovVDot_le_neg_beta1_lambdaMin_rpow hJ hβ1 β2 ωDDot ωRDot ωB hd hs
  have hup := lyapunovV_upper_bound hJ.1 s
  have hlamMax : 0 < lambdaMax hJ.1 := lambdaMax_pos hJ
  have hV_nonneg : 0 ≤ lyapunovV J s := lyapunovV_nonneg hJ s
  have h2lam_nonneg : 0 ≤ 2 / lambdaMax hJ.1 := div_nonneg (by norm_num) (le_of_lt hlamMax)
  have hsq_bound : (2 / lambdaMax hJ.1) * lyapunovV J s ≤ vecNorm s ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlamMax]
    linarith
  have hexp_nonneg : 0 ≤ (β2 + 1) / 2 := by linarith
  have hrpow_le :
      ((2 / lambdaMax hJ.1) * lyapunovV J s) ^ ((β2 + 1) / 2) ≤
        (vecNorm s ^ 2) ^ ((β2 + 1) / 2) :=
    Real.rpow_le_rpow (mul_nonneg h2lam_nonneg hV_nonneg) hsq_bound hexp_nonneg
  have hrhs_eq : (vecNorm s ^ 2) ^ ((β2 + 1) / 2) = vecNorm s ^ (β2 + 1) := by
    rw [← Real.rpow_natCast (vecNorm s) 2, ← Real.rpow_mul (le_of_lt hs)]
    ring_nf
  rw [hrhs_eq, Real.mul_rpow h2lam_nonneg hV_nonneg] at hrpow_le
  have hcoeff_neg : 0 ≤ β1 * lambdaMin hJ.1 :=
    mul_nonneg (le_of_lt hβ1) (le_of_lt (lambdaMin_pos hJ))
  have hmul := mul_le_mul_of_nonneg_left hrpow_le hcoeff_neg
  linarith

/-- Second sharp repair of Eq. (17) line 228 (`AAStemplatev2_0_6.tex:228`):
substituting $\mathbf{s}^\top J \hat{\mathbf{s}} = 2V / \|\mathbf{s}\|$ directly and bounding
$\|\mathbf{s}\|^{1 - \beta_2}$ via $V \ge \frac{1}{2}\lambda_{\min}(J)\|\mathbf{s}\|^2$ for
$\beta_2 < 1$ yields the tighter bound
$\dot{V} \le -\beta_1 2^{(\beta_2 + 1)/2} \lambda_{\min}(J)^{(1 - \beta_2)/2}
V^{(\beta_2 + 1)/2}$. -/
theorem lyapunovVDot_le_neg_sharp_rpow_V {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {β1 β2 dMax : ℝ} (hβ1 : 0 < β1) (hβ2_lt : β2 < 1) (ωDDot ωRDot ωB : Vec3) {s d : Vec3}
    (hd : vecNorm d ≤ dMax) (hs : 0 < vecNorm s) :
    lyapunovVDot J s
      (slidingSurfaceDot J ωDDot ωRDot ωB (controlLaw J β1 β2 dMax ωDDot ωRDot ωB s) d) ≤
      -β1 * (2 : ℝ) ^ ((β2 + 1) / 2) * (lambdaMin hJ.1) ^ ((1 - β2) / 2) *
        (lyapunovV J s) ^ ((β2 + 1) / 2) := by
  rw [lyapunovVDot_controlLaw_eq hJ, dotProduct_mulVec_unitVec_eq hs]
  have hdiss := disturbance_dissipation_nonpos (s := s) hd
  have hlamMin : 0 < lambdaMin hJ.1 := lambdaMin_pos hJ
  have hs_ne : s ≠ 0 := (vecNorm_pos_iff s).mp hs
  have hV_pos : 0 < lyapunovV J s := lyapunovV_pos_of_ne_zero hJ hs_ne
  have hlow := lyapunovV_lower_bound hJ.1 s
  have hsq_le : vecNorm s ^ 2 ≤ 2 * lyapunovV J s / lambdaMin hJ.1 := by
    rw [le_div_iff₀ hlamMin]
    linarith
  have hexp_nonneg : 0 ≤ (1 - β2) / 2 := by linarith
  have hrpow_le :
      (vecNorm s ^ 2) ^ ((1 - β2) / 2) ≤
        (2 * lyapunovV J s / lambdaMin hJ.1) ^ ((1 - β2) / 2) :=
    Real.rpow_le_rpow (sq_nonneg _) hsq_le hexp_nonneg
  have hlhs_eq : (vecNorm s ^ 2) ^ ((1 - β2) / 2) = vecNorm s ^ (1 - β2) := by
    rw [← Real.rpow_natCast (vecNorm s) 2, ← Real.rpow_mul (le_of_lt hs)]
    ring_nf
  rw [hlhs_eq] at hrpow_le
  have hs_rpow_pos : 0 < vecNorm s ^ (1 - β2) := Real.rpow_pos_of_pos hs _
  have hterm_eq :
      (β1 * vecNorm s ^ β2) * (2 * lyapunovV J s / vecNorm s) =
        2 * β1 * lyapunovV J s / vecNorm s ^ (1 - β2) := by
    rw [Real.rpow_sub hs, Real.rpow_one]
    field_simp [ne_of_gt hs, ne_of_gt (Real.rpow_pos_of_pos hs β2)]
  have hdiv_ge :
      2 * β1 * lyapunovV J s / (2 * lyapunovV J s / lambdaMin hJ.1) ^ ((1 - β2) / 2) ≤
        2 * β1 * lyapunovV J s / vecNorm s ^ (1 - β2) :=
    div_le_div_of_nonneg_left (by positivity) hs_rpow_pos hrpow_le
  have h2_pow : (2 : ℝ) / (2 : ℝ) ^ ((1 - β2) / 2) = (2 : ℝ) ^ ((β2 + 1) / 2) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos h2pos _)), ← Real.rpow_add h2pos]
    have hexp : (β2 + 1) / 2 + (1 - β2) / 2 = (1 : ℝ) := by ring
    rw [hexp, Real.rpow_one]
  have hV_pow :
      lyapunovV J s / (lyapunovV J s) ^ ((1 - β2) / 2) =
        (lyapunovV J s) ^ ((β2 + 1) / 2) := by
    rw [div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hV_pos _)), ← Real.rpow_add hV_pos]
    have hexp : (β2 + 1) / 2 + (1 - β2) / 2 = (1 : ℝ) := by ring
    rw [hexp, Real.rpow_one]
  have halg :
      2 * β1 * lyapunovV J s / (2 * lyapunovV J s / lambdaMin hJ.1) ^ ((1 - β2) / 2) =
        β1 * (2 : ℝ) ^ ((β2 + 1) / 2) * (lambdaMin hJ.1) ^ ((1 - β2) / 2) *
          (lyapunovV J s) ^ ((β2 + 1) / 2) := by
    rw [Real.div_rpow (by positivity) (le_of_lt hlamMin),
      Real.mul_rpow (by norm_num) (le_of_lt hV_pos), div_div_eq_mul_div]
    calc
      2 * β1 * lyapunovV J s * (lambdaMin hJ.1) ^ ((1 - β2) / 2) /
          ((2 : ℝ) ^ ((1 - β2) / 2) * (lyapunovV J s) ^ ((1 - β2) / 2)) =
          β1 * ((2 : ℝ) / (2 : ℝ) ^ ((1 - β2) / 2)) *
            (lyapunovV J s / (lyapunovV J s) ^ ((1 - β2) / 2)) *
            (lambdaMin hJ.1) ^ ((1 - β2) / 2) := by ring
      _ = β1 * (2 : ℝ) ^ ((β2 + 1) / 2) * (lambdaMin hJ.1) ^ ((1 - β2) / 2) *
            (lyapunovV J s) ^ ((β2 + 1) / 2) := by
        rw [h2_pow, hV_pow]
        ring
  linarith

/-! ## Section 2.3: Proposition 1 (Finite-Time Convergence to the Sliding Manifold) -/

/-- Chain-rule differential inequality for Proposition 1 (`AAStemplatev2_0_6.tex:214-231`):
if $\dot{V}(t) \le -c V(t)^{(\beta_2 + 1)/2}$ with $V(t) > 0$ and $\beta_2 < 1$, then
$W(\tau) = V(\tau)^{(1 - \beta_2)/2}$ is differentiable at $t$ and its derivative satisfies
$\dot{W}(t) \le -\frac{1 - \beta_2}{2} c$. -/
theorem hasDerivAt_lyapunov_rpow {V : ℝ → ℝ} {t VDot c β2 : ℝ}
    (hV : HasDerivAt V VDot t) (hVpos : 0 < V t) (hβ2_lt : β2 < 1)
    (hVDot : VDot ≤ -c * (V t) ^ ((β2 + 1) / 2)) :
    HasDerivAt (fun τ => (V τ) ^ ((1 - β2) / 2))
      (VDot * ((1 - β2) / 2) * (V t) ^ (((1 - β2) / 2) - 1)) t ∧
      VDot * ((1 - β2) / 2) * (V t) ^ (((1 - β2) / 2) - 1) ≤ -((1 - β2) / 2) * c := by
  refine ⟨hV.rpow_const (Or.inl (ne_of_gt hVpos)), ?_⟩
  have hexp_pos : 0 < (1 - β2) / 2 := by linarith
  have hrpow_pos : 0 < (V t) ^ (((1 - β2) / 2) - 1) := Real.rpow_pos_of_pos hVpos _
  have hfactor_nonneg : 0 ≤ ((1 - β2) / 2) * (V t) ^ (((1 - β2) / 2) - 1) :=
    mul_nonneg (le_of_lt hexp_pos) (le_of_lt hrpow_pos)
  have hmul := mul_le_mul_of_nonneg_right hVDot hfactor_nonneg
  have hcancel :
      (V t) ^ ((β2 + 1) / 2) * (V t) ^ (((1 - β2) / 2) - 1) = 1 := by
    rw [← Real.rpow_add hVpos]
    have hz : (β2 + 1) / 2 + (((1 - β2) / 2) - 1) = (0 : ℝ) := by ring
    rw [hz, Real.rpow_zero]
  calc
    VDot * ((1 - β2) / 2) * (V t) ^ (((1 - β2) / 2) - 1) =
        VDot * (((1 - β2) / 2) * (V t) ^ (((1 - β2) / 2) - 1)) := by ring
    _ ≤ (-c * (V t) ^ ((β2 + 1) / 2)) * (((1 - β2) / 2) * (V t) ^ (((1 - β2) / 2) - 1)) := hmul
    _ = -((1 - β2) / 2) * c * ((V t) ^ ((β2 + 1) / 2) * (V t) ^ (((1 - β2) / 2) - 1)) := by ring
    _ = -((1 - β2) / 2) * c := by rw [hcancel, mul_one]

/-- Integrated finite-time decay inequality for Proposition 1 (`AAStemplatev2_0_6.tex:214-231`):
if $V : \mathbb{R} \to \mathbb{R}$ is continuous on $[0, t]$, positive on $[0, t)$, and satisfies
$\dot{V}(\tau) \le -c V(\tau)^{(\beta_2 + 1)/2}$ on $[0, t)$ with $\beta_2 < 1$, then for all
$\tau \in [0, t]$,
$V(\tau)^{(1 - \beta_2)/2} \le V(0)^{(1 - \beta_2)/2} - \frac{1 - \beta_2}{2} c \tau$. -/
theorem proposition_1_rpow_trajectory_le {V VDot : ℝ → ℝ} {t c β2 : ℝ}
    (hβ2_lt : β2 < 1) (hV_cont : ContinuousOn V (Icc 0 t))
    (hV_deriv : ∀ τ ∈ Ico 0 t, HasDerivAt V (VDot τ) τ)
    (hV_pos : ∀ τ ∈ Ico 0 t, 0 < V τ)
    (hVDot : ∀ τ ∈ Ico 0 t, VDot τ ≤ -c * (V τ) ^ ((β2 + 1) / 2)) :
    ∀ τ ∈ Icc 0 t,
      (V τ) ^ ((1 - β2) / 2) ≤ (V 0) ^ ((1 - β2) / 2) - ((1 - β2) / 2) * c * τ := by
  let W : ℝ → ℝ := fun τ => (V τ) ^ ((1 - β2) / 2)
  let W' : ℝ → ℝ := fun τ => VDot τ * ((1 - β2) / 2) * (V τ) ^ (((1 - β2) / 2) - 1)
  let B : ℝ → ℝ := fun τ => (V 0) ^ ((1 - β2) / 2) - ((1 - β2) / 2) * c * τ
  let B' : ℝ → ℝ := fun _ => -((1 - β2) / 2) * c
  have hexp_nonneg : 0 ≤ (1 - β2) / 2 := by linarith
  have hW_cont : ContinuousOn W (Icc 0 t) :=
    (continuous_id.rpow_const (fun _ => Or.inr hexp_nonneg)).comp_continuousOn hV_cont
  have hW_deriv : ∀ τ ∈ Ico 0 t, HasDerivWithinAt W (W' τ) (Ici τ) τ := by
    intro τ hτ
    exact (hasDerivAt_lyapunov_rpow (hV_deriv τ hτ) (hV_pos τ hτ) hβ2_lt
      (hVDot τ hτ)).1.hasDerivWithinAt
  have hB_deriv : ∀ τ, HasDerivAt B (B' τ) τ := by
    intro τ
    have hd : HasDerivAt (fun x : ℝ => ((1 - β2) / 2 * c) * x) (((1 - β2) / 2) * c * 1) τ :=
      (hasDerivAt_id τ).const_mul (((1 - β2) / 2) * c)
    convert hd.const_sub ((V 0) ^ ((1 - β2) / 2)) using 1
    ring
  have hB_cont : ContinuousOn B (Icc 0 t) :=
    fun τ _ => (hB_deriv τ).continuousAt.continuousWithinAt
  have hB'_within : ∀ τ ∈ Ico 0 t, HasDerivWithinAt B (B' τ) (Ici τ) τ :=
    fun τ _ => (hB_deriv τ).hasDerivWithinAt
  have hbound : ∀ τ ∈ Ico 0 t, W' τ ≤ B' τ := by
    intro τ hτ
    exact (hasDerivAt_lyapunov_rpow (hV_deriv τ hτ) (hV_pos τ hτ) hβ2_lt (hVDot τ hτ)).2
  have h0 : W 0 ≤ B 0 := by simp [W, B]
  exact image_le_of_deriv_right_le_deriv_boundary hW_cont hW_deriv h0 hB_cont hB'_within hbound

/-- Finite-time settling bound for Proposition 1 (`AAStemplatev2_0_6.tex:214-231`):
if $W(t) = V(t)^{(1 - \beta_2)/2} \ge 0$ satisfies
$W(t) \le W(0) - \frac{1 - \beta_2}{2} c t$ with $0 < \beta_2 < 1$ and $c > 0$, then
$t \le \frac{2}{c(1 - \beta_2)} V(0)^{(1 - \beta_2)/2}$, and at the settling time bound
$T = \frac{2}{c(1 - \beta_2)} V(0)^{(1 - \beta_2)/2}$ one has $V(T) = 0$. -/
theorem proposition_1_finite_time_bound {V0 Vt t c β2 : ℝ}
    (hc : 0 < c) (hβ2_lt : β2 < 1) (hVt_nonneg : 0 ≤ Vt)
    (hdecay : Vt ^ ((1 - β2) / 2) ≤ V0 ^ ((1 - β2) / 2) - ((1 - β2) / 2) * c * t) :
    t ≤ 2 / (c * (1 - β2)) * V0 ^ ((1 - β2) / 2) ∧
      (t = 2 / (c * (1 - β2)) * V0 ^ ((1 - β2) / 2) → Vt = 0) := by
  have hexp_pos : 0 < (1 - β2) / 2 := by linarith
  have hrate_pos : 0 < ((1 - β2) / 2) * c := mul_pos hexp_pos hc
  have hWt_nonneg : 0 ≤ Vt ^ ((1 - β2) / 2) := Real.rpow_nonneg hVt_nonneg _
  constructor
  · have hmul_le : (((1 - β2) / 2) * c) * t ≤ V0 ^ ((1 - β2) / 2) := by linarith
    rw [← le_div_iff₀' hrate_pos] at hmul_le
    calc
      t ≤ V0 ^ ((1 - β2) / 2) / (((1 - β2) / 2) * c) := hmul_le
      _ = 2 / (c * (1 - β2)) * V0 ^ ((1 - β2) / 2) := by
        have hc_ne : c ≠ 0 := ne_of_gt hc
        have h1_ne : 1 - β2 ≠ 0 := by linarith
        field_simp [hc_ne, h1_ne]
  · intro ht
    have hrhs_zero : V0 ^ ((1 - β2) / 2) - ((1 - β2) / 2) * c * t = 0 := by
      rw [ht]
      have hc_ne : c ≠ 0 := ne_of_gt hc
      have h1_ne : 1 - β2 ≠ 0 := by linarith
      field_simp [hc_ne, h1_ne]
      ring
    have hWt_zero : Vt ^ ((1 - β2) / 2) = 0 :=
      le_antisymm (hrhs_zero ▸ hdecay) hWt_nonneg
    exact (Real.rpow_eq_zero hVt_nonneg (ne_of_gt hexp_pos)).mp hWt_zero

/-- Abstract finite-time Lyapunov comparison lemma (`AAStemplatev2_0_6.tex:214-231`):
for $\beta_2 < 1$ and decay rate $c > 0$, any continuous sliding trajectory
$\mathbf{s} : \mathbb{R} \to \mathbb{R}^3$ whose Lyapunov function
$V(\tau) = \frac{1}{2}\mathbf{s}(\tau)^\top J \mathbf{s}(\tau)$ satisfies
$\dot{V}(\tau) \le -c V(\tau)^{(\beta_2 + 1)/2}$ while $\mathbf{s}(\tau) \neq 0$ on $[0, T)$
satisfies $T \le \frac{2}{c(1 - \beta_2)} V(0)^{(1 - \beta_2)/2}$ and vanishes at the endpoint
when equality holds. -/
theorem lyapunov_rpow_finite_time_convergence {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {s : ℝ → Vec3} {VDot : ℝ → ℝ} {T c β2 : ℝ}
    (hc : 0 < c) (hβ2_lt : β2 < 1)
    (hV_cont : ContinuousOn (fun τ => lyapunovV J (s τ)) (Icc 0 T))
    (hV_deriv : ∀ τ ∈ Ico 0 T, HasDerivAt (fun τ => lyapunovV J (s τ)) (VDot τ) τ)
    (hs_ne : ∀ τ ∈ Ico 0 T, s τ ≠ 0)
    (hVDot : ∀ τ ∈ Ico 0 T, VDot τ ≤ -c * (lyapunovV J (s τ)) ^ ((β2 + 1) / 2))
    (hT_nonneg : 0 ≤ T) :
    T ≤ 2 / (c * (1 - β2)) * (lyapunovV J (s 0)) ^ ((1 - β2) / 2) ∧
      (T = 2 / (c * (1 - β2)) * (lyapunovV J (s 0)) ^ ((1 - β2) / 2) → s T = 0) := by
  have hV_pos : ∀ τ ∈ Ico 0 T, 0 < lyapunovV J (s τ) :=
    fun τ hτ => lyapunovV_pos_of_ne_zero hJ (hs_ne τ hτ)
  have htraj :=
    proposition_1_rpow_trajectory_le hβ2_lt hV_cont hV_deriv hV_pos hVDot T
      (right_mem_Icc.mpr hT_nonneg)
  have hbound :=
    proposition_1_finite_time_bound hc hβ2_lt (lyapunovV_nonneg hJ (s T)) htraj
  refine ⟨hbound.1, fun hT => ?_⟩
  exact (lyapunovV_eq_zero_iff hJ (s T)).mp (hbound.2 hT)

/-- Explicit finite-time settling bound
$T_{\max} = \frac{2}{\beta_1 2^{(\beta_2 + 1)/2} \lambda_{\min}(J)^{(1 - \beta_2)/2} (1 - \beta_2)}
V(\mathbf{s}_0)^{(1 - \beta_2)/2}$ associated with the sharp Lyapunov decay rate of Eq. (17)
and Proposition 1 (`AAStemplatev2_0_6.tex:214-231`). -/
def sharpSettlingTime {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    (β1 β2 : ℝ) (s0 : Vec3) : ℝ :=
  2 / (β1 * (2 : ℝ) ^ ((β2 + 1) / 2) * (lambdaMin hJ) ^ ((1 - β2) / 2) * (1 - β2)) *
    (lyapunovV J s0) ^ ((1 - β2) / 2)

/-- Unfolding lemma for `sharpSettlingTime`. -/
@[simp]
theorem sharpSettlingTime_def {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.IsHermitian)
    (β1 β2 : ℝ) (s0 : Vec3) :
    sharpSettlingTime hJ β1 β2 s0 =
      2 / (β1 * (2 : ℝ) ^ ((β2 + 1) / 2) * (lambdaMin hJ) ^ ((1 - β2) / 2) * (1 - β2)) *
        (lyapunovV J s0) ^ ((1 - β2) / 2) := by rfl

/-- The explicit settling time bound `sharpSettlingTime` is non-negative for positive-definite
$J$, $\beta_1 > 0$, and $\beta_2 < 1$. -/
theorem sharpSettlingTime_nonneg {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {β1 β2 : ℝ} (hβ1 : 0 < β1) (hβ2_lt : β2 < 1) (s0 : Vec3) :
    0 ≤ sharpSettlingTime hJ.1 β1 β2 s0 := by
  rw [sharpSettlingTime_def]
  have hden :
      0 < β1 * (2 : ℝ) ^ ((β2 + 1) / 2) * (lambdaMin hJ.1) ^ ((1 - β2) / 2) * (1 - β2) := by
    refine mul_pos (mul_pos (mul_pos hβ1 (Real.rpow_pos_of_pos (by norm_num) _)) ?_) (by linarith)
    exact Real.rpow_pos_of_pos (lambdaMin_pos hJ) _
  exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hden))
    (Real.rpow_nonneg (lyapunovV_nonneg hJ s0) _)

/-- Closed-loop settling-time bound for Proposition 1 (`AAStemplatev2_0_6.tex:214-231`):
for positive-definite inertia matrix $J$, $\beta_1 > 0$, and $\beta_2 < 1$ (in particular, the
tuning range $0 < \beta_2 < 1$ of Eq. 14), any continuous trajectory $\mathbf{s}$ solving the
closed-loop sliding surface ODE under `controlLaw` with disturbance $\|\mathbf{d}(\tau)\| \le
d_{\max}$ that stays non-zero on $[0, T)$ satisfies $T \le T_{\max}$, and if $T = T_{\max}$ then
$\mathbf{s}(T) = 0$. -/
theorem proposition_1_closed_loop_settling_bound {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {β1 β2 dMax T : ℝ} (hβ1 : 0 < β1) (hβ2_lt : β2 < 1) (hT_nonneg : 0 ≤ T)
    {s ωDDot ωRDot ωB d : ℝ → Vec3}
    (hcont : ContinuousOn s (Icc 0 T))
    (hs_ne : ∀ τ ∈ Ico 0 T, s τ ≠ 0)
    (hd : ∀ τ ∈ Ico 0 T, vecNorm (d τ) ≤ dMax)
    (hode : ∀ τ ∈ Ico 0 T,
      HasDerivAt s
        (slidingSurfaceDot J (ωDDot τ) (ωRDot τ) (ωB τ)
          (controlLaw J β1 β2 dMax (ωDDot τ) (ωRDot τ) (ωB τ) (s τ)) (d τ)) τ) :
    T ≤ sharpSettlingTime hJ.1 β1 β2 (s 0) ∧
      (T = sharpSettlingTime hJ.1 β1 β2 (s 0) → s T = 0) := by
  let c : ℝ := β1 * (2 : ℝ) ^ ((β2 + 1) / 2) * (lambdaMin hJ.1) ^ ((1 - β2) / 2)
  have hc : 0 < c := by
    refine mul_pos (mul_pos hβ1 (Real.rpow_pos_of_pos (by norm_num) _)) ?_
    exact Real.rpow_pos_of_pos (lambdaMin_pos hJ) _
  have hV_cont : ContinuousOn (fun τ => lyapunovV J (s τ)) (Icc 0 T) :=
    (continuous_lyapunovV J).comp_continuousOn hcont
  let sDot : ℝ → Vec3 := fun τ =>
    slidingSurfaceDot J (ωDDot τ) (ωRDot τ) (ωB τ)
      (controlLaw J β1 β2 dMax (ωDDot τ) (ωRDot τ) (ωB τ) (s τ)) (d τ)
  have hV_deriv : ∀ τ ∈ Ico 0 T,
      HasDerivAt (fun x => lyapunovV J (s x)) (lyapunovVDot J (s τ) (sDot τ)) τ :=
    fun τ hτ => hasDerivAt_lyapunovV hJ.1 (hode τ hτ)
  have hVDot : ∀ τ ∈ Ico 0 T,
      lyapunovVDot J (s τ) (sDot τ) ≤ -c * (lyapunovV J (s τ)) ^ ((β2 + 1) / 2) := by
    intro τ hτ
    have hs_pos : 0 < vecNorm (s τ) := (vecNorm_pos_iff (s τ)).mpr (hs_ne τ hτ)
    have hsharp :=
      lyapunovVDot_le_neg_sharp_rpow_V hJ hβ1 hβ2_lt (ωDDot τ) (ωRDot τ) (ωB τ) (hd τ hτ) hs_pos
    simpa only [sDot, c, neg_mul] using hsharp
  have hconv :=
    lyapunov_rpow_finite_time_convergence hJ hc hβ2_lt hV_cont hV_deriv hs_ne hVDot hT_nonneg
  simpa only [sharpSettlingTime_def, c] using hconv

/-- Proposition 1 (`AAStemplatev2_0_6.tex:214-231`):
under the closed-loop finite-time sliding mode control law `controlLaw` of Eq. (14) with
positive-definite inertia matrix $J$, $\beta_1 > 0$, $\beta_2 < 1$ (in particular, $0 < \beta_2 <
1$), and bounded disturbance $\|\mathbf{d}(\tau)\| \le d_{\max}$, every continuous closed-loop
sliding trajectory $\mathbf{s}$ on $[0, T_{\max}]$ reaches the sliding manifold
$\mathbf{s}(t^*) = 0$ at some finite time $t^* \in [0, T_{\max}]$, where
$T_{\max} = \mathrm{sharpSettlingTime}(J, \beta_1, \beta_2, \mathbf{s}(0))$. -/
theorem proposition_1_finite_time_convergence {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : J.PosDef)
    {β1 β2 dMax : ℝ} (hβ1 : 0 < β1) (hβ2_lt : β2 < 1)
    {s ωDDot ωRDot ωB d : ℝ → Vec3}
    (hcont : ContinuousOn s (Icc 0 (sharpSettlingTime hJ.1 β1 β2 (s 0))))
    (hd : ∀ τ ∈ Ico 0 (sharpSettlingTime hJ.1 β1 β2 (s 0)), vecNorm (d τ) ≤ dMax)
    (hode : ∀ τ ∈ Ico 0 (sharpSettlingTime hJ.1 β1 β2 (s 0)), s τ ≠ 0 →
      HasDerivAt s
        (slidingSurfaceDot J (ωDDot τ) (ωRDot τ) (ωB τ)
          (controlLaw J β1 β2 dMax (ωDDot τ) (ωRDot τ) (ωB τ) (s τ)) (d τ)) τ) :
    ∃ tStar ∈ Icc 0 (sharpSettlingTime hJ.1 β1 β2 (s 0)), s tStar = 0 := by
  let Tmax := sharpSettlingTime hJ.1 β1 β2 (s 0)
  have hTmax_nonneg : 0 ≤ Tmax := sharpSettlingTime_nonneg hJ hβ1 hβ2_lt (s 0)
  by_cases h : ∃ τ ∈ Ico 0 Tmax, s τ = 0
  · obtain ⟨τ, hτ, hEq⟩ := h
    exact ⟨τ, Ico_subset_Icc_self hτ, hEq⟩
  · push Not at h
    have hode' : ∀ τ ∈ Ico 0 Tmax,
        HasDerivAt s
          (slidingSurfaceDot J (ωDDot τ) (ωRDot τ) (ωB τ)
            (controlLaw J β1 β2 dMax (ωDDot τ) (ωRDot τ) (ωB τ) (s τ)) (d τ)) τ :=
      fun τ hτ => hode τ hτ (h τ hτ)
    have hbound :=
      proposition_1_closed_loop_settling_bound hJ hβ1 hβ2_lt hTmax_nonneg hcont h hd hode'
    exact ⟨Tmax, right_mem_Icc.mpr hTmax_nonneg, hbound.2 rfl⟩

/-! ## Section 2.3: Remark 3 (Error Kinematics on the Sliding Manifold, Eq. 18) -/

/-- Remark 3, Eq. (18) (`AAStemplatev2_0_6.tex:233-240`):
when the state lies on the sliding manifold $\mathbf{s} = \boldsymbol{\omega}_{\mathcal{D}} +
\boldsymbol{\omega}_R - \boldsymbol{\omega}_{\mathcal{B}} = 0$, the angular velocity error equals
$\boldsymbol{\omega}_e = \boldsymbol{\omega}_{\mathcal{D}} - \boldsymbol{\omega}_{\mathcal{B}} =
-\boldsymbol{\omega}_R$. -/
theorem remark_3_on_sliding_manifold {ωD ωR ωB : Vec3}
    (hs : slidingSurface ωD ωR ωB = 0) :
    errorRate ωD ωB = -ωR := by
  rw [slidingSurface_def] at hs
  rw [errorRate_def]
  ext i
  have hi := congrFun hs i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
  linarith

/-- Remark 3 + Section 2.4 single-axis motion (`AAStemplatev2_0_6.tex:233-260`):
on the sliding manifold $\mathbf{s} = 0$ with eigen-axis regulating rate
$\boldsymbol{\omega}_R = \omega_R \hat{\mathbf{e}}$ (where $\|\mathbf{q}_e\| > 0$), one has
$\boldsymbol{\omega}_e = -\omega_R \hat{\mathbf{e}}$, off-axis error rate
$\boldsymbol{\omega}_{e_\perp} = 0$, and error angle derivative $\dot{\theta}_e = -\omega_R$. -/
theorem remark_3_eigenAxis_regulating {qe : ℍ[ℝ]}
    (hpos : 0 < vecNorm (Quaternion.vecOfQuat qe))
    {ωD ωB : Vec3} {ωR : ℝ}
    (hs : slidingSurface ωD (regulatingRateVec ωR (eigenAxis qe)) ωB = 0) :
    errorRate ωD ωB = (-ωR) • eigenAxis qe ∧
      errorRatePerp (errorRate ωD ωB) (eigenAxis qe) = 0 ∧
      errorAngleDot (errorRate ωD ωB) (eigenAxis qe) = -ωR := by
  have hωe : errorRate ωD ωB = (-ωR) • eigenAxis qe := by
    rw [remark_3_on_sliding_manifold hs, regulatingRateVec_def, neg_smul]
  have he_unit : eigenAxis qe ⬝ᵥ eigenAxis qe = 1 := eigenAxis_dot_self hpos
  refine ⟨hωe, ?_, ?_⟩
  · rw [errorRatePerp_def, hωe, dotProduct_smul, he_unit, smul_eq_mul, mul_one, sub_self]
  · rw [errorAngleDot_def, hωe, smul_dotProduct, he_unit, smul_eq_mul, mul_one]

end Papers.arxiv_2408_09246
