module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianhui Li, Shi Pu, Jianqi Chen, Junfeng
   Wu, "Linear Convergence Analysis of Single-loop Algorithm for Bilevel Optimization via
   Small-gain Theorem", arXiv:2412.00659 (v1), https://arxiv.org/abs/2412.00659. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00659.SystemIQC

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Nonlinear Sector Relocation and Transformed Operator Gain

This module formalizes under standard Lean axioms the sector-relocation matrix transformation $M$
and nonlinear gain bound $\Vert K'\Vert \le 1$ in Section 3.2 of `arXiv:2412.00659v1` (together with
full-modulus strong-convexity variants).

## Main declarations

* Quadratic supply coefficients and matrix $N_0$:
  `iqcCoeffA`, `iqcCoeffB`, `iqcCoeffASharp`, `iqcCoeffBSharp`, `iqcMatrixN0`,
  `inner_iqcMatrixN0_blockJoin`.
* Congruence transformation $M$ and inverse $M^{-1}$:
  `sectorBlockM1`, `sectorBlockM1Inv`, `sectorBlockM2`, `sectorBlockM3`, `sectorBlockM3Inv`,
  `sectorMatrixM`, `sectorMatrixMInv`, `sectorMatrixM_mul_sectorMatrixMInv`,
  `sectorMatrixMInv_mul_sectorMatrixM`, `transpose_sectorMatrixM_mul_iqcMatrixN0_mul_sectorMatrixM`,
  `quadForm_iqcMatrixN0_eq_norm_sq_sub`.
* Sector inequalities, Lemma `nonlinear_gain`, and transformed operator $K'$:
  `iqc_quadForm_le_zero`, `iqc_quadForm_sharp_le_zero`, `nonlinear_gain`, `transformedPhi`,
  `transformedPhi_zero`, `norm_transformedPhi_le_of_iqc`, `norm_transformedPhi_le`,
  `norm_transformedPhi_sharp_le`, `isBoundedCausal_transformedPhi`,
  `operatorGain_transformedPhi_le_one`, `isBoundedCausal_expModified_transformedPhi`,
  `operatorGain_expModified_transformedPhi_le_one`,
  `isBoundedCausal_expModified_transformedPhi_sharp`,
  `operatorGain_expModified_transformedPhi_sharp_le_one`.

## Source correspondence

* `main.tex`, Section 3.2 (`\eqref{equ:lemma_3_4_iqc1}`,
  `\eqref{eqn:linear_transformation_M}`):
  `iqcMatrixN0`, `sectorMatrixM`, `sectorMatrixMInv`,
  `transpose_sectorMatrixM_mul_iqcMatrixN0_mul_sectorMatrixM`, `nonlinear_gain`, `transformedPhi`,
  `operatorGain_transformedPhi_le_one`, `operatorGain_expModified_transformedPhi_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00659

open scoped Matrix InnerProductSpace RealInnerProductSpace

/-! ### Quadratic Supply Matrix $N_0$, Congruence Transformation $M$, and Gain of $K'$ -/

section SectorTransformation

/-- Quadratic supply coefficient $a = \frac{3\mu_f}{8}\lambda_1 -
2\bigl(H_\omega^2 + 2\frac{H_v^2 H^2}{\mu_g^2}\bigr)\lambda_3$. -/
noncomputable def iqcCoeffA (μ_f H_ω H_v μ_g H l₁ l₃ : ℝ) : ℝ :=
  3 * μ_f / 8 * l₁ - 2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * l₃

/-- Defining formula for `iqcCoeffA`. -/
theorem iqcCoeffA_def (μ_f H_ω H_v μ_g H l₁ l₃ : ℝ) :
    iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃ =
      3 * μ_f / 8 * l₁ - 2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * l₃ := rfl

/-- Quadratic supply coefficient $b = -\frac{2H_v^2}{\mu_f}\lambda_1 +
\frac{3\mu_g}{8}\lambda_2 - 4H_v^2\lambda_3 - 2L_g^2\lambda_4$. -/
noncomputable def iqcCoeffB (μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ : ℝ) : ℝ :=
  -(2 * H_v ^ 2 / μ_f) * l₁ + 3 * μ_g / 8 * l₂ - 4 * H_v ^ 2 * l₃ - 2 * L_g ^ 2 * l₄

/-- Defining formula for `iqcCoeffB`. -/
theorem iqcCoeffB_def (μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ : ℝ) :
    iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ =
      -(2 * H_v ^ 2 / μ_f) * l₁ + 3 * μ_g / 8 * l₂ - 4 * H_v ^ 2 * l₃ - 2 * L_g ^ 2 * l₄ := rfl

/-- Full-modulus quadratic supply coefficient $a_{\mathrm{sharp}} = \frac{7\mu_f}{8}\lambda_1 -
2\bigl(H_\omega^2 + 2\frac{H_v^2 H^2}{\mu_g^2}\bigr)\lambda_3$. -/
noncomputable def iqcCoeffASharp (μ_f H_ω H_v μ_g H l₁ l₃ : ℝ) : ℝ :=
  7 * μ_f / 8 * l₁ - 2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * l₃

/-- Defining formula for `iqcCoeffASharp`. -/
theorem iqcCoeffASharp_def (μ_f H_ω H_v μ_g H l₁ l₃ : ℝ) :
    iqcCoeffASharp μ_f H_ω H_v μ_g H l₁ l₃ =
      7 * μ_f / 8 * l₁ - 2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * l₃ := rfl

/-- Full-modulus quadratic supply coefficient $b_{\mathrm{sharp}} = -\frac{2H_v^2}{\mu_f}\lambda_1
+ \frac{7\mu_g}{8}\lambda_2 - 4H_v^2\lambda_3 - 2L_g^2\lambda_4$. -/
noncomputable def iqcCoeffBSharp (μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ : ℝ) : ℝ :=
  -(2 * H_v ^ 2 / μ_f) * l₁ + 7 * μ_g / 8 * l₂ - 4 * H_v ^ 2 * l₃ - 2 * L_g ^ 2 * l₄

/-- Defining formula for `iqcCoeffBSharp`. -/
theorem iqcCoeffBSharp_def (μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ : ℝ) :
    iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄ =
      -(2 * H_v ^ 2 / μ_f) * l₁ + 7 * μ_g / 8 * l₂ - 4 * H_v ^ 2 * l₃ - 2 * L_g ^ 2 * l₄ := rfl

/-- Assemble a `2d × 2d` block matrix from four `d × d` matrices. -/
def block2Matrix {d : ℕ} (P Q R S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < d then
      if hj : (j : ℕ) < d then P ⟨i, hi⟩ ⟨j, hj⟩
      else Q ⟨i, hi⟩ ⟨(j : ℕ) - d, by omega⟩
    else
      if hj : (j : ℕ) < d then R ⟨(i : ℕ) - d, by omega⟩ ⟨j, hj⟩
      else S ⟨(i : ℕ) - d, by omega⟩ ⟨(j : ℕ) - d, by omega⟩

private lemma toEuclideanLin_block2Matrix_blockJoin {d : ℕ}
    (P Q R S : Matrix (Fin d) (Fin d) ℝ) (u v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (block2Matrix P Q R S) (blockJoin u v) =
      blockJoin (Matrix.toEuclideanLin P u + Matrix.toEuclideanLin Q v)
        (Matrix.toEuclideanLin R u + Matrix.toEuclideanLin S v) := by
  ext k
  change ((block2Matrix P Q R S) *ᵥ
      (WithLp.equiv 2 (Fin (d + d) → ℝ) (blockJoin u v))) k = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  simp only [WithLp.equiv_apply, block2Matrix, Matrix.of_apply, blockJoin_apply, PiLp.add_apply]
  split_ifs with hk
  · have hl : (∑ x : Fin d, P ⟨k, hk⟩ x * u x) = (Matrix.toEuclideanLin P u) ⟨k, hk⟩ := by
      change _ = (P *ᵥ (WithLp.equiv 2 (Fin d → ℝ) u)) ⟨k, hk⟩; rfl
    have hr : (∑ x : Fin d, Q ⟨k, hk⟩ x * v x) = (Matrix.toEuclideanLin Q v) ⟨k, hk⟩ := by
      change _ = (Q *ᵥ (WithLp.equiv 2 (Fin d → ℝ) v)) ⟨k, hk⟩; rfl
    simp [hl, hr]
  · have hl : (∑ x : Fin d, R ⟨(k : ℕ) - d, by omega⟩ x * u x) =
        (Matrix.toEuclideanLin R u) ⟨(k : ℕ) - d, by omega⟩ := by
      change _ = (R *ᵥ (WithLp.equiv 2 (Fin d → ℝ) u)) ⟨(k : ℕ) - d, by omega⟩; rfl
    have hr : (∑ x : Fin d, S ⟨(k : ℕ) - d, by omega⟩ x * v x) =
        (Matrix.toEuclideanLin S v) ⟨(k : ℕ) - d, by omega⟩ := by
      change _ = (S *ᵥ (WithLp.equiv 2 (Fin d → ℝ) v)) ⟨(k : ℕ) - d, by omega⟩; rfl
    simp [hl, hr]

private lemma block2Matrix_transpose {d : ℕ} (P Q R S : Matrix (Fin d) (Fin d) ℝ) :
    (block2Matrix P Q R S)ᵀ = block2Matrix Pᵀ Rᵀ Qᵀ Sᵀ := by
  ext i j; simp only [Matrix.transpose_apply, block2Matrix, Matrix.of_apply]
  split_ifs <;> rfl

private lemma block2Matrix_mul {d : ℕ} (P₁ Q₁ R₁ S₁ P₂ Q₂ R₂ S₂ : Matrix (Fin d) (Fin d) ℝ) :
    block2Matrix P₁ Q₁ R₁ S₁ * block2Matrix P₂ Q₂ R₂ S₂ =
      block2Matrix (P₁ * P₂ + Q₁ * R₂) (P₁ * Q₂ + Q₁ * S₂)
        (R₁ * P₂ + S₁ * R₂) (R₁ * Q₂ + S₁ * S₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [block2Matrix, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply]
  split_ifs <;> simp

private lemma twoBlockDiagMat_transpose (m n : ℕ) (c₁ c₂ : ℝ) :
    (twoBlockDiagMat m n c₁ c₂)ᵀ = twoBlockDiagMat m n c₁ c₂ := by
  simp [twoBlockDiagMat_def]

private lemma toEuclideanLin_mul_apply {p q r : ℕ}
    (A : Matrix (Fin p) (Fin q) ℝ) (B : Matrix (Fin q) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  ext i
  change ((A * B) *ᵥ (WithLp.equiv 2 (Fin r → ℝ) v)) i =
    (A *ᵥ (WithLp.equiv 2 (Fin q → ℝ) (Matrix.toEuclideanLin B v))) i
  exact congrFun (Matrix.mulVec_mulVec (WithLp.equiv 2 (Fin r → ℝ) v) A B).symm i

private lemma toEuclideanLin_one_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  ext i
  change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (WithLp.equiv 2 (Fin d → ℝ) v)) i = v i
  simp

private lemma toEuclideanLin_inner_left_apply {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin q)) (y : EuclideanSpace ℝ (Fin p)) :
    ⟪Matrix.toEuclideanLin M x, y⟫_ℝ = ⟪x, Matrix.toEuclideanLin Mᵀ y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  change ∑ i : Fin p, y i * (M *ᵥ (WithLp.equiv 2 (Fin q → ℝ) x)) i =
    ∑ j : Fin q, (Mᵀ *ᵥ (WithLp.equiv 2 (Fin p → ℝ) y)) j * x j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul,
    WithLp.equiv_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  change y i * (M i j * x j) = M i j * y i * x j
  ring

/-- Quadratic supply matrix $N_0 \in \mathbb{R}^{2(m+n) \times 2(m+n)}$ with block entries
$\mathrm{diag}(a I_m, b I_n)$, $-\mathrm{diag}(\frac{\lambda_1}{2} I_m, \frac{\lambda_2}{2} I_n)$,
and $\mathrm{diag}(\frac{\lambda_3}{3} I_m, \lambda_4 I_n)$. -/
noncomputable def iqcMatrixN0 (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ) :
    Matrix (Fin ((m + n) + (m + n))) (Fin ((m + n) + (m + n))) ℝ :=
  block2Matrix
    (twoBlockDiagMat m n a b)
    (twoBlockDiagMat m n (-(l₁ / 2)) (-(l₂ / 2)))
    (twoBlockDiagMat m n (-(l₁ / 2)) (-(l₂ / 2)))
    (twoBlockDiagMat m n (l₃ / 3) l₄)

/-- Defining formula for `iqcMatrixN0`. -/
theorem iqcMatrixN0_def (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ) :
    iqcMatrixN0 m n a b l₁ l₂ l₃ l₄ =
      block2Matrix
        (twoBlockDiagMat m n a b)
        (twoBlockDiagMat m n (-(l₁ / 2)) (-(l₂ / 2)))
        (twoBlockDiagMat m n (-(l₁ / 2)) (-(l₂ / 2)))
        (twoBlockDiagMat m n (l₃ / 3) l₄) := rfl

/-- Quadratic form evaluation of `iqcMatrixN0` on `blockJoin x u`. -/
theorem inner_iqcMatrixN0_blockJoin (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ)
    (x u : EuclideanSpace ℝ (Fin (m + n))) :
    ⟪blockJoin x u, Matrix.toEuclideanLin (iqcMatrixN0 m n a b l₁ l₂ l₃ l₄) (blockJoin x u)⟫_ℝ =
      a * ‖blockFst x‖ ^ 2 + b * ‖blockSnd x‖ ^ 2 -
        l₁ * ⟪blockFst x, blockFst u⟫_ℝ - l₂ * ⟪blockSnd x, blockSnd u⟫_ℝ +
        (l₃ / 3) * ‖blockFst u‖ ^ 2 + l₄ * ‖blockSnd u‖ ^ 2 := by
  have hx : x = blockJoin (blockFst x) (blockSnd x) := (blockJoin_blockFst_blockSnd x).symm
  have hu : u = blockJoin (blockFst u) (blockSnd u) := (blockJoin_blockFst_blockSnd u).symm
  rw [iqcMatrixN0_def, toEuclideanLin_block2Matrix_blockJoin, inner_blockJoin]
  conv_lhs =>
    rw [hx, hu, toEuclideanLin_twoBlockDiagMat_blockJoin, toEuclideanLin_twoBlockDiagMat_blockJoin,
      toEuclideanLin_twoBlockDiagMat_blockJoin, toEuclideanLin_twoBlockDiagMat_blockJoin]
  rw [inner_add_right, inner_add_right, inner_blockJoin, inner_blockJoin,
    inner_blockJoin, inner_blockJoin]
  simp only [inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm (blockFst u) (blockFst x), real_inner_comm (blockSnd u) (blockSnd x)]
  ring

/-- Top-left block $M_1 = \mathrm{diag}\bigl(\bigl(\frac{3\lambda_1^2}{4\lambda_3} -
a\bigr)^{-1/2} I_m, \bigl(\frac{\lambda_2^2}{4\lambda_4} - b\bigr)^{-1/2} I_n\bigr)$ of $M$. -/
noncomputable def sectorBlockM1 (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  twoBlockDiagMat m n
    (1 / Real.sqrt (3 * l₁ ^ 2 / (4 * l₃) - a))
    (1 / Real.sqrt (l₂ ^ 2 / (4 * l₄) - b))

/-- Inverse of `sectorBlockM1`. -/
noncomputable def sectorBlockM1Inv (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  twoBlockDiagMat m n
    (Real.sqrt (3 * l₁ ^ 2 / (4 * l₃) - a))
    (Real.sqrt (l₂ ^ 2 / (4 * l₄) - b))

/-- Bottom-left block $M_2$ of $M$. -/
noncomputable def sectorBlockM2 (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  twoBlockDiagMat m n
    ((3 * l₁ / (2 * l₃)) * (1 / Real.sqrt (3 * l₁ ^ 2 / (4 * l₃) - a)))
    ((l₂ / (2 * l₄)) * (1 / Real.sqrt (l₂ ^ 2 / (4 * l₄) - b)))

/-- Bottom-right block $M_3 = \mathrm{diag}(\sqrt{3 / \lambda_3} I_m, \lambda_4^{-1/2} I_n)$
of $M$. -/
noncomputable def sectorBlockM3 (m n : ℕ) (l₃ l₄ : ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  twoBlockDiagMat m n (Real.sqrt (3 / l₃)) (1 / Real.sqrt l₄)

/-- Inverse of `sectorBlockM3`. -/
noncomputable def sectorBlockM3Inv (m n : ℕ) (l₃ l₄ : ℝ) :
    Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
  twoBlockDiagMat m n (Real.sqrt (l₃ / 3)) (Real.sqrt l₄)

/-- Congruence transformation matrix $M = \begin{bmatrix} M_1 & 0 \\ M_2 & M_3 \end{bmatrix}$ on
$\mathbb{R}^{2(m+n)}$. -/
noncomputable def sectorMatrixM (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ) :
    Matrix (Fin ((m + n) + (m + n))) (Fin ((m + n) + (m + n))) ℝ :=
  block2Matrix
    (sectorBlockM1 m n a b l₁ l₂ l₃ l₄)
    0
    (sectorBlockM2 m n a b l₁ l₂ l₃ l₄)
    (sectorBlockM3 m n l₃ l₄)

/-- Inverse matrix $M^{-1} = \begin{bmatrix} M_1^{-1} & 0 \\ -M_3^{-1} M_2 M_1^{-1} &
M_3^{-1} \end{bmatrix}$ on $\mathbb{R}^{2(m+n)}$. -/
noncomputable def sectorMatrixMInv (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ) :
    Matrix (Fin ((m + n) + (m + n))) (Fin ((m + n) + (m + n))) ℝ :=
  block2Matrix
    (sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄)
    0
    (-(sectorBlockM3Inv m n l₃ l₄ * sectorBlockM2 m n a b l₁ l₂ l₃ l₄ *
      sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄))
    (sectorBlockM3Inv m n l₃ l₄)

theorem sectorBlockM1_def (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ) :
    sectorBlockM1 m n a b l₁ l₂ l₃ l₄ =
      twoBlockDiagMat m n (1 / Real.sqrt (3 * l₁ ^ 2 / (4 * l₃) - a))
        (1 / Real.sqrt (l₂ ^ 2 / (4 * l₄) - b)) := rfl

theorem sectorBlockM1Inv_def (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ) :
    sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄ =
      twoBlockDiagMat m n (Real.sqrt (3 * l₁ ^ 2 / (4 * l₃) - a))
        (Real.sqrt (l₂ ^ 2 / (4 * l₄) - b)) := rfl

theorem sectorBlockM2_def (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ) :
    sectorBlockM2 m n a b l₁ l₂ l₃ l₄ =
      twoBlockDiagMat m n
        ((3 * l₁ / (2 * l₃)) * (1 / Real.sqrt (3 * l₁ ^ 2 / (4 * l₃) - a)))
        ((l₂ / (2 * l₄)) * (1 / Real.sqrt (l₂ ^ 2 / (4 * l₄) - b))) := rfl

theorem sectorBlockM3_def (m n : ℕ) (l₃ l₄ : ℝ) :
    sectorBlockM3 m n l₃ l₄ =
      twoBlockDiagMat m n (Real.sqrt (3 / l₃)) (1 / Real.sqrt l₄) := rfl

theorem sectorBlockM3Inv_def (m n : ℕ) (l₃ l₄ : ℝ) :
    sectorBlockM3Inv m n l₃ l₄ =
      twoBlockDiagMat m n (Real.sqrt (l₃ / 3)) (Real.sqrt l₄) := rfl

theorem sectorMatrixM_def (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ) :
    sectorMatrixM m n a b l₁ l₂ l₃ l₄ =
      block2Matrix
        (sectorBlockM1 m n a b l₁ l₂ l₃ l₄)
        0
        (sectorBlockM2 m n a b l₁ l₂ l₃ l₄)
        (sectorBlockM3 m n l₃ l₄) := rfl

theorem sectorMatrixMInv_def (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ) :
    sectorMatrixMInv m n a b l₁ l₂ l₃ l₄ =
      block2Matrix
        (sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄)
        0
        (-(sectorBlockM3Inv m n l₃ l₄ * sectorBlockM2 m n a b l₁ l₂ l₃ l₄ *
          sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄))
        (sectorBlockM3Inv m n l₃ l₄) := rfl

/-- Right-inverse identity `sectorBlockM1 * sectorBlockM1Inv = 1`. -/
theorem sectorBlockM1_mul_inv (m n : ℕ) {a b l₁ l₂ l₃ l₄ : ℝ}
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄)) :
    sectorBlockM1 m n a b l₁ l₂ l₃ l₄ * sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄ = 1 := by
  have ha_pos : 0 < Real.sqrt (3 * l₁ ^ 2 / (4 * l₃) - a) :=
    Real.sqrt_pos.mpr (sub_pos.mpr ha)
  have hb_pos : 0 < Real.sqrt (l₂ ^ 2 / (4 * l₄) - b) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hb)
  rw [sectorBlockM1_def, sectorBlockM1Inv_def, twoBlockDiagMat_mul_twoBlockDiagMat,
    one_div_mul_cancel ha_pos.ne', one_div_mul_cancel hb_pos.ne', twoBlockDiagMat_one_one]

/-- Left-inverse identity `sectorBlockM1Inv * sectorBlockM1 = 1`. -/
theorem sectorBlockM1Inv_mul_sectorBlockM1 (m n : ℕ) {a b l₁ l₂ l₃ l₄ : ℝ}
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄)) :
    sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄ * sectorBlockM1 m n a b l₁ l₂ l₃ l₄ = 1 := by
  have ha_pos : 0 < Real.sqrt (3 * l₁ ^ 2 / (4 * l₃) - a) :=
    Real.sqrt_pos.mpr (sub_pos.mpr ha)
  have hb_pos : 0 < Real.sqrt (l₂ ^ 2 / (4 * l₄) - b) :=
    Real.sqrt_pos.mpr (sub_pos.mpr hb)
  rw [sectorBlockM1Inv_def, sectorBlockM1_def, twoBlockDiagMat_mul_twoBlockDiagMat,
    mul_one_div_cancel ha_pos.ne', mul_one_div_cancel hb_pos.ne', twoBlockDiagMat_one_one]

/-- Right-inverse identity `sectorBlockM3 * sectorBlockM3Inv = 1`. -/
theorem sectorBlockM3_mul_inv (m n : ℕ) {l₃ l₄ : ℝ} (hl₃ : 0 < l₃) (hl₄ : 0 < l₄) :
    sectorBlockM3 m n l₃ l₄ * sectorBlockM3Inv m n l₃ l₄ = 1 := by
  have h1 : Real.sqrt (3 / l₃) * Real.sqrt (l₃ / 3) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show (3 / l₃) * (l₃ / 3) = 1 by field_simp [hl₃.ne'],
      Real.sqrt_one]
  have h2 : 1 / Real.sqrt l₄ * Real.sqrt l₄ = 1 :=
    one_div_mul_cancel (Real.sqrt_pos.mpr hl₄).ne'
  rw [sectorBlockM3_def, sectorBlockM3Inv_def, twoBlockDiagMat_mul_twoBlockDiagMat, h1, h2,
    twoBlockDiagMat_one_one]

/-- Left-inverse identity `sectorBlockM3Inv * sectorBlockM3 = 1`. -/
theorem sectorBlockM3Inv_mul_sectorBlockM3 (m n : ℕ) {l₃ l₄ : ℝ} (hl₃ : 0 < l₃) (hl₄ : 0 < l₄) :
    sectorBlockM3Inv m n l₃ l₄ * sectorBlockM3 m n l₃ l₄ = 1 := by
  have h1 : Real.sqrt (l₃ / 3) * Real.sqrt (3 / l₃) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show (l₃ / 3) * (3 / l₃) = 1 by field_simp [hl₃.ne'],
      Real.sqrt_one]
  have h2 : Real.sqrt l₄ * (1 / Real.sqrt l₄) = 1 :=
    mul_one_div_cancel (Real.sqrt_pos.mpr hl₄).ne'
  rw [sectorBlockM3Inv_def, sectorBlockM3_def, twoBlockDiagMat_mul_twoBlockDiagMat, h1, h2,
    twoBlockDiagMat_one_one]

/-- Full right-inverse identity `sectorMatrixM * sectorMatrixMInv = 1`. -/
theorem sectorMatrixM_mul_sectorMatrixMInv (m n : ℕ) {a b l₁ l₂ l₃ l₄ : ℝ}
    (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄)) :
    sectorMatrixM m n a b l₁ l₂ l₃ l₄ * sectorMatrixMInv m n a b l₁ l₂ l₃ l₄ = 1 := by
  have hM1 := sectorBlockM1_mul_inv m n ha hb
  have hM3 := sectorBlockM3_mul_inv m n hl₃ hl₄
  have h21 : sectorBlockM2 m n a b l₁ l₂ l₃ l₄ * sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄ +
      sectorBlockM3 m n l₃ l₄ *
        (-(sectorBlockM3Inv m n l₃ l₄ * sectorBlockM2 m n a b l₁ l₂ l₃ l₄ *
          sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄)) = 0 := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM3, Matrix.one_mul, add_neg_cancel]
  rw [sectorMatrixM_def, sectorMatrixMInv_def, block2Matrix_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hM1, hM3, h21]
  ext i j
  simp only [block2Matrix, Matrix.of_apply, Matrix.one_apply]
  split_ifs with hi hj <;> simp_all [Fin.ext_iff] <;> omega

/-- Full left-inverse identity `sectorMatrixMInv * sectorMatrixM = 1`. -/
theorem sectorMatrixMInv_mul_sectorMatrixM (m n : ℕ) {a b l₁ l₂ l₃ l₄ : ℝ}
    (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄)) :
    sectorMatrixMInv m n a b l₁ l₂ l₃ l₄ * sectorMatrixM m n a b l₁ l₂ l₃ l₄ = 1 := by
  have hM1 := sectorBlockM1Inv_mul_sectorBlockM1 m n ha hb
  have hM3 := sectorBlockM3Inv_mul_sectorBlockM3 m n hl₃ hl₄
  have h21 : -(sectorBlockM3Inv m n l₃ l₄ * sectorBlockM2 m n a b l₁ l₂ l₃ l₄ *
      sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄) * sectorBlockM1 m n a b l₁ l₂ l₃ l₄ +
      sectorBlockM3Inv m n l₃ l₄ * sectorBlockM2 m n a b l₁ l₂ l₃ l₄ = 0 := by
    calc
      -(sectorBlockM3Inv m n l₃ l₄ * sectorBlockM2 m n a b l₁ l₂ l₃ l₄ *
          sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄) * sectorBlockM1 m n a b l₁ l₂ l₃ l₄ +
          sectorBlockM3Inv m n l₃ l₄ * sectorBlockM2 m n a b l₁ l₂ l₃ l₄
        = -(sectorBlockM3Inv m n l₃ l₄ * sectorBlockM2 m n a b l₁ l₂ l₃ l₄ *
            (sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄ * sectorBlockM1 m n a b l₁ l₂ l₃ l₄)) +
            sectorBlockM3Inv m n l₃ l₄ * sectorBlockM2 m n a b l₁ l₂ l₃ l₄ := by
          simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hM1, Matrix.mul_one, neg_add_cancel]
  rw [sectorMatrixMInv_def, sectorMatrixM_def, block2Matrix_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [hM1, hM3, h21]
  ext i j
  simp only [block2Matrix, Matrix.of_apply, Matrix.one_apply]
  split_ifs with hi hj <;> simp_all [Fin.ext_iff] <;> omega

/-- Action of `Matrix.toEuclideanLin (sectorMatrixM ...)` on `blockJoin ξ σ`. -/
theorem toEuclideanLin_sectorMatrixM_blockJoin (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ)
    (ξ σ : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix.toEuclideanLin (sectorMatrixM m n a b l₁ l₂ l₃ l₄) (blockJoin ξ σ) =
      blockJoin
        (Matrix.toEuclideanLin (sectorBlockM1 m n a b l₁ l₂ l₃ l₄) ξ)
        (Matrix.toEuclideanLin (sectorBlockM2 m n a b l₁ l₂ l₃ l₄) ξ +
          Matrix.toEuclideanLin (sectorBlockM3 m n l₃ l₄) σ) := by
  rw [sectorMatrixM_def, toEuclideanLin_block2Matrix_blockJoin]
  simp

/-- Action of `Matrix.toEuclideanLin (sectorMatrixMInv ...)` on `blockJoin x u`. -/
theorem toEuclideanLin_sectorMatrixMInv_blockJoin (m n : ℕ) (a b l₁ l₂ l₃ l₄ : ℝ)
    (x u : EuclideanSpace ℝ (Fin (m + n))) :
    Matrix.toEuclideanLin (sectorMatrixMInv m n a b l₁ l₂ l₃ l₄) (blockJoin x u) =
      blockJoin
        (Matrix.toEuclideanLin (sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄) x)
        (Matrix.toEuclideanLin
            (-(sectorBlockM3Inv m n l₃ l₄ * sectorBlockM2 m n a b l₁ l₂ l₃ l₄ *
              sectorBlockM1Inv m n a b l₁ l₂ l₃ l₄)) x +
          Matrix.toEuclideanLin (sectorBlockM3Inv m n l₃ l₄) u) := by
  rw [sectorMatrixMInv_def, toEuclideanLin_block2Matrix_blockJoin]
  simp

/-- Congruence identity $M^\top N_0 M = \mathrm{diag}(-I_{m+n}, I_{m+n})$. -/
theorem transpose_sectorMatrixM_mul_iqcMatrixN0_mul_sectorMatrixM (m n : ℕ)
    {a b l₁ l₂ l₃ l₄ : ℝ} (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄)) :
    (sectorMatrixM m n a b l₁ l₂ l₃ l₄)ᵀ * iqcMatrixN0 m n a b l₁ l₂ l₃ l₄ *
      sectorMatrixM m n a b l₁ l₂ l₃ l₄ = twoBlockDiagMat (m + n) (m + n) (-1) 1 := by
  set d₁ := 3 * l₁ ^ 2 / (4 * l₃) - a
  set d₂ := l₂ ^ 2 / (4 * l₄) - b
  have hd₁_pos : 0 < d₁ := sub_pos.mpr ha
  have hd₂_pos : 0 < d₂ := sub_pos.mpr hb
  have hd₁_sq : (1 / Real.sqrt d₁) ^ 2 = d₁⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hd₁_pos.le, one_div]
  have hd₂_sq : (1 / Real.sqrt d₂) ^ 2 = d₂⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hd₂_pos.le, one_div]
  have hs3_sq : Real.sqrt (3 / l₃) ^ 2 = 3 / l₃ := Real.sq_sqrt (by positivity)
  have hs4_sq : (1 / Real.sqrt l₄) ^ 2 = l₄⁻¹ := by
    rw [div_pow, one_pow, Real.sq_sqrt hl₄.le, one_div]
  have hdiag_add : ∀ x₁ x₂ y₁ y₂ : ℝ,
      twoBlockDiagMat m n x₁ x₂ + twoBlockDiagMat m n y₁ y₂ =
        twoBlockDiagMat m n (x₁ + y₁) (x₂ + y₂) := by
    intro x₁ x₂ y₁ y₂; ext i j
    simp only [twoBlockDiagMat_def, Matrix.add_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have h11 :
      (sectorBlockM1 m n a b l₁ l₂ l₃ l₄ * twoBlockDiagMat m n a b +
          sectorBlockM2 m n a b l₁ l₂ l₃ l₄ * twoBlockDiagMat m n (-(l₁ / 2)) (-(l₂ / 2))) *
          sectorBlockM1 m n a b l₁ l₂ l₃ l₄ +
        (sectorBlockM1 m n a b l₁ l₂ l₃ l₄ * twoBlockDiagMat m n (-(l₁ / 2)) (-(l₂ / 2)) +
            sectorBlockM2 m n a b l₁ l₂ l₃ l₄ * twoBlockDiagMat m n (l₃ / 3) l₄) *
          sectorBlockM2 m n a b l₁ l₂ l₃ l₄ =
      twoBlockDiagMat m n (-1) (-1) := by
    simp only [sectorBlockM1_def, sectorBlockM2_def, twoBlockDiagMat_mul_twoBlockDiagMat, hdiag_add]
    have hleft :
        (1 / Real.sqrt d₁ * a + 3 * l₁ / (2 * l₃) * (1 / Real.sqrt d₁) * -(l₁ / 2)) *
            (1 / Real.sqrt d₁) +
          (1 / Real.sqrt d₁ * -(l₁ / 2) + 3 * l₁ / (2 * l₃) * (1 / Real.sqrt d₁) * (l₃ / 3)) *
            (3 * l₁ / (2 * l₃) * (1 / Real.sqrt d₁)) = -1 := by
      have hcalc :
          (1 / Real.sqrt d₁ * a + 3 * l₁ / (2 * l₃) * (1 / Real.sqrt d₁) * -(l₁ / 2)) *
              (1 / Real.sqrt d₁) +
            (1 / Real.sqrt d₁ * -(l₁ / 2) + 3 * l₁ / (2 * l₃) * (1 / Real.sqrt d₁) * (l₃ / 3)) *
              (3 * l₁ / (2 * l₃) * (1 / Real.sqrt d₁)) =
            -(d₁) * (1 / Real.sqrt d₁) ^ 2 := by
        dsimp [d₁]; field_simp [hl₃.ne']; ring
      rw [hcalc, hd₁_sq, neg_mul, mul_inv_cancel₀ hd₁_pos.ne']
    have hright :
        (1 / Real.sqrt d₂ * b + l₂ / (2 * l₄) * (1 / Real.sqrt d₂) * -(l₂ / 2)) *
            (1 / Real.sqrt d₂) +
          (1 / Real.sqrt d₂ * -(l₂ / 2) + l₂ / (2 * l₄) * (1 / Real.sqrt d₂) * l₄) *
            (l₂ / (2 * l₄) * (1 / Real.sqrt d₂)) = -1 := by
      have hcalc :
          (1 / Real.sqrt d₂ * b + l₂ / (2 * l₄) * (1 / Real.sqrt d₂) * -(l₂ / 2)) *
              (1 / Real.sqrt d₂) +
            (1 / Real.sqrt d₂ * -(l₂ / 2) + l₂ / (2 * l₄) * (1 / Real.sqrt d₂) * l₄) *
              (l₂ / (2 * l₄) * (1 / Real.sqrt d₂)) =
            -(d₂) * (1 / Real.sqrt d₂) ^ 2 := by
        dsimp [d₂]; field_simp [hl₄.ne']; ring
      rw [hcalc, hd₂_sq, neg_mul, mul_inv_cancel₀ hd₂_pos.ne']
    change twoBlockDiagMat m n _ _ = twoBlockDiagMat m n (-1) (-1)
    rw [hleft, hright]
  have h12 :
      (sectorBlockM1 m n a b l₁ l₂ l₃ l₄ * twoBlockDiagMat m n (-(l₁ / 2)) (-(l₂ / 2)) +
          sectorBlockM2 m n a b l₁ l₂ l₃ l₄ * twoBlockDiagMat m n (l₃ / 3) l₄) *
        sectorBlockM3 m n l₃ l₄ = 0 := by
    simp only [sectorBlockM1_def, sectorBlockM2_def, sectorBlockM3_def,
      twoBlockDiagMat_mul_twoBlockDiagMat, hdiag_add]
    ext i j
    simp only [twoBlockDiagMat_def, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with hij hi
    · field_simp [hl₃.ne']; ring
    · field_simp [hl₄.ne']; ring
    · rfl
  have h21 :
      sectorBlockM3 m n l₃ l₄ * twoBlockDiagMat m n (-(l₁ / 2)) (-(l₂ / 2)) *
          sectorBlockM1 m n a b l₁ l₂ l₃ l₄ +
        sectorBlockM3 m n l₃ l₄ * twoBlockDiagMat m n (l₃ / 3) l₄ *
          sectorBlockM2 m n a b l₁ l₂ l₃ l₄ = 0 := by
    simp only [sectorBlockM1_def, sectorBlockM2_def, sectorBlockM3_def,
      twoBlockDiagMat_mul_twoBlockDiagMat, hdiag_add]
    ext i j
    simp only [twoBlockDiagMat_def, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with hij hi
    · field_simp [hl₃.ne']; ring
    · field_simp [hl₄.ne']; ring
    · rfl
  have h22 :
      sectorBlockM3 m n l₃ l₄ * twoBlockDiagMat m n (l₃ / 3) l₄ *
        sectorBlockM3 m n l₃ l₄ = twoBlockDiagMat m n 1 1 := by
    simp only [sectorBlockM3_def, twoBlockDiagMat_mul_twoBlockDiagMat]
    ext i j
    simp only [twoBlockDiagMat_def, Matrix.diagonal_apply]
    split_ifs with hij hi
    · have hcalc :
          Real.sqrt (3 / l₃) * (l₃ / 3) * Real.sqrt (3 / l₃) =
            l₃ / 3 * Real.sqrt (3 / l₃) ^ 2 := by ring
      rw [hcalc, hs3_sq]; field_simp [hl₃.ne']
    · have hcalc :
          1 / Real.sqrt l₄ * l₄ * (1 / Real.sqrt l₄) = l₄ * (1 / Real.sqrt l₄) ^ 2 := by ring
      rw [hcalc, hs4_sq, mul_inv_cancel₀ hl₄.ne']
    · rfl
  rw [sectorMatrixM_def, iqcMatrixN0_def, block2Matrix_transpose, Matrix.transpose_zero,
    sectorBlockM1_def, sectorBlockM2_def, sectorBlockM3_def,
    twoBlockDiagMat_transpose, twoBlockDiagMat_transpose, twoBlockDiagMat_transpose,
    ← sectorBlockM1_def, ← sectorBlockM2_def, ← sectorBlockM3_def,
    block2Matrix_mul, block2Matrix_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add]
  rw [h11, h12, h21, h22]
  ext i j
  simp only [block2Matrix, Matrix.of_apply, twoBlockDiagMat_def, Matrix.diagonal_apply]
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- Quadratic form identity under `blockJoin x u = M (blockJoin ξ σ)`:
`⟪blockJoin x u, Matrix.toEuclideanLin N₀ (blockJoin x u)⟫_ℝ = ‖σ‖ ^ 2 - ‖ξ‖ ^ 2`. -/
theorem quadForm_iqcMatrixN0_eq_norm_sq_sub (m n : ℕ) {a b l₁ l₂ l₃ l₄ : ℝ}
    (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄))
    (ξ σ : EuclideanSpace ℝ (Fin (m + n))) :
    ⟪Matrix.toEuclideanLin (sectorMatrixM m n a b l₁ l₂ l₃ l₄) (blockJoin ξ σ),
      Matrix.toEuclideanLin (iqcMatrixN0 m n a b l₁ l₂ l₃ l₄)
        (Matrix.toEuclideanLin (sectorMatrixM m n a b l₁ l₂ l₃ l₄) (blockJoin ξ σ))⟫_ℝ =
      ‖σ‖ ^ 2 - ‖ξ‖ ^ 2 := by
  set M := sectorMatrixM m n a b l₁ l₂ l₃ l₄
  set N₀ := iqcMatrixN0 m n a b l₁ l₂ l₃ l₄
  have h1 : Matrix.toEuclideanLin N₀ (Matrix.toEuclideanLin M (blockJoin ξ σ)) =
      Matrix.toEuclideanLin (N₀ * M) (blockJoin ξ σ) :=
    (toEuclideanLin_mul_apply N₀ M (blockJoin ξ σ)).symm
  have h2 : ⟪Matrix.toEuclideanLin M (blockJoin ξ σ),
      Matrix.toEuclideanLin (N₀ * M) (blockJoin ξ σ)⟫_ℝ =
      ⟪blockJoin ξ σ, Matrix.toEuclideanLin (Mᵀ * (N₀ * M)) (blockJoin ξ σ)⟫_ℝ := by
    rw [toEuclideanLin_mul_apply Mᵀ (N₀ * M) (blockJoin ξ σ),
      toEuclideanLin_inner_left_apply]
  rw [h1, h2, ← Matrix.mul_assoc,
    transpose_sectorMatrixM_mul_iqcMatrixN0_mul_sectorMatrixM m n hl₃ hl₄ ha hb,
    toEuclideanLin_twoBlockDiagMat_blockJoin, inner_blockJoin]
  simp only [neg_one_smul, one_smul, inner_neg_right, real_inner_self_eq_norm_sq]
  ring

private lemma inner_sub_add_eq_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ σ : E) : ⟪σ - ξ, σ + ξ⟫_ℝ = ‖σ‖ ^ 2 - ‖ξ‖ ^ 2 := by
  rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm ξ σ,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

private lemma iqc_quadForm_le_zero_of_bounds {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    {μ_g L_g μ_f H_ω H_v H c₁ c₂ l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (hAssum3 : 2 / 3 * l₃ ≥
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄)
    (x : EuclideanSpace ℝ (Fin (m + n)))
    (hU1 : ⟪controlPhi1 f g x, blockFst x⟫_ℝ ≥
      c₁ * ‖blockFst x‖ ^ 2 - (2 * H_v ^ 2 / μ_f) * ‖blockSnd x‖ ^ 2)
    (hU2 : ‖controlPhi1 f g x‖ ^ 2 ≤
      2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * ‖blockFst x‖ ^ 2 +
        4 * H_v ^ 2 * ‖blockSnd x‖ ^ 2)
    (hL1 : ⟪controlPhi2 f g α β x, blockSnd x⟫_ℝ ≥
      c₂ * ‖blockSnd x‖ ^ 2 -
        (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3)) * ‖controlPhi1 f g x‖ ^ 2)
    (hL2 : ‖controlPhi2 f g α β x‖ ^ 2 ≤
      2 * L_g ^ 2 * ‖blockSnd x‖ ^ 2 +
        (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2)) * ‖controlPhi1 f g x‖ ^ 2) :
    ⟪blockJoin x (controlPhi f g α β x),
      Matrix.toEuclideanLin
        (iqcMatrixN0 m n
          (c₁ * l₁ - 2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * l₃)
          (-(2 * H_v ^ 2 / μ_f) * l₁ + c₂ * l₂ - 4 * H_v ^ 2 * l₃ - 2 * L_g ^ 2 * l₄)
          l₁ l₂ l₃ l₄)
        (blockJoin x (controlPhi f g α β x))⟫_ℝ ≤ 0 := by
  rw [inner_iqcMatrixN0_blockJoin, blockFst_controlPhi, blockSnd_controlPhi]
  have h1 : l₁ * (c₁ * ‖blockFst x‖ ^ 2 -
      (2 * H_v ^ 2 / μ_f) * ‖blockSnd x‖ ^ 2 - ⟪controlPhi1 f g x, blockFst x⟫_ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hl₁.le (by linarith)
  have h2 : l₂ * (c₂ * ‖blockSnd x‖ ^ 2 -
      (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3)) * ‖controlPhi1 f g x‖ ^ 2 -
        ⟪controlPhi2 f g α β x, blockSnd x⟫_ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hl₂.le (by linarith)
  have h3 : l₃ * (‖controlPhi1 f g x‖ ^ 2 -
      (2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * ‖blockFst x‖ ^ 2 +
        4 * H_v ^ 2 * ‖blockSnd x‖ ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hl₃.le (by linarith)
  have h4 : l₄ * (‖controlPhi2 f g α β x‖ ^ 2 -
      (2 * L_g ^ 2 * ‖blockSnd x‖ ^ 2 +
        (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2)) * ‖controlPhi1 f g x‖ ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hl₄.le (by linarith)
  have h5 : (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄ - 2 / 3 * l₃) *
      ‖controlPhi1 f g x‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hinner1 : ⟪blockFst x, controlPhi1 f g x⟫_ℝ = ⟪controlPhi1 f g x, blockFst x⟫_ℝ :=
    real_inner_comm _ _
  have hinner2 : ⟪blockSnd x, controlPhi2 f g α β x⟫_ℝ = ⟪controlPhi2 f g α β x, blockSnd x⟫_ℝ :=
    real_inner_comm _ _
  have hsum :
      l₁ * (c₁ * ‖blockFst x‖ ^ 2 -
          (2 * H_v ^ 2 / μ_f) * ‖blockSnd x‖ ^ 2 - ⟪controlPhi1 f g x, blockFst x⟫_ℝ) +
        l₂ * (c₂ * ‖blockSnd x‖ ^ 2 -
          (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3)) * ‖controlPhi1 f g x‖ ^ 2 -
            ⟪controlPhi2 f g α β x, blockSnd x⟫_ℝ) +
        l₃ * (‖controlPhi1 f g x‖ ^ 2 -
          (2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * ‖blockFst x‖ ^ 2 +
            4 * H_v ^ 2 * ‖blockSnd x‖ ^ 2)) +
        l₄ * (‖controlPhi2 f g α β x‖ ^ 2 -
          (2 * L_g ^ 2 * ‖blockSnd x‖ ^ 2 +
            (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2)) * ‖controlPhi1 f g x‖ ^ 2)) +
        (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
          2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄ - 2 / 3 * l₃) *
          ‖controlPhi1 f g x‖ ^ 2 ≤ 0 := by linarith
  have heq :
      (c₁ * l₁ - 2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * l₃) * ‖blockFst x‖ ^ 2 +
          (-(2 * H_v ^ 2 / μ_f) * l₁ + c₂ * l₂ - 4 * H_v ^ 2 * l₃ - 2 * L_g ^ 2 * l₄) *
            ‖blockSnd x‖ ^ 2 -
          l₁ * ⟪blockFst x, controlPhi1 f g x⟫_ℝ -
          l₂ * ⟪blockSnd x, controlPhi2 f g α β x⟫_ℝ +
          l₃ / 3 * ‖controlPhi1 f g x‖ ^ 2 + l₄ * ‖controlPhi2 f g α β x‖ ^ 2 =
        l₁ * (c₁ * ‖blockFst x‖ ^ 2 -
            (2 * H_v ^ 2 / μ_f) * ‖blockSnd x‖ ^ 2 - ⟪controlPhi1 f g x, blockFst x⟫_ℝ) +
          l₂ * (c₂ * ‖blockSnd x‖ ^ 2 -
            (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3)) * ‖controlPhi1 f g x‖ ^ 2 -
              ⟪controlPhi2 f g α β x, blockSnd x⟫_ℝ) +
          l₃ * (‖controlPhi1 f g x‖ ^ 2 -
            (2 * (H_ω ^ 2 + 2 * (H_v ^ 2 * H ^ 2 / μ_g ^ 2)) * ‖blockFst x‖ ^ 2 +
              4 * H_v ^ 2 * ‖blockSnd x‖ ^ 2)) +
          l₄ * (‖controlPhi2 f g α β x‖ ^ 2 -
            (2 * L_g ^ 2 * ‖blockSnd x‖ ^ 2 +
              (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2)) * ‖controlPhi1 f g x‖ ^ 2)) +
          (2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
            2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄ - 2 / 3 * l₃) *
            ‖controlPhi1 f g x‖ ^ 2 := by
    rw [hinner1, hinner2]; ring
  rw [heq]; exact hsum

/-- Combined IQC quadratic form `⟪[x; φ(x)], N₀ [x; φ(x)]⟫_ℝ ≤ 0` for `(iqcCoeffA, iqcCoeffB)`
under the cross-coupling multiplier inequality. -/
theorem iqc_quadForm_le_zero {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g L_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLower g μ_g L_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    {l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄) (hβ : β ≠ 0)
    (hAssum3 : 2 / 3 * l₃ ≥
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄)
    (x : EuclideanSpace ℝ (Fin (m + n))) :
    ⟪blockJoin x (controlPhi f g α β x),
      Matrix.toEuclideanLin
        (iqcMatrixN0 m n (iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃)
          (iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄) l₁ l₂ l₃ l₄)
        (blockJoin x (controlPhi f g α β x))⟫_ℝ ≤ 0 := by
  rw [iqcCoeffA_def, iqcCoeffB_def]
  exact iqc_quadForm_le_zero_of_bounds f g hl₁ hl₂ hl₃ hl₄ hAssum3 x
    (controlPhi1_inner_ge hf hg hLower.1 hUpper x)
    (controlPhi1_norm_sq_le hf hg hLower.1 hUpper hCross x)
    (controlPhi2_inner_ge hg hLower.1 hCross α hβ x)
    (controlPhi2_norm_sq_le hg hLower hCross α hβ x)

/-- Full-modulus combined IQC quadratic form `⟪[x; φ(x)], N₀ [x; φ(x)]⟫_ℝ ≤ 0` for
`(iqcCoeffASharp, iqcCoeffBSharp)` under the cross-coupling multiplier inequality. -/
theorem iqc_quadForm_sharp_le_zero {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g L_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLower g μ_g L_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    {l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄) (hβ : β ≠ 0)
    (hAssum3 : 2 / 3 * l₃ ≥
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄)
    (x : EuclideanSpace ℝ (Fin (m + n))) :
    ⟪blockJoin x (controlPhi f g α β x),
      Matrix.toEuclideanLin
        (iqcMatrixN0 m n (iqcCoeffASharp μ_f H_ω H_v μ_g H l₁ l₃)
          (iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄) l₁ l₂ l₃ l₄)
        (blockJoin x (controlPhi f g α β x))⟫_ℝ ≤ 0 := by
  rw [iqcCoeffASharp_def, iqcCoeffBSharp_def]
  exact iqc_quadForm_le_zero_of_bounds f g hl₁ hl₂ hl₃ hl₄ hAssum3 x
    (controlPhi1_inner_ge_sharp hf hg hLower.1 hUpper x)
    (controlPhi1_norm_sq_le hf hg hLower.1 hUpper hCross x)
    (controlPhi2_inner_ge_sharp hg hLower.1 hCross α hβ x)
    (controlPhi2_norm_sq_le hg hLower hCross α hβ x)

/-- Nonlinear sector relocation lemma: under the standing smoothness/strong-convexity/Lipschitz
assumptions and positive parameters $\lambda_1, \lambda_2, \lambda_3, \lambda_4, \beta > 0$
satisfying the three feasibility inequalities, there exists an invertible matrix
$M \in \mathbb{R}^{2(m+n) \times 2(m+n)}$ mapping $[x; \phi(x)]$ to $[\xi; \sigma]$ with
$\langle \sigma - \xi, \sigma + \xi\rangle \le 0$ and $\Vert\sigma\Vert \le \Vert\xi\Vert$. -/
theorem nonlinear_gain {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g L_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLower g μ_g L_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    {l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄) (hβ : 0 < β)
    (hAssum1 : 3 * l₁ ^ 2 / (4 * l₃) > iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃)
    (hAssum2 : l₂ ^ 2 / (4 * l₄) > iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄)
    (hAssum3 : 2 / 3 * l₃ ≥
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄) :
    ∃ M MInv : Matrix (Fin ((m + n) + (m + n))) (Fin ((m + n) + (m + n))) ℝ,
      M * MInv = 1 ∧ MInv * M = 1 ∧
      ∀ x : EuclideanSpace ℝ (Fin (m + n)),
        let z := Matrix.toEuclideanLin M (blockJoin x (controlPhi f g α β x))
        let ξ := blockFst z
        let σ := blockSnd z
        ⟪σ - ξ, σ + ξ⟫_ℝ ≤ 0 ∧ ‖σ‖ ≤ ‖ξ‖ := by
  let a := iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃
  let b := iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄
  refine ⟨sectorMatrixMInv m n a b l₁ l₂ l₃ l₄, sectorMatrixM m n a b l₁ l₂ l₃ l₄,
    sectorMatrixMInv_mul_sectorMatrixM m n hl₃ hl₄ hAssum1 hAssum2,
    sectorMatrixM_mul_sectorMatrixMInv m n hl₃ hl₄ hAssum1 hAssum2, ?_⟩
  intro x
  dsimp only
  set z := Matrix.toEuclideanLin (sectorMatrixMInv m n a b l₁ l₂ l₃ l₄)
    (blockJoin x (controlPhi f g α β x))
  set ξ := blockFst z
  set σ := blockSnd z
  have hz_eq : blockJoin ξ σ = z := blockJoin_blockFst_blockSnd z
  have hM_z : Matrix.toEuclideanLin (sectorMatrixM m n a b l₁ l₂ l₃ l₄) (blockJoin ξ σ) =
      blockJoin x (controlPhi f g α β x) := by
    rw [hz_eq, ← toEuclideanLin_mul_apply,
      sectorMatrixM_mul_sectorMatrixMInv m n hl₃ hl₄ hAssum1 hAssum2, toEuclideanLin_one_apply]
  have hquad := iqc_quadForm_le_zero hf hg hLower hUpper hCross hl₁ hl₂ hl₃ hl₄ hβ.ne' hAssum3 x
  rw [← hM_z, quadForm_iqcMatrixN0_eq_norm_sq_sub m n hl₃ hl₄ hAssum1 hAssum2 ξ σ] at hquad
  have hdiff : ⟪σ - ξ, σ + ξ⟫_ℝ ≤ 0 := by
    rw [inner_sub_add_eq_norm_sq_sub]; exact hquad
  have hnorm : ‖σ‖ ≤ ‖ξ‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  exact ⟨hdiff, hnorm⟩

/-- Transformed memoryless feedback nonlinearity $K'(\xi) = M_3^{-1}(\phi(M_1 \xi) - M_2 \xi)$ on
`EuclideanSpace ℝ (Fin (m + n))`. -/
noncomputable def transformedPhi {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (a b l₁ l₂ l₃ l₄ α β : ℝ) (ξ : EuclideanSpace ℝ (Fin (m + n))) :
    EuclideanSpace ℝ (Fin (m + n)) :=
  Matrix.toEuclideanLin (sectorBlockM3Inv m n l₃ l₄)
    (controlPhi f g α β (Matrix.toEuclideanLin (sectorBlockM1 m n a b l₁ l₂ l₃ l₄) ξ) -
      Matrix.toEuclideanLin (sectorBlockM2 m n a b l₁ l₂ l₃ l₄) ξ)

/-- Defining formula for `transformedPhi`. -/
theorem transformedPhi_def {m n : ℕ}
    (f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ)
    (a b l₁ l₂ l₃ l₄ α β : ℝ) (ξ : EuclideanSpace ℝ (Fin (m + n))) :
    transformedPhi f g a b l₁ l₂ l₃ l₄ α β ξ =
      Matrix.toEuclideanLin (sectorBlockM3Inv m n l₃ l₄)
        (controlPhi f g α β (Matrix.toEuclideanLin (sectorBlockM1 m n a b l₁ l₂ l₃ l₄) ξ) -
          Matrix.toEuclideanLin (sectorBlockM2 m n a b l₁ l₂ l₃ l₄) ξ) := rfl

/-- Vanishing of `transformedPhi` at `0` under standing smoothness and strong convexity. -/
theorem transformedPhi_zero {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g μ_f H_ω H_v : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLowerStrongly g μ_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (a b l₁ l₂ l₃ l₄ α β : ℝ) :
    transformedPhi f g a b l₁ l₂ l₃ l₄ α β 0 = 0 := by
  rw [transformedPhi_def, map_zero, map_zero, sub_zero,
    controlPhi_zero f g α β hf hg hLower hUpper, map_zero]

/-- General sector gain bound `‖transformedPhi ... ξ‖ ≤ ‖ξ‖` from any quadratic IQC inequality
with matrix `iqcMatrixN0 m n a b l₁ l₂ l₃ l₄`. -/
theorem norm_transformedPhi_le_of_iqc {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {a b l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄))
    (hIQC : ∀ x : EuclideanSpace ℝ (Fin (m + n)),
      ⟪blockJoin x (controlPhi f g α β x),
        Matrix.toEuclideanLin (iqcMatrixN0 m n a b l₁ l₂ l₃ l₄)
          (blockJoin x (controlPhi f g α β x))⟫_ℝ ≤ 0)
    (ξ : EuclideanSpace ℝ (Fin (m + n))) :
    ‖transformedPhi f g a b l₁ l₂ l₃ l₄ α β ξ‖ ≤ ‖ξ‖ := by
  set x := Matrix.toEuclideanLin (sectorBlockM1 m n a b l₁ l₂ l₃ l₄) ξ
  set σ := transformedPhi f g a b l₁ l₂ l₃ l₄ α β ξ
  have hM3_σ : Matrix.toEuclideanLin (sectorBlockM3 m n l₃ l₄) σ =
      controlPhi f g α β x - Matrix.toEuclideanLin (sectorBlockM2 m n a b l₁ l₂ l₃ l₄) ξ := by
    rw [show σ = Matrix.toEuclideanLin (sectorBlockM3Inv m n l₃ l₄) _ from rfl,
      ← toEuclideanLin_mul_apply, sectorBlockM3_mul_inv m n hl₃ hl₄, toEuclideanLin_one_apply]
  have hjoin : Matrix.toEuclideanLin (sectorMatrixM m n a b l₁ l₂ l₃ l₄) (blockJoin ξ σ) =
      blockJoin x (controlPhi f g α β x) := by
    rw [toEuclideanLin_sectorMatrixM_blockJoin, hM3_σ]
    congr 1; abel
  have hquad := hIQC x
  rw [← hjoin, quadForm_iqcMatrixN0_eq_norm_sq_sub m n hl₃ hl₄ ha hb ξ σ] at hquad
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

/-- Pointwise sector bound `‖transformedPhi ... ξ‖ ≤ ‖ξ‖` for `(iqcCoeffA, iqcCoeffB)`. -/
theorem norm_transformedPhi_le {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g L_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLower g μ_g L_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    {l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄) (hβ : β ≠ 0)
    (hAssum1 : 3 * l₁ ^ 2 / (4 * l₃) > iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃)
    (hAssum2 : l₂ ^ 2 / (4 * l₄) > iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄)
    (hAssum3 : 2 / 3 * l₃ ≥
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄)
    (ξ : EuclideanSpace ℝ (Fin (m + n))) :
    ‖transformedPhi f g (iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃)
        (iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄) l₁ l₂ l₃ l₄ α β ξ‖ ≤ ‖ξ‖ :=
  norm_transformedPhi_le_of_iqc hl₃ hl₄ hAssum1 hAssum2
    (iqc_quadForm_le_zero hf hg hLower hUpper hCross hl₁ hl₂ hl₃ hl₄ hβ hAssum3) ξ

/-- Full-modulus pointwise sector bound `‖transformedPhi ... ξ‖ ≤ ‖ξ‖` for
`(iqcCoeffASharp, iqcCoeffBSharp)`. -/
theorem norm_transformedPhi_sharp_le {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g L_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLower g μ_g L_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    {l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄) (hβ : β ≠ 0)
    (hAssum1 : 3 * l₁ ^ 2 / (4 * l₃) > iqcCoeffASharp μ_f H_ω H_v μ_g H l₁ l₃)
    (hAssum2 : l₂ ^ 2 / (4 * l₄) > iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄)
    (hAssum3 : 2 / 3 * l₃ ≥
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄)
    (ξ : EuclideanSpace ℝ (Fin (m + n))) :
    ‖transformedPhi f g (iqcCoeffASharp μ_f H_ω H_v μ_g H l₁ l₃)
        (iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄) l₁ l₂ l₃ l₄ α β ξ‖ ≤ ‖ξ‖ :=
  norm_transformedPhi_le_of_iqc hl₃ hl₄ hAssum1 hAssum2
    (iqc_quadForm_sharp_le_zero hf hg hLower hUpper hCross hl₁ hl₂ hl₃ hl₄ hβ hAssum3) ξ

/-- Bounded causality of `memorylessOp (transformedPhi ...)` from any quadratic IQC inequality. -/
theorem isBoundedCausal_transformedPhi_of_iqc {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {a b l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄))
    (hIQC : ∀ x : EuclideanSpace ℝ (Fin (m + n)),
      ⟪blockJoin x (controlPhi f g α β x),
        Matrix.toEuclideanLin (iqcMatrixN0 m n a b l₁ l₂ l₃ l₄)
          (blockJoin x (controlPhi f g α β x))⟫_ℝ ≤ 0) :
    IsBoundedCausal (memorylessOp (transformedPhi f g a b l₁ l₂ l₃ l₄ α β)) :=
  isBoundedCausal_memorylessOp zero_le_one fun ξ ↦ by
    simpa [one_mul] using norm_transformedPhi_le_of_iqc hl₃ hl₄ ha hb hIQC ξ

/-- Induced $\ell_2$ operator gain bound `operatorGain (memorylessOp (transformedPhi ...)) ≤ 1` from
any quadratic IQC inequality. -/
theorem operatorGain_transformedPhi_le_one_of_iqc {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {a b l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄))
    (hIQC : ∀ x : EuclideanSpace ℝ (Fin (m + n)),
      ⟪blockJoin x (controlPhi f g α β x),
        Matrix.toEuclideanLin (iqcMatrixN0 m n a b l₁ l₂ l₃ l₄)
          (blockJoin x (controlPhi f g α β x))⟫_ℝ ≤ 0) :
    operatorGain (memorylessOp (transformedPhi f g a b l₁ l₂ l₃ l₄ α β)) ≤ 1 :=
  operatorGain_memorylessOp_le zero_le_one fun ξ ↦ by
    simpa [one_mul] using norm_transformedPhi_le_of_iqc hl₃ hl₄ ha hb hIQC ξ

/-- Bounded causality of `expModifiedMemoryless (transformedPhi ...) ρ` from any quadratic IQC
inequality when $0 < \rho$. -/
theorem isBoundedCausal_expModified_transformedPhi_of_iqc {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {a b l₁ l₂ l₃ l₄ α β ρ : ℝ}
    (hρ : 0 < ρ) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄))
    (hIQC : ∀ x : EuclideanSpace ℝ (Fin (m + n)),
      ⟪blockJoin x (controlPhi f g α β x),
        Matrix.toEuclideanLin (iqcMatrixN0 m n a b l₁ l₂ l₃ l₄)
          (blockJoin x (controlPhi f g α β x))⟫_ℝ ≤ 0) :
    IsBoundedCausal (expModifiedMemoryless (transformedPhi f g a b l₁ l₂ l₃ l₄ α β) ρ) :=
  isBoundedCausal_expModifiedMemoryless hρ zero_le_one fun ξ ↦ by
    simpa [one_mul] using norm_transformedPhi_le_of_iqc hl₃ hl₄ ha hb hIQC ξ

/-- Induced $\ell_2$ operator gain bound
`operatorGain (expModifiedMemoryless (transformedPhi ...) ρ) ≤ 1` from any quadratic IQC
inequality when $0 < \rho$. -/
theorem operatorGain_expModified_transformedPhi_le_one_of_iqc {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {a b l₁ l₂ l₃ l₄ α β ρ : ℝ}
    (hρ : 0 < ρ) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄)
    (ha : a < 3 * l₁ ^ 2 / (4 * l₃)) (hb : b < l₂ ^ 2 / (4 * l₄))
    (hIQC : ∀ x : EuclideanSpace ℝ (Fin (m + n)),
      ⟪blockJoin x (controlPhi f g α β x),
        Matrix.toEuclideanLin (iqcMatrixN0 m n a b l₁ l₂ l₃ l₄)
          (blockJoin x (controlPhi f g α β x))⟫_ℝ ≤ 0) :
    operatorGain (expModifiedMemoryless (transformedPhi f g a b l₁ l₂ l₃ l₄ α β) ρ) ≤ 1 :=
  operatorGain_expModifiedMemoryless_le hρ zero_le_one fun ξ ↦ by
    simpa [one_mul] using norm_transformedPhi_le_of_iqc hl₃ hl₄ ha hb hIQC ξ

/-- Bounded causality of `memorylessOp (transformedPhi ...)` for `(iqcCoeffA, iqcCoeffB)`. -/
theorem isBoundedCausal_transformedPhi {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g L_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLower g μ_g L_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    {l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄) (hβ : β ≠ 0)
    (hAssum1 : 3 * l₁ ^ 2 / (4 * l₃) > iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃)
    (hAssum2 : l₂ ^ 2 / (4 * l₄) > iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄)
    (hAssum3 : 2 / 3 * l₃ ≥
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄) :
    IsBoundedCausal (memorylessOp (transformedPhi f g
      (iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃)
      (iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄) l₁ l₂ l₃ l₄ α β)) :=
  isBoundedCausal_transformedPhi_of_iqc hl₃ hl₄ hAssum1 hAssum2
    (iqc_quadForm_le_zero hf hg hLower hUpper hCross hl₁ hl₂ hl₃ hl₄ hβ hAssum3)

/-- Induced $\ell_2$ operator gain bound `≤ 1` for `memorylessOp (transformedPhi ...)` with
`(iqcCoeffA, iqcCoeffB)`. -/
theorem operatorGain_transformedPhi_le_one {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g L_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLower g μ_g L_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    {l₁ l₂ l₃ l₄ α β : ℝ}
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄) (hβ : β ≠ 0)
    (hAssum1 : 3 * l₁ ^ 2 / (4 * l₃) > iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃)
    (hAssum2 : l₂ ^ 2 / (4 * l₄) > iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄)
    (hAssum3 : 2 / 3 * l₃ ≥
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄) :
    operatorGain (memorylessOp (transformedPhi f g
      (iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃)
      (iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄) l₁ l₂ l₃ l₄ α β)) ≤ 1 :=
  operatorGain_transformedPhi_le_one_of_iqc hl₃ hl₄ hAssum1 hAssum2
    (iqc_quadForm_le_zero hf hg hLower hUpper hCross hl₁ hl₂ hl₃ hl₄ hβ hAssum3)

/-- Bounded causality of `expModifiedMemoryless (transformedPhi ...) ρ` for `(iqcCoeffA,
iqcCoeffB)` when $0 < \rho$. -/
theorem isBoundedCausal_expModified_transformedPhi {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g L_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLower g μ_g L_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    {l₁ l₂ l₃ l₄ α β ρ : ℝ}
    (hρ : 0 < ρ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄) (hβ : β ≠ 0)
    (hAssum1 : 3 * l₁ ^ 2 / (4 * l₃) > iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃)
    (hAssum2 : l₂ ^ 2 / (4 * l₄) > iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄)
    (hAssum3 : 2 / 3 * l₃ ≥
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄) :
    IsBoundedCausal (expModifiedMemoryless (transformedPhi f g
      (iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃)
      (iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄) l₁ l₂ l₃ l₄ α β) ρ) :=
  isBoundedCausal_expModified_transformedPhi_of_iqc hρ hl₃ hl₄ hAssum1 hAssum2
    (iqc_quadForm_le_zero hf hg hLower hUpper hCross hl₁ hl₂ hl₃ hl₄ hβ hAssum3)

/-- Induced $\ell_2$ operator gain bound `≤ 1` for `expModifiedMemoryless (transformedPhi ...) ρ`
with `(iqcCoeffA, iqcCoeffB)` when $0 < \rho$. -/
theorem operatorGain_expModified_transformedPhi_le_one {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g L_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLower g μ_g L_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    {l₁ l₂ l₃ l₄ α β ρ : ℝ}
    (hρ : 0 < ρ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄) (hβ : β ≠ 0)
    (hAssum1 : 3 * l₁ ^ 2 / (4 * l₃) > iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃)
    (hAssum2 : l₂ ^ 2 / (4 * l₄) > iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄)
    (hAssum3 : 2 / 3 * l₃ ≥
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄) :
    operatorGain (expModifiedMemoryless (transformedPhi f g
      (iqcCoeffA μ_f H_ω H_v μ_g H l₁ l₃)
      (iqcCoeffB μ_f H_v μ_g L_g l₁ l₂ l₃ l₄) l₁ l₂ l₃ l₄ α β) ρ) ≤ 1 :=
  operatorGain_expModified_transformedPhi_le_one_of_iqc hρ hl₃ hl₄ hAssum1 hAssum2
    (iqc_quadForm_le_zero hf hg hLower hUpper hCross hl₁ hl₂ hl₃ hl₄ hβ hAssum3)

/-- Bounded causality of `expModifiedMemoryless (transformedPhi ...) ρ` for
`(iqcCoeffASharp, iqcCoeffBSharp)` when $0 < \rho$. -/
theorem isBoundedCausal_expModified_transformedPhi_sharp {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g L_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLower g μ_g L_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    {l₁ l₂ l₃ l₄ α β ρ : ℝ}
    (hρ : 0 < ρ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄) (hβ : β ≠ 0)
    (hAssum1 : 3 * l₁ ^ 2 / (4 * l₃) > iqcCoeffASharp μ_f H_ω H_v μ_g H l₁ l₃)
    (hAssum2 : l₂ ^ 2 / (4 * l₄) > iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄)
    (hAssum3 : 2 / 3 * l₃ ≥
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄) :
    IsBoundedCausal (expModifiedMemoryless (transformedPhi f g
      (iqcCoeffASharp μ_f H_ω H_v μ_g H l₁ l₃)
      (iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄) l₁ l₂ l₃ l₄ α β) ρ) :=
  isBoundedCausal_expModified_transformedPhi_of_iqc hρ hl₃ hl₄ hAssum1 hAssum2
    (iqc_quadForm_sharp_le_zero hf hg hLower hUpper hCross hl₁ hl₂ hl₃ hl₄ hβ hAssum3)

/-- Induced $\ell_2$ operator gain bound `≤ 1` for `expModifiedMemoryless (transformedPhi ...) ρ`
with `(iqcCoeffASharp, iqcCoeffBSharp)` when $0 < \rho$. -/
theorem operatorGain_expModified_transformedPhi_sharp_le_one {m n : ℕ}
    {f g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {μ_g L_g μ_f H_ω H_v H : ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (hg : ContDiff ℝ 2 (Function.uncurry g))
    (hLower : AssumptionLower g μ_g L_g) (hUpper : AssumptionUpper f g μ_f H_ω H_v)
    (hCross : AssumptionCrossHessianBound g H)
    {l₁ l₂ l₃ l₄ α β ρ : ℝ}
    (hρ : 0 < ρ) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl₃ : 0 < l₃) (hl₄ : 0 < l₄) (hβ : β ≠ 0)
    (hAssum1 : 3 * l₁ ^ 2 / (4 * l₃) > iqcCoeffASharp μ_f H_ω H_v μ_g H l₁ l₃)
    (hAssum2 : l₂ ^ 2 / (4 * l₄) > iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄)
    (hAssum3 : 2 / 3 * l₃ ≥
      2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 3) * l₂ +
        2 * α ^ 2 * H ^ 2 / (β ^ 2 * μ_g ^ 2) * l₄) :
    operatorGain (expModifiedMemoryless (transformedPhi f g
      (iqcCoeffASharp μ_f H_ω H_v μ_g H l₁ l₃)
      (iqcCoeffBSharp μ_f H_v μ_g L_g l₁ l₂ l₃ l₄) l₁ l₂ l₃ l₄ α β) ρ) ≤ 1 :=
  operatorGain_expModified_transformedPhi_le_one_of_iqc hρ hl₃ hl₄ hAssum1 hAssum2
    (iqc_quadForm_sharp_le_zero hf hg hLower hUpper hCross hl₁ hl₂ hl₃ hl₄ hβ hAssum3)

end SectorTransformation

end Papers.arxiv_2412_00659
