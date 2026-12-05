module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė,
   "A Comparison of Mixed Precision Iterative Refinement Approaches for Least-Squares Problems",
   arXiv:2405.18363 (v2), https://arxiv.org/abs/2405.18363v2
   (DOI: https://doi.org/10.1137/24m1664927, SIAM J. Matrix Anal. Appl., 2025). Original paper
   copyright (c) 2024-2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.IterativeRefinement.LeastSquaresPerturbation
public import PaperLib.NumericalAnalysis.FloatingPoint.TriangularSolve

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Least-Squares System Iterative Refinement and the Golub–Wilkinson Condition

Formalization of the standing full-column-rank least-squares problem and Section 2 (the
least-squares system approach to iterative refinement) of Carson and Daužickaitė, *A Comparison of
Mixed Precision Iterative Refinement Approaches for Least-Squares Problems*
(`arXiv:2405.18363v2`):

1. **Standing least-squares solution and residual (`Papers.arxiv_2405_18363.trueSol`,
   `Papers.arxiv_2405_18363.trueResidual`)**: pseudoinverse solution $x^* = A^\dagger b$ and
   residual $r^* = b - A x^* = (I - A A^\dagger) b$, uniqueness under full column rank, normal
   equations $A^T A x^* = A^T b$, residual orthogonality $A^T r^* = 0$, Pythagorean norm splitting
   $\|b\|_2^2 = \|A x^*\|_2^2 + \|r^*\|_2^2$, and the triangle bound
   $\|b\|_2 \le \|A\|_2 \|x^*\|_2 + \|r^*\|_2$.
2. **Least-squares system iterative refinement (`Papers.arxiv_2405_18363.lsSystemResidual`,
   `Papers.arxiv_2405_18363.lsSystemExactCorrection`,
   `Papers.arxiv_2405_18363.lsSystemCorrectionResidual`,
   `Papers.arxiv_2405_18363.lsSystemExactStep`,
   `Papers.arxiv_2405_18363.lsSystemPerturbedCorrection`,
   `Papers.arxiv_2405_18363.lsSystemPerturbedStep`)**: exact one-step convergence to $x^*$,
   invariance of the correction subproblem residual $r_{\delta x_i} = r^*$ for every iterate $x_i$,
   vanishing exact update at $x_i = x^*$, and the Householder-QR backward-perturbed update model.
3. **Householder-QR forward error bounds
   (`Papers.arxiv_2405_18363.lsSystem_forward_error_of_opNorm_le`,
   `Papers.arxiv_2405_18363.lsSystem_forward_error_of_frobenius_le`,
   `Papers.arxiv_2405_18363.lsSystem_step_forward_error_of_frobenius_le`)**: full column rank of
   $A + \Delta A$, unique minimization of the perturbed correction subproblem, and explicit Wedin
   forward error bounds under both spectral and Frobenius Householder-QR backward perturbations.
4. **Recognition of the true solution and the Golub–Wilkinson condition
   (`Papers.arxiv_2405_18363.GolubWilkinsonCond`,
   `Papers.arxiv_2405_18363.lsSystem_recognition_of_golubWilkinsonCond`,
   `Papers.arxiv_2405_18363.lsSystem_recognition_frobenius_of_golubWilkinsonCond`,
   `Papers.arxiv_2405_18363.golubWilkinson_obstruction`,
   `Papers.arxiv_2405_18363.golubWilkinson_obstruction_uniform_precision`)**: compatibility and
   scaling invariance of $\kappa_2(A)^2 \|r^*\|_2 / (\|A\|_2 \|x^*\|_2) < 1$, $\mathcal{O}(u)$
   relative update recognition at $x_i = x^*$ when the condition holds, and concrete $3 \times 2$
   obstruction witnesses violating working-accuracy recognition at arbitrarily fine precision $u$.

## Main declarations

- `Papers.arxiv_2405_18363.trueSol`, `Papers.arxiv_2405_18363.trueResidual`,
  `Papers.arxiv_2405_18363.isLeastSquaresSol_iff_eq_trueSol`,
  `Papers.arxiv_2405_18363.trueSol_normal_eq`,
  `Papers.arxiv_2405_18363.transpose_mulVec_trueResidual`,
  `Papers.arxiv_2405_18363.trueResidual_eq_one_sub_mul_pinv`,
  `Papers.arxiv_2405_18363.norm_sq_eq_trueSol_add_trueResidual_sq`,
  `Papers.arxiv_2405_18363.norm_le_opNorm_mul_trueSol_add_trueResidual`.
- `Papers.arxiv_2405_18363.lsSystemResidual`, `Papers.arxiv_2405_18363.lsSystemExactCorrection`,
  `Papers.arxiv_2405_18363.lsSystemCorrectionResidual`,
  `Papers.arxiv_2405_18363.lsSystemExactStep`,
  `Papers.arxiv_2405_18363.lsSystemExactCorrection_eq_sub`,
  `Papers.arxiv_2405_18363.lsSystemCorrectionResidual_eq_trueResidual`,
  `Papers.arxiv_2405_18363.lsSystemExactStep_eq_trueSol`,
  `Papers.arxiv_2405_18363.lsSystemPerturbedCorrection`,
  `Papers.arxiv_2405_18363.lsSystemPerturbedStep`,
  `Papers.arxiv_2405_18363.lsSystemPerturbedStep_sub_trueSol_eq`.
- `Papers.arxiv_2405_18363.lsSystem_forward_error_of_opNorm_le`,
  `Papers.arxiv_2405_18363.lsSystem_forward_error_of_frobenius_le`,
  `Papers.arxiv_2405_18363.lsSystem_step_forward_error_of_frobenius_le`.
- `Papers.arxiv_2405_18363.GolubWilkinsonCond`,
  `Papers.arxiv_2405_18363.golubWilkinsonCond_compatible`,
  `Papers.arxiv_2405_18363.golubWilkinsonCond_smul_iff`,
  `Papers.arxiv_2405_18363.lsSystem_trueSol_update_le_of_opNorm_le`,
  `Papers.arxiv_2405_18363.lsSystem_recognition_of_golubWilkinsonCond`,
  `Papers.arxiv_2405_18363.lsSystem_recognition_frobenius_of_golubWilkinsonCond`,
  `Papers.arxiv_2405_18363.golubWilkinson_obstruction`,
  `Papers.arxiv_2405_18363.golubWilkinson_obstruction_uniform_precision`.

## Source correspondence

- `main_final.tex`:
  - Section 1, `\label{eq:LS}` (`lines 121–144`): `Papers.arxiv_2405_18363.trueSol`,
    `Papers.arxiv_2405_18363.trueResidual`, `Papers.arxiv_2405_18363.isLeastSquaresSol_trueSol`,
    `Papers.arxiv_2405_18363.eq_trueSol_of_isLeastSquaresSol`,
    `Papers.arxiv_2405_18363.isLeastSquaresSol_iff_eq_trueSol`,
    `Papers.arxiv_2405_18363.existsUnique_isLeastSquaresSol_trueSol`,
    `Papers.arxiv_2405_18363.trueSol_normal_eq`,
    `Papers.arxiv_2405_18363.trueSol_eq_zero_iff_transpose_mulVec_eq_zero`,
    `Papers.arxiv_2405_18363.transpose_mulVec_trueResidual`,
    `Papers.arxiv_2405_18363.trueResidual_eq_one_sub_mul_pinv`,
    `Papers.arxiv_2405_18363.norm_sq_eq_trueSol_add_trueResidual_sq`,
    `Papers.arxiv_2405_18363.norm_le_opNorm_mul_trueSol_add_trueResidual`.
  - Section 2, Algorithm 2.1 (`\label{alg:LS_approach}`,
    `lines 147–178`): `Papers.arxiv_2405_18363.lsSystemResidual`,
    `Papers.arxiv_2405_18363.lsSystemExactCorrection`,
    `Papers.arxiv_2405_18363.lsSystemCorrectionResidual`,
    `Papers.arxiv_2405_18363.lsSystemExactStep`,
    `Papers.arxiv_2405_18363.lsSystemExactCorrection_eq_sub`,
    `Papers.arxiv_2405_18363.lsSystemCorrectionResidual_eq_trueResidual`,
    `Papers.arxiv_2405_18363.lsSystemExactStep_eq_trueSol`,
    `Papers.arxiv_2405_18363.lsSystemResidual_trueSol`,
    `Papers.arxiv_2405_18363.lsSystemExactCorrection_trueSol`,
    `Papers.arxiv_2405_18363.lsSystemPerturbedCorrection`,
    `Papers.arxiv_2405_18363.lsSystemPerturbedStep`,
    `Papers.arxiv_2405_18363.lsSystemPerturbedStep_sub_trueSol_eq`.
  - Section 2, Equation `\label{eq:LS_forward_error_bound}` (`lines 167–176`, where the source omits
    small dimensional and constant factors when passing from Frobenius backward error to Wedin's
    spectral bound; both the spectral-norm formulation `ε = γ̃_{mn}` and the Frobenius-to-spectral
    formulation `ε = √n γ̃_{mn}` are formalized here with explicit constants):
    `Papers.arxiv_2405_18363.lsSystem_forward_error_of_opNorm_le`,
    `Papers.arxiv_2405_18363.lsSystem_forward_error_of_frobenius_le`,
    `Papers.arxiv_2405_18363.lsSystem_step_forward_error_of_frobenius_le`.
  - Section 2, Equation `\label{eq:gol_wilk_condition}` (`lines 178–191`, where line 178 writes
    `$\delta r_i = r^*$` for the correction subproblem residual
    `$r_{\delta x_i} = r_i - A \delta x_i$` from line 176):
    `Papers.arxiv_2405_18363.GolubWilkinsonCond`,
    `Papers.arxiv_2405_18363.golubWilkinsonCond_of_trueResidual_eq_zero`,
    `Papers.arxiv_2405_18363.golubWilkinsonCond_compatible`,
    `Papers.arxiv_2405_18363.golubWilkinsonCond_smul_iff`,
    `Papers.arxiv_2405_18363.lsSystem_trueSol_update_le_of_opNorm_le`,
    `Papers.arxiv_2405_18363.lsSystem_recognition_of_golubWilkinsonCond`,
    `Papers.arxiv_2405_18363.lsSystem_recognition_frobenius_of_golubWilkinsonCond`,
    `Papers.arxiv_2405_18363.golubWilkinson_obstruction`,
    `Papers.arxiv_2405_18363.golubWilkinson_obstruction_uniform_precision`.

## Formalization Notes

None.
-/

public section

open PaperLib PaperLib.Matrix
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2405_18363

/-! ### 1. Standing least-squares solution and residual -/

section StandingLeastSquares

private lemma toEuclideanLin_mul_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  WithLp.ofLp_injective 2 (by simp [Matrix.mulVec_mulVec])

private lemma norm_toEuclideanLin_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  simpa only [show (EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ v.ofLp) = M.toEuclideanLin v
    from rfl] using M.l2_opNorm_mulVec v

/-- The minimum-norm Euclidean least-squares solution $x^* = A^\dagger b \in \mathbb{R}^n$ of
$\min_x \|b - A x\|_2$. -/
noncomputable def trueSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  A.pinv.toEuclideanLin b

/-- Definitional expansion of `Papers.arxiv_2405_18363.trueSol`. -/
theorem trueSol_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    trueSol A b = A.pinv.toEuclideanLin b := by rfl

@[simp, grind =] theorem trueSol_zero_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    trueSol A 0 = 0 := by simp [trueSol_def]

@[simp, grind =] theorem trueSol_zero_left {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) :
    trueSol (0 : Matrix (Fin m) (Fin n) ℝ) b = 0 := by simp [trueSol_def]

/-- Linearity of `trueSol` in the right-hand side under addition. -/
theorem trueSol_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin m)) :
    trueSol A (b₁ + b₂) = trueSol A b₁ + trueSol A b₂ := by
  rw [trueSol_def, map_add]; rfl

/-- Linearity of `trueSol` in the right-hand side under subtraction. -/
theorem trueSol_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin m)) :
    trueSol A (b₁ - b₂) = trueSol A b₁ - trueSol A b₂ := by
  rw [trueSol_def, map_sub]; rfl

/-- Homogeneity of `trueSol` in the right-hand side under scalar multiplication. -/
theorem trueSol_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    trueSol A (c • b) = c • trueSol A b := by
  rw [trueSol_def, map_smul]; rfl

/-- When `A` has full column rank (`Function.Injective A.mulVec`), `trueSol` recovers `x` from any
exact image `A.toEuclideanLin x`. -/
theorem trueSol_toEuclideanLin_of_injective {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (x : EuclideanSpace ℝ (Fin n)) :
    trueSol A (A.toEuclideanLin x) = x := by
  have hdet : IsUnit (Aᴴ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA)
  have hpinvA : A.pinv * A = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul (Aᴴ * A) hdet]
  rw [trueSol_def, ← toEuclideanLin_mul_apply, hpinvA]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

/-- `trueSol A b` is a Euclidean least-squares minimizer of `min_x ‖b - A x‖₂`. -/
theorem isLeastSquaresSol_trueSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : A.IsLeastSquaresSol b (trueSol A b) :=
  Matrix.isLeastSquaresSol_pinv A b

/-- Under full column rank (`Function.Injective A.mulVec`), every Euclidean least-squares minimizer
equals `trueSol A b`. -/
theorem eq_trueSol_of_isLeastSquaresSol {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) {b : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : A.IsLeastSquaresSol b x) :
    x = trueSol A b := by
  have heq := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx
  rw [toEuclideanLin_mul_apply, ← trueSol_def] at heq
  exact WithLp.ofLp_injective 2 (hA (congrArg WithLp.ofLp heq))

/-- Under full column rank (`Function.Injective A.mulVec`), `x` solves the Euclidean least-squares
problem for `(A, b)` if and only if `x = trueSol A b`. -/
@[grind =] theorem isLeastSquaresSol_iff_eq_trueSol {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) {b : EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    A.IsLeastSquaresSol b x ↔ x = trueSol A b :=
  ⟨eq_trueSol_of_isLeastSquaresSol hA, fun h ↦ h ▸ isLeastSquaresSol_trueSol A b⟩

/-- Under full column rank (`Function.Injective A.mulVec`), `trueSol A b` is the unique Euclidean
least-squares minimizer for `(A, b)`. -/
theorem existsUnique_isLeastSquaresSol_trueSol {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : EuclideanSpace ℝ (Fin m)) :
    ∃! x : EuclideanSpace ℝ (Fin n), A.IsLeastSquaresSol b x :=
  ⟨trueSol A b, isLeastSquaresSol_trueSol A b, fun _ hx ↦ eq_trueSol_of_isLeastSquaresSol hA hx⟩

/-- Normal equations $(A^T A) x^* = A^T b$ satisfied by `trueSol A b`. -/
theorem trueSol_normal_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    (Aᵀ * A).toEuclideanLin (trueSol A b) = Aᵀ.toEuclideanLin b := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, trueSol_def] using
    Matrix.isLeastSquaresSol_iff_normal_eq.mp (Matrix.isLeastSquaresSol_pinv A b)

/-- The minimum-norm least-squares residual $r^* = b - A x^* \in \mathbb{R}^m$. -/
noncomputable def trueResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  b - A.toEuclideanLin (trueSol A b)

/-- Definitional expansion of `Papers.arxiv_2405_18363.trueResidual`. -/
theorem trueResidual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    trueResidual A b = b - A.toEuclideanLin (trueSol A b) := by rfl

@[simp, grind =] theorem trueResidual_zero_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    trueResidual A 0 = 0 := by simp [trueResidual_def]

@[simp, grind =] theorem trueResidual_zero_left {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) :
    trueResidual (0 : Matrix (Fin m) (Fin n) ℝ) b = b := by simp [trueResidual_def]

/-- Linearity of `trueResidual` in the right-hand side under addition. -/
theorem trueResidual_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b₁ b₂ : EuclideanSpace ℝ (Fin m)) :
    trueResidual A (b₁ + b₂) = trueResidual A b₁ + trueResidual A b₂ := by
  rw [trueResidual_def, trueSol_add, map_add, trueResidual_def, trueResidual_def]; abel

/-- Homogeneity of `trueResidual` in the right-hand side under scalar multiplication. -/
theorem trueResidual_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    trueResidual A (c • b) = c • trueResidual A b := by
  rw [trueResidual_def, trueSol_smul, map_smul, ← smul_sub, ← trueResidual_def]

/-- Orthogonal range-complement representation `trueResidual A b = (1 - A * A.pinv) b`. -/
theorem trueResidual_eq_one_sub_mul_pinv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    trueResidual A b = (1 - A * A.pinv).toEuclideanLin b := by
  rw [trueResidual_def, trueSol_def, map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

/-- Every compatible right-hand side `A.toEuclideanLin x` has zero least-squares residual. -/
@[simp, grind =] theorem trueResidual_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    trueResidual A (A.toEuclideanLin x) = 0 := by
  rw [trueResidual_eq_one_sub_mul_pinv, ← toEuclideanLin_mul_apply, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_pinv_mul_self, sub_self, map_zero, LinearMap.zero_apply]

/-- Euclidean-operator orthogonality $A^T r^* = 0$ of the least-squares residual. -/
@[simp, grind =] theorem transpose_toEuclideanLin_trueResidual {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Aᵀ.toEuclideanLin (trueResidual A b) = 0 := by
  rw [trueResidual_def, map_sub, ← toEuclideanLin_mul_apply, trueSol_normal_eq, sub_self]

/-- Coordinate matrix-vector orthogonality `Aᵀ *ᵥ (trueResidual A b).ofLp = 0`. -/
@[simp, grind =] theorem transpose_mulVec_trueResidual {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Aᵀ *ᵥ (trueResidual A b).ofLp = 0 :=
  congrArg WithLp.ofLp (transpose_toEuclideanLin_trueResidual A b)

/-- `trueSol A b = 0` if and only if `b` is orthogonal to the column space of `A`
(`Aᵀ *ᵥ b.ofLp = 0`). -/
theorem trueSol_eq_zero_iff_transpose_mulVec_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    trueSol A b = 0 ↔ Aᵀ *ᵥ b.ofLp = 0 := by
  refine ⟨fun hx ↦ ?_, fun hb ↦ ?_⟩
  · have hr : trueResidual A b = b := by rw [trueResidual_def, hx, map_zero, sub_zero]
    simpa only [hr] using transpose_mulVec_trueResidual A b
  · have hpinv : A.pinv = (A.pinv * A.pinvᵀ) * Aᵀ := by
      have h1 : A.pinv = A.pinv * (A * A.pinv)ᴴ := by
        rw [(Matrix.isHermitian_mul_pinv A).eq, ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
      simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.mul_assoc] using h1
    have hATb : Aᵀ.toEuclideanLin b = 0 := WithLp.ofLp_injective 2 hb
    rw [trueSol_def, hpinv, toEuclideanLin_mul_apply, hATb, map_zero]

@[simp, grind =] theorem trueSol_trueResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    trueSol A (trueResidual A b) = 0 :=
  (trueSol_eq_zero_iff_transpose_mulVec_eq_zero A (trueResidual A b)).mpr
    (transpose_mulVec_trueResidual A b)

@[simp, grind =] theorem trueResidual_trueResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    trueResidual A (trueResidual A b) = trueResidual A b := by
  rw [trueResidual_def, trueSol_trueResidual, map_zero, sub_zero]

/-- Pythagorean norm identity $\|b\|_2^2 = \|A x^*\|_2^2 + \|r^*\|_2^2$. -/
theorem norm_sq_eq_trueSol_add_trueResidual_sq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ‖b‖ ^ 2 = ‖A.toEuclideanLin (trueSol A b)‖ ^ 2 + ‖trueResidual A b‖ ^ 2 := by
  have h := Matrix.norm_toEuclideanLin_sub_sq_eq_pinv A b 0
  simpa only [map_zero, zero_sub, map_neg, norm_neg, ← trueSol_def,
    ← trueResidual_eq_one_sub_mul_pinv] using h

/-- Contraction bound `‖trueResidual A b‖ ≤ ‖b‖` for the orthogonal residual projection. -/
theorem norm_trueResidual_le_norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ‖trueResidual A b‖ ≤ ‖b‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_eq_trueSol_add_trueResidual_sq A b]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- Triangle bound $\|b\|_2 \le \|A\|_2 \|x^*\|_2 + \|r^*\|_2$ on the right-hand side. -/
theorem norm_le_opNorm_mul_trueSol_add_trueResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    ‖b‖ ≤ ‖A‖ * ‖trueSol A b‖ + ‖trueResidual A b‖ := by
  have hb : b = A.toEuclideanLin (trueSol A b) + trueResidual A b := by
    rw [trueResidual_def, add_sub_cancel]
  exact (hb ▸ norm_add_le _ _).trans (add_le_add (norm_toEuclideanLin_le A _) le_rfl)

end StandingLeastSquares

/-! ### 2. Exact and perturbed least-squares system iterative refinement -/

section LeastSquaresSystemIR

/-- Exact residual $r_i = b - A x_i \in \mathbb{R}^m$ at iterate $x_i \in \mathbb{R}^n$ in the
least-squares system iterative refinement method. -/
noncomputable def lsSystemResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  b - A.toEuclideanLin x_i

/-- Definitional expansion of `Papers.arxiv_2405_18363.lsSystemResidual`. -/
theorem lsSystemResidual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    lsSystemResidual A b x_i = b - A.toEuclideanLin x_i := by rfl

@[simp, grind =] theorem lsSystemResidual_zero_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : lsSystemResidual A b 0 = b := by
  simp [lsSystemResidual_def]

@[simp, grind =] theorem lsSystemResidual_zero_left {m n : ℕ} (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) :
    lsSystemResidual (0 : Matrix (Fin m) (Fin n) ℝ) b x_i = b := by
  simp [lsSystemResidual_def]

/-- `lsSystemResidual` coincides with `Matrix.linearResidual`. -/
theorem lsSystemResidual_eq_linearResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    lsSystemResidual A b x_i = A.linearResidual b x_i :=
  (Matrix.linearResidual_def A b x_i).symm

/-- Decomposition $r_i = r^* + A (x^* - x_i)$ of the iterate residual into the true least-squares
residual and the column-space error image. -/
theorem lsSystemResidual_eq_trueResidual_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    lsSystemResidual A b x_i = trueResidual A b + A.toEuclideanLin (trueSol A b - x_i) := by
  rw [lsSystemResidual_def, trueResidual_def, map_sub]; abel

/-- At the true solution $x_i = x^*$, the iterate residual equals $r^*$. -/
@[simp, grind =] theorem lsSystemResidual_trueSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    lsSystemResidual A b (trueSol A b) = trueResidual A b := by rfl

/-- Exact correction $\delta x_i = A^\dagger r_i \in \mathbb{R}^n$ solving
$\min_{\delta x} \|r_i - A \delta x\|_2$. -/
noncomputable def lsSystemExactCorrection {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  A.pinv.toEuclideanLin (lsSystemResidual A b x_i)

/-- Definitional expansion of `Papers.arxiv_2405_18363.lsSystemExactCorrection`. -/
theorem lsSystemExactCorrection_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    lsSystemExactCorrection A b x_i = A.pinv.toEuclideanLin (lsSystemResidual A b x_i) := by rfl

/-- `lsSystemExactCorrection A b x_i` is a Euclidean least-squares minimizer for
`(A, lsSystemResidual A b x_i)`. -/
theorem isLeastSquaresSol_lsSystemExactCorrection {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    A.IsLeastSquaresSol (lsSystemResidual A b x_i) (lsSystemExactCorrection A b x_i) :=
  Matrix.isLeastSquaresSol_pinv A (lsSystemResidual A b x_i)

/-- At $x_i = x^*$, the exact correction vanishes ($\delta x_i = 0$). -/
@[simp, grind =] theorem lsSystemExactCorrection_trueSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    lsSystemExactCorrection A b (trueSol A b) = 0 := by
  rw [lsSystemExactCorrection_def, lsSystemResidual_trueSol, ← trueSol_def, trueSol_trueResidual]

/-- Under full column rank (`Function.Injective A.mulVec`), the exact least-squares correction
equals the exact forward error $x^* - x_i$. -/
theorem lsSystemExactCorrection_eq_sub {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) :
    lsSystemExactCorrection A b x_i = trueSol A b - x_i := by
  rw [lsSystemExactCorrection_def, lsSystemResidual_def, ← trueSol_def, trueSol_sub,
    trueSol_toEuclideanLin_of_injective hA]

/-- Exact subproblem residual $r_{\delta x_i} = r_i - A \delta x_i \in \mathbb{R}^m$ of the
correction equation. -/
noncomputable def lsSystemCorrectionResidual {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  lsSystemResidual A b x_i - A.toEuclideanLin (lsSystemExactCorrection A b x_i)

/-- Definitional expansion of `Papers.arxiv_2405_18363.lsSystemCorrectionResidual`. -/
theorem lsSystemCorrectionResidual_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    lsSystemCorrectionResidual A b x_i =
      lsSystemResidual A b x_i - A.toEuclideanLin (lsSystemExactCorrection A b x_i) := by rfl

/-- For every iterate $x_i$, the minimum residual $r_{\delta x_i} = r_i - A \delta x_i$ of the
correction subproblem equals the true least-squares residual $r^* = b - A x^*$. -/
@[simp, grind =] theorem lsSystemCorrectionResidual_eq_trueResidual {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) :
    lsSystemCorrectionResidual A b x_i = trueResidual A b := by
  calc lsSystemCorrectionResidual A b x_i
      = trueResidual A (lsSystemResidual A b x_i) := rfl
    _ = trueResidual A (b - A.toEuclideanLin x_i) := rfl
    _ = trueResidual A b - trueResidual A (A.toEuclideanLin x_i) := by
          rw [sub_eq_add_neg, trueResidual_add, ← neg_one_smul ℝ (A.toEuclideanLin x_i),
            trueResidual_smul, neg_one_smul, ← sub_eq_add_neg]
    _ = trueResidual A b := by rw [trueResidual_toEuclideanLin, sub_zero]

/-- Exact one-step iterate $x_{i+1} = x_i + \delta x_i$ in the least-squares system approach. -/
noncomputable def lsSystemExactStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x_i + lsSystemExactCorrection A b x_i

/-- Definitional expansion of `Papers.arxiv_2405_18363.lsSystemExactStep`. -/
theorem lsSystemExactStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n)) :
    lsSystemExactStep A b x_i = x_i + lsSystemExactCorrection A b x_i := by rfl

@[simp, grind =] theorem lsSystemExactStep_trueSol {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    lsSystemExactStep A b (trueSol A b) = trueSol A b := by
  rw [lsSystemExactStep_def, lsSystemExactCorrection_trueSol, add_zero]

/-- Under full column rank (`Function.Injective A.mulVec`), exact-arithmetic least-squares system
iterative refinement converges to `trueSol A b` in a single step from any initial `x_i`. -/
theorem lsSystemExactStep_eq_trueSol {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) :
    lsSystemExactStep A b x_i = trueSol A b := by
  rw [lsSystemExactStep_def, lsSystemExactCorrection_eq_sub hA, add_sub_cancel]

/-- Backward-perturbed Householder-QR correction
$\delta \widehat{x}_i = (A + \Delta A)^\dagger (r_i + \Delta r)$ in precision $u$ (with exact
residual $r_i = b - A x_i$). -/
noncomputable def lsSystemPerturbedCorrection {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n))
    (ΔA : Matrix (Fin m) (Fin n) ℝ) (Δr : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  (A + ΔA).pinv.toEuclideanLin (lsSystemResidual A b x_i + Δr)

/-- Definitional expansion of `Papers.arxiv_2405_18363.lsSystemPerturbedCorrection`. -/
theorem lsSystemPerturbedCorrection_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n))
    (ΔA : Matrix (Fin m) (Fin n) ℝ) (Δr : EuclideanSpace ℝ (Fin m)) :
    lsSystemPerturbedCorrection A b x_i ΔA Δr =
      (A + ΔA).pinv.toEuclideanLin (lsSystemResidual A b x_i + Δr) := by rfl

@[simp, grind =] theorem lsSystemPerturbedCorrection_zero_pert {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) :
    lsSystemPerturbedCorrection A b x_i 0 0 = lsSystemExactCorrection A b x_i := by
  simp [lsSystemPerturbedCorrection_def, lsSystemExactCorrection_def]

/-- Perturbed one-step update $\widehat{x}_{i+1} = x_i + \delta \widehat{x}_i$ in the
least-squares system approach. -/
noncomputable def lsSystemPerturbedStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n))
    (ΔA : Matrix (Fin m) (Fin n) ℝ) (Δr : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) :=
  x_i + lsSystemPerturbedCorrection A b x_i ΔA Δr

/-- Definitional expansion of `Papers.arxiv_2405_18363.lsSystemPerturbedStep`. -/
theorem lsSystemPerturbedStep_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x_i : EuclideanSpace ℝ (Fin n))
    (ΔA : Matrix (Fin m) (Fin n) ℝ) (Δr : EuclideanSpace ℝ (Fin m)) :
    lsSystemPerturbedStep A b x_i ΔA Δr =
      x_i + lsSystemPerturbedCorrection A b x_i ΔA Δr := by rfl

@[simp, grind =] theorem lsSystemPerturbedStep_zero_pert {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) :
    lsSystemPerturbedStep A b x_i 0 0 = lsSystemExactStep A b x_i := by
  simp [lsSystemPerturbedStep_def, lsSystemExactStep_def]

@[simp, grind =] theorem lsSystemPerturbedStep_trueSol_sub_trueSol {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (ΔA : Matrix (Fin m) (Fin n) ℝ) (Δr : EuclideanSpace ℝ (Fin m)) :
    lsSystemPerturbedStep A b (trueSol A b) ΔA Δr - trueSol A b =
      lsSystemPerturbedCorrection A b (trueSol A b) ΔA Δr :=
  add_sub_cancel_left (trueSol A b) _

/-- Under full column rank (`Function.Injective A.mulVec`), the forward error of the updated
iterate $\widehat{x}_{i+1} - x^*$ coincides with the correction error
$\delta \widehat{x}_i - \delta x_i$. -/
theorem lsSystemPerturbedStep_sub_trueSol_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) (ΔA : Matrix (Fin m) (Fin n) ℝ)
    (Δr : EuclideanSpace ℝ (Fin m)) :
    lsSystemPerturbedStep A b x_i ΔA Δr - trueSol A b =
      lsSystemPerturbedCorrection A b x_i ΔA Δr - lsSystemExactCorrection A b x_i := by
  rw [lsSystemPerturbedStep_def, ← lsSystemExactStep_eq_trueSol hA b x_i, lsSystemExactStep_def]
  abel

end LeastSquaresSystemIR

/-! ### 3. Householder-QR least-squares forward error bounds -/

section ForwardErrorBounds

private lemma gammaTilde_le_sqrt_mul_gammaTilde (m n : ℕ) {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hlt : c * ((m * n : ℕ) : ℝ) * u < 1) :
    FloatingPoint.gammaTilde c (m * n) u ≤
      Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ Real.sqrt n :=
      Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn)
    exact le_mul_of_one_le_left (FloatingPoint.gammaTilde_nonneg hc hu hlt) h1

/-- **Spectral-norm Householder-QR correction forward error bound**: under full column rank of `A`,
`‖ΔA‖ ≤ γ̃_{mn} * ‖A‖`, `‖Δr‖ ≤ γ̃_{mn} * ‖r_i‖`, and `γ̃_{mn} * κ₂(A) < 1`, the perturbed matrix
`A + ΔA` has full column rank, `lsSystemPerturbedCorrection A b x_i ΔA Δr` uniquely minimizes
`‖(r_i + Δr) - (A + ΔA) δx‖₂`, and `‖δx̂_i - δx_i‖` satisfies the explicit Wedin bound with
`ε = FloatingPoint.gammaTilde c (m * n) u`. -/
theorem lsSystem_forward_error_of_opNorm_le {m n : ℕ} {A ΔA : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) (Δr : EuclideanSpace ℝ (Fin m)) {c u : ℝ}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hlt : c * ((m * n : ℕ) : ℝ) * u < 1)
    (hΔA : ‖ΔA‖ ≤ FloatingPoint.gammaTilde c (m * n) u * ‖A‖)
    (hΔr : ‖Δr‖ ≤ FloatingPoint.gammaTilde c (m * n) u * ‖lsSystemResidual A b x_i‖)
    (hcond : FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A < 1) :
    let γ := FloatingPoint.gammaTilde c (m * n) u
    Function.Injective (A + ΔA).mulVec ∧
      ((A + ΔA).IsLeastSquaresSol (lsSystemResidual A b x_i + Δr)
          (lsSystemPerturbedCorrection A b x_i ΔA Δr) ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          (A + ΔA).IsLeastSquaresSol (lsSystemResidual A b x_i + Δr) y →
            y = lsSystemPerturbedCorrection A b x_i ΔA Δr) ∧
      ‖lsSystemPerturbedCorrection A b x_i ΔA Δr - lsSystemExactCorrection A b x_i‖ ≤
        (γ / (1 - γ * rectCondNumber A)) *
          (2 * rectCondNumber A * ‖lsSystemExactCorrection A b x_i‖ +
            (rectCondNumber A + rectCondNumber A ^ 2 / (1 - γ * rectCondNumber A)) *
              (‖lsSystemCorrectionResidual A b x_i‖ / ‖A‖)) :=
  Matrix.wedin_leastSquares_perturbation hA (lsSystemResidual A b x_i) Δr
    (FloatingPoint.gammaTilde_nonneg hc hu hlt) hΔA hΔr hcond

/-- **Frobenius-norm Householder-QR correction forward error bound**: under full column rank of
`A`, backward-stability bounds `‖ΔA‖_F ≤ γ̃_{mn} * ‖A‖_F` and `‖Δr‖ ≤ γ̃_{mn} * ‖r_i‖`, and
`ε * κ₂(A) < 1` with `ε := √n * γ̃_{mn}`, `A + ΔA` has full column rank,
`lsSystemPerturbedCorrection A b x_i ΔA Δr` uniquely solves the perturbed correction least-squares
problem, and `‖δx̂_i - δx_i‖` satisfies the explicit Wedin forward error bound. -/
theorem lsSystem_forward_error_of_frobenius_le {m n : ℕ} {A ΔA : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) (Δr : EuclideanSpace ℝ (Fin m)) {c u : ℝ}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hlt : c * ((m * n : ℕ) : ℝ) * u < 1)
    (hΔA : Real.sqrt (∑ p : Fin m, ∑ q : Fin n, (ΔA p q) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u *
        Real.sqrt (∑ p : Fin m, ∑ q : Fin n, (A p q) ^ 2))
    (hΔr : ‖Δr‖ ≤ FloatingPoint.gammaTilde c (m * n) u * ‖lsSystemResidual A b x_i‖)
    (hcond : Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A < 1) :
    let ε := Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u
    Function.Injective (A + ΔA).mulVec ∧
      ((A + ΔA).IsLeastSquaresSol (lsSystemResidual A b x_i + Δr)
          (lsSystemPerturbedCorrection A b x_i ΔA Δr) ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          (A + ΔA).IsLeastSquaresSol (lsSystemResidual A b x_i + Δr) y →
            y = lsSystemPerturbedCorrection A b x_i ΔA Δr) ∧
      ‖lsSystemPerturbedCorrection A b x_i ΔA Δr - lsSystemExactCorrection A b x_i‖ ≤
        (ε / (1 - ε * rectCondNumber A)) *
          (2 * rectCondNumber A * ‖lsSystemExactCorrection A b x_i‖ +
            (rectCondNumber A + rectCondNumber A ^ 2 / (1 - ε * rectCondNumber A)) *
              (‖lsSystemCorrectionResidual A b x_i‖ / ‖A‖)) := by
  have hγ_nn : 0 ≤ FloatingPoint.gammaTilde c (m * n) u :=
    FloatingPoint.gammaTilde_nonneg hc hu hlt
  have hε_nn : 0 ≤ Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u :=
    mul_nonneg (Real.sqrt_nonneg _) hγ_nn
  have hΔA_op : ‖ΔA‖ ≤ Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * ‖A‖ := by
    simpa only [Fintype.card_fin] using Matrix.l2_opNorm_le_sqrt_card_mul_of_frobenius_le hγ_nn hΔA
  have hΔr_op : ‖Δr‖ ≤
      (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u) * ‖lsSystemResidual A b x_i‖ :=
    hΔr.trans (mul_le_mul_of_nonneg_right (gammaTilde_le_sqrt_mul_gammaTilde m n hc hu hlt)
      (norm_nonneg _))
  exact Matrix.wedin_leastSquares_perturbation hA (lsSystemResidual A b x_i) Δr
    hε_nn hΔA_op hΔr_op hcond

/-- **One-step iterate forward error bound** under Frobenius Householder-QR perturbations: rewrites
`lsSystem_forward_error_of_frobenius_le` directly in terms of `‖x̂_{i+1} - x*‖`, `‖x* - x_i‖`, and
the invariant least-squares residual norm `‖trueResidual A b‖`. -/
theorem lsSystem_step_forward_error_of_frobenius_le {m n : ℕ} {A ΔA : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (x_i : EuclideanSpace ℝ (Fin n)) (Δr : EuclideanSpace ℝ (Fin m)) {c u : ℝ}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hlt : c * ((m * n : ℕ) : ℝ) * u < 1)
    (hΔA : Real.sqrt (∑ p : Fin m, ∑ q : Fin n, (ΔA p q) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u *
        Real.sqrt (∑ p : Fin m, ∑ q : Fin n, (A p q) ^ 2))
    (hΔr : ‖Δr‖ ≤ FloatingPoint.gammaTilde c (m * n) u * ‖lsSystemResidual A b x_i‖)
    (hcond : Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A < 1) :
    let ε := Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u
    ‖lsSystemPerturbedStep A b x_i ΔA Δr - trueSol A b‖ ≤
      (ε / (1 - ε * rectCondNumber A)) *
        (2 * rectCondNumber A * ‖trueSol A b - x_i‖ +
          (rectCondNumber A + rectCondNumber A ^ 2 / (1 - ε * rectCondNumber A)) *
            (‖trueResidual A b‖ / ‖A‖)) := by
  have hbound :=
    (lsSystem_forward_error_of_frobenius_le hA b x_i Δr hc hu hlt hΔA hΔr hcond).2.2
  rwa [← lsSystemPerturbedStep_sub_trueSol_eq hA b x_i ΔA Δr,
    lsSystemExactCorrection_eq_sub hA b x_i, lsSystemCorrectionResidual_eq_trueResidual] at hbound

end ForwardErrorBounds

/-! ### 4. Recognition of the true solution and the Golub–Wilkinson condition -/

section GolubWilkinson

/-- The **Golub–Wilkinson condition**
$\kappa_2(A)^2 \frac{\|r^*\|_2}{\|A\|_2 \|x^*\|_2} < 1$ governing whether the least-squares system
approach recognizes $x^*$ to working precision $u$ (independent of $u$ and $u_r$). -/
def GolubWilkinsonCond {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : Prop :=
  rectCondNumber A ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) < 1

/-- Definitional expansion of `Papers.arxiv_2405_18363.GolubWilkinsonCond`. -/
theorem golubWilkinsonCond_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    GolubWilkinsonCond A b =
      (rectCondNumber A ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) < 1) := by rfl

@[simp, grind =] theorem golubWilkinsonCond_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} :
    GolubWilkinsonCond A b ↔
      rectCondNumber A ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) < 1 := by rfl

/-- Whenever the least-squares residual vanishes (`trueResidual A b = 0`), `GolubWilkinsonCond A b`
holds. -/
theorem golubWilkinsonCond_of_trueResidual_eq_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hr : trueResidual A b = 0) :
    GolubWilkinsonCond A b := by
  simp [hr]

/-- For every nontrivial compatible least-squares problem (`A ≠ 0`, `trueSol A b ≠ 0`, and
`trueResidual A b = 0`), the normalization denominator `‖A‖ * ‖trueSol A b‖` is strictly positive
and `GolubWilkinsonCond A b` holds unconditionally. -/
theorem golubWilkinsonCond_compatible {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} (hA : A ≠ 0) (hx : trueSol A b ≠ 0)
    (hr : trueResidual A b = 0) :
    0 < ‖A‖ * ‖trueSol A b‖ ∧ GolubWilkinsonCond A b :=
  ⟨mul_pos (norm_pos_iff.mpr hA) (norm_pos_iff.mpr hx),
    golubWilkinsonCond_of_trueResidual_eq_zero hr⟩

private lemma pinv_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    (c • A).pinv = c⁻¹ • A.pinv := by
  by_cases hc : c = 0
  · subst hc; simp
  · refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (Matrix.isMoorePenroseInverse_iff.mpr ?_)
    have hL : (c • A) * (c⁻¹ • A.pinv) = A * A.pinv := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    have hR : (c⁻¹ • A.pinv) * (c • A) = A.pinv * A := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact ⟨by rw [hL, Matrix.mul_smul, Matrix.mul_pinv_mul_self],
      by rw [hR, Matrix.mul_smul, Matrix.pinv_mul_self_mul_pinv],
      hL ▸ Matrix.isHermitian_mul_pinv A, hR ▸ Matrix.isHermitian_pinv_mul A⟩

/-- **Dimensionless scale and precision invariance of `GolubWilkinsonCond`**: `GolubWilkinsonCond`
depends solely on `(A, b)` (neither on `u` nor on `u_r`) and is invariant under arbitrary nonzero
scalar rescalings `α • A` and `β • b`. -/
theorem golubWilkinsonCond_smul_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    GolubWilkinsonCond (α • A) (β • b) ↔ GolubWilkinsonCond A b := by
  have hx : trueSol (α • A) (β • b) = (α⁻¹ * β) • trueSol A b := by
    simp only [trueSol_def, pinv_smul, map_smul, LinearMap.smul_apply, smul_smul]
    rw [mul_comm]
  have hr : trueResidual (α • A) (β • b) = β • trueResidual A b := by
    simp only [trueResidual_def, hx, map_smul, LinearMap.smul_apply, smul_smul]
    rw [show (α⁻¹ * β) * α = β by rw [mul_comm, mul_inv_cancel_left₀ hα β], ← smul_sub]
  have hnum : ‖trueResidual (α • A) (β • b)‖ = |β| * ‖trueResidual A b‖ := by
    rw [hr, norm_smul, Real.norm_eq_abs]
  have hden : ‖α • A‖ * ‖trueSol (α • A) (β • b)‖ = |β| * (‖A‖ * ‖trueSol A b‖) := by
    rw [hx, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv]
    calc |α| * ‖A‖ * (|α|⁻¹ * |β| * ‖trueSol A b‖)
        = (|α| * |α|⁻¹) * |β| * (‖A‖ * ‖trueSol A b‖) := by ring
      _ = |β| * (‖A‖ * ‖trueSol A b‖) := by
          rw [mul_inv_cancel₀ (abs_ne_zero.mpr hα), one_mul]
  rw [golubWilkinsonCond_iff, golubWilkinsonCond_iff, Matrix.rectCondNumber_smul_of_ne_zero A hα,
    hnum, hden, mul_div_mul_left _ _ (abs_ne_zero.mpr hβ)]

/-- Explicit forward bound on the computed update `δx̂_i` when starting from the exact solution
`x_i = trueSol A b` under spectral perturbation level `γ = FloatingPoint.gammaTilde c (m * n) u`. -/
theorem lsSystem_trueSol_update_le_of_opNorm_le {m n : ℕ} {A ΔA : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) (b : EuclideanSpace ℝ (Fin m))
    (Δr : EuclideanSpace ℝ (Fin m)) {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hlt : c * ((m * n : ℕ) : ℝ) * u < 1)
    (hΔA : ‖ΔA‖ ≤ FloatingPoint.gammaTilde c (m * n) u * ‖A‖)
    (hΔr : ‖Δr‖ ≤ FloatingPoint.gammaTilde c (m * n) u * ‖trueResidual A b‖)
    (hcond : FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A < 1) :
    let γ := FloatingPoint.gammaTilde c (m * n) u
    ‖lsSystemPerturbedCorrection A b (trueSol A b) ΔA Δr‖ ≤
      (γ / (1 - γ * rectCondNumber A)) *
        (rectCondNumber A + rectCondNumber A ^ 2 / (1 - γ * rectCondNumber A)) *
          (‖trueResidual A b‖ / ‖A‖) := by
  have h := (lsSystem_forward_error_of_opNorm_le hA b (trueSol A b) Δr hc hu hlt hΔA
    (by simpa only [lsSystemResidual_trueSol] using hΔr) hcond).2.2
  simpa only [lsSystemExactCorrection_trueSol, sub_zero, norm_zero, mul_zero, zero_add,
    lsSystemCorrectionResidual_eq_trueResidual, mul_assoc] using h

/-- **Sufficiency of `GolubWilkinsonCond` for solution recognition at `x_i = x*`**: if `A` has full
column rank, `trueSol A b ≠ 0`, `GolubWilkinsonCond A b` holds, and the perturbation level `ε`
satisfies `0 ≤ ε`, `‖ΔA‖ ≤ ε * ‖A‖`, `‖Δr‖ ≤ ε * ‖lsSystemResidual A b (trueSol A b)‖`, and
`ε * rectCondNumber A ≤ 1 / 2`, then the relative computed correction at `trueSol A b` is at most
`6 * ε`. -/
theorem lsSystem_recognition_of_golubWilkinsonCond {m n : ℕ} {A ΔA : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective A.mulVec) {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0)
    (hgw : GolubWilkinsonCond A b) (Δr : EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : 0 ≤ ε)
    (hΔA : ‖ΔA‖ ≤ ε * ‖A‖)
    (hΔr : ‖Δr‖ ≤ ε * ‖lsSystemResidual A b (trueSol A b)‖)
    (hcond : ε * rectCondNumber A ≤ 1 / 2) :
    ‖lsSystemPerturbedCorrection A b (trueSol A b) ΔA Δr‖ / ‖trueSol A b‖ ≤ 6 * ε := by
  have hAne : A ≠ 0 := fun h0 ↦ hx (by simp [h0])
  have hx_pos : 0 < ‖trueSol A b‖ := norm_pos_iff.mpr hx
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hAne
  have hκ_ge : 1 ≤ rectCondNumber A := Matrix.one_le_rectCondNumber_of_ne_zero hAne
  have hcond_lt : ε * rectCondNumber A < 1 := by linarith
  have hden_ge : 1 / 2 ≤ 1 - ε * rectCondNumber A := by linarith
  have hden_pos : 0 < 1 - ε * rectCondNumber A := by linarith
  have hcorr : ‖lsSystemPerturbedCorrection A b (trueSol A b) ΔA Δr‖ ≤
      (ε / (1 - ε * rectCondNumber A)) *
        (rectCondNumber A + rectCondNumber A ^ 2 / (1 - ε * rectCondNumber A)) *
          (‖trueResidual A b‖ / ‖A‖) := by
    rw [lsSystemPerturbedCorrection_def, lsSystemResidual_trueSol]
    exact (Matrix.wedin_leastSquares_perturbation_of_transpose_mulVec_eq_zero hA
      (transpose_mulVec_trueResidual A b) hε hΔA
      (by simpa only [lsSystemResidual_trueSol] using hΔr) hcond_lt).2
  have hfac1 : ε / (1 - ε * rectCondNumber A) ≤ 2 * ε := by
    rw [div_le_iff₀ hden_pos]; nlinarith
  have hfac2 : rectCondNumber A + rectCondNumber A ^ 2 / (1 - ε * rectCondNumber A) ≤
      3 * rectCondNumber A ^ 2 := by
    have hκ_le_sq : rectCondNumber A ≤ rectCondNumber A ^ 2 := by nlinarith
    have hdiv_le :
        rectCondNumber A ^ 2 / (1 - ε * rectCondNumber A) ≤ 2 * rectCondNumber A ^ 2 := by
      rw [div_le_iff₀ hden_pos]; nlinarith [sq_nonneg (rectCondNumber A)]
    linarith
  have hprod : (ε / (1 - ε * rectCondNumber A)) *
      (rectCondNumber A + rectCondNumber A ^ 2 / (1 - ε * rectCondNumber A)) ≤
      6 * ε * rectCondNumber A ^ 2 :=
    (mul_le_mul hfac1 hfac2 (by positivity) (by positivity)).trans_eq (by ring)
  have hcorr_6 : ‖lsSystemPerturbedCorrection A b (trueSol A b) ΔA Δr‖ ≤
      (6 * ε * rectCondNumber A ^ 2) * (‖trueResidual A b‖ / ‖A‖) :=
    hcorr.trans (mul_le_mul_of_nonneg_right hprod (by positivity))
  rw [div_le_iff₀ hx_pos]
  have hgw_le : rectCondNumber A ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) ≤ 1 :=
    (golubWilkinsonCond_iff.mp hgw).le
  have hgw_mul : rectCondNumber A ^ 2 * (‖trueResidual A b‖ / ‖A‖) ≤ ‖trueSol A b‖ := by
    have h1 := mul_le_mul_of_nonneg_right hgw_le hx_pos.le
    rwa [one_mul, show rectCondNumber A ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) *
        ‖trueSol A b‖ = rectCondNumber A ^ 2 * (‖trueResidual A b‖ / ‖A‖) by
      have hx_ne : ‖trueSol A b‖ ≠ 0 := hx_pos.ne'
      field_simp] at h1
  calc ‖lsSystemPerturbedCorrection A b (trueSol A b) ΔA Δr‖
      ≤ (6 * ε) * (rectCondNumber A ^ 2 * (‖trueResidual A b‖ / ‖A‖)) := by
          simpa only [mul_assoc] using hcorr_6
    _ ≤ 6 * ε * ‖trueSol A b‖ := mul_le_mul_of_nonneg_left hgw_mul (by positivity)

/-- **Householder-QR working-precision recognition (`O(u)`) under `GolubWilkinsonCond`**: under
Frobenius backward-error bounds with `c * (m * n) * u ≤ 1 / 2` and
`√n * γ̃_{mn} * κ₂(A) ≤ 1 / 2`, starting from `x_i = trueSol A b` produces a relative update
bounded both by `6 * √n * γ̃_{mn}` and by `12 * √n * c * (m * n) * u`. -/
theorem lsSystem_recognition_frobenius_of_golubWilkinsonCond {m n : ℕ}
    {A ΔA : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective A.mulVec)
    {b : EuclideanSpace ℝ (Fin m)} (hx : trueSol A b ≠ 0) (hgw : GolubWilkinsonCond A b)
    (Δr : EuclideanSpace ℝ (Fin m)) {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hle : c * ((m * n : ℕ) : ℝ) * u ≤ 1 / 2)
    (hΔA : Real.sqrt (∑ p : Fin m, ∑ q : Fin n, (ΔA p q) ^ 2) ≤
      FloatingPoint.gammaTilde c (m * n) u *
        Real.sqrt (∑ p : Fin m, ∑ q : Fin n, (A p q) ^ 2))
    (hΔr : ‖Δr‖ ≤ FloatingPoint.gammaTilde c (m * n) u * ‖lsSystemResidual A b (trueSol A b)‖)
    (hcond : Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * rectCondNumber A ≤ 1 / 2) :
    let ε := Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u
    ‖lsSystemPerturbedCorrection A b (trueSol A b) ΔA Δr‖ / ‖trueSol A b‖ ≤ 6 * ε ∧
      ‖lsSystemPerturbedCorrection A b (trueSol A b) ΔA Δr‖ / ‖trueSol A b‖ ≤
        12 * Real.sqrt n * c * ((m * n : ℕ) : ℝ) * u := by
  have hlt : c * ((m * n : ℕ) : ℝ) * u < 1 := by linarith
  have hγ_nn : 0 ≤ FloatingPoint.gammaTilde c (m * n) u :=
    FloatingPoint.gammaTilde_nonneg hc hu hlt
  have hε_nn : 0 ≤ Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u :=
    mul_nonneg (Real.sqrt_nonneg _) hγ_nn
  have hΔA_op : ‖ΔA‖ ≤ Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u * ‖A‖ := by
    simpa only [Fintype.card_fin] using Matrix.l2_opNorm_le_sqrt_card_mul_of_frobenius_le hγ_nn hΔA
  have hΔr_op : ‖Δr‖ ≤
      (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u) *
        ‖lsSystemResidual A b (trueSol A b)‖ :=
    hΔr.trans (mul_le_mul_of_nonneg_right (gammaTilde_le_sqrt_mul_gammaTilde m n hc hu hlt)
      (norm_nonneg _))
  have hrec :=
    lsSystem_recognition_of_golubWilkinsonCond hA hx hgw Δr hε_nn hΔA_op hΔr_op hcond
  have hlin : 6 * (Real.sqrt n * FloatingPoint.gammaTilde c (m * n) u) ≤
      12 * Real.sqrt n * c * ((m * n : ℕ) : ℝ) * u := by
    have hγ2 := FloatingPoint.gammaTilde_le_two_mul hc hu hle
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hγ2 (Real.sqrt_nonneg _))
      (by norm_num)).trans_eq (by ring)
  exact ⟨hrec, hrec.trans hlin⟩

private lemma golubWilkinson_fin_three_two_core {σ ρ u : ℝ} (hσ : 1 < σ) (hρ : 0 < ρ)
    (hu : 0 < u) (huσ : u * σ < 1) :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![σ, 0], ![0, 1], ![0, 0]]
    let b : EuclideanSpace ℝ (Fin 3) :=
      A.toEuclideanLin (WithLp.toLp 2 ![1, 0]) + WithLp.toLp 2 ![0, 0, ρ]
    let ΔA : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 0], ![0, -u * σ]]
    Function.Injective A.mulVec ∧ rectCondNumber A = σ ∧ trueSol A b ≠ 0 ∧
      Real.sqrt (∑ p : Fin 3, ∑ q : Fin 2, (ΔA p q) ^ 2) ≤
        u * Real.sqrt (∑ p : Fin 3, ∑ q : Fin 2, (A p q) ^ 2) ∧
      ‖ΔA‖ ≤ u * ‖A‖ ∧
      rectCondNumber A ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) = σ * ρ ∧
      ‖lsSystemPerturbedStep A b (trueSol A b) ΔA 0 - trueSol A b‖ / ‖trueSol A b‖ =
        (u * σ / (1 + u ^ 2 * σ ^ 2)) * ρ := by
  dsimp only
  set A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![σ, 0], ![0, 1], ![0, 0]]
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, ρ]
  set b : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin x₀ + r
  set ΔA : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 0], ![0, -u * σ]]
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  obtain ⟨hinjA, hnormA, hcondA, hATr, hnorm_r, hnorm_ΔA, -, hpert⟩ :=
    Matrix.wedin_leastSquares_cond_sq_sharp_fin_three_two hσ hρ hu huσ
  have hx_sol : trueSol A b = x₀ := by
    rw [trueSol_add, trueSol_toEuclideanLin_of_injective hinjA,
      (trueSol_eq_zero_iff_transpose_mulVec_eq_zero A r).mpr hATr, add_zero]
  have hnorm_x₀ : ‖x₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [x₀]
  have hx_ne : trueSol A b ≠ 0 := by
    rw [hx_sol]; exact fun h ↦ by norm_num [h] at hnorm_x₀
  have hr_eq : trueResidual A b = r := by
    rw [trueResidual_def, hx_sol]; dsimp [b]; abel
  have hfrob : Real.sqrt (∑ p : Fin 3, ∑ q : Fin 2, (ΔA p q) ^ 2) ≤
      u * Real.sqrt (∑ p : Fin 3, ∑ q : Fin 2, (A p q) ^ 2) := by
    have hsum_ΔA : (∑ p : Fin 3, ∑ q : Fin 2, (ΔA p q) ^ 2) = u ^ 2 * σ ^ 2 := by
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, ΔA, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    have hsum_A : (∑ p : Fin 3, ∑ q : Fin 2, (A p q) ^ 2) = σ ^ 2 + 1 := by
      simp only [Fin.sum_univ_three, Fin.sum_univ_two, A, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_fin_one, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    rw [hsum_ΔA, hsum_A]
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hu.le (Real.sqrt_nonneg _))).mp ?_
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg u]
  have hgw_val : rectCondNumber A ^ 2 * (‖trueResidual A b‖ / (‖A‖ * ‖trueSol A b‖)) = σ * ρ := by
    rw [hcondA, hr_eq, hnorm_r, hnormA, hx_sol, hnorm_x₀, mul_one]
    have hσ_ne : σ ≠ 0 := hσ_pos.ne'
    field_simp
  have hstep_val :
      ‖lsSystemPerturbedStep A b (trueSol A b) ΔA 0 - trueSol A b‖ / ‖trueSol A b‖ =
        (u * σ / (1 + u ^ 2 * σ ^ 2)) * ρ := by
    rw [lsSystemPerturbedStep_trueSol_sub_trueSol, lsSystemPerturbedCorrection_def,
      lsSystemResidual_trueSol, hr_eq, add_zero, hx_sol, hnorm_x₀, div_one, hpert, hcondA,
      hnorm_r, hnormA]
    have hσ_ne : σ ≠ 0 := hσ_pos.ne'
    have hden_ne : 1 + u ^ 2 * σ ^ 2 ≠ 0 := by positivity
    field_simp
  exact ⟨hinjA, hcondA, hx_ne, hfrob, hnorm_ΔA.le, hgw_val, hstep_val⟩

/-- **Golub–Wilkinson obstruction theorem (`O(1)` relative corruption at `x*` for any precision
`u`)**: for every target condition number `1 < σ` and every arbitrarily small unit roundoff `0 < u`
with `u * σ < 1`, there is an explicit full-column-rank matrix `A : Matrix (Fin 3) (Fin 2) ℝ` with
`rectCondNumber A = σ`, a right-hand side `b : EuclideanSpace ℝ (Fin 3)` with `trueSol A b ≠ 0`
violating `GolubWilkinsonCond A b`, and a perturbation `ΔA` satisfying both `‖ΔA‖_F ≤ u * ‖A‖_F`
and `‖ΔA‖ ≤ u * ‖A‖` (even with `Δr = 0`) such that starting from the exact solution
`x_i = trueSol A b` produces a relative error of at least `1`. -/
theorem golubWilkinson_obstruction {σ u : ℝ} (hσ : 1 < σ) (hu : 0 < u) (huσ : u * σ < 1) :
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![σ, 0], ![0, 1], ![0, 0]]
    Function.Injective A.mulVec ∧ rectCondNumber A = σ ∧
      ∃ (b : EuclideanSpace ℝ (Fin 3)) (ΔA : Matrix (Fin 3) (Fin 2) ℝ),
        trueSol A b ≠ 0 ∧
        Real.sqrt (∑ p : Fin 3, ∑ q : Fin 2, (ΔA p q) ^ 2) ≤
          u * Real.sqrt (∑ p : Fin 3, ∑ q : Fin 2, (A p q) ^ 2) ∧
        ‖ΔA‖ ≤ u * ‖A‖ ∧
        ¬ GolubWilkinsonCond A b ∧
        1 ≤ ‖lsSystemPerturbedStep A b (trueSol A b) ΔA 0 - trueSol A b‖ / ‖trueSol A b‖ := by
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  have huσ_pos : 0 < u * σ := mul_pos hu hσ_pos
  have hden_pos : 0 < 1 + u ^ 2 * σ ^ 2 := by positivity
  let ρ : ℝ := (1 + u ^ 2 * σ ^ 2) / (u * σ)
  have hρ_pos : 0 < ρ := div_pos hden_pos huσ_pos
  obtain ⟨hinjA, hcondA, hx_ne, hfrob, hop, hgw_val, hstep_val⟩ :=
    golubWilkinson_fin_three_two_core hσ hρ_pos hu huσ
  refine ⟨hinjA, hcondA, _, _, hx_ne, hfrob, hop, ?_, ?_⟩
  · rw [golubWilkinsonCond_iff, hgw_val]
    have hu_lt_one : u < 1 := by nlinarith
    have hgt1 : 1 < σ * ρ := by
      have h1 : σ * ρ = (1 + u ^ 2 * σ ^ 2) / u := by
        dsimp [ρ]; have hσ_ne : σ ≠ 0 := hσ_pos.ne'; have hu_ne : u ≠ 0 := hu.ne'; field_simp
      rw [h1, lt_div_iff₀ hu]; nlinarith [sq_nonneg (u * σ)]
    linarith
  · rw [hstep_val]
    have h1 : (u * σ / (1 + u ^ 2 * σ ^ 2)) * ρ = 1 := by
      dsimp [ρ]; have huσ_ne : u * σ ≠ 0 := huσ_pos.ne'; have hden_ne : 1 + u ^ 2 * σ ^ 2 ≠ 0 :=
        hden_pos.ne'; field_simp
    exact h1.ge

/-- **Uniform precision-independent working-accuracy obstruction**: for every `1 < σ` and every
proposed working-accuracy constant `0 ≤ K`, there exist a full-column-rank matrix
`A : Matrix (Fin 3) (Fin 2) ℝ` with `rectCondNumber A = σ` and a fixed right-hand side
`b : EuclideanSpace ℝ (Fin 3)` (independent of `u`) satisfying `trueSol A b ≠ 0` and
`¬ GolubWilkinsonCond A b` such that for every precision `0 < u` with `u * σ < 1`, some matrix
perturbation `ΔA` within `u` in both Frobenius and spectral norms yields relative error strictly
exceeding `K * u` when starting at `x_i = trueSol A b`. -/
theorem golubWilkinson_obstruction_uniform_precision {σ K : ℝ} (hσ : 1 < σ) (hK : 0 ≤ K) :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 3)),
      Function.Injective A.mulVec ∧ rectCondNumber A = σ ∧
      trueSol A b ≠ 0 ∧ ¬ GolubWilkinsonCond A b ∧
      ∀ ⦃u : ℝ⦄, 0 < u → u * σ < 1 →
        ∃ ΔA : Matrix (Fin 3) (Fin 2) ℝ,
          Real.sqrt (∑ p : Fin 3, ∑ q : Fin 2, (ΔA p q) ^ 2) ≤
            u * Real.sqrt (∑ p : Fin 3, ∑ q : Fin 2, (A p q) ^ 2) ∧
          ‖ΔA‖ ≤ u * ‖A‖ ∧
          K * u <
            ‖lsSystemPerturbedStep A b (trueSol A b) ΔA 0 - trueSol A b‖ / ‖trueSol A b‖ := by
  have hσ_pos : 0 < σ := zero_lt_one.trans hσ
  let ρ : ℝ := (2 * K + 2) / σ
  have hρ_pos : 0 < ρ := div_pos (by linarith) hσ_pos
  let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![σ, 0], ![0, 1], ![0, 0]]
  let b : EuclideanSpace ℝ (Fin 3) :=
    A.toEuclideanLin (WithLp.toLp 2 ![1, 0]) + WithLp.toLp 2 ![0, 0, ρ]
  have hu₀_pos : 0 < 1 / (2 * σ) := by positivity
  have hu₀σ : (1 / (2 * σ)) * σ < 1 := by
    have hσ_ne : σ ≠ 0 := hσ_pos.ne'
    have heq : (1 / (2 * σ)) * σ = 1 / 2 := by field_simp
    linarith
  obtain ⟨hinjA, hcondA, hx_ne, -, -, hgw_val, -⟩ :=
    golubWilkinson_fin_three_two_core hσ hρ_pos hu₀_pos hu₀σ
  have hσρ : σ * ρ = 2 * K + 2 := by
    dsimp [ρ]; exact mul_div_cancel₀ _ hσ_pos.ne'
  have hnot_gw : ¬ GolubWilkinsonCond A b := by
    rw [golubWilkinsonCond_iff, hgw_val, hσρ]; linarith
  refine ⟨A, b, hinjA, hcondA, hx_ne, hnot_gw, fun u hu huσ ↦ ?_⟩
  obtain ⟨-, -, -, hfrob, hop, -, hstep_val⟩ :=
    golubWilkinson_fin_three_two_core hσ hρ_pos hu huσ
  refine ⟨_, hfrob, hop, ?_⟩
  rw [hstep_val]
  have hstep_eq : (u * σ / (1 + u ^ 2 * σ ^ 2)) * ρ = ((2 * K + 2) / (1 + u ^ 2 * σ ^ 2)) * u := by
    calc (u * σ / (1 + u ^ 2 * σ ^ 2)) * ρ
        = ((σ * ρ) / (1 + u ^ 2 * σ ^ 2)) * u := by ring
      _ = ((2 * K + 2) / (1 + u ^ 2 * σ ^ 2)) * u := by rw [hσρ]
  rw [hstep_eq]
  have hden_pos : 0 < 1 + u ^ 2 * σ ^ 2 := by positivity
  have hden_lt_two : 1 + u ^ 2 * σ ^ 2 < 2 := by
    have hsq_lt : (u * σ) ^ 2 < 1 := by nlinarith [mul_pos hu hσ_pos]
    nlinarith
  have hK_lt : K < (2 * K + 2) / (1 + u ^ 2 * σ ^ 2) := by
    rw [lt_div_iff₀ hden_pos]; nlinarith
  exact mul_lt_mul_of_pos_right hK_lt hu

end GolubWilkinson

end Papers.arxiv_2405_18363
