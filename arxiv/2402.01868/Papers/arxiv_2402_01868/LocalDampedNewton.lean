module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratik Rathore, Weimu Lei, Zachary
   Frangella, Lu Lu, Madeleine Udell, "Challenges in Training PINNs: A Loss Landscape
   Perspective", arXiv:2402.01868 (v1), https://arxiv.org/abs/2402.01868. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2402_01868.GlobalGradientDescent

import PaperLib.Analysis.Matrix.FractionalPower
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Local Damped Newton Spectral Bounds and Preconditioned Descent

Local spectral perturbation bounds, tangent-kernel and Gauss-Newton Loewner comparisons,
preconditioned smoothness and $\mathrm{P\L}^\star$ inequalities, one-step preconditioned descent,
and one-step ellipsoid confinement for Phase II of Gradient-Damped Newton Descent in
`arXiv:2402.01868v1` (Appendix G.3).

## Main declarations and source correspondence

- Regularity, minimum eigenvalue, and weighted norms: `matrixLambdaMin`,
  `smul_one_le_of_matrixLambdaMin`, `matrixLambdaMin_pos`, `weightedNormSq_mono`,
  `weightedNorm_mono`, `weightedNorm_add_le`, `weightedNormSq_toLp_inv_mulVec`,
  `HasLocalSecondOrderReg`, `hasLocalSecondOrderReg_affine`.
- `sections/appendix_theory.tex`: `matrix_sandwich_of_smul_one_le`,
  `matrix_sandwich`.
- `sections/appendix_theory.tex`: `dampedHessian_at_minimizer_posDef`,
  `convex_localEllipsoid`, `norm_sub_le_of_mem_localEllipsoid`, `dampedHessian_sandwich_at_star`,
  `dampedHessian_lower_bound_in_localEllipsoid`, `dampedHessian_close_in_localEllipsoid`,
  `exists_counterexample_local_hess_ball_only`.
- `sections/appendix_theory.tex`: `ntkMatrix_close_in_localEllipsoid`,
  `gaussNewton_close_in_localEllipsoid`, `dampedHessian_close_gaussNewton_in_localEllipsoid`,
  `jacobianMatrix_full_row_rank_in_localEllipsoid`,
  `exists_counterexample_plStar_not_full_row_rank`.
- `sections/appendix_theory.tex`: `preconditioned_smoothness_in_localEllipsoid`,
  `loss_le_weightedNormSq_in_localEllipsoid`, `preconditioned_plStar_in_localEllipsoid`,
  `preconditioned_plStar_of_star_ntk`, `loss_dampedNewtonStep_le_in_localEllipsoid`,
  `local_preconditioned_descent`, `local_preconditioned_descent_two_thirds`,
  `one_step_evolution_in_localEllipsoid`, `one_step_evolution_inv_one_add`.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01868

open Filter Finset Matrix Metric Set Topology
open scoped Gradient MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

variable {p : ℕ}

/-! ### 1. Matrix Minimum Eigenvalue, Weighted Norms, and Local Second-Order Regularity -/

/-- Minimum eigenvalue $\lambda_{\min}(A)$ of a symmetric `Fin p × Fin p` real matrix (`0 < p`). -/
def matrixLambdaMin {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.IsHermitian) (hp : 0 < p) : ℝ :=
  hA.eigenvalues₀ ⟨Fintype.card (Fin p) - 1, by simp; omega⟩

/-- Unfolding equation for `matrixLambdaMin`. -/
theorem matrixLambdaMin_def {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (hA : A.IsHermitian)
    (hp : 0 < p) :
    matrixLambdaMin A hA hp = hA.eigenvalues₀ ⟨Fintype.card (Fin p) - 1, by simp; omega⟩ := by rfl

private lemma spectral_decomp_real {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℝ) * diagonal hA.eigenvalues *
      star (hA.eigenvectorUnitary : Matrix n n ℝ) := by
  simpa [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem

/-- Every symmetric `Fin p × Fin p` matrix (`0 < p`) dominates `matrixLambdaMin A hA hp • 1`. -/
theorem smul_one_le_of_matrixLambdaMin {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (hA : A.IsHermitian) (hp : 0 < p) :
    matrixLambdaMin A hA hp • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ A := by
  set U : Matrix (Fin p) (Fin p) ℝ := ↑hA.eigenvectorUnitary
  have hone : (1 : Matrix (Fin p) (Fin p) ℝ) = U * diagonal (fun _ ↦ (1 : ℝ)) * star U := by
    rw [diagonal_one, Matrix.mul_one]; simp [U]
  have hsub : A - matrixLambdaMin A hA hp • (1 : Matrix (Fin p) (Fin p) ℝ) =
      U * diagonal (fun i ↦ hA.eigenvalues i - matrixLambdaMin A hA hp) * star U := by
    nth_rw 1 [spectral_decomp_real hA, hone]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [Matrix.le_iff, hsub, Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe]
  refine PosSemidef.diagonal fun i ↦ sub_nonneg.mpr ?_
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  rw [show hA.eigenvalues i = hA.eigenvalues₀ (e.symm i) by
    simpa [e] using hA.eigenvalues_apply_equivOfCardEq (e.symm i), matrixLambdaMin_def]
  exact hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (e.symm i).isLt)

/-- Positivity of `matrixLambdaMin B hB.isHermitian hp` for positive definite `B` (`0 < p`). -/
theorem matrixLambdaMin_pos {p : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosDef) (hp : 0 < p) :
    0 < matrixLambdaMin B hB.isHermitian hp := by
  let idx : Fin (Fintype.card (Fin p)) := ⟨Fintype.card (Fin p) - 1, by simp; omega⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin p)))
  rw [matrixLambdaMin_def, ← hB.isHermitian.eigenvalues_apply_equivOfCardEq idx]
  exact hB.eigenvalues_pos (e idx)

private lemma isHermitian_smul_one {n : Type*} [DecidableEq n] (c : ℝ) :
    (c • (1 : Matrix n n ℝ)).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

private lemma smul_le_smul_of_posSemidef {n : Type*} {P : Matrix n n ℝ} (hP : P.PosSemidef)
    {a b : ℝ} (hab : a ≤ b) : a • P ≤ b • P := by
  rw [Matrix.le_iff, ← sub_smul]; exact hP.smul (sub_nonneg.mpr hab)

private lemma smul_le_smul_left_of_le {n : Type*} {A B : Matrix n n ℝ} (hAB : A ≤ B) {c : ℝ}
    (hc : 0 ≤ c) : c • A ≤ c • B := by
  rw [Matrix.le_iff, ← smul_sub]; exact (Matrix.le_iff.mp hAB).smul hc

private lemma posDef_of_smul_one_le {n : Type*} [Finite n] [DecidableEq n] {P : Matrix n n ℝ}
    {c : ℝ} (hP : P.IsHermitian) (hc : 0 < c) (hle : c • (1 : Matrix n n ℝ) ≤ P) : P.PosDef := by
  let _ := Fintype.ofFinite n
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hP, fun x hx ↦ ?_⟩
  have hpsd := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg] at hpsd
  exact lt_of_lt_of_le (mul_pos hc (Matrix.dotProduct_self_star_pos_iff.mpr hx)) hpsd

private lemma inv_smul_one {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) :=
  Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.mul_one])

/-- Monotonicity of `weightedNormSq` with respect to the matrix Loewner order. -/
theorem weightedNormSq_mono {P Q : Matrix (Fin p) (Fin p) ℝ} (hPQ : P ≤ Q)
    (v : EuclideanSpace ℝ (Fin p)) : weightedNormSq P v ≤ weightedNormSq Q v := by
  have hpsd := (Matrix.le_iff.mp hPQ).dotProduct_mulVec_nonneg v.ofLp
  simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial, sub_nonneg] at hpsd
  simpa [weightedNormSq_def] using hpsd

/-- Monotonicity of `weightedNorm` with respect to the matrix Loewner order. -/
theorem weightedNorm_mono {P Q : Matrix (Fin p) (Fin p) ℝ} (hPQ : P ≤ Q)
    (v : EuclideanSpace ℝ (Fin p)) : weightedNorm P v ≤ weightedNorm Q v := by
  rw [weightedNorm_def, weightedNorm_def]; exact Real.sqrt_le_sqrt (weightedNormSq_mono hPQ v)

/-- Square of `weightedNorm P v` when `P` is positive semidefinite. -/
theorem sq_weightedNorm {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosSemidef)
    (v : EuclideanSpace ℝ (Fin p)) : weightedNorm P v ^ 2 = weightedNormSq P v := by
  rw [weightedNorm_def]
  exact Real.sq_sqrt (by rw [weightedNormSq_def]; exact hP.dotProduct_mulVec_nonneg v.ofLp)

/-- Homogeneity of `weightedNormSq` under scalar multiplication of the vector. -/
theorem weightedNormSq_smul (P : Matrix (Fin p) (Fin p) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : weightedNormSq P (c • v) = c ^ 2 * weightedNormSq P v := by
  rw [weightedNormSq_def, weightedNormSq_def, WithLp.ofLp_smul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

/-- Homogeneity of `weightedNorm` under scalar multiplication of the vector. -/
theorem weightedNorm_smul (P : Matrix (Fin p) (Fin p) ℝ) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : weightedNorm P (c • v) = |c| * weightedNorm P v := by
  rw [weightedNorm_def, weightedNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← weightedNorm_def]

/-- Matrix-scalar homogeneity of `weightedNormSq`. -/
theorem weightedNormSq_smul_matrix (c : ℝ) (P : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) : weightedNormSq (c • P) v = c * weightedNormSq P v := by
  simp [weightedNormSq_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Identity-matrix specialization `weightedNormSq 1 v = ‖v‖ ^ 2`. -/
@[simp] theorem weightedNormSq_one (v : EuclideanSpace ℝ (Fin p)) :
    weightedNormSq (1 : Matrix (Fin p) (Fin p) ℝ) v = ‖v‖ ^ 2 := by
  rw [weightedNormSq_def, Matrix.one_mulVec, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma weightedNorm_eq_norm_rpow_half {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosSemidef)
    (v : EuclideanSpace ℝ (Fin p)) :
    weightedNorm P v = ‖WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2 : ℝ) P *ᵥ v.ofLp)‖ := by
  have hsq : Matrix.posSemidefRpow (1 / 2 : ℝ) P * Matrix.posSemidefRpow (1 / 2 : ℝ) P = P := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hP, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
      Matrix.posSemidefRpow_one hP.isHermitian]
  have hn : ‖WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2 : ℝ) P *ᵥ v.ofLp)‖ ^ 2 =
      weightedNormSq P v := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.isSymm_posSemidefRpow (1 / 2 : ℝ) P, Matrix.mulVec_mulVec, hsq, dotProduct_comm,
      weightedNormSq_def]
  rw [weightedNorm_def, ← hn, Real.sqrt_sq (norm_nonneg _)]

/-- Triangle inequality for `weightedNorm P` when `P` is positive semidefinite. -/
theorem weightedNorm_add_le {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosSemidef)
    (u v : EuclideanSpace ℝ (Fin p)) :
    weightedNorm P (u + v) ≤ weightedNorm P u + weightedNorm P v := by
  rw [weightedNorm_eq_norm_rpow_half hP, weightedNorm_eq_norm_rpow_half hP,
    weightedNorm_eq_norm_rpow_half hP, show WithLp.toLp 2
      (Matrix.posSemidefRpow (1 / 2 : ℝ) P *ᵥ (u + v).ofLp) =
      WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2 : ℝ) P *ᵥ u.ofLp) +
      WithLp.toLp 2 (Matrix.posSemidefRpow (1 / 2 : ℝ) P *ᵥ v.ofLp) by
        ext i; simp [Matrix.mulVec_add]]
  exact norm_add_le _ _

/-- Subtraction triangle inequality for `weightedNorm P` when `P` is positive semidefinite. -/
theorem weightedNorm_sub_le {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosSemidef)
    (u v : EuclideanSpace ℝ (Fin p)) :
    weightedNorm P (u - v) ≤ weightedNorm P u + weightedNorm P v := by
  have hneg : weightedNorm P (-v) = weightedNorm P v := by simpa using weightedNorm_smul P (-1) v
  rw [sub_eq_add_neg, ← hneg]; exact weightedNorm_add_le hP u (-v)

/-- Identity `weightedNormSq P (toLp 2 (P⁻¹ *ᵥ v.ofLp)) = weightedNormSq P⁻¹ v` for `P.PosDef`. -/
theorem weightedNormSq_toLp_inv_mulVec {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef)
    (v : EuclideanSpace ℝ (Fin p)) :
    weightedNormSq P (WithLp.toLp 2 (P⁻¹ *ᵥ v.ofLp)) = weightedNormSq P⁻¹ v := by
  rw [weightedNormSq_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP.det_pos.ne'), Matrix.one_mulVec,
    dotProduct_comm, ← weightedNormSq_def]

/-- Local second-order regularity of `F` and `L` on `U`: $C^2$ smoothness together with bounded
Jacobian norm `lipF`, `lipJac`-Lipschitz Jacobian, and `lipHess`-Lipschitz Hessian. -/
def HasLocalSecondOrderReg {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι) (L : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin p))) (lipF lipJac lipHess : ℝ) : Prop :=
  0 ≤ lipF ∧ 0 ≤ lipJac ∧ 0 ≤ lipHess ∧
    (∀ w ∈ U, ContDiffAt ℝ 2 F w) ∧ (∀ w ∈ U, ContDiffAt ℝ 2 L w) ∧
    (∀ w ∈ U, ‖jacobianMatrix F w‖ ≤ lipF) ∧
    (∀ w ∈ U, ∀ w' ∈ U, ‖jacobianMatrix F w - jacobianMatrix F w'‖ ≤ lipJac * ‖w - w'‖) ∧
    (∀ w ∈ U, ∀ w' ∈ U, ‖hessianMatrix L w - hessianMatrix L w'‖ ≤ lipHess * ‖w - w'‖)

/-- Unfolding equation for `HasLocalSecondOrderReg`. -/
theorem hasLocalSecondOrderReg_def {p : ℕ} {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι) (L : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin p))) (lipF lipJac lipHess : ℝ) :
    HasLocalSecondOrderReg F L U lipF lipJac lipHess =
      (0 ≤ lipF ∧ 0 ≤ lipJac ∧ 0 ≤ lipHess ∧
        (∀ w ∈ U, ContDiffAt ℝ 2 F w) ∧ (∀ w ∈ U, ContDiffAt ℝ 2 L w) ∧
        (∀ w ∈ U, ‖jacobianMatrix F w‖ ≤ lipF) ∧
        (∀ w ∈ U, ∀ w' ∈ U, ‖jacobianMatrix F w - jacobianMatrix F w'‖ ≤ lipJac * ‖w - w'‖) ∧
        (∀ w ∈ U, ∀ w' ∈ U, ‖hessianMatrix L w - hessianMatrix L w'‖ ≤ lipHess * ‖w - w'‖)) := by
  rfl

/-- Domain monotonicity for `HasLocalSecondOrderReg`. -/
theorem HasLocalSecondOrderReg.mono_set {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι} {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {U U' : Set (EuclideanSpace ℝ (Fin p))} {lipF lipJac lipHess : ℝ} (hsub : U' ⊆ U)
    (hReg : HasLocalSecondOrderReg F L U lipF lipJac lipHess) :
    HasLocalSecondOrderReg F L U' lipF lipJac lipHess := by
  rw [hasLocalSecondOrderReg_def] at hReg ⊢
  rcases hReg with ⟨h1, h2, h3, hCF, hCL, hJF, hlipJ, hlipH⟩
  exact ⟨h1, h2, h3, fun w hw ↦ hCF w (hsub hw), fun w hw ↦ hCL w (hsub hw),
    fun w hw ↦ hJF w (hsub hw), fun w hw w' hw' ↦ hlipJ w (hsub hw) w' (hsub hw'),
    fun w hw w' hw' ↦ hlipH w (hsub hw) w' (hsub hw')⟩

private lemma norm_jacobianMatrix_eq {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ (Fin p)) :
    ‖jacobianMatrix F w‖ = ‖fderiv ℝ F w‖ := by
  rw [Matrix.l2_opNorm_def]
  have hlin : Matrix.toEuclideanLin (jacobianMatrix F w) = (fderiv ℝ F w).toLinearMap := by
    rw [jacobianMatrix_def, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  congr 1; ext u i; exact congrArg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i)
    (congrArg (fun T ↦ T u) hlin)

/-- Every affine map `F w = A w + b` satisfies `HasLocalSecondOrderReg` globally on `Set.univ`
for `leastSquaresLoss F y` with `lipF = ‖A‖`, `lipJac = 0`, and `lipHess = 0`. -/
theorem hasLocalSecondOrderReg_affine {ι : Type*} [Fintype ι]
    (A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ ι) (b y : EuclideanSpace ℝ ι) :
    HasLocalSecondOrderReg (fun w ↦ A w + b) (leastSquaresLoss (fun w ↦ A w + b) y)
      Set.univ ‖A‖ 0 0 := by
  set F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι := fun w ↦ A w + b
  set L : EuclideanSpace ℝ (Fin p) → ℝ := leastSquaresLoss F y
  have hCF : ContDiff ℝ 2 F := A.contDiff.add contDiff_const
  have hCL : ContDiff ℝ 2 L := by
    rw [show L = _ from funext (leastSquaresLoss_def F y)]
    exact contDiff_const.mul ((contDiff_norm_sq ℝ).comp (hCF.sub contDiff_const))
  have hfderiv : ∀ w, fderiv ℝ F w = A := fun w ↦ (A.hasFDerivAt.add_const b).fderiv
  have hgrad_eq : ∀ w, ∇ L w = (ContinuousLinearMap.adjoint A) (A w + (b - y)) := fun w ↦ by
    let _ := Classical.decEq ι
    rw [gradient_leastSquaresLoss (hCF.contDiffAt.differentiableAt (by decide)) y]
    apply ext_inner_right ℝ; intro u; rw [ContinuousLinearMap.adjoint_inner_left]
    have htoLin : Matrix.toEuclideanLin (jacobianMatrix F w) = A.toLinearMap := by
      rw [jacobianMatrix_def, hfderiv w, Matrix.toEuclideanLin_eq_toLin_orthonormal,
        Matrix.toLin_toMatrix]
    have hAu : A u = WithLp.toLp 2 (jacobianMatrix F w *ᵥ u.ofLp) :=
      (congrArg (fun T ↦ T u) htoLin).symm.trans (Matrix.toLpLin_apply 2 2 (jacobianMatrix F w) u)
    rw [(add_sub_assoc (A w) b y).symm, hAu, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial, WithLp.ofLp_toLp,
      WithLp.ofLp_toLp, dotProduct_comm _ (F w - y).ofLp,
      dotProduct_comm _ ((jacobianMatrix F w)ᵀ *ᵥ _), Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  have hHess : ∀ w, TauCeti.hessianOperator L w = (ContinuousLinearMap.adjoint A).comp A :=
    fun w ↦ by
      rw [← TauCeti.fderiv_gradient, funext hgrad_eq]
      exact ((ContinuousLinearMap.adjoint A).hasFDerivAt.comp w
        (A.hasFDerivAt.add_const (b - y))).fderiv
  rw [hasLocalSecondOrderReg_def]
  refine ⟨norm_nonneg A, le_rfl, le_rfl, fun _ _ ↦ hCF.contDiffAt, fun _ _ ↦ hCL.contDiffAt,
    fun w _ ↦ by rw [norm_jacobianMatrix_eq, hfderiv], fun w _ w' _ ↦ ?_, fun w _ w' _ ↦ ?_⟩
  · rw [jacobianMatrix_def, jacobianMatrix_def, hfderiv w, hfderiv w', sub_self, norm_zero,
      zero_mul]
  · rw [hessianMatrix_def, hessianMatrix_def, hHess w, hHess w', sub_self, norm_zero, zero_mul]

private lemma isHermitian_dampedHessian_of_contDiffAt {L : EuclideanSpace ℝ (Fin p) → ℝ}
    {w : EuclideanSpace ℝ (Fin p)} (hL : ContDiffAt ℝ 2 L w) (γ : ℝ) :
    (dampedHessian L γ w).IsHermitian := by
  rw [dampedHessian_def]; refine Matrix.IsHermitian.add ?_ (isHermitian_smul_one γ)
  have hsa : IsSelfAdjoint (TauCeti.hessianOperator L w) := hL.isSelfAdjoint_hessianOperator
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial]
  let e := EuclideanSpace.basisFun (Fin p) ℝ
  have h1 : ⟪e j, Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix L w) (e i)⟫ =
      ⟪e i, Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix L w) (e j)⟫ := by
    rw [real_inner_comm _ (e j), toEuclideanCLM_hessianMatrix,
      ← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq]
  rw [Matrix.inner_toEuclideanCLM, Matrix.inner_toEuclideanCLM] at h1
  simpa [e, Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_apply] using h1

/-! ### 2. Sandwich Lemma -/

private lemma posSemidef_add_smul_of_opNorm_le {n : Type*} [Fintype n] [DecidableEq n]
    {D B : Matrix n n ℝ} {ε c : ℝ} (hD : D.IsHermitian) (hB : B.IsHermitian)
    (hε : 0 ≤ ε) (hc : c • (1 : Matrix n n ℝ) ≤ B) (hnorm : ‖D‖ ≤ ε * c) :
    (D + ε • B).PosSemidef := by
  have hB_smul : (ε • B).IsHermitian := by
    change (ε • B)ᴴ = ε • B; rw [conjTranspose_smul, star_trivial, hB.eq]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hD.add hB_smul, fun x ↦ ?_⟩
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hDx : |x ⬝ᵥ (D *ᵥ x)| ≤ ‖D‖ * (x ⬝ᵥ x) := by
    have hin : x ⬝ᵥ (D *ᵥ x) = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) D v⟫ := by
      rw [Matrix.inner_toEuclideanCLM]
    have hns : ‖v‖ ^ 2 = x ⬝ᵥ x := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial]
    rw [hin, ← hns, ← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)).trans_eq
        (by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring))
  have hc_x : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
    have h := (Matrix.le_iff.mp hc).dotProduct_mulVec_nonneg x
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg] at h; exact h
  have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have habs := (neg_abs_le (x ⬝ᵥ (D *ᵥ x))).trans'
    (neg_le_neg (hDx.trans (mul_le_mul_of_nonneg_right hnorm hxx)))
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]; linarith [mul_le_mul_of_nonneg_left hc_x hε]

/-- Dimension-free Loewner sandwich bound: if `c • 1 ≤ B` and `‖A - B‖ ≤ ε * c` for symmetric
matrices `A, B` and `0 ≤ ε`, then `(1 - ε) • B ≤ A ≤ (1 + ε) • B`. -/
theorem matrix_sandwich_of_smul_one_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} {ε c : ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hε : 0 ≤ ε) (hc : c • (1 : Matrix n n ℝ) ≤ B) (hnorm : ‖A - B‖ ≤ ε * c) :
    (1 - ε) • B ≤ A ∧ A ≤ (1 + ε) • B := by
  have h1 := posSemidef_add_smul_of_opNorm_le (hA.sub hB) hB hε hc hnorm
  have h2 := posSemidef_add_smul_of_opNorm_le (hB.sub hA) hB hε hc (norm_sub_rev B A ▸ hnorm)
  rw [Matrix.le_iff, Matrix.le_iff]
  exact ⟨(show A - B + ε • B = A - (1 - ε) • B by ext; simp; ring) ▸ h1,
    (show B - A + ε • B = (1 + ε) • B - A by ext; simp; ring) ▸ h2⟩

/-- Loewner sandwich bound: if `A` is symmetric, `B` is symmetric positive definite (`0 < p`),
`0 ≤ ε`, and `‖A - B‖ ≤ ε * matrixLambdaMin B hB.isHermitian hp`, then
`(1 - ε) • B ≤ A ≤ (1 + ε) • B`. -/
theorem matrix_sandwich {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ} {ε : ℝ}
    (hp : 0 < p) (hA : A.IsHermitian) (hB : B.PosDef) (hε : 0 ≤ ε)
    (hnorm : ‖A - B‖ ≤ ε * matrixLambdaMin B hB.isHermitian hp) :
    (1 - ε) • B ≤ A ∧ A ≤ (1 + ε) • B :=
  matrix_sandwich_of_smul_one_le hA hB.isHermitian hε
    (smul_one_le_of_matrixLambdaMin B hB.isHermitian hp) hnorm

/-! ### 3. Damped Hessian in the Local Ellipsoid -/

section LocalEllipsoid

variable {ι : Type*} [Fintype ι] {F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ ι}
  {y : EuclideanSpace ℝ ι} {w_star w w' w'' w_k : EuclideanSpace ℝ (Fin p)}
  {ε μ γ ηDN r M lipF lipJac lipHess : ℝ}

/-- At `F w_star = y` where `F` is locally $C^2$, `dampedHessian` dominates `γ • 1` and is
positive definite whenever `0 < γ`. -/
theorem dampedHessian_at_minimizer_posDef (hF : ContDiffAt ℝ 2 F w_star) (hy : F w_star = y)
    (hγ : 0 < γ) :
    γ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ dampedHessian (leastSquaresLoss F y) γ w_star ∧
      (dampedHessian (leastSquaresLoss F y) γ w_star).PosDef := by
  have hH := hessianMatrix_leastSquaresLoss_of_contDiffAt hF hy
  have hle : γ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ dampedHessian (leastSquaresLoss F y) γ w_star :=
    by rw [Matrix.le_iff, dampedHessian_def, hH, add_sub_cancel_right]
       exact gaussNewtonMatrix_posSemidef F w_star
  exact ⟨hle, posDef_of_smul_one_le
    (by rw [dampedHessian_def, hH]
        exact (gaussNewtonMatrix_isHermitian F w_star).add (isHermitian_smul_one γ)) hγ hle⟩

/-- Convexity of `localEllipsoid (leastSquaresLoss F y) μ w_star r` around `F w_star = y`. -/
theorem convex_localEllipsoid (hF : ContDiffAt ℝ 2 F w_star) (hy : F w_star = y) (hμ : 0 ≤ μ) :
    Convex ℝ (localEllipsoid (leastSquaresLoss F y) μ w_star r) := by
  have hpsd : (dampedHessian (leastSquaresLoss F y) μ w_star).PosSemidef := by
    rw [dampedHessian_def, hessianMatrix_leastSquaresLoss_of_contDiffAt hF hy]
    exact (gaussNewtonMatrix_posSemidef F w_star).add (PosSemidef.one.smul hμ)
  intro x hx y' hy' a b ha hb hab; rw [mem_localEllipsoid_iff] at hx hy' ⊢
  rw [show a • x + b • y' - w_star = a • (x - w_star) + b • (y' - w_star) by
    calc a • x + b • y' - w_star = a • x + b • y' - (a + b) • w_star := by rw [hab, one_smul]
      _ = a • (x - w_star) + b • (y' - w_star) := by module]
  exact (weightedNorm_add_le hpsd _ _).trans (by
    rw [weightedNorm_smul, weightedNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy' hb)).trans_eq (by linear_combination r * hab))

/-- Euclidean distance bound `‖w - w_star‖ ≤ r / √μ` for `w ∈ localEllipsoid` (`0 < μ`, `0 ≤ r`). -/
theorem norm_sub_le_of_mem_localEllipsoid (hF : ContDiffAt ℝ 2 F w_star) (hy : F w_star = y)
    (hμ : 0 < μ) (hr : 0 ≤ r) (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star r) :
    ‖w - w_star‖ ≤ r / Real.sqrt μ := by
  obtain ⟨hle, hpd⟩ := dampedHessian_at_minimizer_posDef hF hy hμ
  have h1 : μ * ‖w - w_star‖ ^ 2 ≤
      weightedNormSq (dampedHessian (leastSquaresLoss F y) μ w_star) (w - w_star) := by
    simpa [weightedNormSq_smul_matrix, weightedNormSq_one] using weightedNormSq_mono hle _
  have h2 := (sq_weightedNorm hpd.posSemidef _).symm.trans_le
    (pow_le_pow_left₀ (weightedNorm_nonneg _ _) (mem_localEllipsoid_iff.mp hw) 2)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hμ)]
  exact (Real.sqrt_sq (by positivity)).symm.trans_le ((Real.sqrt_le_sqrt
    (by rw [mul_pow, Real.sq_sqrt hμ.le, mul_comm]; exact h1.trans h2)).trans_eq (Real.sqrt_sq hr))

/-- Specialization of `norm_sub_le_of_mem_localEllipsoid` to `r = epsLoc ε μ M`. -/
theorem norm_sub_le_of_mem_localEllipsoid_epsLoc (hF : ContDiffAt ℝ 2 F w_star) (hy : F w_star = y)
    (hε : 0 ≤ ε) (hμ : 0 < μ) (hM : 0 < M)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ M)) :
    ‖w - w_star‖ ≤ ε * μ / (4 * M) := by
  have heps : 0 ≤ epsLoc ε μ M := epsLoc_def ε μ M ▸
    div_nonneg (mul_nonneg hε (Real.rpow_nonneg hμ.le _)) (by positivity)
  refine (norm_sub_le_of_mem_localEllipsoid hF hy hμ heps hw).trans_eq ?_
  rw [epsLoc_def, show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hμ, Real.rpow_one,
    ← Real.sqrt_eq_rpow]; field_simp [hM.ne', (Real.sqrt_pos.mpr hμ).ne']

private lemma epsLoc_nonneg_of_reg (ε μ lipHess lipJac lipF : ℝ) (hε : 0 ≤ ε) (hμ : 0 < μ) :
    0 ≤ epsLoc ε μ (regBoundM lipHess lipJac lipF) := by
  have hM := lt_of_lt_of_le zero_lt_one (one_le_regBoundM lipHess lipJac lipF)
  rw [epsLoc_def]; exact div_nonneg (mul_nonneg hε (Real.rpow_nonneg hμ.le _)) (by positivity)

private lemma mem_localEllipsoid_center (L : EuclideanSpace ℝ (Fin p) → ℝ) (μ : ℝ)
    (w_star : EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 ≤ r) :
    w_star ∈ localEllipsoid L μ w_star r := by simpa [mem_localEllipsoid_iff] using hr

private lemma norm_dampedHessian_sub_at_star_le (hy : F w_star = y) (hε : 0 ≤ ε) (hμ : 0 < μ)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    ‖dampedHessian (leastSquaresLoss F y) γ w -
        dampedHessian (leastSquaresLoss F y) γ w_star‖ ≤ (ε / 4) * μ := by
  set M := regBoundM lipHess lipJac lipF
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (one_le_regBoundM lipHess lipJac lipF)
  have hw_star := mem_localEllipsoid_center (leastSquaresLoss F y) μ w_star
    (epsLoc_nonneg_of_reg ε μ lipHess lipJac lipF hε hμ)
  rw [hasLocalSecondOrderReg_def] at hReg; rcases hReg with ⟨_, _, hlipH0, hCF, _, _, _, hlipH⟩
  have hdist := norm_sub_le_of_mem_localEllipsoid_epsLoc (hCF w_star hw_star) hy hε hμ hM_pos hw
  have hM_ge : lipHess ≤ M := by
    rw [show M = regBoundM lipHess lipJac lipF from rfl, regBoundM_def]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  rw [show dampedHessian (leastSquaresLoss F y) γ w - dampedHessian (leastSquaresLoss F y) γ w_star
      = hessianMatrix (leastSquaresLoss F y) w - hessianMatrix (leastSquaresLoss F y) w_star by
    simp [dampedHessian_def]]
  exact (hlipH w hw w_star hw_star).trans ((mul_le_mul_of_nonneg_left hdist hlipH0).trans
    ((mul_le_mul_of_nonneg_right hM_ge
      (div_nonneg (mul_nonneg hε hμ.le) (by positivity))).trans_eq (by field_simp [hM_pos.ne'])))

/-- Sandwich bound comparing `dampedHessian` at `w ∈ localEllipsoid` against `w_star`. -/
theorem dampedHessian_sandwich_at_star (hy : F w_star = y) (hμ : 0 < μ) (hμγ : μ ≤ γ)
    (hε : 0 ≤ ε)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    (1 - ε / 4) • dampedHessian (leastSquaresLoss F y) γ w_star ≤
        dampedHessian (leastSquaresLoss F y) γ w ∧
      dampedHessian (leastSquaresLoss F y) γ w ≤
        (1 + ε / 4) • dampedHessian (leastSquaresLoss F y) γ w_star := by
  have hw_star := mem_localEllipsoid_center (leastSquaresLoss F y) μ w_star
    (epsLoc_nonneg_of_reg ε μ lipHess lipJac lipF hε hμ)
  have hReg' := hReg; rw [hasLocalSecondOrderReg_def] at hReg'
  obtain ⟨hγ_le, hpd_star⟩ := dampedHessian_at_minimizer_posDef
    (hReg'.2.2.2.1 w_star hw_star) hy (lt_of_lt_of_le hμ hμγ)
  exact matrix_sandwich_of_smul_one_le
    (isHermitian_dampedHessian_of_contDiffAt (hReg'.2.2.2.2.1 w hw) γ) hpd_star.isHermitian
    (by positivity) hγ_le ((norm_dampedHessian_sub_at_star_le hy hε hμ hReg hw).trans
      (mul_le_mul_of_nonneg_left hμγ (by positivity)))

/-- In `localEllipsoid`, `dampedHessian` dominates `((1 - ε / 4) * γ) • 1` and is positive
definite. -/
theorem dampedHessian_lower_bound_in_localEllipsoid (hy : F w_star = y) (hμ : 0 < μ) (hμγ : μ ≤ γ)
    (hε : ε ∈ Set.Ioo 0 1)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    ((1 - ε / 4) * γ) • (1 : Matrix (Fin p) (Fin p) ℝ) ≤
        dampedHessian (leastSquaresLoss F y) γ w ∧
      (dampedHessian (leastSquaresLoss F y) γ w).PosDef := by
  have hw_star := mem_localEllipsoid_center (leastSquaresLoss F y) μ w_star
    (epsLoc_nonneg_of_reg ε μ lipHess lipJac lipF hε.1.le hμ)
  have hReg' := hReg; rw [hasLocalSecondOrderReg_def] at hReg'
  have hγ_pos : 0 < γ := lt_of_lt_of_le hμ hμγ
  obtain ⟨hγ_le, _⟩ := dampedHessian_at_minimizer_posDef (hReg'.2.2.2.1 w_star hw_star) hy hγ_pos
  have h14_pos : 0 < 1 - ε / 4 := by linarith [hε.2]
  have hlow := (mul_smul (1 - ε / 4) γ (1 : Matrix (Fin p) (Fin p) ℝ) ▸
    smul_le_smul_left_of_le hγ_le h14_pos.le).trans
    (dampedHessian_sandwich_at_star hy hμ hμγ hε.1.le hReg hw).1
  exact ⟨hlow, posDef_of_smul_one_le
    (isHermitian_dampedHessian_of_contDiffAt (hReg'.2.2.2.2.1 w hw) γ)
    (mul_pos h14_pos hγ_pos) hlow⟩

/-- Any two points `w, w' ∈ localEllipsoid` have mutually `(1 ∓ ε)`-comparable damped Hessians. -/
theorem dampedHessian_close_in_localEllipsoid (hy : F w_star = y) (hμ : 0 < μ) (hμγ : μ ≤ γ)
    (hε : ε ∈ Set.Ioo 0 1)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
    (hw' : w' ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    (1 - ε) • dampedHessian (leastSquaresLoss F y) γ w ≤
        dampedHessian (leastSquaresLoss F y) γ w' ∧
      dampedHessian (leastSquaresLoss F y) γ w' ≤
        (1 + ε) • dampedHessian (leastSquaresLoss F y) γ w := by
  have hε_pos : 0 < ε := hε.1
  obtain ⟨hlow_w, hpd_w⟩ := dampedHessian_lower_bound_in_localEllipsoid hy hμ hμγ hε hReg hw
  have h34_le := (smul_le_smul_of_posSemidef PosSemidef.one (by nlinarith [hε.2] :
    (3 / 4 : ℝ) * γ ≤ (1 - ε / 4) * γ)).trans hlow_w
  have htri := sub_sub_sub_cancel_right (dampedHessian (leastSquaresLoss F y) γ w')
    (dampedHessian (leastSquaresLoss F y) γ w) (dampedHessian (leastSquaresLoss F y) γ w_star) ▸
    norm_sub_le
      (dampedHessian (leastSquaresLoss F y) γ w' - dampedHessian (leastSquaresLoss F y) γ w_star)
      (dampedHessian (leastSquaresLoss F y) γ w - dampedHessian (leastSquaresLoss F y) γ w_star)
  have hnd : ‖dampedHessian (leastSquaresLoss F y) γ w' - dampedHessian (leastSquaresLoss F y) γ w‖
      ≤ ((2 / 3 : ℝ) * ε) * ((3 / 4 : ℝ) * γ) := by
    linarith [norm_dampedHessian_sub_at_star_le (γ := γ) hy hε_pos.le hμ hReg hw,
      norm_dampedHessian_sub_at_star_le (γ := γ) hy hε_pos.le hμ hReg hw',
      mul_le_mul_of_nonneg_left hμγ hε_pos.le]
  have hReg' := hReg; rw [hasLocalSecondOrderReg_def] at hReg'
  obtain ⟨h1, h2⟩ := matrix_sandwich_of_smul_one_le
    (isHermitian_dampedHessian_of_contDiffAt (hReg'.2.2.2.2.1 w' hw') γ)
    hpd_w.isHermitian (by positivity) h34_le hnd
  exact ⟨(smul_le_smul_of_posSemidef hpd_w.posSemidef (by linarith)).trans h1,
    h2.trans (smul_le_smul_of_posSemidef hpd_w.posSemidef (by linarith))⟩

/-! ### 4. Tangent Kernel and Gauss-Newton Matrix in the Local Ellipsoid -/

private lemma norm_mul_transpose_sub_le {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (X Y : Matrix m n ℝ) :
    ‖X * Xᵀ - Y * Yᵀ‖ ≤ (‖X‖ + ‖Y‖) * ‖X - Y‖ := by
  have htr : ∀ Z : Matrix m n ℝ, ‖Zᵀ‖ = ‖Z‖ := fun Z ↦ by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose Z
  rw [show X * Xᵀ - Y * Yᵀ = (X - Y) * Xᵀ + Y * (X - Y)ᵀ by
    rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]; abel]
  exact ((norm_add_le _ _).trans (add_le_add (Matrix.l2_opNorm_mul _ _)
    (Matrix.l2_opNorm_mul _ _))).trans_eq (by rw [htr, htr]; ring)

private lemma norm_ntk_and_gn_diff_le [DecidableEq ι] (hy : F w_star = y) (hε : 0 ≤ ε) (hμ : 0 < μ)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    ‖ntkMatrix F w - ntkMatrix F w_star‖ ≤ (ε / 2) * μ ∧
      ‖gaussNewtonMatrix F w - gaussNewtonMatrix F w_star‖ ≤ (ε / 2) * μ := by
  set M := regBoundM lipHess lipJac lipF
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (one_le_regBoundM lipHess lipJac lipF)
  have hw_star := mem_localEllipsoid_center (leastSquaresLoss F y) μ w_star
    (epsLoc_nonneg_of_reg ε μ lipHess lipJac lipF hε hμ)
  rw [hasLocalSecondOrderReg_def] at hReg
  rcases hReg with ⟨hlipF0, hlipJ0, _, hCF, _, hJ_bdd, hlipJ, _⟩
  have hdist := norm_sub_le_of_mem_localEllipsoid_epsLoc (hCF w_star hw_star) hy hε hμ hM_pos hw
  let J := jacobianMatrix F w; let Js := jacobianMatrix F w_star
  have htr : ∀ X : Matrix ι (Fin p) ℝ, ‖Xᵀ‖ = ‖X‖ := fun X ↦ by
    simpa [conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose X
  have hM_ge : lipF * lipJac ≤ M := by
    rw [show M = regBoundM lipHess lipJac lipF from rfl, regBoundM_def]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hprod : (2 * lipF) * (lipJac * ‖w - w_star‖) ≤ (ε / 2) * μ :=
    calc (2 * lipF) * (lipJac * ‖w - w_star‖) = 2 * (lipF * lipJac) * ‖w - w_star‖ := by ring
      _ ≤ 2 * M * (ε * μ / (4 * M)) :=
          mul_le_mul (by linarith) hdist (norm_nonneg _) (by positivity)
      _ = (ε / 2) * μ := by field_simp [hM_pos.ne']; ring
  have h1 : ‖ntkMatrix F w - ntkMatrix F w_star‖ ≤ (ε / 2) * μ := by
    rw [ntkMatrix_def, ntkMatrix_def]
    exact (norm_mul_transpose_sub_le J Js).trans ((mul_le_mul
      (by linarith [hJ_bdd w hw, hJ_bdd w_star hw_star]) (hlipJ w hw w_star hw_star)
      (norm_nonneg _) (by positivity)).trans hprod)
  refine ⟨h1, ?_⟩; rw [gaussNewtonMatrix_def, gaussNewtonMatrix_def]
  change ‖Jᵀ * J - Jsᵀ * Js‖ ≤ (ε / 2) * μ
  rw [show Jᵀ * J - Jsᵀ * Js = Jᵀ * (Jᵀ)ᵀ - Jsᵀ * (Jsᵀ)ᵀ by
    rw [Matrix.transpose_transpose, Matrix.transpose_transpose]]
  refine (norm_mul_transpose_sub_le Jᵀ Jsᵀ).trans ?_
  rw [htr J, htr Js, ← Matrix.transpose_sub, htr (J - Js)]
  exact (mul_le_mul (by linarith [hJ_bdd w hw, hJ_bdd w_star hw_star])
    (hlipJ w hw w_star hw_star) (norm_nonneg _) (by positivity)).trans hprod

/-- Under `(ntkMatrix F w_star - μ • 1).PosSemidef`, `ntkMatrix F w` stays `(1 ∓ ε / 2)`-close to
`ntkMatrix F w_star` across `localEllipsoid`. -/
theorem ntkMatrix_close_in_localEllipsoid [DecidableEq ι] (hy : F w_star = y) (hμ : 0 < μ)
    (hε : 0 ≤ ε) (hNTK_star : (ntkMatrix F w_star - μ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    (1 - ε / 2) • ntkMatrix F w_star ≤ ntkMatrix F w ∧
      ntkMatrix F w ≤ (1 + ε / 2) • ntkMatrix F w_star :=
  matrix_sandwich_of_smul_one_le (ntkMatrix_isHermitian F w) (ntkMatrix_isHermitian F w_star)
    (by positivity) (Matrix.le_iff.mpr hNTK_star) (norm_ntk_and_gn_diff_le hy hε hμ hReg hw).1

/-- For `γ ≥ μ`, `gaussNewtonMatrix F w_star + γ • 1` stays `(1 ∓ ε / 2)`-close to
`gaussNewtonMatrix F w + γ • 1` across `localEllipsoid`. -/
theorem gaussNewton_close_in_localEllipsoid (hy : F w_star = y) (hμ : 0 < μ) (hμγ : μ ≤ γ)
    (hε : 0 ≤ ε)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    (1 - ε / 2) • (gaussNewtonMatrix F w + γ • (1 : Matrix (Fin p) (Fin p) ℝ)) ≤
        gaussNewtonMatrix F w_star + γ • (1 : Matrix (Fin p) (Fin p) ℝ) ∧
      gaussNewtonMatrix F w_star + γ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤
        (1 + ε / 2) • (gaussNewtonMatrix F w + γ • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  let _ := Classical.decEq ι
  have hherm : ∀ u, (gaussNewtonMatrix F u + γ • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian :=
    fun u ↦ (gaussNewtonMatrix_isHermitian F u).add (isHermitian_smul_one γ)
  have hc : γ • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ gaussNewtonMatrix F w + γ • 1 := by
    rw [Matrix.le_iff, add_sub_cancel_right]; exact gaussNewtonMatrix_posSemidef F w
  have hnorm : ‖(gaussNewtonMatrix F w_star + γ • (1 : Matrix (Fin p) (Fin p) ℝ)) -
      (gaussNewtonMatrix F w + γ • 1)‖ ≤ (ε / 2) * γ := by
    rw [add_sub_add_right_eq_sub, norm_sub_rev]
    exact (norm_ntk_and_gn_diff_le hy hε hμ hReg hw).2.trans
      (mul_le_mul_of_nonneg_left hμγ (by positivity))
  exact matrix_sandwich_of_smul_one_le (hherm w_star) (hherm w) (by positivity) hc hnorm

/-- For `γ ≥ μ` and `ε ∈ (0, 1)`, `dampedHessian` stays `(1 ∓ ε)`-close to
`gaussNewtonMatrix F w + γ • 1` across `localEllipsoid`. -/
theorem dampedHessian_close_gaussNewton_in_localEllipsoid (hy : F w_star = y) (hμ : 0 < μ)
    (hμγ : μ ≤ γ) (hε : ε ∈ Set.Ioo 0 1)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    (1 - ε) • (gaussNewtonMatrix F w + γ • (1 : Matrix (Fin p) (Fin p) ℝ)) ≤
        dampedHessian (leastSquaresLoss F y) γ w ∧
      dampedHessian (leastSquaresLoss F y) γ w ≤
        (1 + ε) • (gaussNewtonMatrix F w + γ • (1 : Matrix (Fin p) (Fin p) ℝ)) := by
  have hw_star := mem_localEllipsoid_center (leastSquaresLoss F y) μ w_star
    (epsLoc_nonneg_of_reg ε μ lipHess lipJac lipF hε.1.le hμ)
  have hReg' := hReg; rw [hasLocalSecondOrderReg_def] at hReg'
  obtain ⟨hs1, hs2⟩ := dampedHessian_sandwich_at_star hy hμ hμγ hε.1.le hReg hw
  have hstar : dampedHessian (leastSquaresLoss F y) γ w_star =
      gaussNewtonMatrix F w_star + γ • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    rw [dampedHessian_def, hessianMatrix_leastSquaresLoss_of_contDiffAt
      (hReg'.2.2.2.1 w_star hw_star) hy]
  rw [hstar] at hs1 hs2
  obtain ⟨hg1, hg2⟩ := gaussNewton_close_in_localEllipsoid hy hμ hμγ hε.1.le hReg hw
  set Gw := gaussNewtonMatrix F w + γ • (1 : Matrix (Fin p) (Fin p) ℝ)
  have hGw : Gw.PosSemidef :=
    (gaussNewtonMatrix_posSemidef F w).add (PosSemidef.one.smul (lt_of_lt_of_le hμ hμγ).le)
  exact ⟨((smul_le_smul_of_posSemidef hGw (by nlinarith [hε.1] :
      1 - ε ≤ (1 - ε / 4) * (1 - ε / 2))).trans
        (mul_smul (1 - ε / 4) (1 - ε / 2) Gw ▸ smul_le_smul_left_of_le hg1
          (by linarith [hε.2]))).trans hs1,
    hs2.trans ((mul_smul (1 + ε / 4) (1 + ε / 2) Gw ▸ smul_le_smul_left_of_le hg2
      (by linarith [hε.1])).trans (smul_le_smul_of_posSemidef hGw
        (by nlinarith [hε.1, hε.2] : (1 + ε / 4) * (1 + ε / 2) ≤ 1 + ε)))⟩

/-- Under `(ntkMatrix F w_star - μ • 1).PosSemidef` and `ε ∈ (0, 1)`, `jacobianMatrix F w` has
full row rank `Fintype.card ι` throughout `localEllipsoid`. -/
theorem jacobianMatrix_full_row_rank_in_localEllipsoid [DecidableEq ι] (hy : F w_star = y)
    (hμ : 0 < μ) (hε : ε ∈ Set.Ioo 0 1)
    (hNTK_star : (ntkMatrix F w_star - μ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    (jacobianMatrix F w).rank = Fintype.card ι := by
  have h12 : 0 < 1 - ε / 2 := by linarith [hε.2]
  have hpd := posDef_of_smul_one_le (ntkMatrix_isHermitian F w) (mul_pos h12 hμ)
    ((mul_smul (1 - ε / 2) μ (1 : Matrix ι ι ℝ) ▸
      smul_le_smul_left_of_le (Matrix.le_iff.mpr hNTK_star) h12.le).trans
      (ntkMatrix_close_in_localEllipsoid hy hμ hε.1.le hNTK_star hReg hw).1)
  apply le_antisymm (Matrix.rank_le_card_height _)
  rw [← Matrix.rank_of_isUnit _ hpd.isUnit, ntkMatrix_def]; exact Matrix.rank_mul_le_left _ _

/-! ### 5. Preconditioned Smoothness and Preconditioned PŁ* -/

private lemma antitoneOn_Icc_of_hasDerivAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hf' : ∀ t ∈ Icc a b, f' t ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun t ht ↦ (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hf t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ hf' t (interior_subset ht))

/-- Uniform `(1 + ε)`-preconditioned smoothness of `leastSquaresLoss F y` across `localEllipsoid`
with respect to `dampedHessian` (`γ ≥ μ`). -/
theorem preconditioned_smoothness_in_localEllipsoid (hy : F w_star = y) (hμ : 0 < μ) (hμγ : μ ≤ γ)
    (hε : ε ∈ Set.Ioo 0 1)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
    (hw' : w' ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
    (hw'' : w'' ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    leastSquaresLoss F y w'' ≤ leastSquaresLoss F y w' + ⟪∇ (leastSquaresLoss F y) w', w'' - w'⟫ +
      ((1 + ε) / 2) * weightedNormSq (dampedHessian (leastSquaresLoss F y) γ w) (w'' - w') := by
  set L := leastSquaresLoss F y; set d := w'' - w'; set C := weightedNormSq (dampedHessian L γ w) d
  have hw_star := mem_localEllipsoid_center L μ w_star
    (epsLoc_nonneg_of_reg ε μ lipHess lipJac lipF hε.1.le hμ)
  have hReg' := hReg; rw [hasLocalSecondOrderReg_def] at hReg'
  have hconv := convex_localEllipsoid (r := epsLoc ε μ (regBoundM lipHess lipJac lipF))
    (hReg'.2.2.2.1 w_star hw_star) hy hμ.le
  let seg : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ w' + t • d
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1,
      seg t ∈ localEllipsoid L μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)) := fun t ht ↦
    (show seg t = (1 - t) • w' + t • w'' by simp [seg, d, sub_smul, smul_sub]; abel) ▸
      hconv hw' hw'' (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let h1 : ℝ → ℝ := fun t ↦ ⟪∇ L (seg t), d⟫ - ⟪∇ L w', d⟫ - (1 + ε) * C * t
  let h0 : ℝ → ℝ := fun t ↦ L (seg t) - L w' - t * ⟪∇ L w', d⟫ - ((1 + ε) / 2) * C * t ^ 2
  have hh1_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt h1 (weightedNormSq (hessianMatrix L (seg t)) d - (1 + ε) * C) t := fun t ht ↦ by
    have hC2 := hReg'.2.2.2.2.1 (seg t) (hseg_mem t ht)
    have hseg_d : HasDerivAt seg d t := by
      simpa [seg] using ((hasDerivAt_id t).smul_const d).const_add w'
    have hg_d := ((hC2.hasDerivAt_gradient_comp hseg_d).inner ℝ
      (hasDerivAt_const t d)).congr_deriv (by
        rw [inner_zero_right, zero_add, real_inner_comm, ← toEuclideanCLM_hessianMatrix,
          Matrix.inner_toEuclideanCLM, ← weightedNormSq_def])
    exact (hg_d.sub_const ⟪∇ L w', d⟫).sub
      (((hasDerivAt_id t).const_mul ((1 + ε) * C)).congr_deriv (mul_one _))
  have hh1_np : ∀ t ∈ Icc (0 : ℝ) 1,
      weightedNormSq (hessianMatrix L (seg t)) d - (1 + ε) * C ≤ 0 := fun t ht ↦ by
    have hle1 : hessianMatrix L (seg t) ≤ dampedHessian L γ (seg t) := by
      rw [Matrix.le_iff, dampedHessian_def, add_sub_cancel_left]
      exact PosSemidef.one.smul (lt_of_lt_of_le hμ hμγ).le
    have hle2 := (dampedHessian_close_in_localEllipsoid hy hμ hμγ hε hReg hw (hseg_mem t ht)).2
    linarith [weightedNormSq_mono hle1 d,
      (weightedNormSq_mono hle2 d).trans_eq (weightedNormSq_smul_matrix (1 + ε) _ d)]
  have hh1_le0 : ∀ t ∈ Icc (0 : ℝ) 1, h1 t ≤ 0 := fun t ht ↦
    (antitoneOn_Icc_of_hasDerivAt_nonpos hh1_d hh1_np (left_mem_Icc.mpr zero_le_one) ht
      ht.1).trans_eq (by dsimp only [h1, seg]; rw [zero_smul, add_zero]; ring)
  have hh0_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h0 (h1 t) t := fun t ht ↦ by
    have hC2 := hReg'.2.2.2.2.1 (seg t) (hseg_mem t ht)
    have hseg_d : HasDerivAt seg d t := by
      simpa [seg] using ((hasDerivAt_id t).smul_const d).const_add w'
    have hL_d : HasDerivAt (fun s ↦ L (seg s)) ⟪∇ L (seg t), d⟫ t :=
      (hC2.differentiableAt (by decide)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hseg_d
    exact ((hL_d.sub_const (L w')).sub
      (((hasDerivAt_id t).mul_const ⟪∇ L w', d⟫).congr_deriv (one_mul _))).sub
      (((hasDerivAt_pow 2 t).const_mul (((1 + ε) / 2) * C)).congr_deriv (by push_cast; ring))
  have hh0_1 : h0 1 ≤ 0 :=
    (antitoneOn_Icc_of_hasDerivAt_nonpos hh0_d hh1_le0 (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) zero_le_one).trans_eq
      (by dsimp only [h0, seg]; rw [zero_smul, add_zero]; ring)
  dsimp only [h0] at hh0_1; rw [show seg 1 = w'' by simp [seg, d]] at hh0_1; linarith

/-- Quadratic upper bound
$L(w'') \le \frac{1 + \varepsilon}{2} \|w'' - w_\star\|_{H_L(w) + \gamma I}^2$ around `F w_star = y`
inside `localEllipsoid`. -/
theorem loss_le_weightedNormSq_in_localEllipsoid (hy : F w_star = y) (hμ : 0 < μ) (hμγ : μ ≤ γ)
    (hε : ε ∈ Set.Ioo 0 1)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
    (hw'' : w'' ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    leastSquaresLoss F y w'' ≤ ((1 + ε) / 2) *
      weightedNormSq (dampedHessian (leastSquaresLoss F y) γ w) (w'' - w_star) := by
  have hw_star := mem_localEllipsoid_center (leastSquaresLoss F y) μ w_star
    (epsLoc_nonneg_of_reg ε μ lipHess lipJac lipF hε.1.le hμ)
  have hsm := preconditioned_smoothness_in_localEllipsoid hy hμ hμγ hε hReg hw hw_star hw''
  have hReg' := hReg; rw [hasLocalSecondOrderReg_def] at hReg'
  have hgrad0 : ∇ (leastSquaresLoss F y) w_star = 0 := by
    rw [gradient_leastSquaresLoss ((hReg'.2.2.2.1 w_star hw_star).differentiableAt (by decide)) y,
      hy, sub_self, WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero]
  rwa [(leastSquaresLoss_eq_zero_iff F y w_star).mpr hy, hgrad0, inner_zero_left, zero_add,
    zero_add] at hsm

private lemma preconditioned_plStar_of_ntk_lower [DecidableEq ι] {α : ℝ} (hy : F w_star = y)
    (hμ : 0 < μ) (hμγ : μ ≤ γ) (hε : ε ∈ Set.Ioo 0 1) (hα : 0 < α)
    (hK_low : α • (1 : Matrix ι ι ℝ) ≤ ntkMatrix F w)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    (1 / (1 + ε)) * (α / (α + γ)) * leastSquaresLoss F y w ≤
      weightedNormSq (dampedHessian (leastSquaresLoss F y) γ w)⁻¹
        (∇ (leastSquaresLoss F y) w) / 2 := by
  have hγ : 0 < γ := lt_of_lt_of_le hμ hμγ
  let J := jacobianMatrix F w
  let M₁ := gaussNewtonMatrix F w + γ • (1 : Matrix (Fin p) (Fin p) ℝ)
  let M₂ := ntkMatrix F w + γ • (1 : Matrix ι ι ℝ)
  have hM₁_pd : M₁.PosDef := posDef_of_smul_one_le
    ((gaussNewtonMatrix_isHermitian F w).add (isHermitian_smul_one γ)) hγ
    (by rw [Matrix.le_iff]; simpa [M₁] using gaussNewtonMatrix_posSemidef F w)
  have hM₂_pd : M₂.PosDef := posDef_of_smul_one_le
    ((ntkMatrix_isHermitian F w).add (isHermitian_smul_one γ)) hγ
    (by rw [Matrix.le_iff]; simpa [M₂] using ntkMatrix_posSemidef F w)
  have hMJ : M₂ * J = J * M₁ := by
    simp [M₁, M₂, J, gaussNewtonMatrix_def, ntkMatrix_def, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
  have hM₁_inv := Matrix.mul_nonsing_inv M₁ (isUnit_iff_ne_zero.mpr hM₁_pd.det_pos.ne')
  have hM₂_inv := Matrix.nonsing_inv_mul M₂ (isUnit_iff_ne_zero.mpr hM₂_pd.det_pos.ne')
  have hcomm : J * M₁⁻¹ = M₂⁻¹ * J := by
    calc J * M₁⁻¹ = M₂⁻¹ * (M₂ * J) * M₁⁻¹ := by rw [← Matrix.mul_assoc, hM₂_inv, Matrix.one_mul]
      _ = M₂⁻¹ * J * (M₁ * M₁⁻¹) := by rw [hMJ]; simp only [Matrix.mul_assoc]
      _ = M₂⁻¹ * J := by rw [hM₁_inv, Matrix.mul_one]
  have hpush : J * M₁⁻¹ * Jᵀ = 1 - γ • M₂⁻¹ := by
    rw [hcomm, Matrix.mul_assoc, show J * Jᵀ = M₂ - γ • 1 by simp [M₂, J, ntkMatrix_def],
      Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hM₂_inv]
  have hαγ : 0 < α + γ := add_pos hα hγ
  have hM₂_inv_le : M₂⁻¹ ≤ (α + γ)⁻¹ • (1 : Matrix ι ι ℝ) :=
    (Matrix.PosDef.inv_le_inv (posDef_of_smul_one_le (isHermitian_smul_one _) hαγ le_rfl)
      (by rw [Matrix.le_iff]; simpa [M₂, add_smul, sub_eq_add_neg, add_assoc] using
        Matrix.le_iff.mp hK_low)).trans_eq (inv_smul_one hαγ.ne')
  have hmat_eq : γ • ((α + γ)⁻¹ • (1 : Matrix ι ι ℝ) - M₂⁻¹) =
      1 - γ • M₂⁻¹ - (α / (α + γ)) • 1 := by
    have hsc : 1 - α / (α + γ) = γ * (α + γ)⁻¹ := by field_simp [hαγ.ne']; ring
    rw [smul_sub, smul_smul]; ext i j; simp [Matrix.one_apply]; split_ifs <;> linarith [hsc]
  have hpush_ge : (α / (α + γ)) • (1 : Matrix ι ι ℝ) ≤ J * M₁⁻¹ * Jᵀ := by
    rw [hpush, Matrix.le_iff, ← hmat_eq]; exact (Matrix.le_iff.mp hM₂_inv_le).smul hγ.le
  have hP_pd := (dampedHessian_lower_bound_in_localEllipsoid hy hμ hμγ hε hReg hw).2
  have hP_le := (dampedHessian_close_gaussNewton_in_localEllipsoid hy hμ hμγ hε hReg hw).2
  have hP_inv_ge : (1 + ε)⁻¹ • M₁⁻¹ ≤ (dampedHessian (leastSquaresLoss F y) γ w)⁻¹ := by
    have hinv_s : ((1 + ε) • M₁)⁻¹ = (1 + ε)⁻¹ • M₁⁻¹ := Matrix.inv_eq_right_inv
      (by rw [smul_mul_smul_comm, mul_inv_cancel₀ (by linarith [hε.1]), one_smul, hM₁_inv])
    exact hinv_s ▸ Matrix.PosDef.inv_le_inv hP_pd hP_le
  have hReg' := hReg; rw [hasLocalSecondOrderReg_def] at hReg'
  have hgrad := ofLp_gradient_leastSquaresLoss
    ((hReg'.2.2.2.1 w hw).differentiableAt (by decide)) y
  let r := (F w - y).ofLp
  have hq1 : (1 + ε)⁻¹ * (r ⬝ᵥ ((J * M₁⁻¹ * Jᵀ) *ᵥ r)) ≤
      weightedNormSq (dampedHessian (leastSquaresLoss F y) γ w)⁻¹ (∇ (leastSquaresLoss F y) w) := by
    have hm := weightedNormSq_mono hP_inv_ge (∇ (leastSquaresLoss F y) w)
    have hquad_eq : (Jᵀ *ᵥ r) ⬝ᵥ (M₁⁻¹ *ᵥ (Jᵀ *ᵥ r)) = r ⬝ᵥ ((J * M₁⁻¹ * Jᵀ) *ᵥ r) := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rwa [weightedNormSq_smul_matrix, weightedNormSq_def, hgrad,
      show jacobianMatrix F w = J from rfl, show (F w - y).ofLp = r from rfl, hquad_eq] at hm
  have hp := (Matrix.le_iff.mp hpush_ge).dotProduct_mulVec_nonneg r
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, star_trivial, sub_nonneg] at hp
  rw [show r ⬝ᵥ r = 2 * leastSquaresLoss F y w by
    rw [leastSquaresLoss_def, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; ring] at hp
  have hfin := (mul_le_mul_of_nonneg_left hp
    (inv_nonneg.mpr (by linarith [hε.1] : 0 ≤ 1 + ε))).trans hq1
  rw [one_div]; linarith

/-- Preconditioned $\mathrm{P\L}^\star$ inequality under `IsNTKPLStarOn` on `localEllipsoid`. -/
theorem preconditioned_plStar_in_localEllipsoid [DecidableEq ι] (hy : F w_star = y) (hμ : 0 < μ)
    (hμγ : μ ≤ γ) (hε : ε ∈ Set.Ioo 0 1)
    (hNTK : IsNTKPLStarOn F μ
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF))))
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    (1 / (1 + ε)) * (1 / (1 + γ / μ)) * leastSquaresLoss F y w ≤
      weightedNormSq (dampedHessian (leastSquaresLoss F y) γ w)⁻¹
        (∇ (leastSquaresLoss F y) w) / 2 := by
  have hmain := preconditioned_plStar_of_ntk_lower hy hμ hμγ hε hμ
    (Matrix.le_iff.mpr ((isNTKPLStarOn_iff.mp hNTK).2 w hw)) hReg hw
  rwa [show 1 / (1 + γ / μ) = μ / (μ + γ) by
    field_simp [hμ.ne', (add_pos hμ (lt_of_lt_of_le hμ hμγ)).ne']]

/-- Preconditioned $\mathrm{P\L}^\star$ inequality assuming only the single-point tangent-kernel
bound `(ntkMatrix F w_star - μ • 1).PosSemidef` at `w_star`. -/
theorem preconditioned_plStar_of_star_ntk [DecidableEq ι] (hy : F w_star = y) (hμ : 0 < μ)
    (hμγ : μ ≤ γ) (hε : ε ∈ Set.Ioo 0 1)
    (hNTK_star : (ntkMatrix F w_star - μ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    (1 / (1 + ε)) * (((1 - ε / 2) * μ) / ((1 - ε / 2) * μ + γ)) * leastSquaresLoss F y w ≤
      weightedNormSq (dampedHessian (leastSquaresLoss F y) γ w)⁻¹
        (∇ (leastSquaresLoss F y) w) / 2 := by
  have h12 : 0 < 1 - ε / 2 := by linarith [hε.2]
  exact preconditioned_plStar_of_ntk_lower hy hμ hμγ hε (mul_pos h12 hμ)
    ((mul_smul (1 - ε / 2) μ (1 : Matrix ι ι ℝ) ▸
      smul_le_smul_left_of_le (Matrix.le_iff.mpr hNTK_star) h12.le).trans
      (ntkMatrix_close_in_localEllipsoid hy hμ hε.1.le hNTK_star hReg hw).1) hReg hw

/-! ### 6. Local Preconditioned Descent and One-Step Evolution -/

/-- General preconditioned descent bound for any step size `ηDN` when `w_k` and
`dampedNewtonStep L ηDN γ w_k` both lie in `localEllipsoid`. -/
theorem loss_dampedNewtonStep_le_in_localEllipsoid (hy : F w_star = y) (hμ : 0 < μ) (hμγ : μ ≤ γ)
    (hε : ε ∈ Set.Ioo 0 1)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w_k ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
    (hw_next : dampedNewtonStep (leastSquaresLoss F y) ηDN γ w_k ∈
      localEllipsoid (leastSquaresLoss F y) μ w_star
        (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    leastSquaresLoss F y (dampedNewtonStep (leastSquaresLoss F y) ηDN γ w_k) ≤
      leastSquaresLoss F y w_k - ηDN * (1 - (1 + ε) / 2 * ηDN) *
        weightedNormSq (dampedHessian (leastSquaresLoss F y) γ w_k)⁻¹
          (∇ (leastSquaresLoss F y) w_k) := by
  set L := leastSquaresLoss F y; set P := dampedHessian L γ w_k; set g := ∇ L w_k
  have hP_pd : P.PosDef := (dampedHessian_lower_bound_in_localEllipsoid hy hμ hμγ hε hReg hw).2
  have hsm := preconditioned_smoothness_in_localEllipsoid hy hμ hμγ hε hReg hw hw hw_next
  have hstep : dampedNewtonStep L ηDN γ w_k - w_k = (-ηDN) • WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp) := by
    rw [dampedNewtonStep_def, sub_sub_cancel_left, neg_smul]
  have hinner : ⟪g, (-ηDN) • WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)⟫ = -ηDN * weightedNormSq P⁻¹ g := by
    rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
      dotProduct_comm, ← weightedNormSq_def]
  have hquad : weightedNormSq P ((-ηDN) • WithLp.toLp 2 (P⁻¹ *ᵥ g.ofLp)) =
      ηDN ^ 2 * weightedNormSq P⁻¹ g := by
    rw [weightedNormSq_smul, neg_sq, weightedNormSq_toLp_inv_mulVec hP_pd]
  change L (dampedNewtonStep L ηDN γ w_k) ≤ L w_k + ⟪g, dampedNewtonStep L ηDN γ w_k - w_k⟫ +
    (1 + ε) / 2 * weightedNormSq P (dampedNewtonStep L ηDN γ w_k - w_k) at hsm
  rw [hstep, hinner, hquad] at hsm; linarith

/-- One-step linear loss contraction of damped Newton with `ηDN = (1 + ε)⁻¹` and `γ = μ` inside
`localEllipsoid`. -/
theorem local_preconditioned_descent [DecidableEq ι] (hy : F w_star = y) (hμ : 0 < μ)
    (hε : ε ∈ Set.Ioo 0 1)
    (hNTK : IsNTKPLStarOn F μ
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF))))
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w_k ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
    (hw_next : dampedNewtonStep (leastSquaresLoss F y) (1 + ε)⁻¹ μ w_k ∈
      localEllipsoid (leastSquaresLoss F y) μ w_star
        (epsLoc ε μ (regBoundM lipHess lipJac lipF))) :
    leastSquaresLoss F y (dampedNewtonStep (leastSquaresLoss F y) (1 + ε)⁻¹ μ w_k) ≤
      (1 - 1 / (2 * (1 + ε) ^ 2)) * leastSquaresLoss F y w_k := by
  have h1e : 0 < 1 + ε := by linarith [hε.1]
  have hdesc := loss_dampedNewtonStep_le_in_localEllipsoid hy hμ le_rfl hε hReg hw hw_next
  have hpl := preconditioned_plStar_in_localEllipsoid hy hμ le_rfl hε hNTK hReg hw
  rw [div_self hμ.ne', show (1 : ℝ) + 1 = 2 by norm_num] at hpl
  rw [show (1 + ε)⁻¹ * (1 - (1 + ε) / 2 * (1 + ε)⁻¹) = (1 / (1 + ε)) * (1 / 2) by
    field_simp [h1e.ne']; ring] at hdesc
  have hmul := mul_le_mul_of_nonneg_left hpl (one_div_nonneg.mpr h1e.le)
  have hsc : (1 / (1 + ε)) * ((1 / (1 + ε)) * (1 / 2) * leastSquaresLoss F y w_k) =
      (1 / (2 * (1 + ε) ^ 2)) * leastSquaresLoss F y w_k := by field_simp [h1e.ne']
  linarith

/-- Specialization at `ε = 1 / 6` and `γ = μ` yielding the `2 / 3` contraction rate for every
`ηDN ∈ [5 / 6, 6 / 7]` (including both `5 / 6` and `(1 + 1 / 6)⁻¹ = 6 / 7`) under single-point
`(ntkMatrix F w_star - μ • 1).PosSemidef`. -/
theorem local_preconditioned_descent_two_thirds [DecidableEq ι] (hy : F w_star = y) (hμ : 0 < μ)
    (hη : ηDN ∈ Set.Icc (5 / 6 : ℝ) (6 / 7))
    (hNTK_star : (ntkMatrix F w_star - μ • (1 : Matrix ι ι ℝ)).PosSemidef)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star
        (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF))) lipF lipJac lipHess)
    (hw : w_k ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF)))
    (hw_next : dampedNewtonStep (leastSquaresLoss F y) ηDN μ w_k ∈
      localEllipsoid (leastSquaresLoss F y) μ w_star
        (epsLoc (1 / 6) μ (regBoundM lipHess lipJac lipF))) :
    leastSquaresLoss F y (dampedNewtonStep (leastSquaresLoss F y) ηDN μ w_k) ≤
      (2 / 3 : ℝ) * leastSquaresLoss F y w_k := by
  have hε16 : (1 / 6 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hdesc := loss_dampedNewtonStep_le_in_localEllipsoid hy hμ le_rfl hε16 hReg hw hw_next
  have hpl := preconditioned_plStar_of_star_ntk hy hμ le_rfl hε16 hNTK_star hReg hw
  rw [show (((1 - (1 / 6 : ℝ) / 2) * μ) / ((1 - (1 / 6 : ℝ) / 2) * μ + μ)) = 11 / 23 by
    field_simp [hμ.ne']; norm_num] at hpl
  have hq : 185 / 432 ≤ ηDN * (1 - (1 + (1 / 6 : ℝ)) / 2 * ηDN) := by nlinarith [hη.1, hη.2]
  nlinarith [leastSquaresLoss_nonneg F y w_k]

private lemma spectral_resolvent_bounds {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosSemidef) (hμ : 0 < μ) (hγ : 0 < γ) (hη0 : 0 < ηDN) (hη1 : ηDN ≤ 1)
    (d : EuclideanSpace ℝ (Fin p)) :
    weightedNorm (H + μ • 1)
        (WithLp.toLp 2 ((1 - ηDN • ((H + γ • 1)⁻¹ * H)) *ᵥ d.ofLp)) ≤
        weightedNorm (H + μ • 1) d ∧
      ‖WithLp.toLp 2 (((H + γ • 1)⁻¹ * H) *ᵥ d.ofLp)‖ ≤
        (1 / (2 * Real.sqrt γ)) * weightedNorm (H + μ • 1) d := by
  let U : Matrix (Fin p) (Fin p) ℝ := ↑hH.isHermitian.eigenvectorUnitary
  let lam : Fin p → ℝ := hH.isHermitian.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := fun i ↦ hH.eigenvalues_nonneg i
  have hUt : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hUUt : U * Uᵀ = 1 := by rw [← hUt]; simp [U]
  have hUtU : Uᵀ * U = 1 := by rw [← hUt]; simp [U]
  have hone : (1 : Matrix (Fin p) (Fin p) ℝ) = U * diagonal (fun _ : Fin p ↦ (1 : ℝ)) * Uᵀ := by
    rw [diagonal_one, Matrix.mul_one, hUUt]
  have hH_eq : H = U * diagonal lam * Uᵀ := by
    simpa [U, lam, hUt] using spectral_decomp_real hH.isHermitian
  have hshift : ∀ c : ℝ, H + c • (1 : Matrix (Fin p) (Fin p) ℝ) =
      U * diagonal (fun i ↦ lam i + c) * Uᵀ := fun c ↦ by
    nth_rw 1 [hH_eq, hone]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hPinv : (H + γ • 1)⁻¹ = U * diagonal (fun i ↦ (lam i + γ)⁻¹) * Uᵀ := by
    have hdiag : diagonal (fun i ↦ lam i + γ) * diagonal (fun i ↦ (lam i + γ)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (by linarith [hlam i]))
    apply Matrix.inv_eq_right_inv; rw [hshift γ]
    calc (U * diagonal (fun i ↦ lam i + γ) * Uᵀ) * (U * diagonal (fun i ↦ (lam i + γ)⁻¹) * Uᵀ)
        = U * (diagonal (fun i ↦ lam i + γ) * (Uᵀ * U) * diagonal (fun i ↦ (lam i + γ)⁻¹)) *
            Uᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUtU, Matrix.mul_one, hdiag, Matrix.mul_one, hUUt]
  have hPH : (H + γ • 1)⁻¹ * H = U * diagonal (fun i ↦ (lam i + γ)⁻¹ * lam i) * Uᵀ := by
    rw [hPinv, hH_eq]
    calc (U * diagonal (fun i ↦ (lam i + γ)⁻¹) * Uᵀ) * (U * diagonal lam * Uᵀ)
        = U * (diagonal (fun i ↦ (lam i + γ)⁻¹) * (Uᵀ * U) * diagonal lam) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ (lam i + γ)⁻¹ * lam i) * Uᵀ := by
          rw [hUtU, Matrix.mul_one, diagonal_mul_diagonal]
  let cvec : Fin p → ℝ := Uᵀ *ᵥ d.ofLp
  have hU_vec : ∀ f : Fin p → ℝ,
      (U * diagonal f * Uᵀ) *ᵥ d.ofLp = U *ᵥ (fun i ↦ f i * cvec i) := fun f ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    congr 1; ext i; simp [mulVec_diagonal, cvec]
  have hU_dot : ∀ x y : Fin p → ℝ, (U *ᵥ x) ⬝ᵥ (U *ᵥ y) = x ⬝ᵥ y := fun x y ↦ by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUtU,
      Matrix.one_mulVec]
  have hU_mul : ∀ a x : Fin p → ℝ,
      (U * diagonal a * Uᵀ) *ᵥ (U *ᵥ x) = U *ᵥ (fun i ↦ a i * x i) := fun a x ↦ by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec x Uᵀ U, hUtU, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec]; congr 1; ext i; simp [mulVec_diagonal]
  have hM_diag : ∀ f : Fin p → ℝ,
      weightedNormSq (H + μ • 1) (WithLp.toLp 2 ((U * diagonal f * Uᵀ) *ᵥ d.ofLp)) =
        ∑ i, (lam i + μ) * (f i * cvec i) ^ 2 := fun f ↦ by
    rw [weightedNormSq_def, WithLp.ofLp_toLp, hshift μ, hU_vec f, hU_mul, hU_dot, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hM_d : weightedNormSq (H + μ • 1) d = ∑ i, (lam i + μ) * (cvec i) ^ 2 := by
    have h1 := hM_diag (fun _ ↦ 1)
    rw [← hone, Matrix.one_mulVec, WithLp.toLp_ofLp] at h1; simpa using h1
  constructor
  · rw [weightedNorm_def, weightedNorm_def]; apply Real.sqrt_le_sqrt
    have hmat : 1 - ηDN • ((H + γ • 1)⁻¹ * H) =
        U * diagonal (fun i ↦ 1 - ηDN * ((lam i + γ)⁻¹ * lam i)) * Uᵀ := by
      nth_rw 1 [hone, hPH]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hmat, hM_diag, hM_d]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hf0 : 0 ≤ (lam i + γ)⁻¹ * lam i :=
      mul_nonneg (inv_nonneg.mpr (by linarith [hlam i])) (hlam i)
    have hf1 : (lam i + γ)⁻¹ * lam i ≤ 1 := by
      rw [inv_mul_le_iff₀ (by linarith [hlam i])]; linarith
    have ht0 : 0 ≤ ηDN * ((lam i + γ)⁻¹ * lam i) := mul_nonneg hη0.le hf0
    have ht1 : ηDN * ((lam i + γ)⁻¹ * lam i) ≤ 1 := (mul_le_of_le_one_left hf0 hη1).trans hf1
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)) (by linarith [hlam i])
  · have hsq : ‖WithLp.toLp 2 (((H + γ • 1)⁻¹ * H) *ᵥ d.ofLp)‖ ^ 2 ≤
        (1 / (4 * γ)) * weightedNormSq (H + μ • 1) d := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial, hPH,
        hU_vec, hU_dot, dotProduct, hM_d, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← sq, mul_pow, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [inv_mul_eq_div, div_pow, div_le_iff₀ (pow_pos (by linarith [hlam i]) 2)]
      have hdiff : (1 / (4 * γ)) * (lam i + μ) * (lam i + γ) ^ 2 - (lam i) ^ 2 =
          (lam i * (lam i - γ) ^ 2 + μ * (lam i + γ) ^ 2) / (4 * γ) := by
        field_simp [hγ.ne']; ring
      linarith [div_nonneg (add_nonneg (mul_nonneg (hlam i) (sq_nonneg (lam i - γ)))
        (mul_nonneg hμ.le (sq_nonneg (lam i + γ)))) (by positivity : (0 : ℝ) ≤ 4 * γ)]
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq
      (mul_nonneg (by positivity) (weightedNorm_nonneg _ d))]; apply Real.sqrt_le_sqrt
    rw [mul_pow, sq_weightedNorm (hH.add (PosSemidef.one.smul hμ.le)), div_pow, one_pow, mul_pow,
      Real.sq_sqrt hγ.le]; linarith

/-- For `γ ≥ μ`, `ε ∈ (0, 1)`, and any step size `ηDN ∈ (0, (1 + ε)⁻¹]`, one damped-Newton step
from `localEllipsoid ... (eps_loc / 3)` stays in `localEllipsoid ... eps_loc`. -/
theorem one_step_evolution_in_localEllipsoid (hy : F w_star = y) (hμ : 0 < μ) (hμγ : μ ≤ γ)
    (hε : ε ∈ Set.Ioo 0 1) (hη : ηDN ∈ Set.Ioc 0 ((1 + ε)⁻¹))
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w_k ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF) / 3)) :
    dampedNewtonStep (leastSquaresLoss F y) ηDN γ w_k ∈
      localEllipsoid (leastSquaresLoss F y) μ w_star
        (epsLoc ε μ (regBoundM lipHess lipJac lipF)) := by
  set L := leastSquaresLoss F y; set M := regBoundM lipHess lipJac lipF
  set eps_loc := epsLoc ε μ M; set d := w_k - w_star
  have hε_pos : 0 < ε := hε.1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (one_le_regBoundM lipHess lipJac lipF)
  have heps_pos : 0 < eps_loc := epsLoc_pos hε_pos hμ hM_pos
  have hw_full : w_k ∈ localEllipsoid L μ w_star eps_loc :=
    mem_localEllipsoid_iff.mpr ((mem_localEllipsoid_iff.mp hw).trans (by linarith))
  have hw_star := mem_localEllipsoid_center L μ w_star heps_pos.le
  have hReg' := hReg; rw [hasLocalSecondOrderReg_def] at hReg'
  rcases hReg' with ⟨_, _, hlipH0, hCF, hCL, _, _, hlipH⟩
  have hγ_pos : 0 < γ := lt_of_lt_of_le hμ hμγ
  set H_star := hessianMatrix L w_star; set M₀ := dampedHessian L μ w_star
  set P_star := dampedHessian L γ w_star; set P := dampedHessian L γ w_k; set E₂ := P - P_star
  have hH_psd : H_star.PosSemidef := by
    rw [show H_star = gaussNewtonMatrix F w_star from
      hessianMatrix_leastSquaresLoss_of_contDiffAt (hCF w_star hw_star) hy]
    exact gaussNewtonMatrix_posSemidef F w_star
  obtain ⟨hμ_le_M₀, hM₀_pd⟩ := dampedHessian_at_minimizer_posDef (hCF w_star hw_star) hy hμ
  obtain ⟨_, hPs_pd⟩ := dampedHessian_at_minimizer_posDef (hCF w_star hw_star) hy hγ_pos
  obtain ⟨hlow_P, hP_pd⟩ := dampedHessian_lower_bound_in_localEllipsoid hy hμ hμγ hε hReg hw_full
  have hPs_le_P : (3 / 4 : ℝ) • P_star ≤ P :=
    (smul_le_smul_of_posSemidef hPs_pd.posSemidef (by linarith [hε.2])).trans
      (dampedHessian_sandwich_at_star hy hμ hμγ hε_pos.le hReg hw_full).1
  have hM₀_le_Ps : M₀ ≤ P_star := Matrix.le_iff.mpr
    ((show P_star - M₀ = (γ - μ) • 1 by simp [P_star, M₀, dampedHessian_def, sub_smul]) ▸
      PosSemidef.one.smul (sub_nonneg.mpr hμγ))
  have hdist_M₀ : Real.sqrt μ * ‖d‖ ≤ weightedNorm M₀ d := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt μ * ‖d‖), mul_pow, Real.sq_sqrt hμ.le,
      weightedNorm_def]
    exact Real.sqrt_le_sqrt (by
      simpa [weightedNormSq_smul_matrix, weightedNormSq_one] using weightedNormSq_mono hμ_le_M₀ d)
  have hd_norm := norm_sub_le_of_mem_localEllipsoid_epsLoc
    (hCF w_star hw_star) hy hε_pos.le hμ hM_pos hw_full
  have hE₂_norm : ‖E₂‖ ≤ (ε / 4) * μ :=
    norm_dampedHessian_sub_at_star_le hy hε_pos.le hμ hReg hw_full
  let r : EuclideanSpace ℝ (Fin p) := ∇ L w_k - TauCeti.hessianOperator L w_star d
  have hgrad_star : ∇ L w_star = 0 := by
    rw [gradient_leastSquaresLoss ((hCF w_star hw_star).differentiableAt (by decide)) y,
      hy, sub_self, WithLp.ofLp_zero, Matrix.mulVec_zero, WithLp.toLp_zero]
  have hr_norm : ‖r‖ ≤ (ε * Real.sqrt μ / 8) * weightedNorm M₀ d := by
    have hconv := convex_localEllipsoid (r := eps_loc) (hCF w_star hw_star) hy hμ.le
    let seg : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ w_star + t • d
    have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ localEllipsoid L μ w_star eps_loc := fun t ht ↦
      (show seg t = (1 - t) • w_star + t • w_k by simp [seg, d, sub_smul, smul_sub]; abel) ▸
        hconv hw_star hw_full (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    let φ : ℝ → ℝ := fun t ↦ ⟪∇ L (seg t), r⟫ - t * ⟪TauCeti.hessianOperator L w_star d, r⟫ -
      (lipHess / 2) * ‖d‖ ^ 2 * ‖r‖ * t ^ 2
    let φ' : ℝ → ℝ := fun t ↦ ⟪TauCeti.hessianOperator L (seg t) d, r⟫ -
      ⟪TauCeti.hessianOperator L w_star d, r⟫ - lipHess * ‖d‖ ^ 2 * ‖r‖ * t
    have hφ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
      have hseg_d : HasDerivAt seg d t := by
        simpa [seg] using ((hasDerivAt_id t).smul_const d).const_add w_star
      have hg_d := (((hCL (seg t) (hseg_mem t ht)).hasDerivAt_gradient_comp hseg_d).inner ℝ
        (hasDerivAt_const t r)).congr_deriv (by rw [inner_zero_right, zero_add])
      exact (hg_d.sub (((hasDerivAt_id t).mul_const _).congr_deriv (one_mul _))).sub
        (((hasDerivAt_pow 2 t).const_mul ((lipHess / 2) * ‖d‖ ^ 2 * ‖r‖)).congr_deriv
          (by push_cast; ring))
    have hφ'_le : ∀ t ∈ Icc (0 : ℝ) 1, φ' t ≤ 0 := fun t ht ↦ by
      have hnorm_H : ‖TauCeti.hessianOperator L (seg t) - TauCeti.hessianOperator L w_star‖ ≤
          lipHess * (t * ‖d‖) := by
        rw [show TauCeti.hessianOperator L (seg t) - TauCeti.hessianOperator L w_star =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix L (seg t) - hessianMatrix L w_star) by
            rw [map_sub, toEuclideanCLM_hessianMatrix, toEuclideanCLM_hessianMatrix],
          Matrix.l2_opNorm_toEuclideanCLM]
        refine (hlipH (seg t) (hseg_mem t ht) w_star hw_star).trans_eq ?_
        rw [show seg t - w_star = t • d by simp [seg], norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht.1]
      have hcs : ⟪(TauCeti.hessianOperator L (seg t) - TauCeti.hessianOperator L w_star) d, r⟫ ≤
          lipHess * ‖d‖ ^ 2 * ‖r‖ * t :=
        (real_inner_le_norm _ _).trans (((mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.le_opNorm _ d) (norm_nonneg r)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm_H (norm_nonneg d))
            (norm_nonneg r))).trans_eq (by ring))
      rw [sub_apply, inner_sub_left] at hcs; dsimp only [φ']; linarith
    have hφ1 : φ 1 ≤ 0 :=
      (antitoneOn_Icc_of_hasDerivAt_nonpos hφ_d hφ'_le (left_mem_Icc.mpr zero_le_one)
        (right_mem_Icc.mpr zero_le_one) zero_le_one).trans_eq
        (by dsimp only [φ, seg]; rw [zero_smul, add_zero, hgrad_star, inner_zero_left]; ring)
    dsimp only [φ] at hφ1
    rw [show seg 1 = w_k by simp [seg, d], one_mul, ← inner_sub_left,
      show ∇ L w_k - TauCeti.hessianOperator L w_star d = r from rfl,
      real_inner_self_eq_norm_sq] at hφ1
    have hr_quad : ‖r‖ ≤ (lipHess / 2) * ‖d‖ ^ 2 := by
      rcases (norm_nonneg r).eq_or_lt with hr0 | hr_pos
      · rw [← hr0]; positivity
      · exact le_of_mul_le_mul_right (by linarith) hr_pos
    have hM_ge : lipHess ≤ M := by
      rw [show M = _ from regBoundM_def lipHess lipJac lipF]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
    have hd_div : ‖d‖ ≤ weightedNorm M₀ d / Real.sqrt μ := by rwa [le_div_iff₀ hsqrt_pos, mul_comm]
    calc ‖r‖ ≤ (lipHess / 2) * (‖d‖ * ‖d‖) := by rw [← sq]; exact hr_quad
      _ ≤ (M / 2) * ((ε * μ / (4 * M)) * (weightedNorm M₀ d / Real.sqrt μ)) :=
          mul_le_mul (by linarith) (mul_le_mul hd_norm hd_div (norm_nonneg d) (by positivity))
            (mul_nonneg (norm_nonneg d) (norm_nonneg d)) (by positivity)
      _ = (ε * Real.sqrt μ / 8) * weightedNorm M₀ d := by
          nth_rw 1 [← Real.mul_self_sqrt hμ.le]; field_simp [hM_pos.ne', hsqrt_pos.ne']; ring
  have hη_lt1 : ηDN ≤ 1 := hη.2.trans (inv_le_one_of_one_le₀ (by linarith [hε_pos]))
  obtain ⟨hv₀_le, hw_sh_le⟩ := spectral_resolvent_bounds hH_psd hμ hγ_pos hη.1 hη_lt1 d
  rw [← dampedHessian_def L μ w_star, ← dampedHessian_def L γ w_star] at hv₀_le hw_sh_le
  let v₀ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 ((1 - ηDN • (P_star⁻¹ * H_star)) *ᵥ d.ofLp)
  let w_sh : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 ((P_star⁻¹ * H_star) *ᵥ d.ofLp)
  have hPinv_bound : ∀ u : EuclideanSpace ℝ (Fin p),
      weightedNorm M₀ (WithLp.toLp 2 (P⁻¹ *ᵥ u.ofLp)) ≤ (4 / (3 * Real.sqrt γ)) * ‖u‖ := fun u ↦ by
    set v := WithLp.toLp 2 (P⁻¹ *ᵥ u.ofLp)
    have hPs_le : P_star ≤ (4 / 3 : ℝ) • P := by
      have h := smul_le_smul_left_of_le hPs_le_P (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rwa [smul_smul, show (4 / 3 : ℝ) * (3 / 4) = 1 by norm_num, one_smul] at h
    have h2 := (weightedNormSq_mono (hM₀_le_Ps.trans hPs_le) v).trans_eq
      ((weightedNormSq_smul_matrix (4 / 3) P v).trans
        (congrArg ((4 / 3 : ℝ) * ·) (weightedNormSq_toLp_inv_mulVec hP_pd u)))
    have hPinv_le : P⁻¹ ≤ ((3 / 4 : ℝ) * γ)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) :=
      (Matrix.PosDef.inv_le_inv
        (posDef_of_smul_one_le (isHermitian_smul_one ((3 / 4 : ℝ) * γ)) (by positivity) le_rfl)
        ((smul_le_smul_of_posSemidef PosSemidef.one (by nlinarith [hε.2])).trans hlow_P)).trans_eq
        (inv_smul_one (by positivity))
    have h3 := (weightedNormSq_mono hPinv_le u).trans_eq
      ((weightedNormSq_smul_matrix _ 1 u).trans (by rw [weightedNormSq_one]))
    rw [weightedNorm_def, ← Real.sqrt_sq (by positivity : 0 ≤ (4 / (3 * Real.sqrt γ)) * ‖u‖)]
    exact Real.sqrt_le_sqrt ((h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))).trans_eq
      (by rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hγ_pos.le]; field_simp [hγ_pos.ne']))
  let u₁ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (E₂ *ᵥ w_sh.ofLp)
  let v₁ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (P⁻¹ *ᵥ u₁.ofLp)
  let v₂ : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 (P⁻¹ *ᵥ r.ofLp)
  have hwn_nn : 0 ≤ weightedNorm M₀ d := weightedNorm_nonneg M₀ d
  have hu₁_norm : ‖u₁‖ ≤ ((ε / 4) * μ) * ((1 / (2 * Real.sqrt γ)) * weightedNorm M₀ d) :=
    (Matrix.l2_opNorm_mulVec E₂ w_sh).trans
      (mul_le_mul hE₂_norm hw_sh_le (norm_nonneg _) (by positivity))
  have hv₁_M₀ : weightedNorm M₀ v₁ ≤ (ε / 6) * weightedNorm M₀ d := by
    have hb := (hPinv_bound u₁).trans (mul_le_mul_of_nonneg_left hu₁_norm (by positivity))
    have hsc : (4 / (3 * Real.sqrt γ)) *
        (((ε / 4) * μ) * ((1 / (2 * Real.sqrt γ)) * weightedNorm M₀ d)) =
        (ε / 6) * (μ / γ) * weightedNorm M₀ d := by
      field_simp [(Real.sqrt_pos.mpr hγ_pos).ne', hγ_pos.ne']; ring_nf; rw [Real.sq_sqrt hγ_pos.le]
    exact hb.trans (hsc.le.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) ((div_le_one hγ_pos).mpr hμγ)) hwn_nn))
  have hv₂_M₀ : weightedNorm M₀ v₂ ≤ (ε / 6) * weightedNorm M₀ d := by
    have hb := (hPinv_bound r).trans (mul_le_mul_of_nonneg_left hr_norm (by positivity))
    have hsc : (4 / (3 * Real.sqrt γ)) * ((ε * Real.sqrt μ / 8) * weightedNorm M₀ d) =
        (ε / 6) * (Real.sqrt μ / Real.sqrt γ) * weightedNorm M₀ d := by
      field_simp [(Real.sqrt_pos.mpr hγ_pos).ne']; ring
    exact hb.trans (hsc.le.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      ((div_le_one (Real.sqrt_pos.mpr hγ_pos)).mpr (Real.sqrt_le_sqrt hμγ))) hwn_nn))
  have hdecomp : dampedNewtonStep L ηDN γ w_k - w_star = v₀ + ηDN • v₁ - ηDN • v₂ := by
    have hP_l := Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP_pd.det_pos.ne')
    have hP_r := Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP_pd.det_pos.ne')
    have hPs_r := Matrix.mul_nonsing_inv P_star (isUnit_iff_ne_zero.mpr hPs_pd.det_pos.ne')
    have hres : P⁻¹ = P_star⁻¹ - P⁻¹ * E₂ * P_star⁻¹ := by
      have hmul : P * (P_star⁻¹ - P⁻¹) = E₂ * P_star⁻¹ := by
        rw [Matrix.mul_sub, hP_r, show P = P_star + E₂ by simp [E₂], Matrix.add_mul, hPs_r,
          add_sub_cancel_left]
      have hdiff : P_star⁻¹ - P⁻¹ = P⁻¹ * E₂ * P_star⁻¹ := by
        calc P_star⁻¹ - P⁻¹ = (P⁻¹ * P) * (P_star⁻¹ - P⁻¹) := by rw [hP_l, Matrix.one_mul]
          _ = P⁻¹ * E₂ * P_star⁻¹ := by rw [Matrix.mul_assoc P⁻¹ P, hmul, Matrix.mul_assoc]
      exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hdiff).symm
    have hHd : (TauCeti.hessianOperator L w_star d).ofLp = H_star *ᵥ d.ofLp := by
      rw [← toEuclideanCLM_hessianMatrix, Matrix.ofLp_toEuclideanCLM]
    have hvec : P⁻¹ *ᵥ (∇ L w_k).ofLp =
        (P_star⁻¹ * H_star) *ᵥ d.ofLp - v₁.ofLp + v₂.ofLp := by
      have hu₁ : (P⁻¹ * E₂ * P_star⁻¹) *ᵥ (H_star *ᵥ d.ofLp) = v₁.ofLp := by
        dsimp only [v₁, u₁, w_sh]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [show (∇ L w_k).ofLp = H_star *ᵥ d.ofLp + r.ofLp by simp [r, hHd], Matrix.mulVec_add]
      congr 1; nth_rw 1 [hres]; rw [Matrix.sub_mulVec, hu₁, Matrix.mulVec_mulVec]
    ext i
    rw [dampedNewtonStep_def, sub_right_comm, show dampedHessian L γ w_k = P from rfl,
      show w_k - w_star = d from rfl]
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, hvec, v₀, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [mem_localEllipsoid_iff, show dampedHessian L μ w_star = M₀ from rfl, hdecomp]
  have htri1 := weightedNorm_sub_le hM₀_pd.posSemidef (v₀ + ηDN • v₁) (ηDN • v₂)
  have htri2 := weightedNorm_add_le hM₀_pd.posSemidef v₀ (ηDN • v₁)
  rw [weightedNorm_smul M₀ ηDN v₂, abs_of_pos hη.1] at htri1
  rw [weightedNorm_smul M₀ ηDN v₁, abs_of_pos hη.1] at htri2
  have hd_le : weightedNorm M₀ d ≤ eps_loc / 3 := mem_localEllipsoid_iff.mp hw
  nlinarith [hη.1, hη_lt1, hε_pos, hε.2, weightedNorm_nonneg M₀ v₁, weightedNorm_nonneg M₀ v₂,
    heps_pos]

/-- Specialization of `one_step_evolution_in_localEllipsoid` at `ηDN = (1 + ε)⁻¹`. -/
theorem one_step_evolution_inv_one_add (hy : F w_star = y) (hμ : 0 < μ) (hμγ : μ ≤ γ)
    (hε : ε ∈ Set.Ioo 0 1)
    (hReg : HasLocalSecondOrderReg F (leastSquaresLoss F y)
      (localEllipsoid (leastSquaresLoss F y) μ w_star (epsLoc ε μ (regBoundM lipHess lipJac lipF)))
      lipF lipJac lipHess)
    (hw : w_k ∈ localEllipsoid (leastSquaresLoss F y) μ w_star
      (epsLoc ε μ (regBoundM lipHess lipJac lipF) / 3)) :
    dampedNewtonStep (leastSquaresLoss F y) (1 + ε)⁻¹ γ w_k ∈
      localEllipsoid (leastSquaresLoss F y) μ w_star
        (epsLoc ε μ (regBoundM lipHess lipJac lipF)) :=
  one_step_evolution_in_localEllipsoid hy hμ hμγ hε
    ⟨inv_pos.mpr (by linarith [hε.1]), le_rfl⟩ hReg hw

end LocalEllipsoid

/-! ### 7. Source-Discrepancy Counterexamples -/

/-- Counterexample showing that assuming second-order Lipschitz regularity only on
`closedBall w₀ (2 * R)` (when `w₀ = w_star` has `R = 0`) does not imply the local damped-Hessian
lower bound on `localEllipsoid`. -/
theorem exists_counterexample_local_hess_ball_only :
    ∃ (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (w₀ w_star w : EuclideanSpace ℝ (Fin 1)),
      let L := leastSquaresLoss F 0; let R := gdRadius 1 1 (L w₀)
      w₀ = w_star ∧ F w_star = 0 ∧ w_star ∈ minimizerSet L ∧
        SatisfiesInterpolation L ∧ HasLossRegularity F L 1 1 ∧
        IsNTKPLStarOn F 1 (Metric.closedBall w₀ (2 * R)) ∧
        HasLocalSecondOrderReg F L (Metric.closedBall w₀ (2 * R)) 1 0 0 ∧
        w ∈ localEllipsoid L 1 w_star (epsLoc (1 / 2) 1 (regBoundM 0 0 1)) ∧
        ¬ (((1 - (1 / 2 : ℝ) / 4) * 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤
          dampedHessian L 1 w) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let scMap (k : ℝ) : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ ((1 / k) * Real.sin (k * π₀ x)) • e₀
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq]
  have hsc_fderiv : ∀ (k : ℝ) (_ : k ≠ 0) (x : EuclideanSpace ℝ (Fin 1)), HasFDerivAt (scMap k)
      (Real.cos (k * x.ofLp 0) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
    intro k hk x
    have h1d : HasDerivAt (fun t ↦ (1 / k) * Real.sin (k * t)) (Real.cos (k * π₀ x)) (π₀ x) :=
      ((((hasDerivAt_id (π₀ x)).const_mul k).sin).const_mul (1 / k)).congr_deriv
        (by simp only [id_eq]; field_simp [hk])
    refine ((h1d.comp_hasFDerivAt x π₀.hasFDerivAt).smul_const e₀).congr_fderiv ?_
    ext u i; fin_cases i; simp [π₀, e₀, mul_comm]
  have hsc_lip : ∀ (k : ℝ) (_ : 0 < k) (x y : EuclideanSpace ℝ (Fin 1)),
      ‖scMap k x - scMap k y‖ ≤ 1 * ‖x - y‖ := by
    intro k hk x y
    have hd : ∀ t ∈ (Set.univ : Set ℝ), HasDerivWithinAt (fun s ↦ (1 / k) * Real.sin (k * s))
        (Real.cos (k * t)) Set.univ t := fun t _ ↦
      ((((hasDerivAt_id t).const_mul k).sin).const_mul (1 / k)).congr_deriv
        (by simp only [id_eq]; field_simp [hk.ne']) |>.hasDerivWithinAt
    have h1d := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun t _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      (mem_univ (y.ofLp 0)) (mem_univ (x.ofLp 0))
    have hnorm1 : ∀ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = |u.ofLp 0| := fun u ↦ by
      nth_rw 1 [show u = u.ofLp 0 • e₀ by ext i; fin_cases i; simp [e₀]]
      rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
    rw [show scMap k x - scMap k y =
      ((1 / k) * Real.sin (k * x.ofLp 0) - (1 / k) * Real.sin (k * y.ofLp 0)) • e₀ from
        (sub_smul _ _ e₀).symm, norm_smul, Real.norm_eq_abs, he0_norm, mul_one, hnorm1 (x - y)]
    simpa [Real.norm_eq_abs] using h1d
  let F := scMap 50; let w_bad := (Real.pi / 100) • e₀
  refine ⟨F, 0, 0, w_bad, ?_⟩; dsimp only; set L := leastSquaresLoss F 0
  have hF0 : F 0 = 0 := by simp [F, scMap, π₀]
  have hL0 : L 0 = 0 := (leastSquaresLoss_eq_zero_iff F 0 0).mpr hF0
  have hball0 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (2 * gdRadius 1 1 (L 0)) = {0} :=
    by simp [gdRadius_def, hL0]
  have hCF : ContDiff ℝ 2 F :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul π₀.contDiff))).smul
      contDiff_const
  have hCL : ContDiff ℝ 2 L := by
    rw [show L = _ from funext (leastSquaresLoss_def F 0)]
    exact contDiff_const.mul ((contDiff_norm_sq ℝ).comp (hCF.sub contDiff_const))
  have hJF : ∀ x, jacobianMatrix F x =
      Real.cos (50 * x.ofLp 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun x ↦ by
    ext i j; fin_cases i; fin_cases j
    rw [jacobianMatrix_def, (hsc_fderiv 50 (by norm_num) x).fderiv]
    simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  have hgradL : ∇ L = scMap 100 := by
    ext x i; fin_cases i
    rw [ofLp_gradient_leastSquaresLoss (hsc_fderiv 50 (by norm_num) x).differentiableAt 0, hJF x]
    simp only [sub_zero, scMap, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    change Real.cos (50 * x.ofLp 0) * ((1 / 50 : ℝ) * Real.sin (50 * x.ofLp 0) * 1) =
      (1 / 100 : ℝ) * Real.sin (100 * x.ofLp 0) * 1
    rw [show (100 : ℝ) * x.ofLp 0 = 2 * (50 * x.ofLp 0) by ring, Real.sin_two_mul]; ring
  have hHL : ∀ x, hessianMatrix L x =
      Real.cos (100 * x.ofLp 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun x ↦ by
    ext i j; fin_cases i; fin_cases j
    rw [hessianMatrix_def, ← TauCeti.fderiv_gradient, hgradL,
      (hsc_fderiv 100 (by norm_num) x).fderiv]
    simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  refine ⟨rfl, hF0, mem_minimizerSet_iff.mpr fun x ↦ hL0.symm ▸ leastSquaresLoss_nonneg F 0 x,
    satisfiesInterpolation_iff.mpr fun x hx ↦
      le_antisymm (((mem_minimizerSet_iff.mp hx) 0).trans_eq hL0) (leastSquaresLoss_nonneg F 0 x),
    hasLossRegularity_def F L 1 1 ▸ ⟨zero_le_one, zero_lt_one, hsc_lip 50 (by norm_num),
      fun x ↦ hCL.contDiffAt.differentiableAt (by decide),
      fun x y ↦ hgradL ▸ hsc_lip 100 (by norm_num) x y⟩,
    isNTKPLStarOn_iff.mpr ⟨zero_lt_one, fun x hx ↦ by
      rw [hball0, Set.mem_singleton_iff] at hx; rw [hx, ntkMatrix_def, hJF 0]
      simp [PosSemidef.zero]⟩, ?_, ?_, ?_⟩
  · rw [hasLocalSecondOrderReg_def, hball0]
    refine ⟨zero_le_one, le_rfl, le_rfl, fun _ _ ↦ hCF.contDiffAt, fun _ _ ↦ hCL.contDiffAt,
      fun x _ ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [norm_jacobianMatrix_eq, (hsc_fderiv 50 (by norm_num) x).fderiv, norm_smul,
        Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)).trans
        (by simpa using Real.abs_cos_le_one (50 * x.ofLp 0))
    · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]; simp
    · rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]; simp
  · rw [mem_localEllipsoid_iff, sub_zero, weightedNorm_def, dampedHessian_def, hHL 0,
      show epsLoc (1 / 2) 1 (regBoundM 0 0 1) = 1 / 8 by
        rw [regBoundM_def, epsLoc_def, Real.one_rpow]; norm_num,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    apply Real.sqrt_le_sqrt
    rw [show weightedNormSq (Real.cos (100 * (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0) • 1 +
        (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) w_bad = 2 * (Real.pi / 100) ^ 2 by
      simp [weightedNormSq_def, w_bad, e₀, Matrix.mulVec, dotProduct]; ring]
    nlinarith [Real.pi_pos, Real.pi_le_four]
  · intro hle
    have hpsd := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (fun _ : Fin 1 ↦ (1 : ℝ))
    rw [dampedHessian_def, hHL w_bad, show Real.cos (100 * w_bad.ofLp 0) = -1 by
      rw [show 100 * w_bad.ofLp 0 = Real.pi by (simp [w_bad, e₀]; ring), Real.cos_pi]] at hpsd
    simp [Matrix.mulVec, dotProduct] at hpsd; linarith

/-- Counterexample (hard boundary-constrained linear PINN map) satisfying global `IsPLStarOn L 1`,
`SatisfiesInterpolation`, `HasLossRegularity`, and `HasLocalSecondOrderReg` while having rank-`1`
Jacobian in `ℝ²` (`1 ≠ 2`). -/
theorem exists_counterexample_plStar_not_full_row_rank :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (w_star : EuclideanSpace ℝ (Fin 2)),
      let L := leastSquaresLoss F 0
      F w_star = 0 ∧ w_star ∈ minimizerSet L ∧ SatisfiesInterpolation L ∧
        HasLossRegularity F L 1 1 ∧ HasLocalSecondOrderReg F L Set.univ 1 0 0 ∧
        IsPLStarOn L 1 Set.univ ∧
        ∀ w : EuclideanSpace ℝ (Fin 2),
          (jacobianMatrix F w).rank = 1 ∧ (jacobianMatrix F w).rank ≠ Fintype.card (Fin 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (0 : Fin 2)).smulRight e₀
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦ A w
  refine ⟨F, 0, ?_⟩; dsimp only; set L := leastSquaresLoss F 0
  have hAu_sq : ∀ u, ‖A u‖ ^ 2 = (u.ofLp 0) ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [A, e₀]
  have hAu_le : ∀ u, ‖A u‖ ≤ 1 * ‖u‖ := fun u ↦ by
    rw [one_mul, ← Real.sqrt_sq (norm_nonneg (A u)), ← Real.sqrt_sq (norm_nonneg u)]
    apply Real.sqrt_le_sqrt; rw [hAu_sq u, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg (u.ofLp 1)]
  have hAnorm : ‖A‖ = 1 := by
    apply le_antisymm (ContinuousLinearMap.opNorm_le_bound A zero_le_one hAu_le)
    have he0 : ‖e₀‖ = 1 := by
      rw [← Real.sqrt_one, ← Real.sqrt_sq (norm_nonneg e₀), EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two]; simp [e₀]
    have hle := ContinuousLinearMap.le_opNorm A e₀
    rwa [show A e₀ = e₀ by (ext i; fin_cases i <;> simp [A, e₀]), he0, mul_one] at hle
  have hJW : ∀ w, jacobianMatrix F w = Matrix.of ![![1, 0], ![0, 0]] := fun w ↦ by
    ext i j; rw [jacobianMatrix_def, show fderiv ℝ F w = A from A.hasFDerivAt.fderiv]
    fin_cases i <;> fin_cases j <;>
      simp [A, e₀, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
        EuclideanSpace.basisFun_repr]
  have hgradL : ∀ w, ∇ L w = A w := fun w ↦ by
    rw [gradient_leastSquaresLoss A.differentiableAt 0, hJW w]
    ext i; fin_cases i <;> simp [A, e₀, Matrix.mulVec, dotProduct]
  have hLw : ∀ w, L w = (1 / 2 : ℝ) * (w.ofLp 0) ^ 2 := fun w ↦ by
    rw [show L = leastSquaresLoss F 0 from rfl, leastSquaresLoss_def, sub_zero, hAu_sq w]
  have hL0 : L 0 = 0 := by simp [hLw 0]
  refine ⟨by simp [F], mem_minimizerSet_iff.mpr fun w ↦ hL0.symm ▸ leastSquaresLoss_nonneg F 0 w,
    satisfiesInterpolation_iff.mpr fun w hw ↦
      le_antisymm (((mem_minimizerSet_iff.mp hw) 0).trans_eq hL0) (leastSquaresLoss_nonneg F 0 w),
    hasLossRegularity_def F L 1 1 ▸ ⟨zero_le_one, zero_lt_one,
      fun x y ↦ by simpa [F, map_sub] using hAu_le (x - y),
      fun x ↦ differentiableAt_leastSquaresLoss A.differentiableAt 0,
      fun x y ↦ by rw [hgradL x, hgradL y, ← map_sub]; exact hAu_le (x - y)⟩,
    by simpa [F, L, add_zero, hAnorm] using hasLocalSecondOrderReg_affine A 0 0,
    isPLStarOn_iff.mpr ⟨zero_lt_one, fun w _ ↦ by rw [hgradL w, hAu_sq w, hLw w]; linarith⟩,
    fun w ↦ ?_⟩
  have hfac : jacobianMatrix F w =
      (Matrix.of ![![(1 : ℝ)], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) *
        (Matrix.of ![![(1 : ℝ), 0]] : Matrix (Fin 1) (Fin 2) ℝ) := by
    rw [hJW w]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hr_le : (jacobianMatrix F w).rank ≤ 1 := by
    rw [hfac]; exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)
  have hr_ge : 1 ≤ (jacobianMatrix F w).rank := by
    by_contra hlt; have hr0 : (jacobianMatrix F w).rank = 0 := by omega
    rw [Matrix.rank, Module.finrank_zero_iff] at hr0
    let v1 : LinearMap.range (jacobianMatrix F w).mulVecLin :=
      ⟨(jacobianMatrix F w).mulVecLin ![1, 0], ⟨![1, 0], rfl⟩⟩
    have hval := congrArg (fun x : Fin 2 → ℝ ↦ x 0)
      (congrArg Subtype.val (Subsingleton.elim v1 0))
    simp [v1, hJW w, Matrix.mulVec, dotProduct] at hval
  have hr1 := le_antisymm hr_le hr_ge; exact ⟨hr1, by simp [hr1]⟩

end Papers.arxiv_2402_01868
