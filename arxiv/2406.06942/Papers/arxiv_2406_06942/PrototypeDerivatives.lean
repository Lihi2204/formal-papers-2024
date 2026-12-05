module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Katherine Keegan,
   "Optimal Matrix-Mimetic Tensor Algebras via Variable Projection", arXiv:2406.06942v2,
   https://arxiv.org/abs/2406.06942v2, DOI: https://doi.org/10.1137/24m1702635. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06942.VarProPrototypes
public import Papers.arxiv_2406_06942.FundamentalDerivatives
public import Papers.arxiv_2406_06942.OperatorNormExamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Prototype Derivatives for `t`-Linear Regression and Truncated `t`-SVDM Optimization

Formalizes Section 3.4 (`\label{sec:starMDerivatives}`, including Section 3.4.1
`\label{sec:regressionDerivatives}` and Section 3.4.2 `\label{sec:tsvdmDerivatives}`), Appendix E.1
(`\label{app:tsvdmDerivation}`), and Appendix H.2 equation `(H.6)` (`\label{eq:gradBoundGoal}`) of
Elizabeth Newman and Katherine Keegan, *Optimal Matrix-Mimetic Tensor Algebras via Variable
Projection* (`arXiv:2406.06942`), under standard Lean axioms.

## Main declarations

* **`t`-Linear regression derivatives (Section 3.4.1 & Appendix H.2)**: `tLinRegObjOrth`,
  `starMPinvOrth`, `tLinRegSolOrth`, `tLinRegReducedObjOrth`, `tLinRegResidual`, `tLinRegInnerGrad`,
  `hasGradientAt_tLinRegObjOrth_right`, `tLinRegInnerGrad_tLinRegSol_eq_zero`,
  `tLinRegEuclideanGrad`, `tLinRegRiemannianGrad`, `starMGradM_tLinRegSol_eq_tLinRegEuclideanGrad`,
  `hasGradientAt_tLinRegObjOrth_comp_of_orth`, `hasGradientAt_tLinRegObjOrth_comp`,
  `hasGradientAt_tLinRegReducedObjOrth`, `orthogonalRiemannianGrad_eq_tLinRegRiemannianGrad`.
* **`t`-SVDM derivatives, Eckart–Young vanishing, counterexample, and repair (Section 3.4.2 &
  Appendix E.1)**: `lowRankInnerGrad`, `hasGradientAt_lowRankObj`, `tsvdTruncS`, `tsvdTruncV`,
  `tsvdFactorGradU`, `tsvdFactorGradS`, `tsvdFactorGradV`, `paperTSVDMFactorGradOp`,
  `paperTSVDMFactorGradOp_eq_mode3GradM_of_min_le`, `paperTSVDMFactorGradOp_eq_zero_of_slice_orth`,
  `paperTSVDMFactorGradOp_eq_zero_of_isTSVDM`, `repairedLowRankEuclideanGrad`,
  `repairedLowRankRiemannianGrad`, `hasGradientAt_repairedLowRank`,
  `hasFDerivAt_svd_reconstruct_inner_eq_zero`, `hasGradientAt_repairedLowRank_of_svd_branch`,
  `diagSwitchTensor`, `diagSwitchTSVDM`, `isTSVDM_diagSwitchTSVDM`,
  `lowRankReducedObj_diagSwitchTensor_rot2D`, `hasDerivAt_rot2D`,
  `hasDerivAt_lowRankReducedObj_diagSwitchTensor_pi_div_eight`,
  `diagSwitchTensor_pi_div_eight_counterexample_and_repair`.

## Source correspondence

* `Newman_OptimalTensorAlgebras_ArXiv.tex` (`arXiv:2406.06942`):
  Section 3.4.1 (`\label{sec:regressionDerivatives}`, `(3.11)` `\label{eq:tLinearRegressionGrad}`,
  `(3.12)` `\label{eq:optimalityCondition}`) and Section 3.4.2 (`\label{sec:tsvdmDerivatives}`,
  `(3.13)`–`(3.14)` `\label{eq:tsvdmFactorDerivatives}`).
* `sections/S_02_02_tsvdm_derivatives.tex`, Appendix E.1
  (`\label{app:tsvdmDerivation}`).
* `sections/S_07_02_bounded_gradient.tex`, Appendix H.2
  (`\label{sec:boundedGradient}`, `(H.6)` `\label{eq:gradBoundGoal}`).

## Formalization notes

* In Section 3.4.2 (`(3.13)`–`(3.14)`, `\label{eq:tsvdmFactorDerivatives}`) and Appendix E.1
  (`S_02_02_tsvdm_derivatives.tex`, Step (1), line 18), differentiating `X_low(M) = X̂_k(M) ×_3 Mᵀ`
  uses `\eqref{eq:mode3gradA}` alone, omitting outer `Mᵀ`-variation (`\eqref{eq:mode3gradM}`).
  At `R = X_low(M) - A`, all three upstream arguments in `(3.14)` vanish identically by slicewise
  SVD orthogonality (`paperTSVDMFactorGradOp_eq_zero_of_isTSVDM`). On `diagSwitchTensor` along
  `rot2D θ` at `θ = π / 8` (distinct positive slice singular values), the reduced objective
  `4 sin² θ` has derivative `2 √2 ≠ 0` whereas `(3.14)` gives `0`
  (`diagSwitchTensor_pi_div_eight_counterexample_and_repair`). Retaining the outer `×_3 Mᵀ`
  variation yields `repairedLowRankEuclideanGrad` (`hasGradientAt_repairedLowRank_of_svd_branch`).
-/

public section

namespace Papers.arxiv_2406_06942

open TubalTensor TubalTensor.TubalArray Matrix
open scoped Matrix InnerProductSpace BigOperators Matrix.Norms.Frobenius Topology

/-- Completeness of `TubalArray n₁ n₂ n₃ E` under the canonical Frobenius norm. -/
scoped instance instCompleteSpaceTubalArray {n₁ n₂ n₃ E : Type*} [Fintype n₁] [Fintype n₂]
    [Fintype n₃] [NormedAddCommGroup E] [CompleteSpace E] :
    @CompleteSpace (TubalArray n₁ n₂ n₃ E) PseudoMetricSpace.toUniformSpace :=
  inferInstanceAs (CompleteSpace (n₁ → n₂ → n₃ → E))

private lemma mem_orth_det {n₃ : Type*} [Fintype n₃] [DecidableEq n₃] {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) : IsUnit M.det :=
  Matrix.isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM)
private lemma mem_orth_inv_eq_transpose {n₃ : Type*} [Fintype n₃] [DecidableEq n₃]
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) : M⁻¹ = Mᵀ :=
  Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff n₃ ℝ).mp hM)
private lemma real_matrix_inner_eq_trace {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B
private lemma real_matrix_inner_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n m ℝ) : ⟪Aᵀ, B⟫_ℝ = ⟪A, Bᵀ⟫_ℝ := by
  rw [real_matrix_inner_eq_trace, real_matrix_inner_eq_trace, Matrix.transpose_transpose,
    ← Matrix.trace_transpose, Matrix.transpose_mul]; exact Matrix.trace_mul_comm Bᵀ Aᵀ
private lemma real_matrix_inner_mul_left {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix p n ℝ) (C : Matrix m n ℝ) : ⟪A * B, C⟫_ℝ = ⟪B, Aᵀ * C⟫_ℝ := by
  rw [real_matrix_inner_eq_trace, real_matrix_inner_eq_trace, Matrix.transpose_mul,
    Matrix.mul_assoc]
private lemma real_matrix_inner_mul_right {m p n : Type*} [Fintype m] [Fintype p] [Fintype n]
    (A : Matrix m p ℝ) (B : Matrix p n ℝ) (C : Matrix m n ℝ) : ⟪A * B, C⟫_ℝ = ⟪A, C * Bᵀ⟫_ℝ := by
  rw [real_matrix_inner_eq_trace, real_matrix_inner_eq_trace, Matrix.transpose_mul,
    Matrix.mul_assoc Bᵀ Aᵀ C, Matrix.trace_mul_comm Bᵀ (Aᵀ * C), Matrix.mul_assoc]

private lemma hasGradientAt_half_norm_sq {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g g' : E → F} {x grad : E} {C : ℝ}
    (hlo : (fun y ↦ g y - g x - g' (y - x)) =o[𝓝 x] (fun y ↦ y - x)) (hC : 0 ≤ C)
    (hbound : ∀ v : E, ‖g' v‖ ≤ C * ‖v‖) (hadj : ∀ v : E, ⟪g' v, g x⟫_ℝ = ⟪grad, v⟫_ℝ) :
    HasGradientAt (fun y ↦ (1 / 2 : ℝ) * ‖g y‖ ^ 2) grad x := by
  have h1 : (fun y ↦ ⟪g x, g y - g x - g' (y - x)⟫_ℝ) =o[𝓝 x] (fun y ↦ y - x) :=
    (Asymptotics.IsBigO.of_bound ‖g x‖ (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)).trans_isLittleO hlo
  have h2 : (fun y ↦ (1 / 2 : ℝ) * ‖g y - g x‖ ^ 2) =o[𝓝 x] (fun y ↦ y - x) := by
    refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
    set K : ℝ := (1 / 2) * (1 + C) ^ 2 + 1; have hK : 0 < K := by positivity
    filter_upwards [Asymptotics.isLittleO_iff.mp hlo zero_lt_one,
      Metric.ball_mem_nhds x (div_pos hε hK)] with y hy1 hyb
    have hdist : ‖y - x‖ < ε / K := by simpa [dist_eq_norm] using Metric.mem_ball.mp hyb
    have hgx : ‖g y - g x‖ ≤ (1 + C) * ‖y - x‖ := by
      simpa only [sub_add_cancel, add_mul, one_mul] using
        (norm_add_le (g y - g x - g' (y - x)) (g' (y - x))).trans (add_le_add hy1 (hbound (y - x)))
    rw [Real.norm_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) * ‖g y - g x‖ ^ 2 ≤ (1 / 2 : ℝ) * ((1 + C) * ‖y - x‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgx 2) (by positivity)
      _ = ((1 / 2) * (1 + C) ^ 2 * ‖y - x‖) * ‖y - x‖ := by ring
      _ ≤ (K * ‖y - x‖) * ‖y - x‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ε * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right ((lt_div_iff₀' hK).mp hdist).le (norm_nonneg _)
  refine hasGradientAt_iff_isLittleO.mpr ((h1.add h2).congr'
    (Filter.Eventually.of_forall fun y ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl))
  have hgy : ‖g y‖ ^ 2 = ‖g x‖ ^ 2 + 2 * ⟪g x, g y - g x⟫_ℝ + ‖g y - g x‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real (g x) (g y - g x)
  have hlin : ⟪g x, g y - g x - g' (y - x)⟫_ℝ = ⟪g x, g y - g x⟫_ℝ - ⟪grad, y - x⟫_ℝ := by
    rw [inner_sub_right, real_inner_comm (g' (y - x)) (g x), hadj (y - x)]
  dsimp only; rw [hgy, hlin]; ring

/-! ### 1. Derivatives for `t`-Linear Regression (Sec. 3.4.1, Eqs. `(3.11)`, `(3.12)`, `(H.6)`) -/

noncomputable section RegressionDerivatives
variable {n₁ p n₂ n₃ : Type*} [Fintype n₁] [Fintype p] [Fintype n₃]

/-- Ambient `Mᵀ`-pullback pseudoinverse `(ofFrontalSlices fun l ↦ (Â_l).pinv) ×_3 Mᵀ`. -/
def starMPinvOrth (A : TubalArray n₁ p n₃ ℝ) (M : Matrix n₃ n₃ ℝ) : TubalArray p n₁ n₃ ℝ :=
  (ofFrontalSlices fun l ↦ ((A.mode3Prod M).frontalSlice l).pinv).mode3Prod Mᵀ
theorem starMPinvOrth_def (A : TubalArray n₁ p n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    starMPinvOrth A M =
      (ofFrontalSlices fun l ↦ ((A.mode3Prod M).frontalSlice l).pinv).mode3Prod Mᵀ := by rfl

/-- Ambient `Mᵀ`-pullback least-squares solution `(starMPinvOrth A M).starMOrth B M`. -/
def tLinRegSolOrth (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    TubalArray p n₂ n₃ ℝ := (starMPinvOrth A M).starMOrth B M
theorem tLinRegSolOrth_def (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : tLinRegSolOrth A B M = (starMPinvOrth A M).starMOrth B M := by rfl

/-- Inner Euclidean gradient `∇_X Φ_reg(M, X) = starMGradB A M (A.starMOrth X M - B)`. -/
def tLinRegInnerGrad (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (X : TubalArray p n₂ n₃ ℝ) : TubalArray p n₂ n₃ ℝ := starMGradB A M (A.starMOrth X M - B)
theorem tLinRegInnerGrad_def (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) (X : TubalArray p n₂ n₃ ℝ) :
    tLinRegInnerGrad A B M X = starMGradB A M (A.starMOrth X M - B) := by rfl

section WithFintypeN2
variable [Fintype n₂]

/-- Ambient `⋆_M` regression objective `(1 / 2) ‖A.starMOrth X M - B‖_F^2`. -/
def tLinRegObjOrth (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) (X : TubalArray p n₂ n₃ ℝ) : ℝ := (1 / 2 : ℝ) * ‖A.starMOrth X M - B‖ ^ 2
theorem tLinRegObjOrth_def (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) (X : TubalArray p n₂ n₃ ℝ) :
    tLinRegObjOrth A B M X = (1 / 2 : ℝ) * ‖A.starMOrth X M - B‖ ^ 2 := by rfl

/-- Ambient reduced `t`-linear regression objective `tLinRegObjOrth A B M (tLinRegSolOrth A B M)`.
-/
def tLinRegReducedObjOrth (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : ℝ := tLinRegObjOrth A B M (tLinRegSolOrth A B M)
theorem tLinRegReducedObjOrth_def (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) :
    tLinRegReducedObjOrth A B M = tLinRegObjOrth A B M (tLinRegSolOrth A B M) := by rfl

/-- Exact inner Euclidean gradient of `X ↦ tLinRegObjOrth A B M X` for every `(A, B, M, X)`. -/
theorem hasGradientAt_tLinRegObjOrth_right (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) (X : TubalArray p n₂ n₃ ℝ) :
    HasGradientAt (tLinRegObjOrth A B M) (tLinRegInnerGrad A B M X) X := by
  have hg := (hasFDerivAt_starMOrth_right A X M).sub_const B
  have hlo : (fun X' ↦ (A.starMOrth X' M - B) - (A.starMOrth X M - B) - A.starMOrth (X' - X) M)
      =o[𝓝 X] (fun X' ↦ X' - X) := hasFDerivAt_iff_isLittleO.mp hg
  have hbd (v : TubalArray p n₂ n₃ ℝ) : ‖A.starMOrth v M‖ ≤ (‖M‖ ^ 3 * ‖A‖) * ‖v‖ := by
    rw [TubalArray.starMOrth_def]
    calc ‖((A.mode3Prod M).facewiseProd (v.mode3Prod M)).mode3Prod Mᵀ‖
        ≤ ‖Mᵀ‖ * ‖(A.mode3Prod M).facewiseProd (v.mode3Prod M)‖ := TubalArray.norm_mode3Prod_le _ _
      _ ≤ ‖M‖ * ((‖M‖ * ‖A‖) * (‖M‖ * ‖v‖)) := by
          rw [Matrix.frobenius_norm_transpose]
          exact mul_le_mul_of_nonneg_left ((TubalArray.norm_facewiseProd_le _ _).trans
            (mul_le_mul (TubalArray.norm_mode3Prod_le A M) (TubalArray.norm_mode3Prod_le v M)
              (norm_nonneg _) (by positivity))) (norm_nonneg M)
      _ = (‖M‖ ^ 3 * ‖A‖) * ‖v‖ := by ring
  refine hasGradientAt_half_norm_sq (g' := fun v ↦ A.starMOrth v M) hlo (by positivity) hbd
    fun δX ↦ ?_
  rw [inner_starMOrth_eq_starMGradB, real_inner_comm, tLinRegInnerGrad_def]
end WithFintypeN2

section WithDecidableEqN3
variable [DecidableEq n₃]

/-- On `Matrix.orthogonalGroup n₃ ℝ`, `starMPinvOrth A M` coincides with `A.starMPinv M`. -/
theorem starMPinvOrth_eq_starMPinv (A : TubalArray n₁ p n₃ ℝ) {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) : starMPinvOrth A M = A.starMPinv M := by
  rw [starMPinvOrth_def, TubalArray.starMPinv_def, mem_orth_inv_eq_transpose hM]

/-- On `Matrix.orthogonalGroup n₃ ℝ`, `tLinRegSolOrth` coincides with `tLinRegSol`. -/
theorem tLinRegSolOrth_eq_tLinRegSol (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    tLinRegSolOrth A B M = tLinRegSol A B M := by
  rw [tLinRegSolOrth_def, tLinRegSol_def, starMPinvOrth_eq_starMPinv A hM,
    TubalArray.starM_eq_starMOrth _ B hM]

/-- Optimal `t`-linear regression residual `R(M) = A ⋆_M X_reg(M) - B`. -/
def tLinRegResidual (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ) (M : Matrix n₃ n₃ ℝ) :
    TubalArray n₁ n₂ n₃ ℝ := A.starM (tLinRegSol A B M) M - B
theorem tLinRegResidual_def (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : tLinRegResidual A B M = A.starM (tLinRegSol A B M) M - B := by rfl

/-- On `Matrix.orthogonalGroup n₃ ℝ`, `tLinRegInnerGrad A B M X = Aᵀ ⋆_M (A ⋆_M X - B)`. -/
theorem tLinRegInnerGrad_eq_starM (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (X : TubalArray p n₂ n₃ ℝ) :
    tLinRegInnerGrad A B M X = A.transpose.starM (A.starM X M - B) M := by
  rw [tLinRegInnerGrad_def, starMGradB_eq_starM A hM, TubalArray.starM_eq_starMOrth A X hM]

/-- **First-order inner optimality**: at `tLinRegSol`, `tLinRegInnerGrad` vanishes identically on
`Matrix.orthogonalGroup n₃ ℝ`. -/
theorem tLinRegInnerGrad_tLinRegSol_eq_zero (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    tLinRegInnerGrad A B M (tLinRegSol A B M) = 0 := by
  rw [tLinRegInnerGrad_eq_starM A B hM, tLinRegSol_residual_orth A B (mem_orth_det hM)]

section FullRegression
variable [Fintype n₂]

/-- On `Matrix.orthogonalGroup n₃ ℝ`, `tLinRegObjOrth` coincides with `tLinRegObj`. -/
theorem tLinRegObjOrth_eq_tLinRegObj (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (X : TubalArray p n₂ n₃ ℝ) :
    tLinRegObjOrth A B M X = tLinRegObj A B M X := by
  rw [tLinRegObjOrth_def, tLinRegObj_def, TubalArray.starM_eq_starMOrth A X hM]

/-- On `Matrix.orthogonalGroup n₃ ℝ`, `tLinRegReducedObjOrth` coincides with `tLinRegReducedObj`. -/
theorem tLinRegReducedObjOrth_eq_tLinRegReducedObj (A : TubalArray n₁ p n₃ ℝ)
    (B : TubalArray n₁ n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    tLinRegReducedObjOrth A B M = tLinRegReducedObj A B M := by
  rw [tLinRegReducedObjOrth_def, tLinRegSolOrth_eq_tLinRegSol A B hM,
    tLinRegObjOrth_eq_tLinRegObj A B hM, tLinRegReducedObj_def]

/-- Reduced Euclidean gradient `∇ Φ̄_reg(M)` of `t`-linear regression. -/
def tLinRegEuclideanGrad (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : Matrix n₃ n₃ ℝ :=
  M * ((A.starM (tLinRegSol A B M) M).mode3Unfold * ((tLinRegResidual A B M).mode3Unfold)ᵀ +
    ((tLinRegResidual A B M).starM (tLinRegSol A B M).transpose M).mode3Unfold * (A.mode3Unfold)ᵀ)
theorem tLinRegEuclideanGrad_def (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) :
    tLinRegEuclideanGrad A B M =
      M * ((A.starM (tLinRegSol A B M) M).mode3Unfold * ((tLinRegResidual A B M).mode3Unfold)ᵀ +
        ((tLinRegResidual A B M).starM (tLinRegSol A B M).transpose M).mode3Unfold *
          (A.mode3Unfold)ᵀ) := by rfl

/-- Reduced Riemannian gradient `grad Φ̄_reg(M)` on `Matrix.orthogonalGroup n₃ ℝ`. -/
def tLinRegRiemannianGrad (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) : Matrix n₃ n₃ ℝ :=
  Matrix.orthogonalRiemannianGrad M (tLinRegEuclideanGrad A B M)
theorem tLinRegRiemannianGrad_def (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) :
    tLinRegRiemannianGrad A B M =
      Matrix.orthogonalRiemannianGrad M (tLinRegEuclideanGrad A B M) := by rfl

/-- On `Matrix.orthogonalGroup n₃ ℝ`, `starMGradM A (tLinRegSol A B M) M (tLinRegResidual A B M)`
simplifies to `tLinRegEuclideanGrad A B M` since `starMGradB A M R = Aᵀ ⋆_M R = 0`. -/
theorem starMGradM_tLinRegSol_eq_tLinRegEuclideanGrad (A : TubalArray n₁ p n₃ ℝ)
    (B : TubalArray n₁ n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) :
    starMGradM A (tLinRegSol A B M) M (tLinRegResidual A B M) = tLinRegEuclideanGrad A B M := by
  have horth : starMGradB A M (tLinRegResidual A B M) = 0 := by
    rw [starMGradB_eq_starM A hM, tLinRegResidual_def]
    exact tLinRegSol_residual_orth A B (mem_orth_det hM)
  have hzero : (0 : TubalArray p n₂ n₃ ℝ).mode3Unfold = 0 := by ext; rfl
  rw [starMGradM_def, horth, hzero, Matrix.zero_mul, add_zero,
    starMGradA_eq_starM (tLinRegSol A B M) hM, tLinRegEuclideanGrad_def]

/-- **General Variable Projection Envelope Theorem**: under residual orthogonality
`Aᵀ ⋆_M (A ⋆_M X_fn M - B) = 0`, differentiation through `X_fn` cancels at `M ∈ O_{n₃}`. -/
theorem hasGradientAt_tLinRegObjOrth_comp_of_orth (A : TubalArray n₁ p n₃ ℝ)
    (B : TubalArray n₁ n₂ n₃ ℝ) {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    {X_fn : Matrix n₃ n₃ ℝ → TubalArray p n₂ n₃ ℝ}
    {X' : Matrix n₃ n₃ ℝ →L[ℝ] TubalArray p n₂ n₃ ℝ} (hX' : HasFDerivAt X_fn X' M)
    (horth : A.transpose.starM (A.starM (X_fn M) M - B) M = 0) :
    let R := A.starM (X_fn M) M - B
    HasGradientAt (fun M' ↦ tLinRegObjOrth A B M' (X_fn M'))
      (M * ((A.starM (X_fn M) M).mode3Unfold * (R.mode3Unfold)ᵀ +
        (R.starM (X_fn M).transpose M).mode3Unfold * (A.mode3Unfold)ᵀ)) M := by
  intro R
  have hg := (hasFDerivAt_starMOrth_comp (hasFDerivAt_const A M) hX' (hasFDerivAt_id M)).sub_const B
  refine hasGradientAt_half_norm_sq (hasFDerivAt_iff_isLittleO.mp hg) (norm_nonneg _)
    (ContinuousLinearMap.le_opNorm _) fun δM ↦ ?_
  have hR_eq : A.starMOrth (X_fn M) M - B = R := by
    rw [← TubalArray.starM_eq_starMOrth A (X_fn M) hM]
  have hGB : starMGradB A M R = 0 := by rw [starMGradB_eq_starM A hM]; exact horth
  have hzero : (0 : TubalArray p n₂ n₃ ℝ).mode3Unfold = 0 := by ext; rfl
  change ⟪(0 : TubalArray n₁ p n₃ ℝ).starMOrth (X_fn M) M + A.starMOrth (X' δM) M +
      starMOrthFDerivM A (X_fn M) M δM, A.starMOrth (X_fn M) M - B⟫_ℝ = _
  rw [TubalArray.zero_starMOrth, zero_add, hR_eq, inner_add_left, inner_starMOrth_eq_starMGradB,
    hGB, inner_zero_right, zero_add, inner_starMOrthFDerivM_eq_starMGradM A (X_fn M) hM δM R,
    starMGradM_def, hGB, hzero, Matrix.zero_mul, add_zero,
    starMGradA_eq_starM (X_fn M) hM R, real_inner_comm]

/-- **Variable Projection Envelope Theorem for `t`-linear regression**. -/
theorem hasGradientAt_tLinRegObjOrth_comp (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    {X_fn : Matrix n₃ n₃ ℝ → TubalArray p n₂ n₃ ℝ}
    {X' : Matrix n₃ n₃ ℝ →L[ℝ] TubalArray p n₂ n₃ ℝ} (hX' : HasFDerivAt X_fn X' M)
    (hX : X_fn M = tLinRegSol A B M) :
    HasGradientAt (fun M' ↦ tLinRegObjOrth A B M' (X_fn M')) (tLinRegEuclideanGrad A B M) M := by
  have horth : A.transpose.starM (A.starM (X_fn M) M - B) M = 0 := by
    rw [hX]; exact tLinRegSol_residual_orth A B (mem_orth_det hM)
  simpa only [hX, ← tLinRegResidual_def, ← tLinRegEuclideanGrad_def] using
    hasGradientAt_tLinRegObjOrth_comp_of_orth A B hM hX' horth

/-- Euclidean gradient of `tLinRegReducedObjOrth` when `tLinRegSolOrth` is differentiable at `M`. -/
theorem hasGradientAt_tLinRegReducedObjOrth (A : TubalArray n₁ p n₃ ℝ) (B : TubalArray n₁ n₂ n₃ ℝ)
    {M : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    (hdiff : DifferentiableAt ℝ (tLinRegSolOrth A B) M) :
    HasGradientAt (tLinRegReducedObjOrth A B) (tLinRegEuclideanGrad A B M) M :=
  hasGradientAt_tLinRegObjOrth_comp A B hM hdiff.hasFDerivAt (tLinRegSolOrth_eq_tLinRegSol A B hM)

/-- **Riemannian gradient invariance for `t`-linear regression** across ambient extensions on
`Matrix.orthogonalGroup n₃ ℝ`. -/
theorem orthogonalRiemannianGrad_eq_tLinRegRiemannianGrad (A : TubalArray n₁ p n₃ ℝ)
    (B : TubalArray n₁ n₂ n₃ ℝ) {M G : Matrix n₃ n₃ ℝ} (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ)
    {f : Matrix n₃ n₃ ℝ → ℝ} (hf_eq : ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ,
      f Q = tLinRegReducedObj A B Q) (hf_grad : HasGradientAt f G M)
    {X_fn : Matrix n₃ n₃ ℝ → TubalArray p n₂ n₃ ℝ} (hX_diff : DifferentiableAt ℝ X_fn M)
    (hX_eq : ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, X_fn Q = tLinRegSol A B Q) :
    Matrix.orthogonalRiemannianGrad M G = tLinRegRiemannianGrad A B M := by
  have hcomp := hasGradientAt_tLinRegObjOrth_comp A B hM hX_diff.hasFDerivAt (hX_eq M hM)
  have hagree : ∀ Q ∈ Matrix.orthogonalGroup n₃ ℝ, f Q = tLinRegObjOrth A B Q (X_fn Q) :=
    fun Q hQ ↦ by
      rw [hf_eq Q hQ, hX_eq Q hQ, tLinRegObjOrth_eq_tLinRegObj A B hQ, tLinRegReducedObj_def]
  rw [tLinRegRiemannianGrad_def]
  exact orthogonalRiemannianGrad_eq_of_hasGradientAt hM hagree hf_grad hcomp
end FullRegression
end WithDecidableEqN3
end RegressionDerivatives

/-! ### 2. `t`-SVDM Derivatives, Eckart–Young Vanishing, Counterexample, and Repaired `∇Φ̄_low` -/

noncomputable section TSVDMAndLowRankDerivatives

/-- Inner Euclidean gradient `∇_X Φ_low(M, X) = X - A` of `lowRankObj A`. -/
def lowRankInnerGrad {n₁ n₂ : ℕ} {n₃ : Type*} (A X : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) :
    TubalArray (Fin n₁) (Fin n₂) n₃ ℝ := X - A
theorem lowRankInnerGrad_def {n₁ n₂ : ℕ} {n₃ : Type*} (A X : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) :
    lowRankInnerGrad A X = X - A := by rfl

/-- Leading `min k (min n₁ n₂) × min k (min n₁ n₂)` singular core `S_{1:k, 1:k, :}` of `D`. -/
def tsvdTruncS {n₁ n₂ : ℕ} {n₃ : Type*} (D : TubalFullSVD n₁ n₂ n₃) (k : ℕ) :
    TubalArray (Fin (min k (min n₁ n₂))) (Fin (min k (min n₁ n₂))) n₃ ℝ :=
  D.S.subtensor (Fin.castLE ((min_le_right k (min n₁ n₂)).trans (min_le_left n₁ n₂)))
    (Fin.castLE ((min_le_right k (min n₁ n₂)).trans (min_le_right n₁ n₂)))
theorem tsvdTruncS_def {n₁ n₂ : ℕ} {n₃ : Type*} (D : TubalFullSVD n₁ n₂ n₃) (k : ℕ) :
    tsvdTruncS D k = D.S.subtensor
      (Fin.castLE ((min_le_right k (min n₁ n₂)).trans (min_le_left n₁ n₂)))
      (Fin.castLE ((min_le_right k (min n₁ n₂)).trans (min_le_right n₁ n₂))) := by rfl

/-- Leading `min k (min n₁ n₂)` right singular lateral slices `V_{:, 1:k, :}` of `D`. -/
def tsvdTruncV {n₁ n₂ : ℕ} {n₃ : Type*} (D : TubalFullSVD n₁ n₂ n₃) (k : ℕ) :
    TubalArray (Fin n₂) (Fin (min k (min n₁ n₂))) n₃ ℝ :=
  D.V.subtensor id (Fin.castLE ((min_le_right k (min n₁ n₂)).trans (min_le_right n₁ n₂)))
theorem tsvdTruncV_def {n₁ n₂ : ℕ} {n₃ : Type*} (D : TubalFullSVD n₁ n₂ n₃) (k : ℕ) :
    tsvdTruncV D k =
      D.V.subtensor id (Fin.castLE ((min_le_right k (min n₁ n₂)).trans (min_le_right n₁ n₂))) := by
  rfl

section TSVDMFactorOps
variable {n₁ n₂ : ℕ} {n₃ : Type*} [Fintype n₃]

/-- Exact Euclidean gradient `HasGradientAt (lowRankObj A) (lowRankInnerGrad A X) X`. -/
theorem hasGradientAt_lowRankObj (A X : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) :
    HasGradientAt (lowRankObj A) (lowRankInnerGrad A X) X := by
  have heq : lowRankObj A = fun X' ↦ (1 / 2 : ℝ) * ‖X' - A‖ ^ 2 :=
    funext fun X' ↦ by rw [lowRankObj_def, norm_sub_rev]
  rw [heq]; have hg := (hasFDerivAt_id (𝕜 := ℝ) X).sub_const A
  have hlo : (fun X' ↦ (X' - A) - (X - A) - (X' - X)) =o[𝓝 X] (fun X' ↦ X' - X) :=
    hasFDerivAt_iff_isLittleO.mp hg
  exact hasGradientAt_half_norm_sq (g' := id) hlo zero_le_one (fun v ↦ (one_mul ‖v‖).symm.le)
    fun δX ↦ by rw [id_eq, real_inner_comm, lowRankInnerGrad_def]

/-- Reverse-mode left-singular-factor operator `∇ U_{:,1:k,:}(M)[δU]`. -/
def tsvdFactorGradU (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (D : TubalFullSVD n₁ n₂ n₃)
    (M : Matrix n₃ n₃ ℝ) (k : ℕ) (δU : TubalArray (Fin n₁) (Fin (min k (min n₁ n₂))) n₃ ℝ) :
    Matrix n₃ n₃ ℝ :=
  mode3GradM A (ofFrontalSlices fun l ↦
    svdFactorGradU (((podBasis D k).mode3Prod M).frontalSlice l)
      (fun b ↦ (M *ᵥ D.diagTube (Fin.castLE (min_le_right k (min n₁ n₂)) b)) l)
      (((tsvdTruncV D k).mode3Prod M).frontalSlice l) ((δU.mode3Prod M).frontalSlice l))
theorem tsvdFactorGradU_def (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (D : TubalFullSVD n₁ n₂ n₃)
    (M : Matrix n₃ n₃ ℝ) (k : ℕ) (δU : TubalArray (Fin n₁) (Fin (min k (min n₁ n₂))) n₃ ℝ) :
    tsvdFactorGradU A D M k δU = mode3GradM A (ofFrontalSlices fun l ↦
      svdFactorGradU (((podBasis D k).mode3Prod M).frontalSlice l)
        (fun b ↦ (M *ᵥ D.diagTube (Fin.castLE (min_le_right k (min n₁ n₂)) b)) l)
        (((tsvdTruncV D k).mode3Prod M).frontalSlice l) ((δU.mode3Prod M).frontalSlice l)) := by rfl

/-- Reverse-mode singular-core operator `∇ S_{1:k,1:k,:}(M)[δS]`. -/
def tsvdFactorGradS (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (D : TubalFullSVD n₁ n₂ n₃)
    (M : Matrix n₃ n₃ ℝ) (k : ℕ)
    (δS : TubalArray (Fin (min k (min n₁ n₂))) (Fin (min k (min n₁ n₂))) n₃ ℝ) : Matrix n₃ n₃ ℝ :=
  mode3GradM A (ofFrontalSlices fun l ↦
    svdFactorGradSigma (((podBasis D k).mode3Prod M).frontalSlice l)
      (((tsvdTruncV D k).mode3Prod M).frontalSlice l) ((δS.mode3Prod M).frontalSlice l))
theorem tsvdFactorGradS_def (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (D : TubalFullSVD n₁ n₂ n₃)
    (M : Matrix n₃ n₃ ℝ) (k : ℕ)
    (δS : TubalArray (Fin (min k (min n₁ n₂))) (Fin (min k (min n₁ n₂))) n₃ ℝ) :
    tsvdFactorGradS A D M k δS = mode3GradM A (ofFrontalSlices fun l ↦
      svdFactorGradSigma (((podBasis D k).mode3Prod M).frontalSlice l)
        (((tsvdTruncV D k).mode3Prod M).frontalSlice l) ((δS.mode3Prod M).frontalSlice l)) := by rfl

/-- Reverse-mode right-singular-factor operator `∇ V_{:,1:k,:}(M)[δV]`. -/
def tsvdFactorGradV (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (D : TubalFullSVD n₁ n₂ n₃)
    (M : Matrix n₃ n₃ ℝ) (k : ℕ) (δV : TubalArray (Fin n₂) (Fin (min k (min n₁ n₂))) n₃ ℝ) :
    Matrix n₃ n₃ ℝ :=
  mode3GradM A (ofFrontalSlices fun l ↦
    svdFactorGradV (((podBasis D k).mode3Prod M).frontalSlice l)
      (fun b ↦ (M *ᵥ D.diagTube (Fin.castLE (min_le_right k (min n₁ n₂)) b)) l)
      (((tsvdTruncV D k).mode3Prod M).frontalSlice l) ((δV.mode3Prod M).frontalSlice l))
theorem tsvdFactorGradV_def (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (D : TubalFullSVD n₁ n₂ n₃)
    (M : Matrix n₃ n₃ ℝ) (k : ℕ) (δV : TubalArray (Fin n₂) (Fin (min k (min n₁ n₂))) n₃ ℝ) :
    tsvdFactorGradV A D M k δV = mode3GradM A (ofFrontalSlices fun l ↦
      svdFactorGradV (((podBasis D k).mode3Prod M).frontalSlice l)
        (fun b ↦ (M *ᵥ D.diagTube (Fin.castLE (min_le_right k (min n₁ n₂)) b)) l)
        (((tsvdTruncV D k).mode3Prod M).frontalSlice l) ((δV.mode3Prod M).frontalSlice l)) := by rfl

private lemma frontalSlice_tsvdTruncS_eq_diagonal {D : TubalFullSVD n₁ n₂ n₃}
    (hS : D.S.IsRectFDiagonal) (M : Matrix n₃ n₃ ℝ) (k : ℕ) (l : n₃) :
    (((tsvdTruncS D k).mode3Prod M).frontalSlice l) = Matrix.diagonal fun b ↦
      (M *ᵥ D.diagTube (Fin.castLE (min_le_right k (min n₁ n₂)) b)) l := by
  ext a b
  rw [tsvdTruncS_def, subtensor_mode3Prod, frontalSlice_subtensor, Matrix.submatrix_apply,
    ← D.sliceSVD_sigmaMatrix_eq hS M l, Matrix.FullSVD.sigmaMatrix_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp [TubalFullSVD.sliceSVD_s]; rfl
  · have hne : ¬ a.1 = b.1 := fun heq ↦ hab (Fin.ext heq)
    simp only [Fin.val_castLE, hne, ↓reduceDIte, hab, ↓reduceIte]

section WithDecidableEqN3
variable [DecidableEq n₃]

private lemma subtensor_frontalSlice_orth {m r : ℕ} {Q : TubalArray (Fin m) (Fin m) n₃ ℝ}
    {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) (hQ : Q.IsStarMOrthogonal M) (hr : r ≤ m) (l : n₃) :
    (((Q.subtensor id (Fin.castLE hr)).mode3Prod M).frontalSlice l)ᵀ *
      ((Q.subtensor id (Fin.castLE hr)).mode3Prod M).frontalSlice l = 1 := by
  have hQtQ := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp
    ((isStarMOrthogonal_iff_frontalSlice_mem_orthogonalGroup hM).mp hQ l)
  ext a b; simpa only [subtensor_mode3Prod, frontalSlice_subtensor, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, Fin.ext_iff,
    Fin.val_castLE] using congr_fun (congr_fun hQtQ (Fin.castLE hr a)) (Fin.castLE hr b)

/-- Three-term `t`-SVDM factor-derivative operator omitting the outer `×_3 Mᵀ` variation. -/
def paperTSVDMFactorGradOp (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (D : TubalFullSVD n₁ n₂ n₃)
    (M : Matrix n₃ n₃ ℝ) (k : ℕ) (R : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) : Matrix n₃ n₃ ℝ :=
  tsvdFactorGradU A D M k
      (R.starM ((tsvdTruncS D k).starM (tsvdTruncV D k).transpose M).transpose M) +
    tsvdFactorGradS A D M k (((podBasis D k).transpose.starM R M).starM (tsvdTruncV D k) M) +
    tsvdFactorGradV A D M k
      (((podBasis D k).starM (tsvdTruncS D k) M).transpose.starM R M).transpose
theorem paperTSVDMFactorGradOp_def (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ)
    (D : TubalFullSVD n₁ n₂ n₃) (M : Matrix n₃ n₃ ℝ) (k : ℕ)
    (R : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) :
    paperTSVDMFactorGradOp A D M k R =
      tsvdFactorGradU A D M k
          (R.starM ((tsvdTruncS D k).starM (tsvdTruncV D k).transpose M).transpose M) +
        tsvdFactorGradS A D M k (((podBasis D k).transpose.starM R M).starM (tsvdTruncV D k) M) +
        tsvdFactorGradV A D M k
          (((podBasis D k).starM (tsvdTruncS D k) M).transpose.starM R M).transpose := by rfl

/-- On an un-truncated economic SVD (`min n₁ n₂ ≤ k`) with positive distinct slice singular values,
`paperTSVDMFactorGradOp A D M k R` reconstructs `mode3GradM A (R.mode3Prod M)` for all `R`. -/
theorem paperTSVDMFactorGradOp_eq_mode3GradM_of_min_le {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (hD : D.IsTSVDM A M) {k : ℕ} (hk : min n₁ n₂ ≤ k)
    (hpos : ∀ (l : n₃) (r : Fin (min n₁ n₂)), 0 < (M *ᵥ D.diagTube r) l)
    (hdist : ∀ l : n₃, Pairwise fun r₁ r₂ : Fin (min n₁ n₂) ↦
      (M *ᵥ D.diagTube r₁) l ≠ (M *ᵥ D.diagTube r₂) l)
    (R : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) :
    paperTSVDMFactorGradOp A D M k R = mode3GradM A (R.mode3Prod M) := by
  have hadd (δB₁ δB₂ : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) :
      mode3GradM A δB₁ + mode3GradM A δB₂ = mode3GradM A (δB₁ + δB₂) := by
    have hunf : (δB₁ + δB₂).mode3Unfold = δB₁.mode3Unfold + δB₂.mode3Unfold := by ext; rfl
    rw [mode3GradM_def, mode3GradM_def, mode3GradM_def, hunf, Matrix.add_mul]
  rw [paperTSVDMFactorGradOp_def, tsvdFactorGradU_def, tsvdFactorGradS_def, tsvdFactorGradV_def,
    hadd, hadd]
  refine congrArg (mode3GradM A) (ext_frontalSlice fun l ↦ ?_)
  simp only [frontalSlice_add, frontalSlice_ofFrontalSlices, frontalSlice_mode3Prod_starM _ _ hM,
    ← transpose_mode3Prod, frontalSlice_transpose, frontalSlice_tsvdTruncS_eq_diagonal hD.2.2.1 M
      k l, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]
  rw [podBasis_def, tsvdTruncV_def]
  simpa only [Matrix.mul_assoc] using svdFactorGrad_reconstruct_of_min
    (subtensor_frontalSlice_orth hM hD.1 _ l) (subtensor_frontalSlice_orth hM hD.2.1 _ l)
    (min_eq_right hk) (fun b ↦ hpos l _)
    (fun b₁ b₂ hne ↦ hdist l fun hc ↦ hne (Fin.castLE_injective _ hc))
    ((R.mode3Prod M).frontalSlice l)

/-- Whenever `(Û_{l,k})ᵀ R̂_l = 0` and `R̂_l V̂_{l,k} = 0` in every transform slice, all three
upstream `⋆_M` arguments vanish identically and `paperTSVDMFactorGradOp = 0`. -/
theorem paperTSVDMFactorGradOp_eq_zero_of_slice_orth (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ)
    (D : TubalFullSVD n₁ n₂ n₃) {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det) (k : ℕ)
    {R : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ}
    (hUR : ∀ l : n₃, (((podBasis D k).mode3Prod M).frontalSlice l)ᵀ *
      (R.mode3Prod M).frontalSlice l = 0)
    (hRV : ∀ l : n₃, (R.mode3Prod M).frontalSlice l *
      ((tsvdTruncV D k).mode3Prod M).frontalSlice l = 0) :
    R.starM ((tsvdTruncS D k).starM (tsvdTruncV D k).transpose M).transpose M = 0 ∧
      (((podBasis D k).transpose.starM R M).starM (tsvdTruncV D k) M) = 0 ∧
      (((podBasis D k).starM (tsvdTruncS D k) M).transpose.starM R M) = 0 ∧
      paperTSVDMFactorGradOp A D M k R = 0 := by
  have h1 : R.starM ((tsvdTruncS D k).starM (tsvdTruncV D k).transpose M).transpose M = 0 := by
    rw [← mode3Prod_inj hM, zero_mode3Prod]; refine ext_frontalSlice fun l ↦ ?_
    simp only [frontalSlice_mode3Prod_starM _ _ hM, ← transpose_mode3Prod, frontalSlice_transpose,
      frontalSlice_zero, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc, hRV l, Matrix.zero_mul]
  have h2 : ((podBasis D k).transpose.starM R M).starM (tsvdTruncV D k) M = 0 := by
    rw [← mode3Prod_inj hM, zero_mode3Prod]; refine ext_frontalSlice fun l ↦ ?_
    simp only [frontalSlice_mode3Prod_starM _ _ hM, ← transpose_mode3Prod, frontalSlice_transpose,
      frontalSlice_zero, hUR l, Matrix.zero_mul]
  have h3 : ((podBasis D k).starM (tsvdTruncS D k) M).transpose.starM R M = 0 := by
    rw [← mode3Prod_inj hM, zero_mode3Prod]; refine ext_frontalSlice fun l ↦ ?_
    simp only [frontalSlice_mode3Prod_starM _ _ hM, ← transpose_mode3Prod, frontalSlice_transpose,
      frontalSlice_zero, Matrix.transpose_mul, Matrix.mul_assoc, hUR l, Matrix.mul_zero]
  refine ⟨h1, h2, h3, ?_⟩
  have htr0 : (0 : TubalArray (Fin (min k (min n₁ n₂))) (Fin n₂) n₃ ℝ).transpose = 0 := rfl
  have hof0 : ofFrontalSlices (fun _ : n₃ ↦ (0 : Matrix (Fin n₁) (Fin n₂) ℝ)) = 0 := rfl
  have hunf0 : (0 : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ).mode3Unfold = 0 := by ext; rfl
  rw [paperTSVDMFactorGradOp_def, h1, h2, h3, htr0, tsvdFactorGradU_def, tsvdFactorGradS_def,
    tsvdFactorGradV_def]
  simp only [zero_mode3Prod, frontalSlice_zero, svdFactorGradU_def, svdFactorGradSigma_def,
    svdFactorGradV_def, Matrix.mul_zero, Matrix.zero_mul, Matrix.transpose_zero, sub_self,
    Matrix.hadamard_zero, add_zero, hof0, mode3GradM_def, hunf0]

private lemma truncate_sub_slice_orth {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ} (hM : IsUnit M.det)
    (hD : D.IsTSVDM A M) (k : ℕ) (l : n₃) :
    (((podBasis D k).mode3Prod M).frontalSlice l)ᵀ *
        (((D.truncate k M - A).mode3Prod M).frontalSlice l) = 0 ∧
      (((D.truncate k M - A).mode3Prod M).frontalSlice l) *
        ((tsvdTruncV D k).mode3Prod M).frontalSlice l = 0 := by
  let hr₁ := (min_le_right k (min n₁ n₂)).trans (min_le_left n₁ n₂)
  let hr₂ := (min_le_right k (min n₁ n₂)).trans (min_le_right n₁ n₂)
  let Ul := (D.U.mode3Prod M).frontalSlice l; let Sl := (D.S.mode3Prod M).frontalSlice l
  let Vl := (D.V.mode3Prod M).frontalSlice l
  let Slk := ((D.truncateS k).mode3Prod M).frontalSlice l
  have hUtU := (Matrix.mem_orthogonalGroup_iff' (Fin n₁) ℝ).mp
    ((isStarMOrthogonal_iff_frontalSlice_mem_orthogonalGroup hM).mp hD.1 l)
  have hVtV := (Matrix.mem_orthogonalGroup_iff' (Fin n₂) ℝ).mp
    ((isStarMOrthogonal_iff_frontalSlice_mem_orthogonalGroup hM).mp hD.2.1 l)
  have hsub : (D.truncate k M - A).mode3Prod M = (D.truncate k M).mode3Prod M - A.mode3Prod M :=
    (mode3ProdLinearMap (R := ℝ) M).map_sub _ _
  have hRl : (((D.truncate k M - A).mode3Prod M).frontalSlice l) = Ul * (Slk - Sl) * Vlᵀ := by
    rw [hsub, frontalSlice_sub, hD.2.2.2.2, TubalFullSVD.truncate_def, TubalFullSVD.eval_def]
    simp only [frontalSlice_mode3Prod_starM _ _ hM, ← transpose_mode3Prod, frontalSlice_transpose]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have hdiff0 (i : Fin n₁) (j : Fin n₂) (hij : i.1 < k ∨ j.1 < k) : (Slk - Sl) i j = 0 := by
    rw [Matrix.sub_apply]; by_cases heq : i.1 = j.1
    · have htube : (D.truncateS k).tube i j = D.S.tube i j :=
        funext fun _ ↦ ite_eq_left ⟨heq, hij.elim id fun hjk ↦ heq.symm ▸ hjk⟩
      change (M *ᵥ (D.truncateS k).tube i j) l - (M *ᵥ D.S.tube i j) l = 0; rw [htube, sub_self]
    · change ((D.truncateS k).mode3Prod M) i j l - (D.S.mode3Prod M) i j l = 0
      rw [(D.isRectFDiagonal_truncateS k).mode3Prod M |>.apply_eq_zero heq l,
        hD.2.2.1.mode3Prod M |>.apply_eq_zero heq l, sub_zero]
  rw [podBasis_def, tsvdTruncV_def, hRl, subtensor_mode3Prod, subtensor_mode3Prod,
    frontalSlice_subtensor, frontalSlice_subtensor]
  refine ⟨?_, ?_⟩
  · have hleft : (Ul.submatrix id (Fin.castLE hr₁))ᵀ * Ul * (Slk - Sl) = 0 := by
      ext b j; rw [Matrix.zero_apply, Matrix.mul_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hbi : ((Ul.submatrix id (Fin.castLE hr₁))ᵀ * Ul) b i = if b.1 = i.1 then 1 else 0 := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.one_apply, Fin.ext_iff, Fin.val_castLE] using
          congr_fun (congr_fun hUtU (Fin.castLE hr₁ b)) i
      rw [hbi]; by_cases heq : b.1 = i.1
      · rw [hdiff0 i j (Or.inl (heq ▸ lt_of_lt_of_le b.2 (min_le_left _ _))), mul_zero]
      · simp [heq]
    calc (Ul.submatrix id (Fin.castLE hr₁))ᵀ * (Ul * (Slk - Sl) * Vlᵀ)
        = ((Ul.submatrix id (Fin.castLE hr₁))ᵀ * Ul * (Slk - Sl)) * Vlᵀ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hleft, Matrix.zero_mul]
  · have hright : (Slk - Sl) * (Vlᵀ * Vl.submatrix id (Fin.castLE hr₂)) = 0 := by
      ext i b; rw [Matrix.zero_apply, Matrix.mul_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hjb : (Vlᵀ * Vl.submatrix id (Fin.castLE hr₂)) j b = if j.1 = b.1 then 1 else 0 := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
          Matrix.one_apply, Fin.ext_iff, Fin.val_castLE] using
          congr_fun (congr_fun hVtV j) (Fin.castLE hr₂ b)
      rw [hjb]; by_cases heq : j.1 = b.1
      · rw [hdiff0 i j (Or.inr (heq.trans_lt (lt_of_lt_of_le b.2 (min_le_left _ _)))), zero_mul]
      · simp [heq]
    calc Ul * (Slk - Sl) * Vlᵀ * Vl.submatrix id (Fin.castLE hr₂)
        = Ul * ((Slk - Sl) * (Vlᵀ * Vl.submatrix id (Fin.castLE hr₂))) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hright, Matrix.mul_zero]

/-- **Identical Eckart–Young vanishing of `paperTSVDMFactorGradOp`**: at `R = D.truncate k M - A`
for any `t`-SVDM `D` of `A` on `Matrix.orthogonalGroup n₃ ℝ`, all three upstream arguments and
`paperTSVDMFactorGradOp` vanish. -/
theorem paperTSVDMFactorGradOp_eq_zero_of_isTSVDM {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hD : D.IsTSVDM A M) (k : ℕ) :
    let R := D.truncate k M - A
    R.starM ((tsvdTruncS D k).starM (tsvdTruncV D k).transpose M).transpose M = 0 ∧
      (((podBasis D k).transpose.starM R M).starM (tsvdTruncV D k) M) = 0 ∧
      (((podBasis D k).starM (tsvdTruncS D k) M).transpose.starM R M) = 0 ∧
      paperTSVDMFactorGradOp A D M k R = 0 := by
  have hMdet := mem_orth_det hM
  exact paperTSVDMFactorGradOp_eq_zero_of_slice_orth A D hMdet k
    (fun l ↦ (truncate_sub_slice_orth hMdet hD k l).1)
    (fun l ↦ (truncate_sub_slice_orth hMdet hD k l).2)

/-- Repaired Euclidean gradient `M * ((lowRankSol A M k)_(3) * (lowRankSol A M k - A)_(3)ᵀ)`. -/
def repairedLowRankEuclideanGrad (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (k : ℕ) : Matrix n₃ n₃ ℝ :=
  M * ((lowRankSol A M k).mode3Unfold * ((lowRankSol A M k - A).mode3Unfold)ᵀ)
theorem repairedLowRankEuclideanGrad_def (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) (k : ℕ) :
    repairedLowRankEuclideanGrad A M k =
      M * ((lowRankSol A M k).mode3Unfold * ((lowRankSol A M k - A).mode3Unfold)ᵀ) := by rfl

/-- Repaired Riemannian gradient of the reduced low-`t`-rank objective on `O_{n₃}`. -/
def repairedLowRankRiemannianGrad (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) (M : Matrix n₃ n₃ ℝ)
    (k : ℕ) : Matrix n₃ n₃ ℝ :=
  Matrix.orthogonalRiemannianGrad M (repairedLowRankEuclideanGrad A M k)
theorem repairedLowRankRiemannianGrad_def (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ)
    (M : Matrix n₃ n₃ ℝ) (k : ℕ) :
    repairedLowRankRiemannianGrad A M k =
      Matrix.orthogonalRiemannianGrad M (repairedLowRankEuclideanGrad A M k) := by rfl

private def matrixTransposeCLM' (m n : Type*) [Fintype m] [Fintype n] :
    Matrix m n ℝ →L[ℝ] Matrix n m ℝ :=
  LinearMap.mkContinuous (Matrix.transposeLinearEquiv m n ℝ ℝ).toLinearMap 1 fun A ↦ by
    simp [one_mul]

/-- **Repaired Low-`t`-Rank Envelope Theorem**: under transform-domain tangent orthogonality
`∀ δM, ⟪X̂' δM, (lowRankSol A M k - A) ×_3 M⟫_ℝ = 0`, `M' ↦ (1 / 2) ‖(X̂_fn M') ×_3 M'ᵀ - A‖^2` has
Euclidean gradient `repairedLowRankEuclideanGrad A M k` at `M ∈ Matrix.orthogonalGroup n₃ ℝ`. -/
theorem hasGradientAt_repairedLowRank (A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ) {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (k : ℕ)
    {Xhat_fn : Matrix n₃ n₃ ℝ → TubalArray (Fin n₁) (Fin n₂) n₃ ℝ}
    {Xhat' : Matrix n₃ n₃ ℝ →L[ℝ] TubalArray (Fin n₁) (Fin n₂) n₃ ℝ}
    (hXhat' : HasFDerivAt Xhat_fn Xhat' M) (hXhat : Xhat_fn M = (lowRankSol A M k).mode3Prod M)
    (horth : ∀ δM : Matrix n₃ n₃ ℝ, ⟪Xhat' δM, (lowRankSol A M k - A).mode3Prod M⟫_ℝ = 0) :
    HasGradientAt (fun M' ↦ (1 / 2 : ℝ) * ‖(Xhat_fn M').mode3Prod M'ᵀ - A‖ ^ 2)
      (repairedLowRankEuclideanGrad A M k) M := by
  have hg := (hasFDerivAt_mode3Prod_comp hXhat' (matrixTransposeCLM' n₃ n₃).hasFDerivAt).sub_const A
  refine hasGradientAt_half_norm_sq (hasFDerivAt_iff_isLittleO.mp hg) (norm_nonneg _)
    (ContinuousLinearMap.le_opNorm _) fun δM ↦ ?_
  have hval : (Xhat_fn M).mode3Prod Mᵀ - A = lowRankSol A M k - A := by
    rw [hXhat, TubalArray.mode3Prod_mode3Prod, (Matrix.mem_orthogonalGroup_iff' n₃ ℝ).mp hM,
      TubalArray.mode3Prod_one]
  change ⟪(Xhat' δM).mode3Prod Mᵀ + (Xhat_fn M).mode3Prod δMᵀ,
      (Xhat_fn M).mode3Prod Mᵀ - A⟫_ℝ = ⟪repairedLowRankEuclideanGrad A M k, δM⟫_ℝ
  rw [hval, inner_add_left, TubalArray.inner_mode3Prod_left, Matrix.transpose_transpose, horth δM,
    zero_add, inner_mode3Prod_eq_mode3GradM, real_matrix_inner_transpose, mode3GradM_def,
    Matrix.transpose_mul, Matrix.transpose_transpose, hXhat, TubalArray.mode3Unfold_mode3Prod,
    Matrix.mul_assoc, ← repairedLowRankEuclideanGrad_def, real_inner_comm]

private lemma isBoundedBilinearMap_matrixMul (m p n : ℕ) :
    IsBoundedBilinearMap ℝ
      (fun q : Matrix (Fin m) (Fin p) ℝ × Matrix (Fin p) (Fin n) ℝ ↦ q.1 * q.2) :=
  { add_left := Matrix.add_mul, smul_left := Matrix.smul_mul, add_right := Matrix.mul_add,
    smul_right := fun c A B ↦ Matrix.mul_smul A c B,
    bound := ⟨1, one_pos, fun A B ↦ by simpa only [one_mul] using Matrix.frobenius_norm_mul A B⟩ }

private def matrixDiagonalCLM (r : ℕ) : (Fin r → ℝ) →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  LinearMap.mkContinuous
    { toFun := Matrix.diagonal, map_add' := fun d₁ d₂ ↦ (Matrix.diagonal_add d₁ d₂).symm,
      map_smul' := fun c s ↦ by rw [Matrix.diagonal_smul, RingHom.id_apply] }
    (Real.sqrt r) fun s ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [Matrix.frobenius_norm_diagonal, PiLp.norm_sq_eq_of_L2, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg r)]
      calc ∑ i : Fin r, ‖s i‖ ^ 2 ≤ ∑ _ : Fin r, ‖s‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm s i) 2
        _ = (r : ℝ) * ‖s‖ ^ 2 := by simp

private def ofFrontalSlicesCLM :
    (n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) →L[ℝ] TubalArray (Fin n₁) (Fin n₂) n₃ ℝ :=
  LinearMap.mkContinuous
    { toFun := ofFrontalSlices, map_add' := fun _ _ ↦ ext_frontalSlice fun _ ↦ rfl,
      map_smul' := fun _ _ ↦ ext_frontalSlice fun _ ↦ rfl }
    (Real.sqrt (Fintype.card n₃)) fun S ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [TubalArray.norm_sq_eq_sum_frontalSlice, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ l : n₃, ‖(ofFrontalSlices S).frontalSlice l‖ ^ 2 ≤ ∑ _ : n₃, ‖S‖ ^ 2 :=
            Finset.sum_le_sum fun l _ ↦ by
              rw [frontalSlice_ofFrontalSlices]
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm S l) 2
        _ = (Fintype.card n₃ : ℝ) * ‖S‖ ^ 2 := by simp

/-- **Eckart–Young tangent orthogonality of smooth matrix SVD reconstructions**. -/
theorem hasFDerivAt_svd_reconstruct_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℕ} {U_fn : E → Matrix (Fin n₁) (Fin r) ℝ} {σ_fn : E → Fin r → ℝ}
    {V_fn : E → Matrix (Fin n₂) (Fin r) ℝ} {U' : E →L[ℝ] Matrix (Fin n₁) (Fin r) ℝ}
    {σ' : E →L[ℝ] (Fin r → ℝ)} {V' : E →L[ℝ] Matrix (Fin n₂) (Fin r) ℝ} {x : E}
    (hU : HasFDerivAt U_fn U' x) (hσ : HasFDerivAt σ_fn σ' x) (hV : HasFDerivAt V_fn V' x) :
    ∃ Z' : E →L[ℝ] Matrix (Fin n₁) (Fin n₂) ℝ,
      HasFDerivAt (fun y ↦ U_fn y * Matrix.diagonal (σ_fn y) * (V_fn y)ᵀ) Z' x ∧
        (∀ v : E, Z' v = U' v * Matrix.diagonal (σ_fn x) * (V_fn x)ᵀ +
          U_fn x * Matrix.diagonal (σ' v) * (V_fn x)ᵀ +
          U_fn x * Matrix.diagonal (σ_fn x) * (V' v)ᵀ) ∧
        ∀ R : Matrix (Fin n₁) (Fin n₂) ℝ,
          (U_fn x)ᵀ * R = 0 → R * V_fn x = 0 → ∀ v : E, ⟪Z' v, R⟫_ℝ = 0 := by
  let hdiag := (matrixDiagonalCLM r).hasFDerivAt.comp x hσ
  let hUS := ((isBoundedBilinearMap_matrixMul n₁ r r).hasFDerivAt
    (U_fn x, Matrix.diagonal (σ_fn x))).comp x (hU.prodMk hdiag)
  let hVt := (matrixTransposeCLM' (Fin n₂) (Fin r)).hasFDerivAt.comp x hV
  let hprod := (((isBoundedBilinearMap_matrixMul n₁ r n₂).hasFDerivAt
    (U_fn x * Matrix.diagonal (σ_fn x), (V_fn x)ᵀ)).comp x (hUS.prodMk hVt)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have ⟨Z', hprod', hZ_eq⟩ : ∃ Z', HasFDerivAt
      (fun y ↦ U_fn y * Matrix.diagonal (σ_fn y) * (V_fn y)ᵀ) Z' x ∧
      ∀ v : E, Z' v = U' v * Matrix.diagonal (σ_fn x) * (V_fn x)ᵀ +
        U_fn x * Matrix.diagonal (σ' v) * (V_fn x)ᵀ +
        U_fn x * Matrix.diagonal (σ_fn x) * (V' v)ᵀ :=
    ⟨_, hprod, fun v ↦ by
      change (U_fn x * Matrix.diagonal (σ_fn x)) * (V' v)ᵀ +
          (U_fn x * Matrix.diagonal (σ' v) + U' v * Matrix.diagonal (σ_fn x)) * (V_fn x)ᵀ = _
      rw [Matrix.add_mul]; abel⟩
  refine ⟨Z', hprod', hZ_eq, fun R hUR hRV v ↦ ?_⟩
  rw [hZ_eq v, inner_add_left, inner_add_left, real_matrix_inner_mul_right,
    Matrix.transpose_transpose, hRV, inner_zero_right, zero_add, Matrix.mul_assoc (U_fn x),
    real_matrix_inner_mul_left, hUR, inner_zero_right, zero_add, Matrix.mul_assoc (U_fn x),
    real_matrix_inner_mul_left, hUR, inner_zero_right]

/-- **Truncated-SVD Branch Envelope Corollary**: any slicewise-differentiable truncated-SVD branch
matching a `t`-SVDM `D` of `A` with `D.truncate k M = lowRankSol A M k` at `M ∈ O_{n₃}` yields
`HasGradientAt (...) (repairedLowRankEuclideanGrad A M k) M`. -/
theorem hasGradientAt_repairedLowRank_of_svd_branch {D : TubalFullSVD n₁ n₂ n₃}
    {A : TubalArray (Fin n₁) (Fin n₂) n₃ ℝ} {M : Matrix n₃ n₃ ℝ}
    (hM : M ∈ Matrix.orthogonalGroup n₃ ℝ) (hD : D.IsTSVDM A M) {k : ℕ}
    (htrunc : D.truncate k M = lowRankSol A M k)
    {Uhat_fn : n₃ → Matrix n₃ n₃ ℝ → Matrix (Fin n₁) (Fin (min k (min n₁ n₂))) ℝ}
    {σ_fn : n₃ → Matrix n₃ n₃ ℝ → Fin (min k (min n₁ n₂)) → ℝ}
    {Vhat_fn : n₃ → Matrix n₃ n₃ ℝ → Matrix (Fin n₂) (Fin (min k (min n₁ n₂))) ℝ}
    (hdiff : ∀ l : n₃, DifferentiableAt ℝ (Uhat_fn l) M ∧ DifferentiableAt ℝ (σ_fn l) M ∧
      DifferentiableAt ℝ (Vhat_fn l) M)
    (hUM : ∀ l : n₃, Uhat_fn l M = ((podBasis D k).mode3Prod M).frontalSlice l)
    (hσM : ∀ l : n₃, σ_fn l M = fun b ↦
      (M *ᵥ D.diagTube (Fin.castLE (min_le_right k (min n₁ n₂)) b)) l)
    (hVM : ∀ l : n₃, Vhat_fn l M = ((tsvdTruncV D k).mode3Prod M).frontalSlice l) :
    let Xhat_fn : Matrix n₃ n₃ ℝ → TubalArray (Fin n₁) (Fin n₂) n₃ ℝ := fun M' ↦
      ofFrontalSlices fun l ↦ Uhat_fn l M' * Matrix.diagonal (σ_fn l M') * (Vhat_fn l M')ᵀ
    HasGradientAt (fun M' ↦ (1 / 2 : ℝ) * ‖(Xhat_fn M').mode3Prod M'ᵀ - A‖ ^ 2)
      (repairedLowRankEuclideanGrad A M k) M := by
  intro Xhat_fn; have hMdet := mem_orth_det hM
  have hslice (l : n₃) : ∃ Z' : Matrix n₃ n₃ ℝ →L[ℝ] Matrix (Fin n₁) (Fin n₂) ℝ,
      HasFDerivAt (fun M' ↦ Uhat_fn l M' * Matrix.diagonal (σ_fn l M') * (Vhat_fn l M')ᵀ) Z' M ∧
        ∀ δM, ⟪Z' δM, ((lowRankSol A M k - A).mode3Prod M).frontalSlice l⟫_ℝ = 0 := by
    obtain ⟨Z', hZ', _, horthZ⟩ := hasFDerivAt_svd_reconstruct_inner_eq_zero
      (hdiff l).1.hasFDerivAt (hdiff l).2.1.hasFDerivAt (hdiff l).2.2.hasFDerivAt
    obtain ⟨hUR, hRV⟩ := truncate_sub_slice_orth hMdet hD k l; rw [htrunc] at hUR hRV
    exact ⟨Z', hZ', horthZ _ (by rwa [hUM l]) (by rwa [hVM l])⟩
  choose Z' hZ' horthZ using hslice
  have hXhat' : HasFDerivAt Xhat_fn (ofFrontalSlicesCLM.comp (ContinuousLinearMap.pi Z')) M :=
    ofFrontalSlicesCLM.hasFDerivAt.comp M (hasFDerivAt_pi.mpr hZ')
  have hXhat_M : Xhat_fn M = (lowRankSol A M k).mode3Prod M := by
    rw [← htrunc, D.truncate_eq_subtensor_starM hD.2.2.1 k M]; refine ext_frontalSlice fun l ↦ ?_
    rw [frontalSlice_ofFrontalSlices, hUM l, hσM l, hVM l, ← podBasis_def, ← tsvdTruncS_def,
      ← tsvdTruncV_def]
    simp only [frontalSlice_mode3Prod_starM _ _ hMdet, ← transpose_mode3Prod,
      frontalSlice_transpose, frontalSlice_tsvdTruncS_eq_diagonal hD.2.2.1 M k l]
  refine hasGradientAt_repairedLowRank A hM k hXhat' hXhat_M fun δM ↦ ?_
  rw [TubalArray.inner_eq_sum_frontalSlice]; refine Finset.sum_eq_zero fun l _ ↦ ?_
  change ⟪(ofFrontalSlices fun l' ↦ Z' l' δM).frontalSlice l, _⟫_ℝ = 0
  rw [frontalSlice_ofFrontalSlices, horthZ l δM]
end WithDecidableEqN3
end TSVDMFactorOps

/-! ### 3. Concrete `2 × 2 × 2` Counterexample (`diagSwitchTensor`) at `θ = π / 8` -/

/-- `2 × 2 × 2` real tubal tensor with frontal slices `diag(2, 0)` and `diag(0, 2)`. -/
def diagSwitchTensor : TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ :=
  ofFrontalSlices ![Matrix.diagonal ![2, 0], Matrix.diagonal ![0, 2]]
theorem diagSwitchTensor_def :
    diagSwitchTensor = ofFrontalSlices ![Matrix.diagonal ![2, 0], Matrix.diagonal ![0, 2]] := by rfl
@[simp] theorem frontalSlice_zero_diagSwitchTensor :
    diagSwitchTensor.frontalSlice 0 = Matrix.diagonal ![2, 0] := by rfl
@[simp] theorem frontalSlice_one_diagSwitchTensor :
    diagSwitchTensor.frontalSlice 1 = Matrix.diagonal ![0, 2] := by rfl

/-- Explicit `TubalFullSVD` candidate for `diagSwitchTensor` along `rot2D θ`. -/
def diagSwitchTSVDM (θ : ℝ) : TubalFullSVD 2 2 (Fin 2) where
  U := (ofFrontalSlices ![(1 : Matrix (Fin 2) (Fin 2) ℝ),
    Matrix.of ![![0, 1], ![1, 0]]]).mode3Prod (rot2D θ)ᵀ
  S := (ofFrontalSlices ![Matrix.diagonal ![2 * Real.cos θ, 2 * Real.sin θ],
    Matrix.diagonal ![2 * Real.cos θ, 2 * Real.sin θ]]).mode3Prod (rot2D θ)ᵀ
  V := (ofFrontalSlices ![Matrix.diagonal ![1, -1],
    Matrix.of ![![0, 1], ![1, 0]]]).mode3Prod (rot2D θ)ᵀ
theorem diagSwitchTSVDM_def (θ : ℝ) :
    diagSwitchTSVDM θ =
      ⟨(ofFrontalSlices ![(1 : Matrix (Fin 2) (Fin 2) ℝ),
          Matrix.of ![![0, 1], ![1, 0]]]).mode3Prod (rot2D θ)ᵀ,
        (ofFrontalSlices ![Matrix.diagonal ![2 * Real.cos θ, 2 * Real.sin θ],
          Matrix.diagonal ![2 * Real.cos θ, 2 * Real.sin θ]]).mode3Prod (rot2D θ)ᵀ,
        (ofFrontalSlices ![Matrix.diagonal ![1, -1],
          Matrix.of ![![0, 1], ![1, 0]]]).mode3Prod (rot2D θ)ᵀ⟩ := by rfl

private lemma diagTube_diagSwitchTSVDM (θ : ℝ) (l : Fin 2) (r : Fin (min 2 2)) :
    (rot2D θ *ᵥ (diagSwitchTSVDM θ).diagTube r) l =
      if r.1 = 0 then 2 * Real.cos θ else 2 * Real.sin θ := by
  have hMMt := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp (rot2D_mem_orthogonalGroup θ)
  rw [TubalFullSVD.diagTube_def, ← tube_mode3Prod, diagSwitchTSVDM, mode3Prod_mode3Prod, hMMt,
    mode3Prod_one, tube_apply, ofFrontalSlices_apply]
  fin_cases l <;> fin_cases r <;> rfl

/-- For every `θ ∈ Set.Ioo 0 (Real.pi / 4)`, `diagSwitchTSVDM θ` is a valid `t`-SVDM of
`diagSwitchTensor` under `rot2D θ` with strictly positive distinct singular values in each slice. -/
theorem isTSVDM_diagSwitchTSVDM {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 4)) :
    (diagSwitchTSVDM θ).IsTSVDM diagSwitchTensor (rot2D θ) ∧
      ∀ l : Fin 2, 0 < (rot2D θ *ᵥ (diagSwitchTSVDM θ).diagTube ⟨1, by decide⟩) l ∧
        (rot2D θ *ᵥ (diagSwitchTSVDM θ).diagTube ⟨1, by decide⟩) l <
          (rot2D θ *ᵥ (diagSwitchTSVDM θ).diagTube ⟨0, by decide⟩) l := by
  have hpi := Real.pi_pos
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
  have hlt : Real.sin θ < Real.cos θ := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.strictAntiOn_cos ⟨le_of_lt hθ.1, by linarith [hθ.2]⟩
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ (by linarith [hθ.2])
  have hMMt := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp (rot2D_mem_orthogonalGroup θ)
  have hrect : (diagSwitchTSVDM θ).S.IsRectFDiagonal := IsRectFDiagonal.mode3Prod
    (fun i j l hij ↦ by fin_cases l <;> fin_cases i <;> fin_cases j <;> simp at hij ⊢) (rot2D θ)ᵀ
  refine ⟨(TubalFullSVD.isTSVDM_iff_sliceSVD_isFullSVD (isUnit_det_rot2D θ)).mpr
      ⟨hrect, fun l ↦ ?_⟩,
    fun l ↦ by rw [diagTube_diagSwitchTSVDM, diagTube_diagSwitchTSVDM]; dsimp; constructor <;>
      linarith⟩
  rw [Matrix.FullSVD.isFullSVD_iff]
  have hU : ((diagSwitchTSVDM θ).sliceSVD (rot2D θ) l).U ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [TubalFullSVD.sliceSVD_U, diagSwitchTSVDM, mode3Prod_mode3Prod, hMMt, mode3Prod_one,
      Matrix.mem_orthogonalGroup_iff]
    fin_cases l <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hV : ((diagSwitchTSVDM θ).sliceSVD (rot2D θ) l).V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [TubalFullSVD.sliceSVD_V, diagSwitchTSVDM, mode3Prod_mode3Prod, hMMt, mode3Prod_one,
      Matrix.mem_orthogonalGroup_iff]
    fin_cases l <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two])
  refine ⟨hU, hV, fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_, ?_⟩
  · rw [TubalFullSVD.sliceSVD_s, diagTube_diagSwitchTSVDM]; fin_cases r <;> dsimp <;> linarith
  · rw [TubalFullSVD.sliceSVD_s, TubalFullSVD.sliceSVD_s, diagTube_diagSwitchTSVDM,
      diagTube_diagSwitchTSVDM]
    fin_cases r₁ <;> fin_cases r₂ <;> dsimp
    · exact le_rfl
    · linarith
    · exact absurd hr (by decide)
    · exact le_rfl
  · rw [Matrix.FullSVD.eval_def, TubalFullSVD.sliceSVD_U, TubalFullSVD.sliceSVD_V,
      (diagSwitchTSVDM θ).sliceSVD_sigmaMatrix_eq hrect (rot2D θ) l]
    simp only [diagSwitchTSVDM, mode3Prod_mode3Prod, hMMt, mode3Prod_one,
      frontalSlice_ofFrontalSlices, frontalSlice_mode3Prod, Fin.sum_univ_two,
      frontalSlice_zero_diagSwitchTensor, frontalSlice_one_diagSwitchTensor]
    fin_cases l <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [rot2D_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        mul_comm _ (2 : ℝ)])

/-- Exact reduced rank-`1` objective `lowRankReducedObj diagSwitchTensor (rot2D θ) 1 = 4 sin² θ`
for every `θ ∈ Set.Ioo 0 (Real.pi / 4)`. -/
theorem lowRankReducedObj_diagSwitchTensor_rot2D {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 4)) :
    lowRankReducedObj diagSwitchTensor (rot2D θ) 1 = 4 * Real.sin θ ^ 2 := by
  rw [lowRankReducedObj_eq_sum_tail_sq (rot2D_mem_orthogonalGroup θ)
    (isTSVDM_diagSwitchTSVDM hθ).1 1]
  have hfilt : (Finset.univ.filter fun r : Fin (min 2 2) ↦ 1 ≤ r.1) = {⟨1, by decide⟩} := by
    ext r; fin_cases r <;> decide
  simp only [Fin.sum_univ_two, hfilt, Finset.sum_singleton, diagTube_diagSwitchTSVDM,
    Nat.one_ne_zero, ↓reduceIte]; ring

/-- Exact derivative of `rot2D` at every angle `θ : ℝ`. -/
theorem hasDerivAt_rot2D (θ : ℝ) :
    HasDerivAt rot2D
      (Matrix.of ![![-Real.sin θ, -Real.cos θ], ![Real.cos θ, -Real.sin θ]]) θ := by
  have heq : rot2D = fun t ↦ Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      Real.sin t • Matrix.of ![![0, -1], ![1, 0]] := by
    ext t i j; fin_cases i <;> fin_cases j <;> simp [rot2D_def]
  rw [heq]
  refine (((Real.hasDerivAt_cos θ).smul_const _).add
    ((Real.hasDerivAt_sin θ).smul_const _)).congr_deriv ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma deriv_rot2D_mem_stiefelTangentSubspace (θ : ℝ) :
    deriv rot2D θ ∈ Matrix.stiefelTangentSubspace (rot2D θ) := by
  rw [Matrix.mem_stiefelTangentSubspace_iff]; erw [(hasDerivAt_rot2D θ).deriv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot2D_def, Matrix.mul_apply, Fin.sum_univ_two]

private def diagEntryCLM (l : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] (Fin (min 1 (min 2 2)) → ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun M' _ ↦ 2 * M' l l, map_add' := fun _ _ ↦ funext fun _ ↦ by simp [mul_add],
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp [mul_left_comm] }
    2 fun M' ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine mul_le_mul_of_nonneg_left ((sq_le_sq₀ (abs_nonneg _) (norm_nonneg M')).mp ?_)
        (by norm_num)
      rw [sq_abs, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
      fin_cases l <;> dsimp <;> nlinarith [sq_nonneg (M' 0 0), sq_nonneg (M' 0 1),
        sq_nonneg (M' 1 0), sq_nonneg (M' 1 1)]
@[simp] private lemma diagEntryCLM_apply (l : Fin 2) (M' : Matrix (Fin 2) (Fin 2) ℝ)
    (b : Fin (min 1 (min 2 2))) : diagEntryCLM l M' b = 2 * M' l l := rfl

/-- At `θ = π / 8`, `θ ↦ lowRankReducedObj diagSwitchTensor (rot2D θ) 1` has derivative `2 √2 ≠ 0`.
-/
theorem hasDerivAt_lowRankReducedObj_diagSwitchTensor_pi_div_eight :
    HasDerivAt (fun θ ↦ lowRankReducedObj diagSwitchTensor (rot2D θ) 1)
      (2 * Real.sqrt 2) (Real.pi / 8) ∧ 2 * Real.sqrt 2 ≠ 0 := by
  have hpi := Real.pi_pos
  have hev : (fun θ ↦ 4 * Real.sin θ ^ 2) =ᶠ[𝓝 (Real.pi / 8)]
      fun θ ↦ lowRankReducedObj diagSwitchTensor (rot2D θ) 1 := by
    filter_upwards [Ioo_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 8)
      (by linarith : Real.pi / 8 < Real.pi / 4)] with θ hθ
    exact (lowRankReducedObj_diagSwitchTensor_rot2D hθ).symm
  have hd : HasDerivAt (fun θ ↦ 4 * Real.sin θ ^ 2) (2 * Real.sqrt 2) (Real.pi / 8) :=
    (((Real.hasDerivAt_sin (Real.pi / 8)).pow 2).const_mul 4).congr_deriv <| by
      calc 4 * ((2 : ℕ) * Real.sin (Real.pi / 8) ^ (2 - 1) * Real.cos (Real.pi / 8))
          = 4 * (2 * Real.sin (Real.pi / 8) * Real.cos (Real.pi / 8)) := by ring
        _ = 4 * Real.sin (2 * (Real.pi / 8)) := by rw [← Real.sin_two_mul]
        _ = 4 * Real.sin (Real.pi / 4) := by ring_nf
        _ = 2 * Real.sqrt 2 := by rw [Real.sin_pi_div_four]; ring
  exact ⟨hd.congr_of_eventuallyEq hev.symm, by positivity⟩

/-- **Counterexample to `paperTSVDMFactorGradOp` and exact verification of
`repairedLowRankEuclideanGrad` and `repairedLowRankRiemannianGrad` on `diagSwitchTensor` at
`θ = π / 8`**. -/
theorem diagSwitchTensor_pi_div_eight_counterexample_and_repair :
    let θ₀ : ℝ := Real.pi / 8
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := rot2D θ₀
    (diagSwitchTSVDM θ₀).IsTSVDM diagSwitchTensor M₀ ∧
      (∀ l : Fin 2, 0 < (M₀ *ᵥ (diagSwitchTSVDM θ₀).diagTube ⟨1, by decide⟩) l ∧
        (M₀ *ᵥ (diagSwitchTSVDM θ₀).diagTube ⟨1, by decide⟩) l <
          (M₀ *ᵥ (diagSwitchTSVDM θ₀).diagTube ⟨0, by decide⟩) l) ∧
      HasDerivAt (fun θ ↦ lowRankReducedObj diagSwitchTensor (rot2D θ) 1) (2 * Real.sqrt 2) θ₀ ∧
      2 * Real.sqrt 2 ≠ 0 ∧
      (∀ D : TubalFullSVD 2 2 (Fin 2), D.IsTSVDM diagSwitchTensor M₀ →
        paperTSVDMFactorGradOp diagSwitchTensor D M₀ 1
            (lowRankInnerGrad diagSwitchTensor (D.truncate 1 M₀)) = 0 ∧
          ⟪deriv rot2D θ₀, paperTSVDMFactorGradOp diagSwitchTensor D M₀ 1
            (lowRankInnerGrad diagSwitchTensor (D.truncate 1 M₀))⟫_ℝ = 0) ∧
      ⟪deriv rot2D θ₀, repairedLowRankEuclideanGrad diagSwitchTensor M₀ 1⟫_ℝ = 2 * Real.sqrt 2 ∧
      ⟪deriv rot2D θ₀, repairedLowRankRiemannianGrad diagSwitchTensor M₀ 1⟫_ℝ =
        2 * Real.sqrt 2 := by
  intro θ₀ M₀; have hpi := Real.pi_pos
  have hθ₀ : θ₀ ∈ Set.Ioo 0 (Real.pi / 4) := ⟨by dsimp [θ₀]; positivity, by dsimp [θ₀]; linarith⟩
  have hM₀ : M₀ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := rot2D_mem_orthogonalGroup θ₀
  obtain ⟨hD₀, hgap₀⟩ := isTSVDM_diagSwitchTSVDM hθ₀
  obtain ⟨hderiv, hne⟩ := hasDerivAt_lowRankReducedObj_diagSwitchTensor_pi_div_eight
  have hpaper0 (D : TubalFullSVD 2 2 (Fin 2)) (hD : D.IsTSVDM diagSwitchTensor M₀) :
      paperTSVDMFactorGradOp diagSwitchTensor D M₀ 1
          (lowRankInnerGrad diagSwitchTensor (D.truncate 1 M₀)) = 0 ∧
        ⟪deriv rot2D θ₀, paperTSVDMFactorGradOp diagSwitchTensor D M₀ 1
          (lowRankInnerGrad diagSwitchTensor (D.truncate 1 M₀))⟫_ℝ = 0 := by
    rw [lowRankInnerGrad_def]
    have h0 := (paperTSVDMFactorGradOp_eq_zero_of_isTSVDM hM₀ hD 1).2.2.2
    exact ⟨h0, by rw [h0, inner_zero_right]⟩
  have htrunc_eq (θ : ℝ) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 4)) :
      (diagSwitchTSVDM θ).truncate 1 (rot2D θ) = lowRankSol diagSwitchTensor (rot2D θ) 1 :=
    lowRankSol_eq_truncate_of_gap (isUnit_det_rot2D θ) (isTSVDM_diagSwitchTSVDM hθ).1
      fun l r₁ r₂ hr₁ hr₂ ↦ by
        fin_cases r₁ <;> fin_cases r₂ <;> dsimp at hr₁ hr₂
        · omega
        · exact (isTSVDM_diagSwitchTSVDM hθ).2 l |>.2
        · omega
        · omega
  let Uhat_fn : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin (min 1 (min 2 2))) ℝ :=
    fun l _ ↦ Matrix.of fun i _ ↦ if i = l then 1 else 0
  let σ_fn : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ → Fin (min 1 (min 2 2)) → ℝ :=
    fun l M' ↦ diagEntryCLM l M'
  have hMMt₀ := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp hM₀
  have hU_M₀ (l : Fin 2) :
      Uhat_fn l M₀ = ((podBasis (diagSwitchTSVDM θ₀) 1).mode3Prod M₀).frontalSlice l := by
    rw [podBasis_def]; dsimp only [M₀, diagSwitchTSVDM]
    rw [subtensor_mode3Prod, mode3Prod_mode3Prod, hMMt₀, mode3Prod_one, frontalSlice_subtensor,
      frontalSlice_ofFrontalSlices]
    fin_cases l <;> (ext i b; fin_cases i <;> fin_cases b <;> simp [Uhat_fn, Matrix.one_apply])
  have hV_M₀ (l : Fin 2) :
      Uhat_fn l M₀ = ((tsvdTruncV (diagSwitchTSVDM θ₀) 1).mode3Prod M₀).frontalSlice l := by
    rw [tsvdTruncV_def]; dsimp only [M₀, diagSwitchTSVDM]
    rw [subtensor_mode3Prod, mode3Prod_mode3Prod, hMMt₀, mode3Prod_one, frontalSlice_subtensor,
      frontalSlice_ofFrontalSlices]
    fin_cases l <;> (ext i b; fin_cases i <;> fin_cases b <;> simp [Uhat_fn])
  have hσ_M₀ (l : Fin 2) : σ_fn l M₀ = fun b ↦
      (M₀ *ᵥ (diagSwitchTSVDM θ₀).diagTube (Fin.castLE (min_le_right 1 (min 2 2)) b)) l := by
    ext b; fin_cases b; rw [diagTube_diagSwitchTSVDM]; fin_cases l <;> simp [σ_fn, M₀, rot2D_def]
  have hgrad_rep := hasGradientAt_repairedLowRank_of_svd_branch hM₀ hD₀ (htrunc_eq θ₀ hθ₀)
    (fun l ↦ ⟨differentiableAt_const _, (diagEntryCLM l).differentiableAt,
      differentiableAt_const _⟩) hU_M₀ hσ_M₀ hV_M₀
  let Xhat_fn : Matrix (Fin 2) (Fin 2) ℝ → TubalArray (Fin 2) (Fin 2) (Fin 2) ℝ := fun M' ↦
    ofFrontalSlices fun l ↦ Uhat_fn l M' * Matrix.diagonal (σ_fn l M') * (Uhat_fn l M')ᵀ
  have hev_obj : (fun θ ↦ (1 / 2 : ℝ) * ‖(Xhat_fn (rot2D θ)).mode3Prod (rot2D θ)ᵀ -
      diagSwitchTensor‖ ^ 2) =ᶠ[𝓝 θ₀]
      fun θ ↦ lowRankReducedObj diagSwitchTensor (rot2D θ) 1 := by
    filter_upwards [Ioo_mem_nhds hθ₀.1 hθ₀.2] with θ hθ
    have hXθ : (Xhat_fn (rot2D θ)).mode3Prod (rot2D θ)ᵀ =
        (diagSwitchTSVDM θ).truncate 1 (rot2D θ) := by
      have hdet := isUnit_det_rot2D θ
      have hMMt := (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp (rot2D_mem_orthogonalGroup θ)
      have htruncS (l : Fin 2) :
          (((diagSwitchTSVDM θ).truncateS 1).mode3Prod (rot2D θ)).frontalSlice l =
            Matrix.diagonal ![2 * Real.cos θ, 0] := by
        ext i j; change (rot2D θ *ᵥ ((diagSwitchTSVDM θ).truncateS 1).tube i j) l = _
        by_cases hc : i.1 = 0 ∧ j.1 = 0
        · have ht : ((diagSwitchTSVDM θ).truncateS 1).tube i j = (diagSwitchTSVDM θ).S.tube i j :=
            funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨hc.1.trans hc.2.symm, by omega⟩ h
          rw [ht, ← tube_mode3Prod, diagSwitchTSVDM, mode3Prod_mode3Prod, hMMt, mode3Prod_one,
            tube_apply, ofFrontalSlices_apply]
          fin_cases l <;> fin_cases i <;> fin_cases j <;> simp at hc ⊢
        · have ht : ((diagSwitchTSVDM θ).truncateS 1).tube i j = 0 :=
            funext fun _ ↦ ite_eq_right_iff.mpr fun ⟨_, _⟩ ↦ False.elim (hc ⟨by omega, by omega⟩)
          rw [ht, Matrix.mulVec_zero, Pi.zero_apply]
          fin_cases i <;> fin_cases j <;> simp at hc ⊢
      have hU_mul (l : Fin 2) : Uhat_fn l (rot2D θ) * Matrix.diagonal (σ_fn l (rot2D θ)) *
          (Uhat_fn l (rot2D θ))ᵀ =
            Matrix.of fun i j ↦ if i = l ∧ j = l then 2 * rot2D θ l l else 0 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply]
        change (∑ a : Fin 1, (∑ b : Fin 1, _) * _) = _
        fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [Uhat_fn, σ_fn]
      rw [← mode3Prod_inj hdet, mode3Prod_mode3Prod, hMMt, mode3Prod_one, TubalFullSVD.truncate_def]
      refine ext_frontalSlice fun l ↦ ?_
      rw [frontalSlice_mode3Prod_starM _ _ hdet, frontalSlice_mode3Prod_starM _ _ hdet, htruncS l]
      simp only [Xhat_fn, frontalSlice_ofFrontalSlices, hU_mul l, ← transpose_mode3Prod,
        frontalSlice_transpose, diagSwitchTSVDM, mode3Prod_mode3Prod, hMMt, mode3Prod_one]
      fin_cases l <;> (ext i j; fin_cases i <;> fin_cases j <;>
        simp [rot2D_def, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two])
    rw [hXθ, htrunc_eq θ hθ, lowRankReducedObj_def, lowRankObj_def, norm_sub_rev]
  have hd_chain : HasDerivAt
      (fun θ ↦ (1 / 2 : ℝ) * ‖(Xhat_fn (rot2D θ)).mode3Prod (rot2D θ)ᵀ - diagSwitchTensor‖ ^ 2)
      ⟪repairedLowRankEuclideanGrad diagSwitchTensor M₀ 1, deriv rot2D θ₀⟫_ℝ θ₀ := by
    have hd0 := (hasFDerivAt_matrixInnerCLM_iff_hasGradientAt.mpr hgrad_rep).comp_hasDerivAt θ₀
      (hasDerivAt_rot2D θ₀)
    erw [← (hasDerivAt_rot2D θ₀).deriv] at hd0; exact hd0
  have heucl_eq : ⟪deriv rot2D θ₀, repairedLowRankEuclideanGrad diagSwitchTensor M₀ 1⟫_ℝ =
      2 * Real.sqrt 2 := by
    rw [real_inner_comm]; exact (hd_chain.congr_of_eventuallyEq hev_obj.symm).unique hderiv
  have hriem_eq : ⟪deriv rot2D θ₀, repairedLowRankRiemannianGrad diagSwitchTensor M₀ 1⟫_ℝ =
      2 * Real.sqrt 2 := by
    rw [repairedLowRankRiemannianGrad_def, real_inner_comm,
      Matrix.inner_orthogonalRiemannianGrad_left hM₀ (deriv_rot2D_mem_stiefelTangentSubspace θ₀),
      real_inner_comm, heucl_eq]
  exact ⟨hD₀, hgap₀, hderiv, hne, hpaper0, heucl_eq, hriem_eq⟩

end TSVDMAndLowRankDerivatives

end Papers.arxiv_2406_06942
