module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Burlachenko, Peter Richtárik,
   "Unlocking FedNL: Self-Contained Compute-Optimized Implementation", arXiv:2410.08760 (v1),
   https://arxiv.org/abs/2410.08760. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2410_08760.FedNLSetup

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef

/-!
# $L_2$-Regularized Logistic Regression Oracles and FedNL Assumptions

Formalization of the $L_2$-regularized binary logistic regression objective (built directly on
`logisticLoss` and `finiteSumObj`), analytical gradient and Hessian oracles, `Real.sigmoid` reuse
identities, label-absorption invariance, Assumptions 1.1–1.2, gradient Lipschitz smoothness,
`FedNL-PP` uniform Hessian-shift invertibility, and a concrete $n = 2, d = 2$ federated
joint-satisfiability witness under standard Lean axioms.

## Main declarations

- Sigmoid & scalar logistic calculus (`§5.7`): `sigmoid_eq_exp_div`, `sigmoid_neg_eq_div`,
  `sigmoid_mul_sigmoid_neg`, `sigmoid_mul_sigmoid_neg_le`, `hasDerivAt_log_one_add_exp_neg`,
  `hasDerivAt_log_one_add_exp_neg_deriv`, `hasDerivAt_log_one_add_exp_neg_deriv2`,
  `abs_deriv_sigmoid_mul_neg_le_sharp`, `sigmoid_mul_neg_lipschitz_sharp`,
  `sigmoid_mul_neg_lipschitz`, `neg_one_div_exp_add_one_lipschitz`.
- Client logistic regression: `logisticLoss`, `logRegObj`, `logRegDesignMatrix`, `logRegGrad`,
  `logRegHessWeights`, `logRegHessian`, `hasGradientAt_logRegObj`, `gradient_logRegObj`,
  `contDiff_logRegObj`, `euclidHessian_logRegObj`, `posSemidef_logRegHessian_sub`,
  `strongConvexOn_logRegObj`, `logReg_col1_typo_discrepancy`.
- Label absorption, Hessian & gradient Lipschitzness: `logRegDesignMatrix_eq_absorbed`,
  `logRegObj_eq_absorbed`, `logRegGrad_eq_absorbed`, `logRegHessWeights_eq_absorbed`,
  `logRegHessian_eq_absorbed`, `hessianLipschitz_logRegObj`, `hessianLipschitz_logRegObj_sharp`,
  `gradient_logRegObj_lipschitz`, `gradient_logRegObj_lipschitz_of_nonneg`.
- Federation & joint-satisfiability witness: `strongConvexOn_finiteSumObj_logReg`,
  `hasHessianLipschitzConstants_logReg`, `gradient_finiteSumObj_logReg_lipschitz`,
  `armijo_backtrack_terminates_finiteSumObj_logReg`, `fedNLPPSeq_logReg_posDef`,
  `exists_nontrivial_fedNL_logReg_witness`.

## Source correspondence

Anchored to `fednl-in-practice.tex` (`arXiv:2410.08760v1`):
Section 3 (Eqs. (2)–(5)), Section 5.7, Section 5.12, and Appendix B. See `README.md`
(`Formalization Notes`) for the typographical/indexing repairs in Eqs. (3)–(5)
(`logRegDesignMatrix`, `logRegHessWeights`, `logReg_col1_typo_discrepancy`).
-/

public section
noncomputable section

namespace Papers.arxiv_2410_08760

open Filter Matrix PaperLib.Optimization.FirstOrder Set TauCeti.PDE Topology
open scoped InnerProductSpace

/-! ### Section 1: Sigmoid (`Real.sigmoid`) and Logistic Calculus Identities (§5.7, L480) -/

section SigmoidAndLogisticCalculus

/-- Exponential ratio form `Real.sigmoid z = exp z / (1 + exp z)`. -/
theorem sigmoid_eq_exp_div (z : ℝ) : Real.sigmoid z = Real.exp z / (1 + Real.exp z) := by
  rw [Real.sigmoid_def, Real.exp_neg]; have hpos := Real.exp_pos z; field_simp; ring

/-- Fraction form `Real.sigmoid (-z) = 1 / (exp z + 1)`. -/
theorem sigmoid_neg_eq_div (z : ℝ) : Real.sigmoid (-z) = 1 / (Real.exp z + 1) := by
  rw [Real.sigmoid_def, neg_neg, one_div, add_comm]

/-- Product identity `Real.sigmoid z * Real.sigmoid (-z) = exp z / (1 + exp z)^2` (§5.7, L480). -/
theorem sigmoid_mul_sigmoid_neg (z : ℝ) :
    Real.sigmoid z * Real.sigmoid (-z) = Real.exp z / (1 + Real.exp z) ^ 2 := by
  rw [sigmoid_eq_exp_div, sigmoid_neg_eq_div]; have hpos := Real.exp_pos z; field_simp; ring

/-- Global variance bound `Real.sigmoid z * Real.sigmoid (-z) ≤ 1 / 4`. -/
theorem sigmoid_mul_sigmoid_neg_le (z : ℝ) : Real.sigmoid z * Real.sigmoid (-z) ≤ 1 / 4 := by
  rw [Real.sigmoid_neg]; nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]

/-- First derivative of `z ↦ log (1 + exp (-z))` matching Eq. (3)
(`eq:grad_fi_logreg_structure`, L394). -/
theorem hasDerivAt_log_one_add_exp_neg (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Real.log (1 + Real.exp (-w))) (-1 / (Real.exp z + 1)) z := by
  convert (((hasDerivAt_neg z).exp).const_add 1).log
    (ne_of_gt (by positivity : 0 < 1 + Real.exp (-z))) using 1
  rw [Real.exp_neg]; have hpos := Real.exp_pos z; field_simp

/-- Second derivative of `z ↦ log (1 + exp (-z))` matching `eq:hessian_structure_h_k` (L404). -/
theorem hasDerivAt_log_one_add_exp_neg_deriv (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ -1 / (Real.exp w + 1)) (Real.exp z / (1 + Real.exp z) ^ 2) z := by
  have hinv := (((Real.hasDerivAt_exp z).add_const 1).fun_inv
    (ne_of_gt (by positivity : 0 < Real.exp z + 1))).fun_neg
  rw [show (fun w : ℝ ↦ -(Real.exp w + 1)⁻¹) = fun w ↦ -1 / (Real.exp w + 1) from by
    ext w; ring] at hinv
  convert hinv using 1; ring

private lemma contDiff_log_one_add_exp_neg {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun z : ℝ ↦ Real.log (1 + Real.exp (-z))) :=
  (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).log fun z ↦
    ne_of_gt (by positivity : 0 < 1 + Real.exp (-z))

/-- Third derivative identity for scalar logistic loss:
`d/dz (exp z / (1 + exp z)^2) = Real.sigmoid z * Real.sigmoid (-z) * (1 - 2 * Real.sigmoid z)`. -/
theorem hasDerivAt_log_one_add_exp_neg_deriv2 (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Real.exp w / (1 + Real.exp w) ^ 2)
      (Real.sigmoid z * Real.sigmoid (-z) * (1 - 2 * Real.sigmoid z)) z := by
  have hd := (Real.hasDerivAt_sigmoid z).fun_mul
    ((hasDerivAt_const z 1).fun_sub (Real.hasDerivAt_sigmoid z))
  rw [show (fun w : ℝ ↦ Real.sigmoid w * (1 - Real.sigmoid w)) =
      fun w ↦ Real.exp w / (1 + Real.exp w) ^ 2 from by
    ext w; rw [← Real.sigmoid_neg, sigmoid_mul_sigmoid_neg]] at hd
  convert hd using 1; rw [Real.sigmoid_neg]; ring

/-- Sharp bound on the third derivative of scalar logistic loss: `≤ 1 / (6 * √3)`. -/
theorem abs_deriv_sigmoid_mul_neg_le_sharp (z : ℝ) :
    |deriv (fun w : ℝ ↦ Real.exp w / (1 + Real.exp w) ^ 2) z| ≤ 1 / (6 * Real.sqrt 3) := by
  rw [(hasDerivAt_log_one_add_exp_neg_deriv2 z).deriv]
  set s := Real.sigmoid z; set u := 1 - 2 * s
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [Real.sigmoid_lt_one z, Real.sigmoid_pos z]
  have hid : Real.sigmoid z * Real.sigmoid (-z) * (1 - 2 * Real.sigmoid z) =
      u * (1 - u ^ 2) / 4 := by
    rw [Real.sigmoid_neg]; dsimp [s, u]; ring
  have hpoly : 0 ≤ (4 - 3 * u ^ 2) * (1 - 3 * u ^ 2) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  have hsq : (u * (1 - u ^ 2) / 4) ^ 2 ≤ (1 / (6 * Real.sqrt 3)) ^ 2 := by
    simp only [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; nlinarith
  rw [hid]; exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

/-- Rational `1 / 4` bound on the third derivative of scalar logistic loss. -/
theorem abs_deriv_sigmoid_mul_neg_le (z : ℝ) :
    |deriv (fun w : ℝ ↦ Real.exp w / (1 + Real.exp w) ^ 2) z| ≤ 1 / 4 := by
  rw [(hasDerivAt_log_one_add_exp_neg_deriv2 z).deriv]
  have h1 : |1 - 2 * Real.sigmoid z| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Real.sigmoid_lt_one z], by linarith [Real.sigmoid_pos z]⟩
  have h2 : 0 ≤ Real.sigmoid z * Real.sigmoid (-z) :=
    mul_nonneg (Real.sigmoid_pos z).le (Real.sigmoid_pos (-z)).le
  rw [abs_mul, abs_of_nonneg h2]; nlinarith [sigmoid_mul_sigmoid_neg_le z]

private lemma lipschitz_of_abs_deriv_le {g : ℝ → ℝ} {C : ℝ}
    (hd : ∀ z : ℝ, DifferentiableAt ℝ g z) (hb : ∀ z : ℝ, |deriv g z| ≤ C) (z₁ z₂ : ℝ) :
    |g z₁ - g z₂| ≤ C * |z₁ - z₂| := by
  simpa only [Real.norm_eq_abs, dist_eq_norm] using Convex.norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (s := Set.univ) (fun z _ ↦ hd z) (fun z _ ↦ by
      simpa only [Real.norm_eq_abs] using hb z) convex_univ (mem_univ z₂) (mem_univ z₁)

/-- Sharp Lipschitz bound for the second derivative of scalar logistic loss (`1 / (6√3)`). -/
theorem sigmoid_mul_neg_lipschitz_sharp (z₁ z₂ : ℝ) :
    |Real.exp z₁ / (1 + Real.exp z₁) ^ 2 - Real.exp z₂ / (1 + Real.exp z₂) ^ 2| ≤
      (1 / (6 * Real.sqrt 3)) * |z₁ - z₂| :=
  lipschitz_of_abs_deriv_le (fun z ↦ (hasDerivAt_log_one_add_exp_neg_deriv2 z).differentiableAt)
    abs_deriv_sigmoid_mul_neg_le_sharp z₁ z₂

/-- Global `1 / 4`-Lipschitz bound for the second derivative of scalar logistic loss. -/
theorem sigmoid_mul_neg_lipschitz (z₁ z₂ : ℝ) :
    |Real.exp z₁ / (1 + Real.exp z₁) ^ 2 - Real.exp z₂ / (1 + Real.exp z₂) ^ 2| ≤
      (1 / 4) * |z₁ - z₂| :=
  lipschitz_of_abs_deriv_le (fun z ↦ (hasDerivAt_log_one_add_exp_neg_deriv2 z).differentiableAt)
    abs_deriv_sigmoid_mul_neg_le z₁ z₂

/-- Global `1 / 4`-Lipschitz bound for the first derivative `-1 / (exp z + 1)`. -/
theorem neg_one_div_exp_add_one_lipschitz (z₁ z₂ : ℝ) :
    |(-1 / (Real.exp z₁ + 1)) - (-1 / (Real.exp z₂ + 1))| ≤ (1 / 4) * |z₁ - z₂| :=
  lipschitz_of_abs_deriv_le (fun z ↦ (hasDerivAt_log_one_add_exp_neg_deriv z).differentiableAt)
    (fun z ↦ by
      rw [(hasDerivAt_log_one_add_exp_neg_deriv z).deriv, ← sigmoid_mul_sigmoid_neg,
        abs_of_pos (mul_pos (Real.sigmoid_pos z) (Real.sigmoid_pos (-z)))]
      exact sigmoid_mul_sigmoid_neg_le z) z₁ z₂

end SigmoidAndLogisticCalculus

/-! ### Section 2: Client Logistic Regression Objective, Gradient, and Hessian (Eqs. 2–4) -/

section ClientLogReg

variable {m d : ℕ}

/-- Binary logistic loss `x ↦ log (1 + exp (-b * ⟪a, x⟫_ℝ))`. -/
def logisticLoss {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (b : ℝ) (x : E) : ℝ :=
  Real.log (1 + Real.exp (-b * ⟪a, x⟫_ℝ))

/-- Definitional unfolding of `logisticLoss`. -/
theorem logisticLoss_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : E) (b : ℝ) (x : E) :
    logisticLoss a b x = Real.log (1 + Real.exp (-b * ⟪a, x⟫_ℝ)) := by rfl

/-- Local $L_2$-regularized logistic regression objective built directly on
`logisticLoss` (Eq. 2, L388). -/
def logRegObj (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ j : Fin m, logisticLoss (a j) (b j) x + (lam / 2) * ‖x‖ ^ 2

theorem logRegObj_def (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) (lam : ℝ) :
    logRegObj a b lam = fun x ↦
      (m : ℝ)⁻¹ * ∑ j : Fin m, logisticLoss (a j) (b j) x +
        (lam / 2) * ‖x‖ ^ 2 := by rfl

@[simp, grind =] theorem logRegObj_apply (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logRegObj a b lam x = (m : ℝ)⁻¹ * ∑ j : Fin m,
      Real.log (1 + Real.exp (-(b j * ⟪a j, x⟫_ℝ))) + (lam / 2) * ‖x‖ ^ 2 := by
  simp only [logRegObj_def, logisticLoss_def, neg_mul]

/-- Client label-scaled design matrix `A_i = [b_{i,1} a_{i,1} ... b_{i,m} a_{i,m}]`
(Eq. 4, L405, correcting the `b_{i,2} a_{i,1}` typo). -/
def logRegDesignMatrix (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) :
    Matrix (Fin d) (Fin m) ℝ := Matrix.of fun r j ↦ b j * (a j).ofLp r

theorem logRegDesignMatrix_def (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) :
    logRegDesignMatrix a b = Matrix.of fun r j ↦ b j * (a j).ofLp r := by rfl

@[simp, grind =] theorem logRegDesignMatrix_apply (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) (r : Fin d) (j : Fin m) :
    logRegDesignMatrix a b r j = b j * (a j).ofLp r := by rfl

/-- Analytical gradient formula for `logRegObj` (Eq. 3, L394). -/
def logRegGrad (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (logRegDesignMatrix a b *ᵥ
    fun j ↦ -((m : ℝ)⁻¹ / (Real.exp (b j * ⟪a j, x⟫_ℝ) + 1))) + lam • x

theorem logRegGrad_def (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) (lam : ℝ) :
    logRegGrad a b lam = fun x ↦ WithLp.toLp 2 (logRegDesignMatrix a b *ᵥ
      fun j ↦ -((m : ℝ)⁻¹ / (Real.exp (b j * ⟪a j, x⟫_ℝ) + 1))) + lam • x := by rfl

@[simp, grind =] theorem logRegGrad_apply (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logRegGrad a b lam x = WithLp.toLp 2 (logRegDesignMatrix a b *ᵥ
      fun j ↦ -((m : ℝ)⁻¹ / (Real.exp (b j * ⟪a j, x⟫_ℝ) + 1))) + lam • x := by rfl

/-- Diagonal Hessian weights `h_j` for `logRegObj` (`eq:hessian_structure_h_k`, L404). -/
def logRegHessWeights (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin m) : ℝ :=
  (m : ℝ)⁻¹ * (Real.exp (b j * ⟪a j, x⟫_ℝ) / (1 + Real.exp (b j * ⟪a j, x⟫_ℝ)) ^ 2)

theorem logRegHessWeights_def (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) :
    logRegHessWeights a b = fun x j ↦ (m : ℝ)⁻¹ *
      (Real.exp (b j * ⟪a j, x⟫_ℝ) / (1 + Real.exp (b j * ⟪a j, x⟫_ℝ)) ^ 2) := by rfl

@[simp, grind =] theorem logRegHessWeights_apply (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    logRegHessWeights a b x j = (m : ℝ)⁻¹ *
      (Real.exp (b j * ⟪a j, x⟫_ℝ) / (1 + Real.exp (b j * ⟪a j, x⟫_ℝ)) ^ 2) := by rfl

/-- Analytical Hessian matrix `A_i diag(h) A_iᵀ + λ I` (Eq. 4, L399). -/
def logRegHessian (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  logRegDesignMatrix a b * Matrix.diagonal (logRegHessWeights a b x) *
    (logRegDesignMatrix a b)ᵀ + lam • (1 : Matrix (Fin d) (Fin d) ℝ)

theorem logRegHessian_def (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) (lam : ℝ) :
    logRegHessian a b lam = fun x ↦ logRegDesignMatrix a b *
      Matrix.diagonal (logRegHessWeights a b x) * (logRegDesignMatrix a b)ᵀ +
        lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

@[simp, grind =] theorem logRegHessian_apply (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logRegHessian a b lam x = logRegDesignMatrix a b *
      Matrix.diagonal (logRegHessWeights a b x) * (logRegDesignMatrix a b)ᵀ +
        lam • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

private lemma logRegGrad_eq_sum (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logRegGrad a b lam x = (m : ℝ)⁻¹ • ∑ j : Fin m,
      (-1 / (Real.exp (b j * ⟪a j, x⟫_ℝ) + 1)) • (b j • a j) + lam • x := by
  ext r; simp only [logRegGrad_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, logRegDesignMatrix_apply]
  rw [show (∑ j : Fin m, (-1 / (Real.exp (b j * ⟪a j, x⟫_ℝ) + 1)) • (b j • a j)).ofLp r =
    ∑ j : Fin m, (-1 / (Real.exp (b j * ⟪a j, x⟫_ℝ) + 1)) * (b j * (a j).ofLp r) by simp,
    Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma hasFDerivAt_margin (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ b * ⟪a, y⟫_ℝ) (innerSL ℝ (b • a)) x := by
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ b * ⟪a, y⟫_ℝ) =
    (innerSL ℝ (b • a) : EuclideanSpace ℝ (Fin d) → ℝ) by ext y; simp [innerSL_apply_apply]]
  exact (innerSL ℝ (b • a)).hasFDerivAt

private lemma hasFDerivAt_half_norm_sq_local (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2)
      (innerSL ℝ x) x := by
  have hL : (1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ _)) =
      innerSL ℝ x := by ext v; simp [two_smul]; ring
  exact hL ▸ ((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)

/-- Analytical gradient theorem for `logRegObj` (`eq:grad_fi_logreg_structure`, L394). -/
theorem hasGradientAt_logRegObj (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (logRegObj a b lam) (logRegGrad a b lam x) x := by
  have hsum : HasFDerivAt
      (fun y ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, Real.log (1 + Real.exp (-(b j * ⟪a j, y⟫_ℝ))))
      ((m : ℝ)⁻¹ • ∑ j : Fin m,
        (-1 / (Real.exp (b j * ⟪a j, x⟫_ℝ) + 1)) • innerSL ℝ (b j • a j)) x :=
    (HasFDerivAt.fun_sum fun j _ ↦ HasDerivAt.comp_hasFDerivAt
      (h₂ := fun w : ℝ ↦ Real.log (1 + Real.exp (-w))) x
      (hasDerivAt_log_one_add_exp_neg (b j * ⟪a j, x⟫_ℝ))
      (hasFDerivAt_margin (a j) (b j) x)).const_mul (m : ℝ)⁻¹
  have hreg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖y‖ ^ 2)
      (lam • innerSL ℝ x) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖y‖ ^ 2) =
      fun y ↦ lam * ((1 / 2 : ℝ) * ‖y‖ ^ 2) by ext y; ring]
    exact (hasFDerivAt_half_norm_sq_local x).const_mul lam
  rw [show logRegObj a b lam = fun y ↦ (m : ℝ)⁻¹ * ∑ j : Fin m,
      Real.log (1 + Real.exp (-(b j * ⟪a j, y⟫_ℝ))) + (lam / 2) * ‖y‖ ^ 2 from
    funext (logRegObj_apply a b lam)]
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_
  convert hsum.fun_add hreg using 1
  ext v; rw [logRegGrad_eq_sum]; simp [innerSL_apply_apply, map_sum, map_smul]

/-- `gradient` equality for `logRegObj`. -/
theorem gradient_logRegObj (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (logRegObj a b lam) x = logRegGrad a b lam x :=
  (hasGradientAt_logRegObj a b lam x).gradient

/-- Second-order smoothness of `logRegObj` for all `m`, `d`, `a`, `b`, `lam`. -/
theorem contDiff_logRegObj (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) : ContDiff ℝ 2 (logRegObj a b lam) := by
  rw [show logRegObj a b lam = fun y ↦ (m : ℝ)⁻¹ * ∑ j : Fin m,
      Real.log (1 + Real.exp (-(b j * ⟪a j, y⟫_ℝ))) + (lam / 2) * ‖y‖ ^ 2 from
    funext (logRegObj_apply a b lam)]
  refine (contDiff_const.mul (ContDiff.sum fun j _ ↦ contDiff_log_one_add_exp_neg.comp ?_)).add
    (contDiff_const.mul ((contDiff_id (𝕜 := ℝ)).norm_sq ℝ))
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ b j * ⟪a j, y⟫_ℝ) =
    (innerSL ℝ (b j • a j) : EuclideanSpace ℝ (Fin d) → ℝ) by ext y; simp [innerSL_apply_apply]]
  exact (innerSL ℝ (b j • a j)).contDiff

/-- Exact analytical Hessian of `logRegObj` (`eq:hessian_fi_logreg_structure`, L399). -/
theorem euclidHessian_logRegObj (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidHessian (logRegObj a b lam) x = logRegHessian a b lam x := by
  have hf : ∀ y, fderiv ℝ (logRegObj a b lam) y = innerSL ℝ (logRegGrad a b lam y) := fun y ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_logRegObj a b lam y)).fderiv
  ext r s; rw [euclidHessian_apply]
  have hfun : (fun y ↦ fderiv ℝ (logRegObj a b lam) y (EuclideanSpace.single s 1)) =
      fun y ↦ (∑ j : Fin m, (b j * (a j).ofLp s * (m : ℝ)⁻¹) *
        (-1 / (Real.exp (b j * ⟪a j, y⟫_ℝ) + 1))) +
        lam * ⟪EuclideanSpace.single s (1 : ℝ), y⟫_ℝ := by
    ext y
    rw [hf y, innerSL_apply_apply, logRegGrad_eq_sum, inner_add_left, inner_smul_left,
      inner_smul_left, sum_inner]
    simp only [Finset.mul_sum, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right,
      EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hterm : ∀ j : Fin m, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (b j * (a j).ofLp s * (m : ℝ)⁻¹) *
        (-1 / (Real.exp (b j * ⟪a j, y⟫_ℝ) + 1)))
      ((b j * (a j).ofLp s * (m : ℝ)⁻¹) •
        ((Real.exp (b j * ⟪a j, x⟫_ℝ) / (1 + Real.exp (b j * ⟪a j, x⟫_ℝ)) ^ 2) •
          innerSL ℝ (b j • a j))) x := fun j ↦
    (HasDerivAt.comp_hasFDerivAt (h₂ := fun w ↦ -1 / (Real.exp w + 1)) x
      (hasDerivAt_log_one_add_exp_neg_deriv (b j * ⟪a j, x⟫_ℝ))
      (hasFDerivAt_margin (a j) (b j) x)).const_mul _
  have htot := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).fun_add
    (hasFDerivAt_margin (EuclideanSpace.single s (1 : ℝ)) lam x)
  rw [← hfun] at htot; rw [htot.fderiv]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_single_right, conj_trivial,
    PiLp.smul_apply, logRegHessian_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, logRegDesignMatrix_apply,
    logRegHessWeights_apply, Matrix.smul_apply, Matrix.one_apply]
  have hdiag : ∀ j : Fin m, (∑ k : Fin m, (b k * (a k).ofLp r) *
      (if k = j then (m : ℝ)⁻¹ * (Real.exp (b k * ⟪a k, x⟫_ℝ) /
        (1 + Real.exp (b k * ⟪a k, x⟫_ℝ)) ^ 2) else 0)) =
      (b j * (a j).ofLp r) * ((m : ℝ)⁻¹ * (Real.exp (b j * ⟪a j, x⟫_ℝ) /
        (1 + Real.exp (b j * ⟪a j, x⟫_ℝ)) ^ 2)) := fun j ↦ by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
  simp_rw [hdiag]; congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  · by_cases hrs : r = s <;> simp [hrs]

/-- Positive semidefiniteness of `∇² logRegObj - λ I` for ALL `m`, `d`, `lam` (no `1 ≤ m` or
`0 ≤ lam` assumption needed). -/
theorem posSemidef_logRegHessian_sub (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (logRegHessian a b lam x - lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  rw [logRegHessian_apply, add_sub_cancel_right]
  have hdiag : (Matrix.diagonal (logRegHessWeights a b x)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun j ↦ by rw [logRegHessWeights_apply]; positivity
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.mul_mul_conjTranspose_same (logRegDesignMatrix a b)

/-- `logRegObj a b lam` is `lam`-strongly convex on `ℝ^d` (`StrongConvexOn Set.univ lam`) for
ALL `m`, `d`, `lam`. -/
theorem strongConvexOn_logRegObj (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) : StrongConvexOn Set.univ lam (logRegObj a b lam) :=
  (strongConvexOn_iff_hessian_sub_posSemidef (contDiff_logRegObj a b lam)).mpr fun x ↦ by
    rw [euclidHessian_logRegObj]; exact posSemidef_logRegHessian_sub a b lam x

/-- Concrete `m = 2`, `d = 2` counterexample showing that setting column `1` of `A_i` to
`b 1 • a 0` (the literal `b_{i,2} a_{i,1}` display typo in `fednl-in-practice.tex:405`)
disagrees with both `gradient (logRegObj a b lam) x` and `euclidHessian (logRegObj a b lam) x`. -/
theorem logReg_col1_typo_discrepancy :
    let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    let b : Fin 2 → ℝ := ![1, 1]
    let lam : ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := 0
    let aTypo : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun r j ↦ if j = 1 then b 1 * (a 0).ofLp r else b j * (a j).ofLp r
    let gradTypo : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (aTypo *ᵥ
      fun j ↦ -((2 : ℝ)⁻¹ / (Real.exp (b j * ⟪a j, x⟫_ℝ) + 1))) + lam • x
    let hessTypo : Matrix (Fin 2) (Fin 2) ℝ :=
      aTypo * Matrix.diagonal (logRegHessWeights a b x) * aTypoᵀ +
        lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    gradTypo ≠ gradient (logRegObj a b lam) x ∧
      hessTypo ≠ euclidHessian (logRegObj a b lam) x := by
  dsimp only
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let b : Fin 2 → ℝ := ![1, 1]
  let lam : ℝ := 1
  let x : EuclideanSpace ℝ (Fin 2) := 0
  let aTypo : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r j ↦ if j = 1 then b 1 * (a 0).ofLp r else b j * (a j).ofLp r
  let gradTypo : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (aTypo *ᵥ
    fun j ↦ -((2 : ℝ)⁻¹ / (Real.exp (b j * ⟪a j, x⟫_ℝ) + 1))) + lam • x
  let hessTypo : Matrix (Fin 2) (Fin 2) ℝ :=
    aTypo * Matrix.diagonal (logRegHessWeights a b x) * aTypoᵀ +
      lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  refine ⟨fun hg ↦ ?_, fun hh ↦ ?_⟩
  · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    rw [gradient_logRegObj] at h1
    simp [logRegGrad_apply, logRegDesignMatrix_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] at h1
  · have h11 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hh
    rw [euclidHessian_logRegObj] at h11
    simp [logRegHessian_apply, logRegDesignMatrix_apply, logRegHessWeights_apply,
      Matrix.mul_apply, Fin.sum_univ_two] at h11

end ClientLogReg

/-! ### Section 3: Label Absorption, Hessian Frobenius Lipschitz, and Smoothness -/

section LogRegProperties

variable {m d : ℕ}

/-- Label absorption in the design matrix (Section 5.12, L518). -/
theorem logRegDesignMatrix_eq_absorbed (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ) :
    logRegDesignMatrix a b = logRegDesignMatrix (fun j ↦ b j • a j) (fun _ ↦ 1) := by
  ext r j; simp [logRegDesignMatrix_apply]

/-- Label absorption invariance of `logRegObj` (Section 5.12, L518). -/
theorem logRegObj_eq_absorbed (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logRegObj a b lam x = logRegObj (fun j ↦ b j • a j) (fun _ ↦ 1) lam x := by
  simp [logRegObj_apply, real_inner_smul_left]

/-- Label absorption invariance of `logRegGrad` (Section 5.12, L518). -/
theorem logRegGrad_eq_absorbed (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logRegGrad a b lam x = logRegGrad (fun j ↦ b j • a j) (fun _ ↦ 1) lam x := by
  simp [logRegGrad_apply, ← logRegDesignMatrix_eq_absorbed, real_inner_smul_left]

/-- Label absorption invariance of `logRegHessWeights` (Section 5.12, L518). -/
theorem logRegHessWeights_eq_absorbed (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    logRegHessWeights a b x = logRegHessWeights (fun j ↦ b j • a j) (fun _ ↦ 1) x := by
  ext j; simp [logRegHessWeights_apply, real_inner_smul_left]

/-- Label absorption invariance of `logRegHessian` (Section 5.12, L518). -/
theorem logRegHessian_eq_absorbed (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logRegHessian a b lam x = logRegHessian (fun j ↦ b j • a j) (fun _ ↦ 1) lam x := by
  simp [logRegHessian_apply, ← logRegDesignMatrix_eq_absorbed, ← logRegHessWeights_eq_absorbed]

section
open scoped Matrix.Norms.Frobenius

private lemma norm_vecMulVec_self (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.vecMulVec v.ofLp v.ofLp‖ = ‖v‖ ^ 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    EuclideanSpace.norm_sq_eq]
  simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs, ← sq, mul_pow]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]

private lemma logRegHessian_sub_eq_sum (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    logRegHessian a b lam x - logRegHessian a b lam y =
      ∑ j : Fin m, (logRegHessWeights a b x j - logRegHessWeights a b y j) •
        Matrix.vecMulVec (b j • a j).ofLp (b j • a j).ofLp := by
  ext r s
  simp only [Matrix.sub_apply, logRegHessian_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.transpose_apply, logRegDesignMatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.sum_apply, Matrix.vecMulVec_apply, PiLp.smul_apply]
  have hcollapse : ∀ z : EuclideanSpace ℝ (Fin d),
      (∑ j : Fin m, (∑ k : Fin m, (b k * (a k).ofLp r) *
        (if k = j then logRegHessWeights a b z k else 0)) * (b j * (a j).ofLp s)) =
      ∑ j : Fin m, logRegHessWeights a b z j * ((b j * (a j).ofLp r) * (b j * (a j).ofLp s)) :=
    fun z ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp; ring
  rw [hcollapse x, hcollapse y, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change _ = (logRegHessWeights a b x j - logRegHessWeights a b y j) *
    ((b j * (a j).ofLp r) * (b j * (a j).ofLp s)); ring

private lemma abs_margin_sub_le (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |b * ⟪a, x⟫_ℝ - b * ⟪a, y⟫_ℝ| ≤ ‖b • a‖ * ‖x - y‖ := by
  rw [show b * ⟪a, x⟫_ℝ - b * ⟪a, y⟫_ℝ = ⟪b • a, x - y⟫_ℝ by
    rw [real_inner_smul_left, inner_sub_right]; ring]
  exact abs_real_inner_le_norm _ _

private lemma hessianLipschitz_logRegObj_of_bound (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) (lam : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hLip : ∀ z₁ z₂ : ℝ,
      |Real.exp z₁ / (1 + Real.exp z₁) ^ 2 - Real.exp z₂ / (1 + Real.exp z₂) ^ 2| ≤
        C * |z₁ - z₂|) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖euclidHessian (logRegObj a b lam) x - euclidHessian (logRegObj a b lam) y‖ ≤
      (C * (m : ℝ)⁻¹ * ∑ j : Fin m, ‖b j • a j‖ ^ 3) * ‖x - y‖ := by
  rw [euclidHessian_logRegObj, euclidHessian_logRegObj, logRegHessian_sub_eq_sum]
  refine (norm_sum_le Finset.univ _).trans ?_
  calc ∑ j : Fin m,
        ‖(logRegHessWeights a b x j - logRegHessWeights a b y j) •
          Matrix.vecMulVec (b j • a j).ofLp (b j • a j).ofLp‖
      = ∑ j : Fin m, |logRegHessWeights a b x j - logRegHessWeights a b y j| * ‖b j • a j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, norm_vecMulVec_self]
    _ ≤ ∑ j : Fin m, (C * (m : ℝ)⁻¹ * ‖b j • a j‖ ^ 3) * ‖x - y‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hdiff : logRegHessWeights a b x j - logRegHessWeights a b y j =
            (m : ℝ)⁻¹ * (Real.exp (b j * ⟪a j, x⟫_ℝ) / (1 + Real.exp (b j * ⟪a j, x⟫_ℝ)) ^ 2 -
              Real.exp (b j * ⟪a j, y⟫_ℝ) / (1 + Real.exp (b j * ⟪a j, y⟫_ℝ)) ^ 2) := by
          simp only [logRegHessWeights_apply]; ring
        rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)]
        have h1 := (hLip (b j * ⟪a j, x⟫_ℝ) (b j * ⟪a j, y⟫_ℝ)).trans
          (mul_le_mul_of_nonneg_left (abs_margin_sub_le (a j) (b j) x y) hC)
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
          (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)) (sq_nonneg ‖b j • a j‖)).trans_eq (by ring)
    _ = (C * (m : ℝ)⁻¹ * ∑ j : Fin m, ‖b j • a j‖ ^ 3) * ‖x - y‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Sharp global Frobenius Hessian Lipschitz bound for `logRegObj` with constant `1 / (6√3)`. -/
theorem hessianLipschitz_logRegObj_sharp (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) (lam : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖euclidHessian (logRegObj a b lam) x - euclidHessian (logRegObj a b lam) y‖ ≤
      ((6 * Real.sqrt 3 * m : ℝ)⁻¹ * ∑ j : Fin m, ‖b j • a j‖ ^ 3) * ‖x - y‖ := by
  refine (hessianLipschitz_logRegObj_of_bound a b lam
    (by positivity : (0 : ℝ) ≤ 1 / (6 * Real.sqrt 3)) sigmoid_mul_neg_lipschitz_sharp x y
    ).trans_eq ?_
  simp only [one_div, mul_inv]

/-- Global Frobenius Hessian Lipschitz bound for `logRegObj` with rational constant `1 / 4`. -/
theorem hessianLipschitz_logRegObj (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖euclidHessian (logRegObj a b lam) x - euclidHessian (logRegObj a b lam) y‖ ≤
      ((4 * m : ℝ)⁻¹ * ∑ j : Fin m, ‖b j • a j‖ ^ 3) * ‖x - y‖ := by
  refine (hessianLipschitz_logRegObj_of_bound a b lam
    (by norm_num : (0 : ℝ) ≤ 1 / 4) sigmoid_mul_neg_lipschitz x y).trans_eq ?_
  simp only [one_div, mul_inv]

end

/-- Global gradient Lipschitz smoothness bound for `logRegObj` (arbitrary `lam : ℝ`). -/
theorem gradient_logRegObj_lipschitz (a : Fin m → EuclideanSpace ℝ (Fin d)) (b : Fin m → ℝ)
    (lam : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (logRegObj a b lam) x - gradient (logRegObj a b lam) y‖ ≤
      (|lam| + (4 * m : ℝ)⁻¹ * ∑ j : Fin m, ‖b j • a j‖ ^ 2) * ‖x - y‖ := by
  rw [gradient_logRegObj, gradient_logRegObj, logRegGrad_eq_sum, logRegGrad_eq_sum]
  have hsplit :
      ((m : ℝ)⁻¹ • ∑ j : Fin m, (-1 / (Real.exp (b j * ⟪a j, x⟫_ℝ) + 1)) • (b j • a j) +
        lam • x) -
      ((m : ℝ)⁻¹ • ∑ j : Fin m, (-1 / (Real.exp (b j * ⟪a j, y⟫_ℝ) + 1)) • (b j • a j) +
        lam • y) =
      (∑ j : Fin m, ((m : ℝ)⁻¹ * ((-1 / (Real.exp (b j * ⟪a j, x⟫_ℝ) + 1)) -
        (-1 / (Real.exp (b j * ⟪a j, y⟫_ℝ) + 1)))) • (b j • a j)) + lam • (x - y) := by
    rw [add_sub_add_comm, ← smul_sub, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine congr_arg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (smul_sub lam x y).symm
    rw [← sub_smul, smul_smul]
  rw [hsplit]; refine (norm_add_le _ _).trans ?_
  have hsum : ‖∑ j : Fin m, ((m : ℝ)⁻¹ * ((-1 / (Real.exp (b j * ⟪a j, x⟫_ℝ) + 1)) -
      (-1 / (Real.exp (b j * ⟪a j, y⟫_ℝ) + 1)))) • (b j • a j)‖ ≤
      ((4 * m : ℝ)⁻¹ * ∑ j : Fin m, ‖b j • a j‖ ^ 2) * ‖x - y‖ := by
    refine (norm_sum_le Finset.univ _).trans ?_
    calc ∑ j : Fin m, ‖((m : ℝ)⁻¹ * ((-1 / (Real.exp (b j * ⟪a j, x⟫_ℝ) + 1)) -
          (-1 / (Real.exp (b j * ⟪a j, y⟫_ℝ) + 1)))) • (b j • a j)‖
        ≤ ∑ j : Fin m, ((4 * m : ℝ)⁻¹ * ‖b j • a j‖ ^ 2) * ‖x - y‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)]
          have h1 := (neg_one_div_exp_add_one_lipschitz (b j * ⟪a j, x⟫_ℝ)
            (b j * ⟪a j, y⟫_ℝ)).trans
            (mul_le_mul_of_nonneg_left (abs_margin_sub_le (a j) (b j) x y) (by norm_num))
          refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
            (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)) (norm_nonneg (b j • a j))).trans_eq ?_
          rw [show (4 * m : ℝ)⁻¹ = (m : ℝ)⁻¹ * (1 / 4) by rw [one_div, mul_inv, mul_comm]]; ring
      _ = ((4 * m : ℝ)⁻¹ * ∑ j : Fin m, ‖b j • a j‖ ^ 2) * ‖x - y‖ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [norm_smul, Real.norm_eq_abs]; linarith

/-- Global gradient Lipschitz smoothness bound for `logRegObj` when `0 ≤ lam`. -/
theorem gradient_logRegObj_lipschitz_of_nonneg (a : Fin m → EuclideanSpace ℝ (Fin d))
    (b : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (logRegObj a b lam) x - gradient (logRegObj a b lam) y‖ ≤
      (lam + (4 * m : ℝ)⁻¹ * ∑ j : Fin m, ‖b j • a j‖ ^ 2) * ‖x - y‖ := by
  simpa only [abs_of_nonneg hlam] using gradient_logRegObj_lipschitz a b lam x y

end LogRegProperties

/-! ### Section 4: Federated Finite-Sum Logistic Regression and Witness -/

section FederatedLogReg

open scoped Matrix.Norms.Frobenius NNReal

variable {n d : ℕ}

/-- Strong convexity (`StrongConvexOn Set.univ lam`) of the federated finite sum
`finiteSumObj (fun i ↦ logRegObj (a i) (b i) lam)` for `1 ≤ n` (Assumption 1.1). -/
theorem strongConvexOn_finiteSumObj_logReg (hn : 1 ≤ n) {m : Fin n → ℕ}
    (a : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d)) (b : ∀ i : Fin n, Fin (m i) → ℝ)
    (lam : ℝ) :
    StrongConvexOn Set.univ lam (finiteSumObj fun i ↦ logRegObj (a i) (b i) lam) :=
  strongConvexOn_finiteSumObj_const hn fun i ↦ strongConvexOn_logRegObj (a i) (b i) lam

/-- Assumption 2 (`asm:2`) for any federated logistic regression problem using the tight
per-client maximum Frobenius Hessian Lipschitz bound. -/
theorem hasHessianLipschitzConstants_logReg {m : Fin n → ℕ}
    (a : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d)) (b : ∀ i : Fin n, Fin (m i) → ℝ)
    (lam : ℝ) :
    let LF : ℝ := ((Finset.univ.sup fun i : Fin n ↦
      Real.toNNReal ((4 * (m i : ℝ))⁻¹ * ∑ j : Fin (m i), ‖b i j • a i j‖ ^ 3) : ℝ≥0) : ℝ)
    HasHessianLipschitzConstants (fun i ↦ logRegObj (a i) (b i) lam) LF LF LF := by
  intro LF
  refine hasHessianLipschitzConstants_of_frob (NNReal.coe_nonneg _)
    (fun i ↦ contDiff_logRegObj (a i) (b i) lam) fun i x y ↦ ?_
  let g : Fin n → ℝ≥0 := fun k ↦
    Real.toNNReal ((4 * (m k : ℝ))⁻¹ * ∑ j : Fin (m k), ‖b k j • a k j‖ ^ 3)
  have hle : (4 * (m i : ℝ))⁻¹ * ∑ j : Fin (m i), ‖b i j • a i j‖ ^ 3 ≤ LF := by
    have hnn : (0 : ℝ) ≤ (4 * (m i : ℝ))⁻¹ * ∑ j : Fin (m i), ‖b i j • a i j‖ ^ 3 := by
      positivity
    rw [← Real.coe_toNNReal _ hnn]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := g) (Finset.mem_univ i))
  exact (hessianLipschitz_logRegObj (a i) (b i) lam x y).trans
    (mul_le_mul_of_nonneg_right hle (norm_nonneg (x - y)))

/-- Gradient Lipschitz smoothness for federated finite-sum logistic regression. -/
theorem gradient_finiteSumObj_logReg_lipschitz {m : Fin n → ℕ}
    (a : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d)) (b : ∀ i : Fin n, Fin (m i) → ℝ)
    (lam : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (finiteSumObj fun i ↦ logRegObj (a i) (b i) lam) x -
      gradient (finiteSumObj fun i ↦ logRegObj (a i) (b i) lam) y‖ ≤
      (|lam| + (n : ℝ)⁻¹ * ∑ i : Fin n, (4 * (m i : ℝ))⁻¹ *
        ∑ j : Fin (m i), ‖b i j • a i j‖ ^ 2) * ‖x - y‖ := by
  have hdiff : ∀ (i : Fin n) (z : EuclideanSpace ℝ (Fin d)),
      DifferentiableAt ℝ (logRegObj (a i) (b i) lam) z := fun i z ↦
    (hasGradientAt_logRegObj (a i) (b i) lam z).differentiableAt
  rw [gradient_finiteSumObj (fun i ↦ hdiff i x), gradient_finiteSumObj (fun i ↦ hdiff i y),
    ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ _).trans (Finset.sum_le_sum
    fun i _ ↦ gradient_logRegObj_lipschitz (a i) (b i) lam x y)) (by positivity)).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← mul_assoc, show (n : ℝ)⁻¹ * ((n : ℝ) * |lam| + ∑ i : Fin n, (4 * (m i : ℝ))⁻¹ *
      ∑ j : Fin (m i), ‖b i j • a i j‖ ^ 2) * ‖x - y‖ =
      ((n : ℝ)⁻¹ * (n : ℝ) * |lam| + (n : ℝ)⁻¹ * ∑ i : Fin n, (4 * (m i : ℝ))⁻¹ *
        ∑ j : Fin (m i), ‖b i j • a i j‖ ^ 2) * ‖x - y‖ by ring]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (x - y))
  have hn1 : (n : ℝ)⁻¹ * (n : ℝ) ≤ 1 := by
    by_cases hn0 : (n : ℝ) = 0 <;> simp [hn0]
  nlinarith [abs_nonneg lam]

/-- Armijo backtracking termination (`alg:FedNL-LS`) on federated logistic regression. -/
theorem armijo_backtrack_terminates_finiteSumObj_logReg {m : Fin n → ℕ}
    (a : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d)) (b : ∀ i : Fin n, Fin (m i) → ℝ)
    (lam : ℝ) {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsHermitian)
    {μ c γ : ℝ} (hμ : 0 < μ) (hc₀ : 0 < c) (hc₁ : c ≤ 1 / 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {x : EuclideanSpace ℝ (Fin d)}
    (hgrad : gradient (finiteSumObj fun i ↦ logRegObj (a i) (b i) lam) x ≠ 0) :
    ∃ s : ℕ, Optimization.SatisfiesArmijo
      (fun t : ℝ ↦ finiteSumObj (fun i ↦ logRegObj (a i) (b i) lam)
        (x + t • fedNLLSDir μ (finiteSumObj fun i ↦ logRegObj (a i) (b i) lam) x hH))
      c (γ ^ s) :=
  armijo_backtrack_terminates
    (contDiff_finiteSumObj fun i ↦ (contDiff_logRegObj (a i) (b i) lam).of_le (by norm_num))
    (gradient_finiteSumObj_logReg_lipschitz a b lam) hH hμ hc₀ hc₁ hγ₀ hγ₁ hgrad

/-- Uniform `FedNL-PP` positive definiteness and invertibility (`H^k + l^k I ≻ 0`, `IsUnit`)
along every round `k : ℕ` on strongly convex federated logistic regression (`1 ≤ n`,
`0 < lam`). -/
theorem fedNLPPSeq_logReg_posDef (hn : 1 ≤ n) {m : Fin n → ℕ}
    (a : ∀ i : Fin n, Fin (m i) → EuclideanSpace ℝ (Fin d)) (b : ∀ i : Fin n, Fin (m i) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (α : ℝ)
    (C : ℕ → Fin n → Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (S : ℕ → Finset (Fin n)) (x0 : EuclideanSpace ℝ (Fin d))
    {H0 : Fin n → Matrix (Fin d) (Fin d) ℝ} (hH0 : ∀ i : Fin n, (H0 i).IsHermitian)
    (hC : ∀ (k : ℕ) (i : Fin n) (M : Matrix (Fin d) (Fin d) ℝ),
      M.IsHermitian → (C k i M).IsHermitian) (k : ℕ) :
    let f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i ↦ logRegObj (a i) (b i) lam
    let st := fedNLPPSeq f α C S (fedNLPPInit f x0 H0) k
    st.HasServerInvariants ∧ st.HasLocalHessianInvariants f ∧
      (st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ) -
          lam • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef ∧
        (st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef ∧
        IsUnit (st.HServer + st.lServer • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
  fedNLPPSeq_posDef_hessShift (fun i ↦ logRegObj (a i) (b i) lam) α C S hn
    (fun i ↦ contDiff_logRegObj (a i) (b i) lam) hlam
    (fun i ↦ strongConvexOn_logRegObj (a i) (b i) lam) x0 hH0 hC k

/-- Concrete non-degenerate federated joint-satisfiability witness (`n = 2`, `d = 2`, `λ = 1/10`)
simultaneously certifying Assumption 1 (`asm:1`), sharp Assumption 2 (`asm:2`), Option 2(b)
positivity (`alg:FedNL`), `FedNLStep` transitions for both `.eigenClamp` and `.frobShift`,
`FedNLLSStep` transition with Armijo backtracking (`alg:FedNL-LS`), `FedNLPPTransition`, and
uniform `FedNL-PP` server/local invariants plus matrix invertibility across all rounds `k : ℕ`
(`alg:FedNL-PP`). -/
theorem exists_nontrivial_fedNL_logReg_witness :
    ∃ (a : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2)) (b : Fin 2 → Fin 1 → ℝ)
      (x0 : EuclideanSpace ℝ (Fin 2)) (H0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ),
      let lam : ℝ := 1 / 10
      let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i ↦ logRegObj (a i) (b i) lam
      let H : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • ∑ i : Fin 2, H0 i
      let l : ℝ := (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖H0 i - euclidHessian (f i) x0‖
      let init : FedNLIterate 2 2 := ⟨x0, H0, H⟩
      (∀ i : Fin 2, (H0 i).IsHermitian) ∧ (∀ i j, a i j ≠ 0 ∧ b i j ≠ 0) ∧
      gradient (finiteSumObj f) x0 ≠ 0 ∧
      StrongConvexOn Set.univ lam (finiteSumObj f) ∧
      HasHessianLipschitzConstants f (1 / 4) (1 / 4) (1 / 4) ∧
      ((H + l • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
          lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef ∧
        (H + l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
        IsUnit (H + l • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      (∃ nextClamp : FedNLIterate 2 2,
        FedNLStep f 1 (fun _ M ↦ M) (.eigenClamp lam) init nextClamp) ∧
      (∃ nextShift : FedNLIterate 2 2,
        FedNLStep f 1 (fun _ M ↦ M) .frobShift init nextShift) ∧
      (∃ nextLS : FedNLIterate 2 2,
        FedNLLSStep f 1 lam (1 / 4) (1 / 2) (fun _ M ↦ M) init nextLS) ∧
      (∃ nextPP : FedNLPPIterate 2 2,
        FedNLPPTransition f 1 1 (fun _ M ↦ M) {0} (fedNLPPInit f x0 H0) nextPP) ∧
      (∀ (α : ℝ)
        (C : ℕ → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ),
        (∀ k i M, M.IsHermitian → (C k i M).IsHermitian) →
        ∀ (S : ℕ → Finset (Fin 2)) (k : ℕ),
        let st := fedNLPPSeq f α C S (fedNLPPInit f x0 H0) k
        st.HasServerInvariants ∧ st.HasLocalHessianInvariants f ∧
          (st.HServer + st.lServer • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
          IsUnit (st.HServer + st.lServer • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  let a : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    ![fun _ ↦ WithLp.toLp 2 ![1, 0], fun _ ↦ WithLp.toLp 2 ![0, 1]]
  let b : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ -1]
  let x0 : EuclideanSpace ℝ (Fin 2) := 0
  let H0 : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![1, (2 : ℝ) • 1]
  have hH0 : ∀ i : Fin 2, (H0 i).IsHermitian := fun i ↦ by
    fin_cases i; · exact Matrix.isHermitian_one
    exact Matrix.isHermitian_one.smul (star_trivial (2 : ℝ))
  let lam : ℝ := 1 / 10
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i ↦ logRegObj (a i) (b i) lam
  let H : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • ∑ i : Fin 2, H0 i
  let init : FedNLIterate 2 2 := ⟨x0, H0, H⟩
  have hf : ∀ i : Fin 2, ContDiff ℝ 2 (f i) := fun i ↦ contDiff_logRegObj (a i) (b i) lam
  have hnondeg : ∀ i j, a i j ≠ 0 ∧ b i j ≠ 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> refine ⟨fun h0 ↦ ?_, by norm_num [b]⟩
    · have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [a] at h
    · have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0; simp [a] at h
  have hgrad_ne : gradient (finiteSumObj f) x0 ≠ 0 := fun h0 ↦ by
    have hg := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [gradient_finiteSumObj
      fun i ↦ (hasGradientAt_logRegObj (a i) (b i) lam x0).differentiableAt] at hg
    dsimp only [f] at hg
    simp only [Fin.sum_univ_two, gradient_logRegObj, logRegGrad_eq_sum, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one, inv_one, smul_zero, add_zero, x0,
      inner_zero_right, mul_zero, Real.exp_zero, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply,
      smul_eq_mul, a, b] at hg
    norm_num at hg
  have hsc : StrongConvexOn Set.univ lam (finiteSumObj f) :=
    strongConvexOn_finiteSumObj_logReg (by decide) a b lam
  have hhess : HasHessianLipschitzConstants f (1 / 4) (1 / 4) (1 / 4) := by
    have hraw := hasHessianLipschitzConstants_logReg a b lam
    have hnorm : ∀ i : Fin 2, ‖b i 0 • a i 0‖ = 1 := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, show ‖a i 0‖ = 1 by
        fin_cases i <;> rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] <;> simp [a]]
      fin_cases i <;> simp [b]
    have hL : ((Finset.univ.sup fun i : Fin 2 ↦
        Real.toNNReal ((4 * ((1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin 1, ‖b i j • a i j‖ ^ 3) : ℝ≥0) : ℝ) =
        1 / 4 := by
      let g : Fin 2 → ℝ≥0 := fun i ↦
        Real.toNNReal ((4 * ((1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin 1, ‖b i j • a i j‖ ^ 3)
      have hconst : ∀ i : Fin 2, g i = (1 / 4 : ℝ≥0) := fun i ↦ by
        apply NNReal.coe_injective
        dsimp only [g]
        rw [Real.coe_toNNReal _ (by positivity), Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, hnorm i]
        push_cast; norm_num
      have hsup : Finset.univ.sup g = (1 / 4 : ℝ≥0) :=
        le_antisymm (Finset.sup_le fun i _ ↦ (hconst i).le)
          ((hconst 0).symm.le.trans (Finset.le_sup (f := g) (Finset.mem_univ (0 : Fin 2))))
      change ((Finset.univ.sup g : ℝ≥0) : ℝ) = 1 / 4
      rw [hsup]; push_cast; norm_num
    dsimp only [f]; dsimp only at hraw; rw [← hL]; exact hraw
  have hopt2b := posDef_hessShift_add_frobErr hf hH0 (by norm_num : 0 < lam) rfl rfl
    ((strongConvexOn_iff_hessian_sub_posSemidef (contDiff_finiteSumObj hf)).mp hsc x0)
  obtain ⟨nextClamp, hclamp, _⟩ := fedNLStep_exists (by decide) hf (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ M ↦ M) (.eigenClamp lam) (by norm_num : 0 < lam) init hH0 rfl
  obtain ⟨nextShift, hshift, _⟩ := fedNLStep_exists (by decide) hf (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ M ↦ M) .frobShift ⟨lam, by norm_num, hsc⟩ init hH0 rfl
  have hls := fedNLLSStep_exists (by decide) hf (gradient_finiteSumObj_logReg_lipschitz a b lam)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : 0 < lam) (c := 1 / 4) (γ := 1 / 2)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (fun _ M ↦ M) init hH0 rfl
  have htr : FedNLPPTransition f 1 1 (fun _ M ↦ M) {0} (fedNLPPInit f x0 H0)
      (fedNLPPStep f 1 (fun _ M ↦ M) {0} (fedNLPPInit f x0 H0)) :=
    (fedNLPPTransition_iff _ _ _ _ _ _ _).mpr ⟨by decide, by norm_num, by decide, by decide,
      by decide, hf, ⟨lam, by norm_num, fun i ↦ strongConvexOn_logRegObj (a i) (b i) lam⟩,
      fedNLPPInit_hasServerInvariants f x0 H0, fedNLPPInit_hasLocalHessianInvariants f x0 hH0, rfl⟩
  refine ⟨a, b, x0, H0, hH0, hnondeg, hgrad_ne, hsc, hhess, hopt2b,
    ⟨nextClamp, hclamp⟩, ⟨nextShift, hshift⟩, hls, ⟨_, htr⟩, fun α C hC S k ↦ ?_⟩
  have hpp := fedNLPPSeq_logReg_posDef (by decide) a b (by norm_num : 0 < lam) α C S x0 hH0 hC k
  exact ⟨hpp.1, hpp.2.1, hpp.2.2.2.1, hpp.2.2.2.2⟩

end FederatedLogReg

end Papers.arxiv_2410_08760

end

