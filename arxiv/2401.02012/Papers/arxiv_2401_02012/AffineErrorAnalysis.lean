module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen Minch, Hung Anh Vu, Anne Marie
   Warren, "Fast & Fair: Efficient Second-Order Robust Optimization for Fairness in Machine
   Learning", arXiv:2401.02012, https://arxiv.org/abs/2401.02012. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Second-Order Trust-Region Error Analysis for Affine Logistic Models

Formalization of Section 3.2 (`03_02_analysis.tex` and Figure 2 `sigmoid_function.png`) of
Allen Minch, Hung Anh Vu, and Anne Marie Warren, *Fast & Fair: Efficient Second-Order Robust
Optimization for Fairness in Machine Learning* (`arXiv:2401.02012v1`,
`https://arxiv.org/abs/2401.02012`).

## Main declarations

- **Sigmoid derivatives and sharp global second-derivative bound**:
  `Optimization.deriv_sigmoid_eq_mul`, `Optimization.secondDeriv_sigmoid_eq`,
  `Optimization.abs_secondDeriv_sigmoid_le_sharp`,
  `Optimization.abs_secondDeriv_sigmoid_lt_one_tenth`,
  `Optimization.abs_secondDeriv_sigmoid_le_one_tenth`.
- **Logistic cross-entropy and affine-sigmoid loss**:
  `Optimization.logisticLoss`, `Optimization.logisticLoss_def`,
  `Optimization.logisticLoss_eq_log_one_add_exp`,
  `Optimization.logisticLoss_eq_log_one_add_exp_neg`,
  `Optimization.logisticLoss_nonneg_of_mem_Icc`, `Optimization.hasDerivAt_logisticLoss`,
  `Optimization.hasDerivAt_deriv_logisticLoss`, `Optimization.strictConvexOn_logisticLoss`,
  `Optimization.affineLogisticLoss`, `Optimization.affineLogisticLoss_def`,
  `Optimization.convexOn_affineLogisticLoss`.
- **Exact gradient, rank-1 Hessian, and trust-region Lagrangians**:
  `Optimization.hasGradientAt_affineLogisticLoss`, `Optimization.gradient_affineLogisticLoss`,
  `Optimization.gradHessian_affineLogisticLoss_apply`,
  `Optimization.affineLogisticHessianMatrix`,
  `Optimization.affineLogisticHessianMatrix_def`,
  `Optimization.affineLogisticHessianMatrix_posSemidef`,
  `Optimization.gradHessian_euclidean_eq_hessianMatrix_mulVec`,
  `Optimization.affineExactLagrangian`, `Optimization.affineExactLagrangian_def`,
  `Optimization.hasGradientAt_affineExactLagrangian`,
  `Optimization.affineQuadLagrangian`, `Optimization.affineQuadLagrangian_def`,
  `Optimization.quadraticModel_affineLogisticLoss_eq`,
  `Optimization.hasGradientAt_affineQuadLagrangian`,
  `Optimization.gradient_affineExactLagrangian_sub_quad`,
  `Optimization.neg_affineExactLagrangian_neg_lam`,
  `Optimization.neg_affineQuadLagrangian_neg_lam`,
  `Optimization.norm_negAffineLagrangian_grad_discrepancy_le`.
- **Taylor remainder bounds and trust-region radius scaling**:
  `Optimization.abs_sigmoid_sub_linear_taylor_le`,
  `Optimization.abs_sigmoid_sub_linear_taylor_le_one_twentieth`,
  `Optimization.norm_affineLagrangian_grad_discrepancy_le`,
  `Optimization.norm_affineLagrangian_grad_discrepancy_le_one_twentieth`,
  `Optimization.abs_affineLogisticLoss_sub_quad_taylor_le`,
  `Optimization.abs_affineLogisticLoss_sub_quad_taylor_le_one_sixtieth`,
  `Optimization.norm_sq_le_of_abs_coord_le_one`,
  `Optimization.affineError_radius_one_tenth_bound`,
  `Optimization.affineError_secondDeriv_radius_one_tenth_bound`.
- **Concrete 2D Euclidean witness**:
  `Optimization.affineLogistic_fin2_witness`.

## Source correspondence

From `03_02_analysis.tex` (`arXiv:2401.02012v1`, Section 3.2):
- Eq. (3.10) (lines 4–10): `logisticLoss`, `affineLogisticLoss`,
  `convexOn_affineLogisticLoss`.
- Eqs. (3.11)–(3.12) (lines 12–23): `affineExactLagrangian`,
  `hasGradientAt_affineExactLagrangian` (note that Eqs. (3.11)–(3.16) write `+L` instead of
  the negated maximization Lagrangian `-L` of Sections 2.2 and 3.1; see `README.md`).
- Eqs. (3.13)–(3.16) (lines 25–47): `hasGradientAt_affineLogisticLoss`,
  `gradHessian_affineLogisticLoss_apply`, `affineLogisticHessianMatrix`,
  `affineLogisticHessianMatrix_posSemidef`, `affineQuadLagrangian`,
  `hasGradientAt_affineQuadLagrangian`.
- Eqs. (3.17)–(3.18) (lines 48–59):
  `gradient_affineExactLagrangian_sub_quad`, `abs_sigmoid_sub_linear_taylor_le`,
  `norm_affineLagrangian_grad_discrepancy_le`, `abs_affineLogisticLoss_sub_quad_taylor_le`.
- Figure 2 (`sigmoid_function.png`, lines 59–65):
  `deriv_sigmoid_eq_mul`, `secondDeriv_sigmoid_eq`, `abs_secondDeriv_sigmoid_le_sharp`,
  `abs_secondDeriv_sigmoid_lt_one_tenth`, `norm_sq_le_of_abs_coord_le_one`,
  `affineError_radius_one_tenth_bound`.

-/

public section

open Filter Matrix Set Optimization
open scoped ContDiff Gradient InnerProductSpace Topology

namespace Papers.arxiv_2401_02012
namespace Optimization

/-! ### Sigmoid Derivatives and Global Second-Derivative Bound -/

section SigmoidBounds

/-- First derivative of `Real.sigmoid`: `σ'(z) = σ(z) (1 - σ(z))`. -/
theorem deriv_sigmoid_eq_mul (z : ℝ) :
    deriv Real.sigmoid z = Real.sigmoid z * (1 - Real.sigmoid z) :=
  Real.deriv_sigmoid_apply z

/-- Second derivative of `Real.sigmoid`: `σ''(z) = σ(z) (1 - σ(z)) (1 - 2 σ(z))`. -/
theorem secondDeriv_sigmoid_eq (z : ℝ) :
    deriv (deriv Real.sigmoid) z =
      Real.sigmoid z * (1 - Real.sigmoid z) * (1 - 2 * Real.sigmoid z) := by
  rw [← iteratedDeriv_one (f := Real.sigmoid), ← iteratedDeriv_succ]
  exact Real.iteratedDeriv_two_sigmoid_eq z

private lemma sqrt_three_lt_nine_fifths : Real.sqrt 3 < 9 / 5 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

/-- Sharp global bound on the second derivative of the logistic sigmoid:
`|\sigma''(z)| \le \sqrt{3} / 18` for all `z : ℝ`. -/
theorem abs_secondDeriv_sigmoid_le_sharp (z : ℝ) :
    |deriv (deriv Real.sigmoid) z| ≤ Real.sqrt 3 / 18 := by
  rw [secondDeriv_sigmoid_eq]
  set p : ℝ := Real.sigmoid z
  have hp0 : 0 < p := Real.sigmoid_pos z
  have hp1 : p < 1 := Real.sigmoid_lt_one z
  have hu_sq : (2 * p - 1) ^ 2 < 1 := by
    have h4 : 1 - (2 * p - 1) ^ 2 = 4 * p * (1 - p) := by ring
    have hpos : 0 < 4 * p * (1 - p) := by positivity
    linarith
  have hfac1 : 0 ≤ (1 - 3 * (2 * p - 1) ^ 2) ^ 2 := sq_nonneg _
  have hfac2 : 0 ≤ 4 - 3 * (2 * p - 1) ^ 2 := by linarith
  have hid :
      1 / 108 - (p * (1 - p) * (1 - 2 * p)) ^ 2 =
        (1 - 3 * (2 * p - 1) ^ 2) ^ 2 * (4 - 3 * (2 * p - 1) ^ 2) / 432 := by
    ring
  have hsq_le : (p * (1 - p) * (1 - 2 * p)) ^ 2 ≤ (Real.sqrt 3 / 18) ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hrhs : (Real.sqrt 3 / 18) ^ 2 = 1 / 108 := by
      rw [div_pow, h3]
      norm_num
    rw [hrhs]
    have hnonneg : 0 ≤ (1 - 3 * (2 * p - 1) ^ 2) ^ 2 * (4 - 3 * (2 * p - 1) ^ 2) / 432 :=
      div_nonneg (mul_nonneg hfac1 hfac2) (by norm_num)
    linarith
  exact abs_le_of_sq_le_sq hsq_le (by positivity)

/-- Strict numerical bound `|\sigma''(z)| < 1 / 10` for all `z : ℝ`. -/
theorem abs_secondDeriv_sigmoid_lt_one_tenth (z : ℝ) :
    |deriv (deriv Real.sigmoid) z| < 1 / 10 := by
  have hle := abs_secondDeriv_sigmoid_le_sharp z
  have hlt : Real.sqrt 3 / 18 < 1 / 10 := by linarith [sqrt_three_lt_nine_fifths]
  exact hle.trans_lt hlt

/-- Non-strict numerical bound `|\sigma''(z)| \le 1 / 10` for all `z : ℝ`. -/
theorem abs_secondDeriv_sigmoid_le_one_tenth (z : ℝ) :
    |deriv (deriv Real.sigmoid) z| ≤ 1 / 10 :=
  (abs_secondDeriv_sigmoid_lt_one_tenth z).le

end SigmoidBounds

/-! ### Logistic Cross-Entropy and Affine-Sigmoid Loss -/

section LogisticLoss

/-- Binary logistic cross-entropy loss
`L(z, y) = -y \ln(\sigma(z)) - (1 - y) \ln(1 - \sigma(z))`. -/
@[expose] noncomputable def logisticLoss (z y : ℝ) : ℝ :=
  -y * Real.log (Real.sigmoid z) - (1 - y) * Real.log (1 - Real.sigmoid z)

lemma logisticLoss_def (z y : ℝ) :
    logisticLoss z y =
      -y * Real.log (Real.sigmoid z) - (1 - y) * Real.log (1 - Real.sigmoid z) := rfl

private lemma log_one_add_exp_eq (z : ℝ) :
    Real.log (1 + Real.exp z) = z + Real.log (1 + Real.exp (-z)) := by
  have h1 : 0 < Real.exp z := Real.exp_pos z
  have h2 : 0 < 1 + Real.exp (-z) := by positivity
  have hmul : 1 + Real.exp z = Real.exp z * (1 + Real.exp (-z)) := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  rw [hmul, Real.log_mul h1.ne' h2.ne', Real.log_exp]

/-- Equivalent smooth log-sum-exp form `logisticLoss z y = -y * z + \ln(1 + e^z)`. -/
theorem logisticLoss_eq_log_one_add_exp (z y : ℝ) :
    logisticLoss z y = -y * z + Real.log (1 + Real.exp z) := by
  rw [logisticLoss_def]
  have hsig : Real.log (Real.sigmoid z) = z - Real.log (1 + Real.exp z) := by
    rw [Real.sigmoid_def, Real.log_inv, log_one_add_exp_eq z]
    ring
  have h1msig : Real.log (1 - Real.sigmoid z) = -Real.log (1 + Real.exp z) := by
    rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg, Real.log_inv]
  rw [hsig, h1msig]
  ring

/-- Reflected log-sum-exp form `logisticLoss z y = (1 - y) * z + \ln(1 + e^{-z})`. -/
theorem logisticLoss_eq_log_one_add_exp_neg (z y : ℝ) :
    logisticLoss z y = (1 - y) * z + Real.log (1 + Real.exp (-z)) := by
  rw [logisticLoss_eq_log_one_add_exp, log_one_add_exp_eq z]
  ring

/-- Nonnegativity of `logisticLoss z y` for targets `y \in [0, 1]`. -/
theorem logisticLoss_nonneg_of_mem_Icc (z : ℝ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ logisticLoss z y := by
  rw [logisticLoss_def]
  have hlog1 : Real.log (Real.sigmoid z) ≤ 0 :=
    Real.log_nonpos (Real.sigmoid_nonneg z) (Real.sigmoid_le_one z)
  have hlog2 : Real.log (1 - Real.sigmoid z) ≤ 0 :=
    Real.log_nonpos (sub_nonneg.mpr (Real.sigmoid_le_one z))
      (sub_le_self 1 (Real.sigmoid_nonneg z))
  have ht1 : 0 ≤ -y * Real.log (Real.sigmoid z) := by nlinarith [hy.1]
  have ht2 : 0 ≤ (1 - y) * (-Real.log (1 - Real.sigmoid z)) := by nlinarith [hy.2]
  linarith

/-- First derivative of `z ↦ logisticLoss z y` is `-y + \sigma(z)`. -/
theorem hasDerivAt_logisticLoss (z y : ℝ) :
    HasDerivAt (fun w ↦ logisticLoss w y) (-y + Real.sigmoid z) z := by
  have heq : (fun w ↦ logisticLoss w y) = fun w ↦ -y * w + Real.log (1 + Real.exp w) :=
    funext fun w ↦ logisticLoss_eq_log_one_add_exp w y
  rw [heq]
  have hlin : HasDerivAt (fun w : ℝ ↦ -y * w) (-y) z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (-y)
  exact hlin.add (Real.hasDerivAt_log_one_add_exp z)

/-- Second derivative relation: `w ↦ -y + \sigma(w)` has derivative `\sigma(z) (1 - \sigma(z))`. -/
theorem hasDerivAt_deriv_logisticLoss (z y : ℝ) :
    HasDerivAt (fun w ↦ -y + Real.sigmoid w) (Real.sigmoid z * (1 - Real.sigmoid z)) z :=
  (Real.hasDerivAt_sigmoid z).const_add (-y)

/-- Strict convexity of `z ↦ logisticLoss z y` on `ℝ`. -/
theorem strictConvexOn_logisticLoss (y : ℝ) :
    StrictConvexOn ℝ Set.univ (fun z ↦ logisticLoss z y) := by
  have hdiff : Differentiable ℝ (fun z ↦ logisticLoss z y) := fun z ↦
    (hasDerivAt_logisticLoss z y).differentiableAt
  have hderiv : deriv (fun z ↦ logisticLoss z y) = fun z ↦ -y + Real.sigmoid z :=
    funext fun z ↦ (hasDerivAt_logisticLoss z y).deriv
  refine StrictMono.strictConvexOn_univ_of_deriv hdiff.continuous ?_
  rw [hderiv]
  exact Real.sigmoid_strictMono.const_add (-y)

/-- Affine-sigmoid logistic cross-entropy loss
`x ↦ L(\langle w, x \rangle + b, y)` on a real inner product space `X`. -/
@[expose] noncomputable def affineLogisticLoss {X : Type*} [SeminormedAddCommGroup X]
    [InnerProductSpace ℝ X] (w : X) (b y : ℝ) (x : X) : ℝ :=
  logisticLoss (⟪w, x⟫_ℝ + b) y

lemma affineLogisticLoss_def {X : Type*} [SeminormedAddCommGroup X]
    [InnerProductSpace ℝ X] (w : X) (b y : ℝ) (x : X) :
    affineLogisticLoss w b y x = logisticLoss (⟪w, x⟫_ℝ + b) y := rfl

/-- Convexity of `affineLogisticLoss w b y` with respect to inputs `x` on `Set.univ`. -/
theorem convexOn_affineLogisticLoss {X : Type*} [SeminormedAddCommGroup X]
    [InnerProductSpace ℝ X] (w : X) (b y : ℝ) :
    ConvexOn ℝ Set.univ (affineLogisticLoss w b y) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  simp only [affineLogisticLoss_def]
  have hlin : ⟪w, t₁ • x₁ + t₂ • x₂⟫_ℝ + b =
      t₁ • (⟪w, x₁⟫_ℝ + b) + t₂ • (⟪w, x₂⟫_ℝ + b) := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    simp only [smul_eq_mul]
    calc
      t₁ * ⟪w, x₁⟫_ℝ + t₂ * ⟪w, x₂⟫_ℝ + b
          = t₁ * ⟪w, x₁⟫_ℝ + t₂ * ⟪w, x₂⟫_ℝ + (t₁ + t₂) * b := by rw [ht, one_mul]
      _ = t₁ * (⟪w, x₁⟫_ℝ + b) + t₂ * (⟪w, x₂⟫_ℝ + b) := by ring
  rw [hlin]
  exact (strictConvexOn_logisticLoss y).convexOn.2
    (Set.mem_univ _) (Set.mem_univ _) ht₁ ht₂ ht

end LogisticLoss

/-! ### Exact Gradient, Rank-1 Hessian, and Trust-Region Lagrangians -/

section GradientHessianLagrangian

private lemma hasFDerivAt_inner_add_const {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (w : X) (b : ℝ) (x : X) :
    HasFDerivAt (fun u : X ↦ ⟪w, u⟫_ℝ + b) (innerSL ℝ w) x :=
  (innerSL ℝ w).hasFDerivAt.add_const b

private lemma hasGradientAt_add {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f g : X → ℝ} {f' g' x : X}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun d ↦ f d + g d) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasFDerivAt.add hg.hasFDerivAt

private lemma hasGradientAt_half_lam_norm_sq_sub {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (r lam : ℝ) (δ : X) :
    HasGradientAt (fun d : X ↦ (lam / 2) * (‖d‖ ^ 2 - r ^ 2)) (lam • δ) δ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsq : HasFDerivAt (fun d : X ↦ ‖d‖ ^ 2 - r ^ 2) ((2 : ℕ) • innerSL ℝ δ) δ :=
    (hasStrictFDerivAt_norm_sq δ).hasFDerivAt.sub_const (r ^ 2)
  refine (hsq.const_mul (lam / 2)).congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial]
  ring

/-- Exact Hilbert-space gradient of `affineLogisticLoss w b y` at `x`:
`\nabla_x L(\langle w, x \rangle + b, y) = (-y + \sigma(\langle w, x \rangle + b)) \cdot w`. -/
theorem hasGradientAt_affineLogisticLoss {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (w : X) (b y : ℝ) (x : X) :
    HasGradientAt (affineLogisticLoss w b y)
      ((-y + Real.sigmoid (⟪w, x⟫_ℝ + b)) • w) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := (hasDerivAt_logisticLoss (⟪w, x⟫_ℝ + b) y).comp_hasFDerivAt x
    (hasFDerivAt_inner_add_const w b x)
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_smul_left, conj_trivial]

/-- Pointwise gradient formula `∇ (affineLogisticLoss w b y) x`. -/
theorem gradient_affineLogisticLoss {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (w : X) (b y : ℝ) (x : X) :
    ∇ (affineLogisticLoss w b y) x = (-y + Real.sigmoid (⟪w, x⟫_ℝ + b)) • w :=
  (hasGradientAt_affineLogisticLoss w b y x).gradient

/-- Action of the Hilbert-space gradient Hessian `gradHessian (affineLogisticLoss w b y) x`
on a direction `v`:
`gradHessian L x v = (\sigma(z) (1 - \sigma(z)) \langle w, v \rangle) \cdot w`
where `z = \langle w, x \rangle + b`. -/
theorem gradHessian_affineLogisticLoss_apply {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (w : X) (b y : ℝ) (x v : X) :
    gradHessian (affineLogisticLoss w b y) x v =
      (Real.sigmoid (⟪w, x⟫_ℝ + b) * (1 - Real.sigmoid (⟪w, x⟫_ℝ + b)) *
        ⟪w, v⟫_ℝ) • w := by
  have hgrad : gradient (affineLogisticLoss w b y) =
      fun u : X ↦ (-y + Real.sigmoid (⟪w, u⟫_ℝ + b)) • w :=
    funext fun u ↦ gradient_affineLogisticLoss w b y u
  have hd : HasDerivAt (fun z ↦ -y + Real.sigmoid z)
      (Real.sigmoid (⟪w, x⟫_ℝ + b) * (1 - Real.sigmoid (⟪w, x⟫_ℝ + b)))
      (⟪w, x⟫_ℝ + b) :=
    hasDerivAt_deriv_logisticLoss (⟪w, x⟫_ℝ + b) y
  have hscalar : HasFDerivAt (fun u : X ↦ -y + Real.sigmoid (⟪w, u⟫_ℝ + b))
      ((Real.sigmoid (⟪w, x⟫_ℝ + b) * (1 - Real.sigmoid (⟪w, x⟫_ℝ + b))) •
        innerSL ℝ w) x := by
    refine (hd.hasFDerivAt.comp x (hasFDerivAt_inner_add_const w b x)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      innerSL_apply_apply, smul_apply, smul_eq_mul, mul_comm]
  have hvec : HasFDerivAt (gradient (affineLogisticLoss w b y))
      (((Real.sigmoid (⟪w, x⟫_ℝ + b) * (1 - Real.sigmoid (⟪w, x⟫_ℝ + b))) •
        innerSL ℝ w).smulRight w) x := by
    rw [hgrad]
    exact hscalar.smul_const w
  rw [gradHessian_eq_of_hasFDerivAt hvec]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, innerSL_apply_apply]

/-- Explicit rank-1 Hessian matrix `\sigma'(w^\top x + b) w w^\top` in `ℝ^n`. -/
@[expose] noncomputable def affineLogisticHessianMatrix {n : ℕ} (w x : Fin n → ℝ) (b : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Real.sigmoid (dotProduct w x + b) * (1 - Real.sigmoid (dotProduct w x + b))) •
    Matrix.vecMulVec w w

lemma affineLogisticHessianMatrix_def {n : ℕ} (w x : Fin n → ℝ) (b : ℝ) :
    affineLogisticHessianMatrix w x b =
      (Real.sigmoid (dotProduct w x + b) * (1 - Real.sigmoid (dotProduct w x + b))) •
        Matrix.vecMulVec w w := rfl

/-- The rank-1 Hessian matrix `affineLogisticHessianMatrix w x b` is positive
semidefinite for all `w, x : Fin n → ℝ` and `b : ℝ`. -/
theorem affineLogisticHessianMatrix_posSemidef {n : ℕ} (w x : Fin n → ℝ) (b : ℝ) :
    (affineLogisticHessianMatrix w x b).PosSemidef := by
  rw [affineLogisticHessianMatrix_def]
  have hpsd : (Matrix.vecMulVec w w).PosSemidef := by
    simpa only [Pi.star_def, star_trivial] using posSemidef_vecMulVec_self_star w
  have hnonneg : 0 ≤ Real.sigmoid (dotProduct w x + b) *
      (1 - Real.sigmoid (dotProduct w x + b)) :=
    mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (Real.sigmoid_le_one _))
  exact hpsd.smul hnonneg

private lemma euclidean_inner_eq_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = dotProduct u.ofLp v.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Compatibility between `gradHessian` on `EuclideanSpace ℝ (Fin n)` and matrix-vector
multiplication by `affineLogisticHessianMatrix`. -/
theorem gradHessian_euclidean_eq_hessianMatrix_mulVec {n : ℕ}
    (w x v : EuclideanSpace ℝ (Fin n)) (b y : ℝ) :
    (gradHessian (affineLogisticLoss w b y) x v).ofLp =
      (affineLogisticHessianMatrix w.ofLp x.ofLp b).mulVec v.ofLp := by
  rw [gradHessian_affineLogisticLoss_apply, affineLogisticHessianMatrix_def,
    euclidean_inner_eq_dotProduct w x, euclidean_inner_eq_dotProduct w v]
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.smul_apply,
    Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]

/-- Exact trust-region Lagrangian from Section 3.2 (`03_02_analysis.tex`, eq. (3.11)):
`\mathcal{L}_{\mathrm{aff}}(\delta, \lambda) = L(\langle w, x + \delta \rangle + b, y) +
\frac{\lambda}{2} (\|\delta\|^2 - r^2)`.
Note that Section 3.2 writes `+L` rather than the negated inner-maximization Lagrangian `-L` of
Sections 2.2 (eq. (2.3)) and 3.1 (eq. (3.2)), so `lam` here corresponds to `-lam` relative to the
dual-feasible maximization multiplier (`neg_affineExactLagrangian_neg_lam`). -/
@[expose] noncomputable def affineExactLagrangian {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (w : X) (b : ℝ) (x : X) (y r : ℝ) (δ : X) (lam : ℝ) : ℝ :=
  affineLogisticLoss w b y (x + δ) + (lam / 2) * (‖δ‖ ^ 2 - r ^ 2)

lemma affineExactLagrangian_def {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (w : X) (b : ℝ) (x : X) (y r : ℝ) (δ : X) (lam : ℝ) :
    affineExactLagrangian w b x y r δ lam =
      affineLogisticLoss w b y (x + δ) + (lam / 2) * (‖δ‖ ^ 2 - r ^ 2) := rfl

/-- Exact gradient of `δ ↦ affineExactLagrangian w b x y r δ lam`:
`(-y + \sigma(\langle w, x + \delta \rangle + b)) \cdot w + \lambda \cdot \delta`. -/
theorem hasGradientAt_affineExactLagrangian {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (w : X) (b : ℝ) (x : X) (y r : ℝ) (δ : X)
    (lam : ℝ) :
    HasGradientAt (affineExactLagrangian w b x y r · lam)
      ((-y + Real.sigmoid (⟪w, x + δ⟫_ℝ + b)) • w + lam • δ) δ := by
  have h1 : HasGradientAt (fun d : X ↦ affineLogisticLoss w b y (x + d))
      ((-y + Real.sigmoid (⟪w, x + δ⟫_ℝ + b)) • w) δ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hshift : HasFDerivAt (fun d : X ↦ x + d) (ContinuousLinearMap.id ℝ X) δ :=
      (hasFDerivAt_id δ).const_add x
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
      (hasGradientAt_affineLogisticLoss w b y (x + δ)).hasFDerivAt.comp δ hshift
  exact hasGradientAt_add h1 (hasGradientAt_half_lam_norm_sq_sub r lam δ)

/-- Second-order Taylor quadratic Lagrangian from Section 3.2 (`03_02_analysis.tex`, eq. (3.15)):
`\tilde{\mathcal{L}}_{\mathrm{aff}}(\delta, \lambda) = L(x) + \langle \nabla L(x), \delta \rangle +
\frac{1}{2} \langle \delta, \nabla^2 L(x) \delta \rangle +
\frac{\lambda}{2} (\|\delta\|^2 - r^2)`.
As in `affineExactLagrangian`, Section 3.2 omits the outer negation of Sections 2.2/3.1
(`neg_affineQuadLagrangian_neg_lam`). -/
@[expose] noncomputable def affineQuadLagrangian {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (w : X) (b : ℝ) (x : X) (y r : ℝ) (δ : X) (lam : ℝ) : ℝ :=
  affineLogisticLoss w b y x +
    ⟪(-y + Real.sigmoid (⟪w, x⟫_ℝ + b)) • w, δ⟫_ℝ +
    (1 / 2) * (Real.sigmoid (⟪w, x⟫_ℝ + b) * (1 - Real.sigmoid (⟪w, x⟫_ℝ + b)) *
      ⟪w, δ⟫_ℝ ^ 2) +
    (lam / 2) * (‖δ‖ ^ 2 - r ^ 2)

lemma affineQuadLagrangian_def {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (w : X) (b : ℝ) (x : X) (y r : ℝ) (δ : X) (lam : ℝ) :
    affineQuadLagrangian w b x y r δ lam =
      affineLogisticLoss w b y x +
        ⟪(-y + Real.sigmoid (⟪w, x⟫_ℝ + b)) • w, δ⟫_ℝ +
        (1 / 2) * (Real.sigmoid (⟪w, x⟫_ℝ + b) * (1 - Real.sigmoid (⟪w, x⟫_ℝ + b)) *
          ⟪w, δ⟫_ℝ ^ 2) +
        (lam / 2) * (‖δ‖ ^ 2 - r ^ 2) := rfl

/-- Equivalence between the quadratic part of `affineQuadLagrangian` and
`Optimization.quadraticModel` evaluated at `0` with increment `δ`. -/
theorem quadraticModel_affineLogisticLoss_eq {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (w : X) (b y : ℝ) (x δ : X) :
    quadraticModel (affineLogisticLoss w b y x) (∇ (affineLogisticLoss w b y) x)
        (gradHessian (affineLogisticLoss w b y) x) 0 δ =
      affineLogisticLoss w b y x +
        ⟪(-y + Real.sigmoid (⟪w, x⟫_ℝ + b)) • w, δ⟫_ℝ +
        (1 / 2) * (Real.sigmoid (⟪w, x⟫_ℝ + b) * (1 - Real.sigmoid (⟪w, x⟫_ℝ + b)) *
          ⟪w, δ⟫_ℝ ^ 2) := by
  rw [quadraticModel_def, sub_zero, gradient_affineLogisticLoss,
    gradHessian_affineLogisticLoss_apply, inner_smul_right, real_inner_comm w δ]
  ring

/-- Exact gradient of `δ ↦ affineQuadLagrangian w b x y r δ lam`:
`(-y + \sigma(\langle w, x \rangle + b)) \cdot w +
(\sigma'(\langle w, x \rangle + b) \langle w, \delta \rangle) \cdot w + \lambda \cdot \delta`. -/
theorem hasGradientAt_affineQuadLagrangian {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (w : X) (b : ℝ) (x : X) (y r : ℝ) (δ : X)
    (lam : ℝ) :
    HasGradientAt (affineQuadLagrangian w b x y r · lam)
      ((-y + Real.sigmoid (⟪w, x⟫_ℝ + b)) • w +
        (Real.sigmoid (⟪w, x⟫_ℝ + b) * (1 - Real.sigmoid (⟪w, x⟫_ℝ + b)) *
          ⟪w, δ⟫_ℝ) • w +
        lam • δ) δ := by
  have heq : (affineQuadLagrangian w b x y r · lam) = fun d : X ↦
      quadraticModel (affineLogisticLoss w b y x) (∇ (affineLogisticLoss w b y) x)
        (gradHessian (affineLogisticLoss w b y) x) 0 d +
      (lam / 2) * (‖d‖ ^ 2 - r ^ 2) := by
    ext d
    rw [affineQuadLagrangian_def, quadraticModel_affineLogisticLoss_eq]
  rw [heq]
  have hsym : (gradHessian (affineLogisticLoss w b y) x : X →ₗ[ℝ] X).IsSymmetric := by
    intro u v
    change ⟪gradHessian (affineLogisticLoss w b y) x u, v⟫_ℝ =
      ⟪u, gradHessian (affineLogisticLoss w b y) x v⟫_ℝ
    rw [gradHessian_affineLogisticLoss_apply, gradHessian_affineLogisticLoss_apply,
      inner_smul_left, inner_smul_right, conj_trivial, real_inner_comm w u]
    ring
  have hq := hasGradientAt_quadraticModel (affineLogisticLoss w b y x)
    (∇ (affineLogisticLoss w b y) x) hsym 0 δ
  rw [sub_zero] at hq
  convert hasGradientAt_add hq (hasGradientAt_half_lam_norm_sq_sub r lam δ) using 1
  rw [gradient_affineLogisticLoss, gradHessian_affineLogisticLoss_apply]

/-- Exact Lagrangian stationarity discrepancy:
`\nabla_\delta \mathcal{L}_{\mathrm{aff}}(\delta, \lambda) -
\nabla_\delta \tilde{\mathcal{L}}_{\mathrm{aff}}(\delta, \lambda) =
(\sigma(\langle w, x + \delta \rangle + b) -
(\sigma(\langle w, x \rangle + b) + \sigma'(\langle w, x \rangle + b) \langle w, \delta \rangle))
\cdot w`. -/
theorem gradient_affineExactLagrangian_sub_quad {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (w : X) (b : ℝ) (x : X) (y r : ℝ) (δ : X)
    (lam : ℝ) :
    gradient (affineExactLagrangian w b x y r · lam) δ -
        gradient (affineQuadLagrangian w b x y r · lam) δ =
      (Real.sigmoid (⟪w, x + δ⟫_ℝ + b) -
        (Real.sigmoid (⟪w, x⟫_ℝ + b) +
          deriv Real.sigmoid (⟪w, x⟫_ℝ + b) * ⟪w, δ⟫_ℝ)) • w := by
  rw [(hasGradientAt_affineExactLagrangian w b x y r δ lam).gradient,
    (hasGradientAt_affineQuadLagrangian w b x y r δ lam).gradient,
    deriv_sigmoid_eq_mul]
  simp only [add_smul, sub_smul, neg_smul]
  abel

/-- Negation bridge linking Section 3.2's `affineExactLagrangian` (eq. (3.11), `+L`) to the
inner-maximization Lagrangian convention of Section 2.2 (eq. (2.3), `-L + (λ/2)(‖δ‖² - r²)`):
`-affineExactLagrangian w b x y r δ (-lam) = -L(x + δ) + (lam / 2) * (‖δ‖ ^ 2 - r ^ 2)`. -/
theorem neg_affineExactLagrangian_neg_lam {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (w : X) (b : ℝ) (x : X) (y r : ℝ) (δ : X) (lam : ℝ) :
    -affineExactLagrangian w b x y r δ (-lam) =
      -affineLogisticLoss w b y (x + δ) + (lam / 2) * (‖δ‖ ^ 2 - r ^ 2) := by
  rw [affineExactLagrangian_def]
  ring

/-- Negation bridge linking Section 3.2's `affineQuadLagrangian` (eq. (3.15), `+L`) to the
negated quadratic trust-region Lagrangian of Section 3.1 (eq. (3.2)):
`-affineQuadLagrangian w b x y r δ (-lam) = -q(δ) + (lam / 2) * (‖δ‖ ^ 2 - r ^ 2)`. -/
theorem neg_affineQuadLagrangian_neg_lam {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (w : X) (b : ℝ) (x : X) (y r : ℝ) (δ : X)
    (lam : ℝ) :
    -affineQuadLagrangian w b x y r δ (-lam) =
      -quadraticModel (affineLogisticLoss w b y x) (∇ (affineLogisticLoss w b y) x)
          (gradHessian (affineLogisticLoss w b y) x) 0 δ +
        (lam / 2) * (‖δ‖ ^ 2 - r ^ 2) := by
  rw [affineQuadLagrangian_def, quadraticModel_affineLogisticLoss_eq]
  ring

end GradientHessianLagrangian

/-! ### Taylor Remainder Bounds and Trust-Region Radius Scaling -/

section TaylorRemainder

private lemma iteratedDeriv_comp_affine_apply {f : ℝ → ℝ} (hf : ContDiff ℝ ω f)
    (z₀ η t : ℝ) (n : ℕ) :
    iteratedDeriv n (fun s ↦ f (z₀ + s * η)) t =
      η ^ n * iteratedDeriv n f (z₀ + t * η) := by
  have heq : (fun s ↦ f (z₀ + s * η)) = fun s ↦ (fun u ↦ f (z₀ + u)) (η * s) := by
    ext s
    rw [mul_comm]
  have hcd : ContDiff ℝ n (fun u ↦ f (z₀ + u)) :=
    (hf.of_le le_top).comp (contDiff_const.add contDiff_id)
  rw [heq, iteratedDeriv_comp_const_mul hcd η, iteratedDeriv_comp_const_add]
  dsimp only
  rw [mul_comm η t]

private lemma taylorWithinEval_unit_one (h : ℝ → ℝ) (hh : ContDiff ℝ ω h) :
    taylorWithinEval h 1 (Set.Icc 0 1) 0 1 = h 0 + iteratedDeriv 1 h 0 := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : iteratedDerivWithin 0 h (Set.Icc 0 1) 0 = h 0 := by
    simp only [iteratedDerivWithin_zero]
  have h1 : iteratedDerivWithin 1 h (Set.Icc 0 1) 0 = iteratedDeriv 1 h 0 := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((hh.of_le le_top).contDiffAt) (Set.left_mem_Icc.mpr zero_le_one)]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero, pow_zero, mul_one, one_smul,
    Nat.factorial_one, pow_one, h0, h1]

private lemma taylorWithinEval_unit_two (h : ℝ → ℝ) (hh : ContDiff ℝ ω h) :
    taylorWithinEval h 2 (Set.Icc 0 1) 0 1 =
      h 0 + iteratedDeriv 1 h 0 + (1 / 2 : ℝ) * iteratedDeriv 2 h 0 := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : iteratedDerivWithin 0 h (Set.Icc 0 1) 0 = h 0 := by
    simp only [iteratedDerivWithin_zero]
  have h1 : iteratedDerivWithin 1 h (Set.Icc 0 1) 0 = iteratedDeriv 1 h 0 := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((hh.of_le le_top).contDiffAt) (Set.left_mem_Icc.mpr zero_le_one)]
  have h2 : iteratedDerivWithin 2 h (Set.Icc 0 1) 0 = iteratedDeriv 2 h 0 := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc zero_lt_one)
        ((hh.of_le le_top).contDiffAt) (Set.left_mem_Icc.mpr zero_le_one)]
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero, pow_zero, mul_one,
    Nat.factorial_one, pow_one, Nat.factorial_two, Nat.cast_ofNat, one_pow, smul_eq_mul,
    h0, h1, h2]
  ring

/-- Sharp second-order Taylor remainder bound for `Real.sigmoid`:
`|\sigma(z_0 + \eta) - (\sigma(z_0) + \sigma'(z_0)\eta)| \le \frac{\sqrt{3}}{36} \eta^2`. -/
theorem abs_sigmoid_sub_linear_taylor_le (z₀ η : ℝ) :
    |Real.sigmoid (z₀ + η) - (Real.sigmoid z₀ + deriv Real.sigmoid z₀ * η)| ≤
      (Real.sqrt 3 / 36) * η ^ 2 := by
  have hsig_cd : ContDiff ℝ ω Real.sigmoid := NeuralNetwork.contDiff_sigmoid'
  let h : ℝ → ℝ := fun t ↦ Real.sigmoid (z₀ + t * η)
  have hh : ContDiff ℝ ω h :=
    hsig_cd.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hrem := taylor_mean_remainder_lagrange_iteratedDeriv (f := h) (x := 1) (x₀ := 0) (n := 1)
    zero_ne_one (hh.of_le le_top).contDiffOn
  rw [Set.uIcc_of_le zero_le_one, taylorWithinEval_unit_one h hh] at hrem
  obtain ⟨t', -, ht'⟩ := hrem
  have hh1 : h 1 = Real.sigmoid (z₀ + η) := by simp [h]
  have hh0 : h 0 = Real.sigmoid z₀ := by simp [h]
  have hd1 : iteratedDeriv 1 h 0 = deriv Real.sigmoid z₀ * η := by
    rw [iteratedDeriv_comp_affine_apply hsig_cd z₀ η 0 1, iteratedDeriv_one]
    simp [mul_comm]
  have hd2 : iteratedDeriv 2 h t' = deriv (deriv Real.sigmoid) (z₀ + t' * η) * η ^ 2 := by
    rw [iteratedDeriv_comp_affine_apply hsig_cd z₀ η t' 2,
      ← iteratedDeriv_one (f := Real.sigmoid), ← iteratedDeriv_succ, mul_comm]
  rw [hh1, hh0, hd1, hd2] at ht'
  have hfact : (Nat.factorial (1 + 1) : ℝ) = 2 := by norm_num
  rw [ht', sub_zero, one_pow, mul_one, hfact, abs_div, abs_mul, abs_sq,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h2nd := abs_secondDeriv_sigmoid_le_sharp (z₀ + t' * η)
  calc
    |deriv (deriv Real.sigmoid) (z₀ + t' * η)| * η ^ 2 / 2
        ≤ (Real.sqrt 3 / 18) * η ^ 2 / 2 := by gcongr
    _ = (Real.sqrt 3 / 36) * η ^ 2 := by ring

/-- Numerical second-order Taylor remainder bound for `Real.sigmoid`:
`|\sigma(z_0 + \eta) - (\sigma(z_0) + \sigma'(z_0)\eta)| \le \frac{1}{20} \eta^2`. -/
theorem abs_sigmoid_sub_linear_taylor_le_one_twentieth (z₀ η : ℝ) :
    |Real.sigmoid (z₀ + η) - (Real.sigmoid z₀ + deriv Real.sigmoid z₀ * η)| ≤
      (1 / 20 : ℝ) * η ^ 2 := by
  have hsharp := abs_sigmoid_sub_linear_taylor_le z₀ η
  have hconst : Real.sqrt 3 / 36 ≤ 1 / 20 := by linarith [sqrt_three_lt_nine_fifths]
  exact hsharp.trans (mul_le_mul_of_nonneg_right hconst (sq_nonneg η))

/-- Sharp upper bound on the Lagrangian gradient discrepancy in any real Hilbert space:
`\|\nabla_\delta \mathcal{L}_{\mathrm{aff}}(\delta, \lambda) -
\nabla_\delta \tilde{\mathcal{L}}_{\mathrm{aff}}(\delta, \lambda)\| \le
\frac{\sqrt{3}}{36} \|w\|^3 \|\delta\|^2`. -/
theorem norm_affineLagrangian_grad_discrepancy_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (w : X) (b : ℝ) (x : X) (y r : ℝ) (δ : X)
    (lam : ℝ) :
    ‖gradient (affineExactLagrangian w b x y r · lam) δ -
        gradient (affineQuadLagrangian w b x y r · lam) δ‖ ≤
      (Real.sqrt 3 / 36) * ‖w‖ ^ 3 * ‖δ‖ ^ 2 := by
  rw [gradient_affineExactLagrangian_sub_quad, norm_smul, Real.norm_eq_abs]
  have hinner : ⟪w, x + δ⟫_ℝ + b = (⟪w, x⟫_ℝ + b) + ⟪w, δ⟫_ℝ := by
    rw [inner_add_right]
    ring
  rw [hinner]
  have htay := abs_sigmoid_sub_linear_taylor_le (⟪w, x⟫_ℝ + b) ⟪w, δ⟫_ℝ
  have hcs : ⟪w, δ⟫_ℝ ^ 2 ≤ ‖w‖ ^ 2 * ‖δ‖ ^ 2 := by
    rw [← sq_abs ⟪w, δ⟫_ℝ, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w δ) 2
  calc
    |Real.sigmoid ((⟪w, x⟫_ℝ + b) + ⟪w, δ⟫_ℝ) -
        (Real.sigmoid (⟪w, x⟫_ℝ + b) + deriv Real.sigmoid (⟪w, x⟫_ℝ + b) * ⟪w, δ⟫_ℝ)| * ‖w‖
        ≤ ((Real.sqrt 3 / 36) * ⟪w, δ⟫_ℝ ^ 2) * ‖w‖ :=
          mul_le_mul_of_nonneg_right htay (norm_nonneg w)
    _ ≤ ((Real.sqrt 3 / 36) * (‖w‖ ^ 2 * ‖δ‖ ^ 2)) * ‖w‖ := by
          gcongr
    _ = (Real.sqrt 3 / 36) * ‖w‖ ^ 3 * ‖δ‖ ^ 2 := by ring

/-- Sign invariance of the sharp Lagrangian gradient discrepancy bound under the negated
inner-maximization sign convention (`-L + (λ/2)(‖δ‖² - r²)`). -/
theorem norm_negAffineLagrangian_grad_discrepancy_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (w : X) (b : ℝ) (x : X) (y r : ℝ) (δ : X)
    (lam : ℝ) :
    ‖gradient (fun d ↦ -affineExactLagrangian w b x y r d (-lam)) δ -
        gradient (fun d ↦ -affineQuadLagrangian w b x y r d (-lam)) δ‖ ≤
      (Real.sqrt 3 / 36) * ‖w‖ ^ 3 * ‖δ‖ ^ 2 := by
  have h1 : HasGradientAt (fun d ↦ -affineExactLagrangian w b x y r d (-lam))
      (-((-y + Real.sigmoid (⟪w, x + δ⟫_ℝ + b)) • w + (-lam) • δ)) δ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact (hasGradientAt_affineExactLagrangian w b x y r δ (-lam)).hasFDerivAt.neg
  have h2 : HasGradientAt (fun d ↦ -affineQuadLagrangian w b x y r d (-lam))
      (-((-y + Real.sigmoid (⟪w, x⟫_ℝ + b)) • w +
        (Real.sigmoid (⟪w, x⟫_ℝ + b) * (1 - Real.sigmoid (⟪w, x⟫_ℝ + b)) *
          ⟪w, δ⟫_ℝ) • w +
        (-lam) • δ)) δ := by
    rw [hasGradientAt_iff_hasFDerivAt, map_neg]
    exact (hasGradientAt_affineQuadLagrangian w b x y r δ (-lam)).hasFDerivAt.neg
  rw [h1.gradient, h2.gradient,
    ← (hasGradientAt_affineExactLagrangian w b x y r δ (-lam)).gradient,
    ← (hasGradientAt_affineQuadLagrangian w b x y r δ (-lam)).gradient,
    neg_sub_neg, norm_sub_rev]
  exact norm_affineLagrangian_grad_discrepancy_le w b x y r δ (-lam)

/-- Numerical upper bound `\frac{1}{20} \|w\|^3 \|\delta\|^2` on the Lagrangian gradient
discrepancy. -/
theorem norm_affineLagrangian_grad_discrepancy_le_one_twentieth {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (w : X) (b : ℝ) (x : X) (y r : ℝ) (δ : X) (lam : ℝ) :
    ‖gradient (affineExactLagrangian w b x y r · lam) δ -
        gradient (affineQuadLagrangian w b x y r · lam) δ‖ ≤
      (1 / 20 : ℝ) * ‖w‖ ^ 3 * ‖δ‖ ^ 2 := by
  have hsharp := norm_affineLagrangian_grad_discrepancy_le w b x y r δ lam
  have hconst : Real.sqrt 3 / 36 ≤ 1 / 20 := by linarith [sqrt_three_lt_nine_fifths]
  have hnonneg : 0 ≤ ‖w‖ ^ 3 * ‖δ‖ ^ 2 := by positivity
  calc
    ‖gradient (affineExactLagrangian w b x y r · lam) δ -
        gradient (affineQuadLagrangian w b x y r · lam) δ‖
        ≤ (Real.sqrt 3 / 36) * (‖w‖ ^ 3 * ‖δ‖ ^ 2) := by linarith
    _ ≤ (1 / 20 : ℝ) * (‖w‖ ^ 3 * ‖δ‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hconst hnonneg
    _ = (1 / 20 : ℝ) * ‖w‖ ^ 3 * ‖δ‖ ^ 2 := by ring

private lemma contDiff_logisticLoss (y : ℝ) :
    ContDiff ℝ ω (fun z ↦ logisticLoss z y) := by
  have heq : (fun z ↦ logisticLoss z y) = fun z ↦ -y * z + Real.log (1 + Real.exp z) :=
    funext fun z ↦ logisticLoss_eq_log_one_add_exp z y
  rw [heq]
  refine (contDiff_const.mul contDiff_id).add ?_
  exact (contDiff_const.add Real.contDiff_exp).log fun z ↦ by positivity

private lemma iteratedDeriv_three_logisticLoss (z y : ℝ) :
    iteratedDeriv 3 (fun w ↦ logisticLoss w y) z = deriv (deriv Real.sigmoid) z := by
  have heq : (fun w ↦ logisticLoss w y) = fun w ↦ -y * w + Real.log (1 + Real.exp w) :=
    funext fun w ↦ logisticLoss_eq_log_one_add_exp w y
  have hcd1 : ContDiffAt ℝ 3 (fun w : ℝ ↦ -y * w) z :=
    ((contDiff_const.mul contDiff_id).of_le le_top).contDiffAt
  have hcd2 : ContDiffAt ℝ 3 (fun w : ℝ ↦ Real.log (1 + Real.exp w)) z :=
    (((contDiff_const.add Real.contDiff_exp).log fun w ↦ by positivity).of_le le_top).contDiffAt
  rw [heq, iteratedDeriv_fun_add hcd1 hcd2]
  have hlin : iteratedDeriv 3 (fun w : ℝ ↦ -y * w) z = 0 := by
    have hpow : (fun w : ℝ ↦ -y * w) = fun w : ℝ ↦ -y * w ^ 1 := by ext w; ring
    rw [hpow, iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    simp [Nat.descFactorial]
  have hlog : iteratedDeriv 3 (fun w : ℝ ↦ Real.log (1 + Real.exp w)) z =
      deriv (deriv Real.sigmoid) z := by
    have hs := congrFun (Real.iteratedDeriv_succ_log_one_add_exp 2) z
    rw [hs, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hlin, hlog, zero_add]

/-- Sharp third-order Taylor remainder bound for the affine logistic cross-entropy loss:
`|L(x + \delta) - (L(x) + \langle \nabla L(x), \delta \rangle +
\frac{1}{2}\langle \delta, \nabla^2 L(x) \delta \rangle)| \le
\frac{\sqrt{3}}{108} \|w\|^3 \|\delta\|^3`. -/
theorem abs_affineLogisticLoss_sub_quad_taylor_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (w : X) (b y : ℝ) (x δ : X) :
    |affineLogisticLoss w b y (x + δ) -
        (affineLogisticLoss w b y x + ⟪∇ (affineLogisticLoss w b y) x, δ⟫_ℝ +
          (1 / 2 : ℝ) * ⟪δ, gradHessian (affineLogisticLoss w b y) x δ⟫_ℝ)| ≤
      (Real.sqrt 3 / 108) * ‖w‖ ^ 3 * ‖δ‖ ^ 3 := by
  let z₀ : ℝ := ⟪w, x⟫_ℝ + b
  let η : ℝ := ⟪w, δ⟫_ℝ
  let φ : ℝ → ℝ := fun z ↦ logisticLoss z y
  let h : ℝ → ℝ := fun t ↦ φ (z₀ + t * η)
  have hφ : ContDiff ℝ ω φ := contDiff_logisticLoss y
  have hh : ContDiff ℝ ω h :=
    hφ.comp (contDiff_const.add (contDiff_id.mul contDiff_const))
  have hrem := taylor_mean_remainder_lagrange_iteratedDeriv (f := h) (x := 1) (x₀ := 0) (n := 2)
    zero_ne_one (hh.of_le le_top).contDiffOn
  rw [Set.uIcc_of_le zero_le_one, taylorWithinEval_unit_two h hh] at hrem
  obtain ⟨t', -, ht'⟩ := hrem
  have hinner : ⟪w, x + δ⟫_ℝ + b = z₀ + η := by
    simp only [z₀, η, inner_add_right]
    ring
  have hh1 : h 1 = affineLogisticLoss w b y (x + δ) := by
    simp [h, φ, affineLogisticLoss_def, hinner]
  have hh0 : h 0 = affineLogisticLoss w b y x := by
    simp [h, φ, z₀, affineLogisticLoss_def]
  have hd1 : iteratedDeriv 1 h 0 = ⟪∇ (affineLogisticLoss w b y) x, δ⟫_ℝ := by
    rw [iteratedDeriv_comp_affine_apply hφ z₀ η 0 1, iteratedDeriv_one, zero_mul, add_zero]
    dsimp only [φ]
    rw [(hasDerivAt_logisticLoss z₀ y).deriv, gradient_affineLogisticLoss, inner_smul_left,
      conj_trivial]
    simp only [pow_one, z₀, η]
    ring
  have hd2 : iteratedDeriv 2 h 0 = ⟪δ, gradHessian (affineLogisticLoss w b y) x δ⟫_ℝ := by
    rw [iteratedDeriv_comp_affine_apply hφ z₀ η 0 2, iteratedDeriv_succ, iteratedDeriv_one,
      zero_mul, add_zero]
    dsimp only [φ]
    rw [funext (fun z ↦ (hasDerivAt_logisticLoss z y).deriv),
      (hasDerivAt_deriv_logisticLoss z₀ y).deriv, gradHessian_affineLogisticLoss_apply,
      inner_smul_right, real_inner_comm w δ]
    simp only [z₀, η]
    ring
  have hd3 : iteratedDeriv 3 h t' =
      deriv (deriv Real.sigmoid) (z₀ + t' * η) * η ^ 3 := by
    rw [iteratedDeriv_comp_affine_apply hφ z₀ η t' 3]
    dsimp only [φ]
    rw [iteratedDeriv_three_logisticLoss, mul_comm]
  rw [hh1, hh0, hd1, hd2, hd3] at ht'
  have hfact : (Nat.factorial (2 + 1) : ℝ) = 6 := by norm_num
  rw [ht', sub_zero, one_pow, mul_one, hfact, abs_div, abs_mul, abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have h2nd := abs_secondDeriv_sigmoid_le_sharp (z₀ + t' * η)
  have hcs : |η| ≤ ‖w‖ * ‖δ‖ := abs_real_inner_le_norm w δ
  have hpow : |η| ^ 3 ≤ (‖w‖ * ‖δ‖) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hcs 3
  calc
    |deriv (deriv Real.sigmoid) (z₀ + t' * η)| * |η| ^ 3 / 6
        ≤ (Real.sqrt 3 / 18) * (‖w‖ * ‖δ‖) ^ 3 / 6 := by gcongr
    _ = (Real.sqrt 3 / 108) * ‖w‖ ^ 3 * ‖δ‖ ^ 3 := by ring

/-- Numerical third-order Taylor remainder bound `\frac{1}{60} \|w\|^3 \|\delta\|^3` for
`affineLogisticLoss`. -/
theorem abs_affineLogisticLoss_sub_quad_taylor_le_one_sixtieth {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (w : X) (b y : ℝ) (x δ : X) :
    |affineLogisticLoss w b y (x + δ) -
        (affineLogisticLoss w b y x + ⟪∇ (affineLogisticLoss w b y) x, δ⟫_ℝ +
          (1 / 2 : ℝ) * ⟪δ, gradHessian (affineLogisticLoss w b y) x δ⟫_ℝ)| ≤
      (1 / 60 : ℝ) * ‖w‖ ^ 3 * ‖δ‖ ^ 3 := by
  have hsharp := abs_affineLogisticLoss_sub_quad_taylor_le w b y x δ
  have hconst : Real.sqrt 3 / 108 ≤ 1 / 60 := by linarith [sqrt_three_lt_nine_fifths]
  have hnonneg : 0 ≤ ‖w‖ ^ 3 * ‖δ‖ ^ 3 := by positivity
  calc
    |affineLogisticLoss w b y (x + δ) -
        (affineLogisticLoss w b y x + ⟪∇ (affineLogisticLoss w b y) x, δ⟫_ℝ +
          (1 / 2 : ℝ) * ⟪δ, gradHessian (affineLogisticLoss w b y) x δ⟫_ℝ)|
        ≤ (Real.sqrt 3 / 108) * (‖w‖ ^ 3 * ‖δ‖ ^ 3) := by linarith
    _ ≤ (1 / 60 : ℝ) * (‖w‖ ^ 3 * ‖δ‖ ^ 3) :=
          mul_le_mul_of_nonneg_right hconst hnonneg
    _ = (1 / 60 : ℝ) * ‖w‖ ^ 3 * ‖δ‖ ^ 3 := by ring

/-- Coordinate-wise `[0, 1]` normalization bound: if `|\delta_i| \le 1` for every coordinate
`i : Fin n`, then `\|\delta\|_2^2 \le n`. -/
theorem norm_sq_le_of_abs_coord_le_one {n : ℕ} (δ : EuclideanSpace ℝ (Fin n))
    (hδ : ∀ i : Fin n, |δ i| ≤ 1) :
    ‖δ‖ ^ 2 ≤ n := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs]
  calc
    ∑ i : Fin n, |δ i| ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi := hδ i
      nlinarith [abs_nonneg (δ i)]
    _ = n := by simp

/-- Trust-region radius scaling at `r = 1 / 10`: `\|\delta\| \le r` implies
`\|\delta\|^2 \cdot (1 / 10) \le 1 / 1000`. -/
theorem affineError_radius_one_tenth_bound {X : Type*} [NormedAddCommGroup X]
    {δ : X} {r : ℝ} (hr : r = 1 / 10) (hδ : ‖δ‖ ≤ r) :
    ‖δ‖ ^ 2 * (1 / 10 : ℝ) ≤ 1 / 1000 := by
  subst hr
  have hsq : ‖δ‖ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg δ) hδ 2
  nlinarith

/-- Combined curvature-radius bound at `r = 1 / 10`: `\|\delta\| \le r` implies
`\|\delta\|^2 |\sigma''(z)| \le 1 / 1000` for every `z : ℝ`. -/
theorem affineError_secondDeriv_radius_one_tenth_bound {X : Type*} [NormedAddCommGroup X]
    {δ : X} {r : ℝ} (hr : r = 1 / 10) (hδ : ‖δ‖ ≤ r) (z : ℝ) :
    ‖δ‖ ^ 2 * |deriv (deriv Real.sigmoid) z| ≤ 1 / 1000 := by
  have h1 := mul_le_mul_of_nonneg_left (abs_secondDeriv_sigmoid_le_one_tenth z)
    (sq_nonneg ‖δ‖)
  exact h1.trans (affineError_radius_one_tenth_bound hr hδ)

end TaylorRemainder

/-! ### Concrete Two-Dimensional Euclidean Witness -/

section Witness

/-- Concrete non-degenerate 2D logistic model witness on `EuclideanSpace ℝ (Fin 2)` with
`w = (1, 1)`, `b = -1`, `x = (0.4, 0.4)`, `y = 1`, and `r = 0.18`, instantiating convexity,
exact gradient, positive semidefinite rank-1 Hessian, Lagrangian gradient discrepancy bound, and
third-order Taylor remainder bound. -/
theorem affineLogistic_fin2_witness :
    ∃ (w x δ : EuclideanSpace ℝ (Fin 2)) (b y r lam : ℝ),
      w = WithLp.toLp 2 ![1, 1] ∧ b = -1 ∧
      x = WithLp.toLp 2 ![2 / 5, 2 / 5] ∧ y = 1 ∧ r = 9 / 50 ∧
      w ≠ 0 ∧ δ ≠ 0 ∧ ‖δ‖ ≤ r ∧
      ConvexOn ℝ Set.univ (affineLogisticLoss w b y) ∧
      HasGradientAt (affineLogisticLoss w b y)
        ((-y + Real.sigmoid (⟪w, x⟫_ℝ + b)) • w) x ∧
      (affineLogisticHessianMatrix w.ofLp x.ofLp b).PosSemidef ∧
      ‖gradient (affineExactLagrangian w b x y r · lam) δ -
        gradient (affineQuadLagrangian w b x y r · lam) δ‖ ≤
        (1 / 20 : ℝ) * ‖w‖ ^ 3 * ‖δ‖ ^ 2 ∧
      |affineLogisticLoss w b y (x + δ) -
        (affineLogisticLoss w b y x + ⟪∇ (affineLogisticLoss w b y) x, δ⟫_ℝ +
          (1 / 2 : ℝ) * ⟪δ, gradHessian (affineLogisticLoss w b y) x δ⟫_ℝ)| ≤
        (1 / 60 : ℝ) * ‖w‖ ^ 3 * ‖δ‖ ^ 3 := by
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 5, 2 / 5]
  let δ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 10, 1 / 10]
  have hw_ne : w ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [w] at h0
  have hδ_ne : δ ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [δ] at h0
  have hδ_norm : ‖δ‖ ≤ 9 / 50 := by
    have hsq : ‖δ‖ ^ 2 ≤ (9 / 50 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [δ]
      norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  exact ⟨w, x, δ, -1, 1, 9 / 50, 1, rfl, rfl, rfl, rfl, rfl, hw_ne, hδ_ne, hδ_norm,
    convexOn_affineLogisticLoss w (-1) 1,
    hasGradientAt_affineLogisticLoss w (-1) 1 x,
    affineLogisticHessianMatrix_posSemidef w.ofLp x.ofLp (-1),
    norm_affineLagrangian_grad_discrepancy_le_one_twentieth w (-1) x 1 (9 / 50) δ 1,
    abs_affineLogisticLoss_sub_quad_taylor_le_one_sixtieth w (-1) 1 x δ⟩

end Witness

end Optimization
end Papers.arxiv_2401_02012
