module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjiang Lei, Xiaqiu Wu, Ki-Hong Park,
   Gaofeng Pan, "3D Trajectory Design for Energy-constrained Aerial CRNs Under Probabilistic LoS
   Channel", arXiv:2406.01313 (v1), https://arxiv.org/abs/2406.01313v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Optimization.Convex.TangentMinorant
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Joint Convexity of the Logarithmic Rate Kernel and Inverse-Product Slack Kernel

Formalizes under standard Lean axioms the joint convexity results from Hongjiang Lei, Xiaqiu Wu,
Ki-Hong Park, and Gaofeng Pan, *3D Trajectory Design for Energy-constrained Aerial CRNs Under
Probabilistic LoS Channel* (`arXiv:2406.01313v1`).

## Main declarations

- `posQuadrant`, `isOpen_posQuadrant`, `convex_posQuadrant`: open positive quadrant domain in
  `EuclideanSpace ℝ (Fin 2)`.
- `logRateKernel`, `logRateKernel2D`, `logRateGrad`, `logRateHessian`,
  `hasFDerivAt_logRateKernel2D`, `hasGradientAt_logRateKernel2D`, `gradient_logRateKernel2D`,
  `hasFDerivAt_gradient_logRateKernel2D`: bivariate rate kernel, gradient, and Hessian.
- `log2_one_add_ge`, `log2_one_add_inv_ge`, `logRateHessian_det_ge`,
  `logRateHessian_det_nonneg`, `zero_le_inner_logRateHessian`, `convexOn_logRateKernel2D`:
  Hessian positive semidefiniteness and Lemma 1 via `TauCeti.convexOn_of_hasFDerivAt_gradient`.
- `rateSlackTaylor`, `rateSlackTaylor_self`, `rateSlackTaylor_le`: first-order Taylor lower
  bound via `ConvexOn.add_fderiv_le_of_hasFDerivAt`.
- `invMulKernel`, `convexOn_invMulKernel2D`: joint convexity of `c / (x * y)` on `posQuadrant`.
- `logRateKernel_strict_convex_witness`: concrete strict-convexity witness.

## Source correspondence

- `arXiv:2406.01313v1`, `double.tex`: Lemma 1 (`double.tex:665`), first-order Taylor expansion
  `(21)` (`double.tex:670-677`), interference slack kernel in `(16a)`
  (`double.tex:584`), and Appendix A (compiled eqs. `(32)`–`(34)`).

## Formalization Notes

- Appendix A, compiled eq. `(34)` (`double.tex:1067`): omits a factor of `2`
  in the intermediate lower bound before subtracting the cross term; Lean proves the sharper
  `(3 * y + A)` numerator and deduces the final `y` numerator inequality `logRateHessian_det_ge`.
-/

public section

namespace Papers.arxiv_2406_01313

open Filter Set
open scoped Gradient RealInnerProductSpace Topology

/-! ### 1. Open positive quadrant in `ℝ²` -/

/-- The open positive quadrant `{(x, y) ∈ ℝ² | 0 < x ∧ 0 < y}`. -/
def posQuadrant : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 < p 0 ∧ 0 < p 1}

/-- Definitional unfolding of `posQuadrant`. -/
theorem posQuadrant_def :
    posQuadrant = {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ 0 < p 1} := by
  rfl

/-- Membership characterization for `posQuadrant`. -/
@[simp, grind =]
theorem mem_posQuadrant_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ posQuadrant ↔ 0 < p 0 ∧ 0 < p 1 := by
  rfl

/-- The positive quadrant `posQuadrant` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_posQuadrant : IsOpen posQuadrant := by
  have h0 : IsOpen ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Ioi 0) :=
    isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
  have h1 : IsOpen ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Set.Ioi 0) :=
    isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
  simpa [posQuadrant_def, Set.preimage, Set.ofPred_and] using h0.inter h1

/-- The positive quadrant `posQuadrant` is convex in `EuclideanSpace ℝ (Fin 2)`. -/
theorem convex_posQuadrant : Convex ℝ posQuadrant := by
  have h0 : Convex ℝ ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) ⁻¹' Set.Ioi 0) :=
    (convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap
  have h1 : Convex ℝ ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) ⁻¹' Set.Ioi 0) :=
    (convex_Ioi (0 : ℝ)).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).toLinearMap
  simpa [posQuadrant_def, Set.preimage, Set.ofPred_and] using h0.inter h1

/-! ### 2. Logarithmic rate kernel `logRateKernel` -/

/-- Bivariate logarithmic rate kernel `f(A, x, y) = (1 / x) * log₂(1 + A / y)`. -/
noncomputable def logRateKernel (A x y : ℝ) : ℝ :=
  (1 / x) * Real.logb 2 (1 + A / y)

/-- Definitional unfolding of `logRateKernel`. -/
theorem logRateKernel_def (A x y : ℝ) :
    logRateKernel A x y = (1 / x) * Real.logb 2 (1 + A / y) := by
  rfl

/-- At `A = 0`, the logarithmic rate kernel vanishes identically. -/
@[simp]
theorem logRateKernel_zero (x y : ℝ) : logRateKernel 0 x y = 0 := by
  simp [logRateKernel_def]

/-- Nonnegativity of `logRateKernel` on the nonnegative orthant. -/
theorem logRateKernel_nonneg {A x y : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ logRateKernel A x y := by
  rw [logRateKernel_def]
  refine mul_nonneg (one_div_nonneg.mpr hx) ?_
  exact Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (div_nonneg hA hy))

/-- Antitonicity of `logRateKernel A x y` in its first variable `x > 0`. -/
theorem logRateKernel_antitone_left {A y x₁ x₂ : ℝ} (hA : 0 ≤ A) (hy : 0 ≤ y)
    (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) :
    logRateKernel A x₂ y ≤ logRateKernel A x₁ y := by
  rw [logRateKernel_def, logRateKernel_def]
  have hlog : 0 ≤ Real.logb 2 (1 + A / y) :=
    Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (div_nonneg hA hy))
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hx₁ hx) hlog

/-- Antitonicity of `logRateKernel A x y` in its second variable `y > 0`. -/
theorem logRateKernel_antitone_right {A x y₁ y₂ : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x)
    (hy₁ : 0 < y₁) (hy : y₁ ≤ y₂) :
    logRateKernel A x y₂ ≤ logRateKernel A x y₁ := by
  rw [logRateKernel_def, logRateKernel_def]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr hx)
  refine Real.logb_le_logb_of_le one_lt_two ?_ ?_
  · have : 0 ≤ A / y₂ := div_nonneg hA (hy₁.trans_le hy).le
    linarith
  · exact add_le_add_right (div_le_div_of_nonneg_left hA hy₁ hy) 1

/-- Euclidean 2D packaging `p ↦ logRateKernel A (p 0) (p 1)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def logRateKernel2D (A : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  logRateKernel A (p 0) (p 1)

/-- Unapplied definitional unfolding of `logRateKernel2D`. -/
theorem logRateKernel2D_def (A : ℝ) :
    logRateKernel2D A = fun p : EuclideanSpace ℝ (Fin 2) ↦ logRateKernel A (p 0) (p 1) := by
  rfl

/-- Pointwise evaluation of `logRateKernel2D`. -/
@[simp]
theorem logRateKernel2D_apply (A : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    logRateKernel2D A p = logRateKernel A (p 0) (p 1) := by
  rfl

/-! ### 3. Explicit gradient and Fréchet derivative of `logRateKernel2D` -/

/-- Explicit gradient vector `∇f(x, y)` from Appendix A (`[- (1/x²) log₂(1 + A/y),
`- A log₂(e) / (x y² (1 + A/y))]`). -/
noncomputable def logRateGrad (A x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-((1 / x ^ 2) * Real.logb 2 (1 + A / y)),
    -(A * Real.logb 2 (Real.exp 1) / (x * y ^ 2 * (1 + A / y)))]

/-- Definitional unfolding of `logRateGrad`. -/
theorem logRateGrad_def (A x y : ℝ) :
    logRateGrad A x y =
      !₂[-((1 / x ^ 2) * Real.logb 2 (1 + A / y)),
        -(A * Real.logb 2 (Real.exp 1) / (x * y ^ 2 * (1 + A / y)))] := by
  rfl

/-- First coordinate of `logRateGrad`. -/
@[simp]
theorem logRateGrad_apply_zero (A x y : ℝ) :
    logRateGrad A x y 0 = -((1 / x ^ 2) * Real.logb 2 (1 + A / y)) := by
  rfl

/-- Second coordinate of `logRateGrad`. -/
@[simp]
theorem logRateGrad_apply_one (A x y : ℝ) :
    logRateGrad A x y 1 = -(A * Real.logb 2 (Real.exp 1) / (x * y ^ 2 * (1 + A / y))) := by
  rfl

private lemma logb_two_exp_one : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by
  rw [Real.logb, Real.log_exp, one_div]

private lemma toDual_fin2_eq_innerSL (v : EuclideanSpace ℝ (Fin 2)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v = innerSL ℝ v := by
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

private lemma innerSL_fin2_eq_linComb (a b : ℝ) :
    innerSL ℝ (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • EuclideanSpace.proj (𝕜 := ℝ) 0 + b • EuclideanSpace.proj (𝕜 := ℝ) 1 := by
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma hasFDerivAt_logb_one_add_div {A : ℝ} (hA : 0 ≤ A)
    {p : EuclideanSpace ℝ (Fin 2)} (hp1 : 0 < p 1) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.logb 2 (1 + A / q 1))
      ((-(A / (Real.log 2 * p 1 ^ 2 * (1 + A / p 1)))) •
        EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  have hy1 : 0 < 1 + A / p 1 := by positivity
  have hinv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 1)⁻¹)
      ((-(p 1 ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) 1) p :=
    (hasDerivAt_inv hp1.ne').comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have harg : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ 1 + A / q 1)
      ((-(A / p 1 ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    have hmul := (hinv.const_mul A).const_add 1
    have heq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ 1 + A / q 1) =
        fun q ↦ 1 + A * (q 1)⁻¹ := by
      ext q; simp [div_eq_mul_inv]
    rw [heq]
    refine hmul.congr_fderiv ?_
    ext v
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  have hlog : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.log (1 + A / q 1))
      ((1 + A / p 1)⁻¹ • ((-(A / p 1 ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) 1)) p :=
    harg.log hy1.ne'
  have hlogb := hlog.const_mul (Real.log 2)⁻¹
  have heq2 : (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.logb 2 (1 + A / q 1)) =
      fun q ↦ (Real.log 2)⁻¹ * Real.log (1 + A / q 1) := by
    ext q; simp [Real.logb, div_eq_mul_inv, mul_comm]
  rw [heq2]
  refine hlogb.congr_fderiv ?_
  ext v
  simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hp1.ne', hy1.ne']

/-- Fréchet derivative of `logRateKernel2D A` on the open positive quadrant. -/
theorem hasFDerivAt_logRateKernel2D {A : ℝ} (hA : 0 ≤ A) {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    HasFDerivAt (logRateKernel2D A) (innerSL ℝ (logRateGrad A (p 0) (p 1))) p := by
  have hxinv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0)⁻¹)
      ((-(p 0 ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) 0) p :=
    (hasDerivAt_inv hp0.ne').comp_hasFDerivAt p (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have hlogb := hasFDerivAt_logb_one_add_div hA hp1
  have hprod := hxinv.mul hlogb
  have heq : logRateKernel2D A =
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0)⁻¹) *
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.logb 2 (1 + A / q 1)) := by
    ext q; simp [logRateKernel2D_apply, logRateKernel_def, one_div]
  rw [heq]
  refine hprod.congr_fderiv ?_
  rw [logRateGrad_def, innerSL_fin2_eq_linComb, logb_two_exp_one]
  ext v
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hy1 : 1 + A / p 1 ≠ 0 := by positivity
  field_simp [hp0.ne', hp1.ne']
  ring

/-- Gradient of `logRateKernel2D A` on the open positive quadrant. -/
theorem hasGradientAt_logRateKernel2D {A : ℝ} (hA : 0 ≤ A) {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    HasGradientAt (logRateKernel2D A) (logRateGrad A (p 0) (p 1)) p := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_fin2_eq_innerSL]
  exact hasFDerivAt_logRateKernel2D hA hp0 hp1

/-- Differentiability of `logRateKernel2D A` on the open positive quadrant. -/
theorem differentiableAt_logRateKernel2D {A : ℝ} (hA : 0 ≤ A) {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    DifferentiableAt ℝ (logRateKernel2D A) p :=
  (hasFDerivAt_logRateKernel2D hA hp0 hp1).differentiableAt

/-- Explicit value of `∇ (logRateKernel2D A) p` on the open positive quadrant. -/
theorem gradient_logRateKernel2D {A : ℝ} (hA : 0 ≤ A) {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    ∇ (logRateKernel2D A) p = logRateGrad A (p 0) (p 1) :=
  (hasGradientAt_logRateKernel2D hA hp0 hp1).gradient

/-! ### 4. Explicit Hessian and Fréchet derivative of `∇ (logRateKernel2D A)` -/

/-- Explicit `2 × 2` Hessian matrix of `logRateKernel` from Appendix A. -/
noncomputable def logRateHessian (A x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 / x ^ 3 * Real.logb 2 (1 + A / y),
    A * Real.logb 2 (Real.exp 1) / (x ^ 2 * y ^ 2 * (1 + A / y));
    A * Real.logb 2 (Real.exp 1) / (x ^ 2 * y ^ 2 * (1 + A / y)),
    A * (2 * y + A) * Real.logb 2 (Real.exp 1) / (x * y ^ 4 * (1 + A / y) ^ 2)]

/-- Definitional unfolding of `logRateHessian`. -/
theorem logRateHessian_def (A x y : ℝ) :
    logRateHessian A x y =
      !![2 / x ^ 3 * Real.logb 2 (1 + A / y),
        A * Real.logb 2 (Real.exp 1) / (x ^ 2 * y ^ 2 * (1 + A / y));
        A * Real.logb 2 (Real.exp 1) / (x ^ 2 * y ^ 2 * (1 + A / y)),
        A * (2 * y + A) * Real.logb 2 (Real.exp 1) / (x * y ^ 4 * (1 + A / y) ^ 2)] := by
  rfl

/-- `(0, 0)` entry of `logRateHessian`. -/
@[simp]
theorem logRateHessian_apply_zero_zero (A x y : ℝ) :
    logRateHessian A x y 0 0 = 2 / x ^ 3 * Real.logb 2 (1 + A / y) := by
  rfl

/-- `(0, 1)` entry of `logRateHessian`. -/
@[simp]
theorem logRateHessian_apply_zero_one (A x y : ℝ) :
    logRateHessian A x y 0 1 = A * Real.logb 2 (Real.exp 1) / (x ^ 2 * y ^ 2 * (1 + A / y)) := by
  rfl

/-- `(1, 0)` entry of `logRateHessian`. -/
@[simp]
theorem logRateHessian_apply_one_zero (A x y : ℝ) :
    logRateHessian A x y 1 0 = A * Real.logb 2 (Real.exp 1) / (x ^ 2 * y ^ 2 * (1 + A / y)) := by
  rfl

/-- `(1, 1)` entry of `logRateHessian`. -/
@[simp]
theorem logRateHessian_apply_one_one (A x y : ℝ) :
    logRateHessian A x y 1 1 =
      A * (2 * y + A) * Real.logb 2 (Real.exp 1) / (x * y ^ 4 * (1 + A / y) ^ 2) := by
  rfl

private lemma hasFDerivAt_logRateGrad_zero {A : ℝ} (hA : 0 ≤ A) {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ logRateGrad A (q 0) (q 1) 0)
      ((logRateHessian A (p 0) (p 1) 0 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (logRateHessian A (p 0) (p 1) 0 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  have hx2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 ^ 2)
      ((2 * p 0) • EuclideanSpace.proj (𝕜 := ℝ) 0) p := by
    have hpow := (hasDerivAt_pow 2 (p 0)).comp_hasFDerivAt p
      (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
    refine hpow.congr_fderiv ?_
    ext v
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  have hinv : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ 1 / q 0 ^ 2)
      ((-(2 * p 0 / (p 0 ^ 2) ^ 2)) • EuclideanSpace.proj (𝕜 := ℝ) 0) p := by
    have h := (hasDerivAt_inv (pow_ne_zero 2 hp0.ne')).comp_hasFDerivAt p hx2
    have heq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ 1 / q 0 ^ 2) = fun q ↦ (q 0 ^ 2)⁻¹ := by
      ext q; simp [one_div]
    rw [heq]
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  have hprod := (hinv.mul (hasFDerivAt_logb_one_add_div hA hp1)).neg
  have heq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ logRateGrad A (q 0) (q 1) 0) =
      -((fun q : EuclideanSpace ℝ (Fin 2) ↦ 1 / q 0 ^ 2) *
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ Real.logb 2 (1 + A / q 1))) := by
    ext q; simp [logRateGrad_apply_zero]
  rw [heq]
  refine hprod.congr_fderiv ?_
  ext v
  simp only [logRateHessian_apply_zero_zero, logRateHessian_apply_zero_one, logb_two_exp_one,
    add_apply, smul_apply, neg_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hy1 : 1 + A / p 1 ≠ 0 := by positivity
  field_simp [hp0.ne', hp1.ne']
  ring

private lemma hasFDerivAt_logRateGrad_one {A : ℝ} (hA : 0 ≤ A) {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ logRateGrad A (q 0) (q 1) 1)
      ((logRateHessian A (p 0) (p 1) 1 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (logRateHessian A (p 0) (p 1) 1 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
  have hx : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) p := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have hy : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) p := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have hquad : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 ^ 2 + A * q 1)
      ((2 * p 1 + A) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    have hpow := (hasDerivAt_pow 2 (p 1)).comp_hasFDerivAt p hy
    have hsum := hpow.add (hy.const_mul A)
    refine hsum.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  have hden := hx.mul hquad
  have hden_pos : 0 < p 0 * (p 1 ^ 2 + A * p 1) := by positivity
  have hinv := (hasDerivAt_inv hden_pos.ne').comp_hasFDerivAt p hden
  have hscale := hinv.const_mul (-(A * Real.logb 2 (Real.exp 1)))
  have hev : (fun q : EuclideanSpace ℝ (Fin 2) ↦ logRateGrad A (q 0) (q 1) 1) =ᶠ[𝓝 p]
      fun q ↦ -(A * Real.logb 2 (Real.exp 1)) * (q 0 * (q 1 ^ 2 + A * q 1))⁻¹ := by
    filter_upwards [isOpen_posQuadrant.mem_nhds ⟨hp0, hp1⟩] with q ⟨_, hq1⟩
    rw [logRateGrad_apply_one, div_eq_mul_inv, neg_mul]
    congr 2
    field_simp [hq1.ne']
  refine (hscale.congr_of_eventuallyEq hev).congr_fderiv ?_
  ext v
  simp only [logRateHessian_apply_one_zero, logRateHessian_apply_one_one,
    add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  have hy1 : 1 + A / p 1 ≠ 0 := by positivity
  field_simp [hp0.ne', hp1.ne']
  ring

/-- Fréchet derivative of `∇ (logRateKernel2D A)` equals the Euclidean operator of
`logRateHessian` on `posQuadrant`. -/
theorem hasFDerivAt_gradient_logRateKernel2D {A : ℝ} (hA : 0 ≤ A)
    {p : EuclideanSpace ℝ (Fin 2)} (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    HasFDerivAt (∇ (logRateKernel2D A))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (logRateHessian A (p 0) (p 1))) p := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (logRateHessian A (p 0) (p 1) 0 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (logRateHessian A (p 0) (p 1) 0 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (logRateHessian A (p 0) (p 1) 1 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (logRateHessian A (p 0) (p 1) 1 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hpi : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ fun i : Fin 2 ↦
      logRateGrad A (q 0) (q 1) i) (ContinuousLinearMap.pi ![L0, L1]) p := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hasFDerivAt_logRateGrad_zero hA hp0 hp1
    · exact hasFDerivAt_logRateGrad_one hA hp0 hp1
  have hgrad_explicit : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ logRateGrad A (q 0) (q 1))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (logRateHessian A (p 0) (p 1))) p := by
    have hcomp := (PiLp.hasFDerivAt_toLp (E := fun _ : Fin 2 ↦ ℝ) 2
      (fun i ↦ logRateGrad A (p 0) (p 1) i)).comp p hpi
    refine hcomp.congr_fderiv ?_
    ext v i
    fin_cases i <;>
      simp [L0, L1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine hgrad_explicit.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_posQuadrant.mem_nhds ⟨hp0, hp1⟩] with q ⟨hq0, hq1⟩
  exact gradient_logRateKernel2D hA hq0 hq1

/-! ### 5. Appendix A logarithmic inequality and Hessian positive semidefiniteness -/

/-- Logarithmic tangent bound `t * log₂(e) / (1 + t) ≤ log₂(1 + t)` for `0 ≤ t`. -/
theorem log2_one_add_ge {t : ℝ} (ht : 0 ≤ t) :
    t * Real.logb 2 (Real.exp 1) / (1 + t) ≤ Real.logb 2 (1 + t) := by
  have h1t : 0 < 1 + t := by linarith
  have hlog : 1 - (1 + t)⁻¹ ≤ Real.log (1 + t) := Real.one_sub_inv_le_log_of_pos h1t
  have hfrac : 1 - (1 + t)⁻¹ = t / (1 + t) := by
    field_simp [h1t.ne']
    ring
  rw [hfrac] at hlog
  rw [logb_two_exp_one, Real.logb]
  have hdiv := div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
  convert hdiv using 1
  ring

/-- Appendix A reciprocal-argument bound `log₂(e) / (1 + u) ≤ log₂(1 + 1 / u)` for `0 < u`. -/
theorem log2_one_add_inv_ge {u : ℝ} (hu : 0 < u) :
    Real.logb 2 (Real.exp 1) / (1 + u) ≤ Real.logb 2 (1 + 1 / u) := by
  have h := log2_one_add_ge (one_div_nonneg.mpr hu.le)
  convert h using 1
  field_simp [hu.ne']
  ring

/-- Sharp lower bound on `det (logRateHessian A x y)` from Appendix A. -/
theorem logRateHessian_det_ge {A x y : ℝ} (hA : 0 ≤ A) (hx : 0 < x) (hy : 0 < y) :
    A ^ 2 * y * (Real.logb 2 (Real.exp 1)) ^ 2 /
        (x ^ 4 * y ^ 4 * (1 + A / y) ^ 2 * (y + A)) ≤
      Matrix.det (logRateHessian A x y) := by
  rw [Matrix.det_fin_two]
  simp only [logRateHessian_apply_zero_zero, logRateHessian_apply_zero_one,
    logRateHessian_apply_one_zero, logRateHessian_apply_one_one]
  have h1Ay : 0 < 1 + A / y := by positivity
  have hyA : 0 < y + A := by positivity
  have hlog2e : 0 < Real.logb 2 (Real.exp 1) := by
    rw [logb_two_exp_one]
    exact inv_pos.mpr (Real.log_pos one_lt_two)
  have hlog : A * Real.logb 2 (Real.exp 1) / (y + A) ≤ Real.logb 2 (1 + A / y) := by
    have h := log2_one_add_ge (div_nonneg hA hy.le)
    convert h using 1
    field_simp [hy.ne']
  have hcoef : 0 ≤ 2 / x ^ 3 * (A * (2 * y + A) * Real.logb 2 (Real.exp 1) /
      (x * y ^ 4 * (1 + A / y) ^ 2)) := by positivity
  have hstep := mul_le_mul_of_nonneg_right hlog hcoef
  have hid1 : A * Real.logb 2 (Real.exp 1) / (y + A) *
      (2 / x ^ 3 * (A * (2 * y + A) * Real.logb 2 (Real.exp 1) /
        (x * y ^ 4 * (1 + A / y) ^ 2))) -
      (A * Real.logb 2 (Real.exp 1) / (x ^ 2 * y ^ 2 * (1 + A / y))) *
        (A * Real.logb 2 (Real.exp 1) / (x ^ 2 * y ^ 2 * (1 + A / y))) =
      A ^ 2 * (3 * y + A) * (Real.logb 2 (Real.exp 1)) ^ 2 /
        (x ^ 4 * y ^ 4 * (1 + A / y) ^ 2 * (y + A)) := by
    field_simp [hx.ne', hy.ne', h1Ay.ne', hyA.ne']
    ring
  have hmono : A ^ 2 * y * (Real.logb 2 (Real.exp 1)) ^ 2 /
      (x ^ 4 * y ^ 4 * (1 + A / y) ^ 2 * (y + A)) ≤
      A ^ 2 * (3 * y + A) * (Real.logb 2 (Real.exp 1)) ^ 2 /
        (x ^ 4 * y ^ 4 * (1 + A / y) ^ 2 * (y + A)) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hyl : y ≤ 3 * y + A := by linarith
    have hc : 0 ≤ A ^ 2 * (Real.logb 2 (Real.exp 1)) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hyl hc]
  calc
    A ^ 2 * y * (Real.logb 2 (Real.exp 1)) ^ 2 /
        (x ^ 4 * y ^ 4 * (1 + A / y) ^ 2 * (y + A))
      ≤ A ^ 2 * (3 * y + A) * (Real.logb 2 (Real.exp 1)) ^ 2 /
          (x ^ 4 * y ^ 4 * (1 + A / y) ^ 2 * (y + A)) := hmono
    _ = _ := hid1.symm
    _ ≤ _ := by linarith

/-- Nonnegativity of `det (logRateHessian A x y)` on `posQuadrant`. -/
theorem logRateHessian_det_nonneg {A x y : ℝ} (hA : 0 ≤ A) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ Matrix.det (logRateHessian A x y) :=
  le_trans (by positivity) (logRateHessian_det_ge hA hx hy)

private lemma inner_toEuclideanCLM_nonneg_of_symm (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : M 1 0 = M 0 1) (h00 : 0 ≤ M 0 0) (h11 : 0 ≤ M 1 1) (hdet : 0 ≤ M.det)
    (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) v := by
  have hinner : inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) v =
      M 0 0 * v 0 ^ 2 + 2 * M 0 1 * v 0 * v 1 + M 1 1 * v 1 ^ 2 := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.toEuclideanCLM_apply_apply,
      RCLike.inner_apply, conj_trivial, hsym]
    ring
  rw [hinner]
  rw [Matrix.det_fin_two, hsym] at hdet
  rcases eq_or_lt_of_le h00 with hzero | hpos
  · have hb : M 0 1 = 0 := by
      rw [← hzero] at hdet
      nlinarith [sq_nonneg (M 0 1)]
    rw [← hzero, hb]
    nlinarith [sq_nonneg (v 1)]
  · have hmul : 0 ≤ M 0 0 * (M 0 0 * v 0 ^ 2 + 2 * M 0 1 * v 0 * v 1 + M 1 1 * v 1 ^ 2) := by
      have hsq : M 0 0 * (M 0 0 * v 0 ^ 2 + 2 * M 0 1 * v 0 * v 1 + M 1 1 * v 1 ^ 2) =
          (M 0 0 * v 0 + M 0 1 * v 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 * M 0 1) * v 1 ^ 2 := by
        ring
      rw [hsq]
      exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right hmul hpos

/-- The Hessian operator `Matrix.toEuclideanCLM (𝕜 := ℝ) (logRateHessian A x y)` is positive
semidefinite for `0 ≤ A`, `0 < x`, `0 < y`. -/
theorem zero_le_inner_logRateHessian {A x y : ℝ} (hA : 0 ≤ A) (hx : 0 < x) (hy : 0 < y)
    (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (logRateHessian A x y) v) v := by
  refine inner_toEuclideanCLM_nonneg_of_symm (logRateHessian A x y) (by rfl) ?_ ?_
    (logRateHessian_det_nonneg hA hx hy) v
  · simp only [logRateHessian_apply_zero_zero]
    exact mul_nonneg (by positivity)
      (Real.logb_nonneg one_lt_two (le_add_of_nonneg_right (div_nonneg hA hy.le)))
  · simp only [logRateHessian_apply_one_one]
    have hlog2e : 0 ≤ Real.logb 2 (Real.exp 1) := by
      rw [logb_two_exp_one]
      exact inv_nonneg.mpr (Real.log_pos one_lt_two).le
    positivity

/-! ### 6. Lemma 1: Joint convexity of `logRateKernel2D` on `posQuadrant` -/

/-- **Lemma 1** (`double.tex`): for any `0 ≤ A`, `(x, y) ↦ (1 / x) * log₂(1 + A / y)` is jointly
convex on the open positive quadrant `{(x, y) | 0 < x ∧ 0 < y}`. -/
theorem convexOn_logRateKernel2D {A : ℝ} (hA : 0 ≤ A) :
    ConvexOn ℝ posQuadrant (logRateKernel2D A) := by
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_posQuadrant isOpen_posQuadrant
    (H := fun p ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (logRateHessian A (p 0) (p 1)))
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp v ↦ ?_)
  · rcases (mem_posQuadrant_iff p).mp hp with ⟨hp0, hp1⟩
    exact differentiableAt_logRateKernel2D hA hp0 hp1
  · rcases (mem_posQuadrant_iff p).mp hp with ⟨hp0, hp1⟩
    exact hasFDerivAt_gradient_logRateKernel2D hA hp0 hp1
  · rcases (mem_posQuadrant_iff p).mp hp with ⟨hp0, hp1⟩
    exact zero_le_inner_logRateHessian hA hp0 hp1 v

/-- Scalarized bivariate convex combination inequality for `logRateKernel`. -/
theorem logRateKernel_convex_comb {A x₁ y₁ x₂ y₂ w₁ w₂ : ℝ} (hA : 0 ≤ A)
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hx₂ : 0 < x₂) (hy₂ : 0 < y₂)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1) :
    logRateKernel A (w₁ * x₁ + w₂ * x₂) (w₁ * y₁ + w₂ * y₂) ≤
      w₁ * logRateKernel A x₁ y₁ + w₂ * logRateKernel A x₂ y₂ := by
  have hp₁ : (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) ∈ posQuadrant := ⟨hx₁, hy₁⟩
  have hp₂ : (!₂[x₂, y₂] : EuclideanSpace ℝ (Fin 2)) ∈ posQuadrant := ⟨hx₂, hy₂⟩
  simpa [logRateKernel2D_apply, smul_eq_mul] using
    (convexOn_logRateKernel2D hA).2 hp₁ hp₂ hw₁ hw₂ hw

/-! ### 7. First-order Taylor lower bound (eq. (21)) -/

/-- First-order affine Taylor minorant of `logRateKernel Pgamma` around `(x0, t0)`, matching
`A_r + B_{r,L} (t - t0) + C_{r,L} (x - x0)`. -/
noncomputable def rateSlackTaylor (Pgamma x0 t0 x t : ℝ) : ℝ :=
  logRateKernel Pgamma x0 t0 +
    (-(Pgamma / (Real.log 2 * x0 * t0 ^ 2 * (1 + Pgamma / t0)))) * (t - t0) +
    (-(logRateKernel Pgamma x0 t0 / x0)) * (x - x0)

/-- Definitional unfolding of `rateSlackTaylor`. -/
theorem rateSlackTaylor_def (Pgamma x0 t0 x t : ℝ) :
    rateSlackTaylor Pgamma x0 t0 x t =
      logRateKernel Pgamma x0 t0 +
        (-(Pgamma / (Real.log 2 * x0 * t0 ^ 2 * (1 + Pgamma / t0)))) * (t - t0) +
        (-(logRateKernel Pgamma x0 t0 / x0)) * (x - x0) := by
  rfl

/-- `rateSlackTaylor` agrees exactly with `logRateKernel` at the expansion center `(x0, t0)`. -/
@[simp, grind =]
theorem rateSlackTaylor_self (Pgamma x0 t0 : ℝ) :
    rateSlackTaylor Pgamma x0 t0 x0 t0 = logRateKernel Pgamma x0 t0 := by
  simp [rateSlackTaylor_def]

/-- Global first-order Taylor lower bound `rateSlackTaylor Pgamma x0 t0 x t ≤ logRateKernel
Pgamma x t` on the positive quadrant. -/
theorem rateSlackTaylor_le {Pgamma x0 t0 x t : ℝ} (hP : 0 ≤ Pgamma)
    (hx0 : 0 < x0) (ht0 : 0 < t0) (hx : 0 < x) (ht : 0 < t) :
    rateSlackTaylor Pgamma x0 t0 x t ≤ logRateKernel Pgamma x t := by
  have hp0 : (!₂[x0, t0] : EuclideanSpace ℝ (Fin 2)) ∈ posQuadrant := ⟨hx0, ht0⟩
  have hp : (!₂[x, t] : EuclideanSpace ℝ (Fin 2)) ∈ posQuadrant := ⟨hx, ht⟩
  have htan := (convexOn_logRateKernel2D hP).add_fderiv_le_of_hasFDerivAt hp0 hp
    (hasFDerivAt_logRateKernel2D hP hx0 ht0)
  simp only [logRateKernel2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial, logRateGrad_apply_zero, logRateGrad_apply_one,
    logb_two_exp_one] at htan
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h1Pt : 1 + Pgamma / t0 ≠ 0 := by positivity
  have heq : rateSlackTaylor Pgamma x0 t0 x t =
      logRateKernel Pgamma x0 t0 +
        ((x - x0) * -(1 / x0 ^ 2 * Real.logb 2 (1 + Pgamma / t0)) +
          (t - t0) * -(Pgamma * (Real.log 2)⁻¹ / (x0 * t0 ^ 2 * (1 + Pgamma / t0)))) := by
    rw [rateSlackTaylor_def, logRateKernel_def]
    field_simp [hx0.ne', ht0.ne']
    ring
  rw [heq]
  exact htan

/-! ### 8. Joint convexity of `c / (x * y)` for interference constraints -/

/-- Inverse-product kernel `g(c, x, y) = c / (x * y)` arising in `(16a)`. -/
noncomputable def invMulKernel (c x y : ℝ) : ℝ :=
  c / (x * y)

/-- Definitional unfolding of `invMulKernel`. -/
theorem invMulKernel_def (c x y : ℝ) : invMulKernel c x y = c / (x * y) := by
  rfl

/-- At `c = 0`, `invMulKernel` vanishes identically. -/
@[simp]
theorem invMulKernel_zero (x y : ℝ) : invMulKernel 0 x y = 0 := by
  simp [invMulKernel_def]

/-- Nonnegativity of `invMulKernel` on the nonnegative orthant. -/
theorem invMulKernel_nonneg {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ invMulKernel c x y :=
  div_nonneg hc (mul_nonneg hx hy)

private noncomputable def invMulGrad (c x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-(c / (x ^ 2 * y)), -(c / (x * y ^ 2))]

private noncomputable def invMulHessian (c x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * c / (x ^ 3 * y), c / (x ^ 2 * y ^ 2);
    c / (x ^ 2 * y ^ 2), 2 * c / (x * y ^ 3)]

private lemma hasFDerivAt_invMulKernel2D {c : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ invMulKernel c (q 0) (q 1))
      (innerSL ℝ (invMulGrad c (p 0) (p 1))) p := by
  have hx := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p)
  have hy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p)
  have hden_pos : 0 < p 0 * p 1 := mul_pos hp0 hp1
  have hinv := (hasDerivAt_inv hden_pos.ne').comp_hasFDerivAt p (hx.mul hy)
  have hscale := hinv.const_mul c
  have heq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ invMulKernel c (q 0) (q 1)) =
      fun q ↦ c * (q 0 * q 1)⁻¹ := by
    ext q; simp [invMulKernel_def, div_eq_mul_inv]
  rw [heq]
  refine hscale.congr_fderiv ?_
  rw [invMulGrad, innerSL_fin2_eq_linComb]
  ext v
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  field_simp [hp0.ne', hp1.ne']
  ring

private lemma hasFDerivAt_gradient_invMulKernel2D (c : ℝ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) :
    HasFDerivAt (∇ fun q : EuclideanSpace ℝ (Fin 2) ↦ invMulKernel c (q 0) (q 1))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (invMulHessian c (p 0) (p 1))) p := by
  have hx := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p)
  have hy := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p)
  have hx2y : p 0 ^ 2 * p 1 ≠ 0 := by positivity
  have hxy2 : p 0 * p 1 ^ 2 ≠ 0 := by positivity
  have hd0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ invMulGrad c (q 0) (q 1) 0)
      ((invMulHessian c (p 0) (p 1) 0 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (invMulHessian c (p 0) (p 1) 0 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    have h0 := ((hasDerivAt_inv hx2y).comp_hasFDerivAt p
      ((hx.pow 2).mul hy)).const_mul (-c)
    have heq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ invMulGrad c (q 0) (q 1) 0) =
        fun q ↦ -c * (q 0 ^ 2 * q 1)⁻¹ := by
      ext q; simp [invMulGrad, div_eq_mul_inv]
    rw [heq]
    refine h0.congr_fderiv ?_
    ext v
    simp only [invMulHessian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    field_simp [hp0.ne', hp1.ne']
    ring
  have hd1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ invMulGrad c (q 0) (q 1) 1)
      ((invMulHessian c (p 0) (p 1) 1 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (invMulHessian c (p 0) (p 1) 1 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) p := by
    have h1 := ((hasDerivAt_inv hxy2).comp_hasFDerivAt p
      (hx.mul (hy.pow 2))).const_mul (-c)
    have heq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ invMulGrad c (q 0) (q 1) 1) =
        fun q ↦ -c * (q 0 * q 1 ^ 2)⁻¹ := by
      ext q; simp [invMulGrad, div_eq_mul_inv]
    rw [heq]
    refine h1.congr_fderiv ?_
    ext v
    simp only [invMulHessian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    field_simp [hp0.ne', hp1.ne']
    ring
  have hpi : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ fun i : Fin 2 ↦
      invMulGrad c (q 0) (q 1) i)
      (ContinuousLinearMap.pi ![
        (invMulHessian c (p 0) (p 1) 0 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (invMulHessian c (p 0) (p 1) 0 1) • EuclideanSpace.proj (𝕜 := ℝ) 1,
        (invMulHessian c (p 0) (p 1) 1 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (invMulHessian c (p 0) (p 1) 1 1) • EuclideanSpace.proj (𝕜 := ℝ) 1]) p := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hd0
    · exact hd1
  have hcomp := (PiLp.hasFDerivAt_toLp (E := fun _ : Fin 2 ↦ ℝ) 2
    (fun i ↦ invMulGrad c (p 0) (p 1) i)).comp p hpi
  have hexp : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ invMulGrad c (q 0) (q 1))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (invMulHessian c (p 0) (p 1))) p := by
    refine hcomp.congr_fderiv ?_
    ext v i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_posQuadrant.mem_nhds ⟨hp0, hp1⟩] with q ⟨hq0, hq1⟩
  have hg : HasGradientAt (fun r : EuclideanSpace ℝ (Fin 2) ↦ invMulKernel c (r 0) (r 1))
      (invMulGrad c (q 0) (q 1)) q := by
    rw [hasGradientAt_iff_hasFDerivAt, toDual_fin2_eq_innerSL]
    exact hasFDerivAt_invMulKernel2D hq0 hq1
  exact hg.gradient

/-- For any `0 ≤ c`, `(x, y) ↦ c / (x * y)` is jointly convex on the open positive quadrant. -/
theorem convexOn_invMulKernel2D {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ posQuadrant (fun p : EuclideanSpace ℝ (Fin 2) ↦ invMulKernel c (p 0) (p 1)) := by
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_posQuadrant isOpen_posQuadrant
    (H := fun p ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (invMulHessian c (p 0) (p 1)))
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp v ↦ ?_)
  · rcases (mem_posQuadrant_iff p).mp hp with ⟨hp0, hp1⟩
    exact (hasFDerivAt_invMulKernel2D (c := c) hp0 hp1).differentiableAt
  · rcases (mem_posQuadrant_iff p).mp hp with ⟨hp0, hp1⟩
    exact hasFDerivAt_gradient_invMulKernel2D c hp0 hp1
  · rcases (mem_posQuadrant_iff p).mp hp with ⟨hp0, hp1⟩
    refine inner_toEuclideanCLM_nonneg_of_symm (invMulHessian c (p 0) (p 1)) rfl
      (by
        change 0 ≤ 2 * c / (p 0 ^ 3 * p 1)
        positivity)
      (by
        change 0 ≤ 2 * c / (p 0 * p 1 ^ 3)
        positivity)
      ?_ v
    rw [Matrix.det_fin_two]
    simp only [invMulHessian, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hdet : 2 * c / (p 0 ^ 3 * p 1) * (2 * c / (p 0 * p 1 ^ 3)) -
        c / (p 0 ^ 2 * p 1 ^ 2) * (c / (p 0 ^ 2 * p 1 ^ 2)) =
        3 * c ^ 2 / (p 0 ^ 4 * p 1 ^ 4) := by
      field_simp [hp0.ne', hp1.ne']
      ring
    rw [hdet]
    positivity

/-! ### 9. Concrete strict-convexity witnesses -/

/-- Non-vacuity and strict-convexity witness verifying Lemma 1 (`convexOn_logRateKernel2D`) and
the Taylor lower bound (`rateSlackTaylor_le`) for `A = 1`, `(1, 1)` vs `(2, 2)`. -/
theorem logRateKernel_strict_convex_witness :
    logRateKernel 1 1 1 = 1 ∧
      logRateKernel 1 (3 / 2) (3 / 2) <
        (1 / 2 : ℝ) * logRateKernel 1 1 1 + (1 / 2 : ℝ) * logRateKernel 1 2 2 ∧
      rateSlackTaylor 1 1 1 2 2 < logRateKernel 1 2 2 ∧
      ∀ x t : ℝ, 0 < x → 0 < t → rateSlackTaylor 1 1 1 x t ≤ logRateKernel 1 x t := by
  have hval : logRateKernel 1 1 1 = 1 := by
    simp [logRateKernel_def]
    norm_num
  refine ⟨hval, ?_, ?_, fun x t hx ht ↦ rateSlackTaylor_le zero_le_one one_pos one_pos hx ht⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpow : ((5 / 3 : ℝ) ^ 8) < 2 ^ 6 * (3 / 2 : ℝ) ^ 3 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlog
    simp only [Nat.cast_ofNat] at hlog
    have hdiv := div_lt_div_of_pos_right hlog (by positivity : (0 : ℝ) < 12 * Real.log 2)
    have hfrac : (6 * Real.log 2 + 3 * Real.log (3 / 2)) / (12 * Real.log 2) =
        1 / 2 + 1 / 4 * (Real.log (3 / 2) / Real.log 2) := by
      field_simp [hlog2.ne']
      ring
    have hlhs : 8 * Real.log (5 / 3) / (12 * Real.log 2) =
        2 / 3 * (Real.log (5 / 3) / Real.log 2) := by
      field_simp [hlog2.ne']
      ring
    rw [hfrac, hlhs] at hdiv
    simp only [logRateKernel_def, Real.logb]
    norm_num
    linarith
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have htay : rateSlackTaylor 1 1 1 2 2 = -(1 / (2 * Real.log 2)) := by
      rw [rateSlackTaylor_def, hval]
      ring
    have hker : 0 < logRateKernel 1 2 2 := by
      rw [logRateKernel_def]
      exact mul_pos (by norm_num) (Real.logb_pos one_lt_two (by norm_num))
    rw [htay]
    linarith [show (0 : ℝ) < 1 / (2 * Real.log 2) by positivity]

attribute [nolint defsWithUnderscore] posQuadrant logRateKernel logRateKernel2D logRateGrad
  logRateHessian rateSlackTaylor invMulKernel

end Papers.arxiv_2406_01313
