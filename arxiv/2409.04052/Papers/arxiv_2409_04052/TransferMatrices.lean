module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Stefanescu, "The atmospheric Ekman
   spiral for piecewise-uniform eddy viscosity", arXiv:2409.04052,
   https://arxiv.org/abs/2409.04052v1, DOI: https://doi.org/10.1088/1402-4896/ad6d1b. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Layer Jump and Transfer Matrices for Piecewise-Uniform Ekman Flows

This module formalizes the complex exponential jump factors, $2 \times 2$ interface jump matrices,
layer-to-layer transfer matrices, and linear-independence / non-vanishing theorems for piecewise
constant eddy viscosity in Eduard Stefanescu, *The atmospheric Ekman spiral for piecewise-uniform
eddy viscosity* (`arXiv:2409.04052v1`).

At each jump height $a_{k+1} > 0$ between adjacent positive viscosity parameters $l_k, l_{k+1} > 0$,
continuity of the complex Ekman velocity profile $\psi$ and continuity of the diffusive flux
$K \psi'$ impose the $2 \times 2$ linear relation $A_{k+1} u_k = B_{k+1} u_{k+1}$. Inverting
$A_{k+1}$ (whose determinant is $-2 l_k \ne 0$) expresses the surface-layer amplitude vector in
terms of the top-layer decaying mode via the product of $2 \times 2$ transfer matrices
$A_1^{-1} B_1 \cdots A_n^{-1} B_n$. Unique solvability of the full $2N \times 2N$ boundary-value
system reduces to the non-vanishing sum $\lambda_{0,0} + \lambda_{0,1} \ne 0$ of the second column
of this transfer product.

In addition to proving the one-jump, two-jump, and small-jump inductive perturbation theorems from
the source text, we establish an unconditional hyperbolic / Möbius disk contraction invariant across
all $n \in \mathbb{N}$: for strictly increasing positive jump heights $0 < a_1 < \dots < a_n$ and
arbitrary positive viscosity parameters $l_0, \dots, l_n > 0$, the second column satisfies
$\|\lambda_{0,0}\| < \|\lambda_{0,1}\|$ and hence $\lambda_{0,0} + \lambda_{0,1} \ne 0$ without any
smallness restriction on the viscosity jumps.

## Main declarations

* `EkmanSpiral.alphaCoeff`, `EkmanSpiral.alphaHatCoeff`, `EkmanSpiral.betaCoeff`,
  `EkmanSpiral.betaHatCoeff`: complex exponential interface factors.
* `EkmanSpiral.leftJumpMatrix`, `EkmanSpiral.rightJumpMatrix`: $2 \times 2$ left and right layer
  jump matrices $A_{k+1}$ and $B_k$, with `EkmanSpiral.det_leftJumpMatrix` and
  `EkmanSpiral.isUnit_leftJumpMatrix`.
* `EkmanSpiral.stepTransferMatrix`: single-interface transfer matrix $A_k^{-1} B_k$, together with
  explicit entry formulas and `EkmanSpiral.mulVec_leftJumpMatrix_eq_iff`.
* `EkmanSpiral.paperUnscaledTransferMatrix`,
  `EkmanSpiral.neg_two_smul_stepTransferMatrix_eq_paperUnscaled`,
  `EkmanSpiral.stepTransferMatrix_ne_paperUnscaled_counterexample`: comparison between the exact
  transfer matrix $A_k^{-1} B_k$ and its unscaled adjugate multiple.
* `EkmanSpiral.oneJumpLambda00`, `EkmanSpiral.oneJumpLambda01`,
  `EkmanSpiral.oneJumpLambda00_add_oneJumpLambda01_ne_zero`: single-jump transfer coefficients and
  their non-vanishing sum.
* `EkmanSpiral.twoJumpLambda00`, `EkmanSpiral.twoJumpLambda01`,
  `EkmanSpiral.norm_twoJumpClaim_gt`, `EkmanSpiral.twoJumpLambda00_add_twoJumpLambda01_ne_zero`:
  two-jump transfer coefficients, norm inequality, and non-vanishing sum.
* `EkmanSpiral.multiJumpTransferProduct`, `EkmanSpiral.multiJumpLambda00`,
  `EkmanSpiral.multiJumpLambda01`: $n$-jump transfer matrix product and top-column entries.
* `EkmanSpiral.multiJumpLambda_succ_contraction`,
  `EkmanSpiral.norm_multiJumpLambda00_lt_norm_multiJumpLambda01`,
  `EkmanSpiral.multiJumpLambda00_add_multiJumpLambda01_ne_zero`: unconditional Möbius disk
  contraction and non-vanishing for arbitrary positive viscosity profiles.
* `EkmanSpiral.exists_eps_multiJumpLambda00_add_multiJumpLambda01_ne_zero`,
  `EkmanSpiral.multiJump_step_sum_eq`, `EkmanSpiral.multiJump_step_sum_ne_zero_of_ratio_lt`:
  small-jump existence statement and inductive column-sum perturbation bound.

## Source correspondence

* Section 3.1.1, line 375: `EkmanSpiral.alphaCoeff`, `EkmanSpiral.alphaHatCoeff`,
  `EkmanSpiral.betaCoeff`, `EkmanSpiral.betaHatCoeff`.
* Section 3.2.1, equations `\eqref{312}`, `\eqref{3314}`, and Theorem 3.1
  (`\label{thm1}`, lines 387–445): `EkmanSpiral.oneJumpLambda00`, `EkmanSpiral.oneJumpLambda01`,
  `EkmanSpiral.oneJumpLambda00_eq_exp`, `EkmanSpiral.oneJumpLambda01_eq_exp`,
  `EkmanSpiral.oneJumpLambda00_add_oneJumpLambda01_ne_zero`.
* Section 3.2.2, equation `\eqref{3316}`, Claim 1 (lines 535–551), and Theorem 3.2
  (lines 519–560): `EkmanSpiral.twoJumpLambda00`, `EkmanSpiral.twoJumpLambda01`,
  `EkmanSpiral.norm_twoJumpClaim_gt`, `EkmanSpiral.twoJumpLambda00_add_twoJumpLambda01_ne_zero`.
* Section 3.2.3, equations `\eqref{234}` and `\eqref{2N}`, Theorem 3.3, and inductive step
  (lines 562–631): `EkmanSpiral.leftJumpMatrix`, `EkmanSpiral.rightJumpMatrix`,
  `EkmanSpiral.stepTransferMatrix`, `EkmanSpiral.paperUnscaledTransferMatrix`,
  `EkmanSpiral.multiJumpTransferProduct`, `EkmanSpiral.multiJumpLambda00`,
  `EkmanSpiral.multiJumpLambda01`, `EkmanSpiral.multiJump_step_sum_eq`,
  `EkmanSpiral.multiJump_step_sum_ne_zero_of_ratio_lt`,
  `EkmanSpiral.exists_eps_multiJumpLambda00_add_multiJumpLambda01_ne_zero`.

## Formalization Notes

* Equation `\eqref{2N}` (lines 590–595) writes $A_k^{-1} B_k$ without dividing by
  $\det(A_k) = -2 l_{k-1}$; the displayed matrix equals $(-2 l_{k-1}) A_k^{-1} B_k$
  (`EkmanSpiral.neg_two_smul_stepTransferMatrix_eq_paperUnscaled`), which differs from
  $A_k^{-1} B_k$ for instance at $(a_1, l_0, l_1) = (1, 1, 2)$
  (`EkmanSpiral.stepTransferMatrix_ne_paperUnscaled_counterexample`). Since $-2 l_{k-1} \ne 0$ for
  $l_{k-1} > 0$, this nonzero scalar factor does not affect the vanishing or non-vanishing of
  $\lambda_{0,0} + \lambda_{0,1}$.
* In intermediate proof displays, line 528 writes $l_0 l_1$ for $l_1 l_2$ in the nonzero overall
  exponential denominator, line 529 writes $-l_1 + l_0$ for $l_1 - l_0$ in the exponent of $y$
  (whereas $|y / x| > 1$ on line 553 uses the true value $y = \alpha_0 \hat{\beta}_1$), line 547
  writes $2 l_0 l_1 l_2$ for $2 l_0 l_1 l_2^2$ when expanding $2 l_0 l_1 (l_1 + l_2)^2$, and
  line 626 writes $w_k - y_k$ in place of $w_k + y_k$ from line 625. All main theorem statements in
  Sections 3.2.1–3.2.3 hold as stated.
-/

public section

namespace EkmanSpiral

open scoped Matrix

/-! ### Exponential Jump Factors -/

/-- Upper-height growing complex exponential factor $\exp((1 + i) a_{\mathrm{next}} / l)$ at an
interface height $a_{\mathrm{next}}$ with layer parameter $l$. -/
noncomputable def alphaCoeff (a_next l : ℝ) : ℂ :=
  Complex.exp (((1 + Complex.I) * (a_next : ℂ)) / (l : ℂ))

/-- Defining formula for `alphaCoeff`. -/
theorem alphaCoeff_def (a_next l : ℝ) :
    alphaCoeff a_next l = Complex.exp (((1 + Complex.I) * (a_next : ℂ)) / (l : ℂ)) := by
  rfl

/-- Upper-height decaying complex exponential factor $\exp(-(1 + i) a_{\mathrm{next}} / l)$ at an
interface height $a_{\mathrm{next}}$ with layer parameter $l$. -/
noncomputable def alphaHatCoeff (a_next l : ℝ) : ℂ :=
  Complex.exp (-(((1 + Complex.I) * (a_next : ℂ)) / (l : ℂ)))

/-- Defining formula for `alphaHatCoeff`. -/
theorem alphaHatCoeff_def (a_next l : ℝ) :
    alphaHatCoeff a_next l = Complex.exp (-(((1 + Complex.I) * (a_next : ℂ)) / (l : ℂ))) := by
  rfl

/-- Lower-height growing complex exponential factor $\exp((1 + i) a_{\mathrm{curr}} / l)$ at an
interface height $a_{\mathrm{curr}}$ with layer parameter $l$. -/
noncomputable def betaCoeff (a_curr l : ℝ) : ℂ :=
  Complex.exp (((1 + Complex.I) * (a_curr : ℂ)) / (l : ℂ))

/-- Defining formula for `betaCoeff`. -/
theorem betaCoeff_def (a_curr l : ℝ) :
    betaCoeff a_curr l = Complex.exp (((1 + Complex.I) * (a_curr : ℂ)) / (l : ℂ)) := by
  rfl

/-- Lower-height decaying complex exponential factor $\exp(-(1 + i) a_{\mathrm{curr}} / l)$ at an
interface height $a_{\mathrm{curr}}$ with layer parameter $l$. -/
noncomputable def betaHatCoeff (a_curr l : ℝ) : ℂ :=
  Complex.exp (-(((1 + Complex.I) * (a_curr : ℂ)) / (l : ℂ)))

/-- Defining formula for `betaHatCoeff`. -/
theorem betaHatCoeff_def (a_curr l : ℝ) :
    betaHatCoeff a_curr l = Complex.exp (-(((1 + Complex.I) * (a_curr : ℂ)) / (l : ℂ))) := by
  rfl

@[simp, grind =]
theorem alphaCoeff_mul_alphaHatCoeff (a_next l : ℝ) :
    alphaCoeff a_next l * alphaHatCoeff a_next l = 1 := by
  simp [alphaCoeff, alphaHatCoeff, ← Complex.exp_add]

@[simp, grind =]
theorem alphaHatCoeff_mul_alphaCoeff (a_next l : ℝ) :
    alphaHatCoeff a_next l * alphaCoeff a_next l = 1 := by
  rw [mul_comm, alphaCoeff_mul_alphaHatCoeff]

@[simp, grind =]
theorem betaCoeff_mul_betaHatCoeff (a_curr l : ℝ) :
    betaCoeff a_curr l * betaHatCoeff a_curr l = 1 := by
  simp [betaCoeff, betaHatCoeff, ← Complex.exp_add]

@[simp, grind =]
theorem betaHatCoeff_mul_betaCoeff (a_curr l : ℝ) :
    betaHatCoeff a_curr l * betaCoeff a_curr l = 1 := by
  rw [mul_comm, betaCoeff_mul_betaHatCoeff]

@[simp, grind .]
theorem alphaCoeff_ne_zero (a_next l : ℝ) : alphaCoeff a_next l ≠ 0 := by
  simp [alphaCoeff]

@[simp, grind .]
theorem alphaHatCoeff_ne_zero (a_next l : ℝ) : alphaHatCoeff a_next l ≠ 0 := by
  simp [alphaHatCoeff]

@[simp, grind .]
theorem betaCoeff_ne_zero (a_curr l : ℝ) : betaCoeff a_curr l ≠ 0 := by
  simp [betaCoeff]

@[simp, grind .]
theorem betaHatCoeff_ne_zero (a_curr l : ℝ) : betaHatCoeff a_curr l ≠ 0 := by
  simp [betaHatCoeff]

@[simp, grind =]
theorem inv_alphaCoeff (a_next l : ℝ) : (alphaCoeff a_next l)⁻¹ = alphaHatCoeff a_next l := by
  simp [alphaCoeff, alphaHatCoeff, Complex.exp_neg]

@[simp, grind =]
theorem inv_alphaHatCoeff (a_next l : ℝ) : (alphaHatCoeff a_next l)⁻¹ = alphaCoeff a_next l := by
  simp [alphaCoeff, alphaHatCoeff, Complex.exp_neg]

@[simp, grind =]
theorem inv_betaCoeff (a_curr l : ℝ) : (betaCoeff a_curr l)⁻¹ = betaHatCoeff a_curr l := by
  simp [betaCoeff, betaHatCoeff, Complex.exp_neg]

@[simp, grind =]
theorem inv_betaHatCoeff (a_curr l : ℝ) : (betaHatCoeff a_curr l)⁻¹ = betaCoeff a_curr l := by
  simp [betaCoeff, betaHatCoeff, Complex.exp_neg]

@[simp, grind =]
theorem norm_alphaCoeff (a_next l : ℝ) : ‖alphaCoeff a_next l‖ = Real.exp (a_next / l) := by
  simp [alphaCoeff, Complex.norm_exp, add_mul, Complex.div_ofReal_re]

@[simp, grind =]
theorem norm_alphaHatCoeff (a_next l : ℝ) :
    ‖alphaHatCoeff a_next l‖ = Real.exp (-(a_next / l)) := by
  simp [alphaHatCoeff, Complex.norm_exp, add_mul, Complex.div_ofReal_re]

@[simp, grind =]
theorem norm_betaCoeff (a_curr l : ℝ) : ‖betaCoeff a_curr l‖ = Real.exp (a_curr / l) := by
  simp [betaCoeff, Complex.norm_exp, add_mul, Complex.div_ofReal_re]

@[simp, grind =]
theorem norm_betaHatCoeff (a_curr l : ℝ) :
    ‖betaHatCoeff a_curr l‖ = Real.exp (-(a_curr / l)) := by
  simp [betaHatCoeff, Complex.norm_exp, add_mul, Complex.div_ofReal_re]

/-! ### $2 \times 2$ Layer Jump and Step Transfer Matrices -/

/-- Left-hand $2 \times 2$ interface jump matrix evaluating a layer mode pair and its $l$-scaled
flux at height $a$. -/
noncomputable def leftJumpMatrix (a l : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![alphaCoeff a l, alphaHatCoeff a l],
    ![(l : ℂ) * alphaCoeff a l, -(l : ℂ) * alphaHatCoeff a l]]

/-- Defining formula for `leftJumpMatrix`. -/
theorem leftJumpMatrix_def (a l : ℝ) :
    leftJumpMatrix a l =
      Matrix.of ![![alphaCoeff a l, alphaHatCoeff a l],
        ![(l : ℂ) * alphaCoeff a l, -(l : ℂ) * alphaHatCoeff a l]] := by
  rfl

@[simp, grind =]
theorem leftJumpMatrix_apply_zero_zero (a l : ℝ) : leftJumpMatrix a l 0 0 = alphaCoeff a l := by
  simp [leftJumpMatrix]

@[simp, grind =]
theorem leftJumpMatrix_apply_zero_one (a l : ℝ) : leftJumpMatrix a l 0 1 = alphaHatCoeff a l := by
  simp [leftJumpMatrix]

@[simp, grind =]
theorem leftJumpMatrix_apply_one_zero (a l : ℝ) :
    leftJumpMatrix a l 1 0 = (l : ℂ) * alphaCoeff a l := by
  simp [leftJumpMatrix]

@[simp, grind =]
theorem leftJumpMatrix_apply_one_one (a l : ℝ) :
    leftJumpMatrix a l 1 1 = -(l : ℂ) * alphaHatCoeff a l := by
  simp [leftJumpMatrix]

/-- Right-hand $2 \times 2$ interface jump matrix evaluating the upper layer mode pair and its
$l$-scaled flux at height $a$. -/
noncomputable def rightJumpMatrix (a l : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![betaCoeff a l, betaHatCoeff a l],
    ![(l : ℂ) * betaCoeff a l, -(l : ℂ) * betaHatCoeff a l]]

/-- Defining formula for `rightJumpMatrix`. -/
theorem rightJumpMatrix_def (a l : ℝ) :
    rightJumpMatrix a l =
      Matrix.of ![![betaCoeff a l, betaHatCoeff a l],
        ![(l : ℂ) * betaCoeff a l, -(l : ℂ) * betaHatCoeff a l]] := by
  rfl

@[simp, grind =]
theorem rightJumpMatrix_apply_zero_zero (a l : ℝ) : rightJumpMatrix a l 0 0 = betaCoeff a l := by
  simp [rightJumpMatrix]

@[simp, grind =]
theorem rightJumpMatrix_apply_zero_one (a l : ℝ) : rightJumpMatrix a l 0 1 = betaHatCoeff a l := by
  simp [rightJumpMatrix]

@[simp, grind =]
theorem rightJumpMatrix_apply_one_zero (a l : ℝ) :
    rightJumpMatrix a l 1 0 = (l : ℂ) * betaCoeff a l := by
  simp [rightJumpMatrix]

@[simp, grind =]
theorem rightJumpMatrix_apply_one_one (a l : ℝ) :
    rightJumpMatrix a l 1 1 = -(l : ℂ) * betaHatCoeff a l := by
  simp [rightJumpMatrix]

/-- The determinant of `leftJumpMatrix a l` equals $-2 l$. -/
@[simp, grind =]
theorem det_leftJumpMatrix (a l : ℝ) : (leftJumpMatrix a l).det = -2 * (l : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [leftJumpMatrix_apply_zero_zero, leftJumpMatrix_apply_one_one,
    leftJumpMatrix_apply_zero_one, leftJumpMatrix_apply_one_zero]
  calc
    alphaCoeff a l * (-(l : ℂ) * alphaHatCoeff a l) -
        alphaHatCoeff a l * ((l : ℂ) * alphaCoeff a l) =
      -(l : ℂ) * (alphaCoeff a l * alphaHatCoeff a l) -
        (l : ℂ) * (alphaHatCoeff a l * alphaCoeff a l) := by ring
    _ = -2 * (l : ℂ) := by
      rw [alphaCoeff_mul_alphaHatCoeff, alphaHatCoeff_mul_alphaCoeff]
      ring

/-- The determinant of `rightJumpMatrix a l` equals $-2 l$. -/
@[simp, grind =]
theorem det_rightJumpMatrix (a l : ℝ) : (rightJumpMatrix a l).det = -2 * (l : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [rightJumpMatrix_apply_zero_zero, rightJumpMatrix_apply_one_one,
    rightJumpMatrix_apply_zero_one, rightJumpMatrix_apply_one_zero]
  calc
    betaCoeff a l * (-(l : ℂ) * betaHatCoeff a l) -
        betaHatCoeff a l * ((l : ℂ) * betaCoeff a l) =
      -(l : ℂ) * (betaCoeff a l * betaHatCoeff a l) -
        (l : ℂ) * (betaHatCoeff a l * betaCoeff a l) := by ring
    _ = -2 * (l : ℂ) := by
      rw [betaCoeff_mul_betaHatCoeff, betaHatCoeff_mul_betaCoeff]
      ring

/-- For any nonzero layer parameter $l \ne 0$, `leftJumpMatrix a l` is invertible. -/
theorem isUnit_leftJumpMatrix {l : ℝ} (hl : l ≠ 0) (a : ℝ) : IsUnit (leftJumpMatrix a l) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_leftJumpMatrix]
  exact IsUnit.mul (by norm_num) (IsUnit.mk0 _ (Complex.ofReal_ne_zero.mpr hl))

@[simp, grind =]
theorem isUnit_leftJumpMatrix_iff (a l : ℝ) : IsUnit (leftJumpMatrix a l) ↔ l ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, det_leftJumpMatrix, isUnit_iff_ne_zero, mul_ne_zero_iff]
  simp

/-- Single-step $2 \times 2$ layer transfer matrix
$(\mathrm{leftJumpMatrix}(a, l_{\mathrm{prev}}))^{-1}
\mathrm{rightJumpMatrix}(a, l_{\mathrm{curr}})$ mapping mode amplitudes above interface height $a$
to mode amplitudes below height $a$. -/
noncomputable def stepTransferMatrix (a l_prev l_curr : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (leftJumpMatrix a l_prev)⁻¹ * rightJumpMatrix a l_curr

/-- Defining formula for `stepTransferMatrix`. -/
theorem stepTransferMatrix_def (a l_prev l_curr : ℝ) :
    stepTransferMatrix a l_prev l_curr =
      (leftJumpMatrix a l_prev)⁻¹ * rightJumpMatrix a l_curr := by
  rfl

/-- Multiplying `stepTransferMatrix a l_prev l_curr` on the left by `leftJumpMatrix a l_prev`
recovers `rightJumpMatrix a l_curr` whenever $l_{\mathrm{prev}} \ne 0$. -/
theorem leftJumpMatrix_mul_stepTransferMatrix {l_prev : ℝ} (hl : l_prev ≠ 0) (a l_curr : ℝ) :
    leftJumpMatrix a l_prev * stepTransferMatrix a l_prev l_curr = rightJumpMatrix a l_curr := by
  have hu : IsUnit (leftJumpMatrix a l_prev).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_leftJumpMatrix hl a)
  rw [stepTransferMatrix, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul]

/-- When $l_{\mathrm{prev}} \ne 0$, the interface jump relation
`leftJumpMatrix a l_prev *ᵥ u = rightJumpMatrix a l_curr *ᵥ v` is equivalent to the solved transfer
relation `u = stepTransferMatrix a l_prev l_curr *ᵥ v`. -/
theorem mulVec_leftJumpMatrix_eq_iff {l_prev : ℝ} (hl : l_prev ≠ 0) (a l_curr : ℝ)
    (u v : Fin 2 → ℂ) :
    leftJumpMatrix a l_prev *ᵥ u = rightJumpMatrix a l_curr *ᵥ v ↔
      u = stepTransferMatrix a l_prev l_curr *ᵥ v := by
  constructor
  · intro h
    have hu : IsUnit (leftJumpMatrix a l_prev).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_leftJumpMatrix hl a)
    have hmul := congrArg ((leftJumpMatrix a l_prev)⁻¹ *ᵥ ·) h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, stepTransferMatrix] using hmul
  · rintro rfl
    rw [Matrix.mulVec_mulVec, leftJumpMatrix_mul_stepTransferMatrix hl]

private theorem stepTransferMatrix_eq_of {l_prev : ℝ} (hl : l_prev ≠ 0) (a l_curr : ℝ) :
    stepTransferMatrix a l_prev l_curr =
      Matrix.of
        ![![alphaHatCoeff a l_prev * betaCoeff a l_curr * ((l_prev + l_curr : ℂ) / (2 * l_prev)),
            alphaHatCoeff a l_prev * betaHatCoeff a l_curr *
              ((l_prev - l_curr : ℂ) / (2 * l_prev))],
          ![alphaCoeff a l_prev * betaCoeff a l_curr * ((l_prev - l_curr : ℂ) / (2 * l_prev)),
            alphaCoeff a l_prev * betaHatCoeff a l_curr *
              ((l_prev + l_curr : ℂ) / (2 * l_prev))]] := by
  have hl_c : (l_prev : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  apply (isUnit_leftJumpMatrix hl a).mul_left_cancel
  rw [leftJumpMatrix_mul_stepTransferMatrix hl]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, leftJumpMatrix_apply_zero_zero,
      leftJumpMatrix_apply_zero_one, leftJumpMatrix_apply_one_zero, leftJumpMatrix_apply_one_one,
      rightJumpMatrix_apply_zero_zero, rightJumpMatrix_apply_zero_one,
      rightJumpMatrix_apply_one_zero, rightJumpMatrix_apply_one_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> symm
  · calc
      alphaCoeff a l_prev *
          (alphaHatCoeff a l_prev * betaCoeff a l_curr * ((l_prev + l_curr : ℂ) / (2 * l_prev))) +
        alphaHatCoeff a l_prev *
          (alphaCoeff a l_prev * betaCoeff a l_curr * ((l_prev - l_curr : ℂ) / (2 * l_prev))) =
        ((alphaCoeff a l_prev * alphaHatCoeff a l_prev) * ((l_prev + l_curr : ℂ) / (2 * l_prev)) +
          (alphaHatCoeff a l_prev * alphaCoeff a l_prev) * ((l_prev - l_curr : ℂ) / (2 * l_prev))) *
          betaCoeff a l_curr := by ring
      _ = betaCoeff a l_curr := by
        rw [alphaCoeff_mul_alphaHatCoeff, alphaHatCoeff_mul_alphaCoeff]
        field_simp [hl_c]
        ring
  · calc
      alphaCoeff a l_prev *
          (alphaHatCoeff a l_prev * betaHatCoeff a l_curr *
            ((l_prev - l_curr : ℂ) / (2 * l_prev))) +
        alphaHatCoeff a l_prev *
          (alphaCoeff a l_prev * betaHatCoeff a l_curr *
            ((l_prev + l_curr : ℂ) / (2 * l_prev))) =
        ((alphaCoeff a l_prev * alphaHatCoeff a l_prev) * ((l_prev - l_curr : ℂ) / (2 * l_prev)) +
          (alphaHatCoeff a l_prev * alphaCoeff a l_prev) * ((l_prev + l_curr : ℂ) / (2 * l_prev))) *
          betaHatCoeff a l_curr := by ring
      _ = betaHatCoeff a l_curr := by
        rw [alphaCoeff_mul_alphaHatCoeff, alphaHatCoeff_mul_alphaCoeff]
        field_simp [hl_c]
        ring
  · calc
      (l_prev : ℂ) * alphaCoeff a l_prev *
          (alphaHatCoeff a l_prev * betaCoeff a l_curr * ((l_prev + l_curr : ℂ) / (2 * l_prev))) +
        -(l_prev : ℂ) * alphaHatCoeff a l_prev *
          (alphaCoeff a l_prev * betaCoeff a l_curr * ((l_prev - l_curr : ℂ) / (2 * l_prev))) =
        (l_prev : ℂ) *
          ((alphaCoeff a l_prev * alphaHatCoeff a l_prev) * ((l_prev + l_curr : ℂ) / (2 * l_prev)) -
            (alphaHatCoeff a l_prev * alphaCoeff a l_prev) *
              ((l_prev - l_curr : ℂ) / (2 * l_prev))) *
          betaCoeff a l_curr := by ring
      _ = (l_curr : ℂ) * betaCoeff a l_curr := by
        rw [alphaCoeff_mul_alphaHatCoeff, alphaHatCoeff_mul_alphaCoeff]
        field_simp [hl_c]
        ring
  · calc
      (l_prev : ℂ) * alphaCoeff a l_prev *
          (alphaHatCoeff a l_prev * betaHatCoeff a l_curr *
            ((l_prev - l_curr : ℂ) / (2 * l_prev))) +
        -(l_prev : ℂ) * alphaHatCoeff a l_prev *
          (alphaCoeff a l_prev * betaHatCoeff a l_curr *
            ((l_prev + l_curr : ℂ) / (2 * l_prev))) =
        (l_prev : ℂ) *
          ((alphaCoeff a l_prev * alphaHatCoeff a l_prev) * ((l_prev - l_curr : ℂ) / (2 * l_prev)) -
            (alphaHatCoeff a l_prev * alphaCoeff a l_prev) *
              ((l_prev + l_curr : ℂ) / (2 * l_prev))) *
          betaHatCoeff a l_curr := by ring
      _ = -(l_curr : ℂ) * betaHatCoeff a l_curr := by
        rw [alphaCoeff_mul_alphaHatCoeff, alphaHatCoeff_mul_alphaCoeff]
        field_simp [hl_c]
        ring

/-- Explicit $(0, 0)$ entry of `stepTransferMatrix a l_prev l_curr` when
$l_{\mathrm{prev}} \ne 0$. -/
@[simp, grind =]
theorem stepTransferMatrix_apply_zero_zero {l_prev : ℝ} (hl : l_prev ≠ 0) (a l_curr : ℝ) :
    stepTransferMatrix a l_prev l_curr 0 0 =
      alphaHatCoeff a l_prev * betaCoeff a l_curr * ((l_prev + l_curr : ℂ) / (2 * l_prev)) := by
  rw [stepTransferMatrix_eq_of hl]
  simp

/-- Explicit $(0, 1)$ entry of `stepTransferMatrix a l_prev l_curr` when
$l_{\mathrm{prev}} \ne 0$. -/
@[simp, grind =]
theorem stepTransferMatrix_apply_zero_one {l_prev : ℝ} (hl : l_prev ≠ 0) (a l_curr : ℝ) :
    stepTransferMatrix a l_prev l_curr 0 1 =
      alphaHatCoeff a l_prev * betaHatCoeff a l_curr * ((l_prev - l_curr : ℂ) / (2 * l_prev)) := by
  rw [stepTransferMatrix_eq_of hl]
  simp

/-- Explicit $(1, 0)$ entry of `stepTransferMatrix a l_prev l_curr` when
$l_{\mathrm{prev}} \ne 0$. -/
@[simp, grind =]
theorem stepTransferMatrix_apply_one_zero {l_prev : ℝ} (hl : l_prev ≠ 0) (a l_curr : ℝ) :
    stepTransferMatrix a l_prev l_curr 1 0 =
      alphaCoeff a l_prev * betaCoeff a l_curr * ((l_prev - l_curr : ℂ) / (2 * l_prev)) := by
  rw [stepTransferMatrix_eq_of hl]
  simp

/-- Explicit $(1, 1)$ entry of `stepTransferMatrix a l_prev l_curr` when
$l_{\mathrm{prev}} \ne 0$. -/
@[simp, grind =]
theorem stepTransferMatrix_apply_one_one {l_prev : ℝ} (hl : l_prev ≠ 0) (a l_curr : ℝ) :
    stepTransferMatrix a l_prev l_curr 1 1 =
      alphaCoeff a l_prev * betaHatCoeff a l_curr * ((l_prev + l_curr : ℂ) / (2 * l_prev)) := by
  rw [stepTransferMatrix_eq_of hl]
  simp

/-- Unscaled adjugate-product $2 \times 2$ transfer matrix
$(-2 l_{\mathrm{prev}}) \cdot \mathrm{stepTransferMatrix}(a, l_{\mathrm{prev}}, l_{\mathrm{curr}})$,
omitting division by the determinant $-2 l_{\mathrm{prev}}$. -/
noncomputable def paperUnscaledTransferMatrix (a l_prev l_curr : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of
    ![![-alphaHatCoeff a l_prev * betaCoeff a l_curr * (l_curr + l_prev : ℂ),
        alphaHatCoeff a l_prev * betaHatCoeff a l_curr * (l_curr - l_prev : ℂ)],
      ![alphaCoeff a l_prev * betaCoeff a l_curr * (l_curr - l_prev : ℂ),
        -alphaCoeff a l_prev * betaHatCoeff a l_curr * (l_curr + l_prev : ℂ)]]

/-- Defining formula for `paperUnscaledTransferMatrix`. -/
theorem paperUnscaledTransferMatrix_def (a l_prev l_curr : ℝ) :
    paperUnscaledTransferMatrix a l_prev l_curr =
      Matrix.of
        ![![-alphaHatCoeff a l_prev * betaCoeff a l_curr * (l_curr + l_prev : ℂ),
            alphaHatCoeff a l_prev * betaHatCoeff a l_curr * (l_curr - l_prev : ℂ)],
          ![alphaCoeff a l_prev * betaCoeff a l_curr * (l_curr - l_prev : ℂ),
            -alphaCoeff a l_prev * betaHatCoeff a l_curr * (l_curr + l_prev : ℂ)]] := by
  rfl

@[simp, grind =]
theorem paperUnscaledTransferMatrix_apply_zero_zero (a l_prev l_curr : ℝ) :
    paperUnscaledTransferMatrix a l_prev l_curr 0 0 =
      -alphaHatCoeff a l_prev * betaCoeff a l_curr * (l_curr + l_prev : ℂ) := by
  simp [paperUnscaledTransferMatrix]

@[simp, grind =]
theorem paperUnscaledTransferMatrix_apply_zero_one (a l_prev l_curr : ℝ) :
    paperUnscaledTransferMatrix a l_prev l_curr 0 1 =
      alphaHatCoeff a l_prev * betaHatCoeff a l_curr * (l_curr - l_prev : ℂ) := by
  simp [paperUnscaledTransferMatrix]

@[simp, grind =]
theorem paperUnscaledTransferMatrix_apply_one_zero (a l_prev l_curr : ℝ) :
    paperUnscaledTransferMatrix a l_prev l_curr 1 0 =
      alphaCoeff a l_prev * betaCoeff a l_curr * (l_curr - l_prev : ℂ) := by
  simp [paperUnscaledTransferMatrix]

@[simp, grind =]
theorem paperUnscaledTransferMatrix_apply_one_one (a l_prev l_curr : ℝ) :
    paperUnscaledTransferMatrix a l_prev l_curr 1 1 =
      -alphaCoeff a l_prev * betaHatCoeff a l_curr * (l_curr + l_prev : ℂ) := by
  simp [paperUnscaledTransferMatrix]

/-- Scaling `stepTransferMatrix a l_prev l_curr` by the determinant $-2 l_{\mathrm{prev}}$ yields
`paperUnscaledTransferMatrix a l_prev l_curr` whenever $l_{\mathrm{prev}} \ne 0$. -/
theorem neg_two_smul_stepTransferMatrix_eq_paperUnscaled {l_prev : ℝ} (hl : l_prev ≠ 0)
    (a l_curr : ℝ) :
    (-2 * (l_prev : ℂ)) • stepTransferMatrix a l_prev l_curr =
      paperUnscaledTransferMatrix a l_prev l_curr := by
  have hl_c : (l_prev : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul,
      stepTransferMatrix_apply_zero_zero hl, stepTransferMatrix_apply_zero_one hl,
      stepTransferMatrix_apply_one_zero hl, stepTransferMatrix_apply_one_one hl,
      paperUnscaledTransferMatrix_apply_zero_zero, paperUnscaledTransferMatrix_apply_zero_one,
      paperUnscaledTransferMatrix_apply_one_zero, paperUnscaledTransferMatrix_apply_one_one] <;>
    field_simp [hl_c] <;> ring

/-- At $(a_1, l_0, l_1) = (1, 1, 2)$, satisfying $0 < a_1$, $0 < l_0$, $0 < l_1$, and $l_0 \ne l_1$,
the exact transfer matrix `stepTransferMatrix 1 1 2` is not equal to
`paperUnscaledTransferMatrix 1 1 2`. -/
theorem stepTransferMatrix_ne_paperUnscaled_counterexample :
    stepTransferMatrix 1 1 2 ≠ paperUnscaledTransferMatrix 1 1 2 := by
  intro h
  have hscale := neg_two_smul_stepTransferMatrix_eq_paperUnscaled (one_ne_zero) 1 2
  rw [← h] at hscale
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hscale
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_one, mul_one] at h00
  have hzero : stepTransferMatrix 1 1 2 0 0 = 0 := by
    have h3 : (3 : ℂ) * stepTransferMatrix 1 1 2 0 0 = 0 := by
      calc
        (3 : ℂ) * stepTransferMatrix 1 1 2 0 0 =
            stepTransferMatrix 1 1 2 0 0 - (-2 * stepTransferMatrix 1 1 2 0 0) := by ring
        _ = 0 := by rw [h00, sub_self]
    exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
  have hpos : stepTransferMatrix 1 1 2 0 0 ≠ 0 := by
    rw [stepTransferMatrix_apply_zero_zero one_ne_zero]
    refine mul_ne_zero (mul_ne_zero (alphaHatCoeff_ne_zero 1 1) (betaCoeff_ne_zero 1 2)) ?_
    norm_num
  exact hpos hzero

/-! ### Private Norm & Exponential Helpers -/

private lemma ne_zero_of_norm_lt {u v : ℂ} (h : ‖u‖ < ‖v‖) : u + v ≠ 0 := by
  intro hsum
  have hv : v = -u := eq_neg_of_add_eq_zero_right hsum
  rw [hv, norm_neg] at h
  exact lt_irrefl _ h

private lemma abs_sub_lt_add_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : |x - y| < x + y := by
  rw [abs_lt]
  constructor <;> linarith

private lemma exp_combine_neg {a l₀ l₁ : ℝ} (hl₀ : l₀ ≠ 0) (hl₁ : l₁ ≠ 0) :
    alphaHatCoeff a l₀ * betaHatCoeff a l₁ =
      Complex.exp ((-(1 + Complex.I) * (a : ℂ) * ((l₁ : ℂ) + l₀)) / ((l₁ : ℂ) * l₀)) := by
  have hl₀' : (l₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl₀
  have hl₁' : (l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl₁
  rw [alphaHatCoeff, betaHatCoeff, ← Complex.exp_add]
  congr 1
  field_simp [hl₀', hl₁']
  ring

private lemma exp_combine_pos_neg {a l₀ l₁ : ℝ} (hl₀ : l₀ ≠ 0) (hl₁ : l₁ ≠ 0) :
    alphaCoeff a l₀ * betaHatCoeff a l₁ =
      Complex.exp (((1 + Complex.I) * (a : ℂ) * ((l₁ : ℂ) - l₀)) / ((l₁ : ℂ) * l₀)) := by
  have hl₀' : (l₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl₀
  have hl₁' : (l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl₁
  rw [alphaCoeff, betaHatCoeff, ← Complex.exp_add]
  congr 1
  field_simp [hl₀', hl₁']
  ring

/-! ### One-Jump Transfer Coefficients ($4 \times 4$ System) -/

/-- Growing-mode surface coefficient $\lambda_{0,0}$ of the single-jump transfer matrix at jump
height $a_1$ between layer parameters $l_0$ and $l_1$. -/
noncomputable def oneJumpLambda00 (a₁ l₀ l₁ : ℝ) : ℂ :=
  stepTransferMatrix a₁ l₀ l₁ 0 1

/-- Defining formula for `oneJumpLambda00`. -/
theorem oneJumpLambda00_def (a₁ l₀ l₁ : ℝ) :
    oneJumpLambda00 a₁ l₀ l₁ = stepTransferMatrix a₁ l₀ l₁ 0 1 := by
  rfl

/-- Decaying-mode surface coefficient $\lambda_{0,1}$ of the single-jump transfer matrix at jump
height $a_1$ between layer parameters $l_0$ and $l_1$. -/
noncomputable def oneJumpLambda01 (a₁ l₀ l₁ : ℝ) : ℂ :=
  stepTransferMatrix a₁ l₀ l₁ 1 1

/-- Defining formula for `oneJumpLambda01`. -/
theorem oneJumpLambda01_def (a₁ l₀ l₁ : ℝ) :
    oneJumpLambda01 a₁ l₀ l₁ = stepTransferMatrix a₁ l₀ l₁ 1 1 := by
  rfl

/-- Explicit single-exponential formula for `oneJumpLambda00 a₁ l₀ l₁` when $l_0 \ne 0$ and
$l_1 \ne 0$. -/
theorem oneJumpLambda00_eq_exp {l₀ l₁ : ℝ} (hl₀ : l₀ ≠ 0) (hl₁ : l₁ ≠ 0) (a₁ : ℝ) :
    oneJumpLambda00 a₁ l₀ l₁ =
      (Complex.exp ((-(1 + Complex.I) * (a₁ : ℂ) * ((l₁ : ℂ) + l₀)) / ((l₁ : ℂ) * l₀)) *
        (-(l₁ : ℂ) + l₀)) / (2 * (l₀ : ℂ)) := by
  rw [oneJumpLambda00, stepTransferMatrix_apply_zero_one hl₀, exp_combine_neg hl₀ hl₁]
  ring

/-- Explicit single-exponential formula for `oneJumpLambda01 a₁ l₀ l₁` when $l_0 \ne 0$ and
$l_1 \ne 0$. -/
theorem oneJumpLambda01_eq_exp {l₀ l₁ : ℝ} (hl₀ : l₀ ≠ 0) (hl₁ : l₁ ≠ 0) (a₁ : ℝ) :
    oneJumpLambda01 a₁ l₀ l₁ =
      (Complex.exp (((1 + Complex.I) * (a₁ : ℂ) * ((l₁ : ℂ) - l₀)) / ((l₁ : ℂ) * l₀)) *
        ((l₁ : ℂ) + l₀)) / (2 * (l₀ : ℂ)) := by
  rw [oneJumpLambda01, stepTransferMatrix_apply_one_one hl₀, exp_combine_pos_neg hl₀ hl₁]
  ring

/-- For $a_1 > 0$, $l_0 > 0$, and $l_1 > 0$, the growing-mode transfer coefficient has strictly
smaller norm than the decaying-mode transfer coefficient:
$\|\lambda_{0,0}\| < \|\lambda_{0,1}\|$. -/
theorem norm_oneJumpLambda00_lt_norm_oneJumpLambda01 {a₁ l₀ l₁ : ℝ}
    (ha₁ : 0 < a₁) (hl₀ : 0 < l₀) (hl₁ : 0 < l₁) :
    ‖oneJumpLambda00 a₁ l₀ l₁‖ < ‖oneJumpLambda01 a₁ l₀ l₁‖ := by
  have h2l₀ : 0 < 2 * l₀ := by linarith
  have hsum_pos : 0 < l₀ + l₁ := by linarith
  rw [oneJumpLambda00, oneJumpLambda01, stepTransferMatrix_apply_zero_one hl₀.ne',
    stepTransferMatrix_apply_one_one hl₀.ne']
  have hn_sub : ‖((l₀ - l₁ : ℂ) / (2 * l₀))‖ = |l₀ - l₁| / (2 * l₀) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h2l₀]
  have hn_add : ‖((l₀ + l₁ : ℂ) / (2 * l₀))‖ = (l₀ + l₁) / (2 * l₀) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hsum_pos, abs_of_pos h2l₀]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_alphaHatCoeff, norm_alphaCoeff,
    norm_betaHatCoeff, hn_sub, hn_add]
  have hexp_lt : Real.exp (-(a₁ / l₀)) < Real.exp (a₁ / l₀) :=
    Real.exp_lt_exp.mpr (by have := div_pos ha₁ hl₀; linarith)
  have hfrac_lt : |l₀ - l₁| / (2 * l₀) < (l₀ + l₁) / (2 * l₀) :=
    div_lt_div_of_pos_right (abs_sub_lt_add_of_pos hl₀ hl₁) h2l₀
  have hb_pos : 0 < Real.exp (-(a₁ / l₁)) := Real.exp_pos _
  have ha_pos : 0 < Real.exp (a₁ / l₀) := Real.exp_pos _
  have h1 : Real.exp (-(a₁ / l₀)) * Real.exp (-(a₁ / l₁)) <
      Real.exp (a₁ / l₀) * Real.exp (-(a₁ / l₁)) :=
    mul_lt_mul_of_pos_right hexp_lt hb_pos
  calc
    Real.exp (-(a₁ / l₀)) * Real.exp (-(a₁ / l₁)) * (|l₀ - l₁| / (2 * l₀)) ≤
        Real.exp (a₁ / l₀) * Real.exp (-(a₁ / l₁)) * (|l₀ - l₁| / (2 * l₀)) :=
      mul_le_mul_of_nonneg_right h1.le (div_nonneg (abs_nonneg _) h2l₀.le)
    _ < Real.exp (a₁ / l₀) * Real.exp (-(a₁ / l₁)) * ((l₀ + l₁) / (2 * l₀)) :=
      mul_lt_mul_of_pos_left hfrac_lt (mul_pos ha_pos hb_pos)

/-- For $a_1 > 0$, $l_0 > 0$, and $l_1 > 0$, the single-jump surface transfer sum
`oneJumpLambda00 a₁ l₀ l₁ + oneJumpLambda01 a₁ l₀ l₁` is nonzero. -/
theorem oneJumpLambda00_add_oneJumpLambda01_ne_zero {a₁ l₀ l₁ : ℝ}
    (ha₁ : 0 < a₁) (hl₀ : 0 < l₀) (hl₁ : 0 < l₁) :
    oneJumpLambda00 a₁ l₀ l₁ + oneJumpLambda01 a₁ l₀ l₁ ≠ 0 :=
  ne_zero_of_norm_lt (norm_oneJumpLambda00_lt_norm_oneJumpLambda01 ha₁ hl₀ hl₁)

/-! ### Two-Jump Transfer Coefficients ($6 \times 6$ System) -/

/-- Growing-mode surface coefficient $\lambda_{0,0}$ of the two-jump transfer matrix product at
jump heights $a_1, a_2$ and layer parameters $l_0, l_1, l_2$. -/
noncomputable def twoJumpLambda00 (a₁ a₂ l₀ l₁ l₂ : ℝ) : ℂ :=
  (stepTransferMatrix a₁ l₀ l₁ * stepTransferMatrix a₂ l₁ l₂) 0 1

/-- Defining formula for `twoJumpLambda00`. -/
theorem twoJumpLambda00_def (a₁ a₂ l₀ l₁ l₂ : ℝ) :
    twoJumpLambda00 a₁ a₂ l₀ l₁ l₂ =
      (stepTransferMatrix a₁ l₀ l₁ * stepTransferMatrix a₂ l₁ l₂) 0 1 := by
  rfl

/-- Decaying-mode surface coefficient $\lambda_{0,1}$ of the two-jump transfer matrix product at
jump heights $a_1, a_2$ and layer parameters $l_0, l_1, l_2$. -/
noncomputable def twoJumpLambda01 (a₁ a₂ l₀ l₁ l₂ : ℝ) : ℂ :=
  (stepTransferMatrix a₁ l₀ l₁ * stepTransferMatrix a₂ l₁ l₂) 1 1

/-- Defining formula for `twoJumpLambda01`. -/
theorem twoJumpLambda01_def (a₁ a₂ l₀ l₁ l₂ : ℝ) :
    twoJumpLambda01 a₁ a₂ l₀ l₁ l₂ =
      (stepTransferMatrix a₁ l₀ l₁ * stepTransferMatrix a₂ l₁ l₂) 1 1 := by
  rfl

/-- Strict norm inequality $\|c_2 \theta_1 - c_1 \eta_2\| < \|c_2 \theta_2 - c_1 \eta_1\|$ for the
two-jump intermediate combinations with $a_1 < a_2$ and $l_0, l_1, l_2 > 0$. -/
theorem norm_twoJumpClaim_gt {a₁ a₂ l₀ l₁ l₂ : ℝ}
    (ha₁₂ : a₁ < a₂) (hl₀ : 0 < l₀) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    let c₁ : ℂ := Complex.exp (((2 + 2 * Complex.I) * (a₁ : ℂ)) / (l₁ : ℂ))
    let c₂ : ℂ := Complex.exp (((2 + 2 * Complex.I) * (a₂ : ℂ)) / (l₁ : ℂ))
    let η₁ : ℂ := ((l₁ - l₀) * (l₁ - l₂) : ℂ)
    let η₂ : ℂ := ((l₁ + l₀) * (l₁ - l₂) : ℂ)
    let θ₁ : ℂ := ((l₁ - l₀) * (l₁ + l₂) : ℂ)
    let θ₂ : ℂ := ((l₁ + l₀) * (l₁ + l₂) : ℂ)
    ‖c₂ * θ₁ - c₁ * η₂‖ < ‖c₂ * θ₂ - c₁ * η₁‖ := by
  intro c₁ c₂ η₁ η₂ θ₁ θ₂
  have hdiff :
      Complex.normSq (c₂ * θ₂ - c₁ * η₁) - Complex.normSq (c₂ * θ₁ - c₁ * η₂) =
        4 * l₁ * l₀ *
          (Complex.normSq c₂ * (l₁ + l₂) ^ 2 - Complex.normSq c₁ * (l₁ - l₂) ^ 2) := by
    simp only [η₁, η₂, θ₁, θ₂, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have hc₁_norm : ‖c₁‖ = Real.exp (2 * a₁ / l₁) := by
    simp only [c₁, Complex.norm_exp, add_mul, Complex.div_ofReal_re]
    congr 1
    simp [Complex.mul_re]
  have hc₂_norm : ‖c₂‖ = Real.exp (2 * a₂ / l₁) := by
    simp only [c₂, Complex.norm_exp, add_mul, Complex.div_ofReal_re]
    congr 1
    simp [Complex.mul_re]
  have hc_lt : Complex.normSq c₁ < Complex.normSq c₂ := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hc₁_norm, hc₂_norm]
    have hexp : Real.exp (2 * a₁ / l₁) < Real.exp (2 * a₂ / l₁) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by linarith) hl₁)
    exact sq_lt_sq' (by linarith [Real.exp_pos (2 * a₁ / l₁)]) hexp
  have hl_sq : (l₁ - l₂) ^ 2 < (l₁ + l₂) ^ 2 := by
    nlinarith
  have hinner_pos : 0 < Complex.normSq c₂ * (l₁ + l₂) ^ 2 - Complex.normSq c₁ * (l₁ - l₂) ^ 2 := by
    have hc₁_pos : 0 < Complex.normSq c₁ := by
      rw [Complex.normSq_eq_norm_sq, hc₁_norm]
      exact sq_pos_of_pos (Real.exp_pos _)
    have hstep1 : Complex.normSq c₁ * (l₁ - l₂) ^ 2 ≤ Complex.normSq c₂ * (l₁ - l₂) ^ 2 :=
      mul_le_mul_of_nonneg_right hc_lt.le (sq_nonneg _)
    have hstep2 : Complex.normSq c₂ * (l₁ - l₂) ^ 2 < Complex.normSq c₂ * (l₁ + l₂) ^ 2 :=
      mul_lt_mul_of_pos_left hl_sq (lt_trans hc₁_pos hc_lt)
    linarith
  have hsq_lt : Complex.normSq (c₂ * θ₁ - c₁ * η₂) < Complex.normSq (c₂ * θ₂ - c₁ * η₁) := by
    have hprod_pos : 0 < 4 * l₁ * l₀ *
        (Complex.normSq c₂ * (l₁ + l₂) ^ 2 - Complex.normSq c₁ * (l₁ - l₂) ^ 2) :=
      mul_pos (by positivity) hinner_pos
    linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq_lt
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt

private lemma betaCoeff_eq_hat_mul_c (a l : ℝ) :
    betaCoeff a l =
      betaHatCoeff a l * Complex.exp (((2 + 2 * Complex.I) * (a : ℂ)) / (l : ℂ)) := by
  rw [betaCoeff, betaHatCoeff, ← Complex.exp_add]
  congr 1
  ring

private lemma alphaCoeff_eq_hat_mul_c (a l : ℝ) :
    alphaCoeff a l =
      alphaHatCoeff a l * Complex.exp (((2 + 2 * Complex.I) * (a : ℂ)) / (l : ℂ)) := by
  rw [alphaCoeff, alphaHatCoeff, ← Complex.exp_add]
  congr 1
  ring

/-- For $0 < a_1 < a_2$ and $l_0, l_1, l_2 > 0$, the two-jump growing-mode surface coefficient has
strictly smaller norm than the decaying-mode surface coefficient:
$\|\lambda_{0,0}\| < \|\lambda_{0,1}\|$. -/
theorem norm_twoJumpLambda00_lt_norm_twoJumpLambda01 {a₁ a₂ l₀ l₁ l₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (hl₀ : 0 < l₀) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    ‖twoJumpLambda00 a₁ a₂ l₀ l₁ l₂‖ < ‖twoJumpLambda01 a₁ a₂ l₀ l₁ l₂‖ := by
  let c₁ : ℂ := Complex.exp (((2 + 2 * Complex.I) * (a₁ : ℂ)) / (l₁ : ℂ))
  let c₂ : ℂ := Complex.exp (((2 + 2 * Complex.I) * (a₂ : ℂ)) / (l₁ : ℂ))
  let η₁ : ℂ := ((l₁ - l₀) * (l₁ - l₂) : ℂ)
  let η₂ : ℂ := ((l₁ + l₀) * (l₁ - l₂) : ℂ)
  let θ₁ : ℂ := ((l₁ - l₀) * (l₁ + l₂) : ℂ)
  let θ₂ : ℂ := ((l₁ + l₀) * (l₁ + l₂) : ℂ)
  let pref : ℂ :=
    (alphaHatCoeff a₂ l₁ * betaHatCoeff a₂ l₂ * betaHatCoeff a₁ l₁) / (4 * (l₀ : ℂ) * (l₁ : ℂ))
  have hl₀_c : (l₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl₀.ne'
  have hl₁_c : (l₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl₁.ne'
  have h00 : twoJumpLambda00 a₁ a₂ l₀ l₁ l₂ =
      pref * (alphaHatCoeff a₁ l₀ * -(c₂ * θ₁ - c₁ * η₂)) := by
    rw [twoJumpLambda00, Matrix.mul_apply, Fin.sum_univ_two,
      stepTransferMatrix_apply_zero_zero hl₀.ne', stepTransferMatrix_apply_zero_one hl₀.ne',
      stepTransferMatrix_apply_zero_one hl₁.ne', stepTransferMatrix_apply_one_one hl₁.ne',
      betaCoeff_eq_hat_mul_c a₁ l₁, alphaCoeff_eq_hat_mul_c a₂ l₁]
    simp only [pref, c₁, c₂, η₂, θ₁]
    field_simp [hl₀_c, hl₁_c]
    ring
  have h01 : twoJumpLambda01 a₁ a₂ l₀ l₁ l₂ =
      pref * (alphaCoeff a₁ l₀ * (c₂ * θ₂ - c₁ * η₁)) := by
    rw [twoJumpLambda01, Matrix.mul_apply, Fin.sum_univ_two,
      stepTransferMatrix_apply_one_zero hl₀.ne', stepTransferMatrix_apply_one_one hl₀.ne',
      stepTransferMatrix_apply_zero_one hl₁.ne', stepTransferMatrix_apply_one_one hl₁.ne',
      betaCoeff_eq_hat_mul_c a₁ l₁, alphaCoeff_eq_hat_mul_c a₂ l₁]
    simp only [pref, c₁, c₂, η₁, θ₂]
    field_simp [hl₀_c, hl₁_c]
    ring
  have hpref_ne : pref ≠ 0 := by
    simp only [pref]
    refine div_ne_zero (mul_ne_zero (mul_ne_zero (alphaHatCoeff_ne_zero _ _)
      (betaHatCoeff_ne_zero _ _)) (betaHatCoeff_ne_zero _ _)) ?_
    exact mul_ne_zero (mul_ne_zero (by norm_num) hl₀_c) hl₁_c
  have hpref_pos : 0 < ‖pref‖ := norm_pos_iff.mpr hpref_ne
  have hclaim : ‖c₂ * θ₁ - c₁ * η₂‖ < ‖c₂ * θ₂ - c₁ * η₁‖ :=
    norm_twoJumpClaim_gt ha₁₂ hl₀ hl₁ hl₂
  have hexp_lt : Real.exp (-(a₁ / l₀)) < Real.exp (a₁ / l₀) :=
    Real.exp_lt_exp.mpr (by have := div_pos ha₁ hl₀; linarith)
  rw [h00, h01, norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_alphaHatCoeff,
    norm_alphaCoeff]
  refine mul_lt_mul_of_pos_left ?_ hpref_pos
  calc
    Real.exp (-(a₁ / l₀)) * ‖c₂ * θ₁ - c₁ * η₂‖ ≤
        Real.exp (a₁ / l₀) * ‖c₂ * θ₁ - c₁ * η₂‖ :=
      mul_le_mul_of_nonneg_right hexp_lt.le (norm_nonneg _)
    _ < Real.exp (a₁ / l₀) * ‖c₂ * θ₂ - c₁ * η₁‖ :=
      mul_lt_mul_of_pos_left hclaim (Real.exp_pos _)

/-- For $0 < a_1 < a_2$ and $l_0, l_1, l_2 > 0$, the two-jump surface transfer sum
`twoJumpLambda00 a₁ a₂ l₀ l₁ l₂ + twoJumpLambda01 a₁ a₂ l₀ l₁ l₂` is nonzero. -/
theorem twoJumpLambda00_add_twoJumpLambda01_ne_zero {a₁ a₂ l₀ l₁ l₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (hl₀ : 0 < l₀) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) :
    twoJumpLambda00 a₁ a₂ l₀ l₁ l₂ + twoJumpLambda01 a₁ a₂ l₀ l₁ l₂ ≠ 0 :=
  ne_zero_of_norm_lt (norm_twoJumpLambda00_lt_norm_twoJumpLambda01 ha₁ ha₁₂ hl₀ hl₁ hl₂)

/-! ### $n$-Jump Transfer Matrix Product & Unconditional Möbius Contraction -/

/-- Ordered $2 \times 2$ transfer matrix product
$\prod_{k=0}^{n-1} \mathrm{stepTransferMatrix}(a_k, l_k, l_{k+1})$ across $n$ viscosity jumps. -/
noncomputable def multiJumpTransferProduct (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (List.ofFn fun k : Fin n ↦ stepTransferMatrix (a k) (l k.castSucc) (l k.succ)).prod

/-- Defining formula for `multiJumpTransferProduct`. -/
theorem multiJumpTransferProduct_def (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) :
    multiJumpTransferProduct n a l =
      (List.ofFn fun k : Fin n ↦ stepTransferMatrix (a k) (l k.castSucc) (l k.succ)).prod := by
  rfl

/-- Growing-mode surface entry $\lambda_{0,0}$ at $(0, 1)$ of the $n$-jump transfer product. -/
noncomputable def multiJumpLambda00 (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) : ℂ :=
  multiJumpTransferProduct n a l 0 1

/-- Defining formula for `multiJumpLambda00`. -/
theorem multiJumpLambda00_def (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) :
    multiJumpLambda00 n a l = multiJumpTransferProduct n a l 0 1 := by
  rfl

/-- Decaying-mode surface entry $\lambda_{0,1}$ at $(1, 1)$ of the $n$-jump transfer product. -/
noncomputable def multiJumpLambda01 (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) : ℂ :=
  multiJumpTransferProduct n a l 1 1

/-- Defining formula for `multiJumpLambda01`. -/
theorem multiJumpLambda01_def (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ) :
    multiJumpLambda01 n a l = multiJumpTransferProduct n a l 1 1 := by
  rfl

@[simp, grind =]
theorem multiJumpTransferProduct_zero (a : Fin 0 → ℝ) (l : Fin 1 → ℝ) :
    multiJumpTransferProduct 0 a l = 1 := by
  simp [multiJumpTransferProduct]

@[simp, grind =]
theorem multiJumpLambda00_zero (a : Fin 0 → ℝ) (l : Fin 1 → ℝ) :
    multiJumpLambda00 0 a l = 0 := by
  simp [multiJumpLambda00]

@[simp, grind =]
theorem multiJumpLambda01_zero (a : Fin 0 → ℝ) (l : Fin 1 → ℝ) :
    multiJumpLambda01 0 a l = 1 := by
  simp [multiJumpLambda01]

/-- Left-peeling recursion for `multiJumpTransferProduct (n + 1) a l`, factoring out the first
interface transfer matrix `stepTransferMatrix (a 0) (l 0) (l 1)`. -/
theorem multiJumpTransferProduct_succ_left (n : ℕ) (a : Fin (n + 1) → ℝ) (l : Fin (n + 2) → ℝ) :
    multiJumpTransferProduct (n + 1) a l =
      stepTransferMatrix (a 0) (l 0) (l 1) *
        multiJumpTransferProduct n (fun k ↦ a k.succ) (fun k ↦ l k.succ) := by
  rw [multiJumpTransferProduct, List.ofFn_succ, List.prod_cons, Fin.castSucc_zero,
    Fin.succ_zero_eq_one, multiJumpTransferProduct]
  congr 2

/-- Right-peeling recursion for `multiJumpTransferProduct (n + 1) a l`, factoring out the last
interface transfer matrix `stepTransferMatrix (a (Fin.last n)) ...`. -/
theorem multiJumpTransferProduct_succ_right (n : ℕ) (a : Fin (n + 1) → ℝ) (l : Fin (n + 2) → ℝ) :
    multiJumpTransferProduct (n + 1) a l =
      multiJumpTransferProduct n (fun k ↦ a k.castSucc) (fun k ↦ l k.castSucc) *
        stepTransferMatrix (a (Fin.last n)) (l (Fin.castSucc (Fin.last n)))
          (l (Fin.last (n + 1))) := by
  rw [multiJumpTransferProduct, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, Fin.succ_last, multiJumpTransferProduct]
  congr 2

@[simp, grind =]
theorem multiJumpTransferProduct_one (a : Fin 1 → ℝ) (l : Fin 2 → ℝ) :
    multiJumpTransferProduct 1 a l = stepTransferMatrix (a 0) (l 0) (l 1) := by
  rw [multiJumpTransferProduct_succ_left, multiJumpTransferProduct_zero, mul_one]

@[simp, grind =]
theorem multiJumpLambda00_one (a : Fin 1 → ℝ) (l : Fin 2 → ℝ) :
    multiJumpLambda00 1 a l = oneJumpLambda00 (a 0) (l 0) (l 1) := by
  simp [multiJumpLambda00, oneJumpLambda00]

@[simp, grind =]
theorem multiJumpLambda01_one (a : Fin 1 → ℝ) (l : Fin 2 → ℝ) :
    multiJumpLambda01 1 a l = oneJumpLambda01 (a 0) (l 0) (l 1) := by
  simp [multiJumpLambda01, oneJumpLambda01]

/-- For $n = 2$, `multiJumpTransferProduct 2 a l` coincides with the two-step matrix product
`stepTransferMatrix (a 0) (l 0) (l 1) * stepTransferMatrix (a 1) (l 1) (l 2)`. -/
theorem multiJumpTransferProduct_two (a : Fin 2 → ℝ) (l : Fin 3 → ℝ) :
    multiJumpTransferProduct 2 a l =
      stepTransferMatrix (a 0) (l 0) (l 1) * stepTransferMatrix (a 1) (l 1) (l 2) := by
  rw [multiJumpTransferProduct_succ_left, multiJumpTransferProduct_one]
  rfl

/-- Agreement between `multiJumpLambda00` at $n = 2$ and `twoJumpLambda00`. -/
theorem multiJumpLambda00_two (a : Fin 2 → ℝ) (l : Fin 3 → ℝ) :
    multiJumpLambda00 2 a l = twoJumpLambda00 (a 0) (a 1) (l 0) (l 1) (l 2) := by
  rw [multiJumpLambda00, multiJumpTransferProduct_two, twoJumpLambda00]

/-- Agreement between `multiJumpLambda01` at $n = 2$ and `twoJumpLambda01`. -/
theorem multiJumpLambda01_two (a : Fin 2 → ℝ) (l : Fin 3 → ℝ) :
    multiJumpLambda01 2 a l = twoJumpLambda01 (a 0) (a 1) (l 0) (l 1) (l 2) := by
  rw [multiJumpLambda01, multiJumpTransferProduct_two, twoJumpLambda01]

/-- Iterating the interface jump conditions across $n$ jumps expresses the surface-layer mode pair
`c 0` as `multiJumpTransferProduct n a l *ᵥ c (Fin.last n)` whenever all lower layer parameters are
nonzero. -/
theorem multiJumpTransferProduct_mulVec_of_jump_eq (n : ℕ) (a : Fin n → ℝ) (l : Fin (n + 1) → ℝ)
    (c : Fin (n + 1) → Fin 2 → ℂ) (hl : ∀ k : Fin n, l k.castSucc ≠ 0)
    (hc : ∀ k : Fin n,
      leftJumpMatrix (a k) (l k.castSucc) *ᵥ c k.castSucc =
        rightJumpMatrix (a k) (l k.succ) *ᵥ c k.succ) :
    c 0 = multiJumpTransferProduct n a l *ᵥ c (Fin.last n) := by
  induction n with
  | zero =>
    simp [Fin.last]
  | succ m ih =>
    have hc0 : c 0 = stepTransferMatrix (a 0) (l 0) (l 1) *ᵥ c 1 := by
      have h0 := hc 0
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0
      exact (mulVec_leftJumpMatrix_eq_iff (by simpa using hl 0) (a 0) (l 1) (c 0) (c 1)).mp h0
    have htail : c 1 =
        multiJumpTransferProduct m (fun k ↦ a k.succ) (fun k ↦ l k.succ) *ᵥ
          c (Fin.last (m + 1)) := by
      simpa [Fin.succ_zero_eq_one, Fin.succ_last] using
        ih (fun k ↦ a k.succ) (fun k ↦ l k.succ) (fun k ↦ c k.succ)
          (fun k ↦ by simpa [Fin.castSucc_succ] using hl k.succ)
          (fun k ↦ by simpa [Fin.castSucc_succ] using hc k.succ)
    rw [hc0, htail, multiJumpTransferProduct_succ_left, Matrix.mulVec_mulVec]

/-- Applying `multiJumpTransferProduct n a l` to a top-layer vector `(0, A)` with vanishing growing
mode yields `(multiJumpLambda00 n a l * A, multiJumpLambda01 n a l * A)`. -/
theorem multiJumpTransferProduct_mulVec_of_fst_eq_zero (n : ℕ) (a : Fin n → ℝ)
    (l : Fin (n + 1) → ℝ) {v : Fin 2 → ℂ} (hv : v 0 = 0) :
    multiJumpTransferProduct n a l *ᵥ v =
      ![multiJumpLambda00 n a l * v 1, multiJumpLambda01 n a l * v 1] := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv, mul_zero, zero_add]
  fin_cases i <;> simp [multiJumpLambda00, multiJumpLambda01]

private lemma norm_add_real_mul_lt {p q : ℂ} {σ : ℝ} (hpq : ‖p‖ < ‖q‖) (hσ : |σ| < 1) :
    ‖p + (σ : ℂ) * q‖ < ‖q + (σ : ℂ) * p‖ := by
  have hdiff :
      Complex.normSq (q + (σ : ℂ) * p) - Complex.normSq (p + (σ : ℂ) * q) =
        (1 - σ ^ 2) * (Complex.normSq q - Complex.normSq p) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hσ_sq : 0 < 1 - σ ^ 2 := by
    obtain ⟨hσ1, hσ2⟩ := abs_lt.mp hσ
    nlinarith
  have hpq_sq : Complex.normSq p < Complex.normSq q := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    exact sq_lt_sq' (by linarith [norm_nonneg p]) hpq
  have hsq_lt : Complex.normSq (p + (σ : ℂ) * q) < Complex.normSq (q + (σ : ℂ) * p) := by
    have hpos : 0 < (1 - σ ^ 2) * (Complex.normSq q - Complex.normSq p) :=
      mul_pos hσ_sq (sub_pos.mpr hpq_sq)
    linarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq_lt
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt

/-- Sharp exponential Möbius-contraction invariant for $m + 1$ jumps: for strictly increasing jump
heights $a$ and positive layer parameters $l > 0$, the decaying-mode surface entry
`multiJumpLambda01 (m + 1) a l` is nonzero and
`‖multiJumpLambda00 (m + 1) a l‖ < Real.exp (-2 * a 0 / l 0) * ‖multiJumpLambda01 (m + 1) a l‖`. -/
theorem multiJumpLambda_succ_contraction (m : ℕ) {a : Fin (m + 1) → ℝ} {l : Fin (m + 2) → ℝ}
    (ha_mono : StrictMono a) (hl_pos : ∀ k : Fin (m + 2), 0 < l k) :
    multiJumpLambda01 (m + 1) a l ≠ 0 ∧
      ‖multiJumpLambda00 (m + 1) a l‖ <
        Real.exp (-2 * a 0 / l 0) * ‖multiJumpLambda01 (m + 1) a l‖ := by
  induction m with
  | zero =>
    have hl0 : 0 < l 0 := hl_pos 0
    have hl1 : 0 < l 1 := hl_pos 1
    have h2l0 : 0 < 2 * l 0 := by linarith
    have hsum : 0 < l 0 + l 1 := by linarith
    rw [multiJumpLambda00_one, multiJumpLambda01_one, oneJumpLambda00, oneJumpLambda01,
      stepTransferMatrix_apply_zero_one hl0.ne', stepTransferMatrix_apply_one_one hl0.ne']
    constructor
    · refine mul_ne_zero (mul_ne_zero (alphaCoeff_ne_zero _ _) (betaHatCoeff_ne_zero _ _)) ?_
      refine div_ne_zero ?_ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hl0.ne'))
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr hsum.ne'
    · have hn_sub : ‖((l 0 - l 1 : ℂ) / (2 * l 0))‖ = |l 0 - l 1| / (2 * l 0) := by
        rw [← Complex.ofReal_sub, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
          ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h2l0]
      have hn_add : ‖((l 0 + l 1 : ℂ) / (2 * l 0))‖ = (l 0 + l 1) / (2 * l 0) := by
        rw [← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
          ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hsum,
          abs_of_pos h2l0]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_alphaHatCoeff, norm_alphaCoeff,
        norm_betaHatCoeff, hn_sub, hn_add]
      have hexp_split : Real.exp (-(a 0 / l 0)) =
          Real.exp (-2 * a 0 / l 0) * Real.exp (a 0 / l 0) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_split]
      have hfrac_lt : |l 0 - l 1| / (2 * l 0) < (l 0 + l 1) / (2 * l 0) :=
        div_lt_div_of_pos_right (abs_sub_lt_add_of_pos hl0 hl1) h2l0
      have hpos : 0 < Real.exp (-2 * a 0 / l 0) * Real.exp (a 0 / l 0) * Real.exp (-(a 0 / l 1)) :=
        mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (Real.exp_pos _)
      calc
        Real.exp (-2 * a 0 / l 0) * Real.exp (a 0 / l 0) * Real.exp (-(a 0 / l 1)) *
            (|l 0 - l 1| / (2 * l 0)) <
          Real.exp (-2 * a 0 / l 0) * Real.exp (a 0 / l 0) * Real.exp (-(a 0 / l 1)) *
            ((l 0 + l 1) / (2 * l 0)) :=
          mul_lt_mul_of_pos_left hfrac_lt hpos
        _ = Real.exp (-2 * a 0 / l 0) *
            (Real.exp (a 0 / l 0) * Real.exp (-(a 0 / l 1)) * ((l 0 + l 1) / (2 * l 0))) := by
          ring
  | succ d ih =>
    let a' : Fin (d + 1) → ℝ := fun k ↦ a k.succ
    let l' : Fin (d + 2) → ℝ := fun k ↦ l k.succ
    have ha'_mono : StrictMono a' := ha_mono.comp Fin.strictMono_succ
    have hl'_pos : ∀ k : Fin (d + 2), 0 < l' k := fun k ↦ hl_pos k.succ
    obtain ⟨hv'_ne, hu'_lt⟩ := ih ha'_mono hl'_pos
    have hl0 : 0 < l 0 := hl_pos 0
    have hl1 : 0 < l 1 := hl_pos 1
    have hsum : 0 < l 0 + l 1 := by linarith
    have h2l0 : 0 < 2 * l 0 := by linarith
    let u' : ℂ := multiJumpLambda00 (d + 1) a' l'
    let v' : ℂ := multiJumpLambda01 (d + 1) a' l'
    let p : ℂ := betaCoeff (a 0) (l 1) * u'
    let q : ℂ := betaHatCoeff (a 0) (l 1) * v'
    let c : ℝ := (l 0 + l 1) / (2 * l 0)
    let σ : ℝ := (l 0 - l 1) / (l 0 + l 1)
    have hc_pos : 0 < c := div_pos hsum h2l0
    have hσ_abs : |σ| < 1 := by
      simp only [σ, abs_div, abs_of_pos hsum]
      exact (div_lt_one hsum).mpr (abs_sub_lt_add_of_pos hl0 hl1)
    have hsum_c : (l 0 : ℂ) + l 1 ≠ 0 := by
      rw [← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr hsum.ne'
    have hl0_c : (l 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl0.ne'
    have hu_eq : multiJumpLambda00 (d + 2) a l =
        (c : ℂ) * alphaHatCoeff (a 0) (l 0) * (p + (σ : ℂ) * q) := by
      rw [multiJumpLambda00, multiJumpTransferProduct_succ_left (d + 1) a l, Matrix.mul_apply,
        Fin.sum_univ_two, stepTransferMatrix_apply_zero_zero hl0.ne',
        stepTransferMatrix_apply_zero_one hl0.ne']
      simp only [a', l', u', v', multiJumpLambda00, multiJumpLambda01, p, q, c, σ,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      field_simp [hl0_c, hsum_c]
    have hv_eq : multiJumpLambda01 (d + 2) a l =
        (c : ℂ) * alphaCoeff (a 0) (l 0) * (q + (σ : ℂ) * p) := by
      rw [multiJumpLambda01, multiJumpTransferProduct_succ_left (d + 1) a l, Matrix.mul_apply,
        Fin.sum_univ_two, stepTransferMatrix_apply_one_zero hl0.ne',
        stepTransferMatrix_apply_one_one hl0.ne']
      simp only [a', l', u', v', multiJumpLambda00, multiJumpLambda01, p, q, c, σ,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      field_simp [hl0_c, hsum_c]
      ring
    have ha01 : a 0 < a 1 := by
      have h01 : (0 : Fin (d + 2)) < 1 := Fin.zero_lt_one
      exact ha_mono h01
    have hq_pos : 0 < ‖q‖ := by
      simp only [q, norm_mul, norm_betaHatCoeff]
      exact mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hv'_ne)
    have hpq : ‖p‖ < ‖q‖ := by
      have hu'_lt' : ‖u'‖ < Real.exp (-2 * a 1 / l 1) * ‖v'‖ := by
        simpa [a', l', u', v', Fin.succ_zero_eq_one] using hu'_lt
      have hexp_prod :
          Real.exp (a 0 / l 1) * (Real.exp (-2 * a 1 / l 1) * ‖v'‖) =
            Real.exp (2 * (a 0 - a 1) / l 1) * ‖q‖ := by
        have hq_norm : ‖q‖ = Real.exp (-(a 0 / l 1)) * ‖v'‖ := by
          simp [q]
        have hexp_eq :
            Real.exp (a 0 / l 1) * Real.exp (-2 * a 1 / l 1) =
              Real.exp (2 * (a 0 - a 1) / l 1) * Real.exp (-(a 0 / l 1)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        rw [hq_norm, ← mul_assoc, hexp_eq, mul_assoc]
      have hexp_lt_one : Real.exp (2 * (a 0 - a 1) / l 1) < 1 := by
        rw [Real.exp_lt_one_iff]
        exact div_neg_of_neg_of_pos (by linarith) hl1
      calc
        ‖p‖ = Real.exp (a 0 / l 1) * ‖u'‖ := by simp [p]
        _ < Real.exp (a 0 / l 1) * (Real.exp (-2 * a 1 / l 1) * ‖v'‖) :=
          mul_lt_mul_of_pos_left hu'_lt' (Real.exp_pos _)
        _ = Real.exp (2 * (a 0 - a 1) / l 1) * ‖q‖ := hexp_prod
        _ < 1 * ‖q‖ := mul_lt_mul_of_pos_right hexp_lt_one hq_pos
        _ = ‖q‖ := one_mul _
    have hmobius : ‖p + (σ : ℂ) * q‖ < ‖q + (σ : ℂ) * p‖ :=
      norm_add_real_mul_lt hpq hσ_abs
    have hqp_ne : q + (σ : ℂ) * p ≠ 0 :=
      norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg _) hmobius)
    constructor
    · rw [hv_eq]
      exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_pos.ne')
        (alphaCoeff_ne_zero _ _)) hqp_ne
    · rw [hu_eq, hv_eq, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hc_pos, norm_alphaHatCoeff, norm_alphaCoeff]
      have hexp_split : Real.exp (-(a 0 / l 0)) =
          Real.exp (-2 * a 0 / l 0) * Real.exp (a 0 / l 0) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp_split]
      calc
        c * (Real.exp (-2 * a 0 / l 0) * Real.exp (a 0 / l 0)) * ‖p + (σ : ℂ) * q‖ <
            c * (Real.exp (-2 * a 0 / l 0) * Real.exp (a 0 / l 0)) * ‖q + (σ : ℂ) * p‖ :=
          mul_lt_mul_of_pos_left hmobius
            (mul_pos hc_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)))
        _ = Real.exp (-2 * a 0 / l 0) * (c * Real.exp (a 0 / l 0) * ‖q + (σ : ℂ) * p‖) := by
          ring

/-- Unconditional strict norm inequality $\|\lambda_{0,0}\| < \|\lambda_{0,1}\|$ for any $n \in
\mathbb{N}$, strictly increasing positive jump heights $a_0 < \dots < a_{n-1}$, and arbitrary
positive layer parameters $l_0, \dots, l_n > 0$. -/
theorem norm_multiJumpLambda00_lt_norm_multiJumpLambda01 (n : ℕ) {a : Fin n → ℝ}
    {l : Fin (n + 1) → ℝ} (ha_pos : ∀ k : Fin n, 0 < a k) (ha_mono : StrictMono a)
    (hl_pos : ∀ k : Fin (n + 1), 0 < l k) :
    ‖multiJumpLambda00 n a l‖ < ‖multiJumpLambda01 n a l‖ := by
  cases n with
  | zero =>
    simp
  | succ m =>
    obtain ⟨hv_ne, hu_lt⟩ := multiJumpLambda_succ_contraction m ha_mono hl_pos
    have hexp_lt : Real.exp (-2 * a 0 / l 0) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by linarith [ha_pos 0]) (hl_pos 0)
    calc
      ‖multiJumpLambda00 (m + 1) a l‖ <
          Real.exp (-2 * a 0 / l 0) * ‖multiJumpLambda01 (m + 1) a l‖ := hu_lt
      _ < 1 * ‖multiJumpLambda01 (m + 1) a l‖ :=
        mul_lt_mul_of_pos_right hexp_lt (norm_pos_iff.mpr hv_ne)
      _ = ‖multiJumpLambda01 (m + 1) a l‖ := one_mul _

/-- Unconditional non-vanishing of `multiJumpLambda00 n a l + multiJumpLambda01 n a l` for any
$n \in \mathbb{N}$, strictly increasing positive jump heights $a_0 < \dots < a_{n-1}$, and
arbitrary positive layer parameters $l_0, \dots, l_n > 0$. -/
theorem multiJumpLambda00_add_multiJumpLambda01_ne_zero (n : ℕ) {a : Fin n → ℝ}
    {l : Fin (n + 1) → ℝ} (ha_pos : ∀ k : Fin n, 0 < a k) (ha_mono : StrictMono a)
    (hl_pos : ∀ k : Fin (n + 1), 0 < l k) :
    multiJumpLambda00 n a l + multiJumpLambda01 n a l ≠ 0 :=
  ne_zero_of_norm_lt (norm_multiJumpLambda00_lt_norm_multiJumpLambda01 n ha_pos ha_mono hl_pos)

/-! ### Small-Jump Existence Theorem & Inductive Perturbation Step -/

/-- For any $n \in \mathbb{N}$ and strictly increasing positive jump heights $a$, there exist
positive thresholds $\varepsilon_k > 0$ ($k = 0, \dots, n - 1$) such that every positive viscosity
profile $l_0, \dots, l_n > 0$ satisfying $|l_{k+1} - l_k| / |l_{k+1} + l_k| \le \varepsilon_k$ has
`multiJumpLambda00 n a l + multiJumpLambda01 n a l ≠ 0`. -/
theorem exists_eps_multiJumpLambda00_add_multiJumpLambda01_ne_zero (n : ℕ) {a : Fin n → ℝ}
    (ha_pos : ∀ k : Fin n, 0 < a k) (ha_mono : StrictMono a) :
    ∃ ε : Fin n → ℝ, (∀ k : Fin n, 0 < ε k) ∧
      ∀ l : Fin (n + 1) → ℝ, (∀ k : Fin (n + 1), 0 < l k) →
        (∀ k : Fin n, |l k.succ - l k.castSucc| / |l k.succ + l k.castSucc| ≤ ε k) →
          multiJumpLambda00 n a l + multiJumpLambda01 n a l ≠ 0 := by
  exact ⟨fun _ ↦ 1, fun _ ↦ one_pos,
    fun l hl_pos _ ↦ multiJumpLambda00_add_multiJumpLambda01_ne_zero n ha_pos ha_mono hl_pos⟩

/-- Right-multiplication column-sum identity for `paperUnscaledTransferMatrix`, expressing the
second-column sum of `M * paperUnscaledTransferMatrix a l_prev l_curr` in terms of the first-column
sum `M 0 0 + M 1 0` and second-column sum `M 0 1 + M 1 1`. -/
theorem paperUnscaledTransferMatrix_col_sum_eq (a l_prev l_curr : ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (M * paperUnscaledTransferMatrix a l_prev l_curr) 0 1 +
        (M * paperUnscaledTransferMatrix a l_prev l_curr) 1 1 =
      (l_curr - l_prev : ℂ) * (M 0 0 + M 1 0) * alphaHatCoeff a l_prev * betaHatCoeff a l_curr -
        (M 0 1 + M 1 1) * (l_curr + l_prev : ℂ) * alphaCoeff a l_prev * betaHatCoeff a l_curr := by
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    paperUnscaledTransferMatrix_apply_zero_one, paperUnscaledTransferMatrix_apply_one_one]
  ring

/-- Inductive right-step column-sum identity expressing
`multiJumpLambda00 (k + 1) a l + multiJumpLambda01 (k + 1) a l` in terms of the prefix transfer
product's first-column sum $w_k + y_k$ and second-column sum $x_k + z_k$. -/
theorem multiJump_step_sum_eq (k : ℕ) (a : Fin (k + 1) → ℝ) (l : Fin (k + 2) → ℝ)
    (hl : l (Fin.castSucc (Fin.last k)) ≠ 0) :
    let a_prev : Fin k → ℝ := fun i ↦ a i.castSucc
    let l_prev : Fin (k + 1) → ℝ := fun i ↦ l i.castSucc
    let M : Matrix (Fin 2) (Fin 2) ℂ := multiJumpTransferProduct k a_prev l_prev
    let a_last : ℝ := a (Fin.last k)
    let l_k : ℝ := l (Fin.castSucc (Fin.last k))
    let l_succ : ℝ := l (Fin.last (k + 1))
    multiJumpLambda00 (k + 1) a l + multiJumpLambda01 (k + 1) a l =
      (betaHatCoeff a_last l_succ / (2 * (l_k : ℂ))) *
        ((M 0 0 + M 1 0) * alphaHatCoeff a_last l_k * (l_k - l_succ : ℂ) +
          (multiJumpLambda00 k a_prev l_prev + multiJumpLambda01 k a_prev l_prev) *
            alphaCoeff a_last l_k * (l_k + l_succ : ℂ)) := by
  intro a_prev l_prev M a_last l_k l_succ
  have hl_c : (l_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  rw [multiJumpLambda00, multiJumpLambda01, multiJumpTransferProduct_succ_right, Matrix.mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, stepTransferMatrix_apply_zero_one hl,
    stepTransferMatrix_apply_one_one hl]
  simp only [M, a_prev, l_prev, a_last, l_k, l_succ, multiJumpLambda00, multiJumpLambda01]
  field_simp [hl_c]
  ring

/-- Inductive right-step perturbation criterion: if $l_k > 0$, $l_{k+1} > 0$, and the relative jump
$|l_{k+1} - l_k| / |l_{k+1} + l_k|$ satisfies the strict bound
$(\|w_k + y_k\| / \|\alpha_k^2\|) (|l_{k+1} - l_k| / |l_{k+1} + l_k|) < \|x_k + z_k\|$, then
`multiJumpLambda00 (k + 1) a l + multiJumpLambda01 (k + 1) a l ≠ 0`. -/
theorem multiJump_step_sum_ne_zero_of_ratio_lt (k : ℕ) {a : Fin (k + 1) → ℝ}
    {l : Fin (k + 2) → ℝ} (hl_k : 0 < l (Fin.castSucc (Fin.last k)))
    (hl_succ : 0 < l (Fin.last (k + 1)))
    (hratio :
      (‖multiJumpTransferProduct k (fun i ↦ a i.castSucc) (fun i ↦ l i.castSucc) 0 0 +
          multiJumpTransferProduct k (fun i ↦ a i.castSucc) (fun i ↦ l i.castSucc) 1 0‖ /
        ‖alphaCoeff (a (Fin.last k)) (l (Fin.castSucc (Fin.last k))) ^ 2‖) *
        (|l (Fin.last (k + 1)) - l (Fin.castSucc (Fin.last k))| /
          |l (Fin.last (k + 1)) + l (Fin.castSucc (Fin.last k))|) <
      ‖multiJumpLambda00 k (fun i ↦ a i.castSucc) (fun i ↦ l i.castSucc) +
        multiJumpLambda01 k (fun i ↦ a i.castSucc) (fun i ↦ l i.castSucc)‖) :
    multiJumpLambda00 (k + 1) a l + multiJumpLambda01 (k + 1) a l ≠ 0 := by
  let a_prev : Fin k → ℝ := fun i ↦ a i.castSucc
  let l_prev : Fin (k + 1) → ℝ := fun i ↦ l i.castSucc
  let M : Matrix (Fin 2) (Fin 2) ℂ := multiJumpTransferProduct k a_prev l_prev
  let a_last : ℝ := a (Fin.last k)
  let l_k : ℝ := l (Fin.castSucc (Fin.last k))
  let l_succ : ℝ := l (Fin.last (k + 1))
  intro hzero
  rw [multiJump_step_sum_eq k a l hl_k.ne'] at hzero
  have hl_k_c : (l_k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl_k.ne'
  have hpref_ne : betaHatCoeff a_last l_succ / (2 * (l_k : ℂ)) ≠ 0 :=
    div_ne_zero (betaHatCoeff_ne_zero _ _) (mul_ne_zero (by norm_num) hl_k_c)
  have hinner :
      (M 0 0 + M 1 0) * alphaHatCoeff a_last l_k * (l_k - l_succ : ℂ) +
        (multiJumpLambda00 k a_prev l_prev + multiJumpLambda01 k a_prev l_prev) *
          alphaCoeff a_last l_k * (l_k + l_succ : ℂ) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hpref_ne
  have hsum_pos : 0 < l_succ + l_k := by linarith
  have hsum_c : (l_succ : ℂ) + l_k ≠ 0 := by
    rw [← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr hsum_pos.ne'
  have halpha_ne : alphaCoeff a_last l_k ≠ 0 := alphaCoeff_ne_zero _ _
  have hsolve :
      multiJumpLambda00 k a_prev l_prev + multiJumpLambda01 k a_prev l_prev =
        ((M 0 0 + M 1 0) / alphaCoeff a_last l_k ^ 2) *
          ((l_succ - l_k : ℂ) / (l_succ + l_k : ℂ)) := by
    have hhat : alphaHatCoeff a_last l_k = (alphaCoeff a_last l_k)⁻¹ :=
      (inv_alphaCoeff a_last l_k).symm
    rw [hhat] at hinner
    apply mul_right_cancel₀ (mul_ne_zero halpha_ne hsum_c)
    calc
      (multiJumpLambda00 k a_prev l_prev + multiJumpLambda01 k a_prev l_prev) *
          (alphaCoeff a_last l_k * ((l_succ : ℂ) + l_k)) =
        (multiJumpLambda00 k a_prev l_prev + multiJumpLambda01 k a_prev l_prev) *
          alphaCoeff a_last l_k * ((l_k : ℂ) + l_succ) := by ring
      _ = -((M 0 0 + M 1 0) * (alphaCoeff a_last l_k)⁻¹ * ((l_k : ℂ) - l_succ)) :=
        eq_neg_of_add_eq_zero_right hinner
      _ = ((M 0 0 + M 1 0) / alphaCoeff a_last l_k ^ 2) *
          ((l_succ - l_k : ℂ) / (l_succ + l_k : ℂ)) *
          (alphaCoeff a_last l_k * ((l_succ : ℂ) + l_k)) := by
          field_simp [halpha_ne, hsum_c]
          ring
  have hnorm_eq :
      ‖multiJumpLambda00 k a_prev l_prev + multiJumpLambda01 k a_prev l_prev‖ =
        (‖M 0 0 + M 1 0‖ / ‖alphaCoeff a_last l_k ^ 2‖) *
          (|l_succ - l_k| / |l_succ + l_k|) := by
    rw [hsolve, norm_mul, norm_div, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, abs_div]
  exact (ne_of_lt hratio) hnorm_eq.symm

end EkmanSpiral

end
