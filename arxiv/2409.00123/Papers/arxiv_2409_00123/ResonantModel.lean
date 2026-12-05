module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Rezaeizadeh and Silvia Mastellone, "Fast and Efficient Estimation of Resonant Modes: A Case
Study of Mechanical Drivelines", arXiv:2409.00123 (v1), https://arxiv.org/abs/2409.00123v1. Original
paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2409_00123/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-!
# SISO Resonant Mode Transfer Function and Linear Regression Model

This module formalizes Section I (Equations (1)–(5)) of Amin Rezaeizadeh and Silvia Mastellone,
"Fast and Efficient Estimation of Resonant Modes: A Case Study of Mechanical Drivelines"
(`arXiv:2409.00123v1`).

Around each resonant frequency, a single-input single-output (SISO) linear time-invariant system
with frequency response $G(j\omega)$ and discrete Fourier transform (DFT) input-output relation
$Y(j\omega) = G(j\omega) U(j\omega)$ is approximated by a second-order complex-conjugate pole model
$$G(j\omega) \approx \frac{c}{-\omega^2 + 2j\alpha\omega + \beta},$$
where $c = c_r + j c_i \in \mathbb{C}$ represents the local complex gain and $\alpha, \beta \in
\mathbb{R}$ encode the modal damping and stiffness parameters. The resonant frequency $f_r$ (in Hz)
and dimensionless damping factor $\zeta$ are recovered via
$$f_r = \frac{1}{2\pi}\sqrt{\beta - \alpha^2}, \qquad \zeta = \frac{\alpha}{\sqrt{\beta}}.$$
Splitting the complex input $U(j\omega) = U_r(\omega) + j U_i(\omega)$ and output
$Y(j\omega) = Y_r(\omega) + j Y_i(\omega)$ into real and imaginary parts transforms the complex
frequency-domain model equation into the real linear regression system $z(\omega) = H(\omega) x$
in the constant parameter vector $x = [\alpha, \beta, c_r, c_i]^T \in \mathbb{R}^4$.

## Main declarations

- `Papers.arxiv_2409_00123.sisoOutput`: frequency-domain SISO output
  $Y(j\omega) = G(j\omega)U(j\omega)$.
- `Papers.arxiv_2409_00123.resonantDenominator`: the second-order characteristic denominator
  $-\omega^2 + 2j\alpha\omega + \beta \in \mathbb{C}$ at angular frequency $\omega$.
- `Papers.arxiv_2409_00123.sisoTransferFunction`: the reduced-order SISO frequency response
  $c / (-\omega^2 + 2j\alpha\omega + \beta)$.
- `Papers.arxiv_2409_00123.resonantPolePlus`,
  `Papers.arxiv_2409_00123.resonantPoleMinus`: the complex-conjugate resonant poles
  $-\alpha \pm j\sqrt{\beta - \alpha^2}$ and their quadratic root and factorization identities.
- `Papers.arxiv_2409_00123.resonantFrequency`,
  `Papers.arxiv_2409_00123.dampingFactor`: the modal resonant frequency
  $f_r = \frac{1}{2\pi}\sqrt{\beta - \alpha^2}$ and damping factor
  $\zeta = \alpha / \sqrt{\beta}$, together with inverse reconstructions `betaOfModal` and
  `alphaOfModal` and round-trip bijectivity theorems on the underdamped domain $\alpha^2 < \beta$.
- `Papers.arxiv_2409_00123.sisoParamVec`, `Papers.arxiv_2409_00123.sisoMeasurementVec`,
  `Papers.arxiv_2409_00123.sisoRegressorMatrix`: the parameter vector
  $x = [\alpha, \beta, c_r, c_i]^T \in \mathbb{R}^4$, measurement vector
  $z(\omega) = [\omega^2 Y_r, \omega^2 Y_i]^T \in \mathbb{R}^2$, and $2 \times 4$ regressor matrix
  $H(\omega) \in \mathbb{R}^{2 \times 4}$.
- `Papers.arxiv_2409_00123.siso_complex_eq_iff_measurementVec_eq_mulVec`: exact equivalence
  between the complex frequency-domain relation and the real matrix equation $z(\omega) =
  H(\omega)x$.
- `Papers.arxiv_2409_00123.siso_transferFunction_eq_iff_measurementVec_eq_mulVec`: equivalence
  between the rational transfer-function equation $Y(j\omega) = G(j\omega)U(j\omega)$ and
  $z(\omega) = H(\omega)x$ whenever the resonant denominator is nonzero.
- `Papers.arxiv_2409_00123.sisoGramMatrix`, `Papers.arxiv_2409_00123.sisoGramMatrix_det`,
  `Papers.arxiv_2409_00123.sisoGramMatrix_det_ge`,
  `Papers.arxiv_2409_00123.sisoGramMatrix_det_pos`,
  `Papers.arxiv_2409_00123.sisoGramMatrix_posSemidef`,
  `Papers.arxiv_2409_00123.sisoGramMatrix_posDef`: closed-form determinant, sum-of-squares lower
  bound, positive semidefiniteness, and strict positive definiteness (full row rank) of
  $H(\omega) H(\omega)^T$.
- `Papers.arxiv_2409_00123.sisoStackedRegressor`,
  `Papers.arxiv_2409_00123.sisoStackedMeasurement`,
  `Papers.arxiv_2409_00123.sisoStackedMeasurement_eq_mulVec_iff`,
  `Papers.arxiv_2409_00123.eq_of_sisoStackedMeasurement_eq_mulVec`,
  `Papers.arxiv_2409_00123.siso_underdamped_identifiable_example`: two-frequency $4 \times 4$
  stacked regression model, unique parameter identifiability, and underdamped witness.

## Source correspondence

- Section I, Equation (1) (`main.tex` lines 76–78): `sisoOutput`, `sisoOutput_apply`.
- Section I, Equation (2) (`main.tex` lines 82–85): `resonantDenominator`, `sisoTransferFunction`,
  `resonantPolePlus`, `resonantPoleMinus`, `resonantDenominator_eq_mul_poles`.
- Section I, Equation (3), `\label{eq:fr}` (`main.tex` lines 87–90): `resonantFrequency`,
  `dampingFactor`, `betaOfModal`, `alphaOfModal`, `betaOfModal_resonantFrequency_dampingFactor`,
  `alphaOfModal_resonantFrequency_dampingFactor`, `resonantFrequency_alphaOfModal_betaOfModal`,
  `dampingFactor_alphaOfModal_betaOfModal`.
- Section I, Equation (4), `\label{eq:main}` (`main.tex` lines 94–98):
  `siso_complex_eq_iff_measurementVec_eq_mulVec`,
  `siso_transferFunction_eq_iff_measurementVec_eq_mulVec`.
- Section I, Equation (5), `\label{eq:zHx}` (`main.tex` lines 101–113): `sisoParamVec`,
  `sisoMeasurementVec`, `sisoRegressorMatrix`, `sisoGramMatrix`, `sisoGramMatrix_posSemidef`,
  `sisoGramMatrix_posDef`, `sisoStackedRegressor`, `sisoStackedMeasurement`,
  `siso_underdamped_identifiable_example`.
-/

public section

namespace Papers.arxiv_2409_00123

/-! ### Equation (1): Frequency-Domain SISO Input-Output Relation -/

/-- Frequency-domain output $Y(j\omega) = G(j\omega) U(j\omega)$ of a single-input single-output
(SISO) linear time-invariant system with frequency response `G` and input spectrum `U` evaluated
at angular frequency `ω`. -/
@[expose]
def sisoOutput (G U : ℝ → ℂ) (ω : ℝ) : ℂ :=
  G ω * U ω

/-- Evaluation of `sisoOutput` at angular frequency `ω`. -/
theorem sisoOutput_apply (G U : ℝ → ℂ) (ω : ℝ) : sisoOutput G U ω = G ω * U ω :=
  rfl

/-! ### Equation (2): Second-Order Resonant Transfer Function and Complex-Conjugate Poles -/

/-- The characteristic denominator $-\omega^2 + 2j\alpha\omega + \beta \in \mathbb{C}$ of the
reduced-order second-order resonant transfer function at angular frequency `ω` with modal
parameters `α` and `β`. -/
@[expose]
def resonantDenominator (α β ω : ℝ) : ℂ :=
  -((ω : ℂ) ^ 2) + 2 * Complex.I * (α : ℂ) * (ω : ℂ) + (β : ℂ)

@[simp]
theorem resonantDenominator_re (α β ω : ℝ) :
    (resonantDenominator α β ω).re = β - ω ^ 2 := by
  simp only [resonantDenominator, sq, Complex.add_re, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

@[simp]
theorem resonantDenominator_im (α β ω : ℝ) :
    (resonantDenominator α β ω).im = 2 * α * ω := by
  simp only [resonantDenominator, sq, Complex.add_im, Complex.neg_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

/-- The squared complex modulus of `resonantDenominator α β ω` is
$(\beta - \omega^2)^2 + (2\alpha\omega)^2$. -/
theorem resonantDenominator_normSq (α β ω : ℝ) :
    Complex.normSq (resonantDenominator α β ω) = (β - ω ^ 2) ^ 2 + (2 * α * ω) ^ 2 := by
  rw [Complex.normSq_apply, resonantDenominator_re, resonantDenominator_im]
  ring

/-- When $\beta > 0$ and $\alpha \neq 0$, the resonant denominator
$-\omega^2 + 2j\alpha\omega + \beta$ never vanishes at any real angular frequency
$\omega \in \mathbb{R}$. -/
theorem resonantDenominator_ne_zero_of_pos_of_ne_zero {α β : ℝ} (hβ : 0 < β) (hα : α ≠ 0)
    (ω : ℝ) : resonantDenominator α β ω ≠ 0 := by
  intro hZero
  have hIm : (resonantDenominator α β ω).im = 0 := by rw [hZero, Complex.zero_im]
  rw [resonantDenominator_im] at hIm
  have hω : ω = 0 := by
    rcases mul_eq_zero.mp hIm with h2α | hω
    · exfalso
      apply hα
      linarith
    · exact hω
  have hRe : (resonantDenominator α β ω).re = 0 := by rw [hZero, Complex.zero_re]
  rw [resonantDenominator_re, hω] at hRe
  linarith

/-- Whenever $\omega^2 \neq \beta$, the real part of `resonantDenominator α β ω` is nonzero and
hence `resonantDenominator α β ω ≠ 0`. -/
theorem resonantDenominator_ne_zero_of_sq_ne {α β ω : ℝ} (hω : ω ^ 2 ≠ β) :
    resonantDenominator α β ω ≠ 0 := by
  intro hZero
  have hRe : (resonantDenominator α β ω).re = 0 := by rw [hZero, Complex.zero_re]
  rw [resonantDenominator_re] at hRe
  apply hω
  linarith

/-- The reduced-order SISO frequency response
$G(j\omega) = \frac{c}{-\omega^2 + 2j\alpha\omega + \beta}$ approximating a resonant mode with
modal parameters `α`, `β` and complex numerator gain `c`. -/
@[expose]
noncomputable def sisoTransferFunction (α β : ℝ) (c : ℂ) (ω : ℝ) : ℂ :=
  c / resonantDenominator α β ω

@[simp]
theorem sisoTransferFunction_zero_gain (α β ω : ℝ) :
    sisoTransferFunction α β 0 ω = 0 := by
  simp [sisoTransferFunction]

@[simp]
theorem sisoTransferFunction_zero_freq (α β : ℝ) (c : ℂ) :
    sisoTransferFunction α β c 0 = c / (β : ℂ) := by
  simp [sisoTransferFunction, resonantDenominator]

/-- Multiplying the transfer function `sisoTransferFunction α β c ω` by a nonvanishing
`resonantDenominator α β ω` recovers the complex gain `c`. -/
theorem sisoTransferFunction_mul_resonantDenominator {α β : ℝ} (c : ℂ) {ω : ℝ}
    (h : resonantDenominator α β ω ≠ 0) :
    sisoTransferFunction α β c ω * resonantDenominator α β ω = c :=
  div_mul_cancel₀ c h

/-- Multiplying a nonvanishing `resonantDenominator α β ω` by `sisoTransferFunction α β c ω`
recovers the complex gain `c`. -/
theorem resonantDenominator_mul_sisoTransferFunction {α β : ℝ} (c : ℂ) {ω : ℝ}
    (h : resonantDenominator α β ω ≠ 0) :
    resonantDenominator α β ω * sisoTransferFunction α β c ω = c :=
  mul_div_cancel₀ c h

/-- The upper-half-plane complex-conjugate resonant pole
$p_+ = -\alpha + j\sqrt{\beta - \alpha^2} \in \mathbb{C}$. -/
@[expose]
noncomputable def resonantPolePlus (α β : ℝ) : ℂ :=
  -(α : ℂ) + Complex.I * (Real.sqrt (β - α ^ 2) : ℂ)

/-- The lower-half-plane complex-conjugate resonant pole
$p_- = -\alpha - j\sqrt{\beta - \alpha^2} \in \mathbb{C}$. -/
@[expose]
noncomputable def resonantPoleMinus (α β : ℝ) : ℂ :=
  -(α : ℂ) - Complex.I * (Real.sqrt (β - α ^ 2) : ℂ)

@[simp]
theorem resonantPolePlus_re (α β : ℝ) : (resonantPolePlus α β).re = -α := by
  simp [resonantPolePlus]

@[simp]
theorem resonantPolePlus_im (α β : ℝ) :
    (resonantPolePlus α β).im = Real.sqrt (β - α ^ 2) := by
  simp [resonantPolePlus]

@[simp]
theorem resonantPoleMinus_re (α β : ℝ) : (resonantPoleMinus α β).re = -α := by
  simp [resonantPoleMinus]

@[simp]
theorem resonantPoleMinus_im (α β : ℝ) :
    (resonantPoleMinus α β).im = -Real.sqrt (β - α ^ 2) := by
  simp [resonantPoleMinus]

/-- The resonant poles `resonantPolePlus α β` and `resonantPoleMinus α β` are complex conjugates. -/
@[simp]
theorem conj_resonantPolePlus (α β : ℝ) :
    (starRingEnd ℂ) (resonantPolePlus α β) = resonantPoleMinus α β := by
  apply Complex.ext <;> simp

/-- The complex conjugate of `resonantPoleMinus α β` is `resonantPolePlus α β`. -/
@[simp]
theorem conj_resonantPoleMinus (α β : ℝ) :
    (starRingEnd ℂ) (resonantPoleMinus α β) = resonantPolePlus α β := by
  apply Complex.ext <;> simp

/-- Under the underdamped condition $\alpha^2 \le \beta$, the squared modulus of
`resonantPolePlus α β` equals $\beta$. -/
theorem normSq_resonantPolePlus {α β : ℝ} (h : α ^ 2 ≤ β) :
    Complex.normSq (resonantPolePlus α β) = β := by
  rw [Complex.normSq_apply, resonantPolePlus_re, resonantPolePlus_im]
  have hsub : 0 ≤ β - α ^ 2 := sub_nonneg.mpr h
  calc
    -α * -α + Real.sqrt (β - α ^ 2) * Real.sqrt (β - α ^ 2)
      = α ^ 2 + (β - α ^ 2) := by
        rw [Real.mul_self_sqrt hsub]
        ring
    _ = β := by ring

/-- Under the underdamped condition $\alpha^2 \le \beta$, the squared modulus of
`resonantPoleMinus α β` equals $\beta$. -/
theorem normSq_resonantPoleMinus {α β : ℝ} (h : α ^ 2 ≤ β) :
    Complex.normSq (resonantPoleMinus α β) = β := by
  rw [← conj_resonantPolePlus, Complex.normSq_conj]
  exact normSq_resonantPolePlus h

/-- Under $\alpha^2 \le \beta$, `resonantPolePlus α β` is a root of the characteristic polynomial
$s^2 + 2\alpha s + \beta = 0$. -/
theorem resonantPolePlus_quadratic_eq_zero {α β : ℝ} (h : α ^ 2 ≤ β) :
    (resonantPolePlus α β) ^ 2 + 2 * (α : ℂ) * resonantPolePlus α β + (β : ℂ) = 0 := by
  have hsub : 0 ≤ β - α ^ 2 := sub_nonneg.mpr h
  have hsqrt : (Real.sqrt (β - α ^ 2) : ℂ) ^ 2 = (β : ℂ) - (α : ℂ) ^ 2 := by
    norm_cast
    rw [Real.sq_sqrt hsub]
  calc
    (resonantPolePlus α β) ^ 2 + 2 * (α : ℂ) * resonantPolePlus α β + (β : ℂ)
      = -((Real.sqrt (β - α ^ 2) : ℂ) ^ 2) + ((β : ℂ) - (α : ℂ) ^ 2) := by
        rw [resonantPolePlus]
        linear_combination (Real.sqrt (β - α ^ 2) : ℂ) ^ 2 * Complex.I_sq
    _ = 0 := by
        rw [hsqrt]
        ring

/-- Under $\alpha^2 \le \beta$, `resonantPoleMinus α β` is a root of the characteristic polynomial
$s^2 + 2\alpha s + \beta = 0$. -/
theorem resonantPoleMinus_quadratic_eq_zero {α β : ℝ} (h : α ^ 2 ≤ β) :
    (resonantPoleMinus α β) ^ 2 + 2 * (α : ℂ) * resonantPoleMinus α β + (β : ℂ) = 0 := by
  have hsub : 0 ≤ β - α ^ 2 := sub_nonneg.mpr h
  have hsqrt : (Real.sqrt (β - α ^ 2) : ℂ) ^ 2 = (β : ℂ) - (α : ℂ) ^ 2 := by
    norm_cast
    rw [Real.sq_sqrt hsub]
  calc
    (resonantPoleMinus α β) ^ 2 + 2 * (α : ℂ) * resonantPoleMinus α β + (β : ℂ)
      = -((Real.sqrt (β - α ^ 2) : ℂ) ^ 2) + ((β : ℂ) - (α : ℂ) ^ 2) := by
        rw [resonantPoleMinus]
        linear_combination (Real.sqrt (β - α ^ 2) : ℂ) ^ 2 * Complex.I_sq
    _ = 0 := by
        rw [hsqrt]
        ring

/-- Under $\alpha^2 \le \beta$, the resonant denominator at angular frequency $\omega$ factors into
complex-conjugate linear pole terms $(j\omega - p_+)(j\omega - p_-)$. -/
theorem resonantDenominator_eq_mul_poles {α β : ℝ} (h : α ^ 2 ≤ β) (ω : ℝ) :
    resonantDenominator α β ω =
      (Complex.I * (ω : ℂ) - resonantPolePlus α β) *
        (Complex.I * (ω : ℂ) - resonantPoleMinus α β) := by
  have hsub : 0 ≤ β - α ^ 2 := sub_nonneg.mpr h
  have hsqrt : (Real.sqrt (β - α ^ 2) : ℂ) ^ 2 = (β : ℂ) - (α : ℂ) ^ 2 := by
    norm_cast
    rw [Real.sq_sqrt hsub]
  rw [resonantDenominator, resonantPolePlus, resonantPoleMinus]
  calc
    -((ω : ℂ) ^ 2) + 2 * Complex.I * (α : ℂ) * (ω : ℂ) + (β : ℂ)
      = (Complex.I * (ω : ℂ) - (-(α : ℂ) + Complex.I * (Real.sqrt (β - α ^ 2) : ℂ))) *
          (Complex.I * (ω : ℂ) - (-(α : ℂ) - Complex.I * (Real.sqrt (β - α ^ 2) : ℂ))) -
        ((Real.sqrt (β - α ^ 2) : ℂ) ^ 2 - ((β : ℂ) - (α : ℂ) ^ 2)) := by
        linear_combination
          -((ω : ℂ) ^ 2 - (Real.sqrt (β - α ^ 2) : ℂ) ^ 2) * Complex.I_sq
    _ = (Complex.I * (ω : ℂ) - (-(α : ℂ) + Complex.I * (Real.sqrt (β - α ^ 2) : ℂ))) *
          (Complex.I * (ω : ℂ) - (-(α : ℂ) - Complex.I * (Real.sqrt (β - α ^ 2) : ℂ))) := by
        rw [hsqrt]
        ring

/-! ### Equation (3): Resonant Frequency and Damping Factor -/

/-- The resonant frequency $f_r = \frac{1}{2\pi}\sqrt{\beta - \alpha^2}$ (in Hz) of a mode with
parameters `α` and `β`. -/
@[expose]
noncomputable def resonantFrequency (α β : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * Real.sqrt (β - α ^ 2)

/-- The dimensionless damping factor $\zeta = \frac{\alpha}{\sqrt{\beta}}$ of a mode with
parameters `α` and `β`. -/
@[expose]
noncomputable def dampingFactor (α β : ℝ) : ℝ :=
  α / Real.sqrt β

/-- The resonant frequency `resonantFrequency α β` is always nonnegative. -/
theorem resonantFrequency_nonneg (α β : ℝ) : 0 ≤ resonantFrequency α β := by
  rw [resonantFrequency]
  positivity

/-- The resonant frequency `resonantFrequency α β` is strictly positive if and only if
$\alpha^2 < \beta$. -/
theorem resonantFrequency_pos_iff (α β : ℝ) :
    0 < resonantFrequency α β ↔ α ^ 2 < β := by
  rw [resonantFrequency]
  have hpi : 0 < 1 / (2 * Real.pi) := by positivity
  rw [mul_pos_iff_of_pos_left hpi, Real.sqrt_pos, sub_pos]

/-- Under $\alpha^2 \le \beta$, $(2\pi f_r)^2 = \beta - \alpha^2$. -/
theorem two_pi_mul_resonantFrequency_sq {α β : ℝ} (h : α ^ 2 ≤ β) :
    (2 * Real.pi * resonantFrequency α β) ^ 2 = β - α ^ 2 := by
  rw [resonantFrequency]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hmul : 2 * Real.pi * (1 / (2 * Real.pi) * Real.sqrt (β - α ^ 2)) =
      Real.sqrt (β - α ^ 2) := by
    field_simp [hpi]
  rw [hmul, Real.sq_sqrt (sub_nonneg.mpr h)]

/-- Under $\alpha^2 \le \beta$, $(2\pi f_r)^2 + \alpha^2 = \beta$. -/
theorem two_pi_mul_resonantFrequency_sq_add_sq {α β : ℝ} (h : α ^ 2 ≤ β) :
    (2 * Real.pi * resonantFrequency α β) ^ 2 + α ^ 2 = β := by
  rw [two_pi_mul_resonantFrequency_sq h, sub_add_cancel]

/-- For $\beta > 0$, the squared damping factor satisfies $\zeta^2 = \alpha^2 / \beta$. -/
theorem dampingFactor_sq {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    dampingFactor α β ^ 2 = α ^ 2 / β := by
  rw [dampingFactor, div_pow, Real.sq_sqrt (le_of_lt hβ)]

/-- For $\beta > 0$, $|\zeta| \le 1$ if and only if $\alpha^2 \le \beta$. -/
theorem abs_dampingFactor_le_one_iff {α β : ℝ} (hβ : 0 < β) :
    |dampingFactor α β| ≤ 1 ↔ α ^ 2 ≤ β := by
  have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  rw [dampingFactor, abs_div, div_le_one (abs_pos.mpr (ne_of_gt hsqrt)),
    ← sq_le_sq, Real.sq_sqrt (le_of_lt hβ)]

/-- For $\beta > 0$, $|\zeta| < 1$ if and only if $\alpha^2 < \beta$. -/
theorem abs_dampingFactor_lt_one_iff {α β : ℝ} (hβ : 0 < β) :
    |dampingFactor α β| < 1 ↔ α ^ 2 < β := by
  have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  rw [dampingFactor, abs_div, div_lt_one (abs_pos.mpr (ne_of_gt hsqrt)),
    ← sq_lt_sq, Real.sq_sqrt (le_of_lt hβ)]

/-- For $\beta > 0$, the resonant frequency is expressed in terms of the undamped natural angular
frequency $\sqrt{\beta}$ and damping factor $\zeta$ as
$f_r = \frac{\sqrt{\beta}}{2\pi}\sqrt{1 - \zeta^2}$. -/
theorem resonantFrequency_eq_of_dampingFactor {α β : ℝ} (hβ : 0 < β) :
    resonantFrequency α β =
      (Real.sqrt β / (2 * Real.pi)) * Real.sqrt (1 - dampingFactor α β ^ 2) := by
  rw [resonantFrequency, dampingFactor_sq hβ]
  have hEq : β - α ^ 2 = β * (1 - α ^ 2 / β) := by
    field_simp [ne_of_gt hβ]
  rw [hEq, Real.sqrt_mul (le_of_lt hβ)]
  ring

/-- Inverse modal mapping recovering $\beta = \frac{(2\pi f_r)^2}{1 - \zeta^2}$ from the resonant
frequency `fr` and damping factor `ζ`. -/
@[expose]
noncomputable def betaOfModal (fr ζ : ℝ) : ℝ :=
  (2 * Real.pi * fr) ^ 2 / (1 - ζ ^ 2)

/-- Inverse modal mapping recovering $\alpha = \zeta \sqrt{\beta}$ from the resonant frequency `fr`
and damping factor `ζ`. -/
@[expose]
noncomputable def alphaOfModal (fr ζ : ℝ) : ℝ :=
  ζ * Real.sqrt (betaOfModal fr ζ)

/-- Round-trip recovery of $\beta$ from `(resonantFrequency α β, dampingFactor α β)` in the
underdamped regime $0 < \beta$ and $\alpha^2 < \beta$. -/
theorem betaOfModal_resonantFrequency_dampingFactor {α β : ℝ} (hβ : 0 < β) (h : α ^ 2 < β) :
    betaOfModal (resonantFrequency α β) (dampingFactor α β) = β := by
  rw [betaOfModal, two_pi_mul_resonantFrequency_sq (le_of_lt h), dampingFactor_sq hβ]
  have hsub : β - α ^ 2 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h)
  have hβne : β ≠ 0 := ne_of_gt hβ
  field_simp [hβne, hsub]

/-- Round-trip recovery of $\alpha$ from `(resonantFrequency α β, dampingFactor α β)` in the
underdamped regime $0 < \beta$ and $\alpha^2 < \beta$. -/
theorem alphaOfModal_resonantFrequency_dampingFactor {α β : ℝ} (hβ : 0 < β) (h : α ^ 2 < β) :
    alphaOfModal (resonantFrequency α β) (dampingFactor α β) = α := by
  rw [alphaOfModal, betaOfModal_resonantFrequency_dampingFactor hβ h, dampingFactor]
  have hsqrt : Real.sqrt β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hβ)
  exact div_mul_cancel₀ α hsqrt

/-- Round-trip recovery of the resonant frequency $f_r \ge 0$ from
`(alphaOfModal fr ζ, betaOfModal fr ζ)` when $\zeta^2 < 1$. -/
theorem resonantFrequency_alphaOfModal_betaOfModal {fr ζ : ℝ} (hfr : 0 ≤ fr) (hζ : ζ ^ 2 < 1) :
    resonantFrequency (alphaOfModal fr ζ) (betaOfModal fr ζ) = fr := by
  have h1ζ : 0 < 1 - ζ ^ 2 := sub_pos.mpr hζ
  have hbeta_nonneg : 0 ≤ betaOfModal fr ζ := by
    rw [betaOfModal]
    positivity
  have hdiff : betaOfModal fr ζ - (alphaOfModal fr ζ) ^ 2 = (2 * Real.pi * fr) ^ 2 := by
    rw [alphaOfModal, mul_pow, Real.sq_sqrt hbeta_nonneg, betaOfModal]
    have hne : 1 - ζ ^ 2 ≠ 0 := ne_of_gt h1ζ
    field_simp [hne]
  rw [resonantFrequency, hdiff]
  have h2pifr : 0 ≤ 2 * Real.pi * fr := by positivity
  rw [Real.sqrt_sq h2pifr]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

/-- Round-trip recovery of the damping factor $\zeta$ from
`(alphaOfModal fr ζ, betaOfModal fr ζ)` when $f_r > 0$ and $\zeta^2 < 1$. -/
theorem dampingFactor_alphaOfModal_betaOfModal {fr ζ : ℝ} (hfr : 0 < fr) (hζ : ζ ^ 2 < 1) :
    dampingFactor (alphaOfModal fr ζ) (betaOfModal fr ζ) = ζ := by
  have h1ζ : 0 < 1 - ζ ^ 2 := sub_pos.mpr hζ
  have hbeta_pos : 0 < betaOfModal fr ζ := by
    rw [betaOfModal]
    positivity
  have hsqrt : Real.sqrt (betaOfModal fr ζ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hbeta_pos)
  rw [dampingFactor, alphaOfModal]
  exact mul_div_cancel_right₀ ζ hsqrt

/-! ### Equations (4) and (5): Real Linear Regression Model -/

/-- The parameter vector $x = [\alpha, \beta, c_r, c_i]^T \in \mathbb{R}^4$ containing the resonant
mode parameters $\alpha, \beta$ and the real and imaginary parts $c_r, c_i$ of the numerator
gain. -/
@[expose]
def sisoParamVec (α β cr ci : ℝ) : Fin 4 → ℝ :=
  ![α, β, cr, ci]

@[simp]
theorem sisoParamVec_zero (α β cr ci : ℝ) : sisoParamVec α β cr ci 0 = α :=
  rfl

@[simp]
theorem sisoParamVec_one (α β cr ci : ℝ) : sisoParamVec α β cr ci 1 = β :=
  rfl

@[simp]
theorem sisoParamVec_two (α β cr ci : ℝ) : sisoParamVec α β cr ci 2 = cr :=
  rfl

@[simp]
theorem sisoParamVec_three (α β cr ci : ℝ) : sisoParamVec α β cr ci 3 = ci :=
  rfl

/-- The frequency-weighted output measurement vector
$z(\omega) = [\omega^2 Y_r, \omega^2 Y_i]^T \in \mathbb{R}^2$ at angular frequency `ω`. -/
@[expose]
def sisoMeasurementVec (ω Yr Yi : ℝ) : Fin 2 → ℝ :=
  ![ω ^ 2 * Yr, ω ^ 2 * Yi]

@[simp]
theorem sisoMeasurementVec_zero (ω Yr Yi : ℝ) :
    sisoMeasurementVec ω Yr Yi 0 = ω ^ 2 * Yr :=
  rfl

@[simp]
theorem sisoMeasurementVec_one (ω Yr Yi : ℝ) :
    sisoMeasurementVec ω Yr Yi 1 = ω ^ 2 * Yi :=
  rfl

/-- The $2 \times 4$ regressor matrix
$$H(\omega) = \begin{bmatrix} -2\omega Y_i & Y_r & -U_r & U_i \\
2\omega Y_r & Y_i & -U_i & -U_r \end{bmatrix} \in \mathbb{R}^{2 \times 4}$$
built from the real and imaginary parts $(Y_r, Y_i)$ and $(U_r, U_i)$ of the output and input
DFTs at angular frequency `ω`. -/
@[expose]
def sisoRegressorMatrix (ω Yr Yi Ur Ui : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![-2 * ω * Yi, Yr, -Ur, Ui], ![2 * ω * Yr, Yi, -Ui, -Ur]]

@[simp]
theorem sisoRegressorMatrix_zero_zero (ω Yr Yi Ur Ui : ℝ) :
    sisoRegressorMatrix ω Yr Yi Ur Ui 0 0 = -2 * ω * Yi :=
  rfl

@[simp]
theorem sisoRegressorMatrix_zero_one (ω Yr Yi Ur Ui : ℝ) :
    sisoRegressorMatrix ω Yr Yi Ur Ui 0 1 = Yr :=
  rfl

@[simp]
theorem sisoRegressorMatrix_zero_two (ω Yr Yi Ur Ui : ℝ) :
    sisoRegressorMatrix ω Yr Yi Ur Ui 0 2 = -Ur :=
  rfl

@[simp]
theorem sisoRegressorMatrix_zero_three (ω Yr Yi Ur Ui : ℝ) :
    sisoRegressorMatrix ω Yr Yi Ur Ui 0 3 = Ui :=
  rfl

@[simp]
theorem sisoRegressorMatrix_one_zero (ω Yr Yi Ur Ui : ℝ) :
    sisoRegressorMatrix ω Yr Yi Ur Ui 1 0 = 2 * ω * Yr :=
  rfl

@[simp]
theorem sisoRegressorMatrix_one_one (ω Yr Yi Ur Ui : ℝ) :
    sisoRegressorMatrix ω Yr Yi Ur Ui 1 1 = Yi :=
  rfl

@[simp]
theorem sisoRegressorMatrix_one_two (ω Yr Yi Ur Ui : ℝ) :
    sisoRegressorMatrix ω Yr Yi Ur Ui 1 2 = -Ui :=
  rfl

@[simp]
theorem sisoRegressorMatrix_one_three (ω Yr Yi Ur Ui : ℝ) :
    sisoRegressorMatrix ω Yr Yi Ur Ui 1 3 = -Ur :=
  rfl

@[simp]
theorem sisoRegressorMatrix_mulVec_zero (ω Yr Yi Ur Ui : ℝ) (x : Fin 4 → ℝ) :
    (sisoRegressorMatrix ω Yr Yi Ur Ui).mulVec x 0 =
      -2 * ω * Yi * x 0 + Yr * x 1 + -Ur * x 2 + Ui * x 3 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sisoRegressorMatrix_zero_zero,
    sisoRegressorMatrix_zero_one, sisoRegressorMatrix_zero_two, sisoRegressorMatrix_zero_three]

@[simp]
theorem sisoRegressorMatrix_mulVec_one (ω Yr Yi Ur Ui : ℝ) (x : Fin 4 → ℝ) :
    (sisoRegressorMatrix ω Yr Yi Ur Ui).mulVec x 1 =
      2 * ω * Yr * x 0 + Yi * x 1 + -Ui * x 2 + -Ur * x 3 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, sisoRegressorMatrix_one_zero,
    sisoRegressorMatrix_one_one, sisoRegressorMatrix_one_two, sisoRegressorMatrix_one_three]

/-- Equivalence between the complex frequency-domain model equation
$(-\omega^2 + 2j\alpha\omega + \beta)(Y_r + j Y_i) = (c_r + j c_i)(U_r + j U_i)$ and the real
linear regression equation $z(\omega) = H(\omega)x$. -/
theorem siso_complex_eq_iff_measurementVec_eq_mulVec (ω α β cr ci Yr Yi Ur Ui : ℝ) :
    (-(ω : ℂ) ^ 2 + 2 * Complex.I * (α : ℂ) * (ω : ℂ) + (β : ℂ)) *
        ((Yr : ℂ) + Complex.I * (Yi : ℂ)) =
      ((cr : ℂ) + Complex.I * (ci : ℂ)) * ((Ur : ℂ) + Complex.I * (Ui : ℂ)) ↔
      sisoMeasurementVec ω Yr Yi =
        (sisoRegressorMatrix ω Yr Yi Ur Ui).mulVec (sisoParamVec α β cr ci) := by
  rw [Complex.ext_iff, funext_iff, Fin.forall_fin_two]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, sq, sisoMeasurementVec_zero, sisoMeasurementVec_one,
    sisoRegressorMatrix_mulVec_zero, sisoRegressorMatrix_mulVec_one, sisoParamVec_zero,
    sisoParamVec_one, sisoParamVec_two, sisoParamVec_three]
  constructor
  · rintro ⟨hRe, hIm⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩

/-- When the resonant denominator $-\omega^2 + 2j\alpha\omega + \beta$ is nonzero, the SISO
transfer-function input-output relation $Y(j\omega) = G(j\omega) U(j\omega)$ is equivalent to the
real linear regression equation $z(\omega) = H(\omega)x$. -/
theorem siso_transferFunction_eq_iff_measurementVec_eq_mulVec
    (ω α β cr ci Yr Yi Ur Ui : ℝ) (hDenom : resonantDenominator α β ω ≠ 0) :
    ((Yr : ℂ) + Complex.I * (Yi : ℂ)) =
      sisoTransferFunction α β ((cr : ℂ) + Complex.I * (ci : ℂ)) ω *
        ((Ur : ℂ) + Complex.I * (Ui : ℂ)) ↔
      sisoMeasurementVec ω Yr Yi =
        (sisoRegressorMatrix ω Yr Yi Ur Ui).mulVec (sisoParamVec α β cr ci) := by
  rw [sisoTransferFunction, div_mul_eq_mul_div, eq_div_iff hDenom, mul_comm,
    resonantDenominator]
  exact siso_complex_eq_iff_measurementVec_eq_mulVec ω α β cr ci Yr Yi Ur Ui

/-! ### Gram Matrix $H(\omega) H(\omega)^T$ and Full Row-Rank Properties -/

/-- The $2 \times 2$ row Gram matrix $G(\omega) = H(\omega) H(\omega)^T \in \mathbb{R}^{2 \times 2}$
associated with the regressor matrix `sisoRegressorMatrix ω Yr Yi Ur Ui`. -/
@[expose]
def sisoGramMatrix (ω Yr Yi Ur Ui : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  sisoRegressorMatrix ω Yr Yi Ur Ui * (sisoRegressorMatrix ω Yr Yi Ur Ui).transpose

@[simp]
theorem sisoGramMatrix_zero_zero (ω Yr Yi Ur Ui : ℝ) :
    sisoGramMatrix ω Yr Yi Ur Ui 0 0 =
      4 * ω ^ 2 * Yi ^ 2 + Yr ^ 2 + Ur ^ 2 + Ui ^ 2 := by
  simp only [sisoGramMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
    sisoRegressorMatrix_zero_zero, sisoRegressorMatrix_zero_one, sisoRegressorMatrix_zero_two,
    sisoRegressorMatrix_zero_three]
  ring

@[simp]
theorem sisoGramMatrix_zero_one (ω Yr Yi Ur Ui : ℝ) :
    sisoGramMatrix ω Yr Yi Ur Ui 0 1 = (1 - 4 * ω ^ 2) * Yr * Yi := by
  simp only [sisoGramMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
    sisoRegressorMatrix_zero_zero, sisoRegressorMatrix_zero_one, sisoRegressorMatrix_zero_two,
    sisoRegressorMatrix_zero_three, sisoRegressorMatrix_one_zero, sisoRegressorMatrix_one_one,
    sisoRegressorMatrix_one_two, sisoRegressorMatrix_one_three]
  ring

@[simp]
theorem sisoGramMatrix_one_zero (ω Yr Yi Ur Ui : ℝ) :
    sisoGramMatrix ω Yr Yi Ur Ui 1 0 = (1 - 4 * ω ^ 2) * Yr * Yi := by
  simp only [sisoGramMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
    sisoRegressorMatrix_zero_zero, sisoRegressorMatrix_zero_one, sisoRegressorMatrix_zero_two,
    sisoRegressorMatrix_zero_three, sisoRegressorMatrix_one_zero, sisoRegressorMatrix_one_one,
    sisoRegressorMatrix_one_two, sisoRegressorMatrix_one_three]
  ring

@[simp]
theorem sisoGramMatrix_one_one (ω Yr Yi Ur Ui : ℝ) :
    sisoGramMatrix ω Yr Yi Ur Ui 1 1 =
      4 * ω ^ 2 * Yr ^ 2 + Yi ^ 2 + Ur ^ 2 + Ui ^ 2 := by
  simp only [sisoGramMatrix, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply,
    sisoRegressorMatrix_one_zero, sisoRegressorMatrix_one_one, sisoRegressorMatrix_one_two,
    sisoRegressorMatrix_one_three]
  ring

/-- The Gram matrix `sisoGramMatrix ω Yr Yi Ur Ui` is symmetric. -/
@[simp]
theorem sisoGramMatrix_transpose (ω Yr Yi Ur Ui : ℝ) :
    (sisoGramMatrix ω Yr Yi Ur Ui).transpose = sisoGramMatrix ω Yr Yi Ur Ui := by
  rw [sisoGramMatrix, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The real Gram matrix `sisoGramMatrix ω Yr Yi Ur Ui` is Hermitian. -/
theorem sisoGramMatrix_isHermitian (ω Yr Yi Ur Ui : ℝ) :
    (sisoGramMatrix ω Yr Yi Ur Ui).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact sisoGramMatrix_transpose ω Yr Yi Ur Ui

/-- Closed-form expression for the determinant of the $2 \times 2$ Gram matrix
$H(\omega) H(\omega)^T$. -/
theorem sisoGramMatrix_det (ω Yr Yi Ur Ui : ℝ) :
    (sisoGramMatrix ω Yr Yi Ur Ui).det =
      (Ur ^ 2 + Ui ^ 2 + Yr ^ 2 + 4 * ω ^ 2 * Yi ^ 2) *
        (Ur ^ 2 + Ui ^ 2 + Yi ^ 2 + 4 * ω ^ 2 * Yr ^ 2) -
      (1 - 4 * ω ^ 2) ^ 2 * Yr ^ 2 * Yi ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [sisoGramMatrix_zero_zero, sisoGramMatrix_zero_one, sisoGramMatrix_one_zero,
    sisoGramMatrix_one_one]
  ring

/-- Sum-of-squares expansion of the Gram determinant $\det(H(\omega) H(\omega)^T)$. -/
theorem sisoGramMatrix_det_eq_sum_sq (ω Yr Yi Ur Ui : ℝ) :
    (sisoGramMatrix ω Yr Yi Ur Ui).det =
      (Ur ^ 2 + Ui ^ 2) ^ 2 +
        (Ur ^ 2 + Ui ^ 2) * (1 + 4 * ω ^ 2) * (Yr ^ 2 + Yi ^ 2) +
        4 * ω ^ 2 * (Yr ^ 2 + Yi ^ 2) ^ 2 := by
  rw [sisoGramMatrix_det]
  ring

/-- The determinant of $H(\omega) H(\omega)^T$ is bounded below by
$(U_r^2 + U_i^2)^2 + 4\omega^2 (Y_r^2 + Y_i^2)^2$. -/
theorem sisoGramMatrix_det_ge (ω Yr Yi Ur Ui : ℝ) :
    (Ur ^ 2 + Ui ^ 2) ^ 2 + 4 * ω ^ 2 * (Yr ^ 2 + Yi ^ 2) ^ 2 ≤
      (sisoGramMatrix ω Yr Yi Ur Ui).det := by
  rw [sisoGramMatrix_det_eq_sum_sq]
  have hMid : 0 ≤ (Ur ^ 2 + Ui ^ 2) * (1 + 4 * ω ^ 2) * (Yr ^ 2 + Yi ^ 2) := by positivity
  linarith

/-- Whenever the input DFT $(U_r, U_i)$ is nonzero or the output DFT $(Y_r, Y_i)$ is nonzero at a
nonzero frequency $\omega \neq 0$, the Gram matrix $H(\omega) H(\omega)^T$ has strictly positive
determinant (and hence $H(\omega)$ has full row rank $2$). -/
theorem sisoGramMatrix_det_pos {ω Yr Yi Ur Ui : ℝ}
    (h : (Ur ≠ 0 ∨ Ui ≠ 0) ∨ (ω ≠ 0 ∧ (Yr ≠ 0 ∨ Yi ≠ 0))) :
    0 < (sisoGramMatrix ω Yr Yi Ur Ui).det := by
  have hGe := sisoGramMatrix_det_ge ω Yr Yi Ur Ui
  rcases h with (hUr | hUi) | ⟨hω, hYr | hYi⟩
  · have hU : 0 < Ur ^ 2 + Ui ^ 2 := by
      have : 0 < Ur ^ 2 := sq_pos_of_ne_zero hUr
      positivity
    have hU2 : 0 < (Ur ^ 2 + Ui ^ 2) ^ 2 := sq_pos_of_pos hU
    have hY2 : 0 ≤ 4 * ω ^ 2 * (Yr ^ 2 + Yi ^ 2) ^ 2 := by positivity
    linarith
  · have hU : 0 < Ur ^ 2 + Ui ^ 2 := by
      have : 0 < Ui ^ 2 := sq_pos_of_ne_zero hUi
      positivity
    have hU2 : 0 < (Ur ^ 2 + Ui ^ 2) ^ 2 := sq_pos_of_pos hU
    have hY2 : 0 ≤ 4 * ω ^ 2 * (Yr ^ 2 + Yi ^ 2) ^ 2 := by positivity
    linarith
  · have hY : 0 < Yr ^ 2 + Yi ^ 2 := by
      have : 0 < Yr ^ 2 := sq_pos_of_ne_zero hYr
      positivity
    have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    have hTerm : 0 < 4 * ω ^ 2 * (Yr ^ 2 + Yi ^ 2) ^ 2 := by positivity
    have hU2 : 0 ≤ (Ur ^ 2 + Ui ^ 2) ^ 2 := by positivity
    linarith
  · have hY : 0 < Yr ^ 2 + Yi ^ 2 := by
      have : 0 < Yi ^ 2 := sq_pos_of_ne_zero hYi
      positivity
    have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
    have hTerm : 0 < 4 * ω ^ 2 * (Yr ^ 2 + Yi ^ 2) ^ 2 := by positivity
    have hU2 : 0 ≤ (Ur ^ 2 + Ui ^ 2) ^ 2 := by positivity
    linarith

/-- The $2 \times 2$ row Gram matrix $H(\omega) H(\omega)^T$ is always positive semidefinite
(`Matrix.PosSemidef`). -/
theorem sisoGramMatrix_posSemidef (ω Yr Yi Ur Ui : ℝ) :
    (sisoGramMatrix ω Yr Yi Ur Ui).PosSemidef := by
  rw [sisoGramMatrix, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Whenever the input DFT $(U_r, U_i)$ is nonzero or the output DFT $(Y_r, Y_i)$ is nonzero at a
nonzero frequency $\omega \neq 0$, the Gram matrix $H(\omega) H(\omega)^T$ is strictly positive
definite (`Matrix.PosDef`). -/
theorem sisoGramMatrix_posDef {ω Yr Yi Ur Ui : ℝ}
    (h : (Ur ≠ 0 ∨ Ui ≠ 0) ∨ (ω ≠ 0 ∧ (Yr ≠ 0 ∨ Yi ≠ 0))) :
    (sisoGramMatrix ω Yr Yi Ur Ui).PosDef :=
  (sisoGramMatrix_posSemidef ω Yr Yi Ur Ui).posDef_iff_det_ne_zero.mpr
    (ne_of_gt (sisoGramMatrix_det_pos h))

/-- Characterization of strict positive definiteness of `sisoGramMatrix ω Yr Yi Ur Ui`:
$H(\omega) H(\omega)^T$ is positive definite if and only if $(U_r, U_i) \neq (0, 0)$ or
$\omega \neq 0$ and $(Y_r, Y_i) \neq (0, 0)$. -/
theorem sisoGramMatrix_posDef_iff {ω Yr Yi Ur Ui : ℝ} :
    (sisoGramMatrix ω Yr Yi Ur Ui).PosDef ↔
      (Ur ≠ 0 ∨ Ui ≠ 0) ∨ (ω ≠ 0 ∧ (Yr ≠ 0 ∨ Yi ≠ 0)) := by
  constructor
  · intro hPos
    by_contra hNot
    have hDetPos : 0 < (sisoGramMatrix ω Yr Yi Ur Ui).det := hPos.det_pos
    simp only [not_or, not_and, not_ne_iff] at hNot
    rcases hNot with ⟨⟨rfl, rfl⟩, hωY⟩
    have hDetZero : (sisoGramMatrix ω Yr Yi 0 0).det = 0 := by
      rw [sisoGramMatrix_det_eq_sum_sq]
      by_cases hω : ω = 0
      · subst hω
        ring
      · rcases hωY hω with ⟨rfl, rfl⟩
        ring
    linarith
  · exact sisoGramMatrix_posDef

/-! ### Two-Frequency Stacked Regressor and Parameter Identifiability -/

/-- The $4 \times 4$ stacked regressor matrix formed by vertically stacking the $2 \times 4$
regressor blocks $H(\omega_1)$ and $H(\omega_2)$ at two frequency samples $\omega_1, \omega_2$. -/
@[expose]
def sisoStackedRegressor (ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![-2 * ω₁ * Yi₁, Yr₁, -Ur₁, Ui₁],
      ![2 * ω₁ * Yr₁, Yi₁, -Ui₁, -Ur₁],
      ![-2 * ω₂ * Yi₂, Yr₂, -Ur₂, Ui₂],
      ![2 * ω₂ * Yr₂, Yi₂, -Ui₂, -Ur₂]]

/-- The stacked measurement vector
$[z(\omega_1)^T, z(\omega_2)^T]^T =
[\omega_1^2 Y_{r,1}, \omega_1^2 Y_{i,1}, \omega_2^2 Y_{r,2}, \omega_2^2 Y_{i,2}]^T \in \mathbb{R}^4$
at two frequency samples $\omega_1, \omega_2$. -/
@[expose]
def sisoStackedMeasurement (ω₁ Yr₁ Yi₁ ω₂ Yr₂ Yi₂ : ℝ) : Fin 4 → ℝ :=
  ![ω₁ ^ 2 * Yr₁, ω₁ ^ 2 * Yi₁, ω₂ ^ 2 * Yr₂, ω₂ ^ 2 * Yi₂]

@[simp]
theorem sisoStackedMeasurement_zero (ω₁ Yr₁ Yi₁ ω₂ Yr₂ Yi₂ : ℝ) :
    sisoStackedMeasurement ω₁ Yr₁ Yi₁ ω₂ Yr₂ Yi₂ 0 = ω₁ ^ 2 * Yr₁ :=
  rfl

@[simp]
theorem sisoStackedMeasurement_one (ω₁ Yr₁ Yi₁ ω₂ Yr₂ Yi₂ : ℝ) :
    sisoStackedMeasurement ω₁ Yr₁ Yi₁ ω₂ Yr₂ Yi₂ 1 = ω₁ ^ 2 * Yi₁ :=
  rfl

@[simp]
theorem sisoStackedMeasurement_two (ω₁ Yr₁ Yi₁ ω₂ Yr₂ Yi₂ : ℝ) :
    sisoStackedMeasurement ω₁ Yr₁ Yi₁ ω₂ Yr₂ Yi₂ 2 = ω₂ ^ 2 * Yr₂ :=
  rfl

@[simp]
theorem sisoStackedMeasurement_three (ω₁ Yr₁ Yi₁ ω₂ Yr₂ Yi₂ : ℝ) :
    sisoStackedMeasurement ω₁ Yr₁ Yi₁ ω₂ Yr₂ Yi₂ 3 = ω₂ ^ 2 * Yi₂ :=
  rfl

@[simp]
theorem sisoStackedRegressor_mulVec_zero
    (ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂ : ℝ) (x : Fin 4 → ℝ) :
    (sisoStackedRegressor ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂).mulVec x 0 =
      (sisoRegressorMatrix ω₁ Yr₁ Yi₁ Ur₁ Ui₁).mulVec x 0 :=
  rfl

@[simp]
theorem sisoStackedRegressor_mulVec_one
    (ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂ : ℝ) (x : Fin 4 → ℝ) :
    (sisoStackedRegressor ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂).mulVec x 1 =
      (sisoRegressorMatrix ω₁ Yr₁ Yi₁ Ur₁ Ui₁).mulVec x 1 :=
  rfl

@[simp]
theorem sisoStackedRegressor_mulVec_two
    (ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂ : ℝ) (x : Fin 4 → ℝ) :
    (sisoStackedRegressor ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂).mulVec x 2 =
      (sisoRegressorMatrix ω₂ Yr₂ Yi₂ Ur₂ Ui₂).mulVec x 0 :=
  rfl

@[simp]
theorem sisoStackedRegressor_mulVec_three
    (ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂ : ℝ) (x : Fin 4 → ℝ) :
    (sisoStackedRegressor ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂).mulVec x 3 =
      (sisoRegressorMatrix ω₂ Yr₂ Yi₂ Ur₂ Ui₂).mulVec x 1 :=
  rfl

private theorem forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

/-- A parameter vector $x \in \mathbb{R}^4$ satisfies the stacked two-frequency equation
$\bar{z} = \bar{H} x$ if and only if it simultaneously satisfies the single-frequency equations
$z(\omega_1) = H(\omega_1) x$ and $z(\omega_2) = H(\omega_2) x$. -/
theorem sisoStackedMeasurement_eq_mulVec_iff
    (ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂ : ℝ) (x : Fin 4 → ℝ) :
    sisoStackedMeasurement ω₁ Yr₁ Yi₁ ω₂ Yr₂ Yi₂ =
      (sisoStackedRegressor ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂).mulVec x ↔
      sisoMeasurementVec ω₁ Yr₁ Yi₁ = (sisoRegressorMatrix ω₁ Yr₁ Yi₁ Ur₁ Ui₁).mulVec x ∧
        sisoMeasurementVec ω₂ Yr₂ Yi₂ = (sisoRegressorMatrix ω₂ Yr₂ Yi₂ Ur₂ Ui₂).mulVec x := by
  simp only [funext_iff, forall_fin_four, Fin.forall_fin_two, sisoStackedMeasurement_zero,
    sisoStackedMeasurement_one, sisoStackedMeasurement_two, sisoStackedMeasurement_three,
    sisoStackedRegressor_mulVec_zero, sisoStackedRegressor_mulVec_one,
    sisoStackedRegressor_mulVec_two, sisoStackedRegressor_mulVec_three,
    sisoMeasurementVec_zero, sisoMeasurementVec_one]
  tauto

/-- When the $4 \times 4$ stacked regressor matrix has invertible determinant, left-multiplication
by `sisoStackedRegressor` is injective on $\mathbb{R}^4$. -/
theorem sisoStackedRegressor_mulVec_injective
    {ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂ : ℝ}
    (hDet : IsUnit (sisoStackedRegressor ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂).det) :
    Function.Injective (sisoStackedRegressor ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂).mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hDet)

/-- Two-frequency parameter identifiability: if the $4 \times 4$ stacked regressor matrix at
$(\omega_1, \omega_2)$ is nonsingular, the parameter vector $x \in \mathbb{R}^4$ satisfying the
two-frequency regression equation is unique. -/
theorem eq_of_sisoStackedMeasurement_eq_mulVec
    {ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂ : ℝ}
    (hDet : IsUnit (sisoStackedRegressor ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂).det)
    {x₁ x₂ : Fin 4 → ℝ}
    (hx₁ : sisoStackedMeasurement ω₁ Yr₁ Yi₁ ω₂ Yr₂ Yi₂ =
      (sisoStackedRegressor ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂).mulVec x₁)
    (hx₂ : sisoStackedMeasurement ω₁ Yr₁ Yi₁ ω₂ Yr₂ Yi₂ =
      (sisoStackedRegressor ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂).mulVec x₂) :
    x₁ = x₂ :=
  sisoStackedRegressor_mulVec_injective hDet (hx₁.symm.trans hx₂)

/-- Concrete non-degenerate two-frequency witness: for unit input $U = 1$ at frequencies
$\omega_1 = 1$ (with output $Y(\omega_1) = 1$) and $\omega_2 = 2$ (with output $Y(\omega_2) = j$),
the $4 \times 4$ stacked regressor matrix has determinant $-6 \neq 0$. -/
theorem sisoStackedRegressor_det_example :
    (sisoStackedRegressor 1 1 0 1 0 2 0 1 1 0).det = -6 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, sisoStackedRegressor, Matrix.submatrix_apply,
    Matrix.of_apply, Fin.succAbove]
  norm_num

/-- The concrete two-frequency witness `sisoStackedRegressor 1 1 0 1 0 2 0 1 1 0` has an
invertible determinant. -/
theorem isUnit_sisoStackedRegressor_det_example :
    IsUnit (sisoStackedRegressor 1 1 0 1 0 2 0 1 1 0).det := by
  rw [sisoStackedRegressor_det_example]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Determinant evaluation for the physically underdamped two-frequency witness with parameters
$\alpha = 1$, $\beta = 4$, $c = 1$, $\omega_1 = 1$, $Y_1 = 1$, $U_1 = 3 + 2j$, $\omega_2 = 2$,
$Y_2 = 1$, $U_2 = 4j$. -/
theorem sisoStackedRegressor_underdamped_det_example :
    (sisoStackedRegressor 1 1 0 3 2 2 1 0 0 4).det = -36 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, sisoStackedRegressor, Matrix.submatrix_apply,
    Matrix.of_apply, Fin.succAbove]
  norm_num

/-- Physically underdamped non-degenerate two-frequency witness: for positive damping
$\alpha = 1 > 0$, stiffness $\beta = 4 > \alpha^2$ (yielding $f_r > 0$ and
$\zeta = 1/2 \in (0, 1)$), unit complex gain $c = 1$, and distinct positive frequencies
$\omega_1 = 1$, $\omega_2 = 2$, nonzero inputs $U_1 = 3 + 2j$ and $U_2 = 4j$ produce outputs
$Y_1 = Y_2 = 1$ satisfying the SISO transfer-function relation, positive-definite single-frequency
Gram matrices, the stacked regression equation, and an invertible $4 \times 4$ stacked regressor
determinant. -/
theorem siso_underdamped_identifiable_example :
    ∃ (α β cr ci ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂ : ℝ),
      0 < α ∧ α ^ 2 < β ∧
      0 < resonantFrequency α β ∧ 0 < dampingFactor α β ∧ dampingFactor α β < 1 ∧
      0 < ω₁ ∧ 0 < ω₂ ∧ ω₁ ≠ ω₂ ∧
      ((Ur₁ : ℂ) + Complex.I * (Ui₁ : ℂ)) ≠ 0 ∧
      ((Ur₂ : ℂ) + Complex.I * (Ui₂ : ℂ)) ≠ 0 ∧
      resonantDenominator α β ω₁ ≠ 0 ∧ resonantDenominator α β ω₂ ≠ 0 ∧
      ((Yr₁ : ℂ) + Complex.I * (Yi₁ : ℂ)) =
        sisoTransferFunction α β ((cr : ℂ) + Complex.I * (ci : ℂ)) ω₁ *
          ((Ur₁ : ℂ) + Complex.I * (Ui₁ : ℂ)) ∧
      ((Yr₂ : ℂ) + Complex.I * (Yi₂ : ℂ)) =
        sisoTransferFunction α β ((cr : ℂ) + Complex.I * (ci : ℂ)) ω₂ *
          ((Ur₂ : ℂ) + Complex.I * (Ui₂ : ℂ)) ∧
      sisoStackedMeasurement ω₁ Yr₁ Yi₁ ω₂ Yr₂ Yi₂ =
        (sisoStackedRegressor ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂).mulVec
          (sisoParamVec α β cr ci) ∧
      (sisoGramMatrix ω₁ Yr₁ Yi₁ Ur₁ Ui₁).PosDef ∧
      (sisoGramMatrix ω₂ Yr₂ Yi₂ Ur₂ Ui₂).PosDef ∧
      IsUnit (sisoStackedRegressor ω₁ Yr₁ Yi₁ Ur₁ Ui₁ ω₂ Yr₂ Yi₂ Ur₂ Ui₂).det := by
  have hFr : 0 < resonantFrequency 1 4 :=
    (resonantFrequency_pos_iff 1 4).mpr (by norm_num)
  have hZeta : dampingFactor 1 4 = 1 / 2 := by
    rw [dampingFactor, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hU₁ : ((3 : ℂ) + Complex.I * (2 : ℂ)) ≠ 0 := by
    intro h
    have hRe := congr_arg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, Complex.zero_re] at hRe
    norm_num at hRe
  have hU₂ : ((0 : ℂ) + Complex.I * (4 : ℂ)) ≠ 0 := by
    intro h
    have hIm := congr_arg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.I_re, Complex.I_im, Complex.zero_im] at hIm
    norm_num at hIm
  have hDenom₁ : resonantDenominator 1 4 1 ≠ 0 :=
    resonantDenominator_ne_zero_of_pos_of_ne_zero (by norm_num) (by norm_num) 1
  have hDenom₂ : resonantDenominator 1 4 2 ≠ 0 :=
    resonantDenominator_ne_zero_of_pos_of_ne_zero (by norm_num) (by norm_num) 2
  have hReg₁ :
      sisoMeasurementVec 1 1 0 =
        (sisoRegressorMatrix 1 1 0 3 2).mulVec (sisoParamVec 1 4 1 0) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [sisoMeasurementVec_zero, sisoMeasurementVec_one,
      sisoRegressorMatrix_mulVec_zero, sisoRegressorMatrix_mulVec_one,
      sisoParamVec_zero, sisoParamVec_one, sisoParamVec_two, sisoParamVec_three]
    constructor <;> norm_num
  have hReg₂ :
      sisoMeasurementVec 2 1 0 =
        (sisoRegressorMatrix 2 1 0 0 4).mulVec (sisoParamVec 1 4 1 0) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [sisoMeasurementVec_zero, sisoMeasurementVec_one,
      sisoRegressorMatrix_mulVec_zero, sisoRegressorMatrix_mulVec_one,
      sisoParamVec_zero, sisoParamVec_one, sisoParamVec_two, sisoParamVec_three]
    constructor <;> norm_num
  have hTF₁ :
      ((1 : ℂ) + Complex.I * (0 : ℂ)) =
        sisoTransferFunction 1 4 ((1 : ℂ) + Complex.I * (0 : ℂ)) 1 *
          ((3 : ℂ) + Complex.I * (2 : ℂ)) :=
    (siso_transferFunction_eq_iff_measurementVec_eq_mulVec
      1 1 4 1 0 1 0 3 2 hDenom₁).mpr hReg₁
  have hTF₂ :
      ((1 : ℂ) + Complex.I * (0 : ℂ)) =
        sisoTransferFunction 1 4 ((1 : ℂ) + Complex.I * (0 : ℂ)) 2 *
          ((0 : ℂ) + Complex.I * (4 : ℂ)) :=
    (siso_transferFunction_eq_iff_measurementVec_eq_mulVec
      2 1 4 1 0 1 0 0 4 hDenom₂).mpr hReg₂
  have hStacked :
      sisoStackedMeasurement 1 1 0 2 1 0 =
        (sisoStackedRegressor 1 1 0 3 2 2 1 0 0 4).mulVec (sisoParamVec 1 4 1 0) :=
    (sisoStackedMeasurement_eq_mulVec_iff
      1 1 0 3 2 2 1 0 0 4 (sisoParamVec 1 4 1 0)).mpr ⟨hReg₁, hReg₂⟩
  have hGram₁ : (sisoGramMatrix 1 1 0 3 2).PosDef :=
    sisoGramMatrix_posDef (Or.inl (Or.inl (by norm_num)))
  have hGram₂ : (sisoGramMatrix 2 1 0 0 4).PosDef :=
    sisoGramMatrix_posDef (Or.inl (Or.inr (by norm_num)))
  have hDet : IsUnit (sisoStackedRegressor 1 1 0 3 2 2 1 0 0 4).det := by
    rw [sisoStackedRegressor_underdamped_det_example]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact ⟨1, 4, 1, 0, 1, 1, 0, 3, 2, 2, 1, 0, 0, 4,
    by norm_num, by norm_num, hFr, by linarith, by linarith,
    by norm_num, by norm_num, by norm_num, hU₁, hU₂,
    hDenom₁, hDenom₂, hTF₁, hTF₂, hStacked, hGram₁, hGram₂, hDet⟩

end Papers.arxiv_2409_00123
end
