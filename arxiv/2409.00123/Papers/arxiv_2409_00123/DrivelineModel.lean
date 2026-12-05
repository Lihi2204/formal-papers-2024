module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Rezaeizadeh and Silvia Mastellone, "Fast and Efficient Estimation of Resonant Modes: A Case
Study of Mechanical Drivelines", arXiv:2409.00123 (v1), https://arxiv.org/abs/2409.00123v1. Original
paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2409_00123/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2409_00123.ResonantModel
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mechanical Driveline Torsional Vibration Model

This module formalizes Section II (Equations (9)–(13)) of Amin Rezaeizadeh and Silvia Mastellone,
"Fast and Efficient Estimation of Resonant Modes: A Case Study of Mechanical Drivelines"
(`arXiv:2409.00123v1`). The three-frequency stacked regressor, 6-parameter identifiability, and
concrete underdamped witnesses live in `Papers.arxiv_2409_00123.DrivelineIdentifiability`
(`DrivelineIdentifiability.lean`), while the Section II-A simulation benchmark and Section III
two-stage offline-online RLS estimation pipeline live in
`Papers.arxiv_2409_00123.DrivelinePipeline` (`DrivelinePipeline.lean`).

A variable-speed industrial mechanical driveline modeled as discrete inertias connected by elastic
shaft elements has shaft speed discrete Fourier transform (DFT) $\Omega(j\omega)$ driven by the
applied electrical torque $\tau_e(j\omega)$ and load torque $\tau_l(j\omega)$:
$$\Omega(j\omega) = G_e(j\omega)\tau_e(j\omega) + G_l(j\omega)\tau_l(j\omega).$$
Around each torsional resonant frequency, both transfer functions factor through an explicit
integrator $1/(j\omega)$ and a common second-order complex-conjugate resonant denominator:
$$G_e(j\omega) \approx \frac{1}{j\omega}\frac{c_e}{-\omega^2 + 2j\alpha\omega + \beta}, \qquad
  G_l(j\omega) \approx \frac{1}{j\omega}\frac{c_l}{-\omega^2 + 2j\alpha\omega + \beta}.$$
Approximating the load-torque term $(c_{lr} + j c_{li})(\tau_{lr}(\omega) + j\tau_{li}(\omega))$
in a narrow neighborhood of the resonance by a complex constant $d = d_r + j d_i$ and separating
real and imaginary parts yields the 6-parameter real linear regression model
$$z(\omega) = \omega^3 \begin{bmatrix} \Omega_i \\ -\Omega_r \end{bmatrix} =
  \begin{bmatrix}
    2\omega^2 \Omega_r & \omega \Omega_i & \tau_{er} & -\tau_{ei} & 1 & 0 \\
    2\omega^2 \Omega_i & -\omega \Omega_r & \tau_{ei} & \tau_{er} & 0 & 1
  \end{bmatrix}
  \begin{bmatrix} \alpha \\ \beta \\ c_{er} \\ c_{ei} \\ d_r \\ d_i \end{bmatrix} = H(\omega) x.$$

## Main declarations

- `Papers.arxiv_2409_00123.drivelineSpeedOutput`: two-input frequency-domain shaft speed response
  $\Omega(j\omega) = G_e(j\omega)\tau_e(j\omega) + G_l(j\omega)\tau_l(j\omega)$.
- `Papers.arxiv_2409_00123.drivelineTransferFunction`: reduced-order driveline transfer function
  with explicit integrator term $\frac{1}{j\omega}\frac{c}{-\omega^2 + 2j\alpha\omega + \beta}$.
- `Papers.arxiv_2409_00123.loadTorqueTerm`: complex load-torque product
  $(c_{lr} + j c_{li})(\tau_{lr} + j \tau_{li})$.
- `Papers.arxiv_2409_00123.driveline_speed_eq_iff_complex_main2`: equivalence between the
  rational two-input transfer-function relation and the cleared-denominator complex equation.
- `Papers.arxiv_2409_00123.drivelineParamVec`,
  `Papers.arxiv_2409_00123.drivelineMeasurementVec`,
  `Papers.arxiv_2409_00123.drivelineRegressorMatrix`: the 6-element parameter vector
  $x = [\alpha, \beta, c_{er}, c_{ei}, d_r, d_i]^T \in \mathbb{R}^6$, measurement vector
  $z(\omega) \in \mathbb{R}^2$, and $2 \times 6$ regressor matrix
  $H(\omega) \in \mathbb{R}^{2 \times 6}$.
- `Papers.arxiv_2409_00123.driveline_complex_eq_iff_measurementVec_eq_mulVec`,
  `Papers.arxiv_2409_00123.driveline_speed_eq_iff_measurementVec_eq_mulVec`: exact equivalences
  connecting the two-input driveline transfer-function response and complex equation to the real
  linear regression system $z(\omega) = H(\omega)x$.
- `Papers.arxiv_2409_00123.driveline_eq_mulVec_zero_load_iff_siso`: reduction of the 6-parameter
  driveline regression model at zero load torque ($d_r = d_i = 0$) to the 4-parameter SISO model
  with differentiated speed $Y(j\omega) = j\omega \Omega(j\omega)$.
- `Papers.arxiv_2409_00123.drivelineGramMatrix`,
  `Papers.arxiv_2409_00123.drivelineGramMatrix_isHermitian`,
  `Papers.arxiv_2409_00123.drivelineGramMatrix_det`,
  `Papers.arxiv_2409_00123.drivelineGramMatrix_det_ge`,
  `Papers.arxiv_2409_00123.drivelineGramMatrix_det_pos`,
  `Papers.arxiv_2409_00123.drivelineGramMatrix_posSemidef`,
  `Papers.arxiv_2409_00123.drivelineGramMatrix_posDef`,
  `Papers.arxiv_2409_00123.dotProduct_mulVec_drivelineGramMatrix_eq_sum_sq`,
  `Papers.arxiv_2409_00123.dotProduct_mulVec_drivelineGramMatrix_ge_sum_sq`,
  `Papers.arxiv_2409_00123.dotProduct_mulVec_drivelineGramMatrix_pos`: closed-form determinant,
  quadratic-form sum-of-squares decomposition, and unconditional strict positive-definiteness
  (`Matrix.PosDef`, full row rank 2 at all frequencies and signal values) of
  $H(\omega) H(\omega)^T$.

## Source correspondence

- Section II, Equation (9) (`main.tex` lines 166–169): `drivelineSpeedOutput`,
  `drivelineSpeedOutput_apply`.
- Section II, Equation (10) (`main.tex` lines 172–175): `drivelineTransferFunction`,
  `drivelineTransferFunction_eq_div`, `mul_drivelineTransferFunction`.
- Section II, Equation (11), `\label{eq:main2}` (`main.tex` lines 191–195):
  `driveline_speed_eq_iff_complex_main2`.
- Section II, Equation (12) (`main.tex` lines 202–204): `loadTorqueTerm`, `loadTorqueTerm_re`,
  `loadTorqueTerm_im`, `loadTorqueTerm_eq_iff`.
- Section II, Equation (13), `\label{eq:zHx2}` (`main.tex` lines 207–219):
  `drivelineParamVec`, `drivelineMeasurementVec`, `drivelineRegressorMatrix`,
  `driveline_complex_eq_iff_measurementVec_eq_mulVec`,
  `driveline_speed_eq_iff_measurementVec_eq_mulVec`,
  `driveline_eq_mulVec_zero_load_iff_siso`, `drivelineGramMatrix`,
  `drivelineGramMatrix_posSemidef`, `drivelineGramMatrix_posDef`.
- The three-frequency $6 \times 6$ stacked regressor and 6-parameter identifiability live in
  `DrivelineIdentifiability.lean` (`Papers.arxiv_2409_00123.DrivelineIdentifiability`).
- Section II-A and Section III live in `DrivelinePipeline.lean`
  (`Papers.arxiv_2409_00123.DrivelinePipeline`).
-/

public section

namespace Papers.arxiv_2409_00123

open Matrix

/-! ### Helper Lemma on `Fin 6` -/

private theorem sum_fin_six {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    (∑ i : Fin 6, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_four]
  rfl

/-! ### Section II, Equations (9)–(12): Mechanical Driveline Frequency-Domain Model -/

/-- Frequency-domain shaft speed response
$\Omega(j\omega) = G_e(j\omega)\tau_e(j\omega) + G_l(j\omega)\tau_l(j\omega)$ of a mechanical
driveline to applied electrical torque spectrum `τe` and load torque spectrum `τl` via transfer
functions `Ge` and `Gl`. -/
@[expose]
def drivelineSpeedOutput (Ge Gl τe τl : ℝ → ℂ) (ω : ℝ) : ℂ :=
  Ge ω * τe ω + Gl ω * τl ω

/-- Evaluation of `drivelineSpeedOutput` at angular frequency `ω`. -/
theorem drivelineSpeedOutput_apply (Ge Gl τe τl : ℝ → ℂ) (ω : ℝ) :
    drivelineSpeedOutput Ge Gl τe τl ω = Ge ω * τe ω + Gl ω * τl ω :=
  rfl

/-- Reduced-order driveline frequency response
$G(j\omega) = \frac{1}{j\omega}\frac{c}{-\omega^2 + 2j\alpha\omega + \beta}$ factoring out the
explicit integrator term $1/(j\omega)$ around a torsional resonant mode. -/
@[expose]
noncomputable def drivelineTransferFunction (α β : ℝ) (c : ℂ) (ω : ℝ) : ℂ :=
  (1 / (Complex.I * (ω : ℂ))) * sisoTransferFunction α β c ω

/-- Single-fraction representation of `drivelineTransferFunction`:
$G(j\omega) = \frac{c}{j\omega(-\omega^2 + 2j\alpha\omega + \beta)}$. -/
theorem drivelineTransferFunction_eq_div (α β : ℝ) (c : ℂ) (ω : ℝ) :
    drivelineTransferFunction α β c ω =
      c / (Complex.I * (ω : ℂ) * resonantDenominator α β ω) := by
  have hSiso : sisoTransferFunction α β c ω = c / resonantDenominator α β ω := rfl
  rw [drivelineTransferFunction, hSiso, one_div_mul_eq_div, div_div, mul_comm]

@[simp]
theorem drivelineTransferFunction_zero_gain (α β ω : ℝ) :
    drivelineTransferFunction α β 0 ω = 0 := by
  rw [drivelineTransferFunction, sisoTransferFunction_zero_gain, mul_zero]

/-- Clearing the integrator and resonant denominator from `drivelineTransferFunction` when
$\omega \neq 0$ and the resonant denominator is nonzero recovers the complex gain `c`. -/
theorem mul_drivelineTransferFunction {α β ω : ℝ} (c : ℂ) (hω : ω ≠ 0)
    (hDenom : resonantDenominator α β ω ≠ 0) :
    Complex.I * (ω : ℂ) * resonantDenominator α β ω *
      drivelineTransferFunction α β c ω = c := by
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  rw [drivelineTransferFunction_eq_div]
  exact mul_div_cancel₀ c (mul_ne_zero hIω hDenom)

/-- The complex load-torque product $(c_{lr} + j c_{li})(\tau_{lr} + j \tau_{li}) \in \mathbb{C}$
at a resonant mode. -/
@[expose]
def loadTorqueTerm (clr cli τlr τli : ℝ) : ℂ :=
  ((clr : ℂ) + Complex.I * (cli : ℂ)) * ((τlr : ℂ) + Complex.I * (τli : ℂ))

@[simp]
theorem loadTorqueTerm_re (clr cli τlr τli : ℝ) :
    (loadTorqueTerm clr cli τlr τli).re = clr * τlr - cli * τli := by
  simp only [loadTorqueTerm, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

@[simp]
theorem loadTorqueTerm_im (clr cli τlr τli : ℝ) :
    (loadTorqueTerm clr cli τlr τli).im = clr * τli + cli * τlr := by
  simp only [loadTorqueTerm, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- The complex load-torque term equals $d_r + j d_i$ if and only if its real and imaginary parts
satisfy $c_{lr}\tau_{lr} - c_{li}\tau_{li} = d_r$ and $c_{lr}\tau_{li} + c_{li}\tau_{lr} = d_i$. -/
theorem loadTorqueTerm_eq_iff (clr cli τlr τli dr di : ℝ) :
    loadTorqueTerm clr cli τlr τli = (dr : ℂ) + Complex.I * (di : ℂ) ↔
      clr * τlr - cli * τli = dr ∧ clr * τli + cli * τlr = di := by
  rw [Complex.ext_iff]
  simp only [loadTorqueTerm_re, loadTorqueTerm_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  constructor
  · rintro ⟨hRe, hIm⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hRe, hIm⟩
    exact ⟨by linarith, by linarith⟩

/-- For $\omega \neq 0$ and nonvanishing resonant denominator, the two-input driveline transfer
function relation $\Omega(j\omega) = G_e(j\omega)\tau_e(j\omega) + G_l(j\omega)\tau_l(j\omega)$ is
equivalent to the cleared-denominator complex frequency-domain equation
$j\omega(-\omega^2 + 2j\alpha\omega + \beta)\Omega = c_e \tau_e + c_l \tau_l$. -/
theorem driveline_speed_eq_iff_complex_main2
    (ω α β cer cei clr cli Ωr Ωi τer τei τlr τli : ℝ)
    (hω : ω ≠ 0) (hDenom : resonantDenominator α β ω ≠ 0) :
    ((Ωr : ℂ) + Complex.I * (Ωi : ℂ)) =
      drivelineSpeedOutput
        (drivelineTransferFunction α β ((cer : ℂ) + Complex.I * (cei : ℂ)))
        (drivelineTransferFunction α β ((clr : ℂ) + Complex.I * (cli : ℂ)))
        (fun _ ↦ (τer : ℂ) + Complex.I * (τei : ℂ))
        (fun _ ↦ (τlr : ℂ) + Complex.I * (τli : ℂ)) ω ↔
      Complex.I * (ω : ℂ) *
        (-(ω : ℂ) ^ 2 + 2 * Complex.I * (α : ℂ) * (ω : ℂ) + (β : ℂ)) *
        ((Ωr : ℂ) + Complex.I * (Ωi : ℂ)) =
      ((cer : ℂ) + Complex.I * (cei : ℂ)) * ((τer : ℂ) + Complex.I * (τei : ℂ)) +
        ((clr : ℂ) + Complex.I * (cli : ℂ)) * ((τlr : ℂ) + Complex.I * (τli : ℂ)) := by
  have hIω : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hProd : Complex.I * (ω : ℂ) * resonantDenominator α β ω ≠ 0 :=
    mul_ne_zero hIω hDenom
  have hDenomEq :
      resonantDenominator α β ω =
        -(ω : ℂ) ^ 2 + 2 * Complex.I * (α : ℂ) * (ω : ℂ) + (β : ℂ) := by
    apply Complex.ext
    · simp only [resonantDenominator_re, Complex.add_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, sq]
      ring
    · simp only [resonantDenominator_im, Complex.add_im, Complex.neg_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, sq]
      ring
  rw [drivelineSpeedOutput_apply, drivelineTransferFunction_eq_div,
    drivelineTransferFunction_eq_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    eq_div_iff hProd, mul_comm ((Ωr : ℂ) + Complex.I * (Ωi : ℂ)), hDenomEq]

/-! ### Section II, Equation (13): 6-Parameter Linear Regression Model -/

/-- The 6-element driveline parameter vector
$x = [\alpha, \beta, c_{er}, c_{ei}, d_r, d_i]^T \in \mathbb{R}^6$ containing the modal parameters
$\alpha, \beta$, the real and imaginary parts $c_{er}, c_{ei}$ of the electrical-torque gain, and
the real and imaginary parts $d_r, d_i$ of the local load-torque term. -/
@[expose]
def drivelineParamVec (α β cer cei dr di : ℝ) : Fin 6 → ℝ :=
  ![α, β, cer, cei, dr, di]

@[simp]
theorem drivelineParamVec_zero (α β cer cei dr di : ℝ) :
    drivelineParamVec α β cer cei dr di 0 = α :=
  rfl

@[simp]
theorem drivelineParamVec_one (α β cer cei dr di : ℝ) :
    drivelineParamVec α β cer cei dr di 1 = β :=
  rfl

@[simp]
theorem drivelineParamVec_two (α β cer cei dr di : ℝ) :
    drivelineParamVec α β cer cei dr di 2 = cer :=
  rfl

@[simp]
theorem drivelineParamVec_three (α β cer cei dr di : ℝ) :
    drivelineParamVec α β cer cei dr di 3 = cei :=
  rfl

@[simp]
theorem drivelineParamVec_four (α β cer cei dr di : ℝ) :
    drivelineParamVec α β cer cei dr di 4 = dr :=
  rfl

@[simp]
theorem drivelineParamVec_five (α β cer cei dr di : ℝ) :
    drivelineParamVec α β cer cei dr di 5 = di :=
  rfl

/-- The driveline frequency-weighted measurement vector
$z(\omega) = [\omega^3 \Omega_i, -\omega^3 \Omega_r]^T \in \mathbb{R}^2$ at frequency `ω`. -/
@[expose]
def drivelineMeasurementVec (ω Ωr Ωi : ℝ) : Fin 2 → ℝ :=
  ![ω ^ 3 * Ωi, -(ω ^ 3 * Ωr)]

@[simp]
theorem drivelineMeasurementVec_zero (ω Ωr Ωi : ℝ) :
    drivelineMeasurementVec ω Ωr Ωi 0 = ω ^ 3 * Ωi :=
  rfl

@[simp]
theorem drivelineMeasurementVec_one (ω Ωr Ωi : ℝ) :
    drivelineMeasurementVec ω Ωr Ωi 1 = -(ω ^ 3 * Ωr) :=
  rfl

/-- The $2 \times 6$ driveline regressor matrix
$$H(\omega) = \begin{bmatrix}
  2\omega^2 \Omega_r & \omega \Omega_i & \tau_{er} & -\tau_{ei} & 1 & 0 \\
  2\omega^2 \Omega_i & -\omega \Omega_r & \tau_{ei} & \tau_{er} & 0 & 1
\end{bmatrix} \in \mathbb{R}^{2 \times 6}$$
built from the shaft speed DFT $(\Omega_r, \Omega_i)$ and electrical torque DFT
$(\tau_{er}, \tau_{ei})$ at angular frequency `ω`. -/
@[expose]
def drivelineRegressorMatrix (ω Ωr Ωi τer τei : ℝ) : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of
    ![![2 * ω ^ 2 * Ωr, ω * Ωi, τer, -τei, 1, 0],
      ![2 * ω ^ 2 * Ωi, -ω * Ωr, τei, τer, 0, 1]]

@[simp]
theorem drivelineRegressorMatrix_zero_zero (ω Ωr Ωi τer τei : ℝ) :
    drivelineRegressorMatrix ω Ωr Ωi τer τei 0 0 = 2 * ω ^ 2 * Ωr :=
  rfl

@[simp]
theorem drivelineRegressorMatrix_zero_one (ω Ωr Ωi τer τei : ℝ) :
    drivelineRegressorMatrix ω Ωr Ωi τer τei 0 1 = ω * Ωi :=
  rfl

@[simp]
theorem drivelineRegressorMatrix_zero_two (ω Ωr Ωi τer τei : ℝ) :
    drivelineRegressorMatrix ω Ωr Ωi τer τei 0 2 = τer :=
  rfl

@[simp]
theorem drivelineRegressorMatrix_zero_three (ω Ωr Ωi τer τei : ℝ) :
    drivelineRegressorMatrix ω Ωr Ωi τer τei 0 3 = -τei :=
  rfl

@[simp]
theorem drivelineRegressorMatrix_zero_four (ω Ωr Ωi τer τei : ℝ) :
    drivelineRegressorMatrix ω Ωr Ωi τer τei 0 4 = 1 :=
  rfl

@[simp]
theorem drivelineRegressorMatrix_zero_five (ω Ωr Ωi τer τei : ℝ) :
    drivelineRegressorMatrix ω Ωr Ωi τer τei 0 5 = 0 :=
  rfl

@[simp]
theorem drivelineRegressorMatrix_one_zero (ω Ωr Ωi τer τei : ℝ) :
    drivelineRegressorMatrix ω Ωr Ωi τer τei 1 0 = 2 * ω ^ 2 * Ωi :=
  rfl

@[simp]
theorem drivelineRegressorMatrix_one_one (ω Ωr Ωi τer τei : ℝ) :
    drivelineRegressorMatrix ω Ωr Ωi τer τei 1 1 = -ω * Ωr :=
  rfl

@[simp]
theorem drivelineRegressorMatrix_one_two (ω Ωr Ωi τer τei : ℝ) :
    drivelineRegressorMatrix ω Ωr Ωi τer τei 1 2 = τei :=
  rfl

@[simp]
theorem drivelineRegressorMatrix_one_three (ω Ωr Ωi τer τei : ℝ) :
    drivelineRegressorMatrix ω Ωr Ωi τer τei 1 3 = τer :=
  rfl

@[simp]
theorem drivelineRegressorMatrix_one_four (ω Ωr Ωi τer τei : ℝ) :
    drivelineRegressorMatrix ω Ωr Ωi τer τei 1 4 = 0 :=
  rfl

@[simp]
theorem drivelineRegressorMatrix_one_five (ω Ωr Ωi τer τei : ℝ) :
    drivelineRegressorMatrix ω Ωr Ωi τer τei 1 5 = 1 :=
  rfl

@[simp]
theorem drivelineRegressorMatrix_mulVec_zero (ω Ωr Ωi τer τei : ℝ) (x : Fin 6 → ℝ) :
    (drivelineRegressorMatrix ω Ωr Ωi τer τei).mulVec x 0 =
      2 * ω ^ 2 * Ωr * x 0 + ω * Ωi * x 1 + τer * x 2 + -τei * x 3 + x 4 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin_six, drivelineRegressorMatrix_zero_zero,
    drivelineRegressorMatrix_zero_one, drivelineRegressorMatrix_zero_two,
    drivelineRegressorMatrix_zero_three, drivelineRegressorMatrix_zero_four,
    drivelineRegressorMatrix_zero_five]
  ring

@[simp]
theorem drivelineRegressorMatrix_mulVec_one (ω Ωr Ωi τer τei : ℝ) (x : Fin 6 → ℝ) :
    (drivelineRegressorMatrix ω Ωr Ωi τer τei).mulVec x 1 =
      2 * ω ^ 2 * Ωi * x 0 + -ω * Ωr * x 1 + τei * x 2 + τer * x 3 + x 5 := by
  simp only [Matrix.mulVec, dotProduct, sum_fin_six, drivelineRegressorMatrix_one_zero,
    drivelineRegressorMatrix_one_one, drivelineRegressorMatrix_one_two,
    drivelineRegressorMatrix_one_three, drivelineRegressorMatrix_one_four,
    drivelineRegressorMatrix_one_five]
  ring

/-- Equivalence between the complex driveline equation
$j\omega(-\omega^2 + 2j\alpha\omega + \beta)(\Omega_r + j\Omega_i) =
(c_{er} + j c_{ei})(\tau_{er} + j\tau_{ei}) + (d_r + j d_i)$ and the 6-parameter real linear
regression system $z(\omega) = H(\omega)x$. -/
theorem driveline_complex_eq_iff_measurementVec_eq_mulVec
    (ω α β cer cei dr di Ωr Ωi τer τei : ℝ) :
    Complex.I * (ω : ℂ) *
        (-(ω : ℂ) ^ 2 + 2 * Complex.I * (α : ℂ) * (ω : ℂ) + (β : ℂ)) *
        ((Ωr : ℂ) + Complex.I * (Ωi : ℂ)) =
      ((cer : ℂ) + Complex.I * (cei : ℂ)) * ((τer : ℂ) + Complex.I * (τei : ℂ)) +
        ((dr : ℂ) + Complex.I * (di : ℂ)) ↔
      drivelineMeasurementVec ω Ωr Ωi =
        (drivelineRegressorMatrix ω Ωr Ωi τer τei).mulVec
          (drivelineParamVec α β cer cei dr di) := by
  rw [Complex.ext_iff, funext_iff, Fin.forall_fin_two]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, sq, pow_three, drivelineMeasurementVec_zero,
    drivelineMeasurementVec_one, drivelineRegressorMatrix_mulVec_zero,
    drivelineRegressorMatrix_mulVec_one, drivelineParamVec_zero, drivelineParamVec_one,
    drivelineParamVec_two, drivelineParamVec_three, drivelineParamVec_four,
    drivelineParamVec_five]
  constructor
  · rintro ⟨hRe, hIm⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩

/-- End-to-end equivalence connecting the two-input rational driveline transfer-function response
$\Omega(j\omega) = G_e(j\omega)\tau_e(j\omega) + G_l(j\omega)\tau_l(j\omega)$ with constant local
load-torque term $(c_{lr} + j c_{li})(\tau_{lr} + j \tau_{li}) = d_r + j d_i$ directly to the
6-parameter real linear regression equation $z(\omega) = H(\omega)x$. -/
theorem driveline_speed_eq_iff_measurementVec_eq_mulVec
    (ω α β cer cei clr cli dr di Ωr Ωi τer τei τlr τli : ℝ)
    (hω : ω ≠ 0) (hDenom : resonantDenominator α β ω ≠ 0)
    (hLoad : loadTorqueTerm clr cli τlr τli = (dr : ℂ) + Complex.I * (di : ℂ)) :
    ((Ωr : ℂ) + Complex.I * (Ωi : ℂ)) =
      drivelineSpeedOutput
        (drivelineTransferFunction α β ((cer : ℂ) + Complex.I * (cei : ℂ)))
        (drivelineTransferFunction α β ((clr : ℂ) + Complex.I * (cli : ℂ)))
        (fun _ ↦ (τer : ℂ) + Complex.I * (τei : ℂ))
        (fun _ ↦ (τlr : ℂ) + Complex.I * (τli : ℂ)) ω ↔
      drivelineMeasurementVec ω Ωr Ωi =
        (drivelineRegressorMatrix ω Ωr Ωi τer τei).mulVec
          (drivelineParamVec α β cer cei dr di) := by
  have hLoad' :
      ((clr : ℂ) + Complex.I * (cli : ℂ)) * ((τlr : ℂ) + Complex.I * (τli : ℂ)) =
        (dr : ℂ) + Complex.I * (di : ℂ) :=
    hLoad
  rw [driveline_speed_eq_iff_complex_main2 ω α β cer cei clr cli Ωr Ωi τer τei τlr τli hω hDenom,
    hLoad']
  exact driveline_complex_eq_iff_measurementVec_eq_mulVec ω α β cer cei dr di Ωr Ωi τer τei

/-! ### Reduction of the 6-Parameter Driveline Model to the 4-Parameter SISO Model -/

/-- Under the differentiated shaft speed substitution $Y_r = -\omega \Omega_i$ and
$Y_i = \omega \Omega_r$ (representing $Y(j\omega) = j\omega \Omega(j\omega)$), the driveline
measurement vector equals the negation of `sisoMeasurementVec ω (-ω * Ωi) (ω * Ωr)`. -/
theorem drivelineMeasurementVec_eq_neg_sisoMeasurementVec (ω Ωr Ωi : ℝ) :
    drivelineMeasurementVec ω Ωr Ωi = -sisoMeasurementVec ω (-ω * Ωi) (ω * Ωr) := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [drivelineMeasurementVec_zero, drivelineMeasurementVec_one, Pi.neg_apply,
    sisoMeasurementVec_zero, sisoMeasurementVec_one]
  constructor <;> ring

/-- At zero load torque ($d_r = d_i = 0$), the 6-parameter driveline regression product
$H_{\mathrm{driveline}}(\omega) [\alpha, \beta, c_{er}, c_{ei}, 0, 0]^T$ equals the negation of the
4-parameter SISO regression product with differentiated shaft speed
$Y_r = -\omega \Omega_i, Y_i = \omega \Omega_r$. -/
theorem drivelineRegressorMatrix_mulVec_zero_load_eq_neg_siso
    (ω α β cer cei Ωr Ωi τer τei : ℝ) :
    (drivelineRegressorMatrix ω Ωr Ωi τer τei).mulVec (drivelineParamVec α β cer cei 0 0) =
      -(sisoRegressorMatrix ω (-ω * Ωi) (ω * Ωr) τer τei).mulVec
        (sisoParamVec α β cer cei) := by
  rw [funext_iff, Fin.forall_fin_two]
  simp only [drivelineRegressorMatrix_mulVec_zero, drivelineRegressorMatrix_mulVec_one,
    drivelineParamVec_zero, drivelineParamVec_one, drivelineParamVec_two,
    drivelineParamVec_three, drivelineParamVec_four, drivelineParamVec_five, Pi.neg_apply,
    sisoRegressorMatrix_mulVec_zero, sisoRegressorMatrix_mulVec_one, sisoParamVec_zero,
    sisoParamVec_one, sisoParamVec_two, sisoParamVec_three]
  constructor <;> ring

/-- At zero load torque ($d_r = d_i = 0$), the 6-parameter driveline regression equation holds if
and only if the 4-parameter SISO regression equation holds for the differentiated speed signal
$Y_r = -\omega \Omega_i, Y_i = \omega \Omega_r$. -/
theorem driveline_eq_mulVec_zero_load_iff_siso (ω α β cer cei Ωr Ωi τer τei : ℝ) :
    drivelineMeasurementVec ω Ωr Ωi =
      (drivelineRegressorMatrix ω Ωr Ωi τer τei).mulVec (drivelineParamVec α β cer cei 0 0) ↔
      sisoMeasurementVec ω (-ω * Ωi) (ω * Ωr) =
        (sisoRegressorMatrix ω (-ω * Ωi) (ω * Ωr) τer τei).mulVec
          (sisoParamVec α β cer cei) := by
  rw [drivelineMeasurementVec_eq_neg_sisoMeasurementVec,
    drivelineRegressorMatrix_mulVec_zero_load_eq_neg_siso, neg_inj]

/-! ### Gram Matrix $H(\omega) H(\omega)^T$ and Universal Full Row-Rank Property -/

/-- The $2 \times 2$ row Gram matrix $G(\omega) = H(\omega) H(\omega)^T \in \mathbb{R}^{2 \times 2}$
associated with the $2 \times 6$ driveline regressor matrix
`drivelineRegressorMatrix ω Ωr Ωi τer τei`. -/
@[expose]
def drivelineGramMatrix (ω Ωr Ωi τer τei : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  drivelineRegressorMatrix ω Ωr Ωi τer τei *
    (drivelineRegressorMatrix ω Ωr Ωi τer τei).transpose

@[simp]
theorem drivelineGramMatrix_zero_zero (ω Ωr Ωi τer τei : ℝ) :
    drivelineGramMatrix ω Ωr Ωi τer τei 0 0 =
      4 * ω ^ 4 * Ωr ^ 2 + ω ^ 2 * Ωi ^ 2 + τer ^ 2 + τei ^ 2 + 1 := by
  simp only [drivelineGramMatrix, Matrix.mul_apply, sum_fin_six, Matrix.transpose_apply,
    drivelineRegressorMatrix_zero_zero, drivelineRegressorMatrix_zero_one,
    drivelineRegressorMatrix_zero_two, drivelineRegressorMatrix_zero_three,
    drivelineRegressorMatrix_zero_four, drivelineRegressorMatrix_zero_five]
  ring

@[simp]
theorem drivelineGramMatrix_zero_one (ω Ωr Ωi τer τei : ℝ) :
    drivelineGramMatrix ω Ωr Ωi τer τei 0 1 = (4 * ω ^ 4 - ω ^ 2) * Ωr * Ωi := by
  simp only [drivelineGramMatrix, Matrix.mul_apply, sum_fin_six, Matrix.transpose_apply,
    drivelineRegressorMatrix_zero_zero, drivelineRegressorMatrix_zero_one,
    drivelineRegressorMatrix_zero_two, drivelineRegressorMatrix_zero_three,
    drivelineRegressorMatrix_zero_four, drivelineRegressorMatrix_zero_five,
    drivelineRegressorMatrix_one_zero, drivelineRegressorMatrix_one_one,
    drivelineRegressorMatrix_one_two, drivelineRegressorMatrix_one_three,
    drivelineRegressorMatrix_one_four, drivelineRegressorMatrix_one_five]
  ring

@[simp]
theorem drivelineGramMatrix_one_zero (ω Ωr Ωi τer τei : ℝ) :
    drivelineGramMatrix ω Ωr Ωi τer τei 1 0 = (4 * ω ^ 4 - ω ^ 2) * Ωr * Ωi := by
  simp only [drivelineGramMatrix, Matrix.mul_apply, sum_fin_six, Matrix.transpose_apply,
    drivelineRegressorMatrix_zero_zero, drivelineRegressorMatrix_zero_one,
    drivelineRegressorMatrix_zero_two, drivelineRegressorMatrix_zero_three,
    drivelineRegressorMatrix_zero_four, drivelineRegressorMatrix_zero_five,
    drivelineRegressorMatrix_one_zero, drivelineRegressorMatrix_one_one,
    drivelineRegressorMatrix_one_two, drivelineRegressorMatrix_one_three,
    drivelineRegressorMatrix_one_four, drivelineRegressorMatrix_one_five]
  ring

@[simp]
theorem drivelineGramMatrix_one_one (ω Ωr Ωi τer τei : ℝ) :
    drivelineGramMatrix ω Ωr Ωi τer τei 1 1 =
      4 * ω ^ 4 * Ωi ^ 2 + ω ^ 2 * Ωr ^ 2 + τer ^ 2 + τei ^ 2 + 1 := by
  simp only [drivelineGramMatrix, Matrix.mul_apply, sum_fin_six, Matrix.transpose_apply,
    drivelineRegressorMatrix_one_zero, drivelineRegressorMatrix_one_one,
    drivelineRegressorMatrix_one_two, drivelineRegressorMatrix_one_three,
    drivelineRegressorMatrix_one_four, drivelineRegressorMatrix_one_five]
  ring

/-- The driveline Gram matrix `drivelineGramMatrix ω Ωr Ωi τer τei` is symmetric. -/
@[simp]
theorem drivelineGramMatrix_transpose (ω Ωr Ωi τer τei : ℝ) :
    (drivelineGramMatrix ω Ωr Ωi τer τei).transpose =
      drivelineGramMatrix ω Ωr Ωi τer τei := by
  rw [drivelineGramMatrix, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The real driveline Gram matrix `drivelineGramMatrix ω Ωr Ωi τer τei` is Hermitian. -/
theorem drivelineGramMatrix_isHermitian (ω Ωr Ωi τer τei : ℝ) :
    (drivelineGramMatrix ω Ωr Ωi τer τei).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  exact drivelineGramMatrix_transpose ω Ωr Ωi τer τei

/-- Closed-form expression for the trace of the $2 \times 2$ driveline Gram matrix. -/
theorem drivelineGramMatrix_trace (ω Ωr Ωi τer τei : ℝ) :
    (drivelineGramMatrix ω Ωr Ωi τer τei).trace =
      (4 * ω ^ 4 + ω ^ 2) * (Ωr ^ 2 + Ωi ^ 2) + 2 * (τer ^ 2 + τei ^ 2 + 1) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, drivelineGramMatrix_zero_zero,
    drivelineGramMatrix_one_one]
  ring

/-- Closed-form expression for the determinant of the $2 \times 2$ driveline Gram matrix
$H(\omega) H(\omega)^T$. -/
theorem drivelineGramMatrix_det (ω Ωr Ωi τer τei : ℝ) :
    (drivelineGramMatrix ω Ωr Ωi τer τei).det =
      (1 + τer ^ 2 + τei ^ 2 + ω ^ 2 * Ωi ^ 2 + 4 * ω ^ 4 * Ωr ^ 2) *
        (1 + τer ^ 2 + τei ^ 2 + ω ^ 2 * Ωr ^ 2 + 4 * ω ^ 4 * Ωi ^ 2) -
      (4 * ω ^ 4 - ω ^ 2) ^ 2 * Ωr ^ 2 * Ωi ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [drivelineGramMatrix_zero_zero, drivelineGramMatrix_zero_one,
    drivelineGramMatrix_one_zero, drivelineGramMatrix_one_one]
  ring

/-- Sum-of-squares expansion of the driveline Gram determinant $\det(H(\omega) H(\omega)^T)$. -/
theorem drivelineGramMatrix_det_eq_sum_sq (ω Ωr Ωi τer τei : ℝ) :
    (drivelineGramMatrix ω Ωr Ωi τer τei).det =
      (1 + τer ^ 2 + τei ^ 2) ^ 2 +
        (1 + τer ^ 2 + τei ^ 2) * ω ^ 2 * (1 + 4 * ω ^ 2) * (Ωr ^ 2 + Ωi ^ 2) +
        4 * ω ^ 6 * (Ωr ^ 2 + Ωi ^ 2) ^ 2 := by
  rw [drivelineGramMatrix_det]
  ring

/-- The determinant of the driveline Gram matrix $H(\omega) H(\omega)^T$ is bounded below by
$1 + (\tau_{er}^2 + \tau_{ei}^2)^2$. -/
theorem drivelineGramMatrix_det_ge (ω Ωr Ωi τer τei : ℝ) :
    1 + (τer ^ 2 + τei ^ 2) ^ 2 ≤ (drivelineGramMatrix ω Ωr Ωi τer τei).det := by
  rw [drivelineGramMatrix_det_eq_sum_sq]
  have h1 : 0 ≤ 2 * (τer ^ 2 + τei ^ 2) := by positivity
  have h2 : 0 ≤ (1 + τer ^ 2 + τei ^ 2) * ω ^ 2 * (1 + 4 * ω ^ 2) * (Ωr ^ 2 + Ωi ^ 2) := by
    positivity
  have h3 : 0 ≤ 4 * ω ^ 6 * (Ωr ^ 2 + Ωi ^ 2) ^ 2 := by positivity
  linarith

/-- Unconditional full row rank of the driveline regressor matrix: because the load-torque block of
$H(\omega)$ is the $2 \times 2$ identity matrix $I_2$, the Gram matrix $H(\omega) H(\omega)^T$ has
strictly positive determinant $\det(H(\omega) H(\omega)^T) \ge 1 > 0$ for all frequencies and
signals. -/
theorem drivelineGramMatrix_det_pos (ω Ωr Ωi τer τei : ℝ) :
    0 < (drivelineGramMatrix ω Ωr Ωi τer τei).det := by
  have hGe := drivelineGramMatrix_det_ge ω Ωr Ωi τer τei
  have hSq : 0 ≤ (τer ^ 2 + τei ^ 2) ^ 2 := by positivity
  linarith

/-- For every driveline regressor matrix, $4 \det(G(\omega)) \le \mathrm{tr}(G(\omega))^2$. -/
theorem four_mul_det_le_trace_sq_drivelineGramMatrix (ω Ωr Ωi τer τei : ℝ) :
    4 * (drivelineGramMatrix ω Ωr Ωi τer τei).det ≤
      (drivelineGramMatrix ω Ωr Ωi τer τei).trace ^ 2 := by
  rw [drivelineGramMatrix_det, drivelineGramMatrix_trace]
  have hId :
      ((4 * ω ^ 4 + ω ^ 2) * (Ωr ^ 2 + Ωi ^ 2) + 2 * (τer ^ 2 + τei ^ 2 + 1)) ^ 2 -
        4 * ((1 + τer ^ 2 + τei ^ 2 + ω ^ 2 * Ωi ^ 2 + 4 * ω ^ 4 * Ωr ^ 2) *
          (1 + τer ^ 2 + τei ^ 2 + ω ^ 2 * Ωr ^ 2 + 4 * ω ^ 4 * Ωi ^ 2) -
          (4 * ω ^ 4 - ω ^ 2) ^ 2 * Ωr ^ 2 * Ωi ^ 2) =
      ((4 * ω ^ 4 - ω ^ 2) * (Ωr ^ 2 - Ωi ^ 2)) ^ 2 +
        (2 * (4 * ω ^ 4 - ω ^ 2) * Ωr * Ωi) ^ 2 := by
    ring
  have hNonneg :
      0 ≤ ((4 * ω ^ 4 - ω ^ 2) * (Ωr ^ 2 - Ωi ^ 2)) ^ 2 +
        (2 * (4 * ω ^ 4 - ω ^ 2) * Ωr * Ωi) ^ 2 := by
    positivity
  linarith

/-- The $2 \times 2$ driveline row Gram matrix $H(\omega) H(\omega)^T$ is always positive
semidefinite (`Matrix.PosSemidef`). -/
theorem drivelineGramMatrix_posSemidef (ω Ωr Ωi τer τei : ℝ) :
    (drivelineGramMatrix ω Ωr Ωi τer τei).PosSemidef := by
  rw [drivelineGramMatrix, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Unconditional strict positive definiteness (`Matrix.PosDef`) of the driveline Gram matrix
$H(\omega) H(\omega)^T$ at all frequencies and signal values. -/
theorem drivelineGramMatrix_posDef (ω Ωr Ωi τer τei : ℝ) :
    (drivelineGramMatrix ω Ωr Ωi τer τei).PosDef :=
  (drivelineGramMatrix_posSemidef ω Ωr Ωi τer τei).posDef_iff_det_ne_zero.mpr
    (ne_of_gt (drivelineGramMatrix_det_pos ω Ωr Ωi τer τei))

/-- Sum-of-squares decomposition of the quadratic form
$v^T H(\omega) H(\omega)^T v = \|H(\omega)^T v\|_2^2$ for any vector $v \in \mathbb{R}^2$. -/
theorem dotProduct_mulVec_drivelineGramMatrix_eq_sum_sq
    (ω Ωr Ωi τer τei : ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (drivelineGramMatrix ω Ωr Ωi τer τei *ᵥ v) =
      (2 * ω ^ 2 * Ωr * v 0 + 2 * ω ^ 2 * Ωi * v 1) ^ 2 +
        (ω * Ωi * v 0 - ω * Ωr * v 1) ^ 2 +
        (τer * v 0 + τei * v 1) ^ 2 +
        (-τei * v 0 + τer * v 1) ^ 2 +
        v 0 ^ 2 + v 1 ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, drivelineGramMatrix_zero_zero,
    drivelineGramMatrix_zero_one, drivelineGramMatrix_one_zero, drivelineGramMatrix_one_one]
  ring

/-- The quadratic form of `drivelineGramMatrix` is bounded below by the squared Euclidean norm
$v_0^2 + v_1^2$. -/
theorem dotProduct_mulVec_drivelineGramMatrix_ge_sum_sq
    (ω Ωr Ωi τer τei : ℝ) (v : Fin 2 → ℝ) :
    v 0 ^ 2 + v 1 ^ 2 ≤ v ⬝ᵥ (drivelineGramMatrix ω Ωr Ωi τer τei *ᵥ v) := by
  rw [dotProduct_mulVec_drivelineGramMatrix_eq_sum_sq]
  have h1 : 0 ≤ (2 * ω ^ 2 * Ωr * v 0 + 2 * ω ^ 2 * Ωi * v 1) ^ 2 := by positivity
  have h2 : 0 ≤ (ω * Ωi * v 0 - ω * Ωr * v 1) ^ 2 := by positivity
  have h3 : 0 ≤ (τer * v 0 + τei * v 1) ^ 2 := by positivity
  have h4 : 0 ≤ (-τei * v 0 + τer * v 1) ^ 2 := by positivity
  linarith

/-- Unconditional strict positive-definiteness quadratic-form inequality for `drivelineGramMatrix`:
for every nonzero vector $v \in \mathbb{R}^2$, $v^T H(\omega) H(\omega)^T v > 0$. -/
theorem dotProduct_mulVec_drivelineGramMatrix_pos
    (ω Ωr Ωi τer τei : ℝ) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (drivelineGramMatrix ω Ωr Ωi τer τei *ᵥ v) := by
  have hPos := (drivelineGramMatrix_posDef ω Ωr Ωi τer τei).dotProduct_mulVec_pos hv
  rwa [star_trivial] at hPos

end Papers.arxiv_2409_00123
end
