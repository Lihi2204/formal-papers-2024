module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian J. Hindenlang, Gabriel G. Plunk,
   Omar Maj, "Computing MHD equilibria of stellarators with a flexible coordinate frame",
   arXiv:2410.17595 (v1), https://arxiv.org/abs/2410.17595v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17595.Defs
public import PaperLib.Geometry.Euclidean.AnnularSector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Centered Rotated Ellipse Representation and Parameter Recovery

Formalization of Appendix B (`\label{app:ellipse}`, Figure `\label{fig:rotated_ellipse}`) of
Hindenlang, Plunk, and Maj (`arXiv:2410.17595v1`) under standard Lean axioms:

1. **Geometric and first-harmonic Fourier representations**:
   - `rotEllipse`: centered rotated ellipse $(X^1(\vartheta), X^2(\vartheta))$ with semi-axes
     $a, b$, clockwise rotation angle $\Gamma_e$, and phase shift $\vartheta_0$.
   - `epsPlus`, `epsMinus`, `rotEllipseX1c`, `rotEllipseX1s`, `rotEllipseX2c`, `rotEllipseX2s`:
     the half-sum/half-difference semi-axes $\varepsilon^\pm = (a \pm b)/2$ and Fourier
     coefficients $x^1_c, x^1_s, x^2_c, x^2_s$.
   - `rotEllipse_fst_eq_fourier`, `rotEllipse_snd_eq_fourier`, `rotEllipse_eq_fourier`, and
     `fourier_integral_rotEllipse_*`: exact equivalence between the geometric and Fourier forms
     and extraction of the Fourier coefficients by integration over $[0, 2\pi]$.
2. **Semi-axis recovery**:
   - `half_sqrt_plus_eq` and `half_sqrt_minus_eq`: exact evaluation of
     $\frac{1}{2}\sqrt{(x^1_c \pm x^2_s)^2 + (x^1_s \mp x^2_c)^2} = |(a \pm b)/2|$.
   - `recover_axes_of_le` and `recover_axes_swapped_of_le`: recovery of $(a, b)$ when $b \le a$
     and the swapped pair $(b, a)$ when $a \le b$ (minor radius $a < b$ major radius).
3. **Angle recovery**:
   - `tan_add_shift`, `tan_sub_shift`, `arctan_add_shift`, `arctan_sub_shift`, and
     `recover_angles_arctan`: tangent ratios and principal-branch `Real.arctan` inversion on
     $(-\pi/2, \pi/2)$.
   - `arctan2_add_shift`, `arctan2_sub_shift`, and `recover_angles_arctan2`: four-quadrant
     inversion on $(-\pi, \pi]$ via `Real.arctan2` recovering $\Gamma_e + \vartheta_0$,
     $\Gamma_e - \vartheta_0$, $\Gamma_e$, $\vartheta_0$, and $\vartheta_0 - \Gamma_e$.

## Main declarations

- `Papers.arxiv_2410_17595.rotEllipse`, `Papers.arxiv_2410_17595.epsPlus`,
  `Papers.arxiv_2410_17595.epsMinus`
- `Papers.arxiv_2410_17595.rotEllipseX1c`, `Papers.arxiv_2410_17595.rotEllipseX1s`,
  `Papers.arxiv_2410_17595.rotEllipseX2c`, `Papers.arxiv_2410_17595.rotEllipseX2s`
- `Papers.arxiv_2410_17595.rotEllipse_eq_fourier`,
  `Papers.arxiv_2410_17595.fourier_integral_rotEllipse_fst_cos`,
  `Papers.arxiv_2410_17595.fourier_integral_rotEllipse_fst_sin`,
  `Papers.arxiv_2410_17595.fourier_integral_rotEllipse_snd_cos`,
  `Papers.arxiv_2410_17595.fourier_integral_rotEllipse_snd_sin`
- `Papers.arxiv_2410_17595.half_sqrt_plus_eq`, `Papers.arxiv_2410_17595.half_sqrt_minus_eq`,
  `Papers.arxiv_2410_17595.recover_axes_of_le`,
  `Papers.arxiv_2410_17595.recover_axes_swapped_of_le`
- `Papers.arxiv_2410_17595.arctan_add_shift`, `Papers.arxiv_2410_17595.arctan_sub_shift`,
  `Papers.arxiv_2410_17595.arctan2_add_shift`, `Papers.arxiv_2410_17595.arctan2_sub_shift`,
  `Papers.arxiv_2410_17595.recover_angles_arctan2`

## Source correspondence

- `\label{app:ellipse}`, `\label{fig:rotated_ellipse}`: `rotEllipse`, `rotEllipse_cartesian_sq`,
  `epsPlus`, `epsMinus`, `rotEllipseX1c`, `rotEllipseX1s`, `rotEllipseX2c`, `rotEllipseX2s`,
  `rotEllipse_eq_fourier`, `half_sqrt_plus_eq`, `half_sqrt_minus_eq`, `recover_axes_of_le`,
  `recover_axes_swapped_of_le`, `tan_add_shift`, `tan_sub_shift`, `arctan_add_shift`,
  `arctan_sub_shift`, `arctan2_add_shift`, `arctan2_sub_shift`, `recover_angles_arctan2`

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2410_17595

section EllipseRepresentations

/-- Centered rotated ellipse $(X^1(\vartheta), X^2(\vartheta))$ in the $(X^1, X^2)$-plane with
semi-axes $a, b$, clockwise rotation angle $\Gamma_e$, and phase shift $\vartheta_0$:
$X^1(\vartheta) = \cos(\Gamma_e) a \cos(\vartheta + \vartheta_0)
  + \sin(\Gamma_e) b \sin(\vartheta + \vartheta_0)$,
$X^2(\vartheta) = -\sin(\Gamma_e) a \cos(\vartheta + \vartheta_0)
  + \cos(\Gamma_e) b \sin(\vartheta + \vartheta_0)$. -/
noncomputable def rotEllipse (a b Γₑ ϑ₀ ϑ : ℝ) : ℝ × ℝ :=
  (Real.cos Γₑ * a * Real.cos (ϑ + ϑ₀) + Real.sin Γₑ * b * Real.sin (ϑ + ϑ₀),
    -Real.sin Γₑ * a * Real.cos (ϑ + ϑ₀) + Real.cos Γₑ * b * Real.sin (ϑ + ϑ₀))

/-- Definitional unfolding of `rotEllipse`. -/
lemma rotEllipse_def (a b Γₑ ϑ₀ ϑ : ℝ) :
    rotEllipse a b Γₑ ϑ₀ ϑ =
      (Real.cos Γₑ * a * Real.cos (ϑ + ϑ₀) + Real.sin Γₑ * b * Real.sin (ϑ + ϑ₀),
        -Real.sin Γₑ * a * Real.cos (ϑ + ϑ₀) + Real.cos Γₑ * b * Real.sin (ϑ + ϑ₀)) := by
  rfl

/-- First coordinate $X^1(\vartheta)$ of `rotEllipse`. -/
@[simp]
lemma rotEllipse_fst (a b Γₑ ϑ₀ ϑ : ℝ) :
    (rotEllipse a b Γₑ ϑ₀ ϑ).1 =
      Real.cos Γₑ * a * Real.cos (ϑ + ϑ₀) + Real.sin Γₑ * b * Real.sin (ϑ + ϑ₀) := by
  rfl

/-- Second coordinate $X^2(\vartheta)$ of `rotEllipse`. -/
@[simp]
lemma rotEllipse_snd (a b Γₑ ϑ₀ ϑ : ℝ) :
    (rotEllipse a b Γₑ ϑ₀ ϑ).2 =
      -Real.sin Γₑ * a * Real.cos (ϑ + ϑ₀) + Real.cos Γₑ * b * Real.sin (ϑ + ϑ₀) := by
  rfl

/-- `rotEllipse a b Γₑ ϑ₀` is $2\pi$-periodic in $\vartheta$. -/
theorem rotEllipse_periodic (a b Γₑ ϑ₀ : ℝ) :
    Function.Periodic (rotEllipse a b Γₑ ϑ₀) (2 * Real.pi) := by
  intro ϑ
  ext
  · simp [add_right_comm, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · simp [add_right_comm, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- At $\vartheta = -\vartheta_0$, `rotEllipse` lies at $(a \cos \Gamma_e, -a \sin \Gamma_e)$ along
the axis rotated clockwise by $\Gamma_e$ from the positive $X^1$-axis. -/
theorem rotEllipse_neg_shift_eval (a b Γₑ ϑ₀ : ℝ) :
    rotEllipse a b Γₑ ϑ₀ (-ϑ₀) = (a * Real.cos Γₑ, -a * Real.sin Γₑ) := by
  ext <;> simp [mul_comm]

/-- In body-aligned coordinates rotated clockwise by $\Gamma_e$, `rotEllipse` satisfies the
canonical ellipse equation $(u / a)^2 + (v / b)^2 = 1$ for $a \neq 0$ and $b \neq 0$. -/
theorem rotEllipse_cartesian_sq {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (Γₑ ϑ₀ ϑ : ℝ) :
    let u := Real.cos Γₑ * (rotEllipse a b Γₑ ϑ₀ ϑ).1 - Real.sin Γₑ * (rotEllipse a b Γₑ ϑ₀ ϑ).2
    let v := Real.sin Γₑ * (rotEllipse a b Γₑ ϑ₀ ϑ).1 + Real.cos Γₑ * (rotEllipse a b Γₑ ϑ₀ ϑ).2
    (u / a) ^ 2 + (v / b) ^ 2 = 1 := by
  dsimp only
  simp only [rotEllipse_fst, rotEllipse_snd]
  have hu :
      Real.cos Γₑ *
          (Real.cos Γₑ * a * Real.cos (ϑ + ϑ₀) + Real.sin Γₑ * b * Real.sin (ϑ + ϑ₀)) -
        Real.sin Γₑ *
          (-Real.sin Γₑ * a * Real.cos (ϑ + ϑ₀) + Real.cos Γₑ * b * Real.sin (ϑ + ϑ₀)) =
        a * Real.cos (ϑ + ϑ₀) := by
    calc
      _ = (Real.cos Γₑ ^ 2 + Real.sin Γₑ ^ 2) * (a * Real.cos (ϑ + ϑ₀)) := by ring
      _ = a * Real.cos (ϑ + ϑ₀) := by rw [Real.cos_sq_add_sin_sq, one_mul]
  have hv :
      Real.sin Γₑ *
          (Real.cos Γₑ * a * Real.cos (ϑ + ϑ₀) + Real.sin Γₑ * b * Real.sin (ϑ + ϑ₀)) +
        Real.cos Γₑ *
          (-Real.sin Γₑ * a * Real.cos (ϑ + ϑ₀) + Real.cos Γₑ * b * Real.sin (ϑ + ϑ₀)) =
        b * Real.sin (ϑ + ϑ₀) := by
    calc
      _ = (Real.cos Γₑ ^ 2 + Real.sin Γₑ ^ 2) * (b * Real.sin (ϑ + ϑ₀)) := by ring
      _ = b * Real.sin (ϑ + ϑ₀) := by rw [Real.cos_sq_add_sin_sq, one_mul]
  rw [hu, hv, mul_div_cancel_left₀ _ ha, mul_div_cancel_left₀ _ hb, Real.cos_sq_add_sin_sq]

/-- Half-sum semi-axis parameter $\varepsilon^+ = (a + b) / 2$. -/
noncomputable def epsPlus (a b : ℝ) : ℝ :=
  (a + b) / 2

/-- Definitional unfolding of `epsPlus`. -/
lemma epsPlus_def (a b : ℝ) : epsPlus a b = (a + b) / 2 := by
  rfl

/-- Half-difference semi-axis parameter $\varepsilon^- = (a - b) / 2$. -/
noncomputable def epsMinus (a b : ℝ) : ℝ :=
  (a - b) / 2

/-- Definitional unfolding of `epsMinus`. -/
lemma epsMinus_def (a b : ℝ) : epsMinus a b = (a - b) / 2 := by
  rfl

/-- Algebraic reconstruction $a = \varepsilon^+ + \varepsilon^-$. -/
theorem epsPlus_add_epsMinus (a b : ℝ) : epsPlus a b + epsMinus a b = a := by
  rw [epsPlus_def, epsMinus_def]
  ring

/-- Algebraic reconstruction $b = \varepsilon^+ - \varepsilon^-$. -/
theorem epsPlus_sub_epsMinus (a b : ℝ) : epsPlus a b - epsMinus a b = b := by
  rw [epsPlus_def, epsMinus_def]
  ring

/-- First-harmonic cosine coefficient $x^1_c$ of `rotEllipse`. -/
noncomputable def rotEllipseX1c (a b Γₑ ϑ₀ : ℝ) : ℝ :=
  epsPlus a b * Real.cos (Γₑ - ϑ₀) + epsMinus a b * Real.cos (Γₑ + ϑ₀)

/-- Definitional unfolding of `rotEllipseX1c`. -/
lemma rotEllipseX1c_def (a b Γₑ ϑ₀ : ℝ) :
    rotEllipseX1c a b Γₑ ϑ₀ =
      epsPlus a b * Real.cos (Γₑ - ϑ₀) + epsMinus a b * Real.cos (Γₑ + ϑ₀) := by
  rfl

/-- First-harmonic sine coefficient $x^1_s$ of `rotEllipse`. -/
noncomputable def rotEllipseX1s (a b Γₑ ϑ₀ : ℝ) : ℝ :=
  epsPlus a b * Real.sin (Γₑ - ϑ₀) - epsMinus a b * Real.sin (Γₑ + ϑ₀)

/-- Definitional unfolding of `rotEllipseX1s`. -/
lemma rotEllipseX1s_def (a b Γₑ ϑ₀ : ℝ) :
    rotEllipseX1s a b Γₑ ϑ₀ =
      epsPlus a b * Real.sin (Γₑ - ϑ₀) - epsMinus a b * Real.sin (Γₑ + ϑ₀) := by
  rfl

/-- Second-coordinate cosine coefficient $x^2_c$ of `rotEllipse`. -/
noncomputable def rotEllipseX2c (a b Γₑ ϑ₀ : ℝ) : ℝ :=
  -epsPlus a b * Real.sin (Γₑ - ϑ₀) - epsMinus a b * Real.sin (Γₑ + ϑ₀)

/-- Definitional unfolding of `rotEllipseX2c`. -/
lemma rotEllipseX2c_def (a b Γₑ ϑ₀ : ℝ) :
    rotEllipseX2c a b Γₑ ϑ₀ =
      -epsPlus a b * Real.sin (Γₑ - ϑ₀) - epsMinus a b * Real.sin (Γₑ + ϑ₀) := by
  rfl

/-- Second-coordinate sine coefficient $x^2_s$ of `rotEllipse`. -/
noncomputable def rotEllipseX2s (a b Γₑ ϑ₀ : ℝ) : ℝ :=
  epsPlus a b * Real.cos (Γₑ - ϑ₀) - epsMinus a b * Real.cos (Γₑ + ϑ₀)

/-- Definitional unfolding of `rotEllipseX2s`. -/
lemma rotEllipseX2s_def (a b Γₑ ϑ₀ : ℝ) :
    rotEllipseX2s a b Γₑ ϑ₀ =
      epsPlus a b * Real.cos (Γₑ - ϑ₀) - epsMinus a b * Real.cos (Γₑ + ϑ₀) := by
  rfl

/-- Exact equivalence between $X^1(\vartheta)$ and its first-harmonic Fourier expansion
$x^1_c \cos \vartheta + x^1_s \sin \vartheta$ for all real parameters. -/
theorem rotEllipse_fst_eq_fourier (a b Γₑ ϑ₀ ϑ : ℝ) :
    (rotEllipse a b Γₑ ϑ₀ ϑ).1 =
      rotEllipseX1c a b Γₑ ϑ₀ * Real.cos ϑ + rotEllipseX1s a b Γₑ ϑ₀ * Real.sin ϑ := by
  rw [rotEllipse_fst, rotEllipseX1c_def, rotEllipseX1s_def, epsPlus_def, epsMinus_def,
    Real.cos_add, Real.sin_add, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
  ring

/-- Exact equivalence between $X^2(\vartheta)$ and its first-harmonic Fourier expansion
$x^2_c \cos \vartheta + x^2_s \sin \vartheta$ for all real parameters. -/
theorem rotEllipse_snd_eq_fourier (a b Γₑ ϑ₀ ϑ : ℝ) :
    (rotEllipse a b Γₑ ϑ₀ ϑ).2 =
      rotEllipseX2c a b Γₑ ϑ₀ * Real.cos ϑ + rotEllipseX2s a b Γₑ ϑ₀ * Real.sin ϑ := by
  rw [rotEllipse_snd, rotEllipseX2c_def, rotEllipseX2s_def, epsPlus_def, epsMinus_def,
    Real.cos_add, Real.sin_add, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
  ring

/-- Equivalence of the geometric and first-harmonic Fourier representations of `rotEllipse`. -/
theorem rotEllipse_eq_fourier (a b Γₑ ϑ₀ ϑ : ℝ) :
    rotEllipse a b Γₑ ϑ₀ ϑ =
      (rotEllipseX1c a b Γₑ ϑ₀ * Real.cos ϑ + rotEllipseX1s a b Γₑ ϑ₀ * Real.sin ϑ,
        rotEllipseX2c a b Γₑ ϑ₀ * Real.cos ϑ + rotEllipseX2s a b Γₑ ϑ₀ * Real.sin ϑ) :=
  Prod.ext (rotEllipse_fst_eq_fourier a b Γₑ ϑ₀ ϑ) (rotEllipse_snd_eq_fourier a b Γₑ ϑ₀ ϑ)

private lemma integral_cos_sq_zero_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) = Real.pi := by
  rw [integral_cos_sq]
  simp

private lemma integral_sin_sq_zero_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2) = Real.pi := by
  rw [integral_sin_sq]
  simp

private lemma integral_cos_mul_sin_zero_two_pi :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ) = 0 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2 / 2) (Real.cos θ * Real.sin θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
      simpa [pow_two] using
        ((Real.hasDerivAt_sin θ).fun_mul (Real.hasDerivAt_sin θ)).congr_deriv (by ring)
    exact (h1.div_const 2).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.mul Real.continuous_sin).intervalIntegrable
      (μ := MeasureTheory.volume) 0 (2 * Real.pi))]
  simp

private lemma integral_fourier_mode_mul_cos (c s : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (c * Real.cos θ + s * Real.sin θ) * Real.cos θ) =
      Real.pi * c := by
  have hrew : (fun θ : ℝ ↦ (c * Real.cos θ + s * Real.sin θ) * Real.cos θ) =
      fun θ : ℝ ↦ c * Real.cos θ ^ 2 + s * (Real.cos θ * Real.sin θ) := by
    ext θ
    ring
  have h0 : IntervalIntegrable (fun θ : ℝ ↦ c * Real.cos θ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ s * (Real.cos θ * Real.sin θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  rw [hrew, intervalIntegral.integral_add h0 h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq_zero_two_pi,
    integral_cos_mul_sin_zero_two_pi]
  ring

private lemma integral_fourier_mode_mul_sin (c s : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (c * Real.cos θ + s * Real.sin θ) * Real.sin θ) =
      Real.pi * s := by
  have hrew : (fun θ : ℝ ↦ (c * Real.cos θ + s * Real.sin θ) * Real.sin θ) =
      fun θ : ℝ ↦ c * (Real.cos θ * Real.sin θ) + s * Real.sin θ ^ 2 := by
    ext θ
    ring
  have h0 : IntervalIntegrable (fun θ : ℝ ↦ c * (Real.cos θ * Real.sin θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ s * Real.sin θ ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  rw [hrew, intervalIntegral.integral_add h0 h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_mul_sin_zero_two_pi,
    integral_sin_sq_zero_two_pi]
  ring

/-- Extraction of $x^1_c$ by integrating $X^1(\theta) \cos \theta$ over $[0, 2\pi]$. -/
theorem fourier_integral_rotEllipse_fst_cos (a b Γₑ ϑ₀ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (rotEllipse a b Γₑ ϑ₀ θ).1 * Real.cos θ) =
      Real.pi * rotEllipseX1c a b Γₑ ϑ₀ := by
  simp_rw [rotEllipse_fst_eq_fourier]
  exact integral_fourier_mode_mul_cos _ _

/-- Extraction of $x^1_s$ by integrating $X^1(\theta) \sin \theta$ over $[0, 2\pi]$. -/
theorem fourier_integral_rotEllipse_fst_sin (a b Γₑ ϑ₀ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (rotEllipse a b Γₑ ϑ₀ θ).1 * Real.sin θ) =
      Real.pi * rotEllipseX1s a b Γₑ ϑ₀ := by
  simp_rw [rotEllipse_fst_eq_fourier]
  exact integral_fourier_mode_mul_sin _ _

/-- Extraction of $x^2_c$ by integrating $X^2(\theta) \cos \theta$ over $[0, 2\pi]$. -/
theorem fourier_integral_rotEllipse_snd_cos (a b Γₑ ϑ₀ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (rotEllipse a b Γₑ ϑ₀ θ).2 * Real.cos θ) =
      Real.pi * rotEllipseX2c a b Γₑ ϑ₀ := by
  simp_rw [rotEllipse_snd_eq_fourier]
  exact integral_fourier_mode_mul_cos _ _

/-- Extraction of $x^2_s$ by integrating $X^2(\theta) \sin \theta$ over $[0, 2\pi]$. -/
theorem fourier_integral_rotEllipse_snd_sin (a b Γₑ ϑ₀ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (rotEllipse a b Γₑ ϑ₀ θ).2 * Real.sin θ) =
      Real.pi * rotEllipseX2s a b Γₑ ϑ₀ := by
  simp_rw [rotEllipse_snd_eq_fourier]
  exact integral_fourier_mode_mul_sin _ _

end EllipseRepresentations

section SemiAxisRecovery

/-- Pairwise identity $x^1_c + x^2_s = (a + b) \cos(\Gamma_e - \vartheta_0)$. -/
theorem rotEllipse_pair_sum_cos (a b Γₑ ϑ₀ : ℝ) :
    rotEllipseX1c a b Γₑ ϑ₀ + rotEllipseX2s a b Γₑ ϑ₀ = (a + b) * Real.cos (Γₑ - ϑ₀) := by
  rw [rotEllipseX1c_def, rotEllipseX2s_def, epsPlus_def]
  ring

/-- Pairwise identity $x^1_s - x^2_c = (a + b) \sin(\Gamma_e - \vartheta_0)$. -/
theorem rotEllipse_pair_sum_sin (a b Γₑ ϑ₀ : ℝ) :
    rotEllipseX1s a b Γₑ ϑ₀ - rotEllipseX2c a b Γₑ ϑ₀ = (a + b) * Real.sin (Γₑ - ϑ₀) := by
  rw [rotEllipseX1s_def, rotEllipseX2c_def, epsPlus_def]
  ring

/-- Pairwise identity $x^2_s - x^1_c = (b - a) \cos(\Gamma_e + \vartheta_0)$. -/
theorem rotEllipse_pair_diff_cos (a b Γₑ ϑ₀ : ℝ) :
    rotEllipseX2s a b Γₑ ϑ₀ - rotEllipseX1c a b Γₑ ϑ₀ = (b - a) * Real.cos (Γₑ + ϑ₀) := by
  rw [rotEllipseX2s_def, rotEllipseX1c_def, epsMinus_def]
  ring

/-- Pairwise identity $x^1_c - x^2_s = (a - b) \cos(\Gamma_e + \vartheta_0)$. -/
theorem rotEllipse_pair_sub_cos (a b Γₑ ϑ₀ : ℝ) :
    rotEllipseX1c a b Γₑ ϑ₀ - rotEllipseX2s a b Γₑ ϑ₀ = (a - b) * Real.cos (Γₑ + ϑ₀) := by
  rw [rotEllipseX1c_def, rotEllipseX2s_def, epsMinus_def]
  ring

/-- Pairwise identity $x^1_s + x^2_c = (b - a) \sin(\Gamma_e + \vartheta_0)$. -/
theorem rotEllipse_pair_diff_sin (a b Γₑ ϑ₀ : ℝ) :
    rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀ = (b - a) * Real.sin (Γₑ + ϑ₀) := by
  rw [rotEllipseX1s_def, rotEllipseX2c_def, epsMinus_def]
  ring

/-- Sum-of-squares identity $(x^1_c + x^2_s)^2 + (x^1_s - x^2_c)^2 = (a + b)^2$. -/
theorem rotEllipse_pair_sum_sq (a b Γₑ ϑ₀ : ℝ) :
    (rotEllipseX1c a b Γₑ ϑ₀ + rotEllipseX2s a b Γₑ ϑ₀) ^ 2 +
      (rotEllipseX1s a b Γₑ ϑ₀ - rotEllipseX2c a b Γₑ ϑ₀) ^ 2 = (a + b) ^ 2 := by
  rw [rotEllipse_pair_sum_cos, rotEllipse_pair_sum_sin]
  calc
    _ = (a + b) ^ 2 * (Real.cos (Γₑ - ϑ₀) ^ 2 + Real.sin (Γₑ - ϑ₀) ^ 2) := by ring
    _ = (a + b) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Sum-of-squares identity $(x^1_c - x^2_s)^2 + (x^1_s + x^2_c)^2 = (a - b)^2$. -/
theorem rotEllipse_pair_diff_sq (a b Γₑ ϑ₀ : ℝ) :
    (rotEllipseX1c a b Γₑ ϑ₀ - rotEllipseX2s a b Γₑ ϑ₀) ^ 2 +
      (rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀) ^ 2 = (a - b) ^ 2 := by
  rw [rotEllipse_pair_sub_cos, rotEllipse_pair_diff_sin]
  calc
    _ = (a - b) ^ 2 * (Real.cos (Γₑ + ϑ₀) ^ 2 + Real.sin (Γₑ + ϑ₀) ^ 2) := by ring
    _ = (a - b) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Exact square-root formula for $|\varepsilon^+|$:
$\frac{1}{2}\sqrt{(x^1_c + x^2_s)^2 + (x^1_s - x^2_c)^2} = |(a + b) / 2|$. -/
theorem half_sqrt_plus_eq (a b Γₑ ϑ₀ : ℝ) :
    (1 / 2 : ℝ) *
      Real.sqrt ((rotEllipseX1c a b Γₑ ϑ₀ + rotEllipseX2s a b Γₑ ϑ₀) ^ 2 +
        (rotEllipseX1s a b Γₑ ϑ₀ - rotEllipseX2c a b Γₑ ϑ₀) ^ 2) = |(a + b) / 2| := by
  rw [rotEllipse_pair_sum_sq, Real.sqrt_sq_eq_abs, abs_div, abs_two]
  ring

/-- Exact square-root formula for $|\varepsilon^-|$:
$\frac{1}{2}\sqrt{(x^1_c - x^2_s)^2 + (x^1_s + x^2_c)^2} = |(a - b) / 2|$. -/
theorem half_sqrt_minus_eq (a b Γₑ ϑ₀ : ℝ) :
    (1 / 2 : ℝ) *
      Real.sqrt ((rotEllipseX1c a b Γₑ ϑ₀ - rotEllipseX2s a b Γₑ ϑ₀) ^ 2 +
        (rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀) ^ 2) = |(a - b) / 2| := by
  rw [rotEllipse_pair_diff_sq, Real.sqrt_sq_eq_abs, abs_div, abs_two]
  ring

/-- When $0 \le a + b$, the plus square-root formula recovers $\varepsilon^+ = (a + b)/2$. -/
theorem half_sqrt_plus_eq_epsPlus {a b : ℝ} (hab : 0 ≤ a + b) (Γₑ ϑ₀ : ℝ) :
    (1 / 2 : ℝ) *
      Real.sqrt ((rotEllipseX1c a b Γₑ ϑ₀ + rotEllipseX2s a b Γₑ ϑ₀) ^ 2 +
        (rotEllipseX1s a b Γₑ ϑ₀ - rotEllipseX2c a b Γₑ ϑ₀) ^ 2) = epsPlus a b := by
  rw [half_sqrt_plus_eq, abs_of_nonneg (by linarith), epsPlus_def]

/-- When $b \le a$, the minus square-root formula recovers $\varepsilon^- = (a - b)/2$. -/
theorem half_sqrt_minus_eq_epsMinus_of_le {a b : ℝ} (hba : b ≤ a) (Γₑ ϑ₀ : ℝ) :
    (1 / 2 : ℝ) *
      Real.sqrt ((rotEllipseX1c a b Γₑ ϑ₀ - rotEllipseX2s a b Γₑ ϑ₀) ^ 2 +
        (rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀) ^ 2) = epsMinus a b := by
  rw [half_sqrt_minus_eq, abs_of_nonneg (by linarith), epsMinus_def]

/-- When $a \le b$, the minus square-root formula evaluates to $-\varepsilon^- = (b - a)/2$. -/
theorem half_sqrt_minus_eq_neg_epsMinus_of_le {a b : ℝ} (hab : a ≤ b) (Γₑ ϑ₀ : ℝ) :
    (1 / 2 : ℝ) *
      Real.sqrt ((rotEllipseX1c a b Γₑ ϑ₀ - rotEllipseX2s a b Γₑ ϑ₀) ^ 2 +
        (rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀) ^ 2) = -epsMinus a b := by
  rw [half_sqrt_minus_eq, abs_of_nonpos (by linarith), epsMinus_def]

/-- When $0 \le a + b$ and $b \le a$, the nonnegative square-root formulas
$\varepsilon^{(\pm)}_{\mathrm{rec}} = \frac{1}{2}\sqrt{(x^1_c \pm x^2_s)^2 + (x^1_s \mp x^2_c)^2}$
recover $a$ and $b$ in order via $\varepsilon^+_{\mathrm{rec}} \pm \varepsilon^-_{\mathrm{rec}}$. -/
theorem recover_axes_of_le {a b : ℝ} (hsum : 0 ≤ a + b) (hba : b ≤ a) (Γₑ ϑ₀ : ℝ) :
    let epsPlusRec :=
      (1 / 2 : ℝ) *
        Real.sqrt ((rotEllipseX1c a b Γₑ ϑ₀ + rotEllipseX2s a b Γₑ ϑ₀) ^ 2 +
          (rotEllipseX1s a b Γₑ ϑ₀ - rotEllipseX2c a b Γₑ ϑ₀) ^ 2)
    let epsMinusRec :=
      (1 / 2 : ℝ) *
        Real.sqrt ((rotEllipseX1c a b Γₑ ϑ₀ - rotEllipseX2s a b Γₑ ϑ₀) ^ 2 +
          (rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀) ^ 2)
    epsPlusRec + epsMinusRec = a ∧ epsPlusRec - epsMinusRec = b := by
  dsimp only
  rw [half_sqrt_plus_eq_epsPlus hsum, half_sqrt_minus_eq_epsMinus_of_le hba]
  exact ⟨epsPlus_add_epsMinus a b, epsPlus_sub_epsMinus a b⟩

/-- When $0 \le a + b$ and $a \le b$ (minor radius $a \le b$ major radius), the nonnegative
square-root formulas $\varepsilon^+_{\mathrm{rec}} \pm \varepsilon^-_{\mathrm{rec}}$ return the
swapped pair $(b, a)$. -/
theorem recover_axes_swapped_of_le {a b : ℝ} (hsum : 0 ≤ a + b) (hab : a ≤ b) (Γₑ ϑ₀ : ℝ) :
    let epsPlusRec :=
      (1 / 2 : ℝ) *
        Real.sqrt ((rotEllipseX1c a b Γₑ ϑ₀ + rotEllipseX2s a b Γₑ ϑ₀) ^ 2 +
          (rotEllipseX1s a b Γₑ ϑ₀ - rotEllipseX2c a b Γₑ ϑ₀) ^ 2)
    let epsMinusRec :=
      (1 / 2 : ℝ) *
        Real.sqrt ((rotEllipseX1c a b Γₑ ϑ₀ - rotEllipseX2s a b Γₑ ϑ₀) ^ 2 +
          (rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀) ^ 2)
    epsPlusRec + epsMinusRec = b ∧ epsPlusRec - epsMinusRec = a := by
  dsimp only
  rw [half_sqrt_plus_eq_epsPlus hsum, half_sqrt_minus_eq_neg_epsMinus_of_le hab,
    epsPlus_def, epsMinus_def]
  constructor <;> ring

end SemiAxisRecovery

section AngleRecovery

/-- Tangent ratio $(x^1_s + x^2_c) / (x^2_s - x^1_c) = \tan(\Gamma_e + \vartheta_0)$ for
$a \neq b$ and $\cos(\Gamma_e + \vartheta_0) \neq 0$. -/
theorem tan_add_shift {a b Γₑ ϑ₀ : ℝ} (hab : a ≠ b) (hcos : Real.cos (Γₑ + ϑ₀) ≠ 0) :
    (rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀) /
      (rotEllipseX2s a b Γₑ ϑ₀ - rotEllipseX1c a b Γₑ ϑ₀) = Real.tan (Γₑ + ϑ₀) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hden : rotEllipseX2s a b Γₑ ϑ₀ - rotEllipseX1c a b Γₑ ϑ₀ ≠ 0 := by
    rw [rotEllipse_pair_diff_cos]
    exact mul_ne_zero hba hcos
  rw [div_eq_iff hden, Real.tan_eq_sin_div_cos, rotEllipse_pair_diff_sin, rotEllipse_pair_diff_cos]
  field_simp [hcos]

/-- Tangent ratio $(x^1_s - x^2_c) / (x^2_s + x^1_c) = \tan(\Gamma_e - \vartheta_0)$ for
$a + b \neq 0$ and $\cos(\Gamma_e - \vartheta_0) \neq 0$. -/
theorem tan_sub_shift {a b Γₑ ϑ₀ : ℝ} (hab : a + b ≠ 0) (hcos : Real.cos (Γₑ - ϑ₀) ≠ 0) :
    (rotEllipseX1s a b Γₑ ϑ₀ - rotEllipseX2c a b Γₑ ϑ₀) /
      (rotEllipseX2s a b Γₑ ϑ₀ + rotEllipseX1c a b Γₑ ϑ₀) = Real.tan (Γₑ - ϑ₀) := by
  have hden : rotEllipseX2s a b Γₑ ϑ₀ + rotEllipseX1c a b Γₑ ϑ₀ ≠ 0 := by
    rw [add_comm, rotEllipse_pair_sum_cos]
    exact mul_ne_zero hab hcos
  rw [div_eq_iff hden, Real.tan_eq_sin_div_cos, add_comm (rotEllipseX2s a b Γₑ ϑ₀),
    rotEllipse_pair_sum_sin, rotEllipse_pair_sum_cos]
  field_simp [hcos]

/-- Principal-branch `Real.arctan` recovery of $\Gamma_e + \vartheta_0$ when $a \neq b$ and
$\Gamma_e + \vartheta_0 \in (-\pi/2, \pi/2)$. -/
theorem arctan_add_shift {a b Γₑ ϑ₀ : ℝ} (hab : a ≠ b)
    (hlo : -(Real.pi / 2) < Γₑ + ϑ₀) (hhi : Γₑ + ϑ₀ < Real.pi / 2) :
    Real.arctan
      ((rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀) /
        (rotEllipseX2s a b Γₑ ϑ₀ - rotEllipseX1c a b Γₑ ϑ₀)) = Γₑ + ϑ₀ := by
  have hcos : Real.cos (Γₑ + ϑ₀) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩).ne'
  rw [tan_add_shift hab hcos, Real.arctan_tan hlo hhi]

/-- Principal-branch `Real.arctan` recovery of $\Gamma_e - \vartheta_0$ when $a + b \neq 0$ and
$\Gamma_e - \vartheta_0 \in (-\pi/2, \pi/2)$. -/
theorem arctan_sub_shift {a b Γₑ ϑ₀ : ℝ} (hab : a + b ≠ 0)
    (hlo : -(Real.pi / 2) < Γₑ - ϑ₀) (hhi : Γₑ - ϑ₀ < Real.pi / 2) :
    Real.arctan
      ((rotEllipseX1s a b Γₑ ϑ₀ - rotEllipseX2c a b Γₑ ϑ₀) /
        (rotEllipseX2s a b Γₑ ϑ₀ + rotEllipseX1c a b Γₑ ϑ₀)) = Γₑ - ϑ₀ := by
  have hcos : Real.cos (Γₑ - ϑ₀) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩).ne'
  rw [tan_sub_shift hab hcos, Real.arctan_tan hlo hhi]

/-- Principal-branch recovery of $\Gamma_e$, $\vartheta_0$, and $\vartheta_0 - \Gamma_e$ via
`Real.arctan` when $a \neq b$, $a + b \neq 0$, and $\Gamma_e \pm \vartheta_0 \in (-\pi/2, \pi/2)$.
-/
theorem recover_angles_arctan {a b Γₑ ϑ₀ : ℝ} (hab : a ≠ b) (hsum : a + b ≠ 0)
    (hadd_lo : -(Real.pi / 2) < Γₑ + ϑ₀) (hadd_hi : Γₑ + ϑ₀ < Real.pi / 2)
    (hsub_lo : -(Real.pi / 2) < Γₑ - ϑ₀) (hsub_hi : Γₑ - ϑ₀ < Real.pi / 2) :
    let alphaPlus := Real.arctan
      ((rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀) /
        (rotEllipseX2s a b Γₑ ϑ₀ - rotEllipseX1c a b Γₑ ϑ₀))
    let alphaMinus := Real.arctan
      ((rotEllipseX1s a b Γₑ ϑ₀ - rotEllipseX2c a b Γₑ ϑ₀) /
        (rotEllipseX2s a b Γₑ ϑ₀ + rotEllipseX1c a b Γₑ ϑ₀))
    (alphaPlus + alphaMinus) / 2 = Γₑ ∧
      (alphaPlus - alphaMinus) / 2 = ϑ₀ ∧ -alphaMinus = ϑ₀ - Γₑ := by
  dsimp only
  rw [arctan_add_shift hab hadd_lo hadd_hi, arctan_sub_shift hsum hsub_lo hsub_hi]
  refine ⟨by ring, by ring, by ring⟩

/-- Four-quadrant `Real.arctan2` recovery of $\Gamma_e + \vartheta_0$ on $(-\pi, \pi]$ when
$a < b$. -/
theorem arctan2_add_shift {a b Γₑ ϑ₀ : ℝ} (hab : a < b)
    (hmem : Γₑ + ϑ₀ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Real.arctan2
      (rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀)
      (rotEllipseX2s a b Γₑ ϑ₀ - rotEllipseX1c a b Γₑ ϑ₀) = Γₑ + ϑ₀ := by
  rw [rotEllipse_pair_diff_sin, rotEllipse_pair_diff_cos]
  exact Real.arctan2_mul_sin_cos (sub_pos.mpr hab) hmem

/-- Four-quadrant `Real.arctan2` recovery of $\Gamma_e - \vartheta_0$ on $(-\pi, \pi]$ when
$0 < a + b$. -/
theorem arctan2_sub_shift {a b Γₑ ϑ₀ : ℝ} (hab : 0 < a + b)
    (hmem : Γₑ - ϑ₀ ∈ Set.Ioc (-Real.pi) Real.pi) :
    Real.arctan2
      (rotEllipseX1s a b Γₑ ϑ₀ - rotEllipseX2c a b Γₑ ϑ₀)
      (rotEllipseX2s a b Γₑ ϑ₀ + rotEllipseX1c a b Γₑ ϑ₀) = Γₑ - ϑ₀ := by
  rw [add_comm (rotEllipseX2s a b Γₑ ϑ₀), rotEllipse_pair_sum_sin, rotEllipse_pair_sum_cos]
  exact Real.arctan2_mul_sin_cos hab hmem

/-- Full four-quadrant recovery of $\Gamma_e + \vartheta_0$, $\Gamma_e - \vartheta_0$,
$\Gamma_e$, $\vartheta_0$, and the untwisting angle $\vartheta_0 - \Gamma_e$ via `Real.arctan2`
on $(-\pi, \pi]$ when $a < b$ and $0 < a + b$. -/
theorem recover_angles_arctan2 {a b Γₑ ϑ₀ : ℝ} (hab : a < b) (hsum : 0 < a + b)
    (hadd : Γₑ + ϑ₀ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hsub : Γₑ - ϑ₀ ∈ Set.Ioc (-Real.pi) Real.pi) :
    let alphaPlus := Real.arctan2
      (rotEllipseX1s a b Γₑ ϑ₀ + rotEllipseX2c a b Γₑ ϑ₀)
      (rotEllipseX2s a b Γₑ ϑ₀ - rotEllipseX1c a b Γₑ ϑ₀)
    let alphaMinus := Real.arctan2
      (rotEllipseX1s a b Γₑ ϑ₀ - rotEllipseX2c a b Γₑ ϑ₀)
      (rotEllipseX2s a b Γₑ ϑ₀ + rotEllipseX1c a b Γₑ ϑ₀)
    alphaPlus = Γₑ + ϑ₀ ∧ alphaMinus = Γₑ - ϑ₀ ∧
      (alphaPlus + alphaMinus) / 2 = Γₑ ∧
      (alphaPlus - alphaMinus) / 2 = ϑ₀ ∧ -alphaMinus = ϑ₀ - Γₑ := by
  dsimp only
  rw [arctan2_add_shift hab hadd, arctan2_sub_shift hsum hsub]
  refine ⟨rfl, rfl, by ring, by ring, by ring⟩

end AngleRecovery

end Papers.arxiv_2410_17595
