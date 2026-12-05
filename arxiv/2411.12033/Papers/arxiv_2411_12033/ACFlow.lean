module

/- Source paper attribution (adapted work):
   Title: GO Competition Challenge 3: Problem, Solvers, and Solution Analysis
   Authors: Jesse T. Holzer, Stephen Elbert, Hans Mittelmann, Richard O'Neill, HyungSeon Oh
   Source: https://arxiv.org/abs/2411.12033 (arXiv:2411.12033, 2024-11-18)
   Copyright (c) 2024 the authors, retained under CC BY 4.0.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Distributed without warranties (CC BY 4.0 Section 5).
   This Lean 4 module is an AI-generated adapted formalization derived from the source paper.
   No endorsement by the original authors or licensors is implied. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# AC Power Flow Coordinates, Branch Flow Map, and Shunt Withdrawals

Formalization of the complex-coordinate voltage and transformer winding-ratio parameterization,
the AC branch complex power-flow function, and discrete-step shunt withdrawal power in
AC optimal power flow (`arXiv:2411.12033`, Sections "State variables and complex coordinates" and
"AC power flow and balance").

## Main declarations

- **Polar complex coordinates**: `Papers.arxiv_2411_12033.polarComplex`,
  `Papers.arxiv_2411_12033.polarComplex_def`, `Papers.arxiv_2411_12033.polarComplex_re`,
  `Papers.arxiv_2411_12033.polarComplex_im`, `Papers.arxiv_2411_12033.polarComplex_zero_left`,
  `Papers.arxiv_2411_12033.polarComplex_zero_angle`,
  `Papers.arxiv_2411_12033.normSq_polarComplex`, `Papers.arxiv_2411_12033.norm_polarComplex`,
  `Papers.arxiv_2411_12033.norm_polarComplex_of_nonneg`,
  `Papers.arxiv_2411_12033.polarComplex_mul`, `Papers.arxiv_2411_12033.polarComplex_shift`,
  `Papers.arxiv_2411_12033.polarComplex_ne_zero`,
  `Papers.arxiv_2411_12033.polarComplex_inv_of_ne_zero`,
  `Papers.arxiv_2411_12033.polarComplex_div_of_ne_zero`.
- **AC branch complex power flow**: `Papers.arxiv_2411_12033.acBranchFlow`,
  `Papers.arxiv_2411_12033.acBranchFlow_def`, `Papers.arxiv_2411_12033.acBranchFlow_zero_left`,
  `Papers.arxiv_2411_12033.acBranchFlow_zero_admittance`,
  `Papers.arxiv_2411_12033.acBranchFlow_self`,
  `Papers.arxiv_2411_12033.acBranchFlow_phase_shift_invariant`,
  `Papers.arxiv_2411_12033.acBranchFlow_re_eq`, `Papers.arxiv_2411_12033.acBranchFlow_im_eq`,
  `Papers.arxiv_2411_12033.acBranchFlow_polar_re_eq`,
  `Papers.arxiv_2411_12033.acBranchFlow_polar_im_eq`,
  `Papers.arxiv_2411_12033.acBranchFlow_loss_re_eq`,
  `Papers.arxiv_2411_12033.acBranchFlow_loss_re_nonneg`.
- **Shunt complex power withdrawal**: `Papers.arxiv_2411_12033.shuntPower`,
  `Papers.arxiv_2411_12033.shuntPower_def`, `Papers.arxiv_2411_12033.shuntPower_zero_step`,
  `Papers.arxiv_2411_12033.shuntPower_re_eq`, `Papers.arxiv_2411_12033.shuntPower_im_eq`,
  `Papers.arxiv_2411_12033.shuntPower_re_nonneg`.
- **Non-degenerate branch witnesses**:
  `Papers.arxiv_2411_12033.inductiveBranch_loss_re_eq_zero`,
  `Papers.arxiv_2411_12033.inductiveBranch_polar_re_eq`,
  `Papers.arxiv_2411_12033.inductiveBranch_nontrivial_witness`,
  `Papers.arxiv_2411_12033.resistivePiBranch_loss_re_pos`,
  `Papers.arxiv_2411_12033.resistivePiBranch_loss_re_pos_witness`.

## Source correspondence

- `main.tex` (`arXiv:2411.12033`):
  - Subsection "State variables and complex coordinates" (complex bus voltage and complex winding
    ratio polar representations): `polarComplex` and polar algebra lemmas.
  - Subsection "AC power flow and balance" (shunt withdrawal power, transformer-scaled voltage
    ratios, AC branch complex flow function, Cartesian/polar decompositions, and branch active
    loss passivity): `shuntPower`, `polarComplex_div_of_ne_zero`, `acBranchFlow`, and branch loss
    and witness results.
-/

@[expose] public section

namespace Papers.arxiv_2411_12033

/-! ### Polar complex coordinates -/

/-- Polar coordinate parameterization `r * (Real.cos θ + Complex.I * Real.sin θ)` on `ℂ`, used
for both bus voltage `w = v ∠ θ` and transformer winding ratio `ν = τ ∠ φ`. -/
noncomputable def polarComplex (r θ : ℝ) : ℂ :=
  (r : ℂ) * (Real.cos θ + Complex.I * Real.sin θ)

/-- Definitional unfolding of `polarComplex`. -/
theorem polarComplex_def (r θ : ℝ) :
    polarComplex r θ = (r : ℂ) * (Real.cos θ + Complex.I * Real.sin θ) := rfl

/-- Real part of `polarComplex r θ`. -/
@[simp]
theorem polarComplex_re (r θ : ℝ) : (polarComplex r θ).re = r * Real.cos θ := by
  simp only [polarComplex, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Imaginary part of `polarComplex r θ`. -/
@[simp]
theorem polarComplex_im (r θ : ℝ) : (polarComplex r θ).im = r * Real.sin θ := by
  simp only [polarComplex, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Zero magnitude yields `0` in polar coordinates. -/
@[simp]
theorem polarComplex_zero_left (θ : ℝ) : polarComplex 0 θ = 0 := by
  simp [polarComplex]

/-- Zero phase angle reduces `polarComplex r 0` to the real scalar `(r : ℂ)`. -/
@[simp]
theorem polarComplex_zero_angle (r : ℝ) : polarComplex r 0 = r := by
  simp [polarComplex]

/-- Squared Euclidean norm of `polarComplex r θ` equals `r ^ 2`. -/
@[simp]
theorem normSq_polarComplex (r θ : ℝ) : Complex.normSq (polarComplex r θ) = r ^ 2 := by
  rw [Complex.normSq_apply, polarComplex_re, polarComplex_im]
  have htrig := Real.cos_sq_add_sin_sq θ
  nlinarith [sq (Real.cos θ), sq (Real.sin θ)]

/-- Norm of `polarComplex r θ` equals `|r|`. -/
@[simp]
theorem norm_polarComplex (r θ : ℝ) : ‖polarComplex r θ‖ = |r| := by
  rw [Complex.norm_def, normSq_polarComplex, Real.sqrt_sq_eq_abs]

/-- Norm of `polarComplex r θ` equals `r` when `0 ≤ r`. -/
@[simp 1100]
theorem norm_polarComplex_of_nonneg {r θ : ℝ} (hr : 0 ≤ r) : ‖polarComplex r θ‖ = r := by
  rw [norm_polarComplex, abs_of_nonneg hr]

/-- Multiplication in polar coordinates multiplies magnitudes and adds angles. -/
theorem polarComplex_mul (r₁ θ₁ r₂ θ₂ : ℝ) :
    polarComplex r₁ θ₁ * polarComplex r₂ θ₂ = polarComplex (r₁ * r₂) (θ₁ + θ₂) := by
  apply Complex.ext
  · simp only [Complex.mul_re, polarComplex_re, polarComplex_im, Real.cos_add]
    ring
  · simp only [Complex.mul_im, polarComplex_re, polarComplex_im, Real.sin_add]
    ring

/-- Shifting the angle of `polarComplex r θ` by `α` multiplies on the left by `polarComplex 1 α`. -/
theorem polarComplex_shift (r θ α : ℝ) :
    polarComplex r (θ + α) = polarComplex 1 α * polarComplex r θ := by
  rw [polarComplex_mul, one_mul, add_comm]

/-- Nonzero magnitude ensures `polarComplex r θ ≠ 0`. -/
theorem polarComplex_ne_zero {r θ : ℝ} (hr : r ≠ 0) : polarComplex r θ ≠ 0 := by
  intro h
  have hsq : r ^ 2 = 0 := by
    simpa [h] using (normSq_polarComplex r θ).symm
  exact hr (sq_eq_zero_iff.mp hsq)

/-- Multiplicative inverse in polar coordinates when the magnitude `τ` is nonzero. -/
theorem polarComplex_inv_of_ne_zero {τ φ : ℝ} (hτ : τ ≠ 0) :
    (polarComplex τ φ)⁻¹ = polarComplex τ⁻¹ (-φ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [polarComplex_mul, mul_inv_cancel₀ hτ, add_neg_cancel, polarComplex_zero_angle,
    Complex.ofReal_one]

/-- Quotient in polar coordinates when the denominator magnitude `τ` is nonzero. -/
theorem polarComplex_div_of_ne_zero {v θ τ φ : ℝ} (hτ : τ ≠ 0) :
    polarComplex v θ / polarComplex τ φ = polarComplex (v / τ) (θ - φ) := by
  rw [div_eq_mul_inv, polarComplex_inv_of_ne_zero hτ, polarComplex_mul, div_eq_mul_inv,
    sub_eq_add_neg]

/-! ### AC branch complex power flow -/

/-- AC branch complex power-flow function at terminal complex voltages `w, w'` with series
admittance `Y` and terminal shunt admittance `Y'`, defined by
`star Y' * (w * star w) + star Y * (w * star (w - w'))`. -/
def acBranchFlow (w w' Y Y' : ℂ) : ℂ :=
  star Y' * (w * star w) + star Y * (w * star (w - w'))

/-- Definitional unfolding of `acBranchFlow`. -/
theorem acBranchFlow_def (w w' Y Y' : ℂ) :
    acBranchFlow w w' Y Y' = star Y' * (w * star w) + star Y * (w * star (w - w')) := rfl

/-- Zero terminal voltage at the originating bus gives zero AC branch flow. -/
@[simp]
theorem acBranchFlow_zero_left (w' Y Y' : ℂ) : acBranchFlow 0 w' Y Y' = 0 := by
  simp [acBranchFlow]

/-- Zero series and terminal shunt admittances give zero AC branch flow. -/
@[simp]
theorem acBranchFlow_zero_admittance (w w' : ℂ) : acBranchFlow w w' 0 0 = 0 := by
  simp [acBranchFlow]

/-- Equal terminal voltages reduce `acBranchFlow` to the terminal shunt power `star Y' * |w|^2`. -/
@[simp]
theorem acBranchFlow_self (w Y Y' : ℂ) :
    acBranchFlow w w Y Y' = star Y' * (Complex.normSq w : ℂ) := by
  simp [acBranchFlow, Complex.mul_conj]

/-- Global voltage-angle gauge invariance of `acBranchFlow` under simultaneous unit-modulus
phase rotation by `α`. -/
theorem acBranchFlow_phase_shift_invariant (α : ℝ) (w w' Y Y' : ℂ) :
    acBranchFlow (polarComplex 1 α * w) (polarComplex 1 α * w') Y Y' =
      acBranchFlow w w' Y Y' := by
  have hunit : polarComplex 1 α * star (polarComplex 1 α) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, normSq_polarComplex, one_pow, Complex.ofReal_one]
  have hw :
      (polarComplex 1 α * w) * star (polarComplex 1 α * w) = w * star w := by
    calc
      (polarComplex 1 α * w) * star (polarComplex 1 α * w)
        = (polarComplex 1 α * star (polarComplex 1 α)) * (w * star w) := by
          rw [star_mul]; ring
      _ = w * star w := by rw [hunit, one_mul]
  have hdiff :
      (polarComplex 1 α * w) * star (polarComplex 1 α * w - polarComplex 1 α * w') =
        w * star (w - w') := by
    calc
      (polarComplex 1 α * w) * star (polarComplex 1 α * w - polarComplex 1 α * w')
        = (polarComplex 1 α * w) * star (polarComplex 1 α * (w - w')) := by rw [← mul_sub]
      _ = (polarComplex 1 α * star (polarComplex 1 α)) * (w * star (w - w')) := by
          rw [star_mul]; ring
      _ = w * star (w - w') := by rw [hunit, one_mul]
  simp only [acBranchFlow, hw, hdiff]

/-- Cartesian real part (active power) of `acBranchFlow w w' Y Y'`. -/
theorem acBranchFlow_re_eq (w w' Y Y' : ℂ) :
    (acBranchFlow w w' Y Y').re =
      (Y'.re + Y.re) * Complex.normSq w - Y.re * (w.re * w'.re + w.im * w'.im) +
        Y.im * (w.re * w'.im - w.im * w'.re) := by
  simp only [acBranchFlow, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
  ring

/-- Cartesian imaginary part (reactive power) of `acBranchFlow w w' Y Y'`. -/
theorem acBranchFlow_im_eq (w w' Y Y' : ℂ) :
    (acBranchFlow w w' Y Y').im =
      -(Y'.im + Y.im) * Complex.normSq w + Y.im * (w.re * w'.re + w.im * w'.im) +
        Y.re * (w.re * w'.im - w.im * w'.re) := by
  simp only [acBranchFlow, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
  ring

/-- Polar real part (active power) of `acBranchFlow` at `w = polarComplex v θ` and
`w' = polarComplex v' θ'`. -/
theorem acBranchFlow_polar_re_eq (v θ v' θ' : ℝ) (Y Y' : ℂ) :
    (acBranchFlow (polarComplex v θ) (polarComplex v' θ') Y Y').re =
      (Y'.re + Y.re) * v ^ 2 - Y.re * (v * v' * Real.cos (θ - θ')) -
        Y.im * (v * v' * Real.sin (θ - θ')) := by
  rw [acBranchFlow_re_eq, normSq_polarComplex]
  simp only [polarComplex_re, polarComplex_im, Real.cos_sub, Real.sin_sub]
  ring

/-- Polar imaginary part (reactive power) of `acBranchFlow` at `w = polarComplex v θ` and
`w' = polarComplex v' θ'`. -/
theorem acBranchFlow_polar_im_eq (v θ v' θ' : ℝ) (Y Y' : ℂ) :
    (acBranchFlow (polarComplex v θ) (polarComplex v' θ') Y Y').im =
      -(Y'.im + Y.im) * v ^ 2 + Y.im * (v * v' * Real.cos (θ - θ')) -
        Y.re * (v * v' * Real.sin (θ - θ')) := by
  rw [acBranchFlow_im_eq, normSq_polarComplex]
  simp only [polarComplex_re, polarComplex_im, Real.cos_sub, Real.sin_sub]
  ring

/-- Total active power loss on an AC branch equals the sum of terminal and series conductive
dissipation terms `Y'.re * |w|^2 + Y''.re * |w'|^2 + Y.re * |w - w'|^2`. -/
theorem acBranchFlow_loss_re_eq (w w' Y Y' Y'' : ℂ) :
    (acBranchFlow w w' Y Y').re + (acBranchFlow w' w Y Y'').re =
      Y'.re * Complex.normSq w + Y''.re * Complex.normSq w' +
        Y.re * Complex.normSq (w - w') := by
  simp only [acBranchFlow, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
  ring

/-- AC transmission active passivity: nonnegative series and terminal conductances yield
nonnegative total branch active power loss. -/
theorem acBranchFlow_loss_re_nonneg {w w' Y Y' Y'' : ℂ}
    (hY : 0 ≤ Y.re) (hY' : 0 ≤ Y'.re) (hY'' : 0 ≤ Y''.re) :
    0 ≤ (acBranchFlow w w' Y Y').re + (acBranchFlow w' w Y Y'').re := by
  rw [acBranchFlow_loss_re_eq]
  exact add_nonneg
    (add_nonneg (mul_nonneg hY' (Complex.normSq_nonneg w))
      (mul_nonneg hY'' (Complex.normSq_nonneg w')))
    (mul_nonneg hY (Complex.normSq_nonneg (w - w')))

/-! ### Shunt complex power withdrawal -/

/-- Complex power withdrawal of a shunt device with step admittance `Ysh`, activated step count
`u`, and bus voltage magnitude `v`, defined by `star Ysh * (u * v ^ 2)`. -/
def shuntPower (Ysh : ℂ) (u : ℤ) (v : ℝ) : ℂ :=
  star Ysh * ((u : ℂ) * ((v : ℂ) ^ 2))

/-- Definitional unfolding of `shuntPower`. -/
theorem shuntPower_def (Ysh : ℂ) (u : ℤ) (v : ℝ) :
    shuntPower Ysh u v = star Ysh * ((u : ℂ) * ((v : ℂ) ^ 2)) := rfl

/-- Zero activated shunt steps produce zero complex power withdrawal. -/
@[simp]
theorem shuntPower_zero_step (Ysh : ℂ) (v : ℝ) : shuntPower Ysh 0 v = 0 := by
  simp [shuntPower]

/-- Real part (active power withdrawal) of `shuntPower Ysh u v`. -/
theorem shuntPower_re_eq (Ysh : ℂ) (u : ℤ) (v : ℝ) :
    (shuntPower Ysh u v).re = Ysh.re * (u : ℝ) * v ^ 2 := by
  simp only [shuntPower, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    ← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Imaginary part (reactive power withdrawal) of `shuntPower Ysh u v`. -/
theorem shuntPower_im_eq (Ysh : ℂ) (u : ℤ) (v : ℝ) :
    (shuntPower Ysh u v).im = -Ysh.im * (u : ℝ) * v ^ 2 := by
  simp only [shuntPower, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    ← Complex.ofReal_intCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Shunt active power withdrawal is nonnegative when the shunt conductance `Ysh.re` and
activated step count `u` are nonnegative. -/
theorem shuntPower_re_nonneg {Ysh : ℂ} {u : ℤ} {v : ℝ} (hY : 0 ≤ Ysh.re) (hu : 0 ≤ u) :
    0 ≤ (shuntPower Ysh u v).re := by
  rw [shuntPower_re_eq]
  have hu' : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  exact mul_nonneg (mul_nonneg hY hu') (sq_nonneg v)

/-! ### Concrete non-degenerate branch witnesses -/

/-- A purely inductive lossless branch (`Y = -10 * Complex.I`, `Y' = Y'' = 0`) has zero total
active power loss for all terminal complex voltages `w` and `w'`. -/
theorem inductiveBranch_loss_re_eq_zero (w w' : ℂ) :
    (acBranchFlow w w' (-10 * Complex.I) 0).re +
      (acBranchFlow w' w (-10 * Complex.I) 0).re = 0 := by
  rw [acBranchFlow_loss_re_eq]
  simp

/-- At unit bus voltage magnitudes, the purely inductive branch (`Y = -10 * Complex.I`, `Y' = 0`)
transfers active power `10 * Real.sin (θ - θ')`. -/
theorem inductiveBranch_polar_re_eq (θ θ' : ℝ) :
    (acBranchFlow (polarComplex 1 θ) (polarComplex 1 θ') (-10 * Complex.I) 0).re =
      10 * Real.sin (θ - θ') := by
  rw [acBranchFlow_polar_re_eq]
  simp

/-- Non-degenerate witness that the purely inductive branch carries nonzero active power transfer
(`10`) at angles `(π / 2, 0)` while incurring zero active power loss. -/
theorem inductiveBranch_nontrivial_witness :
    (acBranchFlow (polarComplex 1 (Real.pi / 2)) (polarComplex 1 0) (-10 * Complex.I) 0).re = 10 ∧
      (acBranchFlow (polarComplex 1 (Real.pi / 2)) (polarComplex 1 0) (-10 * Complex.I) 0).re +
        (acBranchFlow (polarComplex 1 0) (polarComplex 1 (Real.pi / 2))
          (-10 * Complex.I) 0).re = 0 := by
  refine ⟨?_, inductiveBranch_loss_re_eq_zero _ _⟩
  rw [inductiveBranch_polar_re_eq, sub_zero, Real.sin_pi_div_two, mul_one]

/-- A resistive pi-model branch (`Y = 1 - 2 * Complex.I`,
`Y' = Y'' = (1 / 10 : ℝ) + (1 / 5 : ℝ) * Complex.I`) has strictly positive active power loss
whenever the two terminal complex voltages `w` and `w'` are unequal. -/
theorem resistivePiBranch_loss_re_pos {w w' : ℂ} (hne : w ≠ w') :
    0 < (acBranchFlow w w' (1 - 2 * Complex.I) ((1 / 10 : ℝ) + (1 / 5 : ℝ) * Complex.I)).re +
      (acBranchFlow w' w (1 - 2 * Complex.I) ((1 / 10 : ℝ) + (1 / 5 : ℝ) * Complex.I)).re := by
  rw [acBranchFlow_loss_re_eq]
  have hYre : ((1 - 2 * Complex.I : ℂ)).re = 1 := by simp
  have hY're : (((1 / 10 : ℝ) + (1 / 5 : ℝ) * Complex.I : ℂ)).re = 1 / 10 := by simp
  have hdiff : 0 < Complex.normSq (w - w') := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  rw [hYre, hY're, one_mul]
  have hw : 0 ≤ (1 / 10 : ℝ) * Complex.normSq w :=
    mul_nonneg (by norm_num) (Complex.normSq_nonneg w)
  have hw' : 0 ≤ (1 / 10 : ℝ) * Complex.normSq w' :=
    mul_nonneg (by norm_num) (Complex.normSq_nonneg w')
  linarith

/-- Explicit unequal-voltage witness on the resistive pi-model branch (`w = 1 ∠ 0`, `w' = 1 ∠ π/2`),
exhibiting exact active power loss `11 / 5 > 0`. -/
theorem resistivePiBranch_loss_re_pos_witness :
    (acBranchFlow (polarComplex 1 0) (polarComplex 1 (Real.pi / 2)) (1 - 2 * Complex.I)
        ((1 / 10 : ℝ) + (1 / 5 : ℝ) * Complex.I)).re +
      (acBranchFlow (polarComplex 1 (Real.pi / 2)) (polarComplex 1 0) (1 - 2 * Complex.I)
        ((1 / 10 : ℝ) + (1 / 5 : ℝ) * Complex.I)).re = 11 / 5 ∧
      0 < (acBranchFlow (polarComplex 1 0) (polarComplex 1 (Real.pi / 2)) (1 - 2 * Complex.I)
        ((1 / 10 : ℝ) + (1 / 5 : ℝ) * Complex.I)).re +
        (acBranchFlow (polarComplex 1 (Real.pi / 2)) (polarComplex 1 0) (1 - 2 * Complex.I)
          ((1 / 10 : ℝ) + (1 / 5 : ℝ) * Complex.I)).re := by
  have hne : polarComplex 1 0 ≠ polarComplex 1 (Real.pi / 2) := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  refine ⟨?_, resistivePiBranch_loss_re_pos hne⟩
  rw [acBranchFlow_loss_re_eq]
  have hYre : ((1 - 2 * Complex.I : ℂ)).re = 1 := by simp
  have hY're : (((1 / 10 : ℝ) + (1 / 5 : ℝ) * Complex.I : ℂ)).re = 1 / 10 := by simp
  have h0 : polarComplex 1 0 = 1 := by simp
  have hpi : polarComplex 1 (Real.pi / 2) = Complex.I := by
    apply Complex.ext <;> simp
  have hsub : Complex.normSq (1 - Complex.I) = 2 := by
    simp [Complex.normSq_apply]
    norm_num
  rw [h0, hpi, hYre, hY're, Complex.normSq_one, Complex.normSq_I, hsub]
  norm_num

end Papers.arxiv_2411_12033
