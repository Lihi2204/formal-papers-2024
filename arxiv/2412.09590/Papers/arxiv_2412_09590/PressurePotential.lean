module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590, https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Isentropic Pressure, Pressure Potential, and Relative Pressure Coercivity

This module develops the thermodynamic calculus of the isentropic pressure $p(s) = |s|^\gamma$,
the pressure potential $P(s) = |s|^\gamma / (\gamma - 1)$, their derivatives on $(0, \infty)$, a
globally $C^1(\mathbb{R})$ extension of $P'$ from $[\delta, \infty)$ for composition with positive
$C^1$ densities, the Bregman relative pressure potential $P(s) - P'(r)(s - r) - P(r)$, strict
convexity and uniqueness characterization, uniform quadratic and power-law coercivity away from
vacuum, and the counterexample to the uninverted outer cutoff in display `\eqref{imp}`, all under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».pressure`, `Papers.«arxiv-2412.09590».pressureDeriv`: isentropic
  pressure $p(s) = |s|^\gamma$ and its positive-branch derivative $p'(r) = \gamma |r|^{\gamma - 1}$.
- `Papers.«arxiv-2412.09590».pressurePotential`,
  `Papers.«arxiv-2412.09590».pressurePotentialDeriv`: pressure potential
  $P(s) = |s|^\gamma / (\gamma - 1)$ and $P'(r) = \frac{\gamma}{\gamma - 1} |r|^{\gamma - 1}$.
- `Papers.«arxiv-2412.09590».posPressurePotentialDeriv`: globally $C^1(\mathbb{R})$ affine
  extension of $P'$ from $[\delta, \infty)$ for $\delta > 0$.
- `Papers.«arxiv-2412.09590».relativePressurePotential`,
  `Papers.«arxiv-2412.09590».relativePressure`: Bregman divergences of $P$ and $p$, linked by
  `relativePressure_eq_mul_relativePressurePotential` and
  `relativePressurePotential_eq_sub_add_pressure`.
- `Papers.«arxiv-2412.09590».relativePressurePotential_nonneg`,
  `Papers.«arxiv-2412.09590».relativePressurePotential_eq_zero_iff`: nonnegativity and strict
  convexity uniqueness $P(s) - P'(r)(s - r) - P(r) = 0 \iff s = r$ for $s \ge 0$, $r > 0$.
- `Papers.«arxiv-2412.09590».mul_sub_sq_le_relativePressurePotential`,
  `Papers.«arxiv-2412.09590».exists_relativePressurePotential_coercive`: uniform quadratic and
  $(1 + s^\gamma)$ coercivity estimates for $\gamma \ge 2$ and $\delta \in (0, 1/2)$.
- `Papers.«arxiv-2412.09590».erratum_inverted_cutoff_coercivity_false`: counterexample at
  $r = s = 1$ refuting the uninverted cutoff $s \notin [\delta/2, 2\delta]$ in `\eqref{imp}`.

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 1 (`\eqref{NS}`),
  Section 2 (`\label{dissipative weak solution}`, `\label{DD1}`), and Section 4 (`\eqref{imp}`,
  `\eqref{RE2}`, `\eqref{RE7}`–`\eqref{RE100}`, `\eqref{support0}`, `\eqref{imp2}`).

## Formalization notes

- In `arXiv:2412.09590` (`main.tex`), Section 4, display
  `\eqref{imp}` (and `\eqref{imp2}`), the outer density cutoff is printed with `2\delta` and
  `\delta^{-1}` rather than `2\delta^{-1}` and `4\delta^{-1}`: for every `\delta \in (0, 1/2)` and
  `c > 0`, taking `r = 1 \in (\delta, \delta^{-1})` and `s = 1 \notin [\delta/2, 2\delta]` gives
  `P(s) - P'(r)(s - r) - P(r) = 0 < c(1 + s^\gamma)`
  (`erratum_inverted_cutoff_coercivity_false`). Replacing `[\delta/2, 2\delta]` and
  `[\delta/4, \delta^{-1}]` by `[\delta/2, 2\delta^{-1}]` and `[\delta/4, 4\delta^{-1}]` yields the
  coercivity bound used in Steps 2 and 3 of Section 4
  (`exists_relativePressurePotential_coercive`).
-/

public section

namespace Papers.arxiv_2412_09590

open Filter Set Topology

/-! ### 1. Isentropic pressure and pressure potential -/

/-- Isentropic pressure $p(s) = |s|^\gamma$. -/
noncomputable def pressure (γ s : ℝ) : ℝ := |s| ^ γ
lemma pressure_def (γ s : ℝ) : pressure γ s = |s| ^ γ := by rfl
lemma pressure_of_nonneg {γ s : ℝ} (hs : 0 ≤ s) : pressure γ s = s ^ γ := by
  rw [pressure_def, abs_of_nonneg hs]
lemma pressure_nonneg (γ s : ℝ) : 0 ≤ pressure γ s := Real.rpow_nonneg (abs_nonneg s) γ
lemma pressure_pos {γ s : ℝ} (hs : 0 < s) : 0 < pressure γ s := by
  rw [pressure_of_nonneg hs.le]; exact Real.rpow_pos_of_pos hs γ
@[simp] lemma pressure_zero {γ : ℝ} (hγ : γ ≠ 0) : pressure γ 0 = 0 := by
  rw [pressure_def, abs_zero, Real.zero_rpow hγ]
@[simp] lemma pressure_one (γ : ℝ) : pressure γ 1 = 1 := by
  rw [pressure_def, abs_one, Real.one_rpow]
@[simp] lemma pressure_neg (γ s : ℝ) : pressure γ (-s) = pressure γ s := by
  rw [pressure_def, pressure_def, abs_neg]

/-- Positive-branch derivative $p'(r) = \gamma |r|^{\gamma - 1}$ of the isentropic pressure. -/
noncomputable def pressureDeriv (γ r : ℝ) : ℝ := γ * |r| ^ (γ - 1)
lemma pressureDeriv_def (γ r : ℝ) : pressureDeriv γ r = γ * |r| ^ (γ - 1) := by rfl
lemma pressureDeriv_of_nonneg {γ r : ℝ} (hr : 0 ≤ r) :
    pressureDeriv γ r = γ * r ^ (γ - 1) := by
  rw [pressureDeriv_def, abs_of_nonneg hr]
lemma pressureDeriv_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (r : ℝ) : 0 ≤ pressureDeriv γ r :=
  mul_nonneg hγ (Real.rpow_nonneg (abs_nonneg r) _)
lemma pressureDeriv_pos {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) : 0 < pressureDeriv γ r := by
  rw [pressureDeriv_of_nonneg hr.le]; exact mul_pos hγ (Real.rpow_pos_of_pos hr _)
@[simp] lemma pressureDeriv_zero {γ : ℝ} (hγ : γ ≠ 1) : pressureDeriv γ 0 = 0 := by
  rw [pressureDeriv_def, abs_zero, Real.zero_rpow (sub_ne_zero.mpr hγ), mul_zero]
@[simp] lemma pressureDeriv_one (γ : ℝ) : pressureDeriv γ 1 = γ := by
  rw [pressureDeriv_def, abs_one, Real.one_rpow, mul_one]
@[simp] lemma pressureDeriv_neg (γ r : ℝ) : pressureDeriv γ (-r) = pressureDeriv γ r := by
  rw [pressureDeriv_def, pressureDeriv_def, abs_neg]

/-- Isentropic pressure potential $P(s) = |s|^\gamma / (\gamma - 1)$. -/
noncomputable def pressurePotential (γ s : ℝ) : ℝ := |s| ^ γ / (γ - 1)
lemma pressurePotential_def (γ s : ℝ) : pressurePotential γ s = |s| ^ γ / (γ - 1) := by rfl
lemma pressurePotential_eq_pressure_div (γ s : ℝ) :
    pressurePotential γ s = pressure γ s / (γ - 1) := by rfl
lemma pressurePotential_of_nonneg {γ s : ℝ} (hs : 0 ≤ s) :
    pressurePotential γ s = s ^ γ / (γ - 1) := by
  rw [pressurePotential_def, abs_of_nonneg hs]
lemma pressurePotential_nonneg {γ : ℝ} (hγ : 1 < γ) (s : ℝ) : 0 ≤ pressurePotential γ s :=
  div_nonneg (Real.rpow_nonneg (abs_nonneg s) γ) (by linarith)
lemma pressurePotential_pos {γ s : ℝ} (hγ : 1 < γ) (hs : 0 < s) :
    0 < pressurePotential γ s := div_pos (pressure_pos hs) (by linarith)
@[simp] lemma pressurePotential_zero {γ : ℝ} (hγ : γ ≠ 0) : pressurePotential γ 0 = 0 := by
  rw [pressurePotential_eq_pressure_div, pressure_zero hγ, zero_div]
@[simp] lemma pressurePotential_neg (γ s : ℝ) :
    pressurePotential γ (-s) = pressurePotential γ s := by
  rw [pressurePotential_def, pressurePotential_def, abs_neg]

/-- Positive-branch derivative $P'(r) = \frac{\gamma}{\gamma - 1} |r|^{\gamma - 1}$ of the
pressure potential. -/
noncomputable def pressurePotentialDeriv (γ r : ℝ) : ℝ := (γ / (γ - 1)) * |r| ^ (γ - 1)
lemma pressurePotentialDeriv_def (γ r : ℝ) :
    pressurePotentialDeriv γ r = (γ / (γ - 1)) * |r| ^ (γ - 1) := by rfl
lemma pressurePotentialDeriv_eq_pressureDeriv_div (γ r : ℝ) :
    pressurePotentialDeriv γ r = pressureDeriv γ r / (γ - 1) := by
  rw [pressurePotentialDeriv_def, pressureDeriv_def, div_mul_eq_mul_div]
lemma pressurePotentialDeriv_of_nonneg {γ r : ℝ} (hr : 0 ≤ r) :
    pressurePotentialDeriv γ r = (γ / (γ - 1)) * r ^ (γ - 1) := by
  rw [pressurePotentialDeriv_def, abs_of_nonneg hr]
lemma pressurePotentialDeriv_nonneg {γ : ℝ} (hγ : 1 < γ) (r : ℝ) :
    0 ≤ pressurePotentialDeriv γ r :=
  mul_nonneg (div_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg (abs_nonneg r) _)
lemma pressurePotentialDeriv_pos {γ r : ℝ} (hγ : 1 < γ) (hr : 0 < r) :
    0 < pressurePotentialDeriv γ r := by
  rw [pressurePotentialDeriv_eq_pressureDeriv_div]
  exact div_pos (pressureDeriv_pos (by linarith) hr) (by linarith)
@[simp] lemma pressurePotentialDeriv_zero {γ : ℝ} (hγ : γ ≠ 1) :
    pressurePotentialDeriv γ 0 = 0 := by
  rw [pressurePotentialDeriv_eq_pressureDeriv_div, pressureDeriv_zero hγ, zero_div]

/-- Bregman relative pressure potential $P(s \mid r) = P(s) - P'(r)(s - r) - P(r)$. -/
noncomputable def relativePressurePotential (γ s r : ℝ) : ℝ :=
  pressurePotential γ s - pressurePotentialDeriv γ r * (s - r) - pressurePotential γ r
lemma relativePressurePotential_def (γ s r : ℝ) :
    relativePressurePotential γ s r =
      pressurePotential γ s - pressurePotentialDeriv γ r * (s - r) - pressurePotential γ r := by
  rfl
@[simp] lemma relativePressurePotential_self (γ r : ℝ) :
    relativePressurePotential γ r r = 0 := by simp [relativePressurePotential_def]

/-- Bregman relative pressure $p(s \mid r) = p(s) - p'(r)(s - r) - p(r)$. -/
noncomputable def relativePressure (γ s r : ℝ) : ℝ :=
  pressure γ s - pressureDeriv γ r * (s - r) - pressure γ r
lemma relativePressure_def (γ s r : ℝ) :
    relativePressure γ s r = pressure γ s - pressureDeriv γ r * (s - r) - pressure γ r := by rfl
@[simp] lemma relativePressure_self (γ r : ℝ) : relativePressure γ r r = 0 := by
  simp [relativePressure_def]

/-! ### 2. Exact algebraic and differential identities -/

/-- Thermodynamic Legendre identity $r P'(r) - P(r) = p(r)$ for $\gamma > 1$ and $r \ge 0$. -/
theorem mul_pressurePotentialDeriv_sub_pressurePotential {γ r : ℝ} (hγ : 1 < γ) (hr : 0 ≤ r) :
    r * pressurePotentialDeriv γ r - pressurePotential γ r = pressure γ r := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hγ0 : γ ≠ 0 := by linarith
    simp [pressure_zero hγ0, pressurePotential_zero hγ0]
  · rw [pressurePotentialDeriv_of_nonneg hr, pressurePotential_of_nonneg hr,
      pressure_of_nonneg hr]
    have hmul : r * r ^ (γ - 1) = r ^ γ := by
      calc
        r * r ^ (γ - 1) = r ^ (1 : ℝ) * r ^ (γ - 1) := by rw [Real.rpow_one]
        _ = r ^ (1 + (γ - 1)) := (Real.rpow_add hr_pos 1 (γ - 1)).symm
        _ = r ^ γ := by ring_nf
    calc
      r * (γ / (γ - 1) * r ^ (γ - 1)) - r ^ γ / (γ - 1)
          = (γ / (γ - 1)) * (r * r ^ (γ - 1)) - r ^ γ / (γ - 1) := by ring
      _ = ((γ - 1) / (γ - 1)) * r ^ γ := by rw [hmul]; ring
      _ = r ^ γ := by rw [div_self hγ1, one_mul]

/-- Expansion $P(s) - P'(r)(s - r) - P(r) = P(s) - s P'(r) + p(r)$ for $\gamma > 1$ and
$r \ge 0$. -/
theorem relativePressurePotential_eq_sub_add_pressure {γ s r : ℝ} (hγ : 1 < γ) (hr : 0 ≤ r) :
    relativePressurePotential γ s r =
      pressurePotential γ s - s * pressurePotentialDeriv γ r + pressure γ r := by
  rw [relativePressurePotential_def, ← mul_pressurePotentialDeriv_sub_pressurePotential hγ hr]
  ring

/-- Proportionality $p(s \mid r) = (\gamma - 1) P(s \mid r)$ for $\gamma > 1$. -/
theorem relativePressure_eq_mul_relativePressurePotential {γ : ℝ} (hγ : 1 < γ) (s r : ℝ) :
    relativePressure γ s r = (γ - 1) * relativePressurePotential γ s r := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  rw [relativePressure_def, relativePressurePotential_def, pressurePotential_eq_pressure_div,
    pressurePotential_eq_pressure_div, pressurePotentialDeriv_eq_pressureDeriv_div]
  field_simp [hγ1]

/-- Bregman three-point identity for `relativePressurePotential`. -/
theorem relativePressurePotential_three_point (γ s b r : ℝ) :
    relativePressurePotential γ s r =
      relativePressurePotential γ s b + relativePressurePotential γ b r +
        (pressurePotentialDeriv γ b - pressurePotentialDeriv γ r) * (s - b) := by
  simp only [relativePressurePotential_def]; ring

/-- Degree-$\gamma$ homogeneity of `relativePressurePotential` under nonnegative scaling. -/
theorem relativePressurePotential_mul {γ t : ℝ} (hγ : 1 < γ) (ht : 0 ≤ t) (s r : ℝ) :
    relativePressurePotential γ (t * s) (t * r) = t ^ γ * relativePressurePotential γ s r := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.zero_rpow (by linarith : γ ≠ 0)]
  · have hts : |t * s| ^ γ = t ^ γ * |s| ^ γ := by
      rw [abs_mul, abs_of_pos ht_pos, Real.mul_rpow ht_pos.le (abs_nonneg s)]
    have htr : |t * r| ^ γ = t ^ γ * |r| ^ γ := by
      rw [abs_mul, abs_of_pos ht_pos, Real.mul_rpow ht_pos.le (abs_nonneg r)]
    have htr1 : |t * r| ^ (γ - 1) * t = t ^ γ * |r| ^ (γ - 1) := by
      rw [abs_mul, abs_of_pos ht_pos, Real.mul_rpow ht_pos.le (abs_nonneg r)]
      calc
        t ^ (γ - 1) * |r| ^ (γ - 1) * t = (t ^ (γ - 1) * t ^ (1 : ℝ)) * |r| ^ (γ - 1) := by
          rw [Real.rpow_one]; ring
        _ = t ^ γ * |r| ^ (γ - 1) := by rw [← Real.rpow_add ht_pos]; ring_nf
    simp only [relativePressurePotential_def, pressurePotential_def, pressurePotentialDeriv_def]
    rw [hts, htr]
    calc
      t ^ γ * |s| ^ γ / (γ - 1) - γ / (γ - 1) * |t * r| ^ (γ - 1) * (t * s - t * r) -
          t ^ γ * |r| ^ γ / (γ - 1)
          = t ^ γ * |s| ^ γ / (γ - 1) -
              γ / (γ - 1) * (|t * r| ^ (γ - 1) * t) * (s - r) -
              t ^ γ * |r| ^ γ / (γ - 1) := by ring
      _ = t ^ γ * (|s| ^ γ / (γ - 1) - γ / (γ - 1) * |r| ^ (γ - 1) * (s - r) -
            |r| ^ γ / (γ - 1)) := by rw [htr1]; ring

/-- Continuity of $s \mapsto p(s)$ for $\gamma \ge 0$. -/
theorem continuous_pressure {γ : ℝ} (hγ : 0 ≤ γ) : Continuous (pressure γ) :=
  continuous_abs.rpow_const fun _ ↦ Or.inr hγ

/-- Continuity of $r \mapsto p'(r)$ for $\gamma \ge 1$. -/
theorem continuous_pressureDeriv {γ : ℝ} (hγ : 1 ≤ γ) : Continuous (pressureDeriv γ) :=
  continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))

/-- Continuity of $s \mapsto P(s)$ for $\gamma \ge 0$. -/
theorem continuous_pressurePotential {γ : ℝ} (hγ : 0 ≤ γ) : Continuous (pressurePotential γ) :=
  (continuous_pressure hγ).div_const (γ - 1)

/-- Continuity of $r \mapsto P'(r)$ for $\gamma \ge 1$. -/
theorem continuous_pressurePotentialDeriv {γ : ℝ} (hγ : 1 ≤ γ) :
    Continuous (pressurePotentialDeriv γ) :=
  continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))

/-- Joint continuity of $(s, r) \mapsto P(s \mid r)$ for $\gamma \ge 1$. -/
theorem continuous_relativePressurePotential {γ : ℝ} (hγ : 1 ≤ γ) :
    Continuous (fun q : ℝ × ℝ ↦ relativePressurePotential γ q.1 q.2) := by
  have h0 : 0 ≤ γ := by linarith
  exact (((continuous_pressurePotential h0).comp continuous_fst).sub
    (((continuous_pressurePotentialDeriv hγ).comp continuous_snd).mul
      (continuous_fst.sub continuous_snd))).sub
    ((continuous_pressurePotential h0).comp continuous_snd)

/-- Joint continuity of $(s, r) \mapsto p(s \mid r)$ for $\gamma \ge 1$. -/
theorem continuous_relativePressure {γ : ℝ} (hγ : 1 ≤ γ) :
    Continuous (fun q : ℝ × ℝ ↦ relativePressure γ q.1 q.2) := by
  have h0 : 0 ≤ γ := by linarith
  exact (((continuous_pressure h0).comp continuous_fst).sub
    (((continuous_pressureDeriv hγ).comp continuous_snd).mul
      (continuous_fst.sub continuous_snd))).sub
    ((continuous_pressure h0).comp continuous_snd)

/-- Derivative of $p(s) = |s|^\gamma$ on $(0, \infty)$. -/
theorem hasDerivAt_pressure {γ r : ℝ} (hr : 0 < r) :
    HasDerivAt (pressure γ) (pressureDeriv γ r) r := by
  have hev : pressure γ =ᶠ[𝓝 r] fun s : ℝ ↦ s ^ γ := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact pressure_of_nonneg hs.le
  rw [pressureDeriv_of_nonneg hr.le]
  exact (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).congr_of_eventuallyEq hev

/-- Formula `deriv (pressure γ) r = pressureDeriv γ r` for $r > 0$. -/
theorem deriv_pressure {γ r : ℝ} (hr : 0 < r) : deriv (pressure γ) r = pressureDeriv γ r :=
  (hasDerivAt_pressure hr).deriv

theorem differentiableAt_pressure {γ r : ℝ} (hr : 0 < r) : DifferentiableAt ℝ (pressure γ) r :=
  (hasDerivAt_pressure hr).differentiableAt

/-- Derivative of $P(s) = |s|^\gamma / (\gamma - 1)$ on $(0, \infty)$. -/
theorem hasDerivAt_pressurePotential {γ r : ℝ} (hr : 0 < r) :
    HasDerivAt (pressurePotential γ) (pressurePotentialDeriv γ r) r := by
  rw [pressurePotentialDeriv_eq_pressureDeriv_div]
  exact (hasDerivAt_pressure hr).div_const (γ - 1)

/-- Formula `deriv (pressurePotential γ) r = pressurePotentialDeriv γ r` for $r > 0$. -/
theorem deriv_pressurePotential {γ r : ℝ} (hr : 0 < r) :
    deriv (pressurePotential γ) r = pressurePotentialDeriv γ r :=
  (hasDerivAt_pressurePotential hr).deriv

theorem differentiableAt_pressurePotential {γ r : ℝ} (hr : 0 < r) :
    DifferentiableAt ℝ (pressurePotential γ) r :=
  (hasDerivAt_pressurePotential hr).differentiableAt

/-- Algebraic identity $p'(r) / r = \gamma r^{\gamma - 2}$ on $(0, \infty)$. -/
theorem pressureDeriv_div_self {γ r : ℝ} (hr : 0 < r) :
    pressureDeriv γ r / r = γ * r ^ (γ - 2) := by
  rw [pressureDeriv_of_nonneg hr.le, mul_div_assoc]
  congr 1
  calc
    r ^ (γ - 1) / r = r ^ (γ - 1) / r ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = r ^ (γ - 1 - 1) := (Real.rpow_sub hr (γ - 1) 1).symm
    _ = r ^ (γ - 2) := by ring_nf

/-- Derivative $P''(r) = p'(r) / r$ of $P'$ on $(0, \infty)$ for $\gamma > 1$. -/
theorem hasDerivAt_pressurePotentialDeriv {γ r : ℝ} (hγ : 1 < γ) (hr : 0 < r) :
    HasDerivAt (pressurePotentialDeriv γ) (pressureDeriv γ r / r) r := by
  have hγ1 : γ - 1 ≠ 0 := by linarith
  have hev : pressurePotentialDeriv γ =ᶠ[𝓝 r] fun s : ℝ ↦ (γ / (γ - 1)) * s ^ (γ - 1) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact pressurePotentialDeriv_of_nonneg hs.le
  have hd := (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hr.ne')).const_mul (γ / (γ - 1))
  have hval : γ / (γ - 1) * ((γ - 1) * r ^ (γ - 1 - 1)) = pressureDeriv γ r / r := by
    rw [pressureDeriv_div_self hr]
    have hsub : γ - 1 - 1 = γ - 2 := by ring
    rw [hsub]
    calc
      γ / (γ - 1) * ((γ - 1) * r ^ (γ - 2))
          = (γ - 1) / (γ - 1) * (γ * r ^ (γ - 2)) := by ring
      _ = γ * r ^ (γ - 2) := by rw [div_self hγ1, one_mul]
  rw [← hval]
  exact hd.congr_of_eventuallyEq hev

/-- Formula `deriv (pressurePotentialDeriv γ) r = pressureDeriv γ r / r` for $\gamma > 1$ and
$r > 0$. -/
theorem deriv_pressurePotentialDeriv {γ r : ℝ} (hγ : 1 < γ) (hr : 0 < r) :
    deriv (pressurePotentialDeriv γ) r = pressureDeriv γ r / r :=
  (hasDerivAt_pressurePotentialDeriv hγ hr).deriv

theorem differentiableAt_pressurePotentialDeriv {γ r : ℝ} (hγ : 1 < γ) (hr : 0 < r) :
    DifferentiableAt ℝ (pressurePotentialDeriv γ) r :=
  (hasDerivAt_pressurePotentialDeriv hγ hr).differentiableAt

private noncomputable def signedPressureDeriv (γ s : ℝ) : ℝ :=
  if 0 ≤ s then pressureDeriv γ s else -pressureDeriv γ s

private lemma hasDerivAt_pressure_all {γ : ℝ} (hγ : 1 < γ) (s : ℝ) :
    HasDerivAt (pressure γ) (signedPressureDeriv γ s) s := by
  obtain hs | hseq | hs := lt_trichotomy s 0
  · have hev : pressure γ =ᶠ[𝓝 s] fun x : ℝ ↦ (-x) ^ γ := by
      filter_upwards [Iio_mem_nhds hs] with x hx
      have hxneg : 0 ≤ -x := by linarith [Set.mem_Iio.mp hx]
      rw [← pressure_neg, pressure_of_nonneg hxneg]
    have hd := (Real.hasDerivAt_rpow_const (x := -s) (p := γ)
      (Or.inl (by linarith))).comp s (hasDerivAt_id s).neg
    have hnot : ¬ (0 ≤ s) := not_le_of_gt hs
    have hval : γ * (-s) ^ (γ - 1) * -1 = signedPressureDeriv γ s := by
      simp only [signedPressureDeriv, hnot, ↓reduceIte]
      rw [← pressureDeriv_neg, pressureDeriv_of_nonneg (by linarith)]
      ring
    rw [← hval]
    exact hd.congr_of_eventuallyEq hev
  · rw [hseq]
    have hval : signedPressureDeriv γ 0 = 0 := by
      simp [signedPressureDeriv, pressureDeriv_zero hγ.ne']
    rw [hval]
    have hright : HasDerivWithinAt (pressure γ) 0 (Ici 0) 0 := by
      have hd := (Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := γ)
        (Or.inr hγ.le)).hasDerivWithinAt (s := Ici 0)
      have hz : γ * (0 : ℝ) ^ (γ - 1) = 0 := by
        rw [Real.zero_rpow (by linarith), mul_zero]
      rw [hz] at hd
      exact hd.congr (fun x hx ↦ pressure_of_nonneg hx) (pressure_of_nonneg le_rfl)
    have hleft : HasDerivWithinAt (pressure γ) 0 (Iic 0) 0 := by
      have hd0 : HasDerivAt (fun x : ℝ ↦ (-x) ^ γ) (γ * (-(0 : ℝ)) ^ (γ - 1) * -1) 0 :=
        (Real.hasDerivAt_rpow_const (x := -(0 : ℝ)) (p := γ)
          (Or.inr hγ.le)).comp 0 (hasDerivAt_id (0 : ℝ)).neg
      have hz : γ * (-(0 : ℝ)) ^ (γ - 1) * -1 = 0 := by
        rw [neg_zero, Real.zero_rpow (by linarith), mul_zero, zero_mul]
      rw [hz] at hd0
      exact hd0.hasDerivWithinAt.congr
        (fun x hx ↦ by rw [← pressure_neg, pressure_of_nonneg (neg_nonneg.mpr hx)])
        (by simp [Real.zero_rpow (by linarith : γ ≠ 0), pressure_zero (by linarith : γ ≠ 0)])
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion
  · have hle : 0 ≤ s := hs.le
    simp only [signedPressureDeriv, hle, ↓reduceIte]
    exact hasDerivAt_pressure hs

/-- Global $C^1(\mathbb{R})$ regularity of $s \mapsto p(s) = |s|^\gamma$ for $\gamma > 1$. -/
theorem contDiff_pressure {γ : ℝ} (hγ : 1 < γ) : ContDiff ℝ 1 (pressure γ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_pressure_all hγ s).differentiableAt, ?_⟩
  have hdeq : deriv (pressure γ) = signedPressureDeriv γ := by
    ext s; exact (hasDerivAt_pressure_all hγ s).deriv
  rw [hdeq]
  refine Continuous.if_le (continuous_pressureDeriv hγ.le) (continuous_pressureDeriv hγ.le).neg
    continuous_const continuous_id fun x hx ↦ ?_
  subst hx; simp [pressureDeriv_zero hγ.ne']

/-- Global $C^1(\mathbb{R})$ regularity of $s \mapsto P(s) = |s|^\gamma / (\gamma - 1)$ for
$\gamma > 1$. -/
theorem contDiff_pressurePotential {γ : ℝ} (hγ : 1 < γ) : ContDiff ℝ 1 (pressurePotential γ) :=
  (contDiff_pressure hγ).div_const (γ - 1)

/-- Globally $C^1(\mathbb{R})$ affine extension of $P'$ from $[\delta, \infty)$ for $\delta > 0$,
matching $P'(\delta)$ and $P''(\delta) = p'(\delta) / \delta$ at $r = \delta$. -/
noncomputable def posPressurePotentialDeriv (γ δ r : ℝ) : ℝ :=
  if δ ≤ r then pressurePotentialDeriv γ r
  else pressurePotentialDeriv γ δ + (pressureDeriv γ δ / δ) * (r - δ)

lemma posPressurePotentialDeriv_def (γ δ r : ℝ) :
    posPressurePotentialDeriv γ δ r =
      if δ ≤ r then pressurePotentialDeriv γ r
      else pressurePotentialDeriv γ δ + (pressureDeriv γ δ / δ) * (r - δ) := by rfl

lemma posPressurePotentialDeriv_of_le {γ δ r : ℝ} (hr : δ ≤ r) :
    posPressurePotentialDeriv γ δ r = pressurePotentialDeriv γ r := by
  simp [posPressurePotentialDeriv_def, hr]

/-- Everywhere derivative of `posPressurePotentialDeriv γ δ` for $\gamma > 1$ and $\delta > 0$. -/
theorem hasDerivAt_posPressurePotentialDeriv {γ δ : ℝ} (hγ : 1 < γ) (hδ : 0 < δ) (r : ℝ) :
    HasDerivAt (posPressurePotentialDeriv γ δ) (pressureDeriv γ (max r δ) / max r δ) r := by
  let L : ℝ → ℝ := fun x ↦ pressurePotentialDeriv γ δ + (pressureDeriv γ δ / δ) * (x - δ)
  have hL : ∀ x, HasDerivAt L (pressureDeriv γ δ / δ) x := fun x ↦ by
    have hd := ((hasDerivAt_id x).sub_const δ).const_mul (pressureDeriv γ δ / δ)
    rw [mul_one] at hd
    exact hd.const_add (pressurePotentialDeriv γ δ)
  obtain hr | hreq | hr := lt_trichotomy r δ
  · rw [max_eq_right hr.le]
    refine (hL r).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr] with x hx
    have hnot : ¬ (δ ≤ x) := not_le_of_gt hx
    simp [posPressurePotentialDeriv_def, hnot, L]
  · rw [hreq, max_self]
    have hleft : HasDerivWithinAt (posPressurePotentialDeriv γ δ)
        (pressureDeriv γ δ / δ) (Iic δ) δ := by
      refine (hL δ).hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
      · rcases eq_or_lt_of_le hx with hxeq | hlt
        · simp [hxeq, posPressurePotentialDeriv_def, L]
        · have hnot : ¬ (δ ≤ x) := not_le_of_gt hlt
          simp [posPressurePotentialDeriv_def, hnot, L]
      · simp [posPressurePotentialDeriv_def, L]
    have hright : HasDerivWithinAt (posPressurePotentialDeriv γ δ)
        (pressureDeriv γ δ / δ) (Ici δ) δ :=
      (hasDerivAt_pressurePotentialDeriv hγ hδ).hasDerivWithinAt.congr
        (fun x hx ↦ posPressurePotentialDeriv_of_le hx) (posPressurePotentialDeriv_of_le le_rfl)
    have hunion := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion
  · rw [max_eq_left hr.le]
    refine (hasDerivAt_pressurePotentialDeriv hγ (hδ.trans hr)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with x hx
    exact posPressurePotentialDeriv_of_le (Set.mem_Ioi.mp hx).le

theorem deriv_posPressurePotentialDeriv {γ δ : ℝ} (hγ : 1 < γ) (hδ : 0 < δ) (r : ℝ) :
    deriv (posPressurePotentialDeriv γ δ) r = pressureDeriv γ (max r δ) / max r δ :=
  (hasDerivAt_posPressurePotentialDeriv hγ hδ r).deriv

theorem deriv_posPressurePotentialDeriv_of_le {γ δ r : ℝ} (hγ : 1 < γ) (hδ : 0 < δ)
    (hr : δ ≤ r) :
    deriv (posPressurePotentialDeriv γ δ) r = pressureDeriv γ r / r := by
  rw [deriv_posPressurePotentialDeriv hγ hδ r, max_eq_left hr]

/-- Global $C^1(\mathbb{R})$ regularity of `posPressurePotentialDeriv γ δ` for $\gamma > 1$ and
$\delta > 0$. -/
theorem contDiff_posPressurePotentialDeriv {γ δ : ℝ} (hγ : 1 < γ) (hδ : 0 < δ) :
    ContDiff ℝ 1 (posPressurePotentialDeriv γ δ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun r ↦ (hasDerivAt_posPressurePotentialDeriv hγ hδ r).differentiableAt, ?_⟩
  have hdeq : deriv (posPressurePotentialDeriv γ δ) =
      fun r ↦ pressureDeriv γ (max r δ) / max r δ := by
    ext r; exact deriv_posPressurePotentialDeriv hγ hδ r
  rw [hdeq]
  exact ((continuous_pressureDeriv hγ.le).comp (continuous_id.max continuous_const)).div
    (continuous_id.max continuous_const) fun r ↦ (hδ.trans_le (le_max_right r δ)).ne'

/-- $C^1$ regularity of $P'$ on $(0, \infty)$ for $\gamma > 1$. -/
theorem contDiffOn_pressurePotentialDeriv_Ioi {γ : ℝ} (hγ : 1 < γ) :
    ContDiffOn ℝ 1 (pressurePotentialDeriv γ) (Ioi 0) := by
  intro r hr
  have hpos : 0 < r / 2 := half_pos hr
  have hev : pressurePotentialDeriv γ =ᶠ[𝓝 r] posPressurePotentialDeriv γ (r / 2) := by
    filter_upwards [Ioi_mem_nhds (half_lt_self hr)] with x hx
    exact (posPressurePotentialDeriv_of_le (Set.mem_Ioi.mp hx).le).symm
  exact ((contDiff_posPressurePotentialDeriv hγ hpos).contDiffAt.congr_of_eventuallyEq
    hev).contDiffWithinAt

/-! ### 3. Strict convexity and uniqueness characterization -/

/-- Strict monotonicity of $P'$ on $[0, \infty)$ for $\gamma > 1$. -/
theorem strictMonoOn_pressurePotentialDeriv {γ : ℝ} (hγ : 1 < γ) :
    StrictMonoOn (pressurePotentialDeriv γ) (Ici 0) := by
  intro x hx y hy hxy
  rw [pressurePotentialDeriv_of_nonneg hx, pressurePotentialDeriv_of_nonneg hy]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx hxy (by linarith))
    (div_pos (by linarith) (by linarith))

theorem monotoneOn_pressurePotentialDeriv {γ : ℝ} (hγ : 1 < γ) :
    MonotoneOn (pressurePotentialDeriv γ) (Ici 0) :=
  (strictMonoOn_pressurePotentialDeriv hγ).monotoneOn

/-- Strict positivity $P(s \mid r) > 0$ for $\gamma > 1$, $s \ge 0$, $r > 0$, and $s \ne r$. -/
theorem relativePressurePotential_pos_of_ne {γ s r : ℝ} (hγ : 1 < γ) (hs : 0 ≤ s) (hr : 0 < r)
    (hne : s ≠ r) : 0 < relativePressurePotential γ s r := by
  rcases lt_or_gt_of_ne hne with hsr | hrs
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (pressurePotential γ)
      (pressurePotentialDeriv γ) hsr (continuous_pressurePotential (by linarith)).continuousOn
      fun x hx ↦ hasDerivAt_pressurePotential (hs.trans_lt hx.1)
    have hsub : pressurePotential γ r - pressurePotential γ s =
        pressurePotentialDeriv γ c * (r - s) :=
      (eq_div_iff (sub_ne_zero.mpr hsr.ne')).mp hslope |>.symm
    have hfc : pressurePotentialDeriv γ c < pressurePotentialDeriv γ r :=
      strictMonoOn_pressurePotentialDeriv hγ (Set.mem_Ici.mpr (hs.trans hc.1.le))
        (Set.mem_Ici.mpr hr.le) hc.2
    have hrew : relativePressurePotential γ s r =
        (pressurePotentialDeriv γ r - pressurePotentialDeriv γ c) * (r - s) := by
      rw [relativePressurePotential_def]; linarith
    rw [hrew]; exact mul_pos (sub_pos.mpr hfc) (sub_pos.mpr hsr)
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (pressurePotential γ)
      (pressurePotentialDeriv γ) hrs (continuous_pressurePotential (by linarith)).continuousOn
      fun x hx ↦ hasDerivAt_pressurePotential (hr.trans hx.1)
    have hsub : pressurePotential γ s - pressurePotential γ r =
        pressurePotentialDeriv γ c * (s - r) :=
      (eq_div_iff (sub_ne_zero.mpr hrs.ne')).mp hslope |>.symm
    have hfc : pressurePotentialDeriv γ r < pressurePotentialDeriv γ c :=
      strictMonoOn_pressurePotentialDeriv hγ (Set.mem_Ici.mpr hr.le)
        (Set.mem_Ici.mpr (hr.trans hc.1).le) hc.1
    have hrew : relativePressurePotential γ s r =
        (pressurePotentialDeriv γ c - pressurePotentialDeriv γ r) * (s - r) := by
      rw [relativePressurePotential_def]; linarith
    rw [hrew]; exact mul_pos (sub_pos.mpr hfc) (sub_pos.mpr hrs)

/-- Nonnegativity $P(s \mid r) \ge 0$ for $\gamma > 1$, $s \ge 0$, and $r > 0$. -/
theorem relativePressurePotential_nonneg {γ s r : ℝ} (hγ : 1 < γ) (hs : 0 ≤ s) (hr : 0 < r) :
    0 ≤ relativePressurePotential γ s r := by
  rcases eq_or_ne s r with rfl | hne
  · simp
  · exact (relativePressurePotential_pos_of_ne hγ hs hr hne).le

/-- Uniqueness characterization $P(s \mid r) = 0 \iff s = r$ for $\gamma > 1$, $s \ge 0$, and
$r > 0$. -/
theorem relativePressurePotential_eq_zero_iff {γ s r : ℝ} (hγ : 1 < γ) (hs : 0 ≤ s)
    (hr : 0 < r) : relativePressurePotential γ s r = 0 ↔ s = r := by
  refine ⟨fun h0 ↦ ?_, fun heq ↦ heq ▸ relativePressurePotential_self γ s⟩
  by_contra hne
  exact (relativePressurePotential_pos_of_ne hγ hs hr hne).ne' h0

/-- Nonnegativity $p(s \mid r) \ge 0$ for $\gamma > 1$, $s \ge 0$, and $r > 0$. -/
theorem relativePressure_nonneg {γ s r : ℝ} (hγ : 1 < γ) (hs : 0 ≤ s) (hr : 0 < r) :
    0 ≤ relativePressure γ s r := by
  rw [relativePressure_eq_mul_relativePressurePotential hγ]
  exact mul_nonneg (by linarith) (relativePressurePotential_nonneg hγ hs hr)

/-- Absolute-value growth identity $|p(s \mid r)| = (\gamma - 1) P(s \mid r)$ for $\gamma > 1$,
$s \ge 0$, and $r > 0$. -/
theorem abs_relativePressure_eq_mul_relativePressurePotential {γ s r : ℝ} (hγ : 1 < γ)
    (hs : 0 ≤ s) (hr : 0 < r) :
    |relativePressure γ s r| = (γ - 1) * relativePressurePotential γ s r := by
  rw [abs_of_nonneg (relativePressure_nonneg hγ hs hr),
    relativePressure_eq_mul_relativePressurePotential hγ]

/-! ### 4. Quadratic and far-field coercivity bounds -/

/-- Elementary power bound $s \le 1 + s^\gamma$ for $\gamma \ge 1$ and $s \ge 0$. -/
theorem self_le_one_add_rpow {γ s : ℝ} (hγ : 1 ≤ γ) (hs : 0 ≤ s) : s ≤ 1 + s ^ γ := by
  rcases le_or_gt s 1 with hs1 | hs1
  · linarith [Real.rpow_nonneg hs γ]
  · have h1 : s ^ (1 : ℝ) ≤ s ^ γ := Real.rpow_le_rpow_of_exponent_le hs1.le hγ
    rw [Real.rpow_one] at h1; linarith

/-- Elementary quadratic-to-power bound $s^2 \le 1 + s^\gamma$ for $\gamma \ge 2$ and $s \ge 0$. -/
theorem sq_le_one_add_rpow {γ s : ℝ} (hγ : 2 ≤ γ) (hs : 0 ≤ s) : s ^ 2 ≤ 1 + s ^ γ := by
  rcases le_or_gt s 1 with hs1 | hs1
  · have hsq : s ^ 2 ≤ 1 := by nlinarith
    linarith [Real.rpow_nonneg hs γ]
  · have h2 : s ^ (2 : ℝ) ≤ s ^ γ := Real.rpow_le_rpow_of_exponent_le hs1.le hγ
    rw [Real.rpow_two] at h2; linarith

/-- Uniform quadratic lower bound $\frac{\gamma}{2} a^{\gamma - 2} (s - r)^2 \le P(s \mid r)$ for
$\gamma \ge 2$ and $s, r \ge a > 0$. -/
theorem mul_sub_sq_le_relativePressurePotential {γ a s r : ℝ} (hγ : 2 ≤ γ) (ha : 0 < a)
    (hs : a ≤ s) (hr : a ≤ r) :
    (γ / 2) * a ^ (γ - 2) * (s - r) ^ 2 ≤ relativePressurePotential γ s r := by
  have hγ1 : 1 < γ := by linarith
  let k : ℝ := γ * a ^ (γ - 2)
  let h : ℝ → ℝ := fun x ↦ pressurePotentialDeriv γ x - pressurePotentialDeriv γ r - k * (x - r)
  have hhr : h r = 0 := by simp [h]
  have hdh : ∀ x ≥ a, HasDerivAt h (γ * x ^ (γ - 2) - k) x := fun x hax ↦ by
    have hx : 0 < x := ha.trans_le hax
    have hd1 := (hasDerivAt_pressurePotentialDeriv hγ1 hx).sub_const (pressurePotentialDeriv γ r)
    rw [pressureDeriv_div_self hx] at hd1
    have hd2 : HasDerivAt (fun y ↦ k * (y - r)) k x := by
      have hd0 := ((hasDerivAt_id x).sub_const r).const_mul k
      rwa [mul_one] at hd0
    exact hd1.sub hd2
  have hmono_h : MonotoneOn h (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a)
      (fun x hx ↦ (hdh x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hdh x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx ↦ ?_
    have hax : a ≤ x := interior_subset hx
    rw [(hdh x hax).deriv]
    have hpow : a ^ (γ - 2) ≤ x ^ (γ - 2) := Real.rpow_le_rpow ha.le hax (by linarith)
    dsimp [k]; nlinarith
  let g : ℝ → ℝ := fun x ↦ relativePressurePotential γ x r - (k / 2) * (x - r) ^ 2
  have hgr : g r = 0 := by simp [g]
  have hdg : ∀ x ≥ a, HasDerivAt g (h x) x := fun x hax ↦ by
    have hx : 0 < x := ha.trans_le hax
    have hd1 : HasDerivAt (fun y ↦ relativePressurePotential γ y r)
        (pressurePotentialDeriv γ x - pressurePotentialDeriv γ r) x := by
      have hp := hasDerivAt_pressurePotential (γ := γ) hx
      have hl : HasDerivAt (fun y ↦ pressurePotentialDeriv γ r * (y - r))
          (pressurePotentialDeriv γ r) x := by
        have hl0 := ((hasDerivAt_id x).sub_const r).const_mul (pressurePotentialDeriv γ r)
        rwa [mul_one] at hl0
      exact (hp.sub hl).sub_const (pressurePotential γ r)
    have hd2 : HasDerivAt (fun y ↦ (k / 2) * (y - r) ^ 2) (k * (x - r)) x := by
      have hsq0 := ((hasDerivAt_pow 2 (x - r)).comp x ((hasDerivAt_id x).sub_const r)).const_mul
        (k / 2)
      have hval : (k / 2) * (((2 : ℕ) : ℝ) * (x - r) ^ (2 - 1) * 1) = k * (x - r) := by
        norm_num; ring
      rw [hval] at hsq0
      exact hsq0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact hd1.sub hd2
  suffices hgs : 0 ≤ g s by
    have hk2 : k / 2 = (γ / 2) * a ^ (γ - 2) := by dsimp [k]; ring
    dsimp [g] at hgs; linarith
  rcases le_total r s with hrs | hsr
  · have hmono_g : MonotoneOn g (Ici r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici r)
        (fun x hx ↦ (hdg x (hr.trans hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hdg x (hr.trans (interior_subset hx))).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      have hrx : r ≤ x := interior_subset hx
      rw [(hdg x (hr.trans hrx)).deriv, ← hhr]
      exact hmono_h (Set.mem_Ici.mpr hr) (Set.mem_Ici.mpr (hr.trans hrx)) hrx
    rw [← hgr]
    exact hmono_g (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hrs) hrs
  · have hanti_g : AntitoneOn g (Icc a r) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a r)
        (fun x hx ↦ (hdg x hx.1).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hdg x (interior_subset hx).1).differentiableAt.differentiableWithinAt)
        fun x hx ↦ ?_
      have hxr : x ∈ Icc a r := interior_subset hx
      rw [(hdg x hxr.1).deriv, ← hhr]
      exact hmono_h (Set.mem_Ici.mpr hxr.1) (Set.mem_Ici.mpr hr) hxr.2
    rw [← hgr]
    exact hanti_g ⟨hs, hsr⟩ ⟨hr, le_rfl⟩ hsr

/-- Repaired coercivity estimate for `relativePressurePotential`: for $\gamma \ge 2$ and
$\delta \in (0, 1/2)$, there exists $c_\delta > 0$ such that for all $r \in [\delta, \delta^{-1}]$,
$c_\delta (s - r)^2 \le P(s \mid r)$ on $[\delta/4, 4\delta^{-1}]$ and
$c_\delta (1 + s^\gamma) \le P(s \mid r)$ for all $s \ge 0$ outside $[\delta/2, 2\delta^{-1}]$. -/
theorem exists_relativePressurePotential_coercive {γ δ : ℝ} (hγ : 2 ≤ γ) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 2) :
    ∃ c > 0, ∀ r ∈ Icc δ δ⁻¹,
      (∀ s ∈ Icc (δ / 4) (4 * δ⁻¹), c * (s - r) ^ 2 ≤ relativePressurePotential γ s r) ∧
      (∀ s, 0 ≤ s → s ∉ Icc (δ / 2) (2 * δ⁻¹) →
        c * (1 + s ^ γ) ≤ relativePressurePotential γ s r) := by
  have hγ1 : 1 < γ := by linarith
  have hc1_pos : 0 < (γ / 2) * (δ / 4) ^ (γ - 2) :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)
  have he_low_pos : 0 < relativePressurePotential γ (1 / 2) 1 :=
    relativePressurePotential_pos_of_ne hγ1 (by positivity) zero_lt_one (by norm_num)
  have he_high_pos : 0 < relativePressurePotential γ 1 (1 / 2) :=
    relativePressurePotential_pos_of_ne hγ1 zero_le_one (by positivity) (by norm_num)
  let c₁ : ℝ := (γ / 2) * (δ / 4) ^ (γ - 2)
  let c₂ : ℝ := δ ^ γ * relativePressurePotential γ (1 / 2) 1 / 2
  let c₃ : ℝ := relativePressurePotential γ 1 (1 / 2) / 2
  let c : ℝ := min c₁ (min c₂ c₃)
  have hc_pos : 0 < c :=
    lt_min hc1_pos (lt_min (div_pos (mul_pos (Real.rpow_pos_of_pos hδ0 γ) he_low_pos) zero_lt_two)
      (div_pos he_high_pos zero_lt_two))
  have hc1 : c ≤ c₁ := min_le_left _ _
  have hc2 : c ≤ c₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hc3 : c ≤ c₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc_pos, fun r hr ↦ ⟨fun s hs ↦ ?_, fun s hs0 hs_out ↦ ?_⟩⟩
  · calc
      c * (s - r) ^ 2 ≤ c₁ * (s - r) ^ 2 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)
      _ ≤ relativePressurePotential γ s r :=
        mul_sub_sq_le_relativePressurePotential hγ (by linarith) hs.1 (by linarith [hr.1])
  · have hsplit : s < δ / 2 ∨ 2 * δ⁻¹ < s := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs_out; exact hs_out
    rcases hsplit with hsmall | hlarge
    · have hs1 : s ≤ 1 := by linarith
      have hpow1 : 1 + s ^ γ ≤ 2 := by
        have hp : s ^ γ ≤ 1 ^ γ := Real.rpow_le_rpow hs0 hs1 (by linarith)
        rw [Real.one_rpow] at hp; linarith
      have hstep1 : relativePressurePotential γ (δ / 2) δ ≤
          relativePressurePotential γ (δ / 2) r := by
        rw [relativePressurePotential_three_point γ (δ / 2) δ r]
        have h1 : 0 ≤ relativePressurePotential γ δ r :=
          relativePressurePotential_nonneg hγ1 hδ0.le (hδ0.trans_le hr.1)
        have h2 : pressurePotentialDeriv γ δ - pressurePotentialDeriv γ r ≤ 0 :=
          sub_nonpos.mpr (monotoneOn_pressurePotentialDeriv hγ1 (Set.mem_Ici.mpr hδ0.le)
            (Set.mem_Ici.mpr (hδ0.le.trans hr.1)) hr.1)
        have h3 : 0 ≤ (pressurePotentialDeriv γ δ - pressurePotentialDeriv γ r) * (δ / 2 - δ) :=
          mul_nonneg_of_nonpos_of_nonpos h2 (by linarith)
        linarith
      have hstep2 : relativePressurePotential γ (δ / 2) r ≤
          relativePressurePotential γ s r := by
        rw [relativePressurePotential_three_point γ s (δ / 2) r]
        have h1 : 0 ≤ relativePressurePotential γ s (δ / 2) :=
          relativePressurePotential_nonneg hγ1 hs0 (half_pos hδ0)
        have h2 : pressurePotentialDeriv γ (δ / 2) - pressurePotentialDeriv γ r ≤ 0 :=
          sub_nonpos.mpr (monotoneOn_pressurePotentialDeriv hγ1 (Set.mem_Ici.mpr (half_pos hδ0).le)
            (Set.mem_Ici.mpr (hδ0.le.trans hr.1)) (by linarith [hr.1]))
        have h3 : 0 ≤ (pressurePotentialDeriv γ (δ / 2) - pressurePotentialDeriv γ r) *
            (s - δ / 2) := mul_nonneg_of_nonpos_of_nonpos h2 (by linarith)
        linarith
      have hscale : relativePressurePotential γ (δ / 2) δ =
          δ ^ γ * relativePressurePotential γ (1 / 2) 1 := by
        have hmul := relativePressurePotential_mul hγ1 hδ0.le (1 / 2) 1
        ring_nf at hmul ⊢; exact hmul
      calc
        c * (1 + s ^ γ) ≤ c₂ * 2 :=
          mul_le_mul hc2 hpow1 (by positivity) (le_trans hc_pos.le hc2)
        _ = δ ^ γ * relativePressurePotential γ (1 / 2) 1 := by dsimp [c₂]; ring
        _ = relativePressurePotential γ (δ / 2) δ := hscale.symm
        _ ≤ relativePressurePotential γ s r := hstep1.trans hstep2
    · have hinv_gt : 2 < δ⁻¹ :=
        (lt_inv_comm₀ zero_lt_two hδ0).mpr (by simpa [one_div] using hδ)
      have hs1 : 1 ≤ s := by linarith
      have hpow_ge : 1 + s ^ γ ≤ 2 * s ^ γ := by
        have hp : (1 : ℝ) ^ γ ≤ s ^ γ := Real.rpow_le_rpow zero_le_one hs1 (by linarith)
        rw [Real.one_rpow] at hp; linarith
      have hrs2 : r ≤ s / 2 := by linarith [hr.2]
      have hs2_nonneg : 0 ≤ s / 2 := by linarith
      have hstep : relativePressurePotential γ s (s / 2) ≤ relativePressurePotential γ s r := by
        rw [relativePressurePotential_three_point γ s (s / 2) r]
        have h1 : 0 ≤ relativePressurePotential γ (s / 2) r :=
          relativePressurePotential_nonneg hγ1 hs2_nonneg (hδ0.trans_le hr.1)
        have h2 : 0 ≤ pressurePotentialDeriv γ (s / 2) - pressurePotentialDeriv γ r :=
          sub_nonneg.mpr (monotoneOn_pressurePotentialDeriv hγ1
            (Set.mem_Ici.mpr (hδ0.le.trans hr.1)) (Set.mem_Ici.mpr hs2_nonneg) hrs2)
        have h3 : 0 ≤ (pressurePotentialDeriv γ (s / 2) - pressurePotentialDeriv γ r) *
            (s - s / 2) := mul_nonneg h2 (by linarith)
        linarith
      have hscale : relativePressurePotential γ s (s / 2) =
          s ^ γ * relativePressurePotential γ 1 (1 / 2) := by
        have hmul := relativePressurePotential_mul hγ1 hs0 1 (1 / 2)
        ring_nf at hmul ⊢; exact hmul
      calc
        c * (1 + s ^ γ) ≤ c₃ * (2 * s ^ γ) :=
          mul_le_mul hc3 hpow_ge (by positivity) (le_trans hc_pos.le hc3)
        _ = s ^ γ * relativePressurePotential γ 1 (1 / 2) := by dsimp [c₃]; ring
        _ = relativePressurePotential γ s (s / 2) := hscale.symm
        _ ≤ relativePressurePotential γ s r := hstep

/-! ### 5. Counterexample to the uninverted outer cutoff -/

/-- Equivalence between $\delta \in (0, 1/2)$ and the cutoff separation
$0 < \delta \land 4\delta < \delta^{-1}$. -/
theorem mem_Ioo_zero_half_iff_four_mul_lt_inv {δ : ℝ} :
    δ ∈ Ioo (0 : ℝ) (1 / 2) ↔ 0 < δ ∧ 4 * δ < δ⁻¹ := by
  refine ⟨fun ⟨h0, hhalf⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, h4⟩ ↦ ⟨h0, ?_⟩⟩
  · have h2 : 2 < δ⁻¹ := (lt_inv_comm₀ zero_lt_two h0).mpr (by simpa [one_div] using hhalf)
    linarith
  · have hsq : (2 * δ) ^ 2 < 1 ^ 2 := by
      have hmul := mul_lt_mul_of_pos_right h4 h0
      rw [inv_mul_cancel₀ h0.ne'] at hmul; nlinarith
    have hlt : 2 * δ < 1 := by nlinarith
    linarith

/-- Counterexample to the uninverted outer cutoff $s \notin [\delta/2, 2\delta]$: for every
$\gamma \in \mathbb{R}$, $\delta \in (0, 1/2)$, and $c > 0$, choosing
$r = 1 \in (\delta, \delta^{-1})$ and $s = 1 \notin [\delta/2, 2\delta]$ gives
$P(s \mid r) = 0 < c(1 + s^\gamma)$. -/
theorem erratum_inverted_cutoff_coercivity_false (γ : ℝ) {δ c : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hc : 0 < c) :
    ∃ r ∈ Ioo δ δ⁻¹, ∃ s ≥ 0, s ∉ Icc (δ / 2) (2 * δ) ∧
      relativePressurePotential γ s r < c * (1 + s ^ γ) := by
  have h1_lt_inv : 1 < δ⁻¹ := one_lt_inv_iff₀.mpr ⟨hδ.1, by linarith [hδ.2]⟩
  refine ⟨1, ⟨by linarith [hδ.2], h1_lt_inv⟩, 1, zero_le_one, ?_, ?_⟩
  · rw [Set.mem_Icc]
    rintro ⟨_, hle⟩
    linarith [hδ.2]
  · rw [relativePressurePotential_self, Real.one_rpow]
    linarith

end Papers.arxiv_2412_09590
