module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Peraza, Martin Reiris, "Static
   vacuum 3+1 black holes that cannot be put into stationary rotation", arXiv:2407.16960 (v1),
   https://arxiv.org/abs/2407.16960. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Myers / Korotkin--Nicolai Static Periodic Black Holes

This module formalizes the geometric parameters, potentials, horizon area, pole-to-pole axis
distance, and asymptotic Smarr-type relations for the periodic static vacuum $3+1$ black holes
studied by Myers (1987) and Korotkin--Nicolai (1994) (`arXiv:2407.16960v1`, Sections 1.1, 1.4,
and 2.2).

## Main declarations

- `Papers.«arxiv-2407.16960».MKNBlackHole`: a periodic static vacuum black hole parameterized by
  period $L > 0$ and horizon half-length $m > 0$ satisfying $2m < L$.
- `Papers.«arxiv-2407.16960».MKNBlackHole.kasnerExponent`: the Kasner exponent $\alpha = 4m/L \in
  (0, 2)$.
- `Papers.«arxiv-2407.16960».schwarzschildPotential`: the single-horizon Weyl--Papapetrou seed
  potential $\omega_S(z, \rho)$.
- `Papers.«arxiv-2407.16960».MKNBlackHole.axisExpPotential`: the Korotkin--Nicolai closed-form
  expression for $e^{\omega_{\mathrm{MKN}}(z, 0)}$ along the symmetry axis $z \in (m, L/2)$.
- `Papers.«arxiv-2407.16960».MKNBlackHole.horizonSurfaceGravity`,
  `Papers.«arxiv-2407.16960».MKNBlackHole.horizonArea`,
  `Papers.«arxiv-2407.16960».MKNBlackHole.poleAxisDistance`: the horizon surface gravity
  $|\nabla N|_H$, horizon area
  $A = 8\pi m L \frac{\Gamma(1 - 2m/L)}{\Gamma(2m/L)} e^{-4\gamma m/L}$,
  and axis integral $D = \int_m^{L/2} e^{-\omega(z, 0)/2}\,dz$.
- `Papers.«arxiv-2407.16960».LewisAsymptoticRod`: the Lewis cylindrical rod asymptotic coefficients
  and Smarr-type identity $(1 - a) L / 4 = m + 2 \Omega J$ giving $L / m > 4$.

## Source correspondence

- `\label{MKNM}`, `\label{KASA}`, `\label{omega_Sch}` (Section 1.1):
  `MKNBlackHole`, `MKNBlackHole.kasnerExponent`, `schwarzschildPotential`.
- `\label{ASF1}`, `\label{ASF2}`, `\label{SI}` (Section 1.4):
  `LewisAsymptoticRod`, `LewisAsymptoticRod.weyl_algebraic_relation`,
  `LewisAsymptoticRod.four_lt_period_div_mass`.
- `\label{AE}`, `\label{wA}`, `\label{AFORMULA}` (Section 2.2):
  `MKNBlackHole.axisExpPotential`, `MKNBlackHole.hasDerivAt_axisExpExtended_pole`,
  `MKNBlackHole.horizonSurfaceGravity`, `MKNBlackHole.horizonArea`,
  `MKNBlackHole.horizonArea_mul_surfaceGravity`, `MKNBlackHole.poleAxisDistance`.
-/

@[expose] public section

open Real Set MeasureTheory intervalIntegral Filter
open scoped Topology

namespace Papers.arxiv_2407_16960

/-- A quotient Myers / Korotkin--Nicolai (MKN) static vacuum $3+1$ black hole with a single
spherical horizon of Weyl--Papapetrou coordinate half-length $m > 0$ inside a spatial cylinder of
period $L > 2m$. -/
@[ext]
structure MKNBlackHole where
  /-- The Weyl--Papapetrou spatial period $L > 0$. -/
  period : ℝ
  /-- The Weyl--Papapetrou horizon half-length $m > 0$. -/
  horizonHalfLength : ℝ
  /-- Positivity of the period $L$. -/
  period_pos : 0 < period
  /-- Positivity of the horizon half-length $m$. -/
  horizonHalfLength_pos : 0 < horizonHalfLength
  /-- Non-overlapping horizon condition $2m < L$ (equivalently $m < L/2$). -/
  two_mul_horizonHalfLength_lt_period : 2 * horizonHalfLength < period

namespace MKNBlackHole

variable (bh : MKNBlackHole)

/-- Half-period $L / 2$ of the MKN quotient cylinder. -/
noncomputable def halfPeriod : ℝ := bh.period / 2

theorem halfPeriod_def : bh.halfPeriod = bh.period / 2 := rfl

theorem horizonHalfLength_lt_halfPeriod : bh.horizonHalfLength < bh.halfPeriod := by
  unfold halfPeriod
  linarith [bh.two_mul_horizonHalfLength_lt_period]

theorem halfPeriod_pos : 0 < bh.halfPeriod :=
  lt_trans bh.horizonHalfLength_pos bh.horizonHalfLength_lt_halfPeriod

/-- Dimensionless horizon-to-period ratio $u = 2m / L \in (0, 1)$. -/
noncomputable def horizonRatio : ℝ := 2 * bh.horizonHalfLength / bh.period

theorem horizonRatio_def : bh.horizonRatio = 2 * bh.horizonHalfLength / bh.period := rfl

theorem horizonRatio_pos : 0 < bh.horizonRatio :=
  div_pos (mul_pos zero_lt_two bh.horizonHalfLength_pos) bh.period_pos

theorem horizonRatio_lt_one : bh.horizonRatio < 1 :=
  (div_lt_one bh.period_pos).mpr bh.two_mul_horizonHalfLength_lt_period

theorem one_sub_horizonRatio_pos : 0 < 1 - bh.horizonRatio :=
  sub_pos.mpr bh.horizonRatio_lt_one

/-- Scale-invariant geometric ratio $L / m > 2$ of an MKN black hole. -/
noncomputable def periodMassRatio : ℝ := bh.period / bh.horizonHalfLength

theorem periodMassRatio_def : bh.periodMassRatio = bh.period / bh.horizonHalfLength := rfl

theorem two_lt_periodMassRatio : 2 < bh.periodMassRatio :=
  (lt_div_iff₀ bh.horizonHalfLength_pos).mpr bh.two_mul_horizonHalfLength_lt_period

theorem periodMassRatio_pos : 0 < bh.periodMassRatio :=
  lt_trans zero_lt_two bh.two_lt_periodMassRatio

theorem periodMassRatio_eq_two_div_horizonRatio :
    bh.periodMassRatio = 2 / bh.horizonRatio := by
  unfold periodMassRatio horizonRatio
  field_simp [bh.period_pos.ne', bh.horizonHalfLength_pos.ne']

/-- Asymptotic Kasner exponent $\alpha = 4m / L \in (0, 2)$ of the MKN solution (`\label{KASA}`). -/
noncomputable def kasnerExponent : ℝ := 4 * bh.horizonHalfLength / bh.period

theorem kasnerExponent_def : bh.kasnerExponent = 4 * bh.horizonHalfLength / bh.period := rfl

theorem kasnerExponent_pos : 0 < bh.kasnerExponent :=
  div_pos (mul_pos (by norm_num) bh.horizonHalfLength_pos) bh.period_pos

theorem kasnerExponent_lt_two : bh.kasnerExponent < 2 := by
  unfold kasnerExponent
  rw [div_lt_iff₀ bh.period_pos]
  linarith [bh.two_mul_horizonHalfLength_lt_period]

theorem kasner_smarr_identity :
    bh.kasnerExponent * (bh.period / 4) = bh.horizonHalfLength := by
  unfold kasnerExponent
  field_simp [bh.period_pos.ne']

/-- Rescaling $(L, m) \mapsto (\lambda L, \lambda m)$ for $\lambda > 0$. -/
noncomputable def rescale {c : ℝ} (hc : 0 < c) : MKNBlackHole where
  period := c * bh.period
  horizonHalfLength := c * bh.horizonHalfLength
  period_pos := mul_pos hc bh.period_pos
  horizonHalfLength_pos := mul_pos hc bh.horizonHalfLength_pos
  two_mul_horizonHalfLength_lt_period := by
    have h := mul_lt_mul_of_pos_left bh.two_mul_horizonHalfLength_lt_period hc
    linarith

@[simp]
theorem periodMassRatio_rescale {c : ℝ} (hc : 0 < c) :
    (bh.rescale hc).periodMassRatio = bh.periodMassRatio := by
  unfold rescale periodMassRatio
  exact mul_div_mul_left _ _ hc.ne'

/-- Regularized Korotkin--Nicolai axis factor $g(z)$ on $z \in [m, L/2]$ obtained by factoring out
$(z - m)/L$ from $\Gamma((z - m)/L)$ via $\Gamma(1 + x) = x \Gamma(x)$ (`\label{wA}`). -/
noncomputable def axisRegularFactor (z : ℝ) : ℝ :=
  (1 / bh.period) * exp (4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
    (Gamma ((z + bh.horizonHalfLength) / bh.period) *
      Gamma (1 - (z - bh.horizonHalfLength) / bh.period)) /
    (Gamma (1 + (z - bh.horizonHalfLength) / bh.period) *
      Gamma (1 - (z + bh.horizonHalfLength) / bh.period))

/-- Korotkin--Nicolai closed-form expression for $e^{\omega_{\mathrm{MKN}}(z, 0)}$ along the
symmetry axis $\rho = 0$, $z \in (m, L/2)$ (`\label{wA}`). -/
noncomputable def axisExpPotential (z : ℝ) : ℝ :=
  exp (4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
    (Gamma ((z + bh.horizonHalfLength) / bh.period) *
      Gamma (1 - (z - bh.horizonHalfLength) / bh.period)) /
    (Gamma ((z - bh.horizonHalfLength) / bh.period) *
      Gamma (1 - (z + bh.horizonHalfLength) / bh.period))

theorem axisExpPotential_def (z : ℝ) :
    bh.axisExpPotential z =
      exp (4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
        (Gamma ((z + bh.horizonHalfLength) / bh.period) *
          Gamma (1 - (z - bh.horizonHalfLength) / bh.period)) /
        (Gamma ((z - bh.horizonHalfLength) / bh.period) *
          Gamma (1 - (z + bh.horizonHalfLength) / bh.period)) := rfl

/-- Smooth extension of $e^{\omega_{\mathrm{MKN}}(z, 0)}$ to $z \in [m, L/2]$ vanishing at the
horizon pole $z = m$, satisfying $f(z) = (z - m)\,g(z)$. -/
noncomputable def axisExpExtended (z : ℝ) : ℝ :=
  (z - bh.horizonHalfLength) * bh.axisRegularFactor z

theorem axisExpPotential_eq_axisExpExtended {z : ℝ} (hz : bh.horizonHalfLength < z) :
    bh.axisExpPotential z = bh.axisExpExtended z := by
  have hx_pos : 0 < (z - bh.horizonHalfLength) / bh.period :=
    div_pos (sub_pos.mpr hz) bh.period_pos
  have hrec : Gamma ((z - bh.horizonHalfLength) / bh.period + 1) =
      ((z - bh.horizonHalfLength) / bh.period) *
        Gamma ((z - bh.horizonHalfLength) / bh.period) :=
    Gamma_add_one hx_pos.ne'
  rw [add_comm] at hrec
  unfold axisExpPotential axisExpExtended axisRegularFactor
  rw [hrec]
  have hzm : z - bh.horizonHalfLength ≠ 0 := (sub_pos.mpr hz).ne'
  have hL : bh.period ≠ 0 := bh.period_pos.ne'
  field_simp [hzm, hL]

theorem axisRegularFactor_at_pole :
    bh.axisRegularFactor bh.horizonHalfLength =
      (1 / bh.period) * exp (4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
        Gamma bh.horizonRatio / Gamma (1 - bh.horizonRatio) := by
  unfold axisRegularFactor horizonRatio
  have h1 : (bh.horizonHalfLength + bh.horizonHalfLength) / bh.period =
      2 * bh.horizonHalfLength / bh.period := by ring
  simp only [sub_self, zero_div, sub_zero, add_zero, Gamma_one, mul_one, h1]
  ring

theorem differentiableAt_axisRegularFactor_pole :
    DifferentiableAt ℝ bh.axisRegularFactor bh.horizonHalfLength := by
  have hL : bh.period ≠ 0 := bh.period_pos.ne'
  have h1_pos : 0 < (bh.horizonHalfLength + bh.horizonHalfLength) / bh.period := by
    have : (bh.horizonHalfLength + bh.horizonHalfLength) / bh.period = bh.horizonRatio := by
      unfold horizonRatio; ring
    rw [this]; exact bh.horizonRatio_pos
  have h4_pos : 0 < 1 - (bh.horizonHalfLength + bh.horizonHalfLength) / bh.period := by
    have : (bh.horizonHalfLength + bh.horizonHalfLength) / bh.period = bh.horizonRatio := by
      unfold horizonRatio; ring
    rw [this]; exact bh.one_sub_horizonRatio_pos
  have hG1 : DifferentiableAt ℝ (fun z ↦ Gamma ((z + bh.horizonHalfLength) / bh.period))
      bh.horizonHalfLength :=
    (differentiableAt_Gamma
      (fun k h ↦ by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).comp _ (by fun_prop)
  have hG2 : DifferentiableAt ℝ (fun z ↦ Gamma (1 - (z - bh.horizonHalfLength) / bh.period))
      bh.horizonHalfLength := by
    refine (differentiableAt_Gamma (fun k h ↦ ?_)).comp _ (by fun_prop)
    simp only [sub_self, zero_div, sub_zero] at h
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hG3 : DifferentiableAt ℝ (fun z ↦ Gamma (1 + (z - bh.horizonHalfLength) / bh.period))
      bh.horizonHalfLength := by
    refine (differentiableAt_Gamma (fun k h ↦ ?_)).comp _ (by fun_prop)
    simp only [sub_self, zero_div, add_zero] at h
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hG4 : DifferentiableAt ℝ (fun z ↦ Gamma (1 - (z + bh.horizonHalfLength) / bh.period))
      bh.horizonHalfLength :=
    (differentiableAt_Gamma
      (fun k h ↦ by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).comp _ (by fun_prop)
  have hden : Gamma (1 + (bh.horizonHalfLength - bh.horizonHalfLength) / bh.period) *
      Gamma (1 - (bh.horizonHalfLength + bh.horizonHalfLength) / bh.period) ≠ 0 := by
    simp only [sub_self, zero_div, add_zero, Gamma_one, one_mul]
    exact (Gamma_pos_of_pos h4_pos).ne'
  unfold axisRegularFactor
  fun_prop (disch := assumption)

/-- Derivative of the extended axis potential $e^{\omega(z, 0)}$ at the horizon pole $z = m$,
giving $2 |\nabla N|_H = \frac{1}{L} \frac{\Gamma(2m/L)}{\Gamma(1 - 2m/L)} e^{4\gamma m/L}$. -/
theorem hasDerivAt_axisExpExtended_pole :
    HasDerivAt bh.axisExpExtended
      ((1 / bh.period) * exp (4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
        Gamma bh.horizonRatio / Gamma (1 - bh.horizonRatio))
      bh.horizonHalfLength := by
  have hid : HasDerivAt (fun z ↦ z - bh.horizonHalfLength) 1 bh.horizonHalfLength :=
    (hasDerivAt_id bh.horizonHalfLength).sub_const bh.horizonHalfLength
  have hprod := hid.fun_mul bh.differentiableAt_axisRegularFactor_pole.hasDerivAt
  convert hprod using 1
  · rfl
  · simp [bh.axisRegularFactor_at_pole]

/-- Horizon surface gravity $|\nabla N|_H = \frac{1}{2L} \frac{\Gamma(2m/L)}{\Gamma(1 - 2m/L)}
e^{4\gamma m/L}$ of an MKN black hole (Section 2.2, eq. (29)). -/
noncomputable def horizonSurfaceGravity : ℝ :=
  (1 / (2 * bh.period)) * (Gamma bh.horizonRatio / Gamma (1 - bh.horizonRatio)) *
    exp (4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period)

theorem horizonSurfaceGravity_pos : 0 < bh.horizonSurfaceGravity := by
  unfold horizonSurfaceGravity
  have hL : 0 < 2 * bh.period := mul_pos zero_lt_two bh.period_pos
  have hG1 : 0 < Gamma bh.horizonRatio := Gamma_pos_of_pos bh.horizonRatio_pos
  have hG2 : 0 < Gamma (1 - bh.horizonRatio) := Gamma_pos_of_pos bh.one_sub_horizonRatio_pos
  positivity

/-- Horizon area $A = 8\pi m L \frac{\Gamma(1 - 2m/L)}{\Gamma(2m/L)} e^{-4\gamma m/L}$ of an MKN
black hole (`\label{AFORMULA}`). -/
noncomputable def horizonArea : ℝ :=
  8 * Real.pi * bh.horizonHalfLength * bh.period *
    (Gamma (1 - bh.horizonRatio) / Gamma bh.horizonRatio) *
    exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period)

theorem horizonArea_def :
    bh.horizonArea =
      8 * Real.pi * bh.horizonHalfLength * bh.period *
        (Gamma (1 - bh.horizonRatio) / Gamma bh.horizonRatio) *
        exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) := rfl

theorem horizonArea_pos : 0 < bh.horizonArea := by
  unfold horizonArea
  have hpi : 0 < Real.pi := Real.pi_pos
  have hm : 0 < bh.horizonHalfLength := bh.horizonHalfLength_pos
  have hL : 0 < bh.period := bh.period_pos
  have hG1 : 0 < Gamma bh.horizonRatio := Gamma_pos_of_pos bh.horizonRatio_pos
  have hG2 : 0 < Gamma (1 - bh.horizonRatio) := Gamma_pos_of_pos bh.one_sub_horizonRatio_pos
  positivity

/-- Smarr / Komar mass-area-surface-gravity relation $A |\nabla N|_H = 4\pi m$ (`\label{AE}`). -/
theorem horizonArea_mul_surfaceGravity :
    bh.horizonArea * bh.horizonSurfaceGravity = 4 * Real.pi * bh.horizonHalfLength := by
  unfold horizonArea horizonSurfaceGravity
  have hL : bh.period ≠ 0 := bh.period_pos.ne'
  have hG1 : Gamma bh.horizonRatio ≠ 0 := (Gamma_pos_of_pos bh.horizonRatio_pos).ne'
  have hG2 : Gamma (1 - bh.horizonRatio) ≠ 0 :=
    (Gamma_pos_of_pos bh.one_sub_horizonRatio_pos).ne'
  have hexp : exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
      exp (4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) = 1 := by
    rw [← exp_add]
    have : -4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period +
        4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period = 0 := by ring
    rw [this, exp_zero]
  calc
    8 * Real.pi * bh.horizonHalfLength * bh.period *
        (Gamma (1 - bh.horizonRatio) / Gamma bh.horizonRatio) *
        exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
      ((1 / (2 * bh.period)) * (Gamma bh.horizonRatio / Gamma (1 - bh.horizonRatio)) *
        exp (4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period))
      = 4 * Real.pi * bh.horizonHalfLength * (bh.period / bh.period) *
          (Gamma (1 - bh.horizonRatio) / Gamma (1 - bh.horizonRatio)) *
          (Gamma bh.horizonRatio / Gamma bh.horizonRatio) *
          (exp (-4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period) *
            exp (4 * eulerMascheroniConstant * bh.horizonHalfLength / bh.period)) := by ring
    _ = 4 * Real.pi * bh.horizonHalfLength := by
      rw [div_self hL, div_self hG2, div_self hG1, hexp]
      ring

/-- Axis distance integral $D = \int_m^{L/2} e^{-\omega_{\mathrm{MKN}}(z, 0)/2}\,dz$ from the
horizon pole $z = m$ to the midpoint $z = L/2$ (Section 2.2, eq. (32)). -/
noncomputable def poleAxisDistance : ℝ :=
  ∫ z in bh.horizonHalfLength..bh.halfPeriod, (bh.axisExpPotential z) ^ (-(1 / 2 : ℝ))

end MKNBlackHole

/-- Single-horizon Schwarzschild Weyl--Papapetrou seed potential $\omega_S(z, \rho)$ of mass $m$
(`\label{omega_Sch}`). -/
noncomputable def schwarzschildPotential (m z ρ : ℝ) : ℝ :=
  log ((Real.sqrt ((z - m) ^ 2 + ρ ^ 2) + Real.sqrt ((z + m) ^ 2 + ρ ^ 2) - 2 * m) /
    (Real.sqrt ((z - m) ^ 2 + ρ ^ 2) + Real.sqrt ((z + m) ^ 2 + ρ ^ 2) + 2 * m))

/-- Along the symmetry axis $\rho = 0$ outside the horizon ($z > m > 0$), the Schwarzschild seed
potential simplifies to $\omega_S(z, 0) = \ln\frac{z - m}{z + m}$. -/
theorem schwarzschildPotential_axis {m z : ℝ} (hm : 0 < m) (hz : m < z) :
    schwarzschildPotential m z 0 = log ((z - m) / (z + m)) := by
  unfold schwarzschildPotential
  have h1 : Real.sqrt ((z - m) ^ 2 + 0 ^ 2) = z - m := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq (sub_nonneg.mpr hz.le)]
  have h2 : Real.sqrt ((z + m) ^ 2 + 0 ^ 2) = z + m := by
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_sq (by linarith : 0 ≤ z + m)]
  rw [h1, h2]
  congr 1
  have hnum : z - m + (z + m) - 2 * m = 2 * (z - m) := by ring
  have hden : z - m + (z + m) + 2 * m = 2 * (z + m) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]

/-- Lewis (1932) / van Stockum (1937) infinite rotating cylindrical rod asymptotic model with
parameter $a \in (0, 1)$, constants $b, c \in \mathbb{R}$, period $L > 0$, mass $m > 0$, horizon
angular velocity $\Omega$, and Komar angular momentum $J$ (`\label{ASF1}`, `\label{ASF2}`,
`\label{SI}`). -/
structure LewisAsymptoticRod where
  /-- Spatial period $L > 0$. -/
  period : ℝ
  /-- Horizon mass / half-length $m > 0$. -/
  mass : ℝ
  /-- Lewis rod parameter $a \in (0, 1)$. -/
  a : ℝ
  /-- Integration constant $b \in \mathbb{R}$. -/
  b : ℝ
  /-- Integration constant $c > 0$. -/
  c : ℝ
  /-- Komar angular momentum $J \ne 0$. -/
  angularMomentum : ℝ
  /-- Horizon angular velocity $\Omega$. -/
  angularVelocity : ℝ
  /-- Positivity of $L$. -/
  period_pos : 0 < period
  /-- Positivity of $m$. -/
  mass_pos : 0 < mass
  /-- Lower bound $0 < a$. -/
  a_pos : 0 < a
  /-- Upper bound $a < 1$ from the lapse maximum principle. -/
  a_lt_one : a < 1
  /-- Positivity of $c$. -/
  c_pos : 0 < c
  /-- Non-zero Komar angular momentum $J \ne 0$. -/
  angularMomentum_ne_zero : angularMomentum ≠ 0
  /-- Positivity of $\Omega J > 0$. -/
  omega_mul_J_pos : 0 < angularVelocity * angularMomentum
  /-- Asymptotic Smarr-type mass identity $(1 - a) L / 4 = m + 2 \Omega J$. -/
  smarr_identity : (1 - a) * (period / 4) = mass + 2 * angularVelocity * angularMomentum

namespace LewisAsymptoticRod

variable (rod : LewisAsymptoticRod)

/-- Specific angular momentum parameter $w = 8J / L \ne 0$. -/
noncomputable def wParam : ℝ := 8 * rod.angularMomentum / rod.period

theorem wParam_ne_zero : rod.wParam ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) rod.angularMomentum_ne_zero) rod.period_pos.ne'

/-- Lewis metric coefficient $V(\rho) = \frac{2a}{|w|} e^{-b} \rho^{1 - a}$ (`\label{ASF1}`). -/
noncomputable def metricV (ρ : ℝ) : ℝ :=
  (2 * rod.a / |rod.wParam|) * exp (-rod.b) * ρ ^ (1 - rod.a)

/-- Lewis metric coefficient $W(\rho) = \mathrm{sgn}(w) e^{-b} \rho^{1 - a}$ (`\label{ASF1}`). -/
noncomputable def metricW (ρ : ℝ) : ℝ :=
  (rod.wParam / |rod.wParam|) * exp (-rod.b) * ρ ^ (1 - rod.a)

/-- Lewis metric coefficient $\eta(\rho) = \frac{|w|}{2a}(e^b \rho^{1+a} - e^{-b} \rho^{1-a})$
(`\label{ASF2}`). -/
noncomputable def metricEta (ρ : ℝ) : ℝ :=
  (|rod.wParam| / (2 * rod.a)) * (exp rod.b * ρ ^ (1 + rod.a) - exp (-rod.b) * ρ ^ (1 - rod.a))

/-- Exact Weyl--Papapetrou algebraic identity $V(\rho) \eta(\rho) + W(\rho)^2 = \rho^2$ for
$\rho > 0$ (`\label{ASF1}`--`\label{ASF2}`). -/
theorem weyl_algebraic_relation {ρ : ℝ} (hρ : 0 < ρ) :
    rod.metricV ρ * rod.metricEta ρ + (rod.metricW ρ) ^ 2 = ρ ^ 2 := by
  unfold metricV metricW metricEta
  have ha : rod.a ≠ 0 := rod.a_pos.ne'
  have hw : |rod.wParam| ≠ 0 := abs_ne_zero.mpr rod.wParam_ne_zero
  have hexp : exp (-rod.b) * exp rod.b = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  have hrpow1 : ρ ^ (1 - rod.a) * ρ ^ (1 + rod.a) = ρ ^ 2 := by
    rw [← rpow_add hρ]
    have : (1 - rod.a) + (1 + rod.a) = (2 : ℕ) := by ring
    rw [this, rpow_natCast]
  have hrpow2 : ρ ^ (1 - rod.a) * ρ ^ (1 - rod.a) = (ρ ^ (1 - rod.a)) ^ 2 := by ring
  calc
    (2 * rod.a / |rod.wParam|) * exp (-rod.b) * ρ ^ (1 - rod.a) *
        ((|rod.wParam| / (2 * rod.a)) *
          (exp rod.b * ρ ^ (1 + rod.a) - exp (-rod.b) * ρ ^ (1 - rod.a))) +
      ((rod.wParam / |rod.wParam|) * exp (-rod.b) * ρ ^ (1 - rod.a)) ^ 2
      = ((2 * rod.a / (2 * rod.a)) * (|rod.wParam| / |rod.wParam|)) *
          ((exp (-rod.b) * exp rod.b) * (ρ ^ (1 - rod.a) * ρ ^ (1 + rod.a)) -
            (exp (-rod.b)) ^ 2 * (ρ ^ (1 - rod.a) * ρ ^ (1 - rod.a))) +
        (rod.wParam ^ 2 / |rod.wParam| ^ 2) * (exp (-rod.b)) ^ 2 * (ρ ^ (1 - rod.a)) ^ 2 := by ring
    _ = 1 * (1 * ρ ^ 2 - (exp (-rod.b)) ^ 2 * (ρ ^ (1 - rod.a)) ^ 2) +
          1 * (exp (-rod.b)) ^ 2 * (ρ ^ (1 - rod.a)) ^ 2 := by
      rw [div_self (mul_ne_zero two_ne_zero ha), div_self hw, sq_abs,
        div_self (pow_ne_zero 2 rod.wParam_ne_zero), hexp, hrpow1, hrpow2]
      ring
    _ = ρ ^ 2 := by ring

/-- Heuristic Smarr bound $L / m > 4$ for a rotating periodic solution with Lewis asymptotics
(`\label{SI}`). -/
theorem four_lt_period_div_mass : 4 < rod.period / rod.mass := by
  rw [lt_div_iff₀ rod.mass_pos]
  have h1 : rod.mass < (1 - rod.a) * (rod.period / 4) := by
    linarith [rod.smarr_identity, rod.omega_mul_J_pos]
  have h2 : (1 - rod.a) * (rod.period / 4) < 1 * (rod.period / 4) :=
    mul_lt_mul_of_pos_right (by linarith [rod.a_pos]) (by positivity [rod.period_pos])
  linarith

end LewisAsymptoticRod

end Papers.arxiv_2407_16960
