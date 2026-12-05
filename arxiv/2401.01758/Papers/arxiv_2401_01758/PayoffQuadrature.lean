module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Le Floc'h, "Notes on the SWIFT
   method based on Shannon Wavelets for Option Pricing -- Revisited", arXiv:2401.01758 (v1),
   https://arxiv.org/abs/2401.01758. Original paper copyright (c) 2023 Fabien Le Floc'h, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Papers.arxiv_2401_01758.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Payoff Quadrature, First Euler–Maclaurin Expansion, and FFT Evaluation (Section 4.1)

Formalizes Section 4.1 ("Vieta, Mid-points or Trapezoidal? — For the payoff") of Fabien Le Floc'h,
*Notes on the SWIFT method based on Shannon Wavelets for Option Pricing -- Revisited*,
`arXiv:2401.01758v1`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2401.01758».centeredSwiftPayoffCoeff`,
  `Papers.«arxiv-2401.01758».centeredSwiftPayoffCoeff_eq_swiftPayoffCoeff_centeredPut`,
  `Papers.«arxiv-2401.01758».centeredSwiftPayoffCoeff_of_log_ratio`:
  forward-centered truncated put payoff integral (`\label{eqn:swift_payoff_new}`) over
  $[-c, -x]$ and equivalence with `swiftPayoffCoeff (centeredPutPayoff F x) c m k`.
- `Papers.«arxiv-2401.01758».directMidpointPayoffCoeff`,
  `Papers.«arxiv-2401.01758».directTrapezoidalPayoffCoeff`,
  `Papers.«arxiv-2401.01758».directSimpsonPayoffCoeff`,
  `Papers.«arxiv-2401.01758».directSimpsonPayoffCoeff_eq_two_thirds_add_one_third`:
  direct composite midpoint, trapezoidal, and Simpson quadrature applied to
  `\label{eqn:swift_payoff_new}` and the $\frac{2}{3} M_J + \frac{1}{3} T_J$ identity.
- `Papers.«arxiv-2401.01758».sincFirstEMApprox`,
  `Papers.«arxiv-2401.01758».sinc_first_eulerMaclaurin_approx`,
  `Papers.«arxiv-2401.01758».centeredPayoffTrapezoidal`,
  `Papers.«arxiv-2401.01758».centeredPayoffFirstEM`,
  `Papers.«arxiv-2401.01758».centeredPayoffFirstEM_eq_integral`,
  `Papers.«arxiv-2401.01758».centeredPayoffSincSimpson`,
  `Papers.«arxiv-2401.01758».simpson_payoff_first_deriv_correction_zero`:
  the first Euler–Maclaurin trapezoidal payoff formula (`\label{eqn:vmk_maclaurin_first}`), its
  $O(|u|^3 / J^4)$ error bound, and cancellation of the first-derivative Euler–Maclaurin
  correction in the $2J + 1$-point Simpson combination.
- `Papers.«arxiv-2401.01758».payoffFreq`, `Papers.«arxiv-2401.01758».payoffAntideriv`,
  `Papers.«arxiv-2401.01758».payoffAntiderivPrinted`,
  `Papers.«arxiv-2401.01758».payoffSecondAntideriv`,
  `Papers.«arxiv-2401.01758».trapEndpointWeight`,
  `Papers.«arxiv-2401.01758».centeredPayoffFirstEMClosedForm`,
  `Papers.«arxiv-2401.01758».centeredPayoffFirstEM_eq_closedForm`,
  `Papers.«arxiv-2401.01758».centeredPayoffDftInput`,
  `Papers.«arxiv-2401.01758».centeredPayoffFirstEM_leading_eq_dft`,
  `Papers.«arxiv-2401.01758».centeredPayoffFirstEM_ne_printed_closedForm`:
  closed-form antiderivative evaluation of `\label{eqn:vmk_maclaurin_first}`, length-$2J$
  `ZMod.dft` reformulation, and verification of the $j = 0$ antiderivative discrepancy
  (`README.md#formalization-notes` Item 3).

## Source correspondence

- `swift_notes_revisited.tex` (`arXiv:2401.01758v1`, Section 4.1,
  lines 188–209):
  - `\label{eqn:swift_payoff_new}` (line 191): `centeredSwiftPayoffCoeff`,
    `centeredSwiftPayoffCoeff_eq_swiftPayoffCoeff_centeredPut`,
    `centeredSwiftPayoffCoeff_of_log_ratio`.
  - Direct payoff quadrature rules (lines 193–194): `directMidpointPayoffCoeff`,
    `directTrapezoidalPayoffCoeff`, `directSimpsonPayoffCoeff`,
    `directSimpsonPayoffCoeff_eq_two_thirds_add_one_third`.
  - `\label{eqn:vmk_maclaurin_first}` & Simpson rule on $\mathrm{sinc}$ (lines 198–201):
    `sincFirstEMApprox`, `sinc_first_eulerMaclaurin_approx`, `centeredPayoffTrapezoidal`,
    `centeredPayoffTrapezoidal_eq_integral`, `centeredPayoffFirstEM`,
    `centeredPayoffFirstEM_eq_integral`, `centeredPayoffSincSimpson`,
    `simpson_payoff_first_deriv_correction_zero`.
  - Closed-form antiderivatives & FFT evaluation (lines 205–208): `payoffFreq`, `payoffAntideriv`,
    `payoffAntiderivPrinted`, `payoffSecondAntideriv`, `trapEndpointWeight`,
    `centeredPayoffFirstEMClosedForm`, `centeredPayoffFirstEMClosedFormPrinted`,
    `centeredPayoffFirstEM_eq_closedForm`, `centeredPayoffDftInput`,
    `sum_payoffAntideriv_eq_dft`, `centeredPayoffFirstEM_leading_eq_dft`,
    `centeredPayoffFirstEM_ne_printed_closedForm`,
    `centeredPayoffFirstEMClosedFormPrinted_eq_at_zero`.

## Formalization Notes

- Section 4.1, line 208 (`arXiv:2401.01758v1`): for $j = 0$, the source writes
  $g_0(z) = z - e^z$ instead of $g_0(z) = e^{-x} z - e^z$; see
  `centeredPayoffFirstEM_ne_printed_closedForm` and `README.md#formalization-notes` Item 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_01758

open scoped BigOperators Nat Topology
open Complex intervalIntegral MeasureTheory PaperLib.Quadrature Quadrature Set

/-! ### 1. Forward-Centered Truncated Payoff Integral -/

/-- Forward-centered truncated put payoff coefficient (`\label{eqn:swift_payoff_new}`, Section 4.1,
line 191): $V_{m,k} = 2^{m/2} F \int_{-c}^{-x} (e^{-x} - e^y) \mathrm{sinc}(2^m y - k)\,dy$. -/
def centeredSwiftPayoffCoeff (F x c : ℝ) (m : ℕ) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ ((m : ℝ) / 2) * F *
    ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) * normSinc ((2 : ℝ) ^ m * y - k)

theorem centeredSwiftPayoffCoeff_def :
    centeredSwiftPayoffCoeff = fun (F x c : ℝ) (m : ℕ) (k : ℤ) ↦
      (2 : ℝ) ^ ((m : ℝ) / 2) * F *
        ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) * normSinc ((2 : ℝ) ^ m * y - k) := by
  ext F x c m k; rfl

@[simp, grind =]
theorem centeredSwiftPayoffCoeff_apply (F x c : ℝ) (m : ℕ) (k : ℤ) :
    centeredSwiftPayoffCoeff F x c m k =
      (2 : ℝ) ^ ((m : ℝ) / 2) * F *
        ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) * normSinc ((2 : ℝ) ^ m * y - k) := by
  rfl

/-- When $-c \le -x \le c$, `centeredSwiftPayoffCoeff F x c m k` equals
`swiftPayoffCoeff (centeredPutPayoff F x) c m k`. -/
theorem centeredSwiftPayoffCoeff_eq_swiftPayoffCoeff_centeredPut
    {F x c : ℝ} (hcx : -c ≤ -x) (hxc : -x ≤ c) (m : ℕ) (k : ℤ) :
    centeredSwiftPayoffCoeff F x c m k = swiftPayoffCoeff (centeredPutPayoff F x) c m k := by
  have hcont_payoff : Continuous (centeredPutPayoff F x) := by rw [centeredPutPayoff_def]; fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun y : ℝ ↦ centeredPutPayoff F x y * shannonScaling m k y) volume a b := fun a b ↦
    (hcont_payoff.mul (continuous_shannonScaling m k)).intervalIntegrable a b
  rw [swiftPayoffCoeff_apply,
    ← intervalIntegral.integral_add_adjacent_intervals (hint (-c) (-x)) (hint (-x) c)]
  have hzero : ∫ y in (-x)..c, centeredPutPayoff F x y * shannonScaling m k y = 0 := by
    refine (intervalIntegral.integral_congr fun y hy ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hxc] at hy
    rw [centeredPutPayoff_apply, max_eq_right (sub_nonpos.mpr (Real.exp_le_exp.mpr hy.1)),
      mul_zero, zero_mul]
  rw [hzero, add_zero]
  have hneg : ∫ y in (-c)..(-x), centeredPutPayoff F x y * shannonScaling m k y =
      ∫ y in (-c)..(-x), ((2 : ℝ) ^ ((m : ℝ) / 2) * F) *
        ((Real.exp (-x) - Real.exp y) * normSinc ((2 : ℝ) ^ m * y - k)) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hcx] at hy
    rw [centeredPutPayoff_apply, max_eq_left (sub_nonneg.mpr (Real.exp_le_exp.mpr hy.2)),
      shannonScaling_def]
    ring
  rw [hneg, intervalIntegral.integral_const_mul, centeredSwiftPayoffCoeff_apply]

/-- Forward-ratio form of `\label{eqn:swift_payoff_new}` (Section 4.1, line 191): for $F, K > 0$
and $x = \ln(F / K)$ with $-c \le -x \le c$,
$2^{m/2} K e^x \int_{-c}^{-x} (e^{-x} - e^y) \mathrm{sinc}(2^m y - k)\,dy =
\int_{-c}^c v_{\mathrm{fwd}}(y, T)\,\phi_{m,k}(y)\,dy$. -/
theorem centeredSwiftPayoffCoeff_of_log_ratio
    {F K c : ℝ} (hF : 0 < F) (hK : 0 < K)
    (hcx : -c ≤ -Real.log (F / K)) (hxc : -Real.log (F / K) ≤ c) (m : ℕ) (k : ℤ) :
    centeredSwiftPayoffCoeff (K * Real.exp (Real.log (F / K))) (Real.log (F / K)) c m k =
      swiftPayoffCoeff (centeredPutPayoff F (Real.log (F / K))) c m k := by
  have hKexp : K * Real.exp (Real.log (F / K)) = F := by
    rw [Real.exp_log (div_pos hF hK)]; field_simp [hK.ne']
  rw [hKexp]
  exact centeredSwiftPayoffCoeff_eq_swiftPayoffCoeff_centeredPut hcx hxc m k

/-! ### 2. Direct Quadrature on the Payoff Integral -/

/-- Direct $J$-panel composite midpoint quadrature applied to `\label{eqn:swift_payoff_new}`
(Section 4.1, lines 193–194). -/
def directMidpointPayoffCoeff (F x c : ℝ) (m J : ℕ) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ ((m : ℝ) / 2) * F * compositeMidpointSum
    (fun y ↦ (Real.exp (-x) - Real.exp y) * normSinc ((2 : ℝ) ^ m * y - k)) (-c) (-x) J

@[simp, grind =]
theorem directMidpointPayoffCoeff_apply (F x c : ℝ) (m J : ℕ) (k : ℤ) :
    directMidpointPayoffCoeff F x c m J k = (2 : ℝ) ^ ((m : ℝ) / 2) * F * compositeMidpointSum
      (fun y ↦ (Real.exp (-x) - Real.exp y) * normSinc ((2 : ℝ) ^ m * y - k)) (-c) (-x) J := by
  rfl

/-- Direct $J$-panel composite trapezoidal quadrature applied to `\label{eqn:swift_payoff_new}`
(Section 4.1, line 193). -/
def directTrapezoidalPayoffCoeff (F x c : ℝ) (m J : ℕ) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ ((m : ℝ) / 2) * F * intervalIntegral.compositeTrapezoidal
    (fun y ↦ (Real.exp (-x) - Real.exp y) * normSinc ((2 : ℝ) ^ m * y - k)) (-c) (-x) J

@[simp, grind =]
theorem directTrapezoidalPayoffCoeff_apply (F x c : ℝ) (m J : ℕ) (k : ℤ) :
    directTrapezoidalPayoffCoeff F x c m J k =
      (2 : ℝ) ^ ((m : ℝ) / 2) * F * intervalIntegral.compositeTrapezoidal
        (fun y ↦ (Real.exp (-x) - Real.exp y) * normSinc ((2 : ℝ) ^ m * y - k)) (-c) (-x) J := by
  rfl

/-- Direct $J$-panel composite Simpson quadrature applied to `\label{eqn:swift_payoff_new}`
(Section 4.1, line 193). -/
def directSimpsonPayoffCoeff (F x c : ℝ) (m J : ℕ) (k : ℤ) : ℝ :=
  (2 : ℝ) ^ ((m : ℝ) / 2) * F * compositeSimpsonSum
    (fun y ↦ (Real.exp (-x) - Real.exp y) * normSinc ((2 : ℝ) ^ m * y - k)) (-c) (-x) J

@[simp, grind =]
theorem directSimpsonPayoffCoeff_apply (F x c : ℝ) (m J : ℕ) (k : ℤ) :
    directSimpsonPayoffCoeff F x c m J k = (2 : ℝ) ^ ((m : ℝ) / 2) * F * compositeSimpsonSum
      (fun y ↦ (Real.exp (-x) - Real.exp y) * normSinc ((2 : ℝ) ^ m * y - k)) (-c) (-x) J := by
  rfl

/-- Direct Simpson payoff quadrature decomposes as $\frac{2}{3}$ direct midpoint plus
$\frac{1}{3}$ direct trapezoidal quadrature. -/
theorem directSimpsonPayoffCoeff_eq_two_thirds_add_one_third
    (F x c : ℝ) (m J : ℕ) (k : ℤ) :
    directSimpsonPayoffCoeff F x c m J k =
      (2 / 3 : ℝ) * directMidpointPayoffCoeff F x c m J k +
        (1 / 3 : ℝ) * directTrapezoidalPayoffCoeff F x c m J k := by
  rw [directSimpsonPayoffCoeff_apply, directMidpointPayoffCoeff_apply,
    directTrapezoidalPayoffCoeff_apply,
    compositeSimpsonSum_eq_two_thirds_midpoint_add_one_third_trapezoidal]
  ring

/-! ### 3. First Euler–Maclaurin Payoff Formula and Simpson Combination -/

/-- The first Euler–Maclaurin trapezoidal approximation of $\mathrm{sinc}$ (Section 4.1,
lines 196–200):
$\mathrm{sinc}_{\mathrm{EM1}}(u, J) = \mathrm{trigTrapezoidalSum}(u, J) +
\frac{\pi u}{12 J^2} \sin(\pi u)$. -/
def sincFirstEMApprox (u : ℝ) (J : ℕ) : ℝ :=
  trigTrapezoidalSum u J + (Real.pi * u / (12 * (J : ℝ) ^ 2)) * Real.sin (Real.pi * u)

theorem sincFirstEMApprox_def :
    sincFirstEMApprox = fun (u : ℝ) (J : ℕ) ↦
      trigTrapezoidalSum u J + (Real.pi * u / (12 * (J : ℝ) ^ 2)) * Real.sin (Real.pi * u) := by
  ext u J; rfl

@[simp, grind =]
theorem sincFirstEMApprox_apply (u : ℝ) (J : ℕ) :
    sincFirstEMApprox u J =
      trigTrapezoidalSum u J + (Real.pi * u / (12 * (J : ℝ) ^ 2)) * Real.sin (Real.pi * u) := by
  rfl

/-- Fourth-order accuracy bound for `sincFirstEMApprox`: for all $u \in \mathbb{R}$ and $J \ge 1$,
$|\mathrm{sinc}(u) - \mathrm{sinc}_{\mathrm{EM1}}(u, J)| \le
\frac{\pi^3 |u|^3}{720 J^4} + \frac{\pi^2}{3} \left(\frac{|u|}{2 J}\right)^4$. -/
theorem sinc_first_eulerMaclaurin_approx (u : ℝ) {J : ℕ} (hJ : 0 < J) :
    |normSinc u - sincFirstEMApprox u J| ≤
      (1 / 720 : ℝ) * Real.pi ^ 3 * |u| ^ 3 / (J : ℝ) ^ 4 +
        (Real.pi ^ 2 / 3) * (|u| / (2 * J)) ^ 4 := by
  rw [sincFirstEMApprox_apply]
  exact abs_normSinc_sub_trigTrapezoidalSum_first_order_le u hJ

/-- Leading trapezoidal term of `\label{eqn:vmk_maclaurin_first}` (Section 4.1, lines 198, 201). -/
def centeredPayoffTrapezoidal (F x c : ℝ) (m J : ℕ) (k : ℤ) : ℝ :=
  ((2 : ℝ) ^ ((m : ℝ) / 2) * F / (J : ℝ)) *
    ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
      ((1 / 2 : ℝ) + (1 / 2) * Real.cos (Real.pi * ((2 : ℝ) ^ m * y - k)) +
        ∑ j ∈ Finset.Ico 1 J, Real.cos ((Real.pi * (j : ℝ) / J) * ((2 : ℝ) ^ m * y - k)))

@[simp, grind =]
theorem centeredPayoffTrapezoidal_apply (F x c : ℝ) (m J : ℕ) (k : ℤ) :
    centeredPayoffTrapezoidal F x c m J k =
      ((2 : ℝ) ^ ((m : ℝ) / 2) * F / (J : ℝ)) *
        ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
          ((1 / 2 : ℝ) + (1 / 2) * Real.cos (Real.pi * ((2 : ℝ) ^ m * y - k)) +
            ∑ j ∈ Finset.Ico 1 J,
              Real.cos ((Real.pi * (j : ℝ) / J) * ((2 : ℝ) ^ m * y - k))) := by
  rfl

/-- For $J \ge 1$, `centeredPayoffTrapezoidal` equals integrating `trigTrapezoidalSum (2^m y - k) J`
against $F 2^{m/2} (e^{-x} - e^y)$ over $[-c, -x]$ (Section 4.1, line 201). -/
theorem centeredPayoffTrapezoidal_eq_integral
    (F x c : ℝ) (m : ℕ) {J : ℕ} (hJ : 0 < J) (k : ℤ) :
    centeredPayoffTrapezoidal F x c m J k =
      F * (2 : ℝ) ^ ((m : ℝ) / 2) *
        ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
          trigTrapezoidalSum ((2 : ℝ) ^ m * y - k) J := by
  rw [centeredPayoffTrapezoidal_apply]
  have hsum :
      ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
        trigTrapezoidalSum ((2 : ℝ) ^ m * y - k) J =
      (1 / (J : ℝ)) *
        ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
          ((1 / 2 : ℝ) + (1 / 2) * Real.cos (Real.pi * ((2 : ℝ) ^ m * y - k)) +
            ∑ j ∈ Finset.Ico 1 J,
              Real.cos ((Real.pi * (j : ℝ) / J) * ((2 : ℝ) ^ m * y - k))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [trigTrapezoidalSum_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hJ.ne')]
    ring
  rw [hsum]; ring

/-- The forward-centered first Euler–Maclaurin put payoff approximation
(`\label{eqn:vmk_maclaurin_first}`, Section 4.1, lines 198–200). -/
def centeredPayoffFirstEM (F x c : ℝ) (m J : ℕ) (k : ℤ) : ℝ :=
  centeredPayoffTrapezoidal F x c m J k +
    (Real.pi * (2 : ℝ) ^ ((m : ℝ) / 2) * F / (12 * (J : ℝ) ^ 2)) *
      ∫ y in (-c)..(-x), ((2 : ℝ) ^ m * y - k) * (Real.exp (-x) - Real.exp y) *
        Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k))

theorem centeredPayoffFirstEM_def :
    centeredPayoffFirstEM = fun (F x c : ℝ) (m J : ℕ) (k : ℤ) ↦
      centeredPayoffTrapezoidal F x c m J k +
        (Real.pi * (2 : ℝ) ^ ((m : ℝ) / 2) * F / (12 * (J : ℝ) ^ 2)) *
          ∫ y in (-c)..(-x), ((2 : ℝ) ^ m * y - k) * (Real.exp (-x) - Real.exp y) *
            Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k)) := by
  ext F x c m J k; rfl

@[simp, grind =]
theorem centeredPayoffFirstEM_apply (F x c : ℝ) (m J : ℕ) (k : ℤ) :
    centeredPayoffFirstEM F x c m J k =
      centeredPayoffTrapezoidal F x c m J k +
        (Real.pi * (2 : ℝ) ^ ((m : ℝ) / 2) * F / (12 * (J : ℝ) ^ 2)) *
          ∫ y in (-c)..(-x), ((2 : ℝ) ^ m * y - k) * (Real.exp (-x) - Real.exp y) *
            Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k)) := by
  rfl

/-- Exact integral representation of `centeredPayoffFirstEM` for $J \ge 1$. -/
theorem centeredPayoffFirstEM_eq_integral
    (F x c : ℝ) (m : ℕ) {J : ℕ} (hJ : 0 < J) (k : ℤ) :
    centeredPayoffFirstEM F x c m J k =
      F * (2 : ℝ) ^ ((m : ℝ) / 2) *
        ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
          sincFirstEMApprox ((2 : ℝ) ^ m * y - k) J := by
  have hint1 : IntervalIntegrable
      (fun y : ℝ ↦ (Real.exp (-x) - Real.exp y) *
        trigTrapezoidalSum ((2 : ℝ) ^ m * y - k) J) volume (-c) (-x) := by
    simp only [trigTrapezoidalSum_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hJ.ne')]
    exact (by fun_prop : Continuous _).intervalIntegrable (-c) (-x)
  have hint2 : IntervalIntegrable
      (fun y : ℝ ↦ (Real.exp (-x) - Real.exp y) *
        ((Real.pi * ((2 : ℝ) ^ m * y - k) / (12 * (J : ℝ) ^ 2)) *
          Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k)))) volume (-c) (-x) :=
    (by fun_prop : Continuous _).intervalIntegrable (-c) (-x)
  have hcorr_eq :
      (Real.pi * (2 : ℝ) ^ ((m : ℝ) / 2) * F / (12 * (J : ℝ) ^ 2)) *
          (∫ y in (-c)..(-x), ((2 : ℝ) ^ m * y - k) * (Real.exp (-x) - Real.exp y) *
            Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k))) =
        F * (2 : ℝ) ^ ((m : ℝ) / 2) *
          ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
            ((Real.pi * ((2 : ℝ) ^ m * y - k) / (12 * (J : ℝ) ^ 2)) *
              Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring
  rw [centeredPayoffFirstEM_apply, centeredPayoffTrapezoidal_eq_integral F x c m hJ k, hcorr_eq,
    ← mul_add, ← intervalIntegral.integral_add hint1 hint2]
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [sincFirstEMApprox_apply, mul_add]

/-- The $(2J + 1)$-point Simpson approximation obtained by integrating the Simpson rule on
$\mathrm{sinc}$ (Section 4.1, line 201):
$\frac{2}{3} V_{m,k}^{\mathrm{mid}} + \frac{1}{3} V_{m,k}^{\mathrm{trap}}$. -/
def centeredPayoffSincSimpson (F x c : ℝ) (m J : ℕ) (k : ℤ) : ℝ :=
  (2 / 3 : ℝ) * centeredPayoffMidpoint F x c m J k +
    (1 / 3 : ℝ) * centeredPayoffTrapezoidal F x c m J k

@[simp, grind =]
theorem centeredPayoffSincSimpson_apply (F x c : ℝ) (m J : ℕ) (k : ℤ) :
    centeredPayoffSincSimpson F x c m J k =
      (2 / 3 : ℝ) * centeredPayoffMidpoint F x c m J k +
        (1 / 3 : ℝ) * centeredPayoffTrapezoidal F x c m J k := by
  rfl

/-- Cancellation of the first-derivative Euler–Maclaurin correction in Simpson's rule on
$\mathrm{sinc}$ (Section 4.1, line 201). -/
theorem simpson_payoff_first_deriv_correction_zero (F x c : ℝ) (m J : ℕ) (k : ℤ) :
    (2 / 3 : ℝ) * centeredPayoffSecondEM F x c m J k +
      (1 / 3 : ℝ) * centeredPayoffFirstEM F x c m J k =
    centeredPayoffSincSimpson F x c m J k := by
  rw [centeredPayoffSecondEM_apply, centeredPayoffFirstEM_apply, centeredPayoffSincSimpson_apply]
  ring

/-! ### 4. Closed-Form Antiderivatives and FFT Evaluation -/

/-- Frequency $p_j = \frac{2^m \pi j}{J}$ in the closed-form payoff antiderivatives
(Section 4.1, line 208). -/
def payoffFreq (m J j : ℕ) : ℝ :=
  (2 : ℝ) ^ m * Real.pi * (j : ℝ) / (J : ℝ)

@[simp, grind =]
theorem payoffFreq_apply (m J j : ℕ) :
    payoffFreq m J j = (2 : ℝ) ^ m * Real.pi * (j : ℝ) / (J : ℝ) := by
  rfl

theorem payoffFreq_zero (m J : ℕ) : payoffFreq m J 0 = 0 := by simp [payoffFreq]

/-- Repaired complex antiderivative $g_j(z)$ of $(e^{-x} - e^z) e^{i p_j z}$ (Section 4.1,
line 208 & `README.md#formalization-notes` Item 3): $g_0(z) = e^{-x} z - e^z$ and
$g_j(z) = \frac{e^{-x + i p_j z}}{i p_j} - \frac{e^{z + i p_j z}}{i p_j + 1}$ for $j \ge 1$. -/
def payoffAntideriv (x : ℝ) (m J j : ℕ) (z : ℝ) : ℂ :=
  if j = 0 then ((Real.exp (-x) * z - Real.exp z : ℝ) : ℂ)
  else
    Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ)) /
        (Complex.I * (payoffFreq m J j : ℂ)) -
      Complex.exp ((z : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ)) /
        (Complex.I * (payoffFreq m J j : ℂ) + 1)

@[simp, grind =]
theorem payoffAntideriv_apply (x : ℝ) (m J j : ℕ) (z : ℝ) :
    payoffAntideriv x m J j z =
      if j = 0 then ((Real.exp (-x) * z - Real.exp z : ℝ) : ℂ)
      else
        Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ)) /
            (Complex.I * (payoffFreq m J j : ℂ)) -
          Complex.exp ((z : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ)) /
            (Complex.I * (payoffFreq m J j : ℂ) + 1) := by
  rfl

/-- Literal printed antiderivative $g_j^{\mathrm{printed}}(z)$ from Section 4.1, line 208,
which writes $g_0^{\mathrm{printed}}(z) = z - e^z$ without the $e^{-x}$ factor. -/
def payoffAntiderivPrinted (x : ℝ) (m J j : ℕ) (z : ℝ) : ℂ :=
  if j = 0 then ((z - Real.exp z : ℝ) : ℂ) else payoffAntideriv x m J j z

@[simp, grind =]
theorem payoffAntiderivPrinted_apply (x : ℝ) (m J j : ℕ) (z : ℝ) :
    payoffAntiderivPrinted x m J j z =
      if j = 0 then ((z - Real.exp z : ℝ) : ℂ) else payoffAntideriv x m J j z := by
  rfl

/-- Second-order antiderivative $G_j(z) = -\frac{e^{-x + i p_j z}}{p_j^2} -
\frac{e^{z + i p_j z}}{(i p_j + 1)^2}$ satisfying $G_j'(z) = g_j(z)$ for $j \ge 1$. -/
def payoffSecondAntideriv (x : ℝ) (m J j : ℕ) (z : ℝ) : ℂ :=
  -Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ)) /
      ((payoffFreq m J j : ℂ) ^ 2) -
    Complex.exp ((z : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ)) /
      ((Complex.I * (payoffFreq m J j : ℂ) + 1) ^ 2)

@[simp, grind =]
theorem payoffSecondAntideriv_apply (x : ℝ) (m J j : ℕ) (z : ℝ) :
    payoffSecondAntideriv x m J j z =
      -Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ)) /
          ((payoffFreq m J j : ℂ) ^ 2) -
        Complex.exp ((z : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ)) /
          ((Complex.I * (payoffFreq m J j : ℂ) + 1) ^ 2) := by
  rfl

/-- Trapezoidal endpoint weights $w_0 = w_J = 1/2$ and $w_j = 1$ for $1 \le j \le J - 1$. -/
def trapEndpointWeight (J j : ℕ) : ℝ :=
  if j = 0 ∨ j = J then 1 / 2 else 1

@[simp, grind =]
theorem trapEndpointWeight_apply (J j : ℕ) :
    trapEndpointWeight J j = if j = 0 ∨ j = J then 1 / 2 else 1 := by
  rfl

/-- Closed-form representation of `\label{eqn:vmk_maclaurin_first}` (Section 4.1, lines 205–208)
using the repaired antiderivatives `payoffAntideriv`. -/
def centeredPayoffFirstEMClosedForm (F x c : ℝ) (m J : ℕ) (k : ℤ) : ℝ :=
  ((2 : ℝ) ^ ((m : ℝ) / 2) * F / (J : ℝ)) *
      (∑ j ∈ Finset.range (J + 1),
        (trapEndpointWeight J j : ℂ) *
          Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (j : ℝ) / (J : ℝ))) *
          (payoffAntideriv x m J j (-x) - payoffAntideriv x m J j (-c))).re +
    ((-1 : ℝ) ^ k * Real.pi * (2 : ℝ) ^ ((m : ℝ) / 2) * F / (12 * (J : ℝ) ^ 2)) *
      (-(k : ℂ) * (payoffAntideriv x m J J (-x) - payoffAntideriv x m J J (-c)) +
        ((2 : ℝ) ^ m : ℂ) *
          (((-x : ℝ) : ℂ) * payoffAntideriv x m J J (-x) +
            (c : ℂ) * payoffAntideriv x m J J (-c)) -
        ((2 : ℝ) ^ m : ℂ) *
          (payoffSecondAntideriv x m J J (-x) - payoffSecondAntideriv x m J J (-c))).im

@[simp, grind =]
theorem centeredPayoffFirstEMClosedForm_apply (F x c : ℝ) (m J : ℕ) (k : ℤ) :
    centeredPayoffFirstEMClosedForm F x c m J k =
      ((2 : ℝ) ^ ((m : ℝ) / 2) * F / (J : ℝ)) *
          (∑ j ∈ Finset.range (J + 1),
            (trapEndpointWeight J j : ℂ) *
              Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (j : ℝ) / (J : ℝ))) *
              (payoffAntideriv x m J j (-x) - payoffAntideriv x m J j (-c))).re +
        ((-1 : ℝ) ^ k * Real.pi * (2 : ℝ) ^ ((m : ℝ) / 2) * F / (12 * (J : ℝ) ^ 2)) *
          (-(k : ℂ) * (payoffAntideriv x m J J (-x) - payoffAntideriv x m J J (-c)) +
            ((2 : ℝ) ^ m : ℂ) *
              (((-x : ℝ) : ℂ) * payoffAntideriv x m J J (-x) +
                (c : ℂ) * payoffAntideriv x m J J (-c)) -
            ((2 : ℝ) ^ m : ℂ) *
              (payoffSecondAntideriv x m J J (-x) - payoffSecondAntideriv x m J J (-c))).im := by
  rfl

/-- Literal printed closed-form expression from Section 4.1, lines 205–208, using
`payoffAntiderivPrinted` ($g_0^{\mathrm{printed}}(z) = z - e^z$). -/
def centeredPayoffFirstEMClosedFormPrinted (F x c : ℝ) (m J : ℕ) (k : ℤ) : ℝ :=
  ((2 : ℝ) ^ ((m : ℝ) / 2) * F / (J : ℝ)) *
      (∑ j ∈ Finset.range (J + 1),
        (trapEndpointWeight J j : ℂ) *
          Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (j : ℝ) / (J : ℝ))) *
          (payoffAntiderivPrinted x m J j (-x) - payoffAntiderivPrinted x m J j (-c))).re +
    ((-1 : ℝ) ^ k * Real.pi * (2 : ℝ) ^ ((m : ℝ) / 2) * F / (12 * (J : ℝ) ^ 2)) *
      (-(k : ℂ) * (payoffAntiderivPrinted x m J J (-x) - payoffAntiderivPrinted x m J J (-c)) +
        ((2 : ℝ) ^ m : ℂ) *
          (((-x : ℝ) : ℂ) * payoffAntiderivPrinted x m J J (-x) +
            (c : ℂ) * payoffAntiderivPrinted x m J J (-c)) -
        ((2 : ℝ) ^ m : ℂ) *
          (payoffSecondAntideriv x m J J (-x) - payoffSecondAntideriv x m J J (-c))).im

@[simp, grind =]
theorem centeredPayoffFirstEMClosedFormPrinted_apply (F x c : ℝ) (m J : ℕ) (k : ℤ) :
    centeredPayoffFirstEMClosedFormPrinted F x c m J k =
      ((2 : ℝ) ^ ((m : ℝ) / 2) * F / (J : ℝ)) *
          (∑ j ∈ Finset.range (J + 1),
            (trapEndpointWeight J j : ℂ) *
              Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (j : ℝ) / (J : ℝ))) *
              (payoffAntiderivPrinted x m J j (-x) - payoffAntiderivPrinted x m J j (-c))).re +
        ((-1 : ℝ) ^ k * Real.pi * (2 : ℝ) ^ ((m : ℝ) / 2) * F / (12 * (J : ℝ) ^ 2)) *
          (-(k : ℂ) * (payoffAntiderivPrinted x m J J (-x) - payoffAntiderivPrinted x m J J (-c)) +
            ((2 : ℝ) ^ m : ℂ) *
              (((-x : ℝ) : ℂ) * payoffAntiderivPrinted x m J J (-x) +
                (c : ℂ) * payoffAntiderivPrinted x m J J (-c)) -
            ((2 : ℝ) ^ m : ℂ) *
              (payoffSecondAntideriv x m J J (-x) - payoffSecondAntideriv x m J J (-c))).im := by
  rfl

private lemma payoffFreq_ne_zero {m J j : ℕ} (hJ : 0 < J) (hj : j ≠ 0) :
    payoffFreq m J j ≠ 0 := by
  rw [payoffFreq_apply]
  have h2 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  have hJ' : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  positivity

private lemma i_mul_payoffFreq_ne_zero {m J j : ℕ} (hJ : 0 < J) (hj : j ≠ 0) :
    Complex.I * (payoffFreq m J j : ℂ) ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (payoffFreq_ne_zero hJ hj))

private lemma i_mul_payoffFreq_add_one_ne_zero (m J j : ℕ) :
    Complex.I * (payoffFreq m J j : ℂ) + 1 ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  rw [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.zero_re] at hre
  linarith

private lemma hasDerivAt_payoffAntideriv (x : ℝ) (m : ℕ) {J : ℕ} (hJ : 0 < J) (j : ℕ) (z : ℝ) :
    HasDerivAt (payoffAntideriv x m J j)
      (((Real.exp (-x) - Real.exp z : ℝ) : ℂ) *
        Complex.exp (Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ))) z := by
  by_cases hj : j = 0
  · subst hj
    have hfun : payoffAntideriv x m J 0 =
        fun t : ℝ ↦ ((Real.exp (-x) * t - Real.exp t : ℝ) : ℂ) := by
      ext t; simp [payoffAntideriv]
    rw [hfun]
    have hreal : HasDerivAt (fun t : ℝ ↦ Real.exp (-x) * t - Real.exp t)
        (Real.exp (-x) - Real.exp z) z := by
      simpa using ((hasDerivAt_id' z).const_mul (Real.exp (-x))).fun_sub (Real.hasDerivAt_exp z)
    convert hreal.ofReal_comp using 1
    simp
  · have hfun : payoffAntideriv x m J j = fun t : ℝ ↦
        Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ)) /
            (Complex.I * (payoffFreq m J j : ℂ)) -
          Complex.exp ((t : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ)) /
            (Complex.I * (payoffFreq m J j : ℂ) + 1) := by
      ext t; simp [payoffAntideriv, hj]
    rw [hfun]
    have hip : Complex.I * (payoffFreq m J j : ℂ) ≠ 0 := i_mul_payoffFreq_ne_zero hJ hj
    have hip1 : Complex.I * (payoffFreq m J j : ℂ) + 1 ≠ 0 := i_mul_payoffFreq_add_one_ne_zero m J j
    have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt (x := z)
    have hd_lin : HasDerivAt (fun t : ℝ ↦ Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ))
        (Complex.I * (payoffFreq m J j : ℂ)) z := by
      simpa using hofReal.const_mul (Complex.I * (payoffFreq m J j : ℂ))
    have hd1 : HasDerivAt
        (fun t : ℝ ↦
          Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ)) /
            (Complex.I * (payoffFreq m J j : ℂ)))
        (Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ))) z := by
      convert ((hd_lin.const_add ((-x : ℝ) : ℂ)).cexp).div_const
        (Complex.I * (payoffFreq m J j : ℂ)) using 1
      exact (mul_div_cancel_right₀ _ hip).symm
    have hd2 : HasDerivAt
        (fun t : ℝ ↦ Complex.exp ((t : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ)) /
          (Complex.I * (payoffFreq m J j : ℂ) + 1))
        (Complex.exp ((z : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ))) z := by
      have harg : HasDerivAt
          (fun t : ℝ ↦ (t : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ))
          (Complex.I * (payoffFreq m J j : ℂ) + 1) z := by
        convert hofReal.fun_add hd_lin using 1; ring
      convert (harg.cexp).div_const (Complex.I * (payoffFreq m J j : ℂ) + 1) using 1
      exact (mul_div_cancel_right₀ _ hip1).symm
    convert hd1.fun_sub hd2 using 1
    push_cast; rw [Complex.exp_add, Complex.exp_add]; ring

private lemma hasDerivAt_payoffSecondAntideriv
    (x : ℝ) (m : ℕ) {J : ℕ} (hJ : 0 < J) (j : ℕ) (hj : j ≠ 0) (z : ℝ) :
    HasDerivAt (payoffSecondAntideriv x m J j) (payoffAntideriv x m J j z) z := by
  have hp : (payoffFreq m J j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (payoffFreq_ne_zero hJ hj)
  have hip : Complex.I * (payoffFreq m J j : ℂ) ≠ 0 := i_mul_payoffFreq_ne_zero hJ hj
  have hip1 : Complex.I * (payoffFreq m J j : ℂ) + 1 ≠ 0 := i_mul_payoffFreq_add_one_ne_zero m J j
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt (x := z)
  have hd_lin : HasDerivAt (fun t : ℝ ↦ Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ))
      (Complex.I * (payoffFreq m J j : ℂ)) z := by
    simpa using hofReal.const_mul (Complex.I * (payoffFreq m J j : ℂ))
  have hd1 : HasDerivAt
      (fun t : ℝ ↦
        -Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ)) /
          ((payoffFreq m J j : ℂ) ^ 2))
      (Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ)) /
        (Complex.I * (payoffFreq m J j : ℂ))) z := by
    convert (((hd_lin.const_add ((-x : ℝ) : ℂ)).cexp).neg).div_const
      ((payoffFreq m J j : ℂ) ^ 2) using 1
    rw [div_eq_div_iff hip (pow_ne_zero 2 hp)]
    calc
      Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ)) *
          (payoffFreq m J j : ℂ) ^ 2
        = -Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ)) *
            (Complex.I ^ 2 * (payoffFreq m J j : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
      _ = -(Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ)) *
            (Complex.I * (payoffFreq m J j : ℂ))) *
          (Complex.I * (payoffFreq m J j : ℂ)) := by ring
  have hd2 : HasDerivAt
      (fun t : ℝ ↦
        Complex.exp ((t : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ)) /
          ((Complex.I * (payoffFreq m J j : ℂ) + 1) ^ 2))
      (Complex.exp ((z : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (z : ℂ)) /
        (Complex.I * (payoffFreq m J j : ℂ) + 1)) z := by
    have harg : HasDerivAt
        (fun t : ℝ ↦ (t : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ))
        (Complex.I * (payoffFreq m J j : ℂ) + 1) z := by
      convert hofReal.fun_add hd_lin using 1; ring
    convert (harg.cexp).div_const ((Complex.I * (payoffFreq m J j : ℂ) + 1) ^ 2) using 1
    rw [div_eq_div_iff hip1 (pow_ne_zero 2 hip1)]
    ring
  have hfun : payoffSecondAntideriv x m J j = fun t : ℝ ↦
      -Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ)) /
          ((payoffFreq m J j : ℂ) ^ 2) -
        Complex.exp ((t : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ)) /
          ((Complex.I * (payoffFreq m J j : ℂ) + 1) ^ 2) := by
    ext t; simp [payoffSecondAntideriv]
  rw [hfun, payoffAntideriv_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
  exact hd1.fun_sub hd2

private lemma continuous_payoffAntideriv (x : ℝ) (m J j : ℕ) :
    Continuous (payoffAntideriv x m J j) := by
  by_cases hj : j = 0
  · subst hj
    have hfun : payoffAntideriv x m J 0 =
        fun t : ℝ ↦ ((Real.exp (-x) * t - Real.exp t : ℝ) : ℂ) := by
      ext t; simp [payoffAntideriv]
    rw [hfun]; fun_prop
  · have hfun : payoffAntideriv x m J j = fun t : ℝ ↦
        Complex.exp (((-x : ℝ) : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ)) /
            (Complex.I * (payoffFreq m J j : ℂ)) -
          Complex.exp ((t : ℂ) + Complex.I * (payoffFreq m J j : ℂ) * (t : ℂ)) /
            (Complex.I * (payoffFreq m J j : ℂ) + 1) := by
      ext t; simp [payoffAntideriv, hj]
    rw [hfun]; fun_prop

private lemma re_cexp_mul_payoffAntideriv_diff
    (x c : ℝ) (m : ℕ) {J : ℕ} (hJ : 0 < J) (j : ℕ) (k : ℤ) :
    (Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (j : ℝ) / (J : ℝ))) *
        (payoffAntideriv x m J j (-x) - payoffAntideriv x m J j (-c))).re =
      ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
        Real.cos ((Real.pi * (j : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k)) := by
  have hint : IntervalIntegrable
      (fun y : ℝ ↦ ((Real.exp (-x) - Real.exp y : ℝ) : ℂ) *
        Complex.exp (Complex.I * (payoffFreq m J j : ℂ) * (y : ℂ))) volume (-c) (-x) :=
    (by fun_prop : Continuous _).intervalIntegrable (-c) (-x)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ hasDerivAt_payoffAntideriv x m hJ j z) hint,
    ← intervalIntegral.integral_const_mul]
  change Complex.reCLM (∫ y in (-c)..(-x), _) = _
  rw [← Complex.reCLM.intervalIntegral_comp_comm (hint.const_mul _)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hexp :
      Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (j : ℝ) / (J : ℝ))) *
        (((Real.exp (-x) - Real.exp y : ℝ) : ℂ) *
          Complex.exp (Complex.I * (payoffFreq m J j : ℂ) * (y : ℂ))) =
      ((Real.exp (-x) - Real.exp y : ℝ) : ℂ) *
        Complex.exp (((Real.pi * (j : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k) : ℝ) * Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; rw [payoffFreq_apply]; push_cast; ring
  change (Complex.exp _ * _).re = _
  rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private lemma im_corr_integral_eq_closedForm
    (x c : ℝ) (m : ℕ) {J : ℕ} (hJ : 0 < J) (k : ℤ) :
    ∫ y in (-c)..(-x), ((2 : ℝ) ^ m * y - k) * (Real.exp (-x) - Real.exp y) *
        Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k)) =
      (-1 : ℝ) ^ k *
        (-(k : ℂ) * (payoffAntideriv x m J J (-x) - payoffAntideriv x m J J (-c)) +
          ((2 : ℝ) ^ m : ℂ) *
            (((-x : ℝ) : ℂ) * payoffAntideriv x m J J (-x) +
              (c : ℂ) * payoffAntideriv x m J J (-c)) -
          ((2 : ℝ) ^ m : ℂ) *
            (payoffSecondAntideriv x m J J (-x) - payoffSecondAntideriv x m J J (-c))).im := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  have hpJ : payoffFreq m J J = (2 : ℝ) ^ m * Real.pi := by
    rw [payoffFreq_apply]; field_simp [hJ0]
  have hnegk : (-1 : ℝ) ^ (-k) = (-1 : ℝ) ^ k := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have hsin : ∀ y : ℝ,
      Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k)) =
        (-1 : ℝ) ^ k * (Complex.exp (Complex.I * (payoffFreq m J J : ℂ) * (y : ℂ))).im := by
    intro y
    have harg : Real.pi * ((2 : ℝ) ^ m * y - k) =
        payoffFreq m J J * y + ((-k : ℤ) : ℝ) * Real.pi := by
      rw [hpJ]; push_cast; ring
    rw [harg, Real.sin_add_int_mul_pi, hnegk]
    congr 1
    have hI : Complex.I * (payoffFreq m J J : ℂ) * (y : ℂ) =
        ((payoffFreq m J J * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hI, Complex.exp_ofReal_mul_I_im]
  have hint_g : IntervalIntegrable
      (fun y : ℝ ↦ ((Real.exp (-x) - Real.exp y : ℝ) : ℂ) *
        Complex.exp (Complex.I * (payoffFreq m J J : ℂ) * (y : ℂ))) volume (-c) (-x) :=
    (by fun_prop : Continuous _).intervalIntegrable (-c) (-x)
  have hg_int : ∫ y in (-c)..(-x), ((Real.exp (-x) - Real.exp y : ℝ) : ℂ) *
      Complex.exp (Complex.I * (payoffFreq m J J : ℂ) * (y : ℂ)) =
    payoffAntideriv x m J J (-x) - payoffAntideriv x m J J (-c) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ hasDerivAt_payoffAntideriv x m hJ J z) hint_g
  have hG_int : ∫ y in (-c)..(-x), payoffAntideriv x m J J y =
      payoffSecondAntideriv x m J J (-x) - payoffSecondAntideriv x m J J (-c) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z _ ↦ hasDerivAt_payoffSecondAntideriv x m hJ J hJ.ne' z)
      ((continuous_payoffAntideriv x m J J).intervalIntegrable (-c) (-x))
  have hy_ibp : ∫ y in (-c)..(-x), (y : ℂ) *
      (((Real.exp (-x) - Real.exp y : ℝ) : ℂ) *
        Complex.exp (Complex.I * (payoffFreq m J J : ℂ) * (y : ℂ))) =
      (((-x : ℝ) : ℂ) * payoffAntideriv x m J J (-x) +
        (c : ℂ) * payoffAntideriv x m J J (-c)) -
      (payoffSecondAntideriv x m J J (-x) - payoffSecondAntideriv x m J J (-c)) := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := fun y : ℝ ↦ (y : ℂ)) (u' := fun _ : ℝ ↦ (1 : ℂ))
      (v := payoffAntideriv x m J J)
      (v' := fun y : ℝ ↦ ((Real.exp (-x) - Real.exp y : ℝ) : ℂ) *
        Complex.exp (Complex.I * (payoffFreq m J J : ℂ) * (y : ℂ)))
      (fun z _ ↦ Complex.ofRealCLM.hasDerivAt (x := z))
      (fun z _ ↦ hasDerivAt_payoffAntideriv x m hJ J z)
      ((by fun_prop : Continuous fun _ : ℝ ↦ (1 : ℂ)).intervalIntegrable (-c) (-x)) hint_g
    simp only [one_mul, hG_int] at hibp
    rw [hibp]; push_cast; ring
  have hint_comb : IntervalIntegrable
      (fun y : ℝ ↦
        (-(k : ℂ)) * (((Real.exp (-x) - Real.exp y : ℝ) : ℂ) *
          Complex.exp (Complex.I * (payoffFreq m J J : ℂ) * (y : ℂ))) +
        ((2 : ℝ) ^ m : ℂ) * ((y : ℂ) * (((Real.exp (-x) - Real.exp y : ℝ) : ℂ) *
          Complex.exp (Complex.I * (payoffFreq m J J : ℂ) * (y : ℂ))))) volume (-c) (-x) :=
    (hint_g.const_mul _).add ((hint_g.continuousOn_mul (by fun_prop)).const_mul _)
  have h_im_eq :
      ∫ y in (-c)..(-x), ((2 : ℝ) ^ m * y - k) * (Real.exp (-x) - Real.exp y) *
          Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k)) =
        (-1 : ℝ) ^ k *
          (∫ y in (-c)..(-x),
            ((-(k : ℂ)) * (((Real.exp (-x) - Real.exp y : ℝ) : ℂ) *
              Complex.exp (Complex.I * (payoffFreq m J J : ℂ) * (y : ℂ))) +
            ((2 : ℝ) ^ m : ℂ) * ((y : ℂ) * (((Real.exp (-x) - Real.exp y : ℝ) : ℂ) *
              Complex.exp (Complex.I * (payoffFreq m J J : ℂ) * (y : ℂ)))))).im := by
    rw [← Complex.im_ofReal_mul, ← intervalIntegral.integral_const_mul]
    change _ = Complex.imCLM (∫ y in (-c)..(-x), _)
    rw [← Complex.imCLM.intervalIntegral_comp_comm (hint_comb.const_mul _)]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [Complex.imCLM_apply, Complex.im_ofReal_mul, hsin y]
    have hfac :
        (-(k : ℂ)) * (((Real.exp (-x) - Real.exp y : ℝ) : ℂ) *
            Complex.exp (Complex.I * (payoffFreq m J J : ℂ) * (y : ℂ))) +
          ((2 : ℝ) ^ m : ℂ) * ((y : ℂ) * (((Real.exp (-x) - Real.exp y : ℝ) : ℂ) *
            Complex.exp (Complex.I * (payoffFreq m J J : ℂ) * (y : ℂ)))) =
        ((((2 : ℝ) ^ m * y - k) * (Real.exp (-x) - Real.exp y) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (payoffFreq m J J : ℂ) * (y : ℂ)) := by push_cast; ring
    rw [hfac, Complex.im_ofReal_mul]; ring
  rw [h_im_eq, intervalIntegral.integral_add (hint_g.const_mul _)
    ((hint_g.continuousOn_mul (by fun_prop)).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hg_int, hy_ibp]
  congr 2; ring

/-- **Exact closed-form evaluation of `\label{eqn:vmk_maclaurin_first}`** (Section 4.1,
lines 205–208). -/
theorem centeredPayoffFirstEM_eq_closedForm
    (F x c : ℝ) (m : ℕ) {J : ℕ} (hJ : 0 < J) (k : ℤ) :
    centeredPayoffFirstEM F x c m J k = centeredPayoffFirstEMClosedForm F x c m J k := by
  have hsum_split :
      (∑ j ∈ Finset.range (J + 1),
        (trapEndpointWeight J j : ℂ) *
          Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (j : ℝ) / (J : ℝ))) *
          (payoffAntideriv x m J j (-x) - payoffAntideriv x m J j (-c))).re =
      ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
        ((1 / 2 : ℝ) + (1 / 2) * Real.cos (Real.pi * ((2 : ℝ) ^ m * y - k)) +
          ∑ j ∈ Finset.Ico 1 J, Real.cos ((Real.pi * (j : ℝ) / J) * ((2 : ℝ) ^ m * y - k))) := by
    rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hJ]
    simp only [Complex.add_re, Complex.re_sum, trapEndpointWeight_apply, true_or, or_true,
      ↓reduceIte, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    have hw : ∀ j ∈ Finset.Ico 1 J,
        (((if j = 0 ∨ j = J then (1 / 2 : ℝ) else 1 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (j : ℝ) / (J : ℝ))) *
          (payoffAntideriv x m J j (-x) - payoffAntideriv x m J j (-c))).re =
        ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
          Real.cos ((Real.pi * (j : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k)) := by
      intro j hj
      have hj0 : ¬ (j = 0 ∨ j = J) := by rw [Finset.mem_Ico] at hj; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), Complex.ofReal_one, one_mul,
        re_cexp_mul_payoffAntideriv_diff x c m hJ j k]
    have h0 :
        (((1 : ℂ) / 2) *
          Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * ((0 : ℕ) : ℝ) / (J : ℝ))) *
          (payoffAntideriv x m J 0 (-x) - payoffAntideriv x m J 0 (-c))).re =
        ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) * (1 / 2 : ℝ) := by
      have h0' := re_cexp_mul_payoffAntideriv_diff x c m hJ 0 k
      have hhalf :
          (((1 : ℂ) / 2) *
            Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * ((0 : ℕ) : ℝ) / (J : ℝ))) *
            (payoffAntideriv x m J 0 (-x) - payoffAntideriv x m J 0 (-c))).re =
          (1 / 2 : ℝ) *
            (Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * ((0 : ℕ) : ℝ) / (J : ℝ))) *
              (payoffAntideriv x m J 0 (-x) - payoffAntideriv x m J 0 (-c))).re := by
        rw [mul_assoc]; norm_num [Complex.mul_re]
      rw [hhalf, h0', ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [Nat.cast_zero, mul_zero, zero_div]
      rw [zero_mul, Real.cos_zero]
      ring
    have hJterm :
        (((1 : ℂ) / 2) *
          Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (J : ℝ) / (J : ℝ))) *
          (payoffAntideriv x m J J (-x) - payoffAntideriv x m J J (-c))).re =
        ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
          ((1 / 2 : ℝ) * Real.cos (Real.pi * ((2 : ℝ) ^ m * y - k))) := by
      have hJ' := re_cexp_mul_payoffAntideriv_diff x c m hJ J k
      have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
      have hpi : Real.pi * (J : ℝ) / (J : ℝ) = Real.pi := by field_simp [hJ0]
      rw [hpi] at hJ'
      have hhalf :
          (((1 : ℂ) / 2) *
            Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (J : ℝ) / (J : ℝ))) *
            (payoffAntideriv x m J J (-x) - payoffAntideriv x m J J (-c))).re =
          (1 / 2 : ℝ) *
            (Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (J : ℝ) / (J : ℝ))) *
              (payoffAntideriv x m J J (-x) - payoffAntideriv x m J J (-c))).re := by
        rw [mul_assoc]; norm_num [Complex.mul_re]
      rw [hhalf, hJ', ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [h0, hJterm, Finset.sum_congr rfl hw]
    have hint_all : ∀ j ∈ Finset.Ico 1 J, IntervalIntegrable
        (fun y : ℝ ↦ (Real.exp (-x) - Real.exp y) *
          Real.cos ((Real.pi * (j : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k))) volume (-c) (-x) :=
      fun j _ ↦ (by fun_prop : Continuous _).intervalIntegrable (-c) (-x)
    have hint_sum : IntervalIntegrable
        (fun y : ℝ ↦ ∑ j ∈ Finset.Ico 1 J, (Real.exp (-x) - Real.exp y) *
          Real.cos ((Real.pi * (j : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k))) volume (-c) (-x) :=
      (by fun_prop : Continuous _).intervalIntegrable (-c) (-x)
    have hint0 : IntervalIntegrable
        (fun y : ℝ ↦ (Real.exp (-x) - Real.exp y) * (1 / 2 : ℝ)) volume (-c) (-x) :=
      (by fun_prop : Continuous _).intervalIntegrable (-c) (-x)
    have hintJ : IntervalIntegrable
        (fun y : ℝ ↦ (Real.exp (-x) - Real.exp y) *
          ((1 / 2 : ℝ) * Real.cos (Real.pi * ((2 : ℝ) ^ m * y - k)))) volume (-c) (-x) :=
      (by fun_prop : Continuous _).intervalIntegrable (-c) (-x)
    rw [← intervalIntegral.integral_finsetSum hint_all,
      ← intervalIntegral.integral_add hint0 hint_sum,
      ← intervalIntegral.integral_add (hint0.add hint_sum) hintJ]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hsum_eq :
        (Real.exp (-x) - Real.exp y) *
          ∑ j ∈ Finset.Ico 1 J, Real.cos ((Real.pi * (j : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k)) =
        ∑ j ∈ Finset.Ico 1 J, (Real.exp (-x) - Real.exp y) *
          Real.cos ((Real.pi * (j : ℝ) / (J : ℝ)) * ((2 : ℝ) ^ m * y - k)) :=
      Finset.mul_sum _ _ _
    rw [← hsum_eq]
    ring
  rw [centeredPayoffFirstEM_apply, centeredPayoffTrapezoidal_apply,
    centeredPayoffFirstEMClosedForm_apply, hsum_split, im_corr_integral_eq_closedForm x c m hJ k]
  ring

/-- Zero-padded input vector $\Phi \in \mathbb{C}^{\mathbb{Z} / 2 J \mathbb{Z}}$ of length $2 J$
for the FFT evaluation of `centeredPayoffFirstEMClosedForm` (Section 4.1, lines 203–205). -/
def centeredPayoffDftInput (x c : ℝ) (m J : ℕ) (j : ZMod (2 * J)) : ℂ :=
  if j.val ≤ J then
    (trapEndpointWeight J j.val : ℂ) *
      (payoffAntideriv x m J j.val (-x) - payoffAntideriv x m J j.val (-c))
  else 0

@[simp, grind =]
theorem centeredPayoffDftInput_apply (x c : ℝ) (m J : ℕ) (j : ZMod (2 * J)) :
    centeredPayoffDftInput x c m J j =
      if j.val ≤ J then
        (trapEndpointWeight J j.val : ℂ) *
          (payoffAntideriv x m J j.val (-x) - payoffAntideriv x m J j.val (-c))
      else 0 := by
  rfl

/-- Exact identification of the $(J + 1)$-term closed-form payoff sum with the length-$2J$
discrete Fourier transform `ZMod.dft` of `centeredPayoffDftInput` (Section 4.1, lines 203–205). -/
theorem sum_payoffAntideriv_eq_dft (x c : ℝ) (m J : ℕ) [NeZero (2 * J)] (k : ℤ) :
    (∑ j ∈ Finset.range (J + 1),
      (trapEndpointWeight J j : ℂ) *
        Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (j : ℝ) / (J : ℝ))) *
        (payoffAntideriv x m J j (-x) - payoffAntideriv x m J j (-c))) =
      ZMod.dft (centeredPayoffDftInput x c m J) (k : ZMod (2 * J)) := by
  have h2J : 0 < 2 * J := Nat.pos_of_ne_zero (NeZero.ne (2 * J))
  have hJ : 0 < J := by omega
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ.ne'
  rw [ZMod.dft_apply]
  have hbij : ∑ j : ZMod (2 * J),
      ZMod.stdAddChar (-(j * (k : ZMod (2 * J)))) • centeredPayoffDftInput x c m J j =
      ∑ n ∈ Finset.range (2 * J),
        ZMod.stdAddChar (-((n : ZMod (2 * J)) * (k : ZMod (2 * J)))) •
          centeredPayoffDftInput x c m J (n : ZMod (2 * J)) := by
    refine Finset.sum_bij (fun (j : ZMod (2 * J)) _ ↦ j.val) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_range.mpr (ZMod.val_lt j)
    · intro j₁ _ j₂ _ h; exact ZMod.val_injective (2 * J) h
    · intro n hn
      rw [Finset.mem_range] at hn
      exact ⟨(n : ZMod (2 * J)), Finset.mem_univ _, ZMod.val_natCast_of_lt hn⟩
    · intro j _; rw [ZMod.natCast_zmod_val]
  rw [hbij, ← Finset.sum_range_add_sum_Ico _ (by omega : J + 1 ≤ 2 * J)]
  have htail : ∑ n ∈ Finset.Ico (J + 1) (2 * J),
      ZMod.stdAddChar (-((n : ZMod (2 * J)) * (k : ZMod (2 * J)))) •
        centeredPayoffDftInput x c m J (n : ZMod (2 * J)) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [Finset.mem_Ico] at hn
    rw [centeredPayoffDftInput_apply, ZMod.val_natCast_of_lt hn.2,
      ite_eq_right_iff.mpr (fun h ↦ by omega), smul_zero]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  rw [centeredPayoffDftInput_apply, ZMod.val_natCast_of_lt (by omega : n < 2 * J),
    ite_eq_left_iff.mpr (fun h ↦ by omega), smul_eq_mul]
  have hchar : ZMod.stdAddChar (-((n : ZMod (2 * J)) * (k : ZMod (2 * J)))) =
      Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (n : ℝ) / (J : ℝ))) := by
    have hcast : -((n : ZMod (2 * J)) * (k : ZMod (2 * J))) =
        (((-(n : ℤ) * k) : ℤ) : ZMod (2 * J)) := by push_cast; ring
    rw [hcast, ZMod.stdAddChar_coe]
    congr 1; push_cast; field_simp [hJ0]
  rw [hchar]; ring

/-- FFT representation of the leading sum of `centeredPayoffFirstEMClosedForm` via `ZMod.dft` on
`ZMod (2 * J)` (Section 4.1, lines 203–205). -/
theorem centeredPayoffFirstEM_leading_eq_dft
    (F x c : ℝ) (m J : ℕ) [NeZero (2 * J)] (k : ℤ) :
    ((2 : ℝ) ^ ((m : ℝ) / 2) * F / (J : ℝ)) *
        (∑ j ∈ Finset.range (J + 1),
          (trapEndpointWeight J j : ℂ) *
            Complex.exp (-Complex.I * Real.pi * ((k : ℝ) * (j : ℝ) / (J : ℝ))) *
            (payoffAntideriv x m J j (-x) - payoffAntideriv x m J j (-c))).re =
      ((2 : ℝ) ^ ((m : ℝ) / 2) * F / (J : ℝ)) *
        (ZMod.dft (centeredPayoffDftInput x c m J) (k : ZMod (2 * J))).re := by
  rw [sum_payoffAntideriv_eq_dft]

/-- At-the-money ($x = 0$, $F = K$), `centeredPayoffFirstEMClosedFormPrinted` and
`centeredPayoffFirstEMClosedForm` agree identically. -/
theorem centeredPayoffFirstEMClosedFormPrinted_eq_at_zero
    (F c : ℝ) (m J : ℕ) (k : ℤ) :
    centeredPayoffFirstEMClosedFormPrinted F 0 c m J k =
      centeredPayoffFirstEMClosedForm F 0 c m J k := by
  have hg : payoffAntiderivPrinted 0 m J = payoffAntideriv 0 m J := by
    ext j z
    by_cases hj : j = 0
    · subst hj; simp [payoffAntiderivPrinted, payoffAntideriv]
    · simp [payoffAntiderivPrinted, hj]
  simp only [centeredPayoffFirstEMClosedFormPrinted_apply,
    centeredPayoffFirstEMClosedForm_apply, hg]

/-- **Counterexample to the literal printed $j = 0$ antiderivative $g_0(z) = z - e^z$**
(`README.md#formalization-notes` Item 3; Section 4.1, line 208): at $F = 1$, $x = -1$ ($K = e > 1$),
$c = 2$,
$m = 0$, $J = 1$, and $k = 0$, `centeredPayoffFirstEM 1 (-1) 2 0 1 0` disagrees strictly with
`centeredPayoffFirstEMClosedFormPrinted 1 (-1) 2 0 1 0` by $\frac{3}{2}(e - 1) \ne 0$. -/
theorem centeredPayoffFirstEM_ne_printed_closedForm :
    centeredPayoffFirstEM 1 (-1) 2 0 1 0 ≠
      centeredPayoffFirstEMClosedFormPrinted 1 (-1) 2 0 1 0 := by
  rw [centeredPayoffFirstEM_eq_closedForm 1 (-1) 2 0 zero_lt_one 0,
    centeredPayoffFirstEMClosedForm_apply, centeredPayoffFirstEMClosedFormPrinted_apply,
    Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
  have h0_rep : ∀ z : ℝ, payoffAntideriv (-1) 0 1 0 z =
      ((Real.exp (-(-1 : ℝ)) * z - Real.exp z : ℝ) : ℂ) := fun z ↦ by
    simp [payoffAntideriv]
  have h0_prt : ∀ z : ℝ, payoffAntiderivPrinted (-1) 0 1 0 z =
      ((z - Real.exp z : ℝ) : ℂ) := fun z ↦ by
    simp [payoffAntiderivPrinted]
  have h1_prt : ∀ z : ℝ, payoffAntiderivPrinted (-1) 0 1 1 z =
      payoffAntideriv (-1) 0 1 1 z := fun z ↦ by
    simp [payoffAntiderivPrinted, h1]
  simp only [h0_rep, h0_prt, h1_prt]
  intro heq
  have hdiff :
      ((2 : ℝ) ^ (((0 : ℕ) : ℝ) / 2) * 1 / ((1 : ℕ) : ℝ)) *
          ((trapEndpointWeight 1 0 : ℂ) *
              Complex.exp (-Complex.I * Real.pi * (((0 : ℤ) : ℝ) * ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) *
              (((Real.exp (-(-1 : ℝ)) * -(-1 : ℝ) - Real.exp (-(-1 : ℝ)) : ℝ) : ℂ) -
                ((Real.exp (-(-1 : ℝ)) * -(2 : ℝ) - Real.exp (-(2 : ℝ)) : ℝ) : ℂ)) +
            (trapEndpointWeight 1 1 : ℂ) *
              Complex.exp (-Complex.I * Real.pi * (((0 : ℤ) : ℝ) * ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) *
              (payoffAntideriv (-1) 0 1 1 (-(-1 : ℝ)) -
                payoffAntideriv (-1) 0 1 1 (-(2 : ℝ)))).re =
        ((2 : ℝ) ^ (((0 : ℕ) : ℝ) / 2) * 1 / ((1 : ℕ) : ℝ)) *
          ((trapEndpointWeight 1 0 : ℂ) *
              Complex.exp (-Complex.I * Real.pi * (((0 : ℤ) : ℝ) * ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) *
              (((-(-1 : ℝ) - Real.exp (-(-1 : ℝ)) : ℝ) : ℂ) -
                ((-(2 : ℝ) - Real.exp (-(2 : ℝ)) : ℝ) : ℂ)) +
            (trapEndpointWeight 1 1 : ℂ) *
              Complex.exp (-Complex.I * Real.pi * (((0 : ℤ) : ℝ) * ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) *
              (payoffAntideriv (-1) 0 1 1 (-(-1 : ℝ)) -
                payoffAntideriv (-1) 0 1 1 (-(2 : ℝ)))).re := by
    linarith
  norm_num [trapEndpointWeight_apply, Complex.add_re, Complex.ofReal_re] at hdiff
  have hexp1 : 1 < (Complex.exp (1 : ℂ)).re := by
    have h1re : (Complex.exp ((1 : ℝ) : ℂ)).re = Real.exp 1 := Complex.exp_ofReal_re 1
    norm_num at h1re
    rw [h1re]
    exact Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

end Papers.arxiv_2401_01758

end
