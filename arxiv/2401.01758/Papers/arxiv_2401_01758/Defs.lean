module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Le Floc'h, "Notes on the SWIFT
   method based on Shannon Wavelets for Option Pricing -- Revisited", arXiv:2401.01758 (v3),
   https://arxiv.org/abs/2401.01758. Original paper copyright (c) 2023 Fabien Le Floc'h, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.TrigEulerMaclaurin
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Map

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions and Section 2 Formulation of the SWIFT Option Pricing Method

Formalizes Section 2 ("Quick summary of the SWIFT method") of Fabien Le Floc'h,
*Notes on the SWIFT method based on Shannon Wavelets for Option Pricing -- Revisited*,
`arXiv:2401.01758v3`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2401.01758».vanillaPutPayoff`, `Papers.«arxiv-2401.01758».centeredPutPayoff`:
  the strike-centered terminal put payoff $v(y, T) = K \max(1 - e^y, 0)$ and its forward-centered
  counterpart $K \max(1 - e^{x+y}, 0) = F \max(e^{-x} - e^y, 0)$ for $x = \log(F / K)$.
- `Papers.«arxiv-2401.01758».swiftDensityCoeff`, `Papers.«arxiv-2401.01758».swiftPayoffCoeff`,
  `Papers.«arxiv-2401.01758».swiftPrice`:
  the Shannon wavelet density projection $c_{m,k} = \int_{\mathbb{R}} f(y)\,\phi_{m,k}(y)\,dy$,
  the payoff projection $V_{m,k} = \int_{-c}^c v(y, T)\,\phi_{m,k}(y)\,dy$, and the symmetric
  $2\kappa$-term SWIFT price $B(t, T) \sum_{k = 1 - \kappa}^{\kappa} c_{m,k} V_{m,k}$.
- `Papers.«arxiv-2401.01758».fourierTransform`,
  `Papers.«arxiv-2401.01758».fourierTransform_eq_charFun_neg`,
  `Papers.«arxiv-2401.01758».charFun_map_add_right_neg`:
  the Fourier transform $\hat{f}(\omega) = \int_{\mathbb{R}} f(y) e^{-i\omega y}\,dy$, its exact
  identification $\hat{f}(\omega) = \psi(-\omega)$ with `MeasureTheory.charFun` for an $L^1$
  density, and the shift decomposition $\hat{f}(\omega, x) = \hat{f}(\omega, 0) e^{-i\omega x}$ on
  translated measures.
- `Papers.«arxiv-2401.01758».vietaDensityCoeff`,
  `Papers.«arxiv-2401.01758».vietaPayoffCoeff`,
  `Papers.«arxiv-2401.01758».vietaPayoffCoeffPrinted`:
  the Vieta/midpoint wavelet approximations of $c_{m,k}$ and $V_{m,k}$, proving exact agreement
  between the complex exponential form $\mathrm{Re}(e^{-i\omega_j k}\int_{-c}^0 (1 - e^y)
  e^{i\omega_j 2^m y}\,dy)$ and integrating the Vieta cosine sum against `vanillaPutPayoff`, as
  well as documenting the printed $[0, c]$ upper-half integral discrepancy
  (`README.md#formalization-notes` Item 1).
- `Papers.«arxiv-2401.01758».centeredPayoffSecondEM`,
  `Papers.«arxiv-2401.01758».sinc_second_eulerMaclaurin_approx`:
  the forward-centered second Euler–Maclaurin payoff formula (`\label{eqn:vmk_maclaurin_second}`),
  its cosine integral representation (`\label{eqn:sinc_integral_repr}`), and equivalence of the
  Vieta $\mathrm{sinc}$ expansion with the composite midpoint rule on $[0, \pi]$.

## Source correspondence

- `swift_notes_revisited.tex` (`arXiv:2401.01758v3`, Section 2,
  lines 73–114):
  - Display eq. (lines 75–77) and `\label{eqn:vmk}` (lines 80–83): `vanillaPutPayoff`,
    `swiftDensityCoeff`, `swiftPayoffCoeff`, `swiftPrice`.
  - Characteristic function & Lévy shift decomposition (line 86): `fourierTransform`,
    `fourierTransform_eq_charFun_neg`, `charFun_map_add_right_neg`.
  - Vieta approximations (lines 89–98): `vietaDensityCoeff`, `vietaPayoffCoeff`,
    `vietaPayoffCoeffPrinted`, `vietaPayoffCoeff_eq_integral_trigMidpointSum`,
    `vietaPayoffCoeffPrinted_neg_counterexample`.
  - `\label{eqn:vmk_maclaurin_second}` (lines 101–110): `centeredPayoffSecondEM`,
    `centeredPayoffMidpoint`, `centeredPayoffSecondEM_eq_integral`,
    `sinc_second_eulerMaclaurin_approx`.
  - `\label{eqn:sinc_integral_repr}` and midpoint-Vieta equivalence (lines 112–113):
    `sinc_eq_integral_cos_zero_pi`, `vietaSincApprox_eq_compositeMidpoint`.

## Formalization Notes

- Section 2, line 96 (`arXiv:2401.01758v3`): the displayed Vieta put payoff formula writes the
  integration domain as $\int_0^c (1 - e^y) e^{i\omega_j 2^m y}\,dy$, whereas the vanilla put
  payoff $v(y, T) = K \max(1 - e^y, 0)$ is supported on $(-\infty, 0]$ (so on $I_m = [-c, c]$ with
  $c > 0$ the support is $[-c, 0]$, while $1 - e^y < 0$ on $(0, c]$). Both the corrected $[-c, 0]$
  formula (`vietaPayoffCoeff`) and a concrete counterexample refuting the literal $[0, c]$ integral
  (`vietaPayoffCoeffPrinted_neg_counterexample`) are proved here; see
  `README.md#formalization-notes` Item 1.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_01758

open scoped BigOperators Nat Topology
open Complex intervalIntegral MeasureTheory PaperLib.Quadrature Quadrature Set

/-! ### 1. Payoffs, Shannon Wavelet Coefficients, and SWIFT Option Price -/

/-- Terminal payoff $v(y, T) = K \max(1 - e^y, 0)$ of a European vanilla put option with strike
$K \in \mathbb{R}$ as a function of terminal log-moneyness $y = \ln(F(T, T) / K)$. -/
def vanillaPutPayoff (K y : ℝ) : ℝ :=
  K * max (1 - Real.exp y) 0

theorem vanillaPutPayoff_def :
    vanillaPutPayoff = fun K y : ℝ ↦ K * max (1 - Real.exp y) 0 := by
  ext K y
  rfl

@[simp, grind =]
theorem vanillaPutPayoff_apply (K y : ℝ) :
    vanillaPutPayoff K y = K * max (1 - Real.exp y) 0 := by
  rfl

/-- On $(-\infty, 0]$, $1 - e^y \ge 0$, so `vanillaPutPayoff K y = K * (1 - e^y)`. -/
theorem vanillaPutPayoff_of_nonpos (K : ℝ) {y : ℝ} (hy : y ≤ 0) :
    vanillaPutPayoff K y = K * (1 - Real.exp y) := by
  have hexp : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy
  rw [vanillaPutPayoff_apply, max_eq_left (sub_nonneg.mpr hexp)]

/-- On $[0, \infty)$, $1 - e^y \le 0$, so `vanillaPutPayoff K y = 0`. -/
theorem vanillaPutPayoff_of_nonneg (K : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    vanillaPutPayoff K y = 0 := by
  have hexp : 1 ≤ Real.exp y := Real.one_le_exp hy
  rw [vanillaPutPayoff_apply, max_eq_right (sub_nonpos.mpr hexp), mul_zero]

/-- Continuity of `vanillaPutPayoff K`. -/
@[fun_prop]
theorem continuous_vanillaPutPayoff (K : ℝ) : Continuous (vanillaPutPayoff K) := by
  unfold vanillaPutPayoff
  fun_prop

/-- Forward-centered terminal put payoff $v_{\mathrm{fwd}}(y, T) = F \max(e^{-x} - e^y, 0)$ in
centered log-return coordinates, where $x = \ln(F / K)$ so $K = F e^{-x}$. -/
def centeredPutPayoff (F x y : ℝ) : ℝ :=
  F * max (Real.exp (-x) - Real.exp y) 0

theorem centeredPutPayoff_def :
    centeredPutPayoff = fun F x y : ℝ ↦ F * max (Real.exp (-x) - Real.exp y) 0 := by
  ext F x y
  rfl

@[simp, grind =]
theorem centeredPutPayoff_apply (F x y : ℝ) :
    centeredPutPayoff F x y = F * max (Real.exp (-x) - Real.exp y) 0 := by
  rfl

/-- Exact change of coordinates relating `centeredPutPayoff` and `vanillaPutPayoff`: when
$F, K > 0$ and $x = \ln(F / K)$, $F \max(e^{-x} - e^y, 0) = K \max(1 - e^{x + y}, 0)$. -/
theorem centeredPutPayoff_eq_vanillaPutPayoff {F K : ℝ} (hF : 0 < F) (hK : 0 < K) (y : ℝ) :
    centeredPutPayoff F (Real.log (F / K)) y =
      vanillaPutPayoff K (Real.log (F / K) + y) := by
  have hFK : 0 < F / K := div_pos hF hK
  have hexp_neg : Real.exp (-Real.log (F / K)) = K / F := by
    rw [Real.exp_neg, Real.exp_log hFK, inv_div]
  have hexp_add : Real.exp (Real.log (F / K) + y) = (F / K) * Real.exp y := by
    rw [Real.exp_add, Real.exp_log hFK]
  rw [centeredPutPayoff_apply, vanillaPutPayoff_apply, hexp_neg, hexp_add]
  have hfactor : K / F - Real.exp y = (K / F) * (1 - (F / K) * Real.exp y) := by
    field_simp [hF.ne', hK.ne']
  have hKF_nn : 0 ≤ K / F := (div_pos hK hF).le
  have hmax : max ((K / F) * (1 - (F / K) * Real.exp y)) 0 =
      (K / F) * max (1 - (F / K) * Real.exp y) 0 := by
    calc
      max ((K / F) * (1 - (F / K) * Real.exp y)) 0
        = max ((K / F) * (1 - (F / K) * Real.exp y)) ((K / F) * 0) := by rw [mul_zero]
      _ = (K / F) * max (1 - (F / K) * Real.exp y) 0 :=
          (mul_max_of_nonneg _ _ hKF_nn).symm
  rw [hfactor, hmax, ← mul_assoc]
  have hFK_mul : F * (K / F) = K := by field_simp [hF.ne']
  rw [hFK_mul]

/-- Exact Shannon wavelet density coefficient
$c_{m,k}(f) = \langle f \mid \phi_{m,k} \rangle = \int_{\mathbb{R}} f(y)\,\phi_{m,k}(y)\,dy$
(`\label{eqn:vmk}`). -/
def swiftDensityCoeff (f : ℝ → ℝ) (m : ℕ) (k : ℤ) : ℝ :=
  ∫ y : ℝ, f y * shannonScaling m k y

theorem swiftDensityCoeff_def :
    swiftDensityCoeff = fun (f : ℝ → ℝ) (m : ℕ) (k : ℤ) ↦
      ∫ y : ℝ, f y * shannonScaling m k y := by
  ext f m k
  rfl

@[simp, grind =]
theorem swiftDensityCoeff_apply (f : ℝ → ℝ) (m : ℕ) (k : ℤ) :
    swiftDensityCoeff f m k = ∫ y : ℝ, f y * shannonScaling m k y := by
  rfl

/-- Exact Shannon wavelet payoff coefficient truncated to $I_m = [-c, c]$:
$V_{m,k} = \int_{-c}^{c} v(y)\,\phi_{m,k}(y)\,dy$ (`\label{eqn:vmk}`). -/
def swiftPayoffCoeff (v : ℝ → ℝ) (c : ℝ) (m : ℕ) (k : ℤ) : ℝ :=
  ∫ y in (-c)..c, v y * shannonScaling m k y

theorem swiftPayoffCoeff_def :
    swiftPayoffCoeff = fun (v : ℝ → ℝ) (c : ℝ) (m : ℕ) (k : ℤ) ↦
      ∫ y in (-c)..c, v y * shannonScaling m k y := by
  ext v c m k
  rfl

@[simp, grind =]
theorem swiftPayoffCoeff_apply (v : ℝ → ℝ) (c : ℝ) (m : ℕ) (k : ℤ) :
    swiftPayoffCoeff v c m k = ∫ y in (-c)..c, v y * shannonScaling m k y := by
  rfl

/-- Symmetric $2\kappa$-term SWIFT option pricing formula (Section 2, line 76):
$v(x, t) = B(t, T) \sum_{k = 1 - \kappa}^{\kappa} c_{m,k} V_{m,k}$. -/
def swiftPrice (B : ℝ) (κ : ℕ) (cCoeff VCoeff : ℤ → ℝ) : ℝ :=
  B * ∑ k ∈ Finset.Icc (1 - (κ : ℤ)) (κ : ℤ), cCoeff k * VCoeff k

theorem swiftPrice_def :
    swiftPrice = fun (B : ℝ) (κ : ℕ) (cCoeff VCoeff : ℤ → ℝ) ↦
      B * ∑ k ∈ Finset.Icc (1 - (κ : ℤ)) (κ : ℤ), cCoeff k * VCoeff k := by
  ext B κ cCoeff VCoeff
  rfl

@[simp, grind =]
theorem swiftPrice_apply (B : ℝ) (κ : ℕ) (cCoeff VCoeff : ℤ → ℝ) :
    swiftPrice B κ cCoeff VCoeff =
      B * ∑ k ∈ Finset.Icc (1 - (κ : ℤ)) (κ : ℤ), cCoeff k * VCoeff k := by
  rfl

/-- The symmetric SWIFT index set $\{1 - \kappa, \dots, \kappa\}$ has cardinality $2\kappa$. -/
theorem card_swiftIndexSet (κ : ℕ) :
    (Finset.Icc (1 - (κ : ℤ)) (κ : ℤ)).card = 2 * κ := by
  rw [Int.card_Icc]
  omega

/-- For $c \ge 0$, the strike-centered vanilla put payoff coefficient on $[-c, c]$ reduces to an
integral over $[-c, 0]$:
$\int_{-c}^c v(y, T)\,\phi_{m,k}(y)\,dy = K \int_{-c}^0 (1 - e^y)\,\phi_{m,k}(y)\,dy$. -/
theorem swiftPayoffCoeff_vanillaPut_eq_neg_c_to_zero (K : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (m : ℕ) (k : ℤ) :
    swiftPayoffCoeff (vanillaPutPayoff K) c m k =
      K * ∫ y in (-c)..0, (1 - Real.exp y) * shannonScaling m k y := by
  rw [swiftPayoffCoeff_apply]
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun y : ℝ ↦ vanillaPutPayoff K y * shannonScaling m k y) volume a b := fun a b ↦
    ((continuous_vanillaPutPayoff K).mul (continuous_shannonScaling m k)).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-c) 0) (hint 0 c)]
  have hzero : ∫ y in (0 : ℝ)..c, vanillaPutPayoff K y * shannonScaling m k y = 0 := by
    refine (intervalIntegral.integral_congr fun y hy ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hc] at hy
    simp only [vanillaPutPayoff_of_nonneg K hy.1, zero_mul]
  rw [hzero, add_zero]
  have hneg : ∫ y in (-c)..0, vanillaPutPayoff K y * shannonScaling m k y =
      ∫ y in (-c)..0, K * ((1 - Real.exp y) * shannonScaling m k y) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith : -c ≤ (0 : ℝ))] at hy
    simp only [vanillaPutPayoff_of_nonpos K hy.2, mul_assoc]
  rw [hneg, intervalIntegral.integral_const_mul]

/-! ### 2. Characteristic Function Bridge and Lévy Shift Decomposition -/

/-- The one-dimensional Fourier transform
$\hat{f}(\omega) = \int_{\mathbb{R}} f(y) e^{-i\omega y}\,dy$
following the sign convention of Section 2 (line 86). -/
def fourierTransform (f : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ y : ℝ, (f y : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (y : ℂ))

theorem fourierTransform_def :
    fourierTransform = fun (f : ℝ → ℝ) (ω : ℝ) ↦
      ∫ y : ℝ, (f y : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (y : ℂ)) := by
  ext f ω
  rfl

@[simp, grind =]
theorem fourierTransform_apply (f : ℝ → ℝ) (ω : ℝ) :
    fourierTransform f ω =
      ∫ y : ℝ, (f y : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (y : ℂ)) := by
  rfl

/-- At $\omega = 0$, $\hat{f}(0) = \int_{\mathbb{R}} f(y)\,dy$. -/
theorem fourierTransform_zero (f : ℝ → ℝ) :
    fourierTransform f 0 = ((∫ y : ℝ, f y) : ℂ) := by
  rw [fourierTransform_apply]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]

/-- Identification $\hat{f}(\omega) = \psi(-\omega)$ (Section 2, line 86) between `fourierTransform`
of a nonnegative $L^1$ density $f$ and `MeasureTheory.charFun` of the measure
$\mu = \mathrm{volume.withDensity}(\mathrm{ENNReal.ofReal} \circ f)$. -/
theorem fourierTransform_eq_charFun_neg {f : ℝ → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hf_int : Integrable f)
    (ω : ℝ) :
    fourierTransform f ω =
      MeasureTheory.charFun (volume.withDensity (fun y ↦ ENNReal.ofReal (f y))) (-ω) := by
  rw [MeasureTheory.charFun_apply_real]
  have hmeas : AEMeasurable (fun y : ℝ ↦ ENNReal.ofReal (f y)) volume :=
    hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ y : ℝ ∂volume, ENNReal.ofReal (f y) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt, fourierTransform_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hf_nn y), Complex.real_smul]
  congr 1
  congr 1
  push_cast
  ring

/-- **Lévy shift factorization of the Fourier transform** (Section 2, line 86): if $\mu_0$ is any
Borel measure on $\mathbb{R}$ and $\mu_x = \mu_0.\mathrm{map}(z \mapsto z + x)$ is its
log-moneyness translation by $x \in \mathbb{R}$, then setting $\hat{f}(\omega, x) :=
\psi_x(-\omega) = \mathrm{charFun}\,\mu_x\,(-\omega)$ yields
$\hat{f}(\omega, x) = \hat{f}(\omega, 0)\,e^{-i\omega x}$. -/
theorem charFun_map_add_right_neg (μ₀ : Measure ℝ) (x ω : ℝ) :
    MeasureTheory.charFun (μ₀.map (fun z : ℝ ↦ z + x)) (-ω) =
      MeasureTheory.charFun μ₀ (-ω) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) := by
  rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply_real]
  have hmeas : AEMeasurable (fun z : ℝ ↦ z + x) μ₀ :=
    (continuous_id.add continuous_const).measurable.aemeasurable
  have hcont : AEStronglyMeasurable
      (fun y : ℝ ↦ Complex.exp (((-ω : ℝ) : ℂ) * (y : ℂ) * Complex.I))
      (μ₀.map (fun z : ℝ ↦ z + x)) :=
    (by fun_prop : Continuous fun y : ℝ ↦
      Complex.exp (((-ω : ℝ) : ℂ) * (y : ℂ) * Complex.I)).aestronglyMeasurable
  rw [integral_map hmeas hcont, ← MeasureTheory.integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### 3. Vieta Approximations of Wavelet Coefficients and Section 2 Payoff Domain -/

/-- Vieta/midpoint frequency $\omega_{j+1} = \frac{\pi}{J}(j + 1/2)$ (`Quadrature.trigMidpointNode`)
scaled to wavelet resolution $m$, giving the density coefficient approximation (Section 2, line 95):
$c_{m,k}^{\mathrm{Vieta}} = \frac{2^{m/2}}{J} \sum_{j=0}^{J-1}
\mathrm{Re}\bigl(\hat{f}(\omega_{j+1} 2^m) e^{i\omega_{j+1} k}\bigr)$. -/
def vietaDensityCoeff (fHat : ℝ → ℂ) (m : ℕ) (J : ℕ) (k : ℤ) : ℝ :=
  ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
    ∑ j ∈ Finset.range J,
      (fHat (trigMidpointNode J j * (2 : ℝ) ^ m) *
        Complex.exp (Complex.I * (trigMidpointNode J j : ℂ) * (k : ℂ))).re

theorem vietaDensityCoeff_def :
    vietaDensityCoeff = fun (fHat : ℝ → ℂ) (m J : ℕ) (k : ℤ) ↦
      ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
        ∑ j ∈ Finset.range J,
          (fHat (trigMidpointNode J j * (2 : ℝ) ^ m) *
            Complex.exp (Complex.I * (trigMidpointNode J j : ℂ) * (k : ℂ))).re := by
  ext fHat m J k
  rfl

@[simp, grind =]
theorem vietaDensityCoeff_apply (fHat : ℝ → ℂ) (m J : ℕ) (k : ℤ) :
    vietaDensityCoeff fHat m J k =
      ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
        ∑ j ∈ Finset.range J,
          (fHat (trigMidpointNode J j * (2 : ℝ) ^ m) *
            Complex.exp (Complex.I * (trigMidpointNode J j : ℂ) * (k : ℂ))).re := by
  rfl

/-- Exact bridge showing that for an $L^1$ density $f$, `vietaDensityCoeff (fourierTransform f)` is
obtained by replacing $\mathrm{sinc}$ in `swiftDensityCoeff` with the Vieta cosine sum
`Quadrature.trigMidpointSum`. -/
theorem vietaDensityCoeff_eq_integral_trigMidpointSum {f : ℝ → ℝ} (hf : Integrable f)
    (m J : ℕ) (k : ℤ) :
    vietaDensityCoeff (fourierTransform f) m J k =
      (2 : ℝ) ^ ((m : ℝ) / 2) *
        ∫ y : ℝ, f y * trigMidpointSum ((2 : ℝ) ^ m * y - k) J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  · rw [vietaDensityCoeff_apply]
    have hterm : ∀ j : ℕ,
        (fourierTransform f (trigMidpointNode J j * (2 : ℝ) ^ m) *
            Complex.exp (Complex.I * (trigMidpointNode J j : ℂ) * (k : ℂ))).re =
          ∫ y : ℝ, f y * Real.cos (trigMidpointNode J j * ((2 : ℝ) ^ m * y - k)) := by
      intro j
      let ω := trigMidpointNode J j
      have h_int : Integrable (fun y : ℝ ↦
          (f y : ℂ) * Complex.exp (-Complex.I * ((ω * (2 : ℝ) ^ m : ℝ) : ℂ) * (y : ℂ)) *
            Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ))) := by
        refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
        · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
            (by fun_prop) |>.mul (by fun_prop)
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have h1 : ‖Complex.exp (-Complex.I * ((ω * (2 : ℝ) ^ m : ℝ) : ℂ) * (y : ℂ))‖ = 1 := by
            rw [show -Complex.I * ((ω * (2 : ℝ) ^ m : ℝ) : ℂ) * (y : ℂ) =
              ((-(ω * (2 : ℝ) ^ m * y) : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          have h2 : ‖Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ))‖ = 1 := by
            rw [show Complex.I * (ω : ℂ) * (k : ℂ) =
              (((ω * k : ℝ) : ℂ)) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [h1, h2, mul_one, mul_one]
      rw [fourierTransform_apply, ← MeasureTheory.integral_mul_const]
      have hre := Complex.reCLM.integral_comp_comm h_int
      rw [← Complex.reCLM_apply, ← hre]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only [Complex.reCLM_apply]
      have hexp :
          Complex.exp (-Complex.I * ((ω * (2 : ℝ) ^ m : ℝ) : ℂ) * (y : ℂ)) *
              Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ)) =
            Complex.exp ((-(ω * ((2 : ℝ) ^ m * y - k)) : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [mul_assoc, hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    simp_rw [hterm]
    have h_int_cos : ∀ j ∈ Finset.range J, Integrable
        (fun y : ℝ ↦ f y * Real.cos (trigMidpointNode J j * ((2 : ℝ) ^ m * y - k))) := by
      intro j _
      refine hf.abs.mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
      · exact hf.aestronglyMeasurable.mul (by fun_prop)
      · rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [← MeasureTheory.integral_finsetSum _ h_int_cos]
    have h_pull : ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
        (∫ y : ℝ, ∑ j ∈ Finset.range J,
          f y * Real.cos (trigMidpointNode J j * ((2 : ℝ) ^ m * y - k))) =
        (2 : ℝ) ^ ((m : ℝ) / 2) *
          ((1 / (J : ℝ)) * ∫ y : ℝ, ∑ j ∈ Finset.range J,
            f y * Real.cos (trigMidpointNode J j * ((2 : ℝ) ^ m * y - k))) := by ring
    rw [h_pull]
    congr 1
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [← Finset.mul_sum, trigMidpointSum_def]
    ring

/-- **Repaired Vieta put payoff coefficient** on the true put-support interval $[-c, 0]$
(repairing the $[0, c]$ typo in Section 2, line 96):
$V_{m,k}^{\mathrm{Vieta}} = K \frac{2^{m/2}}{J} \sum_{j=0}^{J-1}
\mathrm{Re}\bigl(e^{-i\omega_{j+1} k} \int_{-c}^0 (1 - e^y) e^{i\omega_{j+1} 2^m y}\,dy\bigr)$. -/
def vietaPayoffCoeff (K c : ℝ) (m J : ℕ) (k : ℤ) : ℝ :=
  K * ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
    ∑ j ∈ Finset.range J,
      (Complex.exp (-Complex.I * (trigMidpointNode J j : ℂ) * (k : ℂ)) *
        ∫ y in (-c)..0, ((1 - Real.exp y : ℝ) : ℂ) *
          Complex.exp (Complex.I * (trigMidpointNode J j : ℂ) * ((2 : ℝ) ^ m : ℂ) * (y : ℂ))).re

theorem vietaPayoffCoeff_def :
    vietaPayoffCoeff = fun (K c : ℝ) (m J : ℕ) (k : ℤ) ↦
      K * ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
        ∑ j ∈ Finset.range J,
          (Complex.exp (-Complex.I * (trigMidpointNode J j : ℂ) * (k : ℂ)) *
            ∫ y in (-c)..0, ((1 - Real.exp y : ℝ) : ℂ) *
              Complex.exp (Complex.I * (trigMidpointNode J j : ℂ) *
                ((2 : ℝ) ^ m : ℂ) * (y : ℂ))).re := by
  ext K c m J k
  rfl

@[simp, grind =]
theorem vietaPayoffCoeff_apply (K c : ℝ) (m J : ℕ) (k : ℤ) :
    vietaPayoffCoeff K c m J k =
      K * ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
        ∑ j ∈ Finset.range J,
          (Complex.exp (-Complex.I * (trigMidpointNode J j : ℂ) * (k : ℂ)) *
            ∫ y in (-c)..0, ((1 - Real.exp y : ℝ) : ℂ) *
              Complex.exp (Complex.I * (trigMidpointNode J j : ℂ) *
                ((2 : ℝ) ^ m : ℂ) * (y : ℂ))).re := by
  rfl

/-- The literally printed $[0, c]$ formula from Section 2, line 96 (`arXiv:2401.01758v3`), retained
to state and prove the counterexample in `README.md#formalization-notes` Item 1. -/
def vietaPayoffCoeffPrinted (K c : ℝ) (m J : ℕ) (k : ℤ) : ℝ :=
  K * ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
    ∑ j ∈ Finset.range J,
      (Complex.exp (-Complex.I * (trigMidpointNode J j : ℂ) * (k : ℂ)) *
        ∫ y in (0 : ℝ)..c, ((1 - Real.exp y : ℝ) : ℂ) *
          Complex.exp (Complex.I * (trigMidpointNode J j : ℂ) * ((2 : ℝ) ^ m : ℂ) * (y : ℂ))).re

theorem vietaPayoffCoeffPrinted_def :
    vietaPayoffCoeffPrinted = fun (K c : ℝ) (m J : ℕ) (k : ℤ) ↦
      K * ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
        ∑ j ∈ Finset.range J,
          (Complex.exp (-Complex.I * (trigMidpointNode J j : ℂ) * (k : ℂ)) *
            ∫ y in (0 : ℝ)..c, ((1 - Real.exp y : ℝ) : ℂ) *
              Complex.exp (Complex.I * (trigMidpointNode J j : ℂ) *
                ((2 : ℝ) ^ m : ℂ) * (y : ℂ))).re := by
  ext K c m J k
  rfl

@[simp, grind =]
theorem vietaPayoffCoeffPrinted_apply (K c : ℝ) (m J : ℕ) (k : ℤ) :
    vietaPayoffCoeffPrinted K c m J k =
      K * ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
        ∑ j ∈ Finset.range J,
          (Complex.exp (-Complex.I * (trigMidpointNode J j : ℂ) * (k : ℂ)) *
            ∫ y in (0 : ℝ)..c, ((1 - Real.exp y : ℝ) : ℂ) *
              Complex.exp (Complex.I * (trigMidpointNode J j : ℂ) *
                ((2 : ℝ) ^ m : ℂ) * (y : ℂ))).re := by
  rfl

private lemma continuous_trigMidpointSum (J : ℕ) :
    Continuous (fun z : ℝ ↦ trigMidpointSum z J) := by
  have heq : (fun z : ℝ ↦ trigMidpointSum z J) =
      fun z : ℝ ↦ (1 / (J : ℝ)) * ∑ j ∈ Finset.range J, Real.cos (trigMidpointNode J j * z) :=
    funext fun z ↦ trigMidpointSum_def z J
  rw [heq]
  fun_prop

private lemma re_cexp_mul_intervalIntegral_payoff (a b : ℝ) (ω : ℝ) (m : ℕ) (k : ℤ) :
    (Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ)) *
        ∫ y in a..b, ((1 - Real.exp y : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * ((2 : ℝ) ^ m : ℂ) * (y : ℂ))).re =
      ∫ y in a..b, (1 - Real.exp y) * Real.cos (ω * ((2 : ℝ) ^ m * y - k)) := by
  have hcont : Continuous (fun y : ℝ ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ)) *
        (((1 - Real.exp y : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * ((2 : ℝ) ^ m : ℂ) * (y : ℂ)))) := by fun_prop
  rw [← intervalIntegral.integral_const_mul]
  have hre := Complex.reCLM.intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) a b)
  rw [← Complex.reCLM_apply, ← hre]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  dsimp only [Complex.reCLM_apply]
  have hexp :
      Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ)) *
          Complex.exp (Complex.I * (ω : ℂ) * ((2 : ℝ) ^ m : ℂ) * (y : ℂ)) =
        Complex.exp (((ω * ((2 : ℝ) ^ m * y - k)) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hmul :
      Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ)) *
          (((1 - Real.exp y : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * ((2 : ℝ) ^ m : ℂ) * (y : ℂ))) =
        ((1 - Real.exp y : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ)) *
            Complex.exp (Complex.I * (ω : ℂ) * ((2 : ℝ) ^ m : ℂ) * (y : ℂ))) := by ring
  rw [hmul, hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- **Equivalence of the repaired Vieta put payoff formula with substituting the Vieta cosine sum
for $\mathrm{sinc}$ on $[-c, c]$**: for $c \ge 0$, `vietaPayoffCoeff` equals
$\int_{-c}^c v(y, T)\,2^{m/2}\,\mathrm{trigMidpointSum}(2^m y - k, J)\,dy$. -/
theorem vietaPayoffCoeff_eq_integral_trigMidpointSum (K : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (m J : ℕ) (k : ℤ) :
    vietaPayoffCoeff K c m J k =
      ∫ y in (-c)..c, vanillaPutPayoff K y *
        ((2 : ℝ) ^ ((m : ℝ) / 2) * trigMidpointSum ((2 : ℝ) ^ m * y - k) J) := by
  have hcont_rhs : Continuous (fun y : ℝ ↦
      vanillaPutPayoff K y *
        ((2 : ℝ) ^ ((m : ℝ) / 2) * trigMidpointSum ((2 : ℝ) ^ m * y - k) J)) :=
    (continuous_vanillaPutPayoff K).mul
      (continuous_const.mul ((continuous_trigMidpointSum J).comp (by fun_prop)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_rhs.intervalIntegrable (-c) 0) (hcont_rhs.intervalIntegrable 0 c)]
  have hzero : ∫ y in (0 : ℝ)..c, vanillaPutPayoff K y *
      ((2 : ℝ) ^ ((m : ℝ) / 2) * trigMidpointSum ((2 : ℝ) ^ m * y - k) J) = 0 := by
    refine (intervalIntegral.integral_congr fun y hy ↦ ?_).trans intervalIntegral.integral_zero
    rw [uIcc_of_le hc] at hy
    simp only [vanillaPutPayoff_of_nonneg K hy.1, zero_mul]
  rw [hzero, add_zero, vietaPayoffCoeff_apply]
  simp_rw [re_cexp_mul_intervalIntegral_payoff]
  have hint_j : ∀ j ∈ Finset.range J, IntervalIntegrable
      (fun y : ℝ ↦ (1 - Real.exp y) *
        Real.cos (trigMidpointNode J j * ((2 : ℝ) ^ m * y - k))) volume (-c) 0 := fun j _ ↦
    (by fun_prop : Continuous _).intervalIntegrable (-c) 0
  rw [← intervalIntegral.integral_finsetSum hint_j,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le (by linarith : -c ≤ (0 : ℝ))] at hy
  change (K * ((2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ))) *
      (∑ j ∈ Finset.range J, (1 - Real.exp y) *
        Real.cos (trigMidpointNode J j * ((2 : ℝ) ^ m * y - k))) =
    vanillaPutPayoff K y * ((2 : ℝ) ^ ((m : ℝ) / 2) * trigMidpointSum ((2 : ℝ) ^ m * y - k) J)
  rw [vanillaPutPayoff_of_nonpos K hy.2, trigMidpointSum_def, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Counterexample to the printed $[0, c]$ integral in Section 2, line 96
(`README.md#formalization-notes` Item 1)**:
at the valid SWIFT parameters $K = 1$, $m = 0$, $\kappa = 1$ ($c = \kappa / 2^m = 1 > 0$), $J = 1$,
and $k = 0$, the exact put payoff coefficient `swiftPayoffCoeff` and the repaired Vieta formula
`vietaPayoffCoeff` are both strictly positive, whereas the printed $[0, c]$ formula
`vietaPayoffCoeffPrinted` is strictly negative (hence unequal to both). -/
theorem vietaPayoffCoeffPrinted_neg_counterexample :
    0 < swiftPayoffCoeff (vanillaPutPayoff 1) 1 0 0 ∧
      0 < vietaPayoffCoeff 1 1 0 1 0 ∧
      vietaPayoffCoeffPrinted 1 1 0 1 0 < 0 := by
  have hpi4 : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  refine ⟨?_, ?_, ?_⟩
  · rw [swiftPayoffCoeff_vanillaPut_eq_neg_c_to_zero 1 zero_le_one 0 0, one_mul]
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 0)
      (by fun_prop) (fun y hy ↦ ?_) ⟨-1 / 2, by constructor <;> norm_num, ?_⟩
    · rw [shannonScaling_zero, Int.cast_zero, sub_zero]
      have hexp : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy.2
      have hsinc : 0 ≤ normSinc y := by
        rcases eq_or_lt_of_le hy.2 with rfl | hlt
        · simp
        · rw [normSinc_of_ne_zero hlt.ne]
          have harg_neg : Real.pi * y < 0 := mul_neg_of_pos_of_neg Real.pi_pos hlt
          have harg_gt : -Real.pi ≤ Real.pi * y := by nlinarith [Real.pi_pos, hy.1]
          have hsin_nonpos : Real.sin (Real.pi * y) ≤ 0 := by
            have := Real.sin_nonneg_of_mem_Icc (x := -(Real.pi * y))
              ⟨by linarith, by linarith⟩
            rwa [Real.sin_neg, Left.nonneg_neg_iff] at this
          exact div_nonneg_of_nonpos hsin_nonpos harg_neg.le
      exact mul_nonneg (sub_nonneg.mpr hexp) hsinc
    · rw [shannonScaling_zero, Int.cast_zero, sub_zero, normSinc_of_ne_zero (by norm_num)]
      have hexp : Real.exp (-1 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hsin : Real.sin (Real.pi * (-1 / 2 : ℝ)) = -1 := by
        rw [show Real.pi * (-1 / 2 : ℝ) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
      have hdiv : 0 < Real.sin (Real.pi * (-1 / 2 : ℝ)) / (Real.pi * (-1 / 2 : ℝ)) := by
        rw [hsin]
        exact div_pos_of_neg_of_neg (by norm_num) (by linarith [Real.pi_pos])
      exact mul_pos (sub_pos.mpr hexp) hdiv
  · rw [vietaPayoffCoeff_apply]
    simp only [Finset.range_one, Finset.sum_singleton, re_cexp_mul_intervalIntegral_payoff]
    norm_num [trigMidpointNode_def]
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 0)
      (by fun_prop) (fun y hy ↦ ?_) ⟨-1 / 2, by constructor <;> norm_num, ?_⟩
    · have hexp : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy.2
      have hcos : 0 ≤ Real.cos (Real.pi * (1 / 2) * y) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hy.1],
          by nlinarith [Real.pi_pos, hy.2]⟩
      exact mul_nonneg (sub_nonneg.mpr hexp) hcos
    · have hexp : Real.exp (-1 / 2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hcos : 0 < Real.cos (Real.pi * (1 / 2) * (-1 / 2 : ℝ)) := by
        rw [show Real.pi * (1 / 2) * (-1 / 2 : ℝ) = -(Real.pi / 4) by ring, Real.cos_neg]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi4⟩
      exact mul_pos (sub_pos.mpr hexp) hcos
  · rw [vietaPayoffCoeffPrinted_apply]
    simp only [Finset.range_one, Finset.sum_singleton, re_cexp_mul_intervalIntegral_payoff]
    norm_num [trigMidpointNode_def]
    have hneg_pos :
        0 < ∫ y in (0 : ℝ)..1, -(1 - Real.exp y) * Real.cos (Real.pi * (1 / 2) * y) := by
      refine intervalIntegral.integral_pos zero_lt_one (by fun_prop) (fun y hy ↦ ?_)
        ⟨1 / 2, by constructor <;> norm_num, ?_⟩
      · have hexp : 1 ≤ Real.exp y := Real.one_le_exp hy.1.le
        have hcos : 0 ≤ Real.cos (Real.pi * (1 / 2) * y) :=
          Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hy.1.le],
            by nlinarith [Real.pi_pos, hy.2]⟩
        exact mul_nonneg (by linarith) hcos
      · have hexp : 1 < Real.exp (1 / 2 : ℝ) := Real.one_lt_exp_iff.mpr (by norm_num)
        have hcos : 0 < Real.cos (Real.pi * (1 / 2) * (1 / 2 : ℝ)) := by
          rw [show Real.pi * (1 / 2) * (1 / 2 : ℝ) = Real.pi / 4 by ring]
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi4⟩
        exact mul_pos (by linarith) hcos
    have heq : (∫ y in (0 : ℝ)..1, (1 - Real.exp y) * Real.cos (Real.pi * (1 / 2) * y)) =
        -(∫ y in (0 : ℝ)..1, -(1 - Real.exp y) * Real.cos (Real.pi * (1 / 2) * y)) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    linarith

/-! ### 4. Forward-Centered Second Euler–Maclaurin Payoff Formula and Midpoint Bridge -/

/-- The leading Vieta/midpoint term of the forward-centered put payoff coefficient
(first line of `\label{eqn:vmk_maclaurin_second}`, Section 2, line 102):
$\frac{F 2^{m/2}}{J} \sum_{j=0}^{J-1} \int_{-c}^{-x} (e^{-x} - e^y)
\cos(\omega_{j+1}(2^m y - k))\,dy$. -/
def centeredPayoffMidpoint (F x c : ℝ) (m J : ℕ) (k : ℤ) : ℝ :=
  (F * (2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
    ∑ j ∈ Finset.range J,
      ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
        Real.cos (trigMidpointNode J j * ((2 : ℝ) ^ m * y - k))

theorem centeredPayoffMidpoint_def :
    centeredPayoffMidpoint = fun (F x c : ℝ) (m J : ℕ) (k : ℤ) ↦
      (F * (2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
        ∑ j ∈ Finset.range J,
          ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
            Real.cos (trigMidpointNode J j * ((2 : ℝ) ^ m * y - k)) := by
  ext F x c m J k
  rfl

@[simp, grind =]
theorem centeredPayoffMidpoint_apply (F x c : ℝ) (m J : ℕ) (k : ℤ) :
    centeredPayoffMidpoint F x c m J k =
      (F * (2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
        ∑ j ∈ Finset.range J,
          ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
            Real.cos (trigMidpointNode J j * ((2 : ℝ) ^ m * y - k)) := by
  rfl

/-- The forward-centered second Euler–Maclaurin put payoff approximation
(`\label{eqn:vmk_maclaurin_second}`, Section 2, lines 102–103), including the first-derivative
correction term $-\frac{\pi F 2^{m/2}}{24 J^2} \int_{-c}^{-x} (2^m y - k)(e^{-x} - e^y)
\sin(\pi(2^m y - k))\,dy$. -/
def centeredPayoffSecondEM (F x c : ℝ) (m J : ℕ) (k : ℤ) : ℝ :=
  centeredPayoffMidpoint F x c m J k -
    (Real.pi * F * (2 : ℝ) ^ ((m : ℝ) / 2) / (24 * (J : ℝ) ^ 2)) *
      ∫ y in (-c)..(-x), ((2 : ℝ) ^ m * y - k) * (Real.exp (-x) - Real.exp y) *
        Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k))

theorem centeredPayoffSecondEM_def :
    centeredPayoffSecondEM = fun (F x c : ℝ) (m J : ℕ) (k : ℤ) ↦
      centeredPayoffMidpoint F x c m J k -
        (Real.pi * F * (2 : ℝ) ^ ((m : ℝ) / 2) / (24 * (J : ℝ) ^ 2)) *
          ∫ y in (-c)..(-x), ((2 : ℝ) ^ m * y - k) * (Real.exp (-x) - Real.exp y) *
            Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k)) := by
  ext F x c m J k
  rfl

@[simp, grind =]
theorem centeredPayoffSecondEM_apply (F x c : ℝ) (m J : ℕ) (k : ℤ) :
    centeredPayoffSecondEM F x c m J k =
      centeredPayoffMidpoint F x c m J k -
        (Real.pi * F * (2 : ℝ) ^ ((m : ℝ) / 2) / (24 * (J : ℝ) ^ 2)) *
          ∫ y in (-c)..(-x), ((2 : ℝ) ^ m * y - k) * (Real.exp (-x) - Real.exp y) *
            Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k)) := by
  rfl

/-- The second Euler–Maclaurin approximation of $\mathrm{sinc}$ (Section 2, line 109):
$\mathrm{sinc}_{\mathrm{EM2}}(u, J) = \frac{1}{J}\sum_{j=1}^J \cos(\omega_j u)
- \frac{\pi u}{24 J^2}\sin(\pi u)$. -/
def sincSecondEMApprox (u : ℝ) (J : ℕ) : ℝ :=
  trigMidpointSum u J - (Real.pi * u / (24 * (J : ℝ) ^ 2)) * Real.sin (Real.pi * u)

theorem sincSecondEMApprox_def :
    sincSecondEMApprox = fun (u : ℝ) (J : ℕ) ↦
      trigMidpointSum u J - (Real.pi * u / (24 * (J : ℝ) ^ 2)) * Real.sin (Real.pi * u) := by
  ext u J
  rfl

@[simp, grind =]
theorem sincSecondEMApprox_apply (u : ℝ) (J : ℕ) :
    sincSecondEMApprox u J =
      trigMidpointSum u J - (Real.pi * u / (24 * (J : ℝ) ^ 2)) * Real.sin (Real.pi * u) := by
  rfl

/-- Fourth-order accuracy bound for `sincSecondEMApprox` (Section 2, line 109): for $J \ge 1$,
$|\mathrm{sinc}(u) - \mathrm{sincSecondEMApprox}(u, J)| = O(|u|^3 / J^4 + |u|^4 / J^4)$. -/
theorem sinc_second_eulerMaclaurin_approx (u : ℝ) {J : ℕ} (hJ : 0 < J) :
    |normSinc u - sincSecondEMApprox u J| ≤
      (7 / 5760 : ℝ) * Real.pi ^ 3 * |u| ^ 3 / (J : ℝ) ^ 4 +
        (9 / 8 : ℝ) * (Real.pi ^ 2 / 3) * (|u| / (2 * J)) ^ 4 := by
  rw [sincSecondEMApprox_apply]
  exact abs_normSinc_sub_trigMidpointSum_second_order_le u hJ

/-- Exact integral representation of `centeredPayoffSecondEM`: it equals the exact integral of
`sincSecondEMApprox (2^m y - k) J` against $F 2^{m/2} (e^{-x} - e^y)$ over $[-c, -x]$. -/
theorem centeredPayoffSecondEM_eq_integral (F x c : ℝ) (m J : ℕ) (k : ℤ) :
    centeredPayoffSecondEM F x c m J k =
      F * (2 : ℝ) ^ ((m : ℝ) / 2) *
        ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
          sincSecondEMApprox ((2 : ℝ) ^ m * y - k) J := by
  have hint_mid : ∀ j ∈ Finset.range J, IntervalIntegrable
      (fun y : ℝ ↦ (Real.exp (-x) - Real.exp y) *
        Real.cos (trigMidpointNode J j * ((2 : ℝ) ^ m * y - k))) volume (-c) (-x) := fun j _ ↦
    (by fun_prop : Continuous _).intervalIntegrable (-c) (-x)
  have hint1 : IntervalIntegrable
      (fun y : ℝ ↦ (Real.exp (-x) - Real.exp y) *
        trigMidpointSum ((2 : ℝ) ^ m * y - k) J) volume (-c) (-x) :=
    ((by fun_prop : Continuous _).mul
      ((continuous_trigMidpointSum J).comp (by fun_prop))).intervalIntegrable (-c) (-x)
  have hint2 : IntervalIntegrable
      (fun y : ℝ ↦ (Real.exp (-x) - Real.exp y) *
        ((Real.pi * ((2 : ℝ) ^ m * y - k) / (24 * (J : ℝ) ^ 2)) *
          Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k)))) volume (-c) (-x) :=
    (by fun_prop : Continuous _).intervalIntegrable (-c) (-x)
  have hmid_eq : centeredPayoffMidpoint F x c m J k =
      F * (2 : ℝ) ^ ((m : ℝ) / 2) *
        ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
          trigMidpointSum ((2 : ℝ) ^ m * y - k) J := by
    rw [centeredPayoffMidpoint_apply, ← intervalIntegral.integral_finsetSum hint_mid]
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp
    · have hfactor : (F * (2 : ℝ) ^ ((m : ℝ) / 2) / (J : ℝ)) *
          (∫ y in (-c)..(-x), ∑ j ∈ Finset.range J, (Real.exp (-x) - Real.exp y) *
            Real.cos (trigMidpointNode J j * ((2 : ℝ) ^ m * y - k))) =
          F * (2 : ℝ) ^ ((m : ℝ) / 2) *
            ((1 / (J : ℝ)) * ∫ y in (-c)..(-x), ∑ j ∈ Finset.range J,
              (Real.exp (-x) - Real.exp y) *
                Real.cos (trigMidpointNode J j * ((2 : ℝ) ^ m * y - k))) := by ring
      rw [hfactor]
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [trigMidpointSum_def, ← Finset.mul_sum]
      ring
  have hcorr_eq :
      (Real.pi * F * (2 : ℝ) ^ ((m : ℝ) / 2) / (24 * (J : ℝ) ^ 2)) *
          (∫ y in (-c)..(-x), ((2 : ℝ) ^ m * y - k) * (Real.exp (-x) - Real.exp y) *
            Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k))) =
        F * (2 : ℝ) ^ ((m : ℝ) / 2) *
          ∫ y in (-c)..(-x), (Real.exp (-x) - Real.exp y) *
            ((Real.pi * ((2 : ℝ) ^ m * y - k) / (24 * (J : ℝ) ^ 2)) *
              Real.sin (Real.pi * ((2 : ℝ) ^ m * y - k))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring
  rw [centeredPayoffSecondEM_apply, hmid_eq, hcorr_eq, ← mul_sub,
    ← intervalIntegral.integral_sub hint1 hint2]
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [sincSecondEMApprox_apply, mul_sub]

/-- Cosine integral representation of $\mathrm{sinc}$ (`\label{eqn:sinc_integral_repr}`, Section 2,
line 112): $\mathrm{sinc}(u) = \frac{1}{\pi}\int_0^\pi \cos(t u)\,dt$. -/
theorem sinc_eq_integral_cos_zero_pi (u : ℝ) :
    normSinc u = (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, Real.cos (t * u) :=
  normSinc_eq_integral_cos u

/-- Equivalence of the Vieta cosine approximation of $\mathrm{sinc}$ with the composite midpoint
rule applied to $\frac{1}{\pi}\int_0^\pi \cos(t u)\,dt$ (Section 2, line 113):
$\frac{1}{J}\sum_{j=1}^J \cos\bigl(\frac{\pi}{J}(j - 1/2) u\bigr) =
\frac{1}{\pi}\,M_J(t \mapsto \cos(t u); 0, \pi)$. -/
theorem vietaSincApprox_eq_compositeMidpoint (u : ℝ) (J : ℕ) :
    (1 / (J : ℝ)) *
        (∑ j ∈ Finset.Icc 1 J, Real.cos (((Real.pi / J) * ((j : ℝ) - 1 / 2)) * u)) =
      (1 / Real.pi) * compositeMidpointSum (fun t ↦ Real.cos (t * u)) 0 Real.pi J := by
  rw [← trigMidpointSum_eq_sum_Icc, trigMidpointSum_eq_compositeMidpointSum]

end Papers.arxiv_2401_01758

end
