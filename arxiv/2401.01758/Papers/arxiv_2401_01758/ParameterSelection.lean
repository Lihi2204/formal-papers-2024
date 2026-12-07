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

public import Papers.arxiv_2401_01758.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Section 3 Parameter Selection and Belov Cardinal Sine Error Bounds

Formalizes Section 3 ("Choice of SWIFT parameters") and the Section 5 corner-case grid-scaling
analysis of Fabien Le Floc'h, *Notes on the SWIFT method based on Shannon Wavelets for Option
Pricing -- Revisited*, `arXiv:2401.01758v3`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2401.01758».mareeScaleEps`,
  `Papers.«arxiv-2401.01758».mareeScaleEps_one`,
  `Papers.«arxiv-2401.01758».mareeScaleEps_le_of_exp_decay`,
  `Papers.«arxiv-2401.01758».tendsto_mareeScaleEps_atTop`:
  the Maree et al. wavelet scale error criterion (`\label{eqn:epsilon_m_maree}`), its $\nu = 1$
  Heston specialization, its exponential-decay upper bound for $|\hat{f}(\omega)| \le C e^{-d T
  |\omega|^\nu}$, and convergence $\epsilon_m \to 0$ as $m \to \infty$.
- `Papers.«arxiv-2401.01758».cumulantTruncRange`,
  `Papers.«arxiv-2401.01758».swiftDensityEps`,
  `Papers.«arxiv-2401.01758».two_rpow_neg_half_mul_swiftDensityCoeff`,
  `Papers.«arxiv-2401.01758».leitaoScaleEps`,
  `Papers.«arxiv-2401.01758».leitaoScaleEps_eq_mul_mareeScaleEps`:
  the cumulant-based truncation half-width $c = |c_1| + L\sqrt{|c_2| + \sqrt{|c_4|}}$, the total
  density normalization error $\epsilon_f$ (`\label{eqn:swift_density_eps}`), the unscaled
  integral identity $2^{-m/2} c_{m,k}(f) = \int_{\mathbb{R}} f(y)\,\mathrm{sinc}(2^m y - k)\,dy$,
  and the maturity-independent scale criterion of Leitao et al.
- `Papers.«arxiv-2401.01758».swiftFftGridHalfSize`,
  `Papers.«arxiv-2401.01758».le_swiftFftGridHalfSize`,
  `Papers.«arxiv-2401.01758».swiftFftGridHalfSize_le_pi_grid`,
  `Papers.«arxiv-2401.01758».corner_case_fft_grid_lower_bound`,
  `Papers.«arxiv-2401.01758».injOn_intCast_zmod_two_mul_of_le`:
  dyadic FFT half-grid sizing $J = 2^{\lceil \log_2 \kappa \rceil} \ge \kappa$, comparison with
  $2^{\lceil \log_2(\pi\kappa) \rceil}$, Section 5 corner-case lower bounds for large $c$, and
  injective embedding of $\{1 - \kappa, \dots, \kappa\}$ into `ZMod (2 * J)`.
- `Papers.«arxiv-2401.01758».abs_sinc_sub_vieta_le_belov_series`,
  `Papers.«arxiv-2401.01758».abs_sinc_sub_vieta_le_closed_form`,
  `Papers.«arxiv-2401.01758».sinc_upperbound_unbarred_neg_counterexample`,
  `Papers.«arxiv-2401.01758».pi_mul_sqrt_eight_hundredths_le_89_hundredths`,
  `Papers.«arxiv-2401.01758».ceil_abs_sufficient_for_belov`,
  `Papers.«arxiv-2401.01758».swift_argument_bound_of_two_mul_kappa`,
  `Papers.«arxiv-2401.01758».abs_sinc_sub_trap_le_closed_form`:
  the complete Section 3 proof of the Belov Euler–Maclaurin $\mathrm{sinc}$ quadrature error
  bound (`\label{eqn:sinc_upperbound}`), the numerical bound $\pi\sqrt{0.08} \le 0.89$,
  sufficiency of $J = \lceil |x| \rceil$ ($x \ne 0$) and $J \ge 2\kappa$, the trapezoidal
  counterpart with $a_1 = 2 b_1 = 1/12$, and the negative-$x$ counterexample
  (`README.md#formalization-notes` Item 2).

## Source correspondence

- `swift_notes_revisited.tex` (`arXiv:2401.01758v3`, Section 3,
  lines 116–186, and Section 5, lines 296–328):
  - `\label{eqn:epsilon_m_maree}` and lines 118–121: `mareeScaleEps`, `mareeScaleEps_one`,
    `mareeScaleEps_le_of_exp_decay`, `tendsto_mareeScaleEps_atTop`.
  - `\label{eqn:swift_density_eps}` and lines 124–126, 158: `cumulantTruncRange`,
    `swiftDensityEps`, `two_rpow_neg_half_mul_swiftDensityCoeff`, `leitaoScaleEps`,
    `leitaoScaleEps_eq_mul_mareeScaleEps`.
  - Lines 128, 166, 300–326: `swiftFftGridHalfSize`, `le_swiftFftGridHalfSize`,
    `swiftFftGridHalfSize_le_pi_grid`, `corner_case_fft_grid_lower_bound`,
    `injOn_intCast_zmod_two_mul_of_le`.
  - `\label{eqn:sinc_upperbound}` and lines 167–183: `abs_sinc_sub_vieta_le_belov_series`,
    `abs_sinc_sub_vieta_le_closed_form`, `sinc_upperbound_unbarred_neg_counterexample`,
    `pi_mul_sqrt_eight_hundredths_le_89_hundredths`, `ceil_abs_sufficient_for_belov`,
    `ceil_abs_pos_sufficient_for_belov`, `swift_argument_bound_of_two_mul_kappa`,
    `abs_sinc_sub_trap_le_closed_form`.

## Formalization Notes

- Section 3, lines 174, 178, and 180 (`arXiv:2401.01758v3`): the upper bound on
  $|\mathrm{sinc}(x) - \frac{1}{J}\sum_{j=1}^J \cos(\omega_j x)|$ omits absolute value bars around
  $x$ in the odd powers $x^{2k-1}$ and in the numerator of
  $\frac{b_1 \pi x}{J^2}\frac{1}{1 - 0.08\pi^2 x^2 / J^2}$. For $x < 0$ with
  $J > \pi\sqrt{0.08}\,|x|$ (e.g. $x = -1/2$, $J = 1$), the un-barred expression is strictly
  negative (`sinc_upperbound_unbarred_neg_counterexample`), whereas replacing the leading factor
  by $|x|$ yields the valid bound for all $x \in \mathbb{R}$; see `README.md#formalization-notes`
  Item 2.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_01758

open scoped BigOperators Nat Topology
open Asymptotics Filter MeasureTheory Quadrature Set

/-! ### 1. Maree et al. Wavelet Scale Criterion and Asymptotic Decay -/

/-- The Maree et al. wavelet scale error criterion (`\label{eqn:epsilon_m_maree}`, Section 3,
line 119):
$\epsilon_m = \frac{(2^m \pi)^{1 - \nu}}{2 \pi \nu T}
\bigl(|\hat{f}(-2^m \pi)| + |\hat{f}(2^m \pi)|\bigr)$. -/
def mareeScaleEps (fHat : ℝ → ℂ) (ν T : ℝ) (m : ℕ) : ℝ :=
  (((2 : ℝ) ^ m * Real.pi) ^ (1 - ν) / (2 * Real.pi * ν * T)) *
    (‖fHat (-((2 : ℝ) ^ m * Real.pi))‖ + ‖fHat ((2 : ℝ) ^ m * Real.pi)‖)

theorem mareeScaleEps_def :
    mareeScaleEps = fun (fHat : ℝ → ℂ) (ν T : ℝ) (m : ℕ) ↦
      (((2 : ℝ) ^ m * Real.pi) ^ (1 - ν) / (2 * Real.pi * ν * T)) *
        (‖fHat (-((2 : ℝ) ^ m * Real.pi))‖ + ‖fHat ((2 : ℝ) ^ m * Real.pi)‖) := by
  ext fHat ν T m
  rfl

@[simp, grind =]
theorem mareeScaleEps_apply (fHat : ℝ → ℂ) (ν T : ℝ) (m : ℕ) :
    mareeScaleEps fHat ν T m =
      (((2 : ℝ) ^ m * Real.pi) ^ (1 - ν) / (2 * Real.pi * ν * T)) *
        (‖fHat (-((2 : ℝ) ^ m * Real.pi))‖ + ‖fHat ((2 : ℝ) ^ m * Real.pi)‖) := by
  rfl

/-- Nonnegativity of `mareeScaleEps` when $\nu > 0$ and $T > 0$. -/
theorem mareeScaleEps_nonneg (fHat : ℝ → ℂ) {ν T : ℝ} (hν : 0 < ν) (hT : 0 < T) (m : ℕ) :
    0 ≤ mareeScaleEps fHat ν T m := by
  rw [mareeScaleEps_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

/-- Heston specialization $\nu = 1$ of `mareeScaleEps` (Section 3, line 121):
$\epsilon_m = \frac{1}{2 \pi T}\bigl(|\hat{f}(-2^m \pi)| + |\hat{f}(2^m \pi)|\bigr)$. -/
theorem mareeScaleEps_one (fHat : ℝ → ℂ) (T : ℝ) (m : ℕ) :
    mareeScaleEps fHat 1 T m =
      (‖fHat (-((2 : ℝ) ^ m * Real.pi))‖ + ‖fHat ((2 : ℝ) ^ m * Real.pi)‖) /
        (2 * Real.pi * T) := by
  rw [mareeScaleEps_apply, sub_self, Real.rpow_zero]
  ring

/-- Upper bound on `mareeScaleEps` under stretched-exponential characteristic function decay
$|\hat{f}(\omega)| \le C e^{-d T |\omega|^\nu}$ (Section 3, line 121):
$\epsilon_m \le \frac{C (2^m \pi)^{1 - \nu}}{\pi \nu T} \exp(-d T (2^m \pi)^\nu)$. -/
theorem mareeScaleEps_le_of_exp_decay {fHat : ℝ → ℂ} {ν T C d : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (hC : 0 ≤ C)
    (hdecay : ∀ ω : ℝ, ‖fHat ω‖ ≤ C * Real.exp (-d * T * |ω| ^ ν)) (m : ℕ) :
    mareeScaleEps fHat ν T m ≤
      (C * ((2 : ℝ) ^ m * Real.pi) ^ (1 - ν) / (Real.pi * ν * T)) *
        Real.exp (-d * T * ((2 : ℝ) ^ m * Real.pi) ^ ν) := by
  rw [mareeScaleEps_apply]
  set W : ℝ := (2 : ℝ) ^ m * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hW : 0 < W := by dsimp [W]; positivity
  have h_neg : ‖fHat (-W)‖ ≤ C * Real.exp (-d * T * W ^ ν) := by
    simpa [abs_neg, abs_of_pos hW] using hdecay (-W)
  have h_pos : ‖fHat W‖ ≤ C * Real.exp (-d * T * W ^ ν) := by
    simpa [abs_of_pos hW] using hdecay W
  have h_sum : ‖fHat (-W)‖ + ‖fHat W‖ ≤ 2 * (C * Real.exp (-d * T * W ^ ν)) := by linarith
  have h_rhs_nn : 0 ≤ C * Real.exp (-d * T * W ^ ν) := mul_nonneg hC (Real.exp_nonneg _)
  have h_pref_nn : 0 ≤ W ^ (1 - ν) / (2 * Real.pi * ν * T) := by positivity
  calc
    (W ^ (1 - ν) / (2 * Real.pi * ν * T)) * (‖fHat (-W)‖ + ‖fHat W‖)
      ≤ (W ^ (1 - ν) / (2 * Real.pi * ν * T)) * (2 * (C * Real.exp (-d * T * W ^ ν))) :=
        mul_le_mul_of_nonneg_left h_sum h_pref_nn
    _ = (C * W ^ (1 - ν) / (Real.pi * ν * T)) * Real.exp (-d * T * W ^ ν) := by
        linarith [show (W ^ (1 - ν) / (2 * Real.pi * ν * T)) *
            (2 * (C * Real.exp (-d * T * W ^ ν))) =
          (C * W ^ (1 - ν) / (Real.pi * ν * T)) * Real.exp (-d * T * W ^ ν) by ring, h_rhs_nn]

/-- Convergence of the Maree et al. scale criterion $\epsilon_m \to 0$ as $m \to \infty$ for any
characteristic function satisfying $|\hat{f}(\omega)| \le C e^{-d T |\omega|^\nu}$ with
$\nu, T, d > 0$ and $C \ge 0$, guaranteeing termination of the iterative scale-selection loop. -/
theorem tendsto_mareeScaleEps_atTop {fHat : ℝ → ℂ} {ν T C d : ℝ}
    (hν : 0 < ν) (hT : 0 < T) (hC : 0 ≤ C) (hd : 0 < d)
    (hdecay : ∀ ω : ℝ, ‖fHat ω‖ ≤ C * Real.exp (-d * T * |ω| ^ ν)) :
    Tendsto (mareeScaleEps fHat ν T) atTop (𝓝 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let W : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ m * Real.pi
  let u : ℕ → ℝ := fun m ↦ (W m) ^ ν
  have hW_pos : ∀ m : ℕ, 0 < W m := fun m ↦ by dsimp [W]; positivity
  have hW_tendsto : Tendsto W atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hpi
  have hu_tendsto : Tendsto u atTop atTop :=
    (tendsto_rpow_atTop hν).comp hW_tendsto
  have h_rpow_lim :
      Tendsto (fun m : ℕ ↦ (u m) ^ ((1 - ν) / ν) * Real.exp (-(d * T) * u m)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1 - ν) / ν) (d * T) (mul_pos hd hT)).comp
      hu_tendsto
  have h_upper_lim :
      Tendsto (fun m : ℕ ↦
        (C * (W m) ^ (1 - ν) / (Real.pi * ν * T)) * Real.exp (-d * T * (W m) ^ ν)) atTop (𝓝 0) := by
    have heq : (fun m : ℕ ↦
          (C * (W m) ^ (1 - ν) / (Real.pi * ν * T)) * Real.exp (-d * T * (W m) ^ ν)) =
        fun m : ℕ ↦
          (C / (Real.pi * ν * T)) * ((u m) ^ ((1 - ν) / ν) * Real.exp (-(d * T) * u m)) := by
      ext m
      have hrpow : ((W m) ^ ν) ^ ((1 - ν) / ν) = (W m) ^ (1 - ν) := by
        rw [← Real.rpow_mul (hW_pos m).le, mul_div_cancel₀ _ hν.ne']
      have hexp : -(d * T) * (W m) ^ ν = -d * T * (W m) ^ ν := by ring
      dsimp only [u]
      rw [hrpow, hexp]
      ring
    rw [heq]
    simpa using h_rpow_lim.const_mul (C / (Real.pi * ν * T))
  exact squeeze_zero (fun m ↦ mareeScaleEps_nonneg fHat hν hT m)
    (fun m ↦ mareeScaleEps_le_of_exp_decay hν hT hC hdecay m) h_upper_lim

/-! ### 2. Cumulant Truncation Range, Density Sum Criterion, and Leitao et al. Variant -/

/-- Cumulant-based initial truncation half-width
$c = |c_1| + L \sqrt{|c_2| + \sqrt{|c_4|}}$ (Section 3, line 124). -/
def cumulantTruncRange (c₁ c₂ c₄ L : ℝ) : ℝ :=
  |c₁| + L * Real.sqrt (|c₂| + Real.sqrt |c₄|)

theorem cumulantTruncRange_def :
    cumulantTruncRange = fun (c₁ c₂ c₄ L : ℝ) ↦
      |c₁| + L * Real.sqrt (|c₂| + Real.sqrt |c₄|) := by
  ext c₁ c₂ c₄ L
  rfl

@[simp, grind =]
theorem cumulantTruncRange_apply (c₁ c₂ c₄ L : ℝ) :
    cumulantTruncRange c₁ c₂ c₄ L = |c₁| + L * Real.sqrt (|c₂| + Real.sqrt |c₄|) := by
  rfl

/-- Nonnegativity of `cumulantTruncRange` for $L \ge 0$. -/
theorem cumulantTruncRange_nonneg {c₁ c₂ c₄ L : ℝ} (hL : 0 ≤ L) :
    0 ≤ cumulantTruncRange c₁ c₂ c₄ L := by
  rw [cumulantTruncRange_apply]
  positivity

/-- The SWIFT total density normalization criterion (`\label{eqn:swift_density_eps}`, Section 3,
line 126): $\epsilon_f = \left|1 - 2^{-m/2} \sum_{k = 1 - \kappa}^{\kappa} c_{m,k}\right|$. -/
def swiftDensityEps (m κ : ℕ) (cCoeff : ℤ → ℝ) : ℝ :=
  |1 - (2 : ℝ) ^ (-(m : ℝ) / 2) * ∑ k ∈ Finset.Icc (1 - (κ : ℤ)) (κ : ℤ), cCoeff k|

theorem swiftDensityEps_def :
    swiftDensityEps = fun (m κ : ℕ) (cCoeff : ℤ → ℝ) ↦
      |1 - (2 : ℝ) ^ (-(m : ℝ) / 2) * ∑ k ∈ Finset.Icc (1 - (κ : ℤ)) (κ : ℤ), cCoeff k| := by
  ext m κ cCoeff
  rfl

@[simp, grind =]
theorem swiftDensityEps_apply (m κ : ℕ) (cCoeff : ℤ → ℝ) :
    swiftDensityEps m κ cCoeff =
      |1 - (2 : ℝ) ^ (-(m : ℝ) / 2) * ∑ k ∈ Finset.Icc (1 - (κ : ℤ)) (κ : ℤ), cCoeff k| := by
  rfl

/-- Unscaled density projection identity explaining the $2^{-m/2}$ factor in
`\label{eqn:swift_density_eps}`:
$2^{-m/2} c_{m,k}(f) = \int_{\mathbb{R}} f(y)\,\mathrm{sinc}(2^m y - k)\,dy$. -/
theorem two_rpow_neg_half_mul_swiftDensityCoeff (f : ℝ → ℝ) (m : ℕ) (k : ℤ) :
    (2 : ℝ) ^ (-(m : ℝ) / 2) * swiftDensityCoeff f m k =
      ∫ y : ℝ, f y * normSinc ((2 : ℝ) ^ m * y - k) := by
  rw [swiftDensityCoeff_apply, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [shannonScaling_def]
  have hpow : (2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add two_pos, neg_div, neg_add_cancel, Real.rpow_zero]
  calc
    (2 : ℝ) ^ (-(m : ℝ) / 2) * (f y * ((2 : ℝ) ^ ((m : ℝ) / 2) * normSinc ((2 : ℝ) ^ m * y - k)))
      = ((2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2)) *
          (f y * normSinc ((2 : ℝ) ^ m * y - k)) := by ring
    _ = f y * normSinc ((2 : ℝ) ^ m * y - k) := by rw [hpow, one_mul]

/-- The Leitao et al. maturity-independent scale error criterion (Section 3, line 158):
$\epsilon_m^{\mathrm{Leitao}} =
\frac{1}{2\pi}\bigl(|\hat{f}(-2^m \pi)| + |\hat{f}(2^m \pi)|\bigr)$. -/
def leitaoScaleEps (fHat : ℝ → ℂ) (m : ℕ) : ℝ :=
  (1 / (2 * Real.pi)) *
    (‖fHat (-((2 : ℝ) ^ m * Real.pi))‖ + ‖fHat ((2 : ℝ) ^ m * Real.pi)‖)

theorem leitaoScaleEps_def :
    leitaoScaleEps = fun (fHat : ℝ → ℂ) (m : ℕ) ↦
      (1 / (2 * Real.pi)) *
        (‖fHat (-((2 : ℝ) ^ m * Real.pi))‖ +
          ‖fHat ((2 : ℝ) ^ m * Real.pi)‖) := by
  ext fHat m
  rfl

@[simp, grind =]
theorem leitaoScaleEps_apply (fHat : ℝ → ℂ) (m : ℕ) :
    leitaoScaleEps fHat m =
      (1 / (2 * Real.pi)) *
        (‖fHat (-((2 : ℝ) ^ m * Real.pi))‖ + ‖fHat ((2 : ℝ) ^ m * Real.pi)‖) := by
  rfl

/-- Exact scaling relation between the Leitao et al. scale criterion and the $\nu = 1$ Maree et
al. criterion (Section 3, line 158):
$\epsilon_m^{\mathrm{Leitao}} = T\,\epsilon_m^{\mathrm{Maree}}(\nu = 1)$ for $T \ne 0$. -/
theorem leitaoScaleEps_eq_mul_mareeScaleEps {T : ℝ} (hT : T ≠ 0) (fHat : ℝ → ℂ) (m : ℕ) :
    leitaoScaleEps fHat m = T * mareeScaleEps fHat 1 T m := by
  rw [leitaoScaleEps_apply, mareeScaleEps_one]
  field_simp [hT, Real.pi_ne_zero]

/-! ### 3. Dyadic FFT Grid Sizing and `ZMod (2 * J)` Index Injectivity -/

/-- Dyadic FFT half-grid size $J = 2^{\lceil \log_2 \kappa \rceil}$ proposed in Section 3
(line 166) as a sharper replacement for $2^{\lceil \log_2(\pi \kappa) \rceil}$. -/
def swiftFftGridHalfSize (κ : ℕ) : ℕ :=
  2 ^ Nat.clog 2 κ

theorem swiftFftGridHalfSize_def :
    swiftFftGridHalfSize = fun κ : ℕ ↦ 2 ^ Nat.clog 2 κ := by
  ext κ
  rfl

@[simp, grind =]
theorem swiftFftGridHalfSize_apply (κ : ℕ) :
    swiftFftGridHalfSize κ = 2 ^ Nat.clog 2 κ := by
  rfl

/-- Every $\kappa \in \mathbb{N}$ satisfies $\kappa \le J = 2^{\lceil \log_2 \kappa \rceil}$. -/
theorem le_swiftFftGridHalfSize (κ : ℕ) : κ ≤ swiftFftGridHalfSize κ :=
  Nat.le_pow_clog one_lt_two κ

/-- Positivity $J = 2^{\lceil \log_2 \kappa \rceil} > 0$ for all $\kappa \in \mathbb{N}$. -/
theorem swiftFftGridHalfSize_pos (κ : ℕ) : 0 < swiftFftGridHalfSize κ :=
  pow_pos (by decide) _

/-- Comparison with the Ortiz-Gracia–Oosterlee grid sizing (Section 3, lines 128 and 166):
$2^{\lceil \log_2 \kappa \rceil} \le 2^{\lceil \log_2(\pi \kappa) \rceil}$. -/
theorem swiftFftGridHalfSize_le_pi_grid (κ : ℕ) :
    swiftFftGridHalfSize κ ≤ 2 ^ Nat.clog 2 (Nat.ceil (Real.pi * (κ : ℝ))) := by
  rw [swiftFftGridHalfSize_apply]
  refine Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right 2 ?_)
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hκ_nn : (0 : ℝ) ≤ (κ : ℝ) := Nat.cast_nonneg κ
  have h_le : (κ : ℝ) ≤ Real.pi * (κ : ℝ) := by
    calc
      (κ : ℝ) = 1 * (κ : ℝ) := (one_mul _).symm
      _ ≤ Real.pi * (κ : ℝ) := mul_le_mul_of_nonneg_right hpi hκ_nn
  exact Nat.cast_le.mp (h_le.trans (Nat.le_ceil _))

/-- Section 5 corner-case grid lower bound (lines 300–326): setting $\kappa = \lceil 2^m c \rceil$
and $J = 2^{\lceil \log_2 \kappa \rceil}$ forces $J \ge 2^m c$, so large truncation half-widths
$c$ (such as $c = 1094.6$ in extreme Heston regimes) force huge FFT grid sizes $J$. -/
theorem corner_case_fft_grid_lower_bound {c : ℝ} (hc : 0 ≤ c) (m : ℕ) :
    (2 : ℝ) ^ m * c ≤ (swiftFftGridHalfSize (Nat.ceil ((2 : ℝ) ^ m * c)) : ℝ) := by
  have h_nonneg : 0 ≤ (2 : ℝ) ^ m * c := mul_nonneg (by positivity) hc
  have h_ceil : (2 : ℝ) ^ m * c ≤ (Nat.ceil ((2 : ℝ) ^ m * c) : ℝ) := by
    calc
      (2 : ℝ) ^ m * c ≤ (Int.ceil ((2 : ℝ) ^ m * c) : ℝ) := Int.le_ceil _
      _ = ((Int.ceil ((2 : ℝ) ^ m * c)).toNat : ℝ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.ceil_nonneg h_nonneg)]
      _ = (Nat.ceil ((2 : ℝ) ^ m * c) : ℝ) := rfl
  have h_grid : (Nat.ceil ((2 : ℝ) ^ m * c) : ℝ) ≤
      (swiftFftGridHalfSize (Nat.ceil ((2 : ℝ) ^ m * c)) : ℝ) :=
    Nat.cast_le.mpr (le_swiftFftGridHalfSize _)
  exact h_ceil.trans h_grid

/-- **Injectivity of SWIFT wavelet indices modulo $N = 2 J$** (Section 3, line 166): whenever
$1 \le \kappa \le J$, the $2\kappa$ indices $\{1 - \kappa, \dots, \kappa\}$ map injectively into
`ZMod (2 * J)` under the canonical coercion `ℤ → ZMod (2 * J)`. -/
theorem injOn_intCast_zmod_two_mul_of_le {κ J : ℕ} (hκ : 1 ≤ κ) (hJ : κ ≤ J) :
    Set.InjOn (fun k : ℤ ↦ (k : ZMod (2 * J))) (Finset.Icc (1 - (κ : ℤ)) (κ : ℤ)) := by
  intro k₁ hk₁ k₂ hk₂ h_eq
  rw [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂
  have hdvd : ((2 * J : ℕ) : ℤ) ∣ (k₁ - k₂) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact h_eq
  obtain ⟨q, hq⟩ := hdvd
  have hJ_ge : (1 : ℤ) ≤ (J : ℤ) := by exact_mod_cast (hκ.trans hJ)
  have hκ_le : (κ : ℤ) ≤ (J : ℤ) := by exact_mod_cast hJ
  have h_lower : -(2 * (J : ℤ)) < k₁ - k₂ := by linarith
  have h_upper : k₁ - k₂ < 2 * (J : ℤ) := by linarith
  push_cast at hq
  have hq_zero : q = 0 := by nlinarith
  subst hq_zero
  linarith

/-- Specialization of `injOn_intCast_zmod_two_mul_of_le` to $J = 2^{\lceil \log_2 \kappa \rceil}$
(`swiftFftGridHalfSize κ`). -/
theorem injOn_intCast_zmod_two_mul_swiftFftGridHalfSize {κ : ℕ} (hκ : 1 ≤ κ) :
    Set.InjOn (fun k : ℤ ↦ (k : ZMod (2 * swiftFftGridHalfSize κ)))
      (Finset.Icc (1 - (κ : ℤ)) (κ : ℤ)) :=
  injOn_intCast_zmod_two_mul_of_le hκ (le_swiftFftGridHalfSize κ)

/-! ### 4. Section 3 Proof of Belov Cardinal Sine Quadrature Error Bounds -/

/-- **Belov closed-form error bound for the Vieta midpoint approximation of $\mathrm{sinc}$**
(`\label{eqn:sinc_upperbound}`, Section 3, line 180, repaired with $|x|$ for negative arguments;
see `README.md#formalization-notes` Item 2): for all $x \in \mathbb{R}$ and $J \ge 1$ with
$J > \pi\sqrt{0.08}\,|x|$,
$\left|\mathrm{sinc}(x) - \frac{1}{J}\sum_{j=1}^J \cos(\omega_j x)\right| \le
\frac{\frac{1}{24} \pi |x|}{J^2} \cdot \frac{1}{1 - \frac{0.08 \pi^2 |x|^2}{J^2}}$. -/
theorem abs_sinc_sub_vieta_le_closed_form {x : ℝ} {J : ℕ}
    (hJ : 0 < J) (h_cond : Real.pi * Real.sqrt (8 / 100) * |x| < J) :
    |normSinc x - trigMidpointSum x J| ≤
      ((1 / 24 : ℝ) * Real.pi * |x| / (J : ℝ) ^ 2) *
        (1 / (1 - (8 / 100 : ℝ) * Real.pi ^ 2 * |x| ^ 2 / (J : ℝ) ^ 2)) := by
  have h := abs_normSinc_sub_trigMidpointSum_le hJ h_cond
  rwa [belovMidpointCoeff_one] at h

/-- **Belov geometric series upper bound for the Vieta midpoint approximation of $\mathrm{sinc}$**
(`\label{eqn:sinc_upperbound}`, Section 3, line 178, repaired with $|x|$):
$\left|\mathrm{sinc}(x) - \frac{1}{J}\sum_{j=1}^J \cos(\omega_j x)\right| \le
\sum_{k=0}^\infty \frac{\frac{1}{24} \pi |x|}{J^2}
\left(\left(\frac{\pi |x|}{J}\right)^2 0.08\right)^k$. -/
theorem abs_sinc_sub_vieta_le_belov_series {x : ℝ} {J : ℕ}
    (hJ : 0 < J) (h_cond : Real.pi * Real.sqrt (8 / 100) * |x| < J) :
    |normSinc x - trigMidpointSum x J| ≤
      ∑' k : ℕ, ((1 / 24 : ℝ) * Real.pi * |x| / (J : ℝ) ^ 2) *
        (((Real.pi * |x| / (J : ℝ)) ^ 2 * (8 / 100 : ℝ)) ^ k) := by
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  let r : ℝ := (Real.pi * |x| / (J : ℝ)) ^ 2 * (8 / 100 : ℝ)
  have hr_nn : 0 ≤ r := by positivity
  have hr_lt : r < 1 := by
    have h0 : 0 ≤ Real.pi * Real.sqrt (8 / 100) * |x| := by positivity
    have hsq : (Real.pi * Real.sqrt (8 / 100) * |x|) ^ 2 < (J : ℝ) ^ 2 := by nlinarith
    have hsq_eq : (Real.pi * Real.sqrt (8 / 100) * |x|) ^ 2 =
        (8 / 100 : ℝ) * Real.pi ^ 2 * |x| ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    have hr_eq : r = (8 / 100 : ℝ) * Real.pi ^ 2 * |x| ^ 2 / (J : ℝ) ^ 2 := by
      dsimp [r]
      ring
    rw [hr_eq, div_lt_one (by positivity)]
    linarith
  have hsum : HasSum (fun k : ℕ ↦ ((1 / 24 : ℝ) * Real.pi * |x| / (J : ℝ) ^ 2) * r ^ k)
      (((1 / 24 : ℝ) * Real.pi * |x| / (J : ℝ) ^ 2) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr_nn hr_lt).mul_left _
  have h_tsum :
      (∑' k : ℕ, ((1 / 24 : ℝ) * Real.pi * |x| / (J : ℝ) ^ 2) *
        (((Real.pi * |x| / (J : ℝ)) ^ 2 * (8 / 100 : ℝ)) ^ k)) =
      ((1 / 24 : ℝ) * Real.pi * |x| / (J : ℝ) ^ 2) *
        (1 / (1 - (8 / 100 : ℝ) * Real.pi ^ 2 * |x| ^ 2 / (J : ℝ) ^ 2)) := by
    change (∑' k : ℕ, ((1 / 24 : ℝ) * Real.pi * |x| / (J : ℝ) ^ 2) * r ^ k) = _
    rw [hsum.tsum_eq, ← one_div]
    congr 2
    dsimp [r]
    ring
  rw [h_tsum]
  exact abs_sinc_sub_vieta_le_closed_form hJ h_cond

/-- **Counterexample to the un-barred odd-power upper bound in Section 3, line 180
(`README.md#formalization-notes` Item 2)**: at $x = -1/2$ and $J = 1$, the convergence condition
$\pi \sqrt{0.08}\,|-1/2| < 1$ holds, yet the printed formula
$\frac{b_1 \pi x}{J^2}\frac{1}{1 - 0.08 \pi^2 x^2 / J^2}$ (without $|x|$ in the numerator) is
strictly negative and strictly smaller than
$|\mathrm{sinc}(-1/2) - \mathrm{trigMidpointSum}(-1/2, 1)|$. -/
theorem sinc_upperbound_unbarred_neg_counterexample :
    Real.pi * Real.sqrt (8 / 100) * |(-1 / 2 : ℝ)| < (1 : ℕ) ∧
      ((1 / 24 : ℝ) * Real.pi * (-1 / 2 : ℝ) / ((1 : ℕ) : ℝ) ^ 2) *
        (1 / (1 - (8 / 100 : ℝ) * Real.pi ^ 2 * (-1 / 2 : ℝ) ^ 2 /
          ((1 : ℕ) : ℝ) ^ 2)) < 0 ∧
      ((1 / 24 : ℝ) * Real.pi * (-1 / 2 : ℝ) / ((1 : ℕ) : ℝ) ^ 2) *
        (1 / (1 - (8 / 100 : ℝ) * Real.pi ^ 2 * (-1 / 2 : ℝ) ^ 2 / ((1 : ℕ) : ℝ) ^ 2)) <
        |normSinc (-1 / 2) - trigMidpointSum (-1 / 2) 1| := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h_bound := pi_mul_sqrt_eight_hundredths_lt
  have h_cond : Real.pi * Real.sqrt (8 / 100) * |(-1 / 2 : ℝ)| < (1 : ℕ) := by
    have habs : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [habs, Nat.cast_one]
    linarith
  have h_denom_pos :
      0 < 1 - (8 / 100 : ℝ) * Real.pi ^ 2 * (-1 / 2 : ℝ) ^ 2 / ((1 : ℕ) : ℝ) ^ 2 := by
    have h0 : 0 ≤ Real.pi * Real.sqrt (8 / 100) * |(-1 / 2 : ℝ)| := by positivity
    have hsq : (Real.pi * Real.sqrt (8 / 100) * |(-1 / 2 : ℝ)|) ^ 2 < ((1 : ℕ) : ℝ) ^ 2 := by
      nlinarith
    have hsq_eq : (Real.pi * Real.sqrt (8 / 100) * |(-1 / 2 : ℝ)|) ^ 2 =
        (8 / 100 : ℝ) * Real.pi ^ 2 * (-1 / 2 : ℝ) ^ 2 / ((1 : ℕ) : ℝ) ^ 2 := by
      rw [Nat.cast_one, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
      ring
    rw [Nat.cast_one] at hsq ⊢
    linarith
  have h_num_neg : (1 / 24 : ℝ) * Real.pi * (-1 / 2 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 < 0 := by
    rw [Nat.cast_one]
    linarith
  have h_neg :
      ((1 / 24 : ℝ) * Real.pi * (-1 / 2 : ℝ) / ((1 : ℕ) : ℝ) ^ 2) *
        (1 / (1 - (8 / 100 : ℝ) * Real.pi ^ 2 * (-1 / 2 : ℝ) ^ 2 / ((1 : ℕ) : ℝ) ^ 2)) < 0 :=
    mul_neg_of_neg_of_pos h_num_neg (one_div_pos.mpr h_denom_pos)
  exact ⟨h_cond, h_neg, h_neg.trans_le (abs_nonneg _)⟩

/-- Numerical inequality $\pi\sqrt{0.08} \le 0.89$ (Section 3, line 180). -/
theorem pi_mul_sqrt_eight_hundredths_le_89_hundredths :
    Real.pi * Real.sqrt (8 / 100) ≤ 89 / 100 :=
  pi_mul_sqrt_eight_hundredths_lt.le

/-- Sufficiency of $J \ge \max(\lceil |x| \rceil, 1)$ for the Belov convergence condition
$J > \pi\sqrt{0.08}\,|x|$ for all $x \in \mathbb{R}$ (Section 3, line 180). -/
theorem ceil_abs_sufficient_for_belov {x : ℝ} {J : ℕ} (hJ : max (Nat.ceil |x|) 1 ≤ J) :
    Real.pi * Real.sqrt (8 / 100) * |x| < J := by
  have hJpos : 0 < J := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hJ)
  have hx_le_ceil : |x| ≤ (Nat.ceil |x| : ℝ) := Nat.le_ceil |x|
  have hceil_le_J : (Nat.ceil |x| : ℝ) ≤ (J : ℝ) :=
    Nat.cast_le.mpr ((le_max_left _ _).trans hJ)
  exact pi_mul_sqrt_eight_hundredths_mul_abs_lt hJpos (hx_le_ceil.trans hceil_le_J)

/-- Sufficiency of $J \ge \lceil |x| \rceil$ when $x \ne 0$ (Section 3, line 180: "$J = \lceil |x|
\rceil$ is sufficient"). -/
theorem ceil_abs_pos_sufficient_for_belov {x : ℝ} (hx : x ≠ 0) {J : ℕ} (hJ : Nat.ceil |x| ≤ J) :
    Real.pi * Real.sqrt (8 / 100) * |x| < J := by
  have hceil_pos : 1 ≤ Nat.ceil |x| := Nat.ceil_pos.mpr (abs_pos.mpr hx)
  exact ceil_abs_sufficient_for_belov (max_le hJ (hceil_pos.trans hJ))

/-- **Uniform argument bound for doubled grid sizing** (Section 3, line 183): when $\kappa \ge 1$,
$J \ge 2\kappa$, $y \in [-\kappa / 2^m, \kappa / 2^m]$, and $k \in \{1 - \kappa, \dots, \kappa\}$,
the wavelet argument $2^m y - k$ satisfies $|2^m y - k| \le J$, ensuring $J > \pi\sqrt{0.08}\,
|2^m y - k|$ uniformly across the entire integration interval and index set. -/
theorem swift_argument_bound_of_two_mul_kappa {κ m J : ℕ} {y : ℝ} {k : ℤ}
    (hκ : 1 ≤ κ) (hJ : 2 * κ ≤ J)
    (hy : y ∈ Set.Icc (-((κ : ℝ) / (2 : ℝ) ^ m)) ((κ : ℝ) / (2 : ℝ) ^ m))
    (hk : k ∈ Finset.Icc (1 - (κ : ℤ)) (κ : ℤ)) :
    |(2 : ℝ) ^ m * y - k| ≤ J := by
  rw [Set.mem_Icc] at hy
  rw [Finset.mem_Icc] at hk
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hy_lo : -((κ : ℝ)) ≤ (2 : ℝ) ^ m * y := by
    have hmul := mul_le_mul_of_nonneg_left hy.1 h2m_pos.le
    have hcancel : (2 : ℝ) ^ m * (-((κ : ℝ) / (2 : ℝ) ^ m)) = -((κ : ℝ)) := by
      field_simp [h2m_pos.ne']
    linarith
  have hy_hi : (2 : ℝ) ^ m * y ≤ (κ : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hy.2 h2m_pos.le
    have hcancel : (2 : ℝ) ^ m * ((κ : ℝ) / (2 : ℝ) ^ m) = (κ : ℝ) := by
      field_simp [h2m_pos.ne']
    linarith
  have hk_lo : -((κ : ℝ)) ≤ (k : ℝ) := by
    have hk_int : -((κ : ℤ)) ≤ k := by omega
    exact_mod_cast hk_int
  have hk_hi : (k : ℝ) ≤ (κ : ℝ) := by
    exact_mod_cast hk.2
  have hJ_ge : 2 * (κ : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hκ_pos : (1 : ℝ) ≤ (κ : ℝ) := by exact_mod_cast hκ
  rw [abs_le]
  constructor <;> linarith

/-- Doubling exponent bound $2\kappa \le 2^{\lceil \log_2 \kappa \rceil + 1}$ (Section 3,
line 183). -/
theorem two_mul_le_two_pow_clog_add_one (κ : ℕ) :
    2 * κ ≤ 2 ^ (Nat.clog 2 κ + 1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog one_lt_two κ)

/-- **Belov closed-form error bound for the trapezoidal approximation of $\mathrm{sinc}$**
(Section 3, line 182: replacing $b_1 = 1/24$ by $a_1 = 2 b_1 = 1/12$): for all $x \in \mathbb{R}$
and $J \ge 1$ with $J > \pi\sqrt{0.08}\,|x|$,
$\left|\mathrm{sinc}(x) - \mathrm{trigTrapezoidalSum}(x, J)\right| \le
\frac{\frac{1}{12} \pi |x|}{J^2} \cdot \frac{1}{1 - \frac{0.08 \pi^2 |x|^2}{J^2}}$. -/
theorem abs_sinc_sub_trap_le_closed_form {x : ℝ} {J : ℕ}
    (hJ : 0 < J) (h_cond : Real.pi * Real.sqrt (8 / 100) * |x| < J) :
    |normSinc x - trigTrapezoidalSum x J| ≤
      ((1 / 12 : ℝ) * Real.pi * |x| / (J : ℝ) ^ 2) *
        (1 / (1 - (8 / 100 : ℝ) * Real.pi ^ 2 * |x| ^ 2 / (J : ℝ) ^ 2)) := by
  have h := abs_normSinc_sub_trigTrapezoidalSum_le hJ h_cond
  rwa [belovTrapCoeff_one] at h

end Papers.arxiv_2401_01758

end
