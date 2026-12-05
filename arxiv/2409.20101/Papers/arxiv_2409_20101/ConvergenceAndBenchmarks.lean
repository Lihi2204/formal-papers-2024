module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Raghurama Rao, K. S. Shrinath, Ankit
   Ruhi, Veeredhi Vasudeva Rao, "A Flexible Velocity Boltzmann Scheme for Convection-Diffusion
   Equations", arXiv:2409.20101, https://arxiv.org/abs/2409.20101. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_20101.KineticFluxSplittingAndStability
public import Papers.arxiv_2409_20101.ShallowWaterAndTwoDim
public import PaperLib.Analysis.PDE.ConservationLaw
public import PaperLib.Analysis.PDE.ShallowWater
public import PaperLib.Analysis.PDE.ViscousBurgers
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Piecewise
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Experimental Order of Convergence and Analytical 1-D Benchmark Solutions

Formalizes Sections 8 and 9 (1-D Riemann shock/rarefaction templates and Test Cases 1--6, 8--9)
of `arXiv:2409.20101v1` (`TV-KFDS_V1.1.tex`, lines 1625--2065) under standard Lean axioms on
canonical `TauCeti.PDE`, `NumericalAnalysis.FiniteVolume`, `Real`, and `Fin K → ℝ` carriers:

1. **Section 8 (Experimental order of convergence & breaking time)**: `discreteL1Error`,
   `discreteL2Error`, `experimentalOrderOfConvergence`, nonnegativity, zero-error exactness,
   order-$p$ homogeneous scaling, discrete Cauchy--Schwarz bound
   $\|\mathcal{E}_K\|_{L^1} \le \sqrt{K\,\Delta x}\,\|\mathcal{E}_K\|_{L^2}$, and the Burgers
   characteristic map $X(x_0, t) = x_0 + t\sin(2\pi x_0)$ with derivative $1 + 2\pi t\cos(2\pi
   x_0)$,
   global strict monotonicity and endpoint invariance on $[0, 1]$ for $0 \le t < 1/(2\pi)$ (in
   particular at $t = 0.4/\pi$), and shock formation at $(x_0, t) = (1/2, 1/(2\pi))$.
2. **Section 9 Riemann templates & Test Cases 1--5**: `riemannBurgersShock` (initial datum,
   Rankine--Hugoniot/Lax admissibility, and off-shock rectangular `IsQuasilinearTransportSolution`),
   `riemannBurgersRarefaction` (initial datum matching Eq. (1708) including $x = 0$, interior fan
   and outer-sector PDE verification, and wave-edge continuity), TC1 linear convection `tc1IC` /
   `tc1Exact` (initial datum, rectangular `IsClassicalConservationSolution`, and the printed
   missing-$+t$ relation `tc1PrintedBranches`), TC2 steady Peclet boundary layer `tc2Exact`, and
   TC3--TC5 pre-interaction exact solutions (`tc3Exact`, `tc4Exact`, `tc5IC`, `tc5Exact`) with
   initial data, wave classification, and sectorwise inviscid Burgers PDE verification (alongside
   the TC4 printed interval typo $\frac{1}{3} \le x \le \frac{1}{3}$).
3. **Section 9 Viscous Burgers & Variable-Bed Shallow Water (Test Cases 6, 8--9)**: TC6(a)
   overlapping piecewise/tanh display `tc6aPrintedBranches` and `tc6aProfile`, exact
   `IsClassicalViscousBurgersOn` verification for TC6(b) `tc6bExact`, exact steady-solution
   residual, odd sign profile, and far-field limits for TC8 `tc8Exact` ($u_L + u_R = 0$ vs nonzero
   drift), and TC9 variable-bed dam-break profile `tc9Bed`/`tc9Depth` with global bed continuity,
   piecewise hydrostatic lake-at-rest preservation `tc9_piecewise_hydrostatic_lake_at_rest`, and
   the $[-1, 1]$ vs $[0, 1]$ initial-depth domain specification note `tc9_domain_mismatch_note`.

## Main declarations

* `Papers.arxiv_2409_20101.discreteL1Error`, `discreteL2Error`,
  `experimentalOrderOfConvergence`, `discreteL1Error_le_sqrt_mul_discreteL2Error`,
  `burgersCharDeriv_pos_of_lt_breakingTime`, `strictMono_burgersSinChar`, `burgersSinChar_zero`,
  `burgersSinChar_one`
* `Papers.arxiv_2409_20101.riemannBurgersShock`, `riemannBurgersShock_pde_off_shock`,
  `riemannBurgersRarefaction`, `tc1IC`, `tc1Exact`, `tc1Exact_isClassicalConservationSolution`,
  `tc1PrintedBranches`, `tc2Exact`, `tc3Exact`, `tc4IC`, `tc4Exact`, `tc5IC`, `tc5Exact`
* `Papers.arxiv_2409_20101.tc6aProfile`, `tc6aPrintedBranches`, `tc6bExact`, `tc8Exact`,
  `tc8Exact_one_neg_one_properties`, `tc9Bed`, `tc9Depth`,
  `tc9_piecewise_hydrostatic_lake_at_rest`, `tc9_domain_mismatch_note`

## Source correspondence

* `TV-KFDS_V1.1.tex` (`arXiv:2409.20101v1`):
  * Section 8 (lines 1625--1646, `\label{L1Form}`, `\label{L2Form}`, `\label{EOC}`):
    `discreteL1Error`, `discreteL2Error`, `experimentalOrderOfConvergence`,
    `burgersCharDeriv_pos_of_lt_breakingTime`, `strictMono_burgersSinChar`.
  * Section 9 Riemann & Test Cases 1--5 (lines 1703--1892): `riemannBurgersShock`,
    `riemannBurgersRarefaction`, `tc1IC`, `tc1Exact`, `tc2Exact`, `tc3Exact`, `tc4IC`, `tc4Exact`,
    `tc5IC`, `tc5Exact`.
  * Section 9 Test Cases 6, 8--9 (lines 1893--1947, 1977--2065): `tc6aProfile`,
    `tc6aPrintedBranches`, `tc6bExact`, `tc8Exact`, `tc9Bed`, `tc9Depth`,
    `tc9_piecewise_hydrostatic_lake_at_rest`.

## Source discrepancies

* Section 9 Test Case 1 (lines 1745--1747, `arXiv:2409.20101v1`): the displayed exact solution
  prints LHS $u(x, 0)$ and lower bound $-\frac{1}{3} \le x \le \frac{1}{3} + t$ omitting $+ t$
  on the left endpoint (`tc1PrintedBranches`, `tc1PrintedExact_contradicts_convected`), repaired
  by `tc1Exact`.
* Section 9 Test Case 4 (line 1837, `arXiv:2409.20101v1`): prints $\frac{1}{3} \le x \le
  \frac{1}{3}$ instead of $-\frac{1}{3} \le x \le \frac{1}{3}$ (`tc4PrintedIC_zero_at_zero`),
  repaired by `tc4IC` and `tc4Exact`.
* Section 9 Test Case 6(a) (lines 1896--1898, `arXiv:2409.20101v1`): the piecewise cutoff prints
  $-1$ for $x/(4\nu) < -20$ and $1$ for $x/(4\nu) > 0$, overlapping $-20 \le x/(4\nu) \le 20$ on
  $(0, 20]$ and mismatching the asymptotic limits $1$ as $x \to -\infty$ and $0$ as $x \to \infty$
  of line 1898 (`tc6aPrintedBranches`, `tc6a_printed_mismatch`).
* Section 9 Test Case 9 (lines 2026 and 2035, `arXiv:2409.20101v1`): the computational domain is
  $[-1, 1]$ and Eq. (2030) defines $b(x)$ everywhere (`tc9Bed (-1/2) = 0`), whereas Eq. (2035)
  specifies $h(x, 0)$ only on $[0, 1]$; `tc9Depth` extends the left lake-at-rest branch
  $1 - b(x)$ to $x \le 1/2$ (`tc9_domain_mismatch_note`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_20101

open Filter Set Matrix NumericalAnalysis.FiniteVolume TauCeti.PDE PDE.ShallowWater
open scoped Real Topology

/-! ### 1. Section 8: Discrete L1/L2 Error Norms, EOC, and Burgers Breaking Time -/

/-- Discrete $L^1$ error norm $\Delta x \sum_{j=0}^{K-1} |u^{\mathrm{num}}_j - u^{\mathrm{ex}}_j|$
(`TV-KFDS_V1.1.tex`, Eq. (1632), `\label{L1Form}`). -/
def discreteL1Error {K : ℕ} (dx : ℝ) (uNum uExact : Fin K → ℝ) : ℝ :=
  dx * ∑ j : Fin K, |uNum j - uExact j|

/-- Discrete $L^2$ error norm
$\sqrt{\Delta x \sum_{j=0}^{K-1} (u^{\mathrm{num}}_j - u^{\mathrm{ex}}_j)^2}$
(`TV-KFDS_V1.1.tex`, Eq. (1636), `\label{L2Form}`). -/
def discreteL2Error {K : ℕ} (dx : ℝ) (uNum uExact : Fin K → ℝ) : ℝ :=
  Real.sqrt (dx * ∑ j : Fin K, (uNum j - uExact j) ^ 2)

/-- Experimental Order of Convergence $\log_2(\|\mathcal{E}_{K/2}\| / \|\mathcal{E}_K\|)$
(`TV-KFDS_V1.1.tex`, Eq. (1642), `\label{EOC}`). -/
def experimentalOrderOfConvergence (eCoarse eFine : ℝ) : ℝ :=
  Real.logb 2 (eCoarse / eFine)

/-- Definitional unfolding of `discreteL1Error`. -/
theorem discreteL1Error_def {K : ℕ} (dx : ℝ) (uNum uExact : Fin K → ℝ) :
    discreteL1Error dx uNum uExact = dx * ∑ j : Fin K, |uNum j - uExact j| := by
  rw [discreteL1Error]

/-- Definitional unfolding of `discreteL2Error`. -/
theorem discreteL2Error_def {K : ℕ} (dx : ℝ) (uNum uExact : Fin K → ℝ) :
    discreteL2Error dx uNum uExact = Real.sqrt (dx * ∑ j : Fin K, (uNum j - uExact j) ^ 2) := by
  rw [discreteL2Error]

/-- Definitional unfolding of `experimentalOrderOfConvergence`. -/
theorem experimentalOrderOfConvergence_def (eCoarse eFine : ℝ) :
    experimentalOrderOfConvergence eCoarse eFine = Real.logb 2 (eCoarse / eFine) := by
  rw [experimentalOrderOfConvergence]

/-- Zero discrete $L^1$ error when the numerical and exact solutions coincide. -/
@[simp, grind =] theorem discreteL1Error_self {K : ℕ} (dx : ℝ) (u : Fin K → ℝ) :
    discreteL1Error dx u u = 0 := by simp [discreteL1Error_def]

/-- Zero discrete $L^2$ error when the numerical and exact solutions coincide. -/
@[simp, grind =] theorem discreteL2Error_self {K : ℕ} (dx : ℝ) (u : Fin K → ℝ) :
    discreteL2Error dx u u = 0 := by simp [discreteL2Error_def]

/-- Nonnegativity of `discreteL1Error` for $\Delta x \ge 0$. -/
theorem discreteL1Error_nonneg {K : ℕ} {dx : ℝ} (hdx : 0 ≤ dx) (uNum uExact : Fin K → ℝ) :
    0 ≤ discreteL1Error dx uNum uExact := by
  rw [discreteL1Error_def]
  exact mul_nonneg hdx (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Nonnegativity of `discreteL2Error` for all $\Delta x$. -/
theorem discreteL2Error_nonneg {K : ℕ} (dx : ℝ) (uNum uExact : Fin K → ℝ) :
    0 ≤ discreteL2Error dx uNum uExact := by
  rw [discreteL2Error_def]; exact Real.sqrt_nonneg _

/-- Exactness of `discreteL1Error`: for $\Delta x > 0$, the error vanishes iff $u^{\mathrm{num}} =
u^{\mathrm{ex}}$. -/
theorem discreteL1Error_eq_zero_iff {K : ℕ} {dx : ℝ} (hdx : 0 < dx) (uNum uExact : Fin K → ℝ) :
    discreteL1Error dx uNum uExact = 0 ↔ uNum = uExact := by
  rw [discreteL1Error_def, mul_eq_zero, or_iff_right hdx.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [sub_eq_zero, funext_iff]

/-- Exactness of `discreteL2Error`: for $\Delta x > 0$, the error vanishes iff $u^{\mathrm{num}} =
u^{\mathrm{ex}}$. -/
theorem discreteL2Error_eq_zero_iff {K : ℕ} {dx : ℝ} (hdx : 0 < dx) (uNum uExact : Fin K → ℝ) :
    discreteL2Error dx uNum uExact = 0 ↔ uNum = uExact := by
  rw [discreteL2Error_def,
    Real.sqrt_eq_zero (mul_nonneg hdx.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
    mul_eq_zero, or_iff_right hdx.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [sub_eq_zero, funext_iff]

/-- Order-$p$ convergence rate identity: when $e_{\mathrm{fine}} = (1/2)^p e_{\mathrm{coarse}}$
with $e_{\mathrm{coarse}} > 0$, `experimentalOrderOfConvergence eCoarse eFine = p`. -/
theorem experimentalOrderOfConvergence_pow_decay {eCoarse p : ℝ} (he : 0 < eCoarse) :
    experimentalOrderOfConvergence eCoarse ((1 / 2 : ℝ) ^ p * eCoarse) = p := by
  rw [experimentalOrderOfConvergence_def]
  have hdiv : eCoarse / ((1 / 2 : ℝ) ^ p * eCoarse) = (2 : ℝ) ^ p := by
    rw [one_div, Real.inv_rpow (by norm_num), div_eq_mul_inv, mul_inv,
      inv_inv, mul_comm ((2 : ℝ) ^ p), ← mul_assoc, mul_inv_cancel₀ he.ne', one_mul]
  rw [hdiv, Real.logb_rpow (by norm_num) (by norm_num)]

/-- Monotonicity of `experimentalOrderOfConvergence`: for $e_{\mathrm{coarse}},
e_{\mathrm{fine}} > 0$, `p ≤ experimentalOrderOfConvergence eCoarse eFine` if and only if
$2^p e_{\mathrm{fine}} \le e_{\mathrm{coarse}}$. -/
theorem le_experimentalOrderOfConvergence_iff {eCoarse eFine p : ℝ} (heC : 0 < eCoarse)
    (heF : 0 < eFine) :
    p ≤ experimentalOrderOfConvergence eCoarse eFine ↔ (2 : ℝ) ^ p * eFine ≤ eCoarse := by
  rw [experimentalOrderOfConvergence_def,
    ← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := p),
    Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (Real.rpow_pos_of_pos two_pos p)
      (div_pos heC heF), le_div_iff₀ heF,
    Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (x := p)]

/-- Discrete Cauchy--Schwarz inequality comparing `discreteL1Error` and `discreteL2Error` on a
$K$-cell grid of width $\Delta x \ge 0$:
$\|\mathcal{E}_K\|_{L^1} \le \sqrt{K\,\Delta x}\,\|\mathcal{E}_K\|_{L^2}$. -/
theorem discreteL1Error_le_sqrt_mul_discreteL2Error {K : ℕ} {dx : ℝ} (hdx : 0 ≤ dx)
    (uNum uExact : Fin K → ℝ) :
    discreteL1Error dx uNum uExact ≤
      Real.sqrt ((K : ℝ) * dx) * discreteL2Error dx uNum uExact := by
  rw [discreteL1Error_def, discreteL2Error_def]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin K))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |uNum j - uExact j|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hsum_nn : 0 ≤ ∑ j : Fin K, (uNum j - uExact j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc dx * ∑ j : Fin K, |uNum j - uExact j|
      ≤ dx * (Real.sqrt K * Real.sqrt (∑ j : Fin K, (uNum j - uExact j) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hdx
    _ = (Real.sqrt K * Real.sqrt dx) *
          (Real.sqrt dx * Real.sqrt (∑ j : Fin K, (uNum j - uExact j) ^ 2)) := by
        rw [mul_assoc, ← mul_assoc (Real.sqrt dx), Real.mul_self_sqrt hdx]; ring
    _ = Real.sqrt ((K : ℝ) * dx) * Real.sqrt (dx * ∑ j : Fin K, (uNum j - uExact j) ^ 2) := by
        rw [← Real.sqrt_mul (Nat.cast_nonneg K), ← Real.sqrt_mul hdx]

/-- Characteristic Jacobian $J(x_0, t) = 1 + 2\pi t\cos(2\pi x_0)$ for the Section 8 periodic
Burgers problem $u(x, 0) = \sin(2\pi x)$ (`TV-KFDS_V1.1.tex`, lines 1626--1628). -/
def burgersSinCharDeriv (x₀ t : ℝ) : ℝ := 1 + 2 * Real.pi * t * Real.cos (2 * Real.pi * x₀)

/-- Definitional unfolding of `burgersSinCharDeriv`. -/
theorem burgersSinCharDeriv_def (x₀ t : ℝ) :
    burgersSinCharDeriv x₀ t = 1 + 2 * Real.pi * t * Real.cos (2 * Real.pi * x₀) := by
  rw [burgersSinCharDeriv]

/-- Along the characteristic $X(x_0, t) = x_0 + t\sin(2\pi x_0)$, $\partial_{x_0} X =
\mathrm{burgersSinCharDeriv}\;x_0\;t$. -/
theorem hasDerivAt_burgersSinChar (x₀ t : ℝ) :
    HasDerivAt (fun x ↦ x + t * Real.sin (2 * Real.pi * x)) (burgersSinCharDeriv x₀ t) x₀ := by
  have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x))
      (2 * Real.pi * Real.cos (2 * Real.pi * x₀)) x₀ :=
    ((Real.hasDerivAt_sin (2 * Real.pi * x₀)).comp x₀
      ((hasDerivAt_id x₀).const_mul (2 * Real.pi))).congr_deriv (by ring)
  exact ((hasDerivAt_id x₀).add (hsin.const_mul t)).congr_deriv
    (by rw [burgersSinCharDeriv_def]; ring)

/-- Smooth regularity prior to shock formation: for $0 \le t < 1/(2\pi)$, the characteristic map
is strictly increasing everywhere on $\mathbb{R}$, with `0 < burgersSinCharDeriv x₀ t` (in
particular at Section 8's test time $t = 0.4/\pi$). -/
theorem burgersCharDeriv_pos_of_lt_breakingTime {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1 / (2 * Real.pi)) (x₀ : ℝ) : 0 < burgersSinCharDeriv x₀ t := by
  rw [burgersSinCharDeriv_def]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hmul : 2 * Real.pi * t < 1 := (lt_div_iff₀' h2pi).mp ht1
  have h2pit0 : 0 ≤ 2 * Real.pi * t := mul_nonneg h2pi.le ht0
  have hcos : -1 ≤ Real.cos (2 * Real.pi * x₀) := Real.neg_one_le_cos _
  nlinarith

/-- At the Section 8 breaking time $t_b = 1/(2\pi)$, characteristics first focus at $x_0 = 1/2$,
where `burgersSinCharDeriv (1/2) (1/(2*π)) = 0` and $x_0 + t_b \sin(2\pi x_0) = 1/2$. -/
theorem burgersSin_breaking_time_half :
    (0.4 : ℝ) / Real.pi < 1 / (2 * Real.pi) ∧
      burgersSinCharDeriv (1 / 2) (1 / (2 * Real.pi)) = 0 ∧
      (1 / 2 : ℝ) + (1 / (2 * Real.pi)) * Real.sin (2 * Real.pi * (1 / 2)) = 1 / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨by rw [div_lt_div_iff₀ hpi (by positivity)]; linarith, ?_, ?_⟩
  · rw [burgersSinCharDeriv_def, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    field_simp [hpi.ne']; ring
  · rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.sin_pi]; ring

/-- Global strict monotonicity of the Section 8 periodic Burgers characteristic map
$x_0 \mapsto x_0 + t\sin(2\pi x_0)$ on $\mathbb{R}$ prior to shock formation ($0 \le t <
1/(2\pi)$). -/
theorem strictMono_burgersSinChar {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1 / (2 * Real.pi)) :
    StrictMono (fun x₀ : ℝ ↦ x₀ + t * Real.sin (2 * Real.pi * x₀)) := by
  refine strictMono_of_deriv_pos fun x₀ ↦ ?_
  rw [(hasDerivAt_burgersSinChar x₀ t).deriv]
  exact burgersCharDeriv_pos_of_lt_breakingTime ht0 ht1 x₀

/-- Left endpoint invariance $X(0, t) = 0$ of the Section 8 Burgers characteristic map. -/
theorem burgersSinChar_zero (t : ℝ) :
    (0 : ℝ) + t * Real.sin (2 * Real.pi * 0) = 0 := by
  simp

/-- Right endpoint invariance $X(1, t) = 1$ of the Section 8 Burgers characteristic map. -/
theorem burgersSinChar_one (t : ℝ) :
    (1 : ℝ) + t * Real.sin (2 * Real.pi * 1) = 1 := by
  simp

/-! ### 2. Section 9: Riemann Templates and Test Cases 1--5 -/

/-- Inviscid Burgers Riemann shock wave for $u_L > u_R$ (`TV-KFDS_V1.1.tex`, lines 1713--1719). -/
def riemannBurgersShock (uL uR x t : ℝ) : ℝ :=
  if x < ((uL + uR) / 2) * t then uL else uR

/-- Definitional unfolding of `riemannBurgersShock`. -/
theorem riemannBurgersShock_def (uL uR x t : ℝ) :
    riemannBurgersShock uL uR x t = if x < ((uL + uR) / 2) * t then uL else uR := by
  rw [riemannBurgersShock]

/-- Initial condition at $t = 0$ for `riemannBurgersShock` (`TV-KFDS_V1.1.tex`, Eq. (1708)). -/
theorem riemannBurgersShock_zero_time (uL uR x : ℝ) :
    riemannBurgersShock uL uR x 0 = if x < 0 then uL else uR := by
  simp [riemannBurgersShock_def]

/-- When $u_L > u_R$, `riemannBurgersShock` propagates at the exact Rankine--Hugoniot shock
speed of `burgersFlux` and satisfies strict Lax shock admissibility
`IsStrictLaxShock burgersFlux uL uR`. -/
theorem riemannBurgersShock_properties {uL uR : ℝ} (h : uR < uL) :
    IsStrictLaxShock burgersFlux uL uR ∧
      rankineHugoniotSpeed burgersFlux uL uR = (uL + uR) / 2 :=
  ⟨isStrictLaxShock_burgersFlux_iff.mpr h, rankineHugoniotSpeed_burgersFlux h.ne'⟩

/-- Rectangular `IsQuasilinearTransportSolution` for `riemannBurgersShock` on any open space-time
rectangle `(t₁, t₂) × (x₁, x₂)` lying strictly on one side of the shock trajectory
$x = \frac{u_L + u_R}{2} t$. -/
theorem riemannBurgersShock_pde_off_shock {uL uR t₁ t₂ x₁ x₂ : ℝ}
    (hoff : (∀ s ∈ Ioo t₁ t₂, ∀ y ∈ Ioo x₁ x₂, y < ((uL + uR) / 2) * s) ∨
      (∀ s ∈ Ioo t₁ t₂, ∀ y ∈ Ioo x₁ x₂, ((uL + uR) / 2) * s < y)) :
    IsQuasilinearTransportSolution burgersFlux (Ioo t₁ t₂) (Ioo x₁ x₂)
      (fun q ↦ riemannBurgersShock uL uR q.2 q.1) := by
  rw [isQuasilinearTransportSolution_iff]
  intro s hs x hx
  rcases hoff with hL | hR
  · have ht_ev : ∀ᶠ s' in 𝓝 s, riemannBurgersShock uL uR x s' = uL :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) fun s' hs' ↦ by
        rw [riemannBurgersShock_def]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd (hL s' hs' x hx) hnot
    have hx_ev : ∀ᶠ y' in 𝓝 x, riemannBurgersShock uL uR y' s = uL :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y' hy' ↦ by
        rw [riemannBurgersShock_def]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd (hL s hs y' hy') hnot
    have hdt := (hasDerivAt_const s uL).congr_of_eventuallyEq ht_ev
    have hdx := (hasDerivAt_const x uL).congr_of_eventuallyEq hx_ev
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, differentiable_burgersFlux _, ?_⟩
    rw [hdt.deriv, hdx.deriv]; ring
  · have ht_ev : ∀ᶠ s' in 𝓝 s, riemannBurgersShock uL uR x s' = uR :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hs) fun s' hs' ↦ by
        rw [riemannBurgersShock_def]
        exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (hR s' hs' x hx).le)
    have hx_ev : ∀ᶠ y' in 𝓝 x, riemannBurgersShock uL uR y' s = uR :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hx) fun y' hy' ↦ by
        rw [riemannBurgersShock_def]
        exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr (hR s hs y' hy').le)
    have hdt := (hasDerivAt_const s uR).congr_of_eventuallyEq ht_ev
    have hdx := (hasDerivAt_const x uR).congr_of_eventuallyEq hx_ev
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, differentiable_burgersFlux _, ?_⟩
    rw [hdt.deriv, hdx.deriv]; ring

/-- Inviscid Burgers centered rarefaction fan for $u_L < u_R$ (`TV-KFDS_V1.1.tex`, Eqs. (1708)
and (1724)--(1728), using $a(u) = u$ and $a^{-1}(x/t) = x/t$). -/
def riemannBurgersRarefaction (uL uR x t : ℝ) : ℝ :=
  if t = 0 then (if x < 0 then uL else uR)
  else if x < uL * t then uL else if x ≤ uR * t then x / t else uR

/-- Definitional unfolding of `riemannBurgersRarefaction`. -/
theorem riemannBurgersRarefaction_def (uL uR x t : ℝ) :
    riemannBurgersRarefaction uL uR x t =
      if t = 0 then (if x < 0 then uL else uR)
      else if x < uL * t then uL else if x ≤ uR * t then x / t else uR := by
  rw [riemannBurgersRarefaction]

/-- Initial condition at $t = 0$ for `riemannBurgersRarefaction` (`TV-KFDS_V1.1.tex`, Eq. (1708)).
-/
theorem riemannBurgersRarefaction_zero_time (uL uR x : ℝ) :
    riemannBurgersRarefaction uL uR x 0 = if x < 0 then uL else uR := by
  simp [riemannBurgersRarefaction_def]

private lemma riemannBurgersRarefaction_of_ne_zero {uL uR x t : ℝ} (ht : t ≠ 0) :
    riemannBurgersRarefaction uL uR x t =
      if x < uL * t then uL else if x ≤ uR * t then x / t else uR := by
  rw [riemannBurgersRarefaction_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht]

/-- Pointwise PDE verification and rectangular `IsQuasilinearTransportSolution` for
`riemannBurgersRarefaction` on the interior expansion wedge $0 < t,\; u_L t < x < u_R t$,
together with continuity at the wave edges $x = u_L t$ and $x = u_R t$. -/
theorem riemannBurgersRarefaction_pde_and_edges {uL uR : ℝ} (hlr : uL ≤ uR) :
    (∀ {t x : ℝ}, 0 < t → uL * t < x → x < uR * t →
      DifferentiableAt ℝ (fun s ↦ riemannBurgersRarefaction uL uR x s) t ∧
        DifferentiableAt ℝ (fun y ↦ riemannBurgersRarefaction uL uR y t) x ∧
        deriv (fun s ↦ riemannBurgersRarefaction uL uR x s) t +
          deriv burgersFlux (riemannBurgersRarefaction uL uR x t) *
            deriv (fun y ↦ riemannBurgersRarefaction uL uR y t) x = 0) ∧
      (∀ {t₁ t₂ x₁ x₂ : ℝ}, 0 ≤ t₁ →
        (∀ s ∈ Ioo t₁ t₂, ∀ y ∈ Ioo x₁ x₂, uL * s < y ∧ y < uR * s) →
        IsQuasilinearTransportSolution burgersFlux (Ioo t₁ t₂) (Ioo x₁ x₂)
          (fun q ↦ riemannBurgersRarefaction uL uR q.2 q.1)) ∧
      (∀ t : ℝ, 0 < t → riemannBurgersRarefaction uL uR (uL * t) t = uL ∧
        riemannBurgersRarefaction uL uR (uR * t) t = uR) := by
  have hfan : ∀ {t x : ℝ}, 0 < t → uL * t < x → x < uR * t →
      DifferentiableAt ℝ (fun s ↦ riemannBurgersRarefaction uL uR x s) t ∧
        DifferentiableAt ℝ (fun y ↦ riemannBurgersRarefaction uL uR y t) x ∧
        deriv (fun s ↦ riemannBurgersRarefaction uL uR x s) t +
          deriv burgersFlux (riemannBurgersRarefaction uL uR x t) *
            deriv (fun y ↦ riemannBurgersRarefaction uL uR y t) x = 0 := by
    intro t x ht hLx hxR
    have hs_ev : ∀ᶠ s in 𝓝 t, riemannBurgersRarefaction uL uR x s = x / s := by
      have h0 : ∀ᶠ s in 𝓝 t, 0 < s := isOpen_Ioi.mem_nhds (mem_Ioi.mpr ht)
      have h1 : ∀ᶠ s in 𝓝 t, uL * s < x :=
        ((continuousAt_const.mul continuousAt_id).tendsto).eventually
          (isOpen_Iio.mem_nhds (mem_Iio.mpr hLx))
      have h2 : ∀ᶠ s in 𝓝 t, x < uR * s :=
        ((continuousAt_const.mul continuousAt_id).tendsto).eventually
          (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hxR))
      filter_upwards [h0, h1, h2] with s hs0 hs1 hs2
      rw [riemannBurgersRarefaction_of_ne_zero hs0.ne',
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hs1.le)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hs2.le h)]
    have hy_ev : ∀ᶠ y in 𝓝 x, riemannBurgersRarefaction uL uR y t = y / t :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds ⟨hLx, hxR⟩) fun y hy ↦ by
        rw [riemannBurgersRarefaction_of_ne_zero ht.ne',
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hy.1.le)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hy.2.le h)]
    have hval : riemannBurgersRarefaction uL uR x t = x / t := by
      rw [riemannBurgersRarefaction_of_ne_zero ht.ne',
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hLx.le)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hxR.le h)]
    have hdt : HasDerivAt (fun s ↦ riemannBurgersRarefaction uL uR x s) (-x / t ^ 2) t :=
      ((by simpa [div_eq_mul_inv] using (hasDerivAt_inv ht.ne').const_mul x :
          HasDerivAt (fun s : ℝ ↦ x / s) (-x / t ^ 2) t).congr_of_eventuallyEq hs_ev)
    have hdx : HasDerivAt (fun y ↦ riemannBurgersRarefaction uL uR y t) t⁻¹ x :=
      ((by simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const t⁻¹ :
          HasDerivAt (fun y ↦ y / t) t⁻¹ x).congr_of_eventuallyEq hy_ev)
    refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
    rw [hdt.deriv, hdx.deriv, hval, deriv_burgersFlux]
    field_simp [ht.ne']; ring
  refine ⟨fun ht hLx hxR ↦ hfan ht hLx hxR, ?_, ?_⟩
  · intro t₁ t₂ x₁ x₂ ht1 hwedge
    rw [isQuasilinearTransportSolution_iff]
    intro s hs x hx
    have hs_pos : 0 < s := lt_of_le_of_lt ht1 hs.1
    obtain ⟨hLx, hxR⟩ := hwedge s hs x hx
    obtain ⟨hdt, hdx, hpde⟩ := hfan hs_pos hLx hxR
    exact ⟨hdt, hdx, differentiable_burgersFlux _, hpde⟩
  · intro t ht
    have hne : t ≠ 0 := ht.ne'
    have hle : uL * t ≤ uR * t := mul_le_mul_of_nonneg_right hlr ht.le
    refine ⟨?_, ?_⟩
    · rw [riemannBurgersRarefaction_of_ne_zero hne,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr le_rfl)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hle h), mul_div_cancel_right₀ _ hne]
    · rw [riemannBurgersRarefaction_of_ne_zero hne,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hle)),
        ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), mul_div_cancel_right₀ _ hne]

/-- Non-vacuous open-box witness inside the centered Burgers rarefaction fan ($u_L = 0, u_R = 1$
on $(1, 2) \times (0, 1)$). -/
theorem riemannBurgersRarefaction_fan_witness :
    ((3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 ∧ (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) ∧
      IsQuasilinearTransportSolution burgersFlux (Ioo (1 : ℝ) 2) (Ioo (0 : ℝ) 1)
        (fun q ↦ riemannBurgersRarefaction 0 1 q.2 q.1) := by
  refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
  exact (riemannBurgersRarefaction_pde_and_edges (by norm_num : (0 : ℝ) ≤ 1)).2.1
    (by norm_num) (fun s hs y hy ↦ ⟨by linarith [hy.1], by linarith [hs.1, hy.2]⟩)

/-- Pointwise PDE verification for `riemannBurgersRarefaction` on the outer constant sectors
$x < u_L t$ and $u_R t < x$ directly in $(x, t)$ coordinates for $t > 0$ and $u_L \le u_R$. -/
theorem riemannBurgersRarefaction_outer_pde {uL uR : ℝ} (hlr : uL ≤ uR) {t x : ℝ} (ht : 0 < t)
    (houter : x < uL * t ∨ uR * t < x) :
    DifferentiableAt ℝ (fun s ↦ riemannBurgersRarefaction uL uR x s) t ∧
      DifferentiableAt ℝ (fun y ↦ riemannBurgersRarefaction uL uR y t) x ∧
      deriv (fun s ↦ riemannBurgersRarefaction uL uR x s) t +
        deriv burgersFlux (riemannBurgersRarefaction uL uR x t) *
          deriv (fun y ↦ riemannBurgersRarefaction uL uR y t) x = 0 := by
  rcases houter with hL | hR
  · have ht_ev : ∀ᶠ s in 𝓝 t, riemannBurgersRarefaction uL uR x s = uL := by
      have h0 : ∀ᶠ s in 𝓝 t, 0 < s := isOpen_Ioi.mem_nhds (mem_Ioi.mpr ht)
      have hlt : ∀ᶠ s in 𝓝 t, x < uL * s :=
        ((continuousAt_const.mul continuousAt_id).tendsto).eventually
          (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hL))
      filter_upwards [h0, hlt] with s hs0 hs
      rw [riemannBurgersRarefaction_of_ne_zero hs0.ne']
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot
    have hx_ev : ∀ᶠ y in 𝓝 x, riemannBurgersRarefaction uL uR y t = uL :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds (mem_Iio.mpr hL)) fun y hy ↦ by
        rw [riemannBurgersRarefaction_of_ne_zero ht.ne']
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd (mem_Iio.mp hy) hnot
    have hdt := (hasDerivAt_const t uL).congr_of_eventuallyEq ht_ev
    have hdx := (hasDerivAt_const x uL).congr_of_eventuallyEq hx_ev
    exact ⟨hdt.differentiableAt, hdx.differentiableAt, by rw [hdt.deriv, hdx.deriv]; ring⟩
  · have ht_ev : ∀ᶠ s in 𝓝 t, riemannBurgersRarefaction uL uR x s = uR := by
      have h1 : ∀ᶠ s in 𝓝 t, uR * s < x :=
        ((continuousAt_const.mul continuousAt_id).tendsto).eventually
          (isOpen_Iio.mem_nhds (mem_Iio.mpr hR))
      have h2 : ∀ᶠ s in 𝓝 t, 0 < s := isOpen_Ioi.mem_nhds (mem_Ioi.mpr ht)
      filter_upwards [h1, h2] with s hs hs0
      rw [riemannBurgersRarefaction_of_ne_zero hs0.ne']
      split_ifs with ha hb
      · exfalso; nlinarith [mul_le_mul_of_nonneg_right hlr hs0.le]
      · exfalso; linarith
      · rfl
    have hx_ev : ∀ᶠ y in 𝓝 x, riemannBurgersRarefaction uL uR y t = uR :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hR)) fun y hy ↦ by
        rw [riemannBurgersRarefaction_of_ne_zero ht.ne']
        split_ifs with ha hb
        · exfalso; nlinarith [mul_le_mul_of_nonneg_right hlr ht.le, mem_Ioi.mp hy]
        · exfalso; linarith [mem_Ioi.mp hy]
        · rfl
    have hdt := (hasDerivAt_const t uR).congr_of_eventuallyEq ht_ev
    have hdx := (hasDerivAt_const x uR).congr_of_eventuallyEq hx_ev
    exact ⟨hdt.differentiableAt, hdx.differentiableAt, by rw [hdt.deriv, hdx.deriv]; ring⟩

/-- Test Case 1 initial condition (`TV-KFDS_V1.1.tex`, lines 1739--1741). -/
def tc1IC (x : ℝ) : ℝ :=
  if x < -(1 / 3 : ℝ) then 0 else if x ≤ (1 / 3 : ℝ) then 1 else -1

/-- True convected exact solution $u(x, t) = u_0(x - t)$ for Test Case 1 ($\partial_t u +
\partial_x u = 0$). -/
def tc1Exact (x t : ℝ) : ℝ := tc1IC (x - t)

/-- Relational specification of the literally printed Test Case 1 solution display
(`TV-KFDS_V1.1.tex`, lines 1745--1747): the three displayed clauses assign `0` for
$x < -\frac{1}{3} + t$, `1` for $-\frac{1}{3} \le x \le \frac{1}{3} + t$ (omitting $+ t$ on the
left endpoint), and `-1` for $x > \frac{1}{3} + t$, alongside the printed LHS $u(x, 0)$. -/
def tc1PrintedBranches (x t v : ℝ) : Prop :=
  (x < -(1 / 3 : ℝ) + t ∧ v = 0) ∨
    (-(1 / 3 : ℝ) ≤ x ∧ x ≤ (1 / 3 : ℝ) + t ∧ v = 1) ∨
    ((1 / 3 : ℝ) + t < x ∧ v = -1)

/-- Piecewise interval characterization of the convected Test Case 1 solution `tc1Exact`. -/
theorem tc1Exact_eq_piecewise (x t : ℝ) :
    tc1Exact x t =
      if x < -(1 / 3 : ℝ) + t then 0
      else if -(1 / 3 : ℝ) + t ≤ x ∧ x ≤ (1 / 3 : ℝ) + t then 1 else -1 := by
  rw [tc1Exact, tc1IC]
  by_cases h1 : x - t < -(1 / 3 : ℝ)
  · have ha : x < -(1 / 3 : ℝ) + t := by linarith
    simp only [h1, ha, ↓reduceIte]
  · by_cases h2 : x - t ≤ (1 / 3 : ℝ)
    · have ha : ¬ x < -(1 / 3 : ℝ) + t := by linarith
      have hb : -(1 / 3 : ℝ) + t ≤ x ∧ x ≤ (1 / 3 : ℝ) + t := ⟨by linarith, by linarith⟩
      simp only [h1, h2, ha, hb, ↓reduceIte, and_self]
    · have ha : ¬ x < -(1 / 3 : ℝ) + t := by linarith
      have hb : ¬ (-(1 / 3 : ℝ) + t ≤ x ∧ x ≤ (1 / 3 : ℝ) + t) := fun h ↦ h2 (by linarith [h.2])
      simp only [h1, h2, ha, hb, ↓reduceIte]

/-- Discrepancy counterexample for lines 1745--1747: at $(x, t) = (-1/6, 0.3)$, the literal printed
clauses `tc1PrintedBranches` simultaneously assign both `0` and `1` (violating single-valuedness
and contradicting `tc1Exact (-1/6) 0.3 = 0`), while the printed LHS `u(x, 0)` evaluates to `1`
rather than `0`. -/
theorem tc1PrintedExact_contradicts_convected :
    tc1PrintedBranches (-(1 / 6)) (3 / 10) 0 ∧
      tc1PrintedBranches (-(1 / 6)) (3 / 10) 1 ∧
      tc1Exact (-(1 / 6)) (3 / 10) = 0 ∧
      tc1Exact (-(1 / 6)) 0 = 1 ∧
      (1 : ℝ) ≠ tc1Exact (-(1 / 6)) (3 / 10) := by
  rw [tc1PrintedBranches, tc1Exact_eq_piecewise, tc1Exact_eq_piecewise]
  refine ⟨Or.inl ⟨by norm_num, rfl⟩, Or.inr (Or.inl ⟨by norm_num, by norm_num, rfl⟩),
    ?_, ?_, ?_⟩ <;> norm_num

/-- Initial condition at $t = 0$ for `tc1Exact`. -/
theorem tc1Exact_zero_time (x : ℝ) : tc1Exact x 0 = tc1IC x := by
  rw [tc1Exact, sub_zero]

/-- Away from the two convected discontinuity lines $x = \pm \frac{1}{3} + t$, `tc1Exact` is
locally constant and solves the linear convection equation $\partial_t u + \partial_x u = 0$. -/
theorem tc1Exact_linear_convection {x t : ℝ} (h1 : x ≠ -(1 / 3 : ℝ) + t)
    (h2 : x ≠ (1 / 3 : ℝ) + t) :
    DifferentiableAt ℝ (fun s ↦ tc1Exact x s) t ∧
      DifferentiableAt ℝ (fun y ↦ tc1Exact y t) x ∧
      deriv (fun s ↦ tc1Exact x s) t + deriv (fun y ↦ tc1Exact y t) x = 0 := by
  have heq : ∀ x' t', x' ≠ -(1 / 3 : ℝ) + t' → x' ≠ (1 / 3 : ℝ) + t' →
      ∃ c : ℝ, (∀ᶠ s in 𝓝 t', tc1Exact x' s = c) ∧ (∀ᶠ y in 𝓝 x', tc1Exact y t' = c) := by
    intro x' t' ha hb
    rcases lt_or_gt_of_ne ha with hlt1 | hgt1
    · refine ⟨0, ?_, ?_⟩
      · have e : ∀ᶠ s in 𝓝 t', x' < -(1 / 3 : ℝ) + s :=
          ((continuousAt_const.add continuousAt_id).tendsto).eventually
            (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hlt1))
        exact e.mono fun s hs ↦ by
          rw [tc1Exact_eq_piecewise]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot
      · exact Filter.Eventually.mono (isOpen_Iio.mem_nhds (mem_Iio.mpr hlt1)) fun y hy ↦ by
          rw [tc1Exact_eq_piecewise]
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd (mem_Iio.mp hy) hnot
    · rcases lt_or_gt_of_ne hb with hlt2 | hgt2
      · refine ⟨1, ?_, ?_⟩
        · have e1 : ∀ᶠ s in 𝓝 t', -(1 / 3 : ℝ) + s < x' :=
            ((continuousAt_const.add continuousAt_id).tendsto).eventually
              (isOpen_Iio.mem_nhds (mem_Iio.mpr hgt1))
          have e2 : ∀ᶠ s in 𝓝 t', x' < (1 / 3 : ℝ) + s :=
            ((continuousAt_const.add continuousAt_id).tendsto).eventually
              (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hlt2))
          filter_upwards [e1, e2] with s hs1 hs2
          rw [tc1Exact_eq_piecewise,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hs1.le)),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hs1.le, hs2.le⟩ h)]
        · filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt1, hlt2⟩] with y hy
          rw [tc1Exact_eq_piecewise,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hy.1.le)),
            ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hy.1.le, hy.2.le⟩ h)]
      · refine ⟨-1, ?_, ?_⟩
        · have e : ∀ᶠ s in 𝓝 t', (1 / 3 : ℝ) + s < x' :=
            ((continuousAt_const.add continuousAt_id).tendsto).eventually
              (isOpen_Iio.mem_nhds (mem_Iio.mpr hgt2))
          exact e.mono fun s hs ↦ by
            rw [tc1Exact_eq_piecewise, ite_eq_right_iff.mpr (fun h ↦ by linarith),
              ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2])]
        · exact Filter.Eventually.mono (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgt2)) fun y hy ↦ by
            rw [tc1Exact_eq_piecewise, ite_eq_right_iff.mpr (fun h ↦ by linarith [mem_Ioi.mp hy]),
              ite_eq_right_iff.mpr (fun h ↦ by linarith [mem_Ioi.mp hy, h.2])]
  obtain ⟨c, hts, hxs⟩ := heq x t h1 h2
  have hdt := (hasDerivAt_const t c).congr_of_eventuallyEq hts
  have hdx := (hasDerivAt_const x c).congr_of_eventuallyEq hxs
  exact ⟨hdt.differentiableAt, hdx.differentiableAt, by rw [hdt.deriv, hdx.deriv]; ring⟩

/-- Rectangular `IsClassicalConservationSolution` for `tc1Exact` with linear advection flux `id`
on any space-time product `I × Ω` disjoint from the two discontinuity lines
$x = \pm\frac{1}{3} + t$. -/
theorem tc1Exact_isClassicalConservationSolution {I Ω : Set ℝ}
    (hoff : ∀ s ∈ I, ∀ y ∈ Ω, y ≠ -(1 / 3 : ℝ) + s ∧ y ≠ (1 / 3 : ℝ) + s) :
    IsClassicalConservationSolution id I Ω (fun q ↦ tc1Exact q.2 q.1) := by
  rw [isClassicalConservationSolution_iff]
  intro s hs y hy
  obtain ⟨h1, h2⟩ := hoff s hs y hy
  exact tc1Exact_linear_convection h1 h2

/-- Test Case 2 exact steady boundary-layer solution (`TV-KFDS_V1.1.tex`, Eq. (1773)):
$u(x) = (1 - e^{x\,\mathrm{Pe}}) / (1 - e^{\mathrm{Pe}})$. -/
def tc2Exact (Pe x : ℝ) : ℝ := (1 - Real.exp (x * Pe)) / (1 - Real.exp Pe)

/-- Definitional unfolding of `tc2Exact`. -/
theorem tc2Exact_def (Pe x : ℝ) :
    tc2Exact Pe x = (1 - Real.exp (x * Pe)) / (1 - Real.exp Pe) := by
  rw [tc2Exact]

/-- Boundary values $u(0) = 0$ and $u(1) = 1$, and exact steady convection--diffusion ODE
$\partial_x u = \mathrm{Pe}^{-1} \partial_{xx} u$ for Test Case 2 (`Pe ≠ 0`). -/
theorem tc2Exact_properties {Pe : ℝ} (hPe : Pe ≠ 0) (x : ℝ) :
    tc2Exact Pe 0 = 0 ∧ tc2Exact Pe 1 = 1 ∧
      DifferentiableAt ℝ (tc2Exact Pe) x ∧
      DifferentiableAt ℝ (deriv (tc2Exact Pe)) x ∧
      deriv (tc2Exact Pe) x = Pe⁻¹ * deriv (deriv (tc2Exact Pe)) x := by
  have hexp_ne : Real.exp Pe ≠ 1 := fun h ↦ hPe (by simpa using congrArg Real.log h)
  have hden : 1 - Real.exp Pe ≠ 0 := sub_ne_zero.mpr hexp_ne.symm
  have hd1 : ∀ y, HasDerivAt (tc2Exact Pe) (-Pe * Real.exp (y * Pe) / (1 - Real.exp Pe)) y := by
    intro y
    have hexp : HasDerivAt (fun z ↦ 1 - Real.exp (z * Pe)) (-Pe * Real.exp (y * Pe)) y := by
      have hlin : HasDerivAt (fun z ↦ z * Pe) Pe y := by
        simpa using (hasDerivAt_id y).mul_const Pe
      exact ((hlin.exp).const_sub 1).congr_deriv (by ring)
    exact (hexp.div_const (1 - Real.exp Pe)).congr_deriv (by ring)
  have hderiv_fun : deriv (tc2Exact Pe) =
      fun y ↦ -Pe * Real.exp (y * Pe) / (1 - Real.exp Pe) :=
    funext fun y ↦ (hd1 y).deriv
  have hd2 : HasDerivAt (deriv (tc2Exact Pe))
      (-(Pe ^ 2) * Real.exp (x * Pe) / (1 - Real.exp Pe)) x := by
    rw [hderiv_fun]
    have hlin : HasDerivAt (fun z ↦ z * Pe) Pe x := by
      simpa using (hasDerivAt_id x).mul_const Pe
    exact (((hlin.exp.const_mul (-Pe)).div_const (1 - Real.exp Pe))).congr_deriv (by ring)
  refine ⟨by rw [tc2Exact_def]; simp, by rw [tc2Exact_def, one_mul, div_self hden],
    (hd1 x).differentiableAt, hd2.differentiableAt, ?_⟩
  rw [(hd1 x).deriv, hd2.deriv]; field_simp [hPe]

/-- Literally printed branch formula for Test Case 4 (`TV-KFDS_V1.1.tex`, line 1837), printing
$\frac{1}{3} \le x \le \frac{1}{3}$ instead of $-\frac{1}{3} \le x \le \frac{1}{3}$. -/
def tc4PrintedIC (x : ℝ) : ℝ :=
  if x < -(1 / 3 : ℝ) then 0 else if (1 / 3 : ℝ) ≤ x ∧ x ≤ (1 / 3 : ℝ) then 1 else 0

/-- Intended square-wave initial datum for Test Case 4 (`TV-KFDS_V1.1.tex`, lines 1841--1843).
-/
def tc4IC (x : ℝ) : ℝ :=
  if x < -(1 / 3 : ℝ) then 0 else if x ≤ (1 / 3 : ℝ) then 1 else 0

/-- Discrepancy witness for line 1837: `tc4PrintedIC` vanishes at $x = 0$ and equals $1$ only at
$x = 1/3$, whereas `tc4IC 0 = 1`. -/
theorem tc4PrintedIC_zero_at_zero :
    tc4PrintedIC 0 = 0 ∧ tc4IC 0 = 1 ∧ (∀ x, tc4PrintedIC x = 1 → x = 1 / 3) := by
  refine ⟨by rw [tc4PrintedIC]; norm_num, by rw [tc4IC]; norm_num, fun x hx ↦ ?_⟩
  rw [tc4PrintedIC] at hx
  split_ifs at hx with h1 h2
  · norm_num at hx
  · linarith [h2.1, h2.2]
  · norm_num at hx

/-- Test Case 3 & 4 wave diagnostics (`TV-KFDS_V1.1.tex`, lines 1805--1844):
- In TC3, $(0, 1)$ at $-1/3$ is an expansion wave while $(1, -1)$ at $1/3$ is a stationary Lax
  shock (`rankineHugoniotSpeed burgersFlux 1 (-1) = 0`), with wave fronts strictly separated on
  $[0, 2/3)$ (in particular at $t = 0.3$).
- In TC4, $(1, 0)$ at $1/3$ is a moving Lax shock with speed $1/2$. -/
theorem tc3_and_tc4_wave_classification :
    (¬ IsStrictLaxShock burgersFlux 0 1 ∧ IsStrictLaxShock burgersFlux 1 (-1) ∧
      rankineHugoniotSpeed burgersFlux 1 (-1) = 0 ∧
      (-(1 / 3 : ℝ) + 1 * (3 / 10 : ℝ) < (1 / 3 : ℝ) + 0 * (3 / 10 : ℝ))) ∧
      (IsStrictLaxShock burgersFlux 1 0 ∧ rankineHugoniotSpeed burgersFlux 1 0 = 1 / 2) := by
  refine ⟨⟨?_, isStrictLaxShock_burgersFlux_one_neg_one, ?_, by norm_num⟩, ?_, ?_⟩
  · rw [isStrictLaxShock_burgersFlux_iff]; norm_num
  · rw [rankineHugoniotSpeed_burgersFlux (by norm_num)]; norm_num
  · rw [isStrictLaxShock_burgersFlux_iff]; norm_num
  · rw [rankineHugoniotSpeed_burgersFlux (by norm_num)]; norm_num

private lemma riemannBurgersRarefaction_shift_pde {uL uR : ℝ} (hlr : uL ≤ uR) {x t : ℝ}
    (ht : 0 < t) (hL : x + 1 / 3 ≠ uL * t) (hR : x + 1 / 3 ≠ uR * t) :
    DifferentiableAt ℝ (fun s ↦ riemannBurgersRarefaction uL uR (x + 1 / 3) s) t ∧
      DifferentiableAt ℝ (fun y ↦ riemannBurgersRarefaction uL uR (y + 1 / 3) t) x ∧
      deriv (fun s ↦ riemannBurgersRarefaction uL uR (x + 1 / 3) s) t +
        riemannBurgersRarefaction uL uR (x + 1 / 3) t *
          deriv (fun y ↦ riemannBurgersRarefaction uL uR (y + 1 / 3) t) x = 0 := by
  have hpde : DifferentiableAt ℝ (fun s ↦ riemannBurgersRarefaction uL uR (x + 1 / 3) s) t ∧
      DifferentiableAt ℝ (fun z ↦ riemannBurgersRarefaction uL uR z t) (x + 1 / 3) ∧
      deriv (fun s ↦ riemannBurgersRarefaction uL uR (x + 1 / 3) s) t +
        deriv burgersFlux (riemannBurgersRarefaction uL uR (x + 1 / 3) t) *
          deriv (fun z ↦ riemannBurgersRarefaction uL uR z t) (x + 1 / 3) = 0 := by
    rcases lt_or_gt_of_ne hL with h1 | h1
    · exact riemannBurgersRarefaction_outer_pde hlr ht (Or.inl h1)
    · rcases lt_or_gt_of_ne hR with h2 | h2
      · exact (riemannBurgersRarefaction_pde_and_edges hlr).1 ht h1 h2
      · exact riemannBurgersRarefaction_outer_pde hlr ht (Or.inr h2)
  obtain ⟨hdt, hdz, heq⟩ := hpde
  have hshift : HasDerivAt (fun y : ℝ ↦ y + 1 / 3) 1 x :=
    (hasDerivAt_id' x).add_const (1 / 3 : ℝ)
  have hcomp : HasDerivAt ((fun z ↦ riemannBurgersRarefaction uL uR z t) ∘ fun y ↦ y + 1 / 3)
      (deriv (fun z ↦ riemannBurgersRarefaction uL uR z t) (x + 1 / 3)) x :=
    (hdz.hasDerivAt.comp x hshift).congr_deriv (mul_one _)
  rw [Function.comp_def] at hcomp
  refine ⟨hdt, hcomp.differentiableAt, ?_⟩
  rw [hcomp.deriv]
  simpa [deriv_burgersFlux] using heq

private lemma burgers_pde_congr_of_nhds {u v : ℝ → ℝ → ℝ} {x t : ℝ}
    (hv : DifferentiableAt ℝ (fun s ↦ v x s) t ∧
      DifferentiableAt ℝ (fun y ↦ v y t) x ∧
      deriv (fun s ↦ v x s) t + v x t * deriv (fun y ↦ v y t) x = 0)
    (ht_ev : ∀ᶠ s in 𝓝 t, u x s = v x s)
    (hx_ev : ∀ᶠ y in 𝓝 x, u y t = v y t) :
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x = 0 := by
  obtain ⟨hdt, hdx, heq⟩ := hv
  have hteq : (fun s ↦ u x s) =ᶠ[𝓝 t] (fun s ↦ v x s) := ht_ev
  have hxeq : (fun y ↦ u y t) =ᶠ[𝓝 x] (fun y ↦ v y t) := hx_ev
  refine ⟨hdt.congr_of_eventuallyEq hteq, hdx.congr_of_eventuallyEq hxeq, ?_⟩
  rw [hteq.deriv_eq, hxeq.deriv_eq, hteq.eq_of_nhds]
  exact heq

private lemma burgers_pde_const_of_nhds {u : ℝ → ℝ → ℝ} {x t c : ℝ}
    (ht_ev : ∀ᶠ s in 𝓝 t, u x s = c) (hx_ev : ∀ᶠ y in 𝓝 x, u y t = c) :
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x = 0 := by
  have hdt := (hasDerivAt_const t c).congr_of_eventuallyEq ht_ev
  have hdx := (hasDerivAt_const x c).congr_of_eventuallyEq hx_ev
  exact ⟨hdt.differentiableAt, hdx.differentiableAt, by rw [hdt.deriv, hdx.deriv]; ring⟩

private lemma lt_or_gt_of_three_ne {a b c x : ℝ} (hab : a < b) (hbc : b < c)
    (ha : x ≠ a) (hb : x ≠ b) (hc : x ≠ c) : x < c ∨ c < x := by
  rcases lt_or_gt_of_ne ha with h1 | _
  · exact Or.inl (h1.trans (hab.trans hbc))
  · rcases lt_or_gt_of_ne hb with h2 | _
    · exact Or.inl (h2.trans hbc)
    · exact lt_or_gt_of_ne hc

private lemma rarefaction_trunc_right_pde {uL : ℝ} (huL : uL < 1) {x t : ℝ} (ht0 : 0 < t)
    (ht1 : t < 2 / 3) (hL : x + 1 / 3 ≠ uL * t) (hR : x + 1 / 3 ≠ t)
    (hcut : x ≠ (1 / 3 : ℝ)) :
    let u : ℝ → ℝ → ℝ := fun y s ↦
      if y ≤ (1 / 3 : ℝ) then riemannBurgersRarefaction uL 1 (y + 1 / 3) s else -1
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      DifferentiableAt ℝ (fun y ↦ u y t) x ∧
      deriv (fun s ↦ u x s) t + u x t * deriv (fun y ↦ u y t) x = 0 := by
  intro u
  have hab : uL * t < t := mul_lt_of_lt_one_left ht0 huL
  have hcut' : x + 1 / 3 ≠ (2 / 3 : ℝ) := fun h ↦ hcut (by linarith)
  rcases lt_or_gt_of_three_ne hab ht1 hL hR hcut' with hlt | hgt
  · have hlt' : x < (1 / 3 : ℝ) := by linarith
    have ht_ev : ∀ᶠ s in 𝓝 t, u x s = riemannBurgersRarefaction uL 1 (x + 1 / 3) s :=
      Filter.Eventually.of_forall fun s ↦ by
        dsimp only [u]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hlt'.le hnot
    have hx_ev : ∀ᶠ y in 𝓝 x, u y t = riemannBurgersRarefaction uL 1 (y + 1 / 3) t :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds (mem_Iio.mpr hlt')) fun y hy ↦ by
        dsimp only [u]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd (mem_Iio.mp hy).le hnot
    exact burgers_pde_congr_of_nhds
      (riemannBurgersRarefaction_shift_pde huL.le ht0 hL (by simpa using hR)) ht_ev hx_ev
  · have hgt' : (1 / 3 : ℝ) < x := by linarith
    have ht_ev : ∀ᶠ s in 𝓝 t, u x s = -1 :=
      Filter.Eventually.of_forall fun s ↦ by
        dsimp only [u]; exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt')
    have hx_ev : ∀ᶠ y in 𝓝 x, u y t = -1 :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgt')) fun y hy ↦ by
        dsimp only [u]; exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr (mem_Ioi.mp hy))
    exact burgers_pde_const_of_nhds ht_ev hx_ev

/-- Exact pre-interaction solution ($0 \le t < 2/3$) for Test Case 3 (`TV-KFDS_V1.1.tex`,
lines 1806--1812): centered rarefaction fan from $(0, 1)$ at $x = -1/3$ paired with a stationary
shock $(1, -1)$ at $x = 1/3$. -/
def tc3Exact (x t : ℝ) : ℝ :=
  if x ≤ (1 / 3 : ℝ) then riemannBurgersRarefaction 0 1 (x + 1 / 3) t else -1

/-- Definitional unfolding of `tc3Exact`. -/
theorem tc3Exact_def (x t : ℝ) :
    tc3Exact x t =
      if x ≤ (1 / 3 : ℝ) then riemannBurgersRarefaction 0 1 (x + 1 / 3) t else -1 := by
  rw [tc3Exact]

/-- Initial condition at $t = 0$ for `tc3Exact`. -/
theorem tc3Exact_zero_time (x : ℝ) : tc3Exact x 0 = tc1IC x := by
  rw [tc3Exact_def, riemannBurgersRarefaction_zero_time, tc1IC]
  split_ifs <;> first | rfl | linarith

/-- Pointwise inviscid Burgers PDE verification for `tc3Exact` prior to wave interaction
($0 < t < 2/3$) on the four smooth sectors away from $x = -1/3$, $x = -1/3 + t$, and
$x = 1/3$. -/
theorem tc3Exact_pde_before_interaction {x t : ℝ} (ht0 : 0 < t) (ht1 : t < 2 / 3)
    (hx1 : x ≠ -(1 / 3 : ℝ)) (hx2 : x ≠ -(1 / 3 : ℝ) + t) (hx3 : x ≠ (1 / 3 : ℝ)) :
    DifferentiableAt ℝ (fun s ↦ tc3Exact x s) t ∧
      DifferentiableAt ℝ (fun y ↦ tc3Exact y t) x ∧
      deriv (fun s ↦ tc3Exact x s) t +
        tc3Exact x t * deriv (fun y ↦ tc3Exact y t) x = 0 := by
  have hfn : tc3Exact = fun y s ↦
      if y ≤ (1 / 3 : ℝ) then riemannBurgersRarefaction 0 1 (y + 1 / 3) s else -1 := rfl
  rw [hfn]
  exact rarefaction_trunc_right_pde zero_lt_one ht0 ht1
    (by intro h; apply hx1; linarith) (by intro h; apply hx2; linarith) hx3

/-- Exact pre-interaction solution ($0 \le t < 4/3$) for Test Case 4 (`TV-KFDS_V1.1.tex`,
lines 1841--1843): centered rarefaction fan from $(0, 1)$ at $x = -1/3$ paired with a moving
shock $(1, 0)$ of speed $1/2$ along $x = 1/3 + t/2$ (matching the right-closed middle interval
$-\frac{1}{3} \le x \le \frac{1}{3}$ of `tc4IC` at $t = 0$). -/
def tc4Exact (x t : ℝ) : ℝ :=
  if x ≤ (1 / 3 : ℝ) + (1 / 2 : ℝ) * t then riemannBurgersRarefaction 0 1 (x + 1 / 3) t else 0

/-- Definitional unfolding of `tc4Exact`. -/
theorem tc4Exact_def (x t : ℝ) :
    tc4Exact x t =
      if x ≤ (1 / 3 : ℝ) + (1 / 2 : ℝ) * t then riemannBurgersRarefaction 0 1 (x + 1 / 3) t
      else 0 := by
  rw [tc4Exact]

/-- Initial condition at $t = 0$ for `tc4Exact`. -/
theorem tc4Exact_zero_time (x : ℝ) : tc4Exact x 0 = tc4IC x := by
  rw [tc4Exact_def, riemannBurgersRarefaction_zero_time, tc4IC,
    show (1 / 3 : ℝ) + (1 / 2 : ℝ) * 0 = 1 / 3 by ring]
  split_ifs <;> first | rfl | linarith

/-- Pointwise inviscid Burgers PDE verification for `tc4Exact` prior to wave interaction
($0 < t < 4/3$) on the four smooth sectors away from $x = -1/3$, $x = -1/3 + t$, and
$x = 1/3 + t/2$. -/
theorem tc4Exact_pde_before_interaction {x t : ℝ} (ht0 : 0 < t) (ht1 : t < 4 / 3)
    (hx1 : x ≠ -(1 / 3 : ℝ)) (hx2 : x ≠ -(1 / 3 : ℝ) + t)
    (hx3 : x ≠ (1 / 3 : ℝ) + (1 / 2 : ℝ) * t) :
    DifferentiableAt ℝ (fun s ↦ tc4Exact x s) t ∧
      DifferentiableAt ℝ (fun y ↦ tc4Exact y t) x ∧
      deriv (fun s ↦ tc4Exact x s) t +
        tc4Exact x t * deriv (fun y ↦ tc4Exact y t) x = 0 := by
  have h_ord1 : -(1 / 3 : ℝ) < -(1 / 3 : ℝ) + t := by linarith [ht0]
  have h_ord2 : -(1 / 3 : ℝ) + t < (1 / 3 : ℝ) + (1 / 2 : ℝ) * t := by linarith [ht1]
  rcases lt_or_gt_of_three_ne h_ord1 h_ord2 hx1 hx2 hx3 with hlt | hgt
  · have hL : x + 1 / 3 ≠ (0 : ℝ) * t := by intro h; apply hx1; linarith
    have hR : x + 1 / 3 ≠ (1 : ℝ) * t := by intro h; apply hx2; linarith
    have ht_ev : ∀ᶠ s in 𝓝 t, tc4Exact x s = riemannBurgersRarefaction 0 1 (x + 1 / 3) s := by
      have hs : ∀ᶠ s in 𝓝 t, x < (1 / 3 : ℝ) + (1 / 2 : ℝ) * s :=
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).tendsto).eventually
          (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hlt))
      exact hs.mono fun s hxs ↦ by
        rw [tc4Exact_def]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hxs.le hnot
    have hx_ev : ∀ᶠ y in 𝓝 x, tc4Exact y t = riemannBurgersRarefaction 0 1 (y + 1 / 3) t :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds (mem_Iio.mpr hlt)) fun y hy ↦ by
        rw [tc4Exact_def]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd (mem_Iio.mp hy).le hnot
    exact burgers_pde_congr_of_nhds
      (riemannBurgersRarefaction_shift_pde (by norm_num : (0 : ℝ) ≤ 1) ht0 hL hR) ht_ev hx_ev
  · have ht_ev : ∀ᶠ s in 𝓝 t, tc4Exact x s = 0 := by
      have hs : ∀ᶠ s in 𝓝 t, (1 / 3 : ℝ) + (1 / 2 : ℝ) * s < x :=
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).tendsto).eventually
          (isOpen_Iio.mem_nhds (mem_Iio.mpr hgt))
      exact hs.mono fun s hxs ↦ by
        rw [tc4Exact_def]; exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hxs)
    have hx_ev : ∀ᶠ y in 𝓝 x, tc4Exact y t = 0 :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgt)) fun y hy ↦ by
        rw [tc4Exact_def]
        exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr (mem_Ioi.mp hy))
    exact burgers_pde_const_of_nhds ht_ev hx_ev

/-- Initial condition for Test Case 5 (`TV-KFDS_V1.1.tex`, lines 1865--1867). -/
def tc5IC (x : ℝ) : ℝ :=
  if x < -(1 / 3 : ℝ) then -1 else if x ≤ (1 / 3 : ℝ) then 1 else -1

/-- Definitional unfolding of `tc5IC`. -/
theorem tc5IC_def (x : ℝ) :
    tc5IC x = if x < -(1 / 3 : ℝ) then -1 else if x ≤ (1 / 3 : ℝ) then 1 else -1 := by
  rw [tc5IC]

/-- Exact pre-interaction solution ($0 \le t < 2/3$) for Test Case 5 (`TV-KFDS_V1.1.tex`,
lines 1865--1870): sonic centered rarefaction fan from $(-1, 1)$ at $x = -1/3$ paired with a
stationary shock $(1, -1)$ at $x = 1/3$. -/
def tc5Exact (x t : ℝ) : ℝ :=
  if x ≤ (1 / 3 : ℝ) then riemannBurgersRarefaction (-1) 1 (x + 1 / 3) t else -1

/-- Definitional unfolding of `tc5Exact`. -/
theorem tc5Exact_def (x t : ℝ) :
    tc5Exact x t =
      if x ≤ (1 / 3 : ℝ) then riemannBurgersRarefaction (-1) 1 (x + 1 / 3) t else -1 := by
  rw [tc5Exact]

/-- Initial condition at $t = 0$ for `tc5Exact`. -/
theorem tc5Exact_zero_time (x : ℝ) : tc5Exact x 0 = tc5IC x := by
  rw [tc5Exact_def, riemannBurgersRarefaction_zero_time, tc5IC_def]
  split_ifs <;> first | rfl | linarith

/-- Pointwise inviscid Burgers PDE verification for `tc5Exact` prior to wave interaction
($0 < t < 2/3$) on the four smooth sectors away from $x = -1/3 - t$, $x = -1/3 + t$, and
$x = 1/3$. -/
theorem tc5Exact_pde_before_interaction {x t : ℝ} (ht0 : 0 < t) (ht1 : t < 2 / 3)
    (hx1 : x ≠ -(1 / 3 : ℝ) - t) (hx2 : x ≠ -(1 / 3 : ℝ) + t) (hx3 : x ≠ (1 / 3 : ℝ)) :
    DifferentiableAt ℝ (fun s ↦ tc5Exact x s) t ∧
      DifferentiableAt ℝ (fun y ↦ tc5Exact y t) x ∧
      deriv (fun s ↦ tc5Exact x s) t +
        tc5Exact x t * deriv (fun y ↦ tc5Exact y t) x = 0 := by
  have hfn : tc5Exact = fun y s ↦
      if y ≤ (1 / 3 : ℝ) then riemannBurgersRarefaction (-1) 1 (y + 1 / 3) s else -1 := rfl
  rw [hfn]
  exact rarefaction_trunc_right_pde (by norm_num) ht0 ht1
    (by intro h; apply hx1; linarith) (by intro h; apply hx2; linarith) hx3

/-- Test Case 5 wave classification (`TV-KFDS_V1.1.tex`, lines 1863--1892): the left jump
$(-1, 1)$ crosses the sonic point $0$ (`¬ IsStrictLaxShock burgersFlux (-1) 1`, opposite-sign
characteristic speeds), the right jump $(1, -1)$ is a compressive stationary Lax shock, and
`kfdsHybridStep` distinguishes them cleanly. -/
theorem tc5_sonic_and_shock_classification (dt dx lamCE : ℝ) (j0 : ℤ) :
    (¬ IsStrictLaxShock burgersFlux (-1) 1 ∧ deriv burgersFlux (-1) < 0 ∧
      0 < deriv burgersFlux 1) ∧
      (IsStrictLaxShock burgersFlux 1 (-1) ∧ rankineHugoniotSpeed burgersFlux 1 (-1) = 0) ∧
      (kfdsHybridStep burgersFlux dt dx lamCE (fun j ↦ if j ≤ j0 then 1 else -1) =
        fun j ↦ if j ≤ j0 then 1 else -1) ∧
      (kfdsHybridStep burgersFlux dt dx lamCE (fun j ↦ if j ≤ j0 then -1 else 1) j0 =
        -1 + (dt / dx) * |lamCE|) := by
  refine ⟨⟨not_isStrictLaxShock_burgersFlux_neg_one_one, by simp, by simp⟩,
    ⟨isStrictLaxShock_burgersFlux_one_neg_one,
      by rw [rankineHugoniotSpeed_burgersFlux (by norm_num)]; norm_num⟩,
    (kfdsHybridStep_burgersFlux_steady_shock dt dx lamCE j0).2.2.2,
    (kfdsHybridStep_burgersFlux_sonic_jump dt dx lamCE j0).2.2⟩

/-! ### 3. Section 9: Viscous Burgers (TC6, TC8) and Variable-Bed Shallow Water (TC9) -/

/-- The exponential quotient expression appearing on line 1898 of `TV-KFDS_V1.1.tex` equals
$\frac{1}{2}(1 - \tanh(x/(4\nu)))$. -/
def tc6aProfile (ν x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.tanh (x / (4 * ν)))

/-- Exponential quotient equivalence for `tc6aProfile` matching Eq. (1898). -/
theorem tc6aProfile_eq_exp_quotient (ν x : ℝ) :
    tc6aProfile ν x =
      (1 / 2 : ℝ) * (1 - (Real.exp (x / (4 * ν)) - Real.exp (-(x / (4 * ν)))) /
        (Real.exp (x / (4 * ν)) + Real.exp (-(x / (4 * ν))))) := by
  rw [tc6aProfile, Real.tanh_eq]

/-- Relational specification of the literally printed Test Case 6(a) initial condition display
(`TV-KFDS_V1.1.tex`, lines 1896--1898): `-1` for $x/(4\nu) < -20$, `1` for $x/(4\nu) > 0$,
and `tc6aProfile ν x` for $-20 \le x/(4\nu) \le 20$. -/
def tc6aPrintedBranches (ν x v : ℝ) : Prop :=
  (x / (4 * ν) < -20 ∧ v = -1) ∨
    (0 < x / (4 * ν) ∧ v = 1) ∨
    (-20 ≤ x / (4 * ν) ∧ x / (4 * ν) ≤ 20 ∧ v = tc6aProfile ν x)

/-- Test Case 6(b) exact traveling viscous Burgers solution (`TV-KFDS_V1.1.tex`, Eq. (1924)):
$u_{\mathrm{exact}}(x, t) = 1 - \frac{1}{2}(1 - \tanh((0.5 t - x)/(4\nu)))$. -/
def tc6bExact (ν x t : ℝ) : ℝ :=
  1 - (1 / 2 : ℝ) * (1 - Real.tanh ((0.5 * t - x) / (4 * ν)))

/-- Tanh-shifted equivalent form of `tc6bExact`. -/
theorem tc6bExact_eq_tanh (ν x t : ℝ) :
    tc6bExact ν x t = (1 / 2 : ℝ) * (1 - Real.tanh ((x - 0.5 * t) / (4 * ν))) := by
  rw [tc6bExact, show (0.5 * t - x) / (4 * ν) = -((x - 0.5 * t) / (4 * ν)) by ring, Real.tanh_neg]
  ring

/-- Exponential quotient equivalence for `tc6bExact` matching Eq. (1924). -/
theorem tc6bExact_eq_exp_quotient (ν x t : ℝ) :
    tc6bExact ν x t = 1 - (1 / 2 : ℝ) *
      (1 - (Real.exp ((0.5 * t - x) / (4 * ν)) - Real.exp ((x - 0.5 * t) / (4 * ν))) /
        (Real.exp ((0.5 * t - x) / (4 * ν)) + Real.exp ((x - 0.5 * t) / (4 * ν)))) := by
  rw [tc6bExact, Real.tanh_eq, show -((0.5 * t - x) / (4 * ν)) = (x - 0.5 * t) / (4 * ν) by ring]

/-- Discrepancy witness for Test Case 6(a) (lines 1896--1898): for all $\nu, x$, `tc6aProfile ν x`
lies strictly inside $(0, 1)$ and matches `tc6bExact ν x 0`; at $(\nu, x) = (1/20, 1/5)$
($x/(4\nu) = 1$), `tc6aPrintedBranches` simultaneously assigns both `1` and `tc6aProfile (1/20)
(1/5)` even though they are unequal; and at $(\nu, x) = (1/20, -5)$ ($x/(4\nu) = -25 < -20$),
`tc6aPrintedBranches` assigns `-1` whereas `tc6aProfile (1/20) (-5) > 1/2`. -/
theorem tc6a_printed_mismatch :
    (∀ ν x, 0 < tc6aProfile ν x ∧ tc6aProfile ν x < 1 ∧ tc6bExact ν x 0 = tc6aProfile ν x) ∧
      tc6aPrintedBranches (1 / 20) (1 / 5) 1 ∧
      tc6aPrintedBranches (1 / 20) (1 / 5) (tc6aProfile (1 / 20) (1 / 5)) ∧
      tc6aProfile (1 / 20) (1 / 5) ≠ 1 ∧
      tc6aPrintedBranches (1 / 20) (-5) (-1) ∧
      1 / 2 < tc6aProfile (1 / 20) (-5) := by
  have hprof : ∀ ν x, 0 < tc6aProfile ν x ∧ tc6aProfile ν x < 1 ∧
      tc6bExact ν x 0 = tc6aProfile ν x := fun ν x ↦ by
    refine ⟨?_, ?_, ?_⟩
    · rw [tc6aProfile]; linarith [Real.tanh_lt_one (x / (4 * ν))]
    · rw [tc6aProfile]; linarith [Real.neg_one_lt_tanh (x / (4 * ν))]
    · rw [tc6bExact_eq_tanh, tc6aProfile]; ring_nf
  refine ⟨hprof, Or.inr (Or.inl ⟨by norm_num, rfl⟩),
    Or.inr (Or.inr ⟨by norm_num, by norm_num, rfl⟩), (hprof (1 / 20) (1 / 5)).2.1.ne,
    Or.inl ⟨by norm_num, rfl⟩, ?_⟩
  rw [tc6aProfile]
  have hlt : Real.tanh (-5 / (4 * (1 / 20 : ℝ))) < 0 := Real.tanh_neg_iff.mpr (by norm_num)
  linarith

private lemma hasDerivAt_tanh_aff (a b x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.tanh (a * z + b)) (a * (1 - Real.tanh (a * x + b) ^ 2)) x := by
  have hlin : HasDerivAt (fun z : ℝ ↦ a * z + b) a x := by
    simpa using ((hasDerivAt_id x).const_mul a).add_const b
  have hcomp := (Real.hasDerivAt_tanh (a * x + b)).comp x hlin
  have heq : 1 / Real.cosh (a * x + b) ^ 2 = 1 - Real.tanh (a * x + b) ^ 2 :=
    (Real.one_sub_tanh_sq (a * x + b)).symm
  exact hcomp.congr_deriv (by rw [heq]; ring)

private lemma hasDerivAt_tanh_aff_sq (a b x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.tanh (a * z + b) ^ 2)
      (2 * Real.tanh (a * x + b) * (a * (1 - Real.tanh (a * x + b) ^ 2))) x := by
  have ht := hasDerivAt_tanh_aff a b x
  have hfn : (fun z : ℝ ↦ Real.tanh (a * z + b) ^ 2) =
      fun z ↦ Real.tanh (a * z + b) * Real.tanh (a * z + b) := funext fun z ↦ sq _
  rw [hfn]
  exact (ht.mul ht).congr_deriv (by ring)

private lemma hasDerivAt_tanh_sub_scale (c a b x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ c - (1 / 2 : ℝ) * Real.tanh (a * z + b))
      (-(a / 2) * (1 - Real.tanh (a * x + b) ^ 2)) x :=
  (((hasDerivAt_tanh_aff a b x).const_mul (1 / 2 : ℝ)).const_sub c).congr_deriv (by ring)

private lemma hasDerivAt_sech_sq_sub_scale (a b x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ -(a / 2) * (1 - Real.tanh (a * z + b) ^ 2))
      (a ^ 2 * Real.tanh (a * x + b) * (1 - Real.tanh (a * x + b) ^ 2)) x :=
  (((hasDerivAt_tanh_aff_sq a b x).const_sub 1).const_mul (-(a / 2))).congr_deriv (by ring)

/-- Exact PDE theorem for Test Case 6(b): for every $\nu > 0$, `tc6bExact ν` is a global classical
solution of the 1D viscous Burgers equation $\partial_t u + u \partial_x u = \nu \partial_{xx} u$.
-/
theorem isClassicalViscousBurgersOn_tc6bExact {ν : ℝ} (hν : 0 < ν) :
    IsClassicalViscousBurgersOn ν (tc6bExact ν) univ univ := by
  refine ⟨hν, fun x _ t _ ↦ ?_⟩
  let a : ℝ := 1 / (4 * ν)
  let b : ℝ := -(0.5 * t / (4 * ν))
  have hfn_x : (fun y ↦ tc6bExact ν y t) =
      fun y ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.tanh (a * y + b) := by
    funext y; rw [tc6bExact_eq_tanh]; dsimp only [a, b]; ring_nf
  have hfn_t : (fun s ↦ tc6bExact ν x s) = fun s ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) *
      Real.tanh (-(1 / (8 * ν)) * s + x / (4 * ν)) := by
    funext s; rw [tc6bExact_eq_tanh]; ring_nf
  have hx1 := hasDerivAt_tanh_sub_scale (1 / 2) a b x
  have hderiv_x_fun : deriv (fun y ↦ tc6bExact ν y t) =
      fun y ↦ -(a / 2) * (1 - Real.tanh (a * y + b) ^ 2) := by
    funext y; rw [hfn_x]; exact (hasDerivAt_tanh_sub_scale (1 / 2) a b y).deriv
  have hx2 := hasDerivAt_sech_sq_sub_scale a b x
  have ht1 := hasDerivAt_tanh_sub_scale (1 / 2) (-(1 / (8 * ν))) (x / (4 * ν)) t
  rw [← hfn_x] at hx1
  rw [← hderiv_x_fun] at hx2
  rw [← hfn_t] at ht1
  refine ⟨hx1.differentiableAt, hx2.differentiableAt, ht1.differentiableAt, ?_⟩
  rw [viscousBurgersResidual_apply, ht1.deriv, hx1.deriv, hx2.deriv, tc6bExact_eq_tanh]
  have harg1 : -(1 / (8 * ν)) * t + x / (4 * ν) = (x - 0.5 * t) / (4 * ν) := by ring
  have harg2 : a * x + b = (x - 0.5 * t) / (4 * ν) := by dsimp only [a, b]; ring
  rw [harg1, harg2]
  dsimp only [a]
  field_simp [hν.ne']
  ring

/-- Test Case 8 steady hyperbolic-tangent shock profile (`TV-KFDS_V1.1.tex`, Eq. (1985)). -/
def tc8Exact (ν uL uR x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((uL + uR) - (uL - uR) * Real.tanh (x * (uL - uR) / (4 * ν)))

/-- Definitional unfolding of `tc8Exact`. -/
theorem tc8Exact_def (ν uL uR x : ℝ) :
    tc8Exact ν uL uR x =
      (1 / 2 : ℝ) * ((uL + uR) - (uL - uR) * Real.tanh (x * (uL - uR) / (4 * ν))) := by
  rw [tc8Exact]

/-- Exact viscous Burgers residual of the $t$-independent formula `tc8Exact ν uL uR x`:
$R = -\frac{1}{16\nu}(u_L + u_R)(u_L - u_R)^2 \mathrm{sech}^2(\dots)$, so for $\nu > 0$ it
solves the viscous Burgers equation if and only if $u_L = u_R$ or $u_L + u_R = 0$ (in particular
for Test Case 8's $(u_L, u_R) = (1, -1)$). -/
theorem viscousBurgersResidual_tc8Exact {ν : ℝ} (hν : 0 < ν) (uL uR x t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ tc8Exact ν uL uR y) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ tc8Exact ν uL uR y)) x ∧
      viscousBurgersResidual ν (fun y _ ↦ tc8Exact ν uL uR y) x t =
        -((uL + uR) * (uL - uR) ^ 2 / (16 * ν)) *
          (1 - Real.tanh (x * (uL - uR) / (4 * ν)) ^ 2) := by
  let a : ℝ := (uL - uR) / (4 * ν)
  let c : ℝ := (uL + uR) / 2
  have hfn : (fun y ↦ tc8Exact ν uL uR y) =
      fun y ↦ c - (1 / 2 : ℝ) * ((uL - uR) * Real.tanh (a * y + 0)) := by
    funext y; rw [tc8Exact_def]; dsimp only [a, c]; ring_nf
  have hderiv1 : ∀ y, HasDerivAt (fun z ↦ tc8Exact ν uL uR z)
      (-(uL - uR) * (a / 2) * (1 - Real.tanh (a * y) ^ 2)) y := by
    intro y
    rw [hfn]
    simpa using (((hasDerivAt_tanh_aff a 0 y).const_mul (uL - uR)).const_mul
      (1 / 2 : ℝ)).const_sub c |>.congr_deriv (by simp; ring)
  have hderiv_fun : deriv (fun y ↦ tc8Exact ν uL uR y) =
      fun y ↦ -(uL - uR) * (a / 2) * (1 - Real.tanh (a * y + 0) ^ 2) :=
    funext fun y ↦ by simpa using (hderiv1 y).deriv
  have hderiv2 : HasDerivAt (deriv (fun y ↦ tc8Exact ν uL uR y))
      ((uL - uR) * a ^ 2 * Real.tanh (a * x) * (1 - Real.tanh (a * x) ^ 2)) x := by
    rw [hderiv_fun]
    exact (((hasDerivAt_tanh_aff_sq a 0 x).const_sub 1).const_mul
      (-(uL - uR) * (a / 2))).congr_deriv (by simp; ring)
  refine ⟨(hderiv1 x).differentiableAt, hderiv2.differentiableAt, ?_⟩
  rw [viscousBurgersResidual_apply, deriv_const, zero_sub, (hderiv1 x).deriv, hderiv2.deriv,
    tc8Exact_def]
  have hax : a * x = x * (uL - uR) / (4 * ν) := by dsimp only [a]; ring
  rw [hax]; dsimp only [a]; field_simp [hν.ne']; ring

/-- Test Case 8 exact steady viscous Burgers solution for $(u_L, u_R) = (1, -1)$ (`Eq. (1985)`).
-/
theorem isClassicalViscousBurgersOn_tc8Exact_one_neg_one {ν : ℝ} (hν : 0 < ν) :
    IsClassicalViscousBurgersOn ν (fun x _ ↦ tc8Exact ν 1 (-1) x) univ univ := by
  refine ⟨hν, fun x _ t _ ↦ ?_⟩
  obtain ⟨h1, h2, hres⟩ := viscousBurgersResidual_tc8Exact hν 1 (-1) x t
  refine ⟨h1, h2, differentiableAt_const _, ?_⟩
  rw [hres]; norm_num

/-- Center odd symmetry, sign profile, and far-field asymptotic limits
$\lim_{x \to -\infty} u(x) = 1$ and $\lim_{x \to +\infty} u(x) = -1$ for the Test Case 8 steady
viscous shock `tc8Exact ν 1 (-1)` ($\nu > 0$). -/
theorem tc8Exact_one_neg_one_properties {ν : ℝ} (hν : 0 < ν) :
    tc8Exact ν 1 (-1) 0 = 0 ∧
      (∀ x < 0, 0 < tc8Exact ν 1 (-1) x) ∧
      (∀ x > 0, tc8Exact ν 1 (-1) x < 0) ∧
      Tendsto (tc8Exact ν 1 (-1)) atBot (𝓝 1) ∧
      Tendsto (tc8Exact ν 1 (-1)) atTop (𝓝 (-1)) := by
  have hfun : tc8Exact ν 1 (-1) = fun x ↦ -Real.tanh (x / (2 * ν)) := by
    funext x
    rw [tc8Exact_def]
    have harg : x * ((1 : ℝ) - -1) / (4 * ν) = x / (2 * ν) := by ring
    rw [harg]; ring
  have h2nu : 0 < 2 * ν := by positivity
  rw [hfun]
  refine ⟨by simp, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · have hlt : Real.tanh (x / (2 * ν)) < 0 :=
      Real.tanh_neg_iff.mpr (div_neg_of_neg_of_pos hx h2nu)
    linarith
  · have hlt : Real.tanh (-(x / (2 * ν))) < 0 :=
      Real.tanh_neg_iff.mpr (neg_lt_zero.mpr (div_pos hx h2nu))
    rw [Real.tanh_neg] at hlt
    linarith
  · have hbot : Tendsto (fun x : ℝ ↦ Real.tanh (x / (2 * ν))) atBot (𝓝 (-1)) :=
      Real.tendsto_tanh_atBot.comp (tendsto_id.atBot_div_const h2nu)
    simpa using hbot.neg
  · have htop : Tendsto (fun x : ℝ ↦ Real.tanh (x / (2 * ν))) atTop (𝓝 1) :=
      Real.tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const h2nu)
    exact htop.neg

/-- Test Case 9 variable river-bed profile (`TV-KFDS_V1.1.tex`, Eq. (2030)). -/
def tc9Bed (x : ℝ) : ℝ :=
  if (2 / 5 : ℝ) ≤ x ∧ x ≤ (3 / 5 : ℝ) then
    (1 / 8 : ℝ) * (Real.cos (10 * Real.pi * (x - 1 / 2)) + 1)
  else 0

/-- Test Case 9 initial water depth (`TV-KFDS_V1.1.tex`, Eq. (2035)). -/
def tc9Depth (x : ℝ) : ℝ :=
  if x ≤ (1 / 2 : ℝ) then 1 - tc9Bed x else 0.5 - tc9Bed x

/-- Properties of Test Case 9 bed and water surface elevation:
$0 \le b(x) \le \frac{1}{4}$, $b(2/5) = b(3/5) = 0$, $b(1/2) = \frac{1}{4}$, `tc9Bed` is
continuous everywhere on $\mathbb{R}$, water depth is strictly positive ($h(x) \ge \frac{1}{4}$),
and the total free surface $h + b$ equals $1$ on $x \le 1/2$ and $0.5$ on $x > 1/2$. -/
theorem tc9_bed_and_depth_properties (x : ℝ) :
    (0 ≤ tc9Bed x ∧ tc9Bed x ≤ 1 / 4) ∧
      tc9Bed (2 / 5) = 0 ∧ tc9Bed (3 / 5) = 0 ∧ tc9Bed (1 / 2) = 1 / 4 ∧
      (1 / 4 : ℝ) ≤ tc9Depth x ∧
      (x ≤ 1 / 2 → tc9Depth x + tc9Bed x = 1) ∧
      (1 / 2 < x → tc9Depth x + tc9Bed x = 0.5) := by
  have hcos_bdd : ∀ θ : ℝ, -1 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 :=
    fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have hbnd : 0 ≤ tc9Bed x ∧ tc9Bed x ≤ 1 / 4 := by
    rw [tc9Bed]
    split_ifs
    · obtain ⟨hl, hr⟩ := hcos_bdd (10 * Real.pi * (x - 1 / 2))
      constructor <;> linarith
    · norm_num
  refine ⟨hbnd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tc9Bed, ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h),
      show 10 * Real.pi * ((2 / 5 : ℝ) - 1 / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
    ring
  · rw [tc9Bed, ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h),
      show 10 * Real.pi * ((3 / 5 : ℝ) - 1 / 2) = Real.pi by ring, Real.cos_pi]
    ring
  · rw [tc9Bed, ite_eq_left_iff.mpr (fun h ↦ absurd (by norm_num) h),
      show 10 * Real.pi * ((1 / 2 : ℝ) - 1 / 2) = 0 by ring, Real.cos_zero]
    ring
  · rw [tc9Depth]; split_ifs <;> linarith [hbnd.2]
  · intro hx; rw [tc9Depth, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]; ring
  · intro hx; rw [tc9Depth, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx))]; ring

/-- Global continuity of the Test Case 9 bump bed `tc9Bed` on $\mathbb{R}$. -/
theorem continuous_tc9Bed : Continuous tc9Bed := by
  let g : ℝ → ℝ := fun x ↦ (1 / 8 : ℝ) * (Real.cos (10 * Real.pi * (x - 1 / 2)) + 1)
  have hg : Continuous g := by fun_prop
  have hfr : ∀ a ∈ frontier {x : ℝ | (2 / 5 : ℝ) ≤ x ∧ x ≤ (3 / 5 : ℝ)}, g a = 0 := by
    intro a ha
    have heq : {x : ℝ | (2 / 5 : ℝ) ≤ x ∧ x ≤ (3 / 5 : ℝ)} = Icc (2 / 5 : ℝ) (3 / 5) := rfl
    rw [heq, frontier_Icc (by norm_num : (2 / 5 : ℝ) ≤ 3 / 5)] at ha
    rcases ha with rfl | rfl
    · dsimp only [g]
      rw [show 10 * Real.pi * ((2 / 5 : ℝ) - 1 / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
      ring
    · dsimp only [g]
      rw [show 10 * Real.pi * ((3 / 5 : ℝ) - 1 / 2) = Real.pi by ring, Real.cos_pi]
      ring
  have hfun : tc9Bed = fun x ↦ if (2 / 5 : ℝ) ≤ x ∧ x ≤ (3 / 5 : ℝ) then g x else 0 :=
    funext fun x ↦ by rw [tc9Bed]
  rw [hfun]
  exact Continuous.if hfr hg continuous_const

private lemma avgInterface_eq (q : ℤ → ℝ) (j : ℤ) :
    avgInterface q j = (1 / 2) * (q j + q (j + 1)) := rfl

private lemma sweWellBalancedSource_eq (g dt dx : ℝ) (h b : ℤ → ℝ) (j : ℤ) :
    sweWellBalancedSource g dt dx h b j =
      ![0, -(1 / 2) * (dt / dx) * g * (avgInterface h j + avgInterface h (j - 1)) *
        (avgInterface b j - avgInterface b (j - 1))] := rfl

private lemma sweWellBalancedStep_eq (g dt dx : ℝ) (h u b : ℤ → ℝ) (F : ℤ → Fin 2 → ℝ)
    (j : ℤ) :
    sweWellBalancedStep g dt dx h u b F j =
      conservativeUpdate dt dx (fun k ↦ primToCons ![h k, u k]) F j +
        sweWellBalancedSource g dt dx h b j := rfl

private lemma sweWellBalancedStep_hydrostatic_congr_stencil (g dt dx : ℝ)
    {h h' b : ℤ → ℝ} {j : ℤ} (hcongr : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), h k = h' k) :
    sweWellBalancedStep g dt dx h (fun _ ↦ 0) b
        (fun k ↦ swFlux g (primToCons ![avgInterface h k, 0])) j =
      sweWellBalancedStep g dt dx h' (fun _ ↦ 0) b
        (fun k ↦ swFlux g (primToCons ![avgInterface h' k, 0])) j := by
  have hj : h j = h' j := hcongr j (by simp)
  have hj1 : j - 1 + 1 = j := by ring
  have haj : avgInterface h j = avgInterface h' j := by
    rw [avgInterface_eq, avgInterface_eq, hcongr j (by simp), hcongr (j + 1) (by simp)]
  have hajm1 : avgInterface h (j - 1) = avgInterface h' (j - 1) := by
    rw [avgInterface_eq, avgInterface_eq, hj1, hcongr (j - 1) (by simp), hcongr j (by simp)]
  rw [sweWellBalancedStep_eq, sweWellBalancedStep_eq,
    conservativeUpdate_def, conservativeUpdate_def,
    sweWellBalancedSource_eq, sweWellBalancedSource_eq, hj, haj, hajm1]

/-- Piecewise hydrostatic lake-at-rest preservation for Test Case 9: whenever the three-cell
stencil $\{j - 1, j, j + 1\}$ around cell $j$ lies entirely on the left lake surface
($x_k \le 1/2$, total head $1$) or entirely on the right lake surface ($x_k > 1/2$, total head
$0.5$) — in particular for any uniform mesh $\Delta x > 0$ with $(j + 1)\Delta x \le 1/2$ or
$(j - 1)\Delta x > 1/2$ — `sweWellBalancedStep` with interface hydrostatic flux preserves
`primToCons ![tc9Depth (cellCenter dx j), 0]` identically. -/
theorem tc9_piecewise_hydrostatic_lake_at_rest (g dt : ℝ) {dx : ℝ} {j : ℤ}
    (hreg : (∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), cellCenter dx k ≤ 1 / 2) ∨
      (∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), 1 / 2 < cellCenter dx k)) :
    let b : ℤ → ℝ := fun k ↦ tc9Bed (cellCenter dx k)
    let h : ℤ → ℝ := fun k ↦ tc9Depth (cellCenter dx k)
    sweWellBalancedStep g dt dx h (fun _ ↦ 0) b
        (fun k ↦ swFlux g (primToCons ![avgInterface h k, 0])) j =
      primToCons ![tc9Depth (cellCenter dx j), 0] := by
  intro b h
  rcases hreg with hL | hR
  · let h' : ℤ → ℝ := fun k ↦ 1 - b k
    have hcongr : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), h k = h' k := fun k hk ↦ by
      have hsum := (tc9_bed_and_depth_properties (cellCenter dx k)).2.2.2.2.2.1 (hL k hk)
      dsimp only [h, b, h']
      linarith
    rw [sweWellBalancedStep_hydrostatic_congr_stencil g dt dx hcongr,
      sweWellBalancedStep_hydrostatic_lake_at_rest g dt dx (H0 := 1)
        (fun k ↦ by dsimp only [h']; ring) j,
      ← hcongr j (by simp)]
  · let h' : ℤ → ℝ := fun k ↦ 0.5 - b k
    have hcongr : ∀ k ∈ ({j - 1, j, j + 1} : Finset ℤ), h k = h' k := fun k hk ↦ by
      have hsum := (tc9_bed_and_depth_properties (cellCenter dx k)).2.2.2.2.2.2 (hR k hk)
      dsimp only [h, b, h']
      linarith
    rw [sweWellBalancedStep_hydrostatic_congr_stencil g dt dx hcongr,
      sweWellBalancedStep_hydrostatic_lake_at_rest g dt dx (H0 := 0.5)
        (fun k ↦ by dsimp only [h']; ring) j,
      ← hcongr j (by simp)]

/-- Domain-specification note for Test Case 9 (`TV-KFDS_V1.1.tex`, lines 2026 and 2035): the
computational domain is $[-1, 1]$ and Eq. (2030) defines $b(x)$ everywhere (`tc9Bed (-1/2) = 0`),
whereas Eq. (2035) literally specifies $h(x, 0)$ only on $[0, 1] = [0, 1/2] \cup (1/2, 1]$,
leaving $[-1, 0)$ (e.g., $x = -1/2$) unspecified; `tc9Depth` extends the left lake-at-rest
branch $1 - b(x)$ across all $x \le 1/2$ (`tc9Depth (-1/2) = 1`). -/
theorem tc9_domain_mismatch_note :
    (-(1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ -(1 / 2 : ℝ) ∉ Icc (0 : ℝ) 1) ∧
      (∀ x : ℝ, ((0 ≤ x ∧ x ≤ 1 / 2) ∨ (1 / 2 < x ∧ x ≤ 1)) ↔ x ∈ Icc (0 : ℝ) 1) ∧
      tc9Bed (-(1 / 2)) = 0 ∧ tc9Depth (-(1 / 2)) = 1 := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun x ↦ ?_, ?_, ?_⟩
  · simp only [mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      rcases le_or_gt x (1 / 2) with hx | hx
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨hx, h2⟩
  · rw [tc9Bed, ite_eq_right_iff.mpr (fun h ↦ by norm_num at h)]
  · have hb : tc9Bed (-(1 / 2)) = 0 := by
      rw [tc9Bed, ite_eq_right_iff.mpr (fun h ↦ by norm_num at h)]
    rw [tc9Depth, ite_eq_left_iff.mpr (fun h ↦ by norm_num at h), hb]; norm_num

end Papers.arxiv_2409_20101
