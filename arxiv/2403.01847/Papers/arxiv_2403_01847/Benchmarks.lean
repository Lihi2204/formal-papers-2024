module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Mossier, Steven Jöns,
   Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, "Numerical Simulation of Phase
   Transition with the Hyperbolic Godunov-Peshkov-Romenski Model", arXiv:2403.01847 (v1),
   https://arxiv.org/abs/2403.01847. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_01847.KineticClosures

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Benchmark Setups, Closure Evaluations & Discrepancy Witnesses (`arxiv-2403.01847`)

Lean 4 formalization of the five numerical benchmark setups, analytical closure checks, and
source parameter/formula witnesses from Section 4 of Pascal Mossier, Steven Jöns,
Simone Chiocchetti, Andrea D. Beck, and Claus-Dieter Munz, *Numerical Simulation of Phase
Transition with the Hyperbolic Godunov-Peshkov-Romenski Model* (`arXiv:2403.01847v1`).

## Main declarations

- **1D Heat Conduction (single-phase)**:
  `heatCondInitialTemp`, `heatCondInitialPressure`, `heatCondCv`, `heatCondCp`,
  `heatCondGasConstant`, `heatCondGasConstant_eq`, `heatCond_initial_ideal_density`,
  `robinHeatFlux`, `heatCondDofCount`, `heatCondDofCount_eq`, `heatCond_initial_robin_signs`.
- **2D Rayleigh–Bénard Convection**:
  `isothermalHydrostaticPressure`, `hasDerivAt_isothermalHydrostaticPressure`,
  `isothermalHydrostatic_ode`, `isothermalHydrostatic_strictAnti`, `printedHydrostaticPressure`,
  `printedHydrostatic_unphysical_increasing`, `rayleighBenardPerturbedFlux`,
  `rayleighBenardCosineMean`, `rayleighBenardPerturbationBounds`,
  `rayleighBenardPerturbedFlux_mean`, `thermalDiffusivity`, `rbStepRatio_1e3`.
- **Evaporating LJTS Shock Tube**:
  `ljtsLeftRho`, `ljtsRightRho`, `ljts_density_ratio`, `ljtsRefTime`, `ljtsRefTime_eq_one`,
  `ljtsTable2_speedup`.
- **Evaporating n-Dodecane Shock Tube & Peng–Robinson / Nagayama Closures**:
  `universalGasConstant`, `prCovolume`, `prAttraction`, `prAttraction_at_critical`,
  `prPressure`, `prPressure_zero_ab`, `compressibilityFactor`, `dodecaneRhoC`, `dodecaneTc`,
  `dodecaneMolarMass`, `dodecanePcPrintedPa`, `dodecanePcActualPa`,
  `dodecaneZc_printed_vs_actual`, `dodecane_molarVolume_gt_covolume`,
  `dodecane_nagayama_subcritical`.
- **2D Shock–Droplet & Vapor-Cavity Interaction**:
  `weberNumber`, `dropletEffectiveDofsPerDiam`, `dropletEffectiveDofsPerDiam_eq`,
  `shockDropletWeber_check`, `normalShockRHResidual`, `normalShockRHResidual_eq_zero_of_RH`,
  `normalShockRHResidual_table_mismatch`.

## Source correspondence

Corresponds to `gpr_paper_23.tex` (`arXiv:2403.01847v1`):

- **Section 4.1 (lines 830–889)**: 1D heat conduction test case (`256 × 1` elements, $N = 2$,
  $T = 2$, $p = 2.5$, $c_v = 0.718$, $c_p = 1.005$, Robin heat fluxes $q^{\pm}$).
- **Section 4.2 (lines 891–1104)**: 2D Rayleigh–Bénard convection (`256 × 256`, $N = 3$,
  $g = 1$, hydrostatic pressure profile, cosine perturbation, thermal diffusivity
  $d_\alpha = \lambda / (\rho c_p)$, and Table 1 efficiency comparison).
- **Section 4.3 (lines 1105–1200)**: evaporating LJTS shock tube (`[-200, 1000]`,
  `N_elems = 300`, $N = 3$, $N_{\mathrm{FV}} = 4$, Table 2 performance).
- **Section 4.4 (lines 1201–1313)**: evaporating n-Dodecane shock tube (`[0, 0.001] m`,
  $600$ elements, Peng–Robinson EOS Table 3 parameters, Nagayama condensation coefficient, and
  Table 4 performance).
- **Section 4.5 (lines 1314–1733)**: 2D shock–droplet and vapor-cavity interaction
  (`[-2.5, 7.5] mm × [-5.0, 5.0] mm`, $240 × 120$ half-domain, $N_{\mathrm{FV}} = 9$, Weber
  number, and Table 5 normal-shock initial conditions).

## Formalization notes

1. **Rayleigh–Bénard hydrostatic pressure profile (lines 899–901)**: The displayed formula
   prints $p(y) = p_0 \exp(+ g y / (T_0 k))$ with positive exponent and $k = c_p / c_v$
   (prose line 901 writes $R = c_p / c_v$), which increases upward ($p'(y) > 0$) instead of
   decreasing against downward gravity $g = 1$ ($p'(y) = -\rho g = -g p / (R T_0) < 0$ with
   specific gas constant $R = c_p - c_v = 0.287$).
2. **n-Dodecane critical pressure unit in Table 3 (line 1223)**: Table 3 prints
   $p_c = 18.17\,\mathrm{MPa}$ instead of $1.817\,\mathrm{MPa}$ ($= 18.17\,\mathrm{bar}$),
   yielding an unphysical critical compressibility factor $Z_c = p_c M / (\rho_c R_u T_c) > 2.4$
   instead of $Z_c \approx 0.2496$.
3. **Shock–droplet pre- and post-shock state consistency and Weber number (line 1322 & Table 5
   line 1374–1375)**: Using post-shock data $\rho_{v_s} = 9.696\,\mathrm{kg/m}^3$,
   $u_{v_s} = 108.87\,\mathrm{m/s}$, $D = 2r = 0.002\,\mathrm{m}$, and
   $\sigma = 0.009\,\mathrm{N/m}$, the Weber number is
   $\mathrm{We} = \rho_{v_s} u_{v_s}^2 D / \sigma \approx 25538.57$ rather than $25549$, and
   the pre- and post-shock vapor entries in Table 5 violate the steady planar Rankine–Hugoniot
   shock identity $(\rho_2 - \rho_1)(p_2 - p_1) = \rho_1 \rho_2 (u_2 - u_1)^2$
   ($674751 \ne 503709.94\dots$).
-/

public section

namespace Papers.arxiv_2403_01847

/-! ### Section 4.1: One-Dimensional Heat Conduction Setup -/

section HeatConduction1D

/-- Initial resting temperature $T = 2.0$ for the 1D heat conduction test case. -/
@[expose]
def heatCondInitialTemp : ℝ := 2

/-- Initial uniform pressure $p = 2.5$ for the 1D heat conduction test case. -/
@[expose]
def heatCondInitialPressure : ℝ := 2.5

/-- Specific heat at constant volume $c_v = 0.718$. -/
@[expose]
def heatCondCv : ℝ := 0.718

/-- Specific heat at constant pressure $c_p = 1.005$. -/
@[expose]
def heatCondCp : ℝ := 1.005

/-- Ideal specific gas constant $R = c_p - c_v = 0.287$. -/
@[expose]
def heatCondGasConstant : ℝ := heatCondCp - heatCondCv

/-- Exact identity $R = c_p - c_v = 0.287$. -/
theorem heatCondGasConstant_eq : heatCondGasConstant = 0.287 := by
  norm_num [heatCondGasConstant, heatCondCp, heatCondCv]

/-- Initial ideal-gas density $\rho_0 = p / (R T) = 2.5 / (0.287 \cdot 2) = 1250 / 287$
satisfying the ideal-gas law $p = \rho_0 R T$ cleanly. -/
theorem heatCond_initial_ideal_density :
    heatCondInitialPressure / (heatCondGasConstant * heatCondInitialTemp) = 1250 / 287 ∧
      0 < heatCondInitialPressure / (heatCondGasConstant * heatCondInitialTemp) := by
  rw [heatCondInitialPressure, heatCondGasConstant_eq, heatCondInitialTemp]
  norm_num

/-- Robin wall heat flux $q = \rho \alpha_{\mathrm{wall}} (T - T_B)$ with transmission
coefficient $\alpha_{\mathrm{wall}} = 100 \lambda$. -/
@[expose]
def robinHeatFlux (ρ αWall T TB : ℝ) : ℝ := ρ * αWall * (T - TB)

/-- Definitional equality for `robinHeatFlux`. -/
theorem robinHeatFlux_def (ρ αWall T TB : ℝ) :
    robinHeatFlux ρ αWall T TB = ρ * αWall * (T - TB) := rfl

/-- Total 1D DG degree-of-freedom count for $256$ elements of polynomial degree $N = 2$:
$256 \times (2 + 1) = 768$. -/
@[expose]
def heatCondDofCount : ℕ := 256 * (2 + 1)

/-- Exact DOF count check $256 \times 3 = 768$. -/
theorem heatCondDofCount_eq : heatCondDofCount = 768 := rfl

/-- At the initial state $T = 2$, heated left wall $T_B^+ = 3$, and cooled right wall
$T_B^- = 1$, for positive density $\rho > 0$ and conductivity $\lambda > 0$
($\alpha_{\mathrm{wall}} = 100 \lambda$), $q^+ = -\rho \alpha_{\mathrm{wall}} < 0$
(heat entering) and $q^- = +\rho \alpha_{\mathrm{wall}} > 0$ (heat leaving). -/
theorem heatCond_initial_robin_signs {ρ lam : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) :
    let αWall := 100 * lam
    robinHeatFlux ρ αWall heatCondInitialTemp 3 < 0 ∧
      0 < robinHeatFlux ρ αWall heatCondInitialTemp 1 ∧
      robinHeatFlux ρ αWall heatCondInitialTemp 3 =
        -robinHeatFlux ρ αWall heatCondInitialTemp 1 := by
  dsimp only
  rw [robinHeatFlux_def, robinHeatFlux_def, heatCondInitialTemp]
  refine ⟨by nlinarith, by nlinarith, by ring⟩

end HeatConduction1D

/-! ### Section 4.2: Rayleigh–Bénard Convection & Hydrostatic Discrepancy Witness -/

section RayleighBenard2D

/-- Physically consistent isothermal ideal-gas hydrostatic pressure profile
$p(y) = p_0 \exp\bigl(-\frac{g y}{R T_0}\bigr)$ under downward gravity $-g \hat{\mathbf{y}}$. -/
@[expose]
noncomputable def isothermalHydrostaticPressure (p₀ g R T₀ y : ℝ) : ℝ :=
  p₀ * Real.exp (-(g * y) / (R * T₀))

/-- Definitional equality for `isothermalHydrostaticPressure`. -/
theorem isothermalHydrostaticPressure_def (p₀ g R T₀ y : ℝ) :
    isothermalHydrostaticPressure p₀ g R T₀ y = p₀ * Real.exp (-(g * y) / (R * T₀)) := rfl

/-- Exact derivative of `isothermalHydrostaticPressure` with respect to $y$. -/
theorem hasDerivAt_isothermalHydrostaticPressure (p₀ g R T₀ y : ℝ) :
    HasDerivAt (isothermalHydrostaticPressure p₀ g R T₀)
      (-(g / (R * T₀)) * isothermalHydrostaticPressure p₀ g R T₀ y) y := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(g * s) / (R * T₀)) (-(g / (R * T₀))) y := by
    have hmul : HasDerivAt (fun s : ℝ ↦ g * s) g y := by
      simpa using (hasDerivAt_id y).const_mul g
    convert ((hmul.neg).div_const (R * T₀)) using 1
    ring
  have hexp := hlin.exp
  have hcmul := hexp.const_mul p₀
  have heq : (fun s : ℝ ↦ p₀ * Real.exp (-(g * s) / (R * T₀))) =
      isothermalHydrostaticPressure p₀ g R T₀ := rfl
  rw [heq] at hcmul
  convert hcmul using 1
  rw [isothermalHydrostaticPressure_def]
  ring

/-- Isothermal hydrostatic equilibrium ODE: with $\rho(y) = \frac{p(y)}{R T_0}$ ($R \ne 0$,
$T_0 \ne 0$), the profile `isothermalHydrostaticPressure` satisfies $\frac{dp}{dy} + \rho(y) g = 0$
identically. -/
theorem isothermalHydrostatic_ode {p₀ g R T₀ y : ℝ} (hR : R ≠ 0) (hT₀ : T₀ ≠ 0) :
    deriv (isothermalHydrostaticPressure p₀ g R T₀) y +
      (isothermalHydrostaticPressure p₀ g R T₀ y / (R * T₀)) * g = 0 := by
  rw [(hasDerivAt_isothermalHydrostaticPressure p₀ g R T₀ y).deriv]
  field_simp [hR, hT₀]
  ring

/-- For $p_0, g, R, T_0 > 0$, `isothermalHydrostaticPressure` strictly decreases with height $y$:
$p(y_2) < p(y_1)$ whenever $y_1 < y_2$. -/
theorem isothermalHydrostatic_strictAnti {p₀ g R T₀ y₁ y₂ : ℝ}
    (hp₀ : 0 < p₀) (hg : 0 < g) (hR : 0 < R) (hT : 0 < T₀) (hy : y₁ < y₂) :
    isothermalHydrostaticPressure p₀ g R T₀ y₂ <
      isothermalHydrostaticPressure p₀ g R T₀ y₁ := by
  rw [isothermalHydrostaticPressure_def, isothermalHydrostaticPressure_def]
  apply mul_lt_mul_of_pos_left _ hp₀
  rw [Real.exp_lt_exp]
  have hden : 0 < R * T₀ := mul_pos hR hT
  exact div_lt_div_of_pos_right (neg_lt_neg (mul_lt_mul_of_pos_left hy hg)) hden

/-- Literal printed Rayleigh–Bénard pressure formula $p_{\mathrm{print}}(y) =
p_0 \exp\bigl(+\frac{g y}{T_0 k}\bigr)$ with positive exponent and $k = c_p / c_v$. -/
@[expose]
noncomputable def printedHydrostaticPressure (p₀ g T₀ k y : ℝ) : ℝ :=
  p₀ * Real.exp ((g * y) / (T₀ * k))

/-- Definitional equality for `printedHydrostaticPressure`. -/
theorem printedHydrostaticPressure_def (p₀ g T₀ k y : ℝ) :
    printedHydrostaticPressure p₀ g T₀ k y = p₀ * Real.exp ((g * y) / (T₀ * k)) := rfl

/-- Counterexample showing that the literal printed formula `printedHydrostaticPressure` for
$p_0 = 2.5, g = 1, T_0 = 2, k = c_p / c_v$ violates downward hydrostatic balance: it is strictly
increasing with $p_{\mathrm{print}}(1) > p_0$ and positive residual
$p'_{\mathrm{print}}(y) + \rho g > 0$ for all $y \in [0, 1]$, and strictly differs from the
consistent profile `isothermalHydrostaticPressure` for every $y > 0$. -/
theorem printedHydrostatic_unphysical_increasing :
    let k := heatCondCp / heatCondCv
    printedHydrostaticPressure 2.5 1 2 k 0 < printedHydrostaticPressure 2.5 1 2 k 1 ∧
      isothermalHydrostaticPressure 2.5 1 heatCondGasConstant 2 1 <
        printedHydrostaticPressure 2.5 1 2 k 1 ∧
      (∀ y : ℝ,
        0 < deriv (printedHydrostaticPressure 2.5 1 2 k) y +
          (printedHydrostaticPressure 2.5 1 2 k y / (heatCondGasConstant * 2)) * 1) := by
  dsimp only
  have hk_pos : 0 < heatCondCp / heatCondCv := by
    norm_num [heatCondCp, heatCondCv]
  have hR_pos : 0 < heatCondGasConstant := by
    rw [heatCondGasConstant_eq]; norm_num
  have hp0 : printedHydrostaticPressure 2.5 1 2 (heatCondCp / heatCondCv) 0 = 2.5 := by
    simp [printedHydrostaticPressure_def]
  have hp1_gt : 2.5 < printedHydrostaticPressure 2.5 1 2 (heatCondCp / heatCondCv) 1 := by
    rw [printedHydrostaticPressure_def]
    have hexp_gt : (1 : ℝ) < Real.exp ((1 * 1) / (2 * (heatCondCp / heatCondCv))) := by
      rw [Real.one_lt_exp_iff]
      positivity
    linarith
  have hphys_lt : isothermalHydrostaticPressure 2.5 1 heatCondGasConstant 2 1 < 2.5 := by
    have h0 : isothermalHydrostaticPressure 2.5 1 heatCondGasConstant 2 0 = 2.5 := by
      simp [isothermalHydrostaticPressure_def]
    calc
      isothermalHydrostaticPressure 2.5 1 heatCondGasConstant 2 1
          < isothermalHydrostaticPressure 2.5 1 heatCondGasConstant 2 0 :=
        isothermalHydrostatic_strictAnti (p₀ := 2.5) (g := 1) (R := heatCondGasConstant)
          (T₀ := 2) (by norm_num) (by norm_num) hR_pos (by norm_num) zero_lt_one
      _ = 2.5 := h0
  refine ⟨by linarith, by linarith, fun y ↦ ?_⟩
  have hderiv : HasDerivAt (printedHydrostaticPressure 2.5 1 2 (heatCondCp / heatCondCv))
      ((1 / (2 * (heatCondCp / heatCondCv))) *
        printedHydrostaticPressure 2.5 1 2 (heatCondCp / heatCondCv) y) y := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 * s) / (2 * (heatCondCp / heatCondCv)))
        (1 / (2 * (heatCondCp / heatCondCv))) y := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 * s) 1 y := by simpa using (hasDerivAt_id y).const_mul 1
      exact h1.div_const _
    have hcmul := hlin.exp.const_mul (2.5 : ℝ)
    have hfn : (fun s : ℝ ↦ 2.5 * Real.exp ((1 * s) / (2 * (heatCondCp / heatCondCv)))) =
        printedHydrostaticPressure 2.5 1 2 (heatCondCp / heatCondCv) := rfl
    rw [hfn] at hcmul
    convert hcmul using 1
    rw [printedHydrostaticPressure_def]
    ring
  rw [hderiv.deriv]
  have hpy_pos : 0 < printedHydrostaticPressure 2.5 1 2 (heatCondCp / heatCondCv) y := by
    rw [printedHydrostaticPressure_def]
    exact mul_pos (by norm_num) (Real.exp_pos _)
  positivity

/-- Cosine-perturbed Rayleigh–Bénard wall flux
$q = \rho h (T - T_B) (1 + 0.1 \cos(8 \pi x))$. -/
@[expose]
noncomputable def rayleighBenardPerturbedFlux (ρ h T TB x : ℝ) : ℝ :=
  ρ * h * (T - TB) * (1 + (0.1 : ℝ) * Real.cos (8 * Real.pi * x))

/-- Definitional equality for `rayleighBenardPerturbedFlux`. -/
theorem rayleighBenardPerturbedFlux_def (ρ h T TB x : ℝ) :
    rayleighBenardPerturbedFlux ρ h T TB x =
      ρ * h * (T - TB) * (1 + (0.1 : ℝ) * Real.cos (8 * Real.pi * x)) := rfl

/-- Exact zero-mean property of the cosine modulation factor:
$\int_0^1 (1 + 0.1 \cos(8 \pi x))\, dx = 1$. -/
theorem rayleighBenardCosineMean :
    ∫ x in (0 : ℝ)..1, (1 + (0.1 : ℝ) * Real.cos (8 * Real.pi * x)) = 1 := by
  have hc : ∫ x in (0 : ℝ)..1, Real.cos (8 * Real.pi * x) = 0 := by
    have hpi : 8 * Real.pi ≠ 0 := by positivity
    have hsub := intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t) hpi
      (a := (0 : ℝ)) (b := 1)
    have hsin8 : Real.sin (8 * Real.pi) = 0 := by
      rw [show (8 * Real.pi : ℝ) = (0 : ℝ) + (4 : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    rw [mul_zero, mul_one, integral_cos, Real.sin_zero, sub_zero, hsin8, smul_zero] at hsub
    exact hsub
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (0.1 : ℝ) * Real.cos (8 * Real.pi * x))
      MeasureTheory.volume 0 1 :=
    (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul, hc,
    mul_zero, add_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

/-- Pointwise bounds on the Rayleigh–Bénard cosine modulation factor:
$0.9 \le 1 + 0.1 \cos(8 \pi x) \le 1.1$ for every $x \in \mathbb{R}$. -/
theorem rayleighBenardPerturbationBounds (x : ℝ) :
    (0.9 : ℝ) ≤ 1 + (0.1 : ℝ) * Real.cos (8 * Real.pi * x) ∧
      1 + (0.1 : ℝ) * Real.cos (8 * Real.pi * x) ≤ 1.1 := by
  have h1 := Real.neg_one_le_cos (8 * Real.pi * x)
  have h2 := Real.cos_le_one (8 * Real.pi * x)
  constructor <;> linarith

/-- Spatial average of the Rayleigh–Bénard wall flux over $x \in [0, 1]$ equals the unperturbed
Robin wall heat flux $\rho h (T - T_B)$. -/
theorem rayleighBenardPerturbedFlux_mean (ρ h T TB : ℝ) :
    ∫ x in (0 : ℝ)..1, rayleighBenardPerturbedFlux ρ h T TB x =
      robinHeatFlux ρ h T TB := by
  simp_rw [rayleighBenardPerturbedFlux_def, intervalIntegral.integral_const_mul,
    rayleighBenardCosineMean, mul_one, robinHeatFlux_def]

/-- Thermal diffusivity $d_\alpha = \frac{\lambda}{\rho c_p}$ governing the parabolic time-step
constraint of Euler–Fourier schemes. -/
@[expose]
noncomputable def thermalDiffusivity (lam ρ cp : ℝ) : ℝ := lam / (ρ * cp)

/-- Definitional equality for `thermalDiffusivity`. -/
theorem thermalDiffusivity_def (lam ρ cp : ℝ) :
    thermalDiffusivity lam ρ cp = lam / (ρ * cp) := rfl

/-- Exact Table 1 step-count ratio at $\lambda = 10^{-3}$: Euler–Fourier requires
$5.13 \times 10^5 / (1.76 \times 10^5) = 513 / 176 \in (2.91, 2.92)$ times as many time steps as
GPR. -/
theorem rbStepRatio_1e3 :
    (2.91 : ℝ) < (5.13e5 : ℝ) / 1.76e5 ∧ (5.13e5 : ℝ) / 1.76e5 < 2.92 := by
  norm_num

end RayleighBenard2D

/-! ### Section 4.3: Evaporating LJTS Shock Tube -/

section LJTSShockTube

/-- Saturated liquid dimensionless density $\rho_l = 0.6635$ in the LJTS shock tube. -/
@[expose]
def ljtsLeftRho : ℝ := 0.6635

/-- Superheated vapor dimensionless density $\rho_v = 0.013844$ in the LJTS shock tube. -/
@[expose]
def ljtsRightRho : ℝ := 0.013844

/-- Liquid-to-vapor density ratio $\rho_l / \rho_v > 47$ in the LJTS evaporating shock tube. -/
theorem ljts_density_ratio : 0 < ljtsRightRho ∧ (47 : ℝ) < ljtsLeftRho / ljtsRightRho := by
  norm_num [ljtsLeftRho, ljtsRightRho]

/-- LJTS reference time scale $t_{\mathrm{ref}} = \sigma_{\mathrm{ref}} \sqrt{m_{\mathrm{ref}} /
\varepsilon_{\mathrm{ref}}}$. -/
@[expose]
noncomputable def ljtsRefTime (σRef mRef εRef : ℝ) : ℝ :=
  σRef * Real.sqrt (mRef / εRef)

/-- In non-dimensionalized reference units $\sigma_{\mathrm{ref}} = 1$,
$m_{\mathrm{ref}} = 1$, $\varepsilon_{\mathrm{ref}} = 1$, `ljtsRefTime` equals `1`. -/
theorem ljtsRefTime_eq_one : ljtsRefTime 1 1 1 = 1 := by
  simp [ljtsRefTime]

/-- Table 2 LJTS shock-tube step-count and wall-time comparison: Euler–Fourier takes more than
$9\times$ as many time steps ($35000 / 3760 > 9$) and more than $6.6\times$ as much CPU wall time
($197.9 / 29.7 > 6.6$) as `GPR HLLP_{mq}`. -/
theorem ljtsTable2_speedup :
    (9 : ℝ) < (3.50e4 : ℝ) / 3.76e3 ∧ (6.6 : ℝ) < (197.9 : ℝ) / 29.7 := by
  norm_num

end LJTSShockTube

/-! ### Section 4.4: Evaporating n-Dodecane Shock Tube & Peng–Robinson / Nagayama Closures -/

section DodecaneShockTube

/-- Universal gas constant $R_u = 8.314462618\,\mathrm{J/(mol\cdot K)}$ (CODATA 2018). -/
@[expose]
def universalGasConstant : ℝ := 8.314462618

/-- Peng–Robinson molar covolume parameter $b = 0.07780 \, \frac{R_u T_c}{p_c}$. -/
@[expose]
noncomputable def prCovolume (Ru Tc pc : ℝ) : ℝ := 0.07780 * (Ru * Tc / pc)

/-- Peng–Robinson temperature-dependent attraction parameter
$a(T) = 0.45724 \, \frac{R_u^2 T_c^2}{p_c} \bigl(1 + \kappa (1 - \sqrt{T / T_c})\bigr)^2$. -/
@[expose]
noncomputable def prAttraction (Ru Tc pc ω T : ℝ) : ℝ :=
  let κ := 0.37464 + 1.54226 * ω - 0.26992 * ω ^ 2
  0.45724 * (Ru ^ 2 * Tc ^ 2 / pc) * (1 + κ * (1 - Real.sqrt (T / Tc))) ^ 2

/-- Definitional equality for `prAttraction`. -/
theorem prAttraction_def (Ru Tc pc ω T : ℝ) :
    prAttraction Ru Tc pc ω T =
      0.45724 * (Ru ^ 2 * Tc ^ 2 / pc) *
        (1 + (0.37464 + 1.54226 * ω - 0.26992 * ω ^ 2) * (1 - Real.sqrt (T / Tc))) ^ 2 := rfl

/-- At the critical temperature $T = T_c > 0$, `prAttraction` equals its critical value
$0.45724 \, \frac{R_u^2 T_c^2}{p_c}$. -/
theorem prAttraction_at_critical (Ru Tc pc ω : ℝ) (hTc : 0 < Tc) :
    prAttraction Ru Tc pc ω Tc = 0.45724 * (Ru ^ 2 * Tc ^ 2 / pc) := by
  rw [prAttraction_def, div_self hTc.ne', Real.sqrt_one]
  ring

/-- Peng–Robinson cubic equation of state pressure $p(v, T) =
\frac{R_u T}{v - b} - \frac{a(T)}{v^2 + 2 b v - b^2}$ in terms of molar volume $v$. -/
@[expose]
noncomputable def prPressure (a b Ru T v : ℝ) : ℝ :=
  Ru * T / (v - b) - a / (v ^ 2 + 2 * b * v - b ^ 2)

/-- Definitional equality for `prPressure`. -/
theorem prPressure_def (a b Ru T v : ℝ) :
    prPressure a b Ru T v = Ru * T / (v - b) - a / (v ^ 2 + 2 * b * v - b ^ 2) := rfl

/-- In the ideal-gas limit ($a = 0, b = 0$, $v \ne 0$), `prPressure` reduces to $R_u T / v$. -/
theorem prPressure_zero_ab (Ru T : ℝ) {v : ℝ} (hv : v ≠ 0) :
    prPressure 0 0 Ru T v = Ru * T / v := by
  rw [prPressure_def]
  have hv1 : v - 0 ≠ 0 := by simpa only [sub_zero] using hv
  have hv2 : v ^ 2 + 2 * 0 * v - 0 ^ 2 ≠ 0 := by
    simpa only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero] using pow_ne_zero 2 hv
  field_simp [hv, hv1, hv2]
  ring

/-- Critical compressibility factor $Z_c = \frac{p_c M}{\rho_c R_u T_c}$. -/
@[expose]
noncomputable def compressibilityFactor (pc M ρc Ru Tc : ℝ) : ℝ :=
  (pc * M) / (ρc * Ru * Tc)

/-- Critical density $\rho_c = 226.55\,\mathrm{kg/m^3}$ of n-Dodecane from Table 3. -/
@[expose]
def dodecaneRhoC : ℝ := 226.55

/-- Critical temperature $T_c = 658.1\,\mathrm{K}$ of n-Dodecane from Table 3. -/
@[expose]
def dodecaneTc : ℝ := 658.1

/-- Molar mass $M = 0.1703\,\mathrm{kg/mol}$ of n-Dodecane from Table 3. -/
@[expose]
def dodecaneMolarMass : ℝ := 0.1703

/-- Printed Table 3 value $p_{c,\mathrm{print}} = 18.17\,\mathrm{MPa} = 1.817 \times 10^7\,
\mathrm{Pa}$ (a $10\times$ unit slip from $18.17\,\mathrm{bar}$). -/
@[expose]
def dodecanePcPrintedPa : ℝ := 18.17e6

/-- Physical critical pressure of n-Dodecane $p_c = 1.817\,\mathrm{MPa} = 18.17\,\mathrm{bar}
= 1.817 \times 10^6\,\mathrm{Pa}$. -/
@[expose]
def dodecanePcActualPa : ℝ := 1.817e6

/-- **Formalization Note Witness for Table 3 n-Dodecane $p_c$**: using the printed value
$p_c = 18.17\,\mathrm{MPa}$ yields a critical compressibility factor $Z_c > 2.4$ (unphysical for
any pure hydrocarbon, since all van der Waals / Peng–Robinson fluids satisfy $Z_c < 1$), whereas
$p_c = 1.817\,\mathrm{MPa}$ ($= 18.17\,\mathrm{bar}$) yields $Z_c \in (0.24, 0.26)$ in agreement
with standard n-Dodecane thermodynamics. -/
theorem dodecaneZc_printed_vs_actual :
    (2.4 : ℝ) < compressibilityFactor dodecanePcPrintedPa dodecaneMolarMass dodecaneRhoC
        universalGasConstant dodecaneTc ∧
      compressibilityFactor dodecanePcActualPa dodecaneMolarMass dodecaneRhoC
          universalGasConstant dodecaneTc < 0.26 ∧
      (0.24 : ℝ) < compressibilityFactor dodecanePcActualPa dodecaneMolarMass dodecaneRhoC
          universalGasConstant dodecaneTc := by
  norm_num [compressibilityFactor, dodecanePcPrintedPa, dodecanePcActualPa,
    dodecaneMolarMass, dodecaneRhoC, universalGasConstant, dodecaneTc]

/-- Under the actual critical pressure $p_c = 1.817\,\mathrm{MPa}$, the initial liquid molar
volume $v_l = M / \rho_l$ ($\rho_l = 539.94\,\mathrm{kg/m^3}$) strictly exceeds the
Peng–Robinson covolume $b$, keeping the EOS pressure denominator $v_l - b > 0$ and yielding
well-defined positive attraction denominator $v_l^2 + 2 b v_l - b^2 > 0$. -/
theorem dodecane_molarVolume_gt_covolume :
    let b := prCovolume universalGasConstant dodecaneTc dodecanePcActualPa
    let vL := dodecaneMolarMass / 539.94
    0 < b ∧ b < vL ∧ 0 < prPressure
      (prAttraction universalGasConstant dodecaneTc dodecanePcActualPa 0.576 dodecaneTc)
      b universalGasConstant dodecaneTc vL := by
  dsimp only
  have hb_pos : 0 < prCovolume universalGasConstant dodecaneTc dodecanePcActualPa := by
    norm_num [prCovolume, universalGasConstant, dodecaneTc, dodecanePcActualPa]
  have hbv : prCovolume universalGasConstant dodecaneTc dodecanePcActualPa <
      dodecaneMolarMass / 539.94 := by
    norm_num [prCovolume, universalGasConstant, dodecaneTc, dodecanePcActualPa, dodecaneMolarMass]
  have hp_pos : 0 < prPressure
      (prAttraction universalGasConstant dodecaneTc dodecanePcActualPa 0.576 dodecaneTc)
      (prCovolume universalGasConstant dodecaneTc dodecanePcActualPa)
      universalGasConstant dodecaneTc (dodecaneMolarMass / 539.94) := by
    rw [prAttraction_at_critical _ _ _ _ (by norm_num [dodecaneTc]), prPressure_def]
    norm_num [prCovolume, universalGasConstant, dodecaneTc, dodecanePcActualPa, dodecaneMolarMass]
  exact ⟨hb_pos, hbv, hp_pos⟩

/-- **Bridge to `PhaseTransition.lean` (`nagayamaSigmaC`)**: for the n-Dodecane shock-tube
initial states $\rho_l = 539.94$, $\rho_v = 4.3830$, and critical density $\rho_c = 226.55$,
the free volumes satisfy $0 < \nu_l < \nu_v$ so the repaired Nagayama condensation coefficient
`nagayamaSigmaC (freeVolume 539.94 226.55) (freeVolume 4.3830 226.55)` lies strictly in $(0, 1)$,
whereas the literal printed formula `printedNagayamaSigmaC` exceeds $1$. -/
theorem dodecane_nagayama_subcritical :
    let νL := freeVolume 539.94 dodecaneRhoC
    let νV := freeVolume 4.3830 dodecaneRhoC
    (0 < νL ∧ νL < νV) ∧
      nagayamaSigmaC νL νV ∈ Set.Ioo (0 : ℝ) 1 ∧
      1 < printedNagayamaSigmaC νL νV := by
  dsimp only
  have hL : 0 < freeVolume 539.94 dodecaneRhoC := by
    rw [freeVolume_def]
    norm_num [dodecaneRhoC]
  have hLV : freeVolume 539.94 dodecaneRhoC < freeVolume 4.3830 dodecaneRhoC := by
    rw [freeVolume_def, freeVolume_def]
    norm_num [dodecaneRhoC]
  exact ⟨⟨hL, hLV⟩, nagayamaSigmaC_mem_Ioo hL hLV, one_lt_printedNagayamaSigmaC hL hLV⟩

end DodecaneShockTube

/-! ### Section 4.5: 2D Shock–Droplet Interaction, Weber Number & Normal-Shock Mismatch -/

section ShockDroplet2D

/-- Aerodynamic Weber number $\mathrm{We} = \frac{\rho u^2 D}{\sigma}$. -/
@[expose]
noncomputable def weberNumber (ρ u D σ : ℝ) : ℝ := ρ * u ^ 2 * D / σ

/-- Definitional equality for `weberNumber`. -/
theorem weberNumber_def (ρ u D σ : ℝ) :
    weberNumber ρ u D σ = ρ * u ^ 2 * D / σ := rfl

/-- Effective DOFs per bubble diameter in the Section 4.5 shock–droplet discretization:
the domain $[-2.5, 7.5]\,\mathrm{mm} \times [-5.0, 5.0]\,\mathrm{mm}$ has width $10\,\mathrm{mm}$
with $240$ DG elements ($24$ elements/mm), a droplet diameter of $2r = 2\,\mathrm{mm}$ spans
$48$ DG elements, and with $N_{\mathrm{FV}} = 9$ subcells per DG element this yields
$48 \times 9 = 432$ effective subcell DOFs per diameter. -/
@[expose]
def dropletEffectiveDofsPerDiam : ℕ := 240 / 10 * 2 * 9

/-- Exact arithmetic verification of the paper's `432` DOFs per diameter figure. -/
theorem dropletEffectiveDofsPerDiam_eq : dropletEffectiveDofsPerDiam = 432 := rfl

/-- **Weber Number Check (Section 4.5)**: with post-shock vapor density
$\rho_{v_s} = 9.696\,\mathrm{kg/m^3}$, post-shock velocity $u_{v_s} = 108.87\,\mathrm{m/s}$,
droplet diameter $D = 2 r = 0.002\,\mathrm{m}$, and surface tension
$\sigma = 0.009\,\mathrm{N/m}$, the Weber number lies in $(25538, 25539)$ and differs from the
printed value $25549$. -/
theorem shockDropletWeber_check :
    let We := weberNumber 9.696 108.87 0.002 0.009
    (25538 : ℝ) < We ∧ We < 25539 ∧ We ≠ 25549 := by
  dsimp only
  norm_num [weberNumber]

/-- Steady normal-shock Rankine–Hugoniot mechanical invariant residual
$(\rho_2 - \rho_1)(p_2 - p_1) - \rho_1 \rho_2 (u_2 - u_1)^2$, which vanishes identically for
any exact steady planar shock jumping between $(\rho_1, u_1, p_1)$ and $(\rho_2, u_2, p_2)$
(independently of shock speed). -/
@[expose]
def normalShockRHResidual (ρ₁ u₁ p₁ ρ₂ u₂ p₂ : ℝ) : ℝ :=
  (ρ₂ - ρ₁) * (p₂ - p₁) - ρ₁ * ρ₂ * (u₂ - u₁) ^ 2

/-- Proof that the steady planar Rankine–Hugoniot mass and momentum jump equations
$\rho_1 (u_1 - S) = \rho_2 (u_2 - S) = \dot{m}$ and
$\rho_1 (u_1 - S)^2 + p_1 = \rho_2 (u_2 - S)^2 + p_2$ with $\rho_1 \rho_2 \ne 0$ imply
`normalShockRHResidual ρ₁ u₁ p₁ ρ₂ u₂ p₂ = 0`. -/
theorem normalShockRHResidual_eq_zero_of_RH {ρ₁ u₁ p₁ ρ₂ u₂ p₂ S : ℝ}
    (hρ₁ : ρ₁ ≠ 0) (hρ₂ : ρ₂ ≠ 0)
    (hmass : ρ₁ * (u₁ - S) = ρ₂ * (u₂ - S))
    (hmom : ρ₁ * (u₁ - S) ^ 2 + p₁ = ρ₂ * (u₂ - S) ^ 2 + p₂) :
    normalShockRHResidual ρ₁ u₁ p₁ ρ₂ u₂ p₂ = 0 := by
  rw [normalShockRHResidual]
  have hdu : ρ₁ * ρ₂ * (u₂ - u₁) = (ρ₁ - ρ₂) * (ρ₁ * (u₁ - S)) := by
    linear_combination -ρ₁ * hmass
  have hdp : p₂ - p₁ = ρ₁ * (u₁ - S) ^ 2 - ρ₂ * (u₂ - S) ^ 2 := by
    linear_combination -hmom
  have hmom2 : ρ₁ * ρ₂ * (p₂ - p₁) = (ρ₂ - ρ₁) * (ρ₁ * (u₁ - S)) ^ 2 := by
    have hsq1 : ρ₁ * (u₁ - S) ^ 2 = (ρ₁ * (u₁ - S)) ^ 2 / ρ₁ := by
      field_simp [hρ₁]
    have hsq2 : ρ₂ * (u₂ - S) ^ 2 = (ρ₂ * (u₂ - S)) ^ 2 / ρ₂ := by
      field_simp [hρ₂]
    rw [hdp, hsq1, hsq2, ← hmass]
    field_simp [hρ₁, hρ₂]
  have hmul : ρ₁ * ρ₂ * ((ρ₂ - ρ₁) * (p₂ - p₁) - ρ₁ * ρ₂ * (u₂ - u₁) ^ 2) = 0 := by
    have hr : ρ₁ * ρ₂ * ((ρ₂ - ρ₁) * (p₂ - p₁) - ρ₁ * ρ₂ * (u₂ - u₁) ^ 2) =
        (ρ₂ - ρ₁) * (ρ₁ * ρ₂ * (p₂ - p₁)) - (ρ₁ * ρ₂ * (u₂ - u₁)) ^ 2 := by ring
    rw [hr, hmom2, hdu]
    ring
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hρ₁ hρ₂)

/-- **Formalization Note Witness for Table 5 Normal-Shock State**: the printed pre-shock state
$(\rho_1, u_1, p_1) = (4.383\,\mathrm{kg/m^3}, 0, 0.10\,\mathrm{MPa})$ and post-shock state
$(\rho_2, u_2, p_2) = (9.696\,\mathrm{kg/m^3}, 108.87\,\mathrm{m/s}, 0.227\,\mathrm{MPa})$
fail the normal-shock Rankine–Hugoniot invariant by over $1.71 \times 10^5\,\mathrm{kg^2 /
(m^4 s^2)}$ ($674751 \ne 503709.94\dots$). -/
theorem normalShockRHResidual_table_mismatch :
    (1.71e5 : ℝ) < normalShockRHResidual 4.383 0 0.10e6 9.696 108.87 0.227e6 ∧
      normalShockRHResidual 4.383 0 0.10e6 9.696 108.87 0.227e6 ≠ 0 := by
  have hpos : (1.71e5 : ℝ) < normalShockRHResidual 4.383 0 0.10e6 9.696 108.87 0.227e6 := by
    norm_num [normalShockRHResidual]
  exact ⟨hpos, ne_of_gt (lt_trans (by norm_num) hpos)⟩

end ShockDroplet2D

end Papers.arxiv_2403_01847
