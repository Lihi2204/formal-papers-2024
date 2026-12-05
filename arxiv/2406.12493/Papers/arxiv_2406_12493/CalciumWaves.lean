module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.EulerLagrange

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Application to Stochastic Calcium Waves

Formalization of Section 3 of Barbet, MacLaurin, and Silverstein (`arXiv:2406.12493v1`):

1. **Two-compartment PDMP model of stochastic calcium dynamics (`CalciumParams`,
   `calciumPdmpSystem`)**: cytosolic calcium $u_1$, endoplasmic reticulum (ER) calcium $u_2$,
   open-channel fraction $x(t)$, SERCA pump $J_{\mathrm{serca}}(u_1) = V_s u_1^2 / (K_s^2 + u_1^2)$,
   leak flux $J_{\mathrm{leak}}(u_1, u_2) = k_{\mathrm{leak}}(u_2 - u_1)$, channel gating
   intensities $\lambda_1(u, x) = \alpha_{-1} x$ ($1 \to 0$) and
   $\lambda_2(u, x) = \alpha_1 u_1 (1 - x)$ ($0 \to 1$), instantiation as a `PdmpSystem 2 1 2`
   (`calciumPdmpSystem`), and biophysical parameter witness `standardCalciumParams`.
2. **Conservation law and steady-state analysis**: exact invariance $\frac{d}{dt}(\gamma u_1 + u_2)
   = 0$ (`calcium_conservation_law`), existence of a steady state $(x^*, u_1^*, u_2^*)$ in the
   large-$N$ mean-field limit (`exists_calcium_steadyState`), and uniqueness in the monotone
   regime (`unique_calcium_steadyState`, `existsUnique_calcium_steadyState`,
   `exists_calciumParams_unique_steadyState`).
3. **Closed-form contracted Lagrangian and Euler-Lagrange derivatives**: unique positive root
   $\dot{z}_1 = (-\dot{x} + \sqrt{\dot{x}^2 + 4\lambda_1\lambda_2}) / 2$ of the quadratic
   $\dot{z}_1(\dot{x} + \dot{z}_1) = \lambda_1 \lambda_2$, exact attainment of the contracted
   Lagrangian $\hat{L}(\dot{x}, x, u)$ (`calciumContractedLagrangian_eq_inf`) and bridge to
   `contractedLagrangian (calciumPdmpSystem p)` (`contractedLagrangian_calciumPdmpSystem`), first
   derivatives $\partial_{\dot{x}} \dot{z}_1$ and $\partial_{\dot{x}} \hat{L}$, and second-order
   and mixed partial derivatives (`hasDerivAt_deriv_calciumContractedLagrangian_vel`,
   `hasDerivAt_deriv_calciumContractedLagrangian_param`, repairing the extra $\lambda_1$ factor in
   the printed second derivative formula).
4. **Optimal first-hitting-time trajectory boundary value problem**: admissible path family
   `CalciumOptimalAdmissible`, reduced shooting BVP `CalciumShootingBVP` with full Euler-Lagrange
   ODEs for $x, \eta^1, \eta^2$, derivation from `ReducedEulerLagrangeSystem`
   (`calciumShootingBVP_of_reducedEulerLagrangeSystem`), and non-degenerate steady-state witness
   (`exists_nonvacuous_calciumShootingBVP`).

## Main declarations

- `CalciumParams`, `standardCalciumParams`, `sercaFlux`, `leakFlux`, `calciumDrift₁`,
  `calciumDrift₂`, `calciumRate₁`, `calciumRate₂`, `calciumPdmpSystem`
- `calcium_drift_conservation`, `calcium_conservation_law`, `IsCalciumSteadyState`,
  `exists_calcium_steadyState`, `unique_calcium_steadyState`, `existsUnique_calcium_steadyState`,
  `exists_calciumParams_unique_steadyState`
- `calciumOptimalFluxOne`, `calciumOptimalFluxOne_pos`, `calciumOptimalFluxOne_quadratic`,
  `calciumContractedLagrangian`, `calciumContractedLagrangian_eq_inf`,
  `contractedLagrangian_calciumPdmpSystem`
- `hasDerivAt_calciumOptimalFluxOne`, `hasDerivAt_calciumContractedLagrangian_vel`,
  `hasDerivAt_deriv_calciumOptimalFluxOne`,
  `hasDerivAt_deriv_calciumContractedLagrangian_vel`,
  `calciumContractedLagrangian_mixed_partial_eq`,
  `hasDerivAt_deriv_calciumContractedLagrangian_param`
- `CalciumOptimalAdmissible`, `CalciumShootingBVP`,
  `calciumShootingBVP_of_reducedEulerLagrangeSystem`,
  `exists_nonvacuous_calciumShootingBVP`

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`):
  - Section 3.1 (`\label{eq: ODE 1 restated}`–`\label{eq: ODE 4}`): `CalciumParams`,
    `sercaFlux`, `leakFlux`, `calciumDrift₁`, `calciumDrift₂`, `calciumRate₁`, `calciumRate₂`,
    `calciumPdmpSystem`, `calcium_conservation_law`.
  - Section 3.1.1: `IsCalciumSteadyState`,
    `exists_calcium_steadyState`, `unique_calcium_steadyState`,
    `existsUnique_calcium_steadyState`, `exists_calciumParams_unique_steadyState`.
  - Section 3.1.2 (`\label{eq: tilde L first}`–`\label{eq: dot z1 x}` and second derivatives):
    `calciumOptimalFluxOne`, `calciumContractedLagrangian`,
    `calciumContractedLagrangian_eq_inf`, `contractedLagrangian_calciumPdmpSystem`,
    `hasDerivAt_calciumOptimalFluxOne`, `hasDerivAt_calciumContractedLagrangian_vel`,
    `hasDerivAt_deriv_calciumOptimalFluxOne`,
    `hasDerivAt_deriv_calciumContractedLagrangian_vel`,
    `calciumContractedLagrangian_mixed_partial_eq`,
    `hasDerivAt_deriv_calciumContractedLagrangian_param`.
  - Section 3.1.3 (`\label{eq: x T constraint}`–`\label{eq: eta constraint 2}`):
    `CalciumOptimalAdmissible`, `CalciumShootingBVP`,
    `calciumShootingBVP_of_reducedEulerLagrangeSystem`,
    `exists_nonvacuous_calciumShootingBVP`.

## Formalization notes

- In Section 3.1.2, the printed second derivative $\partial^2 \hat{L} / \partial \dot{x}^2$
  contained an extra numerator factor $\lambda_1(x, u)$ in its second term;
  `hasDerivAt_deriv_calciumContractedLagrangian_vel` proves the exact derivative
  $(\dot{x} + \dot{z}_1)^{-1}(1 + \partial_{\dot{x}} \dot{z}_1) = (2\dot{z}_1 + \dot{x})^{-1}$
  (see `Papers/arxiv_2406_12493/README.md`, `## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal BigOperators Interval

namespace Papers.arxiv_2406_12493

/-! ### 1. Parameters, Fluxes, PDMP Instantiation, and Conservation Law (Section 3.1) -/

/-- Biophysical parameters and conserved total calcium for the two-compartment stochastic calcium
channel model of Section 3.1. -/
structure CalciumParams where
  /-- Channel calcium conductance rate $k_f > 0$. -/
  k_f : ℝ
  /-- ER-to-cytosol volume ratio $\gamma > 0$. -/
  gamma : ℝ
  /-- Maximal SERCA pump velocity $V_s > 0$. -/
  V_s : ℝ
  /-- SERCA half-saturation constant $K_s > 0$. -/
  K_s : ℝ
  /-- Passive ER leak rate $k_{\mathrm{leak}} > 0$. -/
  k_leak : ℝ
  /-- Calcium-dependent channel opening rate constant $\alpha_1 > 0$. -/
  alpha_pos : ℝ
  /-- Spontaneous channel closing rate constant $\alpha_{-1} > 0$. -/
  alpha_neg : ℝ
  /-- Total conserved calcium $C_0 = \gamma u_1(0) + u_2(0) > 0$. -/
  totalCalcium : ℝ
  /-- Initial open-channel fraction $x_0 \in [0, 1]$. -/
  initOpen : ℝ
  /-- Initial cytosolic calcium concentration $u_{1,0} \ge 0$. -/
  initCyto : ℝ
  /-- Initial ER calcium concentration $u_{2,0} \ge 0$. -/
  initER : ℝ
  k_f_pos : 0 < k_f
  gamma_pos : 0 < gamma
  V_s_pos : 0 < V_s
  K_s_pos : 0 < K_s
  k_leak_pos : 0 < k_leak
  alpha_pos_pos : 0 < alpha_pos
  alpha_neg_pos : 0 < alpha_neg
  totalCalcium_pos : 0 < totalCalcium
  initOpen_nonneg : 0 ≤ initOpen
  initOpen_le_one : initOpen ≤ 1
  initCyto_nonneg : 0 ≤ initCyto
  initER_nonneg : 0 ≤ initER
  init_conservation : gamma * initCyto + initER = totalCalcium

/-- Non-vacuity biophysical witness for `CalciumParams` using standard Dupont–Keizer parameters. -/
def standardCalciumParams : CalciumParams :=
  { k_f := 111 / 100, gamma := 11 / 2, V_s := 9 / 10, K_s := 1 / 10, k_leak := 1 / 50,
    alpha_pos := 80, alpha_neg := 52, totalCalcium := 2, initOpen := 1 / 2, initCyto := 1 / 10,
    initER := 29 / 20, k_f_pos := by norm_num, gamma_pos := by norm_num, V_s_pos := by norm_num,
    K_s_pos := by norm_num, k_leak_pos := by norm_num, alpha_pos_pos := by norm_num,
    alpha_neg_pos := by norm_num, totalCalcium_pos := by norm_num, initOpen_nonneg := by norm_num,
    initOpen_le_one := by norm_num, initCyto_nonneg := by norm_num, initER_nonneg := by norm_num,
    init_conservation := by norm_num }

/-- SERCA pump flux $J_{\mathrm{serca}}(u_1) = \frac{V_s u_1^2}{K_s^2 + u_1^2}$. -/
def sercaFlux (p : CalciumParams) (u₁ : ℝ) : ℝ :=
  p.V_s * u₁ ^ 2 / (p.K_s ^ 2 + u₁ ^ 2)

/-- Nonnegativity of `sercaFlux`. -/
theorem sercaFlux_nonneg (p : CalciumParams) (u₁ : ℝ) : 0 ≤ sercaFlux p u₁ := by
  rw [sercaFlux]; positivity [p.V_s_pos, p.K_s_pos]

/-- Upper bound `sercaFlux p u₁ ≤ p.V_s`. -/
theorem sercaFlux_le_V_s (p : CalciumParams) (u₁ : ℝ) : sercaFlux p u₁ ≤ p.V_s := by
  rw [sercaFlux, div_le_iff₀ (by positivity [p.K_s_pos])]; nlinarith [p.V_s_pos, sq_nonneg p.K_s]

/-- Monotonicity of `sercaFlux` on $[0, \infty)$. -/
theorem sercaFlux_mono {p : CalciumParams} {u₁ v₁ : ℝ} (hu : 0 ≤ u₁) (huv : u₁ ≤ v₁) :
    sercaFlux p u₁ ≤ sercaFlux p v₁ := by
  rw [sercaFlux, sercaFlux]
  have hden1 : 0 < p.K_s ^ 2 + u₁ ^ 2 := by positivity [p.K_s_pos]
  have hden2 : 0 < p.K_s ^ 2 + v₁ ^ 2 := by positivity [p.K_s_pos]
  rw [div_le_div_iff₀ hden1 hden2]
  have hpos : 0 ≤ p.V_s * p.K_s ^ 2 * (v₁ ^ 2 - u₁ ^ 2) :=
    mul_nonneg (mul_nonneg p.V_s_pos.le (sq_nonneg p.K_s)) (by nlinarith)
  linarith [show p.V_s * v₁ ^ 2 * (p.K_s ^ 2 + u₁ ^ 2) - p.V_s * u₁ ^ 2 * (p.K_s ^ 2 + v₁ ^ 2) =
    p.V_s * p.K_s ^ 2 * (v₁ ^ 2 - u₁ ^ 2) by ring]

/-- Lipschitz bound for `sercaFlux` on $[0, B]$. -/
theorem sercaFlux_lip_on {p : CalciumParams} {B u₁ v₁ : ℝ}
    (hu0 : 0 ≤ u₁) (huB : u₁ ≤ B) (hv0 : 0 ≤ v₁) (hvB : v₁ ≤ B) :
    |sercaFlux p u₁ - sercaFlux p v₁| ≤ (2 * p.V_s * B / p.K_s ^ 2) * |u₁ - v₁| := by
  rw [sercaFlux, sercaFlux]
  have hden1 : 0 < p.K_s ^ 2 + u₁ ^ 2 := by positivity [p.K_s_pos]
  have hden2 : 0 < p.K_s ^ 2 + v₁ ^ 2 := by positivity [p.K_s_pos]
  rw [show p.V_s * u₁ ^ 2 / (p.K_s ^ 2 + u₁ ^ 2) - p.V_s * v₁ ^ 2 / (p.K_s ^ 2 + v₁ ^ 2) =
      (p.V_s * p.K_s ^ 2 * (u₁ + v₁) * (u₁ - v₁)) /
        ((p.K_s ^ 2 + u₁ ^ 2) * (p.K_s ^ 2 + v₁ ^ 2)) by field_simp [hden1.ne', hden2.ne']; ring,
    abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos p.V_s_pos,
    abs_of_pos (sq_pos_of_pos p.K_s_pos), abs_of_nonneg (by linarith),
    abs_of_pos (mul_pos hden1 hden2)]
  have hden_ge : p.K_s ^ 4 ≤ (p.K_s ^ 2 + u₁ ^ 2) * (p.K_s ^ 2 + v₁ ^ 2) := by
    have hnn : 0 ≤ p.K_s ^ 2 * (u₁ ^ 2 + v₁ ^ 2) + u₁ ^ 2 * v₁ ^ 2 := by positivity
    linarith [show (p.K_s ^ 2 + u₁ ^ 2) * (p.K_s ^ 2 + v₁ ^ 2) - p.K_s ^ 4 =
      p.K_s ^ 2 * (u₁ ^ 2 + v₁ ^ 2) + u₁ ^ 2 * v₁ ^ 2 by ring]
  have hnum_le : p.V_s * p.K_s ^ 2 * (u₁ + v₁) * |u₁ - v₁| ≤
      2 * p.V_s * p.K_s ^ 2 * B * |u₁ - v₁| := by
    have h1 : p.V_s * p.K_s ^ 2 * (u₁ + v₁) ≤ 2 * p.V_s * p.K_s ^ 2 * B := by
      have := mul_le_mul_of_nonneg_left (show u₁ + v₁ ≤ 2 * B by linarith)
        (mul_nonneg p.V_s_pos.le (sq_nonneg p.K_s))
      linarith
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hB_nn : 0 ≤ B := hu0.trans huB
  calc _ ≤ (2 * p.V_s * p.K_s ^ 2 * B * |u₁ - v₁|) / p.K_s ^ 4 :=
        div_le_div₀ (by positivity [p.V_s_pos, p.K_s_pos, hB_nn]) hnum_le
          (pow_pos p.K_s_pos 4) hden_ge
    _ = (2 * p.V_s * B / p.K_s ^ 2) * |u₁ - v₁| := by field_simp [p.K_s_pos.ne']

/-- Passive ER leak flux $J_{\mathrm{leak}}(u_1, u_2) = k_{\mathrm{leak}}(u_2 - u_1)$. -/
def leakFlux (p : CalciumParams) (u₁ u₂ : ℝ) : ℝ :=
  p.k_leak * (u₂ - u₁)

/-- Cytosolic calcium ODE drift $A^1(u, x) = k_f x (u_2 - u_1) - J_{\mathrm{serca}}(u_1) +
J_{\mathrm{leak}}(u_1, u_2)$. -/
def calciumDrift₁ (p : CalciumParams) (u₁ u₂ x : ℝ) : ℝ :=
  p.k_f * x * (u₂ - u₁) - sercaFlux p u₁ + leakFlux p u₁ u₂

/-- Endoplasmic reticulum calcium ODE drift
$A^2(u, x) = \gamma J_{\mathrm{serca}}(u_1) - \gamma k_f x (u_2 - u_1) -
\gamma J_{\mathrm{leak}}(u_1, u_2)$. -/
def calciumDrift₂ (p : CalciumParams) (u₁ u₂ x : ℝ) : ℝ :=
  p.gamma * sercaFlux p u₁ - p.gamma * p.k_f * x * (u₂ - u₁) - p.gamma * leakFlux p u₁ u₂

/-- Exact algebraic conservation identity $\gamma A^1(u, x) + A^2(u, x) = 0$. -/
theorem calcium_drift_conservation (p : CalciumParams) (u₁ u₂ x : ℝ) :
    p.gamma * calciumDrift₁ p u₁ u₂ x + calciumDrift₂ p u₁ u₂ x = 0 := by
  dsimp only [calciumDrift₁, calciumDrift₂]
  ring

/-- Channel closing transition rate $\lambda_1(x) = \alpha_{-1} x$
(stoichiometry $\zeta_1 = -1$). -/
def calciumRate₁ (p : CalciumParams) (x : ℝ) : ℝ :=
  p.alpha_neg * x

/-- Channel opening transition rate $\lambda_2(u_1, x) = \alpha_1 u_1 (1 - x)$
(stoichiometry $\zeta_2 = 1$). -/
def calciumRate₂ (p : CalciumParams) (u₁ x : ℝ) : ℝ :=
  p.alpha_pos * u₁ * (1 - x)

/-- Box projection onto $[a, b]$ used to extend the physical calcium rates and drifts smoothly
outside the invariant state box. -/
def calciumBoxClamp (a b y : ℝ) : ℝ := max a (min b y)

private lemma calciumBoxClamp_mem {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    a ≤ calciumBoxClamp a b y ∧ calciumBoxClamp a b y ≤ b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma calciumBoxClamp_eq_self {a b y : ℝ} (ha : a ≤ y) (hb : y ≤ b) :
    calciumBoxClamp a b y = y := by
  rw [calciumBoxClamp, min_eq_right hb, max_eq_right ha]

private lemma abs_calciumBoxClamp_sub_le (a b y₁ y₂ : ℝ) :
    |calciumBoxClamp a b y₁ - calciumBoxClamp a b y₂| ≤ |y₁ - y₂| := by
  have hmin : |min b y₁ - min b y₂| ≤ |y₁ - y₂| := by
    have h1 : ∀ y : ℝ, min b y = -max (-y) (-b) := fun y ↦ by
      rcases le_total b y with h | h
      · rw [min_eq_left h, max_eq_right (neg_le_neg h), neg_neg]
      · rw [min_eq_right h, max_eq_left (neg_le_neg h), neg_neg]
    rw [h1 y₁, h1 y₂, show -max (-y₁) (-b) - -max (-y₂) (-b) =
        -(max (-y₁) (-b) - max (-y₂) (-b)) by ring, abs_neg]
    have h := abs_max_sub_max_le_abs (-y₁) (-y₂) (-b)
    rwa [show -y₁ - -y₂ = -(y₁ - y₂) by ring, abs_neg] at h
  have hmax := abs_max_sub_max_le_abs (min b y₁) (min b y₂) a
  rw [calciumBoxClamp, calciumBoxClamp, max_comm a (min b y₁), max_comm a (min b y₂)]
  exact hmax.trans hmin

/-- Physical state-space box radius $B_u = C_0 + C_0 / \gamma + 1$ containing all nonnegative
calcium states satisfying $\gamma u_1 + u_2 = C_0$. -/
def calciumStateBoxBound (p : CalciumParams) : ℝ :=
  p.totalCalcium + p.totalCalcium / p.gamma + 1

theorem calciumStateBoxBound_pos (p : CalciumParams) : 0 < calciumStateBoxBound p := by
  dsimp only [calciumStateBoxBound]; positivity [p.totalCalcium_pos, p.gamma_pos]

/-- Global linear-growth constant for `calciumPdmpSystem p`. -/
def calciumGrowthBound (p : CalciumParams) : ℝ :=
  let B := calciumStateBoxBound p
  (1 + p.gamma) * (p.k_f * B + p.V_s + p.k_leak * B) + 1

theorem calciumGrowthBound_pos (p : CalciumParams) : 0 < calciumGrowthBound p := by
  dsimp only [calciumGrowthBound]
  positivity [p.gamma_pos, p.k_f_pos, p.V_s_pos, p.k_leak_pos, calciumStateBoxBound_pos p]

/-- Global Lipschitz constant for `calciumPdmpSystem p`. -/
def calciumLipschitzConst (p : CalciumParams) : ℝ :=
  let B := calciumStateBoxBound p
  (1 + p.gamma) *
    (p.alpha_neg + p.alpha_pos * (B + 1) + p.k_f * (B + 1) +
      2 * p.V_s * B / p.K_s ^ 2 + 2 * p.k_leak) + 1

theorem calciumLipschitzConst_pos (p : CalciumParams) : 0 < calciumLipschitzConst p := by
  dsimp only [calciumLipschitzConst]
  positivity [p.gamma_pos, p.alpha_neg_pos, p.alpha_pos_pos, p.k_f_pos, p.V_s_pos, p.K_s_pos,
    p.k_leak_pos, calciumStateBoxBound_pos p]

/-- Instantiation of the two-compartment stochastic calcium channel model of Section 3.1 as a
`PdmpSystem 2 1 2` ($M = 2$ reactions with stoichiometries $\zeta_1 = -1$ and $\zeta_2 = +1$,
$d = 1$ open-channel fraction $x$, and $m = 2$ slow calcium concentrations $(u_1, u_2)$). -/
def calciumPdmpSystem (p : CalciumParams) : PdmpSystem 2 1 2 where
  stoich α _ := if α = 0 then -1 else 1
  rate α x u :=
    let xc := calciumBoxClamp 0 1 (x 0)
    let u₁c := calciumBoxClamp 0 (calciumStateBoxBound p) (u 0)
    if α = 0 then calciumRate₁ p xc else calciumRate₂ p u₁c xc
  drift u x j :=
    let B := calciumStateBoxBound p; let xc := calciumBoxClamp 0 1 (x 0)
    let u₁c := calciumBoxClamp 0 B (u 0); let u₂c := calciumBoxClamp 0 B (u 1)
    if j = 0 then calciumDrift₁ p u₁c u₂c xc else calciumDrift₂ p u₁c u₂c xc
  initConc _ := p.initOpen
  initSlow j := if j = 0 then p.initCyto else p.initER
  rateBound := p.alpha_neg + p.alpha_pos * calciumStateBoxBound p + 1
  growthBound := calciumGrowthBound p
  lipschitzConst := calciumLipschitzConst p
  rateBound_pos := by positivity [p.alpha_neg_pos, p.alpha_pos_pos, calciumStateBoxBound_pos p]
  growthBound_pos := calciumGrowthBound_pos p
  lipschitzConst_nonneg := (calciumLipschitzConst_pos p).le
  rate_nonneg α x u := by
    dsimp only; have hx := calciumBoxClamp_mem zero_le_one (x 0)
    have hu := calciumBoxClamp_mem (calciumStateBoxBound_pos p).le (u 0)
    split_ifs
    · exact mul_nonneg p.alpha_neg_pos.le hx.1
    · exact mul_nonneg (mul_nonneg p.alpha_pos_pos.le hu.1) (sub_nonneg.mpr hx.2)
  rate_le α x u := by
    dsimp only
    have hx := calciumBoxClamp_mem zero_le_one (x 0)
    have hu := calciumBoxClamp_mem (calciumStateBoxBound_pos p).le (u 0)
    have h1 : calciumRate₁ p (calciumBoxClamp 0 1 (x 0)) ≤ p.alpha_neg := by
      rw [calciumRate₁]; nlinarith [p.alpha_neg_pos]
    have h2 : calciumRate₂ p (calciumBoxClamp 0 (calciumStateBoxBound p) (u 0))
        (calciumBoxClamp 0 1 (x 0)) ≤ p.alpha_pos * calciumStateBoxBound p := by
      rw [calciumRate₂]
      have := mul_le_mul_of_nonneg_left hu.2 p.alpha_pos_pos.le
      nlinarith [mul_nonneg p.alpha_pos_pos.le hu.1, sub_nonneg.mpr hx.2]
    split_ifs <;> linarith [mul_nonneg p.alpha_pos_pos.le (calciumStateBoxBound_pos p).le,
      p.alpha_neg_pos]
  drift_growth u x := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (calciumGrowthBound_pos p).le (by positivity))]
    intro j
    rw [Real.norm_eq_abs]
    let B := calciumStateBoxBound p
    let xc := calciumBoxClamp 0 1 (x 0)
    let u₁c := calciumBoxClamp 0 B (u 0); let u₂c := calciumBoxClamp 0 B (u 1)
    have hx := calciumBoxClamp_mem zero_le_one (x 0)
    have hu₁ := calciumBoxClamp_mem (calciumStateBoxBound_pos p).le (u 0)
    have hu₂ := calciumBoxClamp_mem (calciumStateBoxBound_pos p).le (u 1)
    have hdiff_abs : |u₂c - u₁c| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
    have hd1_abs : |calciumDrift₁ p u₁c u₂c xc| ≤ p.k_f * B + p.V_s + p.k_leak * B := by
      dsimp only [calciumDrift₁, leakFlux]
      have hterm1 : |p.k_f * xc * (u₂c - u₁c)| ≤ p.k_f * B := by
        rw [abs_mul, abs_mul, abs_of_pos p.k_f_pos, abs_of_nonneg hx.1, mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hx.2, abs_nonneg (u₂c - u₁c)]) p.k_f_pos.le
      have hterm2 : |sercaFlux p u₁c| ≤ p.V_s := by
        rw [abs_of_nonneg (sercaFlux_nonneg p u₁c)]; exact sercaFlux_le_V_s p u₁c
      have hterm3 : |p.k_leak * (u₂c - u₁c)| ≤ p.k_leak * B := by
        rw [abs_mul, abs_of_pos p.k_leak_pos]
        exact mul_le_mul_of_nonneg_left hdiff_abs p.k_leak_pos.le
      linarith [abs_add_le (p.k_f * xc * (u₂c - u₁c) - sercaFlux p u₁c) (p.k_leak * (u₂c - u₁c)),
        abs_sub (p.k_f * xc * (u₂c - u₁c)) (sercaFlux p u₁c)]
    have hd2_abs : |calciumDrift₂ p u₁c u₂c xc| ≤
        p.gamma * (p.k_f * B + p.V_s + p.k_leak * B) := by
      have heq : calciumDrift₂ p u₁c u₂c xc = -p.gamma * calciumDrift₁ p u₁c u₂c xc := by
        linarith [calcium_drift_conservation p u₁c u₂c xc]
      rw [heq, abs_mul, abs_neg, abs_of_pos p.gamma_pos]
      exact mul_le_mul_of_nonneg_left hd1_abs p.gamma_pos.le
    have hin : 0 ≤ p.k_f * B + p.V_s + p.k_leak * B := by
      positivity [p.k_f_pos, p.V_s_pos, p.k_leak_pos, calciumStateBoxBound_pos p]
    have hgb_ge1 : p.k_f * B + p.V_s + p.k_leak * B ≤ calciumGrowthBound p := by
      dsimp only [calciumGrowthBound, B] at hin ⊢; nlinarith [p.gamma_pos]
    have hgb_ge2 : p.gamma * (p.k_f * B + p.V_s + p.k_leak * B) ≤ calciumGrowthBound p := by
      dsimp only [calciumGrowthBound, B] at hin ⊢; nlinarith [p.gamma_pos]
    have hmul_ge : calciumGrowthBound p ≤ calciumGrowthBound p * (1 + ‖u‖ + ‖x‖) := by
      nlinarith [calciumGrowthBound_pos p, norm_nonneg u, norm_nonneg x]
    change |if j = 0 then calciumDrift₁ p u₁c u₂c xc else calciumDrift₂ p u₁c u₂c xc| ≤
      calciumGrowthBound p * (1 + ‖u‖ + ‖x‖)
    split_ifs <;> linarith
  drift_lipschitz u₁ x₁ u₂ x₂ := by
    have hnorm_sum : 0 ≤ ‖u₁ - u₂‖ + ‖x₁ - x₂‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (calciumLipschitzConst_pos p).le hnorm_sum)]
    intro j
    rw [Pi.sub_apply, Real.norm_eq_abs]
    let B := calciumStateBoxBound p
    let xa := calciumBoxClamp 0 1 (x₁ 0); let xb := calciumBoxClamp 0 1 (x₂ 0)
    let u₁a := calciumBoxClamp 0 B (u₁ 0); let u₁b := calciumBoxClamp 0 B (u₂ 0)
    let u₂a := calciumBoxClamp 0 B (u₁ 1); let u₂b := calciumBoxClamp 0 B (u₂ 1)
    have hxb := calciumBoxClamp_mem zero_le_one (x₂ 0)
    have hu₁a := calciumBoxClamp_mem (calciumStateBoxBound_pos p).le (u₁ 0)
    have hu₁b := calciumBoxClamp_mem (calciumStateBoxBound_pos p).le (u₂ 0)
    have hu₂a := calciumBoxClamp_mem (calciumStateBoxBound_pos p).le (u₁ 1)
    have hpi : ∀ {k : ℕ} (v : Fin k → ℝ) (i : Fin k), |v i| ≤ ‖v‖ := fun v i ↦ by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
    have hx_lip : |xa - xb| ≤ ‖x₁ - x₂‖ :=
      (abs_calciumBoxClamp_sub_le _ _ _ _).trans (hpi (x₁ - x₂) 0)
    have hu1_lip : |u₁a - u₁b| ≤ ‖u₁ - u₂‖ :=
      (abs_calciumBoxClamp_sub_le _ _ _ _).trans (hpi (u₁ - u₂) 0)
    have hu2_lip : |u₂a - u₂b| ≤ ‖u₁ - u₂‖ :=
      (abs_calciumBoxClamp_sub_le _ _ _ _).trans (hpi (u₁ - u₂) 1)
    have hserca_lip : |sercaFlux p u₁a - sercaFlux p u₁b| ≤
        (2 * p.V_s * B / p.K_s ^ 2) * (‖u₁ - u₂‖ + ‖x₁ - x₂‖) :=
      (sercaFlux_lip_on hu₁a.1 hu₁a.2 hu₁b.1 hu₁b.2).trans (mul_le_mul_of_nonneg_left
        (hu1_lip.trans (le_add_of_nonneg_right (norm_nonneg _)))
        (by positivity [p.V_s_pos, p.K_s_pos, calciumStateBoxBound_pos p]))
    have hdiff_a : |u₂a - u₁a| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsub_u : |(u₂a - u₂b) - (u₁a - u₁b)| ≤ 2 * ‖u₁ - u₂‖ := by
      linarith [abs_sub (u₂a - u₂b) (u₁a - u₁b)]
    have hB2 : 2 ≤ B + 1 := by
      have : 0 ≤ p.totalCalcium / p.gamma := div_nonneg p.totalCalcium_pos.le p.gamma_pos.le
      dsimp only [B, calciumStateBoxBound]; linarith [p.totalCalcium_pos]
    have hquad_lip : |p.k_f * xa * (u₂a - u₁a) - p.k_f * xb * (u₂b - u₁b)| ≤
        p.k_f * (B + 1) * (‖u₁ - u₂‖ + ‖x₁ - x₂‖) := by
      rw [show p.k_f * xa * (u₂a - u₁a) - p.k_f * xb * (u₂b - u₁b) =
          p.k_f * ((xa - xb) * (u₂a - u₁a) + xb * ((u₂a - u₂b) - (u₁a - u₁b))) by ring,
        abs_mul, abs_of_pos p.k_f_pos, mul_assoc]
      have h1 : |(xa - xb) * (u₂a - u₁a)| ≤ B * ‖x₁ - x₂‖ := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul hdiff_a hx_lip (abs_nonneg _) (calciumStateBoxBound_pos p).le
      have h2 : |xb * ((u₂a - u₂b) - (u₁a - u₁b))| ≤ 2 * ‖u₁ - u₂‖ := by
        rw [abs_mul, abs_of_nonneg hxb.1]; nlinarith [abs_nonneg ((u₂a - u₂b) - (u₁a - u₁b))]
      have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
      exact mul_le_mul_of_nonneg_left
        (by nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg (x₁ - x₂)]) p.k_f_pos.le
    have hleak_lip : |leakFlux p u₁a u₂a - leakFlux p u₁b u₂b| ≤
        2 * p.k_leak * (‖u₁ - u₂‖ + ‖x₁ - x₂‖) := by
      dsimp only [leakFlux]
      rw [show p.k_leak * (u₂a - u₁a) - p.k_leak * (u₂b - u₁b) =
          p.k_leak * ((u₂a - u₂b) - (u₁a - u₁b)) by ring, abs_mul, abs_of_pos p.k_leak_pos]
      nlinarith [p.k_leak_pos, norm_nonneg (x₁ - x₂)]
    have hd1_lip : |calciumDrift₁ p u₁a u₂a xa - calciumDrift₁ p u₁b u₂b xb| ≤
        (p.k_f * (B + 1) + 2 * p.V_s * B / p.K_s ^ 2 + 2 * p.k_leak) *
          (‖u₁ - u₂‖ + ‖x₁ - x₂‖) := by
      dsimp only [calciumDrift₁]
      rw [show (p.k_f * xa * (u₂a - u₁a) - sercaFlux p u₁a + leakFlux p u₁a u₂a) -
          (p.k_f * xb * (u₂b - u₁b) - sercaFlux p u₁b + leakFlux p u₁b u₂b) =
          (p.k_f * xa * (u₂a - u₁a) - p.k_f * xb * (u₂b - u₁b)) -
            (sercaFlux p u₁a - sercaFlux p u₁b) + (leakFlux p u₁a u₂a - leakFlux p u₁b u₂b) by ring]
      have htri := abs_add_le
        ((p.k_f * xa * (u₂a - u₁a) - p.k_f * xb * (u₂b - u₁b)) - (sercaFlux p u₁a -
          sercaFlux p u₁b))
        (leakFlux p u₁a u₂a - leakFlux p u₁b u₂b)
      have htri2 := abs_sub (p.k_f * xa * (u₂a - u₁a) - p.k_f * xb * (u₂b - u₁b))
        (sercaFlux p u₁a - sercaFlux p u₁b)
      linarith [show (p.k_f * (B + 1) + 2 * p.V_s * B / p.K_s ^ 2 + 2 * p.k_leak) *
          (‖u₁ - u₂‖ + ‖x₁ - x₂‖) = p.k_f * (B + 1) * (‖u₁ - u₂‖ + ‖x₁ - x₂‖) +
          (2 * p.V_s * B / p.K_s ^ 2) * (‖u₁ - u₂‖ + ‖x₁ - x₂‖) +
          2 * p.k_leak * (‖u₁ - u₂‖ + ‖x₁ - x₂‖) by ring]
    have hd2_lip : |calciumDrift₂ p u₁a u₂a xa - calciumDrift₂ p u₁b u₂b xb| ≤
        p.gamma * (p.k_f * (B + 1) + 2 * p.V_s * B / p.K_s ^ 2 + 2 * p.k_leak) *
          (‖u₁ - u₂‖ + ‖x₁ - x₂‖) := by
      rw [show calciumDrift₂ p u₁a u₂a xa - calciumDrift₂ p u₁b u₂b xb =
            -p.gamma * (calciumDrift₁ p u₁a u₂a xa - calciumDrift₁ p u₁b u₂b xb) by
          linarith [calcium_drift_conservation p u₁a u₂a xa,
            calcium_drift_conservation p u₁b u₂b xb],
        abs_mul, abs_neg, abs_of_pos p.gamma_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left hd1_lip p.gamma_pos.le
    have h1_nn : 0 ≤ p.alpha_neg + p.alpha_pos * (B + 1) := by
      positivity [p.alpha_neg_pos, p.alpha_pos_pos, calciumStateBoxBound_pos p]
    have h2_nn : 0 ≤ p.k_f * (B + 1) + 2 * p.V_s * B / p.K_s ^ 2 + 2 * p.k_leak := by
      positivity [p.k_f_pos, p.V_s_pos, p.K_s_pos, p.k_leak_pos, calciumStateBoxBound_pos p]
    have hC1 : p.k_f * (B + 1) + 2 * p.V_s * B / p.K_s ^ 2 + 2 * p.k_leak ≤
        calciumLipschitzConst p := by
      dsimp only [calciumLipschitzConst, B] at h1_nn h2_nn ⊢; nlinarith [p.gamma_pos]
    have hC2 : p.gamma * (p.k_f * (B + 1) + 2 * p.V_s * B / p.K_s ^ 2 + 2 * p.k_leak) ≤
        calciumLipschitzConst p := by
      dsimp only [calciumLipschitzConst, B] at h1_nn h2_nn ⊢; nlinarith [p.gamma_pos]
    change |(if j = 0 then calciumDrift₁ p u₁a u₂a xa else calciumDrift₂ p u₁a u₂a xa) -
        (if j = 0 then calciumDrift₁ p u₁b u₂b xb else calciumDrift₂ p u₁b u₂b xb)| ≤
      calciumLipschitzConst p * (‖u₁ - u₂‖ + ‖x₁ - x₂‖)
    split_ifs
    · exact hd1_lip.trans (mul_le_mul_of_nonneg_right hC1 hnorm_sum)
    · exact hd2_lip.trans (mul_le_mul_of_nonneg_right hC2 hnorm_sum)
  rate_lipschitz α x₁ u₁ x₂ u₂ := by
    let B := calciumStateBoxBound p
    let xa := calciumBoxClamp 0 1 (x₁ 0); let xb := calciumBoxClamp 0 1 (x₂ 0)
    let u₁a := calciumBoxClamp 0 B (u₁ 0); let u₁b := calciumBoxClamp 0 B (u₂ 0)
    have hxa := calciumBoxClamp_mem zero_le_one (x₁ 0)
    have hu₁b := calciumBoxClamp_mem (calciumStateBoxBound_pos p).le (u₂ 0)
    have hx_lip : |xa - xb| ≤ ‖x₁ - x₂‖ := (abs_calciumBoxClamp_sub_le _ _ _ _).trans
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₁ - x₂) 0)
    have hu1_lip : |u₁a - u₁b| ≤ ‖u₁ - u₂‖ := (abs_calciumBoxClamp_sub_le _ _ _ _).trans
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u₁ - u₂) 0)
    have hnorm_sum : 0 ≤ ‖u₁ - u₂‖ + ‖x₁ - x₂‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have h1_nn : 0 ≤ p.alpha_neg + p.alpha_pos * (B + 1) := by
      positivity [p.alpha_neg_pos, p.alpha_pos_pos, calciumStateBoxBound_pos p]
    have h2_nn : 0 ≤ p.k_f * (B + 1) + 2 * p.V_s * B / p.K_s ^ 2 + 2 * p.k_leak := by
      positivity [p.k_f_pos, p.V_s_pos, p.K_s_pos, p.k_leak_pos, calciumStateBoxBound_pos p]
    have hC_ge : max p.alpha_neg (p.alpha_pos * (B + 1)) ≤ calciumLipschitzConst p := by
      dsimp only [calciumLipschitzConst, B] at h1_nn h2_nn ⊢
      apply max_le <;> nlinarith [p.gamma_pos, p.alpha_neg_pos, p.alpha_pos_pos,
        calciumStateBoxBound_pos p]
    change |(if α = 0 then calciumRate₁ p xa else calciumRate₂ p u₁a xa) -
        (if α = 0 then calciumRate₁ p xb else calciumRate₂ p u₁b xb)| ≤
      calciumLipschitzConst p * (‖u₁ - u₂‖ + ‖x₁ - x₂‖)
    split_ifs
    · dsimp only [calciumRate₁]
      rw [show p.alpha_neg * xa - p.alpha_neg * xb = p.alpha_neg * (xa - xb) by ring,
        abs_mul, abs_of_pos p.alpha_neg_pos]
      exact (mul_le_mul (le_max_left _ _) (hx_lip.trans (le_add_of_nonneg_left (norm_nonneg _)))
        (abs_nonneg _) (le_max_of_le_left p.alpha_neg_pos.le)).trans
        (mul_le_mul_of_nonneg_right hC_ge hnorm_sum)
    · dsimp only [calciumRate₂]
      rw [show p.alpha_pos * u₁a * (1 - xa) - p.alpha_pos * u₁b * (1 - xb) =
          p.alpha_pos * ((u₁a - u₁b) * (1 - xa) - u₁b * (xa - xb)) by ring,
        abs_mul, abs_of_pos p.alpha_pos_pos]
      have h1 : |(u₁a - u₁b) * (1 - xa)| ≤ 1 * ‖u₁ - u₂‖ := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hxa.2)]; nlinarith [abs_nonneg (u₁a - u₁b)]
      have h2 : |u₁b * (xa - xb)| ≤ B * ‖x₁ - x₂‖ := by
        rw [abs_mul, abs_of_nonneg hu₁b.1]
        exact mul_le_mul hu₁b.2 hx_lip (abs_nonneg _) (calciumStateBoxBound_pos p).le
      have htri := (abs_sub _ _).trans (add_le_add h1 h2)
      have h12 : p.alpha_pos * |(u₁a - u₁b) * (1 - xa) - u₁b * (xa - xb)| ≤
          p.alpha_pos * (B + 1) * (‖u₁ - u₂‖ + ‖x₁ - x₂‖) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by nlinarith [calciumStateBoxBound_pos p, norm_nonneg (u₁ - u₂), norm_nonneg (x₁ - x₂)])
          p.alpha_pos_pos.le
      exact h12.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hC_ge) hnorm_sum)
  initConc_nonneg _ := p.initOpen_nonneg

/-- On the physical state space $x_0 \in [0, 1]$, `calciumPdmpSystem.rate 0` equals
`calciumRate₁ p (x 0)`. -/
theorem calciumPdmpSystem_rate_zero (p : CalciumParams) {x : Fin 1 → ℝ} {u : Fin 2 → ℝ}
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) :
    (calciumPdmpSystem p).rate 0 x u = calciumRate₁ p (x 0) := by
  dsimp only [calciumPdmpSystem]; simp only [ite_true, calciumBoxClamp_eq_self hx0 hx1]

/-- On the physical state space $x_0 \in [0, 1], u_0 \in [0, B_u]$, `calciumPdmpSystem.rate 1`
equals `calciumRate₂ p (u 0) (x 0)`. -/
theorem calciumPdmpSystem_rate_one (p : CalciumParams) {x : Fin 1 → ℝ} {u : Fin 2 → ℝ}
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) (hu0 : 0 ≤ u 0) (huB : u 0 ≤ calciumStateBoxBound p) :
    (calciumPdmpSystem p).rate 1 x u = calciumRate₂ p (u 0) (x 0) := by
  dsimp only [calciumPdmpSystem]
  simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ite_false,
    calciumBoxClamp_eq_self hx0 hx1, calciumBoxClamp_eq_self hu0 huB]

/-- On the physical state space, `calciumPdmpSystem.drift u x 0` equals
`calciumDrift₁ p (u 0) (u 1) (x 0)`. -/
theorem calciumPdmpSystem_drift_zero (p : CalciumParams) {x : Fin 1 → ℝ} {u : Fin 2 → ℝ}
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) (hu₁0 : 0 ≤ u 0) (hu₁B : u 0 ≤ calciumStateBoxBound p)
    (hu₂0 : 0 ≤ u 1) (hu₂B : u 1 ≤ calciumStateBoxBound p) :
    (calciumPdmpSystem p).drift u x 0 = calciumDrift₁ p (u 0) (u 1) (x 0) := by
  dsimp only [calciumPdmpSystem]
  simp only [ite_true, calciumBoxClamp_eq_self hx0 hx1,
    calciumBoxClamp_eq_self hu₁0 hu₁B, calciumBoxClamp_eq_self hu₂0 hu₂B]

/-- On the physical state space, `calciumPdmpSystem.drift u x 1` equals
`calciumDrift₂ p (u 0) (u 1) (x 0)`. -/
theorem calciumPdmpSystem_drift_one (p : CalciumParams) {x : Fin 1 → ℝ} {u : Fin 2 → ℝ}
    (hx0 : 0 ≤ x 0) (hx1 : x 0 ≤ 1) (hu₁0 : 0 ≤ u 0) (hu₁B : u 0 ≤ calciumStateBoxBound p)
    (hu₂0 : 0 ≤ u 1) (hu₂B : u 1 ≤ calciumStateBoxBound p) :
    (calciumPdmpSystem p).drift u x 1 = calciumDrift₂ p (u 0) (u 1) (x 0) := by
  dsimp only [calciumPdmpSystem]
  simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ite_false,
    calciumBoxClamp_eq_self hx0 hx1, calciumBoxClamp_eq_self hu₁0 hu₁B,
    calciumBoxClamp_eq_self hu₂0 hu₂B]

/-- **Differential conservation law (Equation (46) of Section 3.1)**: along any solution
$(u_1(t), u_2(t))$ of $\dot{u}_1 = A^1(u, x)$, $\dot{u}_2 = A^2(u, x)$,
$\frac{d}{dt}(\gamma u_1(t) + u_2(t)) = 0$ and $\gamma u_1(t) + u_2(t) = \gamma u_1(0) + u_2(0)$. -/
theorem calcium_conservation_law (p : CalciumParams) {u₁ u₂ x : ℝ → ℝ} {T : ℝ}
    (hu₁ : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt u₁ (calciumDrift₁ p (u₁ t) (u₂ t) (x t)) t)
    (hu₂ : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt u₂ (calciumDrift₂ p (u₁ t) (u₂ t) (x t)) t) :
    (∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s ↦ p.gamma * u₁ s + u₂ s) 0 t) ∧
      ∀ t ∈ uIcc (0 : ℝ) T, p.gamma * u₁ t + u₂ t = p.gamma * u₁ 0 + u₂ 0 := by
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s ↦ p.gamma * u₁ s + u₂ s) 0 t := by
    intro t ht
    have h1 := ((hu₁ t ht).const_mul p.gamma).add (hu₂ t ht)
    rw [calcium_drift_conservation] at h1; exact h1
  refine ⟨hderiv, fun t ht ↦ ?_⟩
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hderiv s (uIcc_subset_uIcc_left ht hs)) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hint; linarith

/-! ### 2. Large-$N$ Mean-Field Limit and Steady State (Section 3.1.1) -/

/-- Steady-state condition for the large-$N$ mean-field ODE system of Section 3.1.1:
$\lambda_2(u^*, x^*) = \lambda_1(x^*)$, $A^1(u^*, x^*) = 0$, $A^2(u^*, x^*) = 0$, and
$\gamma u_1^* + u_2^* = C_0$. -/
structure IsCalciumSteadyState (p : CalciumParams) (xStar u₁Star u₂Star : ℝ) : Prop where
  x_nonneg : 0 ≤ xStar
  x_le_one : xStar ≤ 1
  u₁_nonneg : 0 ≤ u₁Star
  u₂_nonneg : 0 ≤ u₂Star
  conserved : p.gamma * u₁Star + u₂Star = p.totalCalcium
  rate_balance : calciumRate₂ p u₁Star xStar - calciumRate₁ p xStar = 0
  drift₁_zero : calciumDrift₁ p u₁Star u₂Star xStar = 0
  drift₂_zero : calciumDrift₂ p u₁Star u₂Star xStar = 0

/-- Equilibrium open-channel fraction $x^*(u_1) = \frac{\alpha_1 u_1}{\alpha_{-1} + \alpha_1 u_1}$
solving $\lambda_2(u_1, x) = \lambda_1(x)$. -/
def calciumEquilibriumOpen (p : CalciumParams) (u₁ : ℝ) : ℝ :=
  p.alpha_pos * u₁ / (p.alpha_neg + p.alpha_pos * u₁)

/-- **Existence of a mean-field steady state $(x^*, u_1^*, u_2^*)$** (Section 3.1.1): for every
`CalciumParams`, there exists an equilibrium triple $(x^*, u_1^*, u_2^*)$ in the physical
state space. -/
theorem exists_calcium_steadyState (p : CalciumParams) :
    ∃ xStar u₁Star u₂Star : ℝ, IsCalciumSteadyState p xStar u₁Star u₂Star := by
  let uMax : ℝ := p.totalCalcium / (p.gamma + 1)
  have huMax_pos : 0 < uMax := div_pos p.totalCalcium_pos (by linarith [p.gamma_pos])
  let g : ℝ → ℝ := fun u₁ ↦
    calciumDrift₁ p u₁ (p.totalCalcium - p.gamma * u₁) (calciumEquilibriumOpen p u₁)
  have hg_cont : ContinuousOn g (Set.Icc 0 uMax) := by
    have hden_ne : ∀ u₁ ∈ Set.Icc (0 : ℝ) uMax, p.alpha_neg + p.alpha_pos * u₁ ≠ 0 :=
      fun u₁ hu₁ ↦ by linarith [p.alpha_neg_pos, mul_nonneg p.alpha_pos_pos.le hu₁.1]
    have hserca_ne : ∀ u₁ ∈ Set.Icc (0 : ℝ) uMax, p.K_s ^ 2 + u₁ ^ 2 ≠ 0 :=
      fun _ _ ↦ by positivity [p.K_s_pos]
    dsimp only [g, calciumDrift₁, sercaFlux, leakFlux, calciumEquilibriumOpen]
    fun_prop (disch := assumption)
  have hg0 : 0 ≤ g 0 := by
    dsimp only [g, calciumDrift₁, sercaFlux, leakFlux, calciumEquilibriumOpen]
    simp only [mul_zero, zero_div, sub_zero, zero_pow (by norm_num : 2 ≠ 0)]
    linarith [mul_nonneg p.k_leak_pos.le p.totalCalcium_pos.le]
  have hguMax : g uMax ≤ 0 := by
    have hbal : p.totalCalcium - p.gamma * uMax - uMax = 0 := by
      dsimp only [uMax]; field_simp [(show p.gamma + 1 ≠ 0 by linarith [p.gamma_pos])]; ring
    dsimp only [g, calciumDrift₁, leakFlux]
    rw [hbal, mul_zero, mul_zero, zero_sub, add_zero]
    exact neg_nonpos.mpr (sercaFlux_nonneg p uMax)
  obtain ⟨u₁Star, hu₁_mem, hu₁_root⟩ := intermediate_value_Icc' huMax_pos.le hg_cont ⟨hguMax, hg0⟩
  let xStar : ℝ := calciumEquilibriumOpen p u₁Star
  let u₂Star : ℝ := p.totalCalcium - p.gamma * u₁Star
  have hden_pos : 0 < p.alpha_neg + p.alpha_pos * u₁Star := by
    linarith [p.alpha_neg_pos, mul_nonneg p.alpha_pos_pos.le hu₁_mem.1]
  have hu₂_nonneg : 0 ≤ u₂Star := by
    have := (le_div_iff₀ (by linarith [p.gamma_pos])).mp hu₁_mem.2
    dsimp only [u₂Star]; linarith [hu₁_mem.1]
  have hrate : calciumRate₂ p u₁Star xStar - calciumRate₁ p xStar = 0 := by
    dsimp only [calciumRate₂, calciumRate₁, xStar, calciumEquilibriumOpen]
    field_simp [hden_pos.ne']; ring
  have hdrift₁ : calciumDrift₁ p u₁Star u₂Star xStar = 0 := hu₁_root
  have hdrift₂ : calciumDrift₂ p u₁Star u₂Star xStar = 0 := by
    have hc := calcium_drift_conservation p u₁Star u₂Star xStar
    rw [hdrift₁, mul_zero, zero_add] at hc; exact hc
  exact ⟨xStar, u₁Star, u₂Star,
    ⟨div_nonneg (mul_nonneg p.alpha_pos_pos.le hu₁_mem.1) hden_pos.le,
     by dsimp only [xStar,
       calciumEquilibriumOpen]; rw [div_le_one hden_pos]; linarith [p.alpha_neg_pos],
     hu₁_mem.1, hu₂_nonneg, by dsimp [u₂Star]; ring, hrate, hu₁_root, hdrift₂⟩⟩

private lemma steadyState_reduced_coords {p : CalciumParams} {xStar u₁Star u₂Star : ℝ}
    (h : IsCalciumSteadyState p xStar u₁Star u₂Star) :
    xStar = calciumEquilibriumOpen p u₁Star ∧
    u₂Star = p.totalCalcium - p.gamma * u₁Star ∧
    u₁Star ≤ p.totalCalcium / (p.gamma + 1) ∧
    calciumDrift₁ p u₁Star (p.totalCalcium - p.gamma * u₁Star)
      (calciumEquilibriumOpen p u₁Star) = 0 := by
  have hden_pos : 0 < p.alpha_neg + p.alpha_pos * u₁Star := by
    linarith [p.alpha_neg_pos, mul_nonneg p.alpha_pos_pos.le h.u₁_nonneg]
  have hx_eq : xStar = calciumEquilibriumOpen p u₁Star := by
    have hb := h.rate_balance; dsimp only [calciumRate₂, calciumRate₁] at hb
    dsimp only [calciumEquilibriumOpen]; rw [eq_div_iff hden_pos.ne']; linarith
  have hu₂_eq : u₂Star = p.totalCalcium - p.gamma * u₁Star := by linarith [h.conserved]
  have hu₁_le : u₁Star ≤ p.totalCalcium / (p.gamma + 1) := by
    rw [le_div_iff₀ (by linarith [p.gamma_pos])]
    have hd1_raw := h.drift₁_zero; dsimp only [calciumDrift₁, leakFlux] at hd1_raw
    have hserca := sercaFlux_nonneg p u₁Star
    have hcond_pos : 0 < p.k_f * xStar + p.k_leak := by
      linarith [p.k_leak_pos, mul_nonneg p.k_f_pos.le h.x_nonneg]
    nlinarith [h.conserved]
  exact ⟨hx_eq, hu₂_eq, hu₁_le, by rw [← hx_eq, ← hu₂_eq]; exact h.drift₁_zero⟩

private lemma calciumSteadyReduced_antiMono {p : CalciumParams}
    (huniq : p.k_f * p.alpha_pos * p.totalCalcium < p.alpha_neg * p.k_leak * (p.gamma + 1))
    {u₁ v₁ : ℝ} (hu0 : 0 ≤ u₁) (huv : u₁ < v₁) (hvMax : v₁ ≤ p.totalCalcium / (p.gamma + 1)) :
    calciumDrift₁ p v₁ (p.totalCalcium - p.gamma * v₁) (calciumEquilibriumOpen p v₁) <
      calciumDrift₁ p u₁ (p.totalCalcium - p.gamma * u₁) (calciumEquilibriumOpen p u₁) := by
  have hdiff_pos : 0 < v₁ - u₁ := sub_pos.mpr huv
  have hv_le : (p.gamma + 1) * v₁ ≤ p.totalCalcium := by
    have := (le_div_iff₀ (by linarith [p.gamma_pos])).mp hvMax; linarith
  have hu_le : (p.gamma + 1) * u₁ ≤ p.totalCalcium := by nlinarith [p.gamma_pos]
  have hserca_le : sercaFlux p u₁ ≤ sercaFlux p v₁ := sercaFlux_mono hu0 huv.le
  have hden_u : 0 < p.alpha_neg + p.alpha_pos * u₁ := by
    linarith [p.alpha_neg_pos, mul_nonneg p.alpha_pos_pos.le hu0]
  have hden_v : 0 < p.alpha_neg + p.alpha_pos * v₁ := by
    linarith [p.alpha_neg_pos, mul_nonneg p.alpha_pos_pos.le (hu0.trans huv.le)]
  let xu := calciumEquilibriumOpen p u₁; let xv := calciumEquilibriumOpen p v₁
  have hxv_nn : 0 ≤ xv := div_nonneg (mul_nonneg p.alpha_pos_pos.le (hu0.trans huv.le)) hden_v.le
  have hxdiff : xv - xu ≤ (p.alpha_pos / p.alpha_neg) * (v₁ - u₁) := by
    dsimp only [xv, xu, calciumEquilibriumOpen]
    rw [show p.alpha_pos * v₁ / (p.alpha_neg + p.alpha_pos * v₁) -
        p.alpha_pos * u₁ / (p.alpha_neg + p.alpha_pos * u₁) =
        (p.alpha_pos * p.alpha_neg * (v₁ - u₁)) /
          ((p.alpha_neg + p.alpha_pos * v₁) * (p.alpha_neg + p.alpha_pos * u₁)) by
      field_simp [hden_v.ne', hden_u.ne']; ring]
    have hden_ge : p.alpha_neg ^ 2 ≤
        (p.alpha_neg + p.alpha_pos * v₁) * (p.alpha_neg + p.alpha_pos * u₁) := by
      have hv0 : 0 ≤ v₁ := hu0.trans huv.le
      have hnn : 0 ≤ p.alpha_neg * p.alpha_pos * (v₁ + u₁) + p.alpha_pos ^ 2 * v₁ * u₁ := by
        positivity [p.alpha_neg_pos, p.alpha_pos_pos, hu0, hv0]
      linarith [show (p.alpha_neg + p.alpha_pos * v₁) * (p.alpha_neg + p.alpha_pos * u₁) -
        p.alpha_neg ^ 2 = p.alpha_neg * p.alpha_pos * (v₁ + u₁) + p.alpha_pos ^ 2 * v₁ * u₁ by ring]
    calc _ ≤ (p.alpha_pos * p.alpha_neg * (v₁ - u₁)) / p.alpha_neg ^ 2 :=
          div_le_div₀ (by positivity [p.alpha_pos_pos, p.alpha_neg_pos]) le_rfl
            (sq_pos_of_pos p.alpha_neg_pos) hden_ge
      _ = (p.alpha_pos / p.alpha_neg) * (v₁ - u₁) := by field_simp [p.alpha_neg_pos.ne']
  have hterm_kf : p.k_f * xv * ((p.totalCalcium - p.gamma * v₁) - v₁) ≤
      p.k_f * xu * ((p.totalCalcium - p.gamma * u₁) - u₁) +
        (p.k_f * p.alpha_pos * p.totalCalcium / p.alpha_neg) * (v₁ - u₁) := by
    have hΔu_nn : 0 ≤ p.totalCalcium - (p.gamma + 1) * u₁ := by linarith
    have hΔu_le : p.totalCalcium - (p.gamma + 1) * u₁ ≤ p.totalCalcium := by nlinarith [p.gamma_pos]
    have h1 : 0 ≤ p.k_f * xv * (p.gamma + 1) * (v₁ - u₁) := by
      positivity [p.k_f_pos, hxv_nn, p.gamma_pos, hdiff_pos]
    have h2 : p.k_f * (xv - xu) * (p.totalCalcium - (p.gamma + 1) * u₁) ≤
        (p.k_f * p.alpha_pos * p.totalCalcium / p.alpha_neg) * (v₁ - u₁) := by
      have hk : 0 ≤ p.k_f := p.k_f_pos.le
      have hα : 0 ≤ p.alpha_pos / p.alpha_neg * (v₁ - u₁) := by
        positivity [p.alpha_pos_pos, p.alpha_neg_pos, hdiff_pos]
      calc _ ≤ p.k_f * ((p.alpha_pos / p.alpha_neg) * (v₁ - u₁)) * p.totalCalcium := by gcongr
        _ = (p.k_f * p.alpha_pos * p.totalCalcium / p.alpha_neg) * (v₁ - u₁) := by ring
    linarith [show p.k_f * xu * ((p.totalCalcium - p.gamma * u₁) - u₁) -
      p.k_f * xv * ((p.totalCalcium - p.gamma * v₁) - v₁) =
      p.k_f * xv * (p.gamma + 1) * (v₁ - u₁) -
        p.k_f * (xv - xu) * (p.totalCalcium - (p.gamma + 1) * u₁) by ring]
  have hleak_diff : leakFlux p u₁ (p.totalCalcium - p.gamma * u₁) -
      leakFlux p v₁ (p.totalCalcium - p.gamma * v₁) = p.k_leak * (p.gamma + 1) * (v₁ - u₁) := by
    dsimp only [leakFlux]; ring
  have hrate_gap : p.k_f * p.alpha_pos * p.totalCalcium / p.alpha_neg <
      p.k_leak * (p.gamma + 1) := (div_lt_iff₀ p.alpha_neg_pos).mpr (by linarith)
  dsimp only [calciumDrift₁]; nlinarith

/-- **Uniqueness of the mean-field steady state $(x^*, u_1^*, u_2^*)$** (Section 3.1.1):
whenever $\frac{k_f \alpha_1 C_0}{\alpha_{-1}} < k_{\mathrm{leak}}(\gamma + 1)$, any two
physical steady states coincide. -/
theorem unique_calcium_steadyState (p : CalciumParams)
    (huniq : p.k_f * p.alpha_pos * p.totalCalcium < p.alpha_neg * p.k_leak * (p.gamma + 1))
    {x₁ u₁ a₂ x₂ v₁ b₂ : ℝ}
    (h₁ : IsCalciumSteadyState p x₁ u₁ a₂) (h₂ : IsCalciumSteadyState p x₂ v₁ b₂) :
    x₁ = x₂ ∧ u₁ = v₁ ∧ a₂ = b₂ := by
  obtain ⟨hx₁, ha₂, hu₁_max, hg₁⟩ := steadyState_reduced_coords h₁
  obtain ⟨hx₂, hb₂, hv₁_max, hg₂⟩ := steadyState_reduced_coords h₂
  have hu_eq : u₁ = v₁ := by
    rcases lt_trichotomy u₁ v₁ with hlt | heq | hgt
    · linarith [calciumSteadyReduced_antiMono huniq h₁.u₁_nonneg hlt hv₁_max]
    · exact heq
    · linarith [calciumSteadyReduced_antiMono huniq h₂.u₁_nonneg hgt hu₁_max]
  subst hu_eq; exact ⟨hx₁.trans hx₂.symm, rfl, ha₂.trans hb₂.symm⟩

/-- **Existence and uniqueness of the mean-field steady state $(x^*, u_1^*, u_2^*)$**
(Section 3.1.1). -/
theorem existsUnique_calcium_steadyState (p : CalciumParams)
    (huniq : p.k_f * p.alpha_pos * p.totalCalcium < p.alpha_neg * p.k_leak * (p.gamma + 1)) :
    ∃! s : ℝ × ℝ × ℝ, IsCalciumSteadyState p s.1 s.2.1 s.2.2 := by
  obtain ⟨xStar, u₁Star, u₂Star, hs⟩ := exists_calcium_steadyState p
  refine ⟨(xStar, u₁Star, u₂Star), hs, fun ⟨_, _, _⟩ hs' ↦ ?_⟩
  obtain ⟨hx, hu₁, hu₂⟩ := unique_calcium_steadyState p huniq hs' hs
  exact Prod.ext hx (Prod.ext hu₁ hu₂)

/-- Non-vacuity witness for the monotone uniqueness regime of `unique_calcium_steadyState` and
`existsUnique_calcium_steadyState` (complementing the bistable `standardCalciumParams`). -/
theorem exists_calciumParams_unique_steadyState :
    ∃ p : CalciumParams,
      p.k_f * p.alpha_pos * p.totalCalcium < p.alpha_neg * p.k_leak * (p.gamma + 1) ∧
      ∃! s : ℝ × ℝ × ℝ, IsCalciumSteadyState p s.1 s.2.1 s.2.2 := by
  let p : CalciumParams :=
    { k_f := 1, gamma := 1, V_s := 1, K_s := 1, k_leak := 1, alpha_pos := 1, alpha_neg := 2,
      totalCalcium := 2, initOpen := 1 / 2, initCyto := 1 / 2, initER := 3 / 2,
      k_f_pos := by norm_num, gamma_pos := by norm_num, V_s_pos := by norm_num,
      K_s_pos := by norm_num, k_leak_pos := by norm_num, alpha_pos_pos := by norm_num,
      alpha_neg_pos := by norm_num, totalCalcium_pos := by norm_num, initOpen_nonneg := by norm_num,
      initOpen_le_one := by norm_num, initCyto_nonneg := by norm_num, initER_nonneg := by norm_num,
      init_conservation := by norm_num }
  have huniq : p.k_f * p.alpha_pos * p.totalCalcium < p.alpha_neg * p.k_leak * (p.gamma + 1) := by
    dsimp only [p]; norm_num
  exact ⟨p, huniq, existsUnique_calcium_steadyState p huniq⟩

/-! ### 3. Contracted Lagrangian and First/Second Derivatives (Section 3.1.2) -/

/-- Optimal reverse reaction flux $\dot{z}_1 = \frac{-\dot{x} + \sqrt{\dot{x}^2 + 4\lambda_1
\lambda_2}}{2}$ solving $\dot{z}_1(\dot{x} + \dot{z}_1) = \lambda_1 \lambda_2$. -/
def calciumOptimalFluxOne (xdot lam₁ lam₂ : ℝ) : ℝ :=
  (-xdot + Real.sqrt (xdot ^ 2 + 4 * lam₁ * lam₂)) / 2

/-- Definitional unfolding of `calciumOptimalFluxOne`. -/
theorem calciumOptimalFluxOne_def (xdot lam₁ lam₂ : ℝ) :
    calciumOptimalFluxOne xdot lam₁ lam₂ =
      (-xdot + Real.sqrt (xdot ^ 2 + 4 * lam₁ * lam₂)) / 2 :=
  rfl

/-- Positivity of $\dot{z}_1$ whenever $\lambda_1, \lambda_2 > 0$. -/
theorem calciumOptimalFluxOne_pos {xdot lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    0 < calciumOptimalFluxOne xdot lam₁ lam₂ := by
  rw [calciumOptimalFluxOne]
  have hsqrt : |xdot| < Real.sqrt (xdot ^ 2 + 4 * lam₁ * lam₂) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg xdot) (by nlinarith)
  linarith [le_abs_self xdot]

/-- Positivity of $\dot{x} + \dot{z}_1$ whenever $\lambda_1, \lambda_2 > 0$. -/
theorem add_calciumOptimalFluxOne_pos {xdot lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    0 < xdot + calciumOptimalFluxOne xdot lam₁ lam₂ := by
  rw [calciumOptimalFluxOne]
  have hsqrt : |xdot| < Real.sqrt (xdot ^ 2 + 4 * lam₁ * lam₂) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg xdot) (by nlinarith)
  linarith [neg_le_abs xdot]

/-- Positivity of the denominator
$2\dot{z}_1 + \dot{x} = \sqrt{\dot{x}^2 + 4\lambda_1\lambda_2}$. -/
theorem two_mul_calciumOptimalFluxOne_add_eq_sqrt (xdot lam₁ lam₂ : ℝ) :
    2 * calciumOptimalFluxOne xdot lam₁ lam₂ + xdot =
      Real.sqrt (xdot ^ 2 + 4 * lam₁ * lam₂) := by
  rw [calciumOptimalFluxOne]; ring

/-- Quadratic optimality identity $\dot{z}_1(\dot{x} + \dot{z}_1) = \lambda_1 \lambda_2$
(Equation (52) of Section 3.1.2). -/
theorem calciumOptimalFluxOne_quadratic {xdot lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂) :
    calciumOptimalFluxOne xdot lam₁ lam₂ * (xdot + calciumOptimalFluxOne xdot lam₁ lam₂) =
      lam₁ * lam₂ := by
  rw [calciumOptimalFluxOne]
  have hsq : Real.sqrt (xdot ^ 2 + 4 * lam₁ * lam₂) ^ 2 = xdot ^ 2 + 4 * lam₁ * lam₂ :=
    Real.sq_sqrt (by positivity)
  calc _ = (Real.sqrt (xdot ^ 2 + 4 * lam₁ * lam₂) ^ 2 - xdot ^ 2) / 4 := by ring
    _ = lam₁ * lam₂ := by rw [hsq]; ring

/-- Closed-form contracted Lagrangian $\hat{L}(\dot{x}, \lambda_1, \lambda_2) =
\ell(\dot{z}_1 / \lambda_1)\lambda_1 + \ell((\dot{x} + \dot{z}_1) / \lambda_2)\lambda_2$
(Equation (51) of Section 3.1.2). -/
def calciumContractedLagrangian (xdot lam₁ lam₂ : ℝ) : ℝ :=
  let z₁dot := calciumOptimalFluxOne xdot lam₁ lam₂
  reactionCost lam₁ z₁dot + reactionCost lam₂ (xdot + z₁dot)

private lemma reactionCost_sub_tangent {lam z q : ℝ} (hlam : 0 < lam) (hz : 0 < z) (hq : 0 ≤ q) :
    reactionCost lam q - reactionCost lam z =
      Real.log (z / lam) * (q - z) + z * poissonEntropy (q / z) := by
  rw [reactionCost_of_pos hlam, reactionCost_of_pos hlam, poissonEntropy_of_pos (div_pos hz hlam)]
  rcases eq_or_lt_of_le hq with rfl | hq_pos
  · simp only [zero_div, poissonEntropy_zero, mul_one]
    rw [Real.log_div hz.ne' hlam.ne']; field_simp [hlam.ne']; ring
  · rw [poissonEntropy_of_pos (div_pos hq_pos hlam), poissonEntropy_of_pos (div_pos hq_pos hz),
      Real.log_div hq_pos.ne' hlam.ne', Real.log_div hz.ne' hlam.ne',
      Real.log_div hq_pos.ne' hz.ne']
    field_simp [hlam.ne', hz.ne']; ring

/-- **Optimality of $\dot{z}_1$ on the stoichiometric fiber $q_2 - q_1 = \dot{x}$** (Section 3.1.2
Lemma 1): for $\lambda_1, \lambda_2 > 0$, `calciumContractedLagrangian xdot lam₁ lam₂` is the
exact minimum of $\ell(q_1/\lambda_1)\lambda_1 + \ell(q_2/\lambda_2)\lambda_2$ over all
$q_1, q_2 \ge 0$ with $q_2 - q_1 = \dot{x}$. -/
theorem calciumContractedLagrangian_eq_inf {xdot lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    IsLeast
      { c : ℝ | ∃ q₁ q₂ : ℝ, 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ q₂ - q₁ = xdot ∧
        c = reactionCost lam₁ q₁ + reactionCost lam₂ q₂ }
      (calciumContractedLagrangian xdot lam₁ lam₂) := by
  let z₁ := calciumOptimalFluxOne xdot lam₁ lam₂
  have hz₁_pos : 0 < z₁ := calciumOptimalFluxOne_pos h₁ h₂
  have hz₂_pos : 0 < xdot + z₁ := add_calciumOptimalFluxOne_pos h₁ h₂
  refine ⟨⟨z₁, xdot + z₁, hz₁_pos.le, hz₂_pos.le, by ring, rfl⟩, ?_⟩
  rintro _ ⟨q₁, q₂, hq₁, hq₂, hdiff, rfl⟩
  have hq₂_eq : q₂ = xdot + q₁ := by linarith
  subst hq₂_eq; dsimp only [calciumContractedLagrangian]
  have ht₁ := reactionCost_sub_tangent h₁ hz₁_pos hq₁
  have ht₂ := reactionCost_sub_tangent h₂ hz₂_pos hq₂
  have hquad : (z₁ / lam₁) * ((xdot + z₁) / lam₂) = 1 := by
    calc _ = (z₁ * (xdot + z₁)) / (lam₁ * lam₂) := by ring
      _ = 1 := by rw [calciumOptimalFluxOne_quadratic h₁.le h₂.le, div_self (mul_pos h₁ h₂).ne']
  have hlog : Real.log (z₁ / lam₁) + Real.log ((xdot + z₁) / lam₂) = 0 := by
    rw [← Real.log_mul (div_pos hz₁_pos h₁).ne' (div_pos hz₂_pos h₂).ne', hquad, Real.log_one]
  have he₁ := mul_nonneg hz₁_pos.le (poissonEntropy_nonneg (div_nonneg hq₁ hz₁_pos.le))
  have he₂ := mul_nonneg hz₂_pos.le (poissonEntropy_nonneg (div_nonneg hq₂ hz₂_pos.le))
  linarith [show Real.log (z₁ / lam₁) * (q₁ - z₁) +
      Real.log ((xdot + z₁) / lam₂) * ((xdot + q₁) - (xdot + z₁)) = 0 by
    linear_combination (q₁ - z₁) * hlog]

/-- **Bridge between the general contracted Lagrangian and the closed-form calcium formula**:
on the strictly positive physical state region $0 < x_0 < 1$ and $0 < u_0 \le B_u$,
`contractedLagrangian (calciumPdmpSystem p) (fun _ ↦ xdot) x u` coincides with
`calciumContractedLagrangian xdot (calciumRate₁ p (x 0)) (calciumRate₂ p (u 0) (x 0))`. -/
theorem contractedLagrangian_calciumPdmpSystem (p : CalciumParams) (xdot : ℝ)
    {x : Fin 1 → ℝ} {u : Fin 2 → ℝ}
    (hx0 : 0 < x 0) (hx1 : x 0 < 1) (hu0 : 0 < u 0) (huB : u 0 ≤ calciumStateBoxBound p) :
    contractedLagrangian (calciumPdmpSystem p) (fun _ ↦ xdot) x u =
      calciumContractedLagrangian xdot (calciumRate₁ p (x 0)) (calciumRate₂ p (u 0) (x 0)) := by
  have h₁ : 0 < calciumRate₁ p (x 0) := mul_pos p.alpha_neg_pos hx0
  have h₂ : 0 < calciumRate₂ p (u 0) (x 0) :=
    mul_pos (mul_pos p.alpha_pos_pos hu0) (sub_pos.mpr hx1)
  have hr0 := calciumPdmpSystem_rate_zero p (u := u) hx0.le hx1.le
  have hr1 := calciumPdmpSystem_rate_one p hx0.le hx1.le hu0.le huB
  have hs0 : (calciumPdmpSystem p).stoich 0 0 = -1 := rfl
  have hs1 : (calciumPdmpSystem p).stoich 1 0 = 1 := rfl
  have hset : ((fun q ↦ fullLagrangian (calciumPdmpSystem p) q x u) ''
      fluxFiber (calciumPdmpSystem p) (fun _ ↦ xdot)) =
      { c : ℝ | ∃ q₁ q₂ : ℝ, 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ q₂ - q₁ = xdot ∧
        c = reactionCost (calciumRate₁ p (x 0)) q₁ +
          reactionCost (calciumRate₂ p (u 0) (x 0)) q₂ } := by
    ext c; constructor
    · rintro ⟨q, ⟨hq_nn, hq_bal⟩, rfl⟩
      refine ⟨q 0, q 1, hq_nn 0, hq_nn 1, ?_, ?_⟩
      · have hb := hq_bal 0; rw [Fin.sum_univ_two, hs0, hs1] at hb; linarith
      · dsimp only; rw [fullLagrangian_def, Fin.sum_univ_two, hr0, hr1]
    · rintro ⟨q₁, q₂, hq₁, hq₂, hdiff, rfl⟩
      refine ⟨![q₁, q₂], ⟨fun α ↦ by fin_cases α <;> simpa using ‹_›, fun i ↦ ?_⟩, ?_⟩
      · rw [Subsingleton.elim i 0, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hs0, hs1]; linarith
      · dsimp only; rw [fullLagrangian_def, Fin.sum_univ_two, hr0, hr1]; rfl
  change sInf ((fun q ↦ fullLagrangian (calciumPdmpSystem p) q x u) ''
      fluxFiber (calciumPdmpSystem p) (fun _ ↦ xdot)) = _
  rw [hset]
  exact (calciumContractedLagrangian_eq_inf h₁ h₂).csInf_eq

/-- First derivative $\frac{\partial \dot{z}_1}{\partial \dot{x}} =
-\frac{\dot{z}_1}{2\dot{z}_1 + \dot{x}}$ (Equation (57) of Section 3.1.2). -/
theorem hasDerivAt_calciumOptimalFluxOne (xdot : ℝ) {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    HasDerivAt (fun v : ℝ ↦ calciumOptimalFluxOne v lam₁ lam₂)
      (-calciumOptimalFluxOne xdot lam₁ lam₂ /
        (2 * calciumOptimalFluxOne xdot lam₁ lam₂ + xdot)) xdot := by
  have hdisc_pos : 0 < xdot ^ 2 + 4 * lam₁ * lam₂ := by positivity
  have hpoly : HasDerivAt (fun v : ℝ ↦ v ^ 2 + 4 * lam₁ * lam₂) (2 * xdot) xdot := by
    simpa using (hasDerivAt_pow 2 xdot).add_const (4 * lam₁ * lam₂)
  have hsqrt := hpoly.sqrt hdisc_pos.ne'
  have hfull := ((hasDerivAt_id xdot).neg.add hsqrt).div_const 2
  have hval : (-1 + 2 * xdot / (2 * Real.sqrt (xdot ^ 2 + 4 * lam₁ * lam₂))) / 2 =
      -calciumOptimalFluxOne xdot lam₁ lam₂ /
        (2 * calciumOptimalFluxOne xdot lam₁ lam₂ + xdot) := by
    rw [two_mul_calciumOptimalFluxOne_add_eq_sqrt, calciumOptimalFluxOne]
    have hsq_ne : Real.sqrt (xdot ^ 2 + 4 * lam₁ * lam₂) ≠ 0 := (Real.sqrt_pos.mpr hdisc_pos).ne'
    field_simp [hsq_ne]; ring
  rw [hval] at hfull; exact hfull

/-- First derivative $\frac{\partial \hat{L}}{\partial \dot{x}} =
\log\big(\frac{\dot{x} + \dot{z}_1}{\lambda_2}\big)$ (Equation (56) of Section 3.1.2). -/
theorem hasDerivAt_calciumContractedLagrangian_vel (xdot : ℝ) {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    HasDerivAt (fun v : ℝ ↦ calciumContractedLagrangian v lam₁ lam₂)
      (Real.log ((xdot + calciumOptimalFluxOne xdot lam₁ lam₂) / lam₂)) xdot := by
  let z₁ := calciumOptimalFluxOne xdot lam₁ lam₂
  let dz₁ := -z₁ / (2 * z₁ + xdot)
  have hz₁_pos : 0 < z₁ := calciumOptimalFluxOne_pos h₁ h₂
  have hz₂_pos : 0 < xdot + z₁ := add_calciumOptimalFluxOne_pos h₁ h₂
  have hdz₁ := hasDerivAt_calciumOptimalFluxOne xdot h₁ h₂
  have hterm₁ := HasDerivAt.comp (h₂ := fun q ↦ reactionCost lam₁ q)
    (h := fun v ↦ calciumOptimalFluxOne v lam₁ lam₂) xdot
    (hasDerivAt_reactionCost_vel h₁ hz₁_pos) hdz₁
  have hterm₂ := HasDerivAt.comp (h₂ := fun q ↦ reactionCost lam₂ q)
    (h := fun v ↦ v + calciumOptimalFluxOne v lam₁ lam₂) xdot
    (hasDerivAt_reactionCost_vel h₂ hz₂_pos) ((hasDerivAt_id xdot).add hdz₁)
  have hquad : (z₁ / lam₁) * ((xdot + z₁) / lam₂) = 1 := by
    calc (z₁ / lam₁) * ((xdot + z₁) / lam₂) = z₁ * (xdot + z₁) / (lam₁ * lam₂) := by ring
      _ = 1 := by rw [calciumOptimalFluxOne_quadratic h₁.le h₂.le, div_self (mul_pos h₁ h₂).ne']
  have hlog : Real.log (z₁ / lam₁) + Real.log ((xdot + z₁) / lam₂) = 0 := by
    rw [← Real.log_mul (div_pos hz₁_pos h₁).ne' (div_pos hz₂_pos h₂).ne', hquad, Real.log_one]
  convert hterm₁.add hterm₂ using 1
  · rfl
  · linear_combination -dz₁ * hlog

/-- Second derivative $\frac{\partial^2 \dot{z}_1}{\partial \dot{x}^2} =
\frac{\dot{z}_1}{(2\dot{z}_1 + \dot{x})^2}\big(1 + \frac{\dot{x}}{2\dot{z}_1 + \dot{x}}\big)$
(Equation (59) of Section 3.1.2). -/
theorem hasDerivAt_deriv_calciumOptimalFluxOne (xdot : ℝ) {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    HasDerivAt (fun v : ℝ ↦ deriv (fun w ↦ calciumOptimalFluxOne w lam₁ lam₂) v)
      (calciumOptimalFluxOne xdot lam₁ lam₂ /
        (2 * calciumOptimalFluxOne xdot lam₁ lam₂ + xdot) ^ 2 *
        (1 + xdot / (2 * calciumOptimalFluxOne xdot lam₁ lam₂ + xdot))) xdot := by
  have hcongr : (fun v : ℝ ↦ deriv (fun w ↦ calciumOptimalFluxOne w lam₁ lam₂) v) =
      fun v : ℝ ↦ -calciumOptimalFluxOne v lam₁ lam₂ /
        (2 * calciumOptimalFluxOne v lam₁ lam₂ + v) :=
    funext fun v ↦ (hasDerivAt_calciumOptimalFluxOne v h₁ h₂).deriv
  rw [hcongr]
  let z₁ := calciumOptimalFluxOne xdot lam₁ lam₂; let D := 2 * z₁ + xdot; let dz₁ := -z₁ / D
  have hD_pos : 0 < D := by
    rw [show D = Real.sqrt (xdot ^ 2 + 4 * lam₁ * lam₂) from
      two_mul_calciumOptimalFluxOne_add_eq_sqrt xdot lam₁ lam₂]
    exact Real.sqrt_pos.mpr (by positivity)
  have hdz₁ := hasDerivAt_calciumOptimalFluxOne xdot h₁ h₂
  have hquot : HasDerivAt (fun v : ℝ ↦ -calciumOptimalFluxOne v lam₁ lam₂ /
        (2 * calciumOptimalFluxOne v lam₁ lam₂ + v))
      ((-dz₁ * D - -z₁ * (2 * dz₁ + 1)) / D ^ 2) xdot :=
    hdz₁.neg.div ((hdz₁.const_mul 2).add (hasDerivAt_id xdot)) hD_pos.ne'
  have hval : (-dz₁ * D - -z₁ * (2 * dz₁ + 1)) / D ^ 2 = z₁ / D ^ 2 * (1 + xdot / D) := by
    dsimp only [dz₁]; field_simp [hD_pos.ne']; ring
  rw [hval] at hquot; exact hquot

/-- **Repaired second derivative $\frac{\partial^2 \hat{L}}{\partial \dot{x}^2} =
\frac{1}{\dot{x} + \dot{z}_1}\big(1 + \frac{\partial \dot{z}_1}{\partial \dot{x}}\big) =
\frac{1}{2\dot{z}_1 + \dot{x}}$** (Section 3.1.2 third Lemma, repairing the spurious $\lambda_1$
numerator factor in the printed formula). -/
theorem hasDerivAt_deriv_calciumContractedLagrangian_vel (xdot : ℝ) {lam₁ lam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    HasDerivAt (fun v : ℝ ↦ deriv (fun w ↦ calciumContractedLagrangian w lam₁ lam₂) v)
      ((xdot + calciumOptimalFluxOne xdot lam₁ lam₂)⁻¹ *
        (1 + (-calciumOptimalFluxOne xdot lam₁ lam₂ /
          (2 * calciumOptimalFluxOne xdot lam₁ lam₂ + xdot)))) xdot := by
  have hcongr : (fun v : ℝ ↦ deriv (fun w ↦ calciumContractedLagrangian w lam₁ lam₂) v) =
      fun v : ℝ ↦ Real.log ((v + calciumOptimalFluxOne v lam₁ lam₂) / lam₂) :=
    funext fun v ↦ (hasDerivAt_calciumContractedLagrangian_vel v h₁ h₂).deriv
  rw [hcongr]
  let z₁ := calciumOptimalFluxOne xdot lam₁ lam₂; let dz₁ := -z₁ / (2 * z₁ + xdot)
  have hz₂_pos : 0 < xdot + z₁ := add_calciumOptimalFluxOne_pos h₁ h₂
  have harg := ((hasDerivAt_id xdot).add (hasDerivAt_calciumOptimalFluxOne xdot h₁ h₂)).div_const
    lam₂
  have hcomp := (Real.hasDerivAt_log (div_pos hz₂_pos h₂).ne').comp xdot harg
  have hval : ((xdot + z₁) / lam₂)⁻¹ * ((1 + dz₁) / lam₂) = (xdot + z₁)⁻¹ * (1 + dz₁) := by
    field_simp [hz₂_pos.ne', h₂.ne']
  rw [hval] at hcomp; exact hcomp

/-- Mixed partial derivative identity for
$\frac{\partial}{\partial \theta}\frac{\partial \hat{L}}{\partial \dot{x}}$ with respect to any
parameter $\theta \in \{x, u_1, u_2\}$ (Equations (61)–(62) of Section 3.1.2):
$\frac{\partial^2 \hat{L}}{\partial \dot{x} \partial \theta} =
-\frac{\partial \lambda_1}{\partial \theta}\frac{1}{\lambda_1}
\frac{\partial \dot{z}_1}{\partial \dot{x}} -
\frac{\partial \lambda_2}{\partial \theta}\frac{1}{\lambda_2}
\big(1 + \frac{\partial \dot{z}_1}{\partial \dot{x}}\big)$. -/
theorem calciumContractedLagrangian_mixed_partial_eq (xdot : ℝ) {lam₁ lam₂ dlam₁ dlam₂ : ℝ}
    (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    let z₁ := calciumOptimalFluxOne xdot lam₁ lam₂
    let dz₁ := -z₁ / (2 * z₁ + xdot)
    let dz₁_dtheta := (dlam₁ * lam₂ + lam₁ * dlam₂) / (2 * z₁ + xdot)
    dz₁_dtheta / (xdot + z₁) - dlam₂ / lam₂ =
      -dlam₁ * (1 / lam₁) * dz₁ - dlam₂ * (1 / lam₂) * (1 + dz₁) := by
  intro z₁ dz₁ dz₁_dtheta
  have hz₂_pos : 0 < xdot + z₁ := add_calciumOptimalFluxOne_pos h₁ h₂
  have hD_pos : 0 < 2 * z₁ + xdot := by
    rw [show 2 * z₁ + xdot = Real.sqrt (xdot ^ 2 + 4 * lam₁ * lam₂) from
      two_mul_calciumOptimalFluxOne_add_eq_sqrt xdot lam₁ lam₂]
    exact Real.sqrt_pos.mpr (by positivity)
  have hquad := calciumOptimalFluxOne_quadratic (xdot := xdot) h₁.le h₂.le
  dsimp only [dz₁_dtheta, dz₁]; field_simp [h₁.ne', h₂.ne', hz₂_pos.ne', hD_pos.ne']
  linear_combination -(lam₂ * dlam₁ + lam₁ * dlam₂) * hquad

private lemma hasDerivAt_calciumOptimalFluxOne_param (xdot : ℝ)
    {lam₁ lam₂ : ℝ → ℝ} {dlam₁ dlam₂ θ : ℝ}
    (h₁ : 0 < lam₁ θ) (h₂ : 0 < lam₂ θ)
    (hlam₁ : HasDerivAt lam₁ dlam₁ θ) (hlam₂ : HasDerivAt lam₂ dlam₂ θ) :
    HasDerivAt (fun r ↦ calciumOptimalFluxOne xdot (lam₁ r) (lam₂ r))
      ((dlam₁ * lam₂ θ + lam₁ θ * dlam₂) /
        (2 * calciumOptimalFluxOne xdot (lam₁ θ) (lam₂ θ) + xdot)) θ := by
  have hdisc_pos : 0 < xdot ^ 2 + 4 * lam₁ θ * lam₂ θ := by positivity
  have hprod : HasDerivAt (fun r ↦ 4 * lam₁ r * lam₂ r)
      (4 * (dlam₁ * lam₂ θ + lam₁ θ * dlam₂)) θ := by
    simpa [mul_assoc] using (hlam₁.mul hlam₂).const_mul 4
  have hfull := (((hprod.const_add (xdot ^ 2)).sqrt hdisc_pos.ne').const_add (-xdot)).div_const 2
  have hval : (4 * (dlam₁ * lam₂ θ + lam₁ θ * dlam₂)) /
        (2 * Real.sqrt (xdot ^ 2 + 4 * lam₁ θ * lam₂ θ)) / 2 =
      (dlam₁ * lam₂ θ + lam₁ θ * dlam₂) /
        (2 * calciumOptimalFluxOne xdot (lam₁ θ) (lam₂ θ) + xdot) := by
    rw [two_mul_calciumOptimalFluxOne_add_eq_sqrt]
    have hsq_ne : Real.sqrt (xdot ^ 2 + 4 * lam₁ θ * lam₂ θ) ≠ 0 :=
      (Real.sqrt_pos.mpr hdisc_pos).ne'
    field_simp [hsq_ne]; ring
  rw [hval] at hfull; exact hfull

private lemma hasDerivAt_reactionCost_comp {lam q : ℝ → ℝ} {dlam dq θ : ℝ}
    (hlam_pos : 0 < lam θ) (hq_pos : 0 < q θ)
    (hlam : HasDerivAt lam dlam θ) (hq : HasDerivAt q dq θ) :
    HasDerivAt (fun r ↦ reactionCost (lam r) (q r))
      (dq * Real.log (q θ / lam θ) + (1 - q θ / lam θ) * dlam) θ := by
  have hev : ∀ᶠ r in 𝓝 θ, reactionCost (lam r) (q r) =
      q r * Real.log (q r) - q r * Real.log (lam r) - q r + lam r := by
    filter_upwards [hlam.continuousAt.eventually (eventually_gt_nhds hlam_pos),
      hq.continuousAt.eventually (eventually_gt_nhds hq_pos)] with r hr₁ hr₂
    rw [reactionCost_of_pos hr₁, poissonEntropy_of_pos (div_pos hr₂ hr₁),
      Real.log_div hr₂.ne' hr₁.ne']
    field_simp [hr₁.ne']
  have hd : HasDerivAt (fun r ↦ q r * Real.log (q r) - q r * Real.log (lam r) - q r + lam r)
      ((dq * Real.log (q θ) + q θ * (dq / q θ)) -
        (dq * Real.log (lam θ) + q θ * (dlam / lam θ)) - dq + dlam) θ :=
    (((hq.mul (hq.log hq_pos.ne')).sub (hq.mul (hlam.log hlam_pos.ne'))).sub hq).add hlam
  have hval : (dq * Real.log (q θ) + q θ * (dq / q θ)) -
        (dq * Real.log (lam θ) + q θ * (dlam / lam θ)) - dq + dlam =
      dq * Real.log (q θ / lam θ) + (1 - q θ / lam θ) * dlam := by
    rw [Real.log_div hq_pos.ne' hlam_pos.ne']; field_simp [hq_pos.ne', hlam_pos.ne']; ring
  rw [hval] at hd; exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_calciumContractedLagrangian_param (xdot : ℝ)
    {lam₁ lam₂ : ℝ → ℝ} {dlam₁ dlam₂ θ : ℝ}
    (h₁ : 0 < lam₁ θ) (h₂ : 0 < lam₂ θ)
    (hlam₁ : HasDerivAt lam₁ dlam₁ θ) (hlam₂ : HasDerivAt lam₂ dlam₂ θ) :
    HasDerivAt (fun r ↦ calciumContractedLagrangian xdot (lam₁ r) (lam₂ r))
      ((1 - calciumOptimalFluxOne xdot (lam₁ θ) (lam₂ θ) / lam₁ θ) * dlam₁ +
        (1 - (xdot + calciumOptimalFluxOne xdot (lam₁ θ) (lam₂ θ)) / lam₂ θ) * dlam₂) θ := by
  let z₁ := calciumOptimalFluxOne xdot (lam₁ θ) (lam₂ θ)
  have hz₁_pos : 0 < z₁ := calciumOptimalFluxOne_pos h₁ h₂
  have hz₂_pos : 0 < xdot + z₁ := add_calciumOptimalFluxOne_pos h₁ h₂
  have hdz₁ := hasDerivAt_calciumOptimalFluxOne_param xdot h₁ h₂ hlam₁ hlam₂
  have hsum := (hasDerivAt_reactionCost_comp h₁ hz₁_pos hlam₁ hdz₁).add
    (hasDerivAt_reactionCost_comp h₂ hz₂_pos hlam₂ (hdz₁.const_add xdot))
  have hquad : (z₁ / lam₁ θ) * ((xdot + z₁) / lam₂ θ) = 1 := by
    calc (z₁ / lam₁ θ) * ((xdot + z₁) / lam₂ θ) = z₁ * (xdot + z₁) / (lam₁ θ * lam₂ θ) := by ring
      _ = 1 := by rw [calciumOptimalFluxOne_quadratic h₁.le h₂.le, div_self (mul_pos h₁ h₂).ne']
  have hlog : Real.log (z₁ / lam₁ θ) + Real.log ((xdot + z₁) / lam₂ θ) = 0 := by
    rw [← Real.log_mul (div_pos hz₁_pos h₁).ne' (div_pos hz₂_pos h₂).ne', hquad, Real.log_one]
  convert hsum using 1
  · rfl
  · dsimp only [z₁] at hlog
    linear_combination -((dlam₁ * lam₂ θ + lam₁ θ * dlam₂) /
      (2 * calciumOptimalFluxOne xdot (lam₁ θ) (lam₂ θ) + xdot)) * hlog

/-- **Mixed partial derivative $\frac{\partial}{\partial \theta}
\frac{\partial \hat{L}}{\partial \dot{x}}$** (Equations (61)–(62) of Section 3.1.2):
for smoothly varying positive rates $\lambda_1(\theta), \lambda_2(\theta) > 0$,
$\frac{d}{d\theta}\frac{\partial \hat{L}}{\partial \dot{x}}(\dot{x}, \lambda_1(\theta),
\lambda_2(\theta)) = -\frac{\lambda_1'}{\lambda_1}\frac{\partial \dot{z}_1}{\partial \dot{x}} -
\frac{\lambda_2'}{\lambda_2}\big(1 + \frac{\partial \dot{z}_1}{\partial \dot{x}}\big)$. -/
theorem hasDerivAt_deriv_calciumContractedLagrangian_param (xdot : ℝ)
    {lam₁ lam₂ : ℝ → ℝ} {dlam₁ dlam₂ θ : ℝ}
    (h₁ : 0 < lam₁ θ) (h₂ : 0 < lam₂ θ)
    (hlam₁ : HasDerivAt lam₁ dlam₁ θ) (hlam₂ : HasDerivAt lam₂ dlam₂ θ) :
    let z₁ := calciumOptimalFluxOne xdot (lam₁ θ) (lam₂ θ)
    let dz₁ := -z₁ / (2 * z₁ + xdot)
    HasDerivAt
      (fun r ↦ deriv (fun v ↦ calciumContractedLagrangian v (lam₁ r) (lam₂ r)) xdot)
      (-dlam₁ * (1 / lam₁ θ) * dz₁ - dlam₂ * (1 / lam₂ θ) * (1 + dz₁)) θ := by
  intro z₁ dz₁
  have hz₂_pos : 0 < xdot + z₁ := add_calciumOptimalFluxOne_pos h₁ h₂
  have hev : ∀ᶠ r in 𝓝 θ,
      deriv (fun v ↦ calciumContractedLagrangian v (lam₁ r) (lam₂ r)) xdot =
        Real.log (xdot + calciumOptimalFluxOne xdot (lam₁ r) (lam₂ r)) - Real.log (lam₂ r) := by
    filter_upwards [hlam₁.continuousAt.eventually (eventually_gt_nhds h₁),
      hlam₂.continuousAt.eventually (eventually_gt_nhds h₂)] with r hr₁ hr₂
    rw [(hasDerivAt_calciumContractedLagrangian_vel xdot hr₁ hr₂).deriv,
      Real.log_div (add_calciumOptimalFluxOne_pos hr₁ hr₂).ne' hr₂.ne']
  have hdz₁ := hasDerivAt_calciumOptimalFluxOne_param xdot h₁ h₂ hlam₁ hlam₂
  have hlog_diff := ((hdz₁.const_add xdot).log hz₂_pos.ne').sub (hlam₂.log h₂.ne')
  rw [calciumContractedLagrangian_mixed_partial_eq xdot (dlam₁ := dlam₁) (dlam₂ := dlam₂) h₁ h₂]
    at hlog_diff
  exact hlog_diff.congr_of_eventuallyEq hev

/-! ### 4. Optimal First-Hitting-Time Trajectory Boundary Value Problem (Section 3.1.3) -/

/-- Admissible smooth trajectory family $\mathcal{A}$ on $[0, T]$ for the calcium wave
first-hitting-time problem (Equations (63)–(67) of Section 3.1.3):
$x(0) = x^*$, $x(T) = \hat{x}$, $u(0) = u^*$, and $\dot{u}(t) = A(u(t), x(t))$. -/
structure CalciumOptimalAdmissible (p : CalciumParams) (T xStar xHat u₁Star u₂Star : ℝ)
    (x u₁ u₂ : ℝ → ℝ) : Prop where
  x_init : x 0 = xStar
  x_target : x T = xHat
  u₁_init : u₁ 0 = u₁Star
  u₂_init : u₂ 0 = u₂Star
  u₁_ode : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt u₁ (calciumDrift₁ p (u₁ t) (u₂ t) (x t)) t
  u₂_ode : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt u₂ (calciumDrift₂ p (u₁ t) (u₂ t) (x t)) t

/-- Shooting boundary value problem on $[0, T]$ comprising the admissible path constraints,
the reduced Euler-Lagrange ODEs for $x(t)$ and the Lagrange multipliers $(\eta^1(t), \eta^2(t))$,
and the terminal transversality conditions $\eta^1(T) = 0$ and $\eta^2(T) = 0$
(Equations (54)–(55) and (63)–(69) of Section 3.1.2–3.1.3). -/
structure CalciumShootingBVP (p : CalciumParams) (T xStar xHat u₁Star u₂Star : ℝ)
    (x u₁ u₂ η₁ η₂ etadot₁ etadot₂
      dLhat_dx dLhat_du₁ dLhat_du₂ d_dt_dLhat_dxdot
      dA₁_dx dA₂_dx dA₁_du₁ dA₂_du₁ dA₁_du₂ dA₂_du₂ : ℝ → ℝ) : Prop extends
    CalciumOptimalAdmissible p T xStar xHat u₁Star u₂Star x u₁ u₂ where
  /-- Euler-Lagrange momentum equation for open-channel fraction $x(t)$:
  $\frac{\partial \hat{L}}{\partial x} + \eta^1 \frac{\partial A^1}{\partial x} +
  \eta^2 \frac{\partial A^2}{\partial x} =
  \frac{d}{dt}\frac{\partial \hat{L}}{\partial \dot{x}}$. -/
  x_el_ode : ∀ t ∈ uIcc (0 : ℝ) T,
    dLhat_dx t + η₁ t * dA₁_dx t + η₂ t * dA₂_dx t = d_dt_dLhat_dxdot t
  /-- First adjoint ODE $\dot{\eta}^1 + \frac{\partial \hat{L}}{\partial u_1} +
  \eta^1 \frac{\partial A^1}{\partial u_1} + \eta^2 \frac{\partial A^2}{\partial u_1} = 0$. -/
  eta₁_ode : ∀ t ∈ uIcc (0 : ℝ) T,
    dLhat_du₁ t + etadot₁ t + η₁ t * dA₁_du₁ t + η₂ t * dA₂_du₁ t = 0
  /-- Second adjoint ODE $\dot{\eta}^2 + \frac{\partial \hat{L}}{\partial u_2} +
  \eta^1 \frac{\partial A^1}{\partial u_2} + \eta^2 \frac{\partial A^2}{\partial u_2} = 0$. -/
  eta₂_ode : ∀ t ∈ uIcc (0 : ℝ) T,
    dLhat_du₂ t + etadot₂ t + η₁ t * dA₁_du₂ t + η₂ t * dA₂_du₂ t = 0
  /-- Terminal transversality $\eta^1(T) = 0$. -/
  eta₁_terminal : η₁ T = 0
  /-- Terminal transversality $\eta^2(T) = 0$. -/
  eta₂_terminal : η₂ T = 0

/-- **Specialization of `ReducedEulerLagrangeSystem` to `CalciumShootingBVP`**
(Section 3.1.2–3.1.3): any admissible trajectory $(x, u_1, u_2, \eta^1, \eta^2)$ satisfying
`ReducedEulerLagrangeSystem` for `calciumPdmpSystem p` solves `CalciumShootingBVP`. -/
theorem calciumShootingBVP_of_reducedEulerLagrangeSystem (p : CalciumParams)
    {T xStar xHat u₁Star u₂Star : ℝ} {x xdot xddot : ℝ → Fin 1 → ℝ}
    {u udot η etadot : ℝ → Fin 2 → ℝ} {dLhat_dx dLhat_dxdot d_dt_dLhat_dxdot : ℝ → Fin 1 → ℝ}
    {dLhat_du : ℝ → Fin 2 → ℝ} {dA_dx : ℝ → Fin 2 → Fin 1 → ℝ} {dA_du : ℝ → Fin 2 → Fin 2 → ℝ}
    {d2Lhat_dxdot2 d2Lhat_dxdot_dx : ℝ → Fin 1 → Fin 1 → ℝ}
    {d2Lhat_dxdot_du : ℝ → Fin 1 → Fin 2 → ℝ}
    (hadm : CalciumOptimalAdmissible p T xStar xHat u₁Star u₂Star
      (fun t ↦ x t 0) (fun t ↦ u t 0) (fun t ↦ u t 1))
    (hrel : ReducedEulerLagrangeSystem (calciumPdmpSystem p) T x xdot xddot u udot η etadot
      dLhat_dx dLhat_dxdot d_dt_dLhat_dxdot dLhat_du dA_dx dA_du
      d2Lhat_dxdot2 d2Lhat_dxdot_dx d2Lhat_dxdot_du) :
    CalciumShootingBVP p T xStar xHat u₁Star u₂Star (fun t ↦ x t 0) (fun t ↦ u t 0)
      (fun t ↦ u t 1) (fun t ↦ η t 0) (fun t ↦ η t 1) (fun t ↦ etadot t 0) (fun t ↦ etadot t 1)
      (fun t ↦ dLhat_dx t 0) (fun t ↦ dLhat_du t 0) (fun t ↦ dLhat_du t 1)
      (fun t ↦ d_dt_dLhat_dxdot t 0) (fun t ↦ dA_dx t 0 0) (fun t ↦ dA_dx t 1 0)
      (fun t ↦ dA_du t 0 0) (fun t ↦ dA_du t 1 0) (fun t ↦ dA_du t 0 1) (fun t ↦ dA_du t 1 1) where
  toCalciumOptimalAdmissible := hadm
  x_el_ode t ht := by
    have h := hrel.conc_euler_lagrange t ht 0; rw [Fin.sum_univ_two] at h; linarith
  eta₁_ode t ht := by have h := hrel.adjoint_ode t ht 0; rw [Fin.sum_univ_two] at h; linarith
  eta₂_ode t ht := by have h := hrel.adjoint_ode t ht 1; rw [Fin.sum_univ_two] at h; linarith
  eta₁_terminal := hrel.adjoint_terminal 0
  eta₂_terminal := hrel.adjoint_terminal 1

private lemma hasDerivAt_calciumDrift_pair (p : CalciumParams) {u₁ u₂ x : ℝ → ℝ} {a d₁ : ℝ}
    (hd1 : HasDerivAt (fun r ↦ calciumDrift₁ p (u₁ r) (u₂ r) (x r)) d₁ a)
    {xF : ℝ → Fin 1 → ℝ} {uF : ℝ → Fin 2 → ℝ}
    (hmem : ∀ᶠ r in 𝓝 a, 0 ≤ xF r 0 ∧ xF r 0 ≤ 1 ∧ 0 ≤ uF r 0 ∧
      uF r 0 ≤ calciumStateBoxBound p ∧ 0 ≤ uF r 1 ∧ uF r 1 ≤ calciumStateBoxBound p ∧
      xF r 0 = x r ∧ uF r 0 = u₁ r ∧ uF r 1 = u₂ r) (k : Fin 2) :
    HasDerivAt (fun r ↦ (calciumPdmpSystem p).drift (uF r) (xF r) k)
      (if k = 0 then d₁ else -p.gamma * d₁) a := by
  fin_cases k
  · change HasDerivAt (fun r ↦ (calciumPdmpSystem p).drift (uF r) (xF r) 0) d₁ a
    refine hd1.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with r ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    simpa [h7, h8, h9] using calciumPdmpSystem_drift_zero p h1 h2 h3 h4 h5 h6
  · change HasDerivAt (fun r ↦ (calciumPdmpSystem p).drift (uF r) (xF r) 1) (-p.gamma * d₁) a
    have hfun : (fun r ↦ calciumDrift₂ p (u₁ r) (u₂ r) (x r)) =
        fun r ↦ -p.gamma * calciumDrift₁ p (u₁ r) (u₂ r) (x r) :=
      funext fun r ↦ by linarith [calcium_drift_conservation p (u₁ r) (u₂ r) (x r)]
    have hd2 : HasDerivAt (fun r ↦ calciumDrift₂ p (u₁ r) (u₂ r) (x r)) (-p.gamma * d₁) a :=
      hfun ▸ hd1.const_mul (-p.gamma)
    refine hd2.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with r ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    simpa [h7, h8, h9] using calciumPdmpSystem_drift_one p h1 h2 h3 h4 h5 h6

/-- **Unconditional non-degenerate joint witness for `CalciumOptimalAdmissible`,
`ReducedEulerLagrangeSystem`, and `CalciumShootingBVP`**: on `standardCalciumParams` over
$[0, 1]$, a positive interior steady state $(x^*, u_1^*, u_2^*) \in (0, 1) \times (0, B_u)^2$
inhabits `CalciumOptimalAdmissible`, all first- and second-partial derivative fields of
`ReducedEulerLagrangeSystem (calciumPdmpSystem standardCalciumParams)`, and hence
`CalciumShootingBVP` via `calciumShootingBVP_of_reducedEulerLagrangeSystem`. -/
theorem exists_nonvacuous_calciumShootingBVP :
    ∃ (p : CalciumParams) (T xStar u₁Star u₂Star : ℝ) (x xdot xddot : ℝ → Fin 1 → ℝ)
      (u udot η etadot : ℝ → Fin 2 → ℝ) (dLhat_dx dLhat_dxdot d_dt_dLhat_dxdot : ℝ → Fin 1 → ℝ)
      (dLhat_du : ℝ → Fin 2 → ℝ) (dA_dx : ℝ → Fin 2 → Fin 1 → ℝ) (dA_du : ℝ → Fin 2 → Fin 2 → ℝ)
      (d2Lhat_dxdot2 d2Lhat_dxdot_dx : ℝ → Fin 1 → Fin 1 → ℝ)
      (d2Lhat_dxdot_du : ℝ → Fin 1 → Fin 2 → ℝ),
      0 < T ∧ 0 < xStar ∧ xStar < 1 ∧ 0 < u₁Star ∧ 0 < u₂Star ∧
      IsCalciumSteadyState p xStar u₁Star u₂Star ∧
      CalciumOptimalAdmissible p T xStar xStar u₁Star u₂Star
        (fun t ↦ x t 0) (fun t ↦ u t 0) (fun t ↦ u t 1) ∧
      ReducedEulerLagrangeSystem (calciumPdmpSystem p) T x xdot xddot u udot η etadot
        dLhat_dx dLhat_dxdot d_dt_dLhat_dxdot dLhat_du dA_dx dA_du
        d2Lhat_dxdot2 d2Lhat_dxdot_dx d2Lhat_dxdot_du ∧
      CalciumShootingBVP p T xStar xStar u₁Star u₂Star (fun t ↦ x t 0) (fun t ↦ u t 0)
        (fun t ↦ u t 1) (fun t ↦ η t 0) (fun t ↦ η t 1) (fun t ↦ etadot t 0) (fun t ↦ etadot t 1)
        (fun t ↦ dLhat_dx t 0) (fun t ↦ dLhat_du t 0) (fun t ↦ dLhat_du t 1)
        (fun t ↦ d_dt_dLhat_dxdot t 0) (fun t ↦ dA_dx t 0 0) (fun t ↦ dA_dx t 1 0)
        (fun t ↦ dA_du t 0 0) (fun t ↦ dA_du t 1 0) (fun t ↦ dA_du t 0 1) (fun t ↦ dA_du t 1 1)
          := by
  let p := standardCalciumParams
  obtain ⟨xStar, u₁Star, u₂Star, hss⟩ := exists_calcium_steadyState p
  obtain ⟨hx_eq, hu₂_eq, hu₁_le, _⟩ := steadyState_reduced_coords hss
  have hu₁_pos : 0 < u₁Star := by
    rcases eq_or_lt_of_le hss.u₁_nonneg with h0 | hpos
    · exfalso; have hx0 : xStar = 0 := by rw [hx_eq, ← h0, calciumEquilibriumOpen]; simp
      have hu2 : u₂Star = p.totalCalcium := by rw [hu₂_eq, ← h0]; ring
      have hd1 := hss.drift₁_zero
      rw [calciumDrift₁, sercaFlux, leakFlux, hx0, ← h0, hu2] at hd1
      simp only [mul_zero, zero_mul, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div] at hd1
      linarith [mul_pos p.k_leak_pos p.totalCalcium_pos]
    · exact hpos
  have hden_pos : 0 < p.alpha_neg + p.alpha_pos * u₁Star := by
    linarith [p.alpha_neg_pos, mul_pos p.alpha_pos_pos hu₁_pos]
  have hx_pos : 0 < xStar := by
    rw [hx_eq, calciumEquilibriumOpen]; exact div_pos (mul_pos p.alpha_pos_pos hu₁_pos) hden_pos
  have hx_lt : xStar < 1 := by
    rw [hx_eq, calciumEquilibriumOpen, div_lt_one hden_pos]; linarith [p.alpha_neg_pos]
  have hu₂_pos : 0 < u₂Star := by
    have := (le_div_iff₀ (by linarith [p.gamma_pos])).mp hu₁_le; linarith [hu₂_eq]
  have hu₁_lt_B : u₁Star < calciumStateBoxBound p := by
    have : u₁Star ≤ p.totalCalcium / p.gamma :=
      (le_div_iff₀ p.gamma_pos).mpr (by linarith [hss.conserved, hss.u₂_nonneg])
    dsimp only [calciumStateBoxBound]; linarith [p.totalCalcium_pos]
  have hu₂_lt_B : u₂Star < calciumStateBoxBound p := by
    have : u₂Star ≤ p.totalCalcium := by
      linarith [hss.conserved, mul_nonneg p.gamma_pos.le hss.u₁_nonneg]
    dsimp only [calciumStateBoxBound]; linarith [div_nonneg p.totalCalcium_pos.le p.gamma_pos.le]
  have hlam_eq : calciumRate₁ p xStar = calciumRate₂ p u₁Star xStar := by
    linarith [hss.rate_balance]
  have hlam₁_pos : 0 < calciumRate₁ p xStar := mul_pos p.alpha_neg_pos hx_pos
  have hlam₂_pos : 0 < calciumRate₂ p u₁Star xStar := hlam_eq ▸ hlam₁_pos
  have hz₁_eq : calciumOptimalFluxOne 0 (calciumRate₁ p xStar) (calciumRate₂ p u₁Star xStar) =
      calciumRate₁ p xStar := by
    rw [← hlam_eq, calciumOptimalFluxOne, show (0 : ℝ) ^ 2 +
        4 * calciumRate₁ p xStar * calciumRate₁ p xStar = (2 * calciumRate₁ p xStar) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]; ring
  let lam := calciumRate₁ p xStar; let dz₁ := -lam / (2 * lam + 0)
  let x : ℝ → Fin 1 → ℝ := fun _ _ ↦ xStar
  let u : ℝ → Fin 2 → ℝ := fun _ j ↦ if j = 0 then u₁Star else u₂Star
  let dA₁_dx_v := p.k_f * (u₂Star - u₁Star); let dA₁_du₂_v := p.k_f * xStar + p.k_leak
  let dA₁_du₁_v := -p.k_f * xStar -
    2 * p.V_s * p.K_s ^ 2 * u₁Star / (p.K_s ^ 2 + u₁Star ^ 2) ^ 2 - p.k_leak
  let dA_dx : ℝ → Fin 2 → Fin 1 → ℝ := fun _ k _ ↦ if k = 0 then dA₁_dx_v else -p.gamma * dA₁_dx_v
  let dA_du : ℝ → Fin 2 → Fin 2 → ℝ := fun _ k j ↦
    let v := if j = 0 then dA₁_du₁_v else dA₁_du₂_v; if k = 0 then v else -p.gamma * v
  let d2L_vv : ℝ → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ (0 + lam)⁻¹ * (1 + dz₁)
  let d2L_vx : ℝ → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦
    -p.alpha_neg * (1 / lam) * dz₁ - (-p.alpha_pos * u₁Star) * (1 / lam) * (1 + dz₁)
  let d2L_vu : ℝ → Fin 1 → Fin 2 → ℝ := fun _ _ j ↦
    if j = 0 then -0 * (1 / lam) * dz₁ - (p.alpha_pos * (1 - xStar)) * (1 / lam) * (1 + dz₁) else 0
  have hupd0 : ∀ (f : Fin 1 → ℝ) (r : ℝ), Function.update f 0 r = fun _ ↦ r := fun f r ↦
    funext fun k ↦ by rw [Subsingleton.elim k 0, Function.update_self]
  have hadm : CalciumOptimalAdmissible p 1 xStar xStar u₁Star u₂Star
      (fun t ↦ x t 0) (fun t ↦ u t 0) (fun t ↦ u t 1) :=
    { x_init := rfl, x_target := rfl, u₁_init := rfl, u₂_init := rfl
      u₁_ode := fun t _ ↦ by simpa [x, u, hss.drift₁_zero] using hasDerivAt_const t u₁Star
      u₂_ode := fun t _ ↦ by simpa [x, u, hss.drift₂_zero] using hasDerivAt_const t u₂Star }
  have hrate1_x : HasDerivAt (fun r ↦ calciumRate₁ p r) p.alpha_neg xStar := by
    simpa [calciumRate₁] using (hasDerivAt_id xStar).const_mul p.alpha_neg
  have hrate2_x : HasDerivAt (fun r ↦ calciumRate₂ p u₁Star r) (-p.alpha_pos * u₁Star) xStar := by
    have h := ((hasDerivAt_const xStar (1 : ℝ)).sub (hasDerivAt_id xStar)).const_mul
      (p.alpha_pos * u₁Star)
    simpa [calciumRate₂, mul_sub] using h
  have hrate2_u : HasDerivAt (fun r ↦ calciumRate₂ p r xStar) (p.alpha_pos * (1 - xStar))
      u₁Star := by
    simpa [calciumRate₂] using ((hasDerivAt_id u₁Star).const_mul p.alpha_pos).mul_const (1 - xStar)
  have hrel : ReducedEulerLagrangeSystem (calciumPdmpSystem p) 1 x (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      u (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) dA_dx dA_du d2L_vv d2L_vx d2L_vu :=
    { conc_euler_lagrange := fun _ _ _ ↦ by simp
      adjoint_ode := fun _ _ _ ↦ by simp
      slow_ode := fun _ _ j ↦ by
        fin_cases j
        · change 0 - (calciumPdmpSystem p).drift (u 0) (x 0) 0 = 0
          rw [calciumPdmpSystem_drift_zero p hx_pos.le hx_lt.le hu₁_pos.le hu₁_lt_B.le
            hu₂_pos.le hu₂_lt_B.le]; simp [x, u, hss.drift₁_zero]
        · change 0 - (calciumPdmpSystem p).drift (u 0) (x 0) 1 = 0
          rw [calciumPdmpSystem_drift_one p hx_pos.le hx_lt.le hu₁_pos.le hu₁_lt_B.le
            hu₂_pos.le hu₂_lt_B.le]; simp [x, u, hss.drift₂_zero]
      adjoint_terminal := fun _ ↦ rfl, momentum_chain_rule := fun _ _ _ ↦ by simp
      x_deriv := fun t _ _ ↦ hasDerivAt_const t xStar
      xdot_deriv := fun t _ _ ↦ hasDerivAt_const t 0
      u_deriv := fun t _ j ↦ hasDerivAt_const t (u t j)
      eta_deriv := fun t _ _ ↦ hasDerivAt_const t 0
      dLhat_dxdot_time_deriv := fun t _ _ ↦ hasDerivAt_const t 0
      dLhat_dxdot_deriv := fun _ _ i ↦ by
        rw [Subsingleton.elim i 0]
        rw [show (fun r ↦ contractedLagrangian (calciumPdmpSystem p)
            (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 r) (x 0) (u 0)) =
            fun r ↦ calciumContractedLagrangian r (calciumRate₁ p xStar)
              (calciumRate₂ p u₁Star xStar) from funext fun r ↦ by
          rw [hupd0]
          exact contractedLagrangian_calciumPdmpSystem p r hx_pos hx_lt hu₁_pos hu₁_lt_B.le]
        have hd := hasDerivAt_calciumContractedLagrangian_vel 0 hlam₁_pos hlam₂_pos
        have h0 : Real.log ((0 + calciumOptimalFluxOne 0 (calciumRate₁ p xStar)
            (calciumRate₂ p u₁Star xStar)) / calciumRate₂ p u₁Star xStar) = 0 := by
          rw [hz₁_eq, ← hlam_eq, zero_add, div_self hlam₁_pos.ne', Real.log_one]
        rw [h0] at hd; exact hd
      dLhat_dx_deriv := fun _ _ i ↦ by
        rw [Subsingleton.elim i 0]
        have hd := hasDerivAt_calciumContractedLagrangian_param 0 hlam₁_pos hlam₂_pos
          hrate1_x hrate2_x
        rw [hz₁_eq, ← hlam_eq, zero_add, div_self hlam₁_pos.ne', sub_self, zero_mul, zero_mul,
          add_zero] at hd
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hx_pos hx_lt] with r ⟨hr0, hr1⟩
        simpa [u] using contractedLagrangian_calciumPdmpSystem p 0 (x := Function.update (x 0) 0 r)
          (u := u 0) (by simpa using hr0) (by simpa using hr1) (by simpa [u] using hu₁_pos)
          (by simpa [u] using hu₁_lt_B.le)
      dLhat_du_deriv := fun _ _ j ↦ by
        fin_cases j
        · have hd := hasDerivAt_calciumContractedLagrangian_param 0
            (lam₁ := fun _ ↦ calciumRate₁ p xStar) (lam₂ := fun r ↦ calciumRate₂ p r xStar)
            hlam₁_pos hlam₂_pos (hasDerivAt_const u₁Star (calciumRate₁ p xStar)) hrate2_u
          rw [hz₁_eq, ← hlam_eq, zero_add, div_self hlam₁_pos.ne', sub_self, zero_mul, zero_mul,
            add_zero] at hd
          refine hd.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hu₁_pos hu₁_lt_B] with r ⟨hr0, hrB⟩
          simpa [x] using contractedLagrangian_calciumPdmpSystem p 0 (x := x 0)
            (u := Function.update (u 0) 0 r) (by simpa [x] using hx_pos) (by simpa [x] using hx_lt)
            (by simpa using hr0) (by simpa using hrB.le)
        · change HasDerivAt (fun r ↦ contractedLagrangian (calciumPdmpSystem p) (fun _ ↦ 0)
              (x 0) (Function.update (u 0) 1 r)) 0 u₂Star
          rw [show (fun r ↦ contractedLagrangian (calciumPdmpSystem p) (fun _ ↦ 0) (x 0)
              (Function.update (u 0) 1 r)) = fun _ ↦ calciumContractedLagrangian 0
                (calciumRate₁ p xStar) (calciumRate₂ p u₁Star xStar) from funext fun r ↦ by
            simpa [x, u] using contractedLagrangian_calciumPdmpSystem p 0 (x := x 0)
              (u := Function.update (u 0) 1 r) (by simpa [x] using hx_pos)
              (by simpa [x] using hx_lt) (by simpa [u] using hu₁_pos)
              (by simpa [u] using hu₁_lt_B.le)]
          exact hasDerivAt_const u₂Star _
      dA_dx_deriv := fun _ _ k i ↦ by
        rw [Subsingleton.elim i 0]
        have hd1 : HasDerivAt (fun r ↦ calciumDrift₁ p u₁Star u₂Star r) dA₁_dx_v xStar := by
          have h := (((hasDerivAt_id xStar).const_mul p.k_f).mul_const (u₂Star - u₁Star)).add_const
            (-sercaFlux p u₁Star + leakFlux p u₁Star u₂Star)
          rw [show (fun r ↦ calciumDrift₁ p u₁Star u₂Star r) = fun r ↦ p.k_f * r * (u₂Star - u₁Star)
              + (-sercaFlux p u₁Star + leakFlux p u₁Star u₂Star) from
              funext fun r ↦ by dsimp only [calciumDrift₁]; ring,
            show dA₁_dx_v = p.k_f * 1 * (u₂Star - u₁Star) by dsimp only [dA₁_dx_v]; ring]; exact h
        refine hasDerivAt_calciumDrift_pair p hd1 ?_ k
        filter_upwards [Ioo_mem_nhds hx_pos hx_lt] with r ⟨hr0, hr1⟩
        exact ⟨by simpa using hr0.le, by simpa using hr1.le, by simpa [u] using hu₁_pos.le,
          by simpa [u] using hu₁_lt_B.le, by simpa [u] using hu₂_pos.le,
          by simpa [u] using hu₂_lt_B.le, by simp, by simp [u], by simp [u]⟩
      dA_du_deriv := fun _ _ k j ↦ by
        fin_cases j
        · have hden_ne : p.K_s ^ 2 + u₁Star ^ 2 ≠ 0 := by positivity [p.K_s_pos]
          have hserca : HasDerivAt (sercaFlux p)
              (2 * p.V_s * p.K_s ^ 2 * u₁Star / (p.K_s ^ 2 + u₁Star ^ 2) ^ 2) u₁Star := by
            have hq := ((hasDerivAt_pow 2 u₁Star).const_mul p.V_s).div
              ((hasDerivAt_pow 2 u₁Star).const_add (p.K_s ^ 2)) hden_ne
            rw [show sercaFlux p = fun r ↦ p.V_s * r ^ 2 / (p.K_s ^ 2 + r ^ 2) from rfl,
              show 2 * p.V_s * p.K_s ^ 2 * u₁Star / (p.K_s ^ 2 + u₁Star ^ 2) ^ 2 =
                (p.V_s * (↑2 * u₁Star ^ (2 - 1)) * (p.K_s ^ 2 + u₁Star ^ 2) -
                  p.V_s * u₁Star ^ 2 * (↑2 * u₁Star ^ (2 - 1))) / (p.K_s ^ 2 + u₁Star ^ 2) ^ 2 by
                norm_num; field_simp [hden_ne]; ring]; exact hq
          have hd1 : HasDerivAt (fun r ↦ calciumDrift₁ p r u₂Star xStar) dA₁_du₁_v u₁Star := by
            have h := ((((hasDerivAt_const u₁Star u₂Star).sub (hasDerivAt_id u₁Star)).const_mul
              (p.k_f * xStar)).sub hserca).add
              (((hasDerivAt_const u₁Star u₂Star).sub (hasDerivAt_id u₁Star)).const_mul p.k_leak)
            rw [show (fun r ↦ calciumDrift₁ p r u₂Star xStar) = fun r ↦ p.k_f * xStar * (u₂Star - r)
                - sercaFlux p r + p.k_leak * (u₂Star - r) from rfl,
              show dA₁_du₁_v = p.k_f * xStar * (0 - 1) - 2 * p.V_s * p.K_s ^ 2 * u₁Star /
                (p.K_s ^ 2 + u₁Star ^ 2) ^ 2 + p.k_leak * (0 - 1) by dsimp only [dA₁_du₁_v]; ring]
            exact h
          refine hasDerivAt_calciumDrift_pair p hd1 ?_ k
          filter_upwards [Ioo_mem_nhds hu₁_pos hu₁_lt_B] with r ⟨hr0, hrB⟩
          exact ⟨by simpa [x] using hx_pos.le, by simpa [x] using hx_lt.le, by simpa using hr0.le,
            by simpa using hrB.le, by simpa [u] using hu₂_pos.le, by simpa [u] using hu₂_lt_B.le,
            by simp [x], by simp, by simp [u]⟩
        · have hd1 : HasDerivAt (fun r ↦ calciumDrift₁ p u₁Star r xStar) dA₁_du₂_v u₂Star := by
            have h1 := ((hasDerivAt_id u₂Star).sub_const u₁Star).const_mul (p.k_f * xStar)
            have h3 := ((hasDerivAt_id u₂Star).sub_const u₁Star).const_mul p.k_leak
            rw [show (fun r ↦ calciumDrift₁ p u₁Star r xStar) = fun r ↦
                  p.k_f * xStar * (r - u₁Star) - sercaFlux p u₁Star +
                    p.k_leak * (r - u₁Star) from rfl,
              show dA₁_du₂_v = p.k_f * xStar * 1 + p.k_leak * 1 by dsimp only [dA₁_du₂_v]; ring]
            exact (h1.sub_const (sercaFlux p u₁Star)).add h3
          refine hasDerivAt_calciumDrift_pair p hd1 ?_ k
          filter_upwards [Ioo_mem_nhds hu₂_pos hu₂_lt_B] with r ⟨hr0, hrB⟩
          exact ⟨by simpa [x] using hx_pos.le, by simpa [x] using hx_lt.le,
            by simpa [u] using hu₁_pos.le, by simpa [u] using hu₁_lt_B.le, by simpa using hr0.le,
            by simpa using hrB.le, by simp [x], by simp [u], by simp⟩
      d2Lhat_dxdot2_deriv := fun _ _ i j ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        rw [show (fun s ↦ deriv (fun r ↦ contractedLagrangian (calciumPdmpSystem p)
            (Function.update (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 s) 0 r) (x 0) (u 0))
            (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 s 0)) =
            fun s ↦ deriv (fun w ↦ calciumContractedLagrangian w (calciumRate₁ p xStar)
              (calciumRate₂ p u₁Star xStar)) s from funext fun s ↦ by
          simp only [Function.update_self]; congr 1; ext r
          rw [hupd0]
          exact contractedLagrangian_calciumPdmpSystem p r hx_pos hx_lt hu₁_pos hu₁_lt_B.le]
        have hd := hasDerivAt_deriv_calciumContractedLagrangian_vel 0 hlam₁_pos hlam₂_pos
        rw [hz₁_eq] at hd; exact hd
      d2Lhat_dxdot_dx_deriv := fun _ _ i j ↦ by
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        have hd := hasDerivAt_deriv_calciumContractedLagrangian_param 0 hlam₁_pos hlam₂_pos
          hrate1_x hrate2_x
        dsimp only at hd; rw [hz₁_eq, ← hlam_eq] at hd
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hx_pos hx_lt] with s ⟨hs0, hs1⟩
        congr 1; ext r; rw [hupd0]
        simpa [u] using contractedLagrangian_calciumPdmpSystem p r (x := Function.update (x 0) 0 s)
          (u := u 0) (by simpa using hs0) (by simpa using hs1) (by simpa [u] using hu₁_pos)
          (by simpa [u] using hu₁_lt_B.le)
      d2Lhat_dxdot_du_deriv := fun _ _ i j ↦ by
        rw [Subsingleton.elim i 0]; fin_cases j
        · have hd := hasDerivAt_deriv_calciumContractedLagrangian_param 0
            (lam₁ := fun _ ↦ calciumRate₁ p xStar) (lam₂ := fun s ↦ calciumRate₂ p s xStar)
            hlam₁_pos hlam₂_pos (hasDerivAt_const u₁Star (calciumRate₁ p xStar)) hrate2_u
          dsimp only at hd; rw [hz₁_eq, ← hlam_eq] at hd
          refine hd.congr_of_eventuallyEq ?_
          filter_upwards [Ioo_mem_nhds hu₁_pos hu₁_lt_B] with s ⟨hs0, hsB⟩
          congr 1; ext r; rw [hupd0]
          simpa [x] using contractedLagrangian_calciumPdmpSystem p r (x := x 0)
            (u := Function.update (u 0) 0 s) (by simpa [x] using hx_pos) (by simpa [x] using hx_lt)
            (by simpa using hs0) (by simpa using hsB.le)
        · change HasDerivAt (fun s ↦ deriv (fun r ↦ contractedLagrangian (calciumPdmpSystem p)
              (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 r)
              (x 0) (Function.update (u 0) 1 s)) 0) 0 u₂Star
          rw [show (fun s ↦ deriv (fun r ↦ contractedLagrangian (calciumPdmpSystem p)
              (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 r) (x 0)
              (Function.update (u 0) 1 s)) 0) = fun _ ↦ deriv (fun v ↦
                calciumContractedLagrangian v (calciumRate₁ p xStar)
                  (calciumRate₂ p u₁Star xStar)) 0 from funext fun s ↦ by
            congr 1; ext r; rw [hupd0]
            simpa [x, u] using contractedLagrangian_calciumPdmpSystem p r (x := x 0)
              (u := Function.update (u 0) 1 s) (by simpa [x] using hx_pos)
              (by simpa [x] using hx_lt) (by simpa [u] using hu₁_pos)
              (by simpa [u] using hu₁_lt_B.le)]
          exact hasDerivAt_const u₂Star _ }
  exact ⟨p, 1, xStar, u₁Star, u₂Star, x, fun _ _ ↦ 0, fun _ _ ↦ 0, u, fun _ _ ↦ 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0,
    dA_dx, dA_du, d2L_vv, d2L_vx, d2L_vu,
    one_pos, hx_pos, hx_lt, hu₁_pos, hu₂_pos, hss, hadm, hrel,
    calciumShootingBVP_of_reducedEulerLagrangeSystem p hadm hrel⟩

end Papers.arxiv_2406_12493
