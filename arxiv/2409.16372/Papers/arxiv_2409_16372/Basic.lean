module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Bolle, Ibrahim Jarra, Jeffery A.
   Secrest, "An Exposition on the Kaniadakis \kappa-Deformed Decay Differential Equation",
   arXiv:2409.16372 (v1), https://arxiv.org/abs/2409.16372. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Kaniadakis
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Foundations, Taylor Expansions, and the $\kappa$-Decay ODE (`arXiv:2409.16372v1`, §§1–2)

Formalizes the foundational definitions, asymptotic regimes, $\kappa$-deformed algebra,
fifth-order Taylor expansions of $\exp_\kappa(x)$ and $\ln_\kappa(1 + x)$, and well-posedness of
the classical and $\kappa$-deformed decay ODEs from Sections 1 and 2 of Bolle, Jarra, and Secrest
(`arXiv:2409.16372v1`).

## Main declarations

* `Papers.«arxiv-2409.16372».kExp_eq_rpow`, `Papers.«arxiv-2409.16372».kLog_eq_rpow_div`,
  `Papers.«arxiv-2409.16372».isEquivalent_kExp_zero`,
  `Papers.«arxiv-2409.16372».isEquivalent_kExp_atTop`,
  `Papers.«arxiv-2409.16372».isEquivalent_kExp_atBot`,
  `Papers.«arxiv-2409.16372».isEquivalent_kLog_one`,
  `Papers.«arxiv-2409.16372».isEquivalent_kLog_nhdsGT_zero`,
  `Papers.«arxiv-2409.16372».isEquivalent_kLog_atTop`,
  `Papers.«arxiv-2409.16372».tendsto_rpow_kExp_param_zero`,
  `Papers.«arxiv-2409.16372».tendsto_rpow_kLog_param_zero`,
  `Papers.«arxiv-2409.16372».kLog_kExp_eq`, `Papers.«arxiv-2409.16372».kExp_kLog_eq`:
  Section 1 power representations, small-argument and power-law tail asymptotics, $\kappa \to 0$
  classical limits, and mutual inversion of $\exp_\kappa$ and $\ln_\kappa$.
* `Papers.«arxiv-2409.16372».arsinh_mul_eq_log_sqrt`,
  `Papers.«arxiv-2409.16372».log_eq_arsinh_half_sub_inv`,
  `Papers.«arxiv-2409.16372».kAdd_eq_sqrt_add_sqrt`,
  `Papers.«arxiv-2409.16372».paperKMul`, `Papers.«arxiv-2409.16372».kExp_representations`,
  `Papers.«arxiv-2409.16372».kLog_representations`,
  `Papers.«arxiv-2409.16372».kIntegral_eq_div_sqrt`:
  Section 2 hyperbolic identities, $(\mathbb{R}, \oplus_\kappa)$ abelian group laws, the paper's
  $\kappa$-product `paperKMul`, and $\kappa$-calculus identities.
* `Papers.«arxiv-2409.16372».kExpTaylorPoly5`,
  `Papers.«arxiv-2409.16372».kExp_sub_taylor5_isLittleO`,
  `Papers.«arxiv-2409.16372».taylorWithinEval_kExp_five`,
  `Papers.«arxiv-2409.16372».taylorWithinEval_kExp_neg_five`,
  `Papers.«arxiv-2409.16372».kLogOneAddTaylorPoly5`,
  `Papers.«arxiv-2409.16372».kLog_one_add_sub_taylor5_isLittleO`,
  `Papers.«arxiv-2409.16372».taylorWithinEval_kLog_one_add_five`:
  fifth-order Taylor polynomials, little-$o(x^5)$ error bounds, and exact `taylorWithinEval`
  identifications for $\exp_\kappa(x)$, $\exp_\kappa(-x)$, and $\ln_\kappa(1 + x)$.
* `Papers.«arxiv-2409.16372».kappaDecaySlope`,
  `Papers.«arxiv-2409.16372».SolvesDecayODE`,
  `Papers.«arxiv-2409.16372».SolvesKappaDecayODE`,
  `Papers.«arxiv-2409.16372».SolvesRateDecayODE`,
  `Papers.«arxiv-2409.16372».SolvesRateKappaDecayODE`,
  `Papers.«arxiv-2409.16372».solvesDecayODE_iff_eq_exp_neg`,
  `Papers.«arxiv-2409.16372».solvesKappaDecayODE_iff_eq_kExp_neg`,
  `Papers.«arxiv-2409.16372».solvesRateDecayODE_iff_eq_exp_neg_integral`,
  `Papers.«arxiv-2409.16372».solvesRateKappaDecayODE_iff_eq_exp_neg_integral`:
  constant-rate and variable-rate classical and $\kappa$-deformed decay ODEs and their global IVP
  uniqueness characterizations.

## Source correspondence

* `IOPLaTeXGuidelines.tex` (`arXiv:2409.16372v1`):
  - Lines 63–105 (`eqn:kappa_exp`, `eqn:kappa_ln`): `kExp_eq_rpow`, `kLog_eq_rpow_div`,
    `tendsto_kExp_div_exp_zero`, `isEquivalent_kExp_zero`, `tendsto_kExp_div_rpow_atTop`,
    `isEquivalent_kExp_atTop`, `tendsto_kExp_div_rpow_atBot`, `isEquivalent_kExp_atBot`,
    `tendsto_kLog_div_log_one`, `isEquivalent_kLog_one`, `tendsto_kLog_div_neg_two_abs_nhdsGT_zero`,
    `isEquivalent_kLog_nhdsGT_zero`, `tendsto_kLog_div_two_abs_atTop`, `isEquivalent_kLog_atTop`,
    `tendsto_kExp_param_zero`, `tendsto_rpow_kExp_param_zero`, `tendsto_kLog_param_zero`,
    `tendsto_rpow_kLog_param_zero`, `kLog_kExp_eq`, `kExp_kLog_eq`.
  - Lines 112–156 (`eqn_k_num1`, `eqn_k_num2`, `eqn:kappa_exp`): `arsinh_mul_eq_log_sqrt`,
    `log_eq_arsinh_half_sub_inv`, `kAdd_eq_sqrt_add_sqrt`, `kAdd_eq_sinh_arsinh`, `kAdd_comm`,
    `kAdd_assoc`, `kAdd_zero`, `zero_kAdd`, `kAdd_neg`, `neg_kAdd`, `paperKMul`,
    `paperKMul_comm`, `paperKMul_assoc`, `paperKMul_one`, `paperKMul_inv_cancel`, `paperKMul_kAdd`,
    `kNum_eq_arsinh_div`, `kDualNum_eq_sinh_div`, `contDiff_kNum_top`, `hasDerivAt_kNum_eq`,
    `kIntegral_eq_div_sqrt`, `kExp_representations`.
  - Lines 158–176 (`eqn:tay_exp_k`, `eqn:kappa_ln`): `kExpTaylorPoly5`,
    `kExp_sub_taylor5_isLittleO`, `taylorWithinEval_kExp_five`, `taylorWithinEval_kExp_neg_five`,
    `kLog_representations`, `kLogOneAddTaylorPoly5`, `kLog_one_add_sub_taylor5_isLittleO`,
    `taylorWithinEval_kLog_one_add_five`.
  - Lines 187–206 (`eqn:ode`, `eqn:std_exp`, `eqn:kappa_ode`): `kappaDecaySlope`,
    `SolvesDecayODE`, `SolvesKappaDecayODE`, `solvesKappaDecayODE_iff_mul_sqrt`,
    `solvesDecayODE_iff_eq_exp_neg`, `solvesKappaDecayODE_iff_eq_kExp_neg`,
    `SolvesRateDecayODE`, `SolvesRateKappaDecayODE`,
    `solvesRateDecayODE_iff_eq_exp_neg_integral`,
    `solvesRateKappaDecayODE_iff_eq_exp_neg_integral`.

## Source discrepancies

See `Papers/arxiv-2409.16372/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2409.16372/Counterexamples.lean` for discrepancies in `arXiv:2409.16372v1`
(`IOPLaTeXGuidelines.tex` lines 88, 92, 126–129, 169–171).
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped Asymptotics Topology intervalIntegral

namespace Papers.arxiv_2409_16372

/-! ### 1. Section 1 Asymptotics, Classical Limits, and Hyperbolic Identities -/

/-- Power formula $\exp_\kappa(x) = (\sqrt{1 + \kappa^2 x^2} + \kappa x)^{1/\kappa}$ for
$\kappa \ne 0$ (`eqn:kappa_exp`, line 65). -/
theorem kExp_eq_rpow {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    Real.kExp κ x = (√(1 + κ ^ 2 * x ^ 2) + κ * x) ^ (1 / κ) :=
  Real.kExp_eq_rpow hκ x

/-- Power formula $\ln_\kappa(x) = \frac{x^\kappa - x^{-\kappa}}{2\kappa}$ for $x > 0$ and
$\kappa \ne 0$ (`eqn:kappa_ln`, line 70). -/
theorem kLog_eq_rpow_div {κ x : ℝ} (hκ : κ ≠ 0) (hx : 0 < x) :
    Real.kLog κ x = (x ^ κ - x ^ (-κ)) / (2 * κ) :=
  Real.kLog_eq_rpow_div hκ hx

/-- Small-argument ratio limit $\lim_{x \to 0} \exp_\kappa(x) / \exp(x) = 1$ (line 74). -/
theorem tendsto_kExp_div_exp_zero (κ : ℝ) :
    Tendsto (fun x ↦ Real.kExp κ x / Real.exp x) (𝓝 0) (𝓝 1) :=
  Real.tendsto_kExp_div_exp_zero κ

/-- Small-argument asymptotic equivalence $\exp_\kappa(x) \sim \exp(x)$ as $x \to 0$ (line 74). -/
theorem isEquivalent_kExp_zero (κ : ℝ) :
    (Real.kExp κ) ~[𝓝 0] Real.exp := by
  rw [isEquivalent_iff_tendsto_one (Eventually.of_forall fun x ↦ (Real.exp_pos x).ne')]
  exact Real.tendsto_kExp_div_exp_zero κ

/-- Upper power-law tail ratio limit $\exp_\kappa(x) / |2\kappa x|^{1/|\kappa|} \to 1$ as
$x \to +\infty$ for $\kappa \ne 0$ (line 78). -/
theorem tendsto_kExp_div_rpow_atTop {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x ↦ Real.kExp κ x / |2 * κ * x| ^ (1 / |κ|)) atTop (𝓝 1) :=
  Real.tendsto_kExp_div_rpow_atTop hκ

/-- Upper power-law tail asymptotic $\exp_\kappa(x) \sim |2\kappa x|^{1/|\kappa|}$ as
$x \to +\infty$ for $\kappa \ne 0$ (line 78). -/
theorem isEquivalent_kExp_atTop {κ : ℝ} (hκ : κ ≠ 0) :
    (Real.kExp κ) ~[atTop] (fun x ↦ |2 * κ * x| ^ (1 / |κ|)) := by
  have hne : ∀ᶠ x : ℝ in atTop, |2 * κ * x| ^ (1 / |κ|) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h2 : 2 * κ * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hκ) hx.ne'
    exact (Real.rpow_pos_of_pos (abs_pos.mpr h2) _).ne'
  rw [isEquivalent_iff_tendsto_one hne]
  exact Real.tendsto_kExp_div_rpow_atTop hκ

/-- Lower power-law tail ratio limit $\exp_\kappa(x) / |2\kappa x|^{-1/|\kappa|} \to 1$ as
$x \to -\infty$ for $\kappa \ne 0$ (line 78). -/
theorem tendsto_kExp_div_rpow_atBot {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x ↦ Real.kExp κ x / |2 * κ * x| ^ (-(1 / |κ|))) atBot (𝓝 1) :=
  Real.tendsto_kExp_div_rpow_atBot hκ

/-- Lower power-law tail asymptotic $\exp_\kappa(x) \sim |2\kappa x|^{-1/|\kappa|}$ as
$x \to -\infty$ for $\kappa \ne 0$ (line 78). -/
theorem isEquivalent_kExp_atBot {κ : ℝ} (hκ : κ ≠ 0) :
    (Real.kExp κ) ~[atBot] (fun x ↦ |2 * κ * x| ^ (-(1 / |κ|))) := by
  have hne : ∀ᶠ x : ℝ in atBot, |2 * κ * x| ^ (-(1 / |κ|)) ≠ 0 := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    have h2 : 2 * κ * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hκ) hx.ne
    exact (Real.rpow_pos_of_pos (abs_pos.mpr h2) _).ne'
  rw [isEquivalent_iff_tendsto_one hne]
  exact Real.tendsto_kExp_div_rpow_atBot hκ

/-- Repaired logarithmic comparison near $x = 1$ (correcting line 88):
$\lim_{x \to 1, x \ne 1} \ln_\kappa(x) / \ln(x) = 1$. -/
theorem tendsto_kLog_div_log_one (κ : ℝ) :
    Tendsto (fun x ↦ Real.kLog κ x / Real.log x) (𝓝[≠] 1) (𝓝 1) :=
  Real.tendsto_kLog_div_log_one κ

/-- Repaired logarithmic asymptotic equivalence $\ln_\kappa(x) \sim \ln(x)$ as $x \to 1$,
$x \ne 1$ (correcting line 88). -/
theorem isEquivalent_kLog_one (κ : ℝ) :
    (Real.kLog κ) ~[𝓝[≠] 1] Real.log := by
  have hne : ∀ᶠ x : ℝ in 𝓝[≠] 1, Real.log x ≠ 0 := by
    have hpos : {x : ℝ | 0 < x} ∈ 𝓝 (1 : ℝ) := isOpen_Ioi.mem_nhds zero_lt_one
    filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with x hx hx1
    exact Real.log_ne_zero_of_pos_of_ne_one hx hx1
  rw [isEquivalent_iff_tendsto_one hne]
  exact Real.tendsto_kLog_div_log_one κ

/-- Repaired lower power-law tail ratio limit of $\ln_\kappa(x)$ as $x \to 0^+$ for $\kappa \ne 0$
(correcting line 92): $\ln_\kappa(x) / \bigl(-\frac{1}{2|\kappa|} x^{-|\kappa|}\bigr) \to 1$. -/
theorem tendsto_kLog_div_neg_two_abs_nhdsGT_zero {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x ↦ Real.kLog κ x / (-(2 * |κ|)⁻¹ * x ^ (-|κ|))) (𝓝[>] 0) (𝓝 1) :=
  Real.tendsto_kLog_nhdsGT_zero hκ

/-- Repaired lower power-law tail asymptotic $\ln_\kappa(x) \sim -\frac{1}{2|\kappa|} x^{-|\kappa|}$
as $x \to 0^+$ for $\kappa \ne 0$ (correcting line 92). -/
theorem isEquivalent_kLog_nhdsGT_zero {κ : ℝ} (hκ : κ ≠ 0) :
    (Real.kLog κ) ~[𝓝[>] 0] (fun x ↦ -(2 * |κ|)⁻¹ * x ^ (-|κ|)) := by
  have hne : ∀ᶠ x : ℝ in 𝓝[>] 0, -(2 * |κ|)⁻¹ * x ^ (-|κ|) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hκ))))
      (Real.rpow_pos_of_pos hx _).ne'
  rw [isEquivalent_iff_tendsto_one hne]
  exact Real.tendsto_kLog_nhdsGT_zero hκ

/-- Upper power-law tail ratio limit $\ln_\kappa(x) / \bigl(\frac{1}{2|\kappa|} x^{|\kappa|}\bigr)
\to 1$ as $x \to +\infty$ for $\kappa \ne 0$ (line 93). -/
theorem tendsto_kLog_div_two_abs_atTop {κ : ℝ} (hκ : κ ≠ 0) :
    Tendsto (fun x ↦ Real.kLog κ x / ((2 * |κ|)⁻¹ * x ^ |κ|)) atTop (𝓝 1) :=
  Real.tendsto_kLog_atTop hκ

/-- Upper power-law tail asymptotic $\ln_\kappa(x) \sim \frac{1}{2|\kappa|} x^{|\kappa|}$ as
$x \to +\infty$ for $\kappa \ne 0$ (line 93). -/
theorem isEquivalent_kLog_atTop {κ : ℝ} (hκ : κ ≠ 0) :
    (Real.kLog κ) ~[atTop] (fun x ↦ (2 * |κ|)⁻¹ * x ^ |κ|) := by
  have hne : ∀ᶠ x : ℝ in atTop, (2 * |κ|)⁻¹ * x ^ |κ| ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero (abs_ne_zero.mpr hκ)))
      (Real.rpow_pos_of_pos hx _).ne'
  rw [isEquivalent_iff_tendsto_one hne]
  exact Real.tendsto_kLog_atTop hκ

/-- Classical limit $\lim_{\kappa \to 0} \exp_\kappa(x) = \exp(x)$ (line 99). -/
theorem tendsto_kExp_param_zero (x : ℝ) :
    Tendsto (fun κ ↦ Real.kExp κ x) (𝓝 0) (𝓝 (Real.exp x)) :=
  Real.tendsto_kExp_param_zero x

/-- Classical limit $\lim_{\kappa \to 0, \kappa \ne 0}
(\sqrt{1 + \kappa^2 x^2} + \kappa x)^{1/\kappa} = \exp(x)$ directly on the unextended power
expression (lines 65, 99). -/
theorem tendsto_rpow_kExp_param_zero (x : ℝ) :
    Tendsto (fun κ : ℝ ↦ (√(1 + κ ^ 2 * x ^ 2) + κ * x) ^ (1 / κ))
      (𝓝[≠] 0) (𝓝 (Real.exp x)) := by
  refine ((Real.tendsto_kExp_param_zero x).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : κ ≠ 0)
  exact Real.kExp_eq_rpow hκ x

/-- Classical limit $\lim_{\kappa \to 0} \ln_\kappa(x) = \ln(x)$ (line 100). -/
theorem tendsto_kLog_param_zero (x : ℝ) :
    Tendsto (fun κ ↦ Real.kLog κ x) (𝓝 0) (𝓝 (Real.log x)) :=
  Real.tendsto_kLog_param_zero x

/-- Classical limit $\lim_{\kappa \to 0, \kappa \ne 0} \frac{x^\kappa - x^{-\kappa}}{2\kappa} =
\ln(x)$ directly on the unextended power expression for $x > 0$ (lines 70, 100). -/
theorem tendsto_rpow_kLog_param_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun κ : ℝ ↦ (x ^ κ - x ^ (-κ)) / (2 * κ)) (𝓝[≠] 0) (𝓝 (Real.log x)) := by
  refine ((Real.tendsto_kLog_param_zero x).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : κ ≠ 0)
  exact Real.kLog_eq_rpow_div hκ hx

/-- Left inverse identity $\ln_\kappa(\exp_\kappa(x)) = x$ for all $x \in \mathbb{R}$
(lines 104, 175). -/
theorem kLog_kExp_eq (κ x : ℝ) : Real.kLog κ (Real.kExp κ x) = x :=
  Real.kLog_kExp κ x

/-- Right inverse identity $\exp_\kappa(\ln_\kappa(x)) = x$ for all $x > 0$ (lines 104, 175). -/
theorem kExp_kLog_eq (κ : ℝ) {x : ℝ} (hx : 0 < x) : Real.kExp κ (Real.kLog κ x) = x :=
  Real.kExp_kLog hx

/-- Logarithmic formula $\mathrm{arsinh}(\kappa x) = \ln(\sqrt{1 + \kappa^2 x^2} + \kappa x)$
(line 113). -/
theorem arsinh_mul_eq_log_sqrt (κ x : ℝ) :
    Real.arsinh (κ * x) = Real.log (√(1 + κ ^ 2 * x ^ 2) + κ * x) := by
  have h : √(1 + κ ^ 2 * x ^ 2) + κ * x = Real.exp (Real.arsinh (κ * x)) := by
    rw [Real.exp_arsinh, show 1 + (κ * x) ^ 2 = 1 + κ ^ 2 * x ^ 2 by ring, add_comm]
  rw [h, Real.log_exp]

/-- Hyperbolic identity $\ln x = \mathrm{arsinh}\big(\frac{1}{2}(x - x^{-1})\big)$ for $x > 0$
(line 117). -/
theorem log_eq_arsinh_half_sub_inv {x : ℝ} (hx : 0 < x) :
    Real.log x = Real.arsinh ((x - x⁻¹) / 2) := by
  have hsinh : Real.sinh (Real.log x) = (x - x⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_log hx, Real.exp_neg, Real.exp_log hx]
  rw [← hsinh, Real.arsinh_sinh]

/-- Radical formula $x \oplus_\kappa y = x\sqrt{1 + \kappa^2 y^2} + y\sqrt{1 + \kappa^2 x^2}$ for
$\kappa$-addition (line 124). -/
theorem kAdd_eq_sqrt_add_sqrt (κ x y : ℝ) :
    Real.kAdd κ x y = x * √(1 + κ ^ 2 * y ^ 2) + y * √(1 + κ ^ 2 * x ^ 2) :=
  Real.kAdd_eq_sqrt κ x y

/-- Commutativity of $\kappa$-addition on $\mathbb{R}$ (lines 122–126). -/
theorem kAdd_comm (κ x y : ℝ) : Real.kAdd κ x y = Real.kAdd κ y x :=
  Real.kAdd_comm κ x y

/-- Associativity of $\kappa$-addition on $\mathbb{R}$ (lines 122–126). -/
theorem kAdd_assoc (κ x y z : ℝ) :
    Real.kAdd κ (Real.kAdd κ x y) z = Real.kAdd κ x (Real.kAdd κ y z) :=
  Real.kAdd_assoc κ x y z

/-- Right neutral element $0$ for $\kappa$-addition on $\mathbb{R}$ (lines 122–126). -/
theorem kAdd_zero (κ x : ℝ) : Real.kAdd κ x 0 = x :=
  Real.kAdd_zero κ x

/-- Left neutral element $0$ for $\kappa$-addition on $\mathbb{R}$ (lines 122–126). -/
theorem zero_kAdd (κ x : ℝ) : Real.kAdd κ 0 x = x :=
  Real.zero_kAdd κ x

/-- Right inverse $-x$ for $\kappa$-addition on $\mathbb{R}$ (lines 122–126). -/
theorem kAdd_neg (κ x : ℝ) : Real.kAdd κ x (-x) = 0 :=
  Real.kAdd_neg κ x

/-- Left inverse $-x$ for $\kappa$-addition on $\mathbb{R}$ (lines 122–126). -/
theorem neg_kAdd (κ x : ℝ) : Real.kAdd κ (-x) x = 0 := by
  rw [Real.kAdd_comm, Real.kAdd_neg]

/-- The paper's $\kappa$-product composition law
$x \otimes y = \frac{1}{\kappa}\sinh(\mathrm{arsinh}(\kappa x)\,\mathrm{arsinh}(\kappa y))$
for $\kappa \ne 0$ (defined as $0$ at $\kappa = 0$). -/
noncomputable def paperKMul (κ x y : ℝ) : ℝ :=
  if κ = 0 then 0 else Real.sinh (Real.arsinh (κ * x) * Real.arsinh (κ * y)) / κ

/-- Unfolding of `paperKMul`. -/
lemma paperKMul_def (κ x y : ℝ) :
    paperKMul κ x y =
      if κ = 0 then 0 else Real.sinh (Real.arsinh (κ * x) * Real.arsinh (κ * y)) / κ := by
  rfl

/-- Left absorption by zero for `paperKMul`. -/
@[simp]
theorem paperKMul_zero_left (κ y : ℝ) : paperKMul κ 0 y = 0 := by
  by_cases hκ : κ = 0 <;> simp [paperKMul_def, hκ]

/-- Right absorption by zero for `paperKMul`. -/
@[simp]
theorem paperKMul_zero_right (κ x : ℝ) : paperKMul κ x 0 = 0 := by
  by_cases hκ : κ = 0 <;> simp [paperKMul_def, hκ]

/-- Explicit hyperbolic formula for $\kappa$-addition when $\kappa \ne 0$:
$x \oplus_\kappa y =
\frac{1}{\kappa}\sinh(\mathrm{arsinh}(\kappa x) + \mathrm{arsinh}(\kappa y))$. -/
theorem kAdd_eq_sinh_arsinh {κ : ℝ} (hκ : κ ≠ 0) (x y : ℝ) :
    Real.kAdd κ x y = Real.sinh (Real.arsinh (κ * x) + Real.arsinh (κ * y)) / κ := by
  simp [Real.kAdd_def, Real.kDualNum_def, Real.kNum_def, hκ, mul_add, mul_div_cancel₀ _ hκ]

/-- Transport of $\kappa$-addition via $x \mapsto \mathrm{arsinh}(\kappa x)$. -/
theorem arsinh_mul_kAdd (κ x y : ℝ) :
    Real.arsinh (κ * Real.kAdd κ x y) = Real.arsinh (κ * x) + Real.arsinh (κ * y) := by
  by_cases hκ : κ = 0
  · simp [hκ]
  · rw [Real.kAdd_def, Real.kDualNum_def, Real.kNum_def]
    simp only [hκ, ↓reduceIte]
    have hmul : κ * (Real.sinh (κ * (Real.arsinh (κ * x) / κ +
        Real.arsinh (κ * y) / κ)) / κ) =
        Real.sinh (Real.arsinh (κ * x) + Real.arsinh (κ * y)) := by
      field_simp [hκ]
    rw [hmul, Real.arsinh_sinh]

/-- Transport of `paperKMul` via $x \mapsto \mathrm{arsinh}(\kappa x)$ for $\kappa \ne 0$. -/
theorem arsinh_mul_paperKMul {κ : ℝ} (hκ : κ ≠ 0) (x y : ℝ) :
    Real.arsinh (κ * paperKMul κ x y) = Real.arsinh (κ * x) * Real.arsinh (κ * y) := by
  simp only [paperKMul_def, hκ, ↓reduceIte, mul_div_cancel₀ _ hκ, Real.arsinh_sinh]

/-- Commutativity of `paperKMul`. -/
theorem paperKMul_comm (κ x y : ℝ) : paperKMul κ x y = paperKMul κ y x := by
  by_cases hκ : κ = 0
  · simp [paperKMul_def, hκ]
  · simp only [paperKMul_def, hκ, ↓reduceIte, mul_comm]

/-- Associativity of `paperKMul`. -/
theorem paperKMul_assoc (κ x y z : ℝ) :
    paperKMul κ (paperKMul κ x y) z = paperKMul κ x (paperKMul κ y z) := by
  by_cases hκ : κ = 0
  · simp [paperKMul_def, hκ]
  · simp only [paperKMul_def, hκ, ↓reduceIte, mul_div_cancel₀ _ hκ, Real.arsinh_sinh, mul_assoc]

/-- Multiplicative identity $\frac{1}{\kappa}\sinh(1)$ for `paperKMul` when $\kappa \ne 0$. -/
theorem paperKMul_one {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    paperKMul κ x (Real.sinh 1 / κ) = x := by
  simp only [paperKMul_def, hκ, ↓reduceIte, mul_div_cancel₀ _ hκ, Real.arsinh_sinh, mul_one,
    Real.sinh_arsinh, mul_div_cancel_left₀ _ hκ]

/-- Nonzero elements admit a multiplicative inverse under `paperKMul` for $\kappa \ne 0$. -/
theorem paperKMul_inv_cancel {κ x : ℝ} (hκ : κ ≠ 0) (hx : x ≠ 0) :
    paperKMul κ x (Real.sinh (Real.arsinh (κ * x))⁻¹ / κ) = Real.sinh 1 / κ := by
  have ha : Real.arsinh (κ * x) ≠ 0 := by
    intro h0
    rw [Real.arsinh_eq_zero_iff, mul_eq_zero] at h0
    rcases h0 with rfl | rfl <;> contradiction
  simp only [paperKMul_def, hκ, ↓reduceIte, mul_div_cancel₀ _ hκ, Real.arsinh_sinh,
    mul_inv_cancel₀ ha]

/-- Distributivity of `paperKMul` over `Real.kAdd` for $\kappa \ne 0$. -/
theorem paperKMul_kAdd {κ : ℝ} (hκ : κ ≠ 0) (x y z : ℝ) :
    paperKMul κ x (Real.kAdd κ y z) = Real.kAdd κ (paperKMul κ x y) (paperKMul κ x z) := by
  have hinj : Function.Injective (fun t : ℝ ↦ Real.arsinh (κ * t)) := fun a b hab ↦ by
    have hmul : κ * a = κ * b := Real.arsinh_injective hab
    exact mul_left_cancel₀ hκ hmul
  apply hinj
  dsimp only
  rw [arsinh_mul_paperKMul hκ, arsinh_mul_kAdd, arsinh_mul_kAdd,
    arsinh_mul_paperKMul hκ, arsinh_mul_paperKMul hκ, mul_add]

/-- Explicit $\mathrm{arsinh}$ formula for the $\kappa$-number $x_{\{\kappa\}} =
\frac{1}{\kappa}\mathrm{arsinh}(\kappa x)$ when $\kappa \ne 0$ (`eqn_k_num1`, line 133). -/
theorem kNum_eq_arsinh_div {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    Real.kNum κ x = Real.arsinh (κ * x) / κ := by
  simp [Real.kNum_def, hκ]

/-- Explicit $\sinh$ formula for the dual $\kappa$-number $x^{\{\kappa\}} =
\frac{1}{\kappa}\sinh(\kappa x)$ when $\kappa \ne 0$ (`eqn_k_num2`, line 138). -/
theorem kDualNum_eq_sinh_div {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    Real.kDualNum κ x = Real.sinh (κ * x) / κ := by
  simp [Real.kDualNum_def, hκ]

/-- Smoothness $x_{\{\kappa\}} \in C^\infty(\mathbb{R})$ of the $\kappa$-number (line 130). -/
theorem contDiff_kNum_top (κ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (Real.kNum κ) :=
  Real.contDiff_kNum κ

/-- The $\kappa$-differential identity $\frac{\mathrm{d}}{\mathrm{d}x} x_{\{\kappa\}} =
\frac{1}{\sqrt{1 + \kappa^2 x^2}}$ (line 143). -/
theorem hasDerivAt_kNum_eq (κ x : ℝ) :
    HasDerivAt (Real.kNum κ) (1 / √(1 + κ ^ 2 * x ^ 2)) x :=
  Real.hasDerivAt_kNum κ x

/-- The $\kappa$-integral identity $\int_{a_{\{\kappa\}}}^{b_{\{\kappa\}}} f(u^{\{\kappa\}})\,du =
\int_a^b \frac{f(x)}{\sqrt{1 + \kappa^2 x^2}}\,dx$ for continuous $f$ (line 147). -/
theorem kIntegral_eq_div_sqrt (κ a b : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (uIcc a b)) :
    (∫ u in Real.kNum κ a..Real.kNum κ b, f (Real.kDualNum κ u)) =
      ∫ x in a..b, f x / √(1 + κ ^ 2 * x ^ 2) :=
  (Real.intervalIntegral_mul_div_sqrt_eq κ a b hf).symm

/-- Three-way equivalence of representations of $\exp_\kappa(x)$ for $\kappa \ne 0$:
$\exp_\kappa(x) = (\sqrt{1 + \kappa^2 x^2} + \kappa x)^{1/\kappa} =
\exp\big(\frac{1}{\kappa}\mathrm{arsinh}(\kappa x)\big) = \exp(x_{\{\kappa\}})$
(`eqn:kappa_exp`, lines 153–155). -/
theorem kExp_representations {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    Real.kExp κ x = (√(1 + κ ^ 2 * x ^ 2) + κ * x) ^ (1 / κ) ∧
      Real.kExp κ x = Real.exp (Real.arsinh (κ * x) / κ) ∧
      Real.kExp κ x = Real.exp (Real.kNum κ x) :=
  ⟨Real.kExp_eq_rpow hκ x, by simp [Real.kExp_def, Real.kNum_def, hκ], rfl⟩

/-- Two-way representation of $\ln_\kappa(x)$ for $x > 0$ and $\kappa \ne 0$:
$\ln_\kappa(x) = \frac{x^\kappa - x^{-\kappa}}{2\kappa} = \frac{1}{\kappa}\sinh(\kappa \ln x)$
(`eqn:kappa_ln`, line 166). -/
theorem kLog_representations {κ x : ℝ} (hκ : κ ≠ 0) (hx : 0 < x) :
    Real.kLog κ x = (x ^ κ - x ^ (-κ)) / (2 * κ) ∧
      Real.kLog κ x = Real.sinh (κ * Real.log x) / κ :=
  ⟨Real.kLog_eq_rpow_div hκ hx, by simp [Real.kLog_def, Real.kDualNum_def, hκ]⟩

/-! ### 2. Fifth-Order Taylor Expansions of $\exp_\kappa$ and $\ln_\kappa(1 + x)$ -/

/-- Fifth-order Taylor polynomial of $\exp_\kappa(x)$ around $x = 0$:
$1 + x + \frac{x^2}{2} + \frac{1-\kappa^2}{6}x^3 + \frac{1-4\kappa^2}{24}x^4 +
\frac{(1-\kappa^2)(1-9\kappa^2)}{120}x^5$. -/
noncomputable def kExpTaylorPoly5 (κ x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + (1 - κ ^ 2) / 6 * x ^ 3 + (1 - 4 * κ ^ 2) / 24 * x ^ 4 +
    (1 - κ ^ 2) * (1 - 9 * κ ^ 2) / 120 * x ^ 5

/-- Unfolding of `kExpTaylorPoly5`. -/
lemma kExpTaylorPoly5_def (κ x : ℝ) :
    kExpTaylorPoly5 κ x =
      1 + x + x ^ 2 / 2 + (1 - κ ^ 2) / 6 * x ^ 3 + (1 - 4 * κ ^ 2) / 24 * x ^ 4 +
        (1 - κ ^ 2) * (1 - 9 * κ ^ 2) / 120 * x ^ 5 := by
  rfl

/-- Evaluation of `kExpTaylorPoly5` at $x = 0$. -/
@[simp]
theorem kExpTaylorPoly5_zero (κ : ℝ) : kExpTaylorPoly5 κ 0 = 1 := by
  simp [kExpTaylorPoly5_def]

/-- Fifth-order Taylor polynomial of $\ln_\kappa(1 + x)$ around $x = 0$:
$x - \frac{x^2}{2} + \frac{1 + \kappa^2/2}{3}x^3 - \frac{1+\kappa^2}{4}x^4 +
\frac{24 + 35\kappa^2 + \kappa^4}{120}x^5$. -/
noncomputable def kLogOneAddTaylorPoly5 (κ x : ℝ) : ℝ :=
  x - x ^ 2 / 2 + (1 + κ ^ 2 / 2) / 3 * x ^ 3 - (1 + κ ^ 2) / 4 * x ^ 4 +
    (24 + 35 * κ ^ 2 + κ ^ 4) / 120 * x ^ 5

/-- Unfolding of `kLogOneAddTaylorPoly5`. -/
lemma kLogOneAddTaylorPoly5_def (κ x : ℝ) :
    kLogOneAddTaylorPoly5 κ x =
      x - x ^ 2 / 2 + (1 + κ ^ 2 / 2) / 3 * x ^ 3 - (1 + κ ^ 2) / 4 * x ^ 4 +
        (24 + 35 * κ ^ 2 + κ ^ 4) / 120 * x ^ 5 := by
  rfl

/-- Evaluation of `kLogOneAddTaylorPoly5` at $x = 0$. -/
@[simp]
theorem kLogOneAddTaylorPoly5_zero (κ : ℝ) : kLogOneAddTaylorPoly5 κ 0 = 0 := by
  simp [kLogOneAddTaylorPoly5_def]

private lemma abs_kNum_le (κ x : ℝ) : |Real.kNum κ x| ≤ |x| := by
  have hsub := Real.intervalIntegral_div_sqrt_eq_kNum_sub κ 0 x
  rw [Real.kNum_zero, sub_zero] at hsub
  rw [← hsub, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun t _ ↦ ?_).trans
    (by simp)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
    (by linarith [mul_nonneg (sq_nonneg κ) (sq_nonneg t)]))

private lemma pow_mul_cont_isLittleO_pow5 {R : ℝ → ℝ} (hR : Continuous R) {m : ℕ} (hm : 5 < m) :
    (fun x : ℝ ↦ x ^ m * R x) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
  have hR_O : R =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (hR.continuousAt (x := 0)).isBigO_one ℝ
  simpa using (isLittleO_pow_pow hm).mul_isBigO hR_O

private lemma isLittleO_div_const {f g : ℝ → ℝ} {l : Filter ℝ}
    (h : f =o[l] g) (c : ℝ) : (fun x ↦ f x / c) =o[l] g := by
  simpa only [div_eq_mul_inv, mul_comm _ c⁻¹] using h.const_mul_left c⁻¹

private lemma isLittleO_pow_isBigO_pow {f : ℝ → ℝ} {k m j : ℕ} (hgt : 5 < k + m * j)
    (hf : f =O[𝓝 0] (fun x : ℝ ↦ x ^ m)) (c : ℝ) :
    (fun x : ℝ ↦ c * x ^ k * f x ^ j) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
  have hc : (fun x : ℝ ↦ c * x ^ k) =O[𝓝 0] (fun x : ℝ ↦ x ^ k) :=
    (isBigO_refl _ _).const_mul_left c
  have hfj : (fun x : ℝ ↦ f x ^ j) =O[𝓝 0] (fun x : ℝ ↦ x ^ (m * j)) :=
    (hf.pow j).congr_right fun x ↦ (pow_mul x m j).symm
  have hmul : (fun x : ℝ ↦ c * x ^ k * f x ^ j) =O[𝓝 0] (fun x : ℝ ↦ x ^ (k + m * j)) :=
    (hc.mul hfj).congr_right fun x ↦ (pow_add x k (m * j)).symm
  exact hmul.trans_isLittleO (isLittleO_pow_pow hgt)

private lemma kNum_sub_poly5_isBigO (κ : ℝ) :
    (fun x : ℝ ↦ Real.kNum κ x - (x - κ ^ 2 / 6 * x ^ 3 + 3 * κ ^ 4 / 40 * x ^ 5))
      =O[𝓝 0] (fun x : ℝ ↦ x ^ 7) := by
  let Q : ℝ → ℝ := fun t ↦ 1 - κ ^ 2 / 2 * t ^ 2 + 3 * κ ^ 4 / 8 * t ^ 4
  let Qint : ℝ → ℝ := fun x ↦ x - κ ^ 2 / 6 * x ^ 3 + 3 * κ ^ 4 / 40 * x ^ 5
  have hQ_deriv : ∀ t : ℝ, HasDerivAt Qint (Q t) t := fun t ↦ by
    have h1 := hasDerivAt_id' t
    have h3 := (hasDerivAt_pow 3 t).const_mul (κ ^ 2 / 6)
    have h5 := (hasDerivAt_pow 5 t).const_mul (3 * κ ^ 4 / 40)
    convert (h1.sub h3).add h5 using 1
    dsimp [Q]; ring
  have hQ_int : ∀ x : ℝ, (∫ t in (0 : ℝ)..x, Q t) = Qint x := fun x ↦ by
    have hQcont : Continuous Q := by dsimp [Q]; fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hQ_deriv t)
      (hQcont.intervalIntegrable 0 x)
    simpa [Qint] using h
  have hQ_cont : ContinuousAt Q 0 := by dsimp [Q]; fun_prop
  have hQ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 1 / 2 ≤ Q t := by
    have hlim : Tendsto Q (𝓝 0) (𝓝 1) := by simpa [Q] using hQ_cont.tendsto
    exact hlim.eventually (Ici_mem_nhds (by norm_num))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hQ_ev
  let C : ℝ := 5 / 8 * κ ^ 6 + 15 / 64 * κ ^ 8 * δ ^ 2 + 9 / 64 * κ ^ 10 * δ ^ 4
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx
  have hsub : Real.kNum κ x - Qint x =
      ∫ t in (0 : ℝ)..x, ((√(1 + κ ^ 2 * t ^ 2))⁻¹ - Q t) := by
    have hk := Real.intervalIntegral_div_sqrt_eq_kNum_sub κ 0 x
    rw [Real.kNum_zero, sub_zero] at hk
    rw [← hk, ← hQ_int x, intervalIntegral.integral_sub]
    · exact (Continuous.intervalIntegrable (by
        exact (Continuous.sqrt (by fun_prop)).inv₀ fun t ↦
          (Real.sqrt_pos.mpr (by positivity)).ne') 0 x)
    · exact (by dsimp [Q]; fun_prop : Continuous Q).intervalIntegrable 0 x
  rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * |x| ^ 6)
    fun t ht ↦ ?_).trans ?_
  · have ht_abs : |t| < δ := by
      rcases le_total 0 x with hx0 | hx0
      · rw [uIoc_of_le hx0] at ht
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, hx.1, hx.2]
      · rw [uIoc_of_ge hx0] at ht
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2, hx.1, hx.2]
    have ht_le_x : |t| ≤ |x| := by
      rcases le_total 0 x with hx0 | hx0
      · rw [uIoc_of_le hx0] at ht
        rw [abs_of_nonneg hx0, abs_of_nonneg ht.1.le]; exact ht.2
      · rw [uIoc_of_ge hx0] at ht
        rw [abs_of_nonpos hx0, abs_of_nonpos ht.2]; linarith [ht.1]
    have hQt : 1 / 2 ≤ Q t := hδ (by simpa [Real.dist_eq] using ht_abs)
    set w : ℝ := √(1 + κ ^ 2 * t ^ 2)
    have hw_ge : 1 ≤ w := Real.one_le_sqrt.mpr
      (by linarith [mul_nonneg (sq_nonneg κ) (sq_nonneg t)])
    have hw_sq : w ^ 2 = 1 + κ ^ 2 * t ^ 2 := Real.sq_sqrt (by positivity)
    have hden_ge : 3 / 2 ≤ w * (1 + w * Q t) := by nlinarith
    have hdiff_eq : w⁻¹ - Q t = (1 - (1 + κ ^ 2 * t ^ 2) * Q t ^ 2) / (w * (1 + w * Q t)) := by
      have hw0 : w ≠ 0 := by linarith
      have h1wQ : 1 + w * Q t ≠ 0 := by nlinarith
      field_simp [hw0, h1wQ]
      rw [← hw_sq]; ring
    have hnum_eq : 1 - (1 + κ ^ 2 * t ^ 2) * Q t ^ 2 =
        t ^ 6 * (-5 / 8 * κ ^ 6 + 15 / 64 * κ ^ 8 * t ^ 2 - 9 / 64 * κ ^ 10 * t ^ 4) := by
      dsimp [Q]; ring
    have hpoly_le : |-5 / 8 * κ ^ 6 + 15 / 64 * κ ^ 8 * t ^ 2 - 9 / 64 * κ ^ 10 * t ^ 4| ≤ C := by
      have ht2 : t ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs t]
        exact sq_le_sq' (by linarith [abs_nonneg t, ht_abs]) ht_abs.le
      have ht4 : t ^ 4 ≤ δ ^ 4 := by nlinarith [sq_nonneg t, sq_nonneg δ]
      have h1 : |-5 / 8 * κ ^ 6 + 15 / 64 * κ ^ 8 * t ^ 2 - 9 / 64 * κ ^ 10 * t ^ 4| ≤
          |-5 / 8 * κ ^ 6| + |15 / 64 * κ ^ 8 * t ^ 2| + |9 / 64 * κ ^ 10 * t ^ 4| := by
        linarith [abs_sub (-5 / 8 * κ ^ 6 + 15 / 64 * κ ^ 8 * t ^ 2) (9 / 64 * κ ^ 10 * t ^ 4),
          abs_add_le (-5 / 8 * κ ^ 6) (15 / 64 * κ ^ 8 * t ^ 2)]
      have ha1 : |-5 / 8 * κ ^ 6| = 5 / 8 * κ ^ 6 := by
        rw [show (-5 : ℝ) / 8 * κ ^ 6 = -(5 / 8 * κ ^ 6) by ring, abs_neg]
        exact abs_of_nonneg (by positivity)
      have ha2 : |15 / 64 * κ ^ 8 * t ^ 2| = 15 / 64 * κ ^ 8 * t ^ 2 :=
        abs_of_nonneg (by positivity)
      have ha3 : |9 / 64 * κ ^ 10 * t ^ 4| = 9 / 64 * κ ^ 10 * t ^ 4 :=
        abs_of_nonneg (by positivity)
      rw [ha1, ha2, ha3] at h1
      dsimp [C]
      have h8 : 0 ≤ κ ^ 8 := by positivity
      have h10 : 0 ≤ κ ^ 10 := by positivity
      nlinarith
    rw [Real.norm_eq_abs, hdiff_eq, abs_div, hnum_eq, abs_mul, abs_pow]
    have hnum_le : |t| ^ 6 * |-5 / 8 * κ ^ 6 + 15 / 64 * κ ^ 8 * t ^ 2 - 9 / 64 * κ ^ 10 * t ^ 4| ≤
        C * |x| ^ 6 := by
      have ht6 : |t| ^ 6 ≤ |x| ^ 6 := pow_le_pow_left₀ (abs_nonneg _) ht_le_x 6
      calc |t| ^ 6 * |-5 / 8 * κ ^ 6 + 15 / 64 * κ ^ 8 * t ^ 2 - 9 / 64 * κ ^ 10 * t ^ 4|
          ≤ |x| ^ 6 * C := mul_le_mul ht6 hpoly_le (abs_nonneg _) (by positivity)
        _ = C * |x| ^ 6 := mul_comm _ _
    have hden_abs : (1 : ℝ) ≤ |w * (1 + w * Q t)| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    exact (div_le_self (by positivity) hden_abs).trans hnum_le
  · rw [sub_zero]; exact le_of_eq (by ring)

private lemma iteratedDeriv_exp_eq : ∀ k : ℕ, iteratedDeriv k Real.exp = Real.exp
  | 0 => rfl
  | k + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_exp_eq k]
    ext x
    exact (Real.hasDerivAt_exp x).deriv

private lemma exp_sub_poly5_isLittleO :
    (fun u : ℝ ↦ Real.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120))
      =o[𝓝 0] (fun u : ℝ ↦ u ^ 5) := by
  have h := (taylor_isLittleO_univ (n := 5) (f := Real.exp) (x₀ := 0)
    (Real.contDiff_exp (n := 5))).congr_right fun u ↦ by rw [sub_zero]
  refine h.congr_left fun u ↦ ?_
  rw [taylor_within_apply]
  have hsum : ∑ k ∈ Finset.range 6, ((Nat.factorial k : ℝ)⁻¹ * (u - 0) ^ k) •
      iteratedDerivWithin k Real.exp Set.univ 0 =
      1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 := by
    have h6 : (∑ k ∈ Finset.range 6, ((Nat.factorial k : ℝ)⁻¹ * (u - 0) ^ k) •
        iteratedDerivWithin k Real.exp Set.univ 0) =
        (Nat.factorial 0 : ℝ)⁻¹ * u ^ 0 * iteratedDeriv 0 Real.exp 0 +
        (Nat.factorial 1 : ℝ)⁻¹ * u ^ 1 * iteratedDeriv 1 Real.exp 0 +
        (Nat.factorial 2 : ℝ)⁻¹ * u ^ 2 * iteratedDeriv 2 Real.exp 0 +
        (Nat.factorial 3 : ℝ)⁻¹ * u ^ 3 * iteratedDeriv 3 Real.exp 0 +
        (Nat.factorial 4 : ℝ)⁻¹ * u ^ 4 * iteratedDeriv 4 Real.exp 0 +
        (Nat.factorial 5 : ℝ)⁻¹ * u ^ 5 * iteratedDeriv 5 Real.exp 0 := by
      simp only [sub_zero, smul_eq_mul, iteratedDerivWithin_univ, Finset.sum_range_succ,
        Finset.range_zero, Finset.sum_empty, zero_add]
    rw [h6]
    simp only [iteratedDeriv_exp_eq, Real.exp_zero, mul_one]
    norm_num [Nat.factorial]
    ring
  rw [hsum]

private lemma abs_mul_le_one {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg u, abs_nonneg v]

private lemma poly5_lipschitz_bound {a b c₀ c₁ c₂ c₃ c₄ c₅ : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(c₀ + c₁ * a + c₂ * a ^ 2 + c₃ * a ^ 3 + c₄ * a ^ 4 + c₅ * a ^ 5) -
      (c₀ + c₁ * b + c₂ * b ^ 2 + c₃ * b ^ 3 + c₄ * b ^ 4 + c₅ * b ^ 5)| ≤
      (|c₁| + 2 * |c₂| + 3 * |c₃| + 4 * |c₄| + 5 * |c₅|) * |a - b| := by
  have h2 : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  have h3 : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have h4 : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
  have h5 : a ^ 5 - b ^ 5 =
      (a - b) * (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4) := by ring
  have ha2 : |a ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha
  have hb2 : |b ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hb
  have ha3 : |a ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha
  have hb3 : |b ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hb
  have ha4 : |a ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ha
  have hb4 : |b ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hb
  have hd2 : |a ^ 2 - b ^ 2| ≤ 2 * |a - b| := by
    rw [h2, abs_mul, mul_comm]; gcongr; exact (abs_add_le _ _).trans (by linarith)
  have hd3 : |a ^ 3 - b ^ 3| ≤ 3 * |a - b| := by
    rw [h3, abs_mul, mul_comm]; gcongr
    have hmul : |a * b| ≤ 1 := abs_mul_le_one ha hb
    linarith [abs_add_le (a ^ 2 + a * b) (b ^ 2), abs_add_le (a ^ 2) (a * b)]
  have hd4 : |a ^ 4 - b ^ 4| ≤ 4 * |a - b| := by
    rw [h4, abs_mul, mul_comm]; gcongr
    have h21 : |a ^ 2 * b| ≤ 1 := abs_mul_le_one ha2 hb
    have h12 : |a * b ^ 2| ≤ 1 := abs_mul_le_one ha hb2
    linarith [abs_add_le (a ^ 3 + a ^ 2 * b + a * b ^ 2) (b ^ 3),
      abs_add_le (a ^ 3 + a ^ 2 * b) (a * b ^ 2), abs_add_le (a ^ 3) (a ^ 2 * b)]
  have hd5 : |a ^ 5 - b ^ 5| ≤ 5 * |a - b| := by
    rw [h5, abs_mul, mul_comm]; gcongr
    have h31 : |a ^ 3 * b| ≤ 1 := abs_mul_le_one ha3 hb
    have h22 : |a ^ 2 * b ^ 2| ≤ 1 := abs_mul_le_one ha2 hb2
    have h13 : |a * b ^ 3| ≤ 1 := abs_mul_le_one ha hb3
    linarith [abs_add_le (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3) (b ^ 4),
      abs_add_le (a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2) (a * b ^ 3),
      abs_add_le (a ^ 4 + a ^ 3 * b) (a ^ 2 * b ^ 2),
      abs_add_le (a ^ 4) (a ^ 3 * b)]
  have hsplit : (c₀ + c₁ * a + c₂ * a ^ 2 + c₃ * a ^ 3 + c₄ * a ^ 4 + c₅ * a ^ 5) -
      (c₀ + c₁ * b + c₂ * b ^ 2 + c₃ * b ^ 3 + c₄ * b ^ 4 + c₅ * b ^ 5) =
      c₁ * (a - b) + c₂ * (a ^ 2 - b ^ 2) + c₃ * (a ^ 3 - b ^ 3) +
        c₄ * (a ^ 4 - b ^ 4) + c₅ * (a ^ 5 - b ^ 5) := by ring
  rw [hsplit]
  have htri : |c₁ * (a - b) + c₂ * (a ^ 2 - b ^ 2) + c₃ * (a ^ 3 - b ^ 3) +
      c₄ * (a ^ 4 - b ^ 4) + c₅ * (a ^ 5 - b ^ 5)| ≤
      |c₁| * |a - b| + |c₂| * |a ^ 2 - b ^ 2| + |c₃| * |a ^ 3 - b ^ 3| +
        |c₄| * |a ^ 4 - b ^ 4| + |c₅| * |a ^ 5 - b ^ 5| := by
    simp only [← abs_mul]
    linarith [abs_add_le (c₁ * (a - b) + c₂ * (a ^ 2 - b ^ 2) + c₃ * (a ^ 3 - b ^ 3) +
        c₄ * (a ^ 4 - b ^ 4)) (c₅ * (a ^ 5 - b ^ 5)),
      abs_add_le (c₁ * (a - b) + c₂ * (a ^ 2 - b ^ 2) + c₃ * (a ^ 3 - b ^ 3))
        (c₄ * (a ^ 4 - b ^ 4)),
      abs_add_le (c₁ * (a - b) + c₂ * (a ^ 2 - b ^ 2)) (c₃ * (a ^ 3 - b ^ 3)),
      abs_add_le (c₁ * (a - b)) (c₂ * (a ^ 2 - b ^ 2))]
  calc |c₁ * (a - b) + c₂ * (a ^ 2 - b ^ 2) + c₃ * (a ^ 3 - b ^ 3) +
        c₄ * (a ^ 4 - b ^ 4) + c₅ * (a ^ 5 - b ^ 5)|
      ≤ |c₁| * |a - b| + |c₂| * |a ^ 2 - b ^ 2| + |c₃| * |a ^ 3 - b ^ 3| +
          |c₄| * |a ^ 4 - b ^ 4| + |c₅| * |a ^ 5 - b ^ 5| := htri
    _ ≤ |c₁| * |a - b| + |c₂| * (2 * |a - b|) + |c₃| * (3 * |a - b|) +
          |c₄| * (4 * |a - b|) + |c₅| * (5 * |a - b|) := by
        gcongr
    _ = (|c₁| + 2 * |c₂| + 3 * |c₃| + 4 * |c₄| + 5 * |c₅|) * |a - b| := by ring

/-- Fifth-order Taylor remainder estimate for $\exp_\kappa(x)$:
$\exp_\kappa(x) - P_5(\kappa, x) = o(x^5)$ as $x \to 0$. -/
theorem kExp_sub_taylor5_isLittleO (κ : ℝ) :
    (fun x : ℝ ↦ Real.kExp κ x - kExpTaylorPoly5 κ x) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
  let P_e : ℝ → ℝ := fun u ↦ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120
  let U_5 : ℝ → ℝ := fun x ↦ x - κ ^ 2 / 6 * x ^ 3 + 3 * κ ^ 4 / 40 * x ^ 5
  have hk_O : Real.kNum κ =O[𝓝 0] (id : ℝ → ℝ) :=
    IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by simpa using abs_kNum_le κ x)
  have hk5_O : (fun x : ℝ ↦ (Real.kNum κ x) ^ 5) =O[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
    simpa using hk_O.pow 5
  have hk_tend : Tendsto (Real.kNum κ) (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_kNum κ).tendsto 0
  have hU_tend : Tendsto U_5 (𝓝 0) (𝓝 0) := by
    have hc : Continuous U_5 := by dsimp [U_5]; fun_prop
    simpa [U_5] using hc.tendsto 0
  have h1 : (fun x : ℝ ↦ Real.kExp κ x - P_e (Real.kNum κ x)) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
    (exp_sub_poly5_isLittleO.comp_tendsto hk_tend).trans_isBigO hk5_O
  have h2 : (fun x : ℝ ↦ P_e (Real.kNum κ x) - P_e (U_5 x)) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
    have hcomp : (fun x : ℝ ↦ P_e (Real.kNum κ x) - P_e (U_5 x))
        =O[𝓝 0] (fun x : ℝ ↦ Real.kNum κ x - U_5 x) := by
      refine IsBigO.of_bound (1 + 2 * (1 / 2 : ℝ) + 3 * (1 / 6) + 4 * (1 / 24) + 5 * (1 / 120)) ?_
      have hk1 : ∀ᶠ x in 𝓝 (0 : ℝ), |Real.kNum κ x| ≤ 1 :=
        hk_tend.eventually (Metric.ball_mem_nhds 0 one_pos) |>.mono fun x hx ↦
          (by simpa [Real.dist_eq] using hx.le)
      have hU1 : ∀ᶠ x in 𝓝 (0 : ℝ), |U_5 x| ≤ 1 :=
        hU_tend.eventually (Metric.ball_mem_nhds 0 one_pos) |>.mono fun x hx ↦
          (by simpa [Real.dist_eq] using hx.le)
      filter_upwards [hk1, hU1] with x hkx hUx
      have hlip := poly5_lipschitz_bound (c₀ := 1) (c₁ := 1) (c₂ := 1 / 2) (c₃ := 1 / 6)
        (c₄ := 1 / 24) (c₅ := 1 / 120) hkx hUx
      have heq_a : P_e (Real.kNum κ x) = 1 + 1 * Real.kNum κ x + 1 / 2 * Real.kNum κ x ^ 2 +
          1 / 6 * Real.kNum κ x ^ 3 + 1 / 24 * Real.kNum κ x ^ 4 + 1 / 120 * Real.kNum κ x ^ 5 := by
        dsimp [P_e]; ring
      have heq_b : P_e (U_5 x) = 1 + 1 * U_5 x + 1 / 2 * U_5 x ^ 2 +
          1 / 6 * U_5 x ^ 3 + 1 / 24 * U_5 x ^ 4 + 1 / 120 * U_5 x ^ 5 := by
        dsimp [P_e]; ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, heq_a, heq_b]
      refine hlip.trans_eq ?_
      norm_num
    exact (hcomp.trans (kNum_sub_poly5_isBigO κ)).trans_isLittleO
      (isLittleO_pow_pow (by norm_num : 5 < 7))
  have h3 : (fun x : ℝ ↦ P_e (U_5 x) - kExpTaylorPoly5 κ x) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
    let v : ℝ → ℝ := fun x ↦ x ^ 3 * (-κ ^ 2 / 6 + 3 * κ ^ 4 / 40 * x ^ 2)
    have hv : v =O[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
      have hc : Continuous (fun x : ℝ ↦ -κ ^ 2 / 6 + 3 * κ ^ 4 / 40 * x ^ 2) := by fun_prop
      simpa [v] using (isBigO_refl (fun x : ℝ ↦ x ^ 3) (𝓝 0)).mul (hc.continuousAt.isBigO_one ℝ)
    have hU2 : (fun x : ℝ ↦ U_5 x ^ 2 - (x ^ 2 - κ ^ 2 / 3 * x ^ 4)) =o[𝓝 0]
        (fun x : ℝ ↦ x ^ 5) := by
      have hrem : (fun x : ℝ ↦ U_5 x ^ 2 - (x ^ 2 - κ ^ 2 / 3 * x ^ 4)) =
          fun x ↦ x ^ 6 * ((3 / 20 + 1 / 36) * κ ^ 4 - 1 / 40 * κ ^ 6 * x ^ 2 +
            9 / 1600 * κ ^ 8 * x ^ 4) := by
        ext x; dsimp [U_5]; ring
      rw [hrem]
      exact pow_mul_cont_isLittleO_pow5 (by fun_prop) (by norm_num)
    have hU3 : (fun x : ℝ ↦ U_5 x ^ 3 - (x ^ 3 - κ ^ 2 / 2 * x ^ 5)) =o[𝓝 0]
        (fun x : ℝ ↦ x ^ 5) := by
      have hsplit : ∀ x : ℝ, U_5 x ^ 3 - (x ^ 3 - κ ^ 2 / 2 * x ^ 5) =
          x ^ 7 * (9 / 40 * κ ^ 4) + (3 * x ^ 1 * v x ^ 2 + 1 * x ^ 0 * v x ^ 3) := fun x ↦ by
        dsimp [U_5, v]; ring
      simp_rw [hsplit]
      have ha : (fun x : ℝ ↦ x ^ 7 * (9 / 40 * κ ^ 4)) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        pow_mul_cont_isLittleO_pow5 continuous_const (by norm_num)
      have hb : (fun x : ℝ ↦ 3 * x ^ 1 * v x ^ 2) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hv 3
      have hc : (fun x : ℝ ↦ 1 * x ^ 0 * v x ^ 3) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hv 1
      exact ha.add (hb.add hc)
    have hU4 : (fun x : ℝ ↦ U_5 x ^ 4 - x ^ 4) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
      have hsplit : ∀ x : ℝ, U_5 x ^ 4 - x ^ 4 =
          4 * x ^ 3 * v x ^ 1 + 6 * x ^ 2 * v x ^ 2 + 4 * x ^ 1 * v x ^ 3 +
            1 * x ^ 0 * v x ^ 4 := fun x ↦ by
        dsimp [U_5, v]; ring
      simp_rw [hsplit]
      have h43 : (fun x : ℝ ↦ 4 * x ^ 3 * v x ^ 1) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hv 4
      have h62 : (fun x : ℝ ↦ 6 * x ^ 2 * v x ^ 2) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hv 6
      have h41 : (fun x : ℝ ↦ 4 * x ^ 1 * v x ^ 3) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hv 4
      have hv4 : (fun x : ℝ ↦ 1 * x ^ 0 * v x ^ 4) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hv 1
      exact ((h43.add h62).add h41).add hv4
    have hU5 : (fun x : ℝ ↦ U_5 x ^ 5 - x ^ 5) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
      have hsplit : ∀ x : ℝ, U_5 x ^ 5 - x ^ 5 =
          5 * x ^ 4 * v x ^ 1 + 10 * x ^ 3 * v x ^ 2 + 10 * x ^ 2 * v x ^ 3 +
            5 * x ^ 1 * v x ^ 4 + 1 * x ^ 0 * v x ^ 5 := fun x ↦ by
        dsimp [U_5, v]; ring
      simp_rw [hsplit]
      have h54 : (fun x : ℝ ↦ 5 * x ^ 4 * v x ^ 1) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hv 5
      have h103 : (fun x : ℝ ↦ 10 * x ^ 3 * v x ^ 2) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hv 10
      have h102 : (fun x : ℝ ↦ 10 * x ^ 2 * v x ^ 3) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hv 10
      have h51 : (fun x : ℝ ↦ 5 * x ^ 1 * v x ^ 4) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hv 5
      have hv5 : (fun x : ℝ ↦ 1 * x ^ 0 * v x ^ 5) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hv 1
      exact (((h54.add h103).add h102).add h51).add hv5
    have hpoly : ∀ x : ℝ, P_e (U_5 x) - kExpTaylorPoly5 κ x =
        (U_5 x ^ 2 - (x ^ 2 - κ ^ 2 / 3 * x ^ 4)) / 2 +
          (U_5 x ^ 3 - (x ^ 3 - κ ^ 2 / 2 * x ^ 5)) / 6 +
          (U_5 x ^ 4 - x ^ 4) / 24 + (U_5 x ^ 5 - x ^ 5) / 120 := fun x ↦ by
      dsimp [P_e, U_5, kExpTaylorPoly5]; ring
    simp_rw [hpoly]
    exact (((isLittleO_div_const hU2 2).add (isLittleO_div_const hU3 6)).add
      (isLittleO_div_const hU4 24)).add (isLittleO_div_const hU5 120)
  have h12 : (fun x : ℝ ↦ Real.kExp κ x - P_e (U_5 x)) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
    simpa [sub_add_sub_cancel] using h1.add h2
  simpa [sub_add_sub_cancel] using h12.add h3

private lemma log_one_add_sub_poly5_isBigO :
    (fun x : ℝ ↦ Real.log (1 + x) - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5))
      =O[𝓝 0] (fun x : ℝ ↦ x ^ 6) := by
  let L5 : ℝ → ℝ := fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5
  let L5' : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 - t ^ 3 + t ^ 4
  have hL5_deriv : ∀ t : ℝ, HasDerivAt L5 (L5' t) t := fun t ↦ by
    have h1 := hasDerivAt_id' t
    have h2 := (hasDerivAt_pow 2 t).div_const 2
    have h3 := (hasDerivAt_pow 3 t).div_const 3
    have h4 := (hasDerivAt_pow 4 t).div_const 4
    have h5 := (hasDerivAt_pow 5 t).div_const 5
    convert (((h1.sub h2).add h3).sub h4).add h5 using 1
    dsimp [L5']; ring
  refine IsBigO.of_bound 2 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hx
  have hmem : ∀ t ∈ uIcc (0 : ℝ) x, t ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := fun t ht ↦ by
    rcases le_total 0 x with hx0 | hx0
    · rw [uIcc_of_le hx0] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩
    · rw [uIcc_of_ge hx0] at ht
      exact ⟨by linarith [ht.1, hx.1], by linarith [ht.2]⟩
  have hpos : ∀ t ∈ uIcc (0 : ℝ) x, 0 < 1 + t := fun t ht ↦ by linarith [(hmem t ht).1]
  have hlog_int : (∫ t in (0 : ℝ)..x, (1 + t)⁻¹) = Real.log (1 + x) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt (fun u ↦ Real.log (1 + u)) (1 + t)⁻¹ t :=
      fun t ht ↦ by
        have hlin : HasDerivAt (fun u ↦ 1 + u) 1 t := by
          simpa using (hasDerivAt_id' t).const_add 1
        simpa using (hlin.log (hpos t ht).ne')
    have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t)⁻¹) (uIcc 0 x) :=
      ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ (hpos t ht).ne'
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
    simpa using hint
  have hL5_int : (∫ t in (0 : ℝ)..x, L5' t) = L5 x := by
    have hL5'cont : Continuous L5' := by dsimp [L5']; fun_prop
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hL5_deriv t)
      (hL5'cont.intervalIntegrable 0 x)
    simpa [L5] using h
  have hsub : Real.log (1 + x) - L5 x = ∫ t in (0 : ℝ)..x, ((1 + t)⁻¹ - L5' t) := by
    rw [← hlog_int, ← hL5_int, intervalIntegral.integral_sub]
    · exact (ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ (hpos t ht).ne').intervalIntegrable
    · exact (by dsimp [L5']; fun_prop : Continuous L5').intervalIntegrable 0 x
  rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * |x| ^ 5)
    fun t ht ↦ ?_).trans ?_
  · have ht_uIcc : t ∈ uIcc (0 : ℝ) x := Ioc_subset_Icc_self ht
    have ht_mem := hmem t ht_uIcc
    have ht_pos : 1 / 2 ≤ 1 + t := by linarith [ht_mem.1]
    have ht_le_x : |t| ≤ |x| := by
      rcases le_total 0 x with hx0 | hx0
      · rw [uIoc_of_le hx0] at ht
        rw [abs_of_nonneg hx0, abs_of_nonneg ht.1.le]; exact ht.2
      · rw [uIoc_of_ge hx0] at ht
        rw [abs_of_nonpos hx0, abs_of_nonpos ht.2]; linarith [ht.1]
    have heq : (1 + t)⁻¹ - L5' t = -(t ^ 5 / (1 + t)) := by
      have hne : 1 + t ≠ 0 := by linarith
      dsimp [L5']; field_simp [hne]; ring
    have h1t : |1 + t| = 1 + t := abs_of_pos (by linarith)
    rw [Real.norm_eq_abs, heq, abs_neg, abs_div, abs_pow, h1t]
    calc |t| ^ 5 / (1 + t) ≤ |t| ^ 5 / (1 / 2) := div_le_div_of_nonneg_left (by positivity)
          (by norm_num) ht_pos
      _ = 2 * |t| ^ 5 := by ring
      _ ≤ 2 * |x| ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht_le_x 5)
          (by norm_num)
  · rw [sub_zero]; exact le_of_eq (by ring)

private lemma kDualNum_sub_poly5_isLittleO (κ : ℝ) :
    (fun u : ℝ ↦ Real.kDualNum κ u - (u + κ ^ 2 / 6 * u ^ 3 + κ ^ 4 / 120 * u ^ 5))
      =o[𝓝 0] (fun u : ℝ ↦ u ^ 5) := by
  by_cases hκ : κ = 0
  · subst hκ
    simp [Real.kDualNum_zero_param]
  · let P_e : ℝ → ℝ := fun z ↦ 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120
    have hpos_tend : Tendsto (fun u : ℝ ↦ κ * u) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ ↦ κ * u) := continuous_const.mul continuous_id
      simpa using hc.tendsto 0
    have hneg_tend : Tendsto (fun u : ℝ ↦ -(κ * u)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ ↦ -(κ * u)) := (continuous_const.mul continuous_id).neg
      simpa using hc.tendsto 0
    have hku5 : (fun u : ℝ ↦ (κ * u) ^ 5) =O[𝓝 0] (fun u : ℝ ↦ u ^ 5) := by
      have hmul : (fun u : ℝ ↦ κ ^ 5 * u ^ 5) =O[𝓝 0] (fun u : ℝ ↦ u ^ 5) :=
        (isBigO_refl _ _).const_mul_left _
      exact hmul.congr_left fun u ↦ (mul_pow κ u 5).symm
    have hnku5 : (fun u : ℝ ↦ (-(κ * u)) ^ 5) =O[𝓝 0] (fun u : ℝ ↦ u ^ 5) := by
      have hmul : (fun u : ℝ ↦ (-κ) ^ 5 * u ^ 5) =O[𝓝 0] (fun u : ℝ ↦ u ^ 5) :=
        (isBigO_refl _ _).const_mul_left _
      exact hmul.congr_left fun u ↦ by ring
    have hp := (exp_sub_poly5_isLittleO.comp_tendsto hpos_tend).trans_isBigO hku5
    have hn := (exp_sub_poly5_isLittleO.comp_tendsto hneg_tend).trans_isBigO hnku5
    have hdiff := isLittleO_div_const (hp.sub hn) (2 * κ)
    refine hdiff.congr_left fun u ↦ ?_
    have hexp_eq : (Real.exp (κ * u) - Real.exp (-(κ * u))) / (2 * κ) = Real.kDualNum κ u := by
      simp only [Real.kDualNum_def, hκ, ↓reduceIte, Real.sinh_eq]
      ring
    have hpoly_eq : (P_e (κ * u) - P_e (-(κ * u))) / (2 * κ) =
        u + κ ^ 2 / 6 * u ^ 3 + κ ^ 4 / 120 * u ^ 5 := by
      dsimp [P_e]; field_simp [hκ]; ring
    rw [← hexp_eq, ← hpoly_eq]
    dsimp only [Function.comp_apply]
    ring

/-- Fifth-order Taylor remainder estimate for $\ln_\kappa(1 + x)$:
$\ln_\kappa(1 + x) - Q_5(\kappa, x) = o(x^5)$ as $x \to 0$. -/
theorem kLog_one_add_sub_taylor5_isLittleO (κ : ℝ) :
    (fun x : ℝ ↦ Real.kLog κ (1 + x) - kLogOneAddTaylorPoly5 κ x) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
  let L5 : ℝ → ℝ := fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5
  let S5 : ℝ → ℝ := fun u ↦ u + κ ^ 2 / 6 * u ^ 3 + κ ^ 4 / 120 * u ^ 5
  have hlog_tend : Tendsto (fun x : ℝ ↦ Real.log (1 + x)) (𝓝 0) (𝓝 0) := by
    have hadd : ContinuousAt (fun x : ℝ ↦ (1 : ℝ) + x) 0 :=
      continuousAt_const.add continuousAt_id
    have hc : ContinuousAt (fun x : ℝ ↦ Real.log (1 + x)) 0 := hadd.log (by norm_num)
    simpa using hc.tendsto
  have hL5_tend : Tendsto L5 (𝓝 0) (𝓝 0) := by
    have hc : Continuous L5 := by dsimp [L5]; fun_prop
    simpa [L5] using hc.tendsto 0
  have hL5_O : L5 =O[𝓝 0] (fun x : ℝ ↦ x) := by
    have hfac : L5 = fun x : ℝ ↦ x * (1 - x / 2 + x ^ 2 / 3 - x ^ 3 / 4 + x ^ 4 / 5) := by
      ext x; dsimp [L5]; ring
    rw [hfac]
    have hc : Continuous (fun x : ℝ ↦ 1 - x / 2 + x ^ 2 / 3 - x ^ 3 / 4 + x ^ 4 / 5) := by fun_prop
    have hO := (isBigO_refl (fun x : ℝ ↦ x) (𝓝 0)).mul (hc.continuousAt.isBigO_one ℝ)
    simpa using hO
  have hlog_O : (fun x : ℝ ↦ Real.log (1 + x)) =O[𝓝 0] (fun x : ℝ ↦ x) := by
    have h6 : (fun x : ℝ ↦ x ^ 6) =O[𝓝 0] (fun x : ℝ ↦ x) :=
      (isLittleO_pow_pow (by norm_num : 1 < 6)).isBigO.congr_right fun x ↦ pow_one x
    have hrem_O : (fun x : ℝ ↦ Real.log (1 + x) - L5 x) =O[𝓝 0] (fun x : ℝ ↦ x) :=
      log_one_add_sub_poly5_isBigO.trans h6
    simpa [sub_add_cancel] using hrem_O.add hL5_O
  have hlog5_O : (fun x : ℝ ↦ Real.log (1 + x) ^ 5) =O[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
    simpa using hlog_O.pow 5
  have h1 : (fun x : ℝ ↦ Real.kLog κ (1 + x) - S5 (Real.log (1 + x))) =o[𝓝 0]
      (fun x : ℝ ↦ x ^ 5) := by
    have hc := (kDualNum_sub_poly5_isLittleO κ).comp_tendsto hlog_tend
    exact hc.trans_isBigO hlog5_O
  have h2 : (fun x : ℝ ↦ S5 (Real.log (1 + x)) - S5 (L5 x)) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
    have hcomp : (fun x : ℝ ↦ S5 (Real.log (1 + x)) - S5 (L5 x)) =O[𝓝 0]
        (fun x : ℝ ↦ Real.log (1 + x) - L5 x) := by
      refine IsBigO.of_bound (1 + 3 * (κ ^ 2 / 6) + 5 * (κ ^ 4 / 120)) ?_
      have hl1 : ∀ᶠ x in 𝓝 (0 : ℝ), |Real.log (1 + x)| ≤ 1 :=
        hlog_tend.eventually (Metric.ball_mem_nhds 0 one_pos) |>.mono fun x hx ↦
          (by simpa [Real.dist_eq] using hx.le)
      have hL1 : ∀ᶠ x in 𝓝 (0 : ℝ), |L5 x| ≤ 1 :=
        hL5_tend.eventually (Metric.ball_mem_nhds 0 one_pos) |>.mono fun x hx ↦
          (by simpa [Real.dist_eq] using hx.le)
      filter_upwards [hl1, hL1] with x hlx hLx
      have hlip := poly5_lipschitz_bound (c₀ := 0) (c₁ := 1) (c₂ := 0) (c₃ := κ ^ 2 / 6)
        (c₄ := 0) (c₅ := κ ^ 4 / 120) hlx hLx
      have heq_a : S5 (Real.log (1 + x)) = 0 + 1 * Real.log (1 + x) + 0 * Real.log (1 + x) ^ 2 +
          κ ^ 2 / 6 * Real.log (1 + x) ^ 3 + 0 * Real.log (1 + x) ^ 4 +
          κ ^ 4 / 120 * Real.log (1 + x) ^ 5 := by
        dsimp [S5]; ring
      have heq_b : S5 (L5 x) = 0 + 1 * L5 x + 0 * L5 x ^ 2 + κ ^ 2 / 6 * L5 x ^ 3 +
          0 * L5 x ^ 4 + κ ^ 4 / 120 * L5 x ^ 5 := by
        dsimp [S5]; ring
      rw [Real.norm_eq_abs, Real.norm_eq_abs, heq_a, heq_b]
      refine hlip.trans_eq ?_
      have h1 : |(1 : ℝ)| = 1 := abs_one
      have h3 : |κ ^ 2 / 6| = κ ^ 2 / 6 := abs_of_nonneg (by positivity)
      have h5 : |κ ^ 4 / 120| = κ ^ 4 / 120 := abs_of_nonneg (by positivity)
      rw [h1, h3, h5, abs_zero]
      ring
    exact (hcomp.trans log_one_add_sub_poly5_isBigO).trans_isLittleO
      (isLittleO_pow_pow (by norm_num : 5 < 6))
  have h3 : (fun x : ℝ ↦ S5 (L5 x) - kLogOneAddTaylorPoly5 κ x) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
    let w : ℝ → ℝ := fun x ↦ -x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5
    have hw : w =O[𝓝 0] (fun x : ℝ ↦ x ^ 2) := by
      have hrem : w = fun x : ℝ ↦ x ^ 2 * (-1 / 2 + 1 / 3 * x - 1 / 4 * x ^ 2 + 1 / 5 * x ^ 3) := by
        ext x; dsimp [w]; ring
      rw [hrem]
      have hc : Continuous (fun x : ℝ ↦ -1 / 2 + 1 / 3 * x - 1 / 4 * x ^ 2 + 1 / 5 * x ^ 3) := by
        fun_prop
      simpa using (isBigO_refl (fun x : ℝ ↦ x ^ 2) (𝓝 0)).mul (hc.continuousAt.isBigO_one ℝ)
    let w3 : ℝ → ℝ := fun x ↦ x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5
    have hw3 : w3 =O[𝓝 0] (fun x : ℝ ↦ x ^ 3) := by
      have hrem : w3 = fun x : ℝ ↦ x ^ 3 * (1 / 3 - 1 / 4 * x + 1 / 5 * x ^ 2) := by
        ext x; dsimp [w3]; ring
      rw [hrem]
      have hc : Continuous (fun x : ℝ ↦ 1 / 3 - 1 / 4 * x + 1 / 5 * x ^ 2) := by fun_prop
      simpa using (isBigO_refl (fun x : ℝ ↦ x ^ 3) (𝓝 0)).mul (hc.continuousAt.isBigO_one ℝ)
    let w4 : ℝ → ℝ := fun x ↦ -x ^ 4 / 4 + x ^ 5 / 5
    have hw4 : w4 =O[𝓝 0] (fun x : ℝ ↦ x ^ 4) := by
      have hrem : w4 = fun x : ℝ ↦ x ^ 4 * (-1 / 4 + 1 / 5 * x) := by
        ext x; dsimp [w4]; ring
      rw [hrem]
      have hc : Continuous (fun x : ℝ ↦ -1 / 4 + 1 / 5 * x) := by fun_prop
      simpa using (isBigO_refl (fun x : ℝ ↦ x ^ 4) (𝓝 0)).mul (hc.continuousAt.isBigO_one ℝ)
    have hL3 : (fun x : ℝ ↦ L5 x ^ 3 - (x ^ 3 - 3 / 2 * x ^ 4 + 7 / 4 * x ^ 5)) =o[𝓝 0]
        (fun x : ℝ ↦ x ^ 5) := by
      have hsplit : ∀ x : ℝ, L5 x ^ 3 - (x ^ 3 - 3 / 2 * x ^ 4 + 7 / 4 * x ^ 5) =
          3 * x ^ 2 * w4 x ^ 1 + (-3) * x ^ 3 * w3 x ^ 1 + 3 * x ^ 1 * w3 x ^ 2 +
            1 * x ^ 0 * w x ^ 3 := fun x ↦ by
        dsimp [L5, w, w3, w4]; ring
      simp_rw [hsplit]
      have ha : (fun x : ℝ ↦ 3 * x ^ 2 * w4 x ^ 1) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hw4 3
      have hb : (fun x : ℝ ↦ (-3) * x ^ 3 * w3 x ^ 1) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hw3 (-3)
      have hc : (fun x : ℝ ↦ 3 * x ^ 1 * w3 x ^ 2) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hw3 3
      have hd : (fun x : ℝ ↦ 1 * x ^ 0 * w x ^ 3) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hw 1
      exact ((ha.add hb).add hc).add hd
    have hL5 : (fun x : ℝ ↦ L5 x ^ 5 - x ^ 5) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
      have hsplit : ∀ x : ℝ, L5 x ^ 5 - x ^ 5 =
          5 * x ^ 4 * w x ^ 1 + 10 * x ^ 3 * w x ^ 2 + 10 * x ^ 2 * w x ^ 3 +
            5 * x ^ 1 * w x ^ 4 + 1 * x ^ 0 * w x ^ 5 := fun x ↦ by
        dsimp [L5, w]; ring
      simp_rw [hsplit]
      have ha : (fun x : ℝ ↦ 5 * x ^ 4 * w x ^ 1) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hw 5
      have hb : (fun x : ℝ ↦ 10 * x ^ 3 * w x ^ 2) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hw 10
      have hc : (fun x : ℝ ↦ 10 * x ^ 2 * w x ^ 3) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hw 10
      have hd : (fun x : ℝ ↦ 5 * x ^ 1 * w x ^ 4) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hw 5
      have he : (fun x : ℝ ↦ 1 * x ^ 0 * w x ^ 5) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) :=
        isLittleO_pow_isBigO_pow (by norm_num) hw 1
      exact (((ha.add hb).add hc).add hd).add he
    have hpoly : ∀ x : ℝ, S5 (L5 x) - kLogOneAddTaylorPoly5 κ x =
        κ ^ 2 / 6 * (L5 x ^ 3 - (x ^ 3 - 3 / 2 * x ^ 4 + 7 / 4 * x ^ 5)) +
          κ ^ 4 / 120 * (L5 x ^ 5 - x ^ 5) := fun x ↦ by
      dsimp [S5, L5, kLogOneAddTaylorPoly5]; ring
    simp_rw [hpoly]
    exact (hL3.const_mul_left _).add (hL5.const_mul_left _)
  have h12 : (fun x : ℝ ↦ Real.kLog κ (1 + x) - S5 (L5 x)) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
    simpa [sub_add_sub_cancel] using h1.add h2
  simpa [sub_add_sub_cancel] using h12.add h3

private lemma eq_zero_of_sum_pow_isLittleO {d : Fin 6 → ℝ}
    (hd : (fun x : ℝ ↦ ∑ k : Fin 6, d k * x ^ (k : ℕ)) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5)) :
    ∀ k : Fin 6, d k = 0 := by
  have hlt : ∀ m : ℕ, m < 6 → ∀ (k : Fin 6), (k : ℕ) ≤ m → d k = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ k hk
      have hk0 : k = 0 := Fin.ext (Nat.le_zero.mp hk)
      subst hk0
      have h0 : Tendsto (fun x : ℝ ↦ ∑ k : Fin 6, d k * x ^ (k : ℕ)) (𝓝 0) (𝓝 0) :=
        hd.tendsto_zero_of_tendsto (by simpa using (continuous_pow 5).tendsto (0 : ℝ))
      have h1 : Tendsto (fun x : ℝ ↦ ∑ k : Fin 6, d k * x ^ (k : ℕ)) (𝓝 0) (𝓝 (d 0)) := by
        have hc : Continuous (fun x : ℝ ↦ ∑ k : Fin 6, d k * x ^ (k : ℕ)) := by fun_prop
        simpa [Fin.sum_univ_six] using hc.tendsto 0
      exact tendsto_nhds_unique h1 h0
    | succ m ih =>
      intro hm k hk
      rcases Nat.lt_or_eq_of_le hk with hlt_m | heq_m
      · exact ih (Nat.lt_of_succ_lt hm) k (Nat.lt_succ_iff.mp hlt_m)
      · have hprev : ∀ j : Fin 6, (j : ℕ) < m + 1 → d j = 0 :=
          fun j hj ↦ ih (Nat.lt_of_succ_lt hm) j (Nat.lt_succ_iff.mp hj)
        have h_eq : ∀ x : ℝ, x ≠ 0 →
            (∑ j : Fin 6, d j * x ^ (j : ℕ)) / x ^ (m + 1) =
              d k + ∑ j : Fin 6,
                if (m + 1) < (j : ℕ) then d j * x ^ ((j : ℕ) - (m + 1)) else 0 := by
          intro x hx
          rw [Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hterm : d k * x ^ (k : ℕ) / x ^ (m + 1) = d k := by
            rw [heq_m, mul_div_cancel_right₀ _ (pow_ne_zero _ hx)]
          rw [hterm]
          have hrhs : ∑ j : Fin 6, (if (m + 1) < (j : ℕ) then
              d j * x ^ ((j : ℕ) - (m + 1)) else 0) =
              ∑ j ∈ Finset.univ.erase k, (if (m + 1) < (j : ℕ) then
                d j * x ^ ((j : ℕ) - (m + 1)) else 0) := by
            have he := (Finset.add_sum_erase (Finset.univ : Finset (Fin 6))
              (fun j ↦ if (m + 1) < (j : ℕ) then d j * x ^ ((j : ℕ) - (m + 1)) else 0)
              (Finset.mem_univ k)).symm
            have hk_lt : ¬ (m + 1) < (k : ℕ) := by omega
            simp only [hk_lt, ↓reduceIte, zero_add] at he
            exact he
          rw [hrhs]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_erase] at hj
          by_cases hgt : m + 1 < (j : ℕ)
          · simp only [hgt, ↓reduceIte]
            have hpow : x ^ (j : ℕ) = x ^ (m + 1) * x ^ ((j : ℕ) - (m + 1)) := by
              rw [← pow_add, Nat.add_sub_of_le hgt.le]
            rw [hpow]
            field_simp [pow_ne_zero (m + 1) hx]
          · simp only [hgt, ↓reduceIte]
            have hlt_j : (j : ℕ) < m + 1 := by
              rcases Nat.lt_or_eq_of_le (not_lt.mp hgt) with h1 | h1
              · exact h1
              · exfalso; exact hj.1 (Fin.ext (h1.trans heq_m.symm))
            rw [hprev j hlt_j, zero_mul, zero_div]
        have hdiv_tend : Tendsto (fun x : ℝ ↦ (∑ j : Fin 6, d j * x ^ (j : ℕ)) / x ^ (m + 1))
            (𝓝[≠] 0) (𝓝 0) := by
          have hxm : (fun x : ℝ ↦ x ^ 5 * (x ^ (m + 1))⁻¹) =ᶠ[𝓝[≠] 0]
              fun x : ℝ ↦ x ^ (5 - (m + 1)) := by
            filter_upwards [self_mem_nhdsWithin] with x hx
            have hpow : x ^ 5 = x ^ (m + 1) * x ^ (5 - (m + 1)) := by
              rw [← pow_add, Nat.add_sub_of_le (by omega)]
            rw [hpow, ← div_eq_mul_inv, mul_div_cancel_left₀ _ (pow_ne_zero _ hx)]
          have ho : (fun x : ℝ ↦ (∑ j : Fin 6, d j * x ^ (j : ℕ)) / x ^ (m + 1)) =o[𝓝[≠] 0]
              fun _ : ℝ ↦ (1 : ℝ) := by
            have h1 := ((hd.mono nhdsWithin_le_nhds).mul_isBigO
              (isBigO_refl (fun x : ℝ ↦ (x ^ (m + 1))⁻¹) (𝓝[≠] 0))).congr
              (fun x ↦ (div_eq_mul_inv _ _).symm) (fun _ ↦ rfl)
            have h1' : (fun x : ℝ ↦ (∑ j : Fin 6, d j * x ^ (j : ℕ)) / x ^ (m + 1)) =o[𝓝[≠] 0]
                fun x : ℝ ↦ x ^ (5 - (m + 1)) := h1.congr' EventuallyEq.rfl hxm
            rcases Nat.eq_or_lt_of_le (show m + 1 ≤ 5 by omega) with heq5 | hlt5
            · simpa [heq5] using h1'
            · have hle : (fun x : ℝ ↦ x ^ (5 - (m + 1))) =O[𝓝[≠] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
                ((continuous_pow _).continuousAt (x := 0)).isBigO_one ℝ |>.mono nhdsWithin_le_nhds
              exact h1'.trans_isBigO hle
          simpa using ho.tendsto_zero_of_tendsto tendsto_const_nhds
        have hrhs_tend : Tendsto (fun x : ℝ ↦
            d k + ∑ j : Fin 6, if (m + 1) < (j : ℕ) then d j * x ^ ((j : ℕ) - (m + 1)) else 0)
            (𝓝[≠] 0) (𝓝 (d k)) := by
          let g : Fin 6 → ℝ → ℝ := fun j x ↦
            if (m + 1) < (j : ℕ) then d j * x ^ ((j : ℕ) - (m + 1)) else 0
          have hterm : ∀ j : Fin 6, Tendsto (g j) (𝓝[≠] 0) (𝓝 0) := fun j ↦ by
            by_cases hgt : m + 1 < (j : ℕ)
            · simp only [g, hgt, ↓reduceIte]
              have hc : Continuous (fun x : ℝ ↦ d j * x ^ ((j : ℕ) - (m + 1))) := by fun_prop
              have h0 : d j * (0 : ℝ) ^ ((j : ℕ) - (m + 1)) = 0 := by
                rw [zero_pow (Nat.sub_ne_zero_of_lt hgt), mul_zero]
              simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
            · simp [g, hgt]
          have hsum_eq : (fun x : ℝ ↦ ∑ j : Fin 6, g j x) =
              fun x ↦ g 0 x + g 1 x + g 2 x + g 3 x + g 4 x + g 5 x := by
            ext x; exact Fin.sum_univ_six (fun j ↦ g j x)
          have hsum0 : Tendsto (fun x : ℝ ↦ ∑ j : Fin 6, g j x) (𝓝[≠] 0) (𝓝 0) := by
            rw [hsum_eq]
            simpa using (((((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)).add
              (hterm 4)).add (hterm 5)
          simpa [g] using tendsto_const_nhds.add hsum0
        have heq_ev : (fun x : ℝ ↦ (∑ j : Fin 6, d j * x ^ (j : ℕ)) / x ^ (m + 1)) =ᶠ[𝓝[≠] 0]
            fun x : ℝ ↦
              d k + ∑ j : Fin 6,
                if (m + 1) < (j : ℕ) then d j * x ^ ((j : ℕ) - (m + 1)) else 0 := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact h_eq x hx
        exact tendsto_nhds_unique (hrhs_tend.congr' heq_ev.symm) hdiv_tend
  intro k
  exact hlt (k : ℕ) k.isLt k le_rfl

private lemma taylorWithinEval_eq_of_isLittleO {f : ℝ → ℝ} {s : Set ℝ} (hs_conv : Convex ℝ s)
    (hs_mem : s ∈ 𝓝 (0 : ℝ)) (hf : ContDiffOn ℝ 5 f s) {a : ℕ → ℝ}
    (hrem : (fun x : ℝ ↦ f x - ∑ k ∈ Finset.range 6, a k * x ^ k) =o[𝓝 0]
      (fun x : ℝ ↦ x ^ 5)) :
    ∀ x : ℝ, taylorWithinEval f 5 s 0 x = ∑ k ∈ Finset.range 6, a k * x ^ k := by
  have h0s : (0 : ℝ) ∈ s := mem_of_mem_nhds hs_mem
  have htay : (fun x : ℝ ↦ f x - taylorWithinEval f 5 s 0 x) =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
    have h := (taylor_isLittleO hs_conv h0s hf).congr_right fun x ↦ by rw [sub_zero]
    rwa [nhdsWithin_eq_nhds.mpr hs_mem] at h
  have hdiff : (fun x : ℝ ↦ taylorWithinEval f 5 s 0 x - ∑ k ∈ Finset.range 6, a k * x ^ k)
      =o[𝓝 0] (fun x : ℝ ↦ x ^ 5) := by
    simpa [sub_sub_sub_cancel_left] using hrem.sub htay
  let c : ℕ → ℝ := fun k ↦ (Nat.factorial k : ℝ)⁻¹ * iteratedDerivWithin k f s 0
  have hsum_eq : ∀ x : ℝ, taylorWithinEval f 5 s 0 x = ∑ k ∈ Finset.range 6, c k * x ^ k :=
      fun x ↦ by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [c]; simp only [sub_zero]; ring
  have hd_zero := eq_zero_of_sum_pow_isLittleO (d := fun k : Fin 6 ↦ c (k : ℕ) - a (k : ℕ)) (by
    refine hdiff.congr_left fun x ↦ ?_
    rw [hsum_eq x, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ (c k - a k) * x ^ k) 6).symm)
  intro x
  rw [hsum_eq x]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hklt : k < 6 := Finset.mem_range.mp hk
  have hzero : c k - a k = 0 := hd_zero ⟨k, hklt⟩
  rw [sub_eq_zero.mp hzero]

/-- Exact fifth-order Taylor polynomial of $\exp_\kappa(x)$ around $x = 0$. -/
theorem taylorWithinEval_kExp_five (κ x : ℝ) :
    taylorWithinEval (Real.kExp κ) 5 Set.univ 0 x = kExpTaylorPoly5 κ x := by
  let a : ℕ → ℝ := fun k ↦ match k with
    | 0 => 1
    | 1 => 1
    | 2 => 1 / 2
    | 3 => (1 - κ ^ 2) / 6
    | 4 => (1 - 4 * κ ^ 2) / 24
    | _ => (1 - κ ^ 2) * (1 - 9 * κ ^ 2) / 120
  have ha : ∀ t : ℝ, ∑ k ∈ Finset.range 6, a k * t ^ k = kExpTaylorPoly5 κ t := fun t ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    dsimp [a]
    rw [kExpTaylorPoly5_def]
    field_simp
    ring
  have hrem : (fun t : ℝ ↦ Real.kExp κ t - ∑ k ∈ Finset.range 6, a k * t ^ k) =o[𝓝 0]
      (fun t : ℝ ↦ t ^ 5) := by
    simpa [ha] using kExp_sub_taylor5_isLittleO κ
  have h := taylorWithinEval_eq_of_isLittleO convex_univ Filter.univ_mem
    (Real.contDiff_kExp κ).contDiffOn hrem x
  rwa [ha] at h

/-- Exact fifth-order Taylor polynomial of $\exp_\kappa(-x)$ around $x = 0$. -/
theorem taylorWithinEval_kExp_neg_five (κ x : ℝ) :
    taylorWithinEval (fun t ↦ Real.kExp κ (-t)) 5 Set.univ 0 x = kExpTaylorPoly5 κ (-x) := by
  let a : ℕ → ℝ := fun k ↦ match k with
    | 0 => 1
    | 1 => -1
    | 2 => 1 / 2
    | 3 => -(1 - κ ^ 2) / 6
    | 4 => (1 - 4 * κ ^ 2) / 24
    | _ => -(1 - κ ^ 2) * (1 - 9 * κ ^ 2) / 120
  have ha : ∀ t : ℝ, ∑ k ∈ Finset.range 6, a k * t ^ k = kExpTaylorPoly5 κ (-t) := fun t ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    dsimp [a]
    rw [kExpTaylorPoly5_def]
    field_simp
    ring
  have hrem : (fun t : ℝ ↦ Real.kExp κ (-t) - ∑ k ∈ Finset.range 6, a k * t ^ k) =o[𝓝 0]
      (fun t : ℝ ↦ t ^ 5) := by
    have hcomp := (kExp_sub_taylor5_isLittleO κ).comp_tendsto
      (show Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) by
        have hc : Continuous (fun t : ℝ ↦ -t) := continuous_neg
        simpa using hc.tendsto (0 : ℝ))
    have hneg5 : (fun t : ℝ ↦ (-t) ^ 5) =O[𝓝 0] (fun t : ℝ ↦ t ^ 5) := by
      exact (isBigO_refl (fun t : ℝ ↦ t ^ 5) (𝓝 0)).neg_left.congr_left fun t ↦ by ring
    have h1 := hcomp.trans_isBigO hneg5
    refine h1.congr_left fun t ↦ ?_
    dsimp only [Function.comp_apply]
    rw [ha t]
  have hc : ContDiff ℝ 5 (fun t : ℝ ↦ Real.kExp κ (-t)) :=
    (Real.contDiff_kExp κ).comp contDiff_neg
  have h := taylorWithinEval_eq_of_isLittleO convex_univ Filter.univ_mem hc.contDiffOn hrem x
  rwa [ha] at h

/-- Exact fifth-order Taylor polynomial of $\ln_\kappa(1 + x)$ around $x = 0$ on $(-1, 1)$. -/
theorem taylorWithinEval_kLog_one_add_five (κ x : ℝ) :
    taylorWithinEval (fun t ↦ Real.kLog κ (1 + t)) 5 (Set.Ioo (-1) 1) 0 x =
      kLogOneAddTaylorPoly5 κ x := by
  let a : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | 1 => 1
    | 2 => -(1 / 2)
    | 3 => (1 + κ ^ 2 / 2) / 3
    | 4 => -((1 + κ ^ 2) / 4)
    | _ => (24 + 35 * κ ^ 2 + κ ^ 4) / 120
  have ha : ∀ t : ℝ, ∑ k ∈ Finset.range 6, a k * t ^ k = kLogOneAddTaylorPoly5 κ t := fun t ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
    dsimp [a]
    rw [kLogOneAddTaylorPoly5_def]
    field_simp
    ring
  have hrem : (fun t : ℝ ↦ Real.kLog κ (1 + t) - ∑ k ∈ Finset.range 6, a k * t ^ k) =o[𝓝 0]
      (fun t : ℝ ↦ t ^ 5) := by
    simpa [ha] using kLog_one_add_sub_taylor5_isLittleO κ
  have hcd_log : ContDiffOn ℝ 5 (fun t : ℝ ↦ Real.log (1 + t)) (Set.Ioo (-1) 1) := by
    intro t ht
    refine ((Real.contDiffAt_log.mpr (by linarith [ht.1] : 1 + t ≠ 0)).comp t
      (contDiff_const.add contDiff_id).contDiffAt).contDiffWithinAt
  have hcd : ContDiffOn ℝ 5 (fun t : ℝ ↦ Real.kLog κ (1 + t)) (Set.Ioo (-1) 1) := by
    have hcomp : (fun t : ℝ ↦ Real.kLog κ (1 + t)) =
        Real.kDualNum κ ∘ (fun t : ℝ ↦ Real.log (1 + t)) := by
      ext t; simp [Real.kLog_def]
    rw [hcomp]
    exact (Real.contDiff_kDualNum κ).comp_contDiffOn hcd_log
  have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds (by norm_num)
  have h := taylorWithinEval_eq_of_isLittleO (convex_Ioo (-1) 1) hmem hcd hrem x
  rwa [ha] at h

/-! ### 3. The Classical and $\kappa$-Deformed Decay ODEs -/

/-- The right-hand side slope vector field $G_\kappa(x, y) = -\frac{y}{\sqrt{1 + \kappa^2 x^2}}$
of the $\kappa$-deformed decay ODE $y' = G_\kappa(x, y)$ (lines 199, 445, 582). -/
noncomputable def kappaDecaySlope (κ x y : ℝ) : ℝ :=
  -(y / √(1 + κ ^ 2 * x ^ 2))

/-- Function-level unfolding of `kappaDecaySlope`. -/
lemma kappaDecaySlope_def (κ : ℝ) :
    kappaDecaySlope κ = fun x y ↦ -(y / √(1 + κ ^ 2 * x ^ 2)) := by
  rfl

/-- Pointwise evaluation of `kappaDecaySlope`. -/
@[simp]
theorem kappaDecaySlope_apply (κ x y : ℝ) :
    kappaDecaySlope κ x y = -(y / √(1 + κ ^ 2 * x ^ 2)) := by
  rw [kappaDecaySlope_def]

/-- A function $f : \mathbb{R} \to \mathbb{R}$ solves the standard first-order decay ODE
$f'(x) + f(x) = 0$. -/
def SolvesDecayODE (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasDerivAt f (-f x) x

/-- Pointwise characterization of `SolvesDecayODE`. -/
lemma solvesDecayODE_iff (f : ℝ → ℝ) :
    SolvesDecayODE f ↔ ∀ x : ℝ, HasDerivAt f (-f x) x := by
  rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ solves the $\kappa$-deformed decay ODE
$\sqrt{1 + \kappa^2 x^2} f'(x) + f(x) = 0$ on $\mathbb{R}$. -/
def SolvesKappaDecayODE (κ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasDerivAt f (-(f x) / √(1 + κ ^ 2 * x ^ 2)) x

/-- Pointwise characterization of `SolvesKappaDecayODE`. -/
lemma solvesKappaDecayODE_iff (κ : ℝ) (f : ℝ → ℝ) :
    SolvesKappaDecayODE κ f ↔ ∀ x : ℝ, HasDerivAt f (-(f x) / √(1 + κ ^ 2 * x ^ 2)) x := by
  rfl

/-- Variable-rate classical decay ODE $f'(x) + r(x) f(x) = 0$ (`eqn:ode`, line 189). -/
def SolvesRateDecayODE (r f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasDerivAt f (-r x * f x) x

/-- Variable-rate $\kappa$-deformed decay ODE $\sqrt{1 + \kappa^2 x^2}\,f'(x) + r(x) f(x) = 0$
(`eqn:kappa_ode`, line 199). -/
def SolvesRateKappaDecayODE (κ : ℝ) (r f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasDerivAt f (-(r x * f x) / √(1 + κ ^ 2 * x ^ 2)) x

/-- At unit rate $r \equiv 1$, `SolvesRateDecayODE` coincides with `SolvesDecayODE`. -/
theorem solvesRateDecayODE_const_one_iff (f : ℝ → ℝ) :
    SolvesRateDecayODE (fun _ ↦ 1) f ↔ SolvesDecayODE f := by
  simp [SolvesRateDecayODE, SolvesDecayODE]

/-- At unit rate $r \equiv 1$, `SolvesRateKappaDecayODE` coincides with `SolvesKappaDecayODE`. -/
theorem solvesRateKappaDecayODE_const_one_iff (κ : ℝ) (f : ℝ → ℝ) :
    SolvesRateKappaDecayODE κ (fun _ ↦ 1) f ↔ SolvesKappaDecayODE κ f := by
  simp [SolvesRateKappaDecayODE, SolvesKappaDecayODE]

/-- Global IVP equivalence for the variable-rate decay ODE $f'(x) + r(x) f(x) = 0$, $f(0) = 1$
with continuous $r$: $f(x) = \exp\!\big(-\int_0^x r(t)\,dt\big)$ (`eqn:ode`, line 189). -/
theorem solvesRateDecayODE_iff_eq_exp_neg_integral {r : ℝ → ℝ} (hr : Continuous r) (f : ℝ → ℝ) :
    (SolvesRateDecayODE r f ∧ f 0 = 1) ↔
      ∀ x : ℝ, f x = Real.exp (-∫ t in (0 : ℝ)..x, r t) := by
  constructor
  · rintro ⟨hf, hf0⟩ x
    have hderiv : ∀ t : ℝ, HasDerivAt (fun u ↦ f u * Real.exp (∫ s in (0 : ℝ)..u, r s)) 0 t :=
      fun t ↦ (((hf t).mul ((hr.integral_hasStrictDerivAt 0 t).hasDerivAt.exp)).congr_deriv
        (by ring))
    have hfx := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) x 0
    rw [hf0, intervalIntegral.integral_same, Real.exp_zero, mul_one] at hfx
    rw [eq_div_of_mul_eq (Real.exp_pos _).ne' hfx, one_div, Real.exp_neg]
  · intro h
    have hf : f = fun x ↦ Real.exp (-∫ t in (0 : ℝ)..x, r t) := funext h
    subst hf
    refine ⟨fun x ↦ ?_, by simp⟩
    have hneg : HasDerivAt (fun u ↦ -∫ t in (0 : ℝ)..u, r t) (-r x) x :=
      (hasDerivAt_neg _).comp x (hr.integral_hasStrictDerivAt 0 x).hasDerivAt |>.congr_deriv
        (by ring)
    exact hneg.exp.congr_deriv (by ring)

/-- Global IVP equivalence for the variable-rate $\kappa$-decay ODE
$\sqrt{1 + \kappa^2 x^2}\,f'(x) + r(x) f(x) = 0$, $f(0) = 1$ with continuous $r$:
$f(x) = \exp\!\big(-\int_0^x \frac{r(t)}{\sqrt{1 + \kappa^2 t^2}}\,dt\big)$
(`eqn:kappa_ode`, line 199). -/
theorem solvesRateKappaDecayODE_iff_eq_exp_neg_integral {κ : ℝ} {r : ℝ → ℝ} (hr : Continuous r)
    (f : ℝ → ℝ) :
    (SolvesRateKappaDecayODE κ r f ∧ f 0 = 1) ↔
      ∀ x : ℝ, f x = Real.exp (-∫ t in (0 : ℝ)..x, r t / √(1 + κ ^ 2 * t ^ 2)) := by
  let P : ℝ → ℝ := fun t ↦ r t / √(1 + κ ^ 2 * t ^ 2)
  have hP : Continuous P := hr.div (Continuous.sqrt (by fun_prop))
    fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have heq : SolvesRateKappaDecayODE κ r f ↔ SolvesRateDecayODE P f :=
    forall_congr' fun x ↦ by
      have hd : -(r x * f x) / √(1 + κ ^ 2 * x ^ 2) = -P x * f x := by
        dsimp [P]
        ring
      rw [hd]
  rw [heq]
  exact solvesRateDecayODE_iff_eq_exp_neg_integral hP f

/-- Equivalent multiplied form $\sqrt{1 + \kappa^2 x^2}\,f'(x) + f(x) = 0$ of the $\kappa$-decay
ODE. -/
theorem solvesKappaDecayODE_iff_mul_sqrt (κ : ℝ) (f : ℝ → ℝ) :
    SolvesKappaDecayODE κ f ↔
      ∀ x : ℝ, ∃ d : ℝ, HasDerivAt f d x ∧ √(1 + κ ^ 2 * x ^ 2) * d + f x = 0 := by
  constructor
  · intro h x
    refine ⟨-(f x) / √(1 + κ ^ 2 * x ^ 2), h x, ?_⟩
    have hpos : 0 < √(1 + κ ^ 2 * x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hpos.ne']
    ring
  · intro h x
    obtain ⟨d, hd, heq⟩ := h x
    have hpos : 0 < √(1 + κ ^ 2 * x ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hd_eq : d = -(f x) / √(1 + κ ^ 2 * x ^ 2) := by
      field_simp [hpos.ne']
      linarith
    rwa [← hd_eq]

/-- Well-posedness of the classical decay IVP $f'(x) + f(x) = 0$, $f(0) = 1$:
$f(x) = \exp(-x)$. -/
theorem solvesDecayODE_iff_eq_exp_neg (f : ℝ → ℝ) :
    (SolvesDecayODE f ∧ f 0 = 1) ↔ ∀ x : ℝ, f x = Real.exp (-x) := by
  constructor
  · rintro ⟨hf, hf0⟩ x
    have hderiv : ∀ t : ℝ, HasDerivAt (fun u ↦ f u * Real.exp u) 0 t := fun t ↦ by
      have h := (hf t).mul (Real.hasDerivAt_exp t)
      refine h.congr_deriv ?_
      ring
    have hconst : ∀ t : ℝ, f t * Real.exp t = f 0 * Real.exp 0 :=
      fun t ↦ is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
        (fun u ↦ (hderiv u).deriv) t 0
    have hfx := hconst x
    rw [hf0, Real.exp_zero, mul_one] at hfx
    rw [eq_div_of_mul_eq (Real.exp_pos x).ne' hfx, one_div, Real.exp_neg]
  · intro h
    have hf : f = fun x ↦ Real.exp (-x) := funext h
    subst hf
    refine ⟨fun x ↦ ?_, by simp⟩
    exact ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)

/-- Well-posedness of the $\kappa$-deformed decay IVP $\sqrt{1 + \kappa^2 x^2} f'(x) + f(x) = 0$,
$f(0) = 1$: $f(x) = \exp_\kappa(-x)$. -/
theorem solvesKappaDecayODE_iff_eq_kExp_neg (κ : ℝ) (f : ℝ → ℝ) :
    (SolvesKappaDecayODE κ f ∧ f 0 = 1) ↔ ∀ x : ℝ, f x = Real.kExp κ (-x) := by
  constructor
  · rintro ⟨hf, hf0⟩ x
    have hderiv : ∀ t : ℝ, HasDerivAt (fun u ↦ f u * Real.kExp κ u) 0 t := fun t ↦ by
      have h := (hf t).mul (Real.hasDerivAt_kExp κ t)
      refine h.congr_deriv ?_
      have hpos : 0 < √(1 + κ ^ 2 * t ^ 2) := Real.sqrt_pos.mpr (by positivity)
      field_simp [hpos.ne']
      ring
    have hconst : ∀ t : ℝ, f t * Real.kExp κ t = f 0 * Real.kExp κ 0 :=
      fun t ↦ is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
        (fun u ↦ (hderiv u).deriv) t 0
    have hfx := hconst x
    rw [hf0, Real.kExp_zero, mul_one] at hfx
    rw [eq_div_of_mul_eq (Real.kExp_ne_zero κ x) hfx, one_div, Real.kExp_neg]
  · intro h
    have hf : f = fun x ↦ Real.kExp κ (-x) := funext h
    subst hf
    exact ⟨fun x ↦ Real.hasDerivAt_kExp_neg κ x, by simp⟩

end Papers.arxiv_2409_16372
