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

public import PaperLib.Analysis.ODE.IntegratingFactor
public import Papers.arxiv_2409_16372.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Elementary Solution Methods for the $\kappa$-Deformed Decay ODE (`arXiv:2409.16372v1`, §3)

Formalizes the five elementary methods solving the $\kappa$-deformed decay initial-value problem
$\sqrt{1 + \kappa^2 x^2}\,f'(x) + f(x) = 0$, $f(0) = 1$, from Section 3 (§§3.1–3.5) of Bolle,
Jarra, and Secrest (`arXiv:2409.16372v1`): direct substitution, separation of variables in the
physical coordinate $x$, separation of variables in the $\kappa$-number coordinate
$x_{\{\kappa\}}$, the integrating-factor method, and the WKBJ exponential ansatz.

## Main declarations

* `Papers.«arxiv-2409.16372».hasDerivAt_kExp_neg_rpow`,
  `Papers.«arxiv-2409.16372».directSubstitution_kExp_neg`,
  `Papers.«arxiv-2409.16372».directSubstitution_kExp_neg_mul_sqrt`: direct substitution (§3.1).
* `Papers.«arxiv-2409.16372».separation_of_variables_general`,
  `Papers.«arxiv-2409.16372».pos_of_solvesKappaDecayODE`,
  `Papers.«arxiv-2409.16372».separationI_integral_eq`,
  `Papers.«arxiv-2409.16372».separationI_log_eq`,
  `Papers.«arxiv-2409.16372».separationI_exp_integral_eq`,
  `Papers.«arxiv-2409.16372».separationI_solution_eq`,
  `Papers.«arxiv-2409.16372».solvesKappaDecayODE_iff_separated_integral`,
  `Papers.«arxiv-2409.16372».separationI_arsinh_formula`: separation of variables I and full `↔`
  separated-integral characterization (§3.2).
* `Papers.«arxiv-2409.16372».kDualNum_reparam_solvesDecayODE_iff`,
  `Papers.«arxiv-2409.16372».pos_of_solvesDecayODE`,
  `Papers.«arxiv-2409.16372».decayODE_separation_integral`,
  `Papers.«arxiv-2409.16372».separationII_integral_eq`,
  `Papers.«arxiv-2409.16372».separationII_log_eq`,
  `Papers.«arxiv-2409.16372».separationII_exp_eq`,
  `Papers.«arxiv-2409.16372».separationII_solution_eq`: separation of variables II in
  $\kappa$-number coordinates (§3.3).
* `Papers.«arxiv-2409.16372».hasDerivAt_exp_integral`,
  `Papers.«arxiv-2409.16372».integratingFactor_linear_ode_product_rule`,
  `Papers.«arxiv-2409.16372».solvesInhomLinearODE_iff_variationOfConstants`,
  `Papers.«arxiv-2409.16372».solvesHomLinearODE_iff_eq_exp_neg_integral`,
  `Papers.«arxiv-2409.16372».integratingFactor_hom_solution`,
  `Papers.«arxiv-2409.16372».forwardIntegratingFactor_kappaDecay_eval`,
  `Papers.«arxiv-2409.16372».integratingFactor_kappaDecay_eq_forwardIntegratingFactor`,
  `Papers.«arxiv-2409.16372».integratingFactor_kappaDecay_solution`: integrating-factor method,
  inhomogeneous Green's variation-of-constants equivalence, and identification with
  `ODE.forwardIntegratingFactor` (§3.4).
* `Papers.«arxiv-2409.16372».wkbj_ansatz_solvesKappaDecayODE_iff`,
  `Papers.«arxiv-2409.16372».wkbj_phase_eq`,
  `Papers.«arxiv-2409.16372».wkbj_phase_ode_iff_eq_sub_kNum`,
  `Papers.«arxiv-2409.16372».wkbj_kappaDecay_solution`,
  `Papers.«arxiv-2409.16372».wkbj_kappaDecay_normalized_phase`: WKBJ exponential ansatz (§3.5).

## Source correspondence

* `IOPLaTeXGuidelines.tex` (`arXiv:2409.16372v1`):
  - Lines 218–226 (§3.1 Direct Substitution): `hasDerivAt_kExp_neg_rpow`,
    `directSubstitution_kExp_neg`, `directSubstitution_kExp_neg_mul_sqrt`.
  - Lines 229–251 (§3.2 Separation of Variables I): `separation_of_variables_general`,
    `pos_of_solvesKappaDecayODE`, `separationI_integral_eq`, `separationI_log_eq`,
    `separationI_exp_integral_eq`, `separationI_solution_eq`,
    `solvesKappaDecayODE_iff_separated_integral`, `separationI_arsinh_formula`.
  - Lines 253–275 (§3.3 Separation of Variables II): `kDualNum_reparam_solvesDecayODE_iff`,
    `pos_of_solvesDecayODE`, `decayODE_separation_integral`, `separationII_integral_eq`,
    `separationII_log_eq`, `separationII_exp_eq`, `separationII_solution_eq`.
  - Lines 278–315 (§3.4 Integrating Factor): `hasDerivAt_exp_integral`,
    `integratingFactor_linear_ode_product_rule`, `solvesInhomLinearODE_iff_variationOfConstants`,
    `solvesHomLinearODE_iff_eq_exp_neg_integral`, `integratingFactor_hom_solution`,
    `forwardIntegratingFactor_kappaDecay_eval`,
    `integratingFactor_kappaDecay_eq_forwardIntegratingFactor`,
    `integratingFactor_kappaDecay_solution`.
  - Lines 317–343 (§3.5 WKBJ): `wkbj_ansatz_solvesKappaDecayODE_iff`, `wkbj_phase_eq`,
    `wkbj_phase_ode_iff_eq_sub_kNum`, `wkbj_kappaDecay_solution`,
    `wkbj_kappaDecay_normalized_phase`.

## Source discrepancies

See `Papers/arxiv-2409.16372/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2409.16372/Counterexamples.lean` for discrepancies in
`IOPLaTeXGuidelines.tex` (`arXiv:2409.16372v1`) within §§3.4–3.5
(lines 295–305 and line 333).
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2409_16372

private lemma intervalIntegral_inv_one_eq_log {y : ℝ} (hy : 0 < y) :
    (∫ u in (1 : ℝ)..y, u⁻¹) = Real.log y := by
  have hpos : ∀ u ∈ uIcc (1 : ℝ) y, 0 < u := fun u hu ↦
    lt_of_lt_of_le (lt_min zero_lt_one hy) hu.1
  have hderiv : ∀ u ∈ uIcc (1 : ℝ) y, HasDerivAt Real.log u⁻¹ u := fun u hu ↦
    Real.hasDerivAt_log (hpos u hu).ne'
  have hint : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 1 y :=
    (continuousOn_inv₀.mono fun u hu ↦ (hpos u hu).ne').intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa only [Real.log_one, sub_zero] using hftc

private lemma continuous_inv_sqrt_one_add_sq (κ : ℝ) :
    Continuous (fun t : ℝ ↦ (√(1 + κ ^ 2 * t ^ 2))⁻¹) :=
  (Continuous.sqrt (by fun_prop)).inv₀ fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

/-! ### 1. Direct Substitution (§3.1) -/

section DirectSubstitution

/-- Derivative of the power form $(\sqrt{1 + \kappa^2 x^2} - \kappa x)^{1/\kappa}$ of
$\exp_\kappa(-x)$ for $\kappa \ne 0$:
$\frac{\mathrm{d}}{\mathrm{d}x}(\sqrt{1 + \kappa^2 x^2} - \kappa x)^{1/\kappa} =
-\frac{\exp_\kappa(-x)}{\sqrt{1 + \kappa^2 x^2}}$. -/
theorem hasDerivAt_kExp_neg_rpow {κ : ℝ} (hκ : κ ≠ 0) (x : ℝ) :
    HasDerivAt (fun t ↦ (√(1 + κ ^ 2 * t ^ 2) - κ * t) ^ (1 / κ))
      (-(Real.kExp κ (-x)) / √(1 + κ ^ 2 * x ^ 2)) x := by
  let u : ℝ → ℝ := fun t ↦ √(1 + κ ^ 2 * t ^ 2) - κ * t
  have hsq_lt : (κ * x) ^ 2 < 1 + κ ^ 2 * x ^ 2 := by
    linarith [show (κ * x) ^ 2 = κ ^ 2 * x ^ 2 by ring]
  have habs : |κ * x| < √(1 + κ ^ 2 * x ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hu_pos : 0 < u x := sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) habs)
  have hsqrt_pos : 0 < √(1 + κ ^ 2 * x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrad : HasDerivAt (fun t : ℝ ↦ 1 + κ ^ 2 * t ^ 2) (2 * κ ^ 2 * x) x := by
    have h := ((hasDerivAt_pow 2 x).const_mul (κ ^ 2)).const_add (1 : ℝ)
    refine h.congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun t : ℝ ↦ √(1 + κ ^ 2 * t ^ 2))
      (2 * κ ^ 2 * x / (2 * √(1 + κ ^ 2 * x ^ 2))) x :=
    hrad.sqrt (by positivity)
  have hu : HasDerivAt u (2 * κ ^ 2 * x / (2 * √(1 + κ ^ 2 * x ^ 2)) - κ) x :=
    hsqrt.sub (((hasDerivAt_id x).const_mul κ).congr_deriv (by simp))
  refine (hu.rpow_const (Or.inl hu_pos.ne')).congr_deriv ?_
  have hkexp : u x ^ (1 / κ) = Real.kExp κ (-x) := by
    rw [Real.kExp_eq_rpow hκ (-x), neg_sq, mul_neg, ← sub_eq_add_neg]
  rw [Real.rpow_sub_one hu_pos.ne', hkexp]
  field_simp [hκ, hu_pos.ne', hsqrt_pos.ne']
  ring

/-- Direct substitution verification for $\exp_\kappa(-x)$: $f(x) = \exp_\kappa(-x)$ solves the
$\kappa$-deformed decay ODE and satisfies $f(0) = 1$. -/
theorem directSubstitution_kExp_neg (κ : ℝ) :
    SolvesKappaDecayODE κ (fun x ↦ Real.kExp κ (-x)) ∧ Real.kExp κ (-0) = 1 :=
  ⟨(solvesKappaDecayODE_iff κ _).mpr fun x ↦ Real.hasDerivAt_kExp_neg κ x, by simp⟩

/-- Rearranged form $\sqrt{1 + \kappa^2 x^2}\,f'(x) + f(x) = 0$ obtained by direct substitution
of $f(x) = \exp_\kappa(-x)$. -/
theorem directSubstitution_kExp_neg_mul_sqrt (κ x : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun t ↦ Real.kExp κ (-t)) d x ∧
      √(1 + κ ^ 2 * x ^ 2) * d + Real.kExp κ (-x) = 0 :=
  (solvesKappaDecayODE_iff_mul_sqrt κ _).mp (directSubstitution_kExp_neg κ).1 x

end DirectSubstitution

/-! ### 2. Separation of Variables I (§3.2) -/

section SeparationI

/-- General separation-of-variables identity on an interval `uIcc a x`: if
$m(t) + n(f(t)) f'(t) = 0$ on `uIcc a x` with $f$ differentiable, $f'$ continuous on `uIcc a x`,
and $n$ continuous on $f(\mathrm{uIcc}(a, x))$, then
$\int_{f(a)}^{f(x)} n(u)\,\mathrm{d}u = -\int_a^x m(t)\,\mathrm{d}t$. -/
theorem separation_of_variables_general {a x : ℝ} {f f' n m : ℝ → ℝ}
    (hf : ∀ t ∈ uIcc a x, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (uIcc a x))
    (hn : ContinuousOn n (f '' uIcc a x))
    (hsep : ∀ t ∈ uIcc a x, m t + n (f t) * f' t = 0) :
    (∫ u in f a..f x, n u) = -∫ t in a..x, m t := by
  have hsub := intervalIntegral.integral_comp_mul_deriv' hf hf' hn
  rw [← hsub, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  dsimp only [Function.comp_apply]
  linarith [hsep t ht]

/-- Strict positivity of any solution of the $\kappa$-decay ODE with positive initial value
$f(0) > 0$, proved directly from the integrating-multiplier derivative
$\frac{\mathrm{d}}{\mathrm{d}x}\big(f(x)\exp(x_{\{\kappa\}})\big) = 0$. -/
theorem pos_of_solvesKappaDecayODE {κ : ℝ} {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) (hf0 : 0 < f 0) (x : ℝ) : 0 < f x := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u ↦ f u * Real.exp (Real.kNum κ u)) 0 t := fun t ↦ by
    have hft := (solvesKappaDecayODE_iff κ f).mp hf t
    have het := (Real.hasDerivAt_kNum κ t).exp
    refine (hft.mul het).congr_deriv ?_
    ring
  have hconst : f x * Real.exp (Real.kNum κ x) = f 0 * Real.exp (Real.kNum κ 0) :=
    is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) x 0
  rw [Real.kNum_zero, Real.exp_zero, mul_one] at hconst
  have hmul_pos : 0 < f x * Real.exp (Real.kNum κ x) := hconst ▸ hf0
  exact pos_of_mul_pos_left hmul_pos (Real.exp_pos _).le

/-- Separated integral identity in physical coordinates (§3.2, line 244): any solution $f$ of the
$\kappa$-decay ODE with $f(0) = 1$ satisfies
$\int_1^{f(x)} u^{-1}\,\mathrm{d}u = -\int_0^x (1 + \kappa^2 t^2)^{-1/2}\,\mathrm{d}t$. -/
theorem separationI_integral_eq {κ : ℝ} {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) (hf0 : f 0 = 1) (x : ℝ) :
    (∫ u in (1 : ℝ)..f x, u⁻¹) = -∫ t in (0 : ℝ)..x, (√(1 + κ ^ 2 * t ^ 2))⁻¹ := by
  have hpos : ∀ t : ℝ, 0 < f t := fun t ↦ pos_of_solvesKappaDecayODE hf (by linarith) t
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt f (-(f t) / √(1 + κ ^ 2 * t ^ 2)) t :=
    fun t _ ↦ (solvesKappaDecayODE_iff κ f).mp hf t
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((solvesKappaDecayODE_iff κ f).mp hf t).differentiableAt.continuousAt
  have hf'_cont : ContinuousOn (fun t ↦ -(f t) / √(1 + κ ^ 2 * t ^ 2)) (uIcc 0 x) :=
    (hf_cont.neg.div (Continuous.sqrt (by fun_prop))
      fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne').continuousOn
  have hn_cont : ContinuousOn (fun u : ℝ ↦ u⁻¹) (f '' uIcc 0 x) := by
    refine continuousOn_inv₀.mono ?_
    rintro _ ⟨t, _, rfl⟩
    exact (hpos t).ne'
  have hsep : ∀ t ∈ uIcc (0 : ℝ) x,
      (√(1 + κ ^ 2 * t ^ 2))⁻¹ + (f t)⁻¹ * (-(f t) / √(1 + κ ^ 2 * t ^ 2)) = 0 := by
    intro t _
    have hsqrt : √(1 + κ ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [(hpos t).ne', hsqrt]
    ring
  have hgen := separation_of_variables_general hderiv hf'_cont hn_cont hsep
  rwa [hf0] at hgen

/-- Logarithmic identity $\ln f(x) = -x_{\{\kappa\}}$ from Separation of Variables I (§3.2). -/
theorem separationI_log_eq {κ : ℝ} {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) (hf0 : f 0 = 1) (x : ℝ) :
    Real.log (f x) = -Real.kNum κ x := by
  have hfx_pos : 0 < f x := pos_of_solvesKappaDecayODE hf (by linarith) x
  rw [← intervalIntegral_inv_one_eq_log hfx_pos, separationI_integral_eq hf hf0 x,
    Real.intervalIntegral_div_sqrt_eq_kNum_sub κ 0 x, Real.kNum_zero, sub_zero]

/-- Exponential-integral formula $f(x) = \exp\!\big(-\int_0^x (1+\kappa^2 t^2)^{-1/2}\,dt\big)$
from Separation of Variables I (§3.2, line 248). -/
theorem separationI_exp_integral_eq {κ : ℝ} {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) (hf0 : f 0 = 1) (x : ℝ) :
    f x = Real.exp (-∫ t in (0 : ℝ)..x, (√(1 + κ ^ 2 * t ^ 2))⁻¹) := by
  have hfx_pos : 0 < f x := pos_of_solvesKappaDecayODE hf (by linarith) x
  rw [Real.intervalIntegral_div_sqrt_eq_kNum_sub κ 0 x, Real.kNum_zero, sub_zero,
    ← separationI_log_eq hf hf0 x, Real.exp_log hfx_pos]

/-- Closed-form solution $f(x) = \exp_\kappa(-x)$ derived via Separation of Variables I (§3.2,
line 250). -/
theorem separationI_solution_eq {κ : ℝ} {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) (hf0 : f 0 = 1) (x : ℝ) :
    f x = Real.kExp κ (-x) := by
  rw [separationI_exp_integral_eq hf hf0 x, Real.intervalIntegral_div_sqrt_eq_kNum_sub κ 0 x,
    Real.kNum_zero, sub_zero, ← Real.kNum_neg κ x, Real.kExp_def]

/-- Exact equivalence between the $\kappa$-decay IVP and the separated integral equation
$\int_1^{f(x)} u^{-1}\,du = -\int_0^x (1 + \kappa^2 t^2)^{-1/2}\,dt$ with $f > 0$ (§3.2,
line 244). -/
theorem solvesKappaDecayODE_iff_separated_integral (κ : ℝ) (f : ℝ → ℝ) :
    (SolvesKappaDecayODE κ f ∧ f 0 = 1) ↔
      ∀ x : ℝ,
        0 < f x ∧ (∫ u in (1 : ℝ)..f x, u⁻¹) = -∫ t in (0 : ℝ)..x, (√(1 + κ ^ 2 * t ^ 2))⁻¹ := by
  constructor
  · rintro ⟨hf, hf0⟩ x
    exact ⟨pos_of_solvesKappaDecayODE hf (by linarith) x, separationI_integral_eq hf hf0 x⟩
  · intro h
    refine (solvesKappaDecayODE_iff_eq_kExp_neg κ f).mpr fun x ↦ ?_
    obtain ⟨hpos, hint⟩ := h x
    rw [intervalIntegral_inv_one_eq_log hpos, Real.intervalIntegral_div_sqrt_eq_kNum_sub κ 0 x,
      Real.kNum_zero, sub_zero] at hint
    have hexp := congrArg Real.exp hint
    rw [Real.exp_log hpos, ← Real.kNum_neg κ x] at hexp
    rwa [Real.kExp_def]

/-- Explicit $\mathrm{arsinh}$ representation
$f(x) = \exp\!\big(-\frac{\mathrm{arsinh}(\kappa x)}{\kappa}\big)$ from Separation of
Variables I when $\kappa \ne 0$ (line 249). -/
theorem separationI_arsinh_formula {κ : ℝ} (hκ : κ ≠ 0) {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) (hf0 : f 0 = 1) (x : ℝ) :
    f x = Real.exp (-(Real.arsinh (κ * x) / κ)) := by
  have h := separationI_log_eq hf hf0 x
  have hpos := pos_of_solvesKappaDecayODE hf (by linarith) x
  have hexp := congrArg Real.exp h
  rw [Real.exp_log hpos, Real.kNum_def] at hexp
  simpa only [hκ, ↓reduceIte] using hexp

end SeparationI

/-! ### 3. Separation of Variables II (§3.3) -/

section SeparationII

/-- Reparametrization equivalence between the $\kappa$-decay ODE for $f$ and the standard decay
ODE for $u \mapsto f(u^{\{\kappa\}})$ in the $\kappa$-number coordinate $u = x_{\{\kappa\}}$. -/
theorem kDualNum_reparam_solvesDecayODE_iff (κ : ℝ) (f : ℝ → ℝ) :
    SolvesDecayODE (fun u ↦ f (Real.kDualNum κ u)) ↔ SolvesKappaDecayODE κ f := by
  constructor
  · intro hg
    refine (solvesKappaDecayODE_iff κ f).mpr fun x ↦ ?_
    have hgu := (solvesDecayODE_iff _).mp hg (Real.kNum κ x)
    have hknum := Real.hasDerivAt_kNum κ x
    have hcomp := hgu.comp x hknum
    have heq : (fun u ↦ f (Real.kDualNum κ u)) ∘ Real.kNum κ = f := by
      ext t
      simp only [Function.comp_apply, Real.kDualNum_kNum]
    rw [heq] at hcomp
    refine hcomp.congr_deriv ?_
    rw [Real.kDualNum_kNum]
    ring
  · intro hf
    refine (solvesDecayODE_iff _).mpr fun u ↦ ?_
    have hfx := (solvesKappaDecayODE_iff κ f).mp hf (Real.kDualNum κ u)
    have hkdual := Real.hasDerivAt_kDualNum κ u
    have hcomp := hfx.comp u hkdual
    refine hcomp.congr_deriv ?_
    rw [Real.sqrt_one_add_sq_kDualNum, div_mul_cancel₀ _ (Real.cosh_pos _).ne']

/-- Strict positivity of any solution of the standard decay ODE with $g(0) > 0$. -/
theorem pos_of_solvesDecayODE {g : ℝ → ℝ} (hg : SolvesDecayODE g) (hg0 : 0 < g 0) (u : ℝ) :
    0 < g u := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun v ↦ g v * Real.exp v) 0 t := fun t ↦ by
    have h := ((solvesDecayODE_iff g).mp hg t).mul (Real.hasDerivAt_exp t)
    refine h.congr_deriv ?_
    ring
  have hconst : g u * Real.exp u = g 0 * Real.exp 0 :=
    is_const_of_deriv_eq_zero (fun v ↦ (hderiv v).differentiableAt)
      (fun v ↦ (hderiv v).deriv) u 0
  rw [Real.exp_zero, mul_one] at hconst
  exact pos_of_mul_pos_left (hconst ▸ hg0) (Real.exp_pos u).le

/-- Separation of variables for the standard decay ODE $g'(u) + g(u) = 0$ with $g(0) = 1$:
$\int_1^{g(u)} v^{-1}\,\mathrm{d}v = -\int_0^u 1\,\mathrm{d}v$, $\ln g(u) = -u$, and
$g(u) = \exp(-u)$. -/
theorem decayODE_separation_integral {g : ℝ → ℝ} (hg : SolvesDecayODE g) (hg0 : g 0 = 1)
    (u : ℝ) :
    (∫ v in (1 : ℝ)..g u, v⁻¹) = -∫ _ in (0 : ℝ)..u, (1 : ℝ) ∧
      Real.log (g u) = -u ∧
      g u = Real.exp (-u) := by
  have hpos : ∀ t : ℝ, 0 < g t := fun t ↦ pos_of_solvesDecayODE hg (by linarith) t
  have hgu_pos : 0 < g u := hpos u
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) u, HasDerivAt g (-g t) t :=
    fun t _ ↦ (solvesDecayODE_iff g).mp hg t
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun t ↦
      ((solvesDecayODE_iff g).mp hg t).differentiableAt.continuousAt
  have hn_cont : ContinuousOn (fun v : ℝ ↦ v⁻¹) (g '' uIcc 0 u) := by
    refine continuousOn_inv₀.mono ?_
    rintro _ ⟨t, _, rfl⟩
    exact (hpos t).ne'
  have hsep : ∀ t ∈ uIcc (0 : ℝ) u, (1 : ℝ) + (g t)⁻¹ * (-g t) = 0 := fun t _ ↦ by
    field_simp [(hpos t).ne']
    ring
  have hint_eq : (∫ v in (1 : ℝ)..g u, v⁻¹) = -∫ _ in (0 : ℝ)..u, (1 : ℝ) := by
    have hgen := separation_of_variables_general hderiv hg_cont.neg.continuousOn hn_cont hsep
    rwa [hg0] at hgen
  have hlog : Real.log (g u) = -u := by
    rw [← intervalIntegral_inv_one_eq_log hgu_pos, hint_eq, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
  have hexp : g u = Real.exp (-u) := by
    rw [← hlog, Real.exp_log hgu_pos]
  exact ⟨hint_eq, hlog, hexp⟩

/-- Separated integral equation in $\kappa$-number coordinates (§3.3, line 262):
$\int_1^{f((x_{\{\kappa\}})^{\{\kappa\}})} v^{-1}\,dv = -\int_0^{x_{\{\kappa\}}} 1\,du$. -/
theorem separationII_integral_eq {κ : ℝ} {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) (hf0 : f 0 = 1) (x : ℝ) :
    (∫ v in (1 : ℝ)..f (Real.kDualNum κ (Real.kNum κ x)), v⁻¹) =
      -∫ _ in (0 : ℝ)..Real.kNum κ x, (1 : ℝ) := by
  have hg_ode : SolvesDecayODE (fun u ↦ f (Real.kDualNum κ u)) :=
    (kDualNum_reparam_solvesDecayODE_iff κ f).mpr hf
  have hg0 : f (Real.kDualNum κ 0) = 1 := by simp only [Real.kDualNum_zero, hf0]
  exact (decayODE_separation_integral hg_ode hg0 (Real.kNum κ x)).1

/-- Logarithmic evaluation $\ln f((x_{\{\kappa\}})^{\{\kappa\}}) = -x_{\{\kappa\}}$ in
$\kappa$-number coordinates (§3.3, line 266). -/
theorem separationII_log_eq {κ : ℝ} {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) (hf0 : f 0 = 1) (x : ℝ) :
    Real.log (f (Real.kDualNum κ (Real.kNum κ x))) = -Real.kNum κ x := by
  have hg_ode : SolvesDecayODE (fun u ↦ f (Real.kDualNum κ u)) :=
    (kDualNum_reparam_solvesDecayODE_iff κ f).mpr hf
  have hg0 : f (Real.kDualNum κ 0) = 1 := by simp only [Real.kDualNum_zero, hf0]
  exact (decayODE_separation_integral hg_ode hg0 (Real.kNum κ x)).2.1

/-- Exponential evaluation $f((x_{\{\kappa\}})^{\{\kappa\}}) = \exp(-x_{\{\kappa\}})$ in
$\kappa$-number coordinates (§3.3, line 270). -/
theorem separationII_exp_eq {κ : ℝ} {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) (hf0 : f 0 = 1) (x : ℝ) :
    f (Real.kDualNum κ (Real.kNum κ x)) = Real.exp (-Real.kNum κ x) := by
  have hg_ode : SolvesDecayODE (fun u ↦ f (Real.kDualNum κ u)) :=
    (kDualNum_reparam_solvesDecayODE_iff κ f).mpr hf
  have hg0 : f (Real.kDualNum κ 0) = 1 := by simp only [Real.kDualNum_zero, hf0]
  exact (decayODE_separation_integral hg_ode hg0 (Real.kNum κ x)).2.2

/-- Recovery of $f(x) = \exp_\kappa(-x)$ from Separation of Variables II (§3.3, line 274). -/
theorem separationII_solution_eq {κ : ℝ} {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) (hf0 : f 0 = 1) (x : ℝ) :
    f x = Real.kExp κ (-x) := by
  have hexp := separationII_exp_eq hf hf0 x
  rw [Real.kDualNum_kNum] at hexp
  rw [hexp, ← Real.kNum_neg κ x, Real.kExp_def]

end SeparationII

/-! ### 4. Integrating Factor (§3.4) -/

section IntegratingFactor

/-- Derivative of the integrating factor $I(x) = \exp(\int_a^x P(t)\,\mathrm{d}t)$:
$I'(x) = I(x) P(x)$ for continuous $P$. -/
theorem hasDerivAt_exp_integral {a x : ℝ} {P : ℝ → ℝ} (hP : Continuous P) :
    HasDerivAt (fun t ↦ Real.exp (∫ s in a..t, P s))
      (Real.exp (∫ s in a..x, P s) * P x) x :=
  (hP.integral_hasStrictDerivAt a x).hasDerivAt.exp

/-- Integrating-factor product rule for $f'(x) + P(x) f(x) = Q(x)$: multiplying by
$I(x) = \exp(\int_a^x P(t)\,\mathrm{d}t)$ yields $\frac{\mathrm{d}}{\mathrm{d}x}(I(x) f(x)) =
I(x) Q(x)$. -/
theorem integratingFactor_linear_ode_product_rule {a x : ℝ} {P Q f : ℝ → ℝ}
    (hP : Continuous P) (hf : HasDerivAt f (Q x - P x * f x) x) :
    HasDerivAt (fun t ↦ Real.exp (∫ s in a..t, P s) * f t)
      (Real.exp (∫ s in a..x, P s) * Q x) x := by
  have hI := hasDerivAt_exp_integral (a := a) (x := x) hP
  refine (hI.mul hf).congr_deriv ?_
  ring

/-- Inhomogeneous variation-of-constants / Green's-function equivalence for
$f'(x) + P(x) f(x) = Q(x)$ with $f(a) = A$ and continuous $P, Q$ (§3.4, lines 279–287):
$f(x) = \exp\!\big(-\int_a^x P(s)\,ds\big)\Bigl(A + \int_a^x \exp\!\big(\int_a^t P(s)\,ds\big)
Q(t)\,dt\Bigr)$. -/
theorem solvesInhomLinearODE_iff_variationOfConstants {a A : ℝ} {P Q f : ℝ → ℝ}
    (hP : Continuous P) (hQ : Continuous Q) :
    ((∀ x : ℝ, HasDerivAt f (Q x - P x * f x) x) ∧ f a = A) ↔
      ∀ x : ℝ,
        f x = Real.exp (-∫ s in a..x, P s) *
          (A + ∫ t in a..x, Real.exp (∫ s in a..t, P s) * Q t) := by
  let I : ℝ → ℝ := fun t ↦ Real.exp (∫ s in a..t, P s)
  have hIQ_cont : Continuous (fun t ↦ I t * Q t) :=
    (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun t ↦
      (hP.integral_hasStrictDerivAt a t).hasDerivAt.continuousAt)).mul hQ
  constructor
  · rintro ⟨hf, hf_init⟩ x
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun u ↦ I u * f u - ∫ τ in a..u, I τ * Q τ) 0 t := fun t ↦ by
      have h1 := integratingFactor_linear_ode_product_rule (a := a) hP (hf t)
      have h2 := (hIQ_cont.integral_hasStrictDerivAt a t).hasDerivAt
      exact (h1.sub h2).congr_deriv (by dsimp [I]; ring)
    have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) x a
    have ha0 : I a * f a - ∫ τ in a..a, I τ * Q τ = A := by
      simp [I, hf_init]
    rw [ha0] at hconst
    have hmul : I x * f x = A + ∫ τ in a..x, I τ * Q τ := by linarith
    have hIx_ne : I x ≠ 0 := (Real.exp_pos _).ne'
    have hfx : f x = (I x)⁻¹ * (A + ∫ τ in a..x, I τ * Q τ) := by
      calc f x = (I x)⁻¹ * (I x * f x) := by rw [inv_mul_cancel_left₀ hIx_ne]
        _ = (I x)⁻¹ * (A + ∫ τ in a..x, I τ * Q τ) := by rw [hmul]
    rw [hfx, show (I x)⁻¹ = Real.exp (-∫ s in a..x, P s) by simp [I, Real.exp_neg]]
  · intro h
    have hf_eq : f = fun x ↦
        Real.exp (-∫ s in a..x, P s) * (A + ∫ t in a..x, I t * Q t) := funext h
    subst hf_eq
    refine ⟨fun x ↦ ?_, by simp⟩
    have h1 : HasDerivAt (fun t ↦ Real.exp (-∫ s in a..t, P s))
        (-P x * Real.exp (-∫ s in a..x, P s)) x := by
      have hneg : HasDerivAt (fun t ↦ -∫ s in a..t, P s) (-P x) x :=
        (hasDerivAt_neg _).comp x (hP.integral_hasStrictDerivAt a x).hasDerivAt |>.congr_deriv
          (by ring)
      exact hneg.exp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ A + ∫ τ in a..t, I τ * Q τ) (I x * Q x) x := by
      simpa using ((hIQ_cont.integral_hasStrictDerivAt a x).hasDerivAt).const_add A
    refine (h1.mul h2).congr_deriv ?_
    have hexp_mul : Real.exp (-∫ s in a..x, P s) * I x = 1 := by
      dsimp [I]
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      -P x * Real.exp (-∫ s in a..x, P s) * (A + ∫ τ in a..x, I τ * Q τ) +
          Real.exp (-∫ s in a..x, P s) * (I x * Q x)
        = (Real.exp (-∫ s in a..x, P s) * I x) * Q x -
            P x * (Real.exp (-∫ s in a..x, P s) * (A + ∫ τ in a..x, I τ * Q τ)) := by ring
      _ = Q x - P x * (Real.exp (-∫ s in a..x, P s) * (A + ∫ τ in a..x, I τ * Q τ)) := by
            rw [hexp_mul, one_mul]

/-- Exact equivalence for the homogeneous linear IVP $f'(x) + P(x) f(x) = 0$, $f(a) = A$
(fixing lines 295–305 of the paper): $f(x) = A \exp\!\big(-\int_a^x P(t)\,dt\big)$. -/
theorem solvesHomLinearODE_iff_eq_exp_neg_integral {a A : ℝ} {P : ℝ → ℝ} (hP : Continuous P)
    (f : ℝ → ℝ) :
    ((∀ x : ℝ, HasDerivAt f (-P x * f x) x) ∧ f a = A) ↔
      ∀ x : ℝ, f x = A * Real.exp (-∫ t in a..x, P t) := by
  have h := solvesInhomLinearODE_iff_variationOfConstants (a := a) (A := A) (Q := fun _ ↦ 0)
    (f := f) hP continuous_const
  simpa [zero_sub, mul_comm A] using h

/-- Corrected homogeneous integrating-factor solution (fixing lines 295–305 of the paper):
if $f'(x) + P(x) f(x) = 0$ on $\mathbb{R}$ with $P$ continuous and $f(a) = A$, then
$f(x) = A \exp(-\int_a^x P(t)\,\mathrm{d}t)$. -/
theorem integratingFactor_hom_solution {a A : ℝ} {P f : ℝ → ℝ}
    (hP : Continuous P) (hf : ∀ x : ℝ, HasDerivAt f (-P x * f x) x) (hf_init : f a = A)
    (x : ℝ) :
    f x = A * Real.exp (-∫ t in a..x, P t) :=
  (solvesHomLinearODE_iff_eq_exp_neg_integral hP f).mp ⟨hf, hf_init⟩ x

/-- Evaluation of `ODE.forwardIntegratingFactor` for the $\kappa$-decay ODE
($g(t) = -(1 + \kappa^2 t^2)^{-1/2}$, $h = 0$, $a = 0$, $y_0 = A$): it equals
$A\exp\!\big(-\int_0^x (1+\kappa^2 t^2)^{-1/2}\,\mathrm{d}t\big) = A\exp_\kappa(-x)$. -/
theorem forwardIntegratingFactor_kappaDecay_eval (κ A x : ℝ) :
    ODE.forwardIntegratingFactor 0 (fun t ↦ -(√(1 + κ ^ 2 * t ^ 2))⁻¹) 0 A x =
        A * Real.exp (-∫ t in (0 : ℝ)..x, (√(1 + κ ^ 2 * t ^ 2))⁻¹) ∧
      ODE.forwardIntegratingFactor 0 (fun t ↦ -(√(1 + κ ^ 2 * t ^ 2))⁻¹) 0 A x =
        A * Real.kExp κ (-x) := by
  have h1 : ODE.forwardIntegratingFactor 0 (fun t ↦ -(√(1 + κ ^ 2 * t ^ 2))⁻¹) 0 A x =
      A * Real.exp (-∫ t in (0 : ℝ)..x, (√(1 + κ ^ 2 * t ^ 2))⁻¹) := by
    rw [ODE.forwardIntegratingFactor_hom, intervalIntegral.integral_neg]
  have h2 : ODE.forwardIntegratingFactor 0 (fun t ↦ -(√(1 + κ ^ 2 * t ^ 2))⁻¹) 0 A x =
      A * Real.kExp κ (-x) := by
    rw [h1, Real.intervalIntegral_div_sqrt_eq_kNum_sub κ 0 x, Real.kNum_zero, sub_zero,
      ← Real.kNum_neg κ x, Real.kExp_def]
  exact ⟨h1, h2⟩

/-- Integrating-factor solution of the $\kappa$-decay ODE with general initial value $f(0) = A$:
$f(x)$ agrees with `ODE.forwardIntegratingFactor`, with
$A\exp\!\big(-\int_0^x (1+\kappa^2 t^2)^{-1/2}\,\mathrm{d}t\big)$, and with $A\exp_\kappa(-x)$. -/
theorem integratingFactor_kappaDecay_eq_forwardIntegratingFactor {κ A : ℝ} {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) (hf0 : f 0 = A) (x : ℝ) :
    f x = ODE.forwardIntegratingFactor 0 (fun t ↦ -(√(1 + κ ^ 2 * t ^ 2))⁻¹) 0 A x ∧
      f x = A * Real.exp (-∫ t in (0 : ℝ)..x, (√(1 + κ ^ 2 * t ^ 2))⁻¹) ∧
      f x = A * Real.kExp κ (-x) := by
  let g : ℝ → ℝ := fun t ↦ -(√(1 + κ ^ 2 * t ^ 2))⁻¹
  have hg_cont : Continuous g := (continuous_inv_sqrt_one_add_sq κ).neg
  have hderiv : ∀ t ∈ univ, HasDerivWithinAt f (g t * f t + (0 : ℝ → ℝ) t) univ t := by
    intro t _
    refine ((solvesKappaDecayODE_iff κ f).mp hf t).hasDerivWithinAt.congr_deriv ?_
    simp only [g, Pi.zero_apply, add_zero, div_eq_mul_inv]
    ring
  have hfwd : f x = ODE.forwardIntegratingFactor 0 g 0 A x :=
    ODE.eq_forwardIntegratingFactor_of_hasDerivWithinAt ordConnected_univ (mem_univ 0)
      hg_cont.continuousOn continuousOn_const hf0 hderiv x (mem_univ x)
  obtain ⟨he1, he2⟩ := forwardIntegratingFactor_kappaDecay_eval κ A x
  exact ⟨hfwd, hfwd.trans he1, hfwd.trans he2⟩

/-- Specialization of the integrating-factor solution to the initial condition $f(0) = 1$:
$f(x) = \exp_\kappa(-x)$. -/
theorem integratingFactor_kappaDecay_solution {κ : ℝ} {f : ℝ → ℝ}
    (hf : SolvesKappaDecayODE κ f) (hf0 : f 0 = 1) (x : ℝ) :
    f x = Real.kExp κ (-x) := by
  have h := (integratingFactor_kappaDecay_eq_forwardIntegratingFactor hf hf0 x).2.2
  simpa only [one_mul] using h

end IntegratingFactor

/-! ### 5. WKBJ Method (§3.5) -/

section WKBJ

/-- Equivalence for the WKBJ exponential ansatz $f(x) = A\exp(B(x))$ ($A \ne 0$): $f$ solves the
$\kappa$-decay ODE on $\mathbb{R}$ if and only if $\sqrt{1 + \kappa^2 x^2}\,B'(x) = -1$ for all
$x \in \mathbb{R}$. -/
theorem wkbj_ansatz_solvesKappaDecayODE_iff {κ A : ℝ} (hA : A ≠ 0) {B B' : ℝ → ℝ}
    (hB : ∀ x : ℝ, HasDerivAt B (B' x) x) :
    SolvesKappaDecayODE κ (fun x ↦ A * Real.exp (B x)) ↔
      ∀ x : ℝ, √(1 + κ ^ 2 * x ^ 2) * B' x = -1 := by
  rw [solvesKappaDecayODE_iff]
  constructor
  · intro hf x
    have hcomp : HasDerivAt (fun t ↦ A * Real.exp (B t)) (A * (Real.exp (B x) * B' x)) x :=
      ((hB x).exp).const_mul A
    have heq := hcomp.unique (hf x)
    have hsqrt : √(1 + κ ^ 2 * x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp : Real.exp (B x) ≠ 0 := (Real.exp_pos (B x)).ne'
    have hmul : A * Real.exp (B x) * (√(1 + κ ^ 2 * x ^ 2) * B' x) =
        A * Real.exp (B x) * (-1) := by
      calc
        A * Real.exp (B x) * (√(1 + κ ^ 2 * x ^ 2) * B' x)
            = √(1 + κ ^ 2 * x ^ 2) * (A * (Real.exp (B x) * B' x)) := by ring
        _ = √(1 + κ ^ 2 * x ^ 2) * (-(A * Real.exp (B x)) / √(1 + κ ^ 2 * x ^ 2)) := by
            rw [heq]
        _ = A * Real.exp (B x) * (-1) := by field_simp [hsqrt]
    exact mul_left_cancel₀ (mul_ne_zero hA hexp) hmul
  · intro hphase x
    have hcomp : HasDerivAt (fun t ↦ A * Real.exp (B t)) (A * (Real.exp (B x) * B' x)) x :=
      ((hB x).exp).const_mul A
    refine hcomp.congr_deriv ?_
    have hsqrt : √(1 + κ ^ 2 * x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hB' : B' x = -1 / √(1 + κ ^ 2 * x ^ 2) := by
      field_simp [hsqrt]
      linarith [hphase x]
    rw [hB']
    ring

/-- Corrected WKBJ phase integration (fixing the missing minus sign on line 333 of the paper):
from $\sqrt{1 + \kappa^2 x^2}\,B'(x) = -1$ everywhere, it follows that
$B(x) = B(0) - \int_0^x (1+\kappa^2 t^2)^{-1/2}\,\mathrm{d}t = B(0) - x_{\{\kappa\}}$. -/
theorem wkbj_phase_eq {κ : ℝ} {B B' : ℝ → ℝ}
    (hB : ∀ x : ℝ, HasDerivAt B (B' x) x)
    (hphase : ∀ x : ℝ, √(1 + κ ^ 2 * x ^ 2) * B' x = -1) (x : ℝ) :
    B x = B 0 - ∫ t in (0 : ℝ)..x, (√(1 + κ ^ 2 * t ^ 2))⁻¹ ∧
      B x = B 0 - Real.kNum κ x := by
  have hB' : ∀ t : ℝ, B' t = -(√(1 + κ ^ 2 * t ^ 2))⁻¹ := fun t ↦ by
    have hsqrt : √(1 + κ ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsqrt]
    linarith [hphase t]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt B (-(√(1 + κ ^ 2 * t ^ 2))⁻¹) t :=
    fun t _ ↦ (hB t).congr_deriv (hB' t)
  have hint : IntervalIntegrable (fun t : ℝ ↦ -(√(1 + κ ^ 2 * t ^ 2))⁻¹) volume 0 x :=
    (continuous_inv_sqrt_one_add_sq κ).neg.intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at hftc
  have h1 : B x = B 0 - ∫ t in (0 : ℝ)..x, (√(1 + κ ^ 2 * t ^ 2))⁻¹ := by linarith
  have h2 : B x = B 0 - Real.kNum κ x := by
    rw [h1, Real.intervalIntegral_div_sqrt_eq_kNum_sub κ 0 x, Real.kNum_zero, sub_zero]
  exact ⟨h1, h2⟩

/-- General WKBJ solution for $f(x) = A\exp(B(x))$ ($A \ne 0$): for any integration constant
$B(0)$, solving the $\kappa$-decay ODE with $f(0) = A\exp(B(0)) = 1$ yields
$A\exp(B(x)) = \exp_\kappa(-x)$. -/
theorem wkbj_kappaDecay_solution {κ A : ℝ} {B B' : ℝ → ℝ}
    (hB : ∀ x : ℝ, HasDerivAt B (B' x) x)
    (hode : SolvesKappaDecayODE κ (fun x ↦ A * Real.exp (B x)))
    (hinit : A * Real.exp (B 0) = 1) (x : ℝ) :
    A * Real.exp (B x) = Real.kExp κ (-x) := by
  have hA : A ≠ 0 := fun h ↦ by simp [h] at hinit
  have hphase := (wkbj_ansatz_solvesKappaDecayODE_iff hA hB).mp hode
  have hBx := (wkbj_phase_eq hB hphase x).2
  calc
    A * Real.exp (B x) = A * Real.exp (B 0 + -Real.kNum κ x) := by rw [hBx, sub_eq_add_neg]
    _ = (A * Real.exp (B 0)) * Real.exp (-Real.kNum κ x) := by rw [Real.exp_add]; ring
    _ = Real.exp (-Real.kNum κ x) := by rw [hinit, one_mul]
    _ = Real.kExp κ (-x) := by rw [← Real.kNum_neg κ x, Real.kExp_def]

/-- Normalized-phase WKBJ solution ($B(0) = 0$): when $\sqrt{1 + \kappa^2 x^2}\,B'(x) = -1$,
$B(0) = 0$, and $A\exp(B(0)) = 1$, we obtain $A = 1$, $B(x) = -x_{\{\kappa\}}$, and
$A\exp(B(x)) = \exp_\kappa(-x)$. -/
theorem wkbj_kappaDecay_normalized_phase {κ A : ℝ} {B B' : ℝ → ℝ}
    (hB : ∀ x : ℝ, HasDerivAt B (B' x) x)
    (hphase : ∀ x : ℝ, √(1 + κ ^ 2 * x ^ 2) * B' x = -1)
    (hB0 : B 0 = 0) (hinit : A * Real.exp (B 0) = 1) (x : ℝ) :
    A = 1 ∧ B x = -Real.kNum κ x ∧ A * Real.exp (B x) = Real.kExp κ (-x) := by
  have hA1 : A = 1 := by simpa only [hB0, Real.exp_zero, mul_one] using hinit
  have hBx : B x = -Real.kNum κ x := by
    have h := (wkbj_phase_eq hB hphase x).2
    simpa only [hB0, zero_sub] using h
  have hfx : A * Real.exp (B x) = Real.kExp κ (-x) := by
    rw [hA1, hBx, one_mul, ← Real.kNum_neg κ x, Real.kExp_def]
  exact ⟨hA1, hBx, hfx⟩

/-- Full `↔` characterization of the WKBJ phase equation $\sqrt{1 + \kappa^2 x^2}\,B'(x) = -1$
(§3.5, lines 325–335): a differentiable function $B$ solves the phase ODE if and only if
$B(x) = B(0) - x_{\{\kappa\}}$ for all $x \in \mathbb{R}$. -/
theorem wkbj_phase_ode_iff_eq_sub_kNum (κ : ℝ) (B : ℝ → ℝ) :
    (∀ x : ℝ, ∃ d : ℝ, HasDerivAt B d x ∧ √(1 + κ ^ 2 * x ^ 2) * d = -1) ↔
      ∀ x : ℝ, B x = B 0 - Real.kNum κ x := by
  constructor
  · intro h x
    exact (wkbj_phase_eq (B' := fun t ↦ (h t).choose)
      (fun t ↦ (h t).choose_spec.1) (fun t ↦ (h t).choose_spec.2) x).2
  · intro h x
    have hfun : B = fun t ↦ B 0 - Real.kNum κ t := funext h
    refine ⟨-(1 / √(1 + κ ^ 2 * x ^ 2)), ?_, ?_⟩
    · have hd : HasDerivAt (fun t ↦ B 0 - Real.kNum κ t) (-(1 / √(1 + κ ^ 2 * x ^ 2))) x := by
        simpa using (Real.hasDerivAt_kNum κ x).const_sub (B 0)
      rwa [← hfun] at hd
    · have hsqrt : √(1 + κ ^ 2 * x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hsqrt]

end WKBJ

end Papers.arxiv_2409_16372
