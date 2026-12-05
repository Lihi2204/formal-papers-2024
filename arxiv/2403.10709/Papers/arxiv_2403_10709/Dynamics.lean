module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golrokh Nouri, Paul Tupper, "Optimal Dosing
   Schedules for Substances Inducing Tolerance", arXiv:2403.10709,
   https://arxiv.org/abs/2403.10709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pharmacokinetic–Pharmacodynamic Tolerance Dynamics

This module formalizes the four-variable coupled ordinary differential equation model of drug
response with acute and long-term tolerance introduced by Nouri and Tupper (`arXiv:2403.10709`),
together with its variation-of-constants propagator, parameter and tolerance-regime taxonomy,
and calibrated nicotine and caffeine parameter sets under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2403.10709».relaxFlow`: scalar linear relaxation propagator solving
  $y'(t) = k (g(t) - y(t))$ with $y(t_0) = y_0$, together with factorization, continuity,
  classical and interval differentiability, ODE uniqueness, cocycle/semigroup property, constant
  forcing formula, linearity, causality, shift equivariance, positivity, monotonicity, and
  asymptotic input-to-state convergence.
- `Papers.«arxiv-2403.10709».SubstanceParams`, `Papers.«arxiv-2403.10709».SubstanceState`,
  `Papers.«arxiv-2403.10709».effect`: model parameters, four-dimensional state space
  $(C, C_{\mathrm{mem}}, F, E_b)$ as an $\mathbb{R}$-module, and instantaneous effect response.
- `Papers.«arxiv-2403.10709».vectorField`, `Papers.«arxiv-2403.10709».IsTrajectory`,
  `Papers.«arxiv-2403.10709».IsTrajectoryOnIcc`, `Papers.«arxiv-2403.10709».evolve`: coupled
  four-ODE vector field, trajectory predicates, cascade variation-of-constants flow, global and
  interval well-posedness, cocycle/causality/shift/affine structure, and baseline equilibration.
- `Papers.«arxiv-2403.10709».concMem_eq_mul_integral_of_init_zero`,
  `Papers.«arxiv-2403.10709».memory_kernel_integral_eq`,
  `Papers.«arxiv-2403.10709».printed_concMem_integral_ne`: exact variation-of-constants integral
  for $C_{\mathrm{mem}}(t)$, normalized kernel integral, and sharp discrepancy witness for the
  unnumbered $k_5^{-1}$-prefactored integral formula.
- `Papers.«arxiv-2403.10709».HasBothTolerance`, `Papers.«arxiv-2403.10709».HasLongTermOnly`,
  `Papers.«arxiv-2403.10709».HasAcuteOnly`, `Papers.«arxiv-2403.10709».HasNoTolerance`,
  `Papers.«arxiv-2403.10709».nicotineParams`, `Papers.«arxiv-2403.10709».caffeineParams`,
  `Papers.«arxiv-2403.10709».caffeineNoToleranceParams`: four tolerance regimes and calibrated
  parameter sets in common time units of minutes.

## Source correspondence

- `optimal_consumption.tex` (`arXiv:2403.10709v1`):
  - Section 2, `\label{eq1}` (Equation 1): plasma concentration dynamics in `vectorField` and
    `evolve_conc`.
  - Section 2, `\label{eq:Cmem}` (Equation 2) and lines 169–173: concentration memory dynamics in
    `vectorField`, `evolve_concMem`, `concMem_eq_mul_integral_of_init_zero`, and
    `memory_kernel_integral_eq`.
  - Section 2, `\label{eqn:Edynamics}` (Equation 3): instantaneous effect response `effect`.
  - Section 2, `\label{eq3}` (Equation 4): idealized drug effect dynamics in `vectorField` and
    `evolve_idealEffect`.
  - Section 2, `\label{eq4}` (Equation 5) and lines 217–218: baseline effect dynamics and
    equilibration in `vectorField`, `evolve_baselineEffect`, and baseline convergence theorems.
  - Section 2, line 221: four tolerance regimes `HasBothTolerance`, `HasLongTermOnly`,
    `HasAcuteOnly`, `HasNoTolerance`.
  - Section 3, `\label{table: CafNicParameters}` (Table 1, lines 317–331) and Section 4 (line 435):
    `minutesPerDay`, `nicotineParams`, `caffeineParams`, `caffeineNoToleranceParams`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2403_10709

/-! ### 1. Scalar linear relaxation propagator -/

/-- Variation-of-constants propagator solving $y'(t) = k (g(t) - y(t))$ with $y(t_0) = y_0$. -/
noncomputable def relaxFlow (k y₀ t₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-k * (t - t₀)) * y₀ + k * ∫ s in t₀..t, Real.exp (-k * (t - s)) * g s

/-- Function-level definitional unfolding of `relaxFlow`. -/
theorem relaxFlow_def (k y₀ t₀ : ℝ) (g : ℝ → ℝ) :
    relaxFlow k y₀ t₀ g =
      fun t ↦ Real.exp (-k * (t - t₀)) * y₀ + k * ∫ s in t₀..t, Real.exp (-k * (t - s)) * g s :=
  rfl

/-- Pointwise evaluation formula for `relaxFlow`. -/
@[grind =]
theorem relaxFlow_apply (k y₀ t₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    relaxFlow k y₀ t₀ g t =
      Real.exp (-k * (t - t₀)) * y₀ + k * ∫ s in t₀..t, Real.exp (-k * (t - s)) * g s :=
  rfl

@[simp, grind =]
theorem relaxFlow_init (k y₀ t₀ : ℝ) (g : ℝ → ℝ) : relaxFlow k y₀ t₀ g t₀ = y₀ := by
  simp [relaxFlow_apply]

@[simp, grind =]
theorem relaxFlow_rate_zero (y₀ t₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : relaxFlow 0 y₀ t₀ g t = y₀ := by
  simp [relaxFlow_apply]

/-- Factorized integrating-factor form pulling $\exp(-k t)$ outside the integral. -/
theorem relaxFlow_eq_exp_mul (k y₀ t₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    relaxFlow k y₀ t₀ g t =
      Real.exp (-k * t) *
        (Real.exp (k * t₀) * y₀ + k * ∫ s in t₀..t, Real.exp (k * s) * g s) := by
  rw [relaxFlow_apply]
  have hint : (∫ s in t₀..t, Real.exp (-k * (t - s)) * g s) =
      Real.exp (-k * t) * ∫ s in t₀..t, Real.exp (k * s) * g s := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext s
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  have hexp : Real.exp (-k * (t - t₀)) = Real.exp (-k * t) * Real.exp (k * t₀) := by
    rw [← Real.exp_add]; ring_nf
  rw [hint, hexp]; ring

private lemma locallyIntegrable_exp_mul {g : ℝ → ℝ} (k : ℝ) (hg : LocallyIntegrable g volume) :
    LocallyIntegrable (fun s ↦ Real.exp (k * s) * g s) volume :=
  hg.continuous_mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private lemma locallyIntegrable_const_mul {g : ℝ → ℝ} (c : ℝ) (hg : LocallyIntegrable g volume) :
    LocallyIntegrable (fun s ↦ c * g s) volume :=
  hg.smul c

private lemma intervalIntegrable_of_locallyIntegrable {f : ℝ → ℝ}
    (hf : LocallyIntegrable f volume) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

private lemma intervalIntegrable_kernel_mul (k t : ℝ) (g : ℝ → ℝ)
    (hg : LocallyIntegrable g volume) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ Real.exp (-k * (t - s)) * g s) volume a b :=
  intervalIntegrable_of_locallyIntegrable
    (hg.continuous_mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))))
    a b

/-- Causality/congruence for `relaxFlow` on `uIcc t₀ t`. -/
theorem relaxFlow_congr {g₁ g₂ : ℝ → ℝ} {k y₀ t₀ t : ℝ} (hg : EqOn g₁ g₂ (uIcc t₀ t)) :
    relaxFlow k y₀ t₀ g₁ t = relaxFlow k y₀ t₀ g₂ t := by
  simp only [relaxFlow_apply]
  congr 2
  exact intervalIntegral.integral_congr fun s hs ↦ by rw [hg hs]

/-- Continuity of `relaxFlow k y₀ t₀ g` when `g` is locally integrable. -/
theorem continuous_relaxFlow {g : ℝ → ℝ} (k y₀ t₀ : ℝ) (hg : LocallyIntegrable g volume) :
    Continuous (relaxFlow k y₀ t₀ g) := by
  have hfg := locallyIntegrable_exp_mul k hg
  have hprim : Continuous (fun t ↦ ∫ s in t₀..t, Real.exp (k * s) * g s) :=
    intervalIntegral.continuous_primitive
      (fun a b ↦ intervalIntegrable_of_locallyIntegrable hfg a b) t₀
  have heq : relaxFlow k y₀ t₀ g = fun t ↦ Real.exp (-k * t) *
      (Real.exp (k * t₀) * y₀ + k * ∫ s in t₀..t, Real.exp (k * s) * g s) :=
    funext (relaxFlow_eq_exp_mul k y₀ t₀ g)
  rw [heq]; fun_prop

/-- Classical derivative of `relaxFlow` at any continuity point `t` of locally integrable `g`. -/
theorem hasDerivAt_relaxFlow {g : ℝ → ℝ} {k y₀ t₀ t : ℝ}
    (hg : LocallyIntegrable g volume) (hgt : ContinuousAt g t) :
    HasDerivAt (relaxFlow k y₀ t₀ g) (k * (g t - relaxFlow k y₀ t₀ g t)) t := by
  have hfg := locallyIntegrable_exp_mul k hg
  have hfgt : ContinuousAt (fun s ↦ Real.exp (k * s) * g s) t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).mul hgt
  have hmeas : StronglyMeasurableAtFilter (fun s ↦ Real.exp (k * s) * g s) (𝓝 t) volume := by
    rcases hfg t with ⟨s, hs, hfs⟩; exact ⟨s, hs, hfs.aestronglyMeasurable⟩
  have hint : HasDerivAt (fun u ↦ ∫ s in t₀..u, Real.exp (k * s) * g s)
      (Real.exp (k * t) * g t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_of_locallyIntegrable hfg t₀ t) hmeas hfgt
  have hexp : HasDerivAt (fun u ↦ Real.exp (-k * u)) (Real.exp (-k * t) * (-k)) t := by
    simpa using ((hasDerivAt_id t).const_mul (-k)).exp
  have hinner : HasDerivAt
      (fun u ↦ Real.exp (k * t₀) * y₀ + k * ∫ s in t₀..u, Real.exp (k * s) * g s)
      (k * (Real.exp (k * t) * g t)) t := by
    simpa using (hint.const_mul k).const_add (Real.exp (k * t₀) * y₀)
  have hprod : HasDerivAt
      (fun u ↦ Real.exp (-k * u) *
        (Real.exp (k * t₀) * y₀ + k * ∫ s in t₀..u, Real.exp (k * s) * g s))
      (Real.exp (-k * t) * (-k) *
          (Real.exp (k * t₀) * y₀ + k * ∫ s in t₀..t, Real.exp (k * s) * g s) +
        Real.exp (-k * t) * (k * (Real.exp (k * t) * g t))) t := hexp.mul hinner
  have heq : (fun u ↦ Real.exp (-k * u) *
      (Real.exp (k * t₀) * y₀ + k * ∫ s in t₀..u, Real.exp (k * s) * g s)) =
      relaxFlow k y₀ t₀ g := funext fun u ↦ (relaxFlow_eq_exp_mul k y₀ t₀ g u).symm
  rw [heq] at hprod
  convert hprod using 1
  rw [relaxFlow_eq_exp_mul k y₀ t₀ g t]
  have hcancel : Real.exp (-k * t) * Real.exp (k * t) = 1 := by rw [← Real.exp_add]; simp
  calc
    k * (g t - Real.exp (-k * t) *
        (Real.exp (k * t₀) * y₀ + k * ∫ s in t₀..t, Real.exp (k * s) * g s))
      = k * (Real.exp (-k * t) * Real.exp (k * t)) * g t -
          k * Real.exp (-k * t) *
            (Real.exp (k * t₀) * y₀ + k * ∫ s in t₀..t, Real.exp (k * s) * g s) := by
          rw [hcancel]; ring
    _ = Real.exp (-k * t) * (-k) *
          (Real.exp (k * t₀) * y₀ + k * ∫ s in t₀..t, Real.exp (k * s) * g s) +
          Real.exp (-k * t) * (k * (Real.exp (k * t) * g t)) := by ring

/-- Classical derivative of `relaxFlow` everywhere when `g` is globally continuous. -/
theorem hasDerivAt_relaxFlow_of_continuous {g : ℝ → ℝ} {k y₀ t₀ : ℝ}
    (hg : Continuous g) (t : ℝ) :
    HasDerivAt (relaxFlow k y₀ t₀ g) (k * (g t - relaxFlow k y₀ t₀ g t)) t :=
  hasDerivAt_relaxFlow hg.locallyIntegrable hg.continuousAt

private def clampIcc (a b s : ℝ) : ℝ := max a (min b s)

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (s : ℝ) : clampIcc a b s ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_eq_self {a b s : ℝ} (hs : s ∈ Icc a b) : clampIcc a b s = s := by
  simp [clampIcc, min_eq_right hs.2, max_eq_right hs.1]

/-- Interval regularity and derivative of `relaxFlow` on `[a, b]` when `g` is continuous on
`[a, b]`. -/
theorem hasDerivWithinAt_relaxFlow_Icc {g : ℝ → ℝ} {k y₀ a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (relaxFlow k y₀ a g) (Icc a b) ∧
      ∀ t ∈ Icc a b,
        HasDerivWithinAt (relaxFlow k y₀ a g) (k * (g t - relaxFlow k y₀ a g t)) (Icc a b) t := by
  let gExt : ℝ → ℝ := fun s ↦ g (clampIcc a b s)
  have hgExt : Continuous gExt :=
    hg.comp_continuous (continuous_clampIcc a b) (clampIcc_mem_Icc hab)
  have hEqOn : EqOn (relaxFlow k y₀ a gExt) (relaxFlow k y₀ a g) (Icc a b) := fun t ht ↦
    relaxFlow_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs
      simp [gExt, clampIcc_eq_self ⟨hs.1, hs.2.trans ht.2⟩]
  refine ⟨(continuous_relaxFlow k y₀ a hgExt.locallyIntegrable).continuousOn.congr hEqOn.symm, ?_⟩
  intro t ht
  have hd := (hasDerivAt_relaxFlow_of_continuous (k := k) (y₀ := y₀) (t₀ := a) hgExt
    t).hasDerivWithinAt (s := Icc a b)
  simpa [gExt, clampIcc_eq_self ht, hEqOn ht] using hd.congr hEqOn.symm (hEqOn.symm ht)

/-- Uniqueness on `[a, b]` for $y'(t) = k(g(t) - y(t))$ with $y(a) = y_0$. -/
theorem eq_relaxFlow_of_hasDerivWithinAt_Icc {g y : ℝ → ℝ} {k y₀ a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hya : y a = y₀)
    (hderiv : ∀ t ∈ Ioo a b, HasDerivWithinAt y (k * (g t - y t)) (Ioo a b) t) :
    ∀ t ∈ Icc a b, y t = relaxFlow k y₀ a g t := by
  obtain ⟨hrCont, hrDeriv⟩ := hasDerivWithinAt_relaxFlow_Icc hab hg
  let δ : ℝ → ℝ := fun s ↦ y s - relaxFlow k y₀ a g s
  let φ : ℝ → ℝ := fun s ↦ Real.exp (k * s) * δ s
  have hφCont : ContinuousOn φ (Icc a b) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (hy.sub hrCont)
  have hφDeriv : ∀ s ∈ interior (Icc a b),
      HasDerivWithinAt φ ((fun _ ↦ (0 : ℝ)) s) (interior (Icc a b)) s := by
    intro s hs
    rw [interior_Icc] at hs ⊢
    have hy' := (hderiv s hs).hasDerivAt (Ioo_mem_nhds hs.1 hs.2)
    have hr' := ((hrDeriv s ⟨hs.1.le, hs.2.le⟩).mono Ioo_subset_Icc_self).hasDerivAt
      (Ioo_mem_nhds hs.1 hs.2)
    have hδ : HasDerivAt δ (-k * δ s) s := by convert hy'.sub hr' using 1; simp only [δ]; ring
    have hexp : HasDerivAt (fun u ↦ Real.exp (k * u)) (Real.exp (k * s) * k) s := by
      simpa using ((hasDerivAt_id s).const_mul k).exp
    have hmul : HasDerivAt φ 0 s := by convert hexp.mul hδ using 1; ring
    exact hmul.hasDerivWithinAt
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hφCont hφDeriv
    (fun _ _ ↦ le_rfl)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hφCont hφDeriv
    (fun _ _ ↦ le_rfl)
  intro t ht
  have hφeq : φ t = φ a := le_antisymm (hanti ⟨le_rfl, hab⟩ ht ht.1) (hmono ⟨le_rfl, hab⟩ ht ht.1)
  have h0 : Real.exp (k * t) * (y t - relaxFlow k y₀ a g t) = 0 := by
    simpa [φ, δ, hya] using hφeq
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Real.exp_ne_zero _))

/-- Global uniqueness on `ℝ` for $y'(t) = k(g(t) - y(t))$ with $y(t_0) = y_0$. -/
theorem eq_relaxFlow_of_hasDerivAt {g y : ℝ → ℝ} {k y₀ t₀ : ℝ}
    (hg : Continuous g) (hy₀ : y t₀ = y₀)
    (hderiv : ∀ t, HasDerivAt y (k * (g t - y t)) t) :
    y = relaxFlow k y₀ t₀ g := by
  let δ : ℝ → ℝ := fun s ↦ y s - relaxFlow k y₀ t₀ g s
  let φ : ℝ → ℝ := fun s ↦ Real.exp (k * s) * δ s
  have hφDeriv : ∀ s, HasDerivAt φ 0 s := fun s ↦ by
    have hr := hasDerivAt_relaxFlow_of_continuous (k := k) (y₀ := y₀) (t₀ := t₀) hg s
    have hδ : HasDerivAt δ (-k * δ s) s := by convert (hderiv s).sub hr using 1; simp only [δ]; ring
    have hexp : HasDerivAt (fun u ↦ Real.exp (k * u)) (Real.exp (k * s) * k) s := by
      simpa using ((hasDerivAt_id s).const_mul k).exp
    convert hexp.mul hδ using 1; ring
  ext t
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hφDeriv s).differentiableAt)
    (fun s ↦ (hφDeriv s).deriv) t t₀
  have h0 : Real.exp (k * t) * (y t - relaxFlow k y₀ t₀ g t) = 0 := by
    simpa [φ, δ, hy₀] using hconst
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (Real.exp_ne_zero _))

/-- Semigroup / cocycle law for `relaxFlow` across arbitrary intermediate times `t₁`. -/
theorem relaxFlow_trans {g : ℝ → ℝ} (k y₀ t₀ t₁ t₂ : ℝ) (hg : LocallyIntegrable g volume) :
    relaxFlow k (relaxFlow k y₀ t₀ g t₁) t₁ g t₂ = relaxFlow k y₀ t₀ g t₂ := by
  have hfg := locallyIntegrable_exp_mul k hg
  rw [relaxFlow_eq_exp_mul k _ t₁ g t₂, relaxFlow_eq_exp_mul k y₀ t₀ g t₁,
    relaxFlow_eq_exp_mul k y₀ t₀ g t₂]
  have hcancel : Real.exp (k * t₁) * Real.exp (-k * t₁) = 1 := by rw [← Real.exp_add]; simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_locallyIntegrable hfg t₀ t₁)
    (intervalIntegrable_of_locallyIntegrable hfg t₁ t₂)
  congr 1
  calc
    Real.exp (k * t₁) * (Real.exp (-k * t₁) *
        (Real.exp (k * t₀) * y₀ + k * ∫ s in t₀..t₁, Real.exp (k * s) * g s)) +
        k * ∫ s in t₁..t₂, Real.exp (k * s) * g s
      = (Real.exp (k * t₁) * Real.exp (-k * t₁)) *
          (Real.exp (k * t₀) * y₀ + k * ∫ s in t₀..t₁, Real.exp (k * s) * g s) +
          k * ∫ s in t₁..t₂, Real.exp (k * s) * g s := by ring
    _ = Real.exp (k * t₀) * y₀ +
          k * ((∫ s in t₀..t₁, Real.exp (k * s) * g s) +
            ∫ s in t₁..t₂, Real.exp (k * s) * g s) := by rw [hcancel]; ring
    _ = Real.exp (k * t₀) * y₀ + k * ∫ s in t₀..t₂, Real.exp (k * s) * g s := by rw [hsplit]

/-- Closed-form relaxation trajectory under constant forcing `fun _ ↦ c` (valid for all `k : ℝ`). -/
theorem relaxFlow_const (k y₀ t₀ c t : ℝ) :
    relaxFlow k y₀ t₀ (fun _ ↦ c) t = c + (y₀ - c) * Real.exp (-k * (t - t₀)) := by
  let y : ℝ → ℝ := fun s ↦ c + (y₀ - c) * Real.exp (-k * (s - t₀))
  have hy : y = relaxFlow k y₀ t₀ (fun _ ↦ c) := by
    refine eq_relaxFlow_of_hasDerivAt continuous_const (by simp [y]) fun s ↦ ?_
    have hlin : HasDerivAt (fun u ↦ -k * (u - t₀)) (-k) s := by
      simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (-k)
    have hterm : HasDerivAt y ((y₀ - c) * (Real.exp (-k * (s - t₀)) * (-k))) s := by
      simpa [y] using (hlin.exp.const_mul (y₀ - c)).const_add c
    convert hterm using 1; simp only [y]; ring
  exact (congr_fun hy t).symm

@[simp, grind =]
theorem relaxFlow_zero_fun (k y₀ t₀ t : ℝ) :
    relaxFlow k y₀ t₀ 0 t = Real.exp (-k * (t - t₀)) * y₀ := by simp [relaxFlow_apply]

@[simp, grind =]
theorem relaxFlow_fun_zero (k y₀ t₀ t : ℝ) :
    relaxFlow k y₀ t₀ (fun _ ↦ 0) t = Real.exp (-k * (t - t₀)) * y₀ := by simp [relaxFlow_apply]

theorem relaxFlow_zero_init_zero (k t₀ t : ℝ) : relaxFlow k 0 t₀ 0 t = 0 := by simp

/-- Superposition / additivity of `relaxFlow` jointly in initial state and forcing input. -/
theorem relaxFlow_add {g₁ g₂ : ℝ → ℝ} (k y₁ y₂ t₀ : ℝ)
    (hg₁ : LocallyIntegrable g₁ volume) (hg₂ : LocallyIntegrable g₂ volume) (t : ℝ) :
    relaxFlow k (y₁ + y₂) t₀ (g₁ + g₂) t =
      relaxFlow k y₁ t₀ g₁ t + relaxFlow k y₂ t₀ g₂ t := by
  have h1 := intervalIntegrable_of_locallyIntegrable (locallyIntegrable_exp_mul k hg₁) t₀ t
  have h2 := intervalIntegrable_of_locallyIntegrable (locallyIntegrable_exp_mul k hg₂) t₀ t
  rw [relaxFlow_eq_exp_mul, relaxFlow_eq_exp_mul, relaxFlow_eq_exp_mul]
  have hsum : (∫ s in t₀..t, Real.exp (k * s) * (g₁ + g₂) s) =
      (∫ s in t₀..t, Real.exp (k * s) * g₁ s) + ∫ s in t₀..t, Real.exp (k * s) * g₂ s := by
    have heq : (fun s ↦ Real.exp (k * s) * (g₁ + g₂) s) =
        (fun s ↦ Real.exp (k * s) * g₁ s + Real.exp (k * s) * g₂ s) :=
      funext fun s ↦ by simp [mul_add]
    rw [heq, intervalIntegral.integral_add h1 h2]
  rw [hsum]; ring

/-- Homogeneity of `relaxFlow` jointly in initial state and forcing input. -/
theorem relaxFlow_smul (k c y₀ t₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    relaxFlow k (c * y₀) t₀ (fun s ↦ c * g s) t = c * relaxFlow k y₀ t₀ g t := by
  simp only [relaxFlow_apply]
  have hmul : (∫ s in t₀..t, Real.exp (-k * (t - s)) * (c * g s)) =
      c * ∫ s in t₀..t, Real.exp (-k * (t - s)) * g s := by
    have heq : (fun s ↦ Real.exp (-k * (t - s)) * (c * g s)) =
        fun s ↦ c * (Real.exp (-k * (t - s)) * g s) := funext fun _ ↦ by ring
    rw [heq, intervalIntegral.integral_const_mul]
  rw [hmul]; ring

/-- Time-translation equivariance of `relaxFlow`. -/
theorem relaxFlow_shift (k y₀ t₀ δ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    relaxFlow k y₀ (t₀ + δ) (fun s ↦ g (s - δ)) (t + δ) = relaxFlow k y₀ t₀ g t := by
  simp only [relaxFlow_apply]
  have hsub : t + δ - (t₀ + δ) = t - t₀ := by ring
  rw [hsub]; congr 2
  rw [← intervalIntegral.integral_comp_add_right
    (fun u ↦ Real.exp (-k * (t + δ - u)) * g (u - δ)) δ (a := t₀) (b := t)]
  congr 1; ext s
  have hs1 : t + δ - (s + δ) = t - s := by ring
  rw [hs1, add_sub_cancel_right]

/-- Forward nonnegativity of `relaxFlow` under nonnegative rate, initial state, and forcing. -/
theorem relaxFlow_nonneg {g : ℝ → ℝ} {k y₀ t₀ t : ℝ}
    (hk : 0 ≤ k) (hy₀ : 0 ≤ y₀) (ht : t₀ ≤ t) (hg : ∀ s ∈ Icc t₀ t, 0 ≤ g s) :
    0 ≤ relaxFlow k y₀ t₀ g t := by
  rw [relaxFlow_apply]
  exact add_nonneg (mul_nonneg (Real.exp_nonneg _) hy₀)
    (mul_nonneg hk (intervalIntegral.integral_nonneg ht fun s hs ↦
      mul_nonneg (Real.exp_nonneg _) (hg s hs)))

/-- Order preservation (comparison principle) for `relaxFlow` on `[t₀, t]`. -/
theorem relaxFlow_mono {g₁ g₂ : ℝ → ℝ} {k y₁ y₂ t₀ t : ℝ}
    (hk : 0 ≤ k) (hy : y₁ ≤ y₂) (ht : t₀ ≤ t)
    (hg₁ : IntervalIntegrable (fun s ↦ Real.exp (-k * (t - s)) * g₁ s) volume t₀ t)
    (hg₂ : IntervalIntegrable (fun s ↦ Real.exp (-k * (t - s)) * g₂ s) volume t₀ t)
    (hgle : ∀ s ∈ Icc t₀ t, g₁ s ≤ g₂ s) :
    relaxFlow k y₁ t₀ g₁ t ≤ relaxFlow k y₂ t₀ g₂ t := by
  rw [relaxFlow_apply, relaxFlow_apply]
  exact add_le_add (mul_le_mul_of_nonneg_left hy (Real.exp_nonneg _))
    (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht hg₁ hg₂ fun s hs ↦
      mul_le_mul_of_nonneg_left (hgle s hs) (Real.exp_nonneg _)) hk)

/-- Order preservation for `relaxFlow` under `LocallyIntegrable` forcing functions. -/
theorem relaxFlow_mono_of_locallyIntegrable {g₁ g₂ : ℝ → ℝ} {k y₁ y₂ t₀ t : ℝ}
    (hk : 0 ≤ k) (hy : y₁ ≤ y₂) (ht : t₀ ≤ t)
    (hg₁ : LocallyIntegrable g₁ volume) (hg₂ : LocallyIntegrable g₂ volume)
    (hgle : ∀ s ∈ Icc t₀ t, g₁ s ≤ g₂ s) :
    relaxFlow k y₁ t₀ g₁ t ≤ relaxFlow k y₂ t₀ g₂ t :=
  relaxFlow_mono hk hy ht (intervalIntegrable_kernel_mul k t g₁ hg₁ t₀ t)
    (intervalIntegrable_kernel_mul k t g₂ hg₂ t₀ t) hgle

/-- Strict positivity of `relaxFlow` when `k > 0`, `y₀ ≥ 0`, `g ≥ 0` on `[t₀, t]`, and `g` is
uniformly bounded below by a positive constant on a nondegenerate subinterval `(a, b) ⊆ [t₀, t]`. -/
theorem relaxFlow_pos_of_pos_on_subinterval {g : ℝ → ℝ} {k y₀ t₀ a b t : ℝ}
    (hk : 0 < k) (hy₀ : 0 ≤ y₀) (hta : t₀ ≤ a) (hab : a < b) (hbt : b ≤ t)
    (hg : LocallyIntegrable g volume) (hgnonneg : ∀ s ∈ Icc t₀ t, 0 ≤ g s)
    (hgpos : ∃ c > 0, ∀ s ∈ Ioo a b, c ≤ g s) :
    0 < relaxFlow k y₀ t₀ g t := by
  rcases hgpos with ⟨c, hc, hcg⟩
  rw [relaxFlow_apply]
  have hyterm : 0 ≤ Real.exp (-k * (t - t₀)) * y₀ := mul_nonneg (Real.exp_nonneg _) hy₀
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_kernel_mul k t g hg t₀ a) (intervalIntegrable_kernel_mul k t g hg a t)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_kernel_mul k t g hg a b) (intervalIntegrable_kernel_mul k t g hg b t)
  have I1_nonneg : 0 ≤ ∫ s in t₀..a, Real.exp (-k * (t - s)) * g s :=
    intervalIntegral.integral_nonneg hta fun s hs ↦
      mul_nonneg (Real.exp_nonneg _) (hgnonneg s ⟨hs.1, hs.2.trans (hab.le.trans hbt)⟩)
  have I3_nonneg : 0 ≤ ∫ s in b..t, Real.exp (-k * (t - s)) * g s :=
    intervalIntegral.integral_nonneg hbt fun s hs ↦
      mul_nonneg (Real.exp_nonneg _) (hgnonneg s ⟨(hta.trans hab.le).trans hs.1, hs.2⟩)
  let m : ℝ := Real.exp (-k * (t - a)) * c
  have hm_pos : 0 < m := mul_pos (Real.exp_pos _) hc
  have hae : (fun _s ↦ m) ≤ᵐ[volume.restrict (Icc a b)]
      fun s ↦ Real.exp (-k * (t - s)) * g s := by
    filter_upwards [ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc
      (ae_restrict_mem measurableSet_Ioo)] with s hs
    exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hs.1, hk])) (hcg s hs) hc.le
      (Real.exp_nonneg _)
  have I2_ge := intervalIntegral.integral_mono_ae_restrict hab.le intervalIntegrable_const
    (intervalIntegrable_kernel_mul k t g hg a b) hae
  have hconst : (∫ _s in a..b, m) = (b - a) * m := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  have I2_pos : 0 < ∫ s in a..b, Real.exp (-k * (t - s)) * g s := by
    linarith [mul_pos (sub_pos.mpr hab) hm_pos]
  have Itot_pos : 0 < ∫ s in t₀..t, Real.exp (-k * (t - s)) * g s := by
    rw [← hsplit1, ← hsplit2]; linarith
  linarith [mul_pos hk Itot_pos]

/-- Asymptotic input-to-state convergence: if `k > 0`, `g` is locally integrable, and
$g(t) \to L$ as $t \to \infty$, then $\mathrm{relaxFlow}(k, y_0, t_0, g)(t) \to L$. -/
theorem tendsto_relaxFlow_atTop {g : ℝ → ℝ} {k y₀ t₀ L : ℝ}
    (hk : 0 < k) (hg : LocallyIntegrable g volume) (hlim : Tendsto g atTop (𝓝 L)) :
    Tendsto (relaxFlow k y₀ t₀ g) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := hlim (ε / 2) (half_pos hε)
  let T : ℝ := max T₀ t₀
  let C : ℝ := |relaxFlow k y₀ t₀ g T - L|
  have hdec : Tendsto (fun t ↦ C * Real.exp (-k * (t - T))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ -k * (t - T)) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hk)).mpr
        (tendsto_atTop_add_const_right _ (-T) tendsto_id)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  rw [Metric.tendsto_atTop] at hdec
  obtain ⟨T₁, hT₁⟩ := hdec (ε / 2) (half_pos hε)
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left T T₁).trans ht
  have htT₁ : T₁ ≤ t := (le_max_right T T₁).trans ht
  have htrans : relaxFlow k y₀ t₀ g t =
      Real.exp (-k * (t - T)) * relaxFlow k y₀ t₀ g T +
        k * ∫ s in T..t, Real.exp (-k * (t - s)) * g s := by
    rw [← relaxFlow_trans k y₀ t₀ T t hg, relaxFlow_apply]
  have hconstL : L =
      Real.exp (-k * (t - T)) * L + k * ∫ s in T..t, Real.exp (-k * (t - s)) * L := by
    have hc := relaxFlow_const k L T L t; rw [relaxFlow_apply] at hc; linarith
  have hdiff_eq : relaxFlow k y₀ t₀ g t - L =
      Real.exp (-k * (t - T)) * (relaxFlow k y₀ t₀ g T - L) +
        k * ∫ s in T..t, Real.exp (-k * (t - s)) * (g s - L) := by
    have hkerg := intervalIntegrable_kernel_mul k t g hg T t
    have hkerL := intervalIntegrable_kernel_mul k t (fun _ ↦ L)
      continuous_const.locallyIntegrable T t
    have hint_sub : (∫ s in T..t, Real.exp (-k * (t - s)) * g s) -
        (∫ s in T..t, Real.exp (-k * (t - s)) * L) =
        ∫ s in T..t, Real.exp (-k * (t - s)) * (g s - L) := by
      rw [← intervalIntegral.integral_sub hkerg hkerL]; congr 1; ext s; ring
    rw [← hint_sub]; linarith [congrArg₂ Sub.sub htrans hconstL]
  have hterm1 : |Real.exp (-k * (t - T)) * (relaxFlow k y₀ t₀ g T - L)| < ε / 2 := by
    have hpos_exp : |Real.exp (-k * (t - T))| = Real.exp (-k * (t - T)) :=
      abs_of_pos (Real.exp_pos _)
    have hdist := hT₁ t htT₁
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (abs_nonneg _), hpos_exp] at hdist
    rwa [abs_mul, hpos_exp, mul_comm]
  have hterm2 : |k * ∫ s in T..t, Real.exp (-k * (t - s)) * (g s - L)| ≤ ε / 2 := by
    have hker_int := intervalIntegrable_kernel_mul k t (fun _ ↦ ε / 2)
      continuous_const.locallyIntegrable T t
    have hnorm_le : ‖∫ s in T..t, Real.exp (-k * (t - s)) * (g s - L)‖ ≤
        ∫ s in T..t, Real.exp (-k * (t - s)) * (ε / 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le htT ?_ hker_int
      refine Eventually.of_forall fun s hs ↦ ?_
      have hgs : |g s - L| ≤ ε / 2 := (hT₀ s ((le_max_left T₀ t₀).trans hs.1.le)).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left hgs (Real.exp_nonneg _)
    have hval : k * ∫ s in T..t, Real.exp (-k * (t - s)) * (ε / 2) =
        (ε / 2) * (1 - Real.exp (-k * (t - T))) := by
      have hc := relaxFlow_const k 0 T (ε / 2) t; rw [relaxFlow_apply] at hc; linarith
    rw [abs_mul, abs_of_pos hk, ← Real.norm_eq_abs]
    calc
      k * ‖∫ s in T..t, Real.exp (-k * (t - s)) * (g s - L)‖
        ≤ k * ∫ s in T..t, Real.exp (-k * (t - s)) * (ε / 2) :=
          mul_le_mul_of_nonneg_left hnorm_le hk.le
      _ = (ε / 2) * (1 - Real.exp (-k * (t - T))) := hval
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left
          (by linarith [Real.exp_pos (-k * (t - T))]) (half_pos hε).le
      _ = ε / 2 := mul_one _
  rw [Real.dist_eq, hdiff_eq]
  linarith [abs_add_le (Real.exp (-k * (t - T)) * (relaxFlow k y₀ t₀ g T - L))
    (k * ∫ s in T..t, Real.exp (-k * (t - s)) * (g s - L))]

/-! ### 2. Parameters, state space, and instantaneous effect -/

/-- Pharmacokinetic and pharmacodynamic parameters of the tolerance model: intrinsic baseline
effect `baseline₀` ($E_0$), rate and sensitivity parameters `k₁` through `k₇`, and extended
nonnegative half-saturation memory concentration `cHalf` ($C_{\mathrm{half}} \in [0, \infty]$). -/
@[ext]
structure SubstanceParams where
  /-- Intrinsic baseline effect level $E_0$ in the long-term absence of the substance. -/
  baseline₀ : ℝ
  /-- Plasma clearance / relaxation rate $k_1$. -/
  k₁ : ℝ
  /-- Relaxation rate $k_2$ of the idealized drug effect $F$. -/
  k₂ : ℝ
  /-- Homeostatic relaxation rate $k_3$ of the variable baseline $E_b$. -/
  k₃ : ℝ
  /-- Long-term tolerance sensitivity $k_4$ shifting $E_b$ per unit concentration memory. -/
  k₄ : ℝ
  /-- Concentration memory relaxation rate $k_5$. -/
  k₅ : ℝ
  /-- Idealized concentration-to-effect sensitivity $k_6$. -/
  k₆ : ℝ
  /-- Dose-to-concentration sensitivity $k_7$. -/
  k₇ : ℝ
  /-- Acute tolerance half-saturation concentration $C_{\mathrm{half}} \in [0, \infty]$. -/
  cHalf : ℝ≥0∞

/-- Four-dimensional physiological state $(C, C_{\mathrm{mem}}, F, E_b)$ of the model. -/
@[ext]
structure SubstanceState where
  /-- Blood plasma concentration $C$ of the substance. -/
  conc : ℝ
  /-- Exponentially weighted concentration memory $C_{\mathrm{mem}}$. -/
  concMem : ℝ
  /-- Idealized drug effect $F$ in the absence of tolerance. -/
  idealEffect : ℝ
  /-- Variable homeostatic baseline effect $E_b$. -/
  baselineEffect : ℝ

/-- Zero physiological state $(0, 0, 0, 0)$. -/
instance instZeroSubstanceState : Zero SubstanceState := ⟨⟨0, 0, 0, 0⟩⟩
/-- Coordinatewise addition on `SubstanceState`. -/
instance instAddSubstanceState : Add SubstanceState :=
  ⟨fun x y ↦ ⟨x.conc + y.conc, x.concMem + y.concMem,
    x.idealEffect + y.idealEffect, x.baselineEffect + y.baselineEffect⟩⟩
/-- Coordinatewise negation on `SubstanceState`. -/
instance instNegSubstanceState : Neg SubstanceState :=
  ⟨fun x ↦ ⟨-x.conc, -x.concMem, -x.idealEffect, -x.baselineEffect⟩⟩
/-- Coordinatewise subtraction on `SubstanceState`. -/
instance instSubSubstanceState : Sub SubstanceState :=
  ⟨fun x y ↦ ⟨x.conc - y.conc, x.concMem - y.concMem,
    x.idealEffect - y.idealEffect, x.baselineEffect - y.baselineEffect⟩⟩
/-- Coordinatewise scalar multiplication by `ℝ` on `SubstanceState`. -/
instance instSMulRealSubstanceState : SMul ℝ SubstanceState :=
  ⟨fun c x ↦ ⟨c * x.conc, c * x.concMem, c * x.idealEffect, c * x.baselineEffect⟩⟩

@[simp, grind =] theorem zero_conc : (0 : SubstanceState).conc = 0 := rfl
@[simp, grind =] theorem zero_concMem : (0 : SubstanceState).concMem = 0 := rfl
@[simp, grind =] theorem zero_idealEffect : (0 : SubstanceState).idealEffect = 0 := rfl
@[simp, grind =] theorem zero_baselineEffect : (0 : SubstanceState).baselineEffect = 0 := rfl
@[simp, grind =] theorem add_conc (x y : SubstanceState) : (x + y).conc = x.conc + y.conc := rfl
@[simp, grind =]
theorem add_concMem (x y : SubstanceState) : (x + y).concMem = x.concMem + y.concMem := rfl
@[simp, grind =]
theorem add_idealEffect (x y : SubstanceState) :
    (x + y).idealEffect = x.idealEffect + y.idealEffect := rfl
@[simp, grind =]
theorem add_baselineEffect (x y : SubstanceState) :
    (x + y).baselineEffect = x.baselineEffect + y.baselineEffect := rfl
@[simp, grind =] theorem neg_conc (x : SubstanceState) : (-x).conc = -x.conc := rfl
@[simp, grind =] theorem neg_concMem (x : SubstanceState) : (-x).concMem = -x.concMem := rfl
@[simp, grind =]
theorem neg_idealEffect (x : SubstanceState) : (-x).idealEffect = -x.idealEffect := rfl
@[simp, grind =]
theorem neg_baselineEffect (x : SubstanceState) : (-x).baselineEffect = -x.baselineEffect := rfl
@[simp, grind =] theorem sub_conc (x y : SubstanceState) : (x - y).conc = x.conc - y.conc := rfl
@[simp, grind =]
theorem sub_concMem (x y : SubstanceState) : (x - y).concMem = x.concMem - y.concMem := rfl
@[simp, grind =]
theorem sub_idealEffect (x y : SubstanceState) :
    (x - y).idealEffect = x.idealEffect - y.idealEffect := rfl
@[simp, grind =]
theorem sub_baselineEffect (x y : SubstanceState) :
    (x - y).baselineEffect = x.baselineEffect - y.baselineEffect := rfl
@[simp, grind =] theorem smul_conc (c : ℝ) (x : SubstanceState) : (c • x).conc = c * x.conc := rfl
@[simp, grind =]
theorem smul_concMem (c : ℝ) (x : SubstanceState) : (c • x).concMem = c * x.concMem := rfl
@[simp, grind =]
theorem smul_idealEffect (c : ℝ) (x : SubstanceState) :
    (c • x).idealEffect = c * x.idealEffect := rfl
@[simp, grind =]
theorem smul_baselineEffect (c : ℝ) (x : SubstanceState) :
    (c • x).baselineEffect = c * x.baselineEffect := rfl

/-- Coordinatewise additive commutative group structure on `SubstanceState`. -/
instance instAddCommGroupSubstanceState : AddCommGroup SubstanceState where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  add_comm x y := by ext <;> simp [add_comm]

/-- Coordinatewise real vector space structure on `SubstanceState`. -/
instance instModuleRealSubstanceState : Module ℝ SubstanceState where
  one_smul x := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a b x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

/-- Instantaneous substance effect $E = E_b + F / (1 + C_{\mathrm{mem}} / C_{\mathrm{half}})$,
written via `(p.cHalf⁻¹).toReal` so `p.cHalf = ⊤` evaluates directly to $E_b + F$. -/
noncomputable def effect (p : SubstanceParams) (x : SubstanceState) : ℝ :=
  x.baselineEffect + x.idealEffect / (1 + x.concMem * (p.cHalf⁻¹).toReal)

theorem effect_def (p : SubstanceParams) :
    effect p = fun x ↦ x.baselineEffect + x.idealEffect / (1 + x.concMem * (p.cHalf⁻¹).toReal) :=
  rfl
@[grind =] theorem effect_apply (p : SubstanceParams) (x : SubstanceState) :
    effect p x = x.baselineEffect + x.idealEffect / (1 + x.concMem * (p.cHalf⁻¹).toReal) := rfl
@[simp, grind =]
theorem effect_of_cHalf_top {p : SubstanceParams} (hc : p.cHalf = ⊤) (x : SubstanceState) :
    effect p x = x.baselineEffect + x.idealEffect := by simp [effect_apply, hc]

/-- For finite positive `p.cHalf`, `effect p x` coincides with
$E_b + F / (1 + C_{\mathrm{mem}} / C_{\mathrm{half}})$. -/
theorem effect_of_cHalf_ne_top {p : SubstanceParams} (hc₀ : p.cHalf ≠ 0) (hc : p.cHalf ≠ ⊤)
    (x : SubstanceState) :
    effect p x = x.baselineEffect + x.idealEffect / (1 + x.concMem / p.cHalf.toReal) := by
  have hcpos : 0 < p.cHalf.toReal := ENNReal.toReal_pos hc₀ hc
  rw [effect_apply, ENNReal.toReal_inv, ← div_eq_mul_inv]

/-- Nonnegativity of `concMem` ensures the acute-tolerance denominator is at least `1`. -/
theorem effect_denom_ge_one (p : SubstanceParams) {x : SubstanceState} (hm : 0 ≤ x.concMem) :
    1 ≤ 1 + x.concMem * (p.cHalf⁻¹).toReal := by
  have hprod : 0 ≤ x.concMem * (p.cHalf⁻¹).toReal := mul_nonneg hm ENNReal.toReal_nonneg; linarith

@[simp, grind =]
theorem effect_concMem_zero (p : SubstanceParams) {x : SubstanceState} (hm : x.concMem = 0) :
    effect p x = x.baselineEffect + x.idealEffect := by simp [effect_apply, hm]

/-- When `concMem` equals finite positive `p.cHalf.toReal`, the idealized effect `F` is halved. -/
theorem effect_concMem_eq_cHalf {p : SubstanceParams} {x : SubstanceState}
    (hc₀ : p.cHalf ≠ 0) (hc : p.cHalf ≠ ⊤) (hm : x.concMem = p.cHalf.toReal) :
    effect p x = x.baselineEffect + x.idealEffect / 2 := by
  rw [effect_of_cHalf_ne_top hc₀ hc, hm, div_self (ENNReal.toReal_pos hc₀ hc).ne']; norm_num

/-- As $c \to \infty$, the acute-tolerance expression converges to $E_b + F$. -/
theorem tendsto_effect_cHalf_atTop (x : SubstanceState) :
    Tendsto (fun c : ℝ ↦ x.baselineEffect + x.idealEffect / (1 + x.concMem / c))
      atTop (𝓝 (x.baselineEffect + x.idealEffect)) := by
  have hdiv : Tendsto (fun c : ℝ ↦ x.concMem / c) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hden : Tendsto (fun c : ℝ ↦ 1 + x.concMem / c) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdiv
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.div hden one_ne_zero)

/-- For `F > 0` and finite positive `cHalf`, increasing `concMem` strictly decreases `effect`. -/
theorem effect_strictAntiOn_concMem {p : SubstanceParams} {f eb c₁ c₂ : ℝ}
    (hf : 0 < f) (hc₀ : p.cHalf ≠ 0) (hc : p.cHalf ≠ ⊤) (hc₁ : 0 ≤ c₁) (h12 : c₁ < c₂) :
    effect p ⟨0, c₂, f, eb⟩ < effect p ⟨0, c₁, f, eb⟩ := by
  simp only [effect_apply]
  have hinv : 0 < (p.cHalf⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hc) (ENNReal.inv_ne_top.mpr hc₀)
  have hd₁ : 0 < 1 + c₁ * (p.cHalf⁻¹).toReal := by positivity
  linarith [div_lt_div_of_pos_left hf hd₁ (by nlinarith :
    1 + c₁ * (p.cHalf⁻¹).toReal < 1 + c₂ * (p.cHalf⁻¹).toReal)]

/-- For `F ≠ 0` and finite positive `cHalf`, increasing `concMem` strictly decreases
`|effect p x - E_b|`. -/
theorem abs_effect_sub_baselineEffect_strictAntiOn {p : SubstanceParams} {f eb c₁ c₂ : ℝ}
    (hf : f ≠ 0) (hc₀ : p.cHalf ≠ 0) (hc : p.cHalf ≠ ⊤) (hc₁ : 0 ≤ c₁) (h12 : c₁ < c₂) :
    |effect p ⟨0, c₂, f, eb⟩ - eb| < |effect p ⟨0, c₁, f, eb⟩ - eb| := by
  simp only [effect_apply, add_sub_cancel_left]
  have hinv : 0 < (p.cHalf⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hc) (ENNReal.inv_ne_top.mpr hc₀)
  have hd₁ : 0 < 1 + c₁ * (p.cHalf⁻¹).toReal := by positivity
  have hc₂ : 0 < c₂ := hc₁.trans_lt h12
  have hd₂ : 0 < 1 + c₂ * (p.cHalf⁻¹).toReal := by positivity
  rw [abs_div, abs_div, abs_of_pos hd₁, abs_of_pos hd₂]
  exact div_lt_div_of_pos_left (abs_pos.mpr hf) hd₁ (by nlinarith)

/-! ### 3. Coupled four-ODE system, trajectories, and cascade flow -/

/-- Vector field of the coupled four-variable tolerance ODE system. -/
def vectorField (p : SubstanceParams) (dose : ℝ) (x : SubstanceState) : SubstanceState where
  conc := p.k₁ * (p.k₇ * dose - x.conc)
  concMem := p.k₅ * (x.conc - x.concMem)
  idealEffect := p.k₂ * (p.k₆ * x.conc - x.idealEffect)
  baselineEffect := p.k₃ * (p.baseline₀ - p.k₄ * x.concMem - x.baselineEffect)

theorem vectorField_def (p : SubstanceParams) (dose : ℝ) (x : SubstanceState) :
    vectorField p dose x =
      { conc := p.k₁ * (p.k₇ * dose - x.conc), concMem := p.k₅ * (x.conc - x.concMem)
        idealEffect := p.k₂ * (p.k₆ * x.conc - x.idealEffect)
        baselineEffect := p.k₃ * (p.baseline₀ - p.k₄ * x.concMem - x.baselineEffect) } := rfl
@[simp, grind =] theorem vectorField_conc (p : SubstanceParams) (dose : ℝ) (x : SubstanceState) :
    (vectorField p dose x).conc = p.k₁ * (p.k₇ * dose - x.conc) := rfl
@[simp, grind =] theorem vectorField_concMem (p : SubstanceParams) (dose : ℝ) (x : SubstanceState) :
    (vectorField p dose x).concMem = p.k₅ * (x.conc - x.concMem) := rfl
@[simp, grind =]
theorem vectorField_idealEffect (p : SubstanceParams) (dose : ℝ) (x : SubstanceState) :
    (vectorField p dose x).idealEffect = p.k₂ * (p.k₆ * x.conc - x.idealEffect) := rfl
@[simp, grind =]
theorem vectorField_baselineEffect (p : SubstanceParams) (dose : ℝ) (x : SubstanceState) :
    (vectorField p dose x).baselineEffect =
      p.k₃ * (p.baseline₀ - p.k₄ * x.concMem - x.baselineEffect) := rfl

/-- Global classical solution predicate for the coupled four-ODE system on `ℝ`. -/
def IsTrajectory (p : SubstanceParams) (D : ℝ → ℝ) (γ : ℝ → SubstanceState) : Prop :=
  ∀ t : ℝ,
    HasDerivAt (fun s ↦ (γ s).conc) (vectorField p (D t) (γ t)).conc t ∧
    HasDerivAt (fun s ↦ (γ s).concMem) (vectorField p (D t) (γ t)).concMem t ∧
    HasDerivAt (fun s ↦ (γ s).idealEffect) (vectorField p (D t) (γ t)).idealEffect t ∧
    HasDerivAt (fun s ↦ (γ s).baselineEffect) (vectorField p (D t) (γ t)).baselineEffect t

theorem isTrajectory_def (p : SubstanceParams) (D : ℝ → ℝ) (γ : ℝ → SubstanceState) :
    IsTrajectory p D γ = ∀ t : ℝ,
      HasDerivAt (fun s ↦ (γ s).conc) (vectorField p (D t) (γ t)).conc t ∧
      HasDerivAt (fun s ↦ (γ s).concMem) (vectorField p (D t) (γ t)).concMem t ∧
      HasDerivAt (fun s ↦ (γ s).idealEffect) (vectorField p (D t) (γ t)).idealEffect t ∧
      HasDerivAt (fun s ↦ (γ s).baselineEffect) (vectorField p (D t) (γ t)).baselineEffect t := rfl

@[simp, grind =]
theorem isTrajectory_iff (p : SubstanceParams) (D : ℝ → ℝ) (γ : ℝ → SubstanceState) :
    IsTrajectory p D γ ↔ ∀ t : ℝ,
      HasDerivAt (fun s ↦ (γ s).conc) (p.k₁ * (p.k₇ * D t - (γ t).conc)) t ∧
      HasDerivAt (fun s ↦ (γ s).concMem) (p.k₅ * ((γ t).conc - (γ t).concMem)) t ∧
      HasDerivAt (fun s ↦ (γ s).idealEffect) (p.k₂ * (p.k₆ * (γ t).conc - (γ t).idealEffect)) t ∧
      HasDerivAt (fun s ↦ (γ s).baselineEffect)
        (p.k₃ * (p.baseline₀ - p.k₄ * (γ t).concMem - (γ t).baselineEffect)) t := Iff.rfl

/-- Interval trajectory predicate: continuous on `[a, b]` and solving the four-ODE system on
`(a, b)`. -/
def IsTrajectoryOnIcc (p : SubstanceParams) (D : ℝ → ℝ) (a b : ℝ)
    (γ : ℝ → SubstanceState) : Prop :=
  ContinuousOn (fun s ↦ (γ s).conc) (Icc a b) ∧
  ContinuousOn (fun s ↦ (γ s).concMem) (Icc a b) ∧
  ContinuousOn (fun s ↦ (γ s).idealEffect) (Icc a b) ∧
  ContinuousOn (fun s ↦ (γ s).baselineEffect) (Icc a b) ∧
  ∀ t ∈ Ioo a b,
    HasDerivWithinAt (fun s ↦ (γ s).conc) (vectorField p (D t) (γ t)).conc (Ioo a b) t ∧
    HasDerivWithinAt (fun s ↦ (γ s).concMem) (vectorField p (D t) (γ t)).concMem (Ioo a b) t ∧
    HasDerivWithinAt (fun s ↦ (γ s).idealEffect)
      (vectorField p (D t) (γ t)).idealEffect (Ioo a b) t ∧
    HasDerivWithinAt (fun s ↦ (γ s).baselineEffect)
      (vectorField p (D t) (γ t)).baselineEffect (Ioo a b) t

theorem isTrajectoryOnIcc_def (p : SubstanceParams) (D : ℝ → ℝ) (a b : ℝ)
    (γ : ℝ → SubstanceState) :
    IsTrajectoryOnIcc p D a b γ =
      (ContinuousOn (fun s ↦ (γ s).conc) (Icc a b) ∧
      ContinuousOn (fun s ↦ (γ s).concMem) (Icc a b) ∧
      ContinuousOn (fun s ↦ (γ s).idealEffect) (Icc a b) ∧
      ContinuousOn (fun s ↦ (γ s).baselineEffect) (Icc a b) ∧
      ∀ t ∈ Ioo a b,
        HasDerivWithinAt (fun s ↦ (γ s).conc) (vectorField p (D t) (γ t)).conc (Ioo a b) t ∧
        HasDerivWithinAt (fun s ↦ (γ s).concMem) (vectorField p (D t) (γ t)).concMem (Ioo a b) t ∧
        HasDerivWithinAt (fun s ↦ (γ s).idealEffect)
          (vectorField p (D t) (γ t)).idealEffect (Ioo a b) t ∧
        HasDerivWithinAt (fun s ↦ (γ s).baselineEffect)
          (vectorField p (D t) (γ t)).baselineEffect (Ioo a b) t) := rfl

@[simp, grind =]
theorem isTrajectoryOnIcc_iff (p : SubstanceParams) (D : ℝ → ℝ) (a b : ℝ)
    (γ : ℝ → SubstanceState) :
    IsTrajectoryOnIcc p D a b γ ↔
      ContinuousOn (fun s ↦ (γ s).conc) (Icc a b) ∧
      ContinuousOn (fun s ↦ (γ s).concMem) (Icc a b) ∧
      ContinuousOn (fun s ↦ (γ s).idealEffect) (Icc a b) ∧
      ContinuousOn (fun s ↦ (γ s).baselineEffect) (Icc a b) ∧
      ∀ t ∈ Ioo a b,
        HasDerivWithinAt (fun s ↦ (γ s).conc) (p.k₁ * (p.k₇ * D t - (γ t).conc)) (Ioo a b) t ∧
        HasDerivWithinAt (fun s ↦ (γ s).concMem) (p.k₅ * ((γ t).conc - (γ t).concMem)) (Ioo a b) t ∧
        HasDerivWithinAt (fun s ↦ (γ s).idealEffect)
          (p.k₂ * (p.k₆ * (γ t).conc - (γ t).idealEffect)) (Ioo a b) t ∧
        HasDerivWithinAt (fun s ↦ (γ s).baselineEffect)
          (p.k₃ * (p.baseline₀ - p.k₄ * (γ t).concMem - (γ t).baselineEffect)) (Ioo a b) t :=
  Iff.rfl

/-- Cascade variation-of-constants propagator evolving `x₀` from `t₀` to `t` under `D`. -/
noncomputable def evolve (p : SubstanceParams) (x₀ : SubstanceState) (t₀ : ℝ)
    (D : ℝ → ℝ) (t : ℝ) : SubstanceState :=
  let c := relaxFlow p.k₁ x₀.conc t₀ (fun s ↦ p.k₇ * D s)
  let m := relaxFlow p.k₅ x₀.concMem t₀ c
  let f := relaxFlow p.k₂ x₀.idealEffect t₀ (fun s ↦ p.k₆ * c s)
  let eb := relaxFlow p.k₃ x₀.baselineEffect t₀ (fun s ↦ p.baseline₀ - p.k₄ * m s)
  { conc := c t, concMem := m t, idealEffect := f t, baselineEffect := eb t }

theorem evolve_def (p : SubstanceParams) (x₀ : SubstanceState) (t₀ : ℝ)
    (D : ℝ → ℝ) (t : ℝ) :
    evolve p x₀ t₀ D t =
      let c := relaxFlow p.k₁ x₀.conc t₀ (fun s ↦ p.k₇ * D s)
      let m := relaxFlow p.k₅ x₀.concMem t₀ c
      let f := relaxFlow p.k₂ x₀.idealEffect t₀ (fun s ↦ p.k₆ * c s)
      let eb := relaxFlow p.k₃ x₀.baselineEffect t₀ (fun s ↦ p.baseline₀ - p.k₄ * m s)
      { conc := c t, concMem := m t, idealEffect := f t, baselineEffect := eb t } := rfl

@[simp, grind =] theorem evolve_init (p : SubstanceParams) (x₀ : SubstanceState) (t₀ : ℝ)
    (D : ℝ → ℝ) : evolve p x₀ t₀ D t₀ = x₀ := by ext <;> simp [evolve_def]
@[grind =] theorem evolve_conc (p : SubstanceParams) (x₀ : SubstanceState) (t₀ : ℝ)
    (D : ℝ → ℝ) (t : ℝ) :
    (evolve p x₀ t₀ D t).conc = relaxFlow p.k₁ x₀.conc t₀ (fun s ↦ p.k₇ * D s) t := rfl
@[grind =] theorem evolve_concMem (p : SubstanceParams) (x₀ : SubstanceState) (t₀ : ℝ)
    (D : ℝ → ℝ) (t : ℝ) :
    (evolve p x₀ t₀ D t).concMem =
      relaxFlow p.k₅ x₀.concMem t₀ (fun s ↦ (evolve p x₀ t₀ D s).conc) t := rfl
@[grind =] theorem evolve_idealEffect (p : SubstanceParams) (x₀ : SubstanceState) (t₀ : ℝ)
    (D : ℝ → ℝ) (t : ℝ) :
    (evolve p x₀ t₀ D t).idealEffect =
      relaxFlow p.k₂ x₀.idealEffect t₀ (fun s ↦ p.k₆ * (evolve p x₀ t₀ D s).conc) t := rfl
@[grind =] theorem evolve_baselineEffect (p : SubstanceParams) (x₀ : SubstanceState) (t₀ : ℝ)
    (D : ℝ → ℝ) (t : ℝ) :
    (evolve p x₀ t₀ D t).baselineEffect =
      relaxFlow p.k₃ x₀.baselineEffect t₀
        (fun s ↦ p.baseline₀ - p.k₄ * (evolve p x₀ t₀ D s).concMem) t := rfl

/-- Continuity of `(evolve p x₀ t₀ D ·).conc` for locally integrable `D`. -/
theorem continuous_evolve_conc {D : ℝ → ℝ} (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ : ℝ) (hD : LocallyIntegrable D volume) :
    Continuous (fun t ↦ (evolve p x₀ t₀ D t).conc) :=
  continuous_relaxFlow p.k₁ x₀.conc t₀ (locallyIntegrable_const_mul p.k₇ hD)

/-- Continuity of `(evolve p x₀ t₀ D ·).concMem` for locally integrable `D`. -/
theorem continuous_evolve_concMem {D : ℝ → ℝ} (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ : ℝ) (hD : LocallyIntegrable D volume) :
    Continuous (fun t ↦ (evolve p x₀ t₀ D t).concMem) :=
  continuous_relaxFlow p.k₅ x₀.concMem t₀ (continuous_evolve_conc p x₀ t₀ hD).locallyIntegrable

/-- Continuity of `(evolve p x₀ t₀ D ·).idealEffect` for locally integrable `D`. -/
theorem continuous_evolve_idealEffect {D : ℝ → ℝ} (p : SubstanceParams)
    (x₀ : SubstanceState) (t₀ : ℝ) (hD : LocallyIntegrable D volume) :
    Continuous (fun t ↦ (evolve p x₀ t₀ D t).idealEffect) :=
  continuous_relaxFlow p.k₂ x₀.idealEffect t₀
    (continuous_const.mul (continuous_evolve_conc p x₀ t₀ hD)).locallyIntegrable

/-- Continuity of `(evolve p x₀ t₀ D ·).baselineEffect` for locally integrable `D`. -/
theorem continuous_evolve_baselineEffect {D : ℝ → ℝ} (p : SubstanceParams)
    (x₀ : SubstanceState) (t₀ : ℝ) (hD : LocallyIntegrable D volume) :
    Continuous (fun t ↦ (evolve p x₀ t₀ D t).baselineEffect) :=
  continuous_relaxFlow p.k₃ x₀.baselineEffect t₀
    (continuous_const.sub (continuous_const.mul
      (continuous_evolve_concMem p x₀ t₀ hD))).locallyIntegrable

/-- Classical derivative of `(evolve p x₀ t₀ D ·).conc` wherever `D` is continuous at `t`. -/
theorem hasDerivAt_evolve_conc {D : ℝ → ℝ} (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ t : ℝ) (hD : LocallyIntegrable D volume) (hDt : ContinuousAt D t) :
    HasDerivAt (fun s ↦ (evolve p x₀ t₀ D s).conc)
      (p.k₁ * (p.k₇ * D t - (evolve p x₀ t₀ D t).conc)) t :=
  hasDerivAt_relaxFlow (locallyIntegrable_const_mul p.k₇ hD) (continuousAt_const.mul hDt)

/-- Classical derivative of `(evolve p x₀ t₀ D ·).concMem` at every `t : ℝ` for locally integrable
`D` (even when `D` has jump discontinuities). -/
theorem hasDerivAt_evolve_concMem {D : ℝ → ℝ} (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ t : ℝ) (hD : LocallyIntegrable D volume) :
    HasDerivAt (fun s ↦ (evolve p x₀ t₀ D s).concMem)
      (p.k₅ * ((evolve p x₀ t₀ D t).conc - (evolve p x₀ t₀ D t).concMem)) t :=
  hasDerivAt_relaxFlow_of_continuous (continuous_evolve_conc p x₀ t₀ hD) t

/-- Classical derivative of `(evolve p x₀ t₀ D ·).idealEffect` at every `t : ℝ` for locally
integrable `D`. -/
theorem hasDerivAt_evolve_idealEffect {D : ℝ → ℝ} (p : SubstanceParams)
    (x₀ : SubstanceState) (t₀ t : ℝ) (hD : LocallyIntegrable D volume) :
    HasDerivAt (fun s ↦ (evolve p x₀ t₀ D s).idealEffect)
      (p.k₂ * (p.k₆ * (evolve p x₀ t₀ D t).conc - (evolve p x₀ t₀ D t).idealEffect)) t :=
  hasDerivAt_relaxFlow_of_continuous (continuous_const.mul (continuous_evolve_conc p x₀ t₀ hD)) t

/-- Classical derivative of `(evolve p x₀ t₀ D ·).baselineEffect` at every `t : ℝ` for locally
integrable `D`. -/
theorem hasDerivAt_evolve_baselineEffect {D : ℝ → ℝ} (p : SubstanceParams)
    (x₀ : SubstanceState) (t₀ t : ℝ) (hD : LocallyIntegrable D volume) :
    HasDerivAt (fun s ↦ (evolve p x₀ t₀ D s).baselineEffect)
      (p.k₃ * (p.baseline₀ - p.k₄ * (evolve p x₀ t₀ D t).concMem -
        (evolve p x₀ t₀ D t).baselineEffect)) t :=
  hasDerivAt_relaxFlow_of_continuous
    (continuous_const.sub (continuous_const.mul (continuous_evolve_concMem p x₀ t₀ hD))) t

/-- When `D` is continuous, `evolve p x₀ t₀ D` solves `IsTrajectory p D` on all of `ℝ`. -/
theorem isTrajectory_evolve {D : ℝ → ℝ} (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ : ℝ) (hD : Continuous D) : IsTrajectory p D (evolve p x₀ t₀ D) := fun t ↦
  ⟨hasDerivAt_evolve_conc p x₀ t₀ t hD.locallyIntegrable hD.continuousAt,
   hasDerivAt_evolve_concMem p x₀ t₀ t hD.locallyIntegrable,
   hasDerivAt_evolve_idealEffect p x₀ t₀ t hD.locallyIntegrable,
   hasDerivAt_evolve_baselineEffect p x₀ t₀ t hD.locallyIntegrable⟩

/-- Global uniqueness of classical trajectories under a continuous dosing schedule `D`. -/
theorem eq_evolve_of_isTrajectory {D : ℝ → ℝ} {γ : ℝ → SubstanceState}
    (p : SubstanceParams) (x₀ : SubstanceState) (t₀ : ℝ)
    (hD : Continuous D) (hγ₀ : γ t₀ = x₀) (hγ : IsTrajectory p D γ) :
    γ = evolve p x₀ t₀ D := by
  have hc : (fun s ↦ (γ s).conc) = fun s ↦ (evolve p x₀ t₀ D s).conc :=
    eq_relaxFlow_of_hasDerivAt (continuous_const.mul hD)
      (congrArg SubstanceState.conc hγ₀) (fun t ↦ (hγ t).1)
  have hm : (fun s ↦ (γ s).concMem) = fun s ↦ (evolve p x₀ t₀ D s).concMem :=
    eq_relaxFlow_of_hasDerivAt (continuous_evolve_conc p x₀ t₀ hD.locallyIntegrable)
      (congrArg SubstanceState.concMem hγ₀) fun t ↦ by
        have h := (hγ t).2.1; simp only [vectorField_concMem] at h; rwa [congr_fun hc t] at h
  have hf : (fun s ↦ (γ s).idealEffect) = fun s ↦ (evolve p x₀ t₀ D s).idealEffect :=
    eq_relaxFlow_of_hasDerivAt
      (continuous_const.mul (continuous_evolve_conc p x₀ t₀ hD.locallyIntegrable))
      (congrArg SubstanceState.idealEffect hγ₀) fun t ↦ by
        have h := (hγ t).2.2.1; simp only [vectorField_idealEffect] at h; rwa [congr_fun hc t] at h
  have heb : (fun s ↦ (γ s).baselineEffect) = fun s ↦ (evolve p x₀ t₀ D s).baselineEffect :=
    eq_relaxFlow_of_hasDerivAt
      (continuous_const.sub (continuous_const.mul
        (continuous_evolve_concMem p x₀ t₀ hD.locallyIntegrable)))
      (congrArg SubstanceState.baselineEffect hγ₀) fun t ↦ by
        have h := (hγ t).2.2.2; simp only [vectorField_baselineEffect] at h
        rwa [congr_fun hm t] at h
  ext t <;> [exact congr_fun hc t; exact congr_fun hm t; exact congr_fun hf t;
    exact congr_fun heb t]

/-- Global existence and uniqueness for the coupled four-ODE initial-value problem. -/
theorem existsUnique_isTrajectory {D : ℝ → ℝ} (p : SubstanceParams)
    (x₀ : SubstanceState) (t₀ : ℝ) (hD : Continuous D) :
    ∃! γ : ℝ → SubstanceState, γ t₀ = x₀ ∧ IsTrajectory p D γ :=
  ⟨evolve p x₀ t₀ D, ⟨evolve_init p x₀ t₀ D, isTrajectory_evolve p x₀ t₀ hD⟩,
    fun _ h ↦ eq_evolve_of_isTrajectory p x₀ t₀ hD h.1 h.2⟩

/-- Causality for `evolve`: agreement of `D₁` and `D₂` on `uIcc t₀ t` gives equal states at `t`. -/
theorem evolve_congr {D₁ D₂ : ℝ → ℝ} (p : SubstanceParams) (x₀ : SubstanceState)
    {t₀ t : ℝ} (hEq : EqOn D₁ D₂ (uIcc t₀ t)) :
    evolve p x₀ t₀ D₁ t = evolve p x₀ t₀ D₂ t := by
  have hc_on : EqOn (fun s ↦ (evolve p x₀ t₀ D₁ s).conc)
      (fun s ↦ (evolve p x₀ t₀ D₂ s).conc) (uIcc t₀ t) := fun s hs ↦
    relaxFlow_congr fun u hu ↦ by simp [hEq (uIcc_subset_uIcc left_mem_uIcc hs hu)]
  have hm_on : EqOn (fun s ↦ (evolve p x₀ t₀ D₁ s).concMem)
      (fun s ↦ (evolve p x₀ t₀ D₂ s).concMem) (uIcc t₀ t) := fun s hs ↦
    relaxFlow_congr fun u hu ↦ hc_on (uIcc_subset_uIcc left_mem_uIcc hs hu)
  ext
  · exact hc_on right_mem_uIcc
  · exact hm_on right_mem_uIcc
  · exact relaxFlow_congr fun s hs ↦ congrArg (p.k₆ * ·) (hc_on hs)
  · exact relaxFlow_congr fun s hs ↦ congrArg (fun m ↦ p.baseline₀ - p.k₄ * m) (hm_on hs)

/-- Interval existence: when `D` is continuous on `[a, b]` (`a ≤ b`), `evolve p x₀ a D` satisfies
`IsTrajectoryOnIcc p D a b`. -/
theorem isTrajectoryOnIcc_evolve {D : ℝ → ℝ} (p : SubstanceParams) (x₀ : SubstanceState)
    {a b : ℝ} (hab : a ≤ b) (hD : ContinuousOn D (Icc a b)) :
    IsTrajectoryOnIcc p D a b (evolve p x₀ a D) := by
  let DExt : ℝ → ℝ := fun s ↦ D (clampIcc a b s)
  have hDExt : Continuous DExt :=
    hD.comp_continuous (continuous_clampIcc a b) (clampIcc_mem_Icc hab)
  have hEq : EqOn (evolve p x₀ a DExt) (evolve p x₀ a D) (Icc a b) := fun t ht ↦
    evolve_congr p x₀ fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; simp [DExt, clampIcc_eq_self ⟨hs.1, hs.2.trans ht.2⟩]
  have hTraj := isTrajectory_evolve p x₀ a hDExt
  refine ⟨(continuous_evolve_conc p x₀ a hDExt.locallyIntegrable).continuousOn.congr
      (fun s hs ↦ congrArg SubstanceState.conc (hEq hs).symm),
    (continuous_evolve_concMem p x₀ a hDExt.locallyIntegrable).continuousOn.congr
      (fun s hs ↦ congrArg SubstanceState.concMem (hEq hs).symm),
    (continuous_evolve_idealEffect p x₀ a hDExt.locallyIntegrable).continuousOn.congr
      (fun s hs ↦ congrArg SubstanceState.idealEffect (hEq hs).symm),
    (continuous_evolve_baselineEffect p x₀ a hDExt.locallyIntegrable).continuousOn.congr
      (fun s hs ↦ congrArg SubstanceState.baselineEffect (hEq hs).symm), ?_⟩
  intro t ht
  have htIcc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have hD_t : DExt t = D t := by simp [DExt, clampIcc_eq_self htIcc]
  have hγ_t : evolve p x₀ a DExt t = evolve p x₀ a D t := hEq htIcc
  obtain ⟨h1, h2, h3, h4⟩ := hTraj t
  rw [hD_t, hγ_t] at h1 h2 h3 h4
  exact ⟨h1.hasDerivWithinAt.congr
      (fun s hs ↦ congrArg SubstanceState.conc (hEq ⟨hs.1.le, hs.2.le⟩).symm)
      (congrArg SubstanceState.conc hγ_t.symm),
    h2.hasDerivWithinAt.congr
      (fun s hs ↦ congrArg SubstanceState.concMem (hEq ⟨hs.1.le, hs.2.le⟩).symm)
      (congrArg SubstanceState.concMem hγ_t.symm),
    h3.hasDerivWithinAt.congr
      (fun s hs ↦ congrArg SubstanceState.idealEffect (hEq ⟨hs.1.le, hs.2.le⟩).symm)
      (congrArg SubstanceState.idealEffect hγ_t.symm),
    h4.hasDerivWithinAt.congr
      (fun s hs ↦ congrArg SubstanceState.baselineEffect (hEq ⟨hs.1.le, hs.2.le⟩).symm)
      (congrArg SubstanceState.baselineEffect hγ_t.symm)⟩

/-- Interval uniqueness: any trajectory `IsTrajectoryOnIcc p D a b γ` with `γ a = x₀` equals
`evolve p x₀ a D` throughout `[a, b]`. -/
theorem eq_evolve_of_isTrajectoryOnIcc {D : ℝ → ℝ} {γ : ℝ → SubstanceState}
    (p : SubstanceParams) (x₀ : SubstanceState) {a b : ℝ}
    (hab : a ≤ b) (hD : ContinuousOn D (Icc a b))
    (hγa : γ a = x₀) (hγ : IsTrajectoryOnIcc p D a b γ) :
    ∀ t ∈ Icc a b, γ t = evolve p x₀ a D t := by
  obtain ⟨hcC, hmC, hfC, hebC, hDeriv⟩ := hγ
  have hEv := isTrajectoryOnIcc_evolve p x₀ hab hD
  have hc := eq_relaxFlow_of_hasDerivWithinAt_Icc hab (continuousOn_const.mul hD) hcC
    (congrArg SubstanceState.conc hγa) fun t ht ↦ (hDeriv t ht).1
  have hm := eq_relaxFlow_of_hasDerivWithinAt_Icc hab hEv.1 hmC
    (congrArg SubstanceState.concMem hγa) fun t ht ↦ by
      have h := (hDeriv t ht).2.1; simp only [vectorField_concMem] at h
      rwa [hc t ⟨ht.1.le, ht.2.le⟩] at h
  have hf := eq_relaxFlow_of_hasDerivWithinAt_Icc hab (continuousOn_const.mul hEv.1) hfC
    (congrArg SubstanceState.idealEffect hγa) fun t ht ↦ by
      have h := (hDeriv t ht).2.2.1; simp only [vectorField_idealEffect] at h
      rwa [hc t ⟨ht.1.le, ht.2.le⟩] at h
  have heb := eq_relaxFlow_of_hasDerivWithinAt_Icc hab
    (continuousOn_const.sub (continuousOn_const.mul hEv.2.1)) hebC
    (congrArg SubstanceState.baselineEffect hγa) fun t ht ↦ by
      have h := (hDeriv t ht).2.2.2; simp only [vectorField_baselineEffect] at h
      rwa [hm t ⟨ht.1.le, ht.2.le⟩] at h
  intro t ht
  ext <;> [exact hc t ht; exact hm t ht; exact hf t ht; exact heb t ht]

/-- Semigroup / cocycle law for `evolve` across arbitrary intermediate times `t₁`. -/
theorem evolve_trans {D : ℝ → ℝ} (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ t₁ t₂ : ℝ) (hD : LocallyIntegrable D volume) :
    evolve p (evolve p x₀ t₀ D t₁) t₁ D t₂ = evolve p x₀ t₀ D t₂ := by
  have hc : ∀ s, (evolve p (evolve p x₀ t₀ D t₁) t₁ D s).conc = (evolve p x₀ t₀ D s).conc :=
    fun s ↦ relaxFlow_trans p.k₁ x₀.conc t₀ t₁ s (locallyIntegrable_const_mul p.k₇ hD)
  have hm : ∀ s, (evolve p (evolve p x₀ t₀ D t₁) t₁ D s).concMem = (evolve p x₀ t₀ D s).concMem :=
    fun s ↦ by
      rw [evolve_concMem, evolve_concMem]; simp_rw [hc]
      exact relaxFlow_trans p.k₅ x₀.concMem t₀ t₁ s
        (continuous_evolve_conc p x₀ t₀ hD).locallyIntegrable
  have hf : (evolve p (evolve p x₀ t₀ D t₁) t₁ D t₂).idealEffect =
      (evolve p x₀ t₀ D t₂).idealEffect := by
    rw [evolve_idealEffect, evolve_idealEffect]; simp_rw [hc]
    exact relaxFlow_trans p.k₂ x₀.idealEffect t₀ t₁ t₂
      (continuous_const.mul (continuous_evolve_conc p x₀ t₀ hD)).locallyIntegrable
  have heb : (evolve p (evolve p x₀ t₀ D t₁) t₁ D t₂).baselineEffect =
      (evolve p x₀ t₀ D t₂).baselineEffect := by
    rw [evolve_baselineEffect, evolve_baselineEffect]; simp_rw [hm]
    exact relaxFlow_trans p.k₃ x₀.baselineEffect t₀ t₁ t₂
      (continuous_const.sub
        (continuous_const.mul (continuous_evolve_concMem p x₀ t₀ hD))).locallyIntegrable
  ext <;> [exact hc t₂; exact hm t₂; exact hf; exact heb]

/-- Time-translation equivariance of `evolve`. -/
theorem evolve_shift (p : SubstanceParams) (x₀ : SubstanceState) (t₀ δ : ℝ)
    (D : ℝ → ℝ) (t : ℝ) :
    evolve p x₀ (t₀ + δ) (fun s ↦ D (s - δ)) (t + δ) = evolve p x₀ t₀ D t := by
  have hc : ∀ u, (evolve p x₀ (t₀ + δ) (fun s ↦ D (s - δ)) (u + δ)).conc =
      (evolve p x₀ t₀ D u).conc := fun u ↦
    relaxFlow_shift p.k₁ x₀.conc t₀ δ (fun s ↦ p.k₇ * D s) u
  have hc' : ∀ s, (evolve p x₀ (t₀ + δ) (fun u ↦ D (u - δ)) s).conc =
      (evolve p x₀ t₀ D (s - δ)).conc := fun s ↦ by simpa [sub_add_cancel] using hc (s - δ)
  have hm : ∀ u, (evolve p x₀ (t₀ + δ) (fun s ↦ D (s - δ)) (u + δ)).concMem =
      (evolve p x₀ t₀ D u).concMem := fun u ↦ by
    rw [evolve_concMem]; simp_rw [hc']
    exact relaxFlow_shift p.k₅ x₀.concMem t₀ δ (fun s ↦ (evolve p x₀ t₀ D s).conc) u
  have hm' : ∀ s, (evolve p x₀ (t₀ + δ) (fun u ↦ D (u - δ)) s).concMem =
      (evolve p x₀ t₀ D (s - δ)).concMem := fun s ↦ by simpa [sub_add_cancel] using hm (s - δ)
  have hf : (evolve p x₀ (t₀ + δ) (fun s ↦ D (s - δ)) (t + δ)).idealEffect =
      (evolve p x₀ t₀ D t).idealEffect := by
    rw [evolve_idealEffect]; simp_rw [hc']
    exact relaxFlow_shift p.k₂ x₀.idealEffect t₀ δ
      (fun s ↦ p.k₆ * (evolve p x₀ t₀ D s).conc) t
  have heb : (evolve p x₀ (t₀ + δ) (fun s ↦ D (s - δ)) (t + δ)).baselineEffect =
      (evolve p x₀ t₀ D t).baselineEffect := by
    rw [evolve_baselineEffect]; simp_rw [hm']
    exact relaxFlow_shift p.k₃ x₀.baselineEffect t₀ δ
      (fun s ↦ p.baseline₀ - p.k₄ * (evolve p x₀ t₀ D s).concMem) t
  ext <;> [exact hc t; exact hm t; exact hf; exact heb]

/-- Zero initial state and zero dosing yield `0` when `p.baseline₀ = 0`. -/
theorem evolve_zero_of_baseline₀_zero {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (t₀ t : ℝ) : evolve p 0 t₀ 0 t = 0 := by
  have hc : ∀ s, (evolve p 0 t₀ 0 s).conc = 0 := fun s ↦ by simp [evolve_conc]
  have hm : ∀ s, (evolve p 0 t₀ 0 s).concMem = 0 := fun s ↦ by simp [evolve_concMem, hc]
  ext <;> [exact hc t; exact hm t; simp [evolve_idealEffect, hc];
    simp [evolve_baselineEffect, hp, hm]]

/-- Joint additivity of `evolve` in `(x₀, D)` when `p.baseline₀ = 0`. -/
theorem evolve_add_of_baseline₀_zero {D₁ D₂ : ℝ → ℝ} {p : SubstanceParams}
    (hp : p.baseline₀ = 0) (x₁ x₂ : SubstanceState) (t₀ : ℝ)
    (hD₁ : LocallyIntegrable D₁ volume) (hD₂ : LocallyIntegrable D₂ volume) (t : ℝ) :
    evolve p (x₁ + x₂) t₀ (D₁ + D₂) t =
      evolve p x₁ t₀ D₁ t + evolve p x₂ t₀ D₂ t := by
  have hc : ∀ s, (evolve p (x₁ + x₂) t₀ (D₁ + D₂) s).conc =
      (evolve p x₁ t₀ D₁ s).conc + (evolve p x₂ t₀ D₂ s).conc := fun s ↦ by
    rw [evolve_conc, evolve_conc, evolve_conc, add_conc]
    rw [show (fun u ↦ p.k₇ * (D₁ + D₂) u) =
        ((fun u ↦ p.k₇ * D₁ u) + fun u ↦ p.k₇ * D₂ u) from funext fun u ↦ by simp [mul_add]]
    exact relaxFlow_add p.k₁ x₁.conc x₂.conc t₀
      (locallyIntegrable_const_mul p.k₇ hD₁) (locallyIntegrable_const_mul p.k₇ hD₂) s
  have hm : ∀ s, (evolve p (x₁ + x₂) t₀ (D₁ + D₂) s).concMem =
      (evolve p x₁ t₀ D₁ s).concMem + (evolve p x₂ t₀ D₂ s).concMem := fun s ↦ by
    rw [evolve_concMem, evolve_concMem, evolve_concMem, add_concMem]
    rw [show (fun u ↦ (evolve p (x₁ + x₂) t₀ (D₁ + D₂) u).conc) =
        ((fun u ↦ (evolve p x₁ t₀ D₁ u).conc) + fun u ↦ (evolve p x₂ t₀ D₂ u).conc) from funext hc]
    exact relaxFlow_add p.k₅ x₁.concMem x₂.concMem t₀
      (continuous_evolve_conc p x₁ t₀ hD₁).locallyIntegrable
      (continuous_evolve_conc p x₂ t₀ hD₂).locallyIntegrable s
  have hf : (evolve p (x₁ + x₂) t₀ (D₁ + D₂) t).idealEffect =
      (evolve p x₁ t₀ D₁ t).idealEffect + (evolve p x₂ t₀ D₂ t).idealEffect := by
    rw [evolve_idealEffect, evolve_idealEffect, evolve_idealEffect, add_idealEffect]
    rw [show (fun u ↦ p.k₆ * (evolve p (x₁ + x₂) t₀ (D₁ + D₂) u).conc) =
        ((fun u ↦ p.k₆ * (evolve p x₁ t₀ D₁ u).conc) +
          fun u ↦ p.k₆ * (evolve p x₂ t₀ D₂ u).conc) from funext fun u ↦ by simp [hc u, mul_add]]
    exact relaxFlow_add p.k₂ x₁.idealEffect x₂.idealEffect t₀
      (continuous_const.mul (continuous_evolve_conc p x₁ t₀ hD₁)).locallyIntegrable
      (continuous_const.mul (continuous_evolve_conc p x₂ t₀ hD₂)).locallyIntegrable t
  have heb : (evolve p (x₁ + x₂) t₀ (D₁ + D₂) t).baselineEffect =
      (evolve p x₁ t₀ D₁ t).baselineEffect + (evolve p x₂ t₀ D₂ t).baselineEffect := by
    rw [evolve_baselineEffect, evolve_baselineEffect, evolve_baselineEffect, add_baselineEffect]
    rw [show (fun u ↦ p.baseline₀ - p.k₄ * (evolve p (x₁ + x₂) t₀ (D₁ + D₂) u).concMem) =
        ((fun u ↦ p.baseline₀ - p.k₄ * (evolve p x₁ t₀ D₁ u).concMem) +
          fun u ↦ p.baseline₀ - p.k₄ * (evolve p x₂ t₀ D₂ u).concMem) from
      funext fun u ↦ by simp [hp, hm u]; ring]
    exact relaxFlow_add p.k₃ x₁.baselineEffect x₂.baselineEffect t₀
      (continuous_const.sub
        (continuous_const.mul (continuous_evolve_concMem p x₁ t₀ hD₁))).locallyIntegrable
      (continuous_const.sub
        (continuous_const.mul (continuous_evolve_concMem p x₂ t₀ hD₂))).locallyIntegrable t
  ext <;> [exact hc t; exact hm t; exact hf; exact heb]

/-- Joint homogeneity of `evolve` in `(x₀, D)` when `p.baseline₀ = 0`. -/
theorem evolve_smul_of_baseline₀_zero {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (c : ℝ) (x₀ : SubstanceState) (t₀ : ℝ) (D : ℝ → ℝ) (t : ℝ) :
    evolve p (c • x₀) t₀ (fun s ↦ c * D s) t = c • evolve p x₀ t₀ D t := by
  have hc : ∀ s, (evolve p (c • x₀) t₀ (fun u ↦ c * D u) s).conc =
      c * (evolve p x₀ t₀ D s).conc := fun s ↦ by
    rw [evolve_conc, evolve_conc, smul_conc, ← relaxFlow_smul]; congr 1; ext u; ring
  have hm : ∀ s, (evolve p (c • x₀) t₀ (fun u ↦ c * D u) s).concMem =
      c * (evolve p x₀ t₀ D s).concMem := fun s ↦ by
    rw [evolve_concMem, evolve_concMem, smul_concMem, ← relaxFlow_smul]; congr 1; exact funext hc
  have hf : (evolve p (c • x₀) t₀ (fun u ↦ c * D u) t).idealEffect =
      c * (evolve p x₀ t₀ D t).idealEffect := by
    rw [evolve_idealEffect, evolve_idealEffect, smul_idealEffect, ← relaxFlow_smul]
    congr 1; ext u; rw [hc u]; ring
  have heb : (evolve p (c • x₀) t₀ (fun u ↦ c * D u) t).baselineEffect =
      c * (evolve p x₀ t₀ D t).baselineEffect := by
    rw [evolve_baselineEffect, evolve_baselineEffect, smul_baselineEffect, ← relaxFlow_smul]
    congr 1; ext u; rw [hp, hm u]; ring
  ext <;> [exact hc t; exact hm t; exact hf; exact heb]

/-- Affine decomposition of `evolve` for arbitrary `p.baseline₀`, splitting off the constant
intrinsic equilibrium `(0, 0, 0, p.baseline₀)` from the linear `baseline₀ = 0` flow. -/
theorem evolve_eq_baseline_add_linear {D : ℝ → ℝ} (p : SubstanceParams)
    (x₀ : SubstanceState) (t₀ : ℝ) (hD : LocallyIntegrable D volume) (t : ℝ) :
    evolve p x₀ t₀ D t =
      ⟨0, 0, 0, p.baseline₀⟩ +
        evolve { p with baseline₀ := 0 } (x₀ - ⟨0, 0, 0, p.baseline₀⟩) t₀ D t := by
  let p₀ : SubstanceParams := { p with baseline₀ := 0 }
  have hc : ∀ s, (evolve p x₀ t₀ D s).conc =
      (evolve p₀ (x₀ - ⟨0, 0, 0, p.baseline₀⟩) t₀ D s).conc := fun s ↦ by simp [p₀, evolve_conc]
  have hm : ∀ s, (evolve p x₀ t₀ D s).concMem =
      (evolve p₀ (x₀ - ⟨0, 0, 0, p.baseline₀⟩) t₀ D s).concMem := fun s ↦ by
    rw [evolve_concMem, evolve_concMem]; simp_rw [← hc]; simp [p₀]
  have hf : (evolve p x₀ t₀ D t).idealEffect =
      (evolve p₀ (x₀ - ⟨0, 0, 0, p.baseline₀⟩) t₀ D t).idealEffect := by
    rw [evolve_idealEffect, evolve_idealEffect]; simp_rw [← hc]; simp [p₀]
  have heb : (evolve p x₀ t₀ D t).baselineEffect =
      p.baseline₀ + (evolve p₀ (x₀ - ⟨0, 0, 0, p.baseline₀⟩) t₀ D t).baselineEffect := by
    have hconst : p.baseline₀ = relaxFlow p.k₃ p.baseline₀ t₀ (fun _ ↦ p.baseline₀) t := by
      rw [relaxFlow_const]; ring
    rw [evolve_baselineEffect, evolve_baselineEffect]
    have hm_eq :
        (fun s ↦ p₀.baseline₀ -
          p₀.k₄ * (evolve p₀ (x₀ - ⟨0, 0, 0, p.baseline₀⟩) t₀ D s).concMem) =
          fun s ↦ -(p.k₄ * (evolve p x₀ t₀ D s).concMem) :=
      funext fun s ↦ by simp [p₀, ← hm s]
    rw [hm_eq]
    simp only [p₀, sub_baselineEffect]
    have hg₂ : LocallyIntegrable (fun s ↦ -(p.k₄ * (evolve p x₀ t₀ D s).concMem)) volume :=
      ((continuous_const.mul (continuous_evolve_concMem p x₀ t₀ hD)).neg).locallyIntegrable
    have hadd := relaxFlow_add (g₁ := fun _ ↦ p.baseline₀)
      (g₂ := fun s ↦ -(p.k₄ * (evolve p x₀ t₀ D s).concMem))
      p.k₃ p.baseline₀ (x₀.baselineEffect - p.baseline₀) t₀
      continuous_const.locallyIntegrable hg₂ t
    rw [← hconst] at hadd
    have hx : p.baseline₀ + (x₀.baselineEffect - p.baseline₀) = x₀.baselineEffect := by ring
    have hgsum : (fun s ↦ p.baseline₀) + (fun s ↦ -(p.k₄ * (evolve p x₀ t₀ D s).concMem)) =
        fun s ↦ p.baseline₀ - p.k₄ * (evolve p x₀ t₀ D s).concMem :=
      funext fun s ↦ by simp [sub_eq_add_neg]
    rw [hx, hgsum] at hadd
    exact hadd
  ext <;> [simpa using hc t; simpa using hm t; simpa using hf; exact heb]

/-- Forward nonnegativity of plasma concentration `C(t)`. -/
theorem evolve_conc_nonneg {D : ℝ → ℝ} {p : SubstanceParams} {x₀ : SubstanceState}
    {t₀ t : ℝ} (hk₁ : 0 ≤ p.k₁) (hk₇ : 0 ≤ p.k₇) (hc₀ : 0 ≤ x₀.conc) (ht : t₀ ≤ t)
    (hD : ∀ s ∈ Icc t₀ t, 0 ≤ D s) : 0 ≤ (evolve p x₀ t₀ D t).conc :=
  relaxFlow_nonneg hk₁ hc₀ ht fun s hs ↦ mul_nonneg hk₇ (hD s hs)

/-- Forward nonnegativity of concentration memory `C_mem(t)`. -/
theorem evolve_concMem_nonneg {D : ℝ → ℝ} {p : SubstanceParams} {x₀ : SubstanceState}
    {t₀ t : ℝ} (hk₁ : 0 ≤ p.k₁) (hk₅ : 0 ≤ p.k₅) (hk₇ : 0 ≤ p.k₇)
    (hc₀ : 0 ≤ x₀.conc) (hm₀ : 0 ≤ x₀.concMem) (ht : t₀ ≤ t)
    (hD : ∀ s ∈ Icc t₀ t, 0 ≤ D s) : 0 ≤ (evolve p x₀ t₀ D t).concMem :=
  relaxFlow_nonneg hk₅ hm₀ ht fun _ hs ↦
    evolve_conc_nonneg hk₁ hk₇ hc₀ hs.1 fun u hu ↦ hD u ⟨hu.1, hu.2.trans hs.2⟩

/-- Forward nonnegativity of idealized drug effect `F(t)`. -/
theorem evolve_idealEffect_nonneg {D : ℝ → ℝ} {p : SubstanceParams} {x₀ : SubstanceState}
    {t₀ t : ℝ} (hk₁ : 0 ≤ p.k₁) (hk₂ : 0 ≤ p.k₂) (hk₆ : 0 ≤ p.k₆) (hk₇ : 0 ≤ p.k₇)
    (hc₀ : 0 ≤ x₀.conc) (hf₀ : 0 ≤ x₀.idealEffect) (ht : t₀ ≤ t)
    (hD : ∀ s ∈ Icc t₀ t, 0 ≤ D s) : 0 ≤ (evolve p x₀ t₀ D t).idealEffect :=
  relaxFlow_nonneg hk₂ hf₀ ht fun _ hs ↦
    mul_nonneg hk₆ (evolve_conc_nonneg hk₁ hk₇ hc₀ hs.1 fun u hu ↦ hD u ⟨hu.1, hu.2.trans hs.2⟩)

/-- When long-term tolerance is disabled (`k₄ = 0` or `k₃ = 0`) and `x₀.baselineEffect = E₀`,
the baseline effect remains identically equal to `E₀`. -/
theorem evolve_baselineEffect_eq_baseline₀ (p : SubstanceParams) (x₀ : SubstanceState)
    (t₀ : ℝ) (D : ℝ → ℝ) (t : ℝ)
    (hoff : p.k₄ = 0 ∨ p.k₃ = 0) (heb₀ : x₀.baselineEffect = p.baseline₀) :
    (evolve p x₀ t₀ D t).baselineEffect = p.baseline₀ := by
  rw [evolve_baselineEffect, heb₀]
  rcases hoff with hk₄ | hk₃ <;> simp [*, relaxFlow_const]

/-- Baseline equilibration when concentration memory is identically zero (`C_mem = 0`). -/
theorem evolve_baselineEffect_of_concMem_zero {D : ℝ → ℝ} (p : SubstanceParams)
    (x₀ : SubstanceState) (t₀ : ℝ) (hm : ∀ s, (evolve p x₀ t₀ D s).concMem = 0) :
    (∀ t, (evolve p x₀ t₀ D t).baselineEffect =
        p.baseline₀ + (x₀.baselineEffect - p.baseline₀) * Real.exp (-p.k₃ * (t - t₀))) ∧
      (0 < p.k₃ →
        Tendsto (fun t ↦ (evolve p x₀ t₀ D t).baselineEffect) atTop (𝓝 p.baseline₀)) := by
  have hformula : ∀ t, (evolve p x₀ t₀ D t).baselineEffect =
      p.baseline₀ + (x₀.baselineEffect - p.baseline₀) * Real.exp (-p.k₃ * (t - t₀)) := fun t ↦ by
    rw [evolve_baselineEffect]; simp_rw [hm, mul_zero, sub_zero]
    exact relaxFlow_const p.k₃ x₀.baselineEffect t₀ p.baseline₀ t
  refine ⟨hformula, fun hk₃ ↦ ?_⟩
  rw [show (fun t ↦ (evolve p x₀ t₀ D t).baselineEffect) =
      relaxFlow p.k₃ x₀.baselineEffect t₀ (fun _ ↦ p.baseline₀) from
      funext fun t ↦ by rw [hformula t, relaxFlow_const]]
  exact tendsto_relaxFlow_atTop hk₃ continuous_const.locallyIntegrable tendsto_const_nhds

/-- Baseline equilibration when concentration memory is constant (`C_mem = m`). -/
theorem evolve_baselineEffect_of_concMem_const {D : ℝ → ℝ} (p : SubstanceParams)
    (x₀ : SubstanceState) (t₀ m : ℝ) (hm : ∀ s, (evolve p x₀ t₀ D s).concMem = m) :
    (∀ t, (evolve p x₀ t₀ D t).baselineEffect =
        (p.baseline₀ - p.k₄ * m) +
          (x₀.baselineEffect - (p.baseline₀ - p.k₄ * m)) * Real.exp (-p.k₃ * (t - t₀))) ∧
      (0 < p.k₃ → Tendsto (fun t ↦ (evolve p x₀ t₀ D t).baselineEffect)
        atTop (𝓝 (p.baseline₀ - p.k₄ * m))) := by
  have hformula : ∀ t, (evolve p x₀ t₀ D t).baselineEffect =
      (p.baseline₀ - p.k₄ * m) +
        (x₀.baselineEffect - (p.baseline₀ - p.k₄ * m)) * Real.exp (-p.k₃ * (t - t₀)) := fun t ↦ by
    rw [evolve_baselineEffect]; simp_rw [hm]
    exact relaxFlow_const p.k₃ x₀.baselineEffect t₀ (p.baseline₀ - p.k₄ * m) t
  refine ⟨hformula, fun hk₃ ↦ ?_⟩
  rw [show (fun t ↦ (evolve p x₀ t₀ D t).baselineEffect) =
      relaxFlow p.k₃ x₀.baselineEffect t₀ (fun _ ↦ p.baseline₀ - p.k₄ * m) from
      funext fun t ↦ by rw [hformula t, relaxFlow_const]]
  exact tendsto_relaxFlow_atTop hk₃ continuous_const.locallyIntegrable tendsto_const_nhds

/-! ### 4. Concentration memory variation-of-constants integral and prefactor discrepancy -/

/-- Exact variation-of-constants integral for `C_mem(t)` when `x₀.concMem = 0` (`p.k₅`, not
`p.k₅⁻¹`). -/
theorem concMem_eq_mul_integral_of_init_zero (p : SubstanceParams) (x₀ : SubstanceState)
    (D : ℝ → ℝ) (t : ℝ) (hm₀ : x₀.concMem = 0) :
    (evolve p x₀ 0 D t).concMem =
      p.k₅ * ∫ s in (0 : ℝ)..t, Real.exp (-p.k₅ * (t - s)) * (evolve p x₀ 0 D s).conc := by
  rw [evolve_concMem, relaxFlow_apply, hm₀, mul_zero, zero_add]

/-- Total weight of the memory kernel $s \mapsto k_5 \exp(-k_5(t - s))$ over $[0, t]$. -/
theorem memory_kernel_integral_eq (k₅ t : ℝ) :
    k₅ * (∫ s in (0 : ℝ)..t, Real.exp (-k₅ * (t - s))) = 1 - Real.exp (-k₅ * t) := by
  have hc := relaxFlow_const k₅ 0 0 1 t; rw [relaxFlow_apply] at hc
  simp only [mul_zero, zero_add, mul_one, zero_sub, neg_one_mul, sub_zero] at hc; linarith

/-- As $t \to \infty$, $k_5 \int_0^t e^{-k_5(t-s)}\,ds \to 1$ for `k₅ > 0`. -/
theorem tendsto_memory_kernel_integral_atTop {k₅ : ℝ} (hk₅ : 0 < k₅) :
    Tendsto (fun t ↦ k₅ * ∫ s in (0 : ℝ)..t, Real.exp (-k₅ * (t - s))) atTop (𝓝 1) := by
  have heq : (fun t ↦ k₅ * ∫ s in (0 : ℝ)..t, Real.exp (-k₅ * (t - s))) =
      relaxFlow k₅ 0 0 (fun _ ↦ 1) := funext fun t ↦ by
    rw [memory_kernel_integral_eq, relaxFlow_const]; simp [sub_eq_add_neg]
  rw [heq]; exact tendsto_relaxFlow_atTop hk₅ continuous_const.locallyIntegrable tendsto_const_nhds

/-- Discrepancy of the unnumbered $k_5^{-1}$-prefactored integral formula when `x₀.concMem = 0`,
`k₅ > 0`, `k₅ ≠ 1`, and `C_mem(t) ≠ 0`. -/
theorem printed_concMem_integral_ne (p : SubstanceParams) (x₀ : SubstanceState)
    (D : ℝ → ℝ) (t : ℝ) (hm₀ : x₀.concMem = 0)
    (hk₅ : 0 < p.k₅) (hk₅_ne : p.k₅ ≠ 1) (hm_ne : (evolve p x₀ 0 D t).concMem ≠ 0) :
    p.k₅⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-p.k₅ * (t - s)) * (evolve p x₀ 0 D s).conc) =
        (p.k₅ ^ 2)⁻¹ * (evolve p x₀ 0 D t).concMem ∧
      p.k₅⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-p.k₅ * (t - s)) * (evolve p x₀ 0 D s).conc) ≠
        (evolve p x₀ 0 D t).concMem := by
  have hexact := concMem_eq_mul_integral_of_init_zero p x₀ D t hm₀
  have hne0 : p.k₅ ≠ 0 := hk₅.ne'
  have hrel :
      p.k₅⁻¹ * (∫ s in (0 : ℝ)..t, Real.exp (-p.k₅ * (t - s)) * (evolve p x₀ 0 D s).conc) =
        (p.k₅ ^ 2)⁻¹ * (evolve p x₀ 0 D t).concMem := by rw [hexact]; field_simp [hne0]
  refine ⟨hrel, ?_⟩
  rw [hrel]; intro heq
  have hsq : (p.k₅ ^ 2)⁻¹ = 1 := mul_right_cancel₀ hm_ne (by simpa using heq)
  rcases sq_eq_one_iff.mp (inv_eq_one.mp hsq) with h1 | hm1
  · exact hk₅_ne h1
  · linarith

/-! ### 5. Four tolerance regimes and calibrated parameter sets -/

/-- Regime with both long-term (`k₄ > 0`) and acute (`0 < cHalf < ⊤`) tolerance. -/
def HasBothTolerance (p : SubstanceParams) : Prop := 0 < p.k₄ ∧ 0 < p.cHalf ∧ p.cHalf < ⊤
/-- Regime with long-term tolerance only (`k₄ > 0`, `cHalf = ⊤`). -/
def HasLongTermOnly (p : SubstanceParams) : Prop := 0 < p.k₄ ∧ p.cHalf = ⊤
/-- Regime with acute tolerance only (`k₄ = 0`, `0 < cHalf < ⊤`). -/
def HasAcuteOnly (p : SubstanceParams) : Prop := p.k₄ = 0 ∧ 0 < p.cHalf ∧ p.cHalf < ⊤
/-- Regime with neither long-term nor acute tolerance (`k₄ = 0`, `cHalf = ⊤`). -/
def HasNoTolerance (p : SubstanceParams) : Prop := p.k₄ = 0 ∧ p.cHalf = ⊤

theorem hasBothTolerance_def (p : SubstanceParams) :
    HasBothTolerance p = (0 < p.k₄ ∧ 0 < p.cHalf ∧ p.cHalf < ⊤) := rfl
theorem hasLongTermOnly_def (p : SubstanceParams) :
    HasLongTermOnly p = (0 < p.k₄ ∧ p.cHalf = ⊤) := rfl
theorem hasAcuteOnly_def (p : SubstanceParams) :
    HasAcuteOnly p = (p.k₄ = 0 ∧ 0 < p.cHalf ∧ p.cHalf < ⊤) := rfl
theorem hasNoTolerance_def (p : SubstanceParams) :
    HasNoTolerance p = (p.k₄ = 0 ∧ p.cHalf = ⊤) := rfl

@[simp, grind =] theorem hasBothTolerance_iff (p : SubstanceParams) :
    HasBothTolerance p ↔ 0 < p.k₄ ∧ 0 < p.cHalf ∧ p.cHalf < ⊤ := Iff.rfl
@[simp, grind =] theorem hasLongTermOnly_iff (p : SubstanceParams) :
    HasLongTermOnly p ↔ 0 < p.k₄ ∧ p.cHalf = ⊤ := Iff.rfl
@[simp, grind =] theorem hasAcuteOnly_iff (p : SubstanceParams) :
    HasAcuteOnly p ↔ p.k₄ = 0 ∧ 0 < p.cHalf ∧ p.cHalf < ⊤ := Iff.rfl
@[simp, grind =] theorem hasNoTolerance_iff (p : SubstanceParams) :
    HasNoTolerance p ↔ p.k₄ = 0 ∧ p.cHalf = ⊤ := Iff.rfl

/-- Pairwise mutual exclusion of the four tolerance regimes. -/
theorem tolerance_regimes_pairwise_disjoint (p : SubstanceParams) :
    ¬(HasBothTolerance p ∧ HasLongTermOnly p) ∧ ¬(HasBothTolerance p ∧ HasAcuteOnly p) ∧
    ¬(HasBothTolerance p ∧ HasNoTolerance p) ∧ ¬(HasLongTermOnly p ∧ HasAcuteOnly p) ∧
    ¬(HasLongTermOnly p ∧ HasNoTolerance p) ∧ ¬(HasAcuteOnly p ∧ HasNoTolerance p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨_, _, hlt⟩, ⟨_, htop⟩⟩; exact hlt.ne htop
  · rintro ⟨⟨hkpos, _⟩, ⟨hk0, _⟩⟩; linarith
  · rintro ⟨⟨hkpos, _⟩, ⟨hk0, _⟩⟩; linarith
  · rintro ⟨⟨hkpos, _⟩, ⟨hk0, _⟩⟩; linarith
  · rintro ⟨⟨hkpos, _⟩, ⟨hk0, _⟩⟩; linarith
  · rintro ⟨⟨_, _, hlt⟩, ⟨_, htop⟩⟩; exact hlt.ne htop

/-- Exhaustiveness of the four tolerance regimes when `0 ≤ p.k₄` and `0 < p.cHalf`. -/
theorem tolerance_regimes_exhaustive {p : SubstanceParams} (hk₄ : 0 ≤ p.k₄) (hc : 0 < p.cHalf) :
    HasBothTolerance p ∨ HasLongTermOnly p ∨ HasAcuteOnly p ∨ HasNoTolerance p := by
  rcases eq_or_lt_of_le hk₄ with hk0 | hkpos <;>
    rcases eq_or_lt_of_le (le_top : p.cHalf ≤ ⊤) with htop | hlt
  · exact Or.inr (Or.inr (Or.inr ⟨hk0.symm, htop⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hk0.symm, hc, hlt⟩))
  · exact Or.inr (Or.inl ⟨hkpos, htop⟩)
  · exact Or.inl ⟨hkpos, hc, hlt⟩

/-- Number of minutes in a 24-hour day (`1440`), converting `1 / day` rates to `1 / min`. -/
def minutesPerDay : ℝ := 1440
theorem minutesPerDay_def : minutesPerDay = 1440 := rfl
@[simp, grind =] theorem minutesPerDay_eq : minutesPerDay = 1440 := rfl

/-- Calibrated nicotine parameter set in common time units of minutes (`1/day = 1/1440 min⁻¹`). -/
noncomputable def nicotineParams : SubstanceParams where
  baseline₀ := 60; k₁ := 0.014; k₂ := 0.08; k₃ := 0; k₄ := 0
  k₅ := 20 / minutesPerDay; k₆ := 1800; k₇ := 0.0175; cHalf := ENNReal.ofReal 0.005

@[simp, grind =] theorem nicotineParams_baseline₀ : nicotineParams.baseline₀ = 60 := rfl
@[simp, grind =] theorem nicotineParams_k₁ : nicotineParams.k₁ = 0.014 := rfl
@[simp, grind =] theorem nicotineParams_k₂ : nicotineParams.k₂ = 0.08 := rfl
@[simp, grind =] theorem nicotineParams_k₃ : nicotineParams.k₃ = 0 := rfl
@[simp, grind =] theorem nicotineParams_k₄ : nicotineParams.k₄ = 0 := rfl
@[simp, grind =] theorem nicotineParams_k₅ : nicotineParams.k₅ = 20 / 1440 := rfl
@[simp, grind =] theorem nicotineParams_k₆ : nicotineParams.k₆ = 1800 := rfl
@[simp, grind =] theorem nicotineParams_k₇ : nicotineParams.k₇ = 0.0175 := rfl
@[simp, grind =]
theorem nicotineParams_cHalf : nicotineParams.cHalf = ENNReal.ofReal 0.005 := rfl

/-- Calibrated caffeine parameter set in common time units of minutes (`1/day = 1/1440 min⁻¹`). -/
noncomputable def caffeineParams : SubstanceParams where
  baseline₀ := 0; k₁ := 0.002; k₂ := 0.1; k₃ := 0.5 / minutesPerDay; k₄ := 0.3
  k₅ := 0.5 / minutesPerDay; k₆ := 0.4; k₇ := 0.0125; cHalf := ⊤

@[simp, grind =] theorem caffeineParams_baseline₀ : caffeineParams.baseline₀ = 0 := rfl
@[simp, grind =] theorem caffeineParams_k₁ : caffeineParams.k₁ = 0.002 := rfl
@[simp, grind =] theorem caffeineParams_k₂ : caffeineParams.k₂ = 0.1 := rfl
@[simp, grind =] theorem caffeineParams_k₃ : caffeineParams.k₃ = 0.5 / 1440 := rfl
@[simp, grind =] theorem caffeineParams_k₄ : caffeineParams.k₄ = 0.3 := rfl
@[simp, grind =] theorem caffeineParams_k₅ : caffeineParams.k₅ = 0.5 / 1440 := rfl
@[simp, grind =] theorem caffeineParams_k₆ : caffeineParams.k₆ = 0.4 := rfl
@[simp, grind =] theorem caffeineParams_k₇ : caffeineParams.k₇ = 0.0125 := rfl
@[simp, grind =] theorem caffeineParams_cHalf : caffeineParams.cHalf = ⊤ := rfl

/-- Caffeine parameter set with long-term tolerance disabled (`k₄ = 0`). -/
noncomputable def caffeineNoToleranceParams : SubstanceParams := { caffeineParams with k₄ := 0 }

@[simp, grind =] theorem caffeineNoToleranceParams_baseline₀ :
    caffeineNoToleranceParams.baseline₀ = 0 := rfl
@[simp, grind =] theorem caffeineNoToleranceParams_k₁ :
    caffeineNoToleranceParams.k₁ = 0.002 := rfl
@[simp, grind =] theorem caffeineNoToleranceParams_k₂ :
    caffeineNoToleranceParams.k₂ = 0.1 := rfl
@[simp, grind =] theorem caffeineNoToleranceParams_k₃ :
    caffeineNoToleranceParams.k₃ = 0.5 / 1440 := rfl
@[simp, grind =] theorem caffeineNoToleranceParams_k₄ :
    caffeineNoToleranceParams.k₄ = 0 := rfl
@[simp, grind =] theorem caffeineNoToleranceParams_k₅ :
    caffeineNoToleranceParams.k₅ = 0.5 / 1440 := rfl
@[simp, grind =] theorem caffeineNoToleranceParams_k₆ :
    caffeineNoToleranceParams.k₆ = 0.4 := rfl
@[simp, grind =] theorem caffeineNoToleranceParams_k₇ :
    caffeineNoToleranceParams.k₇ = 0.0125 := rfl
@[simp, grind =] theorem caffeineNoToleranceParams_cHalf :
    caffeineNoToleranceParams.cHalf = ⊤ := rfl

/-- `nicotineParams` lies in the acute-tolerance-only regime `HasAcuteOnly`. -/
theorem hasAcuteOnly_nicotineParams : HasAcuteOnly nicotineParams :=
  ⟨rfl, ENNReal.ofReal_pos.mpr (by norm_num), ENNReal.ofReal_lt_top⟩

/-- `caffeineParams` lies in the long-term-tolerance-only regime `HasLongTermOnly`. -/
theorem hasLongTermOnly_caffeineParams : HasLongTermOnly caffeineParams :=
  ⟨by simp; norm_num, rfl⟩

/-- `caffeineNoToleranceParams` lies in the tolerance-free regime `HasNoTolerance`. -/
theorem hasNoTolerance_caffeineNoToleranceParams : HasNoTolerance caffeineNoToleranceParams :=
  ⟨rfl, rfl⟩

/-- Rate-scale separation `max(k₃, k₅) < min(k₁, k₂)` for `caffeineParams`. -/
theorem caffeineParams_slow_rates_lt_fast_rates :
    max caffeineParams.k₃ caffeineParams.k₅ < min caffeineParams.k₁ caffeineParams.k₂ := by
  simp only [caffeineParams_k₃, caffeineParams_k₅, caffeineParams_k₁, caffeineParams_k₂]; norm_num

/-- Concrete counterexample on `caffeineParams` under unit constant dosing `D = fun _ ↦ 1` from
`x₀ = 0` at `t = 1`, witnessing that the unnumbered $k_5^{-1}$-prefactored integral differs from
`(evolve caffeineParams 0 0 (fun _ ↦ 1) 1).concMem`. -/
theorem caffeineParams_printed_concMem_integral_ne :
    let D : ℝ → ℝ := fun _ ↦ 1
    caffeineParams.k₅⁻¹ *
        (∫ s in (0 : ℝ)..1,
          Real.exp (-caffeineParams.k₅ * (1 - s)) *
            (evolve caffeineParams 0 0 D s).conc) ≠
      (evolve caffeineParams 0 0 D 1).concMem := by
  intro D
  have hconc_eq : ∀ s, (evolve caffeineParams 0 0 D s).conc =
      caffeineParams.k₇ * (1 - Real.exp (-caffeineParams.k₁ * s)) := fun s ↦ by
    rw [evolve_conc]
    have hc := relaxFlow_const caffeineParams.k₁ 0 0 (caffeineParams.k₇ * 1) s
    simp only [D, mul_one, zero_conc, sub_zero, zero_sub] at hc ⊢; linarith
  have hc_min : 0 < (evolve caffeineParams 0 0 D (1 / 2)).conc := by
    rw [hconc_eq, caffeineParams_k₇, caffeineParams_k₁]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : -0.002 * (1 / 2 : ℝ) < 0)]
  have hc_mono : ∀ s ∈ Ioo (1 / 2 : ℝ) 1,
      (evolve caffeineParams 0 0 D (1 / 2)).conc ≤ (evolve caffeineParams 0 0 D s).conc := by
    intro s hs; rw [hconc_eq (1 / 2), hconc_eq s, caffeineParams_k₇, caffeineParams_k₁]
    linarith [Real.exp_le_exp.mpr (by linarith [hs.1] : -0.002 * s ≤ -0.002 * (1 / 2 : ℝ))]
  have hc_cont : Continuous (fun s ↦ (evolve caffeineParams 0 0 D s).conc) :=
    continuous_evolve_conc (D := D) caffeineParams 0 0 continuous_const.locallyIntegrable
  have hm_pos : 0 < (evolve caffeineParams 0 0 D 1).concMem := by
    rw [evolve_concMem]
    exact relaxFlow_pos_of_pos_on_subinterval (a := 1 / 2) (b := 1)
      (by simp; norm_num) (by simp) (by norm_num) (by norm_num) le_rfl
      hc_cont.locallyIntegrable
      (fun s hs ↦ evolve_conc_nonneg (by simp; norm_num) (by simp; norm_num)
        (by simp) hs.1 (fun _ _ ↦ by simp [D]))
      ⟨(evolve caffeineParams 0 0 D (1 / 2)).conc, hc_min, hc_mono⟩
  exact (printed_concMem_integral_ne caffeineParams 0 D 1 rfl
    (by simp; norm_num) (by simp; norm_num) hm_pos.ne').2

end Papers.arxiv_2403_10709
