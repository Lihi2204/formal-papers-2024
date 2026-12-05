module

/- Source paper attribution (adapted work):
   Title: An anisotropic traffic flow model with look-ahead effect for mixed autonomy traffic
   Creators: Shouwei Hui, Michael Zhang
   Source: arXiv:2407.20554 (2024-07-30), https://arxiv.org/abs/2407.20554
   Copyright: Copyright © 2024 Shouwei Hui, Michael Zhang
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2407_20554.MacroscopicModels
public import Papers.arxiv_2407_20554.NumericalScheme

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Multi-Class Mixed Autonomy ARZ Model with CAV Look-Ahead Effect

Formalization of the two-class HDV/CAV non-equilibrium look-ahead ARZ system `\eqref{multiARZ}`
from Section 4 (`\label{sec34}`, lines 238–255) and its finite-volume HLL + semi-implicit
discretization from Section 5 (line 267) in Shouwei Hui and Michael Zhang,
*An anisotropic traffic flow model with look-ahead effect for mixed autonomy traffic*
(`arXiv:2407.20554`, `draftTRR.tex`).

## Main declarations

- **Classical multi-class PDE (`\eqref{multiARZ}`, lines 241–250)**:
  `IsClassicalMultiClassLookAheadARZ`,
  `IsPrintedMultiClassLookAheadARZ`,
  `isClassicalMultiClassLookAheadARZ_const`,
  `isClassicalMultiClassLookAheadARZ_to_lookAheadARZ`,
  `isClassicalMultiClassLookAheadARZ_to_arz`,
  `hasDerivAt_multiClassTotalDensity_continuity`,
  `hasDerivAt_multiClassConservativeFlux`,
  `multiClassPeriodicMass_const`,
  `multiClassLookAheadAvgXT_periodic_const`.
- **Erratum 4 relaxation-sign disproof (`\eqref{multiARZ}`, lines 245 & 247)**:
  `errata_printedMultiClassARZ_uniform_blowup`,
  `repairedMultiClassARZ_uniform_relaxation`.
- **Multi-class finite-volume HLL scheme (Section 5, line 267) & mixed-profile invariance**:
  `multiClassHLLStepDensity`,
  `multiClassHLLStepFlux`,
  `sum_Icc_multiClassHLLStepDensity_periodic`,
  `multiClassFullStep_equilibrium`,
  `multiClass_sec5_even_segregated_mass_eq`,
  `multiClassFullStep_sec5_equilibrium`.

## Source correspondence

Anchored to `draftTRR.tex`:
- Section 4 (`\label{sec34}`, lines 238–255): `\eqref{multiARZ}`
  (`IsClassicalMultiClassLookAheadARZ`), single-class reductions (`ρ^h ≡ 0` to `\eqref{modARZ}`,
  `ρ^c ≡ 0` to `\eqref{arz}`), total-density conservation, ring-road invariance of `ρ^*`, and
  conservative flux balance laws for `q^h = ρ^h (v^h + h(ρ^s))`, `q^c = ρ^c (v^c + h(ρ^s))`.
- Section 5 (line 267 & Subsections 5.2.1–5.2.2, lines 363–498): two-class finite-volume HLL +
  semi-implicit update (`multiClassHLLStepDensity`, `multiClassHLLStepFlux`), periodic mass
  conservation for both classes, uniform mixed equilibrium preservation, and comparison of even vs
  segregated CAV ring mass at `r ∈ {0.1, 0.2, 0.4}`.

## Formalization Notes

One statement discrepancy in Section 4, Eq. `\eqref{multiARZ}` (lines 245 & 247) of
`draftTRR.tex` is formalized with compiling counterexamples and a
repaired formulation:
- Both momentum equations print the inverted relaxation terms `(v^h - V(ρ^s)) / τ` and
  `(v^c - V(ρ^*)) / τ` instead of `(V(ρ^s) - v^h) / τ` and `(V(ρ^*) - v^c) / τ`.
  `errata_printedMultiClassARZ_uniform_blowup` constructs an exact spatially uniform solution of
  `IsPrintedMultiClassLookAheadARZ` whose HDV and CAV speeds diverge exponentially away from
  equilibrium for all `t > 0`, while `repairedMultiClassARZ_uniform_relaxation` proves strict
  exponential decay under the consistent sign.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_20554

open Filter MeasureTheory Set Topology
open scoped Interval
open NumericalAnalysis.FiniteVolume

/-! ### 1. Classical Multi-Class Mixed Autonomy PDE System (`\eqref{multiARZ}`) -/

section MultiClassPDE

/-- Classical solution of the repaired two-class HDV/CAV look-ahead ARZ system `\eqref{multiARZ}`
(lines 241–250) on `I × Ω` with `τ ≠ 0` and `L_D ≠ 0`:
`ρ^s = ρ^h + ρ^c`, `ρ^* = lookAheadAvgXT L_D ρ^s`,
`∂_t ρ^h + ∂_x (ρ^h v^h) = 0`,
`∂_t (v^h + h(ρ^s)) + v^h ∂_x (v^h + h(ρ^s)) = (V(ρ^s) - v^h) / τ`,
`∂_t ρ^c + ∂_x (ρ^c v^c) = 0`,
`∂_t (v^c + h(ρ^s)) + v^c ∂_x (v^c + h(ρ^s)) = (V(ρ^*) - v^c) / τ`. -/
def IsClassicalMultiClassLookAheadARZ (h V : ℝ → ℝ) (τ LD : ℝ) (I Ω : Set ℝ)
    (ρh vh ρc vc : ℝ × ℝ → ℝ) : Prop :=
  τ ≠ 0 ∧ LD ≠ 0 ∧
  let ρs : ℝ × ℝ → ℝ := fun p ↦ ρh p + ρc p
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ ρh (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ ρh (t, y) * vh (t, y)) x ∧
    DifferentiableAt ℝ (fun s ↦ vh (s, x) + h (ρs (s, x))) t ∧
    DifferentiableAt ℝ (fun y ↦ vh (t, y) + h (ρs (t, y))) x ∧
    DifferentiableAt ℝ (fun s ↦ ρc (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ ρc (t, y) * vc (t, y)) x ∧
    DifferentiableAt ℝ (fun s ↦ vc (s, x) + h (ρs (s, x))) t ∧
    DifferentiableAt ℝ (fun y ↦ vc (t, y) + h (ρs (t, y))) x ∧
    deriv (fun s ↦ ρh (s, x)) t + deriv (fun y ↦ ρh (t, y) * vh (t, y)) x = 0 ∧
    deriv (fun s ↦ vh (s, x) + h (ρs (s, x))) t +
      vh (t, x) * deriv (fun y ↦ vh (t, y) + h (ρs (t, y))) x =
        (V (ρs (t, x)) - vh (t, x)) / τ ∧
    deriv (fun s ↦ ρc (s, x)) t + deriv (fun y ↦ ρc (t, y) * vc (t, y)) x = 0 ∧
    deriv (fun s ↦ vc (s, x) + h (ρs (s, x))) t +
      vc (t, x) * deriv (fun y ↦ vc (t, y) + h (ρs (t, y))) x =
        (V (lookAheadAvgXT LD ρs t x) - vc (t, x)) / τ

/-- Printed two-class PDE `\eqref{multiARZ}` (lines 244–248) with the printed momentum
relaxation RHS signs `(v^h - V(ρ^s)) / τ` and `(v^c - V(ρ^*)) / τ`. -/
def IsPrintedMultiClassLookAheadARZ (h V : ℝ → ℝ) (τ LD : ℝ) (I Ω : Set ℝ)
    (ρh vh ρc vc : ℝ × ℝ → ℝ) : Prop :=
  τ ≠ 0 ∧ LD ≠ 0 ∧
  let ρs : ℝ × ℝ → ℝ := fun p ↦ ρh p + ρc p
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ ρh (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ ρh (t, y) * vh (t, y)) x ∧
    DifferentiableAt ℝ (fun s ↦ vh (s, x) + h (ρs (s, x))) t ∧
    DifferentiableAt ℝ (fun y ↦ vh (t, y) + h (ρs (t, y))) x ∧
    DifferentiableAt ℝ (fun s ↦ ρc (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ ρc (t, y) * vc (t, y)) x ∧
    DifferentiableAt ℝ (fun s ↦ vc (s, x) + h (ρs (s, x))) t ∧
    DifferentiableAt ℝ (fun y ↦ vc (t, y) + h (ρs (t, y))) x ∧
    deriv (fun s ↦ ρh (s, x)) t + deriv (fun y ↦ ρh (t, y) * vh (t, y)) x = 0 ∧
    deriv (fun s ↦ vh (s, x) + h (ρs (s, x))) t +
      vh (t, x) * deriv (fun y ↦ vh (t, y) + h (ρs (t, y))) x =
        (vh (t, x) - V (ρs (t, x))) / τ ∧
    deriv (fun s ↦ ρc (s, x)) t + deriv (fun y ↦ ρc (t, y) * vc (t, y)) x = 0 ∧
    deriv (fun s ↦ vc (s, x) + h (ρs (s, x))) t +
      vc (t, x) * deriv (fun y ↦ vc (t, y) + h (ρs (t, y))) x =
        (vc (t, x) - V (lookAheadAvgXT LD ρs t x)) / τ

/-- Uniform steady-state mixed-flow equilibrium `(ρh₀, V(ρh₀ + ρc₀), ρc₀, V(ρh₀ + ρc₀))`
solves `IsClassicalMultiClassLookAheadARZ` on `ℝ × ℝ` whenever `τ ≠ 0` and `L_D ≠ 0`. -/
theorem isClassicalMultiClassLookAheadARZ_const (h V : ℝ → ℝ) {τ LD : ℝ} (hτ : τ ≠ 0)
    (hLD : LD ≠ 0) (ρh₀ ρc₀ : ℝ) :
    IsClassicalMultiClassLookAheadARZ h V τ LD univ univ
      (fun _ ↦ ρh₀) (fun _ ↦ V (ρh₀ + ρc₀)) (fun _ ↦ ρc₀) (fun _ ↦ V (ρh₀ + ρc₀)) := by
  refine ⟨hτ, hLD, fun t _ x _ ↦ ?_⟩
  refine ⟨differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    differentiableAt_const _, differentiableAt_const _, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp [lookAheadAvgXT_const hLD]

/-- **Single-class CAV reduction (`ρ^h ≡ 0`)**: when the HDV density vanishes identically,
the CAV component `(ρ^c, v^c)` of any solution of `IsClassicalMultiClassLookAheadARZ` satisfies
the single-class look-ahead ARZ PDE `IsClassicalLookAheadARZ`. -/
theorem isClassicalMultiClassLookAheadARZ_to_lookAheadARZ {h V : ℝ → ℝ} {τ LD : ℝ}
    {I Ω : Set ℝ} {vh ρc vc : ℝ × ℝ → ℝ}
    (hsol : IsClassicalMultiClassLookAheadARZ h V τ LD I Ω (fun _ ↦ 0) vh ρc vc) :
    IsClassicalLookAheadARZ h V τ LD I Ω ρc vc := by
  refine ⟨hsol.1, hsol.2.1, fun t ht x hx ↦ ?_⟩
  obtain ⟨_, _, _, _, hct, hcvx, hwt, hwx, _, _, hmass, hmom⟩ := hsol.2.2 t ht x hx
  have hwt' : DifferentiableAt ℝ (fun s ↦ vc (s, x) + h (ρc (s, x))) t := by
    simpa [zero_add] using hwt
  have hwx' : DifferentiableAt ℝ (fun y ↦ vc (t, y) + h (ρc (t, y))) x := by
    simpa [zero_add] using hwx
  have hmom' : repairedLookAheadMomentumResidual h V τ LD ρc vc t x = 0 := by
    rw [repairedLookAheadMomentumResidual_def, repairedLookAheadRelaxation_apply]
    have hmom_s : deriv (fun s ↦ vc (s, x) + h (ρc (s, x))) t +
        vc (t, x) * deriv (fun y ↦ vc (t, y) + h (ρc (t, y))) x =
          (V (lookAheadAvgXT LD ρc t x) - vc (t, x)) / τ := by
      simpa [zero_add] using hmom
    linarith
  exact ⟨hct, hcvx, hwt', hwx', hmass, hmom'⟩

/-- **Single-class HDV reduction (`ρ^c ≡ 0`)**: when the CAV density vanishes identically,
the HDV component `(ρ^h, v^h)` of any solution of `IsClassicalMultiClassLookAheadARZ` satisfies
the classical local ARZ PDE `IsClassicalARZ`. -/
theorem isClassicalMultiClassLookAheadARZ_to_arz {h V : ℝ → ℝ} {τ LD : ℝ}
    {I Ω : Set ℝ} {ρh vh vc : ℝ × ℝ → ℝ}
    (hsol : IsClassicalMultiClassLookAheadARZ h V τ LD I Ω ρh vh (fun _ ↦ 0) vc) :
    IsClassicalARZ h V τ I Ω ρh vh := by
  refine ⟨hsol.1, fun t ht x hx ↦ ?_⟩
  obtain ⟨hht, hhvx, hwt, hwx, _, _, _, _, hmass, hmom, _, _⟩ := hsol.2.2 t ht x hx
  have hwt' : DifferentiableAt ℝ (fun s ↦ vh (s, x) + h (ρh (s, x))) t := by
    simpa [add_zero] using hwt
  have hwx' : DifferentiableAt ℝ (fun y ↦ vh (t, y) + h (ρh (t, y))) x := by
    simpa [add_zero] using hwx
  have hmom' : deriv (fun s ↦ vh (s, x) + h (ρh (s, x))) t +
      vh (t, x) * deriv (fun y ↦ vh (t, y) + h (ρh (t, y))) x =
        (V (ρh (t, x)) - vh (t, x)) / τ := by
    simpa [add_zero] using hmom
  exact ⟨hht, hhvx, hwt', hwx', hmass, hmom'⟩

/-- Total density continuity equation for `IsClassicalMultiClassLookAheadARZ`:
`∂_t (ρ^h + ρ^c) + ∂_x (ρ^h v^h + ρ^c v^c) = 0`. -/
theorem hasDerivAt_multiClassTotalDensity_continuity {h V : ℝ → ℝ} {τ LD : ℝ}
    {I Ω : Set ℝ} {ρh vh ρc vc : ℝ × ℝ → ℝ}
    (hsol : IsClassicalMultiClassLookAheadARZ h V τ LD I Ω ρh vh ρc vc)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω) :
    DifferentiableAt ℝ (fun s ↦ ρh (s, x) + ρc (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ ρh (t, y) * vh (t, y) + ρc (t, y) * vc (t, y)) x ∧
    deriv (fun s ↦ ρh (s, x) + ρc (s, x)) t +
      deriv (fun y ↦ ρh (t, y) * vh (t, y) + ρc (t, y) * vc (t, y)) x = 0 := by
  obtain ⟨hht, hhx, _, _, hct, hcx, _, _, hhmass, _, hcmass, _⟩ := hsol.2.2 t ht x hx
  have hdt : HasDerivAt (fun s ↦ ρh (s, x) + ρc (s, x))
      (deriv (fun s ↦ ρh (s, x)) t + deriv (fun s ↦ ρc (s, x)) t) t :=
    hht.hasDerivAt.fun_add hct.hasDerivAt
  have hdx : HasDerivAt (fun y ↦ ρh (t, y) * vh (t, y) + ρc (t, y) * vc (t, y))
      (deriv (fun y ↦ ρh (t, y) * vh (t, y)) x + deriv (fun y ↦ ρc (t, y) * vc (t, y)) x) x :=
    hhx.hasDerivAt.fun_add hcx.hasDerivAt
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, ?_⟩
  rw [hdt.deriv, hdx.deriv]
  linarith

/-- Conservative flux balance laws for both classes in `IsClassicalMultiClassLookAheadARZ` with
shared total density pressure `h(ρ^s)`:
- `q^h = ρ^h (v^h + h(ρ^s))` satisfies `∂_t q^h + ∂_x (q^h v^h) = ρ^h (V(ρ^s) - v^h) / τ`,
- `q^c = ρ^c (v^c + h(ρ^s))` satisfies `∂_t q^c + ∂_x (q^c v^c) = ρ^c (V(ρ^*) - v^c) / τ`. -/
theorem hasDerivAt_multiClassConservativeFlux {h V : ℝ → ℝ} {τ LD : ℝ}
    {I Ω : Set ℝ} {ρh vh ρc vc : ℝ × ℝ → ℝ}
    (hsol : IsClassicalMultiClassLookAheadARZ h V τ LD I Ω ρh vh ρc vc)
    {t x : ℝ} (ht : t ∈ I) (hx : x ∈ Ω)
    (hρhx : DifferentiableAt ℝ (fun y ↦ ρh (t, y)) x)
    (hvhx : DifferentiableAt ℝ (fun y ↦ vh (t, y)) x)
    (hρcx : DifferentiableAt ℝ (fun y ↦ ρc (t, y)) x)
    (hvcx : DifferentiableAt ℝ (fun y ↦ vc (t, y)) x) :
    let ρs : ℝ × ℝ → ℝ := fun p ↦ ρh p + ρc p
    let qh : ℝ × ℝ → ℝ := fun p ↦ ρh p * (vh p + h (ρs p))
    let qc : ℝ × ℝ → ℝ := fun p ↦ ρc p * (vc p + h (ρs p))
    DifferentiableAt ℝ (fun s ↦ qh (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ qh (t, y) * vh (t, y)) x ∧
    deriv (fun s ↦ qh (s, x)) t + deriv (fun y ↦ qh (t, y) * vh (t, y)) x =
      ρh (t, x) * ((V (ρs (t, x)) - vh (t, x)) / τ) ∧
    DifferentiableAt ℝ (fun s ↦ qc (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ qc (t, y) * vc (t, y)) x ∧
    deriv (fun s ↦ qc (s, x)) t + deriv (fun y ↦ qc (t, y) * vc (t, y)) x =
      ρc (t, x) * ((V (lookAheadAvgXT LD ρs t x) - vc (t, x)) / τ) := by
  intro ρs qh qc
  obtain ⟨hht, hhvx, hwt, hwx, hct, hcvx, hct_w, hcx_w, hhmass, hhmom, hcmass, hcmom⟩ :=
    hsol.2.2 t ht x hx
  let wh : ℝ × ℝ → ℝ := fun p ↦ vh p + h (ρs p)
  let wc : ℝ × ℝ → ℝ := fun p ↦ vc p + h (ρs p)
  have hqht : HasDerivAt (fun s ↦ qh (s, x))
      (deriv (fun s ↦ ρh (s, x)) t * wh (t, x) + ρh (t, x) * deriv (fun s ↦ wh (s, x)) t) t :=
    (hht.hasDerivAt.fun_mul hwt.hasDerivAt).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hρhvhx : HasDerivAt (fun y ↦ ρh (t, y) * vh (t, y))
      (deriv (fun y ↦ ρh (t, y)) x * vh (t, x) + ρh (t, x) * deriv (fun y ↦ vh (t, y)) x) x :=
    hρhx.hasDerivAt.fun_mul hvhx.hasDerivAt
  have hqhx : HasDerivAt (fun y ↦ qh (t, y) * vh (t, y))
      (deriv (fun y ↦ ρh (t, y) * vh (t, y)) x * wh (t, x) +
        (ρh (t, x) * vh (t, x)) * deriv (fun y ↦ wh (t, y)) x) x := by
    have hprod := hρhvhx.fun_mul hwx.hasDerivAt
    refine (hprod.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    · rw [hρhvhx.deriv]
    · dsimp [qh, wh]
      ring
  have hqct : HasDerivAt (fun s ↦ qc (s, x))
      (deriv (fun s ↦ ρc (s, x)) t * wc (t, x) + ρc (t, x) * deriv (fun s ↦ wc (s, x)) t) t :=
    (hct.hasDerivAt.fun_mul hct_w.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hρcvcx : HasDerivAt (fun y ↦ ρc (t, y) * vc (t, y))
      (deriv (fun y ↦ ρc (t, y)) x * vc (t, x) + ρc (t, x) * deriv (fun y ↦ vc (t, y)) x) x :=
    hρcx.hasDerivAt.fun_mul hvcx.hasDerivAt
  have hqcx : HasDerivAt (fun y ↦ qc (t, y) * vc (t, y))
      (deriv (fun y ↦ ρc (t, y) * vc (t, y)) x * wc (t, x) +
        (ρc (t, x) * vc (t, x)) * deriv (fun y ↦ wc (t, y)) x) x := by
    have hprod := hρcvcx.fun_mul hcx_w.hasDerivAt
    refine (hprod.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    · rw [hρcvcx.deriv]
    · dsimp [qc, wc]
      ring
  refine ⟨hqht.differentiableAt, hqhx.differentiableAt, ?_,
    hqct.differentiableAt, hqcx.differentiableAt, ?_⟩
  · rw [hqht.deriv, hqhx.deriv]
    calc deriv (fun s ↦ ρh (s, x)) t * wh (t, x) + ρh (t, x) * deriv (fun s ↦ wh (s, x)) t +
          (deriv (fun y ↦ ρh (t, y) * vh (t, y)) x * wh (t, x) +
            ρh (t, x) * vh (t, x) * deriv (fun y ↦ wh (t, y)) x)
        = (deriv (fun s ↦ ρh (s, x)) t + deriv (fun y ↦ ρh (t, y) * vh (t, y)) x) * wh (t, x) +
            ρh (t, x) * (deriv (fun s ↦ wh (s, x)) t +
              vh (t, x) * deriv (fun y ↦ wh (t, y)) x) := by ring
      _ = 0 * wh (t, x) + ρh (t, x) * ((V (ρs (t, x)) - vh (t, x)) / τ) := by
          rw [hhmass]
          congr 2
      _ = ρh (t, x) * ((V (ρs (t, x)) - vh (t, x)) / τ) := by ring
  · rw [hqct.deriv, hqcx.deriv]
    calc deriv (fun s ↦ ρc (s, x)) t * wc (t, x) + ρc (t, x) * deriv (fun s ↦ wc (s, x)) t +
          (deriv (fun y ↦ ρc (t, y) * vc (t, y)) x * wc (t, x) +
            ρc (t, x) * vc (t, x) * deriv (fun y ↦ wc (t, y)) x)
        = (deriv (fun s ↦ ρc (s, x)) t + deriv (fun y ↦ ρc (t, y) * vc (t, y)) x) * wc (t, x) +
            ρc (t, x) * (deriv (fun s ↦ wc (s, x)) t +
              vc (t, x) * deriv (fun y ↦ wc (t, y)) x) := by ring
      _ = 0 * wc (t, x) + ρc (t, x) * ((V (lookAheadAvgXT LD ρs t x) - vc (t, x)) / τ) := by
          rw [hcmass]
          congr 2
      _ = ρc (t, x) * ((V (lookAheadAvgXT LD ρs t x) - vc (t, x)) / τ) := by ring

/-- Separate periodic mass conservation for HDVs, CAVs, and total traffic density on a ring road
of length `L > 0` for any `L`-periodic `C¹` solution of `IsClassicalMultiClassLookAheadARZ`. -/
theorem multiClassPeriodicMass_const {h V : ℝ → ℝ} {τ LD L : ℝ} {I : Set ℝ}
    {ρh vh ρc vc : ℝ × ℝ → ℝ}
    (hI : Convex ℝ I) (hL : 0 < L)
    (hρh_cont : ContinuousOn ρh (I ×ˢ uIcc 0 L))
    (hρht_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun s ↦ ρh (s, q.2)) q.1)
      (I ×ˢ uIcc 0 L))
    (hρc_cont : ContinuousOn ρc (I ×ˢ uIcc 0 L))
    (hρct_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun s ↦ ρc (s, q.2)) q.1)
      (I ×ˢ uIcc 0 L))
    (hsol : IsClassicalMultiClassLookAheadARZ h V τ LD I (uIcc 0 L) ρh vh ρc vc)
    (hρh_per : ∀ t ∈ I, ρh (t, L) = ρh (t, 0))
    (hvh_per : ∀ t ∈ I, vh (t, L) = vh (t, 0))
    (hρc_per : ∀ t ∈ I, ρc (t, L) = ρc (t, 0))
    (hvc_per : ∀ t ∈ I, vc (t, L) = vc (t, 0))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    TauCeti.PDE.periodicMass 0 L (fun x ↦ ρh (t₁, x)) =
        TauCeti.PDE.periodicMass 0 L (fun x ↦ ρh (t₂, x)) ∧
      TauCeti.PDE.periodicMass 0 L (fun x ↦ ρc (t₁, x)) =
        TauCeti.PDE.periodicMass 0 L (fun x ↦ ρc (t₂, x)) ∧
      TauCeti.PDE.periodicMass 0 L (fun x ↦ ρh (t₁, x) + ρc (t₁, x)) =
        TauCeti.PDE.periodicMass 0 L (fun x ↦ ρh (t₂, x) + ρc (t₂, x)) := by
  have hhcont : ∀ t ∈ I, ∀ x ∈ uIcc 0 L,
      DifferentiableAt ℝ (fun s ↦ ρh (s, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ ρh (t, y) * vh (t, y)) x ∧
      deriv (fun s ↦ ρh (s, x)) t +
        deriv (fun y ↦ ρh (t, y) * vh (t, y)) x = 0 := fun t ht x hx ↦ by
    obtain ⟨h1, h2, _, _, _, _, _, _, h9, _⟩ := hsol.2.2 t ht x hx
    exact ⟨h1, h2, h9⟩
  have hccont : ∀ t ∈ I, ∀ x ∈ uIcc 0 L,
      DifferentiableAt ℝ (fun s ↦ ρc (s, x)) t ∧
      DifferentiableAt ℝ (fun y ↦ ρc (t, y) * vc (t, y)) x ∧
      deriv (fun s ↦ ρc (s, x)) t +
        deriv (fun y ↦ ρc (t, y) * vc (t, y)) x = 0 := fun t ht x hx ↦ by
    obtain ⟨_, _, _, _, h5, h6, _, _, _, _, h11, _⟩ := hsol.2.2 t ht x hx
    exact ⟨h5, h6, h11⟩
  have hmh := periodicMass_const_of_continuity hI hL hρh_cont hρht_cont hhcont
    hρh_per hvh_per ht₁ ht₂
  have hmc := periodicMass_const_of_continuity hI hL hρc_cont hρct_cont hccont
    hρc_per hvc_per ht₁ ht₂
  have hadd : ∀ t ∈ I, TauCeti.PDE.periodicMass 0 L (fun x ↦ ρh (t, x) + ρc (t, x)) =
      TauCeti.PDE.periodicMass 0 L (fun x ↦ ρh (t, x)) +
        TauCeti.PDE.periodicMass 0 L (fun x ↦ ρc (t, x)) := by
    intro t ht
    have hih : IntervalIntegrable (fun x ↦ ρh (t, x)) volume 0 L :=
      (hρh_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩)
        |>.intervalIntegrable
    have hic : IntervalIntegrable (fun x ↦ ρc (t, x)) volume 0 L :=
      (hρc_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨ht, hx⟩)
        |>.intervalIntegrable
    rw [TauCeti.PDE.periodicMass_def, TauCeti.PDE.periodicMass_def, TauCeti.PDE.periodicMass_def,
      zero_add, intervalIntegral.integral_add hih hic]
  refine ⟨hmh, hmc, ?_⟩
  rw [hadd t₁ ht₁, hadd t₂ ht₂, hmh, hmc]

/-- **Full-observation ring-road invariance for `\eqref{multiARZ}` (`L_D = L`)**:
under `L`-periodic boundary conditions and full observation `L_D = L > 0`, the CAV look-ahead
density `ρ^*(t, x)` is independent of both `t ∈ I` and `x ∈ ℝ` and equals the conserved total
initial ring density mean `L⁻¹ * periodicMass 0 L (fun ξ ↦ ρh (t₀, ξ) + ρc (t₀, ξ))`. -/
theorem multiClassLookAheadAvgXT_periodic_const {h V : ℝ → ℝ} {τ L : ℝ} {I : Set ℝ}
    {ρh vh ρc vc : ℝ × ℝ → ℝ}
    (hI : Convex ℝ I) (hL : 0 < L)
    (hρh_cont : ContinuousOn ρh (I ×ˢ uIcc 0 L))
    (hρht_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun s ↦ ρh (s, q.2)) q.1)
      (I ×ˢ uIcc 0 L))
    (hρc_cont : ContinuousOn ρc (I ×ˢ uIcc 0 L))
    (hρct_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun s ↦ ρc (s, q.2)) q.1)
      (I ×ˢ uIcc 0 L))
    (hsol : IsClassicalMultiClassLookAheadARZ h V τ L I univ ρh vh ρc vc)
    (hρh_per : ∀ t ∈ I, Function.Periodic (fun x ↦ ρh (t, x)) L)
    (hvh_per : ∀ t ∈ I, vh (t, L) = vh (t, 0))
    (hρc_per : ∀ t ∈ I, Function.Periodic (fun x ↦ ρc (t, x)) L)
    (hvc_per : ∀ t ∈ I, vc (t, L) = vc (t, 0))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) (x : ℝ) :
    lookAheadAvgXT L (fun p ↦ ρh p + ρc p) t x =
      L⁻¹ * TauCeti.PDE.periodicMass 0 L (fun ξ ↦ ρh (t₀, ξ) + ρc (t₀, ξ)) := by
  have hmass := (multiClassPeriodicMass_const hI hL hρh_cont hρht_cont hρc_cont hρct_cont
    (⟨hsol.1, hsol.2.1, fun s hs y _ ↦ hsol.2.2 s hs y (mem_univ y)⟩)
    (fun s hs ↦ by simpa using hρh_per s hs 0) hvh_per
    (fun s hs ↦ by simpa using hρc_per s hs 0) hvc_per ht ht₀).2.2
  have hper_sum : Function.Periodic (fun ξ ↦ ρh (t, ξ) + ρc (t, ξ)) L := fun ξ ↦ by
    simp [hρh_per t ht ξ, hρc_per t ht ξ]
  rw [lookAheadAvgXT_def, lookAheadAvg_eq_ringMean_of_periodic L hper_sum x, hmass]

end MultiClassPDE

/-! ### 2. Erratum 4: Relaxation-Sign Divergence in `\eqref{multiARZ}` -/

section MultiClassErratum

/-- **Erratum 4 counterexample (`\eqref{multiARZ}`, lines 245 & 247)**:
for any uniform mixed densities `ρh₀, ρc₀` (`ρs₀ = ρh₀ + ρc₀`), `τ > 0`, `L_D ≠ 0`, and any
non-equilibrium initial speeds `vh₀ ≠ V(ρs₀)`, `vc₀ ≠ V(ρs₀)`, the exponentially growing velocities
`vh(t, x) = V(ρs₀) + (vh₀ - V(ρs₀)) * exp (t / τ)` and
`vc(t, x) = V(ρs₀) + (vc₀ - V(ρs₀)) * exp (t / τ)` solve the printed multi-class PDE
`IsPrintedMultiClassLookAheadARZ` everywhere on `ℝ × ℝ`, while both `|vh(t, x) - V(ρs₀)|` and
`|vc(t, x) - V(ρs₀)|` strictly exceed their initial equilibrium deviations for all `t > 0`. -/
theorem errata_printedMultiClassARZ_uniform_blowup (h V : ℝ → ℝ) {τ LD : ℝ} (hτ : 0 < τ)
    (hLD : LD ≠ 0) (ρh₀ ρc₀ vh₀ vc₀ : ℝ)
    (hvh₀ : vh₀ ≠ V (ρh₀ + ρc₀)) (hvc₀ : vc₀ ≠ V (ρh₀ + ρc₀)) :
    let ρh : ℝ × ℝ → ℝ := fun _ ↦ ρh₀
    let ρc : ℝ × ℝ → ℝ := fun _ ↦ ρc₀
    let vs₀ := V (ρh₀ + ρc₀)
    let vh : ℝ × ℝ → ℝ := fun p ↦ vs₀ + (vh₀ - vs₀) * Real.exp (p.1 / τ)
    let vc : ℝ × ℝ → ℝ := fun p ↦ vs₀ + (vc₀ - vs₀) * Real.exp (p.1 / τ)
    IsPrintedMultiClassLookAheadARZ h V τ LD univ univ ρh vh ρc vc ∧
      ∀ {t : ℝ}, 0 < t → ∀ x,
        |vh (t, x) - vs₀| > |vh₀ - vs₀| ∧ |vc (t, x) - vs₀| > |vc₀ - vs₀| := by
  intro ρh ρc vs₀ vh vc
  have hsol : IsPrintedMultiClassLookAheadARZ h V τ LD univ univ ρh vh ρc vc := by
    refine ⟨hτ.ne', hLD, fun t _ x _ ↦ ?_⟩
    have hvh_d : HasDerivAt (fun s ↦ vh (s, x) + h (ρh (s, x) + ρc (s, x)))
        ((vh₀ - vs₀) * (Real.exp (t / τ) * (1 / τ))) t := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / τ) (1 / τ) t := by
        simpa using (hasDerivAt_id t).div_const τ
      have hadd := ((hdiv.exp.const_mul (vh₀ - vs₀)).const_add vs₀).add_const (h (ρh₀ + ρc₀))
      refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    have hvc_d : HasDerivAt (fun s ↦ vc (s, x) + h (ρh (s, x) + ρc (s, x)))
        ((vc₀ - vs₀) * (Real.exp (t / τ) * (1 / τ))) t := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / τ) (1 / τ) t := by
        simpa using (hasDerivAt_id t).div_const τ
      have hadd := ((hdiv.exp.const_mul (vc₀ - vs₀)).const_add vs₀).add_const (h (ρh₀ + ρc₀))
      refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    refine ⟨by dsimp [ρh]; fun_prop, by dsimp [ρh]; fun_prop, hvh_d.differentiableAt,
      by dsimp [vh, ρh, ρc]; fun_prop, by dsimp [ρc]; fun_prop,
      by dsimp [ρc]; fun_prop, hvc_d.differentiableAt,
      by dsimp [vc, ρh, ρc]; fun_prop,
      by simp [ρh, vh], ?_, by simp [ρc, vc], ?_⟩
    · rw [hvh_d.deriv]
      simp [vh, ρh, ρc, vs₀]
      ring
    · dsimp [ρh, ρc]
      rw [hvc_d.deriv, lookAheadAvgXT_const hLD]
      simp [vc, vs₀]
      ring
  refine ⟨hsol, fun {t} ht x ↦ ?_⟩
  have hexp_gt : 1 < Real.exp (t / τ) := Real.one_lt_exp_iff.mpr (div_pos ht hτ)
  have hh_pos : 0 < |vh₀ - vs₀| := abs_pos.mpr (sub_ne_zero.mpr hvh₀)
  have hc_pos : 0 < |vc₀ - vs₀| := abs_pos.mpr (sub_ne_zero.mpr hvc₀)
  have hh_eq : |vh (t, x) - vs₀| = |vh₀ - vs₀| * Real.exp (t / τ) := by
    have hsub : vh (t, x) - vs₀ = (vh₀ - vs₀) * Real.exp (t / τ) := by simp [vh]
    rw [hsub, abs_mul, abs_of_pos (Real.exp_pos (t / τ))]
  have hc_eq : |vc (t, x) - vs₀| = |vc₀ - vs₀| * Real.exp (t / τ) := by
    have hsub : vc (t, x) - vs₀ = (vc₀ - vs₀) * Real.exp (t / τ) := by simp [vc]
    rw [hsub, abs_mul, abs_of_pos (Real.exp_pos (t / τ))]
  rw [hh_eq, hc_eq]
  exact ⟨by nlinarith, by nlinarith⟩

/-- **Repaired uniform mixed-flow relaxation (`IsClassicalMultiClassLookAheadARZ`)**:
under the consistent signs `(V(ρ^s) - v^h) / τ` and `(V(ρ^*) - v^c) / τ`, exponentially decaying
velocities `V(ρs₀) + (v₀ - V(ρs₀)) * exp (-t / τ)` solve `IsClassicalMultiClassLookAheadARZ`
everywhere and converge monotonically toward `V(ρs₀)` for all `t > 0`. -/
theorem repairedMultiClassARZ_uniform_relaxation (h V : ℝ → ℝ) {τ LD : ℝ} (hτ : 0 < τ)
    (hLD : LD ≠ 0) (ρh₀ ρc₀ vh₀ vc₀ : ℝ) :
    let ρh : ℝ × ℝ → ℝ := fun _ ↦ ρh₀
    let ρc : ℝ × ℝ → ℝ := fun _ ↦ ρc₀
    let vs₀ := V (ρh₀ + ρc₀)
    let vh : ℝ × ℝ → ℝ := fun p ↦ vs₀ + (vh₀ - vs₀) * Real.exp (-p.1 / τ)
    let vc : ℝ × ℝ → ℝ := fun p ↦ vs₀ + (vc₀ - vs₀) * Real.exp (-p.1 / τ)
    IsClassicalMultiClassLookAheadARZ h V τ LD univ univ ρh vh ρc vc ∧
      ∀ {t : ℝ}, 0 < t → ∀ x,
        (|vh (t, x) - vs₀| ≤ |vh₀ - vs₀| ∧ (vh₀ ≠ vs₀ → |vh (t, x) - vs₀| < |vh₀ - vs₀|)) ∧
        (|vc (t, x) - vs₀| ≤ |vc₀ - vs₀| ∧ (vc₀ ≠ vs₀ → |vc (t, x) - vs₀| < |vc₀ - vs₀|)) := by
  intro ρh ρc vs₀ vh vc
  have hsol : IsClassicalMultiClassLookAheadARZ h V τ LD univ univ ρh vh ρc vc := by
    refine ⟨hτ.ne', hLD, fun t _ x _ ↦ ?_⟩
    have hvh_d : HasDerivAt (fun s ↦ vh (s, x) + h (ρh (s, x) + ρc (s, x)))
        ((vh₀ - vs₀) * (Real.exp (-t / τ) * (-1 / τ))) t := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ -s / τ) (-1 / τ) t := by
        simpa using (hasDerivAt_id t).neg.div_const τ
      have hadd := ((hdiv.exp.const_mul (vh₀ - vs₀)).const_add vs₀).add_const (h (ρh₀ + ρc₀))
      refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    have hvc_d : HasDerivAt (fun s ↦ vc (s, x) + h (ρh (s, x) + ρc (s, x)))
        ((vc₀ - vs₀) * (Real.exp (-t / τ) * (-1 / τ))) t := by
      have hdiv : HasDerivAt (fun s : ℝ ↦ -s / τ) (-1 / τ) t := by
        simpa using (hasDerivAt_id t).neg.div_const τ
      have hadd := ((hdiv.exp.const_mul (vc₀ - vs₀)).const_add vs₀).add_const (h (ρh₀ + ρc₀))
      refine (hadd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    refine ⟨by dsimp [ρh]; fun_prop, by dsimp [ρh]; fun_prop, hvh_d.differentiableAt,
      by dsimp [vh, ρh, ρc]; fun_prop, by dsimp [ρc]; fun_prop,
      by dsimp [ρc]; fun_prop, hvc_d.differentiableAt,
      by dsimp [vc, ρh, ρc]; fun_prop,
      by simp [ρh, vh], ?_, by simp [ρc, vc], ?_⟩
    · rw [hvh_d.deriv]
      simp [vh, ρh, ρc, vs₀]
      ring
    · dsimp [ρh, ρc]
      rw [hvc_d.deriv, lookAheadAvgXT_const hLD]
      simp [vc, vs₀]
      ring
  refine ⟨hsol, fun {t} ht x ↦ ?_⟩
  have hexp_lt : Real.exp (-t / τ) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr ht) hτ)
  have hh_eq : |vh (t, x) - vs₀| = |vh₀ - vs₀| * Real.exp (-t / τ) := by
    have hsub : vh (t, x) - vs₀ = (vh₀ - vs₀) * Real.exp (-t / τ) := by simp [vh]
    rw [hsub, abs_mul, abs_of_pos (Real.exp_pos (-t / τ))]
  have hc_eq : |vc (t, x) - vs₀| = |vc₀ - vs₀| * Real.exp (-t / τ) := by
    have hsub : vc (t, x) - vs₀ = (vc₀ - vs₀) * Real.exp (-t / τ) := by simp [vc]
    rw [hsub, abs_mul, abs_of_pos (Real.exp_pos (-t / τ))]
  rw [hh_eq, hc_eq]
  exact ⟨⟨mul_le_of_le_one_right (abs_nonneg _) hexp_lt.le, fun hh ↦
      mul_lt_of_lt_one_right (abs_pos.mpr (sub_ne_zero.mpr hh)) hexp_lt⟩,
    ⟨mul_le_of_le_one_right (abs_nonneg _) hexp_lt.le, fun hc ↦
      mul_lt_of_lt_one_right (abs_pos.mpr (sub_ne_zero.mpr hc)) hexp_lt⟩⟩

end MultiClassErratum

/-! ### 3. Two-Class Finite-Volume HLL Scheme & Section 5 Mixed-Profile Properties -/

section MultiClassFiniteVolume

/-- Conservative density update for one vehicle class (`h` or `c`) in the coupled two-class HLL
scheme (Section 5, line 267), using `discreteDensityStep`. -/
def multiClassHLLStepDensity (dt dx : ℝ) (F U : ℤ → Fin 2 → ℝ) (i : ℤ) : ℝ :=
  discreteDensityStep dt dx F U i

/-- Semi-implicit conserved-flux update `q^k` for class `k ∈ {h, c}` using the shared total
updated density `ρsNext = ρh^{n+1} + ρc^{n+1}` in the shared pressure `h(ρs^{n+1})` and the
class-specific target density `ρTarget` (`ρs^{n+1}` for HDVs, `ρ^*` for CAVs). -/
def multiClassHLLStepFlux (dt dx τ : ℝ) (V h : ℝ → ℝ)
    (ρClassNext ρsNext qCur FqL FqR ρTarget : ℝ) : ℝ :=
  (qCur - (dt / dx) * (FqR - FqL) + (dt / τ) * (ρClassNext * (V ρTarget + h ρsNext))) /
    (1 + dt / τ)

/-- Exact discrete periodic mass conservation for HDVs, CAVs, and total density in the coupled
two-class finite-volume HLL scheme on periodic grid cells `[a, b]` (`a ≤ b`). -/
theorem sum_Icc_multiClassHLLStepDensity_periodic (dt dx : ℝ)
    (Fh Uh Fc Uc : ℤ → Fin 2 → ℝ) {a b : ℤ} (hab : a ≤ b)
    (hFh : Fh b = Fh (a - 1)) (hFc : Fc b = Fc (a - 1)) :
    ∑ i ∈ Finset.Icc a b, multiClassHLLStepDensity dt dx Fh Uh i =
        ∑ i ∈ Finset.Icc a b, (Uh i) 0 ∧
      ∑ i ∈ Finset.Icc a b, multiClassHLLStepDensity dt dx Fc Uc i =
        ∑ i ∈ Finset.Icc a b, (Uc i) 0 ∧
      ∑ i ∈ Finset.Icc a b,
          (multiClassHLLStepDensity dt dx Fh Uh i + multiClassHLLStepDensity dt dx Fc Uc i) =
        ∑ i ∈ Finset.Icc a b, ((Uh i) 0 + (Uc i) 0) := by
  have hmh := sum_Icc_discreteDensityStep_periodic dt dx Fh Uh hab hFh
  have hmc := sum_Icc_discreteDensityStep_periodic dt dx Fc Uc hab hFc
  refine ⟨hmh, hmc, ?_⟩
  dsimp [multiClassHLLStepDensity]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hmh, hmc]

/-- **Mixed-flow discrete equilibrium fixed point**:
for any uniform mixed densities `ρh₀, ρc₀` (`ρs₀ = ρh₀ + ρc₀`), shared equilibrium velocity
`v₀ = V(ρs₀)`, shared total pressure `h(ρs₀)`, and HLL physical fluxes built from the joint
pressure, the coupled two-class finite-volume step preserves `ρh₀, qh₀, ρc₀, qc₀` identically
at every cell `i`. -/
theorem multiClassFullStep_equilibrium {dt τ : ℝ} (hdt : 0 ≤ dt) (hτ : 0 < τ)
    (dx : ℝ) {N : ℕ} (hN : 0 < N) {sL sR : ℝ} (hs : sL < sR) (V h : ℝ → ℝ) (ρh₀ ρc₀ : ℝ) (i : ℤ) :
    let ρs₀ := ρh₀ + ρc₀
    let v₀ := V ρs₀
    let h₀ := h ρs₀
    let qh₀ := ρh₀ * (v₀ + h₀)
    let qc₀ := ρc₀ * (v₀ + h₀)
    let Uh : ℤ → Fin 2 → ℝ := fun _ ↦ ![ρh₀, qh₀]
    let Uc : ℤ → Fin 2 → ℝ := fun _ ↦ ![ρc₀, qc₀]
    let fh : Fin 2 → ℝ := ![ρh₀ * v₀, qh₀ * v₀]
    let fc : Fin 2 → ℝ := ![ρc₀ * v₀, qc₀ * v₀]
    let Fh : ℤ → Fin 2 → ℝ := fun j ↦ hllFlux sL sR (Uh j) (Uh (j + 1)) fh fh
    let Fc : ℤ → Fin 2 → ℝ := fun j ↦ hllFlux sL sR (Uc j) (Uc (j + 1)) fc fc
    let ρhNext := multiClassHLLStepDensity dt dx Fh Uh i
    let ρcNext := multiClassHLLStepDensity dt dx Fc Uc i
    let ρsNext := ρhNext + ρcNext
    let ρStar := discreteLookAhead N
      (fun j ↦ multiClassHLLStepDensity dt dx Fh Uh j + multiClassHLLStepDensity dt dx Fc Uc j) i
    ρhNext = ρh₀ ∧ ρcNext = ρc₀ ∧
      multiClassHLLStepFlux dt dx τ V h ρhNext ρsNext qh₀
        ((Fh (i - 1)) 1) ((Fh i) 1) ρsNext = qh₀ ∧
      multiClassHLLStepFlux dt dx τ V h ρcNext ρsNext qc₀
        ((Fc (i - 1)) 1) ((Fc i) 1) ρStar = qc₀ := by
  intro ρs₀ v₀ h₀ qh₀ qc₀ Uh Uc fh fc Fh Fc ρhNext ρcNext ρsNext ρStar
  have hFh_const : ∀ j, Fh j = fh := fun j ↦ hllFlux_self hs ![ρh₀, qh₀] fh
  have hFc_const : ∀ j, Fc j = fc := fun j ↦ hllFlux_self hs ![ρc₀, qc₀] fc
  have hρh_all : ∀ j, multiClassHLLStepDensity dt dx Fh Uh j = ρh₀ := fun j ↦ by
    simp [multiClassHLLStepDensity, discreteDensityStep_def, conservativeUpdate_def, Uh, hFh_const]
  have hρc_all : ∀ j, multiClassHLLStepDensity dt dx Fc Uc j = ρc₀ := fun j ↦ by
    simp [multiClassHLLStepDensity, discreteDensityStep_def, conservativeUpdate_def, Uc, hFc_const]
  have hρs_eq : ρsNext = ρs₀ := by
    dsimp [ρsNext, ρhNext, ρcNext, ρs₀]
    rw [hρh_all i, hρc_all i]
  have hρStar : ρStar = ρs₀ := by
    dsimp [ρStar]
    have heq : (fun j ↦ multiClassHLLStepDensity dt dx Fh Uh j +
        multiClassHLLStepDensity dt dx Fc Uc j) = fun _ ↦ ρs₀ :=
      funext fun j ↦ by rw [hρh_all j, hρc_all j]
    rw [heq, discreteLookAhead_const hN]
  have hpos : 0 < 1 + dt / τ := by positivity
  refine ⟨hρh_all i, hρc_all i, ?_, ?_⟩
  · rw [show ρhNext = ρh₀ from hρh_all i, hρs_eq]
    simp only [hFh_const, multiClassHLLStepFlux]
    field_simp [hpos.ne']
    dsimp [qh₀, v₀, h₀]
    ring
  · rw [show ρcNext = ρc₀ from hρc_all i, hρs_eq, hρStar]
    simp only [hFc_const, multiClassHLLStepFlux]
    field_simp [hpos.ne']
    dsimp [qc₀, v₀, h₀]
    ring

/-- **Section 5 mixed-autonomy initial mass comparison (`Subsections 5.2.1–5.2.2`,
lines 367 & 435–441)**:
for any penetration rate `r ∈ [0, 1]` (specifically `r ∈ {0.1, 0.2, 0.4}`), the Section 5
sinusoidal total density profile `ρ^s(x) = sinusoidalInitialDensity 140 1000 x` splits identically
as `ρ^h + ρ^c = ρ^s` for both even and segregated distributions, and the ring-road CAV mass ratio
satisfies `evenMass = r * M₀` while `segregatedMass = (0.001 + 0.998 r) * M₀`. -/
theorem multiClass_sec5_even_segregated_mass_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let ρs := sinusoidalInitialDensity 140 1000
    (∀ x, evenHDVDensity r (ρs x) + evenCAVDensity r (ρs x) = ρs x) ∧
    (∀ x, segregatedHDVDensity r 1000 (ρs x) x + segregatedCAVDensity r 1000 (ρs x) x = ρs x) ∧
    TauCeti.PDE.periodicMass 0 1000 (fun x ↦ evenCAVDensity r (ρs x)) = r * 56000 ∧
    TauCeti.PDE.periodicMass 0 1000 (fun x ↦ segregatedCAVDensity r 1000 (ρs x) x) =
      ((1 / 1000 : ℝ) + (998 / 1000 : ℝ) * r) * 56000 := by
  intro ρs
  refine ⟨fun x ↦ evenHDVDensity_add_evenCAVDensity r (ρs x),
    fun x ↦ segregatedHDVDensity_add_segregatedCAVDensity r 1000 (ρs x) x, ?_, ?_⟩
  · simpa [show (2 / 5 : ℝ) * 140 * 1000 = 56000 by norm_num] using
      periodicMass_evenCAVDensity r 140 (L := 1000) (by norm_num)
  · simpa [show (2 / 5 : ℝ) * 140 * 1000 = 56000 by norm_num] using
      periodicMass_segregatedCAVDensity hr0 hr1 (ρj := 140) (L := 1000) (by norm_num)

/-- Instantiation of `multiClassFullStep_equilibrium` on Section 5's exact parameters
(`Δt = 0.05`, `Δx = 5`, `τ = 3`, `L_D = 100` giving `N = 20`, `v_f = 20`, `ρ_f = 10`, `ρ_j = 140`,
base total density `56`) for any CAV market penetration rate `r ∈ [0, 1]`. -/
theorem multiClassFullStep_sec5_equilibrium {sL sR r : ℝ} (hs : sL < sR) (i : ℤ) :
    let V := greenshieldsTriangularFD 20 10 140
    let h := arzPressure 10 140
    let ρh₀ := evenHDVDensity r 56
    let ρc₀ := evenCAVDensity r 56
    let qh₀ := ρh₀ * (V 56 + h 56)
    let qc₀ := ρc₀ * (V 56 + h 56)
    let Uh : ℤ → Fin 2 → ℝ := fun _ ↦ ![ρh₀, qh₀]
    let Uc : ℤ → Fin 2 → ℝ := fun _ ↦ ![ρc₀, qc₀]
    let fh : Fin 2 → ℝ := ![ρh₀ * V 56, qh₀ * V 56]
    let fc : Fin 2 → ℝ := ![ρc₀ * V 56, qc₀ * V 56]
    let Fh : ℤ → Fin 2 → ℝ := fun j ↦ hllFlux sL sR (Uh j) (Uh (j + 1)) fh fh
    let Fc : ℤ → Fin 2 → ℝ := fun j ↦ hllFlux sL sR (Uc j) (Uc (j + 1)) fc fc
    let ρhNext := multiClassHLLStepDensity (1 / 20) 5 Fh Uh i
    let ρcNext := multiClassHLLStepDensity (1 / 20) 5 Fc Uc i
    let ρsNext := ρhNext + ρcNext
    let ρStar := discreteLookAhead 20
      (fun j ↦ multiClassHLLStepDensity (1 / 20) 5 Fh Uh j +
        multiClassHLLStepDensity (1 / 20) 5 Fc Uc j) i
    ρhNext = ρh₀ ∧ ρcNext = ρc₀ ∧
      multiClassHLLStepFlux (1 / 20) 5 3 V h ρhNext ρsNext qh₀
        ((Fh (i - 1)) 1) ((Fh i) 1) ρsNext = qh₀ ∧
      multiClassHLLStepFlux (1 / 20) 5 3 V h ρcNext ρsNext qc₀
        ((Fc (i - 1)) 1) ((Fc i) 1) ρStar = qc₀ := by
  intro V h ρh₀ ρc₀ qh₀ qc₀
  have hsum : ρh₀ + ρc₀ = 56 := evenHDVDensity_add_evenCAVDensity r 56
  simpa [hsum] using multiClassFullStep_equilibrium (by norm_num) (by norm_num) 5
    (by norm_num : 0 < 20) hs V h ρh₀ ρc₀ i

end MultiClassFiniteVolume

end Papers.arxiv_2407_20554
