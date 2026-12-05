module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gavin M. Brown, Luke T. Peterson, Damennick
   B. Henry, Daniel J. Scheeres, "Structure of Periodic Orbit Families in the Hill Restricted
   4-Body Problem", arXiv:2402.19181, https://arxiv.org/abs/2402.19181, DOI:
   https://doi.org/10.1137/24m1637301. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Energy-Principle Melnikov Method and Phase-Shift Properties

This module formalizes the Cenedese-Haller energy-principle Melnikov method for non-autonomous
perturbations of autonomous second-order systems in three-dimensional space and the general
phase-shift properties of the Melnikov function (Section 2.2, Section 3.2 Proposition 1, and
Appendix B.1 of `arXiv:2402.19181`).

## Main declarations

- **Perturbed system, work integral, and Melnikov integral**: `perturbedAccel`, `workIntegral`,
  `workIntegral_eq_mul_integral`, `melnikovIntegral`, `workIntegral_unperturbed_eq`.
- **First-order Taylor expansion and necessary condition for persistence**:
  `hasDerivAt_workIntegral_zero`, `melnikovIntegral_eq_zero_of_eventually_workIntegral_eq_zero`,
  `workIntegral_sub_linear_isBigO_sq`.
- **Multi-period decomposition**: `melnikovIntegral_eq_sum_periods`,
  `melnikovIntegral_eq_sum_periods_of_continuous`.
- **Phase-shift invariance on `ℝ` and `AddCircle T` (Proposition 1)**:
  `melnikovIntegral_shift_both`, `melnikovIntegral_shift_orbit`, `melnikovIntegral_shift_time`,
  `melnikovIntegral_periodic_left`, `melnikovIntegral_periodic_right`, `melnikovQuotient`,
  `melnikovQuotient_mk`, `melnikovQuotient_shift_both`, `melnikovQuotient_shift_orbit`,
  `melnikovQuotient_shift_time`.
- **Smooth periodic non-vacuity witness**: `exists_smooth_periodic_melnikovIntegral_ne_zero`.

## Source correspondence

- `2_2_MELT.tex`: `\label{eqn:MTEOMmain}`, `\label{eqn:MFmmain}`.
- `A2_1_A2S1.tex`: `\label{eqn:MTdW}`, `\label{eqn:MP2}`.
- `3_2_PHMF.tex`: Proposition 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_19181

/-! ### 1. Perturbed Second-Order System, Work Integral, and Melnikov Function -/

/-- Perturbed second-order acceleration `f X + ε • g X (τ₀ + τ)` on state space
`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`, adding a time-dependent perturbation
scaled by `ε` at relative time `τ` from initial epoch `τ₀` to the autonomous acceleration `f`. -/
noncomputable def perturbedAccel
    (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ε τ₀ τ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  f X + ε • g X (τ₀ + τ)

/-- Defining equality for `perturbedAccel`. -/
theorem perturbedAccel_def
    (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ε τ₀ τ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    perturbedAccel f g ε τ₀ τ X = f X + ε • g X (τ₀ + τ) := by
  rfl

/-- At `ε = 0`, `perturbedAccel` reduces to the unperturbed autonomous acceleration `f`. -/
@[simp]
theorem perturbedAccel_zero_eps
    (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (τ₀ τ : ℝ) (X : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    perturbedAccel f g 0 τ₀ τ X = f X := by
  simp [perturbedAccel]

/-- Work done by the perturbing acceleration `ε • g (r τ, v τ) (τ₀ + τ)` along a position-velocity
trajectory `(r, v)` over the relative time interval `[0, T]`. -/
noncomputable def workIntegral
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ε τ₀ T : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ τ in (0 : ℝ)..T, ε * inner ℝ (g (r τ, v τ) (τ₀ + τ)) (v τ)

/-- Defining equality for `workIntegral`. -/
theorem workIntegral_def
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ε τ₀ T : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    workIntegral g ε τ₀ T r v =
      ∫ τ in (0 : ℝ)..T, ε * inner ℝ (g (r τ, v τ) (τ₀ + τ)) (v τ) := by
  rfl

/-- Factoring the perturbation parameter `ε` out of `workIntegral`. -/
theorem workIntegral_eq_mul_integral
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ε τ₀ T : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    workIntegral g ε τ₀ T r v =
      ε * ∫ τ in (0 : ℝ)..T, inner ℝ (g (r τ, v τ) (τ₀ + τ)) (v τ) := by
  rw [workIntegral_def, intervalIntegral.integral_const_mul]

/-- At zero perturbation strength `ε = 0`, the perturbation work integral vanishes. -/
@[simp]
theorem workIntegral_zero
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (τ₀ T : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    workIntegral g 0 τ₀ T r v = 0 := by
  simp [workIntegral]

/-- Over a zero-length interval `[0, 0]`, the perturbation work integral vanishes. -/
@[simp]
theorem workIntegral_zero_period
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (ε τ₀ : ℝ) (r v : ℝ → EuclideanSpace ℝ (Fin 3)) :
    workIntegral g ε τ₀ 0 r v = 0 := by
  simp [workIntegral]

/-- Energy-principle Melnikov function integrating the instantaneous power
`⟪g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ), vStar (s + τ)⟫` along an unperturbed orbit
`(rStar, vStar)` shifted by initial orbit phase `s` and initial forcing epoch `τ₀` over `[0, T]`. -/
noncomputable def melnikovIntegral
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)) (T s τ₀ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..T, inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) (vStar (s + τ))

/-- Defining equality for `melnikovIntegral`. -/
theorem melnikovIntegral_def
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)) (T s τ₀ : ℝ) :
    melnikovIntegral g rStar vStar T s τ₀ =
      ∫ τ in (0 : ℝ)..T,
        inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) (vStar (s + τ)) := by
  rfl

/-- Over a zero-length interval `[0, 0]`, `melnikovIntegral` vanishes. -/
@[simp]
theorem melnikovIntegral_zero_period
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)) (s τ₀ : ℝ) :
    melnikovIntegral g rStar vStar 0 s τ₀ = 0 := by
  simp [melnikovIntegral]

/-- Along the unperturbed phase-shifted trajectory `τ ↦ (rStar (s + τ), vStar (s + τ))`,
`workIntegral` equals `ε` times `melnikovIntegral`. -/
theorem workIntegral_unperturbed_eq
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)) (ε τ₀ T s : ℝ) :
    workIntegral g ε τ₀ T (fun τ ↦ rStar (s + τ)) (fun τ ↦ vStar (s + τ)) =
      ε * melnikovIntegral g rStar vStar T s τ₀ :=
  workIntegral_eq_mul_integral g ε τ₀ T (fun τ ↦ rStar (s + τ)) (fun τ ↦ vStar (s + τ))

/-! ### 2. First-Order Work Expansion and Persistence Necessary Condition -/

/-- For any perturbed trajectory family `(rFam ε, vFam ε)` reducing at `ε = 0` to the shifted
unperturbed orbit `τ ↦ (rStar (s + τ), vStar (s + τ))`, continuity at `ε = 0` of the unscaled
power integral implies that `ε ↦ workIntegral g ε τ₀ T (rFam ε) (vFam ε)` has derivative
`melnikovIntegral g rStar vStar T s τ₀` at `ε = 0`. -/
theorem hasDerivAt_workIntegral_zero
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {T s τ₀ : ℝ}
    {rFam vFam : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr0 : ∀ τ, rFam 0 τ = rStar (s + τ))
    (hv0 : ∀ τ, vFam 0 τ = vStar (s + τ))
    (hCont : ContinuousAt
      (fun ε ↦ ∫ τ in (0 : ℝ)..T, inner ℝ (g (rFam ε τ, vFam ε τ) (τ₀ + τ)) (vFam ε τ)) 0) :
    HasDerivAt (fun ε ↦ workIntegral g ε τ₀ T (rFam ε) (vFam ε))
      (melnikovIntegral g rStar vStar T s τ₀) 0 := by
  let I : ℝ → ℝ :=
    fun ε ↦ ∫ τ in (0 : ℝ)..T, inner ℝ (g (rFam ε τ, vFam ε τ) (τ₀ + τ)) (vFam ε τ)
  have hI0 : I 0 = melnikovIntegral g rStar vStar T s τ₀ := by
    simp only [I, melnikovIntegral_def, hr0, hv0]
  have hSlope : HasDerivAt (fun ε ↦ ε * I ε) (I 0) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hContI : ContinuousAt I 0 := hCont
    have hSub : (fun h ↦ I h - I 0) =o[nhds 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa only [sub_self] using hContI.tendsto.sub (tendsto_const_nhds (x := I 0))
    have hMul := (Asymptotics.isBigO_refl (fun h : ℝ ↦ h) (nhds 0)).mul_isLittleO hSub
    refine hMul.congr' (Filter.Eventually.of_forall fun h ↦ ?_)
      (Filter.Eventually.of_forall fun h ↦ mul_one h)
    simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
    ring
  rw [← hI0]
  exact hSlope.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ workIntegral_eq_mul_integral g ε τ₀ T (rFam ε) (vFam ε))

/-- Necessary condition for persistence of a periodic orbit with zero net perturbation work: if a
perturbed trajectory family `(rFam ε, vFam ε)` anchored at `τ ↦ (rStar (s + τ), vStar (s + τ))`
for `ε = 0` has continuous unscaled power integral at `ε = 0` and satisfies
`workIntegral g ε τ₀ T (rFam ε) (vFam ε) = 0` for all `ε` near `0`, then
`melnikovIntegral g rStar vStar T s τ₀ = 0`. -/
theorem melnikovIntegral_eq_zero_of_eventually_workIntegral_eq_zero
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {T s τ₀ : ℝ}
    {rFam vFam : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr0 : ∀ τ, rFam 0 τ = rStar (s + τ))
    (hv0 : ∀ τ, vFam 0 τ = vStar (s + τ))
    (hCont : ContinuousAt
      (fun ε ↦ ∫ τ in (0 : ℝ)..T, inner ℝ (g (rFam ε τ, vFam ε τ) (τ₀ + τ)) (vFam ε τ)) 0)
    (hWork : ∀ᶠ ε in nhds 0, workIntegral g ε τ₀ T (rFam ε) (vFam ε) = 0) :
    melnikovIntegral g rStar vStar T s τ₀ = 0 := by
  have hDeriv := hasDerivAt_workIntegral_zero hr0 hv0 hCont
  have hZeroDeriv : HasDerivAt (fun ε ↦ workIntegral g ε τ₀ T (rFam ε) (vFam ε)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hWork
  exact hDeriv.unique hZeroDeriv

/-- First-order Taylor expansion of the perturbation work integral: if `(rFam ε, vFam ε)` reduces
at `ε = 0` to `τ ↦ (rStar (s + τ), vStar (s + τ))` and the unscaled power integral is
differentiable at `ε = 0`, then
`workIntegral g ε τ₀ T (rFam ε) (vFam ε) - ε * melnikovIntegral g rStar vStar T s τ₀ = O(ε ^ 2)`
as `ε → 0`. -/
theorem workIntegral_sub_linear_isBigO_sq
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {T s τ₀ : ℝ}
    {rFam vFam : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr0 : ∀ τ, rFam 0 τ = rStar (s + τ))
    (hv0 : ∀ τ, vFam 0 τ = vStar (s + τ))
    (hDiff : DifferentiableAt ℝ
      (fun ε ↦ ∫ τ in (0 : ℝ)..T, inner ℝ (g (rFam ε τ, vFam ε τ) (τ₀ + τ)) (vFam ε τ)) 0) :
    (fun ε ↦ workIntegral g ε τ₀ T (rFam ε) (vFam ε) -
      ε * melnikovIntegral g rStar vStar T s τ₀) =O[nhds 0] (fun ε ↦ ε ^ 2) := by
  let I : ℝ → ℝ :=
    fun ε ↦ ∫ τ in (0 : ℝ)..T, inner ℝ (g (rFam ε τ, vFam ε τ) (τ₀ + τ)) (vFam ε τ)
  have hI0 : I 0 = melnikovIntegral g rStar vStar T s τ₀ := by
    simp only [I, melnikovIntegral_def, hr0, hv0]
  have hLip : (fun ε ↦ I ε - I 0) =O[nhds 0] (fun ε ↦ ε) := by
    simpa only [sub_zero] using hDiff.hasDerivAt.isBigO_sub
  have hProd := (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (nhds 0)).mul hLip
  refine hProd.congr' (Filter.Eventually.of_forall fun ε ↦ ?_)
    (Filter.Eventually.of_forall fun ε ↦ (sq ε).symm)
  dsimp only
  rw [workIntegral_eq_mul_integral, ← hI0]
  ring

/-! ### 3. Block-Sum Period Decomposition -/

/-- Over `a` unperturbed periods `a * TStar` of a `TStar`-periodic orbit `(rStar, vStar)`, an
interval-integrable Melnikov integrand decomposes into the finite sum over `k ∈ Finset.range a` of
single-period integrals `[0, TStar]` with shifted forcing epoch `τ₀ + τ + k * TStar`. -/
theorem melnikovIntegral_eq_sum_periods
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar s τ₀ : ℝ}
    (hr : Function.Periodic rStar TStar)
    (hv : Function.Periodic vStar TStar)
    (hInt : ∀ u w, IntervalIntegrable
      (fun τ ↦ inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) (vStar (s + τ)))
      MeasureTheory.volume u w)
    (a : ℕ) :
    melnikovIntegral g rStar vStar ((a : ℝ) * TStar) s τ₀ =
      ∑ k ∈ Finset.range a, ∫ τ in (0 : ℝ)..TStar,
        inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ + (k : ℝ) * TStar)) (vStar (s + τ)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ← ih, melnikovIntegral_def, melnikovIntegral_def]
    have hSplit : ((a + 1 : ℕ) : ℝ) * TStar = (a : ℝ) * TStar + TStar := by
      push_cast
      ring
    rw [hSplit, ← intervalIntegral.integral_add_adjacent_intervals
      (hInt 0 ((a : ℝ) * TStar)) (hInt ((a : ℝ) * TStar) ((a : ℝ) * TStar + TStar))]
    congr 1
    have hShift := intervalIntegral.integral_comp_add_right
      (fun τ ↦ inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) (vStar (s + τ)))
      ((a : ℝ) * TStar) (a := (0 : ℝ)) (b := TStar)
    rw [zero_add, add_comm TStar ((a : ℝ) * TStar)] at hShift
    rw [← hShift]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have hrShift : rStar (s + (τ + (a : ℝ) * TStar)) = rStar (s + τ) := by
      rw [← add_assoc]
      exact hr.nat_mul a (s + τ)
    have hvShift : vStar (s + (τ + (a : ℝ) * TStar)) = vStar (s + τ) := by
      rw [← add_assoc]
      exact hv.nat_mul a (s + τ)
    rw [hrShift, hvShift, ← add_assoc]

/-- Continuous-orbit convenience specialization of `melnikovIntegral_eq_sum_periods`: when `rStar`,
`vStar`, and `Function.uncurry g` are continuous, the Melnikov integrand is automatically interval
integrable on every interval and splits into `a` single-period integrals. -/
theorem melnikovIntegral_eq_sum_periods_of_continuous
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar : ℝ}
    (hr : Function.Periodic rStar TStar)
    (hv : Function.Periodic vStar TStar)
    (hrCont : Continuous rStar)
    (hvCont : Continuous vStar)
    (hgCont : Continuous (Function.uncurry g))
    (a : ℕ) (s τ₀ : ℝ) :
    melnikovIntegral g rStar vStar ((a : ℝ) * TStar) s τ₀ =
      ∑ k ∈ Finset.range a, ∫ τ in (0 : ℝ)..TStar,
        inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ + (k : ℝ) * TStar)) (vStar (s + τ)) := by
  refine melnikovIntegral_eq_sum_periods hr hv (fun u w ↦ ?_) a
  have hShiftCont : Continuous (fun τ ↦
      inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) (vStar (s + τ))) := by
    have hrS : Continuous (fun τ ↦ rStar (s + τ)) :=
      hrCont.comp (continuous_const.add continuous_id)
    have hvS : Continuous (fun τ ↦ vStar (s + τ)) :=
      hvCont.comp (continuous_const.add continuous_id)
    have hgS : Continuous (fun τ ↦ g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) :=
      hgCont.comp ((hrS.prodMk hvS).prodMk (continuous_const.add continuous_id))
    exact Continuous.inner hgS hvS
  exact hShiftCont.intervalIntegrable u w

/-! ### 4. Phase-Shift Invariance and Canonical `AddCircle T` Lift -/

private lemma periodic_melnikov_integrand
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar Tg T : ℝ} {a b : ℕ}
    (hr : Function.Periodic rStar TStar) (hv : Function.Periodic vStar TStar)
    (hg : ∀ X, Function.Periodic (g X) Tg)
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Tg = T) (s τ₀ : ℝ) :
    Function.Periodic
      (fun τ ↦ inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) (vStar (s + τ))) T := by
  have hrT : Function.Periodic rStar T := ha ▸ hr.nat_mul a
  have hvT : Function.Periodic vStar T := ha ▸ hv.nat_mul a
  have hgT : ∀ X, Function.Periodic (g X) T := fun X ↦ hb ▸ (hg X).nat_mul b
  intro τ
  simp only [← add_assoc, hrT (s + τ), hvT (s + τ), hgT _ (τ₀ + τ)]

/-- Joint phase-shift invariance of `melnikovIntegral`: when `(rStar, vStar)` is `TStar`-periodic,
`g X` is `Tg`-periodic for every state `X`, and `T = a * TStar = b * Tg`, shifting both the initial
orbit phase `s` and the initial forcing epoch `τ₀` by the same `τs` leaves `melnikovIntegral`
unchanged without any integrability assumption. -/
theorem melnikovIntegral_shift_both
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar Tg T : ℝ} {a b : ℕ}
    (hr : Function.Periodic rStar TStar) (hv : Function.Periodic vStar TStar)
    (hg : ∀ X, Function.Periodic (g X) Tg)
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Tg = T) (s τ₀ τs : ℝ) :
    melnikovIntegral g rStar vStar T (s + τs) (τ₀ + τs) =
      melnikovIntegral g rStar vStar T s τ₀ := by
  let φ : ℝ → ℝ :=
    fun τ ↦ inner ℝ (g (rStar (s + τ), vStar (s + τ)) (τ₀ + τ)) (vStar (s + τ))
  have hPer : Function.Periodic φ T := periodic_melnikov_integrand hr hv hg ha hb s τ₀
  have hEq : melnikovIntegral g rStar vStar T (s + τs) (τ₀ + τs) =
      ∫ τ in (0 : ℝ)..T, φ (τ + τs) := by
    simp only [melnikovIntegral_def, φ]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    have h1 : s + τs + τ = s + (τ + τs) := by ring
    have h2 : τ₀ + τs + τ = τ₀ + (τ + τs) := by ring
    rw [h1, h2]
  rw [hEq, intervalIntegral.integral_comp_add_right, zero_add, add_comm T τs,
    hPer.intervalIntegral_add_eq τs 0, zero_add, melnikovIntegral_def]

/-- Counter-directional phase-shift identity for `melnikovIntegral`: under the resonance hypotheses
`T = a * TStar = b * Tg`, shifting the initial orbit phase `s` by `τs` equals shifting the initial
forcing epoch `τ₀` by `-τs`. -/
theorem melnikovIntegral_shift_orbit
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar Tg T : ℝ} {a b : ℕ}
    (hr : Function.Periodic rStar TStar) (hv : Function.Periodic vStar TStar)
    (hg : ∀ X, Function.Periodic (g X) Tg)
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Tg = T) (s τ₀ τs : ℝ) :
    melnikovIntegral g rStar vStar T (s + τs) τ₀ =
      melnikovIntegral g rStar vStar T s (τ₀ - τs) := by
  simpa only [sub_add_cancel] using melnikovIntegral_shift_both hr hv hg ha hb s (τ₀ - τs) τs

/-- Symmetric epoch-shift identity for `melnikovIntegral`: under the resonance hypotheses
`T = a * TStar = b * Tg`, shifting the initial forcing epoch `τ₀` by `τs` equals shifting the
initial orbit phase `s` by `-τs`. -/
theorem melnikovIntegral_shift_time
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar Tg T : ℝ} {a b : ℕ}
    (hr : Function.Periodic rStar TStar) (hv : Function.Periodic vStar TStar)
    (hg : ∀ X, Function.Periodic (g X) Tg)
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Tg = T) (s τ₀ τs : ℝ) :
    melnikovIntegral g rStar vStar T s (τ₀ + τs) =
      melnikovIntegral g rStar vStar T (s - τs) τ₀ := by
  simpa only [sub_add_cancel] using melnikovIntegral_shift_both hr hv hg ha hb (s - τs) τ₀ τs

/-- Periodicity of `melnikovIntegral` in its first argument `s` with period `T = a * TStar`. -/
theorem melnikovIntegral_periodic_left
    (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar T : ℝ} {a : ℕ}
    (hr : Function.Periodic rStar TStar) (hv : Function.Periodic vStar TStar)
    (ha : (a : ℝ) * TStar = T) (τ₀ : ℝ) :
    Function.Periodic (fun s ↦ melnikovIntegral g rStar vStar T s τ₀) T := by
  have hrT : Function.Periodic rStar T := ha ▸ hr.nat_mul a
  have hvT : Function.Periodic vStar T := ha ▸ hv.nat_mul a
  intro s
  simp only [melnikovIntegral_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [add_right_comm s T τ, hrT (s + τ), hvT (s + τ)]

/-- Periodicity of `melnikovIntegral` in its second phase argument `τ₀` with period `T = b * Tg`. -/
theorem melnikovIntegral_periodic_right
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)) {Tg T : ℝ} {b : ℕ}
    (hg : ∀ X, Function.Periodic (g X) Tg)
    (hb : (b : ℝ) * Tg = T) (s : ℝ) :
    Function.Periodic (fun τ₀ ↦ melnikovIntegral g rStar vStar T s τ₀) T := by
  have hgT : ∀ X, Function.Periodic (g X) T := fun X ↦ hb ▸ (hg X).nat_mul b
  intro τ₀
  simp only [melnikovIntegral_def]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [add_right_comm τ₀ T τ, hgT _ (τ₀ + τ)]

/-- Canonical quotient lift of `melnikovIntegral` to `AddCircle T → AddCircle T → ℝ` under the
resonant periodicities `T = a * TStar = b * Tg`. -/
noncomputable def melnikovQuotient
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar Tg T : ℝ} {a b : ℕ}
    (hr : Function.Periodic rStar TStar) (hv : Function.Periodic vStar TStar)
    (hg : ∀ X, Function.Periodic (g X) Tg)
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Tg = T) :
    AddCircle T → AddCircle T → ℝ :=
  Function.Periodic.lift
    (f := fun s ↦ (melnikovIntegral_periodic_right rStar vStar hg hb s).lift)
    (fun s ↦ funext fun τ₀ ↦ QuotientAddGroup.induction_on τ₀ fun t ↦
      melnikovIntegral_periodic_left g hr hv ha t s)

/-- Defining equality for `melnikovQuotient`. -/
theorem melnikovQuotient_def
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar Tg T : ℝ} {a b : ℕ}
    (hr : Function.Periodic rStar TStar) (hv : Function.Periodic vStar TStar)
    (hg : ∀ X, Function.Periodic (g X) Tg)
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Tg = T) :
    melnikovQuotient hr hv hg ha hb =
      Function.Periodic.lift
        (f := fun s ↦ (melnikovIntegral_periodic_right rStar vStar hg hb s).lift)
        (fun s ↦ funext fun τ₀ ↦ QuotientAddGroup.induction_on τ₀ fun t ↦
          melnikovIntegral_periodic_left g hr hv ha t s) := by
  rfl

/-- Evaluating `melnikovQuotient` on quotient classes `(s : AddCircle T)` and `(τ₀ : AddCircle T)`
recovers `melnikovIntegral g rStar vStar T s τ₀`. -/
@[simp]
theorem melnikovQuotient_mk
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar Tg T : ℝ} {a b : ℕ}
    (hr : Function.Periodic rStar TStar) (hv : Function.Periodic vStar TStar)
    (hg : ∀ X, Function.Periodic (g X) Tg)
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Tg = T) (s τ₀ : ℝ) :
    melnikovQuotient hr hv hg ha hb (s : AddCircle T) (τ₀ : AddCircle T) =
      melnikovIntegral g rStar vStar T s τ₀ := by
  rfl

/-- Joint phase-shift invariance on `AddCircle T`: for all `s τ₀ τs : AddCircle T`, shifting both
arguments of `melnikovQuotient` by `τs ∈ ℝ / Tℤ` preserves its value. -/
theorem melnikovQuotient_shift_both
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar Tg T : ℝ} {a b : ℕ}
    (hr : Function.Periodic rStar TStar) (hv : Function.Periodic vStar TStar)
    (hg : ∀ X, Function.Periodic (g X) Tg)
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Tg = T)
    (s τ₀ τs : AddCircle T) :
    melnikovQuotient hr hv hg ha hb (s + τs) (τ₀ + τs) =
      melnikovQuotient hr hv hg ha hb s τ₀ := by
  induction s using QuotientAddGroup.induction_on with
  | H s₀ =>
    induction τ₀ using QuotientAddGroup.induction_on with
    | H t₀ =>
      induction τs using QuotientAddGroup.induction_on with
      | H ts =>
        rw [← AddCircle.coe_add, ← AddCircle.coe_add, melnikovQuotient_mk, melnikovQuotient_mk]
        exact melnikovIntegral_shift_both hr hv hg ha hb s₀ t₀ ts

/-- Counter-directional phase-shift identity on `AddCircle T`: for all `s τ₀ τs : AddCircle T`,
shifting the orbit phase class `s` by `τs ∈ ℝ / Tℤ` equals shifting the initial epoch class `τ₀`
by `-τs`. -/
theorem melnikovQuotient_shift_orbit
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar Tg T : ℝ} {a b : ℕ}
    (hr : Function.Periodic rStar TStar) (hv : Function.Periodic vStar TStar)
    (hg : ∀ X, Function.Periodic (g X) Tg)
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Tg = T)
    (s τ₀ τs : AddCircle T) :
    melnikovQuotient hr hv hg ha hb (s + τs) τ₀ =
      melnikovQuotient hr hv hg ha hb s (τ₀ - τs) := by
  simpa only [sub_add_cancel] using melnikovQuotient_shift_both hr hv hg ha hb s (τ₀ - τs) τs

/-- Symmetric epoch-shift identity on `AddCircle T`: for all `s τ₀ τs : AddCircle T`, shifting the
initial epoch class `τ₀` by `τs ∈ ℝ / Tℤ` equals shifting the orbit phase class `s` by `-τs`. -/
theorem melnikovQuotient_shift_time
    {g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)} {TStar Tg T : ℝ} {a b : ℕ}
    (hr : Function.Periodic rStar TStar) (hv : Function.Periodic vStar TStar)
    (hg : ∀ X, Function.Periodic (g X) Tg)
    (ha : (a : ℝ) * TStar = T) (hb : (b : ℝ) * Tg = T)
    (s τ₀ τs : AddCircle T) :
    melnikovQuotient hr hv hg ha hb s (τ₀ + τs) =
      melnikovQuotient hr hv hg ha hb (s - τs) τ₀ := by
  simpa only [sub_add_cancel] using melnikovQuotient_shift_both hr hv hg ha hb (s - τs) τ₀ τs

/-! ### 5. Intended-Domain Smooth Periodic Non-Vacuity Witness -/

private lemma circularOrbit_eq_smul (τ : ℝ) :
    (!₂[Real.cos τ, Real.sin τ, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) =
      Real.cos τ • !₂[(1 : ℝ), 0, 0] + Real.sin τ • !₂[(0 : ℝ), 1, 0] := by
  ext i
  fin_cases i <;> simp

private lemma circularVel_eq_smul (τ : ℝ) :
    (!₂[-Real.sin τ, Real.cos τ, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) =
      (-Real.sin τ) • !₂[(1 : ℝ), 0, 0] + Real.cos τ • !₂[(0 : ℝ), 1, 0] := by
  ext i
  fin_cases i <;> simp

/-- Intended-domain non-vacuity witness: there exist a smooth `2π`-periodic spatial orbit `rStar`,
its velocity `vStar = deriv rStar`, and a smooth `π`-periodic forcing `g` satisfying the `1:2`
resonance relations `1 * (2π) = 2π` and `2 * π = 2π` with
`melnikovIntegral g rStar vStar (2π) 0 0 ≠ 0`. -/
theorem exists_smooth_periodic_melnikovIntegral_ne_zero :
    ∃ (g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
      (rStar vStar : ℝ → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ (⊤ : ℕ∞) rStar ∧
      vStar = deriv rStar ∧
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry g) ∧
      Function.Periodic rStar (2 * Real.pi) ∧
      Function.Periodic vStar (2 * Real.pi) ∧
      (∀ X, Function.Periodic (g X) Real.pi) ∧
      ((1 : ℕ) : ℝ) * (2 * Real.pi) = 2 * Real.pi ∧
      ((2 : ℕ) : ℝ) * Real.pi = 2 * Real.pi ∧
      melnikovIntegral g rStar vStar (2 * Real.pi) 0 0 ≠ 0 := by
  let rStar : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ !₂[Real.cos τ, Real.sin τ, 0]
  let vStar : ℝ → EuclideanSpace ℝ (Fin 3) := deriv rStar
  let g : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun X t ↦ (1 + Real.cos (2 * t)) • X.2
  have hrEq : rStar = fun τ ↦
      Real.cos τ • (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        Real.sin τ • (!₂[(0 : ℝ), 1, 0] : EuclideanSpace ℝ (Fin 3)) :=
    funext circularOrbit_eq_smul
  have hvVal : ∀ τ, vStar τ = !₂[-Real.sin τ, Real.cos τ, 0] := by
    intro τ
    have hDeriv : HasDerivAt rStar (!₂[-Real.sin τ, Real.cos τ, 0]) τ := by
      rw [hrEq, circularVel_eq_smul]
      exact ((Real.hasDerivAt_cos τ).smul_const _).add ((Real.hasDerivAt_sin τ).smul_const _)
    exact hDeriv.deriv
  refine ⟨g, rStar, vStar, ?_, rfl, ?_, ?_, ?_, ?_, by norm_num, by norm_num, ?_⟩
  · rw [hrEq]
    exact (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)
  · have hUncurry : Function.uncurry g =
        fun p : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × ℝ ↦
          (1 + Real.cos (2 * p.2)) • p.1.2 := rfl
    rw [hUncurry]
    exact (contDiff_const.add (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_snd))).smul (contDiff_snd.comp contDiff_fst)
  · intro τ
    simp only [rStar, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro τ
    rw [hvVal (τ + 2 * Real.pi), hvVal τ, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · intro X t
    have hArg : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
    simp only [g, hArg, Real.cos_add_two_pi]
  · have hIntegrand : ∀ τ : ℝ,
        inner ℝ (g (rStar (0 + τ), vStar (0 + τ)) (0 + τ)) (vStar (0 + τ)) =
          1 + Real.cos (2 * τ) := by
      intro τ
      rw [zero_add, hvVal τ]
      simp only [g, inner_smul_left, RCLike.conj_to_real]
      have hNorm : inner ℝ (!₂[-Real.sin τ, Real.cos τ, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3))
          (!₂[-Real.sin τ, Real.cos τ, (0 : ℝ)] : EuclideanSpace ℝ (Fin 3)) = 1 := by
        rw [EuclideanSpace.inner_toLp_toLp]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Pi.star_apply, RCLike.star_def, RCLike.conj_to_real, dotProduct]
        calc
          (-Real.sin τ) * (-Real.sin τ) + Real.cos τ * Real.cos τ + 0 * 0
            = Real.sin τ ^ 2 + Real.cos τ ^ 2 := by ring
          _ = 1 := Real.sin_sq_add_cos_sq τ
      rw [hNorm, mul_one]
    have hEval : melnikovIntegral g rStar vStar (2 * Real.pi) 0 0 = 2 * Real.pi := by
      rw [melnikovIntegral_def]
      have hCongr : (∫ τ in (0 : ℝ)..(2 * Real.pi),
          inner ℝ (g (rStar (0 + τ), vStar (0 + τ)) (0 + τ)) (vStar (0 + τ))) =
          ∫ τ in (0 : ℝ)..(2 * Real.pi), (1 + Real.cos (2 * τ)) :=
        intervalIntegral.integral_congr fun τ _ ↦ hIntegrand τ
      rw [hCongr]
      let F : ℝ → ℝ := fun τ ↦ τ + Real.sin (2 * τ) / 2
      have hFDeriv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt F (1 + Real.cos (2 * x)) x := by
        intro x _
        have h1 : HasDerivAt (fun τ : ℝ ↦ 2 * τ) (2 * 1) x := (hasDerivAt_id' x).const_mul 2
        have hSin : HasDerivAt (fun τ ↦ Real.sin (2 * τ) / 2)
            (Real.cos (2 * x) * (2 * 1) / 2) x :=
          (h1.sin).div_const 2
        have hEq : Real.cos (2 * x) * (2 * 1) / 2 = Real.cos (2 * x) := by ring
        rw [hEq] at hSin
        exact (hasDerivAt_id' x).add hSin
      have hFInt : IntervalIntegrable (fun τ ↦ 1 + Real.cos (2 * τ))
          MeasureTheory.volume 0 (2 * Real.pi) :=
        (continuous_const.add (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable 0 (2 * Real.pi)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFDeriv hFInt]
      simp only [F, mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
      have hSin4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
        have hArg : 2 * (2 * Real.pi) = (0 + 2 * Real.pi) + 2 * Real.pi := by ring
        rw [hArg, Real.sin_add_two_pi, zero_add, Real.sin_two_pi]
      rw [hSin4pi, zero_div, add_zero]
    rw [hEval]
    exact mul_ne_zero two_ne_zero Real.pi_ne_zero

end Papers.arxiv_2402_19181

end
