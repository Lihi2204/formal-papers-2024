module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siying Li, Ming Mei, Kaijun Zhang, Guojing
   Zhang, "Optimal regularity of subsonic steady-states solution of Euler-Poisson equations for
   semiconductors with sonic boundary", arXiv:2409.00990, https://arxiv.org/abs/2409.00990.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Stationary Semiconductor Euler–Poisson Equations and Potential Transform

This module formalizes the one-dimensional stationary isothermal hydrodynamic model of
semiconductors (the unipolar Euler–Poisson system) on `[0, 1]` with sonic boundary conditions,
together with the enthalpy-type potential transform `F(ρ) = log ρ + 1 / (2 ρ²)` and weak-solution
definitions from Section 1 of Siying Li, Ming Mei, Kaijun Zhang, and Guojing Zhang,
`arXiv:2409.00990v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.00990».isothermalPressure`, `Papers.«arxiv-2409.00990».soundSpeed`,
  `Papers.«arxiv-2409.00990».IsSubsonicVelocity`, `Papers.«arxiv-2409.00990».IsSonicVelocity`,
  `Papers.«arxiv-2409.00990».IsSupersonicVelocity`: isothermal pressure law `P(ρ) = T ρ`, sound
  speed `c = √T`, and gas-dynamic velocity regime predicates together with their normalized
  density characterizations for `T = 1`, `J = 1`.
* `Papers.«arxiv-2409.00990».IsClassicalSteadySystem`,
  `Papers.«arxiv-2409.00990».IsClassicalSteadySystem.reflect`,
  `Papers.«arxiv-2409.00990».isClassicalSteadySystem_one_iff`: classical stationary
  Euler–Poisson system on `(0, 1)`, spatial reflection symmetry `(ρ(1 - x), -E(1 - x))`, and
  reduction to the normalized first-order system.
* `Papers.«arxiv-2409.00990».dopingLower`, `Papers.«arxiv-2409.00990».dopingUpper`: essential
  infimum and essential supremum of the doping profile `b` on `(0, 1)` with complete `L^∞(0, 1)`
  almost-everywhere order bounds.
* `Papers.«arxiv-2409.00990».potentialF`, `Papers.«arxiv-2409.00990».potentialPsiExt`,
  `Papers.«arxiv-2409.00990».potentialInv`: the enthalpy-type potential
  `F(ρ) = log ρ + 1 / (2 ρ²)`, its global `C¹` quadratic-variable lift `Ψ((ρ - 1)²) = F(ρ)`,
  its continuous clamped inverse `f = F⁻¹` on `[1/2, ∞)`, smooth inverse regularity on `(1/2, ∞)`,
  and sharp two-sided quadratic and difference bounds.
* `Papers.«arxiv-2409.00990».IsInteriorSubsonicSolution`,
  `Papers.«arxiv-2409.00990».IsTransformedWeakSolution`,
  `Papers.«arxiv-2409.00990».IsSonicSubsonicPair`,
  `Papers.«arxiv-2409.00990».IsPureSubsonicSolution`: weak formulations of the degenerate
  sonic-boundary problem, the transformed elliptic equation for `w = F(ρ)`, the first-order
  `(ρ, E)` system, and the strictly subsonic boundary value problem on `W^{1,2}(0, 1)`.

## Source correspondence

* Equation `(1.2)` (`\eqref{eq2}`): `isothermalPressure`, `isothermalPressure_def`,
  `isothermalPressure_zero_right`, `isothermalPressure_zero_left`, `isothermalPressure_one_left`,
  `isothermalPressure_one_right`, `hasDerivAt_isothermalPressure`.
* Equation `(1.3)` (`\eqref{eq3}`): `dopingLower`, `dopingUpper`, `dopingLower_def`,
  `dopingUpper_def`, `isBoundedUnder_le_of_memLp_top`, `isCoboundedUnder_le_of_memLp_top`,
  `isBoundedUnder_ge_of_memLp_top`, `isCoboundedUnder_ge_of_memLp_top`, `ae_dopingLower_le`,
  `ae_le_dopingUpper`, `dopingLower_le_dopingUpper`, `le_dopingLower_of_ae_le`,
  `dopingUpper_le_of_ae_le`, `one_lt_dopingUpper`, `dopingLower_const`, `dopingUpper_const`.
* Equations `(1.4)`–`(1.7)` (`\eqref{eq4}`–`\eqref{eq7}`) and normalization `(1.6)` (`\eqref{y1}`):
  `soundSpeed`, `soundSpeed_def`, `soundSpeed_zero`, `soundSpeed_one`, `soundSpeed_pos`,
  `soundSpeed_sq`, `IsSubsonicVelocity`, `IsSonicVelocity`, `IsSupersonicVelocity`,
  `isSubsonicVelocity_def`, `isSonicVelocity_def`, `isSupersonicVelocity_def`,
  `isSubsonicVelocity_iff`, `isSonicVelocity_iff`, `isSupersonicVelocity_iff`,
  `isSubsonicVelocity_one_div_iff`, `isSonicVelocity_one_div_iff`,
  `isSupersonicVelocity_one_div_iff`, `IsClassicalSteadySystem`, `isClassicalSteadySystem_def`,
  `IsClassicalSteadySystem.reflect`, `isClassicalSteadySystem_one_iff`, `IsSonicSubsonicPair`,
  `isSonicSubsonicPair_def`, `IsSonicSubsonicPair.continuousOn`.
* Definition 1.1 (`\label{def1}`, `\eqref{eq9}`): `IsInteriorSubsonicSolution`,
  `isInteriorSubsonicSolution_def`, `IsInteriorSubsonicSolution.continuousOn`,
  `isInteriorSubsonicSolution_iff_ae`.
* Equation `(1.10)` (`\eqref{eq10}`) and Section 2–3 properties of `F` and `f = F⁻¹`
  (`\eqref{eq31}`–`\eqref{eq36}`, `\eqref{eq46}`, `\eqref{eq57}`): `potentialF`, `potentialF_def`,
  `potentialF_one`, `hasDerivAt_potentialF`, `hasDerivAt_potentialF_factored`, `deriv_potentialF`,
  `strictMonoOn_potentialF`, `continuousOn_potentialF`, `half_le_potentialF`,
  `half_lt_potentialF_iff`, `tendsto_potentialF_atTop`, `surjOn_potentialF_Ici`,
  `potentialPsiExt`, `potentialPsiDerivExt`, `potentialPsiExt_def`, `potentialPsiDerivExt_def`,
  `potentialPsiExt_of_nonneg`, `potentialPsiExt_zero`, `potentialPsiDerivExt_zero`,
  `potentialPsiExt_sq_sub_one`, `potentialPsiDerivExt_sq_sub_one`, `hasDerivAt_potentialPsiExt`,
  `deriv_potentialPsiExt`, `contDiff_potentialPsiExt`, `potentialPsiDerivExt_pos`,
  `potentialPsiDerivExt_le_one`, `lipschitzWith_potentialPsiExt`, `antitone_potentialPsiDerivExt`,
  `div_le_potentialPsiDerivExt`, `potentialInv`, `potentialInv_half`, `potentialInv_of_le_half`,
  `one_le_potentialInv`, `potentialF_potentialInv`, `potentialInv_potentialF`,
  `one_lt_potentialInv_iff`, `potentialInv_le_iff`, `le_potentialInv_iff`,
  `strictMonoOn_potentialInv`, `monotone_potentialInv`, `continuous_potentialInv`,
  `hasDerivAt_potentialInv`, `deriv_potentialInv`, `contDiffAt_potentialInv`,
  `contDiffOn_potentialInv_Ioi`, `contDiffOn_two_potentialInv_Ioi`, `potentialF_sub_half_le_sq`,
  `mul_sq_sub_le_potentialF_sub`, `mul_sq_le_potentialF_sub_half`, `potentialInv_sub_sq_le`,
  `sqrt_sub_half_le_potentialInv_sub_one`, `potentialInv_sub_one_le_sqrt`, `deriv_potentialInv_le`,
  `transformedPotential`, `transformedPotential_def`, `transformedPotential_apply`,
  `IsTransformedWeakSolution`, `isTransformedWeakSolution_def`,
  `IsTransformedWeakSolution.continuousOn`, `isTransformedWeakSolution_iff_ae`.
* Remark 1.2 (`\label{r2}`): `IsPureSubsonicSolution`, `isPureSubsonicSolution_def`,
  `IsPureSubsonicSolution.continuousOn`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2409_00990

/-! ### 1. Isothermal Hydrodynamic Reductions and Reflection Symmetry -/

/-- Isothermal pressure-density law `P(ρ) = T ρ` at constant temperature `T` and electron
density `ρ`. -/
def isothermalPressure (T ρ : ℝ) : ℝ := T * ρ

/-- Unfolding identity for `isothermalPressure`. -/
theorem isothermalPressure_def (T ρ : ℝ) : isothermalPressure T ρ = T * ρ := by rfl

/-- Isothermal pressure vanishes at zero density. -/
@[simp, grind =]
theorem isothermalPressure_zero_right (T : ℝ) : isothermalPressure T 0 = 0 :=
  mul_zero T

/-- Isothermal pressure vanishes at zero temperature. -/
@[simp, grind =]
theorem isothermalPressure_zero_left (ρ : ℝ) : isothermalPressure 0 ρ = 0 :=
  zero_mul ρ

/-- At unit temperature `T = 1`, isothermal pressure equals the electron density `ρ`. -/
@[simp, grind =]
theorem isothermalPressure_one_left (ρ : ℝ) : isothermalPressure 1 ρ = ρ :=
  one_mul ρ

/-- At unit density `ρ = 1`, isothermal pressure equals the temperature `T`. -/
@[simp, grind =]
theorem isothermalPressure_one_right (T : ℝ) : isothermalPressure T 1 = T :=
  mul_one T

/-- The derivative of `ρ ↦ isothermalPressure T ρ` with respect to density `ρ` is `T`. -/
theorem hasDerivAt_isothermalPressure (T ρ : ℝ) :
    HasDerivAt (isothermalPressure T) T ρ := by
  change HasDerivAt (fun y ↦ T * y) T ρ
  simpa only [mul_one, id_eq] using (hasDerivAt_id ρ).const_mul T

/-- Isothermal sound speed `c = √T` associated with constant temperature `T`. -/
def soundSpeed (T : ℝ) : ℝ := Real.sqrt T

/-- Unfolding identity for `soundSpeed`. -/
theorem soundSpeed_def (T : ℝ) : soundSpeed T = Real.sqrt T := by rfl

/-- At zero temperature, the isothermal sound speed vanishes. -/
@[simp, grind =]
theorem soundSpeed_zero : soundSpeed 0 = 0 := Real.sqrt_zero

/-- At normalized temperature `T = 1`, the isothermal sound speed is `1`. -/
@[simp, grind =]
theorem soundSpeed_one : soundSpeed 1 = 1 := Real.sqrt_one

/-- For positive temperature `T > 0`, the isothermal sound speed `√T` is positive. -/
theorem soundSpeed_pos {T : ℝ} (hT : 0 < T) : 0 < soundSpeed T :=
  Real.sqrt_pos.2 hT

/-- For nonnegative temperature `T ≥ 0`, the squared sound speed equals `T`. -/
theorem soundSpeed_sq {T : ℝ} (hT : 0 ≤ T) : soundSpeed T ^ 2 = T :=
  Real.sq_sqrt hT

/-- A fluid velocity `u` is subsonic at temperature `T` when `u < √T`. -/
def IsSubsonicVelocity (T u : ℝ) : Prop := u < soundSpeed T

/-- Unfolding identity for `IsSubsonicVelocity`. -/
theorem isSubsonicVelocity_def (T u : ℝ) :
    IsSubsonicVelocity T u = (u < soundSpeed T) := by rfl

/-- Equivalence characterizing `IsSubsonicVelocity`. -/
@[simp, grind =]
theorem isSubsonicVelocity_iff (T u : ℝ) :
    IsSubsonicVelocity T u ↔ u < soundSpeed T := by rfl

/-- A fluid velocity `u` is sonic at temperature `T` when `u = √T`. -/
def IsSonicVelocity (T u : ℝ) : Prop := u = soundSpeed T

/-- Unfolding identity for `IsSonicVelocity`. -/
theorem isSonicVelocity_def (T u : ℝ) :
    IsSonicVelocity T u = (u = soundSpeed T) := by rfl

/-- Equivalence characterizing `IsSonicVelocity`. -/
@[simp, grind =]
theorem isSonicVelocity_iff (T u : ℝ) :
    IsSonicVelocity T u ↔ u = soundSpeed T := by rfl

/-- A fluid velocity `u` is supersonic at temperature `T` when `√T < u`. -/
def IsSupersonicVelocity (T u : ℝ) : Prop := soundSpeed T < u

/-- Unfolding identity for `IsSupersonicVelocity`. -/
theorem isSupersonicVelocity_def (T u : ℝ) :
    IsSupersonicVelocity T u = (soundSpeed T < u) := by rfl

/-- Equivalence characterizing `IsSupersonicVelocity`. -/
@[simp, grind =]
theorem isSupersonicVelocity_iff (T u : ℝ) :
    IsSupersonicVelocity T u ↔ soundSpeed T < u := by rfl

/-- Under normalized parameters `T = 1` and `J = 1`, a positive density `ρ > 0` corresponds to
subsonic velocity `u = 1 / ρ` if and only if `1 < ρ`. -/
theorem isSubsonicVelocity_one_div_iff {ρ : ℝ} (hρ : 0 < ρ) :
    IsSubsonicVelocity 1 (1 / ρ) ↔ 1 < ρ := by
  simp only [isSubsonicVelocity_iff, soundSpeed_one]
  rw [div_lt_iff₀ hρ, one_mul]

/-- Under normalized parameters `T = 1` and `J = 1`, the velocity `u = 1 / ρ` is sonic if and only
if `ρ = 1`. -/
theorem isSonicVelocity_one_div_iff {ρ : ℝ} :
    IsSonicVelocity 1 (1 / ρ) ↔ ρ = 1 := by
  simp [one_div, inv_eq_one]

/-- Under normalized parameters `T = 1` and `J = 1`, a positive density `ρ > 0` corresponds to
supersonic velocity `u = 1 / ρ` if and only if `ρ < 1`. -/
theorem isSupersonicVelocity_one_div_iff {ρ : ℝ} (hρ : 0 < ρ) :
    IsSupersonicVelocity 1 (1 / ρ) ↔ ρ < 1 := by
  simp only [isSupersonicVelocity_iff, soundSpeed_one]
  rw [lt_div_iff₀ hρ, one_mul]

/-- Classical stationary isothermal Euler–Poisson system on `(0, 1)` with temperature `T`,
relaxation time `τ`, constant current density `J`, doping profile `b`, positive electron density
`ρ`, and electric field `E`:
`(J² / ρ + P(ρ))_x = ρ E - J / τ` and `E_x = ρ - b` pointwise on `(0, 1)`. -/
def IsClassicalSteadySystem (T τ J : ℝ) (b ρ E : ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo (0 : ℝ) 1, 0 < ρ x) ∧
  DifferentiableOn ℝ ρ (Ioo 0 1) ∧
  DifferentiableOn ℝ E (Ioo 0 1) ∧
  (∀ x ∈ Ioo (0 : ℝ) 1,
    deriv (fun y ↦ J ^ 2 / ρ y + isothermalPressure T (ρ y)) x = ρ x * E x - J / τ) ∧
  (∀ x ∈ Ioo (0 : ℝ) 1, deriv E x = ρ x - b x)

/-- Unfolding identity for `IsClassicalSteadySystem`. -/
theorem isClassicalSteadySystem_def (T τ J : ℝ) (b ρ E : ℝ → ℝ) :
    IsClassicalSteadySystem T τ J b ρ E ↔
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < ρ x) ∧
      DifferentiableOn ℝ ρ (Ioo 0 1) ∧
      DifferentiableOn ℝ E (Ioo 0 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        deriv (fun y ↦ J ^ 2 / ρ y + isothermalPressure T (ρ y)) x = ρ x * E x - J / τ) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, deriv E x = ρ x - b x) := by rfl

private theorem sub_one_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    1 - x ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Spatial reflection symmetry of the classical stationary Euler–Poisson system on `(0, 1)`:
if `(ρ, E)` solves the stationary system for `(T, τ, J, b)`, then `(x ↦ ρ(1 - x), x ↦ -E(1 - x))`
solves the stationary system for `(T, τ, -J, x ↦ b(1 - x))`. -/
theorem IsClassicalSteadySystem.reflect {T τ J : ℝ} {b ρ E : ℝ → ℝ}
    (h : IsClassicalSteadySystem T τ J b ρ E) :
    IsClassicalSteadySystem T τ (-J) (fun x ↦ b (1 - x))
      (fun x ↦ ρ (1 - x)) (fun x ↦ -E (1 - x)) := by
  rcases h with ⟨hρpos, hρdiff, hEdiff, hmom, hpois⟩
  have hreflDiff : DifferentiableOn ℝ (fun x : ℝ ↦ 1 - x) (Ioo 0 1) :=
    (differentiableOn_const 1).sub differentiableOn_id
  have hreflMaps : MapsTo (fun x : ℝ ↦ 1 - x) (Ioo 0 1) (Ioo 0 1) :=
    fun _ hx ↦ sub_one_mem_Ioo hx
  refine ⟨fun x hx ↦ hρpos (1 - x) (sub_one_mem_Ioo hx),
    hρdiff.comp hreflDiff hreflMaps,
    (hEdiff.comp hreflDiff hreflMaps).neg, ?_, ?_⟩
  · intro x hx
    have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := sub_one_mem_Ioo hx
    let flux : ℝ → ℝ := fun y ↦ J ^ 2 / ρ y + isothermalPressure T (ρ y)
    have hρat : DifferentiableAt ℝ ρ (1 - x) :=
      hρdiff.differentiableAt (isOpen_Ioo.mem_nhds hx')
    have hfluxAt : DifferentiableAt ℝ flux (1 - x) := by
      refine ((differentiableAt_const (J ^ 2)).div hρat (hρpos (1 - x) hx').ne').add ?_
      exact (differentiableAt_const T).mul hρat
    have hreflAt : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      have hsub := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      simpa only [zero_sub, id_eq] using hsub
    have hcomp : HasDerivAt (fun y ↦ flux (1 - y)) (deriv flux (1 - x) * (-1)) x :=
      hfluxAt.hasDerivAt.comp x hreflAt
    have heq : (fun y ↦ (-J) ^ 2 / ρ (1 - y) + isothermalPressure T (ρ (1 - y))) =
        fun y ↦ flux (1 - y) := by
      funext y
      simp [flux]
    rw [heq, hcomp.deriv, hmom (1 - x) hx']
    ring
  · intro x hx
    have hx' : 1 - x ∈ Ioo (0 : ℝ) 1 := sub_one_mem_Ioo hx
    have hEat : DifferentiableAt ℝ E (1 - x) :=
      hEdiff.differentiableAt (isOpen_Ioo.mem_nhds hx')
    have hreflAt : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      have hsub := (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
      simpa only [zero_sub, id_eq] using hsub
    have hcomp : HasDerivAt (fun y ↦ -E (1 - y)) (-(deriv E (1 - x) * (-1))) x :=
      (hEat.hasDerivAt.comp x hreflAt).fun_neg
    rw [hcomp.deriv, hpois (1 - x) hx']
    ring

/-- Under the normalization `T = 1` and `J = 1`, the classical stationary Euler–Poisson system on
`(0, 1)` is equivalent to `(1 / ρ - 1 / ρ³) ρ_x = E - 1 / (τ ρ)` and `E_x = ρ - b`. -/
theorem isClassicalSteadySystem_one_iff (τ : ℝ) (b ρ E : ℝ → ℝ) :
    IsClassicalSteadySystem 1 τ 1 b ρ E ↔
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < ρ x) ∧
      DifferentiableOn ℝ ρ (Ioo 0 1) ∧
      DifferentiableOn ℝ E (Ioo 0 1) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1,
        (1 / ρ x - 1 / ρ x ^ 3) * deriv ρ x = E x - 1 / (τ * ρ x)) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, deriv E x = ρ x - b x) := by
  refine and_congr_right fun hρpos ↦ and_congr_right fun hρdiff ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun x hx ↦ ?_
  have hρne : ρ x ≠ 0 := (hρpos x hx).ne'
  have hρat : HasDerivAt ρ (deriv ρ x) x :=
    (hρdiff.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hderiv : deriv (fun y ↦ (1 : ℝ) ^ 2 / ρ y + isothermalPressure 1 (ρ y)) x =
      (-deriv ρ x / ρ x ^ 2) + deriv ρ x := by
    have h1 : HasDerivAt (fun y ↦ (ρ y)⁻¹ + ρ y) (-deriv ρ x / ρ x ^ 2 + deriv ρ x) x :=
      (hρat.inv hρne).fun_add hρat
    have hfun : (fun y ↦ (1 : ℝ) ^ 2 / ρ y + isothermalPressure 1 (ρ y)) =
        fun y ↦ (ρ y)⁻¹ + ρ y := by
      funext y
      simp [one_div]
    rw [hfun, h1.deriv]
  rw [hderiv]
  constructor <;> intro h
  · have hmul : (1 / ρ x - 1 / ρ x ^ 3) * deriv ρ x =
        ((-deriv ρ x / ρ x ^ 2) + deriv ρ x) / ρ x := by
      field_simp
      ring
    rw [hmul, h]
    field_simp
  · have hmul : (-deriv ρ x / ρ x ^ 2) + deriv ρ x =
        ρ x * ((1 / ρ x - 1 / ρ x ^ 3) * deriv ρ x) := by
      field_simp
      ring
    rw [hmul, h]
    field_simp

/-! ### 2. Doping Profile Essential Bounds on `(0, 1)` -/

/-- Essential infimum `b̲ = \mathrm{ess\,inf}_{x ∈ (0, 1)} b(x)` of a doping profile `b` with
respect to Lebesgue measure restricted to `(0, 1)`. -/
def dopingLower (b : ℝ → ℝ) : ℝ :=
  essInf b (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Unfolding identity for `dopingLower`. -/
theorem dopingLower_def (b : ℝ → ℝ) :
    dopingLower b = essInf b (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by rfl

/-- Essential supremum `b̄ = \mathrm{ess\,sup}_{x ∈ (0, 1)} b(x)` of a doping profile `b` with
respect to Lebesgue measure restricted to `(0, 1)`. -/
def dopingUpper (b : ℝ → ℝ) : ℝ :=
  essSup b (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Unfolding identity for `dopingUpper`. -/
theorem dopingUpper_def (b : ℝ → ℝ) :
    dopingUpper b = essSup b (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by rfl

private theorem restrict_Ioo_zero_one_ne_zero :
    (volume.restrict (Ioo (0 : ℝ) 1) : Measure ℝ) ≠ 0 := by
  intro h
  have h1 : (volume.restrict (Ioo (0 : ℝ) 1)) univ = 0 := by simp [h]
  rw [Measure.restrict_apply_univ, Real.volume_Ioo] at h1
  norm_num at h1

private theorem ae_restrict_Ioo_zero_one_neBot :
    (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
  ae_neBot.2 restrict_Ioo_zero_one_ne_zero

/-- Every `L^∞(0, 1)` function is essentially bounded above with respect to Lebesgue measure on
`(0, 1)`. -/
theorem isBoundedUnder_le_of_memLp_top {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) :
    IsBoundedUnder (· ≤ ·) (ae (volume.restrict (Ioo (0 : ℝ) 1))) b := by
  refine ⟨lpNorm b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)), eventually_map.2 ?_⟩
  filter_upwards [ae_le_lpNorm_exponent_top hb] with x hx
  exact (abs_le.mp (Real.norm_eq_abs (b x) ▸ hx)).2

/-- Every `L^∞(0, 1)` function is essentially bounded below (`≥`) with respect to Lebesgue measure
on `(0, 1)`. -/
theorem isBoundedUnder_ge_of_memLp_top {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) :
    IsBoundedUnder (· ≥ ·) (ae (volume.restrict (Ioo (0 : ℝ) 1))) b := by
  refine ⟨-lpNorm b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)), eventually_map.2 ?_⟩
  filter_upwards [ae_le_lpNorm_exponent_top hb] with x hx
  exact (abs_le.mp (Real.norm_eq_abs (b x) ▸ hx)).1

/-- Every `L^∞(0, 1)` function is cobounded under `(· ≤ ·)` along the almost-everywhere filter on
`(0, 1)`. -/
theorem isCoboundedUnder_le_of_memLp_top {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) :
    IsCoboundedUnder (· ≤ ·) (ae (volume.restrict (Ioo (0 : ℝ) 1))) b := by
  have hne := ae_restrict_Ioo_zero_one_neBot
  have hae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      -lpNorm b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) ≤ b x := by
    filter_upwards [ae_le_lpNorm_exponent_top hb] with x hx
    exact (abs_le.mp (Real.norm_eq_abs (b x) ▸ hx)).1
  exact IsCoboundedUnder.of_frequently_ge hae.frequently

/-- Every `L^∞(0, 1)` function is cobounded under `(· ≥ ·)` along the almost-everywhere filter on
`(0, 1)`. -/
theorem isCoboundedUnder_ge_of_memLp_top {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) :
    IsCoboundedUnder (· ≥ ·) (ae (volume.restrict (Ioo (0 : ℝ) 1))) b := by
  have hne := ae_restrict_Ioo_zero_one_neBot
  have hae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      b x ≤ lpNorm b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
    filter_upwards [ae_le_lpNorm_exponent_top hb] with x hx
    exact (abs_le.mp (Real.norm_eq_abs (b x) ▸ hx)).2
  exact IsCoboundedUnder.of_frequently_le hae.frequently

/-- For `b ∈ L^∞(0, 1)`, `dopingLower b ≤ b x` for almost every `x ∈ (0, 1)`. -/
theorem ae_dopingLower_le {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), dopingLower b ≤ b x :=
  ae_essInf_le (isBoundedUnder_ge_of_memLp_top hb)

/-- For `b ∈ L^∞(0, 1)`, `b x ≤ dopingUpper b` for almost every `x ∈ (0, 1)`. -/
theorem ae_le_dopingUpper {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), b x ≤ dopingUpper b :=
  ae_le_essSup (isBoundedUnder_le_of_memLp_top hb)

/-- For `b ∈ L^∞(0, 1)`, the essential infimum on `(0, 1)` does not exceed the essential
supremum. -/
theorem dopingLower_le_dopingUpper {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) :
    dopingLower b ≤ dopingUpper b := by
  have hne := ae_restrict_Ioo_zero_one_neBot
  obtain ⟨x, hlow, hupp⟩ := ((ae_dopingLower_le hb).and (ae_le_dopingUpper hb)).exists
  exact hlow.trans hupp

/-- Any almost-everywhere lower bound `c` for `b ∈ L^∞(0, 1)` on `(0, 1)` is at most
`dopingLower b`. -/
theorem le_dopingLower_of_ae_le {b : ℝ → ℝ} {c : ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hc : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), c ≤ b x) :
    c ≤ dopingLower b :=
  le_essInf_of_ae_le c hc (isCoboundedUnder_ge_of_memLp_top hb)

/-- Any almost-everywhere upper bound `c` for `b ∈ L^∞(0, 1)` on `(0, 1)` bounds
`dopingUpper b` above. -/
theorem dopingUpper_le_of_ae_le {b : ℝ → ℝ} {c : ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1)))
    (hc : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), b x ≤ c) :
    dopingUpper b ≤ c :=
  essSup_le_of_ae_le c hc (isCoboundedUnder_le_of_memLp_top hb)

/-- If a subsonic doping profile `b ∈ L^∞(0, 1)` satisfies `1 < dopingLower b`, then
`1 < dopingUpper b`. -/
theorem one_lt_dopingUpper {b : ℝ → ℝ}
    (hb : MemLp b ⊤ (volume.restrict (Ioo (0 : ℝ) 1))) (hsub : 1 < dopingLower b) :
    1 < dopingUpper b :=
  hsub.trans_le (dopingLower_le_dopingUpper hb)

/-- The essential infimum of a constant profile on `(0, 1)` equals that constant. -/
@[simp]
theorem dopingLower_const (c : ℝ) : dopingLower (fun _ ↦ c) = c :=
  essInf_const c restrict_Ioo_zero_one_ne_zero

/-- The essential supremum of a constant profile on `(0, 1)` equals that constant. -/
@[simp]
theorem dopingUpper_const (c : ℝ) : dopingUpper (fun _ ↦ c) = c :=
  essSup_const c restrict_Ioo_zero_one_ne_zero

/-! ### 3. Enthalpy-Type Potential `potentialF`, Lift `potentialPsiExt`, and Inverse -/

/-- Enthalpy-type potential `F(ρ) = \log ρ + 1 / (2 ρ²)` transforming the degenerate elliptic
density equation into a semilinear Poisson-type equation. -/
def potentialF (ρ : ℝ) : ℝ := Real.log ρ + 1 / (2 * ρ ^ 2)

/-- Unfolding identity for `potentialF`. -/
theorem potentialF_def (ρ : ℝ) : potentialF ρ = Real.log ρ + 1 / (2 * ρ ^ 2) := by rfl

/-- At the sonic density `ρ = 1`, `potentialF 1 = 1 / 2`. -/
@[simp, grind =]
theorem potentialF_one : potentialF 1 = 1 / 2 := by
  simp [potentialF]

/-- Derivative of `potentialF` at any positive density `ρ > 0`:
`F'(ρ) = 1 / ρ - 1 / ρ³`. -/
theorem hasDerivAt_potentialF {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt potentialF (1 / ρ - 1 / ρ ^ 3) ρ := by
  have hne : ρ ≠ 0 := hρ.ne'
  have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * ρ) ρ := by
    simpa using hasDerivAt_pow 2 ρ
  have hinv : HasDerivAt (fun r : ℝ ↦ (r ^ 2)⁻¹) (-(2 * ρ) / (ρ ^ 2) ^ 2) ρ :=
    hsq.inv (pow_ne_zero 2 hne)
  have hterm : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (r ^ 2)⁻¹)
      ((1 / 2 : ℝ) * (-(2 * ρ) / (ρ ^ 2) ^ 2)) ρ :=
    hinv.const_mul (1 / 2)
  have hsum := (Real.hasDerivAt_log hne).fun_add hterm
  have hfun : (fun r : ℝ ↦ Real.log r + (1 / 2 : ℝ) * (r ^ 2)⁻¹) = potentialF := by
    funext r
    rw [potentialF]
    ring
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  field_simp
  ring

/-- Factored derivative of `potentialF` at any positive density `ρ > 0`:
`F'(ρ) = (ρ + 1)(ρ - 1) / ρ³`. -/
theorem hasDerivAt_potentialF_factored {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt potentialF ((ρ + 1) * (ρ - 1) / ρ ^ 3) ρ := by
  have hne : ρ ≠ 0 := hρ.ne'
  refine (hasDerivAt_potentialF hρ).congr_deriv ?_
  field_simp
  ring

/-- Classical derivative formula `deriv potentialF ρ = (ρ + 1)(ρ - 1) / ρ³` for `ρ > 0`. -/
theorem deriv_potentialF {ρ : ℝ} (hρ : 0 < ρ) :
    deriv potentialF ρ = (ρ + 1) * (ρ - 1) / ρ ^ 3 :=
  (hasDerivAt_potentialF_factored hρ).deriv

private theorem contDiffAt_potentialF {n : WithTop ℕ∞} {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffAt ℝ n potentialF ρ := by
  have hne : ρ ≠ 0 := hρ.ne'
  have hlog : ContDiffAt ℝ n Real.log ρ := Real.contDiffAt_log.2 hne
  have hrat : ContDiffAt ℝ n (fun r : ℝ ↦ 1 / (2 * r ^ 2)) ρ :=
    contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.pow 2)) (by positivity)
  exact hlog.add hrat

/-- `potentialF` is continuous on the subsonic-sonic half-line `[1, ∞)`. -/
theorem continuousOn_potentialF : ContinuousOn potentialF (Set.Ici 1) := by
  intro ρ hρ
  exact (hasDerivAt_potentialF (lt_of_lt_of_le zero_lt_one hρ)).continuousAt.continuousWithinAt

/-- `potentialF` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_potentialF : StrictMonoOn potentialF (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) continuousOn_potentialF ?_
  intro ρ hρ
  rw [interior_Ici] at hρ
  have h1 : 1 < ρ := hρ
  have h0 : 0 < ρ := zero_lt_one.trans h1
  rw [deriv_potentialF h0]
  have hsub : 0 < ρ - 1 := sub_pos.2 h1
  positivity

/-- For every `ρ ≥ 1`, `1 / 2 ≤ potentialF ρ`. -/
theorem half_le_potentialF {ρ : ℝ} (hρ : 1 ≤ ρ) : 1 / 2 ≤ potentialF ρ := by
  rw [← potentialF_one]
  exact strictMonoOn_potentialF.monotoneOn self_mem_Ici hρ hρ

/-- For `ρ ≥ 1`, `1 / 2 < potentialF ρ` holds if and only if `1 < ρ`. -/
theorem half_lt_potentialF_iff {ρ : ℝ} (hρ : 1 ≤ ρ) :
    1 / 2 < potentialF ρ ↔ 1 < ρ := by
  rw [← potentialF_one]
  exact strictMonoOn_potentialF.lt_iff_lt self_mem_Ici hρ

/-- `potentialF ρ → +∞` as `ρ → +∞`. -/
theorem tendsto_potentialF_atTop : Filter.Tendsto potentialF Filter.atTop Filter.atTop :=
  tendsto_atTop_mono (fun ρ ↦ le_add_of_nonneg_right (by positivity)) Real.tendsto_log_atTop

/-- `potentialF` maps `[1, ∞)` surjectively onto `[1 / 2, ∞)`. -/
theorem surjOn_potentialF_Ici : Set.SurjOn potentialF (Set.Ici 1) (Set.Ici (1 / 2)) := by
  intro y hy
  obtain ⟨b, hb_ge, hfb⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (tendsto_potentialF_atTop.eventually_ge_atTop y)).exists
  have hmem : y ∈ Icc (potentialF 1) (potentialF b) := ⟨by simpa using hy, hfb⟩
  obtain ⟨x, hx, hfx⟩ :=
    intermediate_value_Icc hb_ge (continuousOn_potentialF.mono Icc_subset_Ici_self) hmem
  exact ⟨x, hx.1, hfx⟩

/-- Global `C¹` lift of `potentialF` in the quadratic variable `σ = (ρ - 1)²`, extended linearly by
`1 / 2 + σ` for `σ < 0`. -/
def potentialPsiExt (σ : ℝ) : ℝ :=
  if 0 ≤ σ then potentialF (1 + Real.sqrt σ) else 1 / 2 + σ

/-- Explicit derivative of `potentialPsiExt`, equal to `(2 + √σ) / (2 (1 + √σ)³)` for `σ ≥ 0` and
`1` for `σ < 0`. -/
def potentialPsiDerivExt (σ : ℝ) : ℝ :=
  if 0 ≤ σ then (2 + Real.sqrt σ) / (2 * (1 + Real.sqrt σ) ^ 3) else 1

/-- Unfolding identity for `potentialPsiExt`. -/
theorem potentialPsiExt_def (σ : ℝ) :
    potentialPsiExt σ = if 0 ≤ σ then potentialF (1 + Real.sqrt σ) else 1 / 2 + σ := by rfl

/-- Unfolding identity for `potentialPsiDerivExt`. -/
theorem potentialPsiDerivExt_def (σ : ℝ) :
    potentialPsiDerivExt σ =
      if 0 ≤ σ then (2 + Real.sqrt σ) / (2 * (1 + Real.sqrt σ) ^ 3) else 1 := by rfl

/-- On `[0, ∞)`, `potentialPsiExt σ = potentialF (1 + √σ)`. -/
theorem potentialPsiExt_of_nonneg {σ : ℝ} (hσ : 0 ≤ σ) :
    potentialPsiExt σ = potentialF (1 + Real.sqrt σ) := by
  rw [potentialPsiExt, ite_eq_left_iff.2 fun h ↦ (h hσ).elim]

/-- Value of `potentialPsiExt` at `0`. -/
@[simp, grind =]
theorem potentialPsiExt_zero : potentialPsiExt 0 = 1 / 2 := by
  simp [potentialPsiExt]

/-- Value of `potentialPsiDerivExt` at `0`. -/
@[simp, grind =]
theorem potentialPsiDerivExt_zero : potentialPsiDerivExt 0 = 1 := by
  norm_num [potentialPsiDerivExt]

/-- For `ρ ≥ 1`, `potentialPsiExt ((ρ - 1)²) = potentialF ρ`. -/
theorem potentialPsiExt_sq_sub_one {ρ : ℝ} (hρ : 1 ≤ ρ) :
    potentialPsiExt ((ρ - 1) ^ 2) = potentialF ρ := by
  rw [potentialPsiExt_of_nonneg (sq_nonneg _), Real.sqrt_sq (sub_nonneg.2 hρ)]
  ring_nf

/-- For `ρ ≥ 1`, `potentialPsiDerivExt ((ρ - 1)²) = (ρ + 1) / (2 ρ³)`. -/
theorem potentialPsiDerivExt_sq_sub_one {ρ : ℝ} (hρ : 1 ≤ ρ) :
    potentialPsiDerivExt ((ρ - 1) ^ 2) = (ρ + 1) / (2 * ρ ^ 3) := by
  have hsq : 0 ≤ (ρ - 1) ^ 2 := sq_nonneg _
  rw [potentialPsiDerivExt, ite_eq_left_iff.2 fun h ↦ (h hsq).elim,
    Real.sqrt_sq (sub_nonneg.2 hρ)]
  ring_nf

private theorem continuous_potentialPsiExt : Continuous potentialPsiExt := by
  refine Continuous.if_le ?_ (continuous_const.add continuous_id)
    continuous_const continuous_id ?_
  · have hinner : Continuous (fun σ : ℝ ↦ 1 + Real.sqrt σ) :=
      continuous_const.add Real.continuous_sqrt
    exact continuousOn_potentialF.comp_continuous hinner fun σ ↦
      le_add_of_nonneg_right (Real.sqrt_nonneg σ)
  · intro σ hσ
    subst hσ
    simp

private theorem continuous_potentialPsiDerivExt : Continuous potentialPsiDerivExt := by
  refine Continuous.if_le ?_ continuous_const continuous_const continuous_id ?_
  · refine (continuous_const.add Real.continuous_sqrt).div
      (continuous_const.mul ((continuous_const.add Real.continuous_sqrt).pow 3)) ?_
    intro σ
    have : 0 ≤ Real.sqrt σ := Real.sqrt_nonneg σ
    positivity
  · intro σ hσ
    subst hσ
    norm_num

/-- Global derivative of `potentialPsiExt`: for every `σ ∈ ℝ`, `potentialPsiExt` has derivative
`potentialPsiDerivExt σ` at `σ`. -/
theorem hasDerivAt_potentialPsiExt (σ : ℝ) :
    HasDerivAt potentialPsiExt (potentialPsiDerivExt σ) σ := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) ?_
    continuous_potentialPsiExt.continuousAt
    continuous_potentialPsiDerivExt.continuousAt σ
  intro y hy
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hnhds : potentialPsiExt =ᶠ[𝓝 y] fun s ↦ 1 / 2 + s := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
      have hnot : ¬ (0 : ℝ) ≤ s := not_le.2 hs
      simp [potentialPsiExt, hnot]
    have hnoty : ¬ (0 : ℝ) ≤ y := not_le.2 hlt
    simp only [potentialPsiDerivExt, hnoty, ↓reduceIte]
    exact ((hasDerivAt_id y).const_add (1 / 2)).congr_of_eventuallyEq hnhds
  · have hnhds : potentialPsiExt =ᶠ[𝓝 y] fun s ↦ potentialF (1 + Real.sqrt s) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
      exact potentialPsiExt_of_nonneg (le_of_lt hs)
    have hy0 : 0 ≤ y := hgt.le
    have hsqrt_pos : 0 < Real.sqrt y := Real.sqrt_pos.2 hgt
    have h1pos : 0 < 1 + Real.sqrt y := by positivity
    have hinner : HasDerivAt (fun s ↦ 1 + Real.sqrt s) (1 / (2 * Real.sqrt y)) y := by
      simpa using (Real.hasDerivAt_sqrt hgt.ne').const_add 1
    have hcomp := (hasDerivAt_potentialF_factored h1pos).comp y hinner
    simp only [potentialPsiDerivExt, hy0, ↓reduceIte]
    refine (hcomp.congr_of_eventuallyEq hnhds).congr_deriv ?_
    have hsqrt_ne : Real.sqrt y ≠ 0 := hsqrt_pos.ne'
    have h1ne : 1 + Real.sqrt y ≠ 0 := h1pos.ne'
    field_simp
    ring

/-- Classical derivative identity `deriv potentialPsiExt = potentialPsiDerivExt`. -/
theorem deriv_potentialPsiExt (σ : ℝ) :
    deriv potentialPsiExt σ = potentialPsiDerivExt σ :=
  (hasDerivAt_potentialPsiExt σ).deriv

/-- `potentialPsiExt` is globally `C¹` on `ℝ`. -/
theorem contDiff_potentialPsiExt : ContDiff ℝ 1 potentialPsiExt := by
  refine contDiff_one_iff_deriv.2 ⟨fun σ ↦ (hasDerivAt_potentialPsiExt σ).differentiableAt, ?_⟩
  simpa only [funext deriv_potentialPsiExt] using continuous_potentialPsiDerivExt

/-- `potentialPsiDerivExt σ` is strictly positive for all `σ ∈ ℝ`. -/
theorem potentialPsiDerivExt_pos (σ : ℝ) : 0 < potentialPsiDerivExt σ := by
  rw [potentialPsiDerivExt]
  split_ifs
  · have : 0 ≤ Real.sqrt σ := Real.sqrt_nonneg σ
    positivity
  · exact zero_lt_one

/-- `potentialPsiDerivExt σ ≤ 1` for all `σ ∈ ℝ`. -/
theorem potentialPsiDerivExt_le_one (σ : ℝ) : potentialPsiDerivExt σ ≤ 1 := by
  rw [potentialPsiDerivExt]
  split_ifs
  · set t := Real.sqrt σ
    have ht : 0 ≤ t := Real.sqrt_nonneg σ
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg t]
  · exact le_rfl

/-- `potentialPsiExt` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_potentialPsiExt : LipschitzWith 1 potentialPsiExt := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun σ ↦ (hasDerivAt_potentialPsiExt σ).differentiableAt) fun σ ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnNorm, Real.norm_eq_abs,
    deriv_potentialPsiExt, abs_of_pos (potentialPsiDerivExt_pos σ)]
  exact potentialPsiDerivExt_le_one σ

/-- `potentialPsiDerivExt` is antitone on `ℝ`. -/
theorem antitone_potentialPsiDerivExt : Antitone potentialPsiDerivExt := by
  intro σ₁ σ₂ h12
  by_cases h1 : 0 ≤ σ₁
  · have h2 : 0 ≤ σ₂ := h1.trans h12
    simp only [potentialPsiDerivExt, h1, h2, ↓reduceIte]
    set t₁ := Real.sqrt σ₁
    set t₂ := Real.sqrt σ₂
    have ht1 : 0 ≤ t₁ := Real.sqrt_nonneg σ₁
    have ht12 : t₁ ≤ t₂ := Real.sqrt_le_sqrt h12
    have ht2 : 0 ≤ t₂ := ht1.trans ht12
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : 0 ≤ t₂ - t₁ := sub_nonneg.2 ht12
    have hfact : 0 ≤ 2 * (t₂ - t₁) *
        (5 + 6 * t₁ + 6 * t₂ + 2 * t₁ ^ 2 + 5 * t₁ * t₂ + 2 * t₂ ^ 2 +
          t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) hdiff) (by positivity)
    have hid : (2 + t₁) * (2 * (1 + t₂) ^ 3) - (2 + t₂) * (2 * (1 + t₁) ^ 3) =
        2 * (t₂ - t₁) *
          (5 + 6 * t₁ + 6 * t₂ + 2 * t₁ ^ 2 + 5 * t₁ * t₂ + 2 * t₂ ^ 2 +
            t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2) := by
      ring
    linarith
  · have hnot1 : ¬ (0 : ℝ) ≤ σ₁ := h1
    have hval1 : potentialPsiDerivExt σ₁ = 1 := by simp [potentialPsiDerivExt, hnot1]
    rw [hval1]
    exact potentialPsiDerivExt_le_one σ₂

/-- For `1 ≤ B` and `σ ≤ (B - 1)²`, `(B + 1) / (2 B³) ≤ potentialPsiDerivExt σ`. -/
theorem div_le_potentialPsiDerivExt {σ B : ℝ} (hB : 1 ≤ B) (hσ : σ ≤ (B - 1) ^ 2) :
    (B + 1) / (2 * B ^ 3) ≤ potentialPsiDerivExt σ := by
  rw [← potentialPsiDerivExt_sq_sub_one hB]
  exact antitone_potentialPsiDerivExt hσ

private def potentialOrderIso : Set.Ici (1 : ℝ) ≃o Set.Ici (1 / 2 : ℝ) :=
  StrictMono.orderIsoOfSurjective
    (fun x : Set.Ici (1 : ℝ) ↦ ⟨potentialF x.1, half_le_potentialF x.2⟩)
    (fun a b hab ↦ strictMonoOn_potentialF a.2 b.2 hab)
    (fun y ↦ by
      obtain ⟨x, hx, hfx⟩ := surjOn_potentialF_Ici y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩)

private theorem potentialOrderIso_apply_val (x : Set.Ici (1 : ℝ)) :
    (potentialOrderIso x).1 = potentialF x.1 := rfl

/-- Continuous clamped inverse `f = F⁻¹` of `potentialF`: maps `y ≥ 1 / 2` to the unique `ρ ≥ 1`
satisfying `potentialF ρ = y`, and clamps `y ≤ 1 / 2` to the sonic value `1`. -/
def potentialInv (y : ℝ) : ℝ :=
  (potentialOrderIso.symm ⟨max (1 / 2) y, le_max_left (1 / 2) y⟩).1

private theorem potentialOrderIso_symm_half :
    potentialOrderIso.symm ⟨1 / 2, le_rfl⟩ = ⟨1, le_rfl⟩ := by
  apply potentialOrderIso.injective
  rw [potentialOrderIso.apply_symm_apply]
  apply Subtype.ext
  change (1 / 2 : ℝ) = (potentialOrderIso ⟨1, le_rfl⟩).1
  rw [potentialOrderIso_apply_val]
  exact potentialF_one.symm

/-- For `y ≤ 1 / 2`, `potentialInv y = 1`. -/
theorem potentialInv_of_le_half {y : ℝ} (hy : y ≤ 1 / 2) : potentialInv y = 1 := by
  have hmax : max (1 / 2) y = 1 / 2 := max_eq_left hy
  simp only [potentialInv]
  have hsub : (⟨max (1 / 2) y, le_max_left (1 / 2) y⟩ : Set.Ici (1 / 2 : ℝ)) =
      ⟨1 / 2, le_rfl⟩ := Subtype.ext hmax
  rw [hsub, potentialOrderIso_symm_half]

/-- At `y = 2⁻¹`, `potentialInv 2⁻¹ = 1`. -/
@[simp, grind =]
theorem potentialInv_inv_two : potentialInv 2⁻¹ = 1 :=
  potentialInv_of_le_half (by norm_num)

/-- At `y = 1 / 2`, `potentialInv (1 / 2) = 1`. -/
@[grind =]
theorem potentialInv_half : potentialInv (1 / 2) = 1 :=
  potentialInv_of_le_half le_rfl

/-- `1 ≤ potentialInv y` for all `y ∈ ℝ`. -/
theorem one_le_potentialInv (y : ℝ) : 1 ≤ potentialInv y :=
  (potentialOrderIso.symm ⟨max (1 / 2) y, le_max_left (1 / 2) y⟩).2

/-- Right-inverse identity `potentialF (potentialInv y) = y` for `y ≥ 1 / 2`. -/
@[grind =]
theorem potentialF_potentialInv {y : ℝ} (hy : 1 / 2 ≤ y) :
    potentialF (potentialInv y) = y := by
  have happly : potentialF (potentialInv y) = max (1 / 2) y := by
    simpa only [potentialInv, potentialOrderIso_apply_val] using
      congrArg Subtype.val
        (potentialOrderIso.apply_symm_apply ⟨max (1 / 2) y, le_max_left (1 / 2) y⟩)
  rwa [max_eq_right hy] at happly

/-- Left-inverse identity `potentialInv (potentialF ρ) = ρ` for `ρ ≥ 1`. -/
@[simp, grind =]
theorem potentialInv_potentialF {ρ : ℝ} (hρ : 1 ≤ ρ) :
    potentialInv (potentialF ρ) = ρ := by
  have hhalf : 1 / 2 ≤ potentialF ρ := half_le_potentialF hρ
  have hsub : (⟨max (1 / 2) (potentialF ρ), le_max_left (1 / 2) (potentialF ρ)⟩ :
      Set.Ici (1 / 2 : ℝ)) = potentialOrderIso ⟨ρ, hρ⟩ := by
    apply Subtype.ext
    change max (1 / 2) (potentialF ρ) = (potentialOrderIso ⟨ρ, hρ⟩).1
    rw [max_eq_right hhalf, potentialOrderIso_apply_val]
  simp only [potentialInv, hsub, OrderIso.symm_apply_apply]

/-- `potentialInv` is strictly increasing on `[1 / 2, ∞)`. -/
theorem strictMonoOn_potentialInv : StrictMonoOn potentialInv (Set.Ici (1 / 2)) := by
  intro a ha b hb hab
  have hsub : (⟨max (1 / 2) a, le_max_left (1 / 2) a⟩ : Set.Ici (1 / 2 : ℝ)) <
      ⟨max (1 / 2) b, le_max_left (1 / 2) b⟩ := by
    change max (1 / 2) a < max (1 / 2) b
    rwa [max_eq_right ha, max_eq_right hb]
  exact potentialOrderIso.symm.strictMono hsub

/-- `potentialInv` is globally monotone on `ℝ`. -/
theorem monotone_potentialInv : Monotone potentialInv := by
  intro a b hab
  have hle : (⟨max (1 / 2) a, le_max_left (1 / 2) a⟩ : Set.Ici (1 / 2 : ℝ)) ≤
      ⟨max (1 / 2) b, le_max_left (1 / 2) b⟩ :=
    max_le_max_left (1 / 2) hab
  exact potentialOrderIso.symm.monotone hle

/-- `potentialInv` is globally continuous on `ℝ`. -/
theorem continuous_potentialInv : Continuous potentialInv :=
  continuous_subtype_val.comp <|
    potentialOrderIso.symm.continuous.comp <|
      (continuous_const.max continuous_id).subtype_mk fun y ↦ le_max_left (1 / 2) y

/-- `1 < potentialInv y` holds if and only if `1 / 2 < y`. -/
theorem one_lt_potentialInv_iff {y : ℝ} : 1 < potentialInv y ↔ 1 / 2 < y := by
  constructor
  · intro h
    by_contra hle
    rw [not_lt] at hle
    rw [potentialInv_of_le_half hle] at h
    exact lt_irrefl 1 h
  · intro hy
    rw [← potentialInv_half]
    exact strictMonoOn_potentialInv self_mem_Ici hy.le hy

/-- For `1 ≤ B`, `potentialInv y ≤ B` holds if and only if `y ≤ potentialF B`. -/
theorem potentialInv_le_iff {y B : ℝ} (hB : 1 ≤ B) :
    potentialInv y ≤ B ↔ y ≤ potentialF B := by
  by_cases hy : 1 / 2 ≤ y
  · constructor
    · intro hle
      rw [← potentialF_potentialInv hy]
      exact strictMonoOn_potentialF.monotoneOn (one_le_potentialInv y) hB hle
    · intro hle
      rw [← potentialInv_potentialF hB]
      exact monotone_potentialInv hle
  · have hlt : y < 1 / 2 := not_le.mp hy
    rw [potentialInv_of_le_half hlt.le]
    exact ⟨fun _ ↦ hlt.le.trans (half_le_potentialF hB), fun _ ↦ hB⟩

/-- For `1 / 2 ≤ y` and `1 ≤ A`, `A ≤ potentialInv y` holds if and only if `potentialF A ≤ y`. -/
theorem le_potentialInv_iff {y A : ℝ} (hy : 1 / 2 ≤ y) (hA : 1 ≤ A) :
    A ≤ potentialInv y ↔ potentialF A ≤ y := by
  constructor
  · intro hle
    rw [← potentialF_potentialInv hy]
    exact strictMonoOn_potentialF.monotoneOn hA (one_le_potentialInv y) hle
  · intro hle
    rw [← potentialInv_potentialF hA]
    exact monotone_potentialInv hle

/-- Derivative of `potentialInv` on `(1 / 2, ∞)`:
`f'(y) = f(y)³ / ((f(y) + 1)(f(y) - 1))`. -/
theorem hasDerivAt_potentialInv {y : ℝ} (hy : 1 / 2 < y) :
    HasDerivAt potentialInv
      (potentialInv y ^ 3 / ((potentialInv y + 1) * (potentialInv y - 1))) y := by
  have hρ1 : 1 < potentialInv y := one_lt_potentialInv_iff.2 hy
  have hρ0 : 0 < potentialInv y := zero_lt_one.trans hρ1
  have hf'pos : 0 < (potentialInv y + 1) * (potentialInv y - 1) / potentialInv y ^ 3 := by
    have : 0 < potentialInv y - 1 := sub_pos.2 hρ1
    positivity
  have hloc : ∀ᶠ z in 𝓝 y, potentialF (potentialInv z) = z := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
    exact potentialF_potentialInv (le_of_lt hz)
  have hinv := HasDerivAt.of_local_left_inverse continuous_potentialInv.continuousAt
    (hasDerivAt_potentialF_factored hρ0) hf'pos.ne' hloc
  rwa [inv_div] at hinv

/-- Classical derivative formula for `potentialInv` on `(1 / 2, ∞)`. -/
theorem deriv_potentialInv {y : ℝ} (hy : 1 / 2 < y) :
    deriv potentialInv y =
      potentialInv y ^ 3 / ((potentialInv y + 1) * (potentialInv y - 1)) :=
  (hasDerivAt_potentialInv hy).deriv

/-- `potentialInv` is smooth (`C^n` for every `n`) at each point `y > 1 / 2`. -/
theorem contDiffAt_potentialInv {n : WithTop ℕ∞} {y : ℝ} (hy : 1 / 2 < y) :
    ContDiffAt ℝ n potentialInv y := by
  set ρ := potentialInv y
  have hρ1 : 1 < ρ := one_lt_potentialInv_iff.2 hy
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  set f' := (ρ + 1) * (ρ - 1) / ρ ^ 3
  have hf'pos : 0 < f' := by
    have : 0 < ρ - 1 := sub_pos.2 hρ1
    positivity
  have htop_ne : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have hFsmooth : ContDiffAt ℝ ⊤ potentialF ρ := contDiffAt_potentialF hρ0
  have hFequiv := (hasDerivAt_potentialF_factored hρ0).hasFDerivAt_equiv hf'pos.ne'
  have hstrict := hFsmooth.hasStrictFDerivAt hFequiv htop_ne
  have hleft : ∀ᶠ x in 𝓝 ρ, potentialInv (potentialF x) = x := by
    filter_upwards [isOpen_Ioi.mem_nhds hρ1] with x hx
    exact potentialInv_potentialF (le_of_lt hx)
  have hlocEq : potentialInv =ᶠ[𝓝 (potentialF ρ)]
      hFsmooth.localInverse hFequiv htop_ne :=
    hstrict.localInverse_unique hleft
  have hyEq : potentialF ρ = y := potentialF_potentialInv hy.le
  have htop : ContDiffAt ℝ ⊤ potentialInv y := by
    rw [← hyEq]
    exact (hFsmooth.to_localInverse hFequiv htop_ne).congr_of_eventuallyEq hlocEq
  exact htop.of_le le_top

/-- `potentialInv` is `C¹` on `(1 / 2, ∞)`. -/
theorem contDiffOn_potentialInv_Ioi : ContDiffOn ℝ 1 potentialInv (Set.Ioi (1 / 2)) :=
  fun _ hy ↦ (contDiffAt_potentialInv hy).contDiffWithinAt

/-- `potentialInv` is `C²` on `(1 / 2, ∞)`. -/
theorem contDiffOn_two_potentialInv_Ioi : ContDiffOn ℝ 2 potentialInv (Set.Ioi (1 / 2)) :=
  fun _ hy ↦ (contDiffAt_potentialInv hy).contDiffWithinAt

/-- Upper quadratic bound `F(ρ) - 1 / 2 ≤ (ρ - 1)²` for all `ρ ≥ 1`. -/
theorem potentialF_sub_half_le_sq {ρ : ℝ} (hρ : 1 ≤ ρ) :
    potentialF ρ - 1 / 2 ≤ (ρ - 1) ^ 2 := by
  have hlip := lipschitzWith_potentialPsiExt.dist_le_mul ((ρ - 1) ^ 2) 0
  rw [NNReal.coe_one, one_mul, potentialPsiExt_sq_sub_one hρ, potentialPsiExt_zero,
    Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (ρ - 1))] at hlip
  exact (le_abs_self _).trans hlip

/-- Uniform quadratic difference lower bound on `[1, B]`: for `1 ≤ r ≤ a ≤ B`,
`((B + 1) / (2 B³)) (a - r)² ≤ F(a) - F(r)`. -/
theorem mul_sq_sub_le_potentialF_sub {r a B : ℝ} (hr : 1 ≤ r) (hra : r ≤ a) (haB : a ≤ B) :
    (B + 1) / (2 * B ^ 3) * (a - r) ^ 2 ≤ potentialF a - potentialF r := by
  have hB : 1 ≤ B := hr.trans (hra.trans haB)
  set c := (B + 1) / (2 * B ^ 3)
  have hc_pos : 0 < c := by positivity
  set σ₁ := (r - 1) ^ 2
  set σ₂ := (a - 1) ^ 2
  have hσ12 : σ₁ ≤ σ₂ :=
    pow_le_pow_left₀ (sub_nonneg.2 hr) (sub_le_sub_right hra 1) 2
  have hσ2B : σ₂ ≤ (B - 1) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.2 (hr.trans hra)) (sub_le_sub_right haB 1) 2
  let g : ℝ → ℝ := fun s ↦ potentialPsiExt s - c * s
  have hg_mono : MonotoneOn g (Iic ((B - 1) ^ 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic _) ?_ ?_ ?_
    · exact (continuous_potentialPsiExt.sub (continuous_const.mul continuous_id)).continuousOn
    · exact fun s _ ↦ ((hasDerivAt_potentialPsiExt s).differentiableAt.sub
        (differentiableAt_id.const_mul c)).differentiableWithinAt
    · intro s hs
      rw [interior_Iic] at hs
      have hlin : HasDerivAt (fun y : ℝ ↦ c * y) c s := by
        simpa only [mul_one, id_eq] using (hasDerivAt_id s).const_mul c
      have hd : HasDerivAt g (potentialPsiDerivExt s - c) s :=
        (hasDerivAt_potentialPsiExt s).fun_sub hlin
      rw [hd.deriv]
      exact sub_nonneg.2 (div_le_potentialPsiDerivExt hB hs.le)
  have hstep : g σ₁ ≤ g σ₂ := hg_mono (hσ12.trans hσ2B) hσ2B hσ12
  have hdiff_le : (a - r) ^ 2 ≤ σ₂ - σ₁ := by
    have : 0 ≤ 2 * (a - r) * (r - 1) := by nlinarith
    dsimp [σ₁, σ₂]
    linarith
  have hc_step : c * (a - r) ^ 2 ≤ c * (σ₂ - σ₁) :=
    mul_le_mul_of_nonneg_left hdiff_le hc_pos.le
  have hpsi : c * (σ₂ - σ₁) ≤ potentialF a - potentialF r := by
    dsimp [g] at hstep
    rw [potentialPsiExt_sq_sub_one (hr.trans hra), potentialPsiExt_sq_sub_one hr] at hstep
    linarith
  exact hc_step.trans hpsi

/-- Lower quadratic bound `((B + 1) / (2 B³)) (ρ - 1)² ≤ F(ρ) - 1 / 2` for `1 ≤ ρ ≤ B`. -/
theorem mul_sq_le_potentialF_sub_half {ρ B : ℝ} (hρ : 1 ≤ ρ) (hρB : ρ ≤ B) :
    (B + 1) / (2 * B ^ 3) * (ρ - 1) ^ 2 ≤ potentialF ρ - 1 / 2 := by
  simpa using mul_sq_sub_le_potentialF_sub le_rfl hρ hρB

/-- Inverse Hölder-`1/2` difference estimate: for `1 / 2 ≤ w ≤ u ≤ F(B)` with `1 ≤ B`,
`(f(u) - f(w))² ≤ (2 B³ / (B + 1)) (u - w)`. -/
theorem potentialInv_sub_sq_le {w u B : ℝ} (hw : 1 / 2 ≤ w) (hwu : w ≤ u) (hB : 1 ≤ B)
    (huB : u ≤ potentialF B) :
    (potentialInv u - potentialInv w) ^ 2 ≤ 2 * B ^ 3 / (B + 1) * (u - w) := by
  have hu : 1 / 2 ≤ u := hw.trans hwu
  have hr : 1 ≤ potentialInv w := one_le_potentialInv w
  have hra : potentialInv w ≤ potentialInv u := monotone_potentialInv hwu
  have haB : potentialInv u ≤ B := (potentialInv_le_iff hB).2 huB
  have hlow := mul_sq_sub_le_potentialF_sub hr hra haB
  rw [potentialF_potentialInv hu, potentialF_potentialInv hw] at hlow
  have hB1 : 0 < B + 1 := by positivity
  have hB3 : 0 < 2 * B ^ 3 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlow (div_nonneg hB3.le hB1.le)
  have hcancel : 2 * B ^ 3 / (B + 1) *
      ((B + 1) / (2 * B ^ 3) * (potentialInv u - potentialInv w) ^ 2) =
      (potentialInv u - potentialInv w) ^ 2 := by
    field_simp
  rwa [hcancel] at hmul

/-- Lower square-root bound `√(u - 1 / 2) ≤ f(u) - 1` for all `u ≥ 1 / 2`. -/
theorem sqrt_sub_half_le_potentialInv_sub_one {u : ℝ} (hu : 1 / 2 ≤ u) :
    Real.sqrt (u - 1 / 2) ≤ potentialInv u - 1 := by
  have hρ : 1 ≤ potentialInv u := one_le_potentialInv u
  have hsq := potentialF_sub_half_le_sq hρ
  rw [potentialF_potentialInv hu] at hsq
  calc Real.sqrt (u - 1 / 2)
      ≤ Real.sqrt ((potentialInv u - 1) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = potentialInv u - 1 := Real.sqrt_sq (sub_nonneg.2 hρ)

/-- Upper square-root bound `f(u) - 1 ≤ √(2 B³ / (B + 1)) √(u - 1 / 2)` for
`1 / 2 ≤ u ≤ F(B)` with `1 ≤ B`. -/
theorem potentialInv_sub_one_le_sqrt {u B : ℝ} (hu : 1 / 2 ≤ u) (hB : 1 ≤ B)
    (huB : u ≤ potentialF B) :
    potentialInv u - 1 ≤ Real.sqrt (2 * B ^ 3 / (B + 1)) * Real.sqrt (u - 1 / 2) := by
  have hρ : 1 ≤ potentialInv u := one_le_potentialInv u
  have hsq := potentialInv_sub_sq_le le_rfl hu hB huB
  rw [potentialInv_half] at hsq
  have hcoef : 0 ≤ 2 * B ^ 3 / (B + 1) := by positivity
  calc potentialInv u - 1
      = Real.sqrt ((potentialInv u - 1) ^ 2) := (Real.sqrt_sq (sub_nonneg.2 hρ)).symm
    _ ≤ Real.sqrt (2 * B ^ 3 / (B + 1) * (u - 1 / 2)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (2 * B ^ 3 / (B + 1)) * Real.sqrt (u - 1 / 2) := Real.sqrt_mul hcoef _

/-- Singular derivative bound `f'(u) ≤ B³ / (2 √(u - 1 / 2))` for `1 / 2 < u ≤ F(B)` with
`1 ≤ B`. -/
theorem deriv_potentialInv_le {u B : ℝ} (hu : 1 / 2 < u) (hB : 1 ≤ B)
    (huB : u ≤ potentialF B) :
    deriv potentialInv u ≤ B ^ 3 / (2 * Real.sqrt (u - 1 / 2)) := by
  rw [deriv_potentialInv hu]
  set ρ := potentialInv u
  have hρ1 : 1 < ρ := one_lt_potentialInv_iff.2 hu
  have hρB : ρ ≤ B := (potentialInv_le_iff hB).2 huB
  have hsqrt_pos : 0 < Real.sqrt (u - 1 / 2) := Real.sqrt_pos.2 (sub_pos.2 hu)
  have hsqrt_le : Real.sqrt (u - 1 / 2) ≤ ρ - 1 :=
    sqrt_sub_half_le_potentialInv_sub_one hu.le
  have hnum : ρ ^ 3 ≤ B ^ 3 := pow_le_pow_left₀ (by linarith) hρB 3
  have hden : 2 * Real.sqrt (u - 1 / 2) ≤ (ρ + 1) * (ρ - 1) :=
    mul_le_mul (by linarith) hsqrt_le hsqrt_pos.le (by linarith)
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

/-! ### 4. Weak Solution Formulations on `(0, 1)` -/

/-- Interior subsonic weak solution `ρ` of the stationary Euler–Poisson equation on `[0, 1]` with
sonic boundary data `ρ(0) = ρ(1) = 1`, relaxation time `τ`, and doping profile `b`:
`ρ ≥ 1` on `[0, 1]`, `(ρ - 1)²` is the continuous representative of a class `S ∈ H¹₀(0, 1)`, and
the weak formulation holds against every test class `φ ∈ H¹₀(0, 1)`. -/
def IsInteriorSubsonicSolution (τ : ℝ) (b ρ : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ρ x) ∧
  ρ 0 = 1 ∧
  ρ 1 = 1 ∧
  ∃ S : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
    S ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ∧
    (∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1),
      (ρ x - 1) ^ 2 = TauCeti.W1p.intervalRepresentativeL zero_lt_one S ⟨x, hx⟩) ∧
    ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      φ ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →
      (∫ x in Set.Ioo (0 : ℝ) 1,
        ((ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)) *
          TauCeti.W1p.gradient φ x) +
      (∫ x in Set.Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φ x) = 0

/-- Unfolding identity for `IsInteriorSubsonicSolution`. -/
theorem isInteriorSubsonicSolution_def (τ : ℝ) (b ρ : ℝ → ℝ) :
    IsInteriorSubsonicSolution τ b ρ ↔
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ρ x) ∧
      ρ 0 = 1 ∧
      ρ 1 = 1 ∧
      ∃ S : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        S ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ∧
        (∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1),
          (ρ x - 1) ^ 2 = TauCeti.W1p.intervalRepresentativeL zero_lt_one S ⟨x, hx⟩) ∧
        ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
          φ ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →
          (∫ x in Set.Ioo (0 : ℝ) 1,
            ((ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)) *
              TauCeti.W1p.gradient φ x) +
          (∫ x in Set.Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φ x) = 0 := by rfl

/-- Every interior subsonic weak solution `ρ` is continuous on `[0, 1]`. -/
theorem IsInteriorSubsonicSolution.continuousOn {τ : ℝ} {b ρ : ℝ → ℝ}
    (h : IsInteriorSubsonicSolution τ b ρ) :
    ContinuousOn ρ (Set.Icc (0 : ℝ) 1) := by
  rcases h with ⟨hρ1, _, _, S, _, hSrep, _⟩
  let g : ℝ → ℝ := fun x ↦ 1 + Real.sqrt
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one S (projIcc 0 1 zero_le_one x))
  have hg : Continuous g :=
    continuous_const.add <| Real.continuous_sqrt.comp <|
      (TauCeti.W1p.intervalRepresentativeL zero_lt_one S).continuous.comp continuous_projIcc
  refine hg.continuousOn.congr fun x hx ↦ ?_
  dsimp [g]
  rw [projIcc_of_mem zero_le_one hx, ← hSrep x hx, Real.sqrt_sq (sub_nonneg.2 (hρ1 x hx))]
  ring

/-- Almost-everywhere characterization of `IsInteriorSubsonicSolution`: for continuous `ρ` on
`[0, 1]` with `ρ ≥ 1` and `ρ(0) = ρ(1) = 1`, matching the continuous representative of
`S ∈ H¹₀(0, 1)` pointwise on `[0, 1]` is equivalent to matching `TauCeti.W1p.value S` almost
everywhere on `(0, 1)`. -/
theorem isInteriorSubsonicSolution_iff_ae (τ : ℝ) (b ρ : ℝ → ℝ) :
    IsInteriorSubsonicSolution τ b ρ ↔
      ContinuousOn ρ (Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ρ x) ∧
      ρ 0 = 1 ∧
      ρ 1 = 1 ∧
      ∃ S : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        S ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ∧
        (TauCeti.W1p.value S : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
          (fun x ↦ (ρ x - 1) ^ 2) ∧
        ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
          φ ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →
          (∫ x in Set.Ioo (0 : ℝ) 1,
            ((ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)) *
              TauCeti.W1p.gradient φ x) +
          (∫ x in Set.Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φ x) = 0 := by
  constructor
  · intro h
    have hcont : ContinuousOn ρ (Set.Icc (0 : ℝ) 1) := h.continuousOn
    rcases h with ⟨hρ1, h0, h1, S, hS0, hSrep, hweak⟩
    refine ⟨hcont, hρ1, h0, h1, S, hS0, ?_, hweak⟩
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one S,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    rw [hx, projIcc_of_mem zero_le_one hxicc, ← hSrep x hxicc]
  · rintro ⟨hcont, hρ1, h0, h1, S, hS0, hSae, hweak⟩
    refine ⟨hρ1, h0, h1, S, hS0, ?_, hweak⟩
    let wMap : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun t ↦ (ρ t.val - 1) ^ 2, ((hcont.sub continuousOn_const).pow 2).domRestrict⟩
    have hwMap (t : Icc (0 : ℝ) 1) : wMap t = (ρ t.val - 1) ^ 2 := rfl
    have hw : TauCeti.W1p.intervalRepresentativeL zero_lt_one S = wMap := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one S wMap).2
      filter_upwards [hSae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
      have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
      rw [projIcc_of_mem zero_le_one hxicc, hwMap]
      exact hx
    intro x hx
    rw [hw, hwMap]

/-- Pointwise potential transform `w(x) = F(ρ(x))` associated with a density profile `ρ`. -/
def transformedPotential (ρ : ℝ → ℝ) (x : ℝ) : ℝ := potentialF (ρ x)

/-- Function-level unfolding identity for `transformedPotential`. -/
theorem transformedPotential_def (ρ : ℝ → ℝ) :
    transformedPotential ρ = fun x ↦ potentialF (ρ x) := by rfl

/-- Pointwise evaluation of `transformedPotential`. -/
@[simp, grind =]
theorem transformedPotential_apply (ρ : ℝ → ℝ) (x : ℝ) :
    transformedPotential ρ x = potentialF (ρ x) := by rfl

/-- Weak solution `w` of the transformed stationary problem `w_{xx} = f(w) - b - (1 / (τ f(w)))_x`
on `(0, 1)` with boundary values `w(0) = w(1) = 1 / 2` and `w ≥ 1 / 2` on `[0, 1]`, where
`w - 1 / 2` is the continuous representative of a class `W ∈ H¹₀(0, 1)`. -/
def IsTransformedWeakSolution (τ : ℝ) (b w : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ w x) ∧
  w 0 = 1 / 2 ∧
  w 1 = 1 / 2 ∧
  ∃ W : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
    W ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ∧
    (∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1),
      w x - 1 / 2 = TauCeti.W1p.intervalRepresentativeL zero_lt_one W ⟨x, hx⟩) ∧
    ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      φ ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →
      (∫ x in Set.Ioo (0 : ℝ) 1,
        (TauCeti.W1p.gradient W x + 1 / (τ * potentialInv (w x))) *
          TauCeti.W1p.gradient φ x) +
      (∫ x in Set.Ioo (0 : ℝ) 1, (potentialInv (w x) - b x) * TauCeti.W1p.value φ x) = 0

/-- Unfolding identity for `IsTransformedWeakSolution`. -/
theorem isTransformedWeakSolution_def (τ : ℝ) (b w : ℝ → ℝ) :
    IsTransformedWeakSolution τ b w ↔
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ w x) ∧
      w 0 = 1 / 2 ∧
      w 1 = 1 / 2 ∧
      ∃ W : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        W ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ∧
        (∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1),
          w x - 1 / 2 = TauCeti.W1p.intervalRepresentativeL zero_lt_one W ⟨x, hx⟩) ∧
        ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
          φ ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →
          (∫ x in Set.Ioo (0 : ℝ) 1,
            (TauCeti.W1p.gradient W x + 1 / (τ * potentialInv (w x))) *
              TauCeti.W1p.gradient φ x) +
          (∫ x in Set.Ioo (0 : ℝ) 1,
            (potentialInv (w x) - b x) * TauCeti.W1p.value φ x) = 0 := by rfl

/-- Every transformed weak solution `w` is continuous on `[0, 1]`. -/
theorem IsTransformedWeakSolution.continuousOn {τ : ℝ} {b w : ℝ → ℝ}
    (h : IsTransformedWeakSolution τ b w) :
    ContinuousOn w (Set.Icc (0 : ℝ) 1) := by
  rcases h with ⟨_, _, _, W, _, hWrep, _⟩
  let g : ℝ → ℝ := fun x ↦ 1 / 2 +
    TauCeti.W1p.intervalRepresentativeL zero_lt_one W (projIcc 0 1 zero_le_one x)
  have hg : Continuous g :=
    continuous_const.add <|
      (TauCeti.W1p.intervalRepresentativeL zero_lt_one W).continuous.comp continuous_projIcc
  refine hg.continuousOn.congr fun x hx ↦ ?_
  dsimp [g]
  rw [projIcc_of_mem zero_le_one hx, ← hWrep x hx]
  ring

/-- Almost-everywhere characterization of `IsTransformedWeakSolution`. -/
theorem isTransformedWeakSolution_iff_ae (τ : ℝ) (b w : ℝ → ℝ) :
    IsTransformedWeakSolution τ b w ↔
      ContinuousOn w (Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 / 2 ≤ w x) ∧
      w 0 = 1 / 2 ∧
      w 1 = 1 / 2 ∧
      ∃ W : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        W ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ∧
        (TauCeti.W1p.value W : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
          (fun x ↦ w x - 1 / 2) ∧
        ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
          φ ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →
          (∫ x in Set.Ioo (0 : ℝ) 1,
            (TauCeti.W1p.gradient W x + 1 / (τ * potentialInv (w x))) *
              TauCeti.W1p.gradient φ x) +
          (∫ x in Set.Ioo (0 : ℝ) 1,
            (potentialInv (w x) - b x) * TauCeti.W1p.value φ x) = 0 := by
  constructor
  · intro h
    have hcont : ContinuousOn w (Set.Icc (0 : ℝ) 1) := h.continuousOn
    rcases h with ⟨hw, h0, h1, W, hW0, hWrep, hweak⟩
    refine ⟨hcont, hw, h0, h1, W, hW0, ?_, hweak⟩
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one W,
      ae_restrict_mem measurableSet_Ioo] with x hx hmem
    have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
    rw [hx, projIcc_of_mem zero_le_one hxicc, ← hWrep x hxicc]
  · rintro ⟨hcont, hw, h0, h1, W, hW0, hWae, hweak⟩
    refine ⟨hw, h0, h1, W, hW0, ?_, hweak⟩
    let wMap : C(Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun t ↦ w t.val - 1 / 2, (hcont.sub continuousOn_const).domRestrict⟩
    have hwMap (t : Icc (0 : ℝ) 1) : wMap t = w t.val - 1 / 2 := rfl
    have hWeq : TauCeti.W1p.intervalRepresentativeL zero_lt_one W = wMap := by
      apply (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one W wMap).2
      filter_upwards [hWae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
      have hxicc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hmem
      rw [projIcc_of_mem zero_le_one hxicc, hwMap]
      exact hx
    intro x hx
    rw [hWeq, hwMap]

/-- Sonic-subsonic weak solution pair `(ρ, E)` of the normalized first-order stationary
Euler–Poisson system on `(0, 1)` with sonic boundary conditions `ρ(0) = ρ(1) = 1`:
`E ∈ H¹(0, 1)` satisfies `E_x = ρ - b` almost everywhere on `(0, 1)` and
`E = ((ρ + 1) / (2 ρ³)) [ (ρ - 1)² ]_x + 1 / (τ ρ)` almost everywhere on `(0, 1)`. -/
def IsSonicSubsonicPair (τ : ℝ) (b ρ : ℝ → ℝ)
    (E : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ρ x) ∧
  ρ 0 = 1 ∧
  ρ 1 = 1 ∧
  (TauCeti.W1p.gradient E : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
    (fun x ↦ ρ x - b x) ∧
  ∃ S : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
    S ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ∧
    (∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1),
      (ρ x - 1) ^ 2 = TauCeti.W1p.intervalRepresentativeL zero_lt_one S ⟨x, hx⟩) ∧
    (TauCeti.W1p.value E : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ (ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x + 1 / (τ * ρ x)

/-- Unfolding identity for `IsSonicSubsonicPair`. -/
theorem isSonicSubsonicPair_def (τ : ℝ) (b ρ : ℝ → ℝ)
    (E : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    IsSonicSubsonicPair τ b ρ E ↔
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 1 ≤ ρ x) ∧
      ρ 0 = 1 ∧
      ρ 1 = 1 ∧
      (TauCeti.W1p.gradient E : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x ↦ ρ x - b x) ∧
      ∃ S : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        S ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 ∧
        (∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1),
          (ρ x - 1) ^ 2 = TauCeti.W1p.intervalRepresentativeL zero_lt_one S ⟨x, hx⟩) ∧
        (TauCeti.W1p.value E : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
          fun x ↦ (ρ x + 1) / (2 * ρ x ^ 3) * TauCeti.W1p.gradient S x +
            1 / (τ * ρ x) := by rfl

/-- The density component `ρ` of any `IsSonicSubsonicPair` is continuous on `[0, 1]`. -/
theorem IsSonicSubsonicPair.continuousOn {τ : ℝ} {b ρ : ℝ → ℝ}
    {E : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2}
    (h : IsSonicSubsonicPair τ b ρ E) :
    ContinuousOn ρ (Set.Icc (0 : ℝ) 1) := by
  rcases h with ⟨hρ1, _, _, _, S, _, hSrep, _⟩
  let g : ℝ → ℝ := fun x ↦ 1 + Real.sqrt
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one S (projIcc 0 1 zero_le_one x))
  have hg : Continuous g :=
    continuous_const.add <| Real.continuous_sqrt.comp <|
      (TauCeti.W1p.intervalRepresentativeL zero_lt_one S).continuous.comp continuous_projIcc
  refine hg.continuousOn.congr fun x hx ↦ ?_
  dsimp [g]
  rw [projIcc_of_mem zero_le_one hx, ← hSrep x hx, Real.sqrt_sq (sub_nonneg.2 (hρ1 x hx))]
  ring

/-- Strictly (pure) subsonic weak solution `ρ` on `[0, 1]` with boundary densities `ρ(0) = ρL > 1`
and `ρ(1) = ρR > 1`: `ρ` is bounded strictly away from the sonic line `ρ = 1` across `[0, 1]`,
agrees on `[0, 1]` with the continuous representative of a class `R ∈ H¹(0, 1)`, and satisfies
the non-degenerate weak Euler–Poisson equation against every `φ ∈ H¹₀(0, 1)`. -/
def IsPureSubsonicSolution (τ ρL ρR : ℝ) (b ρ : ℝ → ℝ) : Prop :=
  1 < ρL ∧
  1 < ρR ∧
  (∃ ρMin > 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, ρMin ≤ ρ x) ∧
  ρ 0 = ρL ∧
  ρ 1 = ρR ∧
  ∃ R : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
    (∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1),
      ρ x = TauCeti.W1p.intervalRepresentativeL zero_lt_one R ⟨x, hx⟩) ∧
    ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      φ ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →
      (∫ x in Set.Ioo (0 : ℝ) 1,
        ((1 / ρ x - 1 / ρ x ^ 3) * TauCeti.W1p.gradient R x + 1 / (τ * ρ x)) *
          TauCeti.W1p.gradient φ x) +
      (∫ x in Set.Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φ x) = 0

/-- Unfolding identity for `IsPureSubsonicSolution`. -/
theorem isPureSubsonicSolution_def (τ ρL ρR : ℝ) (b ρ : ℝ → ℝ) :
    IsPureSubsonicSolution τ ρL ρR b ρ ↔
      1 < ρL ∧
      1 < ρR ∧
      (∃ ρMin > 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, ρMin ≤ ρ x) ∧
      ρ 0 = ρL ∧
      ρ 1 = ρR ∧
      ∃ R : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
        (∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1),
          ρ x = TauCeti.W1p.intervalRepresentativeL zero_lt_one R ⟨x, hx⟩) ∧
        ∀ φ : TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
          φ ∈ TauCeti.w1p0Submodule MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →
          (∫ x in Set.Ioo (0 : ℝ) 1,
            ((1 / ρ x - 1 / ρ x ^ 3) * TauCeti.W1p.gradient R x + 1 / (τ * ρ x)) *
              TauCeti.W1p.gradient φ x) +
          (∫ x in Set.Ioo (0 : ℝ) 1, (ρ x - b x) * TauCeti.W1p.value φ x) = 0 := by rfl

/-- Every pure subsonic weak solution `ρ` is continuous on `[0, 1]`. -/
theorem IsPureSubsonicSolution.continuousOn {τ ρL ρR : ℝ} {b ρ : ℝ → ℝ}
    (h : IsPureSubsonicSolution τ ρL ρR b ρ) :
    ContinuousOn ρ (Set.Icc (0 : ℝ) 1) := by
  rcases h with ⟨_, _, _, _, _, R, hRrep, _⟩
  let g : ℝ → ℝ := fun x ↦
    TauCeti.W1p.intervalRepresentativeL zero_lt_one R (projIcc 0 1 zero_le_one x)
  have hg : Continuous g :=
    (TauCeti.W1p.intervalRepresentativeL zero_lt_one R).continuous.comp continuous_projIcc
  refine hg.continuousOn.congr fun x hx ↦ ?_
  dsimp [g]
  rw [projIcc_of_mem zero_le_one hx, ← hRrep x hx]

end Papers.arxiv_2409_00990
