module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Coghi, "Current fluctuations of a
   self-interacting diffusion on a ring", arXiv:2406.15561 (v1),
   https://arxiv.org/abs/2406.15561v1, DOI: https://doi.org/10.1088/1751-8121/ad9788. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.FokkerPlanckPotential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Core Definitions for Self-Interacting Diffusion Current Fluctuations

Core definitions, canonical carrier bridges, and `@[simp]` / `_def` APIs for the
self-interacting diffusion (SID) on the ring `[0, 2π)` studied in `arXiv:2406.15561v1`.

## Main declarations

* `sidPotential`, `effectiveDrift`, `measureDrift`: periodic cosine interaction potential and
  spatial-convolution drift.
* `alpha1`, `alpha2`, `alpha3`, `alpha4`, `alpha5`, `alpha1Phi`, `alpha2Phi`: trigonometric
  moments of a density on `[0, 2π)`.
* `IsRingDensity`, `empiricalOccupation`, `currentObservable`, `IsRingSIDSolution`,
  `IsAdiabaticProcess`: density normalization, empirical occupation measure, current observable,
  and pathwise SDE predicates built on `TauCeti.Probability.IsFilteredPreBrownianReal` and
  `ProbabilityTheory.IsBrownianReal`.
* `ringFPCurrent`, `ringFPOperator`: stationary 1D ring Fokker–Planck current and operator,
  bridged to `ProbabilityTheory.fokkerPlanckCurrent` and `ProbabilityTheory.fokkerPlanckOperator`.
* `gibbsZ`, `gibbsDensity`, `paperGibbsZ`, `paperGibbsDensity`: stationary exponential family and
  the literal source expression with sign discrepancy.
* `tiltedGenerator`, `tridCoeffSub`, `tridCoeffDiag`, `tridCoeffSup`: adiabatic tilted generator
  and tridiagonal Bloch–Fourier coefficients.
* `level25RateRing`, `level25RateRingFinal`, `lagrangian25`, `eulerLagrangeResidual`:
  extended level-2.5 rate functional and Euler–Lagrange variational residual.
* `pertG`, `pertGExact`, `homogY0`, `homogY1`, `pertSolution`, `asymptoticVarianceC`: first-order
  perturbation ODE, homogeneous basis, formal solution, and asymptotic variance functional.
* `xyHamiltonian`, `eulerMaruyamaStep`: mean-field XY Hamiltonian and Euler–Maruyama drift.

## Source correspondence

* `SIDRing_JPAResub.tex` (`arXiv:2406.15561v1`): Eqs. (1)–(125).

## Formalization Notes

* `paperGibbsDensity` captures the literal `- sin(θ - φ) * α₂` sign typo in Eq. (17)
  (`SIDRing_JPAResub.tex:236`) alongside the repaired `gibbsDensity` matching `:592`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology NNReal

namespace Papers.arxiv_2406_15561

/-! ### Potential, drift, and trigonometric moments -/

/-- Periodic pair-interaction potential `V_θ(θ') = 2 c cos(θ - θ' + φ)` on the ring. -/
@[nolint defsWithUnderscore]
def sidPotential (c φ θ θ' : ℝ) : ℝ :=
  2 * c * Real.cos (θ - θ' + φ)

/-- Function-level unfolding of `sidPotential`. -/
theorem sidPotential_def (c φ θ : ℝ) :
    sidPotential c φ θ = fun θ' ↦ 2 * c * Real.cos (θ - θ' + φ) := by rfl

/-- Pointwise evaluation of `sidPotential`. -/
@[simp] theorem sidPotential_apply (c φ θ θ' : ℝ) :
    sidPotential c φ θ θ' = 2 * c * Real.cos (θ - θ' + φ) := by rfl

/-- Effective spatial-convolution drift
`F_ρ(θ') = - ∫ θ in 0..2π, 2 c sin(θ - θ' + φ) ρ(θ)`. -/
@[nolint defsWithUnderscore]
def effectiveDrift (c φ : ℝ) (ρ : ℝ → ℝ) (θ' : ℝ) : ℝ :=
  - ∫ θ in (0 : ℝ)..(2 * π), 2 * c * Real.sin (θ - θ' + φ) * ρ θ

/-- Function-level unfolding of `effectiveDrift`. -/
theorem effectiveDrift_def (c φ : ℝ) (ρ : ℝ → ℝ) :
    effectiveDrift c φ ρ =
      fun θ' ↦ - ∫ θ in (0 : ℝ)..(2 * π), 2 * c * Real.sin (θ - θ' + φ) * ρ θ := by rfl

/-- Pointwise evaluation of `effectiveDrift`. -/
@[simp] theorem effectiveDrift_apply (c φ : ℝ) (ρ : ℝ → ℝ) (θ' : ℝ) :
    effectiveDrift c φ ρ θ' =
      - ∫ θ in (0 : ℝ)..(2 * π), 2 * c * Real.sin (θ - θ' + φ) * ρ θ := by rfl

/-- Measure-valued effective drift `- ∫ θ, 2 c sin(θ - θ' + φ) ∂μ`. -/
@[nolint defsWithUnderscore]
def measureDrift (c φ : ℝ) (μ : Measure ℝ) (θ' : ℝ) : ℝ :=
  - ∫ θ, 2 * c * Real.sin (θ - θ' + φ) ∂μ

/-- Function-level unfolding of `measureDrift`. -/
theorem measureDrift_def (c φ : ℝ) (μ : Measure ℝ) :
    measureDrift c φ μ = fun θ' ↦ - ∫ θ, 2 * c * Real.sin (θ - θ' + φ) ∂μ := by rfl

/-- Pointwise evaluation of `measureDrift`. -/
@[simp] theorem measureDrift_apply (c φ : ℝ) (μ : Measure ℝ) (θ' : ℝ) :
    measureDrift c φ μ θ' = - ∫ θ, 2 * c * Real.sin (θ - θ' + φ) ∂μ := by rfl

/-- First cosine Fourier moment `α₁[ρ] = ∫ θ in 0..2π, ρ(θ) cos θ`. -/
@[nolint defsWithUnderscore]
def alpha1 (ρ : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), ρ θ * Real.cos θ

/-- Pointwise unfolding of `alpha1`. -/
@[simp] theorem alpha1_apply (ρ : ℝ → ℝ) :
    alpha1 ρ = ∫ θ in (0 : ℝ)..(2 * π), ρ θ * Real.cos θ := by rfl

/-- First sine Fourier moment `α₂[ρ] = ∫ θ in 0..2π, ρ(θ) sin θ`. -/
@[nolint defsWithUnderscore]
def alpha2 (ρ : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), ρ θ * Real.sin θ

/-- Pointwise unfolding of `alpha2`. -/
@[simp] theorem alpha2_apply (ρ : ℝ → ℝ) :
    alpha2 ρ = ∫ θ in (0 : ℝ)..(2 * π), ρ θ * Real.sin θ := by rfl

/-- Second-harmonic cosine moment `α₃[ρ] = ∫ θ in 0..2π, ρ(θ) cos² θ`. -/
@[nolint defsWithUnderscore]
def alpha3 (ρ : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), ρ θ * Real.cos θ ^ 2

/-- Pointwise unfolding of `alpha3`. -/
@[simp] theorem alpha3_apply (ρ : ℝ → ℝ) :
    alpha3 ρ = ∫ θ in (0 : ℝ)..(2 * π), ρ θ * Real.cos θ ^ 2 := by rfl

/-- Mixed second-harmonic moment `α₄[ρ] = ∫ θ in 0..2π, ρ(θ) cos θ sin θ`. -/
@[nolint defsWithUnderscore]
def alpha4 (ρ : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), ρ θ * Real.cos θ * Real.sin θ

/-- Pointwise unfolding of `alpha4`. -/
@[simp] theorem alpha4_apply (ρ : ℝ → ℝ) :
    alpha4 ρ = ∫ θ in (0 : ℝ)..(2 * π), ρ θ * Real.cos θ * Real.sin θ := by rfl

/-- Second-harmonic sine moment `α₅[ρ] = ∫ θ in 0..2π, ρ(θ) sin² θ`. -/
@[nolint defsWithUnderscore]
def alpha5 (ρ : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), ρ θ * Real.sin θ ^ 2

/-- Pointwise unfolding of `alpha5`. -/
@[simp] theorem alpha5_apply (ρ : ℝ → ℝ) :
    alpha5 ρ = ∫ θ in (0 : ℝ)..(2 * π), ρ θ * Real.sin θ ^ 2 := by rfl

/-- Phase-shifted cosine moment `α₁^φ[ρ] = ∫ θ in 0..2π, cos(θ + φ) ρ(θ)`. -/
@[nolint defsWithUnderscore]
def alpha1Phi (φ : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), Real.cos (θ + φ) * ρ θ

/-- Pointwise unfolding of `alpha1Phi`. -/
@[simp] theorem alpha1Phi_apply (φ : ℝ) (ρ : ℝ → ℝ) :
    alpha1Phi φ ρ = ∫ θ in (0 : ℝ)..(2 * π), Real.cos (θ + φ) * ρ θ := by rfl

/-- Phase-shifted sine moment `α₂^φ[ρ] = ∫ θ in 0..2π, sin(θ + φ) ρ(θ)`. -/
@[nolint defsWithUnderscore]
def alpha2Phi (φ : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), Real.sin (θ + φ) * ρ θ

/-- Pointwise unfolding of `alpha2Phi`. -/
@[simp] theorem alpha2Phi_apply (φ : ℝ) (ρ : ℝ → ℝ) :
    alpha2Phi φ ρ = ∫ θ in (0 : ℝ)..(2 * π), Real.sin (θ + φ) * ρ θ := by rfl

/-- Predicate for a strictly positive `2π`-periodic normalized density on the ring. -/
@[nolint defsWithUnderscore]
def IsRingDensity (ρ : ℝ → ℝ) : Prop :=
  Function.Periodic ρ (2 * π) ∧ (∀ θ, 0 < ρ θ) ∧ ∫ θ in (0 : ℝ)..(2 * π), ρ θ = 1

/-- Unfolding equivalence for `IsRingDensity`. -/
@[simp] theorem isRingDensity_iff (ρ : ℝ → ℝ) :
    IsRingDensity ρ ↔
      Function.Periodic ρ (2 * π) ∧ (∀ θ, 0 < ρ θ) ∧ ∫ θ in (0 : ℝ)..(2 * π), ρ θ = 1 := by
  rfl

/-- Uniform ring density `(2π)⁻¹` is a positive normalized periodic density. -/
theorem isRingDensity_uniform : IsRingDensity (fun _ : ℝ ↦ (2 * π)⁻¹) := by
  refine ⟨fun _ ↦ rfl, fun _ ↦ inv_pos.mpr Real.two_pi_pos, ?_⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_inv_cancel₀ Real.two_pi_pos.ne']

/-! ### Stationary Fokker–Planck current, operator, and Gibbs solutions -/

/-- Stationary 1D ring Fokker–Planck probability current
`F_ρ(θ) ρ(θ) - (D / 2) ρ'(θ)`, specialized from `ProbabilityTheory.fokkerPlanckCurrent`. -/
@[nolint defsWithUnderscore]
def ringFPCurrent (c D φ : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ProbabilityTheory.fokkerPlanckCurrent
    (fun x _ ↦ effectiveDrift c φ ρ (x 0))
    (fun _ ↦ Matrix.diagonal (fun _ ↦ D))
    (fun x ↦ ρ (x 0))
    (fun _ : Fin 1 ↦ θ) 0

/-- Function-level unfolding of `ringFPCurrent`. -/
theorem ringFPCurrent_def (c D φ : ℝ) (ρ : ℝ → ℝ) :
    ringFPCurrent c D φ ρ = fun θ ↦ effectiveDrift c φ ρ θ * ρ θ - (D / 2) * deriv ρ θ := by
  ext θ
  rw [ringFPCurrent, ProbabilityTheory.fokkerPlanckCurrent_diagonal]
  have hcp : ProbabilityTheory.coordPartial (0 : Fin 1) (fun y ↦ D * ρ (y 0))
      (fun _ : Fin 1 ↦ θ) = D * deriv ρ θ := by
    rw [ProbabilityTheory.coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ D * ρ (Function.update (fun _ : Fin 1 ↦ θ) 0 t 0)) =
        fun t ↦ D * ρ t := by
      ext t; simp
    rw [hfun, deriv_const_mul_field]
  rw [hcp]
  ring

/-- Pointwise evaluation of `ringFPCurrent`. -/
@[simp] theorem ringFPCurrent_apply (c D φ : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) :
    ringFPCurrent c D φ ρ θ = effectiveDrift c φ ρ θ * ρ θ - (D / 2) * deriv ρ θ := by
  rw [ringFPCurrent_def]

/-- Stationary 1D ring Fokker–Planck operator
`-(d/dθ)(F_ρ(θ) ρ(θ)) + (D / 2) ρ''(θ)`, specialized from
`ProbabilityTheory.fokkerPlanckOperator`. -/
@[nolint defsWithUnderscore]
def ringFPOperator (c D φ : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ProbabilityTheory.fokkerPlanckOperator
    (fun x _ ↦ effectiveDrift c φ ρ (x 0))
    (fun _ ↦ Matrix.diagonal (fun _ ↦ D))
    (fun x ↦ ρ (x 0))
    (fun _ : Fin 1 ↦ θ)

/-- Function-level unfolding of `ringFPOperator`. -/
theorem ringFPOperator_def (c D φ : ℝ) (ρ : ℝ → ℝ) :
    ringFPOperator c D φ ρ = fun θ ↦
      - deriv (fun t ↦ effectiveDrift c φ ρ t * ρ t) θ + (D / 2) * deriv (deriv ρ) θ := by
  ext θ
  rw [ringFPOperator, ProbabilityTheory.fokkerPlanckOperator_diagonal]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have h1 : ProbabilityTheory.coordPartial (0 : Fin 1)
      (fun y ↦ effectiveDrift c φ ρ (y 0) * ρ (y 0)) (fun _ : Fin 1 ↦ θ) =
      deriv (fun t ↦ effectiveDrift c φ ρ t * ρ t) θ := by
    rw [ProbabilityTheory.coordPartial_eq_deriv_update]
    have hfun : (fun t : ℝ ↦ effectiveDrift c φ ρ (Function.update (fun _ : Fin 1 ↦ θ) 0 t 0) *
        ρ (Function.update (fun _ : Fin 1 ↦ θ) 0 t 0)) =
        fun t ↦ effectiveDrift c φ ρ t * ρ t := by
      ext t; simp
    rw [hfun]
  have h2 : ProbabilityTheory.coordPartial (0 : Fin 1)
      (ProbabilityTheory.coordPartial (0 : Fin 1) (fun y ↦ D * ρ (y 0)))
      (fun _ : Fin 1 ↦ θ) = D * deriv (deriv ρ) θ := by
    rw [ProbabilityTheory.coordPartial_eq_deriv_update]
    have hinner : (fun t : ℝ ↦ ProbabilityTheory.coordPartial (0 : Fin 1)
        (fun y ↦ D * ρ (y 0)) (Function.update (fun _ : Fin 1 ↦ θ) 0 t)) =
        fun t ↦ D * deriv ρ t := by
      ext t
      rw [ProbabilityTheory.coordPartial_eq_deriv_update]
      have hfun : (fun s : ℝ ↦
          D * ρ (Function.update (Function.update (fun _ : Fin 1 ↦ θ) 0 t) 0 s 0)) =
          fun s ↦ D * ρ s := by
        ext s; simp
      rw [hfun, Function.update_self, deriv_const_mul_field]
    rw [hinner, deriv_const_mul_field]
  rw [h1, h2]
  ring

/-- Pointwise evaluation of `ringFPOperator`. -/
@[simp] theorem ringFPOperator_apply (c D φ : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) :
    ringFPOperator c D φ ρ θ =
      - deriv (fun t ↦ effectiveDrift c φ ρ t * ρ t) θ + (D / 2) * deriv (deriv ρ) θ := by
  rw [ringFPOperator_def]

/-- Partition function `Ƶ = ∫_0^{2π} exp(-(4c/D)(cos(θ - φ) α₁ + sin(θ - φ) α₂)) dθ` for the
repaired Gibbs stationary density. -/
@[nolint defsWithUnderscore]
def gibbsZ (c D φ α₁ α₂ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π),
    Real.exp (-(4 * c / D) * (Real.cos (θ - φ) * α₁ + Real.sin (θ - φ) * α₂))

/-- Pointwise unfolding of `gibbsZ`. -/
@[simp] theorem gibbsZ_apply (c D φ α₁ α₂ : ℝ) :
    gibbsZ c D φ α₁ α₂ = ∫ θ in (0 : ℝ)..(2 * π),
      Real.exp (-(4 * c / D) * (Real.cos (θ - φ) * α₁ + Real.sin (θ - φ) * α₂)) := by rfl

/-- Positivity of the Gibbs partition function `gibbsZ`. -/
theorem gibbsZ_pos (c D φ α₁ α₂ : ℝ) : 0 < gibbsZ c D φ α₁ α₂ := by
  rw [gibbsZ_apply]
  apply intervalIntegral.intervalIntegral_pos_of_pos
  · exact (Real.continuous_exp.comp (by fun_prop)).intervalIntegrable 0 (2 * π)
  · intro θ
    exact Real.exp_pos _
  · exact Real.two_pi_pos

/-- Repaired stationary exponential density
`ρ_inv(θ) = Ƶ⁻¹ exp(-(4c/D)(cos(θ - φ) α₁ + sin(θ - φ) α₂))`. -/
@[nolint defsWithUnderscore]
def gibbsDensity (c D φ α₁ α₂ θ : ℝ) : ℝ :=
  Real.exp (-(4 * c / D) * (Real.cos (θ - φ) * α₁ + Real.sin (θ - φ) * α₂)) /
    gibbsZ c D φ α₁ α₂

/-- Function-level unfolding of `gibbsDensity`. -/
theorem gibbsDensity_def (c D φ α₁ α₂ : ℝ) :
    gibbsDensity c D φ α₁ α₂ = fun θ ↦
      Real.exp (-(4 * c / D) * (Real.cos (θ - φ) * α₁ + Real.sin (θ - φ) * α₂)) /
        gibbsZ c D φ α₁ α₂ := by rfl

/-- Pointwise evaluation of `gibbsDensity`. -/
@[simp] theorem gibbsDensity_apply (c D φ α₁ α₂ θ : ℝ) :
    gibbsDensity c D φ α₁ α₂ θ =
      Real.exp (-(4 * c / D) * (Real.cos (θ - φ) * α₁ + Real.sin (θ - φ) * α₂)) /
        gibbsZ c D φ α₁ α₂ := by rfl

/-- `gibbsDensity` is strictly positive everywhere. -/
theorem gibbsDensity_pos (c D φ α₁ α₂ θ : ℝ) : 0 < gibbsDensity c D φ α₁ α₂ θ :=
  div_pos (Real.exp_pos _) (gibbsZ_pos c D φ α₁ α₂)

/-- `gibbsDensity` is `2π`-periodic. -/
theorem gibbsDensity_periodic (c D φ α₁ α₂ : ℝ) :
    Function.Periodic (gibbsDensity c D φ α₁ α₂) (2 * π) := by
  intro θ
  simp only [gibbsDensity_apply, add_sub_right_comm, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `gibbsDensity` integrates to `1` over `[0, 2π]` and satisfies `IsRingDensity`. -/
theorem isRingDensity_gibbsDensity (c D φ α₁ α₂ : ℝ) :
    IsRingDensity (gibbsDensity c D φ α₁ α₂) := by
  refine ⟨gibbsDensity_periodic c D φ α₁ α₂, gibbsDensity_pos c D φ α₁ α₂, ?_⟩
  simp only [gibbsDensity_apply, intervalIntegral.integral_div, ← gibbsZ_apply]
  exact div_self (gibbsZ_pos c D φ α₁ α₂).ne'

/-- Partition function for the literal stationary ansatz with `- sin(θ - φ) α₂`. -/
@[nolint defsWithUnderscore]
def paperGibbsZ (c D φ α₁ α₂ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π),
    Real.exp (-(4 * c / D) * (Real.cos (θ - φ) * α₁ - Real.sin (θ - φ) * α₂))

/-- Pointwise unfolding of `paperGibbsZ`. -/
@[simp] theorem paperGibbsZ_apply (c D φ α₁ α₂ : ℝ) :
    paperGibbsZ c D φ α₁ α₂ = ∫ θ in (0 : ℝ)..(2 * π),
      Real.exp (-(4 * c / D) * (Real.cos (θ - φ) * α₁ - Real.sin (θ - φ) * α₂)) := by rfl

/-- Literal stationary density ansatz carrying the `- sin(θ - φ) α₂` sign. -/
@[nolint defsWithUnderscore]
def paperGibbsDensity (c D φ α₁ α₂ θ : ℝ) : ℝ :=
  Real.exp (-(4 * c / D) * (Real.cos (θ - φ) * α₁ - Real.sin (θ - φ) * α₂)) /
    paperGibbsZ c D φ α₁ α₂

/-- Pointwise evaluation of `paperGibbsDensity`. -/
@[simp] theorem paperGibbsDensity_apply (c D φ α₁ α₂ θ : ℝ) :
    paperGibbsDensity c D φ α₁ α₂ θ =
      Real.exp (-(4 * c / D) * (Real.cos (θ - φ) * α₁ - Real.sin (θ - φ) * α₂)) /
        paperGibbsZ c D φ α₁ α₂ := by rfl

/-! ### Empirical occupation measure, current observable, and SDE formulations -/

/-- Empirical occupation measure `ρ_t` of a path `X : ℝ → ℝ` up to time `t > 0`, defined as the
normalized pushforward of Lebesgue measure on `(0, t]`. -/
@[nolint defsWithUnderscore]
def empiricalOccupation (X : ℝ → ℝ) (t : ℝ) : Measure ℝ :=
  if 0 < t then (ENNReal.ofReal t)⁻¹ • (volume.restrict (Ioc 0 t)).map X else 0

/-- Unfolding of `empiricalOccupation`. -/
theorem empiricalOccupation_def (X : ℝ → ℝ) (t : ℝ) :
    empiricalOccupation X t =
      if 0 < t then (ENNReal.ofReal t)⁻¹ • (volume.restrict (Ioc 0 t)).map X else 0 := by rfl

/-- For `0 < t`, `empiricalOccupation X t` equals `(ENNReal.ofReal t)⁻¹ • ...`. -/
@[simp] theorem empiricalOccupation_of_pos (X : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    empiricalOccupation X t = (ENNReal.ofReal t)⁻¹ • (volume.restrict (Ioc 0 t)).map X := by
  rw [empiricalOccupation_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Average speed or current observable `Ω_t = (θ_t - θ_0) / t` for `t > 0`. -/
@[nolint defsWithUnderscore]
def currentObservable (θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (θ t - θ 0) / t

/-- Function-level unfolding of `currentObservable`. -/
theorem currentObservable_def (θ : ℝ → ℝ) :
    currentObservable θ = fun t ↦ (θ t - θ 0) / t := by rfl

/-- Pointwise evaluation of `currentObservable`. -/
@[simp] theorem currentObservable_apply (θ : ℝ → ℝ) (t : ℝ) :
    currentObservable θ t = (θ t - θ 0) / t := by rfl

/-- Pathwise solution predicate for the ring SID SDE with empirical-occupation drift. -/
@[nolint defsWithUnderscore]
def IsRingSIDSolution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (θ : ℝ → Ω → ℝ) (c D φ : ℝ) : Prop :=
  0 < D ∧
    TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P ∧
    ProbabilityTheory.IsBrownianReal W P ∧
    MeasureTheory.Adapted ℱ (fun t : ℝ≥0 ↦ θ (t : ℝ)) ∧
    (∀ᵐ ω ∂P, Continuous fun t : ℝ ↦ θ t ω) ∧
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (ht : 0 ≤ t),
      θ t ω = θ 0 ω + Real.sqrt D * W ⟨t, ht⟩ ω +
        ∫ s in (0 : ℝ)..t,
          measureDrift c φ (empiricalOccupation (fun u ↦ θ u ω) s) (θ s ω)

/-- Unfolding equivalence for `IsRingSIDSolution`. -/
@[simp] theorem isRingSIDSolution_iff {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (θ : ℝ → Ω → ℝ) (c D φ : ℝ) :
    IsRingSIDSolution ℱ P W θ c D φ ↔
      0 < D ∧
        TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P ∧
        ProbabilityTheory.IsBrownianReal W P ∧
        MeasureTheory.Adapted ℱ (fun t : ℝ≥0 ↦ θ (t : ℝ)) ∧
        (∀ᵐ ω ∂P, Continuous fun t : ℝ ↦ θ t ω) ∧
        ∀ᵐ ω ∂P, ∀ (t : ℝ) (ht : 0 ≤ t),
          θ t ω = θ 0 ω + Real.sqrt D * W ⟨t, ht⟩ ω +
            ∫ s in (0 : ℝ)..t,
              measureDrift c φ (empiricalOccupation (fun u ↦ θ u ω) s) (θ s ω) := by
  rfl

/-- Pathwise solution predicate for the adiabatic Markov approximation SDE:
`θ_t(ω) = θ_0(ω) + √D W_t(ω) + ∫_0^t 2 c (α₂ cos(θ_s(ω)) - α₁ sin(θ_s(ω))) ds`. -/
@[nolint defsWithUnderscore]
def IsAdiabaticProcess {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (θ : ℝ → Ω → ℝ) (c D α₁ α₂ : ℝ) : Prop :=
  0 < D ∧
    ProbabilityTheory.IsBrownianReal W P ∧
    (∀ t : ℝ, 0 ≤ t → AEMeasurable (θ t) P) ∧
    (∀ᵐ ω ∂P, Continuous fun t : ℝ ↦ θ t ω) ∧
    (∀ s t : ℝ≥0, ProbabilityTheory.IndepFun (θ 0) (fun ω ↦ W t ω - W s ω) P) ∧
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (ht : 0 ≤ t),
      θ t ω = θ 0 ω + Real.sqrt D * W ⟨t, ht⟩ ω +
        ∫ s in (0 : ℝ)..t, 2 * c * (α₂ * Real.cos (θ s ω) - α₁ * Real.sin (θ s ω))

/-- Unfolding equivalence for `IsAdiabaticProcess`. -/
@[simp] theorem isAdiabaticProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ) (θ : ℝ → Ω → ℝ) (c D α₁ α₂ : ℝ) :
    IsAdiabaticProcess P W θ c D α₁ α₂ ↔
      0 < D ∧
        ProbabilityTheory.IsBrownianReal W P ∧
        (∀ t : ℝ, 0 ≤ t → AEMeasurable (θ t) P) ∧
        (∀ᵐ ω ∂P, Continuous fun t : ℝ ↦ θ t ω) ∧
        (∀ s t : ℝ≥0, ProbabilityTheory.IndepFun (θ 0) (fun ω ↦ W t ω - W s ω) P) ∧
        ∀ᵐ ω ∂P, ∀ (t : ℝ) (ht : 0 ≤ t),
          θ t ω = θ 0 ω + Real.sqrt D * W ⟨t, ht⟩ ω +
            ∫ s in (0 : ℝ)..t,
              2 * c * (α₂ * Real.cos (θ s ω) - α₁ * Real.sin (θ s ω)) := by
  rfl

/-! ### Adiabatic tilted generator and Bloch–Fourier tridiagonal recurrence -/

/-- Tilted generator `L_k` of the adiabatic diffusion acting on smooth complex functions on `ℝ`. -/
@[nolint defsWithUnderscore]
def tiltedGenerator (c D α₁ α₂ k : ℝ) (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  ((2 * c * (Real.cos θ * α₂ - Real.sin θ * α₁) : ℝ) : ℂ) * (deriv f θ + (k : ℂ) * f θ) +
    ((D / 2 : ℝ) : ℂ) * (deriv (deriv f) θ + 2 * (k : ℂ) * deriv f θ + (k : ℂ) ^ 2 * f θ)

/-- Function-level unfolding of `tiltedGenerator`. -/
theorem tiltedGenerator_def (c D α₁ α₂ k : ℝ) (f : ℝ → ℂ) :
    tiltedGenerator c D α₁ α₂ k f = fun θ ↦
      ((2 * c * (Real.cos θ * α₂ - Real.sin θ * α₁) : ℝ) : ℂ) * (deriv f θ + (k : ℂ) * f θ) +
        ((D / 2 : ℝ) : ℂ) *
          (deriv (deriv f) θ + 2 * (k : ℂ) * deriv f θ + (k : ℂ) ^ 2 * f θ) := by rfl

/-- Pointwise evaluation of `tiltedGenerator`. -/
@[simp] theorem tiltedGenerator_apply (c D α₁ α₂ k : ℝ) (f : ℝ → ℂ) (θ : ℝ) :
    tiltedGenerator c D α₁ α₂ k f θ =
      ((2 * c * (Real.cos θ * α₂ - Real.sin θ * α₁) : ℝ) : ℂ) * (deriv f θ + (k : ℂ) * f θ) +
        ((D / 2 : ℝ) : ℂ) *
          (deriv (deriv f) θ + 2 * (k : ℂ) * deriv f θ + (k : ℂ) ^ 2 * f θ) := by rfl

/-- Subdiagonal coefficient on `c_{n-1}` in the Bloch–Fourier tridiagonal recurrence. -/
@[nolint defsWithUnderscore]
def tridCoeffSub (c α₁ α₂ k : ℝ) (n : ℤ) : ℂ :=
  (c : ℂ) * (α₂ : ℂ) * (Complex.I * ((n - 1 : ℤ) : ℂ) + (k : ℂ)) +
    (c : ℂ) * (α₁ : ℂ) * (((1 - n : ℤ) : ℂ) + Complex.I * (k : ℂ))

/-- Pointwise unfolding of `tridCoeffSub`. -/
@[simp] theorem tridCoeffSub_apply (c α₁ α₂ k : ℝ) (n : ℤ) :
    tridCoeffSub c α₁ α₂ k n =
      (c : ℂ) * (α₂ : ℂ) * (Complex.I * ((n - 1 : ℤ) : ℂ) + (k : ℂ)) +
        (c : ℂ) * (α₁ : ℂ) * (((1 - n : ℤ) : ℂ) + Complex.I * (k : ℂ)) := by rfl

/-- Diagonal coefficient on `c_n` in the Bloch–Fourier tridiagonal recurrence. -/
@[nolint defsWithUnderscore]
def tridCoeffDiag (D k : ℝ) (lam : ℂ) (n : ℤ) : ℂ :=
  -((D / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 + (k : ℂ) * (D : ℂ) * Complex.I * (n : ℂ) +
    ((D / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 - lam

/-- Pointwise unfolding of `tridCoeffDiag`. -/
@[simp] theorem tridCoeffDiag_apply (D k : ℝ) (lam : ℂ) (n : ℤ) :
    tridCoeffDiag D k lam n =
      -((D / 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 + (k : ℂ) * (D : ℂ) * Complex.I * (n : ℂ) +
        ((D / 2 : ℝ) : ℂ) * (k : ℂ) ^ 2 - lam := by rfl

/-- Superdiagonal coefficient on `c_{n+1}` in the Bloch–Fourier tridiagonal recurrence. -/
@[nolint defsWithUnderscore]
def tridCoeffSup (c α₁ α₂ k : ℝ) (n : ℤ) : ℂ :=
  (c : ℂ) * (α₂ : ℂ) * (Complex.I * ((n + 1 : ℤ) : ℂ) + (k : ℂ)) +
    (c : ℂ) * (α₁ : ℂ) * (((n + 1 : ℤ) : ℂ) - Complex.I * (k : ℂ))

/-- Pointwise unfolding of `tridCoeffSup`. -/
@[simp] theorem tridCoeffSup_apply (c α₁ α₂ k : ℝ) (n : ℤ) :
    tridCoeffSup c α₁ α₂ k n =
      (c : ℂ) * (α₂ : ℂ) * (Complex.I * ((n + 1 : ℤ) : ℂ) + (k : ℂ)) +
        (c : ℂ) * (α₁ : ℂ) * (((n + 1 : ℤ) : ℂ) - Complex.I * (k : ℂ)) := by rfl

/-! ### Level-2.5 rate functional, Euler–Lagrange residual, perturbation ODE, and variance -/

/-- Unsimplified ring level-2.5 functional `I_{2.5}^{(SID)}[ρ, j]` for constant probability
current `j`. -/
@[nolint defsWithUnderscore]
def level25RateRing (c D φ : ℝ) (ρ : ℝ → ℝ) (j : ℝ) : ℝ :=
  (1 / (2 * D)) * (∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹ * (ringFPCurrent c D φ ρ θ) ^ 2) +
    (j ^ 2 / (2 * D)) * (∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹) -
    (j / D) * ∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹ * ringFPCurrent c D φ ρ θ

/-- Pointwise unfolding of `level25RateRing`. -/
@[simp] theorem level25RateRing_apply (c D φ : ℝ) (ρ : ℝ → ℝ) (j : ℝ) :
    level25RateRing c D φ ρ j =
      (1 / (2 * D)) * (∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹ * (ringFPCurrent c D φ ρ θ) ^ 2) +
        (j ^ 2 / (2 * D)) * (∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹) -
        (j / D) * ∫ θ in (0 : ℝ)..(2 * π), (ρ θ)⁻¹ * ringFPCurrent c D φ ρ θ := by rfl

/-- Simplified ring level-2.5 functional `I_{2.5}^{(SID)}[ρ, ω]` for constant angular current
`ω = 2π j`. -/
@[nolint defsWithUnderscore]
def level25RateRingFinal (c D φ : ℝ) (ρ : ℝ → ℝ) (ω : ℝ) : ℝ :=
  (D / 2) * ∫ θ in (0 : ℝ)..(2 * π),
    ρ θ * (deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D) ^ 2 +
      ω ^ 2 / (4 * π ^ 2 * D ^ 2) * (ρ θ)⁻¹

/-- Pointwise unfolding of `level25RateRingFinal`. -/
@[simp] theorem level25RateRingFinal_apply (c D φ : ℝ) (ρ : ℝ → ℝ) (ω : ℝ) :
    level25RateRingFinal c D φ ρ ω =
      (D / 2) * ∫ θ in (0 : ℝ)..(2 * π),
        ρ θ * (deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D) ^ 2 +
          ω ^ 2 / (4 * π ^ 2 * D ^ 2) * (ρ θ)⁻¹ := by rfl

/-- Contraction Lagrangian functional `ℒ[ρ]` with normalization Lagrange multiplier `k`. -/
@[nolint defsWithUnderscore]
def lagrangian25 (c D φ ω k : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  (D / 2) * ∫ θ in (0 : ℝ)..(2 * π),
    ρ θ * (deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D) ^ 2 +
      (ρ θ)⁻¹ * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) + k * (ρ θ - 1)

/-- Pointwise unfolding of `lagrangian25`. -/
@[simp] theorem lagrangian25_apply (c D φ ω k : ℝ) (ρ : ℝ → ℝ) :
    lagrangian25 c D φ ω k ρ =
      (D / 2) * ∫ θ in (0 : ℝ)..(2 * π),
        ρ θ * (deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D) ^ 2 +
          (ρ θ)⁻¹ * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) + k * (ρ θ - 1) := by rfl

/-- Shorthand residual `A_ρ(θ) = ρ'(θ)/(2ρ(θ)) - F_ρ(θ)/D`. -/
@[nolint defsWithUnderscore]
def actionResidual (c D φ : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D

/-- Pointwise unfolding of `actionResidual`. -/
@[simp] theorem actionResidual_apply (c D φ : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) :
    actionResidual c D φ ρ θ = deriv ρ θ / (2 * ρ θ) - effectiveDrift c φ ρ θ / D := by rfl

/-- Riccati-type Euler–Lagrange residual for the contracted current rate functional. -/
@[nolint defsWithUnderscore]
def eulerLagrangeResidual (c D φ ω k : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (actionResidual c D φ ρ θ) ^ 2 + k - (ρ θ) ^ (-2 : ℤ) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) -
    deriv (actionResidual c D φ ρ) θ -
    (deriv ρ θ / ρ θ) * actionResidual c D φ ρ θ -
    (4 * c / D) * ∫ θ₁ in (0 : ℝ)..(2 * π),
      ρ θ₁ * actionResidual c D φ ρ θ₁ * Real.sin (θ - θ₁)

/-- Pointwise unfolding of `eulerLagrangeResidual`. -/
@[simp] theorem eulerLagrangeResidual_apply (c D φ ω k : ℝ) (ρ : ℝ → ℝ) (θ : ℝ) :
    eulerLagrangeResidual c D φ ω k ρ θ =
      (actionResidual c D φ ρ θ) ^ 2 + k - (ρ θ) ^ (-2 : ℤ) * (ω ^ 2 / (4 * π ^ 2 * D ^ 2)) -
        deriv (actionResidual c D φ ρ) θ -
        (deriv ρ θ / ρ θ) * actionResidual c D φ ρ θ -
        (4 * c / D) * ∫ θ₁ in (0 : ℝ)..(2 * π),
          ρ θ₁ * actionResidual c D φ ρ θ₁ * Real.sin (θ - θ₁) := by rfl

/-- First-order perturbative source term `g(θ)` with coefficient `2c/D` in the first bracket. -/
@[nolint defsWithUnderscore]
def pertG (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (4 * c / D) * ρ₀ θ * (
    (2 * c / D) * (alpha2 ρ₀ * Real.cos θ - alpha1 ρ₀ * Real.sin θ) *
      (alpha2 ρ₁ * Real.cos θ - alpha1 ρ₁ * Real.sin θ) -
    2 * (alpha2 ρ₁ * Real.sin θ + alpha1 ρ₁ * Real.cos θ) +
    (4 * c / D) * (
      alpha2 ρ₀ * (alpha3 ρ₁ * Real.sin θ - alpha4 ρ₁ * Real.cos θ) +
      alpha1 ρ₀ * (alpha5 ρ₁ * Real.cos θ - alpha4 ρ₁ * Real.sin θ) +
      alpha2 ρ₁ * (alpha3 ρ₀ * Real.sin θ - alpha4 ρ₀ * Real.cos θ) +
      alpha1 ρ₁ * (alpha5 ρ₀ * Real.cos θ - alpha4 ρ₀ * Real.sin θ)))

/-- Pointwise unfolding of `pertG`. -/
@[simp] theorem pertG_apply (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) :
    pertG c D ρ₀ ρ₁ θ = (4 * c / D) * ρ₀ θ * (
      (2 * c / D) * (alpha2 ρ₀ * Real.cos θ - alpha1 ρ₀ * Real.sin θ) *
        (alpha2 ρ₁ * Real.cos θ - alpha1 ρ₁ * Real.sin θ) -
      2 * (alpha2 ρ₁ * Real.sin θ + alpha1 ρ₁ * Real.cos θ) +
      (4 * c / D) * (
        alpha2 ρ₀ * (alpha3 ρ₁ * Real.sin θ - alpha4 ρ₁ * Real.cos θ) +
        alpha1 ρ₀ * (alpha5 ρ₁ * Real.cos θ - alpha4 ρ₁ * Real.sin θ) +
        alpha2 ρ₁ * (alpha3 ρ₀ * Real.sin θ - alpha4 ρ₀ * Real.cos θ) +
        alpha1 ρ₁ * (alpha5 ρ₀ * Real.cos θ - alpha4 ρ₀ * Real.sin θ))) := by rfl

/-- Exact first-order Euler–Lagrange source term `g_exact(θ)` obtained by linearizing the
Riccati Euler–Lagrange residual around `ρ₀` (with `4c/D` in the first bracket). -/
@[nolint defsWithUnderscore]
def pertGExact (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  (4 * c / D) * ρ₀ θ * (
    (4 * c / D) * (alpha2 ρ₀ * Real.cos θ - alpha1 ρ₀ * Real.sin θ) *
      (alpha2 ρ₁ * Real.cos θ - alpha1 ρ₁ * Real.sin θ) -
    2 * (alpha2 ρ₁ * Real.sin θ + alpha1 ρ₁ * Real.cos θ) +
    (4 * c / D) * (
      alpha2 ρ₀ * (alpha3 ρ₁ * Real.sin θ - alpha4 ρ₁ * Real.cos θ) +
      alpha1 ρ₀ * (alpha5 ρ₁ * Real.cos θ - alpha4 ρ₁ * Real.sin θ) +
      alpha2 ρ₁ * (alpha3 ρ₀ * Real.sin θ - alpha4 ρ₀ * Real.cos θ) +
      alpha1 ρ₁ * (alpha5 ρ₀ * Real.cos θ - alpha4 ρ₀ * Real.sin θ)))

/-- Pointwise unfolding of `pertGExact`. -/
@[simp] theorem pertGExact_apply (c D : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) (θ : ℝ) :
    pertGExact c D ρ₀ ρ₁ θ = (4 * c / D) * ρ₀ θ * (
      (4 * c / D) * (alpha2 ρ₀ * Real.cos θ - alpha1 ρ₀ * Real.sin θ) *
        (alpha2 ρ₁ * Real.cos θ - alpha1 ρ₁ * Real.sin θ) -
      2 * (alpha2 ρ₁ * Real.sin θ + alpha1 ρ₁ * Real.cos θ) +
      (4 * c / D) * (
        alpha2 ρ₀ * (alpha3 ρ₁ * Real.sin θ - alpha4 ρ₁ * Real.cos θ) +
        alpha1 ρ₀ * (alpha5 ρ₁ * Real.cos θ - alpha4 ρ₁ * Real.sin θ) +
        alpha2 ρ₁ * (alpha3 ρ₀ * Real.sin θ - alpha4 ρ₀ * Real.cos θ) +
        alpha1 ρ₁ * (alpha5 ρ₀ * Real.cos θ - alpha4 ρ₀ * Real.sin θ))) := by rfl

/-- First homogeneous basis function `y₀(θ) = Ƶ ρ_inv(θ) exp(-4c α₁ / D)`. -/
@[nolint defsWithUnderscore]
def homogY0 (c D α₁ α₂ θ : ℝ) : ℝ :=
  gibbsZ c D π α₁ α₂ * gibbsDensity c D π α₁ α₂ θ * Real.exp (-(4 * c / D) * α₁)

/-- Pointwise unfolding of `homogY0`. -/
@[simp] theorem homogY0_apply (c D α₁ α₂ θ : ℝ) :
    homogY0 c D α₁ α₂ θ =
      gibbsZ c D π α₁ α₂ * gibbsDensity c D π α₁ α₂ θ * Real.exp (-(4 * c / D) * α₁) := by rfl

/-- Second homogeneous basis function `y₁(θ)` for the linearized perturbation ODE. -/
@[nolint defsWithUnderscore]
def homogY1 (c D α₁ α₂ θ : ℝ) : ℝ :=
  gibbsZ c D π α₁ α₂ * gibbsDensity c D π α₁ α₂ θ *
    ∫ θ₁ in (0 : ℝ)..θ, Real.exp (-(4 * c / D) * (α₁ * Real.cos θ₁ + α₂ * Real.sin θ₁))

/-- Pointwise unfolding of `homogY1`. -/
@[simp] theorem homogY1_apply (c D α₁ α₂ θ : ℝ) :
    homogY1 c D α₁ α₂ θ =
      gibbsZ c D π α₁ α₂ * gibbsDensity c D π α₁ α₂ θ *
        ∫ θ₁ in (0 : ℝ)..θ,
          Real.exp (-(4 * c / D) * (α₁ * Real.cos θ₁ + α₂ * Real.sin θ₁)) := by rfl

/-- Variation-of-parameters solution formula for the linear ODE
`-ρ₁'' + (ρ₀'/ρ₀)' ρ₁ + (ρ₀'/ρ₀) ρ₁' + g = 0` anchored at `0`. -/
@[nolint defsWithUnderscore]
def pertSolution (ρ₀ g : ℝ → ℝ) (c₀tilde c₁ θ : ℝ) : ℝ :=
  ρ₀ θ * (c₀tilde + c₁ * (∫ θ₁ in (0 : ℝ)..θ, (ρ₀ θ₁)⁻¹) +
    (∫ θ₁ in (0 : ℝ)..θ, (ρ₀ θ₁)⁻¹) * (∫ θ₂ in (0 : ℝ)..θ, g θ₂) -
    ∫ θ₂ in (0 : ℝ)..θ, g θ₂ * ∫ θ₁ in (0 : ℝ)..θ₂, (ρ₀ θ₁)⁻¹)

/-- Pointwise unfolding of `pertSolution`. -/
@[simp] theorem pertSolution_apply (ρ₀ g : ℝ → ℝ) (c₀tilde c₁ θ : ℝ) :
    pertSolution ρ₀ g c₀tilde c₁ θ =
      ρ₀ θ * (c₀tilde + c₁ * (∫ θ₁ in (0 : ℝ)..θ, (ρ₀ θ₁)⁻¹) +
        (∫ θ₁ in (0 : ℝ)..θ, (ρ₀ θ₁)⁻¹) * (∫ θ₂ in (0 : ℝ)..θ, g θ₂) -
        ∫ θ₂ in (0 : ℝ)..θ, g θ₂ * ∫ θ₁ in (0 : ℝ)..θ₂, (ρ₀ θ₁)⁻¹) := by rfl

/-- Lower bound `σ_c^2[ρ̃]` on the asymptotic variance from the small-current rate expansion. -/
@[nolint defsWithUnderscore]
def asymptoticVarianceC (c D φ : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) : ℝ :=
  (D * ∫ θ in (0 : ℝ)..(2 * π),
    ρ₀ θ * ((1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ -
      effectiveDrift c φ ρ₁ θ / D) ^ 2 + (ρ₀ θ)⁻¹ / (4 * π ^ 2 * D ^ 2))⁻¹

/-- Pointwise unfolding of `asymptoticVarianceC`. -/
@[simp] theorem asymptoticVarianceC_apply (c D φ : ℝ) (ρ₀ ρ₁ : ℝ → ℝ) :
    asymptoticVarianceC c D φ ρ₀ ρ₁ =
      (D * ∫ θ in (0 : ℝ)..(2 * π),
        ρ₀ θ * ((1 / 2 : ℝ) * deriv (fun t ↦ ρ₁ t / ρ₀ t) θ -
          effectiveDrift c φ ρ₁ θ / D) ^ 2 + (ρ₀ θ)⁻¹ / (4 * π ^ 2 * D ^ 2))⁻¹ := by rfl

/-! ### Mean-field XY Hamiltonian and Euler–Maruyama recursion -/

/-- Mean-field XY Hamiltonian `H_N(θ) = -(B / N) ∑_{i, j} cos(θ_j - θ_i + φ)`. -/
@[nolint defsWithUnderscore]
def xyHamiltonian {N : ℕ} (B φ : ℝ) (θ : Fin N → ℝ) : ℝ :=
  -(B / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i + φ)

/-- Pointwise unfolding of `xyHamiltonian`. -/
@[simp] theorem xyHamiltonian_apply {N : ℕ} (B φ : ℝ) (θ : Fin N → ℝ) :
    xyHamiltonian B φ θ =
      -(B / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N, Real.cos (θ j - θ i + φ) := by rfl

/-- One deterministic drift+noise step of the Euler–Maruyama scheme at step `n` with discrete
empirical weights `(θ̂_ℓ)_{ℓ ≤ n}`. -/
@[nolint defsWithUnderscore]
def eulerMaruyamaStep (c D dt : ℝ) {n : ℕ} (θhat : Fin (n + 1) → ℝ) (ξ : ℝ) : ℝ :=
  θhat ⟨n, Nat.lt_succ_self n⟩ + Real.sqrt (dt * D) * ξ +
    dt * (1 / ((n + 1 : ℕ) : ℝ)) *
      ∑ l : Fin (n + 1), 2 * c * Real.sin (θhat l - θhat ⟨n, Nat.lt_succ_self n⟩)

/-- Pointwise unfolding of `eulerMaruyamaStep`. -/
@[simp] theorem eulerMaruyamaStep_apply (c D dt : ℝ) {n : ℕ}
    (θhat : Fin (n + 1) → ℝ) (ξ : ℝ) :
    eulerMaruyamaStep c D dt θhat ξ =
      θhat ⟨n, Nat.lt_succ_self n⟩ + Real.sqrt (dt * D) * ξ +
        dt * (1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ l : Fin (n + 1),
            2 * c * Real.sin (θhat l - θhat ⟨n, Nat.lt_succ_self n⟩) := by rfl

end Papers.arxiv_2406_15561
