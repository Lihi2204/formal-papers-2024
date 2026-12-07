module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Nordström, Arnaud. G. Malan, "An Energy
   Stable Nonlinear Incompressible Multi-Phase Flow Formulation", arXiv:2406.19525v2,
   https://arxiv.org/abs/2406.19525, DOI: https://doi.org/10.1016/j.jcp.2024.113685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19525.BoundaryMatrix
public import Papers.arxiv_2406_19525.Reformulation

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Continuous Volumetric and Boundary Energy Analysis

Formalization of the continuous energy analysis in Section 3 (Eq. (3.1)–Eq. (3.11)) of Jan
Nordström and Arnaud G. Malan, *An Energy Stable Nonlinear Incompressible Multi-Phase Flow
Formulation* (`arXiv:2406.19525v2`), on bounded domains `s ⊆ EuclideanSpace ℝ (Fin 2)` of locally
finite perimeter via `PaperLib.Analysis.PDE.integral_spatialDiv_eq_integral_inner_outerNormal`.

## Main declarations

- **Energy seminorm and Leibniz differentiation**: `continuousEnergySq`,
  `dotProduct_tildeIMatrix_mulVec`, `continuousEnergySq_eq_integral_sum_sq`,
  `continuousEnergySq_nonneg`, `continuousEnergySq_eq_integral_density_velocity`,
  `continuousEnergySq_eq_integral_volumeFraction_velocity`,
  `hasDerivAt_continuousEnergySq_of_dominated`.
- **Skew-symmetric convective flux divergence**: `convectiveFluxField`,
  `dotProduct_tildeAMatrix_mulVec`, `inner_convectiveFluxField_eq`,
  `inner_convectiveFluxField_eq_normalVel`, `dotProduct_skewConvective_eq_half_spatialDiv`.
- **Rescaled viscous-pressure flux identity**: `stressVelocityFluxField`,
  `inner_stressVelocityFluxField_eq`, `dotProduct_tildeB_divFluxVecS_eq`,
  `continuous_viscous_dissipation_nonneg`.
- **Continuous energy rate equations**: `integral_skewSymmetricVOF_energy_eq_ener1`,
  `integral_skewConvective_eq_boundary`, `integral_tildeB_divFluxVecS_eq_enerS`,
  `IsWeakSkewSymmetricVOFAt`, `weak_skewSymmetric_energy_rate_eq`,
  `continuous_energy_rate_eq_ener3`, `deriv_continuousEnergySq_eq_ener3`.
- **Weak lifting and external-data energy inequality**: `IsLiftingOperator`,
  `boundaryTraceLifting`, `isLiftingOperator_boundaryTraceLifting`,
  `weak_energy_rate_eq_ener4`, `weak_inflowOutflow_energy_bound`,
  `stagnation_stationary_energy_balance`, `stagnation_weak_energy_balance_witness`.

## Source correspondence

- `VOF.v21_clean.tex`, Section 3 (lines 222–435):
  - Eq. (3.1) (line 225): `integral_skewSymmetricVOF_energy_eq_ener1`.
  - Eq. (3.2) (line 230): `continuousEnergySq`, `integral_skewConvective_eq_boundary`.
  - Eq. (3.3) (line 236): `dotProduct_tildeB_divFluxVecS_eq`,
    `integral_tildeB_divFluxVecS_eq_enerS`.
  - Eq. (3.4) (line 244): `continuous_energy_rate_eq_ener3`,
    `deriv_continuousEnergySq_eq_ener3`.
  - Eq. (3.11) (line 330): `IsLiftingOperator`, `IsWeakSkewSymmetricVOFAt`,
    `weak_energy_rate_eq_ener4`, `weak_inflowOutflow_energy_bound`. (See `WeakEnergyBound.lean`
    for the full PDE-level and mixed-boundary Remark 3.4 theorems.)

## Formalization Notes

None (uses the repaired viscous dissipation identity `discrepancy1_repaired_identity` and repaired
SAT boundary bound `neg_dotProduct_le_boundaryTermBT_add_sat_penalty`).
-/

public section

namespace Papers.arxiv_2406_19525

open ContinuousLinearMap Filter MeasureTheory PaperLib.Analysis.PDE
  PaperLib.Geometry.MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Matrix RealInnerProductSpace Topology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Continuous Energy Seminorm `‖Φ‖_{Ĩ}²` and Time Differentiation -/

section EnergyNorm

/-- Continuous spatial energy seminorm `‖Φ‖_{Ĩ}² = ∫_{x ∈ s} Φ(x)^T Ĩ Φ(x)`. -/
noncomputable def continuousEnergySq (s : Set E₂) (Φ : E₂ → Fin 4 → ℝ) : ℝ :=
  ∫ x in s, Φ x ⬝ᵥ (tildeIMatrix *ᵥ Φ x)

theorem continuousEnergySq_def (s : Set E₂) (Φ : E₂ → Fin 4 → ℝ) :
    continuousEnergySq s Φ = ∫ x in s, Φ x ⬝ᵥ (tildeIMatrix *ᵥ Φ x) := by rfl

/-- Pointwise quadratic form `v^T Ĩ v = v_0^2 + v_1^2 + v_2^2`. -/
@[grind =]
theorem dotProduct_tildeIMatrix_mulVec (v : Fin 4 → ℝ) :
    v ⬝ᵥ (tildeIMatrix *ᵥ v) = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [tildeIMatrix_mulVec, dotProduct, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, add_zero]
  ring

/-- Expansion `‖Φ‖_{Ĩ}² = ∫_{x ∈ s} (ϕ_0(x)^2 + ϕ_1(x)^2 + ϕ_2(x)^2)`. -/
theorem continuousEnergySq_eq_integral_sum_sq (s : Set E₂) (Φ : E₂ → Fin 4 → ℝ) :
    continuousEnergySq s Φ = ∫ x in s, (Φ x 0 ^ 2 + Φ x 1 ^ 2 + Φ x 2 ^ 2) := by
  simp only [continuousEnergySq_def, dotProduct_tildeIMatrix_mulVec]

/-- Nonnegativity `0 ≤ ‖Φ‖_{Ĩ}²` on every spatial domain `s`. -/
theorem continuousEnergySq_nonneg (s : Set E₂) (Φ : E₂ → Fin 4 → ℝ) :
    0 ≤ continuousEnergySq s Φ := by
  rw [continuousEnergySq_eq_integral_sum_sq]
  exact setIntegral_nonneg_of_ae (Eventually.of_forall fun _ ↦ by positivity)

/-- Physical expansion `‖Φ‖_{Ĩ}² = ∫_{x ∈ s} (ρ(x) + ρ(x) (u_0(x)^2 + u_1(x)^2))` whenever
`0 ≤ ρ(x)` on a null-measurable set `s` (Remark 3.4). -/
theorem continuousEnergySq_eq_integral_density_velocity {s : Set E₂}
    (hsm : NullMeasurableSet s volume) {ρ p : E₂ → ℝ} {u : E₂ → E₂}
    (hρ : ∀ x ∈ s, 0 ≤ ρ x) :
    continuousEnergySq s (fun x ↦ transformedState (ρ x) (u x) (p x)) =
      ∫ x in s, (ρ x + ρ x * (u x 0 ^ 2 + u x 1 ^ 2)) := by
  rw [continuousEnergySq_eq_integral_sum_sq]
  refine setIntegral_congr_fun₀ hsm fun x hx ↦ ?_
  simp only [transformedState_zero, transformedState_one, transformedState_two]
  have hsq : Real.sqrt (ρ x) ^ 2 = ρ x := Real.sq_sqrt (hρ x hx)
  nlinarith

/-- Volume-fraction recovery inside `‖Φ‖_{Ĩ}²`: when `ρ = mixtureDensity ρL ρG α` with `0 ≤ ρ`
and `ρL ≠ ρG`, `continuousEnergySq` integrates `mixtureDensity ρL ρG α` (determining `α =
volumeFractionOfDensity ρL ρG ρ`) plus the kinetic energy `ρ (u_0^2 + u_1^2)` (Remark 3.4). -/
theorem continuousEnergySq_eq_integral_volumeFraction_velocity {s : Set E₂}
    (hsm : NullMeasurableSet s volume) {ρL ρG : ℝ} (hρ_ne : ρL ≠ ρG)
    {α p : E₂ → ℝ} {u : E₂ → E₂}
    (hρ : ∀ x ∈ s, 0 ≤ mixtureDensity ρL ρG (α x)) :
    continuousEnergySq s
        (fun x ↦ transformedState (mixtureDensity ρL ρG (α x)) (u x) (p x)) =
      ∫ x in s, (mixtureDensity ρL ρG (α x) +
        mixtureDensity ρL ρG (α x) * (u x 0 ^ 2 + u x 1 ^ 2)) ∧
    ∀ x : E₂, volumeFractionOfDensity ρL ρG (mixtureDensity ρL ρG (α x)) = α x :=
  ⟨continuousEnergySq_eq_integral_density_velocity hsm hρ,
    fun x ↦ volumeFractionOfDensity_mixtureDensity hρ_ne (α x)⟩

private lemma hasDerivAt_tildeI_quad {φ : ℝ → Fin 4 → ℝ} {t : ℝ} (hφ : DifferentiableAt ℝ φ t) :
    HasDerivAt (fun τ ↦ φ τ ⬝ᵥ (tildeIMatrix *ᵥ φ τ))
      (2 * (φ t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ φ τ a) t))) t := by
  have hcomp : ∀ a : Fin 4, HasDerivAt (fun τ ↦ φ τ a) (deriv (fun τ ↦ φ τ a) t) t :=
    fun a ↦ (differentiableAt_pi.mp hφ a).hasDerivAt
  have h0 : HasDerivAt (fun τ ↦ φ τ 0 ^ 2)
      (2 * φ t 0 * deriv (fun τ ↦ φ τ 0) t) t := by
    simp_rw [pow_two]
    convert (hcomp 0).fun_mul (hcomp 0) using 1; ring
  have h1 : HasDerivAt (fun τ ↦ φ τ 1 ^ 2)
      (2 * φ t 1 * deriv (fun τ ↦ φ τ 1) t) t := by
    simp_rw [pow_two]
    convert (hcomp 1).fun_mul (hcomp 1) using 1; ring
  have h2 : HasDerivAt (fun τ ↦ φ τ 2 ^ 2)
      (2 * φ t 2 * deriv (fun τ ↦ φ τ 2) t) t := by
    simp_rw [pow_two]
    convert (hcomp 2).fun_mul (hcomp 2) using 1; ring
  have hsum : HasDerivAt (fun τ ↦ φ τ 0 ^ 2 + φ τ 1 ^ 2 + φ τ 2 ^ 2)
      (2 * φ t 0 * deriv (fun τ ↦ φ τ 0) t + 2 * φ t 1 * deriv (fun τ ↦ φ τ 1) t +
        2 * φ t 2 * deriv (fun τ ↦ φ τ 2) t) t := (h0.add h1).add h2
  have heq_fn : (fun τ ↦ φ τ ⬝ᵥ (tildeIMatrix *ᵥ φ τ)) =
      fun τ ↦ φ τ 0 ^ 2 + φ τ 1 ^ 2 + φ τ 2 ^ 2 :=
    funext fun τ ↦ dotProduct_tildeIMatrix_mulVec (φ τ)
  rw [heq_fn]
  convert hsum using 1
  rw [tildeIMatrix_mulVec, dotProduct, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, add_zero]
  ring

/-- Leibniz differentiation under the integral sign for `continuousEnergySq s (Φ · τ)` under
local integrable domination of the time derivative on `s`. -/
theorem hasDerivAt_continuousEnergySq_of_dominated {s : Set E₂} {Φ : E₂ → ℝ → Fin 4 → ℝ}
    {t : ℝ} {bound : E₂ → ℝ}
    (hmeas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun x ↦ Φ x τ ⬝ᵥ (tildeIMatrix *ᵥ Φ x τ))
      (volume.restrict s))
    (hint : Integrable (fun x ↦ Φ x t ⬝ᵥ (tildeIMatrix *ᵥ Φ x t)) (volume.restrict s))
    (hmeas' : AEStronglyMeasurable
      (fun x ↦ 2 * (Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)))
      (volume.restrict s))
    (hbound : ∀ᵐ x ∂(volume.restrict s), ∀ τ ∈ Metric.ball t 1,
      ‖2 * (Φ x τ ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun r ↦ Φ x r a) τ))‖ ≤ bound x)
    (hbound_int : Integrable bound (volume.restrict s))
    (hdiff : ∀ᵐ x ∂(volume.restrict s), ∀ τ ∈ Metric.ball t 1, DifferentiableAt ℝ (Φ x) τ) :
    HasDerivAt (fun τ ↦ continuousEnergySq s (fun x ↦ Φ x τ))
      (2 * ∫ x in s, Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)) t := by
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    hmeas hint hmeas' hbound hbound_int
    (hdiff.mono fun x hx τ hτ ↦ hasDerivAt_tildeI_quad (hx τ hτ))
  have hd2 := hd.2
  rw [integral_const_mul] at hd2
  exact hd2

end EnergyNorm

/-! ### 2. Skew-Symmetric Convective Flux Divergence (Eq. (3.1) → Eq. (3.2)) -/

section ConvectiveFlux

/-- Two-dimensional convective energy flux vector `[Φ^T Ã_0 Φ, Φ^T Ã_1 Φ]^T`. -/
noncomputable def convectiveFluxField (u : E₂ → E₂) (Φ : E₂ → Fin 4 → ℝ) (x : E₂) : E₂ :=
  WithLp.toLp 2 ![Φ x ⬝ᵥ (tildeAMatrix (u x) 0 *ᵥ Φ x), Φ x ⬝ᵥ (tildeAMatrix (u x) 1 *ᵥ Φ x)]

theorem convectiveFluxField_def (u : E₂ → E₂) (Φ : E₂ → Fin 4 → ℝ) (x : E₂) :
    convectiveFluxField u Φ x = WithLp.toLp 2
      ![Φ x ⬝ᵥ (tildeAMatrix (u x) 0 *ᵥ Φ x), Φ x ⬝ᵥ (tildeAMatrix (u x) 1 *ᵥ Φ x)] := by rfl

@[simp, grind =]
theorem convectiveFluxField_apply (u : E₂ → E₂) (Φ : E₂ → Fin 4 → ℝ) (x : E₂) (j : Fin 2) :
    convectiveFluxField u Φ x j = Φ x ⬝ᵥ (tildeAMatrix (u x) j *ᵥ Φ x) := by
  fin_cases j <;> rfl

/-- Quadratic form `v^T Ã_j(u) v = u_j (v_0^2 + v_1^2 + v_2^2)`. -/
@[grind =]
theorem dotProduct_tildeAMatrix_mulVec (u : E₂) (j : Fin 2) (v : Fin 4 → ℝ) :
    v ⬝ᵥ (tildeAMatrix u j *ᵥ v) = u j * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
  rw [tildeAMatrix_mulVec, dotProduct, Fin.sum_univ_four]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, add_zero]
  ring

/-- Boundary normal contraction `⟪convectiveFluxField u Φ x, n⟫ = Φ^T (n_j Ã_j) Φ`. -/
theorem inner_convectiveFluxField_eq (u : E₂ → E₂) (Φ : E₂ → Fin 4 → ℝ) (x n : E₂) :
    ⟪convectiveFluxField u Φ x, n⟫ =
      Φ x ⬝ᵥ ((n 0 • tildeAMatrix (u x) 0 + n 1 • tildeAMatrix (u x) 1) *ᵥ Φ x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, convectiveFluxField_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]

/-- Explicit normal-velocity evaluation `⟪convectiveFluxField u Φ x, n⟫ = u_n (ϕ_0^2 + ϕ_1^2 +
ϕ_2^2)`. -/
theorem inner_convectiveFluxField_eq_normalVel (u : E₂ → E₂) (Φ : E₂ → Fin 4 → ℝ) (x n : E₂) :
    ⟪convectiveFluxField u Φ x, n⟫ =
      normalVel n (u x) * (Φ x 0 ^ 2 + Φ x 1 ^ 2 + Φ x 2 ^ 2) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, convectiveFluxField_apply, dotProduct_tildeAMatrix_mulVec,
    normalVel_def]
  ring

private lemma partialDeriv_dotProduct_skew (u : E₂ → E₂) (Φ : E₂ → Fin 4 → ℝ) (x : E₂)
    (hu : DifferentiableAt ℝ u x) (hΦ : DifferentiableAt ℝ Φ x) (j : Fin 2) :
    partialDeriv j (fun y ↦ Φ y ⬝ᵥ (tildeAMatrix (u y) j *ᵥ Φ y)) x =
      Φ x ⬝ᵥ ((fun a ↦ partialDeriv j (fun y ↦ (tildeAMatrix (u y) j *ᵥ Φ y) a) x) +
        tildeAMatrix (u x) j *ᵥ (fun a ↦ partialDeriv j (fun y ↦ Φ y a) x)) := by
  have hΦa : ∀ a : Fin 4, DifferentiableAt ℝ (fun y ↦ Φ y a) x := differentiableAt_pi.mp hΦ
  have huj : DifferentiableAt ℝ (fun y ↦ u y j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp x hu
  have hAΦa : ∀ a : Fin 4, DifferentiableAt ℝ (fun y ↦ (tildeAMatrix (u y) j *ᵥ Φ y) a) x := by
    intro a
    fin_cases a
    · simpa [tildeAMatrix_mulVec] using huj.fun_mul (hΦa 0)
    · simpa [tildeAMatrix_mulVec] using huj.fun_mul (hΦa 1)
    · simpa [tildeAMatrix_mulVec] using huj.fun_mul (hΦa 2)
    · simp [tildeAMatrix_mulVec]
  have hdot_fn : (fun y ↦ Φ y ⬝ᵥ (tildeAMatrix (u y) j *ᵥ Φ y)) =
      fun y ↦ ∑ a : Fin 4, Φ y a * (tildeAMatrix (u y) j *ᵥ Φ y) a := rfl
  rw [hdot_fn, partialDeriv_sum Finset.univ j fun a _ ↦ (hΦa a).fun_mul (hAΦa a),
    dotProduct, Fin.sum_univ_four, Fin.sum_univ_four]
  rw [partialDeriv_fun_mul j (hΦa 0) (hAΦa 0), partialDeriv_fun_mul j (hΦa 1) (hAΦa 1),
    partialDeriv_fun_mul j (hΦa 2) (hAΦa 2), partialDeriv_fun_mul j (hΦa 3) (hAΦa 3)]
  simp only [Pi.add_apply, tildeAMatrix_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, add_zero]
  ring

/-- Pointwise skew-symmetric convective identity (Eq. (3.1) → Eq. (3.2)):
`Φ · ((1 / 2) ∑_j (∂_j (Ã_j Φ) + Ã_j ∂_j Φ)) = (1 / 2) div(convectiveFluxField u Φ)`. -/
theorem dotProduct_skewConvective_eq_half_spatialDiv {u : E₂ → E₂} {Φ : E₂ → Fin 4 → ℝ}
    {x : E₂} (hu : DifferentiableAt ℝ u x) (hΦ : DifferentiableAt ℝ Φ x) :
    Φ x ⬝ᵥ ((1 / 2 : ℝ) • ∑ j : Fin 2,
        ((fun a ↦ partialDeriv j (fun y ↦ (tildeAMatrix (u y) j *ᵥ Φ y) a) x) +
          tildeAMatrix (u x) j *ᵥ (fun a ↦ partialDeriv j (fun y ↦ Φ y a) x))) =
      (1 / 2 : ℝ) * spatialDiv (convectiveFluxField u Φ) x := by
  rw [dotProduct_smul, smul_eq_mul, dotProduct_sum, spatialDiv_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [convectiveFluxField_apply, partialDeriv_dotProduct_skew u Φ x hu hΦ]

end ConvectiveFlux

/-! ### 3. Rescaled Viscous-Pressure Flux Identity -/

section ViscousPressureFlux

/-- Two-dimensional energy flux vector `[∑_i u_i τ_{i0}, ∑_i u_i τ_{i1}]^T` associated with
viscous and pressure stresses. -/
noncomputable def stressVelocityFluxField (μ p : E₂ → ℝ) (u : E₂ → E₂) (x : E₂) : E₂ :=
  WithLp.toLp 2 ![∑ i : Fin 2, u x i * totalStress μ p u x i 0,
    ∑ i : Fin 2, u x i * totalStress μ p u x i 1]

theorem stressVelocityFluxField_def (μ p : E₂ → ℝ) (u : E₂ → E₂) (x : E₂) :
    stressVelocityFluxField μ p u x = WithLp.toLp 2 ![∑ i : Fin 2, u x i * totalStress μ p u x i 0,
      ∑ i : Fin 2, u x i * totalStress μ p u x i 1] := by rfl

@[simp, grind =]
theorem stressVelocityFluxField_apply (μ p : E₂ → ℝ) (u : E₂ → E₂) (x : E₂) (j : Fin 2) :
    stressVelocityFluxField μ p u x j = ∑ i : Fin 2, u x i * totalStress μ p u x i j := by
  fin_cases j <;> rfl

/-- Boundary normal contraction `⟪stressVelocityFluxField μ p u x, n⟫ = ∑_{i,j} u_i τ_{ij} n_j`. -/
theorem inner_stressVelocityFluxField_eq (μ p : E₂ → ℝ) (u : E₂ → E₂) (x n : E₂) :
    ⟪stressVelocityFluxField μ p u x, n⟫ =
      ∑ i : Fin 2, ∑ j : Fin 2, u x i * totalStress μ p u x i j * n j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, stressVelocityFluxField_apply, Fin.sum_univ_two]
  ring

/-- Pointwise rescaled viscous-pressure identity: for `0 < ρ(x)` and
`Φ(y) = transformedState (ρ y) (u y) (p y)`,
`Φ(x) · (B̃(ϕ_0(x)) ∑_j ∂_j S_j(x))` equals
`div(stressVelocityFluxField μ p u)(x) - ∑_{i,j} ∂_j u_i τ*_{ij}`. -/
theorem dotProduct_tildeB_divFluxVecS_eq {ρ μ p : E₂ → ℝ} {u : E₂ → E₂} {x : E₂}
    (hρ_pos : 0 < ρ x) (hu_diff : DifferentiableAt ℝ u x)
    (hτ_diff : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ totalStress μ p u y i j) x) :
    let Φ := fun y ↦ transformedState (ρ y) (u y) (p y)
    Φ x ⬝ᵥ (tildeBMatrix (Φ x 0) *ᵥ ∑ j : Fin 2,
        fun a ↦ partialDeriv j (fun y ↦ fluxVecS μ p u j y a) x) =
      spatialDiv (stressVelocityFluxField μ p u) x -
        ∑ i : Fin 2, ∑ j : Fin 2, partialDeriv j (fun y ↦ u y i) x * viscousStress μ u x i j := by
  intro Φ
  have hsqrt_ne : Real.sqrt (ρ x) ≠ 0 := (Real.sqrt_pos.mpr hρ_pos).ne'
  have hui : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ u y i) x := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu_diff
  have hlhs : Φ x ⬝ᵥ (tildeBMatrix (Φ x 0) *ᵥ ∑ j : Fin 2,
      fun a ↦ partialDeriv j (fun y ↦ fluxVecS μ p u j y a) x) =
      (∑ i : Fin 2, ∑ j : Fin 2, u x i * partialDeriv j (fun y ↦ totalStress μ p u y i j) x) -
        p x * spatialDiv u x := by
    rw [tildeBMatrix_mulVec, dotProduct, Fin.sum_univ_four]
    simp only [Φ, transformedState_zero, transformedState_one, transformedState_two,
      transformedState_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Finset.sum_apply, fluxVecS_one, fluxVecS_two, fluxVecS_three,
      partialDeriv_neg, Fin.sum_univ_two, spatialDiv_apply]
    have hmul0 : Real.sqrt (ρ x) * u x 0 *
        ((partialDeriv 0 (fun y ↦ totalStress μ p u y 0 0) x +
          partialDeriv 1 (fun y ↦ totalStress μ p u y 0 1) x) / Real.sqrt (ρ x)) =
        u x 0 * (partialDeriv 0 (fun y ↦ totalStress μ p u y 0 0) x +
          partialDeriv 1 (fun y ↦ totalStress μ p u y 0 1) x) := by
      field_simp [hsqrt_ne]
    have hmul1 : Real.sqrt (ρ x) * u x 1 *
        ((partialDeriv 0 (fun y ↦ totalStress μ p u y 1 0) x +
          partialDeriv 1 (fun y ↦ totalStress μ p u y 1 1) x) / Real.sqrt (ρ x)) =
        u x 1 * (partialDeriv 0 (fun y ↦ totalStress μ p u y 1 0) x +
          partialDeriv 1 (fun y ↦ totalStress μ p u y 1 1) x) := by
      field_simp [hsqrt_ne]
    rw [hmul0, hmul1]
    ring
  have hdiv_flux : spatialDiv (stressVelocityFluxField μ p u) x =
      (∑ i : Fin 2, ∑ j : Fin 2, u x i * partialDeriv j (fun y ↦ totalStress μ p u y i j) x) +
        ∑ i : Fin 2, ∑ j : Fin 2, partialDeriv j (fun y ↦ u y i) x * totalStress μ p u x i j := by
    rw [spatialDiv_apply, Fin.sum_univ_two]
    simp only [stressVelocityFluxField_apply, Fin.sum_univ_two,
      partialDeriv_add 0 ((hui 0).fun_mul (hτ_diff 0 0)) ((hui 1).fun_mul (hτ_diff 1 0)),
      partialDeriv_add 1 ((hui 0).fun_mul (hτ_diff 0 1)) ((hui 1).fun_mul (hτ_diff 1 1)),
      partialDeriv_fun_mul 0 (hui _) (hτ_diff _ 0),
      partialDeriv_fun_mul 1 (hui _) (hτ_diff _ 1)]
    ring
  have hstress_split : (∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ u y i) x * totalStress μ p u x i j) =
      (∑ i : Fin 2, ∑ j : Fin 2,
        partialDeriv j (fun y ↦ u y i) x * viscousStress μ u x i j) - p x * spatialDiv u x := by
    simp only [Fin.sum_univ_two, totalStress_apply, ↓reduceIte, Fin.isValue, zero_ne_one,
      one_ne_zero, spatialDiv_apply]
    ring
  rw [hlhs, hdiv_flux, hstress_split]
  ring

/-- Nonnegativity of the volumetric viscous dissipation `2 ∫_s ∑_{i,j} ∂_j u_i τ*_{ij}` when
`0 ≤ μ(x)` on a null-measurable set `s`. -/
theorem continuous_viscous_dissipation_nonneg {s : Set E₂} (hsm : NullMeasurableSet s volume)
    {μ : E₂ → ℝ} (u : E₂ → E₂) (hμ : ∀ x ∈ s, 0 ≤ μ x) :
    0 ≤ 2 * ∫ x in s, ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ u y i) x * viscousStress μ u x i j := by
  refine mul_nonneg (by norm_num) ?_
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem₀ hsm] with x hx
  have hdis : (∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ u y i) x * viscousStress μ u x i j) =
      μ x * (2 * (partialDeriv 0 (fun y ↦ u y 0) x ^ 2 +
          partialDeriv 1 (fun y ↦ u y 1) x ^ 2) +
        (partialDeriv 1 (fun y ↦ u y 0) x + partialDeriv 0 (fun y ↦ u y 1) x) ^ 2) := by
    simp only [Fin.sum_univ_two, viscousStress_apply]
    ring
  rw [hdis]
  exact mul_nonneg (hμ x hx) (by positivity)

end ViscousPressureFlux

/-! ### 4. Integrated Continuous Energy Identities (Eqs. (3.1)–(3.4)) -/

section IntegratedEnergy

private lemma fluxVecS_transformedState_nhds {ρ μ p : E₂ → ℝ} {u : E₂ → E₂} {x : E₂}
    (hρ_pos : 0 < ρ x) (hρ_diff : DifferentiableAt ℝ ρ x) (j : Fin 2) (a : Fin 4) :
    (fun y ↦ fluxVecS μ p
      (fun z ↦ velocityOfState (transformedState (ρ z) (u z) (p z))) j y a) =ᶠ[𝓝 x]
      (fun y ↦ fluxVecS μ p u j y a) := by
  obtain ⟨V, hV_sub, hV_open, hxV⟩ := mem_nhds_iff.mp (hρ_diff.continuousAt (Ioi_mem_nhds hρ_pos))
  filter_upwards [hV_open.mem_nhds hxV] with y hyV
  have hvel_y : (fun z ↦ velocityOfState (transformedState (ρ z) (u z) (p z))) =ᶠ[𝓝 y] u := by
    filter_upwards [hV_open.mem_nhds hyV] with z hzV
    exact velocityOfState_transformedState (hV_sub hzV) (u z) (p z)
  have hvisc_y : viscousStress μ
      (fun z ↦ velocityOfState (transformedState (ρ z) (u z) (p z))) y = viscousStress μ u y := by
    ext r c; simp only [viscousStress_apply]
    rw [partialDeriv_congr_nhds c (hvel_y.mono fun z hz ↦ congr_arg (· r) hz),
      partialDeriv_congr_nhds r (hvel_y.mono fun z hz ↦ congr_arg (· c) hz)]
  have htot_y : totalStress μ p
      (fun z ↦ velocityOfState (transformedState (ρ z) (u z) (p z))) y = totalStress μ p u y := by
    simp only [totalStress_def, hvisc_y]
  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
  · simp
  · rw [fluxVecS_one, fluxVecS_one]; exact congr_fun (congr_fun htot_y 0) j
  · rw [fluxVecS_two, fluxVecS_two]; exact congr_fun (congr_fun htot_y 1) j
  · simp [congr_arg (fun w : E₂ ↦ -w j) hvel_y.self_of_nhds]

private lemma integrableOn_inner_outerNormal {s : Set E₂} (hs_bdd : Bornology.IsBounded s)
    {φ : E₂ → E₂} (hφ : ContinuousOn φ (closure s)) :
    IntegrableOn (fun y ↦ ⟪φ y, outerNormal volume ⊤ s y⟫)
      (reducedBoundary volume ⊤ s) μHE[1] := by
  have : IsLocallyFiniteMeasure (μHE[1].restrict (reducedBoundary volume ⊤ s)) := by
    simpa only [finrank_euclideanSpace_fin] using isLocallyFiniteMeasure_restrict_reducedBoundary s
  have hsub : reducedBoundary volume ⊤ s ⊆ closure s :=
    fun _ hy ↦ (reducedBoundary_subset_frontier hy).1
  have hnorm_on : IntegrableOn (fun y ↦ ‖φ y‖) (reducedBoundary volume ⊤ s)
      (μHE[1].restrict (reducedBoundary volume ⊤ s)) :=
    (hφ.norm.integrableOn_compact hs_bdd.isCompact_closure).mono_set hsub
  have hnorm_int : Integrable (fun y ↦ ‖φ y‖) (μHE[1].restrict (reducedBoundary volume ⊤ s)) := by
    rwa [IntegrableOn, Measure.restrict_restrict_of_subset Subset.rfl] at hnorm_on
  have hφ_aem : AEMeasurable φ (μHE[1].restrict (reducedBoundary volume ⊤ s)) :=
    (hφ.mono hsub).aemeasurable measurableSet_reducedBoundary_measurability
  have hborel_meas : AEStronglyMeasurable
      (fun y ↦ ⟪φ y, outerNormalBorel volume ⊤ s y⟫)
      (μHE[1].restrict (reducedBoundary volume ⊤ s)) :=
    ((continuous_inner (𝕜 := ℝ)).measurable.comp_aemeasurable
      (hφ_aem.prodMk measurable_outerNormalBorel.aemeasurable)).aestronglyMeasurable
  have hae_eq : (fun y ↦ ⟪φ y, outerNormalBorel volume ⊤ s y⟫)
      =ᵐ[μHE[1].restrict (reducedBoundary volume ⊤ s)]
      fun y ↦ ⟪φ y, outerNormal volume ⊤ s y⟫ := by
    filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
    rw [outerNormalBorel_of_mem hy]
  refine hnorm_int.mono' (hborel_meas.congr hae_eq) ?_
  filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
  rw [Real.norm_eq_abs]
  calc |⟪φ y, outerNormal volume ⊤ s y⟫|
      ≤ ‖φ y‖ * ‖outerNormal volume ⊤ s y‖ := abs_real_inner_le_norm _ _
    _ = ‖φ y‖ := by rw [norm_outerNormal hy, mul_one]

/-- Eq. (3.1): multiplying the skew-symmetric VOF system by `Φ(x, t)^T` and
integrating over a domain `s ⊆ ℝ²`. -/
theorem integral_skewSymmetricVOF_energy_eq_ener1 {s : Set E₂} (hsm : NullMeasurableSet s volume)
    {μ : E₂ → ℝ → ℝ} {Φ : E₂ → ℝ → Fin 4 → ℝ} {t : ℝ}
    (hsol : ∀ x ∈ s, IsSkewSymmetricVOFAt μ Φ x t)
    (hint1 : IntegrableOn
      (fun x ↦ Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)) s volume)
    (hint2 : IntegrableOn (fun x ↦ Φ x t ⬝ᵥ ∑ j : Fin 2,
      ((fun a ↦ partialDeriv j (fun y ↦
          (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
        tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
          (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x))) s volume) :
    (∫ x in s, Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)) +
      (1 / 2 : ℝ) * ∫ x in s, Φ x t ⬝ᵥ ∑ j : Fin 2,
        ((fun a ↦ partialDeriv j (fun y ↦
            (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
          tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
            (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x)) =
      ∫ x in s, Φ x t ⬝ᵥ (tildeBMatrix (Φ x t 0) *ᵥ ∑ j : Fin 2, fun a ↦ partialDeriv j
        (fun y ↦ fluxVecS (fun z ↦ μ z t) (fun z ↦ pressureOfState (Φ z t))
          (fun z ↦ velocityOfState (Φ z t)) j y a) x) := by
  have hpt : ∀ x ∈ s,
      (Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)) +
        (1 / 2 : ℝ) * (Φ x t ⬝ᵥ ∑ j : Fin 2,
          ((fun a ↦ partialDeriv j (fun y ↦
              (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
            tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
              (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x))) =
      Φ x t ⬝ᵥ (tildeBMatrix (Φ x t 0) *ᵥ ∑ j : Fin 2, fun a ↦ partialDeriv j
        (fun y ↦ fluxVecS (fun z ↦ μ z t) (fun z ↦ pressureOfState (Φ z t))
          (fun z ↦ velocityOfState (Φ z t)) j y a) x) := by
    intro x hx
    have h1 := congr_arg (fun v ↦ Φ x t ⬝ᵥ v) ((isSkewSymmetricVOFAt_iff _ _ _ _).mp (hsol x hx))
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
    exact h1
  rw [← integral_const_mul, ← integral_add hint1 (hint2.const_mul _)]
  exact setIntegral_congr_fun₀ hsm hpt

/-- Boundary convective flux identity: on a bounded domain `s` of locally
finite perimeter, integrating the skew-symmetric convective term yields
`∫_{∂*s} Φ^T (n_j Ã_j) Φ dℋ¹`. -/
theorem integral_skewConvective_eq_boundary {s U : Set E₂}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    {u : E₂ → E₂} {Φ : E₂ → Fin 4 → ℝ}
    (hconv_cd : ContDiffOn ℝ 1 (convectiveFluxField u Φ) U)
    (hu_diff : ∀ x ∈ s, DifferentiableAt ℝ u x)
    (hΦ_diff : ∀ x ∈ s, DifferentiableAt ℝ Φ x) :
    ∫ x in s, Φ x ⬝ᵥ ∑ j : Fin 2,
      ((fun a ↦ partialDeriv j (fun y ↦ (tildeAMatrix (u y) j *ᵥ Φ y) a) x) +
        tildeAMatrix (u x) j *ᵥ (fun a ↦ partialDeriv j (fun y ↦ Φ y a) x)) =
      ∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        Φ y ⬝ᵥ ((n 0 • tildeAMatrix (u y) 0 + n 1 • tildeAMatrix (u y) 1) *ᵥ Φ y) ∂μHE[1] := by
  have hsm : NullMeasurableSet s volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hs.nullMeasurableSet_restrict
  have hpt : ∀ x ∈ s,
      (Φ x ⬝ᵥ ∑ j : Fin 2,
        ((fun a ↦ partialDeriv j (fun y ↦ (tildeAMatrix (u y) j *ᵥ Φ y) a) x) +
          tildeAMatrix (u x) j *ᵥ (fun a ↦ partialDeriv j (fun y ↦ Φ y a) x))) =
        spatialDiv (convectiveFluxField u Φ) x := by
    intro x hx
    have h1 := dotProduct_skewConvective_eq_half_spatialDiv (hu_diff x hx) (hΦ_diff x hx)
    rw [dotProduct_smul, smul_eq_mul] at h1
    linarith
  rw [setIntegral_congr_fun₀ hsm hpt,
    integral_spatialDiv_eq_integral_inner_outerNormal hs hs_bdd hU hsub hconv_cd]
  exact setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y _ ↦
    inner_convectiveFluxField_eq u Φ y (outerNormal volume ⊤ s y)

/-- Integrated rescaled viscous-pressure identity: on a bounded domain `s` of
locally finite perimeter with `0 < ρ(x)` and `Φ(y) = transformedState (ρ y) (u y) (p y)`,
`∫_s Φ^T B̃ ∂_j S_j = ∫_{∂*s} ∑_{i,j} u_i τ_{ij} ν_j dℋ¹ - ∫_s ∑_{i,j} ∂_j u_i τ*_{ij}`. -/
theorem integral_tildeB_divFluxVecS_eq_enerS {s U : Set E₂}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    {ρ μ p : E₂ → ℝ} {u : E₂ → E₂}
    (hρ_pos : ∀ x ∈ s, 0 < ρ x) (hρ_diff : ∀ x ∈ s, DifferentiableAt ℝ ρ x)
    (hu_diff : ∀ x ∈ s, DifferentiableAt ℝ u x)
    (hτ_diff : ∀ x ∈ s, ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ totalStress μ p u y i j) x)
    (hflux_cd : ContDiffOn ℝ 1 (stressVelocityFluxField μ p u) U)
    (hdiss_int : IntegrableOn (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ u y i) x * viscousStress μ u x i j) s volume) :
    let Φ := fun y ↦ transformedState (ρ y) (u y) (p y)
    (∫ x in s, Φ x ⬝ᵥ (tildeBMatrix (Φ x 0) *ᵥ ∑ j : Fin 2, fun a ↦ partialDeriv j
      (fun y ↦ fluxVecS μ (fun z ↦ pressureOfState (Φ z))
        (fun z ↦ velocityOfState (Φ z)) j y a) x)) =
      (∫ y in reducedBoundary volume ⊤ s,
        ∑ i : Fin 2, ∑ j : Fin 2, u y i * totalStress μ p u y i j *
          outerNormal volume ⊤ s y j ∂μHE[1]) -
      ∫ x in s, ∑ i : Fin 2, ∑ j : Fin 2,
        partialDeriv j (fun y ↦ u y i) x * viscousStress μ u x i j := by
  intro Φ
  have hsm : NullMeasurableSet s volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hs.nullMeasurableSet_restrict
  have hdiv_cd : ContDiffOn ℝ 0 (spatialDiv (stressVelocityFluxField μ p u)) U := by
    have hEq : spatialDiv (stressVelocityFluxField μ p u) =
        fun x ↦ ∑ i : Fin 2, partialDeriv i (fun y ↦ stressVelocityFluxField μ p u y i) x := rfl
    rw [hEq]
    exact ContDiffOn.sum fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn.comp hflux_cd
        (mapsTo_univ _ _)).partialDeriv hU (m := 0) (by norm_num) i
  have hdiv_int : IntegrableOn (spatialDiv (stressVelocityFluxField μ p u)) s volume :=
    ((hdiv_cd.continuousOn.mono hsub).integrableOn_compact
      hs_bdd.isCompact_closure).mono_set subset_closure
  have hpt : ∀ x ∈ s,
      (Φ x ⬝ᵥ (tildeBMatrix (Φ x 0) *ᵥ ∑ j : Fin 2, fun a ↦ partialDeriv j
        (fun y ↦ fluxVecS μ (fun z ↦ pressureOfState (Φ z))
          (fun z ↦ velocityOfState (Φ z)) j y a) x)) =
      spatialDiv (stressVelocityFluxField μ p u) x -
        ∑ i : Fin 2, ∑ j : Fin 2, partialDeriv j (fun y ↦ u y i) x * viscousStress μ u x i j := by
    intro x hx
    have hcongr : (∑ j : Fin 2, fun a ↦ partialDeriv j
        (fun y ↦ fluxVecS μ (fun z ↦ pressureOfState (Φ z))
          (fun z ↦ velocityOfState (Φ z)) j y a) x) =
        ∑ j : Fin 2, fun a ↦ partialDeriv j (fun y ↦ fluxVecS μ p u j y a) x := by
      refine Finset.sum_congr rfl fun j _ ↦ funext fun a ↦ ?_
      simp only [Φ, pressureOfState_transformedState]
      exact partialDeriv_congr_nhds j (fluxVecS_transformedState_nhds (hρ_pos x hx)
        (hρ_diff x hx) j a)
    rw [hcongr]
    exact dotProduct_tildeB_divFluxVecS_eq (hρ_pos x hx) (hu_diff x hx) (hτ_diff x hx)
  rw [setIntegral_congr_fun₀ hsm hpt, integral_sub hdiv_int hdiss_int,
    integral_spatialDiv_eq_integral_inner_outerNormal hs hs_bdd hU hsub hflux_cd]
  congr 1
  exact setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y _ ↦
    inner_stressVelocityFluxField_eq μ p u y (outerNormal volume ⊤ s y)

/-- Pointwise weakly penalized skew-symmetric VOF equations at `(x, t)` including a volumetric
boundary-lifting forcing vector `liftVol(x)` (representing `L(Σ 𝔹ℂ)(x)` in Eq. (3.11)). -/
def IsWeakSkewSymmetricVOFAt (μ : E₂ → ℝ → ℝ) (Φ : E₂ → ℝ → Fin 4 → ℝ)
    (liftVol : E₂ → Fin 4 → ℝ) (x : E₂) (t : ℝ) : Prop :=
  tildeIMatrix *ᵥ (fun a ↦ deriv (fun s ↦ Φ x s a) t) + (1 / 2 : ℝ) • ∑ j : Fin 2,
      ((fun a ↦ partialDeriv j
          (fun y ↦ (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
        tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
          (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x)) + liftVol x =
    tildeBMatrix (Φ x t 0) *ᵥ ∑ j : Fin 2, (fun a ↦ partialDeriv j
      (fun y ↦ fluxVecS (fun z ↦ μ z t) (fun z ↦ pressureOfState (Φ z t))
        (fun z ↦ velocityOfState (Φ z t)) j y a) x)

theorem isWeakSkewSymmetricVOFAt_iff (μ : E₂ → ℝ → ℝ) (Φ : E₂ → ℝ → Fin 4 → ℝ)
    (liftVol : E₂ → Fin 4 → ℝ) (x : E₂) (t : ℝ) :
    IsWeakSkewSymmetricVOFAt μ Φ liftVol x t ↔
      tildeIMatrix *ᵥ (fun a ↦ deriv (fun s ↦ Φ x s a) t) + (1 / 2 : ℝ) • ∑ j : Fin 2,
          ((fun a ↦ partialDeriv j
              (fun y ↦ (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
            tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
              (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x)) + liftVol x =
        tildeBMatrix (Φ x t 0) *ᵥ ∑ j : Fin 2, (fun a ↦ partialDeriv j
          (fun y ↦ fluxVecS (fun z ↦ μ z t) (fun z ↦ pressureOfState (Φ z t))
            (fun z ↦ velocityOfState (Φ z t)) j y a) x) := by exact Iff.rfl

private lemma isWeakSkewSymmetricVOFAt_zero_iff (μ : E₂ → ℝ → ℝ) (Φ : E₂ → ℝ → Fin 4 → ℝ)
    (x : E₂) (t : ℝ) :
    IsWeakSkewSymmetricVOFAt μ Φ 0 x t ↔ IsSkewSymmetricVOFAt μ Φ x t := by
  rw [IsWeakSkewSymmetricVOFAt, isSkewSymmetricVOFAt_iff]
  simp only [Pi.zero_apply, add_zero]

private lemma integral_weakSkewSymmetricVOF_energy_eq {s : Set E₂}
    (hsm : NullMeasurableSet s volume) {μ : E₂ → ℝ → ℝ} {Φ : E₂ → ℝ → Fin 4 → ℝ}
    {liftVol : E₂ → Fin 4 → ℝ} {t : ℝ}
    (hsol : ∀ x ∈ s, IsWeakSkewSymmetricVOFAt μ Φ liftVol x t)
    (hint1 : IntegrableOn
      (fun x ↦ Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)) s volume)
    (hint2 : IntegrableOn (fun x ↦ Φ x t ⬝ᵥ ∑ j : Fin 2,
      ((fun a ↦ partialDeriv j (fun y ↦
          (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
        tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
          (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x))) s volume)
    (hlift_int : IntegrableOn (fun x ↦ Φ x t ⬝ᵥ liftVol x) s volume) :
    (∫ x in s, Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)) +
      (1 / 2 : ℝ) * (∫ x in s, Φ x t ⬝ᵥ ∑ j : Fin 2,
        ((fun a ↦ partialDeriv j (fun y ↦
            (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
          tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
            (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x))) +
      (∫ x in s, Φ x t ⬝ᵥ liftVol x) =
      ∫ x in s, Φ x t ⬝ᵥ (tildeBMatrix (Φ x t 0) *ᵥ ∑ j : Fin 2, fun a ↦ partialDeriv j
        (fun y ↦ fluxVecS (fun z ↦ μ z t) (fun z ↦ pressureOfState (Φ z t))
          (fun z ↦ velocityOfState (Φ z t)) j y a) x) := by
  have hpt : ∀ x ∈ s,
      (Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)) +
        (1 / 2 : ℝ) * (Φ x t ⬝ᵥ ∑ j : Fin 2,
          ((fun a ↦ partialDeriv j (fun y ↦
              (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
            tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
              (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x))) +
        (Φ x t ⬝ᵥ liftVol x) =
      Φ x t ⬝ᵥ (tildeBMatrix (Φ x t 0) *ᵥ ∑ j : Fin 2, fun a ↦ partialDeriv j
        (fun y ↦ fluxVecS (fun z ↦ μ z t) (fun z ↦ pressureOfState (Φ z t))
          (fun z ↦ velocityOfState (Φ z t)) j y a) x) := by
    intro x hx
    have h1 := congr_arg (fun v ↦ Φ x t ⬝ᵥ v) (hsol x hx)
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
    exact h1
  have hint12 : IntegrableOn (fun x ↦
      (Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)) +
        (1 / 2 : ℝ) * (Φ x t ⬝ᵥ ∑ j : Fin 2,
          ((fun a ↦ partialDeriv j (fun y ↦
              (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
            tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
              (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x)))) s volume :=
    hint1.add (hint2.const_mul _)
  calc (∫ x in s, Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)) +
        (1 / 2 : ℝ) * (∫ x in s, Φ x t ⬝ᵥ ∑ j : Fin 2,
          ((fun a ↦ partialDeriv j (fun y ↦
              (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
            tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
              (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x))) +
        ∫ x in s, Φ x t ⬝ᵥ liftVol x
      = (∫ x in s, (Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)) +
          (1 / 2 : ℝ) * (Φ x t ⬝ᵥ ∑ j : Fin 2,
            ((fun a ↦ partialDeriv j (fun y ↦
                (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
              tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
                (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x)))) +
          ∫ x in s, Φ x t ⬝ᵥ liftVol x := by
          rw [← integral_const_mul, ← integral_add hint1 (hint2.const_mul _)]
    _ = ∫ x in s, ((Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)) +
          (1 / 2 : ℝ) * (Φ x t ⬝ᵥ ∑ j : Fin 2,
            ((fun a ↦ partialDeriv j (fun y ↦
                (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
              tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
                (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x))) +
          (Φ x t ⬝ᵥ liftVol x)) := by
          rw [← integral_add hint12 hlift_int]
    _ = _ := setIntegral_congr_fun₀ hsm hpt

/-- Weakly penalized continuous energy rate identity: on any bounded domain `s` of locally finite
perimeter, a `C¹` solution of `IsWeakSkewSymmetricVOFAt` with volumetric lifting integral
`∫_s Φ · liftVol = Lval` satisfies
`2 ∫_s Φ · Ĩ ∂_t Φ + 2 ∫_s ∑_{i,j} ∂_j u_i τ*_{ij} + ∫_{∂*s} 𝔹𝕋 dℋ¹ + 2 Lval = 0`. -/
theorem weak_skewSymmetric_energy_rate_eq {s U : Set E₂}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    {ρ μ p : E₂ → ℝ → ℝ} {u : E₂ → ℝ → E₂} {liftVol : E₂ → Fin 4 → ℝ} {t Lval : ℝ}
    (hρ_pos : ∀ x ∈ U, 0 < ρ x t)
    (hρ_diff : ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hu_diff : ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hΦ_diff : ∀ x ∈ s, DifferentiableAt ℝ
      (fun y ↦ transformedState (ρ y t) (u y t) (p y t)) x)
    (hτ_diff : ∀ x ∈ s, ∀ i j : Fin 2, DifferentiableAt ℝ
      (fun y ↦ totalStress (fun z ↦ μ z t) (fun z ↦ p z t) (fun z ↦ u z t) y i j) x)
    (hsol : ∀ x ∈ s, IsWeakSkewSymmetricVOFAt μ
      (fun y τ ↦ transformedState (ρ y τ) (u y τ) (p y τ)) liftVol x t)
    (hconv_cd : ContDiffOn ℝ 1 (convectiveFluxField (fun y ↦ u y t)
      (fun y ↦ transformedState (ρ y t) (u y t) (p y t))) U)
    (hflux_cd : ContDiffOn ℝ 1 (stressVelocityFluxField (fun z ↦ μ z t)
      (fun z ↦ p z t) (fun z ↦ u z t)) U)
    (hint1 : IntegrableOn (fun x ↦
      transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦
        deriv (fun τ ↦ transformedState (ρ x τ) (u x τ) (p x τ) a) t)) s volume)
    (hint2 : IntegrableOn (fun x ↦
      transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ ∑ j : Fin 2,
        ((fun a ↦ partialDeriv j (fun y ↦
            (tildeAMatrix (velocityOfState (transformedState (ρ y t) (u y t) (p y t))) j *ᵥ
              transformedState (ρ y t) (u y t) (p y t)) a) x) +
          tildeAMatrix (velocityOfState (transformedState (ρ x t) (u x t) (p x t))) j *ᵥ
            (fun a ↦ partialDeriv j
              (fun y ↦ transformedState (ρ y t) (u y t) (p y t) a) x))) s volume)
    (hdiss_int : IntegrableOn (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ u y t i) x *
        viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) x i j) s volume)
    (hlift_int : IntegrableOn (fun x ↦
      transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ liftVol x) s volume)
    (hlift_eq : ∫ x in s,
      transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ liftVol x = Lval) :
    let Φ := fun y τ ↦ transformedState (ρ y τ) (u y τ) (p y τ)
    let D_rate := 2 * (∫ x in s, ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ u y t i) x * viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) x i j)
    2 * (∫ x in s, Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)) +
      D_rate + (∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        let τStar := viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) y
        boundaryTermBT (normalVel n (u y t)) (rotatedStatePhi1 n (Φ y t)) (tangentialVel n (u y t))
          (p y t) (rotatedTractionVec τStar n 0) (rotatedTractionVec τStar n 1) ∂μHE[1]) +
      2 * Lval = 0 := by
  intro Φ D_rate
  have hsm : NullMeasurableSet s volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hs.nullMeasurableSet_restrict
  have he1 := integral_weakSkewSymmetricVOF_energy_eq hsm hsol hint1 hint2 hlift_int
  have he2 := integral_skewConvective_eq_boundary hs hs_bdd hU hsub hconv_cd hu_diff hΦ_diff
  have heS := integral_tildeB_divFluxVecS_eq_enerS hs hs_bdd hU hsub
    (fun x hx ↦ hρ_pos x (hsub (subset_closure hx))) hρ_diff hu_diff hτ_diff hflux_cd hdiss_int
  have he1_vel : (∫ x in s, Φ x t ⬝ᵥ ∑ j : Fin 2,
      ((fun a ↦ partialDeriv j (fun y ↦
          (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) +
        tildeAMatrix (velocityOfState (Φ x t)) j *ᵥ
          (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x))) =
      ∫ x in s, Φ x t ⬝ᵥ ∑ j : Fin 2,
        ((fun a ↦ partialDeriv j (fun y ↦ (tildeAMatrix (u y t) j *ᵥ Φ y t) a) x) +
          tildeAMatrix (u x t) j *ᵥ (fun a ↦ partialDeriv j (fun y ↦ Φ y t a) x)) := by
    refine setIntegral_congr_fun₀ hsm fun x hx ↦ ?_
    have hxU : x ∈ U := hsub (subset_closure hx)
    have hvel_nhds : (fun y ↦ velocityOfState (Φ y t)) =ᶠ[𝓝 x] fun y ↦ u y t := by
      filter_upwards [hU.mem_nhds hxU] with y hyU
      exact velocityOfState_transformedState (hρ_pos y hyU) (u y t) (p y t)
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvel_x : velocityOfState (Φ x t) = u x t := hvel_nhds.self_of_nhds
    have hcongr_d : (fun a ↦ partialDeriv j (fun y ↦
        (tildeAMatrix (velocityOfState (Φ y t)) j *ᵥ Φ y t) a) x) =
        fun a ↦ partialDeriv j (fun y ↦ (tildeAMatrix (u y t) j *ᵥ Φ y t) a) x :=
      funext fun a ↦ partialDeriv_congr_nhds j (hvel_nhds.mono fun y hy ↦ by simp [hy])
    rw [hvel_x, hcongr_d]
  have hconv_bdy_int : IntegrableOn (fun y ↦
      let n := outerNormal volume ⊤ s y
      Φ y t ⬝ᵥ ((n 0 • tildeAMatrix (u y t) 0 + n 1 • tildeAMatrix (u y t) 1) *ᵥ Φ y t))
      (reducedBoundary volume ⊤ s) μHE[1] := by
    have heq : (fun y ↦
        let n := outerNormal volume ⊤ s y
        Φ y t ⬝ᵥ ((n 0 • tildeAMatrix (u y t) 0 + n 1 • tildeAMatrix (u y t) 1) *ᵥ Φ y t)) =
        fun y ↦ ⟪convectiveFluxField (fun z ↦ u z t) (fun z ↦ Φ z t) y,
          outerNormal volume ⊤ s y⟫ :=
      funext fun y ↦ (inner_convectiveFluxField_eq (fun z ↦ u z t) (fun z ↦ Φ z t) y
        (outerNormal volume ⊤ s y)).symm
    rw [heq]
    exact integrableOn_inner_outerNormal hs_bdd (hconv_cd.continuousOn.mono hsub)
  have hflux_bdy_int : IntegrableOn (fun y ↦
      ∑ i : Fin 2, ∑ j : Fin 2, u y t i *
        totalStress (fun z ↦ μ z t) (fun z ↦ p z t) (fun z ↦ u z t) y i j *
        outerNormal volume ⊤ s y j) (reducedBoundary volume ⊤ s) μHE[1] := by
    have heq : (fun y ↦
        ∑ i : Fin 2, ∑ j : Fin 2, u y t i *
          totalStress (fun z ↦ μ z t) (fun z ↦ p z t) (fun z ↦ u z t) y i j *
          outerNormal volume ⊤ s y j) =
        fun y ↦ ⟪stressVelocityFluxField (fun z ↦ μ z t) (fun z ↦ p z t) (fun z ↦ u z t) y,
          outerNormal volume ⊤ s y⟫ :=
      funext fun y ↦ (inner_stressVelocityFluxField_eq (fun z ↦ μ z t) (fun z ↦ p z t)
        (fun z ↦ u z t) y (outerNormal volume ⊤ s y)).symm
    rw [heq]
    exact integrableOn_inner_outerNormal hs_bdd (hflux_cd.continuousOn.mono hsub)
  have hbdy_congr :
      (∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        Φ y t ⬝ᵥ ((n 0 • tildeAMatrix (u y t) 0 + n 1 • tildeAMatrix (u y t) 1) *ᵥ Φ y t) ∂μHE[1]) -
      2 * (∫ y in reducedBoundary volume ⊤ s,
        ∑ i : Fin 2, ∑ j : Fin 2, u y t i *
          totalStress (fun z ↦ μ z t) (fun z ↦ p z t) (fun z ↦ u z t) y i j *
          outerNormal volume ⊤ s y j ∂μHE[1]) =
      ∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        let τStar := viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) y
        boundaryTermBT (normalVel n (u y t)) (rotatedStatePhi1 n (Φ y t))
          (tangentialVel n (u y t)) (p y t)
          (rotatedTractionVec τStar n 0) (rotatedTractionVec τStar n 1) ∂μHE[1] := by
    rw [← integral_const_mul, ← integral_sub hconv_bdy_int (hflux_bdy_int.const_mul _)]
    refine setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ ?_
    have hn1 : ‖outerNormal volume ⊤ s y‖ = 1 := norm_outerNormal hy
    have hbt := cartesian_boundary_integrand_eq_boundaryTermBT hn1 (u y t)
      (Real.sqrt (ρ y t)) (p y t) (viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) y)
    dsimp only at hbt ⊢
    have hconv_y : Φ y t ⬝ᵥ
        ((outerNormal volume ⊤ s y 0 • tildeAMatrix (u y t) 0 +
          outerNormal volume ⊤ s y 1 • tildeAMatrix (u y t) 1) *ᵥ Φ y t) =
        normalVel (outerNormal volume ⊤ s y) (u y t) *
          (Φ y t 0 ^ 2 + Φ y t 1 ^ 2 + Φ y t 2 ^ 2) := by
      rw [← inner_convectiveFluxField_eq (fun z ↦ u z t) (fun z ↦ Φ z t) y
        (outerNormal volume ⊤ s y), inner_convectiveFluxField_eq_normalVel]
    have hΦ_vec : Φ y t = ![Real.sqrt (ρ y t), Real.sqrt (ρ y t) * u y t 0,
        Real.sqrt (ρ y t) * u y t 1, p y t] :=
      transformedState_def _ _ _
    rw [hconv_y, hΦ_vec, totalStress_def]
    exact hbt
  dsimp only at he1 he2 heS he1_vel hbdy_congr hlift_eq
  rw [he1_vel, he2, heS, hlift_eq] at he1
  linarith

/-- **Continuous Energy Rate Theorem**: on any bounded domain `s` of locally
finite perimeter, a `C¹` solution `Φ(x, t) = transformedState (ρ x t) (u x t) (p x t)` of the
skew-symmetric VOF equations with `0 < ρ(·, t)` on `U ⊇ closure s` satisfies
`2 ∫_s Φ · Ĩ ∂_t Φ + 2 ∫_s ∑_{i,j} ∂_j u_i τ*_{ij} + ∫_{∂*s} 𝔹𝕋 dℋ¹ = 0`. -/
theorem continuous_energy_rate_eq_ener3 {s U : Set E₂}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    {ρ μ p : E₂ → ℝ → ℝ} {u : E₂ → ℝ → E₂} {t : ℝ}
    (hρ_pos : ∀ x ∈ U, 0 < ρ x t)
    (hρ_diff : ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hu_diff : ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hΦ_diff : ∀ x ∈ s, DifferentiableAt ℝ
      (fun y ↦ transformedState (ρ y t) (u y t) (p y t)) x)
    (hτ_diff : ∀ x ∈ s, ∀ i j : Fin 2, DifferentiableAt ℝ
      (fun y ↦ totalStress (fun z ↦ μ z t) (fun z ↦ p z t) (fun z ↦ u z t) y i j) x)
    (hsol : ∀ x ∈ s, IsSkewSymmetricVOFAt μ
      (fun y τ ↦ transformedState (ρ y τ) (u y τ) (p y τ)) x t)
    (hconv_cd : ContDiffOn ℝ 1 (convectiveFluxField (fun y ↦ u y t)
      (fun y ↦ transformedState (ρ y t) (u y t) (p y t))) U)
    (hflux_cd : ContDiffOn ℝ 1 (stressVelocityFluxField (fun z ↦ μ z t)
      (fun z ↦ p z t) (fun z ↦ u z t)) U)
    (hint1 : IntegrableOn (fun x ↦
      transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦
        deriv (fun τ ↦ transformedState (ρ x τ) (u x τ) (p x τ) a) t)) s volume)
    (hint2 : IntegrableOn (fun x ↦
      transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ ∑ j : Fin 2,
        ((fun a ↦ partialDeriv j (fun y ↦
            (tildeAMatrix (velocityOfState (transformedState (ρ y t) (u y t) (p y t))) j *ᵥ
              transformedState (ρ y t) (u y t) (p y t)) a) x) +
          tildeAMatrix (velocityOfState (transformedState (ρ x t) (u x t) (p x t))) j *ᵥ
            (fun a ↦ partialDeriv j
              (fun y ↦ transformedState (ρ y t) (u y t) (p y t) a) x))) s volume)
    (hdiss_int : IntegrableOn (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ u y t i) x *
        viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) x i j) s volume) :
    let Φ := fun y τ ↦ transformedState (ρ y τ) (u y τ) (p y τ)
    2 * (∫ x in s, Φ x t ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) t)) +
      2 * (∫ x in s, ∑ i : Fin 2, ∑ j : Fin 2,
        partialDeriv j (fun y ↦ u y t i) x *
          viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) x i j) +
      (∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        let τStar := viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) y
        boundaryTermBT (normalVel n (u y t)) (rotatedStatePhi1 n (Φ y t))
          (tangentialVel n (u y t)) (p y t)
          (rotatedTractionVec τStar n 0) (rotatedTractionVec τStar n 1) ∂μHE[1]) = 0 := by
  have haux := weak_skewSymmetric_energy_rate_eq hs hs_bdd hU hsub (liftVol := 0) (Lval := 0)
    hρ_pos hρ_diff hu_diff hΦ_diff hτ_diff
    (fun x hx ↦ (isWeakSkewSymmetricVOFAt_zero_iff _ _ _ _).mpr (hsol x hx))
    hconv_cd hflux_cd hint1 hint2 hdiss_int
    (by simp) (by simp)
  simpa using haux

/-- Time-derivative form of the continuous energy rate:
`(d/dt) ‖Φ(t)‖_{Ĩ}² + 2 ∫_s ∑_{i,j} ∂_j u_i τ*_{ij} + ∫_{∂*s} 𝔹𝕋 dℋ¹ = 0`. -/
theorem deriv_continuousEnergySq_eq_ener3 {s U : Set E₂}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    {ρ μ p : E₂ → ℝ → ℝ} {u : E₂ → ℝ → E₂} {t : ℝ}
    (hdt : HasDerivAt (fun τ ↦ continuousEnergySq s
      (fun x ↦ transformedState (ρ x τ) (u x τ) (p x τ)))
      (2 * ∫ x in s, transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦
        deriv (fun τ ↦ transformedState (ρ x τ) (u x τ) (p x τ) a) t)) t)
    (hρ_pos : ∀ x ∈ U, 0 < ρ x t)
    (hρ_diff : ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hu_diff : ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hΦ_diff : ∀ x ∈ s, DifferentiableAt ℝ
      (fun y ↦ transformedState (ρ y t) (u y t) (p y t)) x)
    (hτ_diff : ∀ x ∈ s, ∀ i j : Fin 2, DifferentiableAt ℝ
      (fun y ↦ totalStress (fun z ↦ μ z t) (fun z ↦ p z t) (fun z ↦ u z t) y i j) x)
    (hsol : ∀ x ∈ s, IsSkewSymmetricVOFAt μ
      (fun y τ ↦ transformedState (ρ y τ) (u y τ) (p y τ)) x t)
    (hconv_cd : ContDiffOn ℝ 1 (convectiveFluxField (fun y ↦ u y t)
      (fun y ↦ transformedState (ρ y t) (u y t) (p y t))) U)
    (hflux_cd : ContDiffOn ℝ 1 (stressVelocityFluxField (fun z ↦ μ z t)
      (fun z ↦ p z t) (fun z ↦ u z t)) U)
    (hint1 : IntegrableOn (fun x ↦
      transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦
        deriv (fun τ ↦ transformedState (ρ x τ) (u x τ) (p x τ) a) t)) s volume)
    (hint2 : IntegrableOn (fun x ↦
      transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ ∑ j : Fin 2,
        ((fun a ↦ partialDeriv j (fun y ↦
            (tildeAMatrix (velocityOfState (transformedState (ρ y t) (u y t) (p y t))) j *ᵥ
              transformedState (ρ y t) (u y t) (p y t)) a) x) +
          tildeAMatrix (velocityOfState (transformedState (ρ x t) (u x t) (p x t))) j *ᵥ
            (fun a ↦ partialDeriv j
              (fun y ↦ transformedState (ρ y t) (u y t) (p y t) a) x))) s volume)
    (hdiss_int : IntegrableOn (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ u y t i) x *
        viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) x i j) s volume) :
    let Φ := fun y τ ↦ transformedState (ρ y τ) (u y τ) (p y τ)
    deriv (fun τ ↦ continuousEnergySq s (fun x ↦ Φ x τ)) t +
      2 * (∫ x in s, ∑ i : Fin 2, ∑ j : Fin 2,
        partialDeriv j (fun y ↦ u y t i) x *
          viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) x i j) +
      (∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        let τStar := viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) y
        boundaryTermBT (normalVel n (u y t)) (rotatedStatePhi1 n (Φ y t))
          (tangentialVel n (u y t)) (p y t)
          (rotatedTractionVec τStar n 0) (rotatedTractionVec τStar n 1) ∂μHE[1]) = 0 := by
  dsimp only
  have he3 := continuous_energy_rate_eq_ener3 hs hs_bdd hU hsub hρ_pos hρ_diff hu_diff hΦ_diff
    hτ_diff hsol hconv_cd hflux_cd hint1 hint2 hdiss_int
  rw [hdt.deriv]
  exact he3

end IntegratedEnergy

/-! ### 5. Weak SAT Boundary Lifting and External-Data Energy Bound -/

section WeakSATContinuous

/-- Distributional boundary lifting operator `L` on `s ⊆ ℝ²` (`VOF.v21_clean.tex` line 335):
for smooth vector fields `ψ, φ ∈ C^∞(ℝ², ℝ⁴)`, the volumetric pairing `L φ ψ` (representing
`∫_{x ∈ s} ψ(x)^T L(φ)(x)`) equals `∫_{y ∈ ∂*s} ψ(y)^T φ(y) dℋ¹`. -/
def IsLiftingOperator (s : Set E₂)
    (L : (E₂ → Fin 4 → ℝ) → (E₂ → Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ ψ φ : E₂ → Fin 4 → ℝ, ContDiff ℝ ⊤ ψ → ContDiff ℝ ⊤ φ →
    L φ ψ = ∫ y in reducedBoundary volume ⊤ s, ψ y ⬝ᵥ φ y ∂μHE[1]

/-- Evaluation lemma for `IsLiftingOperator`. -/
theorem IsLiftingOperator.eq {s : Set E₂} {L : (E₂ → Fin 4 → ℝ) → (E₂ → Fin 4 → ℝ) → ℝ}
    (hL : IsLiftingOperator s L) {ψ φ : E₂ → Fin 4 → ℝ}
    (hψ : ContDiff ℝ ⊤ ψ) (hφ : ContDiff ℝ ⊤ φ) :
    L φ ψ = ∫ y in reducedBoundary volume ⊤ s, ψ y ⬝ᵥ φ y ∂μHE[1] :=
  hL ψ φ hψ hφ

/-- Unfolding characterization of `IsLiftingOperator`. -/
theorem isLiftingOperator_iff (s : Set E₂)
    (L : (E₂ → Fin 4 → ℝ) → (E₂ → Fin 4 → ℝ) → ℝ) :
    IsLiftingOperator s L ↔
      ∀ ψ φ : E₂ → Fin 4 → ℝ, ContDiff ℝ ⊤ ψ → ContDiff ℝ ⊤ φ →
        L φ ψ = ∫ y in reducedBoundary volume ⊤ s, ψ y ⬝ᵥ φ y ∂μHE[1] := by
  exact Iff.rfl

/-- Canonical boundary trace pairing `boundaryTraceLifting s φ ψ = ∫_{y ∈ ∂*s} ψ(y)^T φ(y) dℋ¹`
realizing `IsLiftingOperator s` on any spatial domain `s ⊆ ℝ²`. -/
noncomputable def boundaryTraceLifting (s : Set E₂)
    (φ ψ : E₂ → Fin 4 → ℝ) : ℝ :=
  ∫ y in reducedBoundary volume ⊤ s, ψ y ⬝ᵥ φ y ∂μHE[1]

/-- Unfolding equation for `boundaryTraceLifting`. -/
theorem boundaryTraceLifting_def (s : Set E₂) (φ ψ : E₂ → Fin 4 → ℝ) :
    boundaryTraceLifting s φ ψ =
      ∫ y in reducedBoundary volume ⊤ s, ψ y ⬝ᵥ φ y ∂μHE[1] := by
  rfl

/-- `boundaryTraceLifting s` satisfies `IsLiftingOperator s` for every domain `s ⊆ ℝ²`. -/
theorem isLiftingOperator_boundaryTraceLifting (s : Set E₂) :
    IsLiftingOperator s (boundaryTraceLifting s) :=
  fun _ _ _ _ ↦ rfl

/-- Evaluating `boundaryTraceLifting s` at zero boundary penalty gives `0`. -/
@[simp] theorem boundaryTraceLifting_zero_left (s : Set E₂) (ψ : E₂ → Fin 4 → ℝ) :
    boundaryTraceLifting s 0 ψ = 0 := by
  simp [boundaryTraceLifting]

/-- Weak energy rate equation: with the lifted weak boundary penalty
`2 L(Σ 𝔹ℂ)(Φ) = 2 ∫_{∂*s} Φ^T (Σ 𝔹ℂ) dℋ¹` for smooth `Φ, Σ 𝔹ℂ`, the characteristic-diagonalized
weak energy balance
`E_rate + D_rate + ∫_{∂*s} (W_1^T Λ_1 W_1 + W_2^T Λ_2 W_2) dℋ¹ + 2 L(Σ 𝔹ℂ)(Φ) = 0`
is equivalent to the augmented boundary-integral balance
`E_rate + D_rate + ∫_{∂*s} 𝔹𝕋 dℋ¹ + 2 ∫_{∂*s} Φ^T (Σ 𝔹ℂ) dℋ¹ = 0`. -/
theorem weak_energy_rate_eq_ener4 {s : Set E₂}
    {L : (E₂ → Fin 4 → ℝ) → (E₂ → Fin 4 → ℝ) → ℝ} (hL : IsLiftingOperator s L)
    {ρ p : E₂ → ℝ} {u : E₂ → E₂} {τStar : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    {Φ sigmaBC : E₂ → Fin 4 → ℝ} {E_rate D_rate : ℝ}
    (hΦ_cd : ContDiff ℝ ⊤ Φ) (hsigma_cd : ContDiff ℝ ⊤ sigmaBC)
    (hΦ : ∀ y, Φ y = transformedState (ρ y) (u y) (p y))
    (hρ_pos : ∀ y ∈ reducedBoundary volume ⊤ s, 0 < ρ y)
    (hun_ne : ∀ y ∈ reducedBoundary volume ⊤ s, normalVel (outerNormal volume ⊤ s y) (u y) ≠ 0) :
    (E_rate + D_rate +
      (∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        let un := normalVel n (u y)
        let φ₀ := Real.sqrt (ρ y)
        let Φ₁ := rotatedStatePhi1 n (Φ y)
        let Φ₂ := boundaryStatePhi2 (p y) (τStar y) n
        charVecW1 un φ₀ Φ₁ Φ₂ ⬝ᵥ (charLambda1 un *ᵥ charVecW1 un φ₀ Φ₁ Φ₂) +
          charVecW2 φ₀ Φ₂ ⬝ᵥ (charLambda2 un *ᵥ charVecW2 φ₀ Φ₂) ∂μHE[1]) +
      2 * L sigmaBC Φ = 0) ↔
    (E_rate + D_rate +
      (∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        boundaryTermBT (normalVel n (u y)) (rotatedStatePhi1 n (Φ y))
          (tangentialVel n (u y)) (p y)
          (rotatedTractionVec (τStar y) n 0) (rotatedTractionVec (τStar y) n 1) ∂μHE[1]) +
      2 * (∫ y in reducedBoundary volume ⊤ s, Φ y ⬝ᵥ sigmaBC y ∂μHE[1]) = 0) := by
  have hchar_eq : (∫ y in reducedBoundary volume ⊤ s,
      let n := outerNormal volume ⊤ s y
      boundaryTermBT (normalVel n (u y)) (rotatedStatePhi1 n (Φ y))
        (tangentialVel n (u y)) (p y)
        (rotatedTractionVec (τStar y) n 0) (rotatedTractionVec (τStar y) n 1) ∂μHE[1]) =
      ∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        let un := normalVel n (u y)
        let φ₀ := Real.sqrt (ρ y)
        let Φ₁ := rotatedStatePhi1 n (Φ y)
        let Φ₂ := boundaryStatePhi2 (p y) (τStar y) n
        charVecW1 un φ₀ Φ₁ Φ₂ ⬝ᵥ (charLambda1 un *ᵥ charVecW1 un φ₀ Φ₁ Φ₂) +
          charVecW2 φ₀ Φ₂ ⬝ᵥ (charLambda2 un *ᵥ charVecW2 φ₀ Φ₂) ∂μHE[1] := by
    refine setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ ?_
    have hφ₀_ne : Real.sqrt (ρ y) ≠ 0 := (Real.sqrt_pos.mpr (hρ_pos y hy)).ne'
    have hdiag := boundaryTermBT_eq_charDiag hφ₀_ne (hun_ne y hy)
      (tangentialVel (outerNormal volume ⊤ s y) (u y)) (p y)
      (rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 0)
      (rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 1)
    dsimp only at hdiag ⊢
    have hΦ₁ : rotatedStatePhi1 (outerNormal volume ⊤ s y) (Φ y) =
        ![Real.sqrt (ρ y), Real.sqrt (ρ y) * normalVel (outerNormal volume ⊤ s y) (u y),
          Real.sqrt (ρ y) * tangentialVel (outerNormal volume ⊤ s y) (u y)] := by
      rw [hΦ y, transformedState_def, rotatedStatePhi1_transformed]
    rw [hΦ₁]
    simp only [boundaryStatePhi2_def]
    exact hdiag
  rw [hL Φ sigmaBC hΦ_cd hsigma_cd, ← hchar_eq]

/-- **Continuous Inflow–Outflow External-Data Energy Bound**: from the weak-form PDE energy
identity Eq. (3.11) for smooth `Φ, Σ 𝔹ℂ` with weak SAT penalty
`Φ^T (Σ 𝔹ℂ) = (W^-)^T √|Λ^-| (√|Λ^-| W^- - G)` (`σ_0 = 1`), the continuous energy rate plus
viscous dissipation is bounded solely by the external boundary data integral `∫_{∂*s} G^T G dℋ¹`.
-/
theorem weak_inflowOutflow_energy_bound {s : Set E₂}
    {L : (E₂ → Fin 4 → ℝ) → (E₂ → Fin 4 → ℝ) → ℝ} (hL : IsLiftingOperator s L)
    {ρ p : E₂ → ℝ} {u : E₂ → E₂} {τStar : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    {Φ sigmaBC : E₂ → Fin 4 → ℝ} {G : E₂ → Fin 3 → ℝ} {E_rate D_rate : ℝ}
    (hΦ_cd : ContDiff ℝ ⊤ Φ) (hsigma_cd : ContDiff ℝ ⊤ sigmaBC)
    (hΦ : ∀ y, Φ y = transformedState (ρ y) (u y) (p y))
    (hρ_pos : ∀ y ∈ reducedBoundary volume ⊤ s, 0 < ρ y)
    (hun_ne : ∀ y ∈ reducedBoundary volume ⊤ s, normalVel (outerNormal volume ⊤ s y) (u y) ≠ 0)
    (hpen_match : ∀ y ∈ reducedBoundary volume ⊤ s,
      let n := outerNormal volume ⊤ s y
      let un := normalVel n (u y)
      let φ₀ := Real.sqrt (ρ y)
      let Φ₁ := rotatedStatePhi1 n (Φ y)
      let Φ₂ := boundaryStatePhi2 (p y) (τStar y) n
      let Wminus := incomingW un φ₀ Φ₁ Φ₂
      Φ y ⬝ᵥ sigmaBC y = Wminus ⬝ᵥ (sqrtAbsIncomingLambda un *ᵥ inflowOutflowBC un Wminus (G y)))
    (hbt_int : IntegrableOn (fun y ↦
      let n := outerNormal volume ⊤ s y
      boundaryTermBT (normalVel n (u y)) (rotatedStatePhi1 n (Φ y))
        (tangentialVel n (u y)) (p y)
        (rotatedTractionVec (τStar y) n 0) (rotatedTractionVec (τStar y) n 1))
      (reducedBoundary volume ⊤ s) μHE[1])
    (hpen_int : IntegrableOn (fun y ↦ 2 * (Φ y ⬝ᵥ sigmaBC y))
      (reducedBoundary volume ⊤ s) μHE[1])
    (hG_int : IntegrableOn (fun y ↦ -(G y ⬝ᵥ G y))
      (reducedBoundary volume ⊤ s) μHE[1])
    (hener4 : E_rate + D_rate +
      (∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        boundaryTermBT (normalVel n (u y)) (rotatedStatePhi1 n (Φ y))
          (tangentialVel n (u y)) (p y)
          (rotatedTractionVec (τStar y) n 0) (rotatedTractionVec (τStar y) n 1) ∂μHE[1]) +
      2 * L sigmaBC Φ = 0) :
    E_rate + D_rate ≤ ∫ y in reducedBoundary volume ⊤ s, G y ⬝ᵥ G y ∂μHE[1] := by
  have hlower :
      (∫ y in reducedBoundary volume ⊤ s, -(G y ⬝ᵥ G y) ∂μHE[1]) ≤
      (∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        boundaryTermBT (normalVel n (u y)) (rotatedStatePhi1 n (Φ y))
          (tangentialVel n (u y)) (p y)
          (rotatedTractionVec (τStar y) n 0) (rotatedTractionVec (τStar y) n 1) ∂μHE[1]) +
      2 * (∫ y in reducedBoundary volume ⊤ s, Φ y ⬝ᵥ sigmaBC y ∂μHE[1]) := by
    rw [← integral_const_mul, ← integral_add hbt_int hpen_int]
    refine setIntegral_mono_on hG_int (hbt_int.add hpen_int)
      measurableSet_reducedBoundary_measurability ?_
    intro y hy
    have hφ₀_ne : Real.sqrt (ρ y) ≠ 0 := (Real.sqrt_pos.mpr (hρ_pos y hy)).ne'
    have hsat := neg_dotProduct_le_boundaryTermBT_add_sat_penalty hφ₀_ne (hun_ne y hy)
      (tangentialVel (outerNormal volume ⊤ s y) (u y)) (p y)
      (rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 0)
      (rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 1) (G y)
    dsimp only at hsat ⊢
    have hΦ₁ : rotatedStatePhi1 (outerNormal volume ⊤ s y) (Φ y) =
        ![Real.sqrt (ρ y), Real.sqrt (ρ y) * normalVel (outerNormal volume ⊤ s y) (u y),
          Real.sqrt (ρ y) * tangentialVel (outerNormal volume ⊤ s y) (u y)] := by
      rw [hΦ y, transformedState_def, rotatedStatePhi1_transformed]
    have hp := hpen_match y hy
    dsimp only at hp
    simp only [boundaryStatePhi2_def] at hp ⊢
    rw [hp, hΦ₁]
    exact hsat
  rw [hL Φ sigmaBC hΦ_cd hsigma_cd] at hener4
  dsimp only at hener4 hlower ⊢
  rw [integral_neg] at hlower
  linarith

end WeakSATContinuous

/-! ### 6. Stationary VOF Energy Balance Witness -/

section NonVacuityWitness

private lemma contDiff_stagnationVel_std : ContDiff ℝ ⊤ (stagnationVel 0 1) := by
  have hx0 : ContDiff ℝ ⊤ (fun x : E₂ ↦ x 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ ⊤ (fun x : E₂ ↦ x 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hlin : (stagnationVel 0 1 : E₂ → E₂) =
      fun x ↦ (0 + 1 * x 0) • EuclideanSpace.single 0 1 +
        (-1 * x 1) • EuclideanSpace.single 1 1 := by
    ext x i; fin_cases i <;> simp [stagnationVel_def, EuclideanSpace.single]
  rw [hlin]
  exact (((contDiff_const.add (contDiff_const.mul hx0)).smul contDiff_const).add
    ((contDiff_const.mul hx1).smul contDiff_const))

private lemma contDiff_stagnationPressure_std (ρ₀ : ℝ) :
    ContDiff ℝ ⊤ (stagnationPressure 0 ρ₀ 0 1) := by
  have hx0 : ContDiff ℝ ⊤ (fun x : E₂ ↦ x 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ ⊤ (fun x : E₂ ↦ x 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hpeq : stagnationPressure 0 ρ₀ 0 1 =
      fun x ↦ 0 - (ρ₀ / 2) * ((0 + 1 * x 0) ^ 2 + (1 * x 1) ^ 2) :=
    funext (stagnationPressure_def 0 ρ₀ 0 1)
  rw [hpeq]
  exact contDiff_const.sub (contDiff_const.mul
    (((contDiff_const.add (contDiff_const.mul hx0)).pow 2).add
      ((contDiff_const.mul hx1).pow 2)))

private lemma contDiff_stagnationPhi_std (ρ₀ : ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ transformedState ρ₀ (stagnationVel 0 1 x)
      (stagnationPressure 0 ρ₀ 0 1 x)) := by
  have hu := contDiff_stagnationVel_std
  have hp := contDiff_stagnationPressure_std ρ₀
  have hΦeq : (fun x ↦ transformedState ρ₀ (stagnationVel 0 1 x) (stagnationPressure 0 ρ₀ 0 1 x)) =
      fun x ↦ ![Real.sqrt ρ₀, Real.sqrt ρ₀ * stagnationVel 0 1 x 0,
        Real.sqrt ρ₀ * stagnationVel 0 1 x 1, stagnationPressure 0 ρ₀ 0 1 x] :=
    funext fun x ↦ transformedState_def _ _ _
  rw [hΦeq, contDiff_pi]
  intro a; fin_cases a
  · exact contDiff_const
  · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hu)
  · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hu)
  · exact hp

private lemma contDiff_stagnationTotalStress_entry (μ₀ ρ₀ : ℝ) (i j : Fin 2) :
    ContDiff ℝ ⊤ (fun x ↦ totalStress (fun _ ↦ μ₀) (stagnationPressure 0 ρ₀ 0 1)
      (stagnationVel 0 1) x i j) := by
  have hp := contDiff_stagnationPressure_std ρ₀
  have hτeq : (fun x ↦ totalStress (fun _ ↦ μ₀) (stagnationPressure 0 ρ₀ 0 1)
      (stagnationVel 0 1) x i j) =
      fun x ↦ Matrix.diagonal ![2 * μ₀ * 1, -2 * μ₀ * 1] i j -
        stagnationPressure 0 ρ₀ 0 1 x * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    ext x; rw [totalStress_def, viscousStress_stagnationVel, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
  rw [hτeq]
  exact contDiff_const.sub (hp.mul contDiff_const)

/-- On any bounded domain `s` of locally finite perimeter, the stationary planar stagnation VOF
solution (`u = stagnationVel 0 1`, `ρL = 2, ρG = 1, μL = 2, μG = 1, α ≡ 1`) has zero time
derivative of `continuousEnergySq` and satisfies the exact balance between volumetric viscous
dissipation and boundary flux (`∫_{∂*s} 𝔹𝕋 dℋ¹`). -/
theorem stagnation_stationary_energy_balance {s : Set E₂}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s) (t : ℝ) :
    let Φ : E₂ → ℝ → Fin 4 → ℝ := fun x _ ↦
      transformedState (mixtureDensity 2 1 1) (stagnationVel 0 1 x)
        (stagnationPressure 0 (mixtureDensity 2 1 1) 0 1 x)
    deriv (fun τ ↦ continuousEnergySq s (fun x ↦ Φ x τ)) t = 0 ∧
    2 * (∫ x in s, ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ stagnationVel 0 1 y i) x *
        viscousStress (fun _ ↦ mixtureViscosity 2 1 1) (stagnationVel 0 1) x i j) +
      (∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        let τStar := viscousStress (fun _ ↦ mixtureViscosity 2 1 1) (stagnationVel 0 1) y
        boundaryTermBT (normalVel n (stagnationVel 0 1 y)) (rotatedStatePhi1 n (Φ y t))
          (tangentialVel n (stagnationVel 0 1 y))
          (stagnationPressure 0 (mixtureDensity 2 1 1) 0 1 y)
          (rotatedTractionVec τStar n 0) (rotatedTractionVec τStar n 1) ∂μHE[1]) = 0 := by
  intro Φ
  have hderiv : deriv (fun τ ↦ continuousEnergySq s (fun x ↦ Φ x τ)) t = 0 := by
    have hconst : (fun τ ↦ continuousEnergySq s (fun x ↦ Φ x τ)) =
        fun _ ↦ continuousEnergySq s (fun x ↦ Φ x 0) := rfl
    rw [hconst, deriv_const]
  refine ⟨hderiv, ?_⟩
  have hρ_val : 0 < mixtureDensity (2 : ℝ) 1 1 := by rw [mixtureDensity_one]; norm_num
  have hskew := isSkewSymmetricVOFSolutionOn_stagnation (ρL := 2) (ρG := 1) (α₀ := 1)
    2 1 0 0 1 hρ_val univ univ
  generalize hρ₀ : mixtureDensity 2 1 1 = ρ₀ at Φ hskew ⊢
  generalize hμ₀ : mixtureViscosity 2 1 1 = μ₀ at hskew ⊢
  have hρ_eq : ρ₀ = 2 := hρ₀.symm.trans (mixtureDensity_one 2 1)
  have hμ_eq : μ₀ = 2 := hμ₀.symm.trans (mixtureViscosity_one 2 1)
  have hρ_pos : 0 < ρ₀ := by rw [hρ_eq]; norm_num
  set Φ₀ : E₂ → Fin 4 → ℝ := fun x ↦
    transformedState ρ₀ (stagnationVel 0 1 x) (stagnationPressure 0 ρ₀ 0 1 x)
  have hu_cd := contDiff_stagnationVel_std
  have hΦ_cd : ContDiff ℝ ⊤ Φ₀ := contDiff_stagnationPhi_std ρ₀
  have hconv_cd : ContDiff ℝ ⊤ (convectiveFluxField (stagnationVel 0 1) Φ₀) := by
    have hceq : convectiveFluxField (stagnationVel 0 1) Φ₀ =
        fun x ↦ (Φ₀ x ⬝ᵥ (tildeAMatrix (stagnationVel 0 1 x) 0 *ᵥ Φ₀ x)) •
          EuclideanSpace.single 0 1 +
        (Φ₀ x ⬝ᵥ (tildeAMatrix (stagnationVel 0 1 x) 1 *ᵥ Φ₀ x)) •
          EuclideanSpace.single 1 1 := by
      ext x j; fin_cases j <;> simp [convectiveFluxField_apply, EuclideanSpace.single]
    rw [hceq]
    have hterm : ∀ j : Fin 2, ContDiff ℝ ⊤
        (fun x ↦ Φ₀ x ⬝ᵥ (tildeAMatrix (stagnationVel 0 1 x) j *ᵥ Φ₀ x)) := fun j ↦ by
      simp_rw [dotProduct_tildeAMatrix_mulVec]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu_cd).mul
        ((((contDiff_pi.mp hΦ_cd 0).pow 2).add ((contDiff_pi.mp hΦ_cd 1).pow 2)).add
          ((contDiff_pi.mp hΦ_cd 2).pow 2))
    exact ((hterm 0).smul contDiff_const).add ((hterm 1).smul contDiff_const)
  have hflux_cd : ContDiff ℝ ⊤ (stressVelocityFluxField (fun _ ↦ μ₀)
      (stagnationPressure 0 ρ₀ 0 1) (stagnationVel 0 1)) := by
    have hfeq : stressVelocityFluxField (fun _ ↦ μ₀)
        (stagnationPressure 0 ρ₀ 0 1) (stagnationVel 0 1) =
        fun x ↦ (∑ i : Fin 2, stagnationVel 0 1 x i *
          totalStress (fun _ ↦ μ₀) (stagnationPressure 0 ρ₀ 0 1) (stagnationVel 0 1) x i 0) •
          EuclideanSpace.single 0 1 +
        (∑ i : Fin 2, stagnationVel 0 1 x i *
          totalStress (fun _ ↦ μ₀) (stagnationPressure 0 ρ₀ 0 1) (stagnationVel 0 1) x i 1) •
          EuclideanSpace.single 1 1 := by
      ext x j; fin_cases j <;> simp [stressVelocityFluxField_apply, EuclideanSpace.single]
    rw [hfeq]
    have hcomp : ∀ j : Fin 2, ContDiff ℝ ⊤ (fun x ↦ ∑ i : Fin 2, stagnationVel 0 1 x i *
        totalStress (fun _ ↦ μ₀) (stagnationPressure 0 ρ₀ 0 1) (stagnationVel 0 1) x i j) :=
      fun j ↦ ContDiff.sum fun i _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu_cd).mul
          (contDiff_stagnationTotalStress_entry μ₀ ρ₀ i j)
    exact ((hcomp 0).smul contDiff_const).add ((hcomp 1).smul contDiff_const)
  have hK := hs_bdd.isCompact_closure
  have hd00 : ∀ x : E₂, partialDeriv 0 (fun y ↦ stagnationVel 0 1 y 0) x = 1 := fun x ↦ by
    have hfn : (fun y : E₂ ↦ stagnationVel 0 1 y 0) = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
      ext y; simp [stagnationVel_def]
    rw [hfn, partialDeriv_apply, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.fderiv]
    simp [EuclideanSpace.single]
  have hd11 : ∀ x : E₂, partialDeriv 1 (fun y ↦ stagnationVel 0 1 y 1) x = -1 := fun x ↦ by
    have hfn : (fun y : E₂ ↦ stagnationVel 0 1 y 1) =
        fun y ↦ (-1 : ℝ) * EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) y := by
      ext y; simp [stagnationVel_def]
    rw [hfn, partialDeriv_apply,
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul (-1)).fderiv,
      smul_apply, smul_eq_mul]
    simp [EuclideanSpace.single]
  have hdiss_eq : (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ stagnationVel 0 1 y i) x *
        viscousStress (fun _ ↦ μ₀) (stagnationVel 0 1) x i j) = fun _ ↦ (8 : ℝ) := by
    ext x
    rw [viscousStress_stagnationVel μ₀ 0 1 x, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      hd00 x, hd11 x]
    simp only [Fin.isValue, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq,
      zero_ne_one, not_false_eq_true, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hμ_eq]; ring
  have hconv_integrand_cont : Continuous (fun x ↦ Φ₀ x ⬝ᵥ ∑ j : Fin 2,
      ((fun a ↦ partialDeriv j (fun y ↦
          (tildeAMatrix (velocityOfState (Φ₀ y)) j *ᵥ Φ₀ y) a) x) +
        tildeAMatrix (velocityOfState (Φ₀ x)) j *ᵥ
          (fun a ↦ partialDeriv j (fun y ↦ Φ₀ y a) x))) := by
    have heq_fn : (fun x ↦ Φ₀ x ⬝ᵥ ∑ j : Fin 2,
        ((fun a ↦ partialDeriv j (fun y ↦
            (tildeAMatrix (velocityOfState (Φ₀ y)) j *ᵥ Φ₀ y) a) x) +
          tildeAMatrix (velocityOfState (Φ₀ x)) j *ᵥ
            (fun a ↦ partialDeriv j (fun y ↦ Φ₀ y a) x))) =
        fun x ↦ spatialDiv (convectiveFluxField (stagnationVel 0 1) Φ₀) x := by
      ext x
      have hvel_pt : ∀ y, velocityOfState (Φ₀ y) = stagnationVel 0 1 y :=
        fun y ↦ velocityOfState_transformedState hρ_pos _ _
      have h1 := dotProduct_skewConvective_eq_half_spatialDiv
        (hu_cd.differentiable (by simp) x) (hΦ_cd.differentiable (by simp) x)
      rw [dotProduct_smul, smul_eq_mul] at h1
      have h2 : Φ₀ x ⬝ᵥ ∑ j : Fin 2,
          ((fun a ↦ partialDeriv j (fun y ↦ (tildeAMatrix (stagnationVel 0 1 y) j *ᵥ Φ₀ y) a) x) +
            tildeAMatrix (stagnationVel 0 1 x) j *ᵥ
              (fun a ↦ partialDeriv j (fun y ↦ Φ₀ y a) x)) =
          spatialDiv (convectiveFluxField (stagnationVel 0 1) Φ₀) x := by
        linarith
      simp_rw [hvel_pt]
      exact h2
    rw [heq_fn]
    have hdiv_cd : ContDiff ℝ 0 (spatialDiv (convectiveFluxField (stagnationVel 0 1) Φ₀)) := by
      have hEq : spatialDiv (convectiveFluxField (stagnationVel 0 1) Φ₀) =
          fun x ↦ ∑ i : Fin 2,
            partialDeriv i (fun y ↦ convectiveFluxField (stagnationVel 0 1) Φ₀ y i) x := rfl
      rw [hEq]
      exact ContDiff.sum fun i _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hconv_cd).partialDeriv
          (m := 0) (by norm_num) i
    exact hdiv_cd.continuous
  have he3 := continuous_energy_rate_eq_ener3 hs hs_bdd isOpen_univ (subset_univ _)
    (fun _ _ ↦ hρ_pos)
    (fun _ _ ↦ differentiableAt_const _)
    (fun x _ ↦ hu_cd.differentiable (by simp) x)
    (fun x _ ↦ hΦ_cd.differentiable (by simp) x)
    (fun x _ i j ↦ (contDiff_stagnationTotalStress_entry μ₀ ρ₀ i j).differentiable (by simp) x)
    (fun x _ ↦ (isSkewSymmetricVOFSolutionOn_iff _ _ _ _).mp hskew x (mem_univ _) t (mem_univ _))
    (hconv_cd.of_le (by norm_num)).contDiffOn
    (hflux_cd.of_le (by norm_num)).contDiffOn
    (by
      have h0 : (fun x ↦ Φ₀ x ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun _ ↦ Φ₀ x a) t)) = 0 := by
        ext x; simp
      rw [h0]; exact integrableOn_zero)
    (hconv_integrand_cont.continuousOn.integrableOn_compact hK |>.mono_set subset_closure)
    (by rw [hdiss_eq]; exact (continuousOn_const.integrableOn_compact hK).mono_set subset_closure)
  have hdt0 : (∫ x in s, Φ₀ x ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun _ ↦ Φ₀ x a) t)) = 0 := by
    have h0 : (fun x ↦ Φ₀ x ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun _ ↦ Φ₀ x a) t)) = 0 := by
      ext x; simp
    rw [h0]; simp
  dsimp only [Φ, Φ₀] at he3 hdt0 ⊢
  rw [hdt0, mul_zero, zero_add] at he3
  simpa only [hρ₀] using he3

/-- Joint non-vacuity witness for `IsLiftingOperator` and `weak_energy_rate_eq_ener4`: on any
bounded domain `s` of locally finite perimeter, the smooth stationary planar stagnation VOF state
with `sigmaBC = 0` and `L = boundaryTraceLifting s` satisfies `IsLiftingOperator s L` and the
characteristic-diagonalized weak energy identity Eq. (3.11) whenever `u_n ≠ 0` along
`∂*s`. -/
theorem stagnation_weak_energy_balance_witness {s : Set E₂}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hun_ne : ∀ y ∈ reducedBoundary volume ⊤ s,
      normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y) ≠ 0) :
    let Φ : E₂ → Fin 4 → ℝ := fun x ↦
      transformedState (mixtureDensity 2 1 1) (stagnationVel 0 1 x)
        (stagnationPressure 0 (mixtureDensity 2 1 1) 0 1 x)
    let D_rate : ℝ := 2 * (∫ x in s, ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ stagnationVel 0 1 y i) x *
        viscousStress (fun _ ↦ mixtureViscosity 2 1 1) (stagnationVel 0 1) x i j)
    IsLiftingOperator s (boundaryTraceLifting s) ∧
    0 + D_rate +
      (∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        let un := normalVel n (stagnationVel 0 1 y)
        let φ₀ := Real.sqrt (mixtureDensity 2 1 1)
        let Φ₁ := rotatedStatePhi1 n (Φ y)
        let Φ₂ := boundaryStatePhi2 (stagnationPressure 0 (mixtureDensity 2 1 1) 0 1 y)
          (viscousStress (fun _ ↦ mixtureViscosity 2 1 1) (stagnationVel 0 1) y) n
        charVecW1 un φ₀ Φ₁ Φ₂ ⬝ᵥ (charLambda1 un *ᵥ charVecW1 un φ₀ Φ₁ Φ₂) +
          charVecW2 φ₀ Φ₂ ⬝ᵥ (charLambda2 un *ᵥ charVecW2 φ₀ Φ₂) ∂μHE[1]) +
      2 * boundaryTraceLifting s 0 Φ = 0 := by
  intro Φ D_rate
  refine ⟨isLiftingOperator_boundaryTraceLifting s, ?_⟩
  have hbal := (stagnation_stationary_energy_balance hs hs_bdd 0).2
  have hΦ_cd : ContDiff ℝ ⊤ Φ := contDiff_stagnationPhi_std (mixtureDensity 2 1 1)
  have hρ_pos : ∀ y ∈ reducedBoundary volume ⊤ s, 0 < mixtureDensity (2 : ℝ) 1 1 := fun _ _ ↦ by
    rw [mixtureDensity_one]; norm_num
  have hiff := weak_energy_rate_eq_ener4 (isLiftingOperator_boundaryTraceLifting s)
    (τStar := fun y ↦ viscousStress (fun _ ↦ mixtureViscosity 2 1 1) (stagnationVel 0 1) y)
    (sigmaBC := (0 : E₂ → Fin 4 → ℝ))
    hΦ_cd (contDiff_const (c := (0 : Fin 4 → ℝ))) (fun _ ↦ rfl) hρ_pos hun_ne
    (E_rate := 0) (D_rate := D_rate)
  refine hiff.mpr ?_
  have hzero : (∫ y in reducedBoundary volume ⊤ s, Φ y ⬝ᵥ (0 : Fin 4 → ℝ) ∂μHE[1]) = 0 := by
    simp
  change 0 + D_rate + _ +
    2 * (∫ y in reducedBoundary volume ⊤ s, Φ y ⬝ᵥ (0 : Fin 4 → ℝ) ∂μHE[1]) = 0
  rw [hzero, mul_zero, add_zero, zero_add]
  exact hbal

end NonVacuityWitness

end Papers.arxiv_2406_19525
