module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongqi Liang, Jesús Pérez-Ríos,
   "Classical Grand Angular Momentum in N-Body Problems", arXiv:2405.05233,
   https://arxiv.org/abs/2405.05233, DOI: https://doi.org/10.1007/s00601-025-01996-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05233.HypersphericalTree
public import Papers.arxiv_2405_05233.JacobiCoordinates
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# N-Body Scattering Angle Differential Equations and Effective Hyperradial Potentials

Formalizes Section 4.2 (`\label{diffeq}`, lines 654–688) of Zhongqi
Liang and Jesús Pérez-Ríos, *Classical Grand Angular Momentum in N-Body Problems*
(`arXiv:2405.05233`, DOI `10.1007/s00601-025-01996-8`), connecting the first- and second-order
hyperspherical scattering differential equations end-to-end with the `N`-body mass-weighted Jacobi
coordinates of Section 2, the hyperspherical coordinate trees and angular speed theorem of
Sections 3–4, and the grand angular momentum conservation laws of Section 4.

## Main declarations (in `Papers.arxiv_2405_05233`)

* Effective hyperradial potential: `effectiveHyperradialPotential`,
  `effectiveHyperradialPotential_eq_integral`,
  `effectiveHyperradialPotential_eq_toSphere_div`,
  `effectiveHyperradialPotential_central`, `effectiveHyperradialPotential_norm`,
  `integrable_sphereSlice_of_continuousOn`, `effectiveHyperradialPotential_add`,
  `effectiveHyperradialPotential_const_mul`, `effectiveHyperradialPotential_mono`,
  `effectiveHyperradialPotential_comp_linearIsometryEquiv`.
* First- and second-order scattering equations:
  `scatteringAngleRHS`, `energy_mul_radial_factor_eq_sub_effectivePotential`,
  `mul_deriv_radius_sq_eq_energy_mul_radial_factor`,
  `radial_factor_pos_of_deriv_radius_ne_zero`,
  `norm_deriv_unit_div_deriv_radius_sq_eq_of_potential_eq`,
  `norm_deriv_unit_div_deriv_radius_sq_eq_scatteringAngleRHS`,
  `norm_deriv_unitOfRadius_sq_eq_div_deriv_radius_sq`,
  `norm_deriv_unitOfRadius_sq_eq_scatteringAngleRHS`,
  `planar_scattering_deriv_angle_sq_eq_scatteringAngleRHS`,
  `norm_deriv_hypersphericalUnit_eq_treeAngularSpeedSq`,
  `treeAngularSpeedSq_eq_scatteringAngleRHS`,
  `twoForkSixTree_scattering_eq_scatteringAngleRHS`,
  `inner_unit_deriv_deriv_eq_neg_norm_deriv_sq`,
  `inner_unit_deriv_deriv_eq_div_deriv_radius_sq`,
  `inner_unit_deriv_deriv_eq_neg_scatteringAngleRHS`.
* End-to-end `N`-body Jacobi scattering and three-body witness: `massWeightedCoordLift`,
  `jacobiCoord_massWeightedCoordLift`,
  `stackedMassWeightedCoord_massWeightedCoordLift`,
  `oneBodyHamiltonian_eq_of_centralPotential`,
  `jacobi_centralForce_scattering_equations`,
  `jacobi_hypersphericalTree_scattering_equation`,
  `exists_threeBody_jacobi_scattering_witness`.

## Source correspondence

* `main.tex`:
  - Effective hyperradial potential `V_eff(ρ)` (lines 667–671):
    `effectiveHyperradialPotential`, `effectiveHyperradialPotential_eq_integral`,
    `effectiveHyperradialPotential_central`.
  - First-order equation `\label{diffeq}` and tree/two-body specializations (lines 672–676, 681):
    `scatteringAngleRHS`, `radial_factor_pos_of_deriv_radius_ne_zero`,
    `norm_deriv_unit_div_deriv_radius_sq_eq_scatteringAngleRHS`,
    `norm_deriv_unitOfRadius_sq_eq_scatteringAngleRHS`,
    `treeAngularSpeedSq_eq_scatteringAngleRHS`,
    `planar_scattering_deriv_angle_sq_eq_scatteringAngleRHS`.
  - Second-order equation `\label{2nd-orderdiffeq}` and Jacobi reduction (lines 677–680):
    `inner_unit_deriv_deriv_eq_neg_norm_deriv_sq`,
    `inner_unit_deriv_deriv_eq_div_deriv_radius_sq`,
    `inner_unit_deriv_deriv_eq_neg_scatteringAngleRHS`,
    `jacobi_centralForce_scattering_equations`,
    `exists_threeBody_jacobi_scattering_witness`.

## Formalization Notes
None.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix Topology

namespace Papers.arxiv_2405_05233

open Dynamics BinaryTreeShape

/-! ### 1. Angular-Averaged Effective Hyperradial Potential -/

section EffectiveHyperradialPotential

private lemma nontrivial_euclideanSpace {ι : Type*} [Nonempty ι] :
    Nontrivial (EuclideanSpace ℝ ι) :=
  (WithLp.equiv 2 (ι → ℝ)).symm.injective.nontrivial

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma uniformSphereMeasure_univ_toReal_eq_one [Nonempty ι] :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) Set.univ).toReal = 1 := by
  have : Nontrivial (EuclideanSpace ℝ ι) := nontrivial_euclideanSpace
  rw [measure_univ, ENNReal.toReal_one]

/-- Angular-averaged effective hyperradial potential
`V_eff(ρ) = (∫ V(ρ • Ω) dΩ) / (∫ dΩ)` over the unit sphere in `EuclideanSpace ℝ ι` equipped with
`TauCeti.Probability.uniformSphereMeasure`. -/
noncomputable def effectiveHyperradialPotential (V : EuclideanSpace ℝ ι → ℝ) (ρ : ℝ) : ℝ :=
  (∫ Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, V (ρ • (Ω : EuclideanSpace ℝ ι))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) /
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) Set.univ).toReal
theorem effectiveHyperradialPotential_def (V : EuclideanSpace ℝ ι → ℝ) (ρ : ℝ) :
    effectiveHyperradialPotential V ρ =
      (∫ Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, V (ρ • (Ω : EuclideanSpace ℝ ι))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) /
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) Set.univ).toReal := rfl
/-- When `ι` is nonempty, `uniformSphereMeasure (EuclideanSpace ℝ ι)` has unit total mass and
`effectiveHyperradialPotential V ρ` reduces directly to the sphere expectation of `Ω ↦ V (ρ • Ω)`.
-/
theorem effectiveHyperradialPotential_eq_integral [Nonempty ι]
    (V : EuclideanSpace ℝ ι → ℝ) (ρ : ℝ) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) Set.univ).toReal = 1 ∧
      effectiveHyperradialPotential V ρ =
        ∫ Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, V (ρ • (Ω : EuclideanSpace ℝ ι))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) :=
  ⟨uniformSphereMeasure_univ_toReal_eq_one,
    by rw [effectiveHyperradialPotential_def, uniformSphereMeasure_univ_toReal_eq_one, div_one]⟩
/-- Equivalence with the unnormalized surface measure `Measure.toSphere volume` in positive
dimension: `effectiveHyperradialPotential V ρ` equals the surface integral divided by the total
surface area `(volume.toSphere Set.univ).toReal`. -/
theorem effectiveHyperradialPotential_eq_toSphere_div [Nonempty ι]
    (V : EuclideanSpace ℝ ι → ℝ) (ρ : ℝ) :
    effectiveHyperradialPotential V ρ =
      (∫ Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, V (ρ • (Ω : EuclideanSpace ℝ ι))
          ∂(volume : Measure (EuclideanSpace ℝ ι)).toSphere) /
        ((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ).toReal := by
  have : Nontrivial (EuclideanSpace ℝ ι) := nontrivial_euclideanSpace
  rw [(effectiveHyperradialPotential_eq_integral V ρ).2,
    TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul, inv_mul_eq_div]
/-- Central-potential evaluation: if `ι` is nonempty, `0 ≤ ρ`, and `V x = U ρ` for every vector `x`
of norm `ρ`, then `effectiveHyperradialPotential V ρ = U ρ` without any integrability hypothesis. -/
theorem effectiveHyperradialPotential_central [Nonempty ι]
    {V : EuclideanSpace ℝ ι → ℝ} {U : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hV : ∀ x : EuclideanSpace ℝ ι, ‖x‖ = ρ → V x = U ρ) :
    effectiveHyperradialPotential V ρ = U ρ := by
  have : Nontrivial (EuclideanSpace ℝ ι) := nontrivial_euclideanSpace
  have hcongr : (fun Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      V (ρ • (Ω : EuclideanSpace ℝ ι))) = fun _ ↦ U ρ := funext fun Ω ↦
    hV _ (by rw [norm_smul, Real.norm_of_nonneg hρ, mem_sphere_zero_iff_norm.mp Ω.2, mul_one])
  rw [(effectiveHyperradialPotential_eq_integral V ρ).2, hcongr, integral_const, probReal_univ,
    one_smul]
@[simp] theorem effectiveHyperradialPotential_norm [Nonempty ι]
    (U : ℝ → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    effectiveHyperradialPotential (fun x : EuclideanSpace ℝ ι ↦ U ‖x‖) ρ = U ρ :=
  effectiveHyperradialPotential_central hρ fun _ hx ↦ congrArg U hx
@[simp] theorem effectiveHyperradialPotential_const [Nonempty ι] (c ρ : ℝ) :
    effectiveHyperradialPotential (fun _ : EuclideanSpace ℝ ι ↦ c) ρ = c := by
  have : Nontrivial (EuclideanSpace ℝ ι) := nontrivial_euclideanSpace
  rw [(effectiveHyperradialPotential_eq_integral _ ρ).2, integral_const, probReal_univ, one_smul]
@[simp, grind =] theorem effectiveHyperradialPotential_zero_radius [Nonempty ι]
    (V : EuclideanSpace ℝ ι → ℝ) : effectiveHyperradialPotential V 0 = V 0 :=
  effectiveHyperradialPotential_central (U := fun _ ↦ V 0) le_rfl fun _ hx ↦
    congrArg V (norm_eq_zero.mp hx)
/-- Any potential continuous on the sphere of radius `|ρ|` has an integrable angular slice on the
unit sphere with respect to `uniformSphereMeasure`. -/
theorem integrable_sphereSlice_of_continuousOn {V : EuclideanSpace ℝ ι → ℝ} {ρ : ℝ}
    (hV : ContinuousOn V (Metric.sphere (0 : EuclideanSpace ℝ ι) |ρ|)) :
    Integrable (fun Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦ V (ρ • (Ω : EuclideanSpace ℝ ι)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) := by
  have hcont : Continuous (fun Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      ρ • (Ω : EuclideanSpace ℝ ι)) := continuous_subtype_val.const_smul ρ
  refine (hV.comp_continuous hcont fun Ω ↦ ?_).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp Ω.2,
    mul_one]
/-- Every continuous potential on `EuclideanSpace ℝ ι` has an integrable angular slice at `ρ`. -/
theorem integrable_sphereSlice_of_continuous {V : EuclideanSpace ℝ ι → ℝ} (hV : Continuous V)
    (ρ : ℝ) : Integrable (fun Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      V (ρ • (Ω : EuclideanSpace ℝ ι)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) :=
  integrable_sphereSlice_of_continuousOn hV.continuousOn
/-- Additivity of `effectiveHyperradialPotential` for sphere-integrable potentials at radius `ρ`. -/
theorem effectiveHyperradialPotential_add {V₁ V₂ : EuclideanSpace ℝ ι → ℝ} {ρ : ℝ}
    (h₁ : Integrable (fun Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      V₁ (ρ • (Ω : EuclideanSpace ℝ ι)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)))
    (h₂ : Integrable (fun Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      V₂ (ρ • (Ω : EuclideanSpace ℝ ι)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι))) :
    effectiveHyperradialPotential (fun x ↦ V₁ x + V₂ x) ρ =
      effectiveHyperradialPotential V₁ ρ + effectiveHyperradialPotential V₂ ρ := by
  rw [effectiveHyperradialPotential_def, effectiveHyperradialPotential_def,
    effectiveHyperradialPotential_def, integral_add h₁ h₂, add_div]
/-- Scalar homogeneity of `effectiveHyperradialPotential` in the potential. -/
theorem effectiveHyperradialPotential_const_mul (c : ℝ) (V : EuclideanSpace ℝ ι → ℝ) (ρ : ℝ) :
    effectiveHyperradialPotential (fun x ↦ c * V x) ρ = c * effectiveHyperradialPotential V ρ := by
  rw [effectiveHyperradialPotential_def, effectiveHyperradialPotential_def, integral_const_mul,
    mul_div_assoc]
@[simp] theorem effectiveHyperradialPotential_neg (V : EuclideanSpace ℝ ι → ℝ) (ρ : ℝ) :
    effectiveHyperradialPotential (fun x ↦ -V x) ρ = -effectiveHyperradialPotential V ρ := by
  simpa using effectiveHyperradialPotential_const_mul (-1) V ρ
/-- Monotonicity of `effectiveHyperradialPotential` for sphere-integrable potentials satisfying
`V₁ (ρ • Ω) ≤ V₂ (ρ • Ω)` on the unit sphere. -/
theorem effectiveHyperradialPotential_mono {V₁ V₂ : EuclideanSpace ℝ ι → ℝ} {ρ : ℝ}
    (h₁ : Integrable (fun Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      V₁ (ρ • (Ω : EuclideanSpace ℝ ι)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)))
    (h₂ : Integrable (fun Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      V₂ (ρ • (Ω : EuclideanSpace ℝ ι)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)))
    (hle : ∀ Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      V₁ (ρ • (Ω : EuclideanSpace ℝ ι)) ≤ V₂ (ρ • (Ω : EuclideanSpace ℝ ι))) :
    effectiveHyperradialPotential V₁ ρ ≤ effectiveHyperradialPotential V₂ ρ := by
  rw [effectiveHyperradialPotential_def, effectiveHyperradialPotential_def]
  exact div_le_div_of_nonneg_right (integral_mono h₁ h₂ hle) ENNReal.toReal_nonneg
/-- Orthogonal transformation invariance: precomposing `V` with any linear isometric equivalence
`e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ` leaves `effectiveHyperradialPotential`
invariant. -/
@[simp, grind =] theorem effectiveHyperradialPotential_comp_linearIsometryEquiv
    (e : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) (V : EuclideanSpace ℝ κ → ℝ) (ρ : ℝ) :
    effectiveHyperradialPotential (V ∘ e) ρ = effectiveHyperradialPotential V ρ := by
  have he : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1,
      e x ∈ Metric.sphere (0 : EuclideanSpace ℝ κ) 1 := fun x hx ↦ by simpa using hx
  have he_symm : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ κ) 1,
      e.symm y ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := fun y hy ↦ by simpa using hy
  let g : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ≃ᵐ Metric.sphere (0 : EuclideanSpace ℝ κ) 1 :=
    { toFun := Subtype.map e he, invFun := Subtype.map e.symm he_symm
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      measurable_toFun := e.continuous.measurable.subtype_map he
      measurable_invFun := e.symm.continuous.measurable.subtype_map he_symm }
  have hmap : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)).map g =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ κ) := e.map_uniformSphereMeasure
  have huniv : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ κ) Set.univ =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) Set.univ := by
    rw [← hmap, Measure.map_apply g.measurable MeasurableSet.univ, Set.preimage_univ]
  have hint : (∫ Ω : Metric.sphere (0 : EuclideanSpace ℝ κ) 1, V (ρ • (Ω : EuclideanSpace ℝ κ))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ κ)) =
      ∫ Ω : Metric.sphere (0 : EuclideanSpace ℝ ι) 1, V (e (ρ • (Ω : EuclideanSpace ℝ ι)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι) := by
    rw [← hmap, g.measurableEmbedding.integral_map]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Ω ↦ ?_)
    change V (ρ • e Ω.1) = V (e (ρ • Ω.1)); rw [e.map_smul]
  rw [effectiveHyperradialPotential_def, effectiveHyperradialPotential_def, huniv, hint]; rfl

end EffectiveHyperradialPotential

/-! ### 2. First-Order N-Body Scattering Angle Differential Equation -/

section FirstOrderScatteringEquation

/-- Right-hand side `b² / (ρ⁴ * (1 - b² / ρ² - U(ρ) / E))` of the first-order `N`-body
hyperspherical scattering angle differential equation. -/
noncomputable def scatteringAngleRHS (b E : ℝ) (U : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  b ^ 2 / (ρ ^ 4 * (1 - b ^ 2 / ρ ^ 2 - U ρ / E))
theorem scatteringAngleRHS_def (b E : ℝ) (U : ℝ → ℝ) (ρ : ℝ) :
    scatteringAngleRHS b E U ρ = b ^ 2 / (ρ ^ 4 * (1 - b ^ 2 / ρ ^ 2 - U ρ / E)) := rfl
@[simp, grind =] theorem scatteringAngleRHS_zero_impact (E : ℝ) (U : ℝ → ℝ) (ρ : ℝ) :
    scatteringAngleRHS 0 E U ρ = 0 := by simp [scatteringAngleRHS_def]
@[simp, grind =] theorem scatteringAngleRHS_neg_impact (b E : ℝ) (U : ℝ → ℝ) (ρ : ℝ) :
    scatteringAngleRHS (-b) E U ρ = scatteringAngleRHS b E U ρ := by simp [scatteringAngleRHS_def]
/-- Nonnegativity of `scatteringAngleRHS b E U ρ` when `0 ≤ 1 - b² / ρ² - U(ρ) / E`. -/
theorem scatteringAngleRHS_nonneg (b : ℝ) {E : ℝ} {U : ℝ → ℝ} {ρ : ℝ}
    (hallow : 0 ≤ 1 - b ^ 2 / ρ ^ 2 - U ρ / E) : 0 ≤ scatteringAngleRHS b E U ρ := by
  rw [scatteringAngleRHS_def]; exact div_nonneg (sq_nonneg b) (mul_nonneg (by positivity) hallow)
/-- Strict positivity of `scatteringAngleRHS b E U ρ` for `b ≠ 0`, `ρ ≠ 0`, and
`0 < 1 - b² / ρ² - U(ρ) / E`. -/
theorem scatteringAngleRHS_pos {b E : ℝ} {U : ℝ → ℝ} {ρ : ℝ}
    (hb : b ≠ 0) (hρ : ρ ≠ 0) (hallow : 0 < 1 - b ^ 2 / ρ ^ 2 - U ρ / E) :
    0 < scatteringAngleRHS b E U ρ := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hρ4 : 0 < ρ ^ 4 := by have := sq_pos_of_ne_zero hρ; nlinarith
  rw [scatteringAngleRHS_def]; positivity
/-- Bridge between `E * (1 - b² / ρ² - U(ρ) / E)` and `TauCeti.effectivePotential` at grand angular
momentum `ℓ = √(2 μ E b²)` when `0 < μ` and `0 < E`. -/
theorem energy_mul_radial_factor_eq_sub_effectivePotential
    {μ b E : ℝ} (hμ : 0 < μ) (hE : 0 < E) (U : ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    E * (1 - b ^ 2 / ρ ^ 2 - U ρ / E) =
      E - TauCeti.effectivePotential μ √(2 * μ * E * b ^ 2) U ρ := by
  rw [TauCeti.effectivePotential_apply, Real.sq_sqrt (by positivity)]
  field_simp [hμ.ne', hE.ne', hρ]; ring

section GeneralDimension
variable {ι : Type*} [Fintype ι]

/-- Exact radial kinetic identity along a hyperspherical curve `s ↦ r s • u s` (`‖u s‖ = 1` near
`t`) with energy `E` and squared grand angular momentum `2 μ E b²`:
`(1 / 2) * μ * (r'(t))² = E * (1 - b² / r(t)² - U(r(t)) / E)`. -/
theorem mul_deriv_radius_sq_eq_energy_mul_radial_factor
    {μ b E : ℝ} {V : EuclideanSpace ℝ ι → ℝ} {U : ℝ → ℝ}
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hu : DifferentiableAt ℝ u t) (hnorm : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1)
    (hμ : μ ≠ 0) (hE : E ≠ 0) (hrt : r t ≠ 0) (hV : V (r t • u t) = U (r t))
    (hH : oneBodyHamiltonian μ V (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = E)
    (hΛ : grandAngularSq (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = 2 * μ * E * b ^ 2) :
    (1 / 2 : ℝ) * μ * (deriv r t) ^ 2 = E * (1 - b ^ 2 / (r t) ^ 2 - U (r t) / E) := by
  have hdecomp := oneBodyHamiltonian_eq_radial_add_grandAngularSq μ V hr hu hnorm
  rw [hH, hΛ, hV, show 2 * μ * E * b ^ 2 / (2 * μ * (r t) ^ 2) = E * b ^ 2 / (r t) ^ 2 by
    field_simp [hμ, hrt]] at hdecomp
  have hrhs : E * (1 - b ^ 2 / (r t) ^ 2 - U (r t) / E) =
      E - E * b ^ 2 / (r t) ^ 2 - U (r t) := by field_simp [hE, hrt]
  linarith
/-- Nonzero radial velocity `deriv r t ≠ 0` automatically forces `1 - b² / r(t)² - U(r(t)) / E ≠ 0`
whenever `μ ≠ 0`, `E ≠ 0`, and `0 < r t`. -/
theorem radial_factor_ne_zero_of_deriv_radius_ne_zero
    {μ b E : ℝ} {U : ℝ → ℝ} {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hu : DifferentiableAt ℝ u t) (hnorm : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1)
    (hμ : μ ≠ 0) (hE : E ≠ 0) (hr_pos : 0 < r t) (hdr : deriv r t ≠ 0)
    (hH : oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = E)
    (hΛ : grandAngularSq (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = 2 * μ * E * b ^ 2) :
    1 - b ^ 2 / (r t) ^ 2 - U (r t) / E ≠ 0 := by
  have hV : (fun x : EuclideanSpace ℝ ι ↦ U ‖x‖) (r t • u t) = U (r t) := by
    simp only [norm_smul, Real.norm_of_nonneg hr_pos.le, hnorm.self_of_nhds, mul_one]
  have hid := mul_deriv_radius_sq_eq_energy_mul_radial_factor hr hu hnorm hμ hE hr_pos.ne' hV hH hΛ
  intro hzero; rw [hzero, mul_zero] at hid
  exact mul_ne_zero (mul_ne_zero (by norm_num) hμ) (pow_ne_zero 2 hdr) hid
/-- Strict radial factor positivity: when `0 < μ`, `0 < E`, `0 < r t`, and `deriv r t ≠ 0`,
`0 < 1 - b² / r(t)² - U(r(t)) / E` holds automatically away from radial turning points. -/
theorem radial_factor_pos_of_deriv_radius_ne_zero
    {μ b E : ℝ} {U : ℝ → ℝ} {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hu : DifferentiableAt ℝ u t) (hnorm : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1)
    (hμ : 0 < μ) (hE : 0 < E) (hr_pos : 0 < r t) (hdr : deriv r t ≠ 0)
    (hH : oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = E)
    (hΛ : grandAngularSq (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = 2 * μ * E * b ^ 2) :
    0 < 1 - b ^ 2 / (r t) ^ 2 - U (r t) / E := by
  have hV : (fun x : EuclideanSpace ℝ ι ↦ U ‖x‖) (r t • u t) = U (r t) := by
    simp only [norm_smul, Real.norm_of_nonneg hr_pos.le, hnorm.self_of_nhds, mul_one]
  have hid := mul_deriv_radius_sq_eq_energy_mul_radial_factor
    hr hu hnorm hμ.ne' hE.ne' hr_pos.ne' hV hH hΛ
  have hlhs : 0 < (1 / 2 : ℝ) * μ * (deriv r t) ^ 2 :=
    mul_pos (mul_pos (by norm_num) hμ) (sq_pos_of_ne_zero hdr)
  rw [hid] at hlhs; exact pos_of_mul_pos_right hlhs hE.le
/-- First-order radial-angular ratio identity for any potential `V` agreeing with `U (r t)` at
`r t • u t`: `‖deriv u t‖² / (deriv r t)² = scatteringAngleRHS b E U (r t)`. -/
theorem norm_deriv_unit_div_deriv_radius_sq_eq_of_potential_eq
    {μ b E : ℝ} {V : EuclideanSpace ℝ ι → ℝ} {U : ℝ → ℝ}
    {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hu : DifferentiableAt ℝ u t) (hnorm : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1)
    (hμ : μ ≠ 0) (hE : E ≠ 0) (hrt : r t ≠ 0) (hdr : deriv r t ≠ 0) (hV : V (r t • u t) = U (r t))
    (hH : oneBodyHamiltonian μ V (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = E)
    (hΛ : grandAngularSq (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = 2 * μ * E * b ^ 2) :
    ‖deriv u t‖ ^ 2 / (deriv r t) ^ 2 = scatteringAngleRHS b E U (r t) := by
  have hrad := mul_deriv_radius_sq_eq_energy_mul_radial_factor hr hu hnorm hμ hE hrt hV hH hΛ
  have hang : μ ^ 2 * (r t) ^ 4 * ‖deriv u t‖ ^ 2 = 2 * μ * E * b ^ 2 := by
    rw [← grandAngularSq_radial_smul μ hr hu hnorm, hΛ]
  set F : ℝ := 1 - b ^ 2 / (r t) ^ 2 - U (r t) / E
  have hF : F ≠ 0 := fun hF0 ↦ by
    have hlhs : (1 / 2 : ℝ) * μ * (deriv r t) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hμ) (pow_ne_zero 2 hdr)
    exact hlhs (by rw [hrad, hF0, mul_zero])
  rw [scatteringAngleRHS_def, show 1 - b ^ 2 / (r t) ^ 2 - U (r t) / E = F from rfl,
    div_eq_div_iff (pow_ne_zero 2 hdr) (mul_ne_zero (pow_ne_zero 4 hrt) hF)]
  have h1 : μ * (r t) ^ 4 * ‖deriv u t‖ ^ 2 = 2 * E * b ^ 2 :=
    mul_left_cancel₀ hμ (by linear_combination hang)
  have h2 : μ * (deriv r t) ^ 2 = 2 * E * F := by linarith
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero hE) ?_
  calc 2 * E * (‖deriv u t‖ ^ 2 * ((r t) ^ 4 * F))
      = (μ * (r t) ^ 4 * ‖deriv u t‖ ^ 2) * (2 * E * F) / μ := by field_simp [hμ]
    _ = (2 * E * b ^ 2) * (μ * (deriv r t) ^ 2) / μ := by rw [h1, h2]
    _ = 2 * E * (b ^ 2 * (deriv r t) ^ 2) := by field_simp [hμ]
/-- First-order `N`-body scattering angle ratio theorem: along differentiable `r` and `u` at `t`
with `‖u s‖ = 1` near `t`, `μ ≠ 0`, `E ≠ 0`, `0 < r t`, and `deriv r t ≠ 0`, if energy equals `E`
and squared grand angular momentum equals `2 μ E b²`, then
`‖deriv u t‖² / (deriv r t)² = scatteringAngleRHS b E U (r t)`. -/
theorem norm_deriv_unit_div_deriv_radius_sq_eq_scatteringAngleRHS
    {μ b E : ℝ} {U : ℝ → ℝ} {r : ℝ → ℝ} {u : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hu : DifferentiableAt ℝ u t) (hnorm : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1)
    (hμ : μ ≠ 0) (hE : E ≠ 0) (hr_pos : 0 < r t) (hdr : deriv r t ≠ 0)
    (hH : oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = E)
    (hΛ : grandAngularSq (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = 2 * μ * E * b ^ 2) :
    ‖deriv u t‖ ^ 2 / (deriv r t) ^ 2 = scatteringAngleRHS b E U (r t) := by
  refine norm_deriv_unit_div_deriv_radius_sq_eq_of_potential_eq
    hr hu hnorm hμ hE hr_pos.ne' hdr ?_ hH hΛ
  simp only [norm_smul, Real.norm_of_nonneg hr_pos.le, hnorm.self_of_nhds, mul_one]
/-- First-order chain-rule identity reparametrizing the angular direction by hyperradius: when
`u =ᶠ[𝓝 t] fun s ↦ uHat (r s)` and `deriv r t ≠ 0`,
`‖deriv uHat (r t)‖² = ‖deriv u t‖² / (deriv r t)²`. -/
theorem norm_deriv_unitOfRadius_sq_eq_div_deriv_radius_sq
    {r : ℝ → ℝ} {u uHat : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (huHat : DifferentiableAt ℝ uHat (r t))
    (hcomp : u =ᶠ[𝓝 t] fun s ↦ uHat (r s)) (hdr : deriv r t ≠ 0) :
    ‖deriv uHat (r t)‖ ^ 2 = ‖deriv u t‖ ^ 2 / (deriv r t) ^ 2 := by
  have hu_deriv : HasDerivAt u (deriv r t • deriv uHat (r t)) t :=
    (huHat.hasDerivAt.scomp t hr.hasDerivAt).congr_of_eventuallyEq hcomp
  rw [hu_deriv.deriv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hdr)]
/-- Full `ρ`-parametrized first-order `N`-body scattering angle equation: when `u` agrees locally
with `s ↦ uHat (r s)` near `t` and `uHat` is differentiable at `r t`, both
`‖deriv uHat (r t)‖² = ‖deriv u t‖² / (deriv r t)²` and
`‖deriv uHat (r t)‖² = scatteringAngleRHS b E U (r t)` hold. -/
theorem norm_deriv_unitOfRadius_sq_eq_scatteringAngleRHS
    {μ b E : ℝ} {U : ℝ → ℝ} {r : ℝ → ℝ} {u uHat : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (huHat : DifferentiableAt ℝ uHat (r t))
    (hcomp : u =ᶠ[𝓝 t] fun s ↦ uHat (r s)) (hnorm : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1)
    (hμ : μ ≠ 0) (hE : E ≠ 0) (hr_pos : 0 < r t) (hdr : deriv r t ≠ 0)
    (hH : oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = E)
    (hΛ : grandAngularSq (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = 2 * μ * E * b ^ 2) :
    ‖deriv uHat (r t)‖ ^ 2 = ‖deriv u t‖ ^ 2 / (deriv r t) ^ 2 ∧
      ‖deriv uHat (r t)‖ ^ 2 = scatteringAngleRHS b E U (r t) := by
  have hu : DifferentiableAt ℝ u t :=
    ((huHat.hasDerivAt.scomp t hr.hasDerivAt).congr_of_eventuallyEq hcomp).differentiableAt
  have hchain := norm_deriv_unitOfRadius_sq_eq_div_deriv_radius_sq hr huHat hcomp hdr
  exact ⟨hchain, hchain.trans
    (norm_deriv_unit_div_deriv_radius_sq_eq_scatteringAngleRHS hr hu hnorm hμ hE hr_pos hdr hH hΛ)⟩

end GeneralDimension

/-- Classical planar two-body scattering specialization: for `θ : ℝ → ℝ` differentiable at `r t`
parametrizing `uHat ρ = !₂[sin (θ ρ), cos (θ ρ)]` in `EuclideanSpace ℝ (Fin 2)`,
`(deriv θ (r t))² = scatteringAngleRHS b E U (r t) = b² / (r(t)⁴ * (1 - b² / r(t)² - U(r(t)) / E))`.
-/
theorem planar_scattering_deriv_angle_sq_eq_scatteringAngleRHS
    {μ b E : ℝ} {U : ℝ → ℝ} {r θ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hθ : DifferentiableAt ℝ θ (r t))
    (hμ : μ ≠ 0) (hE : E ≠ 0) (hr_pos : 0 < r t) (hdr : deriv r t ≠ 0)
    (hH : oneBodyHamiltonian μ (fun x ↦ U ‖x‖)
      (r t • (!₂[Real.sin (θ (r t)), Real.cos (θ (r t))] : EuclideanSpace ℝ (Fin 2)))
      (μ • deriv (fun s ↦ r s • (!₂[Real.sin (θ (r s)), Real.cos (θ (r s))] :
        EuclideanSpace ℝ (Fin 2))) t) = E)
    (hΛ : grandAngularSq
      (r t • (!₂[Real.sin (θ (r t)), Real.cos (θ (r t))] : EuclideanSpace ℝ (Fin 2)))
      (μ • deriv (fun s ↦ r s • (!₂[Real.sin (θ (r s)), Real.cos (θ (r s))] :
        EuclideanSpace ℝ (Fin 2))) t) = 2 * μ * E * b ^ 2) :
    (deriv θ (r t)) ^ 2 = scatteringAngleRHS b E U (r t) ∧
      (deriv θ (r t)) ^ 2 = b ^ 2 / ((r t) ^ 4 * (1 - b ^ 2 / (r t) ^ 2 - U (r t) / E)) := by
  let uHat : ℝ → EuclideanSpace ℝ (Fin 2) := fun ρ ↦ !₂[Real.sin (θ ρ), Real.cos (θ ρ)]
  have huHat := (hasDerivAt_planar_polar_unit hθ.hasDerivAt).differentiableAt
  have hnorm : ∀ᶠ s in 𝓝 t, ‖uHat (r s)‖ = 1 :=
    Filter.Eventually.of_forall fun s ↦ norm_planar_polar_unit (θ (r s))
  have hmain := (norm_deriv_unitOfRadius_sq_eq_scatteringAngleRHS
    hr huHat Filter.EventuallyEq.rfl hnorm hμ hE hr_pos hdr hH hΛ).2
  rw [norm_deriv_planar_polar_sq hθ] at hmain
  exact ⟨hmain, hmain.trans (scatteringAngleRHS_def b E U (r t))⟩

end FirstOrderScatteringEquation

/-! ### 3. Hyperspherical-Tree Scattering Angle Equations -/

section HypersphericalTreeScattering
variable {α : Type*}

/-- Hyperradial derivative of `hypersphericalUnit T (fun v ↦ γ v ρ)` at `ρ₀`: its squared Euclidean
norm equals `treeAngularSpeedSq T (fun v ↦ γ v ρ₀) (fun v ↦ deriv (γ v) ρ₀)`. -/
theorem norm_deriv_hypersphericalUnit_eq_treeAngularSpeedSq (T : BinaryTreeShape α)
    {γ : T.InternalNode → ℝ → ℝ} {ρ₀ : ℝ} (hγ : ∀ v, DifferentiableAt ℝ (γ v) ρ₀) :
    ‖deriv (fun ρ ↦ hypersphericalUnit T (fun v ↦ γ v ρ)) ρ₀‖ ^ 2 =
      treeAngularSpeedSq T (fun v ↦ γ v ρ₀) (fun v ↦ deriv (γ v) ρ₀) := by
  rw [norm_deriv_hypersphericalUnit_sq T hγ, treeAngularSpeedSq_def]
/-- Hyperspherical-tree scattering angle equation for any binary tree `T`: along a scattering
trajectory `s ↦ hypersphericalCoord T (r s) (fun v ↦ γ v (r s))` whose hyperangles `γ v` are
parametrized by `ρ`, `treeAngularSpeedSq T` equals `scatteringAngleRHS b E U (r t)`. -/
theorem treeAngularSpeedSq_eq_scatteringAngleRHS (T : BinaryTreeShape α)
    {μ b E : ℝ} {U : ℝ → ℝ} {r : ℝ → ℝ} {γ : T.InternalNode → ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hγ : ∀ v, DifferentiableAt ℝ (γ v) (r t))
    (hμ : μ ≠ 0) (hE : E ≠ 0) (hr_pos : 0 < r t) (hdr : deriv r t ≠ 0)
    (hH : oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (hypersphericalCoord T (r t) (fun v ↦ γ v (r t)))
      (μ • deriv (fun s ↦ hypersphericalCoord T (r s) (fun v ↦ γ v (r s))) t) = E)
    (hΛ : grandAngularSq (hypersphericalCoord T (r t) (fun v ↦ γ v (r t)))
      (μ • deriv (fun s ↦ hypersphericalCoord T (r s) (fun v ↦ γ v (r s))) t) = 2 * μ * E * b ^ 2) :
    treeAngularSpeedSq T (fun v ↦ γ v (r t)) (fun v ↦ deriv (γ v) (r t)) =
      scatteringAngleRHS b E U (r t) := by
  let uHat : ℝ → EuclideanSpace ℝ T.LeafNode := fun ρ ↦ hypersphericalUnit T (fun v ↦ γ v ρ)
  have huHat := (hasDerivAt_hypersphericalUnit T fun v ↦ (hγ v).hasDerivAt).differentiableAt
  have hnorm : ∀ᶠ s in 𝓝 t, ‖uHat (r s)‖ = 1 :=
    Filter.Eventually.of_forall fun s ↦ norm_hypersphericalUnit T (fun v ↦ γ v (r s))
  simp only [hypersphericalCoord_def] at hH hΛ
  have hmain := (norm_deriv_unitOfRadius_sq_eq_scatteringAngleRHS
    hr huHat Filter.EventuallyEq.rfl hnorm hμ hE hr_pos hdr hH hΛ).2
  rwa [norm_deriv_hypersphericalUnit_eq_treeAngularSpeedSq T hγ] at hmain
/-- Six-dimensional three-body scattering angle equation on `twoForkSixTree` in terms of the root
hyperangle `γ₀` and spherical-fork angles `(θ₁, φ₁)` and `(θ₂, φ₂)`. -/
theorem twoForkSixTree_scattering_eq_scatteringAngleRHS
    {μ b E : ℝ} {U : ℝ → ℝ} {r γ₀ θ₁ φ₁ θ₂ φ₂ : ℝ → ℝ} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hγ₀ : DifferentiableAt ℝ γ₀ (r t))
    (hθ₁ : DifferentiableAt ℝ θ₁ (r t)) (hφ₁ : DifferentiableAt ℝ φ₁ (r t))
    (hθ₂ : DifferentiableAt ℝ θ₂ (r t)) (hφ₂ : DifferentiableAt ℝ φ₂ (r t))
    (hμ : μ ≠ 0) (hE : E ≠ 0) (hr_pos : 0 < r t) (hdr : deriv r t ≠ 0)
    (hH : oneBodyHamiltonian μ (fun x ↦ U ‖x‖)
      (hypersphericalCoord twoForkSixTree (r t)
        (twoForkSixAngles (γ₀ (r t)) (θ₁ (r t)) (φ₁ (r t)) (θ₂ (r t)) (φ₂ (r t))))
      (μ • deriv (fun s ↦ hypersphericalCoord twoForkSixTree (r s)
        (twoForkSixAngles (γ₀ (r s)) (θ₁ (r s)) (φ₁ (r s)) (θ₂ (r s)) (φ₂ (r s)))) t) = E)
    (hΛ : grandAngularSq
      (hypersphericalCoord twoForkSixTree (r t)
        (twoForkSixAngles (γ₀ (r t)) (θ₁ (r t)) (φ₁ (r t)) (θ₂ (r t)) (φ₂ (r t))))
      (μ • deriv (fun s ↦ hypersphericalCoord twoForkSixTree (r s)
        (twoForkSixAngles (γ₀ (r s)) (θ₁ (r s)) (φ₁ (r s)) (θ₂ (r s)) (φ₂ (r s)))) t) =
      2 * μ * E * b ^ 2) :
    (deriv γ₀ (r t)) ^ 2 +
      ((deriv θ₁ (r t)) ^ 2 + (deriv φ₁ (r t)) ^ 2 * (Real.sin (θ₁ (r t))) ^ 2) *
        (Real.sin (γ₀ (r t))) ^ 2 +
      ((deriv θ₂ (r t)) ^ 2 + (deriv φ₂ (r t)) ^ 2 * (Real.sin (θ₂ (r t))) ^ 2) *
        (Real.cos (γ₀ (r t))) ^ 2 = scatteringAngleRHS b E U (r t) := by
  have hγ : ∀ v : twoForkSixTree.InternalNode, DifferentiableAt ℝ
      (fun ρ ↦ twoForkSixAngles (γ₀ ρ) (θ₁ ρ) (φ₁ ρ) (θ₂ ρ) (φ₂ ρ) v) (r t) := by
    rintro (_ | (_ | ⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩) | (_ | ⟨⟨⟩⟩ | _ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩))
    · exact hγ₀
    · exact hθ₂
    · exact hφ₂
    · exact hθ₁
    · exact hφ₁
  have htree := treeAngularSpeedSq_eq_scatteringAngleRHS
    twoForkSixTree hr hγ hμ hE hr_pos hdr hH hΛ
  rwa [← norm_deriv_hypersphericalUnit_eq_treeAngularSpeedSq twoForkSixTree hγ,
    norm_deriv_hypersphericalUnit_twoForkSixTree_sq hγ₀ hθ₁ hφ₁ hθ₂ hφ₂] at htree

end HypersphericalTreeScattering

/-! ### 4. Second-Order N-Body Hyperangular Differential Equation -/

section SecondOrderScatteringEquation
variable {ι : Type*} [Fintype ι]

/-- General unit-sphere second-derivative identity: if `uHat` takes values on the unit sphere and is
differentiable near `ρ₀`, with `deriv uHat` differentiable at `ρ₀`, then
`⟪uHat ρ₀, deriv (deriv uHat) ρ₀⟫ = -‖deriv uHat ρ₀‖²`. -/
theorem inner_unit_deriv_deriv_eq_neg_norm_deriv_sq
    {uHat : ℝ → EuclideanSpace ℝ ι} {ρ₀ : ℝ} (hnorm : ∀ᶠ ρ in 𝓝 ρ₀, ‖uHat ρ‖ = 1)
    (hu₁ : ∀ᶠ ρ in 𝓝 ρ₀, DifferentiableAt ℝ uHat ρ) (hu₂ : DifferentiableAt ℝ (deriv uHat) ρ₀) :
    ⟪uHat ρ₀, deriv (deriv uHat) ρ₀⟫_ℝ = -‖deriv uHat ρ₀‖ ^ 2 := by
  have hzero : (fun ρ ↦ ⟪uHat ρ, deriv uHat ρ⟫_ℝ) =ᶠ[𝓝 ρ₀] fun _ ↦ (0 : ℝ) :=
    (hu₁.and hnorm.eventually_nhds).mono fun ρ ⟨hd, hn⟩ ↦ inner_deriv_eq_zero_of_norm_eq_one hd hn
  have heq := (hu₁.self_of_nhds.hasDerivAt.inner ℝ hu₂.hasDerivAt).unique
    ((hasDerivAt_const ρ₀ (0 : ℝ)).congr_of_eventuallyEq hzero)
  rw [real_inner_self_eq_norm_sq] at heq; linarith
/-- Chain rule for the normal component of the second derivative along `u =ᶠ[𝓝 t] uHat ∘ r`:
because `⟪uHat (r t), deriv uHat (r t)⟫ = 0`, the tangential acceleration `r''(t) • uHat'(r(t))`
drops out and `⟪uHat (r t), deriv (deriv uHat) (r t)⟫ = ⟪u t, deriv (deriv u) t⟫ / (deriv r t)²`.
-/
theorem inner_unit_deriv_deriv_eq_div_deriv_radius_sq
    {r : ℝ → ℝ} {u uHat : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr₁ : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ r s) (hr₂ : DifferentiableAt ℝ (deriv r) t)
    (huHat₁ : ∀ᶠ ρ in 𝓝 (r t), DifferentiableAt ℝ uHat ρ)
    (huHat₂ : DifferentiableAt ℝ (deriv uHat) (r t)) (hnorm : ∀ᶠ ρ in 𝓝 (r t), ‖uHat ρ‖ = 1)
    (hcomp : u =ᶠ[𝓝 t] fun s ↦ uHat (r s)) (hdr : deriv r t ≠ 0) :
    ⟪uHat (r t), deriv (deriv uHat) (r t)⟫_ℝ = ⟪u t, deriv (deriv u) t⟫_ℝ / (deriv r t) ^ 2 := by
  have hrt : DifferentiableAt ℝ r t := hr₁.self_of_nhds
  have hderiv_eq : deriv u =ᶠ[𝓝 t] fun s ↦ deriv r s • deriv uHat (r s) :=
    (hr₁.and ((hrt.continuousAt.eventually huHat₁).and hcomp.eventually_nhds)).mono
      fun s ⟨hrs, huHats, hcs⟩ ↦
        ((huHats.hasDerivAt.scomp s hrs.hasDerivAt).congr_of_eventuallyEq hcs).deriv
  have hd_inner := huHat₂.hasDerivAt.scomp t hrt.hasDerivAt
  have hd_second : HasDerivAt (deriv u)
      (deriv (deriv r) t • deriv uHat (r t) +
        deriv r t • (deriv r t • deriv (deriv uHat) (r t))) t :=
    ((hr₂.hasDerivAt.smul hd_inner).congr_deriv (add_comm _ _)).congr_of_eventuallyEq hderiv_eq
  have horth := inner_deriv_eq_zero_of_norm_eq_one huHat₁.self_of_nhds hnorm
  rw [hcomp.self_of_nhds, hd_second.deriv, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, horth]
  field_simp [hdr]; ring
/-- Second-order `N`-body hyperangular scattering differential equation: along a scattering
trajectory locally reparametrized by `u =ᶠ[𝓝 t] uHat ∘ r`,
`⟪uHat (r t), deriv (deriv uHat) (r t)⟫ = -scatteringAngleRHS b E U (r t)`. -/
theorem inner_unit_deriv_deriv_eq_neg_scatteringAngleRHS
    {μ b E : ℝ} {U : ℝ → ℝ} {r : ℝ → ℝ} {u uHat : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (hr : DifferentiableAt ℝ r t) (hcomp : u =ᶠ[𝓝 t] fun s ↦ uHat (r s))
    (huHat : ∀ᶠ ρ in 𝓝 (r t), ‖uHat ρ‖ = 1 ∧ DifferentiableAt ℝ uHat ρ)
    (huHat₂ : DifferentiableAt ℝ (deriv uHat) (r t))
    (hμ : μ ≠ 0) (hE : E ≠ 0) (hr_pos : 0 < r t) (hdr : deriv r t ≠ 0)
    (hH : oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = E)
    (hΛ : grandAngularSq (r t • u t) (μ • deriv (fun s ↦ r s • u s) t) = 2 * μ * E * b ^ 2) :
    ⟪uHat (r t), deriv (deriv uHat) (r t)⟫_ℝ = -scatteringAngleRHS b E U (r t) := by
  have hnorm_ρ : ∀ᶠ ρ in 𝓝 (r t), ‖uHat ρ‖ = 1 := huHat.mono fun _ h ↦ h.1
  have hdiff_ρ : ∀ᶠ ρ in 𝓝 (r t), DifferentiableAt ℝ uHat ρ := huHat.mono fun _ h ↦ h.2
  have hnorm_s : ∀ᶠ s in 𝓝 t, ‖u s‖ = 1 :=
    (hcomp.and (hr.continuousAt.eventually hnorm_ρ)).mono fun s ⟨hc, hn⟩ ↦ hc.symm ▸ hn
  rw [inner_unit_deriv_deriv_eq_neg_norm_deriv_sq hnorm_ρ hdiff_ρ huHat₂,
    (norm_deriv_unitOfRadius_sq_eq_scatteringAngleRHS
      hr hdiff_ρ.self_of_nhds hcomp hnorm_s hμ hE hr_pos hdr hH hΛ).2]

end SecondOrderScatteringEquation

/-! ### 5. End-to-End N-Body Mass-Weighted Jacobi Scattering and 3-Body Witness -/

section NBodyJacobiScattering

/-- Linear right-inverse lifting a stacked mass-weighted Jacobi vector
`x : EuclideanSpace ℝ (T_phys.InternalNode × Fin 3)` to center-of-mass-zero `3`D particle positions
`T_phys.LeafNode → EuclideanSpace ℝ (Fin 3)` via `(jacobiLinearEquiv T_phys hm).symm`. -/
noncomputable def massWeightedCoordLift {α : Type*} (T_phys : BinaryTreeShape α)
    {m : T_phys.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ) :
    EuclideanSpace ℝ (T_phys.InternalNode × Fin 3) →ₗ[ℝ]
      (T_phys.LeafNode → EuclideanSpace ℝ (Fin 3)) where
  toFun x := (jacobiLinearEquiv T_phys hm).symm
    (0, fun v ↦ (Real.sqrt (jacobiReducedMass T_phys m v / treeReducedMass T_phys m))⁻¹ •
      unstackThreeDim x v)
  map_add' x y := by
    rw [← map_add]; congr 1; refine Prod.ext (by simp) (funext fun v ↦ ?_)
    ext k; simp [unstackThreeDim_def]; ring
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; refine Prod.ext (by simp) (funext fun v ↦ ?_)
    ext k; simp [unstackThreeDim_def]; ring
theorem massWeightedCoordLift_def {α : Type*} (T_phys : BinaryTreeShape α)
    {m : T_phys.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    (x : EuclideanSpace ℝ (T_phys.InternalNode × Fin 3)) :
    massWeightedCoordLift T_phys hm x = (jacobiLinearEquiv T_phys hm).symm
      (0, fun v ↦ (Real.sqrt (jacobiReducedMass T_phys m v / treeReducedMass T_phys m))⁻¹ •
        unstackThreeDim x v) := rfl
@[simp, grind =] theorem clusterBarycenter_massWeightedCoordLift {α : Type*}
    (T_phys : BinaryTreeShape α) {m : T_phys.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    (x : EuclideanSpace ℝ (T_phys.InternalNode × Fin 3)) :
    clusterBarycenter Finset.univ m (massWeightedCoordLift T_phys hm x) = 0 := by
  have h := (jacobiLinearEquiv T_phys hm).apply_symm_apply ((0 : EuclideanSpace ℝ (Fin 3)),
    fun v ↦ (Real.sqrt (jacobiReducedMass T_phys m v / treeReducedMass T_phys m))⁻¹ •
      unstackThreeDim x v)
  rw [jacobiLinearEquiv_apply] at h; exact (Prod.mk.inj h).1
@[simp, grind =] theorem jacobiCoord_massWeightedCoordLift {α : Type*}
    (T_phys : BinaryTreeShape α) {m : T_phys.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    (x : EuclideanSpace ℝ (T_phys.InternalNode × Fin 3)) (v : T_phys.InternalNode) :
    jacobiCoord T_phys m (massWeightedCoordLift T_phys hm x) v =
      (Real.sqrt (jacobiReducedMass T_phys m v / treeReducedMass T_phys m))⁻¹ •
        unstackThreeDim x v := by
  have h := (jacobiLinearEquiv T_phys hm).apply_symm_apply ((0 : EuclideanSpace ℝ (Fin 3)),
    fun u ↦ (Real.sqrt (jacobiReducedMass T_phys m u / treeReducedMass T_phys m))⁻¹ •
      unstackThreeDim x u)
  rw [jacobiLinearEquiv_apply] at h; exact congr_fun (Prod.mk.inj h).2 v
@[simp, grind =] theorem stackedMassWeightedCoord_massWeightedCoordLift {α : Type*}
    (T_phys : BinaryTreeShape α) {m : T_phys.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    (x : EuclideanSpace ℝ (T_phys.InternalNode × Fin 3)) :
    stackedMassWeightedCoord T_phys m (massWeightedCoordLift T_phys hm x) = x := by
  have hmw : massWeightedJacobiCoord T_phys m (treeReducedMass T_phys m)
      (massWeightedCoordLift T_phys hm x) = unstackThreeDim x := by
    ext v k; rw [massWeightedJacobiCoord_def, jacobiCoord_massWeightedCoordLift, smul_inv_smul₀
      (Real.sqrt_pos.mpr (div_pos (jacobiReducedMass_pos T_phys hm v)
        (treeReducedMass_pos T_phys hm))).ne']
  rw [stackedMassWeightedCoord_def, hmw, stackThreeDim_unstackThreeDim]
/-- Conservation of `oneBodyHamiltonian μ (fun x ↦ U ‖x‖)` along any differentiable central
potential trajectory `deriv ρ s = μ⁻¹ • P s`, `deriv P s = -(deriv U ‖ρ s‖ / ‖ρ s‖) • ρ s` on a
convex time set `I ⊆ ℝ` avoiding collisions `ρ s = 0`. -/
theorem oneBodyHamiltonian_eq_of_centralPotential {ι : Type*} [Fintype ι]
    {ρ P : ℝ → EuclideanSpace ℝ ι} {μ : ℝ} {U : ℝ → ℝ} {I : Set ℝ}
    (hμ : μ ≠ 0) (hI : Convex ℝ I)
    (hρ_diff : ∀ s ∈ I, DifferentiableAt ℝ ρ s) (hP_diff : ∀ s ∈ I, DifferentiableAt ℝ P s)
    (hρ_ne : ∀ s ∈ I, ρ s ≠ 0) (hU_diff : ∀ s ∈ I, DifferentiableAt ℝ U ‖ρ s‖)
    (hρ : ∀ s ∈ I, deriv ρ s = μ⁻¹ • P s)
    (hP : ∀ s ∈ I, deriv P s = -(deriv U ‖ρ s‖ / ‖ρ s‖) • ρ s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (ρ t) (P t) =
      oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (ρ t₀) (P t₀) := by
  have hderiv : ∀ s ∈ I, HasDerivWithinAt
      (fun τ ↦ oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (ρ τ) (P τ)) 0 I s := fun s hs ↦ by
    have hρs : HasDerivAt ρ (μ⁻¹ • P s) s := hρ s hs ▸ (hρ_diff s hs).hasDerivAt
    have hPs : HasDerivAt P (-(deriv U ‖ρ s‖ / ‖ρ s‖) • ρ s) s :=
      hP s hs ▸ (hP_diff s hs).hasDerivAt
    have hnr : ‖ρ s‖ ≠ 0 := norm_ne_zero_iff.mpr (hρ_ne s hs)
    have hnorm : HasDerivAt (fun τ ↦ ‖ρ τ‖) (⟪ρ s, μ⁻¹ • P s⟫_ℝ / ‖ρ s‖) s :=
      ((hρs.norm_sq.sqrt (pow_ne_zero 2 hnr)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ (Real.sqrt_sq (norm_nonneg (ρ τ))).symm)).congr_deriv
        (by rw [Real.sqrt_sq (norm_nonneg _)]; field_simp [hnr])
    have hpot : HasDerivAt (fun τ ↦ U ‖ρ τ‖) ((⟪ρ s, μ⁻¹ • P s⟫_ℝ / ‖ρ s‖) * deriv U ‖ρ s‖) s :=
      ((hU_diff s hs).hasDerivAt.scomp s hnorm).congr_deriv (by simp [smul_eq_mul])
    refine (((hPs.norm_sq.div_const (2 * μ)).add hpot).congr_deriv ?_).hasDerivWithinAt
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (P s) (ρ s)]
    field_simp [hμ, hnr]; ring
  have hbound := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ ↦ oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (ρ τ) (P τ))
    (f' := fun _ ↦ (0 : ℝ)) (C := 0) hderiv (fun _ _ ↦ by simp) ht₀ ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hbound))
private lemma jacobi_grandAngularSq_eq {α : Type*} (T_phys : BinaryTreeShape α)
    {m : T_phys.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    {q : ℝ → T_phys.LeafNode → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ℝ} {U : ℝ → ℝ} {E : ℝ} {I : Set ℝ} {t₀ t : ℝ}
    (hI : Convex ℝ I) (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hq : ∀ s ∈ I, ∀ ℓ, DifferentiableAt ℝ (fun τ ↦ q τ ℓ) s)
    (hP_diff : ∀ s ∈ I, DifferentiableAt ℝ (fun τ ↦ treeReducedMass T_phys m •
      deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) τ) s)
    (hforce : ∀ s ∈ I, deriv (fun τ ↦ treeReducedMass T_phys m •
      deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) τ) s =
        c s • stackedMassWeightedCoord T_phys m (q s))
    (hE₀ : oneBodyHamiltonian (treeReducedMass T_phys m) (fun x ↦ U ‖x‖)
      (stackedMassWeightedCoord T_phys m (q t₀))
      (treeReducedMass T_phys m • deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) t₀) = E)
    (hU₀ : U ‖stackedMassWeightedCoord T_phys m (q t₀)‖ = 0) :
    let ρ_MW := fun s ↦ stackedMassWeightedCoord T_phys m (q s)
    let P_MW := fun s ↦ treeReducedMass T_phys m • deriv ρ_MW s
    grandAngularSq (ρ_MW t) (P_MW t) =
      2 * treeReducedMass T_phys m * E * ‖impactParameterVec (ρ_MW t₀) (P_MW t₀)‖ ^ 2 := by
  intro ρ_MW P_MW; have hμ_pos := treeReducedMass_pos T_phys hm
  have hρ_vel : ∀ s ∈ I, HasDerivWithinAt ρ_MW ((treeReducedMass T_phys m)⁻¹ • P_MW s) I s :=
    fun s hs ↦ ((inv_smul_smul₀ hμ_pos.ne' (deriv ρ_MW s)) ▸
      (differentiableAt_stackedMassWeightedCoord T_phys m (hq s hs)).hasDerivAt).hasDerivWithinAt
  have hP_acc : ∀ s ∈ I, HasDerivWithinAt P_MW (c s • ρ_MW s) I s := fun s hs ↦
    (hforce s hs ▸ (hP_diff s hs).hasDerivAt).hasDerivWithinAt
  rw [grandAngularSq_eq_of_centralForce hI hρ_vel hP_acc ht₀ ht,
    grandAngularSq_eq_two_mul_energy_mul_impactParameter_sq
      (V := fun x ↦ U ‖x‖) hμ_pos.ne' hU₀, hE₀]
/-- **End-to-end `N`-body mass-weighted Jacobi dynamical scattering theorem**: for any binary Jacobi
tree `T_phys : BinaryTreeShape α` (`0 < T_phys.numBranches`), positive leaf masses `m`, and `N`-body
trajectory `q : ℝ → T_phys.LeafNode → EuclideanSpace ℝ (Fin 3)` on a convex set `I ⊆ ℝ` (`t₀ ∈ I`,
`t ∈ I`) whose stacked mass-weighted coordinate `ρ_MW s := stackedMassWeightedCoord T_phys m (q s)`
and momentum `P_MW s := treeReducedMass T_phys m • deriv ρ_MW s` satisfy central-force dynamics
`deriv P_MW s = c s • ρ_MW s` on `I` with conserved energy `E > 0` and `U ‖ρ_MW t₀‖ = 0`, `Λ²` is
conserved at `2 * treeReducedMass T_phys m * E * b²`, `effectiveHyperradialPotential` recovers `U`,
and both first- and second-order scattering differential equations hold along `r s • uHat (r s)`. -/
theorem jacobi_centralForce_scattering_equations {α : Type*}
    (T_phys : BinaryTreeShape α) (hbr : 0 < T_phys.numBranches)
    {m : T_phys.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    {q : ℝ → T_phys.LeafNode → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ℝ} {U : ℝ → ℝ} {E : ℝ} {I : Set ℝ} {t₀ t : ℝ}
    {r : ℝ → ℝ} {uHat : ℝ → EuclideanSpace ℝ (T_phys.InternalNode × Fin 3)}
    (hI : Convex ℝ I) (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hq : ∀ s ∈ I, ∀ ℓ, DifferentiableAt ℝ (fun τ ↦ q τ ℓ) s)
    (hP_diff : ∀ s ∈ I, DifferentiableAt ℝ (fun τ ↦ treeReducedMass T_phys m •
      deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) τ) s)
    (hforce : ∀ s ∈ I, deriv (fun τ ↦ treeReducedMass T_phys m •
      deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) τ) s =
        c s • stackedMassWeightedCoord T_phys m (q s))
    (hE_pos : 0 < E)
    (hE₀ : oneBodyHamiltonian (treeReducedMass T_phys m) (fun x ↦ U ‖x‖)
      (stackedMassWeightedCoord T_phys m (q t₀))
      (treeReducedMass T_phys m • deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) t₀) = E)
    (hEt : oneBodyHamiltonian (treeReducedMass T_phys m) (fun x ↦ U ‖x‖)
      (stackedMassWeightedCoord T_phys m (q t))
      (treeReducedMass T_phys m • deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) t) = E)
    (hU₀ : U ‖stackedMassWeightedCoord T_phys m (q t₀)‖ = 0)
    (hparam : (fun s ↦ stackedMassWeightedCoord T_phys m (q s)) =ᶠ[𝓝 t] fun s ↦ r s • uHat (r s))
    (hr : DifferentiableAt ℝ r t) (hr_pos : 0 < r t) (hdr : deriv r t ≠ 0)
    (huHat : ∀ᶠ ρ in 𝓝 (r t), ‖uHat ρ‖ = 1 ∧ DifferentiableAt ℝ uHat ρ)
    (huHat₂ : DifferentiableAt ℝ (deriv uHat) (r t)) :
    let ρ_MW := fun s ↦ stackedMassWeightedCoord T_phys m (q s)
    let P_MW := fun s ↦ treeReducedMass T_phys m • deriv ρ_MW s
    let b := ‖impactParameterVec (ρ_MW t₀) (P_MW t₀)‖
    stackedMassWeightedMomentum T_phys m (fun ℓ ↦ m ℓ • deriv (fun τ ↦ q τ ℓ) t) = P_MW t ∧
      effectiveHyperradialPotential
        (fun x : EuclideanSpace ℝ (T_phys.InternalNode × Fin 3) ↦ U ‖x‖) (r t) = U (r t) ∧
      grandAngularSq (ρ_MW t) (P_MW t) = 2 * treeReducedMass T_phys m * E * b ^ 2 ∧
      0 < 1 - b ^ 2 / (r t) ^ 2 - U (r t) / E ∧
      ‖deriv uHat (r t)‖ ^ 2 = scatteringAngleRHS b E U (r t) ∧
      ⟪uHat (r t), deriv (deriv uHat) (r t)⟫_ℝ = -scatteringAngleRHS b E U (r t) := by
  intro ρ_MW P_MW b
  have : Nonempty (T_phys.InternalNode × Fin 3) :=
    let ⟨v⟩ := Fintype.card_pos_iff.mp (by rwa [T_phys.card_internalNode]); ⟨(v, 0)⟩
  set μ := treeReducedMass T_phys m; have hμ_pos : 0 < μ := treeReducedMass_pos T_phys hm
  have hpmw : stackedMassWeightedMomentum T_phys m (fun ℓ ↦ m ℓ • deriv (fun τ ↦ q τ ℓ) t) =
      P_MW t := stackedMassWeightedMomentum_eq_treeReducedMass_smul_deriv
      (p := fun τ ℓ ↦ m ℓ • deriv (fun σ ↦ q σ ℓ) τ) T_phys hm (hq t ht) fun _ ↦ rfl
  have hΛt : grandAngularSq (ρ_MW t) (P_MW t) = 2 * μ * E * b ^ 2 :=
    jacobi_grandAngularSq_eq T_phys hm hI ht₀ ht hq hP_diff hforce hE₀ hU₀
  have hρt_eq : ρ_MW t = r t • uHat (r t) := hparam.self_of_nhds
  have hEt' : oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (r t • uHat (r t))
      (μ • deriv (fun s ↦ r s • uHat (r s)) t) = E := by
    change oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (ρ_MW t) (μ • deriv ρ_MW t) = E at hEt
    rwa [← hρt_eq, ← hparam.deriv_eq]
  have hΛt' : grandAngularSq (r t • uHat (r t))
      (μ • deriv (fun s ↦ r s • uHat (r s)) t) = 2 * μ * E * b ^ 2 := by
    change grandAngularSq (ρ_MW t) (μ • deriv ρ_MW t) = 2 * μ * E * b ^ 2 at hΛt
    rwa [← hρt_eq, ← hparam.deriv_eq]
  have hdiff_ρ : ∀ᶠ ρ in 𝓝 (r t), DifferentiableAt ℝ uHat ρ := huHat.mono fun _ h ↦ h.2
  have hnorm_s : ∀ᶠ s in 𝓝 t, ‖uHat (r s)‖ = 1 :=
    hr.continuousAt.eventually (huHat.mono fun _ h ↦ h.1)
  have hu_diff := (hdiff_ρ.self_of_nhds.hasDerivAt.scomp t hr.hasDerivAt).differentiableAt
  exact ⟨hpmw, effectiveHyperradialPotential_norm U hr_pos.le, hΛt,
    radial_factor_pos_of_deriv_radius_ne_zero hr hu_diff hnorm_s hμ_pos hE_pos hr_pos hdr hEt' hΛt',
    (norm_deriv_unitOfRadius_sq_eq_scatteringAngleRHS hr hdiff_ρ.self_of_nhds
      Filter.EventuallyEq.rfl hnorm_s hμ_pos.ne' hE_pos.ne' hr_pos hdr hEt' hΛt').2,
    inner_unit_deriv_deriv_eq_neg_scatteringAngleRHS hr Filter.EventuallyEq.rfl
      huHat huHat₂ hμ_pos.ne' hE_pos.ne' hr_pos hdr hEt' hΛt'⟩
/-- **Unified `N`-body Jacobi + hyperspherical-tree scattering theorem**: when the stacked
mass-weighted Jacobi vector `stackedMassWeightedCoord T_phys m (q s)` of an `N`-body trajectory is
parametrized via a hyperspherical tree `T_hyp : BinaryTreeShape β` along any leaf bijection
`e : T_hyp.LeafNode ≃ T_phys.InternalNode × Fin 3`, `treeAngularSpeedSq T_hyp` satisfies the
scattering angle differential equation with `b = ‖impactParameterVec (ρ_MW t₀) (P_MW t₀)‖`. -/
theorem jacobi_hypersphericalTree_scattering_equation {α β : Type*}
    (T_phys : BinaryTreeShape α) (T_hyp : BinaryTreeShape β)
    (e : T_hyp.LeafNode ≃ T_phys.InternalNode × Fin 3)
    {m : T_phys.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    {q : ℝ → T_phys.LeafNode → EuclideanSpace ℝ (Fin 3)}
    {c : ℝ → ℝ} {U : ℝ → ℝ} {E : ℝ} {I : Set ℝ} {t₀ t : ℝ}
    {r : ℝ → ℝ} {γ : T_hyp.InternalNode → ℝ → ℝ}
    (hI : Convex ℝ I) (ht₀ : t₀ ∈ I) (ht : t ∈ I)
    (hq : ∀ s ∈ I, ∀ ℓ, DifferentiableAt ℝ (fun τ ↦ q τ ℓ) s)
    (hP_diff : ∀ s ∈ I, DifferentiableAt ℝ (fun τ ↦ treeReducedMass T_phys m •
      deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) τ) s)
    (hforce : ∀ s ∈ I, deriv (fun τ ↦ treeReducedMass T_phys m •
      deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) τ) s =
        c s • stackedMassWeightedCoord T_phys m (q s))
    (hE_pos : 0 < E)
    (hE₀ : oneBodyHamiltonian (treeReducedMass T_phys m) (fun x ↦ U ‖x‖)
      (stackedMassWeightedCoord T_phys m (q t₀))
      (treeReducedMass T_phys m • deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) t₀) = E)
    (hEt : oneBodyHamiltonian (treeReducedMass T_phys m) (fun x ↦ U ‖x‖)
      (stackedMassWeightedCoord T_phys m (q t))
      (treeReducedMass T_phys m • deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) t) = E)
    (hU₀ : U ‖stackedMassWeightedCoord T_phys m (q t₀)‖ = 0)
    (hparam : (fun s ↦ stackedMassWeightedCoord T_phys m (q s)) =ᶠ[𝓝 t]
      fun s ↦ reindexEuclideanEquiv e (hypersphericalCoord T_hyp (r s) (fun v ↦ γ v (r s))))
    (hr : DifferentiableAt ℝ r t) (hγ : ∀ v, DifferentiableAt ℝ (γ v) (r t))
    (hr_pos : 0 < r t) (hdr : deriv r t ≠ 0) :
    let ρ_MW := fun s ↦ stackedMassWeightedCoord T_phys m (q s)
    let P_MW := fun s ↦ treeReducedMass T_phys m • deriv ρ_MW s
    let b := ‖impactParameterVec (ρ_MW t₀) (P_MW t₀)‖
    treeAngularSpeedSq T_hyp (fun v ↦ γ v (r t)) (fun v ↦ deriv (γ v) (r t)) =
      scatteringAngleRHS b E U (r t) := by
  intro ρ_MW P_MW b; set μ := treeReducedMass T_phys m
  have hμ_pos : 0 < μ := treeReducedMass_pos T_phys hm
  have hΛt : grandAngularSq (ρ_MW t) (P_MW t) = 2 * μ * E * b ^ 2 :=
    jacobi_grandAngularSq_eq T_phys hm hI ht₀ ht hq hP_diff hforce hE₀ hU₀
  set f := fun s ↦ hypersphericalCoord T_hyp (r s) (fun v ↦ γ v (r s))
  have hf_diff : DifferentiableAt ℝ f t :=
    (hasDerivAt_radial_smul hr.hasDerivAt
      (((hasDerivAt_hypersphericalUnit T_hyp fun v ↦
        (hγ v).hasDerivAt).differentiableAt).hasDerivAt.scomp t hr.hasDerivAt)).differentiableAt
  let L := (reindexEuclideanEquiv e).toContinuousLinearEquiv.toContinuousLinearMap
  have hderiv_re : deriv ρ_MW t = reindexEuclideanEquiv e (deriv f t) := by
    rw [hparam.deriv_eq]; exact (L.hasFDerivAt.comp_hasDerivAt t hf_diff.hasDerivAt).deriv
  have hρt_eq : ρ_MW t = reindexEuclideanEquiv e (f t) := hparam.self_of_nhds
  have hEt_mw : oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (ρ_MW t) (μ • deriv ρ_MW t) = E := hEt
  have hH_hyp : oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (f t) (μ • deriv f t) = E := by
    rw [← hEt_mw, hρt_eq, oneBodyHamiltonian_def, oneBodyHamiltonian_def, hderiv_re,
      ← (reindexEuclideanEquiv e).map_smul, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.norm_map]
  have hΛ_hyp : grandAngularSq (f t) (μ • deriv f t) = 2 * μ * E * b ^ 2 := by
    change grandAngularSq (ρ_MW t) (μ • deriv ρ_MW t) = 2 * μ * E * b ^ 2 at hΛt
    rw [← hΛt, hρt_eq, hderiv_re, ← (reindexEuclideanEquiv e).map_smul,
      grandAngularSq_linearIsometryEquiv]
  exact treeAngularSpeedSq_eq_scatteringAngleRHS
    T_hyp hr hγ hμ_pos.ne' hE_pos.ne' hr_pos hdr hH_hyp hΛ_hyp
private lemma hyperbolic_unit_regularity {ι : Type*} [Fintype ι]
    {ρ₀ v₀ : EuclideanSpace ℝ ι} (hρ₀ : ‖ρ₀‖ = 1) (hv₀ : ‖v₀‖ = 1) (horth : ⟪ρ₀, v₀⟫_ℝ = 0)
    {ρ₁ : ℝ} (hρ₁ : 1 < ρ₁) :
    let uHat := fun ρ : ℝ ↦ (1 / ρ) • ρ₀ + (√(ρ ^ 2 - 1) / ρ) • v₀
    (∀ᶠ ρ in 𝓝 ρ₁, ‖uHat ρ‖ = 1 ∧ DifferentiableAt ℝ uHat ρ) ∧
      DifferentiableAt ℝ (deriv uHat) ρ₁ := by
  intro uHat; have hIoi_nhds : Set.Ioi (1 : ℝ) ∈ 𝓝 ρ₁ := Ioi_mem_nhds hρ₁
  have hderiv_on : ∀ ρ > (1 : ℝ), HasDerivAt uHat
      ((-(1 / ρ ^ 2)) • ρ₀ + (1 / (ρ ^ 2 * √(ρ ^ 2 - 1))) • v₀) ρ := by
    intro ρ hρ; have hρ0 : ρ ≠ 0 := by linarith
    have hsub : 0 < ρ ^ 2 - 1 := by nlinarith
    have hd1 : HasDerivAt (fun τ : ℝ ↦ 1 / τ) (-(1 / ρ ^ 2)) ρ :=
      ((hasDerivAt_const ρ (1 : ℝ)).div (hasDerivAt_id ρ) hρ0).congr_deriv
        (by dsimp only [id]; ring)
    have hd_sqrt : HasDerivAt (fun τ : ℝ ↦ √(τ ^ 2 - 1)) (ρ / √(ρ ^ 2 - 1)) ρ :=
      (((hasDerivAt_pow 2 ρ).sub_const 1).sqrt hsub.ne').congr_deriv
        (by norm_num; field_simp [(Real.sqrt_pos.mpr hsub).ne'])
    have hd2 : HasDerivAt (fun τ : ℝ ↦ √(τ ^ 2 - 1) / τ) (1 / (ρ ^ 2 * √(ρ ^ 2 - 1))) ρ :=
      (hd_sqrt.div (hasDerivAt_id ρ) hρ0).congr_deriv (by
        have hsq_ne : √(ρ ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
        dsimp only [id]; field_simp [hρ0, hsq_ne]; rw [Real.sq_sqrt hsub.le]; ring)
    exact (hd1.smul_const ρ₀).add (hd2.smul_const v₀)
  refine ⟨Filter.mem_of_superset hIoi_nhds fun ρ hρ ↦ ?_, ?_⟩
  · have hρ0 : ρ ≠ 0 := by linarith [Set.mem_Ioi.mp hρ]
    have hsub : 0 ≤ ρ ^ 2 - 1 := by nlinarith [Set.mem_Ioi.mp hρ]
    have hnorm_sq : ‖uHat ρ‖ ^ 2 = 1 := by
      dsimp only [uHat]; rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, horth,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
        hρ₀, hv₀]
      simp only [div_pow, Real.sq_sqrt hsub]; field_simp [hρ0]; ring
    exact ⟨(sq_eq_one_iff.mp hnorm_sq).resolve_right (by linarith [norm_nonneg (uHat ρ)]),
      (hderiv_on ρ hρ).differentiableAt⟩
  · have heq : deriv uHat =ᶠ[𝓝 ρ₁]
        fun ρ ↦ (-(1 / ρ ^ 2)) • ρ₀ + (1 / (ρ ^ 2 * √(ρ ^ 2 - 1))) • v₀ :=
      Filter.mem_of_superset hIoi_nhds fun ρ hρ ↦ (hderiv_on ρ hρ).deriv
    have hρ₁_ne : ρ₁ ≠ 0 := by linarith
    have hsub_pos : 0 < ρ₁ ^ 2 - 1 := by nlinarith
    have hd_sq : DifferentiableAt ℝ (fun ρ : ℝ ↦ ρ ^ 2) ρ₁ := (hasDerivAt_pow 2 ρ₁).differentiableAt
    have hd_c1 := ((differentiableAt_const (1 : ℝ)).div hd_sq (pow_ne_zero 2 hρ₁_ne)).neg
    have hd_c2 := (differentiableAt_const (1 : ℝ)).div
      (hd_sq.mul ((hd_sq.sub_const 1).sqrt hsub_pos.ne'))
      (mul_ne_zero (pow_ne_zero 2 hρ₁_ne) (Real.sqrt_pos.mpr hsub_pos).ne')
    exact ((hd_c1.smul_const ρ₀).add (hd_c2.smul_const v₀)).congr_of_eventuallyEq heq
/-- **Concrete three-body (`6`D) Jacobi scattering non-vacuity witness**: an explicit smooth,
non-collinear three-body free hyperbolic scattering trajectory in `ℝ³` on `threeBodyTree` with unit
masses `m = fun _ ↦ 1`, zero potential `U = 0`, hyperradius `r t = √(1 + t²)` on `t > 0`, and unit
direction `uHat ρ = (1 / ρ) • ρ₀ + (√(ρ² - 1) / ρ) • v₀` lifted to genuine `3`D particle positions
`q t : threeBodyTree.LeafNode → EuclideanSpace ℝ (Fin 3)` via `massWeightedCoordLift`
(`jacobiLinearEquiv.symm`), simultaneously satisfying all hypotheses and conclusions of both the
first-order (`= 1 / 2`) and second-order (`= -1 / 2`) scattering differential equations between
`t₀ = 1 / 2` and `t = 1`. -/
theorem exists_threeBody_jacobi_scattering_witness :
    let T_phys := threeBodyTree; let m : T_phys.LeafNode → ℝ := fun _ ↦ 1
    let U : ℝ → ℝ := fun _ ↦ 0; let I : Set ℝ := Set.Ioi 0; let r : ℝ → ℝ := fun s ↦ √(1 + s ^ 2)
    ∃ (q : ℝ → T_phys.LeafNode → EuclideanSpace ℝ (Fin 3))
      (uHat : ℝ → EuclideanSpace ℝ (T_phys.InternalNode × Fin 3)) (E : ℝ),
      let ρ_MW := fun s ↦ stackedMassWeightedCoord T_phys m (q s)
      let P_MW := fun s ↦ treeReducedMass T_phys m • deriv ρ_MW s
      let b := ‖impactParameterVec (ρ_MW (1 / 2)) (P_MW (1 / 2))‖
      0 < T_phys.numBranches ∧ (∀ ℓ, 0 < m ℓ) ∧ Convex ℝ I ∧ (1 / 2 : ℝ) ∈ I ∧ (1 : ℝ) ∈ I ∧
      (∀ s, clusterBarycenter Finset.univ m (q s) = 0) ∧
      WithLp.ofLp (jacobiCoord T_phys m (q 1) (.left .root)) ⨯₃
        WithLp.ofLp (jacobiCoord T_phys m (q 1) .root) ≠ 0 ∧
      (∀ s ∈ I, ∀ ℓ, DifferentiableAt ℝ (fun τ ↦ q τ ℓ) s) ∧
      (∀ s ∈ I, DifferentiableAt ℝ P_MW s) ∧ (∀ s ∈ I, deriv P_MW s = (0 : ℝ) • ρ_MW s) ∧
      0 < E ∧ 0 < b ∧
      oneBodyHamiltonian (treeReducedMass T_phys m) (fun x ↦ U ‖x‖)
        (ρ_MW (1 / 2)) (P_MW (1 / 2)) = E ∧
      oneBodyHamiltonian (treeReducedMass T_phys m) (fun x ↦ U ‖x‖) (ρ_MW 1) (P_MW 1) = E ∧
      (∀ s ∈ I, ρ_MW s = r s • uHat (r s)) ∧
      DifferentiableAt ℝ r 1 ∧ 0 < r 1 ∧ deriv r 1 ≠ 0 ∧
      (∀ᶠ ρ in 𝓝 (r 1), ‖uHat ρ‖ = 1 ∧ DifferentiableAt ℝ uHat ρ) ∧
      DifferentiableAt ℝ (deriv uHat) (r 1) ∧
      grandAngularSq (ρ_MW 1) (P_MW 1) = 2 * treeReducedMass T_phys m * E * b ^ 2 ∧
      ‖deriv uHat (r 1)‖ ^ 2 = scatteringAngleRHS b E U (r 1) ∧
      ⟪uHat (r 1), deriv (deriv uHat) (r 1)⟫_ℝ = -scatteringAngleRHS b E U (r 1) ∧
      scatteringAngleRHS b E U (r 1) = 1 / 2 := by
  intro T_phys m U I r; have hm : ∀ ℓ : T_phys.LeafNode, 0 < m ℓ := fun _ ↦ one_pos
  set μ := treeReducedMass T_phys m; have hμ_pos : 0 < μ := treeReducedMass_pos T_phys hm
  let idx₀ : T_phys.InternalNode × Fin 3 := (.root, 0)
  let idx₁ : T_phys.InternalNode × Fin 3 := (.left .root, 1)
  have hidx_ne : idx₀ ≠ idx₁ := by decide
  let ρ₀ : EuclideanSpace ℝ (T_phys.InternalNode × Fin 3) := EuclideanSpace.single idx₀ 1
  let v₀ : EuclideanSpace ℝ (T_phys.InternalNode × Fin 3) := EuclideanSpace.single idx₁ 1
  have hρ₀_norm : ‖ρ₀‖ = 1 := by simp [ρ₀]
  have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
  have horth : ⟪ρ₀, v₀⟫_ℝ = 0 := by simp [ρ₀, v₀, EuclideanSpace.inner_single_right, hidx_ne]
  let q := fun s : ℝ ↦ massWeightedCoordLift T_phys hm (ρ₀ + s • v₀)
  let uHat := fun ρ : ℝ ↦ (1 / ρ) • ρ₀ + (√(ρ ^ 2 - 1) / ρ) • v₀
  refine ⟨q, uHat, μ / 2, ?_⟩; dsimp only
  have hρ_MW : (fun s ↦ stackedMassWeightedCoord T_phys m (q s)) = fun s ↦ ρ₀ + s • v₀ :=
    funext fun s ↦ stackedMassWeightedCoord_massWeightedCoordLift T_phys hm (ρ₀ + s • v₀)
  have hderiv_ρ : ∀ s : ℝ, deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) s = v₀ :=
    fun s ↦ by
      rw [hρ_MW]; exact (((hasDerivAt_id s).smul_const v₀).const_add ρ₀).deriv.trans (one_smul ℝ v₀)
  have hP_MW : (fun s ↦ μ • deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) s) =
      fun _ ↦ μ • v₀ := funext fun s ↦ by rw [hderiv_ρ s]
  have hq_diff : ∀ s ∈ I, ∀ ℓ, DifferentiableAt ℝ (fun τ ↦ q τ ℓ) s := fun s _ ℓ ↦ by
    have hq_line : (fun τ ↦ q τ ℓ) = fun τ ↦ massWeightedCoordLift T_phys hm ρ₀ ℓ +
        τ • massWeightedCoordLift T_phys hm v₀ ℓ := by ext τ; simp [q, map_add, map_smul]
    rw [hq_line]; exact (((hasDerivAt_id s).smul_const _).const_add _).differentiableAt
  have hP_diff : ∀ s ∈ I, DifferentiableAt ℝ
      (fun τ ↦ μ • deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) τ) s := fun s _ ↦ by
    rw [hP_MW]; exact differentiableAt_const (μ • v₀)
  have hforce : ∀ s ∈ I, deriv (fun τ ↦ μ •
      deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) τ) s =
        (0 : ℝ) • stackedMassWeightedCoord T_phys m (q s) := fun s _ ↦ by
    rw [hP_MW, deriv_const, zero_smul]
  have himpact : impactParameterVec (stackedMassWeightedCoord T_phys m (q (1 / 2)))
      (μ • deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) (1 / 2)) = ρ₀ := by
    rw [congr_fun hρ_MW (1 / 2), hderiv_ρ (1 / 2), impactParameterVec_eq_sub]
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, horth,
      real_inner_self_eq_norm_sq, hv₀_norm, norm_smul, Real.norm_of_nonneg hμ_pos.le,
      mul_zero, zero_add, one_pow, mul_one]
    have hcoeff : μ * (1 / 2) / μ ^ 2 = (1 / 2 : ℝ) * μ⁻¹ := by field_simp [hμ_pos.ne']
    rw [hcoeff, mul_smul, inv_smul_smul₀ hμ_pos.ne', add_sub_cancel_right]
  have hb_eq : ‖impactParameterVec (stackedMassWeightedCoord T_phys m (q (1 / 2)))
      (μ • deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) (1 / 2))‖ = 1 := by
    rw [himpact, hρ₀_norm]
  have hH_all : ∀ s : ℝ, oneBodyHamiltonian μ (fun x ↦ U ‖x‖) (stackedMassWeightedCoord T_phys m
      (q s)) (μ • deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) s) = μ / 2 := fun s ↦ by
    rw [oneBodyHamiltonian_def, hderiv_ρ s, norm_smul, Real.norm_of_nonneg hμ_pos.le, hv₀_norm]
    dsimp only [U]; field_simp [hμ_pos.ne']; ring
  have hparam_I : ∀ s ∈ I, stackedMassWeightedCoord T_phys m (q s) = r s • uHat (r s) := by
    intro s hs; have hs_pos : 0 < s := hs
    have hrs_pos : 0 < r s := Real.sqrt_pos.mpr (by positivity)
    have hrs_sq : (r s) ^ 2 - 1 = s ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
    rw [congr_fun hρ_MW s]; dsimp only [uHat]; rw [hrs_sq, Real.sqrt_sq hs_pos.le, smul_add,
      smul_smul, smul_smul, mul_one_div_cancel hrs_pos.ne', mul_div_cancel₀ _ hrs_pos.ne', one_smul]
  have hr_hasDeriv : HasDerivAt r (1 / √2) 1 :=
    (((hasDerivAt_pow 2 (1 : ℝ)).const_add 1).sqrt (by norm_num)).congr_deriv (by norm_num; ring)
  have hr1_pos : 0 < r 1 := by positivity
  have hdr1_ne : deriv r 1 ≠ 0 := by rw [hr_hasDeriv.deriv]; positivity
  have hr1_gt_one : 1 < r 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rcases hyperbolic_unit_regularity hρ₀_norm hv₀_norm horth hr1_gt_one with ⟨huHat_nhds, huHat₂⟩
  have hnoncol : WithLp.ofLp (jacobiCoord T_phys m (q 1) (.left .root)) ⨯₃
      WithLp.ofLp (jacobiCoord T_phys m (q 1) .root) ≠ 0 := by
    have hc (v) : (Real.sqrt (jacobiReducedMass T_phys m v / μ))⁻¹ ≠ 0 := inv_ne_zero
      (Real.sqrt_pos.mpr (div_pos (jacobiReducedMass_pos T_phys hm v) hμ_pos)).ne'
    set c₁ := (Real.sqrt (jacobiReducedMass T_phys m (.left .root) / μ))⁻¹
    set c₂ := (Real.sqrt (jacobiReducedMass T_phys m .root / μ))⁻¹
    have hv1 : jacobiCoord T_phys m (q 1) (.left .root) = c₁ • EuclideanSpace.single 1 1 := by
      dsimp only [q]; rw [jacobiCoord_massWeightedCoordLift]; congr 1; ext k; fin_cases k <;>
        simp [unstackThreeDim_def, ρ₀, v₀, idx₀, idx₁, PiLp.single_apply]
    have hv2 : jacobiCoord T_phys m (q 1) .root = c₂ • EuclideanSpace.single 0 1 := by
      dsimp only [q]; rw [jacobiCoord_massWeightedCoordLift]; congr 1; ext k; fin_cases k <;>
        simp [unstackThreeDim_def, ρ₀, v₀, idx₀, idx₁, PiLp.single_apply]
    rw [hv1, hv2]; intro hzero; have hz := congr_fun hzero 2
    simp only [crossProduct, LinearMap.mk₂_apply, Matrix.cons_val, Pi.zero_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply] at hz
    norm_num at hz; exact hz.elim (hc _) (hc _)
  have h12_mem : (1 / 2 : ℝ) ∈ I := Set.mem_Ioi.mpr (by norm_num)
  have h1_mem : (1 : ℝ) ∈ I := Set.mem_Ioi.mpr one_pos
  rcases jacobi_centralForce_scattering_equations T_phys (by decide) hm (convex_Ioi (0 : ℝ))
      h12_mem h1_mem hq_diff hP_diff hforce (half_pos hμ_pos) (hH_all (1 / 2)) (hH_all 1) rfl
      (Filter.mem_of_superset (Ioi_mem_nhds one_pos) fun s hs ↦ hparam_I s hs)
      hr_hasDeriv.differentiableAt hr1_pos hdr1_ne huHat_nhds huHat₂ with ⟨_, _, hΛ, _, hd1, hd2⟩
  have hrhs_val : scatteringAngleRHS ‖impactParameterVec (stackedMassWeightedCoord T_phys m
      (q (1 / 2))) (μ • deriv (fun σ ↦ stackedMassWeightedCoord T_phys m (q σ)) (1 / 2))‖
      (μ / 2) U (r 1) = 1 / 2 := by
    rw [hb_eq, scatteringAngleRHS_def]
    have hr1_sq : (r 1) ^ 2 = 2 := by dsimp only [r]; norm_num
    have hr1_4 : (r 1) ^ 4 = 4 := by linear_combination ((r 1) ^ 2 + 2) * hr1_sq
    dsimp only [U]; rw [hr1_sq, hr1_4]; norm_num
  exact ⟨by decide, hm, convex_Ioi 0, h12_mem, h1_mem,
    fun s ↦ clusterBarycenter_massWeightedCoordLift T_phys hm _, hnoncol, hq_diff, hP_diff, hforce,
    half_pos hμ_pos, by rw [hb_eq]; exact one_pos, hH_all (1 / 2), hH_all 1, hparam_I,
    hr_hasDeriv.differentiableAt, hr1_pos, hdr1_ne, huHat_nhds, huHat₂, hΛ, hd1, hd2, hrhs_val⟩

end NBodyJacobiScattering

end Papers.arxiv_2405_05233
end
