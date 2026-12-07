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

public import Papers.arxiv_2406_19525.EnergyAnalysis

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability

/-!
# PDE-Level Weak Energy Bounds and Mixed-Boundary Remark 3.4 Analysis

Continuation of `EnergyAnalysis.lean` for Section 3.1.1–3.1.2 (Eqs. (3.11)–(3.24)) and
Remark 3.4 of Jan Nordström and Arnaud G. Malan, *An Energy Stable Nonlinear Incompressible
Multi-Phase Flow Formulation* (`arXiv:2406.19525v2`, `VOF.v21_clean.tex`).

## Main declarations

- **PDE-level weak energy rate (Eq. (3.11))**: `pde_weak_energy_rate_eq_ener4`.
- **Mixed inflow–outflow and solid-wall external-data energy bounds (Remark 3.4)**:
  `weak_mixedBoundary_energy_bound`, `pde_weak_inflowOutflow_energy_bound`,
  `pde_weak_mixedBoundary_energy_bound`.
- **Joint non-vacuity witnesses**: `solidWall_pde_weak_mixedBoundary_witness`,
  `weak_inflowOutflow_energy_bound_witness`.

## Source correspondence

- `VOF.v21_clean.tex`, Section 3.1.1–3.1.2 (lines 322–435):
  - Eq. (3.11): `pde_weak_energy_rate_eq_ener4`.
  - Eqs. (3.15)–(3.24) & Remark 3.4 (line 433): `weak_mixedBoundary_energy_bound`,
    `pde_weak_inflowOutflow_energy_bound`, `pde_weak_mixedBoundary_energy_bound`.
-/

public section

namespace Papers.arxiv_2406_19525

open Filter MeasureTheory PaperLib.Analysis.PDE PaperLib.Geometry.MeasureTheory Set TauCeti
  TopologicalSpace
open scoped ENNReal Matrix RealInnerProductSpace Topology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

section WeakMixedBounds

private lemma integrableOn_inner_outerNormal_rb {s : Set E₂} (hs_bdd : Bornology.IsBounded s)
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

private lemma integrableOn_boundaryTermBT_of_contDiffOn {s U : Set E₂}
    (hs_bdd : Bornology.IsBounded s) (hsub : closure s ⊆ U)
    {ρ μ p : E₂ → ℝ} {u : E₂ → E₂} {Φ : E₂ → Fin 4 → ℝ}
    (hΦ : ∀ y, Φ y = transformedState (ρ y) (u y) (p y))
    (hconv_cd : ContDiffOn ℝ 1 (convectiveFluxField u Φ) U)
    (hflux_cd : ContDiffOn ℝ 1 (stressVelocityFluxField μ p u) U) :
    IntegrableOn (fun y ↦
      let n := outerNormal volume ⊤ s y
      let τStar := viscousStress μ u y
      boundaryTermBT (normalVel n (u y)) (rotatedStatePhi1 n (Φ y))
        (tangentialVel n (u y)) (p y)
        (rotatedTractionVec τStar n 0) (rotatedTractionVec τStar n 1))
      (reducedBoundary volume ⊤ s) μHE[1] := by
  have hconv_bdy := integrableOn_inner_outerNormal_rb hs_bdd (hconv_cd.continuousOn.mono hsub)
  have hflux_bdy := integrableOn_inner_outerNormal_rb hs_bdd (hflux_cd.continuousOn.mono hsub)
  have hsub_int : IntegrableOn (fun y ↦
      ⟪convectiveFluxField u Φ y, outerNormal volume ⊤ s y⟫ -
        2 * ⟪stressVelocityFluxField μ p u y, outerNormal volume ⊤ s y⟫)
      (reducedBoundary volume ⊤ s) μHE[1] := hconv_bdy.sub (hflux_bdy.const_mul 2)
  refine hsub_int.congr_fun ?_ measurableSet_reducedBoundary_measurability
  intro y hy
  have hn1 : ‖outerNormal volume ⊤ s y‖ = 1 := norm_outerNormal hy
  have hbt := cartesian_boundary_integrand_eq_boundaryTermBT hn1 (u y)
    (Real.sqrt (ρ y)) (p y) (viscousStress μ u y)
  dsimp only at hbt ⊢
  rw [inner_convectiveFluxField_eq_normalVel, inner_stressVelocityFluxField_eq, hΦ y,
    transformedState_def, totalStress_def]
  exact hbt

private lemma integrableOn_two_dotProduct_of_contDiff {s : Set E₂}
    (hs_bdd : Bornology.IsBounded s) {Φ sigmaBC : E₂ → Fin 4 → ℝ}
    (hΦ_cd : ContDiff ℝ ⊤ Φ) (hsigma_cd : ContDiff ℝ ⊤ sigmaBC) :
    IntegrableOn (fun y ↦ 2 * (Φ y ⬝ᵥ sigmaBC y)) (reducedBoundary volume ⊤ s) μHE[1] := by
  have : IsLocallyFiniteMeasure (μHE[1].restrict (reducedBoundary volume ⊤ s)) := by
    simpa only [finrank_euclideanSpace_fin] using isLocallyFiniteMeasure_restrict_reducedBoundary s
  have hcomp : ∀ a : Fin 4, Continuous (fun y ↦ Φ y a * sigmaBC y a) := fun a ↦
    ((continuous_apply a).comp hΦ_cd.continuous).mul
      ((continuous_apply a).comp hsigma_cd.continuous)
  have hcont : Continuous (fun y ↦ 2 * (Φ y ⬝ᵥ sigmaBC y)) := by
    simp only [dotProduct, Fin.sum_univ_four]
    exact continuous_const.mul ((((hcomp 0).add (hcomp 1)).add (hcomp 2)).add (hcomp 3))
  have hsub : reducedBoundary volume ⊤ s ⊆ closure s :=
    fun _ hy ↦ (reducedBoundary_subset_frontier hy).1
  have h1 : IntegrableOn (fun y ↦ 2 * (Φ y ⬝ᵥ sigmaBC y)) (reducedBoundary volume ⊤ s)
      (μHE[1].restrict (reducedBoundary volume ⊤ s)) :=
    (hcont.continuousOn.integrableOn_compact hs_bdd.isCompact_closure).mono_set hsub
  rwa [IntegrableOn, Measure.restrict_restrict_of_subset Subset.rfl] at h1

/-- **PDE-Level Weak Energy Rate Equation (Eq. (3.11))**: derives Eq. (3.11) directly
from the weakly penalized skew-symmetric VOF system `IsWeakSkewSymmetricVOFAt` with volumetric
lifting term `∫_s Φ · liftVol = L (Σ 𝔹ℂ) Φ`, without abstracting `E_rate` or `D_rate`. -/
theorem pde_weak_energy_rate_eq_ener4 {s U : Set E₂}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    {L : (E₂ → Fin 4 → ℝ) → (E₂ → Fin 4 → ℝ) → ℝ}
    {ρ μ p : E₂ → ℝ → ℝ} {u : E₂ → ℝ → E₂} {liftVol sigmaBC : E₂ → Fin 4 → ℝ} {t : ℝ}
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
      transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ liftVol x =
        L sigmaBC (fun x ↦ transformedState (ρ x t) (u x t) (p x t))) :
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
          (rotatedTractionVec τStar n 0) (rotatedTractionVec τStar n 1) ∂μHE[1]) +
      2 * L sigmaBC (fun x ↦ Φ x t) = 0 := by
  dsimp only
  have haux := weak_skewSymmetric_energy_rate_eq hs hs_bdd hU hsub hρ_pos hρ_diff hu_diff hΦ_diff
    hτ_diff hsol hconv_cd hflux_cd hint1 hint2 hdiss_int hlift_int hlift_eq
  rw [hdt.deriv]
  exact haux

/-- **Mixed-Boundary External-Data Energy Bound (Section 3.1.1–3.1.2, Remark 3.4)**:
partitions the reduced boundary `∂*s` into disjoint measurable inflow–outflow (`Γ_io`, with
`u_n ≠ 0` and weak SAT data `G`) and solid-wall (`Γ_wall`, with `σ₁ = -1/2`, `σ₂ = -1` solid-wall
penalties cancelling `𝔹𝕋`) components, yielding `E_rate + D_rate ≤ ∫_{Γ_io} G^T G dℋ¹`. -/
theorem weak_mixedBoundary_energy_bound {s : Set E₂} {Γ_io Γ_wall : Set E₂}
    (hio_meas : MeasurableSet Γ_io) (hwall_meas : MeasurableSet Γ_wall)
    (hdisj : Disjoint Γ_io Γ_wall) (hpart : Γ_io ∪ Γ_wall = reducedBoundary volume ⊤ s)
    {L : (E₂ → Fin 4 → ℝ) → (E₂ → Fin 4 → ℝ) → ℝ} (hL : IsLiftingOperator s L)
    {ρ p : E₂ → ℝ} {u : E₂ → E₂} {τStar : E₂ → Matrix (Fin 2) (Fin 2) ℝ}
    {Φ sigmaBC : E₂ → Fin 4 → ℝ} {G : E₂ → Fin 3 → ℝ} {E_rate D_rate : ℝ}
    (hΦ_cd : ContDiff ℝ ⊤ Φ) (hsigma_cd : ContDiff ℝ ⊤ sigmaBC)
    (hΦ : ∀ y, Φ y = transformedState (ρ y) (u y) (p y))
    (hρ_pos : ∀ y ∈ reducedBoundary volume ⊤ s, 0 < ρ y)
    (hio_un : ∀ y ∈ Γ_io, normalVel (outerNormal volume ⊤ s y) (u y) ≠ 0)
    (hio_pen : ∀ y ∈ Γ_io,
      let n := outerNormal volume ⊤ s y
      let un := normalVel n (u y)
      let φ₀ := Real.sqrt (ρ y)
      let Φ₁ := rotatedStatePhi1 n (Φ y)
      let Φ₂ := boundaryStatePhi2 (p y) (τStar y) n
      let Wminus := incomingW un φ₀ Φ₁ Φ₂
      Φ y ⬝ᵥ sigmaBC y = Wminus ⬝ᵥ (sqrtAbsIncomingLambda un *ᵥ inflowOutflowBC un Wminus (G y)))
    (hwall_pen : ∀ y ∈ Γ_wall,
      let n := outerNormal volume ⊤ s y
      let un := normalVel n (u y)
      let φ₀ := Real.sqrt (ρ y)
      let Φ₁ := rotatedStatePhi1 n (Φ y)
      let Φ₂ := boundaryStatePhi2 (p y) (τStar y) n
      Φ y ⬝ᵥ sigmaBC y =
        Φ y ⬝ᵥ (((projMatrixR1 n)ᵀ * ((-1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ
          (boundaryMatrixA un *ᵥ Φ₁)) +
        Φ₂ ⬝ᵥ (((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          ((boundaryMatrixB φ₀)ᵀ *ᵥ Φ₁)))
    (hbt_int : IntegrableOn (fun y ↦
      let n := outerNormal volume ⊤ s y
      boundaryTermBT (normalVel n (u y)) (rotatedStatePhi1 n (Φ y))
        (tangentialVel n (u y)) (p y)
        (rotatedTractionVec (τStar y) n 0) (rotatedTractionVec (τStar y) n 1))
      (reducedBoundary volume ⊤ s) μHE[1])
    (hpen_int : IntegrableOn (fun y ↦ 2 * (Φ y ⬝ᵥ sigmaBC y))
      (reducedBoundary volume ⊤ s) μHE[1])
    (hG_int : IntegrableOn (fun y ↦ -(G y ⬝ᵥ G y)) Γ_io μHE[1])
    (hener4 : E_rate + D_rate +
      (∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        boundaryTermBT (normalVel n (u y)) (rotatedStatePhi1 n (Φ y))
          (tangentialVel n (u y)) (p y)
          (rotatedTractionVec (τStar y) n 0) (rotatedTractionVec (τStar y) n 1) ∂μHE[1]) +
      2 * L sigmaBC Φ = 0) :
    E_rate + D_rate ≤ ∫ y in Γ_io, G y ⬝ᵥ G y ∂μHE[1] := by
  let f : E₂ → ℝ := fun y ↦
    let n := outerNormal volume ⊤ s y
    boundaryTermBT (normalVel n (u y)) (rotatedStatePhi1 n (Φ y))
      (tangentialVel n (u y)) (p y)
      (rotatedTractionVec (τStar y) n 0) (rotatedTractionVec (τStar y) n 1) +
    2 * (Φ y ⬝ᵥ sigmaBC y)
  have hf_int : IntegrableOn f (reducedBoundary volume ⊤ s) μHE[1] := hbt_int.add hpen_int
  have hio_sub : Γ_io ⊆ reducedBoundary volume ⊤ s := hpart ▸ subset_union_left
  have hwall_sub : Γ_wall ⊆ reducedBoundary volume ⊤ s := hpart ▸ subset_union_right
  have hf_io_int : IntegrableOn f Γ_io μHE[1] := hf_int.mono_set hio_sub
  have hf_wall_int : IntegrableOn f Γ_wall μHE[1] := hf_int.mono_set hwall_sub
  have hunion : (∫ y in reducedBoundary volume ⊤ s, f y ∂μHE[1]) =
      (∫ y in Γ_io, f y ∂μHE[1]) + (∫ y in Γ_wall, f y ∂μHE[1]) := by
    rw [← hpart]
    exact setIntegral_union hdisj hwall_meas hf_io_int hf_wall_int
  have hwall_zero : (∫ y in Γ_wall, f y ∂μHE[1]) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
    have hy_rb : y ∈ reducedBoundary volume ⊤ s := hwall_sub hy
    have hφ₀_ne : Real.sqrt (ρ y) ≠ 0 := (Real.sqrt_pos.mpr (hρ_pos y hy_rb)).ne'
    have hbt := boundaryTermBT_eq_blockQuadratic hφ₀_ne
      (normalVel (outerNormal volume ⊤ s y) (u y))
      (tangentialVel (outerNormal volume ⊤ s y) (u y)) (p y)
      (rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 0)
      (rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 1)
    have hΦ₁ : rotatedStatePhi1 (outerNormal volume ⊤ s y) (Φ y) =
        ![Real.sqrt (ρ y), Real.sqrt (ρ y) * normalVel (outerNormal volume ⊤ s y) (u y),
          Real.sqrt (ρ y) * tangentialVel (outerNormal volume ⊤ s y) (u y)] := by
      rw [hΦ y, transformedState_def, rotatedStatePhi1_transformed]
    have hcancel := solidWall_total_cancel (outerNormal volume ⊤ s y)
      (normalVel (outerNormal volume ⊤ s y) (u y)) (Real.sqrt (ρ y)) (Φ y)
      (boundaryStatePhi2 (p y) (τStar y) (outerNormal volume ⊤ s y))
    have hwp := hwall_pen y hy
    dsimp only [f] at hbt hcancel hwp ⊢
    rw [hwp, mul_add, hΦ₁, hbt, ← hΦ₁, ← boundaryStatePhi2_def]
    linarith
  have hio_lower : (∫ y in Γ_io, -(G y ⬝ᵥ G y) ∂μHE[1]) ≤ ∫ y in Γ_io, f y ∂μHE[1] := by
    refine setIntegral_mono_on hG_int hf_io_int hio_meas fun y hy ↦ ?_
    have hy_rb : y ∈ reducedBoundary volume ⊤ s := hio_sub hy
    have hφ₀_ne : Real.sqrt (ρ y) ≠ 0 := (Real.sqrt_pos.mpr (hρ_pos y hy_rb)).ne'
    have hsat := neg_dotProduct_le_boundaryTermBT_add_sat_penalty hφ₀_ne (hio_un y hy)
      (tangentialVel (outerNormal volume ⊤ s y) (u y)) (p y)
      (rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 0)
      (rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 1) (G y)
    have hΦ₁ : rotatedStatePhi1 (outerNormal volume ⊤ s y) (Φ y) =
        ![Real.sqrt (ρ y), Real.sqrt (ρ y) * normalVel (outerNormal volume ⊤ s y) (u y),
          Real.sqrt (ρ y) * tangentialVel (outerNormal volume ⊤ s y) (u y)] := by
      rw [hΦ y, transformedState_def, rotatedStatePhi1_transformed]
    have hp := hio_pen y hy
    dsimp only [f] at hsat hp ⊢
    simp only [boundaryStatePhi2_def] at hp ⊢
    rw [hp, hΦ₁]
    exact hsat
  have hsum_eq : (∫ y in reducedBoundary volume ⊤ s, f y ∂μHE[1]) =
      (∫ y in reducedBoundary volume ⊤ s,
        let n := outerNormal volume ⊤ s y
        boundaryTermBT (normalVel n (u y)) (rotatedStatePhi1 n (Φ y))
          (tangentialVel n (u y)) (p y)
          (rotatedTractionVec (τStar y) n 0) (rotatedTractionVec (τStar y) n 1) ∂μHE[1]) +
      2 * (∫ y in reducedBoundary volume ⊤ s, Φ y ⬝ᵥ sigmaBC y ∂μHE[1]) := by
    rw [← integral_const_mul, ← integral_add hbt_int hpen_int]
  rw [hL.eq hΦ_cd hsigma_cd] at hener4
  rw [hwall_zero, add_zero] at hunion
  rw [integral_neg] at hio_lower
  dsimp only at hener4 hsum_eq
  linarith

/-- **Full PDE-Level Weak Inflow–Outflow Energy Bound**: combines `pde_weak_energy_rate_eq_ener4`,
`continuous_viscous_dissipation_nonneg`, and `weak_inflowOutflow_energy_bound` so both the
total energy-plus-dissipation rate and the continuous energy rate `(d/dt) ‖Φ‖_{Ĩ}²` are bounded
by `∫_{∂*s} G^T G dℋ¹` directly from the weakly penalized VOF PDE. -/
theorem pde_weak_inflowOutflow_energy_bound {s U : Set E₂}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    {L : (E₂ → Fin 4 → ℝ) → (E₂ → Fin 4 → ℝ) → ℝ} (hL : IsLiftingOperator s L)
    {ρ μ p : E₂ → ℝ → ℝ} {u : E₂ → ℝ → E₂} {liftVol sigmaBC : E₂ → Fin 4 → ℝ}
    {G : E₂ → Fin 3 → ℝ} {t : ℝ}
    (hdt : HasDerivAt (fun τ ↦ continuousEnergySq s
      (fun x ↦ transformedState (ρ x τ) (u x τ) (p x τ)))
      (2 * ∫ x in s, transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦
        deriv (fun τ ↦ transformedState (ρ x τ) (u x τ) (p x τ) a) t)) t)
    (hρ_pos : ∀ x ∈ U, 0 < ρ x t)
    (hμ_nonneg : ∀ x ∈ s, 0 ≤ μ x t)
    (hρ_diff : ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hu_diff : ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hΦ_diff : ∀ x ∈ s, DifferentiableAt ℝ
      (fun y ↦ transformedState (ρ y t) (u y t) (p y t)) x)
    (hτ_diff : ∀ x ∈ s, ∀ i j : Fin 2, DifferentiableAt ℝ
      (fun y ↦ totalStress (fun z ↦ μ z t) (fun z ↦ p z t) (fun z ↦ u z t) y i j) x)
    (hsol : ∀ x ∈ s, IsWeakSkewSymmetricVOFAt μ
      (fun y τ ↦ transformedState (ρ y τ) (u y τ) (p y τ)) liftVol x t)
    (hΦ_cd : ContDiff ℝ ⊤ (fun x ↦ transformedState (ρ x t) (u x t) (p x t)))
    (hsigma_cd : ContDiff ℝ ⊤ sigmaBC)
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
      transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ liftVol x =
        L sigmaBC (fun x ↦ transformedState (ρ x t) (u x t) (p x t)))
    (hun_ne : ∀ y ∈ reducedBoundary volume ⊤ s,
      normalVel (outerNormal volume ⊤ s y) (u y t) ≠ 0)
    (hpen_match : ∀ y ∈ reducedBoundary volume ⊤ s,
      let n := outerNormal volume ⊤ s y
      let un := normalVel n (u y t)
      let φ₀ := Real.sqrt (ρ y t)
      let Φ₁ := rotatedStatePhi1 n (transformedState (ρ y t) (u y t) (p y t))
      let Φ₂ := boundaryStatePhi2 (p y t)
        (viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) y) n
      let Wminus := incomingW un φ₀ Φ₁ Φ₂
      transformedState (ρ y t) (u y t) (p y t) ⬝ᵥ sigmaBC y =
        Wminus ⬝ᵥ (sqrtAbsIncomingLambda un *ᵥ inflowOutflowBC un Wminus (G y)))
    (hG_int : IntegrableOn (fun y ↦ -(G y ⬝ᵥ G y))
      (reducedBoundary volume ⊤ s) μHE[1]) :
    let Φ := fun y τ ↦ transformedState (ρ y τ) (u y τ) (p y τ)
    deriv (fun τ ↦ continuousEnergySq s (fun x ↦ Φ x τ)) t +
      2 * (∫ x in s, ∑ i : Fin 2, ∑ j : Fin 2,
        partialDeriv j (fun y ↦ u y t i) x *
          viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) x i j) ≤
      ∫ y in reducedBoundary volume ⊤ s, G y ⬝ᵥ G y ∂μHE[1] ∧
    deriv (fun τ ↦ continuousEnergySq s (fun x ↦ Φ x τ)) t ≤
      ∫ y in reducedBoundary volume ⊤ s, G y ⬝ᵥ G y ∂μHE[1] := by
  intro Φ
  have hsm : NullMeasurableSet s volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hs.nullMeasurableSet_restrict
  have hener4 := pde_weak_energy_rate_eq_ener4 hs hs_bdd hU hsub hdt hρ_pos hρ_diff hu_diff
    hΦ_diff hτ_diff hsol hconv_cd hflux_cd hint1 hint2 hdiss_int hlift_int hlift_eq
  have hρ_rb : ∀ y ∈ reducedBoundary volume ⊤ s, 0 < ρ y t :=
    fun y hy ↦ hρ_pos y (hsub (reducedBoundary_subset_frontier hy).1)
  have hbt_int := integrableOn_boundaryTermBT_of_contDiffOn hs_bdd hsub
    (ρ := fun y ↦ ρ y t) (μ := fun y ↦ μ y t) (p := fun y ↦ p y t) (u := fun y ↦ u y t)
    (fun _ ↦ rfl) hconv_cd hflux_cd
  have hpen_int := integrableOn_two_dotProduct_of_contDiff hs_bdd hΦ_cd hsigma_cd
  have hbd := weak_inflowOutflow_energy_bound hL
    (ρ := fun y ↦ ρ y t) (p := fun y ↦ p y t) (u := fun y ↦ u y t)
    (τStar := fun y ↦ viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) y)
    hΦ_cd hsigma_cd (fun _ ↦ rfl) hρ_rb hun_ne hpen_match hbt_int hpen_int hG_int hener4
  have hdiss_nn := continuous_viscous_dissipation_nonneg hsm (fun y ↦ u y t) hμ_nonneg
  exact ⟨hbd, by linarith⟩

/-- **Full PDE-Level Mixed-Boundary Energy Bound (Remark 3.4)**:
derives the integrated mixed inflow–outflow and solid-wall external-data energy bound directly from
the weakly penalized VOF PDE `IsWeakSkewSymmetricVOFAt`, proving that the energy-plus-dissipation
rate and `(d/dt) ‖Φ‖_{Ĩ}²` are bounded solely by `∫_{Γ_io} G^T G dℋ¹` and explicitly expanding
`‖Φ‖_{Ĩ}² = ∫_s (ρ + ρ (u_0^2 + u_1^2))` (bounding density, velocity, and volume fraction). -/
theorem pde_weak_mixedBoundary_energy_bound {s U Γ_io Γ_wall : Set E₂}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    (hU : IsOpen U) (hsub : closure s ⊆ U)
    (hio_meas : MeasurableSet Γ_io) (hwall_meas : MeasurableSet Γ_wall)
    (hdisj : Disjoint Γ_io Γ_wall) (hpart : Γ_io ∪ Γ_wall = reducedBoundary volume ⊤ s)
    {L : (E₂ → Fin 4 → ℝ) → (E₂ → Fin 4 → ℝ) → ℝ} (hL : IsLiftingOperator s L)
    {ρ μ p : E₂ → ℝ → ℝ} {u : E₂ → ℝ → E₂} {liftVol sigmaBC : E₂ → Fin 4 → ℝ}
    {G : E₂ → Fin 3 → ℝ} {t : ℝ}
    (hdt : HasDerivAt (fun τ ↦ continuousEnergySq s
      (fun x ↦ transformedState (ρ x τ) (u x τ) (p x τ)))
      (2 * ∫ x in s, transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦
        deriv (fun τ ↦ transformedState (ρ x τ) (u x τ) (p x τ) a) t)) t)
    (hρ_pos : ∀ x ∈ U, 0 < ρ x t)
    (hμ_nonneg : ∀ x ∈ s, 0 ≤ μ x t)
    (hρ_diff : ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ ρ y t) x)
    (hu_diff : ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hΦ_diff : ∀ x ∈ s, DifferentiableAt ℝ
      (fun y ↦ transformedState (ρ y t) (u y t) (p y t)) x)
    (hτ_diff : ∀ x ∈ s, ∀ i j : Fin 2, DifferentiableAt ℝ
      (fun y ↦ totalStress (fun z ↦ μ z t) (fun z ↦ p z t) (fun z ↦ u z t) y i j) x)
    (hsol : ∀ x ∈ s, IsWeakSkewSymmetricVOFAt μ
      (fun y τ ↦ transformedState (ρ y τ) (u y τ) (p y τ)) liftVol x t)
    (hΦ_cd : ContDiff ℝ ⊤ (fun x ↦ transformedState (ρ x t) (u x t) (p x t)))
    (hsigma_cd : ContDiff ℝ ⊤ sigmaBC)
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
      transformedState (ρ x t) (u x t) (p x t) ⬝ᵥ liftVol x =
        L sigmaBC (fun x ↦ transformedState (ρ x t) (u x t) (p x t)))
    (hio_un : ∀ y ∈ Γ_io, normalVel (outerNormal volume ⊤ s y) (u y t) ≠ 0)
    (hio_pen : ∀ y ∈ Γ_io,
      let n := outerNormal volume ⊤ s y
      let un := normalVel n (u y t)
      let φ₀ := Real.sqrt (ρ y t)
      let Φ₁ := rotatedStatePhi1 n (transformedState (ρ y t) (u y t) (p y t))
      let Φ₂ := boundaryStatePhi2 (p y t)
        (viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) y) n
      let Wminus := incomingW un φ₀ Φ₁ Φ₂
      transformedState (ρ y t) (u y t) (p y t) ⬝ᵥ sigmaBC y =
        Wminus ⬝ᵥ (sqrtAbsIncomingLambda un *ᵥ inflowOutflowBC un Wminus (G y)))
    (hwall_pen : ∀ y ∈ Γ_wall,
      let n := outerNormal volume ⊤ s y
      let un := normalVel n (u y t)
      let φ₀ := Real.sqrt (ρ y t)
      let Φ₁ := rotatedStatePhi1 n (transformedState (ρ y t) (u y t) (p y t))
      let Φ₂ := boundaryStatePhi2 (p y t)
        (viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) y) n
      transformedState (ρ y t) (u y t) (p y t) ⬝ᵥ sigmaBC y =
        transformedState (ρ y t) (u y t) (p y t) ⬝ᵥ
          (((projMatrixR1 n)ᵀ * ((-1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ
            (boundaryMatrixA un *ᵥ Φ₁)) +
        Φ₂ ⬝ᵥ (((-1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          ((boundaryMatrixB φ₀)ᵀ *ᵥ Φ₁)))
    (hG_int : IntegrableOn (fun y ↦ -(G y ⬝ᵥ G y)) Γ_io μHE[1]) :
    let Φ := fun y τ ↦ transformedState (ρ y τ) (u y τ) (p y τ)
    deriv (fun τ ↦ continuousEnergySq s (fun x ↦ Φ x τ)) t +
      2 * (∫ x in s, ∑ i : Fin 2, ∑ j : Fin 2,
        partialDeriv j (fun y ↦ u y t i) x *
          viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) x i j) ≤
      ∫ y in Γ_io, G y ⬝ᵥ G y ∂μHE[1] ∧
    deriv (fun τ ↦ continuousEnergySq s (fun x ↦ Φ x τ)) t ≤
      ∫ y in Γ_io, G y ⬝ᵥ G y ∂μHE[1] ∧
    continuousEnergySq s (fun x ↦ Φ x t) =
      ∫ x in s, (ρ x t + ρ x t * (u x t 0 ^ 2 + u x t 1 ^ 2)) := by
  intro Φ
  have hsm : NullMeasurableSet s volume := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      hs.nullMeasurableSet_restrict
  have hener4 := pde_weak_energy_rate_eq_ener4 hs hs_bdd hU hsub hdt hρ_pos hρ_diff hu_diff
    hΦ_diff hτ_diff hsol hconv_cd hflux_cd hint1 hint2 hdiss_int hlift_int hlift_eq
  have hρ_rb : ∀ y ∈ reducedBoundary volume ⊤ s, 0 < ρ y t :=
    fun y hy ↦ hρ_pos y (hsub (reducedBoundary_subset_frontier hy).1)
  have hbt_int := integrableOn_boundaryTermBT_of_contDiffOn hs_bdd hsub
    (ρ := fun y ↦ ρ y t) (μ := fun y ↦ μ y t) (p := fun y ↦ p y t) (u := fun y ↦ u y t)
    (fun _ ↦ rfl) hconv_cd hflux_cd
  have hpen_int := integrableOn_two_dotProduct_of_contDiff hs_bdd hΦ_cd hsigma_cd
  have hbd := weak_mixedBoundary_energy_bound hio_meas hwall_meas hdisj hpart hL
    (ρ := fun y ↦ ρ y t) (p := fun y ↦ p y t) (u := fun y ↦ u y t)
    (τStar := fun y ↦ viscousStress (fun z ↦ μ z t) (fun z ↦ u z t) y)
    hΦ_cd hsigma_cd (fun _ ↦ rfl) hρ_rb hio_un hio_pen hwall_pen hbt_int hpen_int hG_int hener4
  have hdiss_nn := continuous_viscous_dissipation_nonneg hsm (fun y ↦ u y t) hμ_nonneg
  have hexp := continuousEnergySq_eq_integral_density_velocity hsm
    (u := fun x ↦ u x t) (p := fun x ↦ p x t)
    (fun x hx ↦ (hρ_pos x (hsub (subset_closure hx))).le)
  exact ⟨hbd, by linarith, hexp⟩

end WeakMixedBounds

section NonVacuityWitnesses

/-- Unconditional joint non-vacuity witness for `pde_weak_mixedBoundary_energy_bound`:
on `s = Metric.ball 0 1` (`HasLocallyFinitePerimeterOn`), the quiescent solid-wall VOF state
(`ρ ≡ 2, μ ≡ 2, u ≡ 0, p ≡ 0`) with `Γ_io = ∅`, `Γ_wall = ∂*s`, `liftVol = 0`, `sigmaBC = 0`,
and `G = 0` satisfies `IsLiftingOperator`, `IsWeakSkewSymmetricVOFAt`, and all conclusions of
`pde_weak_mixedBoundary_energy_bound`. -/
theorem solidWall_pde_weak_mixedBoundary_witness :
    let s : Set E₂ := Metric.ball 0 1
    let ρ : E₂ → ℝ → ℝ := fun _ _ ↦ 2
    let μ : E₂ → ℝ → ℝ := fun _ _ ↦ 2
    let u : E₂ → ℝ → E₂ := fun _ _ ↦ 0
    let p : E₂ → ℝ → ℝ := fun _ _ ↦ 0
    let Φ : E₂ → ℝ → Fin 4 → ℝ := fun x τ ↦ transformedState (ρ x τ) (u x τ) (p x τ)
    IsLiftingOperator s (boundaryTraceLifting s) ∧
    (∀ x ∈ s, IsWeakSkewSymmetricVOFAt μ Φ 0 x 0) ∧
    deriv (fun τ ↦ continuousEnergySq s (fun x ↦ Φ x τ)) 0 +
      2 * (∫ x in s, ∑ i : Fin 2, ∑ j : Fin 2,
        partialDeriv j (fun y ↦ u y 0 i) x *
          viscousStress (fun z ↦ μ z 0) (fun z ↦ u z 0) x i j) ≤
      ∫ _ in (∅ : Set E₂), (0 : Fin 3 → ℝ) ⬝ᵥ (0 : Fin 3 → ℝ) ∂μHE[1] ∧
    deriv (fun τ ↦ continuousEnergySq s (fun x ↦ Φ x τ)) 0 ≤
      ∫ _ in (∅ : Set E₂), (0 : Fin 3 → ℝ) ⬝ᵥ (0 : Fin 3 → ℝ) ∂μHE[1] ∧
    continuousEnergySq s (fun x ↦ Φ x 0) =
      ∫ x in s, (ρ x 0 + ρ x 0 * (u x 0 0 ^ 2 + u x 0 1 ^ 2)) := by
  intro s ρ μ u p Φ
  have hs := hasLocallyFinitePerimeterOn_ball_fin_two
  have hs_bdd : Bornology.IsBounded s := Metric.isBounded_ball
  have hvel_zero : (fun z : E₂ ↦ velocityOfState (Φ z 0)) = fun _ ↦ 0 := by
    ext z i
    simp [Φ, ρ, u, p, velocityOfState_transformedState (by norm_num : (0 : ℝ) < 2)]
  have hpres_zero : (fun z : E₂ ↦ pressureOfState (Φ z 0)) = fun _ ↦ 0 := by
    ext z
    simp [Φ, ρ, u, p, pressureOfState_transformedState]
  have hderiv0 : ∀ x : E₂, (fun a ↦ deriv (fun τ ↦ Φ x τ a) 0) = 0 := fun x ↦ by
    ext a
    dsimp only [Φ, ρ, u, p]
    exact deriv_const (0 : ℝ) _
  have hsol : ∀ x ∈ s, IsWeakSkewSymmetricVOFAt μ Φ 0 x 0 := by
    intro x _
    have h2 : ∀ j : Fin 2, (fun a ↦ partialDeriv j
        (fun y ↦ (tildeAMatrix (velocityOfState (Φ y 0)) j *ᵥ Φ y 0) a) x) = 0 := fun j ↦ by
      ext a; dsimp only [Φ, ρ, u, p]; exact partialDeriv_const j _ x
    have h3 : ∀ j : Fin 2, (fun a ↦ partialDeriv j (fun y ↦ Φ y 0 a) x) = 0 := fun j ↦ by
      ext a; dsimp only [Φ, ρ, u, p]; exact partialDeriv_const j _ x
    have h4 : (∑ j : Fin 2, fun a ↦ partialDeriv j
        (fun y ↦ fluxVecS (fun z ↦ μ z 0) (fun z ↦ pressureOfState (Φ z 0))
          (fun z ↦ velocityOfState (Φ z 0)) j y a) x) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      ext a
      rw [hvel_zero, hpres_zero]
      have hzero : (fun y : E₂ ↦ fluxVecS (fun z ↦ μ z 0) (fun _ ↦ (0 : ℝ))
          (fun _ ↦ (0 : E₂)) j y a) = fun _ ↦ 0 := by
        ext y
        fin_cases a <;>
          simp [fluxVecS_zero, fluxVecS_one, fluxVecS_two, fluxVecS_three, partialDeriv_const]
      rw [hzero]
      exact partialDeriv_const j _ x
    rw [isWeakSkewSymmetricVOFAt_iff]
    simp only [hderiv0 x, h2, h3, h4, Matrix.mulVec_zero,
      Finset.sum_const_zero, smul_zero, Pi.zero_apply, add_zero]
  have hdt : HasDerivAt (fun τ ↦ continuousEnergySq s (fun x ↦ Φ x τ))
      (2 * ∫ x in s, Φ x 0 ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) 0)) 0 := by
    have hconst : (fun τ ↦ continuousEnergySq s (fun x ↦ Φ x τ)) =
        fun _ ↦ continuousEnergySq s (fun x ↦ Φ x 0) := rfl
    have hzero : (2 * ∫ x in s, Φ x 0 ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦
        deriv (fun τ ↦ Φ x τ a) 0)) = 0 := by
      simp [hderiv0]
    rw [hconst, hzero]
    exact hasDerivAt_const 0 _
  have hbd := pde_weak_mixedBoundary_energy_bound hs hs_bdd isOpen_univ (subset_univ _)
    MeasurableSet.empty measurableSet_reducedBoundary_measurability
    (empty_disjoint _) (empty_union _) (isLiftingOperator_boundaryTraceLifting s)
    (G := fun _ ↦ 0) (sigmaBC := 0) (liftVol := 0) hdt
    (fun _ _ ↦ by norm_num) (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ differentiableAt_const _) (fun _ _ ↦ differentiableAt_const _)
    (fun _ _ ↦ by dsimp only [ρ, u, p]; exact differentiableAt_const _)
    (fun _ _ i j ↦ by
      have hτz : (fun y ↦ totalStress (fun z ↦ μ z 0) (fun z ↦ p z 0)
          (fun z ↦ u z 0) y i j) = fun _ ↦ 0 := by
        ext y; simp [p, u, partialDeriv_const]
      rw [hτz]; exact differentiableAt_const _)
    hsol (by dsimp only [ρ, u, p]; exact contDiff_const) contDiff_const
    (by
      have hcz : convectiveFluxField (fun y ↦ u y 0)
          (fun y ↦ transformedState (ρ y 0) (u y 0) (p y 0)) = fun _ ↦ 0 := by
        ext y j; simp [convectiveFluxField_apply, u, tildeAMatrix_mulVec]
      rw [hcz]; exact contDiffOn_const)
    (by
      have hfz : stressVelocityFluxField (fun z ↦ μ z 0) (fun z ↦ p z 0)
          (fun z ↦ u z 0) = fun _ ↦ 0 := by
        ext y j; fin_cases j <;> simp [stressVelocityFluxField_apply, u]
      rw [hfz]; exact contDiffOn_const)
    (by
      have h0 : (fun x ↦ Φ x 0 ⬝ᵥ (tildeIMatrix *ᵥ fun a ↦ deriv (fun τ ↦ Φ x τ a) 0)) =
          fun _ ↦ 0 := by
        ext x; simp [hderiv0]
      rw [h0]; exact integrableOn_zero)
    (by
      have h0 : (fun x ↦ Φ x 0 ⬝ᵥ ∑ j : Fin 2,
          ((fun a ↦ partialDeriv j (fun y ↦
              (tildeAMatrix (velocityOfState (Φ y 0)) j *ᵥ Φ y 0) a) x) +
            tildeAMatrix (velocityOfState (Φ x 0)) j *ᵥ
              (fun a ↦ partialDeriv j (fun y ↦ Φ y 0 a) x))) = fun _ ↦ 0 := by
        ext x
        have hd1 : ∀ j : Fin 2, (fun a ↦ partialDeriv j (fun y ↦
            (tildeAMatrix (velocityOfState (Φ y 0)) j *ᵥ Φ y 0) a) x) = 0 := fun j ↦ by
          ext a; dsimp only [Φ, ρ, u, p]; exact partialDeriv_const j _ x
        have hd2 : ∀ j : Fin 2, (fun a ↦ partialDeriv j (fun y ↦ Φ y 0 a) x) = 0 := fun j ↦ by
          ext a; dsimp only [Φ, ρ, u, p]; exact partialDeriv_const j _ x
        simp_rw [hd1, hd2]
        simp
      rw [h0]; exact integrableOn_zero)
    (by
      have h0 : (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
          partialDeriv j (fun y ↦ u y 0 i) x *
            viscousStress (fun z ↦ μ z 0) (fun z ↦ u z 0) x i j) = fun _ ↦ 0 := by
        ext x; simp [u, partialDeriv_const]
      rw [h0]; exact integrableOn_zero)
    (by simp) (by simp)
    (fun _ hy ↦ absurd hy (notMem_empty _))
    (fun _ hy ↦ absurd hy (notMem_empty _))
    (fun y _ ↦ by
      have hρ_pos : 0 < (2 : ℝ) := by norm_num
      have hun0 : normalVel (outerNormal volume ⊤ (Metric.ball 0 1) y) 0 = 0 := by
        simp [normalVel_def]
      have hΦ₁ : rotatedStatePhi1 (outerNormal volume ⊤ (Metric.ball 0 1) y)
          (transformedState 2 0 0) = ![Real.sqrt 2, 0, 0] := by
        rw [transformedState_def, rotatedStatePhi1_transformed]
        simp [normalVel_def, tangentialVel_def]
      have hB := boundaryMatrixB_transpose_mulVec_eq (Real.sqrt_pos.mpr hρ_pos).ne' 0 0
      simp only [mul_zero] at hB
      have hB0 : (boundaryMatrixB (Real.sqrt 2))ᵀ *ᵥ ![Real.sqrt 2, 0, 0] = 0 := by
        rw [hB]; ext i; fin_cases i <;> simp
      dsimp only [s, Φ, ρ, u, p]
      rw [Pi.zero_apply, dotProduct_zero, hun0, hΦ₁, hB0]
      simp)
    (by simp)
  exact ⟨isLiftingOperator_boundaryTraceLifting s, hsol, hbd.1, hbd.2.1, hbd.2.2⟩

private lemma forall_fin_three {P : Fin 3 → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ match i with | 0 => h0 | 1 => h1 | 2 => h2⟩

private lemma integrableOn_neg_stagnationG {s : Set E₂} (hs_bdd : Bornology.IsBounded s)
    {c : ℝ} (hc : 0 < c)
    (hun_lb : ∀ y ∈ reducedBoundary volume ⊤ s,
      c ≤ |normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)|) :
    let ρ₀ : ℝ := mixtureDensity 2 1 1
    let μ₀ : ℝ := mixtureViscosity 2 1 1
    let Φ : E₂ → Fin 4 → ℝ := fun x ↦
      transformedState ρ₀ (stagnationVel 0 1 x) (stagnationPressure 0 ρ₀ 0 1 x)
    let τStar : E₂ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun y ↦ viscousStress (fun _ ↦ μ₀) (stagnationVel 0 1) y
    let G : E₂ → Fin 3 → ℝ := fun y ↦
      let n := outerNormal volume ⊤ s y
      let un := normalVel n (stagnationVel 0 1 y)
      let Wminus := incomingW un (Real.sqrt ρ₀) (rotatedStatePhi1 n (Φ y))
        (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y) n)
      sqrtAbsIncomingLambda un *ᵥ Wminus
    IntegrableOn (fun y ↦ -(G y ⬝ᵥ G y)) (reducedBoundary volume ⊤ s) μHE[1] := by
  intro ρ₀ μ₀ Φ τStar G
  have : IsLocallyFiniteMeasure (μHE[1].restrict (reducedBoundary volume ⊤ s)) := by
    simpa only [finrank_euclideanSpace_fin] using
      isLocallyFiniteMeasure_restrict_reducedBoundary s
  have hρ_eq : ρ₀ = 2 := mixtureDensity_one 2 1
  have hμ_eq : μ₀ = 2 := mixtureViscosity_one 2 1
  have hx0 : ContDiff ℝ ⊤ (fun x : E₂ ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ ⊤ (fun x : E₂ ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hu_cd : ContDiff ℝ ⊤ (stagnationVel 0 1) := by
    have hlin : (stagnationVel 0 1 : E₂ → E₂) =
        fun x ↦ (0 + 1 * x 0) • EuclideanSpace.single 0 1 +
          (-1 * x 1) • EuclideanSpace.single 1 1 := by
      ext x i; fin_cases i <;> simp [stagnationVel_def, EuclideanSpace.single]
    rw [hlin]
    exact (((contDiff_const.add (contDiff_const.mul hx0)).smul contDiff_const).add
      ((contDiff_const.mul hx1).smul contDiff_const))
  have hp_cd : ContDiff ℝ ⊤ (stagnationPressure 0 ρ₀ 0 1) := by
    have hpeq : stagnationPressure 0 ρ₀ 0 1 =
        fun x ↦ 0 - (ρ₀ / 2) * ((0 + 1 * x 0) ^ 2 + (1 * x 1) ^ 2) :=
      funext (stagnationPressure_def 0 ρ₀ 0 1)
    rw [hpeq]
    exact contDiff_const.sub (contDiff_const.mul
      (((contDiff_const.add (contDiff_const.mul hx0)).pow 2).add
        ((contDiff_const.mul hx1).pow 2)))
  have hΦ_cd : ContDiff ℝ ⊤ Φ := by
    have hΦeq : Φ = fun x ↦ ![Real.sqrt ρ₀, Real.sqrt ρ₀ * stagnationVel 0 1 x 0,
        Real.sqrt ρ₀ * stagnationVel 0 1 x 1, stagnationPressure 0 ρ₀ 0 1 x] :=
      funext fun x ↦ transformedState_def _ _ _
    rw [hΦeq, contDiff_pi]
    intro a; fin_cases a
    · exact contDiff_const
    · simp only [stagnationVel_zero]
      exact contDiff_const.mul (contDiff_const.add (contDiff_const.mul hx0))
    · simp only [stagnationVel_one]
      exact contDiff_const.mul (contDiff_const.mul hx1)
    · exact hp_cd
  let G_borel : E₂ → Fin 3 → ℝ := fun y ↦
    let n := outerNormalBorel volume ⊤ s y
    let un := normalVel n (stagnationVel 0 1 y)
    let Wminus := incomingW un (Real.sqrt ρ₀) (rotatedStatePhi1 n (Φ y))
      (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y) n)
    sqrtAbsIncomingLambda un *ᵥ Wminus
  have hG_borel_meas : Measurable (fun y ↦ -(G_borel y ⬝ᵥ G_borel y)) := by
    have hn : Measurable (outerNormalBorel volume ⊤ s) := measurable_outerNormalBorel
    have hn0 : Measurable (fun y ↦ outerNormalBorel volume ⊤ s y 0) :=
      (PiLp.continuous_apply 2 _ 0).measurable.comp hn
    have hn1 : Measurable (fun y ↦ outerNormalBorel volume ⊤ s y 1) :=
      (PiLp.continuous_apply 2 _ 1).measurable.comp hn
    have hu0 : Measurable (fun y ↦ stagnationVel 0 1 y 0) :=
      (PiLp.continuous_apply 2 _ 0).measurable.comp hu_cd.continuous.measurable
    have hu1 : Measurable (fun y ↦ stagnationVel 0 1 y 1) :=
      (PiLp.continuous_apply 2 _ 1).measurable.comp hu_cd.continuous.measurable
    have hun_m : Measurable (fun y ↦ normalVel (outerNormalBorel volume ⊤ s y)
        (stagnationVel 0 1 y)) := by
      simp only [normalVel_def]
      exact (hn0.mul hu0).add (hn1.mul hu1)
    have hp_m : Measurable (stagnationPressure 0 ρ₀ 0 1) := hp_cd.continuous.measurable
    have hτ_m : ∀ i j : Fin 2, Measurable (fun y ↦ τStar y i j) := fun i j ↦ by
      have hτeq : (fun y ↦ τStar y i j) =
          fun _ ↦ Matrix.diagonal ![2 * μ₀ * 1, -2 * μ₀ * 1] i j := by
        ext y; simp [τStar, viscousStress_stagnationVel]
      rw [hτeq]; exact measurable_const
    have hrot_τ_m : ∀ k : Fin 2, Measurable (fun y ↦
        rotatedTractionVec (τStar y) (outerNormalBorel volume ⊤ s y) k) := by
      rw [Fin.forall_fin_two]
      constructor
      · simp_rw [rotatedTractionVec_zero]
        exact (hn0.mul (((hτ_m 0 0).mul hn0).add ((hτ_m 0 1).mul hn1))).add
          (hn1.mul (((hτ_m 1 0).mul hn0).add ((hτ_m 1 1).mul hn1)))
      · simp_rw [rotatedTractionVec_one]
        exact ((hn1.neg).mul (((hτ_m 0 0).mul hn0).add ((hτ_m 0 1).mul hn1))).add
          (hn0.mul (((hτ_m 1 0).mul hn0).add ((hτ_m 1 1).mul hn1)))
    have hΦ₁_m : ∀ i : Fin 3, Measurable (fun y ↦
        rotatedStatePhi1 (outerNormalBorel volume ⊤ s y) (Φ y) i) := by
      rw [forall_fin_three]
      refine ⟨?_, ?_, ?_⟩
      · simp_rw [rotatedStatePhi1_zero_apply]
        exact (contDiff_pi.mp hΦ_cd 0).continuous.measurable
      · simp_rw [rotatedStatePhi1_one_apply]
        exact (hn0.mul (contDiff_pi.mp hΦ_cd 1).continuous.measurable).add
          (hn1.mul (contDiff_pi.mp hΦ_cd 2).continuous.measurable)
      · simp_rw [rotatedStatePhi1_two_apply]
        exact (hn1.neg.mul (contDiff_pi.mp hΦ_cd 1).continuous.measurable).add
          (hn0.mul (contDiff_pi.mp hΦ_cd 2).continuous.measurable)
    have hW1_m : ∀ i : Fin 3, Measurable (fun y ↦ charVecW1
        (normalVel (outerNormalBorel volume ⊤ s y) (stagnationVel 0 1 y)) (Real.sqrt ρ₀)
        (rotatedStatePhi1 (outerNormalBorel volume ⊤ s y) (Φ y))
        (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y)
          (outerNormalBorel volume ⊤ s y)) i) := by
      rw [forall_fin_three]
      refine ⟨?_, ?_, ?_⟩
      · simp_rw [charVecW1_zero]; exact hun_m.mul (hΦ₁_m 0)
      · simp_rw [charVecW1_one, boundaryStatePhi2_zero, boundaryStatePhi2_one]
        exact (hun_m.mul (hΦ₁_m 1)).add
          ((measurable_const (a := 1 / Real.sqrt ρ₀)).mul (hp_m.sub (hrot_τ_m 0)))
      · simp_rw [charVecW1_two, boundaryStatePhi2_two]
        exact (hun_m.mul (hΦ₁_m 2)).sub
          ((measurable_const (a := 1 / Real.sqrt ρ₀)).mul (hrot_τ_m 1))
    have hW2_m : ∀ i : Fin 3, Measurable (fun y ↦ charVecW2 (Real.sqrt ρ₀)
        (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y)
          (outerNormalBorel volume ⊤ s y)) i) := by
      rw [forall_fin_three]
      refine ⟨?_, ?_, ?_⟩
      · simp_rw [charVecW2_zero]; exact measurable_const
      · simp_rw [charVecW2_one, boundaryStatePhi2_zero, boundaryStatePhi2_one]
        exact (measurable_const (a := 1 / Real.sqrt ρ₀)).mul (hp_m.sub (hrot_τ_m 0))
      · simp_rw [charVecW2_two, boundaryStatePhi2_two]
        exact (measurable_const (a := -(1 / Real.sqrt ρ₀))).mul (hrot_τ_m 1)
    have hWm_m : ∀ i : Fin 3, Measurable (fun y ↦ incomingW
        (normalVel (outerNormalBorel volume ⊤ s y) (stagnationVel 0 1 y)) (Real.sqrt ρ₀)
        (rotatedStatePhi1 (outerNormalBorel volume ⊤ s y) (Φ y))
        (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y)
          (outerNormalBorel volume ⊤ s y)) i) := fun i ↦ by
      simp_rw [incomingW_def, apply_ite (fun v : Fin 3 → ℝ ↦ v i)]
      exact Measurable.ite (measurableSet_lt hun_m measurable_const) (hW1_m i) (hW2_m i)
    have hGb_m : ∀ i : Fin 3, Measurable (fun y ↦ G_borel y i) := fun i ↦ by
      simp_rw [G_borel, sqrtAbsIncomingLambda_mulVec, Pi.smul_apply, smul_eq_mul]
      exact (Real.continuous_sqrt.measurable.comp
        ((measurable_const (a := (1 : ℝ))).div
          (continuous_abs.measurable.comp hun_m))).mul (hWm_m i)
    exact Measurable.neg (Finset.measurable_sum _ fun i _ ↦ (hGb_m i).mul (hGb_m i))
  have hae_eq :
      (fun y ↦ -(G_borel y ⬝ᵥ G_borel y)) =ᵐ[μHE[1].restrict (reducedBoundary volume ⊤ s)]
      fun y ↦ -(G y ⬝ᵥ G y) := by
    filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
    simp only [G_borel, G, outerNormalBorel_of_mem hy]
  obtain ⟨R, hR⟩ := hs_bdd.isCompact_closure.exists_bound_of_continuousOn
    (continuous_norm.continuousOn : ContinuousOn (fun x : E₂ ↦ ‖x‖) (closure s))
  set R₀ := max R 1
  set M := 10 * R₀ ^ 2 + 16
  set B := (1 / c) * (3 * M ^ 2)
  have hconst_int : Integrable (fun _ : E₂ ↦ B)
      (μHE[1].restrict (reducedBoundary volume ⊤ s)) := by
    have hsub : reducedBoundary volume ⊤ s ⊆ closure s :=
      fun _ hy ↦ (reducedBoundary_subset_frontier hy).1
    have h1 : IntegrableOn (fun _ : E₂ ↦ B) (reducedBoundary volume ⊤ s)
        (μHE[1].restrict (reducedBoundary volume ⊤ s)) :=
      (continuousOn_const.integrableOn_compact hs_bdd.isCompact_closure).mono_set hsub
    rwa [IntegrableOn, Measure.restrict_restrict_of_subset Subset.rfl] at h1
  refine hconst_int.mono' (hG_borel_meas.aestronglyMeasurable.congr hae_eq) ?_
  filter_upwards [ae_restrict_mem measurableSet_reducedBoundary_measurability] with y hy
  have hy_cl : y ∈ closure s := (reducedBoundary_subset_frontier hy).1
  have hy_norm : ‖y‖ ≤ R := by
    simpa only [Real.norm_of_nonneg (norm_nonneg y)] using hR y hy_cl
  have hyR : ‖y‖ ≤ R₀ := hy_norm.trans (le_max_left R 1)
  have hn1 : ‖outerNormal volume ⊤ s y‖ = 1 := norm_outerNormal hy
  have hy0 : |y 0| ≤ R₀ := (PiLp.norm_apply_le y 0).trans hyR
  have hy1 : |y 1| ≤ R₀ := (PiLp.norm_apply_le y 1).trans hyR
  have hn0 : |outerNormal volume ⊤ s y 0| ≤ 1 :=
    (PiLp.norm_apply_le (outerNormal volume ⊤ s y) 0).trans hn1.le
  have hn1' : |outerNormal volume ⊤ s y 1| ≤ 1 :=
    (PiLp.norm_apply_le (outerNormal volume ⊤ s y) 1).trans hn1.le
  have hun_bd : |normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)| ≤ 2 * R₀ := by
    rw [normalVel_def, stagnationVel_zero, stagnationVel_one, zero_add, one_mul, neg_one_mul]
    calc |outerNormal volume ⊤ s y 0 * y 0 + outerNormal volume ⊤ s y 1 * (-y 1)|
        ≤ |outerNormal volume ⊤ s y 0 * y 0| + |outerNormal volume ⊤ s y 1 * (-y 1)| :=
          abs_add_le _ _
      _ = |outerNormal volume ⊤ s y 0| * |y 0| + |outerNormal volume ⊤ s y 1| * |y 1| := by
          simp only [abs_mul, abs_neg]
      _ ≤ 1 * R₀ + 1 * R₀ := by gcongr
      _ = 2 * R₀ := by ring
  have hut_bd : |tangentialVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)| ≤ 2 * R₀ := by
    rw [tangentialVel_def, stagnationVel_zero, stagnationVel_one, zero_add, one_mul, neg_one_mul]
    calc |-(outerNormal volume ⊤ s y 1) * y 0 + outerNormal volume ⊤ s y 0 * (-y 1)|
        ≤ |-(outerNormal volume ⊤ s y 1) * y 0| + |outerNormal volume ⊤ s y 0 * (-y 1)| :=
          abs_add_le _ _
      _ = |outerNormal volume ⊤ s y 1| * |y 0| + |outerNormal volume ⊤ s y 0| * |y 1| := by
          simp only [abs_mul, abs_neg]
      _ ≤ 1 * R₀ + 1 * R₀ := by gcongr
      _ = 2 * R₀ := by ring
  have hR₀ : 1 ≤ R₀ := le_max_right R 1
  have hR₀_sq : R₀ ≤ R₀ ^ 2 := by nlinarith
  have hsqrt_le : Real.sqrt ρ₀ ≤ 2 := by
    rw [hρ_eq]
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  have hsqrt_inv : 1 / Real.sqrt ρ₀ ≤ 1 := by
    rw [hρ_eq, div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt (by norm_num)
  have hinv_pos : 0 ≤ 1 / Real.sqrt ρ₀ := div_nonneg zero_le_one (Real.sqrt_nonneg _)
  have hp_bd : |stagnationPressure 0 ρ₀ 0 1 y| ≤ 2 * R₀ ^ 2 := by
    rw [stagnationPressure_def, hρ_eq]
    have hsub : 0 - 2 / 2 * ((0 + 1 * y 0) ^ 2 + (1 * y 1) ^ 2) = -(y 0 ^ 2 + y 1 ^ 2) := by ring
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    have hy0_sq : y 0 ^ 2 ≤ R₀ ^ 2 := by nlinarith [abs_le.mp hy0]
    have hy1_sq : y 1 ^ 2 ≤ R₀ ^ 2 := by nlinarith [abs_le.mp hy1]
    linarith
  have hτ_bd : ∀ k : Fin 2,
      |rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) k| ≤ 8 := by
    have hτ_val : τStar y = Matrix.diagonal ![4, -4] := by
      simp [τStar, viscousStress_stagnationVel, hμ_eq]; norm_num
    rw [Fin.forall_fin_two]
    constructor
    · have hτ0 : rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 0 =
          4 * (outerNormal volume ⊤ s y 0) ^ 2 - 4 * (outerNormal volume ⊤ s y 1) ^ 2 := by
        rw [hτ_val, rotatedTractionVec_zero]
        simp [Matrix.diagonal]
        ring
      rw [hτ0]
      calc |4 * (outerNormal volume ⊤ s y 0) ^ 2 - 4 * (outerNormal volume ⊤ s y 1) ^ 2|
          ≤ |4 * (outerNormal volume ⊤ s y 0) ^ 2| +
            |4 * (outerNormal volume ⊤ s y 1) ^ 2| := abs_sub _ _
        _ = 4 * |outerNormal volume ⊤ s y 0| ^ 2 + 4 * |outerNormal volume ⊤ s y 1| ^ 2 := by
            simp only [abs_mul, sq_abs]; norm_num
        _ ≤ 4 * 1 ^ 2 + 4 * 1 ^ 2 := by gcongr
        _ = 8 := by norm_num
    · have hτ1 : rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 1 =
          -(8 * outerNormal volume ⊤ s y 0 * outerNormal volume ⊤ s y 1) := by
        rw [hτ_val, rotatedTractionVec_one]
        simp [Matrix.diagonal]
        ring
      rw [hτ1, abs_neg]
      calc |8 * outerNormal volume ⊤ s y 0 * outerNormal volume ⊤ s y 1|
          = 8 * |outerNormal volume ⊤ s y 0| * |outerNormal volume ⊤ s y 1| := by
            simp only [abs_mul]; norm_num
        _ ≤ 8 * 1 * 1 := by gcongr
        _ = 8 := by norm_num
  have hΦ₁_eq : rotatedStatePhi1 (outerNormal volume ⊤ s y) (Φ y) =
      ![Real.sqrt ρ₀,
        Real.sqrt ρ₀ * normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y),
        Real.sqrt ρ₀ * tangentialVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)] := by
    simpa [Φ, transformedState_def] using
      rotatedStatePhi1_transformed (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)
        (Real.sqrt ρ₀) (stagnationPressure 0 ρ₀ 0 1 y)
  have hp_τ : |stagnationPressure 0 ρ₀ 0 1 y -
      rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 0| ≤ 2 * R₀ ^ 2 + 8 :=
    (abs_sub _ _).trans (add_le_add hp_bd (hτ_bd 0))
  have hW1_bd : ∀ i : Fin 3,
      |charVecW1 (normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)) (Real.sqrt ρ₀)
        (rotatedStatePhi1 (outerNormal volume ⊤ s y) (Φ y))
        (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y)
          (outerNormal volume ⊤ s y)) i| ≤ M := by
    rw [forall_fin_three]
    refine ⟨?_, ?_, ?_⟩
    · rw [charVecW1_zero, hΦ₁_eq, Matrix.cons_val_zero, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      calc |normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)| * Real.sqrt ρ₀
          ≤ (2 * R₀) * 2 := by gcongr
        _ = 4 * R₀ := by ring
        _ ≤ M := by dsimp [M]; nlinarith
    · rw [charVecW1_one, hΦ₁_eq, boundaryStatePhi2_zero, boundaryStatePhi2_one,
        Matrix.cons_val_one]
      calc |normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y) *
              (Real.sqrt ρ₀ * normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)) +
            1 / Real.sqrt ρ₀ * (stagnationPressure 0 ρ₀ 0 1 y -
              rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 0)|
          ≤ |normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y) *
              (Real.sqrt ρ₀ * normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y))| +
            |1 / Real.sqrt ρ₀ * (stagnationPressure 0 ρ₀ 0 1 y -
              rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 0)| := abs_add_le _ _
        _ = |normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)| *
              (Real.sqrt ρ₀ * |normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)|) +
            (1 / Real.sqrt ρ₀) * |stagnationPressure 0 ρ₀ 0 1 y -
              rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 0| := by
            simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hinv_pos]
        _ ≤ (2 * R₀) * (2 * (2 * R₀)) + 1 * (2 * R₀ ^ 2 + 8) := by gcongr
        _ ≤ M := by dsimp [M]; nlinarith
    · rw [charVecW1_two, hΦ₁_eq, boundaryStatePhi2_two]
      calc |normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y) *
              (Real.sqrt ρ₀ * tangentialVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)) -
            1 / Real.sqrt ρ₀ * rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 1|
          ≤ |normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y) *
              (Real.sqrt ρ₀ * tangentialVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y))| +
            |1 / Real.sqrt ρ₀ * rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 1| :=
            abs_sub _ _
        _ = |normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)| *
              (Real.sqrt ρ₀ * |tangentialVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)|) +
            (1 / Real.sqrt ρ₀) * |rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 1| := by
            simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hinv_pos]
        _ ≤ (2 * R₀) * (2 * (2 * R₀)) + 1 * 8 := by gcongr; exact hτ_bd 1
        _ ≤ M := by dsimp [M]; nlinarith
  have hW2_bd : ∀ i : Fin 3,
      |charVecW2 (Real.sqrt ρ₀)
        (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y)
          (outerNormal volume ⊤ s y)) i| ≤ M := by
    rw [forall_fin_three]
    refine ⟨?_, ?_, ?_⟩
    · rw [charVecW2_zero, abs_zero]; dsimp [M]; positivity
    · rw [charVecW2_one, boundaryStatePhi2_zero, boundaryStatePhi2_one, abs_mul,
        abs_of_nonneg hinv_pos]
      calc (1 / Real.sqrt ρ₀) * |stagnationPressure 0 ρ₀ 0 1 y -
            rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 0|
          ≤ 1 * (2 * R₀ ^ 2 + 8) := by gcongr
        _ ≤ M := by dsimp [M]; nlinarith
    · rw [charVecW2_two, boundaryStatePhi2_two, abs_mul, abs_neg, abs_of_nonneg hinv_pos]
      calc (1 / Real.sqrt ρ₀) * |rotatedTractionVec (τStar y) (outerNormal volume ⊤ s y) 1|
          ≤ 1 * 8 := by gcongr; exact hτ_bd 1
        _ ≤ M := by dsimp [M]; nlinarith
  have hG_norm : ∀ i : Fin 3,
      |incomingW (normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)) (Real.sqrt ρ₀)
        (rotatedStatePhi1 (outerNormal volume ⊤ s y) (Φ y))
        (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y)
          (outerNormal volume ⊤ s y)) i| ≤ M := by
    intro i; rw [incomingW_def]; split_ifs
    · exact hW1_bd i
    · exact hW2_bd i
  have hdot : G y ⬝ᵥ G y = G y 0 ^ 2 + G y 1 ^ 2 + G y 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  have hdot_nn : 0 ≤ G y ⬝ᵥ G y := by rw [hdot]; positivity
  rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hdot_nn]
  have hcomp_sq : ∀ i : Fin 3, G y i ^ 2 ≤ (1 / c) * M ^ 2 := fun i ↦ by
    have hGi : G y i = Real.sqrt (1 / |normalVel (outerNormal volume ⊤ s y)
        (stagnationVel 0 1 y)|) *
        incomingW (normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)) (Real.sqrt ρ₀)
          (rotatedStatePhi1 (outerNormal volume ⊤ s y) (Φ y))
          (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y)
            (outerNormal volume ⊤ s y)) i := by
      simp [G]
    rw [hGi, mul_pow, Real.sq_sqrt (div_nonneg zero_le_one (abs_nonneg _))]
    have hinv_le : 1 / |normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)| ≤ 1 / c :=
      one_div_le_one_div_of_le hc (hun_lb y hy)
    have hsq_le : incomingW (normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y))
        (Real.sqrt ρ₀) (rotatedStatePhi1 (outerNormal volume ⊤ s y) (Φ y))
        (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y)
          (outerNormal volume ⊤ s y)) i ^ 2 ≤ M ^ 2 := by
      have habs := abs_le.mp (hG_norm i)
      nlinarith [sq_nonneg M]
    exact mul_le_mul hinv_le hsq_le (sq_nonneg _) (div_nonneg zero_le_one hc.le)
  rw [hdot]
  calc G y 0 ^ 2 + G y 1 ^ 2 + G y 2 ^ 2
      ≤ (1 / c) * M ^ 2 + (1 / c) * M ^ 2 + (1 / c) * M ^ 2 :=
        add_le_add (add_le_add (hcomp_sq 0) (hcomp_sq 1)) (hcomp_sq 2)
    _ = B := by dsimp [B]; ring

/-- Joint non-vacuity witness for `weak_inflowOutflow_energy_bound` with nonzero external data
`G = √|Λ⁻| W⁻` on any bounded domain `s` of locally finite perimeter where `c ≤ |u_n|` along
`∂*s` (`0 < c`). -/
theorem weak_inflowOutflow_energy_bound_witness {s : Set E₂}
    (hs : HasLocallyFinitePerimeterOn volume ⊤ s) (hs_bdd : Bornology.IsBounded s)
    {c : ℝ} (hc : 0 < c)
    (hun_lb : ∀ y ∈ reducedBoundary volume ⊤ s,
      c ≤ |normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)|) :
    let ρ₀ : ℝ := mixtureDensity 2 1 1
    let μ₀ : ℝ := mixtureViscosity 2 1 1
    let Φ : E₂ → Fin 4 → ℝ := fun x ↦
      transformedState ρ₀ (stagnationVel 0 1 x) (stagnationPressure 0 ρ₀ 0 1 x)
    let τStar : E₂ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun y ↦ viscousStress (fun _ ↦ μ₀) (stagnationVel 0 1) y
    let G : E₂ → Fin 3 → ℝ := fun y ↦
      let n := outerNormal volume ⊤ s y
      let un := normalVel n (stagnationVel 0 1 y)
      let Wminus := incomingW un (Real.sqrt ρ₀) (rotatedStatePhi1 n (Φ y))
        (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y) n)
      sqrtAbsIncomingLambda un *ᵥ Wminus
    let D_rate : ℝ := 2 * (∫ x in s, ∑ i : Fin 2, ∑ j : Fin 2,
      partialDeriv j (fun y ↦ stagnationVel 0 1 y i) x * τStar x i j)
    IsLiftingOperator s (boundaryTraceLifting s) ∧
    (0 + D_rate ≤ ∫ y in reducedBoundary volume ⊤ s, G y ⬝ᵥ G y ∂μHE[1]) ∧
    (∀ y ∈ reducedBoundary volume ⊤ s,
      normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y) < 0 → 0 < G y ⬝ᵥ G y) := by
  intro ρ₀ μ₀ Φ τStar G D_rate
  have hbal := (stagnation_stationary_energy_balance hs hs_bdd 0).2
  have hun_ne : ∀ y ∈ reducedBoundary volume ⊤ s,
      normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y) ≠ 0 := by
    intro y hy h0
    have hle := hun_lb y hy
    rw [h0, abs_zero] at hle
    linarith
  have hρ_pos_val : 0 < ρ₀ := by
    change 0 < mixtureDensity 2 1 1
    rw [mixtureDensity_one]; norm_num
  have hx0 : ContDiff ℝ ⊤ (fun x : E₂ ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ ⊤ (fun x : E₂ ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hu_cd : ContDiff ℝ ⊤ (stagnationVel 0 1) := by
    have hlin : (stagnationVel 0 1 : E₂ → E₂) =
        fun x ↦ (0 + 1 * x 0) • EuclideanSpace.single 0 1 +
          (-1 * x 1) • EuclideanSpace.single 1 1 := by
      ext x i; fin_cases i <;> simp [stagnationVel_def, EuclideanSpace.single]
    rw [hlin]
    exact (((contDiff_const.add (contDiff_const.mul hx0)).smul contDiff_const).add
      ((contDiff_const.mul hx1).smul contDiff_const))
  have hp_cd : ContDiff ℝ ⊤ (stagnationPressure 0 ρ₀ 0 1) := by
    have hpeq : stagnationPressure 0 ρ₀ 0 1 =
        fun x ↦ 0 - (ρ₀ / 2) * ((0 + 1 * x 0) ^ 2 + (1 * x 1) ^ 2) :=
      funext (stagnationPressure_def 0 ρ₀ 0 1)
    rw [hpeq]
    exact contDiff_const.sub (contDiff_const.mul
      (((contDiff_const.add (contDiff_const.mul hx0)).pow 2).add
        ((contDiff_const.mul hx1).pow 2)))
  have hΦ_cd : ContDiff ℝ ⊤ Φ := by
    have hΦeq : Φ = fun x ↦ ![Real.sqrt ρ₀, Real.sqrt ρ₀ * stagnationVel 0 1 x 0,
        Real.sqrt ρ₀ * stagnationVel 0 1 x 1, stagnationPressure 0 ρ₀ 0 1 x] :=
      funext fun x ↦ transformedState_def _ _ _
    rw [hΦeq, contDiff_pi]
    intro a; fin_cases a
    · exact contDiff_const
    · simp only [stagnationVel_zero]
      exact contDiff_const.mul (contDiff_const.add (contDiff_const.mul hx0))
    · simp only [stagnationVel_one]
      exact contDiff_const.mul (contDiff_const.mul hx1)
    · exact hp_cd
  have hconv_cd : ContDiffOn ℝ 1 (convectiveFluxField (stagnationVel 0 1) Φ) univ := by
    have hceq : convectiveFluxField (stagnationVel 0 1) Φ =
        fun x ↦ (Φ x ⬝ᵥ (tildeAMatrix (stagnationVel 0 1 x) 0 *ᵥ Φ x)) •
          EuclideanSpace.single 0 1 +
        (Φ x ⬝ᵥ (tildeAMatrix (stagnationVel 0 1 x) 1 *ᵥ Φ x)) •
          EuclideanSpace.single 1 1 := by
      ext x j; fin_cases j <;> simp [convectiveFluxField_apply, EuclideanSpace.single]
    have hcd : ContDiff ℝ ⊤ (convectiveFluxField (stagnationVel 0 1) Φ) := by
      rw [hceq]
      have hterm : ∀ j : Fin 2, ContDiff ℝ ⊤
          (fun x ↦ Φ x ⬝ᵥ (tildeAMatrix (stagnationVel 0 1 x) j *ᵥ Φ x)) := fun j ↦ by
        simp_rw [dotProduct_tildeAMatrix_mulVec]
        exact ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp hu_cd).mul
          ((((contDiff_pi.mp hΦ_cd 0).pow 2).add ((contDiff_pi.mp hΦ_cd 1).pow 2)).add
            ((contDiff_pi.mp hΦ_cd 2).pow 2))
      exact ((hterm 0).smul contDiff_const).add ((hterm 1).smul contDiff_const)
    exact (hcd.of_le (by norm_num)).contDiffOn
  have hflux_cd : ContDiffOn ℝ 1 (stressVelocityFluxField (fun _ ↦ μ₀)
      (stagnationPressure 0 ρ₀ 0 1) (stagnationVel 0 1)) univ := by
    have hτ_cd : ∀ i j : Fin 2, ContDiff ℝ ⊤ (fun x ↦
        totalStress (fun _ ↦ μ₀) (stagnationPressure 0 ρ₀ 0 1) (stagnationVel 0 1) x i j) :=
      fun i j ↦ by
        have hτeq : (fun x ↦ totalStress (fun _ ↦ μ₀) (stagnationPressure 0 ρ₀ 0 1)
            (stagnationVel 0 1) x i j) =
            fun x ↦ Matrix.diagonal ![2 * μ₀ * 1, -2 * μ₀ * 1] i j -
              stagnationPressure 0 ρ₀ 0 1 x * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
          ext x; rw [totalStress_def, viscousStress_stagnationVel, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul]
        rw [hτeq]
        exact contDiff_const.sub (hp_cd.mul contDiff_const)
    have hfeq : stressVelocityFluxField (fun _ ↦ μ₀)
        (stagnationPressure 0 ρ₀ 0 1) (stagnationVel 0 1) =
        fun x ↦ (∑ i : Fin 2, stagnationVel 0 1 x i *
          totalStress (fun _ ↦ μ₀) (stagnationPressure 0 ρ₀ 0 1) (stagnationVel 0 1) x i 0) •
          EuclideanSpace.single 0 1 +
        (∑ i : Fin 2, stagnationVel 0 1 x i *
          totalStress (fun _ ↦ μ₀) (stagnationPressure 0 ρ₀ 0 1) (stagnationVel 0 1) x i 1) •
          EuclideanSpace.single 1 1 := by
      ext x j; fin_cases j <;> simp [stressVelocityFluxField_apply, EuclideanSpace.single]
    have hcd : ContDiff ℝ ⊤ (stressVelocityFluxField (fun _ ↦ μ₀)
        (stagnationPressure 0 ρ₀ 0 1) (stagnationVel 0 1)) := by
      rw [hfeq]
      have hcomp : ∀ j : Fin 2, ContDiff ℝ ⊤ (fun x ↦ ∑ i : Fin 2, stagnationVel 0 1 x i *
          totalStress (fun _ ↦ μ₀) (stagnationPressure 0 ρ₀ 0 1) (stagnationVel 0 1) x i j) :=
        fun j ↦ ContDiff.sum fun i _ ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu_cd).mul (hτ_cd i j)
      exact ((hcomp 0).smul contDiff_const).add ((hcomp 1).smul contDiff_const)
    exact (hcd.of_le (by norm_num)).contDiffOn
  have hbt_int := integrableOn_boundaryTermBT_of_contDiffOn hs_bdd (subset_univ _)
    (ρ := fun _ ↦ ρ₀) (μ := fun _ ↦ μ₀) (p := stagnationPressure 0 ρ₀ 0 1)
    (u := stagnationVel 0 1) (fun _ ↦ rfl) hconv_cd hflux_cd
  have hpen_int : IntegrableOn (fun y ↦ 2 * (Φ y ⬝ᵥ (0 : Fin 4 → ℝ)))
      (reducedBoundary volume ⊤ s) μHE[1] := by
    simp
  have hG_int : IntegrableOn (fun y ↦ -(G y ⬝ᵥ G y)) (reducedBoundary volume ⊤ s) μHE[1] :=
    integrableOn_neg_stagnationG hs_bdd hc hun_lb
  have hbd := weak_inflowOutflow_energy_bound (isLiftingOperator_boundaryTraceLifting s)
    (ρ := fun _ ↦ ρ₀) (p := stagnationPressure 0 ρ₀ 0 1) (u := stagnationVel 0 1)
    (τStar := τStar) (sigmaBC := (0 : E₂ → Fin 4 → ℝ)) (G := G) (E_rate := 0) (D_rate := D_rate)
    hΦ_cd (contDiff_const (c := (0 : Fin 4 → ℝ))) (fun _ ↦ rfl)
    (fun _ _ ↦ hρ_pos_val) hun_ne
    (fun y _ ↦ by
      have hbc : inflowOutflowBC (normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y))
          (incomingW (normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)) (Real.sqrt ρ₀)
            (rotatedStatePhi1 (outerNormal volume ⊤ s y) (Φ y))
            (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y)
              (outerNormal volume ⊤ s y))) (G y) = 0 := by
        simp [G, inflowOutflowBC_def]
      simp [hbc])
    hbt_int hpen_int hG_int (by
      rw [boundaryTraceLifting_zero_left, mul_zero, add_zero, zero_add]
      exact hbal)
  refine ⟨isLiftingOperator_boundaryTraceLifting s, hbd, ?_⟩
  intro y hy hun_neg
  have hW : incomingW (normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)) (Real.sqrt ρ₀)
      (rotatedStatePhi1 (outerNormal volume ⊤ s y) (Φ y))
      (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y)
        (outerNormal volume ⊤ s y)) =
      charVecW1 (normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)) (Real.sqrt ρ₀)
        (rotatedStatePhi1 (outerNormal volume ⊤ s y) (Φ y))
        (boundaryStatePhi2 (stagnationPressure 0 ρ₀ 0 1 y) (τStar y)
          (outerNormal volume ⊤ s y)) := incomingW_of_neg _ _ _ hun_neg
  have hG0 : G y 0 = Real.sqrt (1 / |normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y)|) *
      (normalVel (outerNormal volume ⊤ s y) (stagnationVel 0 1 y) * Real.sqrt ρ₀) := by
    simp [G, hW, Φ]
  have hG0_ne : G y 0 ≠ 0 := by
    rw [hG0]
    refine mul_ne_zero (Real.sqrt_ne_zero'.mpr (div_pos one_pos (abs_pos.mpr hun_neg.ne)))
      (mul_ne_zero hun_neg.ne (Real.sqrt_pos.mpr hρ_pos_val).ne')
  have hdot : G y ⬝ᵥ G y = G y 0 ^ 2 + G y 1 ^ 2 + G y 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hdot]
  positivity

end NonVacuityWitnesses

end Papers.arxiv_2406_19525
