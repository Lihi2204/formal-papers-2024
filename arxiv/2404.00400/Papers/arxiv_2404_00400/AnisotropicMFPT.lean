module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Hillen, Maria R. D’Orsogna, Jacob C.
   Mantooth, Alan E. Lindsay, "Mean First Passage Times for Transport Equations",
   arXiv:2404.00400v2, https://arxiv.org/abs/2404.00400v2, DOI: https://doi.org/10.1137/24m1647667.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00400.TransportMFPT

import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Anisotropic Mean First Passage Time Equations

Formalization of Section 4 (`\label{s:anisotropicMFPT}`, L691–783) of
Hillen–D'Orsogna–Mantooth–Lindsay (*Mean First Passage Times for Transport Equations*,
arXiv:2404.00400).

## Main declarations

- **Rank-one specialization & non-overlap (`\eqref{T3assumpt}`, L704–711)**:
  `adjointTurnKernel_rankOne_eq`, `integral_adjointTurnKernel_rankOne_eq`,
  `integral_adjointTurnKernel_rankOne_eq_one_iff`,
  `integral_adjointTurnKernel_rankOne_forall_eq_one_iff`,
  `isAnisotropicTurnKernel_of_rankOne`, `isDiffusiveTurnKernel_iff_of_isAnisotropic`,
  `not_isDiffusiveTurnKernel_of_isAnisotropic_ne_const`.
- **Time-integration derivation (`\eqref{survive_dyn2}`, `\eqref{cons2a}`, `\eqref{weqa}`,
  `\eqref{anisotropicMFPT}`)**: `qWeightedSurvival`, `qWeightedSurvival_zero_eq_one`,
  `qWeightedGradFlux`, `qWeightedGradFlux_zero_eq_zero`, `backwardTransportGen_rankOne_eq`,
  `backwardTransportGen_rankOne_eq_sub_add`, `deriv_sub_fderiv_eq_of_backwardTransportGen_rankOne`,
  `deriv_qWeightedSurvival_sub_qWeightedGradFlux_eq_zero`,
  `hasDerivAt_fderiv_apply_eq_fderiv_deriv_of_contDiffAt`, `deriv_qWeightedGradFlux_eq`,
  `integral_qWeightedGradFlux_eq_neg_one`,
  `integral_qWeightedHessian_sub_mul_integral_qWeightedGradFlux_eq_zero`,
  `fderiv_fderiv_meanFirstPassageTime_eq_integral`, `anisotropicMFPT_of_time_eq_neg_one`.
- **Direct kinetic derivation & contraction (`\eqref{help1}`–`\eqref{help4}`,
  `\eqref{anisotropicMFPT}`)**: `backwardTransportGen_rankOne_eq_neg_one_iff`,
  `integral_mul_fderiv_eq_neg_one_of_rankOne_kinetic`, `fderiv_integral_mul_of_dominated`,
  `fderiv_rankOne_kinetic_eq_zero`, `integral_mul_fderiv_eq_inv_mul_hessian`,
  `anisotropicMFPT_of_kinetic_eq_neg_one`, `inv_mul_integral_hessian_eq_doubleContraction`,
  `isAnisotropicMFPTSolOn_qSecondMoment`.
- **Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  `anisotropicMFPT_nonUniform_kernel_witness`, `anisotropicMFPT_time_witness`,
  `anisotropicMFPT_kinetic_witness`.

## Source correspondence

`main.tex`: §4 (`\label{s:anisotropicMFPT}`, L691–783):
`\eqref{T3assumpt}`, `\eqref{assumptionT3}`, `\eqref{assumptionq}`, `\eqref{survive_dyn2}`,
`\eqref{cons2a}`, `\eqref{weqa}`, `\eqref{anisotropicMFPT}`, `\eqref{help1}`, `\eqref{help2}`,
`\eqref{help3}`, and `\eqref{help4}`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff Laplacian

namespace Papers.arxiv_2404_00400

open KineticTransport

private lemma integral_add3 {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g h : α → F} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ a, f a + (g a + h a) ∂μ = (∫ a, f a ∂μ) + ((∫ a, g a ∂μ) + ∫ a, h a ∂μ) := by
  rw [integral_add hf (hg.fun_add hh), integral_add hg hh]

private lemma deriv_integral_of_dom {V F : Type*} [MeasurableSpace V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ν : Measure V} {G G' : ℝ → V → F} {t : ℝ} {V_t : Set ℝ} (hVt : V_t ∈ 𝓝 t)
    (hG_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (G τ) ν) (hG_int : Integrable (G t) ν)
    (hG'_meas : AEStronglyMeasurable (G' t) ν) {b : V → ℝ} (hb_int : Integrable b ν)
    (hb : ∀ᵐ v ∂ν, ∀ τ ∈ V_t, ‖G' τ v‖ ≤ b v)
    (hd : ∀ᵐ v ∂ν, ∀ τ ∈ V_t, HasDerivAt (fun s ↦ G s v) (G' τ v) τ) :
    HasDerivAt (fun τ ↦ ∫ v, G τ v ∂ν) (∫ v, G' t v ∂ν) t :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le hVt hG_meas hG_int hG'_meas hb hb_int hd).2

private lemma integral_linearMap_mul_eq_zero_of_symm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [MeasurableNeg E] {ν : Measure E}
    (hν : Measure.map (fun v : E ↦ -v) ν = ν) {q : E → ℝ} (hq_even : ∀ v, q (-v) = q v)
    (hqv_int : Integrable (fun v ↦ q v • v) ν) (L : E →L[ℝ] ℝ) :
    ∫ v, q v * L v ∂ν = 0 := by
  have hL_int : Integrable (fun v ↦ q v * L v) ν :=
    (L.integrable_comp hqv_int).congr (ae_of_all _ fun v ↦ by simp)
  exact integral_mul_eq_zero_of_symm hν hq_even (fun v ↦ L.map_neg v) hL_int

/-! ### 1. Rank-One Specialization & Non-Overlap Remarks (`\eqref{T3assumpt}`) -/
section NonOverlap
variable {X V : Type*}

/-- Adjoint of a rank-one turning kernel `K x v v' = q x v` evaluates to `q x v'`. -/
theorem adjointTurnKernel_rankOne_eq {K : X → V → V → ℝ} {q : X → V → ℝ}
    (hK : ∀ x v v', K x v v' = q x v) (x : X) (v v' : V) :
    adjointTurnKernel K x v v' = q x v' := by
  rw [adjointTurnKernel_apply, hK]

variable [MeasurableSpace V]

/-- Integrating the adjoint rank-one kernel over incoming velocities yields `q x v' * |V|`. -/
theorem integral_adjointTurnKernel_rankOne_eq (ν : Measure V) {K : X → V → V → ℝ} {q : X → V → ℝ}
    (hK : ∀ x v v', K x v v' = q x v) (x : X) (v' : V) :
    ∫ v, adjointTurnKernel K x v v' ∂ν = q x v' * ν.real Set.univ := by
  simp_rw [adjointTurnKernel_rankOne_eq hK]
  rw [integral_const, smul_eq_mul, mul_comm]
/-- On a finite nonzero velocity measure, `∫ v, K*(x, v, v') dν = 1` iff `q(x, v') = |V|⁻¹`. -/
theorem integral_adjointTurnKernel_rankOne_eq_one_iff {ν : Measure V} (hν : 0 < ν.real Set.univ)
    {K : X → V → V → ℝ} {q : X → V → ℝ} (hK : ∀ x v v', K x v v' = q x v) (x : X) (v' : V) :
    ∫ v, adjointTurnKernel K x v v' ∂ν = 1 ↔ q x v' = (ν.real Set.univ)⁻¹ := by
  rw [integral_adjointTurnKernel_rankOne_eq ν hK]
  exact ⟨fun h ↦ eq_inv_of_mul_eq_one_left h, fun h ↦ by rw [h, inv_mul_cancel₀ hν.ne']⟩
/-- Identical adjoint unit normalization holds iff `q` is uniform (`q(x, v') = |V|⁻¹`). -/
theorem integral_adjointTurnKernel_rankOne_forall_eq_one_iff {ν : Measure V}
    (hν : 0 < ν.real Set.univ) {K : X → V → V → ℝ} {q : X → V → ℝ}
    (hK : ∀ x v v', K x v v' = q x v) :
    (∀ x v', ∫ v, adjointTurnKernel K x v v' ∂ν = 1) ↔ ∀ x v', q x v' = (ν.real Set.univ)⁻¹ :=
  ⟨fun h x v' ↦ (integral_adjointTurnKernel_rankOne_eq_one_iff hν hK x v').mp (h x v'),
    fun h x v' ↦ (integral_adjointTurnKernel_rankOne_eq_one_iff hν hK x v').mpr (h x v')⟩
/-- On a finite measure space, rank-one turning hypotheses (`q ≥ 0`, `q ∈ L²(V)`, `∫ q = 1`,
velocity evenness, and `K x v v' = q x v`) induce `IsAnisotropicTurnKernel ν K q`. -/
theorem isAnisotropicTurnKernel_of_rankOne [Neg V] {ν : Measure V} [IsFiniteMeasure ν]
    {K : X → V → V → ℝ} {q : X → V → ℝ} (hK : ∀ x v v', K x v v' = q x v)
    (hq_nonneg : ∀ x v, 0 ≤ q x v) (hq_sq : ∀ x, Integrable (fun v ↦ (q x v) ^ 2) ν)
    (hq_unit : ∀ x, ∫ v, q x v ∂ν = 1) (hq_even : ∀ x v, q x (-v) = q x v) :
    IsAnisotropicTurnKernel ν K q := by
  rw [isAnisotropicTurnKernel_iff, isGeneralTurnKernel_iff]
  refine ⟨⟨fun x v v' ↦ by rw [hK]; exact hq_nonneg x v, fun x ↦ ?_, fun x v' ↦ ?_⟩,
    hK, hq_even⟩
  · simpa only [hK] using (hq_sq x).comp_fst (μ := ν) (ν := ν)
  · simp_rw [hK]; exact hq_unit x
/-- An anisotropic turning kernel is diffusive on a finite positive velocity measure iff `q` is
uniform (`q(x, v) = |V|⁻¹`). -/
theorem isDiffusiveTurnKernel_iff_of_isAnisotropic [Neg V] {ν : Measure V}
    (hν : 0 < ν.real Set.univ) {K : X → V → V → ℝ} {q : X → V → ℝ}
    (hA : IsAnisotropicTurnKernel ν K q) :
    IsDiffusiveTurnKernel ν K ↔ ∀ x v, q x v = (ν.real Set.univ)⁻¹ := by
  have hiff := isDiffusive_and_isAnisotropic_iff hν K q
  exact ⟨fun hD ↦ (hiff.mp ⟨hD, hA⟩).2, fun hconst ↦ (hiff.mpr ⟨hA, hconst⟩).1⟩
/-- Any non-uniform anisotropic turning kernel fails `IsDiffusiveTurnKernel`. -/
theorem not_isDiffusiveTurnKernel_of_isAnisotropic_ne_const [Neg V] {ν : Measure V}
    (hν : 0 < ν.real Set.univ) {K : X → V → V → ℝ} {q : X → V → ℝ}
    (hA : IsAnisotropicTurnKernel ν K q) (hne : ∃ x v, q x v ≠ (ν.real Set.univ)⁻¹) :
    ¬ IsDiffusiveTurnKernel ν K := by
  rw [isDiffusiveTurnKernel_iff_of_isAnisotropic hν hA]
  push Not
  exact hne
end NonOverlap

/-! ### 2. Time-Integration Derivation (`\eqref{survive_dyn2}`, `\eqref{cons2a}`, `\eqref{weqa}`) -/
section TimeIntegration
section Quantities
variable {E V : Type*} [MeasurableSpace V]

/-- `q`-weighted marginal survival `n(x, t) = ∫_V q(x, v) s(x, v, t) dν(v)`. -/
def qWeightedSurvival (ν : Measure V) (q : E → V → ℝ) (s : E → V → ℝ → ℝ) (x : E) (t : ℝ) :
    ℝ :=
  ∫ v, q x v * s x v t ∂ν

theorem qWeightedSurvival_def (ν : Measure V) (q : E → V → ℝ) (s : E → V → ℝ → ℝ) (x : E)
    (t : ℝ) : qWeightedSurvival ν q s x t = ∫ v, q x v * s x v t ∂ν := rfl

@[simp, grind =]
theorem qWeightedSurvival_apply (ν : Measure V) (q : E → V → ℝ) (s : E → V → ℝ → ℝ) (x : E)
    (t : ℝ) : qWeightedSurvival ν q s x t = ∫ v, q x v * s x v t ∂ν := rfl
/-- Initial condition `n(x, 0) = 1` when `∫ q(x, v) dν = 1` and `s(x, v, 0) = 1`. -/
theorem qWeightedSurvival_zero_eq_one {ν : Measure V} {q : E → V → ℝ} {s : E → V → ℝ → ℝ}
    {x : E} (hq_unit : ∫ v, q x v ∂ν = 1) (hs0 : ∀ v, s x v 0 = 1) :
    qWeightedSurvival ν q s x 0 = 1 := by
  rw [qWeightedSurvival_apply]
  simpa [hs0] using hq_unit
end Quantities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section CalculusCommute
/-- Mixed time-space derivative commute for jointly `C²` survival functions. -/
theorem hasDerivAt_fderiv_apply_eq_fderiv_deriv_of_contDiffAt {s : E → E → ℝ → ℝ} {x v : E}
    {t : ℝ} (hs : ContDiffAt ℝ 2 (fun p : ℝ × E ↦ s p.2 v p.1) (t, x)) :
    HasDerivAt (fun τ ↦ fderiv ℝ (fun y ↦ s y v τ) x v)
      (fderiv ℝ (fun y ↦ deriv (s y v) t) x v) t := by
  let F : ℝ × E → ℝ := fun p ↦ s p.2 v p.1
  have hF_min : ContDiffAt ℝ (minSmoothness ℝ 2) F (t, x) := by simpa using hs
  have hD := hasDerivAt_spatialFDeriv hF_min
  have hnear : ∀ᶠ z in 𝓝 (t, x), DifferentiableAt ℝ F z :=
    ((hs.of_le one_le_two).eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt one_ne_zero
  have hslice : (fun τ ↦ fderiv ℝ (fun y ↦ s y v τ) x) =ᶠ[𝓝 t] spatialFDeriv (𝕜 := ℝ) F x := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hnear] with τ hτ
    exact fderiv_timeSlice hτ
  have htime : timeFDeriv F t =ᶠ[𝓝 x] fun y ↦ deriv (s y v) t :=
    (hs.of_le one_le_two).deriv_parameterCurve_eventuallyEq_timeFDeriv.symm
  have hD' : HasDerivAt (fun τ ↦ fderiv ℝ (fun y ↦ s y v τ) x)
      (fderiv ℝ (fun y ↦ deriv (s y v) t) x) t := by
    rw [← htime.fderiv_eq]
    exact hD.congr_of_eventuallyEq hslice
  simpa using hD'.clm_apply (hasDerivAt_const t v)
/-- Second spatial Fréchet derivative of `meanFirstPassageTime s · v` commutes with `∫_0^∞ · dt`
under dominated convergence on an open neighborhood `U` of `x`. -/
theorem fderiv_fderiv_meanFirstPassageTime_eq_integral {s : E → E → ℝ → ℝ} {x v : E} {U : Set E}
    (hU_open : IsOpen U) (hxU : x ∈ U)
    (hs_meas : ∀ y ∈ U, AEStronglyMeasurable (s y v) (volume.restrict (Ioi (0 : ℝ))))
    (hs_int : ∀ y ∈ U, IntegrableOn (s y v) (Ioi (0 : ℝ)))
    (hF'_meas : ∀ y ∈ U, AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ s z v t) y)
      (volume.restrict (Ioi (0 : ℝ))))
    {b₁ : ℝ → ℝ} (hb₁_int : IntegrableOn b₁ (Ioi (0 : ℝ)))
    (hb₁ : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U, ‖fderiv ℝ (fun z ↦ s z v t) y‖ ≤ b₁ t)
    (hdiff₁ : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ s z v t) y)
    (hF''_meas : AEStronglyMeasurable (fun t ↦ fderiv ℝ (fderiv ℝ (fun z ↦ s z v t)) x)
      (volume.restrict (Ioi (0 : ℝ))))
    {b₂ : ℝ → ℝ} (hb₂_int : IntegrableOn b₂ (Ioi (0 : ℝ)))
    (hb₂ : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ s z v t)) y‖ ≤ b₂ t)
    (hdiff₂ : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U,
      DifferentiableAt ℝ (fderiv ℝ (fun z ↦ s z v t)) y) :
    fderiv ℝ (fderiv ℝ (fun y ↦ meanFirstPassageTime s y v)) x v v =
      ∫ t in Ioi (0 : ℝ), fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v := by
  have hUx := hU_open.mem_nhds hxU
  have hd₁ : ∀ y ∈ U, fderiv ℝ (fun z ↦ meanFirstPassageTime s z v) y =
      ∫ t in Ioi (0 : ℝ), fderiv ℝ (fun z ↦ s z v t) y := fun y hy ↦ by
    have hUy := hU_open.mem_nhds hy
    have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le hUy
      (eventually_of_mem hUy fun z hz ↦ hs_meas z hz) (hs_int y hy) (hF'_meas y hy) hb₁ hb₁_int
      (hdiff₁.mono fun t ht z hz ↦ (ht z hz).hasFDerivAt)
    simpa [meanFirstPassageTime_apply] using hd.fderiv
  have hF'_int : ∀ y ∈ U, IntegrableOn (fun t ↦ fderiv ℝ (fun z ↦ s z v t) y) (Ioi (0 : ℝ)) :=
    fun y hy ↦ hb₁_int.mono' (hF'_meas y hy) (hb₁.mono fun _ ht ↦ ht y hy)
  have hd₂ := hasFDerivAt_integral_of_dominated_of_fderiv_le hUx
    (eventually_of_mem hUx fun y hy ↦ (hF'_int y hy).aestronglyMeasurable) (hF'_int x hxU)
    hF''_meas hb₂ hb₂_int (hdiff₂.mono fun t ht y hy ↦ (ht y hy).hasFDerivAt)
  have hF''_int : IntegrableOn (fun t ↦ fderiv ℝ (fderiv ℝ (fun z ↦ s z v t)) x) (Ioi (0 : ℝ)) :=
    hb₂_int.mono' hF''_meas (hb₂.mono fun _ ht ↦ ht x hxU)
  have hF''_v : IntegrableOn (fun t ↦ fderiv ℝ (fderiv ℝ (fun z ↦ s z v t)) x v) (Ioi (0 : ℝ)) :=
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).integrable_comp hF''_int
  have hev_fd : fderiv ℝ (fun z ↦ meanFirstPassageTime s z v) =ᶠ[𝓝 x]
      fun y ↦ ∫ t in Ioi (0 : ℝ), fderiv ℝ (fun z ↦ s z v t) y :=
    eventually_of_mem hUx hd₁
  rw [hev_fd.fderiv_eq, hd₂.fderiv, ContinuousLinearMap.integral_apply hF''_int v,
    ContinuousLinearMap.integral_apply hF''_v v]
end CalculusCommute

section WeightedEvolution
variable [MeasurableSpace E]

/-- `q`-weighted gradient flux `w(x, t) = ∫_V q(x, v) (v · ∇_x s(x, v, t)) dν(v)`. -/
def qWeightedGradFlux (ν : Measure E) (q : E → E → ℝ) (s : E → E → ℝ → ℝ) (x : E) (t : ℝ) :
    ℝ :=
  ∫ v, q x v * fderiv ℝ (fun y ↦ s y v t) x v ∂ν

theorem qWeightedGradFlux_def (ν : Measure E) (q : E → E → ℝ) (s : E → E → ℝ → ℝ) (x : E)
    (t : ℝ) : qWeightedGradFlux ν q s x t = ∫ v, q x v * fderiv ℝ (fun y ↦ s y v t) x v ∂ν := rfl

@[simp, grind =]
theorem qWeightedGradFlux_apply (ν : Measure E) (q : E → E → ℝ) (s : E → E → ℝ → ℝ) (x : E)
    (t : ℝ) : qWeightedGradFlux ν q s x t = ∫ v, q x v * fderiv ℝ (fun y ↦ s y v t) x v ∂ν := rfl
/-- Initial condition `w(x, 0) = 0` when `s(y, v, 0) = 1` on a neighborhood of `x`. -/
theorem qWeightedGradFlux_zero_eq_zero (ν : Measure E) (q : E → E → ℝ) {s : E → E → ℝ → ℝ}
    {x : E} {U : Set E} (hU : U ∈ 𝓝 x) (hs0 : ∀ y ∈ U, ∀ v, s y v 0 = 1) :
    qWeightedGradFlux ν q s x 0 = 0 := by
  rw [qWeightedGradFlux_apply]
  refine integral_eq_zero_of_ae (ae_of_all _ fun v ↦ ?_)
  have hev : (fun y ↦ s y v 0) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    eventually_of_mem hU fun y hy ↦ hs0 y hy v
  simp [hev.fderiv_eq]
/-- Specialization of `backwardTransportGen` to rank-one kernel `K x v v' = q x v` via
`rankOneTurnAdjoint`. -/
theorem backwardTransportGen_rankOne_eq (ν : Measure E) (μ : ℝ) {K : E → E → E → ℝ}
    {q : E → E → ℝ} (hK : ∀ x v v', K x v v' = q x v) (φ : E → E → ℝ) (x v : E) :
    backwardTransportGen ν μ K φ x v =
      fderiv ℝ (fun y ↦ φ y v) x v + rankOneTurnAdjoint ν μ (q x) (φ x) v := by
  rw [backwardTransportGen_apply, backwardTurnOp_rankOne_eq ν μ hK]
/-- Expanded specialization of `backwardTransportGen` to rank-one kernel `K x v v' = q x v`. -/
theorem backwardTransportGen_rankOne_eq_sub_add (ν : Measure E) (μ : ℝ) {K : E → E → E → ℝ}
    {q : E → E → ℝ} (hK : ∀ x v v', K x v v' = q x v) (φ : E → E → ℝ) (x v : E) :
    backwardTransportGen ν μ K φ x v =
      fderiv ℝ (fun y ↦ φ y v) x v - μ * φ x v + μ * ∫ v', q x v' * φ x v' ∂ν := by
  rw [backwardTransportGen_rankOne_eq ν μ hK, rankOneTurnAdjoint_apply]; ring
/-- **Specialized backward survival PDE**: under `K x v v' = q x v`,
`∂_t s - v · ∇_x s = -μ s + μ ∫_V q(x, v') s(x, v', t) dν(v')`. -/
theorem deriv_sub_fderiv_eq_of_backwardTransportGen_rankOne (ν : Measure E) (μ : ℝ)
    {K : E → E → E → ℝ} {q : E → E → ℝ} (hK : ∀ x v v', K x v v' = q x v)
    {s : E → E → ℝ → ℝ} {x v : E} {t : ℝ}
    (hpde : deriv (s x v) t = backwardTransportGen ν μ K (fun y w ↦ s y w t) x v) :
    deriv (s x v) t - fderiv ℝ (fun y ↦ s y v t) x v =
      -μ * s x v t + μ * ∫ v', q x v' * s x v' t ∂ν := by
  rw [hpde, backwardTransportGen_rankOne_eq_sub_add ν μ hK]; ring
/-- **Anisotropic conservation law**: `∂_t n - w = 0` for any general (possibly `x`-dependent)
turning density `q(x, v)` satisfying `∫ q(x, v) dν = 1`. -/
theorem deriv_qWeightedSurvival_sub_qWeightedGradFlux_eq_zero {ν : Measure E} (μ : ℝ)
    {K : E → E → E → ℝ} {q : E → E → ℝ} (hK : ∀ x v v', K x v v' = q x v)
    (hq_int : ∀ x, Integrable (q x) ν) (hq_unit : ∀ x, ∫ v, q x v ∂ν = 1)
    {s : E → E → ℝ → ℝ} {x : E} {t : ℝ} {V_t : Set ℝ} (hVt : V_t ∈ 𝓝 t)
    (hpde : ∀ v, deriv (s x v) t = backwardTransportGen ν μ K (fun y w ↦ s y w t) x v)
    (hqs_t_meas : ∀ᶠ τ in 𝓝 t, AEStronglyMeasurable (fun v ↦ q x v * s x v τ) ν)
    (hqs_t_int : Integrable (fun v ↦ q x v * s x v t) ν)
    (hqds_meas : AEStronglyMeasurable (fun v ↦ q x v * deriv (s x v) t) ν)
    {b_t : E → ℝ} (hb_t_int : Integrable b_t ν)
    (hb_t : ∀ᵐ v ∂ν, ∀ τ ∈ V_t, ‖q x v * deriv (s x v) τ‖ ≤ b_t v)
    (hderiv_t : ∀ᵐ v ∂ν, ∀ τ ∈ V_t, DifferentiableAt ℝ (s x v) τ) :
    deriv (qWeightedSurvival ν q s x) t - qWeightedGradFlux ν q s x t = 0 := by
  have hd_n := deriv_integral_of_dom hVt hqs_t_meas hqs_t_int hqds_meas hb_t_int hb_t
    (hderiv_t.mono fun v hv τ hτ ↦ (hv τ hτ).hasDerivAt.const_mul (q x v))
  have hturn_int : Integrable (fun v ↦ q x v * rankOneTurnAdjoint ν μ (q x) (fun w ↦ s x w t) v)
      ν := integrable_mul_rankOneTurnAdjoint μ (hq_int x) hqs_t_int
  have hds_int : Integrable (fun v ↦ q x v * deriv (s x v) t) ν :=
    hb_t_int.mono' hqds_meas (hb_t.mono fun _ hv ↦ hv t (mem_of_mem_nhds hVt))
  have hgrad_int : Integrable (fun v ↦ q x v * fderiv ℝ (fun y ↦ s y v t) x v) ν :=
    (hds_int.sub hturn_int).congr (ae_of_all _ fun v ↦ by
      simp only [Pi.sub_apply]
      rw [hpde v, backwardTransportGen_rankOne_eq ν μ hK]; ring)
  rw [show qWeightedSurvival ν q s x = fun τ ↦ ∫ v, q x v * s x v τ ∂ν from
      funext fun τ ↦ qWeightedSurvival_apply ν q s x τ, hd_n.deriv,
    show (fun v ↦ q x v * deriv (s x v) t) = fun v ↦
        q x v * fderiv ℝ (fun y ↦ s y v t) x v +
          q x v * rankOneTurnAdjoint ν μ (q x) (fun w ↦ s x w t) v from funext fun v ↦ by
      rw [hpde v, backwardTransportGen_rankOne_eq ν μ hK, mul_add],
    integral_add hgrad_int hturn_int,
    integral_mul_rankOneTurnAdjoint_eq_zero μ (hq_int x) (hq_unit x) hqs_t_int,
    add_zero, qWeightedGradFlux_apply, sub_self]
/-- **Evolution of `q`-weighted flux**:
`∂_t w = ∫_V q(x, v) (v ⊗ v : ∇ ⊗ ∇) s(x, v, t) dν - μ w`, allowing `x`-dependent `q(x, v)`
via velocity symmetry `q(x, -v) = q(x, v)`. -/
theorem deriv_qWeightedGradFlux_eq [MeasurableNeg E] {ν : Measure E}
    (hν_symm : Measure.map (fun v : E ↦ -v) ν = ν) (μ : ℝ) {K : E → E → E → ℝ}
    {q : E → E → ℝ} (hK : ∀ y v v', K y v v' = q y v) (hq_even : ∀ x v, q x (-v) = q x v)
    {s : E → E → ℝ → ℝ} {x : E} {t : ℝ} {U : Set E} (hU : U ∈ 𝓝 x) {V_t : Set ℝ}
    (hVt : V_t ∈ 𝓝 t) (hqv_int : Integrable (fun v ↦ q x v • v) ν)
    (hpde : ∀ y ∈ U, ∀ v, deriv (s y v) t = backwardTransportGen ν μ K (fun z w ↦ s z w t) y v)
    (hqds_x_meas : ∀ᶠ τ in 𝓝 t,
      AEStronglyMeasurable (fun v ↦ q x v * fderiv ℝ (fun y ↦ s y v τ) x v) ν)
    (hqds_x_int : Integrable (fun v ↦ q x v * fderiv ℝ (fun y ↦ s y v t) x v) ν)
    (hqd_t_meas : AEStronglyMeasurable (fun v ↦ q x v * fderiv ℝ (fun y ↦ deriv (s y v) t) x v) ν)
    {b_t : E → ℝ} (hb_t_int : Integrable b_t ν)
    (hb_t : ∀ᵐ v ∂ν, ∀ τ ∈ V_t, ‖q x v * fderiv ℝ (fun y ↦ deriv (s y v) τ) x v‖ ≤ b_t v)
    (hderiv_t : ∀ᵐ v ∂ν, ∀ τ ∈ V_t,
      HasDerivAt (fun σ ↦ fderiv ℝ (fun y ↦ s y v σ) x v)
        (fderiv ℝ (fun y ↦ deriv (s y v) τ) x v) τ)
    (hs_c2_x : ∀ v, ContDiffAt ℝ 2 (fun y ↦ s y v t) x)
    (hqs_diff : DifferentiableAt ℝ (fun y ↦ ∫ v', q y v' * s y v' t ∂ν) x) :
    deriv (qWeightedGradFlux ν q s x) t =
      (∫ v, q x v * fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v ∂ν) -
        μ * qWeightedGradFlux ν q s x t := by
  have hd_w := deriv_integral_of_dom hVt hqds_x_meas hqds_x_int hqd_t_meas hb_t_int hb_t
    (hderiv_t.mono fun v hv τ hτ ↦ (hv τ hτ).const_mul (q x v))
  let F : E → ℝ := fun y ↦ ∫ v', q y v' * s y v' t ∂ν
  let L : E →L[ℝ] ℝ := fderiv ℝ F x
  have hF_deriv : ∀ v, fderiv ℝ (fun y ↦ deriv (s y v) t) x v =
      fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v - μ * fderiv ℝ (fun y ↦ s y v t) x v +
        μ * L v := fun v ↦ by
    have hev : (fun y ↦ deriv (s y v) t) =ᶠ[𝓝 x]
        ((fun y ↦ fderiv ℝ (fun z ↦ s z v t) y v) - (fun y ↦ μ * s y v t)) +
          (fun y ↦ μ * F y) :=
      eventually_of_mem hU fun y hy ↦ by
        simp only [Pi.add_apply, Pi.sub_apply, F]
        rw [hpde y hy v, backwardTransportGen_rankOne_eq_sub_add ν μ hK]
    have hd1 : HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ s z v t) y v)
        ((fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x).flip v) x :=
      (hs_c2_x v).hasFDerivAt_fderiv_apply le_rfl v
    have hd2 : HasFDerivAt (fun y ↦ μ * s y v t)
        (μ • fderiv ℝ (fun y ↦ s y v t) x) x :=
      ((hs_c2_x v).differentiableAt (by norm_num)).hasFDerivAt.const_mul μ
    have hd3 : HasFDerivAt (fun y ↦ μ * F y) (μ • L) x := hqs_diff.hasFDerivAt.const_mul μ
    rw [(((hd1.sub hd2).add hd3).congr_of_eventuallyEq hev).fderiv]
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul, L]
  have hL_int : Integrable (fun v ↦ μ * (q x v * L v)) ν :=
    ((L.integrable_comp hqv_int).congr (ae_of_all _ fun v ↦ by simp)).const_mul μ
  have hL_zero : ∫ v, μ * (q x v * L v) ∂ν = 0 := by
    rw [integral_const_mul, integral_linearMap_mul_eq_zero_of_symm hν_symm (hq_even x) hqv_int L,
      mul_zero]
  have htot_int : Integrable (fun v ↦ q x v * fderiv ℝ (fun y ↦ deriv (s y v) t) x v) ν :=
    hb_t_int.mono' hqd_t_meas (hb_t.mono fun _ hv ↦ hv t (mem_of_mem_nhds hVt))
  have h2_int : Integrable (fun v ↦ (-μ) * (q x v * fderiv ℝ (fun y ↦ s y v t) x v)) ν :=
    hqds_x_int.const_mul (-μ)
  have h1_int : Integrable (fun v ↦ q x v * fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v) ν :=
    ((htot_int.sub h2_int).sub hL_int).congr (ae_of_all _ fun v ↦ by
      simp only [Pi.sub_apply, hF_deriv v]; ring)
  rw [show qWeightedGradFlux ν q s x = fun τ ↦ ∫ v, q x v * fderiv ℝ (fun y ↦ s y v τ) x v ∂ν from
      funext fun τ ↦ qWeightedGradFlux_apply ν q s x τ, hd_w.deriv,
    show (fun v ↦ q x v * fderiv ℝ (fun y ↦ deriv (s y v) t) x v) = fun v ↦
        q x v * fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v +
          ((-μ) * (q x v * fderiv ℝ (fun y ↦ s y v t) x v) + μ * (q x v * L v)) from
      funext fun v ↦ by rw [hF_deriv v]; ring,
    integral_add3 h1_int h2_int hL_int, integral_const_mul, hL_zero, add_zero]
  dsimp only
  ring
/-- **Integrated conservation law**: integrating `∂_t n - w = 0` over `(0, ∞)` with `n(x, 0) = 1`
and `n(x, t) → 0` yields `∫_0^∞ w(x, t) dt = -1`. -/
theorem integral_qWeightedGradFlux_eq_neg_one (ν : Measure E) (q : E → E → ℝ)
    (s : E → E → ℝ → ℝ) {x : E}
    (hcons : ∀ t ∈ Ioi (0 : ℝ),
      deriv (qWeightedSurvival ν q s x) t - qWeightedGradFlux ν q s x t = 0)
    (hn0 : qWeightedSurvival ν q s x 0 = 1)
    (hn_cont : ContinuousWithinAt (qWeightedSurvival ν q s x) (Ici 0) 0)
    (hn_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (qWeightedSurvival ν q s x) (deriv (qWeightedSurvival ν q s x) t) t)
    (hdn_int : IntegrableOn (deriv (qWeightedSurvival ν q s x)) (Ioi (0 : ℝ)))
    (hn_top : Tendsto (qWeightedSurvival ν q s x) atTop (𝓝 0)) :
    ∫ t in Ioi (0 : ℝ), qWeightedGradFlux ν q s x t = -1 := by
  have hcongr : (∫ t in Ioi (0 : ℝ), qWeightedGradFlux ν q s x t) =
      ∫ t in Ioi (0 : ℝ), deriv (qWeightedSurvival ν q s x) t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (sub_eq_zero.mp (hcons t ht)).symm
  rw [hcongr, MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hn_cont hn_deriv hdn_int hn_top,
    hn0]
  ring
/-- **Integrated flux law**: integrating the `q`-weighted flux evolution law over `(0, ∞)` with
`w(x, 0) = 0` and `w(x, t) → 0` yields
`∫_V q(x, v) (∫_0^∞ D²_x s(x, v, t)(v, v) dt) dν - μ ∫_0^∞ w(x, t) dt = 0`. -/
theorem integral_qWeightedHessian_sub_mul_integral_qWeightedGradFlux_eq_zero {ν : Measure E}
    [SFinite ν] (μ : ℝ) (q : E → E → ℝ) (s : E → E → ℝ → ℝ) {x : E}
    (hweq : ∀ t ∈ Ioi (0 : ℝ), deriv (qWeightedGradFlux ν q s x) t =
      (∫ v, q x v * fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v ∂ν) -
        μ * qWeightedGradFlux ν q s x t)
    (hw0 : qWeightedGradFlux ν q s x 0 = 0)
    (hw_cont : ContinuousWithinAt (qWeightedGradFlux ν q s x) (Ici 0) 0)
    (hw_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (qWeightedGradFlux ν q s x) (deriv (qWeightedGradFlux ν q s x) t) t)
    (hdw_int : IntegrableOn (deriv (qWeightedGradFlux ν q s x)) (Ioi (0 : ℝ)))
    (hw_top : Tendsto (qWeightedGradFlux ν q s x) atTop (𝓝 0))
    (hw_int : IntegrableOn (qWeightedGradFlux ν q s x) (Ioi (0 : ℝ)))
    (hprod_hess : Integrable (fun p : ℝ × E ↦
      q x p.2 * fderiv ℝ (fderiv ℝ (fun y ↦ s y p.2 p.1)) x p.2 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod ν)) :
    (∫ v, q x v * (∫ t in Ioi (0 : ℝ), fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v) ∂ν) -
      μ * ∫ t in Ioi (0 : ℝ), qWeightedGradFlux ν q s x t = 0 := by
  have hzero : ∫ t in Ioi (0 : ℝ), deriv (qWeightedGradFlux ν q s x) t = 0 := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hw_cont hw_deriv hdw_int hw_top, hw0]
    ring
  have hhess_t_int : IntegrableOn
      (fun t ↦ ∫ v, q x v * fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v ∂ν) (Ioi (0 : ℝ)) :=
    hprod_hess.integral_prod_left
  have hsplit : ∫ t in Ioi (0 : ℝ), deriv (qWeightedGradFlux ν q s x) t =
      (∫ t in Ioi (0 : ℝ), ∫ v, q x v * fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v ∂ν) -
        μ * ∫ t in Ioi (0 : ℝ), qWeightedGradFlux ν q s x t := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hweq t ht,
      integral_sub hhess_t_int (hw_int.const_mul μ), integral_const_mul]
  have hfub : (∫ t in Ioi (0 : ℝ), ∫ v, q x v * fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v ∂ν) =
      ∫ v, q x v * (∫ t in Ioi (0 : ℝ), fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v) ∂ν := by
    rw [MeasureTheory.integral_integral_swap (f := fun t v ↦
      q x v * fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v) hprod_hess]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only; rw [integral_const_mul])
  linarith
/-- **Anisotropic MFPT equation via time integration**: combining the integrated `q`-weighted
conservation and flux laws over `(0, ∞)` yields
`μ⁻¹ ∫_V q(x, v) (v ⊗ v : ∇ ⊗ ∇) Θ(x, v) dν = -1` for `Θ = meanFirstPassageTime s`. -/
theorem anisotropicMFPT_of_time_eq_neg_one {ν : Measure E} [SFinite ν] {μ : ℝ} (hμ : μ ≠ 0)
    (q : E → E → ℝ) (s : E → E → ℝ → ℝ) {x : E}
    (hcons : ∀ t ∈ Ioi (0 : ℝ),
      deriv (qWeightedSurvival ν q s x) t - qWeightedGradFlux ν q s x t = 0)
    (hn0 : qWeightedSurvival ν q s x 0 = 1)
    (hn_cont : ContinuousWithinAt (qWeightedSurvival ν q s x) (Ici 0) 0)
    (hn_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (qWeightedSurvival ν q s x) (deriv (qWeightedSurvival ν q s x) t) t)
    (hdn_int : IntegrableOn (deriv (qWeightedSurvival ν q s x)) (Ioi (0 : ℝ)))
    (hn_top : Tendsto (qWeightedSurvival ν q s x) atTop (𝓝 0))
    (hweq : ∀ t ∈ Ioi (0 : ℝ), deriv (qWeightedGradFlux ν q s x) t =
      (∫ v, q x v * fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v ∂ν) -
        μ * qWeightedGradFlux ν q s x t)
    (hw0 : qWeightedGradFlux ν q s x 0 = 0)
    (hw_cont : ContinuousWithinAt (qWeightedGradFlux ν q s x) (Ici 0) 0)
    (hw_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (qWeightedGradFlux ν q s x) (deriv (qWeightedGradFlux ν q s x) t) t)
    (hdw_int : IntegrableOn (deriv (qWeightedGradFlux ν q s x)) (Ioi (0 : ℝ)))
    (hw_top : Tendsto (qWeightedGradFlux ν q s x) atTop (𝓝 0))
    (hw_int : IntegrableOn (qWeightedGradFlux ν q s x) (Ioi (0 : ℝ)))
    (hprod_hess : Integrable (fun p : ℝ × E ↦
      q x p.2 * fderiv ℝ (fderiv ℝ (fun y ↦ s y p.2 p.1)) x p.2 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod ν))
    {U : Set E} (hU_open : IsOpen U) (hxU : x ∈ U)
    (hs_meas : ∀ᵐ v ∂ν, ∀ y ∈ U, AEStronglyMeasurable (s y v) (volume.restrict (Ioi (0 : ℝ))))
    (hs_int : ∀ᵐ v ∂ν, ∀ y ∈ U, IntegrableOn (s y v) (Ioi (0 : ℝ)))
    (hF'_meas : ∀ᵐ v ∂ν, ∀ y ∈ U, AEStronglyMeasurable (fun t ↦ fderiv ℝ (fun z ↦ s z v t) y)
      (volume.restrict (Ioi (0 : ℝ))))
    {b₁ : E → ℝ → ℝ} (hb₁_int : ∀ᵐ v ∂ν, IntegrableOn (b₁ v) (Ioi (0 : ℝ)))
    (hb₁ : ∀ᵐ v ∂ν, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U,
      ‖fderiv ℝ (fun z ↦ s z v t) y‖ ≤ b₁ v t)
    (hdiff₁ : ∀ᵐ v ∂ν, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U,
      DifferentiableAt ℝ (fun z ↦ s z v t) y)
    (hF''_meas : ∀ᵐ v ∂ν, AEStronglyMeasurable (fun t ↦ fderiv ℝ (fderiv ℝ (fun z ↦ s z v t)) x)
      (volume.restrict (Ioi (0 : ℝ))))
    {b₂ : E → ℝ → ℝ} (hb₂_int : ∀ᵐ v ∂ν, IntegrableOn (b₂ v) (Ioi (0 : ℝ)))
    (hb₂ : ∀ᵐ v ∂ν, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U,
      ‖fderiv ℝ (fderiv ℝ (fun z ↦ s z v t)) y‖ ≤ b₂ v t)
    (hdiff₂ : ∀ᵐ v ∂ν, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ y ∈ U,
      DifferentiableAt ℝ (fderiv ℝ (fun z ↦ s z v t)) y) :
    μ⁻¹ * ∫ v, q x v * fderiv ℝ (fderiv ℝ (fun y ↦ meanFirstPassageTime s y v)) x v v ∂ν =
      -1 := by
  have hw_eq :=
    integral_qWeightedGradFlux_eq_neg_one ν q s hcons hn0 hn_cont hn_deriv hdn_int hn_top
  have hflux_eq := integral_qWeightedHessian_sub_mul_integral_qWeightedGradFlux_eq_zero μ q s
    hweq hw0 hw_cont hw_deriv hdw_int hw_top hw_int hprod_hess
  rw [hw_eq] at hflux_eq
  have hswap : (∫ v, q x v * fderiv ℝ (fderiv ℝ (fun y ↦ meanFirstPassageTime s y v)) x v v ∂ν) =
      ∫ v, q x v * (∫ t in Ioi (0 : ℝ), fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hs_meas, hs_int, hF'_meas, hb₁_int, hb₁, hdiff₁, hF''_meas, hb₂_int, hb₂,
      hdiff₂] with v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [fderiv_fderiv_meanFirstPassageTime_eq_integral hU_open hxU h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10]
  rw [hswap]
  have hint_eq :
      ∫ v, q x v * (∫ t in Ioi (0 : ℝ), fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) x v v) ∂ν =
        -μ := by linarith
  rw [hint_eq]
  field_simp
end WeightedEvolution
end TimeIntegration

/-! ### 3. Direct Kinetic Derivation & Moment-Matrix Contraction -/
section DirectKinetic
section GeneralSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- **Specialized kinetic MFPT PDE**: under `K x v v' = q x v`,
`A* Θ(x, v) = -1` iff `v · ∇_x Θ(x, v) - μ Θ(x, v) + μ ∫_V q(x, v') Θ(x, v') dν(v') = -1`. -/
theorem backwardTransportGen_rankOne_eq_neg_one_iff (ν : Measure E) (μ : ℝ) {K : E → E → E → ℝ}
    {q : E → E → ℝ} (hK : ∀ x v v', K x v v' = q x v) (Θ : E → E → ℝ) (x v : E) :
    backwardTransportGen ν μ K Θ x v = -1 ↔
      fderiv ℝ (fun y ↦ Θ y v) x v - μ * Θ x v + μ * ∫ v', q x v' * Θ x v' ∂ν = -1 := by
  rw [backwardTransportGen_rankOne_eq_sub_add ν μ hK]
/-- **First velocity-integrated identity**: multiplying `A* Θ(x, v) = -1` by `q(x, v)` and
integrating over `V` yields `∫_V q(x, v) (v · ∇_x Θ(x, v)) dν = -1`. -/
theorem integral_mul_fderiv_eq_neg_one_of_rankOne_kinetic {ν : Measure E} (μ : ℝ)
    {K : E → E → E → ℝ} {q : E → E → ℝ} (hK : ∀ x v v', K x v v' = q x v)
    {Θ : E → E → ℝ} {x : E} (hq_int : Integrable (q x) ν) (hq_unit : ∫ v, q x v ∂ν = 1)
    (hqΘ_int : Integrable (fun v ↦ q x v * Θ x v) ν)
    (hpde : ∀ v, backwardTransportGen ν μ K Θ x v = -1) :
    ∫ v, q x v * fderiv ℝ (fun y ↦ Θ y v) x v ∂ν = -1 := by
  have hturn_int : Integrable (fun v ↦ q x v * rankOneTurnAdjoint ν μ (q x) (Θ x) v) ν :=
    integrable_mul_rankOneTurnAdjoint μ hq_int hqΘ_int
  have hgrad_int : Integrable (fun v ↦ q x v * fderiv ℝ (fun y ↦ Θ y v) x v) ν :=
    (hq_int.neg.sub hturn_int).congr (ae_of_all _ fun v ↦ by
      have hp := hpde v
      rw [backwardTransportGen_rankOne_eq ν μ hK] at hp
      simp only [Pi.sub_apply, Pi.neg_apply]
      linear_combination -q x v * hp)
  have hsum : (fun v ↦ q x v * fderiv ℝ (fun y ↦ Θ y v) x v +
      q x v * rankOneTurnAdjoint ν μ (q x) (Θ x) v) = fun v ↦ -q x v := funext fun v ↦ by
    have hp := hpde v
    rw [backwardTransportGen_rankOne_eq ν μ hK] at hp
    linear_combination q x v * hp
  have hint_sum := congrArg (fun f : E → ℝ ↦ ∫ v, f v ∂ν) hsum
  rw [integral_add hgrad_int hturn_int,
    integral_mul_rankOneTurnAdjoint_eq_zero μ hq_int hq_unit hqΘ_int, add_zero, integral_neg,
    hq_unit] at hint_sum
  exact hint_sum
/-- **Leibniz rule for `∫_V q(y, v') Θ(y, v') dν(v')`**: allows spatial dependence in both `q`
and `Θ` under dominated differentiability on a neighborhood `U` of `x`. -/
theorem fderiv_integral_mul_of_dominated {ν : Measure E} {q Θ : E → E → ℝ} {x : E} {U : Set E}
    (hU : U ∈ 𝓝 x) (hqΘ_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun v' ↦ q y v' * Θ y v') ν)
    (hqΘ_int : Integrable (fun v' ↦ q x v' * Θ x v') ν)
    (hF'_meas : AEStronglyMeasurable (fun v' ↦ fderiv ℝ (fun z ↦ q z v' * Θ z v') x) ν)
    {b : E → ℝ} (hb_int : Integrable b ν)
    (hb : ∀ᵐ v' ∂ν, ∀ y ∈ U, ‖fderiv ℝ (fun z ↦ q z v' * Θ z v') y‖ ≤ b v')
    (hdiff : ∀ᵐ v' ∂ν, ∀ y ∈ U, DifferentiableAt ℝ (fun z ↦ q z v' * Θ z v') y) :
    DifferentiableAt ℝ (fun y ↦ ∫ v', q y v' * Θ y v' ∂ν) x ∧
      ∀ h : E, fderiv ℝ (fun y ↦ ∫ v', q y v' * Θ y v' ∂ν) x h =
        ∫ v', fderiv ℝ (fun z ↦ q z v' * Θ z v') x h ∂ν := by
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le hU hqΘ_meas hqΘ_int hF'_meas hb hb_int
    (hdiff.mono fun v' hv' y hy ↦ (hv' y hy).hasFDerivAt)
  have hF'_int := hb_int.mono' hF'_meas (hb.mono fun _ hv' ↦ hv' x (mem_of_mem_nhds hU))
  exact ⟨hd.differentiableAt, fun h ↦ by
    rw [hd.fderiv, ContinuousLinearMap.integral_apply hF'_int h]⟩
/-- **Spatial gradient of kinetic PDE**: differentiating `A* Θ(y, v) = -1` at `x` along `h`
yields `D²_x Θ(x, v)(v, h) - μ D_x Θ(x, v)(h) + μ D_x(∫ q Θ)(x)(h) = 0`. -/
theorem fderiv_rankOne_kinetic_eq_zero {ν : Measure E} (μ : ℝ) {K : E → E → E → ℝ}
    {q : E → E → ℝ} (hK : ∀ y v v', K y v v' = q y v) {Θ : E → E → ℝ} {x v : E} {U : Set E}
    (hU : U ∈ 𝓝 x) (hpde : ∀ y ∈ U, backwardTransportGen ν μ K Θ y v = -1)
    (hΘ_c2 : ContDiffAt ℝ 2 (fun y ↦ Θ y v) x)
    (hqΘ_diff : DifferentiableAt ℝ (fun y ↦ ∫ v', q y v' * Θ y v' ∂ν) x) (h : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) x v h - μ * fderiv ℝ (fun y ↦ Θ y v) x h +
      μ * fderiv ℝ (fun y ↦ ∫ v', q y v' * Θ y v' ∂ν) x h = 0 := by
  let F : E → ℝ := fun y ↦ ∫ v', q y v' * Θ y v' ∂ν
  have hev : (fun _ : E ↦ (-1 : ℝ)) =ᶠ[𝓝 x]
      ((fun y ↦ fderiv ℝ (fun z ↦ Θ z v) y v) - (fun y ↦ μ * Θ y v)) +
        (fun y ↦ μ * F y) :=
    eventually_of_mem hU fun y hy ↦ by
      simp only [Pi.add_apply, Pi.sub_apply, F]
      rw [← backwardTransportGen_rankOne_eq_sub_add ν μ hK Θ y v, hpde y hy]
  have hd1 : HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ Θ z v) y v)
      ((fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) x).flip v) x :=
    hΘ_c2.hasFDerivAt_fderiv_apply le_rfl v
  have hd2 : HasFDerivAt (fun y ↦ μ * Θ y v) (μ • fderiv ℝ (fun y ↦ Θ y v) x) x :=
    (hΘ_c2.differentiableAt (by norm_num)).hasFDerivAt.const_mul μ
  have hd3 : HasFDerivAt (fun y ↦ μ * F y) (μ • fderiv ℝ F x) x :=
    hqΘ_diff.hasFDerivAt.const_mul μ
  have hfd := (((hd1.sub hd2).add hd3).congr_of_eventuallyEq hev).fderiv
  rw [fderiv_const_apply] at hfd
  have hval := congrArg (fun L : E →L[ℝ] ℝ ↦ L h) hfd.symm
  simp only [zero_apply, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul] at hval
  rw [(hΘ_c2.isSymmSndFDerivAt (by norm_num)).eq] at hval
  exact hval
/-- **Second velocity-integrated identity**: multiplying the differentiated kinetic PDE (at `h = v`)
by `q(x, v)` and integrating over `V` kills the spatial integral derivative by `q`-evenness and
yields `∫_V q(x, v) (v · ∇_x Θ(x, v)) dν = μ⁻¹ ∫_V q(x, v) (v ⊗ v : ∇ ⊗ ∇) Θ(x, v) dν`. -/
theorem integral_mul_fderiv_eq_inv_mul_hessian [MeasurableNeg E] {ν : Measure E}
    (hν_symm : Measure.map (fun v : E ↦ -v) ν = ν) {μ : ℝ} (hμ : μ ≠ 0) {K : E → E → E → ℝ}
    {q : E → E → ℝ} (hK : ∀ y v v', K y v v' = q y v) {x : E} (hq_even : ∀ v, q x (-v) = q x v)
    (hqv_int : Integrable (fun v ↦ q x v • v) ν) {Θ : E → E → ℝ} {U : Set E} (hU : U ∈ 𝓝 x)
    (hpde : ∀ y ∈ U, ∀ v, backwardTransportGen ν μ K Θ y v = -1)
    (hΘ_c2 : ∀ v, ContDiffAt ℝ 2 (fun y ↦ Θ y v) x)
    (hqΘ_diff : DifferentiableAt ℝ (fun y ↦ ∫ v', q y v' * Θ y v' ∂ν) x)
    (hqdΘ_int : Integrable (fun v ↦ q x v * fderiv ℝ (fun y ↦ Θ y v) x v) ν) :
    ∫ v, q x v * fderiv ℝ (fun y ↦ Θ y v) x v ∂ν =
      μ⁻¹ * ∫ v, q x v * fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) x v v ∂ν := by
  let L : E →L[ℝ] ℝ := fderiv ℝ (fun y ↦ ∫ v', q y v' * Θ y v' ∂ν) x
  have h3 : ∀ v, q x v * fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) x v v -
      μ * (q x v * fderiv ℝ (fun y ↦ Θ y v) x v) + μ * (q x v * L v) = 0 := fun v ↦ by
    have h := fderiv_rankOne_kinetic_eq_zero μ hK hU (fun y hy ↦ hpde y hy v) (hΘ_c2 v) hqΘ_diff v
    linear_combination q x v * h
  have hL_int : Integrable (fun v ↦ μ * (q x v * L v)) ν :=
    ((L.integrable_comp hqv_int).congr (ae_of_all _ fun v ↦ by simp)).const_mul μ
  have h2_int : Integrable (fun v ↦ (-μ) * (q x v * fderiv ℝ (fun y ↦ Θ y v) x v)) ν :=
    hqdΘ_int.const_mul (-μ)
  have h1_int : Integrable (fun v ↦ q x v * fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) x v v) ν :=
    (h2_int.neg.sub hL_int).congr (ae_of_all _ fun v ↦ by
      simp only [Pi.sub_apply, Pi.neg_apply]
      linear_combination -(h3 v))
  have hL_zero : ∫ v, μ * (q x v * L v) ∂ν = 0 := by
    rw [integral_const_mul, integral_linearMap_mul_eq_zero_of_symm hν_symm hq_even hqv_int L,
      mul_zero]
  have hint := congrArg (fun f : E → ℝ ↦ ∫ v, f v ∂ν) (funext fun v ↦ show
      q x v * fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) x v v +
        ((-μ) * (q x v * fderiv ℝ (fun y ↦ Θ y v) x v) + μ * (q x v * L v)) = 0 by
      linear_combination h3 v)
  rw [integral_add3 h1_int h2_int hL_int, integral_const_mul, hL_zero, add_zero, integral_zero]
    at hint
  have hmul : μ * ∫ v, q x v * fderiv ℝ (fun y ↦ Θ y v) x v ∂ν =
      ∫ v, q x v * fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) x v v ∂ν := by linarith
  rw [← hmul, inv_mul_cancel_left₀ hμ]

/-- **Anisotropic MFPT equation via direct kinetic route**: combining the first and second
velocity-integrated identities yields `μ⁻¹ ∫_V q(x, v) (v ⊗ v : ∇ ⊗ ∇) Θ(x, v) dν = -1`. -/
theorem anisotropicMFPT_of_kinetic_eq_neg_one [MeasurableNeg E] {ν : Measure E}
    (hν_symm : Measure.map (fun v : E ↦ -v) ν = ν) {μ : ℝ} (hμ : μ ≠ 0) {K : E → E → E → ℝ}
    {q : E → E → ℝ} (hK : ∀ y v v', K y v v' = q y v) {x : E} (hq_even : ∀ v, q x (-v) = q x v)
    (hq_int : Integrable (q x) ν) (hq_unit : ∫ v, q x v ∂ν = 1)
    (hqv_int : Integrable (fun v ↦ q x v • v) ν) {Θ : E → E → ℝ} {U : Set E} (hU : U ∈ 𝓝 x)
    (hpde : ∀ y ∈ U, ∀ v, backwardTransportGen ν μ K Θ y v = -1)
    (hΘ_c2 : ∀ v, ContDiffAt ℝ 2 (fun y ↦ Θ y v) x)
    (hqΘ_int : Integrable (fun v ↦ q x v * Θ x v) ν)
    (hqΘ_diff : DifferentiableAt ℝ (fun y ↦ ∫ v', q y v' * Θ y v' ∂ν) x) :
    μ⁻¹ * ∫ v, q x v * fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) x v v ∂ν = -1 := by
  have hxU := mem_of_mem_nhds hU
  have hturn_int : Integrable (fun v ↦ q x v * rankOneTurnAdjoint ν μ (q x) (Θ x) v) ν :=
    integrable_mul_rankOneTurnAdjoint μ hq_int hqΘ_int
  have hqdΘ_int : Integrable (fun v ↦ q x v * fderiv ℝ (fun y ↦ Θ y v) x v) ν :=
    (hq_int.neg.sub hturn_int).congr (ae_of_all _ fun v ↦ by
      have hp := hpde x hxU v
      rw [backwardTransportGen_rankOne_eq ν μ hK] at hp
      simp only [Pi.sub_apply, Pi.neg_apply]
      linear_combination -q x v * hp)
  have h2 := integral_mul_fderiv_eq_neg_one_of_rankOne_kinetic μ hK hq_int hq_unit hqΘ_int
    (hpde x hxU)
  have h4 := integral_mul_fderiv_eq_inv_mul_hessian hν_symm hμ hK hq_even hqv_int hU hpde
    hΘ_c2 hqΘ_diff hqdΘ_int
  exact h4.symm.trans h2
end GeneralSpace

section MomentContraction
variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin n)

/-- **Second-moment contraction rewrite**: for a `v`-independent function `T : Euc → ℝ`,
`μ⁻¹ ∫_V q(x, v) (v ⊗ v : ∇ ⊗ ∇) T(x) dν` equals `doubleContractionHessian` against the
`q`-weighted second-moment matrix `μ⁻¹ • Matrix.of fun i j ↦ ∫_V v_i v_j q(x, v) dν`. -/
theorem inv_mul_integral_hessian_eq_doubleContraction {ν : Measure Euc} (μ : ℝ) (q : Euc → Euc → ℝ)
    (T : Euc → ℝ) (x : Euc)
    (hint : ∀ i j : Fin n, Integrable (fun v : Euc ↦ v i * v j * q x v) ν) :
    μ⁻¹ * ∫ v, q x v * fderiv ℝ (fderiv ℝ T) x v v ∂ν =
      doubleContractionHessian (μ⁻¹ • Matrix.of fun i j ↦ ∫ v, v i * v j * q x v ∂ν) T x := by
  rw [integral_mul_hessian_eq_doubleContraction T x hint, doubleContractionHessian_smul]

/-- In 2D, any `C²` velocity-independent MFPT `T` satisfying the anisotropic MFPT equation solves
`IsAnisotropicMFPTSolOn` for the `q`-weighted diffusion tensor
`𝔻(x) = μ⁻¹ • (∫_V (v ⊗ v) q(x, v) dν)`. -/
theorem isAnisotropicMFPTSolOn_qSecondMoment {ν : Measure (EuclideanSpace ℝ (Fin 2))} (μ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {T : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hT_c2 : ∀ x ∈ Ω, ContDiffAt ℝ 2 T x)
    (hint : ∀ x ∈ Ω, ∀ i j : Fin 2,
      Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i * v j * q x v) ν)
    (heq : ∀ x ∈ Ω, μ⁻¹ * ∫ v, q x v * fderiv ℝ (fderiv ℝ T) x v v ∂ν = -1) :
    IsAnisotropicMFPTSolOn
      (fun x ↦ μ⁻¹ • Matrix.of fun i j : Fin 2 ↦ ∫ v, v i * v j * q x v ∂ν) Ω T := by
  rw [isAnisotropicMFPTSolOn_iff]
  refine ⟨hT_c2, fun x hx ↦ ?_⟩
  rw [← doubleContractionHessian_eq_anisotropicMFPTOp,
    ← inv_mul_integral_hessian_eq_doubleContraction μ q T x (hint x hx)]
  exact heq x hx
end MomentContraction
end DirectKinetic

/-! ### 4. `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` -/
section Witnesses
local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

private lemma integrable_fourDirac {F : Type*} [NormedAddCommGroup F] (a b c d : Euc2)
    (f : Euc2 → F) :
    Integrable f (Measure.dirac a + Measure.dirac b + Measure.dirac c + Measure.dirac d) :=
  (((integrable_dirac (hfa := eNorm_lt_top)).add_measure
    (integrable_dirac (hfa := eNorm_lt_top))).add_measure
    (integrable_dirac (hfa := eNorm_lt_top))).add_measure
    (integrable_dirac (hfa := eNorm_lt_top))

private lemma integral_fourDirac (a b c d : Euc2) (f : Euc2 → ℝ) :
    ∫ v, f v ∂(Measure.dirac a + Measure.dirac b + Measure.dirac c + Measure.dirac d) =
      f a + f b + f c + f d := by
  have hi : ∀ u : Euc2, Integrable f (Measure.dirac u) := fun _ ↦
    integrable_dirac (hfa := eNorm_lt_top)
  rw [integral_add_measure (((hi a).add_measure (hi b)).add_measure (hi c)) (hi d),
    integral_add_measure ((hi a).add_measure (hi b)) (hi c), integral_add_measure (hi a) (hi b)]
  simp only [integral_dirac]

private lemma integrable_prod_fourDirac (a b c d : Euc2) {f : ℝ × Euc2 → ℝ}
    (hf : ∀ v, IntegrableOn (fun t ↦ f (t, v)) (Ioi (0 : ℝ))) :
    Integrable f ((volume.restrict (Ioi (0 : ℝ))).prod
      (Measure.dirac a + Measure.dirac b + Measure.dirac c + Measure.dirac d)) := by
  have hpt : ∀ u : Euc2, Integrable f ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac u)) :=
    fun u ↦ by
      rw [Measure.prod_dirac]
      exact (measurableEmbedding_prod_mk_right u).integrable_map_iff.mpr (hf u)
  simp only [Measure.prod_add, integrable_add_measure]; exact ⟨⟨⟨hpt a, hpt b⟩, hpt c⟩, hpt d⟩

private lemma ae_fourDirac (a b c d : Euc2) {P : Euc2 → Prop}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) :
    ∀ᵐ v ∂(Measure.dirac a + Measure.dirac b + Measure.dirac c + Measure.dirac d), P v := by
  simp only [ae_iff, FunLike.coe_add, Pi.add_apply]; simp [ha, hb, hc, hd]

private lemma map_neg_fourDirac (e0 e1 : Euc2) :
    Measure.map (fun v : Euc2 ↦ -v)
      (Measure.dirac (-e0) + Measure.dirac e0 + Measure.dirac (-e1) + Measure.dirac e1) =
      Measure.dirac (-e0) + Measure.dirac e0 + Measure.dirac (-e1) + Measure.dirac e1 := by
  simp only [Measure.map_add _ _ measurable_neg, Measure.map_dirac' measurable_neg, neg_neg]
  ac_rfl

private lemma fourDirac_real_univ (a b c d : Euc2) :
    (Measure.dirac a + Measure.dirac b + Measure.dirac c + Measure.dirac d).real Set.univ = 4 := by
  simp only [Measure.real, FunLike.coe_add, Pi.add_apply, Measure.dirac_apply_of_mem (mem_univ _)]
  norm_num [ENNReal.one_ne_top]

private lemma single2_vals (e0 e1 : Euc2) (he0 : e0 = EuclideanSpace.single 0 1)
    (he1 : e1 = EuclideanSpace.single 1 1) :
    e0 0 = 1 ∧ e0 1 = 0 ∧ (-e0) 0 = -1 ∧ (-e0) 1 = 0 ∧
    e1 0 = 0 ∧ e1 1 = 1 ∧ (-e1) 0 = 0 ∧ (-e1) 1 = -1 := by subst he0 he1; simp

/-- **Strict non-overlap witness on `EuclideanSpace ℝ (Fin 2)`**: the weighted four-velocity
measure on `±e₀, ±e₁` with non-uniform even density `q _ v = (1 + 2 * v 0 ^ 2) / 8` satisfies
`IsAnisotropicTurnKernel`, fails `IsDiffusiveTurnKernel`, and gives `∫ K*(0, v, e₀) dν = 3/2 ≠ 1`.
-/
theorem anisotropicMFPT_nonUniform_kernel_witness :
    let e0 : Euc2 := EuclideanSpace.single 0 1
    let e1 : Euc2 := EuclideanSpace.single 1 1
    let ν : Measure Euc2 :=
      Measure.dirac (-e0) + Measure.dirac e0 + Measure.dirac (-e1) + Measure.dirac e1
    let q : Euc2 → Euc2 → ℝ := fun _ v ↦ (1 + 2 * v 0 ^ 2) / 8
    let K : Euc2 → Euc2 → Euc2 → ℝ := fun x v _ ↦ q x v
    Nontrivial Euc2 ∧
    IsAnisotropicTurnKernel ν K q ∧
    ¬ IsDiffusiveTurnKernel ν K ∧
    ∫ v, adjointTurnKernel K 0 v e0 ∂ν = 3 / 2 ∧
    ∫ v, adjointTurnKernel K 0 v e0 ∂ν ≠ 1 := by
  intro e0 e1 ν q K
  have hvals := single2_vals e0 e1 rfl rfl
  have hfin : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  have hq_nonneg : ∀ x v, 0 ≤ q x v := fun _ v ↦ by positivity
  have hq_unit : ∀ x, ∫ v, q x v ∂ν = 1 := fun _ ↦ by
    dsimp only [ν]; rw [integral_fourDirac]; norm_num [q, hvals]
  have hA : IsAnisotropicTurnKernel ν K q :=
    isAnisotropicTurnKernel_of_rankOne (fun _ _ _ ↦ rfl) hq_nonneg
      (fun _ ↦ integrable_fourDirac _ _ _ _ _) hq_unit (fun _ v ↦ by simp [q])
  have hnotD : ¬ IsDiffusiveTurnKernel ν K :=
    not_isDiffusiveTurnKernel_of_isAnisotropic_ne_const
      (by dsimp only [ν]; rw [fourDirac_real_univ]; norm_num) hA ⟨0, e0, by
        dsimp only [ν]; rw [fourDirac_real_univ]; norm_num [q, hvals]⟩
  have hadj : ∫ v, adjointTurnKernel K 0 v e0 ∂ν = 3 / 2 := by
    rw [integral_adjointTurnKernel_rankOne_eq ν (q := q) (fun _ _ _ ↦ rfl),
      show ν.real Set.univ = 4 from fourDirac_real_univ _ _ _ _]
    norm_num [q, hvals]
  exact ⟨inferInstance, hA, hnotD, hadj, by rw [hadj]; norm_num⟩

private lemma exp_mul_hasDerivAt (c k t : ℝ) :
    HasDerivAt (fun τ ↦ c * Real.exp (-k * τ)) (-k * c * Real.exp (-k * t)) t :=
  ((((hasDerivAt_id' t).const_mul (-k)).exp).const_mul c).congr_deriv (by ring)

private lemma trigMode_contDiff (k A B : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × Euc2 ↦ A * Real.cos (k * p.2 0) + B * Real.sin (k * p.2 0)) := by
  let p0 : ℝ × Euc2 →L[ℝ] ℝ := (EuclideanSpace.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ Euc2)
  exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul p0.contDiff))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul p0.contDiff)))

private lemma trigMode_x_contDiff (k A B : ℝ) :
    ContDiff ℝ 2 (fun y : Euc2 ↦ A * Real.cos (k * y 0) + B * Real.sin (k * y 0)) := by
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul p0.contDiff))).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul p0.contDiff)))

private lemma trigMode_fderiv_eq (k A B : ℝ) (x : Euc2) :
    fderiv ℝ (fun y : Euc2 ↦ A * Real.cos (k * y 0) + B * Real.sin (k * y 0)) x =
      (k * (-A * Real.sin (k * x 0) + B * Real.cos (k * x 0))) •
        (EuclideanSpace.proj (𝕜 := ℝ) 0) := by
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp0 : HasFDerivAt (fun y : Euc2 ↦ k * y 0) (k • p0) x := p0.hasFDerivAt.const_mul k
  have hadd := ((hp0.cos).const_mul A).add ((hp0.sin).const_mul B)
  have heq : (fun y : Euc2 ↦ A * Real.cos (k * y 0) + B * Real.sin (k * y 0)) =
      (fun y : Euc2 ↦ A * Real.cos (k * y 0)) + fun y : Euc2 ↦ B * Real.sin (k * y 0) := rfl
  rw [heq, hadd.fderiv]
  ext v; simp [p0]; ring

private lemma trigMode_fderiv_apply (k A B : ℝ) (x v : Euc2) :
    fderiv ℝ (fun y : Euc2 ↦ A * Real.cos (k * y 0) + B * Real.sin (k * y 0)) x v =
      v 0 * k * (-A * Real.sin (k * x 0) + B * Real.cos (k * x 0)) := by
  rw [trigMode_fderiv_eq k A B x]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change (k * (-A * Real.sin (k * x 0) + B * Real.cos (k * x 0))) * v 0 = _
  ring

private lemma trigMode_fderiv_fderiv_eq (k A B : ℝ) (x : Euc2) :
    fderiv ℝ (fderiv ℝ (fun y : Euc2 ↦ A * Real.cos (k * y 0) + B * Real.sin (k * y 0))) x =
      (-(k ^ 2 * (A * Real.cos (k * x 0) + B * Real.sin (k * x 0))) •
        (EuclideanSpace.proj (𝕜 := ℝ) 0)).smulRight (EuclideanSpace.proj (𝕜 := ℝ) 0) := by
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hev : fderiv ℝ (fun y : Euc2 ↦ A * Real.cos (k * y 0) + B * Real.sin (k * y 0)) =
      fun y ↦ (k * ((fun z : Euc2 ↦ -A * Real.sin (k * z 0)) +
        fun z : Euc2 ↦ B * Real.cos (k * z 0)) y) • p0 :=
    funext fun y ↦ trigMode_fderiv_eq k A B y
  have hp0 : HasFDerivAt (fun y : Euc2 ↦ k * y 0) (k • p0) x := p0.hasFDerivAt.const_mul k
  have hsm := ((((hp0.sin).const_mul (-A)).add ((hp0.cos).const_mul B)).const_mul k).smul_const p0
  rw [hev, hsm.fderiv]
  ext u v; simp [p0]; ring

private def twE0 : Euc2 := EuclideanSpace.single 0 1
private def twE1 : Euc2 := EuclideanSpace.single 1 1
private def twNu : Measure Euc2 :=
  Measure.dirac (-twE0) + Measure.dirac twE0 + Measure.dirac (-twE1) + Measure.dirac twE1
private instance instIsFiniteMeasureTwNu : IsFiniteMeasure twNu := by
  dsimp only [twNu]; infer_instance
private def twQ (_ : Euc2) (v : Euc2) : ℝ := (1 + 2 * v 0 ^ 2) / 8
private def twK (x v _ : Euc2) : ℝ := twQ x v
private def twA1 (v : Euc2) : ℝ := (8 / 5) / (1 + v 0 ^ 2)
private def twB1 (v : Euc2) : ℝ := -v 0 * twA1 v
private def twA2 (v : Euc2) : ℝ := (5 / 2) / (1 + 4 * v 0 ^ 2)
private def twB2 (v : Euc2) : ℝ := -2 * v 0 * twA2 v
private def twPsi1 (x v : Euc2) : ℝ := twA1 v * Real.cos (25 * x 0) + twB1 v * Real.sin (25 * x 0)
private def twPsi2 (x v : Euc2) : ℝ := twA2 v * Real.cos (32 * x 0) + twB2 v * Real.sin (32 * x 0)
private def twS (x v : Euc2) (t : ℝ) : ℝ :=
  (8 / 3 : ℝ) * Real.exp (-15 * t) * twPsi1 x v - (5 / 3 : ℝ) * Real.exp (-24 * t) * twPsi2 x v

private lemma abs_trig_le {a b A B θ : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |a * Real.cos θ + b * Real.sin θ| ≤ A + B ∧
    |(-a) * Real.sin θ + b * Real.cos θ| ≤ A + B := by
  constructor <;> refine (abs_add_le _ _).trans ?_ <;> rw [abs_mul, abs_mul]
  · exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)).trans ha)
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)).trans hb)
  · rw [abs_neg]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ)).trans ha)
      ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)).trans hb)

private lemma tw_bounds (y v : Euc2) :
    |twPsi1 y v| ≤ 12 / 5 ∧ |twPsi2 y v| ≤ 15 / 4 ∧
    |(-twA1 v) * Real.sin (25 * y 0) + twB1 v * Real.cos (25 * y 0)| ≤ 12 / 5 ∧
    |(-twA2 v) * Real.sin (32 * y 0) + twB2 v * Real.cos (32 * y 0)| ≤ 15 / 4 := by
  have hA1 : |twA1 v| ≤ 8 / 5 := by
    rw [twA1, abs_div, abs_of_pos (by norm_num), abs_of_pos (by positivity : 0 < 1 + v 0 ^ 2)]
    exact div_le_self (by norm_num) (by linarith [sq_nonneg (v 0)])
  have hB1 : |twB1 v| ≤ 4 / 5 := by
    rw [twB1, twA1, show -v 0 * ((8 / 5) / (1 + v 0 ^ 2)) =
      (4 / 5) * ((-2 * v 0) / (1 + v 0 ^ 2)) by ring, abs_mul, abs_of_pos (by norm_num), abs_div,
      abs_of_pos (by positivity : 0 < 1 + v 0 ^ 2), abs_mul, abs_neg, abs_of_pos two_pos]
    have hle : 2 * |v 0| ≤ 1 + v 0 ^ 2 := by
      have := sq_nonneg (|v 0| - 1); rw [sub_sq, sq_abs (v 0)] at this; linarith
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr hle)
  have hA2 : |twA2 v| ≤ 5 / 2 := by
    rw [twA2, abs_div, abs_of_pos (by norm_num), abs_of_pos (by positivity : 0 < 1 + 4 * v 0 ^ 2)]
    exact div_le_self (by norm_num) (by linarith [sq_nonneg (v 0)])
  have hB2 : |twB2 v| ≤ 5 / 4 := by
    rw [twB2, twA2, show -2 * v 0 * ((5 / 2) / (1 + 4 * v 0 ^ 2)) =
      (5 / 4) * ((-4 * v 0) / (1 + 4 * v 0 ^ 2)) by ring, abs_mul, abs_of_pos (by norm_num),
      abs_div, abs_of_pos (by positivity : 0 < 1 + 4 * v 0 ^ 2), abs_mul, abs_neg,
      abs_of_pos (by norm_num)]
    have hle : 4 * |v 0| ≤ 1 + 4 * v 0 ^ 2 := by
      have := sq_nonneg (2 * |v 0| - 1); rw [sub_sq, mul_pow, sq_abs (v 0)] at this; linarith
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr hle)
  obtain ⟨c1, s1⟩ := abs_trig_le (θ := 25 * y 0) hA1 hB1
  obtain ⟨c2, s2⟩ := abs_trig_le (θ := 32 * y 0) hA2 hB2
  rw [twPsi1, twPsi2]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma tw_psi_avg (x : Euc2) :
    (∫ v, twQ x v * twPsi1 x v ∂twNu = Real.cos (25 * x 0)) ∧
    (∫ v, twQ x v * twPsi2 x v ∂twNu = Real.cos (32 * x 0)) := by
  have hv := single2_vals twE0 twE1 rfl rfl
  rw [twNu, integral_fourDirac, integral_fourDirac]
  constructor <;> · norm_num [twQ, twPsi1, twPsi2, twA1, twB1, twA2, twB2, hv]; ring

private lemma tw_hasDerivAt (y v : Euc2) (t : ℝ) :
    HasDerivAt (twS y v) ((8 / 3 : ℝ) * (-15 * Real.exp (-15 * t)) * twPsi1 y v -
      (5 / 3 : ℝ) * (-24 * Real.exp (-24 * t)) * twPsi2 y v) t := by
  have hd1 := (exp_mul_hasDerivAt (8 / 3) 15 t).mul_const (twPsi1 y v)
  have hd2 := (exp_mul_hasDerivAt (5 / 3) 24 t).mul_const (twPsi2 y v)
  exact (hd1.sub hd2).congr_deriv (by ring)

private lemma tw_fderiv_eq (x v : Euc2) (t : ℝ) :
    fderiv ℝ (fun y ↦ twS y v t) x =
      ((8 / 3 : ℝ) * Real.exp (-15 * t)) • fderiv ℝ (fun y ↦ twPsi1 y v) x -
        ((5 / 3 : ℝ) * Real.exp (-24 * t)) • fderiv ℝ (fun y ↦ twPsi2 y v) x := by
  have h1 := ((trigMode_x_contDiff 25 (twA1 v) (twB1 v)).differentiable
    (by norm_num) x).hasFDerivAt.const_mul ((8 / 3 : ℝ) * Real.exp (-15 * t))
  have h2 := ((trigMode_x_contDiff 32 (twA2 v) (twB2 v)).differentiable
    (by norm_num) x).hasFDerivAt.const_mul ((5 / 3 : ℝ) * Real.exp (-24 * t))
  exact (h1.sub h2).fderiv

private lemma tw_hess_eq (x v : Euc2) (t : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y ↦ twS y v t)) x =
      ((8 / 3 : ℝ) * Real.exp (-15 * t)) • fderiv ℝ (fderiv ℝ (fun y ↦ twPsi1 y v)) x -
        ((5 / 3 : ℝ) * Real.exp (-24 * t)) • fderiv ℝ (fderiv ℝ (fun y ↦ twPsi2 y v)) x := by
  have hev : fderiv ℝ (fun y ↦ twS y v t) = fun y ↦
      ((8 / 3 : ℝ) * Real.exp (-15 * t)) • fderiv ℝ (fun z ↦ twPsi1 z v) y -
        ((5 / 3 : ℝ) * Real.exp (-24 * t)) • fderiv ℝ (fun z ↦ twPsi2 z v) y :=
    funext fun y ↦ tw_fderiv_eq y v t
  have h1 := ((trigMode_x_contDiff 25 (twA1 v) (twB1 v)).contDiffAt (x := x) |>.hasFDerivAt_fderiv
    le_rfl).const_smul ((8 / 3 : ℝ) * Real.exp (-15 * t))
  have h2 := ((trigMode_x_contDiff 32 (twA2 v) (twB2 v)).contDiffAt (x := x) |>.hasFDerivAt_fderiv
    le_rfl).const_smul ((5 / 3 : ℝ) * Real.exp (-24 * t))
  rw [hev]; exact (h1.sub h2).fderiv

private lemma tw_norm_bounds (y v : Euc2) (t : ℝ) :
    ‖fderiv ℝ (fun z ↦ twS z v t) y‖ ≤ 160 * Real.exp (-15 * t) + 200 * Real.exp (-24 * t) ∧
    ‖fderiv ℝ (fderiv ℝ (fun z ↦ twS z v t)) y‖ ≤
      4000 * Real.exp (-15 * t) + 6400 * Real.exp (-24 * t) := by
  obtain ⟨h1, h2, h3, h4⟩ := tw_bounds y v
  constructor
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [tw_fderiv_eq y v t]
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [twPsi1, twPsi2, trigMode_fderiv_apply]
    have hw0 : |w 0| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w 0
    have ha : |(8 / 3 : ℝ) * Real.exp (-15 * t) *
        (w 0 * 25 * (-twA1 v * Real.sin (25 * y 0) + twB1 v * Real.cos (25 * y 0)))| ≤
        160 * Real.exp (-15 * t) * ‖w‖ := by
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 25), abs_of_pos (Real.exp_pos _)]
      nlinarith [mul_le_mul hw0 h3 (abs_nonneg _) (norm_nonneg w), Real.exp_pos (-15 * t)]
    have hb : |(5 / 3 : ℝ) * Real.exp (-24 * t) *
        (w 0 * 32 * (-twA2 v * Real.sin (32 * y 0) + twB2 v * Real.cos (32 * y 0)))| ≤
        200 * Real.exp (-24 * t) * ‖w‖ := by
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 32), abs_of_pos (Real.exp_pos _)]
      nlinarith [mul_le_mul hw0 h4 (abs_nonneg _) (norm_nonneg w), Real.exp_pos (-24 * t)]
    rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith)
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w1 ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w2 ↦ ?_
    rw [tw_hess_eq y v t]
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [twPsi1, twPsi2, trigMode_fderiv_fderiv_eq, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, PiLp.proj_apply]
    have hw1 : |w1 0| ≤ ‖w1‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w1 0
    have hw2 : |w2 0| ≤ ‖w2‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w2 0
    have h1' : |twA1 v * Real.cos (25 * y 0) + twB1 v * Real.sin (25 * y 0)| ≤ 12 / 5 := h1
    have h2' : |twA2 v * Real.cos (32 * y 0) + twB2 v * Real.sin (32 * y 0)| ≤ 15 / 4 := h2
    have hw12 : |w1 0| * |w2 0| ≤ ‖w1‖ * ‖w2‖ :=
      mul_le_mul hw1 hw2 (abs_nonneg _) (norm_nonneg w1)
    have ha : |(8 / 3 : ℝ) * Real.exp (-15 * t) * (-(25 ^ 2 *
        (twA1 v * Real.cos (25 * y 0) + twB1 v * Real.sin (25 * y 0))) * w1 0 * w2 0)| ≤
        4000 * Real.exp (-15 * t) * ‖w1‖ * ‖w2‖ := by
      simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 25 ^ 2), abs_of_pos (Real.exp_pos _)]
      have hm := mul_le_mul h1' hw12 (by positivity) (by norm_num)
      have hm2 := mul_le_mul_of_nonneg_left hm
        (by positivity : 0 ≤ (8 / 3 : ℝ) * Real.exp (-15 * t) * 25 ^ 2)
      nlinarith
    have hb : |(5 / 3 : ℝ) * Real.exp (-24 * t) * (-(32 ^ 2 *
        (twA2 v * Real.cos (32 * y 0) + twB2 v * Real.sin (32 * y 0))) * w1 0 * w2 0)| ≤
        6400 * Real.exp (-24 * t) * ‖w1‖ * ‖w2‖ := by
      simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 32 ^ 2), abs_of_pos (Real.exp_pos _)]
      have hm := mul_le_mul h2' hw12 (by positivity) (by norm_num)
      have hm2 := mul_le_mul_of_nonneg_left hm
        (by positivity : 0 ≤ (5 / 3 : ℝ) * Real.exp (-24 * t) * 32 ^ 2)
      nlinarith
    rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (by linarith)

private lemma tw_int (f : Euc2 → ℝ) : Integrable f twNu := by
  rw [twNu]; exact integrable_fourDirac _ _ _ _ f

private lemma tw_q_s_avg (y : Euc2) (t : ℝ) :
    ∫ v', twQ y v' * twS y v' t ∂twNu =
      (8 / 3 : ℝ) * Real.exp (-15 * t) * Real.cos (25 * y 0) -
        (5 / 3 : ℝ) * Real.exp (-24 * t) * Real.cos (32 * y 0) := by
  have hrew : (fun v' ↦ twQ y v' * twS y v' t) = fun v' ↦
      ((8 / 3 : ℝ) * Real.exp (-15 * t)) * (twQ y v' * twPsi1 y v') -
        ((5 / 3 : ℝ) * Real.exp (-24 * t)) * (twQ y v' * twPsi2 y v') := funext fun v' ↦ by
    rw [twS]; ring
  rw [hrew, integral_sub ((tw_int _).const_mul _) ((tw_int _).const_mul _),
    integral_const_mul, integral_const_mul, (tw_psi_avg y).1, (tw_psi_avg y).2]

private lemma tw_hpde (y v : Euc2) (t : ℝ) :
    deriv (twS y v) t = backwardTransportGen twNu 40 twK (fun z w ↦ twS z w t) y v := by
  rw [(tw_hasDerivAt y v t).deriv, backwardTransportGen_rankOne_eq_sub_add twNu 40 (K := twK)
    (q := twQ) (fun _ _ _ ↦ rfl), tw_fderiv_eq y v t]
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    tw_q_s_avg y t]
  simp_rw [twPsi1, twPsi2, trigMode_fderiv_apply]
  rw [twS, twPsi1, twPsi2, twB1, twB2, twA1, twA2]
  have hpos1 : (1 + v 0 ^ 2 : ℝ) ≠ 0 := by positivity
  have hpos2 : (1 + 4 * v 0 ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hpos1, hpos2]; ring

private lemma tw_contDiff (v : Euc2) : ContDiff ℝ 2 (fun p : ℝ × Euc2 ↦ twS p.2 v p.1) := by
  have he15 : ContDiff ℝ 2 (fun p : ℝ × Euc2 ↦ (8 / 3 : ℝ) * Real.exp (-15 * p.1)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))
  have he24 : ContDiff ℝ 2 (fun p : ℝ × Euc2 ↦ (5 / 3 : ℝ) * Real.exp (-24 * p.1)) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))
  exact (he15.mul (trigMode_contDiff 25 (twA1 v) (twB1 v))).sub
    (he24.mul (trigMode_contDiff 32 (twA2 v) (twB2 v)))

private lemma tw_hcons (t : ℝ) :
    deriv (qWeightedSurvival twNu twQ twS 0) t - qWeightedGradFlux twNu twQ twS 0 t = 0 := by
  have hv := single2_vals twE0 twE1 rfl rfl
  have hq_unit : ∀ x, ∫ v, twQ x v ∂twNu = 1 := fun _ ↦ by
    rw [twNu, integral_fourDirac]; norm_num [twQ, hv]
  refine deriv_qWeightedSurvival_sub_qWeightedGradFlux_eq_zero 40 (K := twK) (q := twQ)
    (fun _ _ _ ↦ rfl) (fun _ ↦ tw_int _) hq_unit
    (Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1)) (fun v ↦ tw_hpde 0 v t)
    (Eventually.of_forall fun _ ↦ (tw_int _).aestronglyMeasurable) (tw_int _)
    (tw_int _).aestronglyMeasurable
    (b_t := fun v ↦ |twQ 0 v| * (96 * Real.exp (-15 * (t - 1)) + 150 * Real.exp (-24 * (t - 1))))
    (tw_int _) (ae_of_all _ fun v τ hτ ↦ ?_)
    (ae_of_all _ fun v τ _ ↦ (tw_hasDerivAt 0 v τ).differentiableAt)
  rw [(tw_hasDerivAt 0 v τ).deriv, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨hb1, hb2, _, _⟩ := tw_bounds 0 v
  have h1 := abs_sub ((8 / 3 : ℝ) * (-15 * Real.exp (-15 * τ)) * twPsi1 0 v)
    ((5 / 3 : ℝ) * (-24 * Real.exp (-24 * τ)) * twPsi2 0 v)
  simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3),
    abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3),
    abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_pos (Real.exp_pos _)] at h1
  have he1 := Real.exp_le_exp.mpr (by linarith [hτ.1] : -15 * τ ≤ -15 * (t - 1))
  have he2 := Real.exp_le_exp.mpr (by linarith [hτ.1] : -24 * τ ≤ -24 * (t - 1))
  linarith [mul_le_mul he1 hb1 (abs_nonneg _) (Real.exp_pos _).le,
    mul_le_mul he2 hb2 (abs_nonneg _) (Real.exp_pos _).le]

private lemma tw_hweq (t : ℝ) :
    deriv (qWeightedGradFlux twNu twQ twS 0) t =
      (∫ v, twQ 0 v * fderiv ℝ (fderiv ℝ (fun y ↦ twS y v t)) 0 v v ∂twNu) -
        40 * qWeightedGradFlux twNu twQ twS 0 t := by
  have hν_symm : Measure.map (fun v : Euc2 ↦ -v) twNu = twNu := map_neg_fourDirac twE0 twE1
  refine deriv_qWeightedGradFlux_eq hν_symm 40 (K := twK) (q := twQ) (fun _ _ _ ↦ rfl)
    (fun _ v ↦ by simp [twQ]) univ_mem
    (Icc_mem_nhds (by linarith : t - 1 < t) (by linarith : t < t + 1))
    (by rw [twNu]; exact integrable_fourDirac _ _ _ _ _)
    (fun y _ v ↦ tw_hpde y v t) (Eventually.of_forall fun _ ↦ (tw_int _).aestronglyMeasurable)
    (tw_int _) (tw_int _).aestronglyMeasurable
    (b_t := fun v ↦ |twQ 0 v| * (‖v‖ * (2400 * Real.exp (-15 * (t - 1)) +
      4800 * Real.exp (-24 * (t - 1))))) (tw_int _) (ae_of_all _ fun v τ hτ ↦ ?_)
    (ae_of_all _ fun v τ _ ↦
      hasDerivAt_fderiv_apply_eq_fderiv_deriv_of_contDiffAt ((tw_contDiff v).contDiffAt))
    (fun v ↦ ((tw_contDiff v).comp (contDiff_const.prodMk contDiff_id)).contDiffAt) ?_
  · rw [norm_mul, Real.norm_eq_abs]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hev : (fun y ↦ deriv (twS y v) τ) =
        (fun y ↦ (8 / 3 : ℝ) * (-15 * Real.exp (-15 * τ)) * twPsi1 y v) -
          fun y ↦ (5 / 3 : ℝ) * (-24 * Real.exp (-24 * τ)) * twPsi2 y v :=
      funext fun y ↦ (tw_hasDerivAt y v τ).deriv
    have hd1 : HasFDerivAt (fun y ↦ (8 / 3 : ℝ) * (-15 * Real.exp (-15 * τ)) * twPsi1 y v)
        (((8 / 3 : ℝ) * (-15 * Real.exp (-15 * τ))) • fderiv ℝ (fun y ↦ twPsi1 y v) 0) 0 :=
      ((trigMode_x_contDiff 25 (twA1 v) (twB1 v)).differentiable
        (by norm_num) 0).hasFDerivAt.const_mul _
    have hd2 : HasFDerivAt (fun y ↦ (5 / 3 : ℝ) * (-24 * Real.exp (-24 * τ)) * twPsi2 y v)
        (((5 / 3 : ℝ) * (-24 * Real.exp (-24 * τ))) • fderiv ℝ (fun y ↦ twPsi2 y v) 0) 0 :=
      ((trigMode_x_contDiff 32 (twA2 v) (twB2 v)).differentiable
        (by norm_num) 0).hasFDerivAt.const_mul _
    rw [hev, (hd1.sub hd2).fderiv]
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [twPsi1, twPsi2, trigMode_fderiv_apply]
    obtain ⟨_, _, hp1, hp2⟩ := tw_bounds 0 v
    have hv0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    rw [Real.norm_eq_abs]
    have h1 := abs_sub
      ((8 / 3 : ℝ) * (-15 * Real.exp (-15 * τ)) * (v 0 * 25 *
        (-twA1 v * Real.sin (25 * (0 : Euc2) 0) + twB1 v * Real.cos (25 * (0 : Euc2) 0))))
      ((5 / 3 : ℝ) * (-24 * Real.exp (-24 * τ)) * (v 0 * 32 *
        (-twA2 v * Real.sin (32 * (0 : Euc2) 0) + twB2 v * Real.cos (32 * (0 : Euc2) 0))))
    have hterm1 : |(8 / 3 : ℝ) * (-15 * Real.exp (-15 * τ)) * (v 0 * 25 *
        (-twA1 v * Real.sin (25 * (0 : Euc2) 0) + twB1 v * Real.cos (25 * (0 : Euc2) 0)))| ≤
        ‖v‖ * (2400 * Real.exp (-15 * (t - 1))) := by
      simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8 / 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 15), abs_of_pos (by norm_num : (0 : ℝ) < 25),
        abs_of_pos (Real.exp_pos _)]
      have he1 := Real.exp_le_exp.mpr (by linarith [hτ.1] : -15 * τ ≤ -15 * (t - 1))
      have hm := mul_le_mul (mul_le_mul hv0 hp1 (abs_nonneg _) (norm_nonneg v)) he1
        (Real.exp_pos _).le (by positivity)
      nlinarith
    have hterm2 : |(5 / 3 : ℝ) * (-24 * Real.exp (-24 * τ)) * (v 0 * 32 *
        (-twA2 v * Real.sin (32 * (0 : Euc2) 0) + twB2 v * Real.cos (32 * (0 : Euc2) 0)))| ≤
        ‖v‖ * (4800 * Real.exp (-24 * (t - 1))) := by
      simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_pos (by norm_num : (0 : ℝ) < 32),
        abs_of_pos (Real.exp_pos _)]
      have he2 := Real.exp_le_exp.mpr (by linarith [hτ.1] : -24 * τ ≤ -24 * (t - 1))
      have hm := mul_le_mul (mul_le_mul hv0 hp2 (abs_nonneg _) (norm_nonneg v)) he2
        (Real.exp_pos _).le (by positivity)
      nlinarith
    linarith
  · rw [show (fun y ↦ ∫ v', twQ y v' * twS y v' t ∂twNu) = fun y ↦
        (8 / 3 : ℝ) * Real.exp (-15 * t) * Real.cos (25 * y 0) -
          (5 / 3 : ℝ) * Real.exp (-24 * t) * Real.cos (32 * y 0) from
        funext fun y ↦ tw_q_s_avg y t]
    have h0 : DifferentiableAt ℝ (fun y : Euc2 ↦ y 0) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
    exact ((h0.const_mul 25).cos.const_mul _).sub ((h0.const_mul 32).cos.const_mul _)

private lemma tw_survival_eq :
    qWeightedSurvival twNu twQ twS 0 = fun t ↦
      (8 / 3 : ℝ) * Real.exp (-15 * t) - (5 / 3 : ℝ) * Real.exp (-24 * t) := funext fun t ↦ by
  rw [qWeightedSurvival_apply, tw_q_s_avg 0 t]; simp

private lemma tw_gradFlux_eq :
    qWeightedGradFlux twNu twQ twS 0 = fun t ↦
      -40 * Real.exp (-15 * t) + 40 * Real.exp (-24 * t) := funext fun t ↦ by
  have hv := single2_vals twE0 twE1 rfl rfl
  rw [qWeightedGradFlux_apply, show (fun v ↦ twQ 0 v * fderiv ℝ (fun y ↦ twS y v t) 0 v) =
      fun v ↦ ((8 / 3 : ℝ) * Real.exp (-15 * t)) *
          (twQ 0 v * fderiv ℝ (fun y ↦ twPsi1 y v) 0 v) -
        ((5 / 3 : ℝ) * Real.exp (-24 * t)) *
          (twQ 0 v * fderiv ℝ (fun y ↦ twPsi2 y v) 0 v) from funext fun v ↦ by
    rw [tw_fderiv_eq 0 v t]
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring,
    integral_sub ((tw_int _).const_mul _) ((tw_int _).const_mul _),
    integral_const_mul, integral_const_mul]
  have i1 : ∫ v, twQ 0 v * fderiv ℝ (fun y ↦ twPsi1 y v) 0 v ∂twNu = -15 := by
    rw [twNu, integral_fourDirac]; simp_rw [twPsi1, trigMode_fderiv_apply]
    norm_num [twQ, twA1, twB1, hv]
  have i2 : ∫ v, twQ 0 v * fderiv ℝ (fun y ↦ twPsi2 y v) 0 v ∂twNu = -24 := by
    rw [twNu, integral_fourDirac]; simp_rw [twPsi2, trigMode_fderiv_apply]
    norm_num [twQ, twA2, twB2, hv]
  rw [i1, i2]; ring

private lemma tw_hmfpt :
    (40 : ℝ)⁻¹ * ∫ v, twQ 0 v *
      fderiv ℝ (fderiv ℝ (fun y ↦ meanFirstPassageTime twS y v)) 0 v v ∂twNu = -1 := by
  have hn0 : qWeightedSurvival twNu twQ twS 0 0 = 1 := by rw [tw_survival_eq]; norm_num
  have hw0 : qWeightedGradFlux twNu twQ twS 0 0 = 0 := by rw [tw_gradFlux_eq]; norm_num
  have hn_deriv : ∀ t, HasDerivAt (qWeightedSurvival twNu twQ twS 0)
      (-40 * Real.exp (-15 * t) + 40 * Real.exp (-24 * t)) t := fun t ↦ by
    rw [tw_survival_eq]
    exact ((exp_mul_hasDerivAt (8 / 3) 15 t).sub
      (exp_mul_hasDerivAt (5 / 3) 24 t)).congr_deriv (by ring)
  have hw_deriv : ∀ t, HasDerivAt (qWeightedGradFlux twNu twQ twS 0)
      (600 * Real.exp (-15 * t) - 960 * Real.exp (-24 * t)) t := fun t ↦ by
    rw [tw_gradFlux_eq]
    exact ((exp_mul_hasDerivAt (-40) 15 t).add
      (exp_mul_hasDerivAt 40 24 t)).congr_deriv (by ring)
  have he15 : IntegrableOn (fun t : ℝ ↦ Real.exp (-15 * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have he24 : IntegrableOn (fun t : ℝ ↦ Real.exp (-24 * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by norm_num) 0
  have ht15 : Tendsto (fun t : ℝ ↦ Real.exp (-15 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have ht24 : Tendsto (fun t : ℝ ↦ Real.exp (-24 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hprod : Integrable (fun p : ℝ × Euc2 ↦
      twQ 0 p.2 * fderiv ℝ (fderiv ℝ (fun y ↦ twS y p.2 p.1)) 0 p.2 p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod twNu) := by
    rw [twNu]; refine integrable_prod_fourDirac _ _ _ _ fun v ↦ ?_
    rw [show (fun t ↦ twQ 0 v * fderiv ℝ (fderiv ℝ (fun y ↦ twS y v t)) 0 v v) = fun t ↦
        twQ 0 v * ((8 / 3 : ℝ) * Real.exp (-15 * t) *
          fderiv ℝ (fderiv ℝ (fun y ↦ twPsi1 y v)) 0 v v -
          (5 / 3 : ℝ) * Real.exp (-24 * t) *
            fderiv ℝ (fderiv ℝ (fun y ↦ twPsi2 y v)) 0 v v) from funext fun t ↦ by
      rw [tw_hess_eq 0 v t]
      simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]]
    exact (((he15.const_mul _).mul_const _).sub ((he24.const_mul _).mul_const _)).const_mul _
  refine anisotropicMFPT_of_time_eq_neg_one (by norm_num) twQ twS (fun t _ ↦ tw_hcons t) hn0
    (by rw [tw_survival_eq]; exact (by fun_prop : Continuous _).continuousWithinAt)
    (fun t _ ↦ (hn_deriv t).congr_deriv (hn_deriv t).deriv.symm)
    (by rw [show deriv (qWeightedSurvival twNu twQ twS 0) = fun t ↦
          -40 * Real.exp (-15 * t) + 40 * Real.exp (-24 * t) from
          funext fun t ↦ (hn_deriv t).deriv]
        exact (he15.const_mul (-40)).add (he24.const_mul 40))
    (by rw [tw_survival_eq]; simpa using (ht15.const_mul (8 / 3)).sub (ht24.const_mul (5 / 3)))
    (fun t _ ↦ tw_hweq t) hw0
    (by rw [tw_gradFlux_eq]; exact (by fun_prop : Continuous _).continuousWithinAt)
    (fun t _ ↦ (hw_deriv t).congr_deriv (hw_deriv t).deriv.symm)
    (by rw [show deriv (qWeightedGradFlux twNu twQ twS 0) = fun t ↦
          600 * Real.exp (-15 * t) - 960 * Real.exp (-24 * t) from
          funext fun t ↦ (hw_deriv t).deriv]
        exact (he15.const_mul 600).sub (he24.const_mul 960))
    (by rw [tw_gradFlux_eq]; simpa using (ht15.const_mul (-40 : ℝ)).add (ht24.const_mul (40 : ℝ)))
    (by rw [tw_gradFlux_eq]; exact (he15.const_mul (-40)).add (he24.const_mul 40))
    hprod isOpen_univ (mem_univ 0)
    (ae_of_all _ fun v _ _ ↦ ((tw_contDiff v).comp (contDiff_id.prodMk contDiff_const)).continuous
      |>.aestronglyMeasurable)
    (ae_of_all _ fun _ _ _ ↦
      ((he15.const_mul _).mul_const _).sub ((he24.const_mul _).mul_const _))
    (ae_of_all _ fun v y _ ↦ Continuous.aestronglyMeasurable <| by
      rw [show (fun t ↦ fderiv ℝ (fun z ↦ twS z v t) y) = fun t ↦
          ((8 / 3 : ℝ) * Real.exp (-15 * t)) • fderiv ℝ (fun z ↦ twPsi1 z v) y -
            ((5 / 3 : ℝ) * Real.exp (-24 * t)) • fderiv ℝ (fun z ↦ twPsi2 z v) y from
        funext fun t ↦ tw_fderiv_eq y v t]; fun_prop)
    (ae_of_all _ fun _ ↦ (he15.const_mul 160).add (he24.const_mul 200))
    (ae_of_all _ fun v ↦ ae_of_all _ fun t y _ ↦ (tw_norm_bounds y v t).1)
    (ae_of_all _ fun v ↦ ae_of_all _ fun t y _ ↦
      ((tw_contDiff v).comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) y)
    (ae_of_all _ fun v ↦ Continuous.aestronglyMeasurable <| by
      rw [show (fun t ↦ fderiv ℝ (fderiv ℝ (fun z ↦ twS z v t)) 0) = fun t ↦
          ((8 / 3 : ℝ) * Real.exp (-15 * t)) • fderiv ℝ (fderiv ℝ (fun z ↦ twPsi1 z v)) 0 -
            ((5 / 3 : ℝ) * Real.exp (-24 * t)) • fderiv ℝ (fderiv ℝ (fun z ↦ twPsi2 z v)) 0 from
        funext fun t ↦ tw_hess_eq 0 v t]; fun_prop)
    (ae_of_all _ fun _ ↦ (he15.const_mul 4000).add (he24.const_mul 6400))
    (ae_of_all _ fun v ↦ ae_of_all _ fun t y _ ↦ (tw_norm_bounds y v t).2)
    (ae_of_all _ fun v ↦ ae_of_all _ fun t y _ ↦
      (((tw_contDiff v).comp (contDiff_const.prodMk contDiff_id)).fderiv_right (m := 1)
        (by norm_num)).differentiable one_ne_zero y)

/-- **Positive active time-integration witness on `EuclideanSpace ℝ (Fin 2)`**: an exact 2-mode
solution `s(x, v, t)` to the rank-one backward survival PDE (`μ = 40`) with non-uniform even `q`
satisfies the conservation and flux laws, `n(0, 0) = 1`, `w(0, 0) = 0`, and
`anisotropicMFPT_of_time_eq_neg_one`. -/
theorem anisotropicMFPT_time_witness :
    let e0 : Euc2 := EuclideanSpace.single 0 1
    let e1 : Euc2 := EuclideanSpace.single 1 1
    let ν : Measure Euc2 :=
      Measure.dirac (-e0) + Measure.dirac e0 + Measure.dirac (-e1) + Measure.dirac e1
    let q : Euc2 → Euc2 → ℝ := fun _ v ↦ (1 + 2 * v 0 ^ 2) / 8
    let K : Euc2 → Euc2 → Euc2 → ℝ := fun x v _ ↦ q x v
    let s : Euc2 → Euc2 → ℝ → ℝ := fun x v t ↦
      (8 / 3 : ℝ) * Real.exp (-15 * t) *
          (((8 / 5) / (1 + v 0 ^ 2)) * Real.cos (25 * x 0) +
            (-v 0 * ((8 / 5) / (1 + v 0 ^ 2))) * Real.sin (25 * x 0)) -
        (5 / 3 : ℝ) * Real.exp (-24 * t) *
          (((5 / 2) / (1 + 4 * v 0 ^ 2)) * Real.cos (32 * x 0) +
            (-2 * v 0 * ((5 / 2) / (1 + 4 * v 0 ^ 2))) * Real.sin (32 * x 0))
    (∀ y v t, deriv (s y v) t = backwardTransportGen ν 40 K (fun z w ↦ s z w t) y v) ∧
    (∀ t, deriv (qWeightedSurvival ν q s 0) t - qWeightedGradFlux ν q s 0 t = 0) ∧
    (∀ t, deriv (qWeightedGradFlux ν q s 0) t =
      (∫ v, q 0 v * fderiv ℝ (fderiv ℝ (fun y ↦ s y v t)) 0 v v ∂ν) -
        40 * qWeightedGradFlux ν q s 0 t) ∧
    qWeightedSurvival ν q s 0 0 = 1 ∧
    qWeightedGradFlux ν q s 0 0 = 0 ∧
    (40 : ℝ)⁻¹ * ∫ v, q 0 v * fderiv ℝ (fderiv ℝ (fun y ↦ meanFirstPassageTime s y v)) 0 v v ∂ν =
      -1 :=
  ⟨tw_hpde, tw_hcons, tw_hweq,
    show qWeightedSurvival twNu twQ twS 0 0 = 1 by rw [tw_survival_eq]; norm_num,
    show qWeightedGradFlux twNu twQ twS 0 0 = 0 by rw [tw_gradFlux_eq]; norm_num, tw_hmfpt⟩

private def kwQ (x v : Euc2) : ℝ :=
  (1 + (1 + x 0 ^ 2)⁻¹ * (v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2)) / 4
private def kwK (x v _ : Euc2) : ℝ := kwQ x v
private def kwTheta (x v : Euc2) : ℝ :=
  -(1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) - (x 0 * v 0 + x 1 * v 1) + (1 - (v 0 ^ 2 + v 1 ^ 2))
private def kwT (x : Euc2) : ℝ := -(x 0 ^ 2 / 3 + x 1 ^ 2)

private lemma kw_theta_fderiv (x v : Euc2) :
    fderiv ℝ (fun y ↦ kwTheta y v) x =
      (-(x 0 + v 0)) • (EuclideanSpace.proj (𝕜 := ℝ) 0) +
        (-(x 1 + v 1)) • (EuclideanSpace.proj (𝕜 := ℝ) 1) := by
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 : HasFDerivAt (fun y : Euc2 ↦ -(1 / 2 : ℝ) * y 0 ^ 2 - y 0 * v 0)
      ((-(x 0 + v 0)) • p0) x :=
    (((p0.hasFDerivAt.pow 2).const_mul (-(1 / 2 : ℝ))).sub
      (p0.hasFDerivAt.mul_const (v 0))).congr_fderiv (by ext w; simp [p0]; ring)
  have h1 : HasFDerivAt (fun y : Euc2 ↦ -(1 / 2 : ℝ) * y 1 ^ 2 - y 1 * v 1)
      ((-(x 1 + v 1)) • p1) x :=
    (((p1.hasFDerivAt.pow 2).const_mul (-(1 / 2 : ℝ))).sub
      (p1.hasFDerivAt.mul_const (v 1))).congr_fderiv (by ext w; simp [p1]; ring)
  rw [show (fun y ↦ kwTheta y v) = ((fun y : Euc2 ↦ -(1 / 2 : ℝ) * y 0 ^ 2 - y 0 * v 0) +
      fun y : Euc2 ↦ -(1 / 2 : ℝ) * y 1 ^ 2 - y 1 * v 1) + fun _ ↦ 1 - (v 0 ^ 2 + v 1 ^ 2) by
    ext y; simp only [Pi.add_apply, kwTheta]; ring,
    ((h0.add h1).add (hasFDerivAt_const _ x)).fderiv]
  simp [p0, p1]

private lemma kw_theta_c2 (x v : Euc2) : ContDiffAt ℝ 2 (fun y ↦ kwTheta y v) x := by
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  change ContDiffAt ℝ 2 (fun y : Euc2 ↦ -(1 / 2 : ℝ) * (p0 y ^ 2 + p1 y ^ 2) -
    (p0 y * v 0 + p1 y * v 1) + (1 - (v 0 ^ 2 + v 1 ^ 2))) x
  exact ((contDiff_const.mul ((p0.contDiff.pow 2).add (p1.contDiff.pow 2))).sub
    ((p0.contDiff.mul contDiff_const).add (p1.contDiff.mul contDiff_const))).add
      contDiff_const |>.contDiffAt

private lemma kw_T_hess (x v : Euc2) :
    fderiv ℝ (fderiv ℝ kwT) x v v = -(2 / 3 * v 0 ^ 2 + 2 * v 1 ^ 2) := by
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h1 : ∀ y : Euc2, fderiv ℝ kwT y = (-(2 / 3 : ℝ) * y 0) • p0 + ((-2 : ℝ) * y 1) • p1 := by
    intro y
    have hd0 : HasFDerivAt (fun z : Euc2 ↦ -(z 0 ^ 2 * 3⁻¹)) ((-(2 / 3 : ℝ) * y 0) • p0) y :=
      ((p0.hasFDerivAt.pow 2).mul_const (3⁻¹ : ℝ)).neg.congr_fderiv (by ext w; simp [p0]; ring)
    have hd1 : HasFDerivAt (fun z : Euc2 ↦ -(z 1 ^ 2)) (((-2 : ℝ) * y 1) • p1) y :=
      (p1.hasFDerivAt.pow 2).neg.congr_fderiv (by ext w; simp [p1])
    have hfn : kwT = (fun z : Euc2 ↦ -(z 0 ^ 2 * 3⁻¹)) + fun z : Euc2 ↦ -(z 1 ^ 2) := by
      ext z; simp [kwT, div_eq_mul_inv]; ring
    rw [hfn, (hd0.add hd1).fderiv]
  have hd : HasFDerivAt (fun y : Euc2 ↦ (-(2 / 3 : ℝ) * y 0) • p0 + ((-2 : ℝ) * y 1) • p1)
      (((-(2 / 3 : ℝ) • p0).smulRight p0) + (((-2 : ℝ) • p1).smulRight p1)) x :=
    ((p0.hasFDerivAt.const_mul (-(2 / 3 : ℝ))).smul_const p0).add
      ((p1.hasFDerivAt.const_mul (-2 : ℝ)).smul_const p1)
  rw [show fderiv ℝ kwT = fun y ↦ (-(2 / 3 : ℝ) * y 0) • p0 + ((-2 : ℝ) * y 1) • p1 from
    funext h1, hd.fderiv]
  simp only [FunLike.coe_add, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change (-(2 / 3) * v 0) * v 0 + (-2 * v 1) * v 1 = _; ring

private lemma kw_spec :
    (∀ x v, 0 ≤ kwQ x v) ∧
    (∀ x v, kwQ x (-v) = kwQ x v) ∧
    (∀ x, ∫ v, kwQ x v ∂twNu = 1) ∧
    (∀ y v, backwardTransportGen twNu 1 kwK kwTheta y v = -1) ∧
    (∫ v, kwQ 0 v * fderiv ℝ (fun y ↦ kwTheta y v) 0 v ∂twNu = -1) ∧
    (DifferentiableAt ℝ (fun y ↦ ∫ v', kwQ y v' * kwTheta y v' ∂twNu) 0 ∧
      ∀ h : Euc2, fderiv ℝ (fun y ↦ ∫ v', kwQ y v' * kwTheta y v' ∂twNu) 0 h =
        ∫ v', fderiv ℝ (fun z ↦ kwQ z v' * kwTheta z v') 0 h ∂twNu) ∧
    (∀ v h : Euc2, fderiv ℝ (fderiv ℝ (fun y ↦ kwTheta y v)) 0 v h -
      1 * fderiv ℝ (fun y ↦ kwTheta y v) 0 h +
      1 * fderiv ℝ (fun y ↦ ∫ v', kwQ y v' * kwTheta y v' ∂twNu) 0 h = 0) ∧
    (∫ v, kwQ 0 v * fderiv ℝ (fun y ↦ kwTheta y v) 0 v ∂twNu =
      (1 : ℝ)⁻¹ * ∫ v, kwQ 0 v * fderiv ℝ (fderiv ℝ (fun y ↦ kwTheta y v)) 0 v v ∂twNu) ∧
    ((1 : ℝ)⁻¹ * ∫ v, kwQ 0 v * fderiv ℝ (fderiv ℝ (fun y ↦ kwTheta y v)) 0 v v ∂twNu = -1) ∧
    (IsAnisotropicMFPTSolOn
      (fun _ ↦ (1 : ℝ)⁻¹ • Matrix.of fun i j : Fin 2 ↦ ∫ v, v i * v j * kwQ 0 v ∂twNu)
      Set.univ kwT ∧
      (1 : ℝ)⁻¹ * ∫ v, (twNu.real Set.univ)⁻¹ * fderiv ℝ (fderiv ℝ kwT) 0 v v ∂twNu = -4 / 3) := by
  have hv := single2_vals twE0 twE1 rfl rfl
  have hν_symm : Measure.map (fun v : Euc2 ↦ -v) twNu = twNu := map_neg_fourDirac twE0 twE1
  have hI : ∀ f : Euc2 → ℝ, Integrable f twNu := fun f ↦ by
    rw [twNu]; exact integrable_fourDirac _ _ _ _ f
  have hIv : ∀ f : Euc2 → Euc2, Integrable f twNu := fun f ↦ by
    rw [twNu]; exact integrable_fourDirac _ _ _ _ f
  have hq_nonneg : ∀ x v, 0 ≤ kwQ x v := fun x v ↦ by
    have hinv : (1 + x 0 ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg (x 0)])
    have hfrac : |(v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 1 + v 0 ^ 2 + v 1 ^ 2),
        div_le_one (by positivity)]
      exact (abs_sub (v 0 ^ 2) (v 1 ^ 2)).trans (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]; linarith)
    have hprod : |(1 + x 0 ^ 2)⁻¹ * (v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2)| ≤ 1 := by
      rw [mul_div_assoc, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 + x 0 ^ 2)⁻¹)]
      exact (mul_le_mul hinv hfrac (abs_nonneg _) zero_le_one).trans (by norm_num)
    have hge := neg_le_of_abs_le hprod; rw [kwQ]; linarith
  have hq_even : ∀ x v, kwQ x (-v) = kwQ x v := fun _ _ ↦ by simp [kwQ]
  have hq_unit : ∀ x, ∫ v, kwQ x v ∂twNu = 1 := fun x ↦ by
    rw [twNu, integral_fourDirac]; norm_num [kwQ, hv]
    have hpos : (1 + x 0 ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpos]; ring
  have hpde : ∀ y v, backwardTransportGen twNu 1 kwK kwTheta y v = -1 := fun y v ↦ by
    rw [backwardTransportGen_rankOne_eq_sub_add twNu 1 (K := kwK) (q := kwQ) (fun _ _ _ ↦ rfl),
      kw_theta_fderiv y v]
    have hint : ∫ v', kwQ y v' * kwTheta y v' ∂twNu = -(1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) := by
      rw [twNu, integral_fourDirac]; norm_num [kwQ, kwTheta, hv]
      have hpos : (1 + y 0 ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]; ring
    rw [hint]
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, kwTheta]
    change (-(y 0 + v 0)) * v 0 + (-(y 1 + v 1)) * v 1 - _ + _ = -1; ring
  have hq_c1 : ∀ v', ContDiff ℝ 1 (fun y : Euc2 ↦ kwQ y v') := fun v' ↦ by
    let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0
    change ContDiff ℝ 1 (fun y : Euc2 ↦
      (1 + (1 + p0 y ^ 2)⁻¹ * (v' 0 ^ 2 - v' 1 ^ 2) / (1 + v' 0 ^ 2 + v' 1 ^ 2)) / 4)
    exact ((contDiff_const.add (((contDiff_const.add (p0.contDiff.pow 2)).inv fun y ↦ by
      positivity).mul contDiff_const |>.div_const _)).div_const _)
  have hqθ_diff : ∀ v', Differentiable ℝ (fun y : Euc2 ↦ kwQ y v' * kwTheta y v') := fun v' ↦
    ((hq_c1 v').differentiable one_ne_zero).mul fun y ↦
      (kw_theta_c2 y v').differentiableAt (by norm_num)
  have hleib : DifferentiableAt ℝ (fun y ↦ ∫ v', kwQ y v' * kwTheta y v' ∂twNu) 0 ∧
      ∀ h : Euc2, fderiv ℝ (fun y ↦ ∫ v', kwQ y v' * kwTheta y v' ∂twNu) 0 h =
        ∫ v', fderiv ℝ (fun z ↦ kwQ z v' * kwTheta z v') 0 h ∂twNu := by
    have hbd1 : ∀ v', ∃ M : ℝ, ∀ y ∈ closedBall (0 : Euc2) 1,
        ‖fderiv ℝ (fun z ↦ kwQ z v' * kwTheta z v') y‖ ≤ M := fun v' ↦ by
      let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 1
      have hth : ContDiff ℝ 1 (fun y : Euc2 ↦ kwTheta y v') :=
        ((contDiff_const.mul ((p0.contDiff.pow 2).add (p1.contDiff.pow 2))).sub
          ((p0.contDiff.mul contDiff_const).add
            (p1.contDiff.mul contDiff_const))).add contDiff_const
      exact (isCompact_closedBall (0 : Euc2) 1).exists_bound_of_continuousOn
        (((hq_c1 v').mul hth).continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨M0, hM0⟩ := hbd1 (-twE0); obtain ⟨M1, hM1⟩ := hbd1 twE0
    obtain ⟨M2, hM2⟩ := hbd1 (-twE1); obtain ⟨M3, hM3⟩ := hbd1 twE1
    let M := max (max M0 M1) (max M2 M3)
    have hae_bd : ∀ᵐ v' ∂twNu, ∀ y ∈ ball (0 : Euc2) 1,
        ‖fderiv ℝ (fun z ↦ kwQ z v' * kwTheta z v') y‖ ≤ M := by
      rw [twNu]; exact ae_fourDirac (-twE0) twE0 (-twE1) twE1
        (fun y hy ↦ (hM0 y (ball_subset_closedBall hy)).trans
          ((le_max_left _ _).trans (le_max_left _ _)))
        (fun y hy ↦ (hM1 y (ball_subset_closedBall hy)).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
        (fun y hy ↦ (hM2 y (ball_subset_closedBall hy)).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
        (fun y hy ↦ (hM3 y (ball_subset_closedBall hy)).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
    refine fderiv_integral_mul_of_dominated (ball_mem_nhds 0 one_pos)
      (Eventually.of_forall fun _ ↦ (hI _).aestronglyMeasurable) (hI _)
      (by rw [twNu]; exact (integrable_fourDirac _ _ _ _ _).aestronglyMeasurable)
      (hI (fun _ ↦ M)) hae_bd (ae_of_all _ fun v' y _ ↦ hqθ_diff v' y)
  have h2 := integral_mul_fderiv_eq_neg_one_of_rankOne_kinetic 1 (K := kwK) (q := kwQ)
    (fun _ _ _ ↦ rfl) (hI _) (hq_unit 0) (hI _) (hpde 0)
  have h3 : ∀ v h : Euc2, fderiv ℝ (fderiv ℝ (fun y ↦ kwTheta y v)) 0 v h -
      1 * fderiv ℝ (fun y ↦ kwTheta y v) 0 h +
      1 * fderiv ℝ (fun y ↦ ∫ v', kwQ y v' * kwTheta y v' ∂twNu) 0 h = 0 := fun v h ↦
    fderiv_rankOne_kinetic_eq_zero 1 (K := kwK) (q := kwQ) (fun _ _ _ ↦ rfl) univ_mem
      (fun y _ ↦ hpde y v) (kw_theta_c2 0 v) hleib.1 h
  have h4 := integral_mul_fderiv_eq_inv_mul_hessian hν_symm one_ne_zero (K := kwK) (q := kwQ)
    (fun _ _ _ ↦ rfl) (hq_even 0) (hIv _) univ_mem (fun y _ v ↦ hpde y v)
    (fun v ↦ kw_theta_c2 0 v) hleib.1 (hI _)
  have hmfpt := anisotropicMFPT_of_kinetic_eq_neg_one hν_symm one_ne_zero (K := kwK) (q := kwQ)
    (fun _ _ _ ↦ rfl) (hq_even 0) (hI _) (hq_unit 0) (hIv _) univ_mem
    (fun y _ v ↦ hpde y v) (fun v ↦ kw_theta_c2 0 v) (hI _) hleib.1
  have hT_c2 : ContDiff ℝ 2 kwT := by
    let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 0; let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj 1
    change ContDiff ℝ 2 (fun y : Euc2 ↦ -(p0 y ^ 2 / 3 + p1 y ^ 2))
    exact (((p0.contDiff.pow 2).div_const 3).add (p1.contDiff.pow 2)).neg
  have hT_sol : IsAnisotropicMFPTSolOn
      (fun _ ↦ (1 : ℝ)⁻¹ • Matrix.of fun i j : Fin 2 ↦ ∫ v, v i * v j * kwQ 0 v ∂twNu)
      Set.univ kwT := by
    refine isAnisotropicMFPTSolOn_qSecondMoment 1 (fun _ v ↦ kwQ 0 v) (fun x _ ↦ hT_c2.contDiffAt)
      (fun _ _ _ _ ↦ hI _) (fun x _ ↦ ?_)
    rw [inv_one, one_mul, twNu, integral_fourDirac]; simp_rw [kw_T_hess]; norm_num [kwQ, hv]
  have hT_unif : (1 : ℝ)⁻¹ * ∫ v, (twNu.real Set.univ)⁻¹ * fderiv ℝ (fderiv ℝ kwT) 0 v v ∂twNu =
      -4 / 3 := by
    rw [inv_one, one_mul, twNu, fourDirac_real_univ, integral_fourDirac]
    simp_rw [kw_T_hess]; norm_num [hv]
  exact ⟨hq_nonneg, hq_even, hq_unit, hpde, h2, hleib, h3, h4, hmfpt, hT_sol, hT_unif⟩

/-- **Positive active direct kinetic witness on `EuclideanSpace ℝ (Fin 2)`**: an `x`-dependent
non-uniform even density `q` and stationary MFPT `Θ` demonstrate the stationary kinetic MFPT
identities, the Leibniz rule `fderiv_integral_mul_of_dominated`,
`anisotropicMFPT_of_kinetic_eq_neg_one`, and genuine anisotropy separation
(`IsAnisotropicMFPTSolOn` at `-1` vs uniform `-4/3`). -/
theorem anisotropicMFPT_kinetic_witness :
    let e0 : Euc2 := EuclideanSpace.single 0 1
    let e1 : Euc2 := EuclideanSpace.single 1 1
    let ν : Measure Euc2 :=
      Measure.dirac (-e0) + Measure.dirac e0 + Measure.dirac (-e1) + Measure.dirac e1
    let q : Euc2 → Euc2 → ℝ := fun x v ↦
      (1 + (1 + x 0 ^ 2)⁻¹ * (v 0 ^ 2 - v 1 ^ 2) / (1 + v 0 ^ 2 + v 1 ^ 2)) / 4
    let K : Euc2 → Euc2 → Euc2 → ℝ := fun x v _ ↦ q x v
    let Θ : Euc2 → Euc2 → ℝ := fun x v ↦
      -(1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) - (x 0 * v 0 + x 1 * v 1) + (1 - (v 0 ^ 2 + v 1 ^ 2))
    let T : Euc2 → ℝ := fun x ↦ -(x 0 ^ 2 / 3 + x 1 ^ 2)
    (∀ x v, 0 ≤ q x v) ∧
    (∀ x v, q x (-v) = q x v) ∧
    (∀ x, ∫ v, q x v ∂ν = 1) ∧
    (∀ y v, backwardTransportGen ν 1 K Θ y v = -1) ∧
    (∫ v, q 0 v * fderiv ℝ (fun y ↦ Θ y v) 0 v ∂ν = -1) ∧
    (DifferentiableAt ℝ (fun y ↦ ∫ v', q y v' * Θ y v' ∂ν) 0 ∧
      ∀ h : Euc2, fderiv ℝ (fun y ↦ ∫ v', q y v' * Θ y v' ∂ν) 0 h =
        ∫ v', fderiv ℝ (fun z ↦ q z v' * Θ z v') 0 h ∂ν) ∧
    (∀ v h : Euc2, fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) 0 v h -
      1 * fderiv ℝ (fun y ↦ Θ y v) 0 h +
      1 * fderiv ℝ (fun y ↦ ∫ v', q y v' * Θ y v' ∂ν) 0 h = 0) ∧
    (∫ v, q 0 v * fderiv ℝ (fun y ↦ Θ y v) 0 v ∂ν =
      (1 : ℝ)⁻¹ * ∫ v, q 0 v * fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) 0 v v ∂ν) ∧
    ((1 : ℝ)⁻¹ * ∫ v, q 0 v * fderiv ℝ (fderiv ℝ (fun y ↦ Θ y v)) 0 v v ∂ν = -1) ∧
    (IsAnisotropicMFPTSolOn
      (fun _ ↦ (1 : ℝ)⁻¹ • Matrix.of fun i j : Fin 2 ↦ ∫ v, v i * v j * q 0 v ∂ν)
      Set.univ T ∧
      (1 : ℝ)⁻¹ * ∫ v, (ν.real Set.univ)⁻¹ * fderiv ℝ (fderiv ℝ T) 0 v v ∂ν = -4 / 3) :=
  kw_spec
end Witnesses
end Papers.arxiv_2404_00400
