module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alcántara-Ávila, Luis Miguel
   García-Raffi, Sergio Hoyas, Martin Oberlack, "Validation of symmetry-induced high moment
   velocity and temperature scaling laws in a turbulent channel flow", arXiv:2401.16047 (v1),
   https://arxiv.org/abs/2401.16047v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16047.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Derivation of the Linear Multi-Point Correlation (MPC) Hierarchy and TPC Equations

Formal derivation of the $(n, m)$-order mixed velocity–temperature multi-point correlation (MPC)
PDE hierarchy and its two continuity equations from the coupled incompressible Navier–Stokes and
passive-scalar thermal energy equations, together with the explicit two-point correlation (TPC)
specializations.

## Main declarations

* `Papers.arxiv_2401_16047.HasDominatedFDerivAt`,
  `Papers.arxiv_2401_16047.HasDominatedLaplacianAt`: dominated-convergence differentiation
  predicates commuting `deriv`, `coordDeriv`, and `Δ` with `ensembleAvg μ`.
* `Papers.arxiv_2401_16047.IsRegularMPCEnsemble`,
  `Papers.arxiv_2401_16047.isRegularMPCEnsemble_of_finite`: regularity predicate for an ensemble
  of classical fluid–thermal solutions and automatic verification on any finite ensemble.
* `Papers.arxiv_2401_16047.IsClassicalChannelSystem.momentum_coord_eq`,
  `Papers.arxiv_2401_16047.IsClassicalChannelSystem.realization_mpc_eq`: pointwise realization
  identities prior to Reynolds averaging.
* `Papers.arxiv_2401_16047.ensembleMPCHierarchy_satisfiesMPCEq`,
  `Papers.arxiv_2401_16047.ensembleMPCHierarchy_satisfiesNondimMPCEq`,
  `Papers.arxiv_2401_16047.ensembleMPCHierarchy_satisfiesMPCCont1`,
  `Papers.arxiv_2401_16047.ensembleMPCHierarchy_satisfiesMPCCont2`,
  `Papers.arxiv_2401_16047.ensembleMPCHierarchy_isMPCSolution`: main derivation theorems for the
  dimensional and nondimensional MPC hierarchy and continuity equations.
* `Papers.arxiv_2401_16047.tpc_momentum_eq`,
  `Papers.arxiv_2401_16047.tpc_heatFlux_eq`,
  `Papers.arxiv_2401_16047.tpc_energy_eq`: two-point correlation equations for velocity, heat
  flux, and temperature.

## Source correspondence

* Section 2 (`sec2`, `thermal_symmetries_review.tex:228-243`):
  `ensembleMPCHierarchy_satisfiesMPCEq`, `ensembleMPCHierarchy_satisfiesMPCCont1`,
  `ensembleMPCHierarchy_satisfiesMPCCont2`, `ensembleMPCHierarchy_isMPCSolution`.
* Appendix A (`appA`, `thermal_symmetries_review.tex:630-672`):
  `IsClassicalChannelSystem.realization_mpc_eq`, `ensembleMPCHierarchy_satisfiesNondimMPCEq`.
* Appendix B (`appB`, `thermal_symmetries_review.tex:674-687`):
  `tpc_momentum_eq`, `tpc_heatFlux_eq`, `tpc_energy_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16047

open EuclideanSpace Filter IncompressibleNavierStokes InnerProductSpace MeasureTheory Metric Set
  TauCeti.PDE
open scoped Gradient Laplacian Topology

/-! ### 1. Parametric ensemble differentiation -/

section DominatedDifferentiation

variable {Ωp : Type*} [MeasurableSpace Ωp]

/-- Dominated differentiability condition at `x₀ : H` justifying differentiation under the
Bochner integral `x ↦ ∫ w, G x w ∂μ` via a locally centered Lipschitz integrable bound. -/
def HasDominatedFDerivAt {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure Ωp) (G : H → Ωp → ℝ) (x₀ : H) : Prop :=
  ∃ s ∈ 𝓝 x₀, ∃ B : Ωp → ℝ, (∀ x ∈ s, AEStronglyMeasurable (G x) μ) ∧ Integrable (G x₀) μ ∧
    AEStronglyMeasurable (fun w ↦ fderiv ℝ (fun x ↦ G x w) x₀) μ ∧ Integrable B μ ∧
    (∀ᵐ w ∂μ, DifferentiableAt ℝ (fun x ↦ G x w) x₀ ∧
      ∀ x ∈ s, ‖G x w - G x₀ w‖ ≤ B w * ‖x - x₀‖)

/-- Definitional unfolding of `HasDominatedFDerivAt`. -/
lemma hasDominatedFDerivAt_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (μ : Measure Ωp) (G : H → Ωp → ℝ) (x₀ : H) :
    HasDominatedFDerivAt μ G x₀ =
      (∃ s ∈ 𝓝 x₀, ∃ B : Ωp → ℝ, (∀ x ∈ s, AEStronglyMeasurable (G x) μ) ∧ Integrable (G x₀) μ ∧
        AEStronglyMeasurable (fun w ↦ fderiv ℝ (fun x ↦ G x w) x₀) μ ∧ Integrable B μ ∧
        (∀ᵐ w ∂μ, DifferentiableAt ℝ (fun x ↦ G x w) x₀ ∧
          ∀ x ∈ s, ‖G x w - G x₀ w‖ ≤ B w * ‖x - x₀‖)) := by rfl

/-- Characterization of `HasDominatedFDerivAt`. -/
@[grind =]
lemma hasDominatedFDerivAt_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure Ωp} {G : H → Ωp → ℝ} {x₀ : H} :
    HasDominatedFDerivAt μ G x₀ ↔
      ∃ s ∈ 𝓝 x₀, ∃ B : Ωp → ℝ, (∀ x ∈ s, AEStronglyMeasurable (G x) μ) ∧ Integrable (G x₀) μ ∧
        AEStronglyMeasurable (fun w ↦ fderiv ℝ (fun x ↦ G x w) x₀) μ ∧ Integrable B μ ∧
        (∀ᵐ w ∂μ, DifferentiableAt ℝ (fun x ↦ G x w) x₀ ∧
          ∀ x ∈ s, ‖G x w - G x₀ w‖ ≤ B w * ‖x - x₀‖) := by exact Iff.rfl

private lemma hasDominatedFDerivAt_integral_aux {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {μ : Measure Ωp} {G : H → Ωp → ℝ} {x₀ : H}
    (h : HasDominatedFDerivAt μ G x₀) :
    Integrable (fun w ↦ fderiv ℝ (fun x ↦ G x w) x₀) μ ∧
      HasFDerivAt (fun x ↦ ∫ w, G x w ∂μ)
        (∫ w, fderiv ℝ (fun x ↦ G x w) x₀ ∂μ) x₀ := by
  rcases hasDominatedFDerivAt_iff.mp h with
    ⟨s, hs, B, hG_meas, hG_int, hG'_meas, hB_int, hdiff⟩
  exact hasFDerivAt_integral_of_dominated_loc_of_lip' hs hG_meas hG_int hG'_meas
    (hdiff.mono fun _ hw ↦ hw.2) hB_int (hdiff.mono fun _ hw ↦ hw.1.hasFDerivAt)

/-- Integrability of the pointwise Fréchet derivative under `HasDominatedFDerivAt`. -/
theorem HasDominatedFDerivAt.integrable_fderiv {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {μ : Measure Ωp} {G : H → Ωp → ℝ} {x₀ : H}
    (h : HasDominatedFDerivAt μ G x₀) :
    Integrable (fun w ↦ fderiv ℝ (fun x ↦ G x w) x₀) μ :=
  (hasDominatedFDerivAt_integral_aux h).1

/-- `HasFDerivAt` commutation under the Bochner integral from `HasDominatedFDerivAt`. -/
theorem HasDominatedFDerivAt.hasFDerivAt_integral {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {μ : Measure Ωp} {G : H → Ωp → ℝ} {x₀ : H}
    (h : HasDominatedFDerivAt μ G x₀) :
    HasFDerivAt (fun x ↦ ∫ w, G x w ∂μ) (∫ w, fderiv ℝ (fun x ↦ G x w) x₀ ∂μ) x₀ :=
  (hasDominatedFDerivAt_integral_aux h).2

/-- Integrability of the pointwise temporal derivative under `HasDominatedFDerivAt` on `ℝ`. -/
theorem HasDominatedFDerivAt.integrable_deriv {μ : Measure Ωp} {F : ℝ → Ωp → ℝ} {t₀ : ℝ}
    (h : HasDominatedFDerivAt μ F t₀) :
    Integrable (fun w ↦ deriv (fun t ↦ F t w) t₀) μ :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).integrable_comp h.integrable_fderiv

/-- `HasDerivAt` commutation under the Bochner integral from `HasDominatedFDerivAt` on `ℝ`. -/
theorem HasDominatedFDerivAt.hasDerivAt_integral {μ : Measure Ωp} {F : ℝ → Ωp → ℝ} {t₀ : ℝ}
    (h : HasDominatedFDerivAt μ F t₀) :
    HasDerivAt (fun t ↦ ∫ w, F t w ∂μ) (∫ w, deriv (fun t ↦ F t w) t₀ ∂μ) t₀ := by
  have hd := h.hasFDerivAt_integral.hasDerivAt
  simpa only [ContinuousLinearMap.integral_apply h.integrable_fderiv,
    fderiv_apply_one_eq_deriv] using hd

/-- Commutation of `deriv` with the Bochner integral from `HasDominatedFDerivAt` on `ℝ`. -/
theorem HasDominatedFDerivAt.deriv_integral {μ : Measure Ωp} {F : ℝ → Ωp → ℝ} {t₀ : ℝ}
    (h : HasDominatedFDerivAt μ F t₀) :
    deriv (fun t ↦ ∫ w, F t w ∂μ) t₀ = ∫ w, deriv (fun t ↦ F t w) t₀ ∂μ :=
  h.hasDerivAt_integral.deriv

/-- Commutation of `deriv` with `ensembleAvg` from `HasDominatedFDerivAt` on `ℝ`. -/
theorem HasDominatedFDerivAt.deriv_ensembleAvg {Ωp' : Type*} [MeasureSpace Ωp']
    {μ : Measure Ωp'} {F : ℝ → Ωp' → ℝ} {t₀ : ℝ} (h : HasDominatedFDerivAt μ F t₀) :
    deriv (fun t ↦ ensembleAvg μ (F t)) t₀ =
      ensembleAvg μ (fun w ↦ deriv (fun t ↦ F t w) t₀) := by
  simp only [ensembleAvg_apply]; exact h.deriv_integral

/-- Integrability of the pointwise coordinate derivative `coordDeriv` under
`HasDominatedFDerivAt`. -/
theorem HasDominatedFDerivAt.integrable_coordDeriv {μ : Measure Ωp} {G : Vec3 → Ωp → ℝ}
    {x₀ : Vec3} (h : HasDominatedFDerivAt μ G x₀) (k : Fin 3) :
    Integrable (fun w ↦ coordDeriv (fun x ↦ G x w) k x₀) μ := by
  simp only [coordDeriv_apply]
  exact (ContinuousLinearMap.apply ℝ ℝ (single k (1 : ℝ))).integrable_comp h.integrable_fderiv

/-- Commutation of `coordDeriv` with the Bochner integral from `HasDominatedFDerivAt`. -/
theorem HasDominatedFDerivAt.coordDeriv_integral {μ : Measure Ωp} {G : Vec3 → Ωp → ℝ}
    {x₀ : Vec3} (h : HasDominatedFDerivAt μ G x₀) (k : Fin 3) :
    coordDeriv (fun x ↦ ∫ w, G x w ∂μ) k x₀ =
      ∫ w, coordDeriv (fun x ↦ G x w) k x₀ ∂μ := by
  simp only [coordDeriv_apply]
  rw [h.hasFDerivAt_integral.fderiv, ContinuousLinearMap.integral_apply h.integrable_fderiv]

/-- Commutation of `coordDeriv` with `ensembleAvg` from `HasDominatedFDerivAt`. -/
theorem HasDominatedFDerivAt.coordDeriv_ensembleAvg {Ωp' : Type*} [MeasureSpace Ωp']
    {μ : Measure Ωp'} {G : Vec3 → Ωp' → ℝ} {x₀ : Vec3} (h : HasDominatedFDerivAt μ G x₀)
    (k : Fin 3) :
    coordDeriv (fun x ↦ ensembleAvg μ (G x)) k x₀ =
      ensembleAvg μ (fun w ↦ coordDeriv (fun x ↦ G x w) k x₀) := by
  simp only [ensembleAvg_apply]; exact h.coordDeriv_integral k

/-- Construct `HasDominatedFDerivAt` from a uniform integrable `fderiv` norm bound on a
neighborhood of `x₀`. -/
theorem hasDominatedFDerivAt_of_fderiv_le {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure Ωp} {G : H → Ωp → ℝ} {x₀ : H} {s : Set H} {B : Ωp → ℝ} (hs : s ∈ 𝓝 x₀)
    (hG_meas : ∀ x ∈ s, AEStronglyMeasurable (G x) μ) (hG_int : Integrable (G x₀) μ)
    (hG'_meas : AEStronglyMeasurable (fun w ↦ fderiv ℝ (fun x ↦ G x w) x₀) μ)
    (hB_int : Integrable B μ)
    (h_diff : ∀ᵐ w ∂μ, ∀ x ∈ s,
      DifferentiableAt ℝ (fun y ↦ G y w) x ∧ ‖fderiv ℝ (fun y ↦ G y w) x‖ ≤ B w) :
    HasDominatedFDerivAt μ G x₀ := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hs
  refine hasDominatedFDerivAt_iff.mpr ⟨ball x₀ r, ball_mem_nhds x₀ hr_pos, B,
    fun x hx ↦ hG_meas x (hr hx), hG_int, hG'_meas, hB_int, ?_⟩
  refine h_diff.mono fun w hw ↦ ⟨(hw x₀ (mem_of_mem_nhds hs)).1, fun x hx ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using
    (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ (hw y (hr hy)).1) (fun y hy ↦ (hw y (hr hy)).2)
      (mem_ball_self hr_pos) hx

/-- Construct `HasDominatedFDerivAt` on `ℝ` from a uniform integrable `deriv` norm bound on a
neighborhood of `t₀`. -/
theorem hasDominatedFDerivAt_of_deriv_le {μ : Measure Ωp} {F : ℝ → Ωp → ℝ} {t₀ : ℝ}
    {s : Set ℝ} {B : Ωp → ℝ} (hs : s ∈ 𝓝 t₀)
    (hF_meas : ∀ t ∈ s, AEStronglyMeasurable (F t) μ) (hF_int : Integrable (F t₀) μ)
    (hF'_meas : AEStronglyMeasurable (fun w ↦ deriv (fun t ↦ F t w) t₀) μ)
    (hB_int : Integrable B μ)
    (h_diff : ∀ᵐ w ∂μ, ∀ t ∈ s,
      DifferentiableAt ℝ (fun y ↦ F y w) t ∧ ‖deriv (fun y ↦ F y w) t‖ ≤ B w) :
    HasDominatedFDerivAt μ F t₀ := by
  let L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  have hG'_meas : AEStronglyMeasurable (fun w ↦ fderiv ℝ (fun t ↦ F t w) t₀) μ := by
    have heq : (fun w ↦ fderiv ℝ (fun t ↦ F t w) t₀) =
        fun w ↦ L (deriv (fun t ↦ F t w) t₀) := by
      funext w; ext1
      simp [L]
    rw [heq]; exact L.continuous.comp_aestronglyMeasurable hF'_meas
  refine hasDominatedFDerivAt_of_fderiv_le hs hF_meas hF_int hG'_meas hB_int ?_
  refine h_diff.mono fun w hw t ht ↦ ⟨(hw t ht).1, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hw t ht).2) fun v ↦ ?_
  conv_lhs => rw [show v = v • (1 : ℝ) by simp, map_smul, fderiv_apply_one_eq_deriv, norm_smul]
  calc ‖v‖ * ‖deriv (fun y ↦ F y w) t‖
      ≤ ‖v‖ * B w := mul_le_mul_of_nonneg_left (hw t ht).2 (norm_nonneg v)
    _ = B w * ‖v‖ := mul_comm _ _

private lemma exists_ball_centered_lip_of_differentiableAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E}
    (hf : DifferentiableAt ℝ f x₀) :
    ∃ δ > 0, ∀ x ∈ ball x₀ δ, ‖f x - f x₀‖ ≤ (‖fderiv ℝ f x₀‖ + 1) * ‖x - x₀‖ := by
  have htend := hasFDerivAt_iff_tendsto.mp hf.hasFDerivAt
  have hmem : {x : E | ‖x - x₀‖⁻¹ * ‖f x - f x₀ - fderiv ℝ f x₀ (x - x₀)‖ < 1} ∈ 𝓝 x₀ :=
    htend (Iio_mem_nhds zero_lt_one)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
  by_cases hxeq : x = x₀
  · subst hxeq; simp
  · have hdist : 0 < ‖x - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxeq)
    have h1 : ‖x - x₀‖⁻¹ * ‖f x - f x₀ - fderiv ℝ f x₀ (x - x₀)‖ < 1 := hδ hx
    have h2 : ‖f x - f x₀ - fderiv ℝ f x₀ (x - x₀)‖ ≤ ‖x - x₀‖ := by
      have hmul := mul_le_mul_of_nonneg_left h1.le hdist.le
      rwa [← mul_assoc, mul_inv_cancel₀ hdist.ne', one_mul, mul_one] at hmul
    calc ‖f x - f x₀‖
        = ‖(f x - f x₀ - fderiv ℝ f x₀ (x - x₀)) + fderiv ℝ f x₀ (x - x₀)‖ := by simp
      _ ≤ ‖f x - f x₀ - fderiv ℝ f x₀ (x - x₀)‖ + ‖fderiv ℝ f x₀ (x - x₀)‖ := norm_add_le _ _
      _ ≤ ‖x - x₀‖ + ‖fderiv ℝ f x₀‖ * ‖x - x₀‖ :=
            add_le_add h2 (ContinuousLinearMap.le_opNorm _ _)
      _ = (‖fderiv ℝ f x₀‖ + 1) * ‖x - x₀‖ := by ring

/-- Any finite ensemble of pointwise differentiable realizations at `x₀ : H` automatically
satisfies `HasDominatedFDerivAt`. -/
theorem hasDominatedFDerivAt_of_finite {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Finite Ωp] [MeasurableSingletonClass Ωp] {μ : Measure Ωp} [IsFiniteMeasure μ]
    {G : H → Ωp → ℝ} {x₀ : H}
    (hdiff : ∀ w, DifferentiableAt ℝ (fun x ↦ G x w) x₀) :
    HasDominatedFDerivAt μ G x₀ := by
  have hloc : ∀ w, ∃ δ > 0, ∀ x ∈ ball x₀ δ,
      ‖G x w - G x₀ w‖ ≤ (‖fderiv ℝ (fun y ↦ G y w) x₀‖ + 1) * ‖x - x₀‖ :=
    fun w ↦ exists_ball_centered_lip_of_differentiableAt (hdiff w)
  choose δ hδ_pos hδ using hloc
  refine hasDominatedFDerivAt_iff.mpr ⟨⋂ w : Ωp, ball x₀ (δ w),
    Filter.iInter_mem.mpr fun w ↦ ball_mem_nhds x₀ (hδ_pos w),
    fun w ↦ ‖fderiv ℝ (fun y ↦ G y w) x₀‖ + 1,
    fun _ _ ↦ .of_discrete, Integrable.of_finite, .of_discrete, Integrable.of_finite,
    Filter.Eventually.of_forall fun w ↦ ⟨hdiff w, fun x hx ↦ hδ w x (Set.iInter_subset _ w hx)⟩⟩

/-- Dominated second-order spatial differentiability condition at `x₀ : Vec3` justifying
commutation of the Laplacian `Δ` with `ensembleAvg μ`. -/
def HasDominatedLaplacianAt (μ : Measure Ωp) (G : Vec3 → Ωp → ℝ) (x₀ : Vec3) : Prop :=
  ∃ s ∈ 𝓝 x₀, ∃ B₁ B₂ : Ωp → ℝ, (∀ x ∈ s, AEStronglyMeasurable (G x) μ) ∧ Integrable (G x₀) μ ∧
    (∀ x ∈ s, AEStronglyMeasurable (fun w ↦ fderiv ℝ (fun y ↦ G y w) x) μ) ∧
    Integrable (fun w ↦ fderiv ℝ (fun y ↦ G y w) x₀) μ ∧
    AEStronglyMeasurable (fun w ↦ fderiv ℝ (fderiv ℝ (fun y ↦ G y w)) x₀) μ ∧
    Integrable B₁ μ ∧ Integrable B₂ μ ∧
    (∀ᵐ w ∂μ, ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ G y w) x ∧
      ‖fderiv ℝ (fun y ↦ G y w) x‖ ≤ B₁ w) ∧
    (∀ᵐ w ∂μ, DifferentiableAt ℝ (fderiv ℝ (fun y ↦ G y w)) x₀ ∧
      ∀ x ∈ s, ‖fderiv ℝ (fun y ↦ G y w) x - fderiv ℝ (fun y ↦ G y w) x₀‖ ≤ B₂ w * ‖x - x₀‖)

/-- Definitional unfolding of `HasDominatedLaplacianAt`. -/
lemma hasDominatedLaplacianAt_def (μ : Measure Ωp) (G : Vec3 → Ωp → ℝ) (x₀ : Vec3) :
    HasDominatedLaplacianAt μ G x₀ =
      (∃ s ∈ 𝓝 x₀, ∃ B₁ B₂ : Ωp → ℝ,
        (∀ x ∈ s, AEStronglyMeasurable (G x) μ) ∧ Integrable (G x₀) μ ∧
        (∀ x ∈ s, AEStronglyMeasurable (fun w ↦ fderiv ℝ (fun y ↦ G y w) x) μ) ∧
        Integrable (fun w ↦ fderiv ℝ (fun y ↦ G y w) x₀) μ ∧
        AEStronglyMeasurable (fun w ↦ fderiv ℝ (fderiv ℝ (fun y ↦ G y w)) x₀) μ ∧
        Integrable B₁ μ ∧ Integrable B₂ μ ∧
        (∀ᵐ w ∂μ, ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ G y w) x ∧
          ‖fderiv ℝ (fun y ↦ G y w) x‖ ≤ B₁ w) ∧
        (∀ᵐ w ∂μ, DifferentiableAt ℝ (fderiv ℝ (fun y ↦ G y w)) x₀ ∧ ∀ x ∈ s,
          ‖fderiv ℝ (fun y ↦ G y w) x - fderiv ℝ (fun y ↦ G y w) x₀‖ ≤ B₂ w * ‖x - x₀‖)) := by
  rfl

/-- Characterization of `HasDominatedLaplacianAt`. -/
@[grind =]
lemma hasDominatedLaplacianAt_iff {μ : Measure Ωp} {G : Vec3 → Ωp → ℝ} {x₀ : Vec3} :
    HasDominatedLaplacianAt μ G x₀ ↔
      ∃ s ∈ 𝓝 x₀, ∃ B₁ B₂ : Ωp → ℝ,
        (∀ x ∈ s, AEStronglyMeasurable (G x) μ) ∧ Integrable (G x₀) μ ∧
        (∀ x ∈ s, AEStronglyMeasurable (fun w ↦ fderiv ℝ (fun y ↦ G y w) x) μ) ∧
        Integrable (fun w ↦ fderiv ℝ (fun y ↦ G y w) x₀) μ ∧
        AEStronglyMeasurable (fun w ↦ fderiv ℝ (fderiv ℝ (fun y ↦ G y w)) x₀) μ ∧
        Integrable B₁ μ ∧ Integrable B₂ μ ∧
        (∀ᵐ w ∂μ, ∀ x ∈ s, DifferentiableAt ℝ (fun y ↦ G y w) x ∧
          ‖fderiv ℝ (fun y ↦ G y w) x‖ ≤ B₁ w) ∧
        (∀ᵐ w ∂μ, DifferentiableAt ℝ (fderiv ℝ (fun y ↦ G y w)) x₀ ∧ ∀ x ∈ s,
          ‖fderiv ℝ (fun y ↦ G y w) x - fderiv ℝ (fun y ↦ G y w) x₀‖ ≤ B₂ w * ‖x - x₀‖) := by
  exact Iff.rfl

private lemma hasDominatedLaplacianAt_snd_fderiv_aux {μ : Measure Ωp} {G : Vec3 → Ωp → ℝ}
    {x₀ : Vec3} (h : HasDominatedLaplacianAt μ G x₀) :
    Integrable (fun w ↦ fderiv ℝ (fderiv ℝ (fun y ↦ G y w)) x₀) μ ∧
      HasFDerivAt (fderiv ℝ (fun x ↦ ∫ w, G x w ∂μ))
        (∫ w, fderiv ℝ (fderiv ℝ (fun y ↦ G y w)) x₀ ∂μ) x₀ := by
  rcases hasDominatedLaplacianAt_iff.mp h with
    ⟨s, hs, B₁, B₂, hG_meas, hG_int, hG'_meas, hG'_int, hG''_meas, hB₁_int, hB₂_int, hd₁, hd₂⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hs
  have hfderiv_eq : ∀ x ∈ ball x₀ r,
      fderiv ℝ (fun y ↦ ∫ w, G y w ∂μ) x = ∫ w, fderiv ℝ (fun y ↦ G y w) x ∂μ := by
    intro x hx
    have hGx_int : Integrable (G x) μ := by
      have hdiff_sub : ∀ᵐ w ∂μ, ‖G x₀ w - G x w‖ ≤ r * B₁ w := by
        refine hd₁.mono fun w hw ↦ ?_
        have hmvt := (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le
          (fun y hy ↦ (hw y (hr hy)).1) (fun y hy ↦ (hw y (hr hy)).2)
          hx (mem_ball_self hr_pos)
        have hB1_nn : 0 ≤ B₁ w := (norm_nonneg _).trans (hw x₀ (mem_of_mem_nhds hs)).2
        have hx_le : ‖x₀ - x‖ ≤ r := by
          rw [norm_sub_rev, ← dist_eq_norm]; exact (mem_ball.mp hx).le
        calc ‖G x₀ w - G x w‖
            ≤ B₁ w * ‖x₀ - x‖ := hmvt
          _ ≤ B₁ w * r := mul_le_mul_of_nonneg_left hx_le hB1_nn
          _ = r * B₁ w := mul_comm _ _
      exact integrable_of_norm_sub_le (hG_meas x (hr hx)) hG_int (hB₁_int.const_mul r) hdiff_sub
    have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (s := ball x₀ r) (F' := fun y w ↦ fderiv ℝ (fun z ↦ G z w) y)
      (bound := B₁) (isOpen_ball.mem_nhds hx)
      (eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ hG_meas y (hr hy))
      hGx_int (hG'_meas x (hr hx))
      (hd₁.mono fun w hw y hy ↦ (hw y (hr hy)).2) hB₁_int
      (hd₁.mono fun w hw y hy ↦ (hw y (hr hy)).1.hasFDerivAt)
    exact hfd.fderiv
  have hev : fderiv ℝ (fun y ↦ ∫ w, G y w ∂μ) =ᶠ[𝓝 x₀]
      fun x ↦ ∫ w, fderiv ℝ (fun y ↦ G y w) x ∂μ :=
    eventually_of_mem (ball_mem_nhds x₀ hr_pos) hfderiv_eq
  obtain ⟨hG''_int, hfd2⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip'
    (s := ball x₀ r) (F := fun x w ↦ fderiv ℝ (fun y ↦ G y w) x)
    (F' := fun w ↦ fderiv ℝ (fderiv ℝ (fun y ↦ G y w)) x₀)
    (ball_mem_nhds x₀ hr_pos)
    (fun x hx ↦ hG'_meas x (hr hx)) hG'_int hG''_meas
    (hd₂.mono fun w hw x hx ↦ hw.2 x (hr hx)) hB₂_int
    (hd₂.mono fun w hw ↦ hw.1.hasFDerivAt)
  exact ⟨hG''_int, hfd2.congr_of_eventuallyEq hev⟩

/-- Integrability of the pointwise Laplacian under `HasDominatedLaplacianAt`. -/
theorem HasDominatedLaplacianAt.integrable_laplacian {μ : Measure Ωp} {G : Vec3 → Ωp → ℝ}
    {x₀ : Vec3} (h : HasDominatedLaplacianAt μ G x₀) :
    Integrable (fun w ↦ Δ (fun y ↦ G y w) x₀) μ := by
  have hint := (hasDominatedLaplacianAt_snd_fderiv_aux h).1
  simpa only [TauCeti.laplacian_eq_traceL] using
    (TauCeti.traceL (E := Vec3) (F := ℝ)).integrable_comp hint

/-- Commutation of the scalar Laplacian `Δ` with the Bochner integral from
`HasDominatedLaplacianAt`. -/
theorem HasDominatedLaplacianAt.laplacian_integral {μ : Measure Ωp} {G : Vec3 → Ωp → ℝ}
    {x₀ : Vec3} (h : HasDominatedLaplacianAt μ G x₀) :
    Δ (fun y ↦ ∫ w, G y w ∂μ) x₀ = ∫ w, Δ (fun y ↦ G y w) x₀ ∂μ := by
  obtain ⟨hint, hfd2⟩ := hasDominatedLaplacianAt_snd_fderiv_aux h
  rw [TauCeti.laplacian_eq_traceL, hfd2.fderiv,
    ← (TauCeti.traceL (E := Vec3) (F := ℝ)).integral_comp_comm hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  exact (TauCeti.laplacian_eq_traceL (fun y ↦ G y w) x₀).symm

/-- Commutation of the scalar Laplacian `Δ` with `ensembleAvg` from `HasDominatedLaplacianAt`. -/
theorem HasDominatedLaplacianAt.laplacian_ensembleAvg {Ωp' : Type*} [MeasureSpace Ωp']
    {μ : Measure Ωp'} {G : Vec3 → Ωp' → ℝ} {x₀ : Vec3} (h : HasDominatedLaplacianAt μ G x₀) :
    Δ (fun y ↦ ensembleAvg μ (G y)) x₀ =
      ensembleAvg μ (fun w ↦ Δ (fun y ↦ G y w) x₀) := by
  simp only [ensembleAvg_apply]; exact h.laplacian_integral

/-- Construct `HasDominatedLaplacianAt` from uniform integrable bounds on the first and second
Fréchet derivatives on a neighborhood of `x₀`. -/
theorem hasDominatedLaplacianAt_of_fderiv_le {μ : Measure Ωp} {G : Vec3 → Ωp → ℝ} {x₀ : Vec3}
    {s : Set Vec3} {B₁ B₂ : Ωp → ℝ} (hs : s ∈ 𝓝 x₀)
    (hG_meas : ∀ x ∈ s, AEStronglyMeasurable (G x) μ) (hG_int : Integrable (G x₀) μ)
    (hG'_meas : ∀ x ∈ s, AEStronglyMeasurable (fun w ↦ fderiv ℝ (fun y ↦ G y w) x) μ)
    (hG'_int : Integrable (fun w ↦ fderiv ℝ (fun y ↦ G y w) x₀) μ)
    (hG''_meas : AEStronglyMeasurable (fun w ↦ fderiv ℝ (fderiv ℝ (fun y ↦ G y w)) x₀) μ)
    (hB₁_int : Integrable B₁ μ) (hB₂_int : Integrable B₂ μ)
    (h_diff : ∀ᵐ w ∂μ, ∀ x ∈ s,
      DifferentiableAt ℝ (fun y ↦ G y w) x ∧ ‖fderiv ℝ (fun y ↦ G y w) x‖ ≤ B₁ w)
    (h_diff2 : ∀ᵐ w ∂μ, ∀ x ∈ s,
      DifferentiableAt ℝ (fderiv ℝ (fun y ↦ G y w)) x ∧
        ‖fderiv ℝ (fderiv ℝ (fun y ↦ G y w)) x‖ ≤ B₂ w) :
    HasDominatedLaplacianAt μ G x₀ := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hs
  refine hasDominatedLaplacianAt_iff.mpr ⟨ball x₀ r, ball_mem_nhds x₀ hr_pos, B₁, B₂,
    fun x hx ↦ hG_meas x (hr hx), hG_int, fun x hx ↦ hG'_meas x (hr hx), hG'_int,
    hG''_meas, hB₁_int, hB₂_int,
    h_diff.mono fun w hw x hx ↦ hw x (hr hx),
    h_diff2.mono fun w hw ↦ ⟨(hw x₀ (mem_of_mem_nhds hs)).1, fun x hx ↦ ?_⟩⟩
  exact (convex_ball x₀ r).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy ↦ (hw y (hr hy)).1) (fun y hy ↦ (hw y (hr hy)).2)
    (mem_ball_self hr_pos) hx

/-- Any finite ensemble of spatially `C²` realizations on an open set `XSet` containing `x₀`
automatically satisfies `HasDominatedLaplacianAt`. -/
theorem hasDominatedLaplacianAt_of_finite [Finite Ωp] [MeasurableSingletonClass Ωp]
    {μ : Measure Ωp} [IsFiniteMeasure μ] {G : Vec3 → Ωp → ℝ} {XSet : Set Vec3} {x₀ : Vec3}
    (hX : IsOpen XSet) (hx₀ : x₀ ∈ XSet) (hcd : ∀ w, ContDiffOn ℝ 2 (fun y ↦ G y w) XSet) :
    HasDominatedLaplacianAt μ G x₀ := by
  obtain ⟨R, hR_pos, hR⟩ := Metric.isOpen_iff.mp hX x₀ hx₀
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hr_sub : closedBall x₀ r ⊆ XSet :=
    (closedBall_subset_ball (half_lt_self hR_pos)).trans hR
  have hloc : ∀ w, ∃ (δ : ℝ) (B₁ : ℝ), 0 < δ ∧ δ ≤ r ∧
      (∀ x ∈ ball x₀ δ, DifferentiableAt ℝ (fun y ↦ G y w) x ∧
        ‖fderiv ℝ (fun y ↦ G y w) x‖ ≤ B₁) ∧
      DifferentiableAt ℝ (fderiv ℝ (fun y ↦ G y w)) x₀ ∧
      (∀ x ∈ ball x₀ δ, ‖fderiv ℝ (fun y ↦ G y w) x - fderiv ℝ (fun y ↦ G y w) x₀‖ ≤
        (‖fderiv ℝ (fderiv ℝ (fun y ↦ G y w)) x₀‖ + 1) * ‖x - x₀‖) := by
    intro w
    have hcont : ContinuousOn (fderiv ℝ (fun y ↦ G y w)) (closedBall x₀ r) :=
      ((hcd w).continuousOn_fderiv_of_isOpen hX (by norm_num)).mono hr_sub
    obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hcont
    have hd2 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ G y w)) x₀ :=
      (((hcd w).fderiv_of_isOpen hX (m := 1) (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (hX.mem_nhds hx₀)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_ball_centered_lip_of_differentiableAt hd2
    refine ⟨min r δ₀, B₁, lt_min hr_pos hδ₀_pos, min_le_left _ _, fun x hx ↦ ?_, hd2,
      fun x hx ↦ hδ₀ x (ball_subset_ball (min_le_right _ _) hx)⟩
    have hxr : x ∈ closedBall x₀ r :=
      ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hx)
    exact ⟨((hcd w).differentiableOn (by norm_num)).differentiableAt (hX.mem_nhds (hr_sub hxr)),
      hB₁ x hxr⟩
  choose δ B₁ hδ_pos _ hδ_b1 hδ_d2 hδ_b2 using hloc
  refine hasDominatedLaplacianAt_iff.mpr ⟨⋂ w : Ωp, ball x₀ (δ w),
    Filter.iInter_mem.mpr fun w ↦ ball_mem_nhds x₀ (hδ_pos w),
    B₁, fun w ↦ ‖fderiv ℝ (fderiv ℝ (fun y ↦ G y w)) x₀‖ + 1,
    fun _ _ ↦ .of_discrete, Integrable.of_finite, fun _ _ ↦ .of_discrete, Integrable.of_finite,
    .of_discrete, Integrable.of_finite, Integrable.of_finite,
    Filter.Eventually.of_forall fun w x hx ↦ hδ_b1 w x (Set.iInter_subset _ w hx),
    Filter.Eventually.of_forall fun w ↦ ⟨hδ_d2 w,
      fun x hx ↦ hδ_b2 w x (Set.iInter_subset _ w hx)⟩⟩

end DominatedDifferentiation

/-! ### 2. Regularity predicate for MPC ensembles and finite ensembles -/

section EnsembleRegularity

/-- Algebraic factoring of `mpcVelProd` at an updated slot `a : Fin n`. -/
lemma mpcVelProd_update {n : ℕ} (u : Vec3 → ℝ → Vec3) (i : Fin n → Fin 3)
    (t : ℝ) (xv : Fin n → Vec3) (a : Fin n) (z : Vec3) :
    mpcVelProd u i t (Function.update xv a z) =
      u z t (i a) * ∏ c ∈ Finset.univ.erase a, u (xv c) t (i c) := by
  rw [mpcVelProd_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
    Function.update_self]
  exact congrArg (u z t (i a) * ·) (Finset.prod_congr rfl fun c hc ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hc).1])

/-- Algebraic factoring of `mpcVelProd` with appended coordinate `k : Fin 3` and point `z`. -/
lemma mpcVelProd_snoc {n : ℕ} (u : Vec3 → ℝ → Vec3) (i : Fin n → Fin 3) (k : Fin 3)
    (t : ℝ) (xv : Fin n → Vec3) (z : Vec3) :
    mpcVelProd u (Fin.snoc i k) t (Fin.snoc xv z) = mpcVelProd u i t xv * u z t k := by
  rw [mpcVelProd_apply, mpcVelProd_apply, Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Algebraic factoring of `mpcVelProd` at an updated slot `a : Fin n` with appended self-point
`(z, k)`. -/
lemma mpcVelProd_snoc_update {n : ℕ} (u : Vec3 → ℝ → Vec3) (i : Fin n → Fin 3) (k : Fin 3)
    (t : ℝ) (xv : Fin n → Vec3) (a : Fin n) (z : Vec3) :
    mpcVelProd u (Fin.snoc i k) t (Fin.snoc (Function.update xv a z) z) =
      (u z t (i a) * u z t k) * ∏ c ∈ Finset.univ.erase a, u (xv c) t (i c) := by
  rw [mpcVelProd_snoc, mpcVelProd_update]; ring

/-- Algebraic factoring of `mpcTempProd` at an updated slot `b : Fin m`. -/
lemma mpcTempProd_update {m : ℕ} (theta : Vec3 → ℝ → ℝ) (t : ℝ) (xt : Fin m → Vec3)
    (b : Fin m) (z : Vec3) :
    mpcTempProd theta t (Function.update xt b z) =
      theta z t * ∏ d ∈ Finset.univ.erase b, theta (xt d) t := by
  rw [mpcTempProd_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
    Function.update_self]
  exact congrArg (theta z t * ·) (Finset.prod_congr rfl fun d hd ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.mp hd).1])

/-- Algebraic factoring of `mpcVelProd` with both `i` and `xv` updated at slot `l : Fin n`. -/
lemma mpcVelProd_update_both {n : ℕ} (u : Vec3 → ℝ → Vec3) (i : Fin n → Fin 3)
    (l : Fin n) (k : Fin 3) (t : ℝ) (xv : Fin n → Vec3) (z : Vec3) :
    mpcVelProd u (Function.update i l k) t (Function.update xv l z) =
      u z t k * ∏ c ∈ Finset.univ.erase l, u (xv c) t (i c) := by
  rw [mpcVelProd_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
    Function.update_self, Function.update_self]
  exact congrArg (u z t k * ·) (Finset.prod_congr rfl fun c hc ↦ by
    have hcl : c ≠ l := (Finset.mem_erase.mp hc).1
    rw [Function.update_of_ne hcl, Function.update_of_ne hcl])

/-- Algebraic factoring of the erased velocity product when updating a distinct slot `l ≠ a`. -/
lemma prod_erase_update_both {n : ℕ} (u : Vec3 → ℝ → Vec3) (i : Fin n → Fin 3)
    {a l : Fin n} (hal : a ≠ l) (k : Fin 3) (t : ℝ) (xv : Fin n → Vec3) (z : Vec3) :
    (∏ c ∈ Finset.univ.erase a, u (Function.update xv l z c) t (Function.update i l k c)) =
      u z t k * ∏ c ∈ (Finset.univ.erase a).erase l, u (xv c) t (i c) := by
  have hl : l ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hal.symm, Finset.mem_univ l⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hl,
    Function.update_self, Function.update_self]
  exact congrArg (u z t k * ·) (Finset.prod_congr rfl fun c hc ↦ by
    have hcl : c ≠ l := (Finset.mem_erase.mp hc).1
    rw [Function.update_of_ne hcl, Function.update_of_ne hcl])

variable {Ωp : Type*} [MeasureSpace Ωp]

/-- Regularity predicate for an ensemble `(u, p, theta)` over `(Ωp, μ)` on open domains
`TSet × XSet`: every realization solves `IsClassicalChannelSystem nu alpha TSet XSet`, and all
`(n, m)` correlation and pressure products admit dominated differentiation under the ensemble
integral in time and up to second spatial order. -/
def IsRegularMPCEnsemble (μ : Measure Ωp) (nu alpha : ℝ) (TSet : Set ℝ) (XSet : Set Vec3)
    (u : Ωp → Vec3 → ℝ → Vec3) (p theta : Ωp → Vec3 → ℝ → ℝ) : Prop :=
  IsOpen TSet ∧ IsOpen XSet ∧
  (∀ w, IsClassicalChannelSystem nu alpha TSet XSet (u w) (p w) (theta w)) ∧
  (∀ (n m : ℕ) (i : Fin n → Fin 3), ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) →
    ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) → HasDominatedFDerivAt μ
      (fun s w ↦ mpcVelProd (u w) i s xv * mpcTempProd (theta w) s xt) t) ∧
  (∀ (n m : ℕ) (i : Fin n → Fin 3) (a : Fin n), ∀ t ∈ TSet, ∀ xv : Fin n → Vec3,
    (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
      (∀ k : Fin 3, HasDominatedFDerivAt μ (fun z w ↦ mpcVelProd (u w) (Fin.snoc i k) t
        (Fin.snoc (Function.update xv a z) z) * mpcTempProd (theta w) t xt) (xv a)) ∧
      HasDominatedFDerivAt μ (fun z w ↦ p w z t *
        (∏ c ∈ Finset.univ.erase a, u w (xv c) t (i c)) * mpcTempProd (theta w) t xt) (xv a) ∧
      HasDominatedLaplacianAt μ (fun z w ↦ mpcVelProd (u w) i t (Function.update xv a z) *
        mpcTempProd (theta w) t xt) (xv a)) ∧
  (∀ (n m : ℕ) (i : Fin n → Fin 3) (b : Fin m), ∀ t ∈ TSet, ∀ xv : Fin n → Vec3,
    (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
      (∀ k : Fin 3, HasDominatedFDerivAt μ (fun z w ↦ mpcVelProd (u w) (Fin.snoc i k) t
        (Fin.snoc xv z) * mpcTempProd (theta w) t (Function.update xt b z)) (xt b)) ∧
      HasDominatedLaplacianAt μ (fun z w ↦ mpcVelProd (u w) i t xv *
        mpcTempProd (theta w) t (Function.update xt b z)) (xt b)) ∧
  (∀ (n m : ℕ) (i : Fin n → Fin 3) (l : Fin n) (k : Fin 3), ∀ t ∈ TSet, ∀ xv : Fin n → Vec3,
    (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) → HasDominatedFDerivAt μ
      (fun z w ↦ mpcVelProd (u w) (Function.update i l k) t (Function.update xv l z) *
        mpcTempProd (theta w) t xt) (xv l)) ∧
  (∀ (n m : ℕ) (_ : 2 ≤ n) (i : Fin n → Fin 3) (a l : Fin n) (_ : a ≠ l) (k : Fin 3),
    ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3,
    (∀ d, xt d ∈ XSet) → HasDominatedFDerivAt μ (fun z w ↦ p w (xv a) t *
      (∏ c ∈ Finset.univ.erase a, u w (Function.update xv l z c) t (Function.update i l k c)) *
      mpcTempProd (theta w) t xt) (xv l))

/-- Definitional unfolding of `IsRegularMPCEnsemble`. -/
lemma isRegularMPCEnsemble_def (μ : Measure Ωp) (nu alpha : ℝ) (TSet : Set ℝ) (XSet : Set Vec3)
    (u : Ωp → Vec3 → ℝ → Vec3) (p theta : Ωp → Vec3 → ℝ → ℝ) :
    IsRegularMPCEnsemble μ nu alpha TSet XSet u p theta =
      (IsOpen TSet ∧ IsOpen XSet ∧
      (∀ w, IsClassicalChannelSystem nu alpha TSet XSet (u w) (p w) (theta w)) ∧
      (∀ (n m : ℕ) (i : Fin n → Fin 3), ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) →
        ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) → HasDominatedFDerivAt μ
          (fun s w ↦ mpcVelProd (u w) i s xv * mpcTempProd (theta w) s xt) t) ∧
      (∀ (n m : ℕ) (i : Fin n → Fin 3) (a : Fin n), ∀ t ∈ TSet, ∀ xv : Fin n → Vec3,
        (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
          (∀ k : Fin 3, HasDominatedFDerivAt μ (fun z w ↦ mpcVelProd (u w) (Fin.snoc i k) t
            (Fin.snoc (Function.update xv a z) z) * mpcTempProd (theta w) t xt) (xv a)) ∧
          HasDominatedFDerivAt μ (fun z w ↦ p w z t *
            (∏ c ∈ Finset.univ.erase a, u w (xv c) t (i c)) *
            mpcTempProd (theta w) t xt) (xv a) ∧
          HasDominatedLaplacianAt μ (fun z w ↦ mpcVelProd (u w) i t (Function.update xv a z) *
            mpcTempProd (theta w) t xt) (xv a)) ∧
      (∀ (n m : ℕ) (i : Fin n → Fin 3) (b : Fin m), ∀ t ∈ TSet, ∀ xv : Fin n → Vec3,
        (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
          (∀ k : Fin 3, HasDominatedFDerivAt μ (fun z w ↦ mpcVelProd (u w) (Fin.snoc i k) t
            (Fin.snoc xv z) * mpcTempProd (theta w) t (Function.update xt b z)) (xt b)) ∧
          HasDominatedLaplacianAt μ (fun z w ↦ mpcVelProd (u w) i t xv *
            mpcTempProd (theta w) t (Function.update xt b z)) (xt b)) ∧
      (∀ (n m : ℕ) (i : Fin n → Fin 3) (l : Fin n) (k : Fin 3), ∀ t ∈ TSet, ∀ xv : Fin n → Vec3,
        (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) → HasDominatedFDerivAt μ
          (fun z w ↦ mpcVelProd (u w) (Function.update i l k) t (Function.update xv l z) *
            mpcTempProd (theta w) t xt) (xv l)) ∧
      (∀ (n m : ℕ) (_ : 2 ≤ n) (i : Fin n → Fin 3) (a l : Fin n) (_ : a ≠ l) (k : Fin 3),
        ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3,
        (∀ d, xt d ∈ XSet) → HasDominatedFDerivAt μ (fun z w ↦ p w (xv a) t *
          (∏ c ∈ Finset.univ.erase a,
            u w (Function.update xv l z c) t (Function.update i l k c)) *
          mpcTempProd (theta w) t xt) (xv l))) := by rfl

/-- Characterization of `IsRegularMPCEnsemble`. -/
@[grind =]
lemma isRegularMPCEnsemble_iff {μ : Measure Ωp} {nu alpha : ℝ} {TSet : Set ℝ} {XSet : Set Vec3}
    {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ} :
    IsRegularMPCEnsemble μ nu alpha TSet XSet u p theta ↔
      IsOpen TSet ∧ IsOpen XSet ∧
      (∀ w, IsClassicalChannelSystem nu alpha TSet XSet (u w) (p w) (theta w)) ∧
      (∀ (n m : ℕ) (i : Fin n → Fin 3), ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) →
        ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) → HasDominatedFDerivAt μ
          (fun s w ↦ mpcVelProd (u w) i s xv * mpcTempProd (theta w) s xt) t) ∧
      (∀ (n m : ℕ) (i : Fin n → Fin 3) (a : Fin n), ∀ t ∈ TSet, ∀ xv : Fin n → Vec3,
        (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
          (∀ k : Fin 3, HasDominatedFDerivAt μ (fun z w ↦ mpcVelProd (u w) (Fin.snoc i k) t
            (Fin.snoc (Function.update xv a z) z) * mpcTempProd (theta w) t xt) (xv a)) ∧
          HasDominatedFDerivAt μ (fun z w ↦ p w z t *
            (∏ c ∈ Finset.univ.erase a, u w (xv c) t (i c)) *
            mpcTempProd (theta w) t xt) (xv a) ∧
          HasDominatedLaplacianAt μ (fun z w ↦ mpcVelProd (u w) i t (Function.update xv a z) *
            mpcTempProd (theta w) t xt) (xv a)) ∧
      (∀ (n m : ℕ) (i : Fin n → Fin 3) (b : Fin m), ∀ t ∈ TSet, ∀ xv : Fin n → Vec3,
        (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) →
          (∀ k : Fin 3, HasDominatedFDerivAt μ (fun z w ↦ mpcVelProd (u w) (Fin.snoc i k) t
            (Fin.snoc xv z) * mpcTempProd (theta w) t (Function.update xt b z)) (xt b)) ∧
          HasDominatedLaplacianAt μ (fun z w ↦ mpcVelProd (u w) i t xv *
            mpcTempProd (theta w) t (Function.update xt b z)) (xt b)) ∧
      (∀ (n m : ℕ) (i : Fin n → Fin 3) (l : Fin n) (k : Fin 3), ∀ t ∈ TSet, ∀ xv : Fin n → Vec3,
        (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3, (∀ d, xt d ∈ XSet) → HasDominatedFDerivAt μ
          (fun z w ↦ mpcVelProd (u w) (Function.update i l k) t (Function.update xv l z) *
            mpcTempProd (theta w) t xt) (xv l)) ∧
      (∀ (n m : ℕ) (_ : 2 ≤ n) (i : Fin n → Fin 3) (a l : Fin n) (_ : a ≠ l) (k : Fin 3),
        ∀ t ∈ TSet, ∀ xv : Fin n → Vec3, (∀ c, xv c ∈ XSet) → ∀ xt : Fin m → Vec3,
        (∀ d, xt d ∈ XSet) → HasDominatedFDerivAt μ (fun z w ↦ p w (xv a) t *
          (∏ c ∈ Finset.univ.erase a,
            u w (Function.update xv l z c) t (Function.update i l k c)) *
          mpcTempProd (theta w) t xt) (xv l)) := by exact Iff.rfl

/-- Openness of the temporal domain from `IsRegularMPCEnsemble`. -/
theorem IsRegularMPCEnsemble.isOpen_tSet {μ : Measure Ωp} {nu alpha : ℝ} {TSet : Set ℝ}
    {XSet : Set Vec3} {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    (h : IsRegularMPCEnsemble μ nu alpha TSet XSet u p theta) : IsOpen TSet := h.1

/-- Openness of the spatial domain from `IsRegularMPCEnsemble`. -/
theorem IsRegularMPCEnsemble.isOpen_xSet {μ : Measure Ωp} {nu alpha : ℝ} {TSet : Set ℝ}
    {XSet : Set Vec3} {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    (h : IsRegularMPCEnsemble μ nu alpha TSet XSet u p theta) : IsOpen XSet := h.2.1

/-- Realization-wise fluid–thermal solution from `IsRegularMPCEnsemble`. -/
theorem IsRegularMPCEnsemble.channelSystem {μ : Measure Ωp} {nu alpha : ℝ} {TSet : Set ℝ}
    {XSet : Set Vec3} {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    (h : IsRegularMPCEnsemble μ nu alpha TSet XSet u p theta) (w : Ωp) :
    IsClassicalChannelSystem nu alpha TSet XSet (u w) (p w) (theta w) := h.2.2.1 w

private lemma contDiffOn_vel_coord {nu alpha : ℝ} {TSet : Set ℝ} {XSet : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    {t : ℝ} (ht : t ∈ TSet) (j : Fin 3) :
    ContDiffOn ℝ 2 (fun x ↦ u x t j) XSet :=
  (proj j : Vec3 →L[ℝ] ℝ).contDiff.comp_contDiffOn
    ((isClassicalNavierStokesOn_iff.mp hsys.navierStokes t ht).1)

private lemma differentiableAt_vel_coord {nu alpha : ℝ} {TSet : Set ℝ} {XSet : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    (hX : IsOpen XSet) {t : ℝ} (ht : t ∈ TSet) {x : Vec3} (hx : x ∈ XSet) (j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ u y t j) x :=
  ((contDiffOn_vel_coord hsys ht j).differentiableOn (by norm_num)).differentiableAt
    (hX.mem_nhds hx)

private lemma differentiableAt_vel_time_coord {nu alpha : ℝ} {TSet : Set ℝ} {XSet : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    {t : ℝ} (ht : t ∈ TSet) {x : Vec3} (hx : x ∈ XSet) (j : Fin 3) :
    DifferentiableAt ℝ (fun s ↦ u x s j) t :=
  (proj j : Vec3 →L[ℝ] ℝ).differentiableAt.comp t
    ((isClassicalNavierStokesOn_iff.mp hsys.navierStokes t ht).2.2.2 x hx).1

private lemma differentiableAt_temp_space {nu alpha : ℝ} {TSet : Set ℝ} {XSet : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    (hX : IsOpen XSet) {t : ℝ} (ht : t ∈ TSet) {x : Vec3} (hx : x ∈ XSet) :
    DifferentiableAt ℝ (fun y ↦ theta y t) x :=
  ((hsys.thermalEnergy.contDiffOn ht).differentiableOn (by norm_num)).differentiableAt
    (hX.mem_nhds hx)

private lemma differentiableAt_press_space {nu alpha : ℝ} {TSet : Set ℝ} {XSet : Set Vec3}
    {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    (hX : IsOpen XSet) {t : ℝ} (ht : t ∈ TSet) {x : Vec3} (hx : x ∈ XSet) :
    DifferentiableAt ℝ (fun y ↦ p y t) x :=
  (isClassicalNavierStokesOn_iff.mp hsys.navierStokes t ht).2.2.1.differentiableAt
    (hX.mem_nhds hx)

/-- Any finite ensemble (`[Finite Ωp] [MeasurableSingletonClass Ωp]`) with finite measure where
every realization satisfies `IsClassicalChannelSystem` automatically satisfies
`IsRegularMPCEnsemble`. -/
theorem isRegularMPCEnsemble_of_finite [Finite Ωp] [MeasurableSingletonClass Ωp]
    {μ : Measure Ωp} [IsFiniteMeasure μ] {nu alpha : ℝ} {TSet : Set ℝ} {XSet : Set Vec3}
    (hT : IsOpen TSet) (hX : IsOpen XSet)
    {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    (hsys : ∀ w, IsClassicalChannelSystem nu alpha TSet XSet (u w) (p w) (theta w)) :
    IsRegularMPCEnsemble μ nu alpha TSet XSet u p theta := by
  refine isRegularMPCEnsemble_iff.mpr ⟨hT, hX, hsys, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m i t ht xv hxv xt hxt
    refine hasDominatedFDerivAt_of_finite fun w ↦ ?_
    have hv : DifferentiableAt ℝ (fun s ↦ mpcVelProd (u w) i s xv) t := by
      simp only [mpcVelProd_apply]
      exact DifferentiableAt.fun_finsetProd fun c _ ↦
        differentiableAt_vel_time_coord (hsys w) ht (hxv c) (i c)
    have hth : DifferentiableAt ℝ (fun s ↦ mpcTempProd (theta w) s xt) t := by
      simp only [mpcTempProd_apply]
      exact DifferentiableAt.fun_finsetProd fun d _ ↦
        (hsys w).thermalEnergy.differentiableAt_time ht (hxt d)
    exact hv.fun_mul hth
  · intro n m i a t ht xv hxv xt hxt
    refine ⟨fun k ↦ hasDominatedFDerivAt_of_finite fun w ↦ ?_,
      hasDominatedFDerivAt_of_finite fun w ↦ ?_,
      hasDominatedLaplacianAt_of_finite hX (hxv a) fun w ↦ ?_⟩
    · simp_rw [mpcVelProd_snoc_update]
      exact (((differentiableAt_vel_coord (hsys w) hX ht (hxv a) (i a)).fun_mul
        (differentiableAt_vel_coord (hsys w) hX ht (hxv a) k)).fun_mul
        (differentiableAt_const _)).fun_mul (differentiableAt_const _)
    · exact ((differentiableAt_press_space (hsys w) hX ht (hxv a)).fun_mul
        (differentiableAt_const _)).fun_mul (differentiableAt_const _)
    · simp_rw [mpcVelProd_update, mul_assoc]
      exact (contDiffOn_vel_coord (hsys w) ht (i a)).mul contDiffOn_const
  · intro n m i b t ht xv hxv xt hxt
    refine ⟨fun k ↦ hasDominatedFDerivAt_of_finite fun w ↦ ?_,
      hasDominatedLaplacianAt_of_finite hX (hxt b) fun w ↦ ?_⟩
    · simp_rw [mpcVelProd_snoc, mpcTempProd_update]
      exact ((differentiableAt_const _).fun_mul
        (differentiableAt_vel_coord (hsys w) hX ht (hxt b) k)).fun_mul
        ((differentiableAt_temp_space (hsys w) hX ht (hxt b)).fun_mul (differentiableAt_const _))
    · simp_rw [mpcTempProd_update]
      exact contDiffOn_const.mul (((hsys w).thermalEnergy.contDiffOn ht).mul contDiffOn_const)
  · intro n m i l k t ht xv hxv xt hxt
    refine hasDominatedFDerivAt_of_finite fun w ↦ ?_
    simp_rw [mpcVelProd_update_both, mul_assoc]
    exact (differentiableAt_vel_coord (hsys w) hX ht (hxv l) k).fun_mul (differentiableAt_const _)
  · intro n m _ i a l hal k t ht xv hxv xt hxt
    refine hasDominatedFDerivAt_of_finite fun w ↦ ?_
    simp_rw [prod_erase_update_both _ _ hal]
    exact ((differentiableAt_const _).fun_mul
      ((differentiableAt_vel_coord (hsys w) hX ht (hxv l) k).fun_mul
        (differentiableAt_const _))).fun_mul (differentiableAt_const _)

end EnsembleRegularity

/-! ### 3. Pointwise realization identities (Appendix A) -/

section PointwiseRealization

private lemma vec3_eq_sum_single (v : Vec3) : v = ∑ k : Fin 3, v k • single k (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three]

/-- Coordinate `j : Fin 3` of the incompressible Navier–Stokes momentum equation in
`IsClassicalChannelSystem`, expressed via `deriv`, `coordDeriv`, and `Δ`. -/
theorem IsClassicalChannelSystem.momentum_coord_eq {nu alpha : ℝ} {TSet : Set ℝ}
    {XSet : Set Vec3} {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    (hX : IsOpen XSet) {t : ℝ} (ht : t ∈ TSet) {x : Vec3} (hx : x ∈ XSet) (j : Fin 3) :
    deriv (fun s ↦ u x s j) t +
      (∑ k : Fin 3, u x t k * coordDeriv (fun y ↦ u y t j) k x) +
      coordDeriv (fun y ↦ p y t) j x -
      nu * Δ (fun y ↦ u y t j) x = 0 := by
  obtain ⟨hu_cd, _, _, hmom⟩ := isClassicalNavierStokesOn_iff.mp hsys.navierStokes t ht
  obtain ⟨hu_t, heq⟩ := hmom x hx
  have hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x :=
    (hu_cd.differentiableOn (by norm_num)).differentiableAt (hX.mem_nhds hx)
  have hu_cd_x : ContDiffAt ℝ 2 (fun y ↦ u y t) x := hu_cd.contDiffAt (hX.mem_nhds hx)
  have hdt : deriv (fun s ↦ u x s j) t = (deriv (fun s ↦ u x s) t) j :=
    ((proj j : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hu_t.hasDerivAt).deriv
  have hconv : (directionalConvection (fun y ↦ u y t) (fun y ↦ u y t) x) j =
      ∑ k : Fin 3, u x t k * coordDeriv (fun y ↦ u y t j) k x := by
    rw [directionalConvection_apply]
    have hcomp : fderiv ℝ (fun y ↦ u y t j) x =
        (proj j : Vec3 →L[ℝ] ℝ).comp (fderiv ℝ (fun y ↦ u y t) x) :=
      ((proj j : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp x hu_x.hasFDerivAt).fderiv
    have hproj : (fderiv ℝ (fun y ↦ u y t) x (u x t)) j =
        fderiv ℝ (fun y ↦ u y t j) x (u x t) := by rw [hcomp]; rfl
    rw [hproj]
    conv_lhs => rw [vec3_eq_sum_single (u x t), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, coordDeriv_apply]
  have hlap : (Δ (fun y ↦ u y t) x) j = Δ (fun y ↦ u y t j) x :=
    (hu_cd_x.laplacian_CLM_comp_left (l := (proj j : Vec3 →L[ℝ] ℝ))).symm
  have hgrad : (∇ (fun y ↦ p y t) x) j = coordDeriv (fun y ↦ p y t) j x := by
    have hinner : (∇ (fun y ↦ p y t) x) j = ⟪∇ (fun y ↦ p y t) x, single j (1 : ℝ)⟫_ℝ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [hinner, inner_gradient_left, coordDeriv_apply]
  have hcoord := congr_arg (fun v : Vec3 ↦ v j) heq
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
  change (deriv (fun s ↦ u x s) t) j +
      (directionalConvection (fun y ↦ u y t) (fun y ↦ u y t) x) j -
      nu * (Δ (fun y ↦ u y t) x) j + (∇ (fun y ↦ p y t) x) j = 0 at hcoord
  rw [← hdt, hconv, hlap, hgrad] at hcoord
  linarith

/-- Sum of diagonal spatial velocity derivatives vanishes on `XSet` by incompressibility. -/
theorem IsClassicalChannelSystem.sum_coordDeriv_eq_zero {nu alpha : ℝ} {TSet : Set ℝ}
    {XSet : Set Vec3} {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    (hX : IsOpen XSet) {t : ℝ} (ht : t ∈ TSet) {x : Vec3} (hx : x ∈ XSet) :
    ∑ k : Fin 3, coordDeriv (fun y ↦ u y t k) k x = 0 := by
  have hu_cd := (isClassicalNavierStokesOn_iff.mp hsys.navierStokes t ht).1
  have hu_x : DifferentiableAt ℝ (fun y ↦ u y t) x :=
    (hu_cd.differentiableOn (by norm_num)).differentiableAt (hX.mem_nhds hx)
  rw [← spatialDiv_eq_sum_coordDeriv]
  have hsp : spatialDiv (fun y ↦ u y t) x = pointwiseDiv (fun y ↦ u y t) x := by
    rw [spatialDiv_apply, pointwiseDiv_apply]
    let b := basisFun (Fin 3) ℝ
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hb : b.toBasis k = single k (1 : ℝ) := by simp [b]
    have hcomp : fderiv ℝ (fun y ↦ u y t k) x =
        (proj k : Vec3 →L[ℝ] ℝ).comp (fderiv ℝ (fun y ↦ u y t) x) :=
      ((proj k : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp x hu_x.hasFDerivAt).fderiv
    rw [hb, hcomp]; simp [b]
  rw [hsp, hsys.pointwiseDiv_eq_zero ht hx]

/-- Product rule for the temporal derivative of the `(n, m)` instantaneous velocity–temperature
product `mpcVelProd u i · xv * mpcTempProd theta · xt`. -/
theorem IsClassicalChannelSystem.deriv_mpcVelProd_mul_mpcTempProd {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    {n m : ℕ} (i : Fin n → Fin 3) {t : ℝ} (ht : t ∈ TSet)
    {xv : Fin n → Vec3} (hxv : ∀ c, xv c ∈ XSet)
    {xt : Fin m → Vec3} (hxt : ∀ d, xt d ∈ XSet) :
    deriv (fun s ↦ mpcVelProd u i s xv * mpcTempProd theta s xt) t =
      (∑ a : Fin n, deriv (fun s ↦ u (xv a) s (i a)) t *
        (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) * mpcTempProd theta t xt) +
      (∑ b : Fin m, timeDeriv theta (xt b) t * mpcVelProd u i t xv *
        ∏ d ∈ Finset.univ.erase b, theta (xt d) t) := by
  have hv_diff : ∀ c : Fin n, DifferentiableAt ℝ (fun s ↦ u (xv c) s (i c)) t :=
    fun c ↦ differentiableAt_vel_time_coord hsys ht (hxv c) (i c)
  have ht_diff : ∀ d : Fin m, DifferentiableAt ℝ (fun s ↦ theta (xt d) s) t :=
    fun d ↦ hsys.thermalEnergy.differentiableAt_time ht (hxt d)
  have hv_prod_diff : DifferentiableAt ℝ (fun s ↦ mpcVelProd u i s xv) t := by
    simp only [mpcVelProd_apply]
    exact DifferentiableAt.fun_finsetProd fun c _ ↦ hv_diff c
  have ht_prod_diff : DifferentiableAt ℝ (fun s ↦ mpcTempProd theta s xt) t := by
    simp only [mpcTempProd_apply]
    exact DifferentiableAt.fun_finsetProd fun d _ ↦ ht_diff d
  rw [deriv_fun_mul hv_prod_diff ht_prod_diff]
  have hdv : deriv (fun s ↦ mpcVelProd u i s xv) t =
      ∑ a : Fin n, (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) *
        deriv (fun s ↦ u (xv a) s (i a)) t := by
    simp only [mpcVelProd_apply]
    rw [deriv_fun_finsetProd fun c _ ↦ hv_diff c]; simp [smul_eq_mul]
  have hdt : deriv (fun s ↦ mpcTempProd theta s xt) t =
      ∑ b : Fin m, (∏ d ∈ Finset.univ.erase b, theta (xt d) t) *
        timeDeriv theta (xt b) t := by
    simp only [mpcTempProd_apply, timeDeriv_apply]
    rw [deriv_fun_finsetProd fun d _ ↦ ht_diff d]; simp [smul_eq_mul]
  rw [hdv, hdt, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
  · refine Finset.sum_congr rfl fun b _ ↦ ?_; ring

/-- Convective divergence identity at velocity slot `a : Fin n` using incompressibility
`pointwiseDiv (u · t) (xv a) = 0`. -/
theorem IsClassicalChannelSystem.sum_coordDeriv_mpcVel_convection {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    (hX : IsOpen XSet) {n m : ℕ} (i : Fin n → Fin 3) {t : ℝ} (ht : t ∈ TSet)
    {xv : Fin n → Vec3} (hxv : ∀ c, xv c ∈ XSet) (xt : Fin m → Vec3) (a : Fin n) :
    (∑ k : Fin 3, coordDeriv (fun z ↦ mpcVelProd u (Fin.snoc i k) t
        (Fin.snoc (Function.update xv a z) z) * mpcTempProd theta t xt) k (xv a)) =
      (∑ k : Fin 3, u (xv a) t k * coordDeriv (fun y ↦ u y t (i a)) k (xv a)) *
        (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) * mpcTempProd theta t xt := by
  let rest : ℝ := (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) * mpcTempProd theta t xt
  have hterm : ∀ k : Fin 3, coordDeriv (fun z ↦ mpcVelProd u (Fin.snoc i k) t
        (Fin.snoc (Function.update xv a z) z) * mpcTempProd theta t xt) k (xv a) =
      (coordDeriv (fun y ↦ u y t (i a)) k (xv a) * u (xv a) t k +
        u (xv a) t (i a) * coordDeriv (fun y ↦ u y t k) k (xv a)) * rest := fun k ↦ by
    have hfun : (fun z ↦ mpcVelProd u (Fin.snoc i k) t
        (Fin.snoc (Function.update xv a z) z) * mpcTempProd theta t xt) =
        fun z ↦ (u z t (i a) * u z t k) * rest := by
      ext z; simp only [mpcVelProd_snoc_update, rest, mul_assoc]
    have hda := differentiableAt_vel_coord hsys hX ht (hxv a) (i a)
    have hdk := differentiableAt_vel_coord hsys hX ht (hxv a) k
    rw [coordDeriv_apply, hfun, ((hda.hasFDerivAt.fun_mul hdk.hasFDerivAt).mul_const rest).fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, ← coordDeriv_apply]; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsys.sum_coordDeriv_eq_zero hX ht (hxv a), mul_zero, add_zero]
  have hcomm : (∑ k : Fin 3, coordDeriv (fun y ↦ u y t (i a)) k (xv a) * u (xv a) t k) =
      ∑ k : Fin 3, u (xv a) t k * coordDeriv (fun y ↦ u y t (i a)) k (xv a) :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hcomm]; simp only [rest, mul_assoc]

/-- Pressure gradient factoring at velocity slot `a : Fin n`. -/
theorem IsClassicalChannelSystem.coordDeriv_mpcPress_factor {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    (hX : IsOpen XSet) {n m : ℕ} (i : Fin n → Fin 3) {t : ℝ} (ht : t ∈ TSet)
    {xv : Fin n → Vec3} (hxv : ∀ c, xv c ∈ XSet) (xt : Fin m → Vec3) (a : Fin n) :
    coordDeriv (fun z ↦ p z t * (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) *
        mpcTempProd theta t xt) (i a) (xv a) =
      coordDeriv (fun y ↦ p y t) (i a) (xv a) *
        (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) * mpcTempProd theta t xt := by
  let rest : ℝ := (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) * mpcTempProd theta t xt
  have hfun : (fun z ↦ p z t * (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) *
      mpcTempProd theta t xt) = fun z ↦ p z t * rest := by ext z; simp only [rest, mul_assoc]
  have hdp := differentiableAt_press_space hsys hX ht (hxv a)
  rw [coordDeriv_apply, hfun, (hdp.hasFDerivAt.mul_const rest).fderiv]
  simp only [smul_apply, smul_eq_mul, ← coordDeriv_apply, rest, mul_assoc]; ring

/-- Viscous Laplacian factoring at velocity slot `a : Fin n`. -/
theorem IsClassicalChannelSystem.laplacian_mpcVel_factor {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    (hX : IsOpen XSet) {n m : ℕ} (i : Fin n → Fin 3) {t : ℝ} (ht : t ∈ TSet)
    {xv : Fin n → Vec3} (hxv : ∀ c, xv c ∈ XSet) (xt : Fin m → Vec3) (a : Fin n) :
    Δ (fun z ↦ mpcVelProd u i t (Function.update xv a z) * mpcTempProd theta t xt) (xv a) =
      Δ (fun y ↦ u y t (i a)) (xv a) *
        (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) * mpcTempProd theta t xt := by
  let rest : ℝ := (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) * mpcTempProd theta t xt
  have hfun : (fun z ↦ mpcVelProd u i t (Function.update xv a z) * mpcTempProd theta t xt) =
      rest • (fun z ↦ u z t (i a)) := by
    ext z; simp only [mpcVelProd_update, rest, Pi.smul_apply, smul_eq_mul]; ring
  have hcd := (contDiffOn_vel_coord hsys ht (i a)).contDiffAt (hX.mem_nhds (hxv a))
  rw [hfun, laplacian_smul rest hcd, smul_eq_mul]; simp only [rest]; ring

/-- Convective divergence identity at temperature slot `b : Fin m` using incompressibility
`pointwiseDiv (u · t) (xt b) = 0`. -/
theorem IsClassicalChannelSystem.sum_coordDeriv_mpcTemp_convection {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    (hX : IsOpen XSet) {n m : ℕ} (i : Fin n → Fin 3) {t : ℝ} (ht : t ∈ TSet)
    (xv : Fin n → Vec3) {xt : Fin m → Vec3} (hxt : ∀ d, xt d ∈ XSet) (b : Fin m) :
    (∑ k : Fin 3, coordDeriv (fun z ↦ mpcVelProd u (Fin.snoc i k) t (Fin.snoc xv z) *
        mpcTempProd theta t (Function.update xt b z)) k (xt b)) =
      (∑ k : Fin 3, u (xt b) t k * coordDeriv (fun y ↦ theta y t) k (xt b)) *
        mpcVelProd u i t xv * (∏ d ∈ Finset.univ.erase b, theta (xt d) t) := by
  let rest : ℝ := mpcVelProd u i t xv * (∏ d ∈ Finset.univ.erase b, theta (xt d) t)
  have hterm : ∀ k : Fin 3, coordDeriv (fun z ↦ mpcVelProd u (Fin.snoc i k) t
        (Fin.snoc xv z) * mpcTempProd theta t (Function.update xt b z)) k (xt b) =
      (coordDeriv (fun y ↦ theta y t) k (xt b) * u (xt b) t k +
        theta (xt b) t * coordDeriv (fun y ↦ u y t k) k (xt b)) * rest := fun k ↦ by
    have hfun : (fun z ↦ mpcVelProd u (Fin.snoc i k) t (Fin.snoc xv z) *
        mpcTempProd theta t (Function.update xt b z)) = fun z ↦ (theta z t * u z t k) * rest := by
      ext z; simp only [mpcVelProd_snoc, mpcTempProd_update, rest]; ring
    have hdt := differentiableAt_temp_space hsys hX ht (hxt b)
    have hdk := differentiableAt_vel_coord hsys hX ht (hxt b) k
    rw [coordDeriv_apply, hfun, ((hdt.hasFDerivAt.fun_mul hdk.hasFDerivAt).mul_const rest).fderiv]
    simp only [smul_apply, add_apply, smul_eq_mul, ← coordDeriv_apply]; ring
  simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsys.sum_coordDeriv_eq_zero hX ht (hxt b), mul_zero, add_zero]
  have hcomm : (∑ k : Fin 3, coordDeriv (fun y ↦ theta y t) k (xt b) * u (xt b) t k) =
      ∑ k : Fin 3, u (xt b) t k * coordDeriv (fun y ↦ theta y t) k (xt b) :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hcomm]; simp only [rest, mul_assoc]

/-- Thermal diffusivity Laplacian factoring at temperature slot `b : Fin m`. -/
theorem IsClassicalChannelSystem.laplacian_mpcTemp_factor {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    (hX : IsOpen XSet) {n m : ℕ} (i : Fin n → Fin 3) {t : ℝ} (ht : t ∈ TSet)
    (xv : Fin n → Vec3) {xt : Fin m → Vec3} (hxt : ∀ d, xt d ∈ XSet) (b : Fin m) :
    Δ (fun z ↦ mpcVelProd u i t xv * mpcTempProd theta t (Function.update xt b z)) (xt b) =
      Δ (fun y ↦ theta y t) (xt b) * mpcVelProd u i t xv *
        (∏ d ∈ Finset.univ.erase b, theta (xt d) t) := by
  let rest : ℝ := mpcVelProd u i t xv * (∏ d ∈ Finset.univ.erase b, theta (xt d) t)
  have hfun : (fun z ↦ mpcVelProd u i t xv * mpcTempProd theta t (Function.update xt b z)) =
      rest • (fun z ↦ theta z t) := by
    ext z; simp only [mpcTempProd_update, rest, Pi.smul_apply, smul_eq_mul]; ring
  have hcd := (hsys.thermalEnergy.contDiffOn ht).contDiffAt (hX.mem_nhds (hxt b))
  rw [hfun, laplacian_smul rest hcd, smul_eq_mul]; simp only [rest]; ring

private noncomputable def ptVelTerm (nu : ℝ) (u : Vec3 → ℝ → Vec3) (p theta : Vec3 → ℝ → ℝ)
    {n m : ℕ} (i : Fin n → Fin 3) (t : ℝ) (xv : Fin n → Vec3) (xt : Fin m → Vec3)
    (a : Fin n) : ℝ :=
  (∑ k : Fin 3, coordDeriv (fun z ↦ mpcVelProd u (Fin.snoc i k) t
      (Fin.snoc (Function.update xv a z) z) * mpcTempProd theta t xt) k (xv a)) +
    coordDeriv (fun z ↦ p z t * (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) *
      mpcTempProd theta t xt) (i a) (xv a) -
    nu * Δ (fun z ↦ mpcVelProd u i t (Function.update xv a z) * mpcTempProd theta t xt) (xv a)

private noncomputable def ptTempTerm (alpha : ℝ) (u : Vec3 → ℝ → Vec3) (theta : Vec3 → ℝ → ℝ)
    {n m : ℕ} (i : Fin n → Fin 3) (t : ℝ) (xv : Fin n → Vec3) (xt : Fin m → Vec3)
    (b : Fin m) : ℝ :=
  (∑ k : Fin 3, coordDeriv (fun z ↦ mpcVelProd u (Fin.snoc i k) t (Fin.snoc xv z) *
      mpcTempProd theta t (Function.update xt b z)) k (xt b)) -
    alpha * Δ (fun z ↦ mpcVelProd u i t xv * mpcTempProd theta t (Function.update xt b z))
      (xt b)

/-- Full pointwise realization identity for a single solution `(u, p, theta)` of
`IsClassicalChannelSystem` prior to ensemble averaging. -/
theorem IsClassicalChannelSystem.realization_mpc_eq {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    (hX : IsOpen XSet) {n m : ℕ} (i : Fin n → Fin 3) {t : ℝ} (ht : t ∈ TSet)
    {xv : Fin n → Vec3} (hxv : ∀ c, xv c ∈ XSet)
    {xt : Fin m → Vec3} (hxt : ∀ d, xt d ∈ XSet) :
    deriv (fun s ↦ mpcVelProd u i s xv * mpcTempProd theta s xt) t +
      (∑ a : Fin n, ((∑ k : Fin 3, coordDeriv (fun z ↦ mpcVelProd u (Fin.snoc i k) t
            (Fin.snoc (Function.update xv a z) z) * mpcTempProd theta t xt) k (xv a)) +
        coordDeriv (fun z ↦ p z t * (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) *
          mpcTempProd theta t xt) (i a) (xv a) -
        nu * Δ (fun z ↦ mpcVelProd u i t (Function.update xv a z) * mpcTempProd theta t xt)
          (xv a))) +
      (∑ b : Fin m, ((∑ k : Fin 3, coordDeriv (fun z ↦ mpcVelProd u (Fin.snoc i k) t
            (Fin.snoc xv z) * mpcTempProd theta t (Function.update xt b z)) k (xt b)) -
        alpha * Δ (fun z ↦ mpcVelProd u i t xv * mpcTempProd theta t (Function.update xt b z))
          (xt b))) = 0 := by
  change deriv (fun s ↦ mpcVelProd u i s xv * mpcTempProd theta s xt) t +
      (∑ a : Fin n, ptVelTerm nu u p theta i t xv xt a) +
      (∑ b : Fin m, ptTempTerm alpha u theta i t xv xt b) = 0
  rw [hsys.deriv_mpcVelProd_mul_mpcTempProd i ht hxv hxt]
  have hvel : ∀ a : Fin n, deriv (fun s ↦ u (xv a) s (i a)) t *
      (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) * mpcTempProd theta t xt +
      ptVelTerm nu u p theta i t xv xt a = 0 := fun a ↦ by
    simp only [ptVelTerm]
    rw [hsys.sum_coordDeriv_mpcVel_convection hX i ht hxv xt a,
      hsys.coordDeriv_mpcPress_factor hX i ht hxv xt a,
      hsys.laplacian_mpcVel_factor hX i ht hxv xt a]
    calc _ = (deriv (fun s ↦ u (xv a) s (i a)) t +
            (∑ k : Fin 3, u (xv a) t k * coordDeriv (fun y ↦ u y t (i a)) k (xv a)) +
            coordDeriv (fun y ↦ p y t) (i a) (xv a) -
            nu * Δ (fun y ↦ u y t (i a)) (xv a)) *
          ((∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) * mpcTempProd theta t xt) := by ring
      _ = 0 := by rw [hsys.momentum_coord_eq hX ht (hxv a) (i a), zero_mul]
  have htemp : ∀ b : Fin m, timeDeriv theta (xt b) t * mpcVelProd u i t xv *
      (∏ d ∈ Finset.univ.erase b, theta (xt d) t) +
      ptTempTerm alpha u theta i t xv xt b = 0 := fun b ↦ by
    simp only [ptTempTerm]
    rw [hsys.sum_coordDeriv_mpcTemp_convection hX i ht xv hxt b,
      hsys.laplacian_mpcTemp_factor hX i ht xv hxt b]
    calc _ = (timeDeriv theta (xt b) t +
            (∑ k : Fin 3, u (xt b) t k * coordDeriv (fun y ↦ theta y t) k (xt b)) -
            alpha * Δ (fun y ↦ theta y t) (xt b)) *
          (mpcVelProd u i t xv * ∏ d ∈ Finset.univ.erase b, theta (xt d) t) := by ring
      _ = 0 := by rw [hsys.thermalEnergy.energy_eq ht (hxt b), zero_mul]
  have hsum_v : (∑ a : Fin n, deriv (fun s ↦ u (xv a) s (i a)) t *
      (∏ c ∈ Finset.univ.erase a, u (xv c) t (i c)) * mpcTempProd theta t xt) +
      (∑ a : Fin n, ptVelTerm nu u p theta i t xv xt a) = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun a _ ↦ hvel a
  have hsum_t : (∑ b : Fin m, timeDeriv theta (xt b) t * mpcVelProd u i t xv *
      ∏ d ∈ Finset.univ.erase b, theta (xt d) t) +
      (∑ b : Fin m, ptTempTerm alpha u theta i t xv xt b) = 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun b _ ↦ htemp b
  linarith

/-- Pointwise realization identity for the first MPC continuity equation. -/
theorem IsClassicalChannelSystem.realization_mpcCont1_eq {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    (hX : IsOpen XSet) {n m : ℕ} (i : Fin n → Fin 3) (l : Fin n) {t : ℝ} (ht : t ∈ TSet)
    {xv : Fin n → Vec3} (hxv : ∀ c, xv c ∈ XSet) (xt : Fin m → Vec3) :
    ∑ k : Fin 3, coordDeriv (fun z ↦ mpcVelProd u (Function.update i l k) t
        (Function.update xv l z) * mpcTempProd theta t xt) k (xv l) = 0 := by
  let rest : ℝ := (∏ c ∈ Finset.univ.erase l, u (xv c) t (i c)) * mpcTempProd theta t xt
  have hterm : ∀ k : Fin 3, coordDeriv (fun z ↦ mpcVelProd u (Function.update i l k) t
        (Function.update xv l z) * mpcTempProd theta t xt) k (xv l) =
      coordDeriv (fun y ↦ u y t k) k (xv l) * rest := fun k ↦ by
    have hfun : (fun z ↦ mpcVelProd u (Function.update i l k) t (Function.update xv l z) *
        mpcTempProd theta t xt) = fun z ↦ u z t k * rest := by
      ext z; simp only [mpcVelProd_update_both, rest, mul_assoc]
    have hdk := differentiableAt_vel_coord hsys hX ht (hxv l) k
    rw [coordDeriv_apply, hfun, (hdk.hasFDerivAt.mul_const rest).fderiv]
    simp only [smul_apply, smul_eq_mul, ← coordDeriv_apply]; ring
  simp_rw [hterm, ← Finset.sum_mul, hsys.sum_coordDeriv_eq_zero hX ht (hxv l), zero_mul]

/-- Pointwise realization identity for the second MPC continuity equation (`2 ≤ n`, `a ≠ l`). -/
theorem IsClassicalChannelSystem.realization_mpcCont2_eq {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} {u : Vec3 → ℝ → Vec3} {p theta : Vec3 → ℝ → ℝ}
    (hsys : IsClassicalChannelSystem nu alpha TSet XSet u p theta)
    (hX : IsOpen XSet) {n m : ℕ} (i : Fin n → Fin 3) {a l : Fin n} (hal : a ≠ l)
    {t : ℝ} (ht : t ∈ TSet) {xv : Fin n → Vec3} (hxv : ∀ c, xv c ∈ XSet)
    (xt : Fin m → Vec3) :
    ∑ k : Fin 3, coordDeriv (fun z ↦ p (xv a) t * (∏ c ∈ Finset.univ.erase a,
        u (Function.update xv l z c) t (Function.update i l k c)) *
        mpcTempProd theta t xt) k (xv l) = 0 := by
  let rest : ℝ := p (xv a) t *
    (∏ c ∈ (Finset.univ.erase a).erase l, u (xv c) t (i c)) * mpcTempProd theta t xt
  have hterm : ∀ k : Fin 3, coordDeriv (fun z ↦ p (xv a) t * (∏ c ∈ Finset.univ.erase a,
        u (Function.update xv l z c) t (Function.update i l k c)) *
        mpcTempProd theta t xt) k (xv l) =
      coordDeriv (fun y ↦ u y t k) k (xv l) * rest := fun k ↦ by
    have hfun : (fun z ↦ p (xv a) t * (∏ c ∈ Finset.univ.erase a,
        u (Function.update xv l z c) t (Function.update i l k c)) *
        mpcTempProd theta t xt) = fun z ↦ u z t k * rest := by
      ext z; simp only [prod_erase_update_both _ _ hal, rest]; ring
    have hdk := differentiableAt_vel_coord hsys hX ht (hxv l) k
    rw [coordDeriv_apply, hfun, (hdk.hasFDerivAt.mul_const rest).fderiv]
    simp only [smul_apply, smul_eq_mul, ← coordDeriv_apply]; ring
  simp_rw [hterm, ← Finset.sum_mul, hsys.sum_coordDeriv_eq_zero hX ht (hxv l), zero_mul]

end PointwiseRealization

/-! ### 4. Ensemble-averaged MPC hierarchy and continuity equations -/

section EnsembleHierarchy

variable {Ωp : Type*} [MeasureSpace Ωp]

private lemma ensemble_mpcVelTerm_eq {μ : Measure Ωp} {nu : ℝ} {n m : ℕ}
    {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    {i : Fin n → Fin 3} {t : ℝ} {xv : Fin n → Vec3} {xt : Fin m → Vec3} {a : Fin n}
    (hconv : ∀ k : Fin 3, HasDominatedFDerivAt μ
      (fun z w ↦ mpcVelProd (u w) (Fin.snoc i k) t (Fin.snoc (Function.update xv a z) z) *
        mpcTempProd (theta w) t xt) (xv a))
    (hpress : HasDominatedFDerivAt μ
      (fun z w ↦ p w z t * (∏ c ∈ Finset.univ.erase a, u w (xv c) t (i c)) *
        mpcTempProd (theta w) t xt) (xv a))
    (hlap : HasDominatedLaplacianAt μ
      (fun z w ↦ mpcVelProd (u w) i t (Function.update xv a z) * mpcTempProd (theta w) t xt)
      (xv a)) :
    Integrable (fun w ↦ ptVelTerm nu (u w) (p w) (theta w) i t xv xt a) μ ∧
      mpcVelTerm (ensembleMPCHierarchy μ u p theta) nu n m i t xv xt a =
        ∫ w, ptVelTerm nu (u w) (p w) (theta w) i t xv xt a ∂μ := by
  have hconv_int : Integrable (fun w ↦ ∑ k : Fin 3,
      coordDeriv (fun z ↦ mpcVelProd (u w) (Fin.snoc i k) t
        (Fin.snoc (Function.update xv a z) z) * mpcTempProd (theta w) t xt) k (xv a)) μ :=
    integrable_finsetSum _ fun k _ ↦ (hconv k).integrable_coordDeriv k
  have hpress_int : Integrable (fun w ↦ coordDeriv (fun z ↦ p w z t *
      (∏ c ∈ Finset.univ.erase a, u w (xv c) t (i c)) * mpcTempProd (theta w) t xt)
      (i a) (xv a)) μ := hpress.integrable_coordDeriv (i a)
  have hlap_int : Integrable (fun w ↦ nu * Δ (fun z ↦
      mpcVelProd (u w) i t (Function.update xv a z) * mpcTempProd (theta w) t xt) (xv a)) μ :=
    hlap.integrable_laplacian.const_mul nu
  refine ⟨(hconv_int.add hpress_int).sub hlap_int, ?_⟩
  have h1 : (∑ k : Fin 3, coordDeriv (fun z ↦ (ensembleMPCHierarchy μ u p theta).H (n + 1) m
        (Fin.snoc i k) t (Fin.snoc (Function.update xv a z) z) xt) k (xv a)) =
      ∫ w, (∑ k : Fin 3, coordDeriv (fun z ↦ mpcVelProd (u w) (Fin.snoc i k) t
        (Fin.snoc (Function.update xv a z) z) * mpcTempProd (theta w) t xt) k (xv a)) ∂μ := by
    symm
    rw [integral_finsetSum _ fun k _ ↦ (hconv k).integrable_coordDeriv k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ensembleMPCHierarchy_H, mpcCorr_apply, ensembleAvg_apply]
    exact ((hconv k).coordDeriv_integral k).symm
  have h2 : coordDeriv (fun z ↦ (ensembleMPCHierarchy μ u p theta).I n m a i t
        (Function.update xv a z) xt) (i a) (xv a) =
      ∫ w, coordDeriv (fun z ↦ p w z t * (∏ c ∈ Finset.univ.erase a, u w (xv c) t (i c)) *
        mpcTempProd (theta w) t xt) (i a) (xv a) ∂μ := by
    have harg : (fun z ↦ (ensembleMPCHierarchy μ u p theta).I n m a i t
          (Function.update xv a z) xt) =
        fun z ↦ ∫ w, p w z t * (∏ c ∈ Finset.univ.erase a, u w (xv c) t (i c)) *
          mpcTempProd (theta w) t xt ∂μ := by
      ext z
      simp only [ensembleMPCHierarchy_I, mpcPressCorr_apply, ensembleAvg_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      dsimp only
      rw [Function.update_self]
      have hprod : (∏ c ∈ Finset.univ.erase a, u w (Function.update xv a z c) t (i c)) =
          ∏ c ∈ Finset.univ.erase a, u w (xv c) t (i c) :=
        Finset.prod_congr rfl fun c hc ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hc).1]
      rw [hprod]
    rw [harg]
    exact hpress.coordDeriv_integral (i a)
  have h3 : nu * Δ (fun z ↦ (ensembleMPCHierarchy μ u p theta).H n m i t
        (Function.update xv a z) xt) (xv a) =
      ∫ w, nu * Δ (fun z ↦ mpcVelProd (u w) i t (Function.update xv a z) *
        mpcTempProd (theta w) t xt) (xv a) ∂μ := by
    simp only [ensembleMPCHierarchy_H, mpcCorr_apply, ensembleAvg_apply]
    rw [hlap.laplacian_integral, integral_const_mul]
  rw [mpcVelTerm_apply, h1, h2, h3]
  have hadd := integral_add hconv_int hpress_int
  have hsub := integral_sub (hconv_int.add hpress_int) hlap_int
  simpa only [ptVelTerm, Pi.add_apply, Pi.sub_apply] using hadd.symm ▸ hsub.symm

private lemma ensemble_mpcTempTerm_eq {μ : Measure Ωp} {alpha : ℝ} {n m : ℕ}
    {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    {i : Fin n → Fin 3} {t : ℝ} {xv : Fin n → Vec3} {xt : Fin m → Vec3} {b : Fin m}
    (hconv : ∀ k : Fin 3, HasDominatedFDerivAt μ
      (fun z w ↦ mpcVelProd (u w) (Fin.snoc i k) t (Fin.snoc xv z) *
        mpcTempProd (theta w) t (Function.update xt b z)) (xt b))
    (hlap : HasDominatedLaplacianAt μ
      (fun z w ↦ mpcVelProd (u w) i t xv * mpcTempProd (theta w) t (Function.update xt b z))
      (xt b)) :
    Integrable (fun w ↦ ptTempTerm alpha (u w) (theta w) i t xv xt b) μ ∧
      mpcTempTerm (ensembleMPCHierarchy μ u p theta) alpha n m i t xv xt b =
        ∫ w, ptTempTerm alpha (u w) (theta w) i t xv xt b ∂μ := by
  have hconv_int : Integrable (fun w ↦ ∑ k : Fin 3,
      coordDeriv (fun z ↦ mpcVelProd (u w) (Fin.snoc i k) t (Fin.snoc xv z) *
        mpcTempProd (theta w) t (Function.update xt b z)) k (xt b)) μ :=
    integrable_finsetSum _ fun k _ ↦ (hconv k).integrable_coordDeriv k
  have hlap_int : Integrable (fun w ↦ alpha * Δ (fun z ↦ mpcVelProd (u w) i t xv *
      mpcTempProd (theta w) t (Function.update xt b z)) (xt b)) μ :=
    hlap.integrable_laplacian.const_mul alpha
  refine ⟨hconv_int.sub hlap_int, ?_⟩
  have h1 : (∑ k : Fin 3, coordDeriv (fun z ↦ (ensembleMPCHierarchy μ u p theta).H (n + 1) m
        (Fin.snoc i k) t (Fin.snoc xv z) (Function.update xt b z)) k (xt b)) =
      ∫ w, (∑ k : Fin 3, coordDeriv (fun z ↦ mpcVelProd (u w) (Fin.snoc i k) t
        (Fin.snoc xv z) * mpcTempProd (theta w) t (Function.update xt b z)) k (xt b)) ∂μ := by
    symm
    rw [integral_finsetSum _ fun k _ ↦ (hconv k).integrable_coordDeriv k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ensembleMPCHierarchy_H, mpcCorr_apply, ensembleAvg_apply]
    exact ((hconv k).coordDeriv_integral k).symm
  have h2 : alpha * Δ (fun z ↦ (ensembleMPCHierarchy μ u p theta).H n m i t xv
        (Function.update xt b z)) (xt b) =
      ∫ w, alpha * Δ (fun z ↦ mpcVelProd (u w) i t xv *
        mpcTempProd (theta w) t (Function.update xt b z)) (xt b) ∂μ := by
    simp only [ensembleMPCHierarchy_H, mpcCorr_apply, ensembleAvg_apply]
    rw [hlap.laplacian_integral, integral_const_mul]
  rw [mpcTempTerm_apply, h1, h2]
  simpa only [ptTempTerm, Pi.sub_apply] using (integral_sub hconv_int hlap_int).symm

/-- Derivation of the dimensional $(n, m)$ MPC equation for the ensemble hierarchy
`ensembleMPCHierarchy μ u p theta` under `IsRegularMPCEnsemble`. -/
theorem ensembleMPCHierarchy_satisfiesMPCEq {μ : Measure Ωp} {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} {u : Ωp → Vec3 → ℝ → Vec3}
    {p theta : Ωp → Vec3 → ℝ → ℝ}
    (hreg : IsRegularMPCEnsemble μ nu alpha TSet XSet u p theta) :
    SatisfiesMPCEq (ensembleMPCHierarchy μ u p theta) nu alpha TSet XSet := by
  rw [satisfiesMPCEq_iff]
  intro n m i t ht xv hxv xt hxt
  rcases hreg with ⟨_, hX, hsys, hdom_t, hdom_v, hdom_th, _, _⟩
  have hdt := hdom_t n m i t ht xv hxv xt hxt
  have hdt_int : Integrable (fun w ↦
      deriv (fun s ↦ mpcVelProd (u w) i s xv * mpcTempProd (theta w) s xt) t) μ :=
    hdt.integrable_deriv
  have hdt_eq : deriv (fun s ↦ (ensembleMPCHierarchy μ u p theta).H n m i s xv xt) t =
      ∫ w, deriv (fun s ↦ mpcVelProd (u w) i s xv * mpcTempProd (theta w) s xt) t ∂μ := by
    simp only [ensembleMPCHierarchy_H, mpcCorr_apply, ensembleAvg_apply]
    exact hdt.deriv_integral
  have hv_comm : ∀ a : Fin n,
      Integrable (fun w ↦ ptVelTerm nu (u w) (p w) (theta w) i t xv xt a) μ ∧
      mpcVelTerm (ensembleMPCHierarchy μ u p theta) nu n m i t xv xt a =
        ∫ w, ptVelTerm nu (u w) (p w) (theta w) i t xv xt a ∂μ := fun a ↦
    ensemble_mpcVelTerm_eq (hdom_v n m i a t ht xv hxv xt hxt).1
      (hdom_v n m i a t ht xv hxv xt hxt).2.1 (hdom_v n m i a t ht xv hxv xt hxt).2.2
  have hth_comm : ∀ b : Fin m,
      Integrable (fun w ↦ ptTempTerm alpha (u w) (theta w) i t xv xt b) μ ∧
      mpcTempTerm (ensembleMPCHierarchy μ u p theta) alpha n m i t xv xt b =
        ∫ w, ptTempTerm alpha (u w) (theta w) i t xv xt b ∂μ := fun b ↦
    ensemble_mpcTempTerm_eq (p := p) (hdom_th n m i b t ht xv hxv xt hxt).1
      (hdom_th n m i b t ht xv hxv xt hxt).2
  have hv_sum_int : Integrable (fun w ↦ ∑ a : Fin n,
      ptVelTerm nu (u w) (p w) (theta w) i t xv xt a) μ :=
    integrable_finsetSum _ fun a _ ↦ (hv_comm a).1
  have hth_sum_int : Integrable (fun w ↦ ∑ b : Fin m,
      ptTempTerm alpha (u w) (theta w) i t xv xt b) μ :=
    integrable_finsetSum _ fun b _ ↦ (hth_comm b).1
  have hsum_v : (∑ a : Fin n, mpcVelTerm (ensembleMPCHierarchy μ u p theta) nu n m i t xv xt a) =
      ∫ w, ∑ a : Fin n, ptVelTerm nu (u w) (p w) (theta w) i t xv xt a ∂μ := by
    rw [Finset.sum_congr rfl (fun a _ ↦ (hv_comm a).2)]
    exact (integral_finsetSum _ (fun a _ ↦ (hv_comm a).1)).symm
  have hsum_th :
      (∑ b : Fin m, mpcTempTerm (ensembleMPCHierarchy μ u p theta) alpha n m i t xv xt b) =
      ∫ w, ∑ b : Fin m, ptTempTerm alpha (u w) (theta w) i t xv xt b ∂μ := by
    rw [Finset.sum_congr rfl (fun b _ ↦ (hth_comm b).2)]
    exact (integral_finsetSum _ (fun b _ ↦ (hth_comm b).1)).symm
  have hadd1 := integral_add hdt_int hv_sum_int
  have hadd2 := integral_add (hdt_int.add hv_sum_int) hth_sum_int
  have hsum_eq :
      (∫ w, deriv (fun s ↦ mpcVelProd (u w) i s xv * mpcTempProd (theta w) s xt) t ∂μ) +
      (∫ w, ∑ a : Fin n, ptVelTerm nu (u w) (p w) (theta w) i t xv xt a ∂μ) +
      (∫ w, ∑ b : Fin m, ptTempTerm alpha (u w) (theta w) i t xv xt b ∂μ) =
      ∫ w, deriv (fun s ↦ mpcVelProd (u w) i s xv * mpcTempProd (theta w) s xt) t +
        (∑ a : Fin n, ptVelTerm nu (u w) (p w) (theta w) i t xv xt a) +
        (∑ b : Fin m, ptTempTerm alpha (u w) (theta w) i t xv xt b) ∂μ := by
    simpa only [Pi.add_apply] using hadd1.symm ▸ hadd2.symm
  rw [hdt_eq, hsum_v, hsum_th, hsum_eq]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  exact (hsys w).realization_mpc_eq hX i ht hxv hxt

/-- Derivation of the nondimensional $(n, m)$ MPC equation when
$\nu = \mathrm{Re}_\tau^{-1}$ and $\alpha = \mathrm{Pe}_\tau^{-1}$. -/
theorem ensembleMPCHierarchy_satisfiesNondimMPCEq {μ : Measure Ωp}
    {nu alpha reTau peTau : ℝ} {TSet : Set ℝ} {XSet : Set Vec3}
    {u : Ωp → Vec3 → ℝ → Vec3} {p theta : Ωp → Vec3 → ℝ → ℝ}
    (hreg : IsRegularMPCEnsemble μ nu alpha TSet XSet u p theta)
    (hnu : nu = reTau⁻¹) (halpha : alpha = peTau⁻¹) :
    SatisfiesNondimMPCEq (ensembleMPCHierarchy μ u p theta) reTau peTau TSet XSet := by
  rw [satisfiesNondimMPCEq_iff, ← hnu, ← halpha]
  exact ensembleMPCHierarchy_satisfiesMPCEq hreg

/-- Derivation of the first MPC continuity equation for the ensemble hierarchy
`ensembleMPCHierarchy μ u p theta`. -/
theorem ensembleMPCHierarchy_satisfiesMPCCont1 {μ : Measure Ωp} {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} {u : Ωp → Vec3 → ℝ → Vec3}
    {p theta : Ωp → Vec3 → ℝ → ℝ}
    (hreg : IsRegularMPCEnsemble μ nu alpha TSet XSet u p theta) :
    SatisfiesMPCCont1 (ensembleMPCHierarchy μ u p theta) TSet XSet := by
  rw [satisfiesMPCCont1_iff]
  intro n m i l t ht xv hxv xt hxt
  rcases hreg with ⟨_, hX, hsys, _, _, _, hc1, _⟩
  have hc := hc1 n m i l
  have hsum : (∑ k : Fin 3, coordDeriv (fun z ↦ (ensembleMPCHierarchy μ u p theta).H n m
        (Function.update i l k) t (Function.update xv l z) xt) k (xv l)) =
      ∫ w, ∑ k : Fin 3, coordDeriv (fun z ↦ mpcVelProd (u w) (Function.update i l k) t
        (Function.update xv l z) * mpcTempProd (theta w) t xt) k (xv l) ∂μ := by
    symm
    rw [integral_finsetSum _ fun k _ ↦ (hc k t ht xv hxv xt hxt).integrable_coordDeriv k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ensembleMPCHierarchy_H, mpcCorr_apply, ensembleAvg_apply]
    exact ((hc k t ht xv hxv xt hxt).coordDeriv_integral k).symm
  rw [hsum]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  exact (hsys w).realization_mpcCont1_eq hX i l ht hxv xt

/-- Derivation of the second MPC continuity equation for the ensemble hierarchy
`ensembleMPCHierarchy μ u p theta`. -/
theorem ensembleMPCHierarchy_satisfiesMPCCont2 {μ : Measure Ωp} {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} {u : Ωp → Vec3 → ℝ → Vec3}
    {p theta : Ωp → Vec3 → ℝ → ℝ}
    (hreg : IsRegularMPCEnsemble μ nu alpha TSet XSet u p theta) :
    SatisfiesMPCCont2 (ensembleMPCHierarchy μ u p theta) TSet XSet := by
  rw [satisfiesMPCCont2_iff]
  intro n m hn i a l hal t ht xv hxv xt hxt
  rcases hreg with ⟨_, hX, hsys, _, _, _, _, hc2⟩
  have hc := hc2 n m hn i a l hal
  have hsum : (∑ k : Fin 3, coordDeriv (fun z ↦ (ensembleMPCHierarchy μ u p theta).I n m a
        (Function.update i l k) t (Function.update xv l z) xt) k (xv l)) =
      ∫ w, ∑ k : Fin 3, coordDeriv (fun z ↦ p w (xv a) t * (∏ c ∈ Finset.univ.erase a,
        u w (Function.update xv l z c) t (Function.update i l k c)) *
        mpcTempProd (theta w) t xt) k (xv l) ∂μ := by
    symm
    rw [integral_finsetSum _ fun k _ ↦ (hc k t ht xv hxv xt hxt).integrable_coordDeriv k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have harg : (fun z ↦ (ensembleMPCHierarchy μ u p theta).I n m a
          (Function.update i l k) t (Function.update xv l z) xt) =
        fun z ↦ ∫ w, p w (xv a) t * (∏ c ∈ Finset.univ.erase a,
          u w (Function.update xv l z c) t (Function.update i l k c)) *
          mpcTempProd (theta w) t xt ∂μ := by
      ext z
      simp only [ensembleMPCHierarchy_I, mpcPressCorr_apply, ensembleAvg_apply,
        Function.update_of_ne hal]
    rw [harg]
    exact ((hc k t ht xv hxv xt hxt).coordDeriv_integral k).symm
  rw [hsum]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  exact (hsys w).realization_mpcCont2_eq hX i hal ht hxv xt

/-- Complete MPC hierarchy solution theorem combining the evolution equation and both
continuity equations. -/
theorem ensembleMPCHierarchy_isMPCSolution {μ : Measure Ωp} {nu alpha : ℝ}
    {TSet : Set ℝ} {XSet : Set Vec3} {u : Ωp → Vec3 → ℝ → Vec3}
    {p theta : Ωp → Vec3 → ℝ → ℝ}
    (hreg : IsRegularMPCEnsemble μ nu alpha TSet XSet u p theta) :
    IsMPCSolution (ensembleMPCHierarchy μ u p theta) nu alpha TSet XSet :=
  isMPCSolution_iff.mpr
    ⟨ensembleMPCHierarchy_satisfiesMPCEq hreg,
     ensembleMPCHierarchy_satisfiesMPCCont1 hreg,
     ensembleMPCHierarchy_satisfiesMPCCont2 hreg⟩

end EnsembleHierarchy

/-! ### 5. Appendix B Two-Point Correlation (TPC) equations -/

section TwoPointCorrelations

private lemma fin_elim0_mem (XSet : Set Vec3) (c : Fin 0) : Fin.elim0 c ∈ XSet := Fin.elim0 c
private lemma pair_mem {XSet : Set Vec3} {x₁ x₂ : Vec3} (hx₁ : x₁ ∈ XSet) (hx₂ : x₂ ∈ XSet) :
    ∀ c : Fin 2, ![x₁, x₂] c ∈ XSet := fun c ↦ by fin_cases c <;> assumption
private lemma singleton_mem {XSet : Set Vec3} {x : Vec3} (hx : x ∈ XSet) :
    ∀ c : Fin 1, ![x] c ∈ XSet := fun c ↦ by fin_cases c; exact hx
private lemma snoc_pair_fin3 (i₁ i₂ k : Fin 3) : Fin.snoc ![i₁, i₂] k = ![i₁, i₂, k] := by
  ext c; fin_cases c <;> rfl
private lemma snoc_singleton_fin3 (i₁ k : Fin 3) : Fin.snoc ![i₁] k = ![i₁, k] := by
  ext c; fin_cases c <;> rfl
private lemma snoc_elim0_fin3 (k : Fin 3) :
    Fin.snoc (Fin.elim0 : Fin 0 → Fin 3) k = ![k] := by ext c; fin_cases c; rfl
private lemma snoc_elim0_vec3 (z : Vec3) :
    Fin.snoc (Fin.elim0 : Fin 0 → Vec3) z = ![z] := by ext c; fin_cases c; rfl
private lemma update_pair_zero (x₁ x₂ z : Vec3) : Function.update ![x₁, x₂] 0 z = ![z, x₂] := by
  ext c; fin_cases c <;> rfl
private lemma update_pair_one (x₁ x₂ z : Vec3) : Function.update ![x₁, x₂] 1 z = ![x₁, z] := by
  ext c; fin_cases c <;> rfl
private lemma snoc_pair_vec3 (y₁ y₂ z : Vec3) : Fin.snoc ![y₁, y₂] z = ![y₁, y₂, z] := by
  ext c; fin_cases c <;> rfl
private lemma update_singleton (x z : Vec3) : Function.update ![x] 0 z = ![z] := by
  ext c; fin_cases c; rfl
private lemma snoc_singleton_vec3 (x z : Vec3) : Fin.snoc ![x] z = ![x, z] := by
  ext c; fin_cases c <;> rfl

/-- Two-point velocity correlation equation (case $n = 2, m = 0$). -/
theorem tpc_momentum_eq {M : MPCHierarchy} {nu alpha : ℝ} {TSet : Set ℝ} {XSet : Set Vec3}
    (hM : SatisfiesMPCEq M nu alpha TSet XSet)
    {t : ℝ} (ht : t ∈ TSet) {x₁ x₂ : Vec3} (hx₁ : x₁ ∈ XSet) (hx₂ : x₂ ∈ XSet)
    (i₁ i₂ : Fin 3) :
    deriv (fun s ↦ M.H 2 0 ![i₁, i₂] s ![x₁, x₂] Fin.elim0) t +
      (∑ k : Fin 3,
        coordDeriv (fun z ↦ M.H 3 0 ![i₁, i₂, k] t ![z, x₂, z] Fin.elim0) k x₁) +
      (∑ k : Fin 3,
        coordDeriv (fun z ↦ M.H 3 0 ![i₁, i₂, k] t ![x₁, z, z] Fin.elim0) k x₂) +
      coordDeriv (fun z ↦ M.I 2 0 0 ![i₁, i₂] t ![z, x₂] Fin.elim0) i₁ x₁ +
      coordDeriv (fun z ↦ M.I 2 0 1 ![i₁, i₂] t ![x₁, z] Fin.elim0) i₂ x₂ -
      nu * Δ (fun z ↦ M.H 2 0 ![i₁, i₂] t ![z, x₂] Fin.elim0) x₁ -
      nu * Δ (fun z ↦ M.H 2 0 ![i₁, i₂] t ![x₁, z] Fin.elim0) x₂ = 0 := by
  have heq := (satisfiesMPCEq_iff.mp hM) 2 0 ![i₁, i₂] t ht ![x₁, x₂] (pair_mem hx₁ hx₂)
    Fin.elim0 (fin_elim0_mem XSet)
  simp only [Fin.sum_univ_two, Fin.sum_univ_zero, add_zero, mpcVelTerm_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    snoc_pair_fin3, update_pair_zero, update_pair_one, snoc_pair_vec3] at heq
  linarith

/-- Two-point heat-flux correlation equation (case $n = 1, m = 1$). -/
theorem tpc_heatFlux_eq {M : MPCHierarchy} {nu alpha : ℝ} {TSet : Set ℝ} {XSet : Set Vec3}
    (hM : SatisfiesMPCEq M nu alpha TSet XSet)
    {t : ℝ} (ht : t ∈ TSet) {x₁ x₂ : Vec3} (hx₁ : x₁ ∈ XSet) (hx₂ : x₂ ∈ XSet)
    (i₁ : Fin 3) :
    deriv (fun s ↦ M.H 1 1 ![i₁] s ![x₁] ![x₂]) t +
      (∑ k : Fin 3, coordDeriv (fun z ↦ M.H 2 1 ![i₁, k] t ![z, z] ![x₂]) k x₁) +
      (∑ k : Fin 3, coordDeriv (fun z ↦ M.H 2 1 ![i₁, k] t ![x₁, z] ![z]) k x₂) +
      coordDeriv (fun z ↦ M.I 1 1 0 ![i₁] t ![z] ![x₂]) i₁ x₁ -
      nu * Δ (fun z ↦ M.H 1 1 ![i₁] t ![z] ![x₂]) x₁ -
      alpha * Δ (fun z ↦ M.H 1 1 ![i₁] t ![x₁] ![z]) x₂ = 0 := by
  have heq := (satisfiesMPCEq_iff.mp hM) 1 1 ![i₁] t ht ![x₁] (singleton_mem hx₁)
    ![x₂] (singleton_mem hx₂)
  simp only [Fin.sum_univ_one, mpcVelTerm_apply, mpcTempTerm_apply,
    Fin.isValue, Matrix.cons_val_fin_one,
    snoc_singleton_fin3, update_singleton, snoc_singleton_vec3] at heq
  linarith

/-- Two-point temperature correlation equation (case $n = 0, m = 2$). -/
theorem tpc_energy_eq {M : MPCHierarchy} {nu alpha : ℝ} {TSet : Set ℝ} {XSet : Set Vec3}
    (hM : SatisfiesMPCEq M nu alpha TSet XSet)
    {t : ℝ} (ht : t ∈ TSet) {x₁ x₂ : Vec3} (hx₁ : x₁ ∈ XSet) (hx₂ : x₂ ∈ XSet) :
    deriv (fun s ↦ M.H 0 2 Fin.elim0 s Fin.elim0 ![x₁, x₂]) t +
      (∑ k : Fin 3, coordDeriv (fun z ↦ M.H 1 2 ![k] t ![z] ![z, x₂]) k x₁) +
      (∑ k : Fin 3, coordDeriv (fun z ↦ M.H 1 2 ![k] t ![z] ![x₁, z]) k x₂) -
      alpha * Δ (fun z ↦ M.H 0 2 Fin.elim0 t Fin.elim0 ![z, x₂]) x₁ -
      alpha * Δ (fun z ↦ M.H 0 2 Fin.elim0 t Fin.elim0 ![x₁, z]) x₂ = 0 := by
  have heq := (satisfiesMPCEq_iff.mp hM) 0 2 Fin.elim0 t ht Fin.elim0 (fin_elim0_mem XSet)
    ![x₁, x₂] (pair_mem hx₁ hx₂)
  simp only [Fin.sum_univ_zero, add_zero, Fin.sum_univ_two, mpcTempTerm_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    snoc_elim0_fin3, snoc_elim0_vec3, update_pair_zero, update_pair_one] at heq
  linarith

end TwoPointCorrelations

end Papers.arxiv_2401_16047

end
