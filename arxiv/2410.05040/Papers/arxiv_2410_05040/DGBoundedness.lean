module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. Barrenechea, Tristan Pryer, Alex
   Trenam, "A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion
   equation", arXiv:2410.05040v1, https://arxiv.org/abs/2410.05040v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05040.DGCoercivity

/-!
# Section 4.1: Boundedness of `𝒜_h` (`lem:discrete-boundedness`)

Formalizes the discrete boundedness estimates of Section 4.1 (`sec:dg-a-priori`) of Barrenechea,
Pryer, and Trenam (`arXiv:2410.05040`):

* `cAh_bounded_dgStarAugNorm_dg`: repaired `lem:discrete-boundedness` on `BrokenH2 T × DGSpace T p`
  using the augmented norm `dgStarAugNorm`.
* `cAh_bounded_dgStarNorm_dg`: original unaugmented `dgStarNorm` boundedness on `DGSpace T p` via
  norm equivalence `exists_dgStarAugNorm_le_mul_dgStarNorm`.
* `dgStarAugNorm_neg`: sign invariance of `dgStarAugNorm` used in Strang-type estimates.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_05040

section DiscreteBoundedness

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} {Cell Face : Type*}
variable (T : PolyhedralMesh Ω Cell Face)

/-- **Repaired Lemma `lem:discrete-boundedness` on `BrokenH2 T × DGSpace T p`**:
`|𝒜_h(w, v_h)| ≤ C_b |||w|||_{*,+} |||v_h|||` using the augmented norm `dgStarAugNorm` on
`w ∈ H²(𝒯)` and the discrete trace-inverse inequality `exists_dg_avgGrad_bound` on `v_h ∈ 𝕍_p`. -/
theorem cAh_bounded_dgStarAugNorm_dg (p : ℕ) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    {τ σ μ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 < σ) (hμ : 0 < μ) :
    ∃ C_b > 0, ∀ (w : BrokenH2 T) (v : DGSpace T p),
      |cAh T ψ τ σ μ w (DGSpace.toBrokenH2 T p v)| ≤
        C_b * dgStarAugNorm T ψ τ σ μ w * dgEnergyNorm T ψ τ σ μ v.toBrokenH1 := by
  let _ := T.fintypeCell
  obtain ⟨C_inv, hC_nn, hinv⟩ := exists_dg_avgGrad_bound T p
  set C_b : ℝ := 4 + Real.sqrt (C_inv / σ) + 1 / Real.sqrt σ + Real.sqrt τ * ‖gradWkp ψ‖ +
    Real.sqrt (2 / μ)
  have hCb_pos : 0 < C_b := by positivity
  refine ⟨C_b, hCb_pos, fun w v ↦ ?_⟩
  set w1 := BrokenH2.toBrokenH1 T w
  set v1 := v.toBrokenH1
  set v2 := DGSpace.toBrokenH2 T p v
  set NW := dgStarAugNorm T ψ τ σ μ w
  set NV := dgEnergyNorm T ψ τ σ μ v1
  have hNW_nn : 0 ≤ NW := dgStarAugNorm_nonneg T ψ τ σ μ w
  have hNV_nn : 0 ≤ NV := dgEnergyNorm_nonneg T ψ τ σ μ v1
  have hL2w : ‖BrokenH1.globalL2 T w1‖ ≤ NW := by
    dsimp only [NW]
    rw [← Real.sqrt_sq (norm_nonneg _), dgStarAugNorm_def, dgStarAugNormSq_def, dgStarNormSq_def,
      dgEnergyNormSq_def]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_globalL2_sq]
    have hA : 0 ≤ τ * sipNormSq T σ w1 := mul_nonneg hτ (sipNormSq_nonneg T hσ.le w1)
    have hB : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have hC : 0 ≤ τ * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (avg T w1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have hD : 0 ≤ τ * ∑ e : ↥T.mesh.interiorFaces,
        T.facetMeshSize e * ‖avgGrad T w e‖ ^ 2 :=
      mul_nonneg hτ (Finset.sum_nonneg fun e _ ↦
        mul_nonneg (T.facetMeshSize_pos e).le (sq_nonneg _))
    linarith
  have hL2v : ‖BrokenH1.globalL2 T v1‖ ≤ NV := by
    dsimp only [NV]
    rw [← Real.sqrt_sq (norm_nonneg _), dgEnergyNorm_def, dgEnergyNormSq_def, norm_globalL2_sq]
    refine Real.sqrt_le_sqrt ?_
    have hA : 0 ≤ τ * sipNormSq T σ v1 := mul_nonneg hτ (sipNormSq_nonneg T hσ.le v1)
    have hB : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    linarith
  have hGradW : Real.sqrt (τ * brokenH1GradNormSq T w1) ≤ NW := by
    dsimp only [NW]
    rw [dgStarAugNorm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [dgStarAugNormSq_def, dgStarNormSq_def, dgEnergyNormSq_def, sipNormSq_def]
    have hL2 : 0 ≤ brokenL2NormSq T w1 := by
      rw [brokenL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hjmp : 0 ≤ τ * (σ * ∑ e : ↥T.mesh.interiorFaces,
        (1 / T.facetMeshSize e) * ‖jumpVec T w1 e‖ ^ 2) :=
      mul_nonneg hτ (mul_nonneg hσ.le (Finset.sum_nonneg fun e _ ↦
        mul_nonneg (div_nonneg zero_le_one (T.facetMeshSize_pos e).le) (sq_nonneg _)))
    have hB : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have hC : 0 ≤ τ * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (avg T w1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have hD : 0 ≤ τ * ∑ e : ↥T.mesh.interiorFaces,
        T.facetMeshSize e * ‖avgGrad T w e‖ ^ 2 :=
      mul_nonneg hτ (Finset.sum_nonneg fun e _ ↦
        mul_nonneg (T.facetMeshSize_pos e).le (sq_nonneg _))
    linarith
  have hGradV : Real.sqrt (τ * brokenH1GradNormSq T v1) ≤ NV := by
    dsimp only [NV]
    rw [dgEnergyNorm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [dgEnergyNormSq_def, sipNormSq_def]
    have hL2 : 0 ≤ brokenL2NormSq T v1 := by
      rw [brokenL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hjmp : 0 ≤ τ * (σ * ∑ e : ↥T.mesh.interiorFaces,
        (1 / T.facetMeshSize e) * ‖jumpVec T v1 e‖ ^ 2) :=
      mul_nonneg hτ (mul_nonneg hσ.le (Finset.sum_nonneg fun e _ ↦
        mul_nonneg (div_nonneg zero_le_one (T.facetMeshSize_pos e).le) (sq_nonneg _)))
    have hB : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    linarith
  have hJmpW : Real.sqrt (τ * (σ * ∑ e : ↥T.mesh.interiorFaces,
      (1 / T.facetMeshSize e) * ‖jumpVec T w1 e‖ ^ 2)) ≤ NW := by
    dsimp only [NW]
    rw [dgStarAugNorm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [dgStarAugNormSq_def, dgStarNormSq_def, dgEnergyNormSq_def, sipNormSq_def]
    have hL2 : 0 ≤ brokenL2NormSq T w1 := by
      rw [brokenL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hG : 0 ≤ τ * brokenH1GradNormSq T w1 := by
      rw [brokenH1GradNormSq_def]; exact mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hB : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have hC : 0 ≤ τ * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (avg T w1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have hD : 0 ≤ τ * ∑ e : ↥T.mesh.interiorFaces,
        T.facetMeshSize e * ‖avgGrad T w e‖ ^ 2 :=
      mul_nonneg hτ (Finset.sum_nonneg fun e _ ↦
        mul_nonneg (T.facetMeshSize_pos e).le (sq_nonneg _))
    linarith
  have hJmpV : Real.sqrt (τ * (σ * ∑ e : ↥T.mesh.interiorFaces,
      (1 / T.facetMeshSize e) * ‖jumpVec T v1 e‖ ^ 2)) ≤ NV := by
    dsimp only [NV]
    rw [dgEnergyNorm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [dgEnergyNormSq_def, sipNormSq_def]
    have hL2 : 0 ≤ brokenL2NormSq T v1 := by
      rw [brokenL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hG : 0 ≤ τ * brokenH1GradNormSq T v1 := by
      rw [brokenH1GradNormSq_def]; exact mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hB : 0 ≤ (τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    linarith
  have hAvgGradW : Real.sqrt (τ * ∑ e : ↥T.mesh.interiorFaces,
      T.facetMeshSize e * ‖avgGrad T w e‖ ^ 2) ≤ NW := by
    dsimp only [NW]
    rw [dgStarAugNorm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [dgStarAugNormSq_def]
    exact le_add_of_nonneg_left (dgStarNormSq_nonneg T ψ hτ hσ.le hμ.le w1)
  have hUJmpW : Real.sqrt ((τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w1 e x) ^ 2
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) ≤ NW := by
    dsimp only [NW]
    rw [dgStarAugNorm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [dgStarAugNormSq_def, dgStarNormSq_def, dgEnergyNormSq_def]
    have hL2 : 0 ≤ brokenL2NormSq T w1 := by
      rw [brokenL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS : 0 ≤ τ * sipNormSq T σ w1 := mul_nonneg hτ (sipNormSq_nonneg T hσ.le w1)
    have hC : 0 ≤ τ * ∑ e : ↥T.mesh.interiorFaces,
        ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (avg T w1 e x) ^ 2
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] :=
      mul_nonneg hτ (Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have hD : 0 ≤ τ * ∑ e : ↥T.mesh.interiorFaces,
        T.facetMeshSize e * ‖avgGrad T w e‖ ^ 2 :=
      mul_nonneg hτ (Finset.sum_nonneg fun e _ ↦
        mul_nonneg (T.facetMeshSize_pos e).le (sq_nonneg _))
    linarith
  have hUJmpV : Real.sqrt ((τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) ≤ NV := by
    dsimp only [NV]
    rw [dgEnergyNorm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [dgEnergyNormSq_def]
    have hL2 : 0 ≤ brokenL2NormSq T v1 := by
      rw [brokenL2NormSq_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hS : 0 ≤ τ * sipNormSq T σ v1 := mul_nonneg hτ (sipNormSq_nonneg T hσ.le v1)
    linarith
  have hAvgW : Real.sqrt (τ * ∑ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (avg T w1 e x) ^ 2
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) ≤ NW := by
    dsimp only [NW]
    rw [dgStarAugNorm_def]
    refine Real.sqrt_le_sqrt ?_
    rw [dgStarAugNormSq_def, dgStarNormSq_def]
    have hE : 0 ≤ dgEnergyNormSq T ψ τ σ μ w1 := dgEnergyNormSq_nonneg T ψ hτ hσ.le hμ.le w1
    have hD : 0 ≤ τ * ∑ e : ↥T.mesh.interiorFaces,
        T.facetMeshSize e * ‖avgGrad T w e‖ ^ 2 :=
      mul_nonneg hτ (Finset.sum_nonneg fun e _ ↦
        mul_nonneg (T.facetMeshSize_pos e).le (sq_nonneg _))
    linarith
  have ht0 : |⟪BrokenH1.globalL2 T w1, BrokenH1.globalL2 T v1⟫_ℝ| ≤ NW * NV :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hL2w hL2v (norm_nonneg _) hNW_nn)
  have ht_grad : |τ * ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        ⟪BrokenH1.grad T w1 K, BrokenH1.grad T v1 K⟫_ℝ| ≤ NW * NV := by
    rw [abs_mul, abs_of_nonneg hτ]
    have h1 := (Finset.abs_sum_le_sum_abs
      (fun K ↦ ⟪BrokenH1.grad T w1 K, BrokenH1.grad T v1 K⟫_ℝ)
      (@Finset.univ Cell T.fintypeCell)).trans
      (Finset.sum_le_sum fun K _ ↦
        abs_real_inner_le_norm (BrokenH1.grad T w1 K) (BrokenH1.grad T v1 K))
    have h2 := h1.trans (sum_sqrt_mul_le_sqrt_sum_mul (@Finset.univ Cell T.fintypeCell)
      (fun K _ ↦ norm_nonneg _) (fun K _ ↦ norm_nonneg _))
    have hsum_w : (∑ K ∈ (@Finset.univ Cell T.fintypeCell), ‖BrokenH1.grad T w1 K‖ ^ 2) =
        brokenH1GradNormSq T w1 := by
      rw [brokenH1GradNormSq_def]; refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [BrokenH1.grad_def]
    have hsum_v : (∑ K ∈ (@Finset.univ Cell T.fintypeCell), ‖BrokenH1.grad T v1 K‖ ^ 2) =
        brokenH1GradNormSq T v1 := by
      rw [brokenH1GradNormSq_def]; refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [BrokenH1.grad_def]
    rw [hsum_w, hsum_v] at h2
    calc τ * |∑ K ∈ (@Finset.univ Cell T.fintypeCell),
          ⟪BrokenH1.grad T w1 K, BrokenH1.grad T v1 K⟫_ℝ|
        ≤ τ * (Real.sqrt (brokenH1GradNormSq T w1) * Real.sqrt (brokenH1GradNormSq T v1)) :=
          mul_le_mul_of_nonneg_left h2 hτ
      _ = Real.sqrt (τ * brokenH1GradNormSq T w1) * Real.sqrt (τ * brokenH1GradNormSq T v1) := by
          rw [Real.sqrt_mul hτ, Real.sqrt_mul hτ, mul_mul_mul_comm, Real.mul_self_sqrt hτ]
      _ ≤ NW * NV := mul_le_mul hGradW hGradV (Real.sqrt_nonneg _) hNW_nn
  have ht_flux1 : |τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T w1 e, avgGrad T v2 e⟫_ℝ| ≤
      Real.sqrt (C_inv / σ) * NW * NV := by
    rw [abs_mul, abs_of_nonneg hτ]
    have hC0 := abs_sum_inner_jumpVec_avgGrad_le T v2 w hσ
    have hinv_le := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hinv v) hσ.le)
    have hC := hC0.trans (mul_le_mul_of_nonneg_right hinv_le (Real.sqrt_nonneg _))
    change |∑ e, ⟪jumpVec T w1 e, avgGrad T v2 e⟫_ℝ| ≤
      Real.sqrt (C_inv * brokenH1GradNormSq T v1 / σ) *
        Real.sqrt (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T w1 e‖ ^ 2) at hC
    calc τ * |∑ e, ⟪jumpVec T w1 e, avgGrad T v2 e⟫_ℝ|
        ≤ τ * (Real.sqrt (C_inv * brokenH1GradNormSq T v1 / σ) *
            Real.sqrt (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T w1 e‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hC hτ
      _ = (Real.sqrt τ * Real.sqrt τ) *
            ((Real.sqrt (C_inv / σ) * Real.sqrt (brokenH1GradNormSq T v1)) *
              Real.sqrt (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T w1 e‖ ^ 2)) := by
          rw [Real.mul_self_sqrt hτ,
            show C_inv * brokenH1GradNormSq T v1 / σ =
              (C_inv / σ) * brokenH1GradNormSq T v1 by ring,
            Real.sqrt_mul (div_nonneg hC_nn hσ.le)]
      _ = Real.sqrt (C_inv / σ) *
            (Real.sqrt τ * Real.sqrt (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T w1 e‖ ^ 2)) *
            (Real.sqrt τ * Real.sqrt (brokenH1GradNormSq T v1)) := by ring
      _ = Real.sqrt (C_inv / σ) *
            Real.sqrt (τ * (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T w1 e‖ ^ 2)) *
            Real.sqrt (τ * brokenH1GradNormSq T v1) := by
          rw [← Real.sqrt_mul hτ, ← Real.sqrt_mul hτ]
      _ ≤ Real.sqrt (C_inv / σ) * NW * NV :=
          mul_le_mul (mul_le_mul_of_nonneg_left hJmpW (Real.sqrt_nonneg _)) hGradV
            (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hNW_nn)
  have ht_flux2 : |τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T v1 e, avgGrad T w e⟫_ℝ| ≤
      (1 / Real.sqrt σ) * NW * NV := by
    rw [abs_mul, abs_of_nonneg hτ]
    have hC := abs_sum_inner_jumpVec_avgGrad_le T w v2 hσ
    dsimp only [v2] at hC; rw [DGSpace.toBrokenH1_toBrokenH2] at hC
    calc τ * |∑ e, ⟪jumpVec T v1 e, avgGrad T w e⟫_ℝ|
        ≤ τ * (Real.sqrt ((∑ e, T.facetMeshSize e * ‖avgGrad T w e‖ ^ 2) / σ) *
            Real.sqrt (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T v1 e‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hC hτ
      _ = (Real.sqrt τ * Real.sqrt τ) *
            ((1 / Real.sqrt σ * Real.sqrt (∑ e, T.facetMeshSize e * ‖avgGrad T w e‖ ^ 2)) *
              Real.sqrt (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T v1 e‖ ^ 2)) := by
          rw [Real.mul_self_sqrt hτ,
            Real.sqrt_div (Finset.sum_nonneg fun e _ ↦
              mul_nonneg (T.facetMeshSize_pos e).le (sq_nonneg _)),
            div_eq_mul_inv, one_div, mul_comm (Real.sqrt σ)⁻¹]
      _ = (1 / Real.sqrt σ) *
            (Real.sqrt τ * Real.sqrt (∑ e, T.facetMeshSize e * ‖avgGrad T w e‖ ^ 2)) *
            (Real.sqrt τ *
              Real.sqrt (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T v1 e‖ ^ 2)) := by
          ring
      _ = (1 / Real.sqrt σ) *
            Real.sqrt (τ * ∑ e, T.facetMeshSize e * ‖avgGrad T w e‖ ^ 2) *
            Real.sqrt (τ * (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T v1 e‖ ^ 2)) := by
          rw [← Real.sqrt_mul hτ, ← Real.sqrt_mul hτ]
      _ ≤ (1 / Real.sqrt σ) * NW * NV :=
          mul_le_mul (mul_le_mul_of_nonneg_left hAvgGradW (by positivity)) hJmpV
            (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hNW_nn)
  have ht_pen : |τ * ∑ e : ↥T.mesh.interiorFaces, (σ / T.facetMeshSize e) *
      ⟪jumpVec T w1 e, jumpVec T v1 e⟫_ℝ| ≤ NW * NV := by
    rw [abs_mul, abs_of_nonneg hτ]
    have h1 : |∑ e : ↥T.mesh.interiorFaces, (σ / T.facetMeshSize e) *
          ⟪jumpVec T w1 e, jumpVec T v1 e⟫_ℝ| ≤
        ∑ e : ↥T.mesh.interiorFaces,
          (Real.sqrt (σ / T.facetMeshSize e) * ‖jumpVec T w1 e‖) *
            (Real.sqrt (σ / T.facetMeshSize e) * ‖jumpVec T v1 e‖) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (div_nonneg hσ.le (T.facetMeshSize_pos e).le)]
      calc (σ / T.facetMeshSize e) * |⟪jumpVec T w1 e, jumpVec T v1 e⟫_ℝ|
          ≤ (σ / T.facetMeshSize e) * (‖jumpVec T w1 e‖ * ‖jumpVec T v1 e‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _)
              (div_nonneg hσ.le (T.facetMeshSize_pos e).le)
        _ = (Real.sqrt (σ / T.facetMeshSize e) * ‖jumpVec T w1 e‖) *
              (Real.sqrt (σ / T.facetMeshSize e) * ‖jumpVec T v1 e‖) := by
            have hsq : Real.sqrt (σ / T.facetMeshSize e) * Real.sqrt (σ / T.facetMeshSize e) =
                σ / T.facetMeshSize e :=
              Real.mul_self_sqrt (div_nonneg hσ.le (T.facetMeshSize_pos e).le)
            calc (σ / T.facetMeshSize e) * (‖jumpVec T w1 e‖ * ‖jumpVec T v1 e‖)
                = (Real.sqrt (σ / T.facetMeshSize e) * Real.sqrt (σ / T.facetMeshSize e)) *
                    (‖jumpVec T w1 e‖ * ‖jumpVec T v1 e‖) := by rw [hsq]
              _ = _ := by ring
    have h2 := h1.trans (sum_sqrt_mul_le_sqrt_sum_mul Finset.univ
      (fun e _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (fun e _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
    have heq_sq : ∀ z : BrokenH1 T,
        (∑ e : ↥T.mesh.interiorFaces, (Real.sqrt (σ / T.facetMeshSize e) * ‖jumpVec T z e‖) ^ 2) =
          σ * ∑ e : ↥T.mesh.interiorFaces, (1 / T.facetMeshSize e) * ‖jumpVec T z e‖ ^ 2 := by
      intro z; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [mul_pow, Real.sq_sqrt (div_nonneg hσ.le (T.facetMeshSize_pos e).le)]; ring
    rw [heq_sq w1, heq_sq v1] at h2
    calc τ * |∑ e, (σ / T.facetMeshSize e) * ⟪jumpVec T w1 e, jumpVec T v1 e⟫_ℝ|
        ≤ τ * (Real.sqrt (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T w1 e‖ ^ 2) *
            Real.sqrt (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T v1 e‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 hτ
      _ = (Real.sqrt τ * Real.sqrt τ) *
            (Real.sqrt (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T w1 e‖ ^ 2) *
              Real.sqrt (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T v1 e‖ ^ 2)) := by
          rw [Real.mul_self_sqrt hτ]
      _ = (Real.sqrt τ * Real.sqrt (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T w1 e‖ ^ 2)) *
            (Real.sqrt τ *
              Real.sqrt (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T v1 e‖ ^ 2)) := by
          ring
      _ = Real.sqrt (τ * (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T w1 e‖ ^ 2)) *
            Real.sqrt (τ * (σ * ∑ e, (1 / T.facetMeshSize e) * ‖jumpVec T v1 e‖ ^ 2)) := by
          rw [← Real.sqrt_mul hτ, ← Real.sqrt_mul hτ]
      _ ≤ NW * NV := mul_le_mul hJmpW hJmpV (Real.sqrt_nonneg _) hNW_nn
  have ht_b1 : |τ * ∑ K ∈ (@Finset.univ Cell T.fintypeCell),
        ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.value (w1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v1 K) x⟫_ℝ| ≤
      (Real.sqrt τ * ‖gradWkp ψ‖) * NW * NV := by
    rw [abs_mul, abs_of_nonneg hτ]
    have hK_le : ∀ K : Cell,
        |∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.W1p.value (w1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v1 K) x⟫_ℝ| ≤
          ‖gradWkp ψ‖ * (‖TauCeti.W1p.value (w1 K)‖ * ‖BrokenH1.grad T v1 K‖) := fun K ↦ by
      let μK := volume.restrict (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d)))
      have hm1 := Lp.memLp (TauCeti.W1p.value (w1 K))
      have hm2 := Lp.memLp (TauCeti.W1p.gradient (v1 K))
      have hbd_ae : ∀ᵐ x ∂μK, ‖TauCeti.W1p.value (w1 K) x *
            ⟪gradWkp ψ x, TauCeti.W1p.gradient (v1 K) x⟫_ℝ‖ ≤
          ‖gradWkp ψ‖ * (‖TauCeti.W1p.value (w1 K) x‖ * ‖TauCeti.W1p.gradient (v1 K) x‖) := by
        filter_upwards [gradWkp_ae_le_on_cell T ψ K] with x hx
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hcs := (abs_real_inner_le_norm (gradWkp ψ x) (TauCeti.W1p.gradient (v1 K) x)).trans
          (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
        calc |TauCeti.W1p.value (w1 K) x| * |⟪gradWkp ψ x, TauCeti.W1p.gradient (v1 K) x⟫_ℝ|
            ≤ |TauCeti.W1p.value (w1 K) x| *
                (‖gradWkp ψ‖ * ‖TauCeti.W1p.gradient (v1 K) x‖) :=
              mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
          _ = _ := by ring
      have hint_prod : Integrable (fun x ↦ ‖gradWkp ψ‖ *
            (‖TauCeti.W1p.value (w1 K) x‖ * ‖TauCeti.W1p.gradient (v1 K) x‖)) μK :=
        (hm1.norm.integrable_mul hm2.norm).const_mul _
      have hi1 := (norm_integral_le_of_norm_le hint_prod hbd_ae).trans_eq
        (integral_const_mul _ _)
      rw [Real.norm_eq_abs] at hi1
      have hcs_L2 : ∫ x, ‖TauCeti.W1p.value (w1 K) x‖ * ‖TauCeti.W1p.gradient (v1 K) x‖ ∂μK ≤
          ‖TauCeti.W1p.value (w1 K)‖ * ‖TauCeti.W1p.gradient (v1 K)‖ := by
        have hmul := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
          Real.HolderConjugate.two_two
          (by simpa only [ENNReal.ofReal_ofNat] using hm1.norm)
          (by simpa only [ENNReal.ofReal_ofNat] using hm2.norm)
        have hl : ∫ x, ‖‖TauCeti.W1p.value (w1 K) x‖‖ *
              ‖‖TauCeti.W1p.gradient (v1 K) x‖‖ ∂μK =
            ∫ x, ‖TauCeti.W1p.value (w1 K) x‖ * ‖TauCeti.W1p.gradient (v1 K) x‖ ∂μK := by
          simp_rw [norm_norm]
        have ha : (∫ x, ‖‖TauCeti.W1p.value (w1 K) x‖‖ ^ (2 : ℝ) ∂μK) ^ (1 / (2 : ℝ)) =
            ‖TauCeti.W1p.value (w1 K)‖ := by
          have := hm1.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          have hto := congrArg ENNReal.toReal this
          simp only [ENNReal.toReal_ofNat, ← Lp.norm_def, Real.rpow_ofNat, one_div, norm_norm]
            at hto ⊢
          rw [hto, ENNReal.toReal_ofReal (Real.rpow_nonneg
            (integral_nonneg fun _ ↦ sq_nonneg _) _)]
        have hb : (∫ x, ‖‖TauCeti.W1p.gradient (v1 K) x‖‖ ^ (2 : ℝ) ∂μK) ^ (1 / (2 : ℝ)) =
            ‖TauCeti.W1p.gradient (v1 K)‖ := by
          have := hm2.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          have hto := congrArg ENNReal.toReal this
          simp only [ENNReal.toReal_ofNat, ← Lp.norm_def, Real.rpow_ofNat, one_div, norm_norm]
            at hto ⊢
          rw [hto, ENNReal.toReal_ofReal (Real.rpow_nonneg
            (integral_nonneg fun _ ↦ sq_nonneg _) _)]
        rw [hl, ha, hb] at hmul
        exact hmul
      exact hi1.trans (mul_le_mul_of_nonneg_left
        (hcs_L2.trans_eq (by rw [BrokenH1.grad_def])) (norm_nonneg _))
    have hsum1 := (Finset.abs_sum_le_sum_abs _ (@Finset.univ Cell T.fintypeCell)).trans
      (Finset.sum_le_sum fun K _ ↦ hK_le K)
    rw [← Finset.mul_sum] at hsum1
    have hsum2 := (mul_le_mul_of_nonneg_left (sum_sqrt_mul_le_sqrt_sum_mul
      (@Finset.univ Cell T.fintypeCell)
      (fun K _ ↦ norm_nonneg (TauCeti.W1p.value (w1 K)))
      (fun K _ ↦ norm_nonneg (BrokenH1.grad T v1 K))) (norm_nonneg (gradWkp ψ)))
    have hL2_sq : ∑ K ∈ (@Finset.univ Cell T.fintypeCell), ‖TauCeti.W1p.value (w1 K)‖ ^ 2 =
        brokenL2NormSq T w1 := (brokenL2NormSq_def T w1).symm
    have hGr_sq : ∑ K ∈ (@Finset.univ Cell T.fintypeCell), ‖BrokenH1.grad T v1 K‖ ^ 2 =
        brokenH1GradNormSq T v1 := by
      rw [brokenH1GradNormSq_def]; refine Finset.sum_congr rfl fun K _ ↦ ?_; rw [BrokenH1.grad_def]
    rw [hL2_sq, ← norm_globalL2_sq, Real.sqrt_sq (norm_nonneg _), hGr_sq] at hsum2
    calc τ * |∑ K, ∫ x in (T.cellDomain K : Set _),
          TauCeti.W1p.value (w1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v1 K) x⟫_ℝ|
        ≤ τ * (‖gradWkp ψ‖ *
            (‖BrokenH1.globalL2 T w1‖ * Real.sqrt (brokenH1GradNormSq T v1))) :=
          mul_le_mul_of_nonneg_left (hsum1.trans hsum2) hτ
      _ = (Real.sqrt τ * Real.sqrt τ) *
            (‖gradWkp ψ‖ * (‖BrokenH1.globalL2 T w1‖ * Real.sqrt (brokenH1GradNormSq T v1))) := by
          rw [Real.mul_self_sqrt hτ]
      _ = (Real.sqrt τ * ‖gradWkp ψ‖) * ‖BrokenH1.globalL2 T w1‖ *
            (Real.sqrt τ * Real.sqrt (brokenH1GradNormSq T v1)) := by ring
      _ = (Real.sqrt τ * ‖gradWkp ψ‖) * ‖BrokenH1.globalL2 T w1‖ *
            Real.sqrt (τ * brokenH1GradNormSq T v1) := by
          rw [← Real.sqrt_mul hτ]
      _ ≤ (Real.sqrt τ * ‖gradWkp ψ‖) * NW * NV :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL2w (by positivity)) hGradV
            (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hNW_nn)
  have ht_b2 : |τ * ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * avg T w1 e x * uJump T v1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]| ≤
      Real.sqrt (2 / μ) * NW * NV := by
    rw [abs_mul, abs_of_nonneg hτ]
    have he_le : ∀ e : ↥T.mesh.interiorFaces,
        |∫ x in T.interiorFacetSet e, gradPsiDotNormal T ψ e x * avg T w1 e x * uJump T v1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]| ≤
          Real.sqrt (∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (avg T w1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) *
          Real.sqrt (∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) := fun e ↦ by
      let μf := T.facetMeasure e
      have _ := T.isFiniteMeasure_facetMeasure e
      let f : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun x ↦ Real.sqrt |gradPsiDotNormal T ψ e x| * avg T w1 e x
      let g : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun x ↦ Real.sqrt |gradPsiDotNormal T ψ e x| * uJump T v1 e x
      have hf_mem : MemLp f 2 μf := by
        refine (Lp.memLp (avg T w1 e)).of_le_mul (c := Real.sqrt ‖gradWkp ψ‖) ?_ ?_
        · exact (Real.continuous_sqrt.comp_aestronglyMeasurable
            (continuous_abs.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable (gradPsiDotNormal T ψ e)))).mul
            (Lp.aestronglyMeasurable (avg T w1 e))
        · filter_upwards [abs_gradPsiDotNormal_ae_le T ψ e] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (abs_nonneg _)
      have hg_mem : MemLp g 2 μf := by
        refine (Lp.memLp (uJump T v1 e)).of_le_mul (c := Real.sqrt ‖gradWkp ψ‖) ?_ ?_
        · exact (Real.continuous_sqrt.comp_aestronglyMeasurable
            (continuous_abs.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable (gradPsiDotNormal T ψ e)))).mul
            (Lp.aestronglyMeasurable (uJump T v1 e))
        · filter_upwards [abs_gradPsiDotNormal_ae_le T ψ e] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (abs_nonneg _)
      have hint_abs : Integrable (fun x ↦ ‖f x‖ * ‖g x‖) μf :=
        hf_mem.norm.integrable_mul hg_mem.norm
      have h1 : |∫ x, gradPsiDotNormal T ψ e x * avg T w1 e x * uJump T v1 e x ∂μf| ≤
          ∫ x, ‖f x‖ * ‖g x‖ ∂μf := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hint_abs (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        have hsqrt := Real.mul_self_sqrt (abs_nonneg (gradPsiDotNormal T ψ e x))
        simp only [f, g, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        conv_lhs => rw [← hsqrt]
        ring_nf; exact le_rfl
      have hmul := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
        Real.HolderConjugate.two_two
        (by simpa only [ENNReal.ofReal_ofNat] using hf_mem.norm)
        (by simpa only [ENNReal.ofReal_ofNat] using hg_mem.norm)
      have hl_norm : ∫ x, ‖‖f x‖‖ * ‖‖g x‖‖ ∂μf = ∫ x, ‖f x‖ * ‖g x‖ ∂μf := by
        simp_rw [norm_norm]
      have hf_sq : (∫ x, ‖‖f x‖‖ ^ (2 : ℝ) ∂μf) =
          ∫ x, |gradPsiDotNormal T ψ e x| * (avg T w1 e x) ^ 2 ∂μf := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [f]
        rw [norm_norm, Real.norm_eq_abs, Real.rpow_ofNat, sq_abs, mul_pow,
          Real.sq_sqrt (abs_nonneg _)]
      have hg_sq : (∫ x, ‖‖g x‖‖ ^ (2 : ℝ) ∂μf) =
          ∫ x, |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2 ∂μf := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [g]
        rw [norm_norm, Real.norm_eq_abs, Real.rpow_ofNat, sq_abs, mul_pow,
          Real.sq_sqrt (abs_nonneg _)]
      rw [hl_norm, hf_sq, hg_sq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hmul
      exact h1.trans hmul
    have hsum1 := (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset ↥T.mesh.interiorFaces)).trans
      (Finset.sum_le_sum fun e _ ↦ he_le e)
    have hsum2 := hsum1.trans (sum_sqrt_mul_le_sqrt_sum_mul Finset.univ
      (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _))
    have hsqA : ∀ e : ↥T.mesh.interiorFaces,
        (Real.sqrt (∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (avg T w1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1])) ^ 2 =
          ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (avg T w1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun _ ↦
      Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have hsqB : ∀ e : ↥T.mesh.interiorFaces,
        (Real.sqrt (∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1])) ^ 2 =
          ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun _ ↦
      Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    simp_rw [hsqA, hsqB] at hsum2
    calc τ * |∑ e, ∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x * avg T w1 e x * uJump T v1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]|
        ≤ τ * (Real.sqrt (∑ e, ∫ x in T.interiorFacetSet e,
              |gradPsiDotNormal T ψ e x| * (avg T w1 e x) ^ 2
                ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) *
            Real.sqrt (∑ e, ∫ x in T.interiorFacetSet e,
              |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
                ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1])) :=
          mul_le_mul_of_nonneg_left hsum2 hτ
      _ = Real.sqrt (2 / μ) *
            Real.sqrt (τ * ∑ e, ∫ x in T.interiorFacetSet e,
              |gradPsiDotNormal T ψ e x| * (avg T w1 e x) ^ 2
                ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) *
            Real.sqrt ((τ * μ / 2) * ∑ e, ∫ x in T.interiorFacetSet e,
              |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
                ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_mul hτ, Real.sqrt_mul (by positivity),
            Real.sqrt_div (by positivity), Real.sqrt_mul hτ]
          field_simp [(Real.sqrt_pos.mpr hμ).ne',
            (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
          rw [Real.sq_sqrt hτ]
          ring
      _ ≤ Real.sqrt (2 / μ) * NW * NV :=
          mul_le_mul (mul_le_mul_of_nonneg_left hAvgW (Real.sqrt_nonneg _)) hUJmpV
            (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hNW_nn)
  have ht_b3 : |(τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
        |gradPsiDotNormal T ψ e x| * uJump T w1 e x * uJump T v1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]| ≤ NW * NV := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have he_le : ∀ e : ↥T.mesh.interiorFaces,
        |∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * uJump T w1 e x * uJump T v1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]| ≤
          Real.sqrt (∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) *
          Real.sqrt (∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) := fun e ↦ by
      let μf := T.facetMeasure e
      have _ := T.isFiniteMeasure_facetMeasure e
      let f : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun x ↦ Real.sqrt |gradPsiDotNormal T ψ e x| * uJump T w1 e x
      let g : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun x ↦ Real.sqrt |gradPsiDotNormal T ψ e x| * uJump T v1 e x
      have hf_mem : MemLp f 2 μf := by
        refine (Lp.memLp (uJump T w1 e)).of_le_mul (c := Real.sqrt ‖gradWkp ψ‖) ?_ ?_
        · exact (Real.continuous_sqrt.comp_aestronglyMeasurable
            (continuous_abs.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable (gradPsiDotNormal T ψ e)))).mul
            (Lp.aestronglyMeasurable (uJump T w1 e))
        · filter_upwards [abs_gradPsiDotNormal_ae_le T ψ e] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (abs_nonneg _)
      have hg_mem : MemLp g 2 μf := by
        refine (Lp.memLp (uJump T v1 e)).of_le_mul (c := Real.sqrt ‖gradWkp ψ‖) ?_ ?_
        · exact (Real.continuous_sqrt.comp_aestronglyMeasurable
            (continuous_abs.comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable (gradPsiDotNormal T ψ e)))).mul
            (Lp.aestronglyMeasurable (uJump T v1 e))
        · filter_upwards [abs_gradPsiDotNormal_ae_le T ψ e] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx) (abs_nonneg _)
      have h1 : |∫ x, |gradPsiDotNormal T ψ e x| * uJump T w1 e x * uJump T v1 e x ∂μf| ≤
          ∫ x, ‖f x‖ * ‖g x‖ ∂μf := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hf_mem.norm.integrable_mul hg_mem.norm)
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        have hsqrt := Real.mul_self_sqrt (abs_nonneg (gradPsiDotNormal T ψ e x))
        simp only [f, g, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_abs]
        conv_lhs => rw [← hsqrt]
        ring_nf; exact le_rfl
      have hmul := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
        Real.HolderConjugate.two_two
        (by simpa only [ENNReal.ofReal_ofNat] using hf_mem.norm)
        (by simpa only [ENNReal.ofReal_ofNat] using hg_mem.norm)
      have hl_norm : ∫ x, ‖‖f x‖‖ * ‖‖g x‖‖ ∂μf = ∫ x, ‖f x‖ * ‖g x‖ ∂μf := by
        simp_rw [norm_norm]
      have hf_sq : (∫ x, ‖‖f x‖‖ ^ (2 : ℝ) ∂μf) =
          ∫ x, |gradPsiDotNormal T ψ e x| * (uJump T w1 e x) ^ 2 ∂μf := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [f]
        rw [norm_norm, Real.norm_eq_abs, Real.rpow_ofNat, sq_abs, mul_pow,
          Real.sq_sqrt (abs_nonneg _)]
      have hg_sq : (∫ x, ‖‖g x‖‖ ^ (2 : ℝ) ∂μf) =
          ∫ x, |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2 ∂μf := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [g]
        rw [norm_norm, Real.norm_eq_abs, Real.rpow_ofNat, sq_abs, mul_pow,
          Real.sq_sqrt (abs_nonneg _)]
      rw [hl_norm, hf_sq, hg_sq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hmul
      exact h1.trans hmul
    have hsum1 := (Finset.abs_sum_le_sum_abs _ (Finset.univ : Finset ↥T.mesh.interiorFaces)).trans
      (Finset.sum_le_sum fun e _ ↦ he_le e)
    have hsum2 := hsum1.trans (sum_sqrt_mul_le_sqrt_sum_mul Finset.univ
      (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _))
    have hsqA : ∀ e : ↥T.mesh.interiorFaces,
        (Real.sqrt (∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1])) ^ 2 =
          ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T w1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun _ ↦
      Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have hsqB : ∀ e : ↥T.mesh.interiorFaces,
        (Real.sqrt (∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1])) ^ 2 =
          ∫ x in T.interiorFacetSet e, |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun _ ↦
      Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    simp_rw [hsqA, hsqB] at hsum2
    calc (τ * μ / 2) * |∑ e, ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * uJump T w1 e x * uJump T v1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]|
        ≤ (τ * μ / 2) * (Real.sqrt (∑ e, ∫ x in T.interiorFacetSet e,
              |gradPsiDotNormal T ψ e x| * (uJump T w1 e x) ^ 2
                ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) *
            Real.sqrt (∑ e, ∫ x in T.interiorFacetSet e,
              |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
                ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1])) :=
          mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = Real.sqrt ((τ * μ / 2) * ∑ e, ∫ x in T.interiorFacetSet e,
              |gradPsiDotNormal T ψ e x| * (uJump T w1 e x) ^ 2
                ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) *
            Real.sqrt ((τ * μ / 2) * ∑ e, ∫ x in T.interiorFacetSet e,
              |gradPsiDotNormal T ψ e x| * (uJump T v1 e x) ^ 2
                ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            mul_mul_mul_comm, Real.mul_self_sqrt (by positivity)]
      _ ≤ NW * NV := mul_le_mul hUJmpW hUJmpV (Real.sqrt_nonneg _) hNW_nn
  have hsplit : cAh T ψ τ σ μ w v2 =
      ⟪BrokenH1.globalL2 T w1, BrokenH1.globalL2 T v1⟫_ℝ +
        (τ * ∑ K : Cell, ⟪BrokenH1.grad T w1 K, BrokenH1.grad T v1 K⟫_ℝ) -
        (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T w1 e, avgGrad T v2 e⟫_ℝ) -
        (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T v1 e, avgGrad T w e⟫_ℝ) +
        (τ * ∑ e : ↥T.mesh.interiorFaces, (σ / T.facetMeshSize e) *
          ⟪jumpVec T w1 e, jumpVec T v1 e⟫_ℝ) +
        (τ * ∑ K : Cell, ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
          TauCeti.W1p.value (w1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v1 K) x⟫_ℝ) -
        (τ * ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          gradPsiDotNormal T ψ e x * avg T w1 e x * uJump T v1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
        ((τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * uJump T w1 e x * uJump T v1 e x
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) := by
    dsimp only [w1, v1, v2]
    rw [cAh_def, DGSpace.toBrokenH1_toBrokenH2, formAh_eq_sum_inner, formBh_def]
    simp only [DGSpace.toBrokenH1_toBrokenH2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  rw [hsplit]
  have htri1 := abs_add_le
    (⟪BrokenH1.globalL2 T w1, BrokenH1.globalL2 T v1⟫_ℝ +
      (τ * ∑ K : Cell, ⟪BrokenH1.grad T w1 K, BrokenH1.grad T v1 K⟫_ℝ) -
      (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T w1 e, avgGrad T v2 e⟫_ℝ) -
      (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T v1 e, avgGrad T w e⟫_ℝ) +
      (τ * ∑ e : ↥T.mesh.interiorFaces, (σ / T.facetMeshSize e) *
        ⟪jumpVec T w1 e, jumpVec T v1 e⟫_ℝ) +
      (τ * ∑ K : Cell, ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (w1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v1 K) x⟫_ℝ) -
      (τ * ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
        gradPsiDotNormal T ψ e x * avg T w1 e x * uJump T v1 e x
          ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]))
    ((τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
      |gradPsiDotNormal T ψ e x| * uJump T w1 e x * uJump T v1 e x
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1])
  have htri2 := abs_sub
    (⟪BrokenH1.globalL2 T w1, BrokenH1.globalL2 T v1⟫_ℝ +
      (τ * ∑ K : Cell, ⟪BrokenH1.grad T w1 K, BrokenH1.grad T v1 K⟫_ℝ) -
      (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T w1 e, avgGrad T v2 e⟫_ℝ) -
      (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T v1 e, avgGrad T w e⟫_ℝ) +
      (τ * ∑ e : ↥T.mesh.interiorFaces, (σ / T.facetMeshSize e) *
        ⟪jumpVec T w1 e, jumpVec T v1 e⟫_ℝ) +
      (τ * ∑ K : Cell, ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value (w1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v1 K) x⟫_ℝ))
    (τ * ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
      gradPsiDotNormal T ψ e x * avg T w1 e x * uJump T v1 e x
        ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1])
  have htri3 := abs_add_le
    (⟪BrokenH1.globalL2 T w1, BrokenH1.globalL2 T v1⟫_ℝ +
      (τ * ∑ K : Cell, ⟪BrokenH1.grad T w1 K, BrokenH1.grad T v1 K⟫_ℝ) -
      (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T w1 e, avgGrad T v2 e⟫_ℝ) -
      (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T v1 e, avgGrad T w e⟫_ℝ) +
      (τ * ∑ e : ↥T.mesh.interiorFaces, (σ / T.facetMeshSize e) *
        ⟪jumpVec T w1 e, jumpVec T v1 e⟫_ℝ))
    (τ * ∑ K : Cell, ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
      TauCeti.W1p.value (w1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v1 K) x⟫_ℝ)
  have htri4 := abs_add_le
    (⟪BrokenH1.globalL2 T w1, BrokenH1.globalL2 T v1⟫_ℝ +
      (τ * ∑ K : Cell, ⟪BrokenH1.grad T w1 K, BrokenH1.grad T v1 K⟫_ℝ) -
      (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T w1 e, avgGrad T v2 e⟫_ℝ) -
      (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T v1 e, avgGrad T w e⟫_ℝ))
    (τ * ∑ e : ↥T.mesh.interiorFaces, (σ / T.facetMeshSize e) *
      ⟪jumpVec T w1 e, jumpVec T v1 e⟫_ℝ)
  have htri5 := abs_sub
    (⟪BrokenH1.globalL2 T w1, BrokenH1.globalL2 T v1⟫_ℝ +
      (τ * ∑ K : Cell, ⟪BrokenH1.grad T w1 K, BrokenH1.grad T v1 K⟫_ℝ) -
      (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T w1 e, avgGrad T v2 e⟫_ℝ))
    (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T v1 e, avgGrad T w e⟫_ℝ)
  have htri6 := abs_sub
    (⟪BrokenH1.globalL2 T w1, BrokenH1.globalL2 T v1⟫_ℝ +
      (τ * ∑ K : Cell, ⟪BrokenH1.grad T w1 K, BrokenH1.grad T v1 K⟫_ℝ))
    (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T w1 e, avgGrad T v2 e⟫_ℝ)
  have htri7 := abs_add_le
    ⟪BrokenH1.globalL2 T w1, BrokenH1.globalL2 T v1⟫_ℝ
    (τ * ∑ K : Cell, ⟪BrokenH1.grad T w1 K, BrokenH1.grad T v1 K⟫_ℝ)
  calc |⟪BrokenH1.globalL2 T w1, BrokenH1.globalL2 T v1⟫_ℝ +
          (τ * ∑ K : Cell, ⟪BrokenH1.grad T w1 K, BrokenH1.grad T v1 K⟫_ℝ) -
          (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T w1 e, avgGrad T v2 e⟫_ℝ) -
          (τ * ∑ e : ↥T.mesh.interiorFaces, ⟪jumpVec T v1 e, avgGrad T w e⟫_ℝ) +
          (τ * ∑ e : ↥T.mesh.interiorFaces, (σ / T.facetMeshSize e) *
            ⟪jumpVec T w1 e, jumpVec T v1 e⟫_ℝ) +
          (τ * ∑ K : Cell, ∫ x in (T.cellDomain K : Set (EuclideanSpace ℝ (Fin d))),
            TauCeti.W1p.value (w1 K) x * ⟪gradWkp ψ x, TauCeti.W1p.gradient (v1 K) x⟫_ℝ) -
          (τ * ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
            gradPsiDotNormal T ψ e x * avg T w1 e x * uJump T v1 e x
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1]) +
          ((τ * μ / 2) * ∑ e : ↥T.mesh.interiorFaces, ∫ x in T.interiorFacetSet e,
            |gradPsiDotNormal T ψ e x| * uJump T w1 e x * uJump T v1 e x
              ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1])|
      ≤ NW * NV + NW * NV + Real.sqrt (C_inv / σ) * NW * NV +
          (1 / Real.sqrt σ) * NW * NV + NW * NV +
          (Real.sqrt τ * ‖gradWkp ψ‖) * NW * NV +
          Real.sqrt (2 / μ) * NW * NV + NW * NV := by linarith
    _ = C_b * NW * NV := by dsimp only [C_b]; ring

/-- Unaugmented discrete star-norm boundedness on `DGSpace T p × DGSpace T p` via
`exists_dgStarAugNorm_le_mul_dgStarNorm`. -/
theorem cAh_bounded_dgStarNorm_dg (p : ℕ) (ψ : TauCeti.Wkp volume Ω ⊤ 2)
    {τ σ μ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 < σ) (hμ : 0 < μ) :
    ∃ C_b > 0, ∀ w v : DGSpace T p,
      |cAh T ψ τ σ μ (DGSpace.toBrokenH2 T p w) (DGSpace.toBrokenH2 T p v)| ≤
        C_b * dgStarNorm T ψ τ σ μ w.toBrokenH1 * dgEnergyNorm T ψ τ σ μ v.toBrokenH1 := by
  obtain ⟨C₀, hC₀, hbd⟩ := cAh_bounded_dgStarAugNorm_dg T p ψ hτ hσ hμ
  obtain ⟨C₁, hC₁, heqv⟩ := exists_dgStarAugNorm_le_mul_dgStarNorm T p
  refine ⟨C₀ * C₁, mul_pos hC₀ (by linarith), fun w v ↦ ?_⟩
  have h1 := hbd (DGSpace.toBrokenH2 T p w) v
  have h2 := mul_le_mul_of_nonneg_left (heqv ψ hτ hσ.le hμ.le w) hC₀.le
  have h3 := mul_le_mul_of_nonneg_right h2 (dgEnergyNorm_nonneg T ψ τ σ μ v.toBrokenH1)
  exact h1.trans (h3.trans_eq (by ring))

/-- Sign invariance `||| -w |||_{*,+} = ||| w |||_{*,+}` on `BrokenH2 T`. -/
theorem dgStarAugNorm_neg (ψ : TauCeti.Wkp volume Ω ⊤ 2) (τ σ μ : ℝ) (w : BrokenH2 T) :
    dgStarAugNorm T ψ τ σ μ (-w) = dgStarAugNorm T ψ τ σ μ w := by
  rw [dgStarAugNorm_def, dgStarAugNorm_def]
  congr 1
  rw [dgStarAugNormSq_def, dgStarAugNormSq_def, dgStarNormSq_def, dgStarNormSq_def,
    dgEnergyNormSq_def, dgEnergyNormSq_def, sipNormSq_def, sipNormSq_def]
  have hw : -w = (-1 : ℝ) • w := (neg_one_smul ℝ w).symm
  have h1 : brokenL2NormSq T (BrokenH2.toBrokenH1 T (-w)) =
      brokenL2NormSq T (BrokenH2.toBrokenH1 T w) := by
    rw [hw, ← norm_globalL2_sq, ← norm_globalL2_sq, BrokenH2.toBrokenH1_smul,
      BrokenH1.globalL2_smul, norm_smul, norm_neg, norm_one, one_mul]
  have h2 : brokenH1GradNormSq T (BrokenH2.toBrokenH1 T (-w)) =
      brokenH1GradNormSq T (BrokenH2.toBrokenH1 T w) := by
    rw [brokenH1GradNormSq_def, brokenH1GradNormSq_def]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [hw, BrokenH2.toBrokenH1_smul, ← BrokenH1.grad_def, BrokenH1.grad_smul,
      BrokenH1.grad_def, norm_smul, norm_neg, norm_one, one_mul]
  have h3 : ∀ e : ↥T.mesh.interiorFaces,
      ‖jumpVec T (BrokenH2.toBrokenH1 T (-w)) e‖ ^ 2 =
        ‖jumpVec T (BrokenH2.toBrokenH1 T w) e‖ ^ 2 := fun e ↦ by
    rw [hw, BrokenH2.toBrokenH1_smul, jumpVec_smul, norm_smul, norm_neg, norm_one, one_mul]
  have h4 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (uJump T (BrokenH2.toBrokenH1 T (-w)) e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
        ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (uJump T (BrokenH2.toBrokenH1 T w) e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    refine integral_congr_ae ?_
    rw [hw, BrokenH2.toBrokenH1_smul, uJump_smul]
    filter_upwards [Lp.coeFn_smul (-1 : ℝ) (uJump T (BrokenH2.toBrokenH1 T w) e)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  have h5 : ∀ e : ↥T.mesh.interiorFaces,
      ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (avg T (BrokenH2.toBrokenH1 T (-w)) e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] =
        ∫ x in T.interiorFacetSet e,
          |gradPsiDotNormal T ψ e x| * (avg T (BrokenH2.toBrokenH1 T w) e x) ^ 2
            ∂μHE[Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1] := fun e ↦ by
    refine integral_congr_ae ?_
    rw [hw, BrokenH2.toBrokenH1_smul, avg_smul]
    filter_upwards [Lp.coeFn_smul (-1 : ℝ) (avg T (BrokenH2.toBrokenH1 T w) e)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]; ring
  have h6 : ∀ e : ↥T.mesh.interiorFaces,
      ‖avgGrad T (-w) e‖ ^ 2 = ‖avgGrad T w e‖ ^ 2 := fun e ↦ by
    rw [hw, avgGrad_smul, norm_smul, norm_neg, norm_one, one_mul]
  simp only [h1, h2, h3, h4, h5, h6]

end DiscreteBoundedness

end Papers.arxiv_2410_05040

end
